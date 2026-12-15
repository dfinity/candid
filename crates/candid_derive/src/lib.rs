//! `#[derive(CandidType)]`: a Rust struct or enum's Candid type, and its values written
//! and read at it. The `candid` crate re-exports it; see `candid::CandidType` for what it
//! makes of each shape of type.
//!
//! The generated code names the items of the `candid` crate, at `::candid` unless the
//! type says otherwise with `#[candid(crate = "...")]`, and nothing else: no state is
//! kept between two expansions of the macro.

use std::collections::HashSet;

use proc_macro::TokenStream;
use proc_macro2::TokenStream as Tokens;
use quote::{format_ident, quote};
use syn::ext::IdentExt;
use syn::{
    Data, DeriveInput, Fields, GenericParam, Generics, Ident, Lifetime, LitStr, Member, Path, Type,
    WherePredicate, parse_quote,
};

/// `#[derive(CandidType)]`: `CandidType`, `Encode` and `Decode` for a struct or an enum.
///
/// - A struct with named fields, or with two or more unnamed ones, is a `record`, whose
///   fields are its fields by name, or by position: `0`, `1`, ....
/// - A struct with one unnamed field is that field's type.
/// - A unit struct is `null`.
/// - An enum is a `variant`, whose alternatives are its variants, by name. A variant's
///   type is a struct's of the same shape: `null` for a unit variant, the field's type for
///   a variant with one unnamed field, and a `record` for the others.
///
/// The attributes, all under `#[candid(...)]`:
///
/// - `rename = "name"`, on a field or variant: its Candid name, in place of its Rust one.
/// - `with = "module"`, on a field: a type that is not the field's own. `module` has
///   `intern_type`, `encode` and `try_decode` functions, with the signatures of the
///   trait methods, for the field's type.
/// - `crate = "path"`, on the type: where the `candid` crate is, for a crate that
///   re-exports it.
///
/// `#[serde(...)]` attributes are not read.
///
/// A type that borrows, such as `struct View<'a> { text: &'a str }`, is decoded from a
/// message that outlives its lifetimes. A field borrowed for `'static` makes it decoded
/// only from a `'static` message, and the derive sees that only where the field's type
/// names `'static` as written: `struct Label(&'static str)`. Behind a type alias, as in
/// `struct Label(Text)` with `type Text = &'static str`, the derived `Decode` does not
/// compile, so write the type out.
///
/// Each type parameter `T` is bounded by `CandidType`, `Encode` and `Decode` in the impl
/// that needs it, so the declaration need not say so. It must not bound `T` by `Decode` or
/// `DecodeOwned`, as `struct S<T: DecodeOwned>(T)` does: the derived `Decode` would then
/// have two bounds of `Decode` on `T`, at two lifetimes, and does not compile.
#[proc_macro_derive(CandidType, attributes(candid))]
pub fn derive_candid_type(input: TokenStream) -> TokenStream {
    let input = syn::parse_macro_input!(input as DeriveInput);
    expand(&input)
        .unwrap_or_else(syn::Error::into_compile_error)
        .into()
}

/// A field of a struct or a variant.
struct Field {
    /// How Rust names it: `a`, or `0`.
    member: Member,
    /// Its local name in the generated code.
    binding: Ident,
    rust_type: Type,
    /// Its Candid id.
    id: u32,
    /// The module of its `with` adapter.
    with: Option<Path>,
}

/// The shape of a struct, or of an enum's variant.
enum Shape {
    /// `null`.
    Unit,
    /// The one field's type.
    Newtype(Box<Field>),
    /// A `record` of the fields, in ascending id.
    Record(Vec<Field>),
}

/// An enum's variant.
struct Alternative {
    ident: Ident,
    id: u32,
    shape: Shape,
}

/// What an attribute may say, where it is.
#[derive(Default)]
struct Attributes {
    rename: Option<String>,
    with: Option<Path>,
    crate_path: Option<Path>,
}

/// Where an attribute is, which decides what it may say.
#[derive(Clone, Copy, PartialEq)]
enum Place {
    Type,
    Variant,
    Field,
}

fn attributes(attrs: &[syn::Attribute], place: Place) -> syn::Result<Attributes> {
    let mut found = Attributes::default();
    for attr in attrs.iter().filter(|a| a.path().is_ident("candid")) {
        attr.parse_nested_meta(|meta| {
            let allowed = |key: &str, places: &[Place]| {
                if !places.contains(&place) {
                    return Err(meta.error(format!("`{key}` is not allowed here")));
                }
                Ok(())
            };
            let once = |taken: bool, key: &str| {
                if taken {
                    return Err(meta.error(format!("`{key}` is given twice")));
                }
                Ok(())
            };
            if meta.path.is_ident("rename") {
                allowed("rename", &[Place::Variant, Place::Field])?;
                once(found.rename.is_some(), "rename")?;
                found.rename = Some(meta.value()?.parse::<LitStr>()?.value());
            } else if meta.path.is_ident("with") {
                allowed("with", &[Place::Field])?;
                once(found.with.is_some(), "with")?;
                found.with = Some(meta.value()?.parse::<LitStr>()?.parse()?);
            } else if meta.path.is_ident("crate") {
                allowed("crate", &[Place::Type])?;
                once(found.crate_path.is_some(), "crate")?;
                found.crate_path = Some(meta.value()?.parse::<LitStr>()?.parse()?);
            } else {
                return Err(meta.error("expected `rename`, `with` or `crate`"));
            }
            Ok(())
        })?;
    }
    Ok(found)
}

/// The Candid id of the name `name`.
fn id_of(name: &str) -> u32 {
    candid_types::hash_field_name(name).get()
}

/// The shape of `fields`, with each field's id.
fn shape(fields: &Fields) -> syn::Result<Shape> {
    let mut all = Vec::new();
    for (k, f) in fields.iter().enumerate() {
        let attrs = attributes(&f.attrs, Place::Field)?;
        let (member, id) = match &f.ident {
            Some(ident) => {
                let name = attrs.rename.unwrap_or_else(|| ident.unraw().to_string());
                (Member::Named(ident.clone()), id_of(&name))
            }
            None if matches!(fields, Fields::Unnamed(u) if u.unnamed.len() == 1) => {
                if attrs.rename.is_some() {
                    return Err(syn::Error::new_spanned(
                        f,
                        "the one field of a newtype has no name in Candid: `rename` does nothing",
                    ));
                }
                (Member::Unnamed(k.into()), 0)
            }
            None => {
                let id = match attrs.rename {
                    Some(name) => id_of(&name),
                    None => u32::try_from(k).expect("fewer fields than u32::MAX"),
                };
                (Member::Unnamed(k.into()), id)
            }
        };
        all.push(Field {
            member,
            binding: format_ident!("__field{}", k),
            rust_type: f.ty.clone(),
            id,
            with: attrs.with,
        });
    }
    match fields {
        Fields::Unit => Ok(Shape::Unit),
        Fields::Unnamed(_) if all.len() == 1 => Ok(Shape::Newtype(Box::new(all.remove(0)))),
        _ => {
            distinct(all.iter().map(|f| (f.id, &f.member)), "field")?;
            all.sort_by_key(|f| f.id);
            Ok(Shape::Record(all))
        }
    }
}

/// An error at the second of two things with one id: two fields, or two variants.
fn distinct<'a, T: quote::ToTokens + 'a>(
    ids: impl Iterator<Item = (u32, &'a T)>,
    what: &str,
) -> syn::Result<()> {
    let mut seen = HashSet::new();
    for (id, item) in ids {
        if !seen.insert(id) {
            return Err(syn::Error::new_spanned(
                item,
                format!("another {what} has this one's Candid id, {id}"),
            ));
        }
    }
    Ok(())
}

fn expand(input: &DeriveInput) -> syn::Result<Tokens> {
    let attrs = attributes(&input.attrs, Place::Type)?;
    let crate_path: Path = attrs.crate_path.unwrap_or_else(|| parse_quote!(::candid));
    for param in &input.generics.params {
        if let GenericParam::Const(c) = param {
            return Err(syn::Error::new_spanned(
                c,
                "a const generic parameter is not supported",
            ));
        }
    }
    let name = &input.ident;
    let message = message_lifetime(input);
    let type_params: Vec<&Ident> = input.generics.type_params().map(|p| &p.ident).collect();
    let name_text = name.unraw().to_string();
    let arguments = type_params
        .iter()
        .map(|t| quote!(<#t as #crate_path::CandidType>::intern_type(types)));
    let key = quote! {
        #crate_path::TypeKey::new(
            ::core::concat!(
                ::core::module_path!(), "::", #name_text,
                " at ", ::core::line!(), ":", ::core::column!()
            ),
            ::std::vec![#(#arguments),*],
        )
    };

    let (intern, encode, decode, borrows_static) = match &input.data {
        Data::Struct(s) => {
            let shape = shape(&s.fields)?;
            let path = quote!(Self);
            (
                intern_struct(&crate_path, &shape, &key),
                encode_shape(&crate_path, &shape, Access::OfSelf),
                decode_shape(&crate_path, &shape, &path, &message),
                borrows_for_static(&shape),
            )
        }
        Data::Enum(e) => {
            let mut alternatives = Vec::new();
            for v in &e.variants {
                let attrs = attributes(&v.attrs, Place::Variant)?;
                let rust = v.ident.unraw().to_string();
                alternatives.push(Alternative {
                    ident: v.ident.clone(),
                    id: id_of(attrs.rename.as_deref().unwrap_or(&rust)),
                    shape: shape(&v.fields)?,
                });
            }
            distinct(alternatives.iter().map(|a| (a.id, &a.ident)), "variant")?;
            alternatives.sort_by_key(|a| a.id);
            (
                intern_enum(&crate_path, &alternatives, &key),
                encode_enum(&crate_path, &alternatives),
                decode_enum(&crate_path, &alternatives, &message),
                alternatives.iter().any(|a| borrows_for_static(&a.shape)),
            )
        }
        Data::Union(u) => {
            return Err(syn::Error::new_spanned(
                u.union_token,
                "a union has no Candid type",
            ));
        }
    };

    let (_, type_generics, _) = input.generics.split_for_impl();
    let candid_type = bounded(
        &input.generics,
        |t| parse_quote!(#t: #crate_path::CandidType),
    );
    let (candid_type_impl, _, candid_type_where) = candid_type.split_for_impl();
    let encode_generics = bounded(&input.generics, |t| parse_quote!(#t: #crate_path::Encode));
    let (encode_impl, _, encode_where) = encode_generics.split_for_impl();
    let mut decode_generics = bounded(
        &input.generics,
        |t| parse_quote!(#t: #crate_path::Decode<#message>),
    );
    let mut lifetimes: Vec<Lifetime> = input
        .generics
        .lifetimes()
        .map(|l| l.lifetime.clone())
        .collect();
    // A field borrowed for `'static` can be read only from a message that lives as long.
    if borrows_static {
        lifetimes.push(parse_quote!('static));
    }
    // The message outlives every lifetime of the type, so the type can borrow from it.
    let message_parameter: GenericParam = if lifetimes.is_empty() {
        parse_quote!(#message)
    } else {
        parse_quote!(#message: #(#lifetimes)+*)
    };
    decode_generics.params.insert(0, message_parameter);
    let (decode_impl, _, decode_where) = decode_generics.split_for_impl();

    Ok(quote! {
        impl #candid_type_impl #crate_path::CandidType for #name #type_generics #candid_type_where {
            fn intern_type(types: &mut #crate_path::TypeBuilder) -> #crate_path::Slot {
                #intern
            }
        }

        impl #encode_impl #crate_path::Encode for #name #type_generics #encode_where {
            fn encode(
                &self,
                writer: #crate_path::ValueWriter<'_>,
            ) -> ::core::result::Result<(), #crate_path::EncodeError> {
                #encode
            }
        }

        impl #decode_impl #crate_path::Decode<#message> for #name #type_generics #decode_where {
            #[allow(unused_mut)]
            fn try_decode(
                reader: #crate_path::ValueReader<'_, #message>,
            ) -> ::core::result::Result<::core::option::Option<Self>, #crate_path::DecodeError> {
                #decode
            }
        }
    })
}

/// The message's lifetime in `Decode`'s impl: `'__message`, or a longer name if the type
/// names a lifetime of that one anywhere -- as a parameter, or bound by a `for<...>` in a
/// bound or a field's type -- where the impl's would collide with it.
fn message_lifetime(input: &DeriveInput) -> Lifetime {
    let mut taken = HashSet::new();
    lifetimes_in(quote!(#input), &mut taken);
    let mut name = String::from("__message");
    while taken.contains(&name) {
        name.push('_');
    }
    Lifetime::new(&format!("'{name}"), proc_macro2::Span::call_site())
}

/// The names of the lifetimes in `tokens`, added to `taken`.
fn lifetimes_in(tokens: Tokens, taken: &mut HashSet<String>) {
    use proc_macro2::TokenTree;
    let mut after_quote = false;
    for tree in tokens {
        match tree {
            TokenTree::Punct(p) => {
                after_quote = p.as_char() == '\'';
                continue;
            }
            TokenTree::Ident(i) if after_quote => {
                taken.insert(i.to_string());
            }
            TokenTree::Group(g) => lifetimes_in(g.stream(), taken),
            _ => {}
        }
        after_quote = false;
    }
}

/// Whether a field's type names `'static`, which is not among the type's parameters. A
/// field with a `with` adapter is left out: the adapter reads it, and decides whether it
/// borrows.
///
/// Read from the tokens, so a `'static` behind a type alias is missed. A `Decode` bound
/// for each field's type would see through it, but a recursive type's bound then requires
/// itself, which rustc rejects as an overflow (E0275).
fn borrows_for_static(shape: &Shape) -> bool {
    let fields: &[Field] = match shape {
        Shape::Unit => &[],
        Shape::Newtype(f) => core::slice::from_ref(f),
        Shape::Record(fields) => fields,
    };
    fields.iter().filter(|f| f.with.is_none()).any(|f| {
        let mut named = HashSet::new();
        let ty = &f.rust_type;
        lifetimes_in(quote!(#ty), &mut named);
        named.contains("static")
    })
}

/// `generics`, with `bound(T)` added for each type parameter `T`.
fn bounded(generics: &Generics, bound: impl Fn(&Ident) -> WherePredicate) -> Generics {
    let mut g = generics.clone();
    let predicates: Vec<WherePredicate> = generics.type_params().map(|p| bound(&p.ident)).collect();
    g.make_where_clause().predicates.extend(predicates);
    g
}

/// The slot of a field's type.
fn intern_field(crate_path: &Path, f: &Field) -> Tokens {
    match &f.with {
        Some(with) => quote!(#with::intern_type(types)),
        None => {
            let ty = &f.rust_type;
            quote!(<#ty as #crate_path::CandidType>::intern_type(types))
        }
    }
}

/// The record of `fields`, as a `Composite`.
fn record(crate_path: &Path, fields: &[Field]) -> Tokens {
    let entries = fields.iter().map(|f| {
        let id = f.id;
        let t = intern_field(crate_path, f);
        quote!((#crate_path::FieldId::new(#id), #t))
    });
    quote!(#crate_path::Composite::Record(::std::vec![#(#entries),*]))
}

/// A struct's slot: `key` names it.
fn intern_struct(crate_path: &Path, shape: &Shape, key: &Tokens) -> Tokens {
    match shape {
        Shape::Unit => quote! {
            let _ = types;
            #crate_path::Slot::NULL
        },
        Shape::Newtype(f) => {
            let t = intern_field(crate_path, f);
            quote! {
                let key = #key;
                types.alias(key, |types| #t)
            }
        }
        Shape::Record(fields) => {
            let r = record(crate_path, fields);
            quote! {
                let key = #key;
                types.named(key, |types| #r)
            }
        }
    }
}

/// An enum's slot: `key` names it.
fn intern_enum(crate_path: &Path, alternatives: &[Alternative], key: &Tokens) -> Tokens {
    let entries = alternatives.iter().map(|a| {
        let id = a.id;
        let t = match &a.shape {
            Shape::Unit => quote!(#crate_path::Slot::NULL),
            Shape::Newtype(f) => intern_field(crate_path, f),
            Shape::Record(fields) => {
                let r = record(crate_path, fields);
                quote!({
                    let record = #r;
                    types.intern(record)
                })
            }
        };
        quote!((#crate_path::FieldId::new(#id), #t))
    });
    quote! {
        let key = #key;
        types.named(key, |types| #crate_path::Composite::Variant(::std::vec![#(#entries),*]))
    }
}

/// How the generated code reaches a field's value.
#[derive(Clone, Copy)]
enum Access {
    /// `&self.member`, in a struct.
    OfSelf,
    /// Its binding, in a match on a variant.
    Bound,
}

fn field_value(f: &Field, access: Access) -> Tokens {
    match access {
        Access::OfSelf => {
            let m = &f.member;
            quote!(&self.#m)
        }
        Access::Bound => {
            let b = &f.binding;
            quote!(#b)
        }
    }
}

/// `value` written by `writer`.
fn encode_field(crate_path: &Path, f: &Field, value: Tokens, writer: Tokens) -> Tokens {
    match &f.with {
        Some(with) => quote!(#with::encode(#value, #writer)),
        None => quote!(#crate_path::Encode::encode(#value, #writer)),
    }
}

/// A value of shape `shape` written by `writer`.
fn encode_shape(crate_path: &Path, shape: &Shape, access: Access) -> Tokens {
    match shape {
        Shape::Unit => quote!(#crate_path::Encode::encode(&(), writer)),
        Shape::Newtype(f) => encode_field(crate_path, f, field_value(f, access), quote!(writer)),
        Shape::Record(fields) => {
            let each = fields.iter().map(|f| {
                let id = f.id;
                let w = quote!(record.field(#crate_path::FieldId::new(#id))?);
                let e = encode_field(crate_path, f, field_value(f, access), w);
                quote!(#e?;)
            });
            quote! {
                let mut record = writer.record()?;
                #(#each)*
                record.finish()
            }
        }
    }
}

fn fields_of(shape: &Shape) -> &[Field] {
    match shape {
        Shape::Unit => &[],
        Shape::Newtype(f) => std::slice::from_ref(f),
        Shape::Record(fields) => fields,
    }
}

/// `path { member: binding, ... }`: a pattern for a variant, or an expression for a value.
fn construct(path: &Tokens, shape: &Shape) -> Tokens {
    let fields = fields_of(shape).iter().map(|f| {
        let (m, b) = (&f.member, &f.binding);
        quote!(#m: #b)
    });
    quote!(#path { #(#fields),* })
}

fn encode_enum(crate_path: &Path, alternatives: &[Alternative]) -> Tokens {
    if alternatives.is_empty() {
        return quote! {
            let _ = writer;
            match *self {}
        };
    }
    let arms = alternatives.iter().map(|a| {
        let id = a.id;
        let ident = &a.ident;
        let pattern = construct(&quote!(Self::#ident), &a.shape);
        let body = encode_shape(crate_path, &a.shape, Access::Bound);
        quote! {
            #pattern => {
                let writer = writer.variant(#crate_path::FieldId::new(#id))?;
                #body
            }
        }
    });
    quote!(match self { #(#arms)* })
}

/// The function that reads a field's value.
fn decode_field(crate_path: &Path, f: &Field, message: &Lifetime) -> Tokens {
    match &f.with {
        Some(with) => quote!(#with::try_decode),
        None => {
            let ty = &f.rust_type;
            quote!(<#ty as #crate_path::Decode<#message>>::try_decode)
        }
    }
}

/// A value of shape `shape`, made by `path`, read by `reader`.
fn decode_shape(crate_path: &Path, shape: &Shape, path: &Tokens, message: &Lifetime) -> Tokens {
    let value = construct(path, shape);
    match shape {
        Shape::Unit => quote! {
            ::core::result::Result::Ok(
                <() as #crate_path::Decode<#message>>::try_decode(reader)?.map(|()| #value)
            )
        },
        Shape::Newtype(f) => {
            let read = decode_field(crate_path, f, message);
            let b = &f.binding;
            quote! {
                ::core::result::Result::Ok(#read(reader)?.map(|#b| #value))
            }
        }
        Shape::Record(fields) => {
            let each = fields.iter().map(|f| {
                let id = f.id;
                let b = &f.binding;
                let read = decode_field(crate_path, f, message);
                // `mut`, so that a constant of the binding's name, where the type is
                // defined, is an error: without it, the pattern compares the field's value
                // with the constant, and the value built has the constant's.
                quote! {
                    let ::core::option::Option::Some(mut #b) =
                        record.field(#crate_path::FieldId::new(#id), #read)?
                    else {
                        return ::core::result::Result::Ok(::core::option::Option::None);
                    };
                }
            });
            quote! {
                reader.record(|record| {
                    #(#each)*
                    ::core::result::Result::Ok(::core::option::Option::Some(#value))
                })
            }
        }
    }
}

fn decode_enum(crate_path: &Path, alternatives: &[Alternative], message: &Lifetime) -> Tokens {
    let arms = alternatives.iter().map(|a| {
        let id = a.id;
        let ident = &a.ident;
        let body = decode_shape(crate_path, &a.shape, &quote!(Self::#ident), message);
        quote!(#id => { #body })
    });
    quote! {
        reader.variant(|id, reader| match id.get() {
            #(#arms)*
            // Only a reader at a type that is not this enum's has another alternative.
            _ => ::core::result::Result::Err(reader.mismatch("an alternative of its type")),
        })
    }
}

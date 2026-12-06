//! Typed Surface: the proof as elaboration understood it.
//!
//! Parsing produces Syntax (`SyntaxProposition`, `SyntaxTerm`), the proof as
//! written. Elaboration turns Syntax into Surface, deciding every distinction
//! the kernel makes from the syntactic context, and lowering builds kernel
//! terms from Surface without inferring anything (`design/typed-surface.md`).
//!
//! The migration types one construct at a time. Comparisons are typed first:
//! a Surface comparison records its kind, which elaboration chose from the
//! operands and which lowering only reads. Operands not yet migrated are
//! carried as Syntax in `SurfaceTerm::Untyped`.
use super::{ComparisonOperator, SyntaxTerm};

/// Which kind of comparison a written comparison is.
///
/// Elaboration decides this from both operands, so it cannot be decided one
/// operand at a time inside lowering. A native comparison's format, and
/// whether it compares machine words, pointers, Bools or floats, is the
/// operands' own type, built bottom-up from them; it is recorded here once
/// program expressions are typed Surface.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum ComparisonKind {
    /// A comparison of program values, at the operands' C type.
    Native,
    /// A comparison of mathematical Integers; machine operands are observed.
    Integer,
    /// Equality of algebraic values.
    Algebraic,
    /// Equality of sequences, or membership with `in`.
    Sequence,
}

/// Which arithmetic an operation is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum ArithmeticKind {
    /// Mathematical Integer arithmetic, which does not wrap.
    Integer,
    /// The program's own arithmetic at its operands' C type. Its format is
    /// the operands' type, which the kernel builds bottom-up from them when
    /// it evaluates the operation; it becomes a recorded field once Surface
    /// operands are typed.
    Native,
}

/// A binary arithmetic or bitwise operator.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum ArithmeticOperator {
    Add,
    Subtract,
    Multiply,
    Divide,
    Remainder,
    ShiftLeft,
    /// Rust's `<<`, whose shift count rules differ from C's.
    RustShiftLeft,
    ShiftRight,
    /// Rust's `>>`.
    RustShiftRight,
    BitwiseAnd,
    BitwiseOr,
    BitwiseXor,
}

/// The type a Surface leaf, a literal or a name, has.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum LeafType {
    /// A mathematical Integer.
    Integer,
    /// A C value of this type. For an unsuffixed decimal literal it is the
    /// type C gives the constant: `int32` when the value fits, else `int64`,
    /// else `uint64`. For a name it is the name's declared C type.
    Program(super::ProgramType),
}

/// A typed Surface term.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum SurfaceTerm {
    /// An integer literal as written, with its type.
    IntegerLiteral { text: String, ty: LeafType },
    /// A name as written, with its type: an Integer binder, or a C variable
    /// at its declared type, which lowering resolves at the program point.
    Name { name: String, ty: LeafType },
    /// `left op right` in the arithmetic `kind` names.
    Binary {
        op: ArithmeticOperator,
        kind: ArithmeticKind,
        left: Box<SurfaceTerm>,
        right: Box<SurfaceTerm>,
    },
    /// `-operand` in the arithmetic `kind` names.
    Negate {
        kind: ArithmeticKind,
        operand: Box<SurfaceTerm>,
    },
    /// `~operand`, which exists only on machine words.
    BitwiseNot { operand: Box<SurfaceTerm> },
    /// C pointer arithmetic: `pointer` moved by `elements` whole elements of
    /// `element_width` bytes, backward when `backward` (`p - k`). The width
    /// is the pointee's size, which elaboration reads from the pointer's
    /// type.
    PointerStep {
        pointer: Box<SurfaceTerm>,
        elements: Box<SurfaceTerm>,
        element_width: u32,
        backward: bool,
    },
    /// `array[index]` for a C name `array`, possibly read at another state:
    /// the element read at the type the name's declaration gives its
    /// elements. Lowering resolves the name, and the state its memory is
    /// read in, where it is lowered; the index is read in the current one.
    Element {
        array: SurfaceArray,
        index: Box<SurfaceTerm>,
        element: super::ProgramType,
    },
    /// `(target_type) operand` of a native operand, under the cast's
    /// integer rule.
    Cast {
        operand: Box<SurfaceTerm>,
        target_type: super::ProgramType,
        integer_mode: crate::kernel::IntegerCastMode,
    },
    /// A program value of the enum type `enum_type` read as the algebraic
    /// value it holds, the value elaborated as a native operand.
    EnumValue {
        enum_type: crate::kernel::TypeParameterName,
        value: Box<SurfaceTerm>,
    },
    /// The algebraic application of a Click function, at the definition
    /// elaboration instantiated for this call: an Integer parameter's
    /// argument is typed, any other's stays as written.
    AlgebraicApply {
        definition: Box<super::ClickFunctionDefinition>,
        arguments: Vec<SurfaceArgument>,
    },
    /// `Variant(fields...)` of the algebraic type `algebraic_type`, each
    /// field at the kind the type's definition gives it.
    AlgebraicConstructor {
        algebraic_type: super::AlgebraicTypeApplication,
        variant: String,
        fields: Vec<SurfaceField>,
    },
    /// A resource's field whose declared type is algebraic: the access the
    /// parser resolved, which carries that type.
    AlgebraicResourceField { access: super::ResourceFieldAccess },
    /// A resource's field whose declared type is a C scalar: the access the
    /// parser resolved, which carries that type, read as a native value.
    ResourceField { access: super::ResourceFieldAccess },
    /// `&operand`, as the front end resolved it: the operand, and the
    /// address expression with the contract's `result` already named as the
    /// contract result where it is in scope.
    AddressOf {
        operand: Box<SurfaceTerm>,
        expression: super::ProgramExpression,
    },
    /// `fold(start..end, initial, |accumulator, item| body)`: an Integer
    /// fold over a range whose index is `index`, its endpoints Integer
    /// terms for an Integer index and native terms otherwise, its body an
    /// Integer term with the accumulator an Integer and the item at the
    /// index's type.
    RangeFold {
        index: RangeFoldIndex,
        start: Box<SurfaceTerm>,
        end: Box<SurfaceTerm>,
        initial: Box<SurfaceTerm>,
        accumulator: super::binders::SurfaceBinder,
        item: super::binders::SurfaceBinder,
        body: Box<SurfaceTerm>,
    },
    /// `(start..end).fold(initial, |accumulator, item| body)` of a C-valued
    /// accumulator: its endpoints, seed and body native terms, the body
    /// elaborated with both binders at `int32`, the one carrier the
    /// kernel's C-valued fold has.
    NativeRangeFold {
        start: Box<SurfaceTerm>,
        end: Box<SurfaceTerm>,
        initial: Box<SurfaceTerm>,
        accumulator: super::binders::SurfaceBinder,
        item: super::binders::SurfaceBinder,
        body: Box<SurfaceTerm>,
    },
    /// A generated Integer binder the clause declares, read where it is
    /// bound.
    GeneratedInteger {
        binder: crate::kernel::GeneratedBinderId,
    },
    /// A generated algebraic binder the clause declares, of
    /// `algebraic_type`, read where it is bound.
    GeneratedAlgebraic {
        binder: crate::kernel::GeneratedBinderId,
        algebraic_type: super::AlgebraicTypeApplication,
    },
    /// `R.result`: the value the region's call returned, recorded in the
    /// function's execution, at that value's type.
    RegionResult {
        region: super::CodeRegionRef,
        ty: super::ProgramType,
    },
    /// `R.allocation`: the allocation the region's call produced, recorded
    /// in the function's execution, at that value's type.
    RegionAllocation {
        region: super::CodeRegionRef,
        ty: super::ProgramType,
    },
    /// A C name the program binds, outside the binder namespace, at the
    /// type its declaration gives it.
    ProgramBinding {
        name: String,
        ty: super::ProgramType,
    },
    /// `count(R(arguments))` of the declared resource `name`: each argument a
    /// native term, or `None` for a wildcard.
    ResourceCount {
        name: String,
        arguments: Vec<Option<SurfaceTerm>>,
    },
    /// `to_nat(operand)`: the natural number of an Integer operand.
    ToNat { operand: Box<SurfaceTerm> },
    /// `to_integer(operand)` of a natural number: the Integer of its
    /// algebraic `Nat` operand.
    NatToInteger { operand: Box<SurfaceTerm> },
    /// `let name = value in body` of an algebraic body: the value an
    /// Integer, an algebraic value or a native value, as lowering classifies
    /// it, and the body elaborated with `name` at the value's type where it
    /// is known.
    AlgebraicLet {
        name: super::binders::SurfaceBinder,
        value: Box<SurfaceLetValue>,
        body: Box<SurfaceTerm>,
    },
    /// `if condition { then_branch } else { else_branch }` of algebraic
    /// branches, the condition elaborated as a clause where the term is.
    AlgebraicIf {
        condition: Box<SurfaceProposition<'static>>,
        then_branch: Box<SurfaceTerm>,
        else_branch: Box<SurfaceTerm>,
    },
    /// `match scrutinee { arms }` of native arm bodies: the scrutinee an
    /// algebraic term, each arm's body elaborated with its bindings at its
    /// variant's field types, and, for each arm, whether its body is written
    /// as a leaf (a literal, a name or a value), which decides whether
    /// lowering reads a constructor's arm directly.
    NativeMatch {
        scrutinee: Box<SurfaceTerm>,
        arms: Vec<SurfaceMatchArm>,
        leaf_arms: Vec<bool>,
    },
    /// A variable the parser resolved to an algebraic binder of
    /// `algebraic_type`: its value among the algebraic bindings, or the
    /// binder's own symbolic variable.
    AlgebraicVariable {
        name: super::binders::SurfaceBinder,
        algebraic_type: super::AlgebraicTypeApplication,
        binder_index: usize,
    },
    /// A name bound to an algebraic value of `algebraic_type`, which
    /// lowering reads among the algebraic bindings.
    AlgebraicName {
        name: String,
        algebraic_type: super::AlgebraicTypeApplication,
    },
    /// `match scrutinee { arms }` of algebraic arm bodies: the scrutinee an
    /// algebraic term, and each arm's body elaborated with its bindings at
    /// the types of its variant's fields.
    AlgebraicMatch {
        scrutinee: Box<SurfaceTerm>,
        arms: Vec<SurfaceMatchArm>,
    },
    /// `if condition { then_branch } else { else_branch }` of native
    /// branches, the condition elaborated as a clause where the term is.
    NativeIf {
        condition: Box<SurfaceProposition<'static>>,
        then_branch: Box<SurfaceTerm>,
        else_branch: Box<SurfaceTerm>,
    },
    /// `base + a1 + a2 + ...` of literal addends on a base with no pointer
    /// element, in source order: native addition lowering builds
    /// iteratively, so a long chain needs no deep stack.
    AddChain {
        base: Box<SurfaceTerm>,
        addends: Vec<SurfaceTerm>,
    },
    /// A slice's element count, `s.len()`.
    SliceLength { slice: Box<SurfaceTerm> },
    /// A slice's data pointer, `s.as_ptr()`.
    SliceData { slice: Box<SurfaceTerm> },
    /// A slice retyped between `Str` and `Slice<uint8>`, keeping its data
    /// pointer and count.
    SliceCast {
        slice: Box<SurfaceTerm>,
        element: crate::kernel::SliceElement,
    },
    /// The slice of `count` elements at `data`.
    SliceFromRawParts {
        data: Box<SurfaceTerm>,
        count: Box<SurfaceTerm>,
    },
    /// `value`, defined where `requirement` holds: a subslice's component
    /// owes its bounds.
    Requires {
        requirement: Box<SurfaceProposition<'static>>,
        value: Box<SurfaceTerm>,
    },
    /// `[elements]`: a sequence literal of native elements.
    SequenceLiteral { elements: Vec<SurfaceTerm> },
    /// `left ++ right` of two sequences.
    SequenceConcat {
        left: Box<SurfaceTerm>,
        right: Box<SurfaceTerm>,
    },
    /// `(value : Integer)`: an Integer operand in Integer context.
    IntegerContext { operand: Box<SurfaceTerm> },
    /// A typed read the front end built, of `value_type` through a native
    /// pointer, in the current memory.
    Read {
        pointer: Box<SurfaceTerm>,
        value_type: super::ProgramType,
        volatile: bool,
        pointee_constant: bool,
    },
    /// `*pointer` the front end resolved as a load of `value_type`: the
    /// pointer a native operand, read in the current state.
    Dereference {
        pointer: Box<SurfaceTerm>,
        value_type: super::ProgramType,
    },
    /// A member access the front end resolved as `bytes` past `pointer`, a
    /// native operand.
    PointerOffsetBytes {
        pointer: Box<SurfaceTerm>,
        bytes: crate::kernel::LayoutOffset,
    },
    /// A subobject of `width` bytes at `pointer`, a native operand, as the
    /// front end resolved an access to it.
    Subobject {
        pointer: Box<SurfaceTerm>,
        width: u32,
    },
    /// `base[index]` of the array field `base` reads, at `element`, where
    /// the field's access path is rooted at `root`, a name that may hold a
    /// by-value aggregate. Lowering reads the aggregate's entry value where
    /// `root` projects one, and the current memory otherwise.
    FieldElement {
        base: Box<SurfaceTerm>,
        root: crate::kernel::BindingName,
        index: Box<SurfaceTerm>,
        element: super::ProgramType,
    },
    /// `base[i0][i1]..` of a multidimensional C array whose indexes are read
    /// apart from the front end's flattened access, as for one naming the
    /// contract's `program::result`: the `element` at row-major offset
    /// `sum(index * stride)` from the pointer `base` reads, where each
    /// stride is the product of the later `dimensions`.
    MultiIndex {
        base: Box<SurfaceTerm>,
        indexes: Vec<SurfaceTerm>,
        dimensions: Vec<u32>,
        element: super::ProgramType,
    },
    /// A C expression the front end resolved, such as a constant or a
    /// multidimensional array element: its read has the type it resolved.
    Program {
        expression: super::ProgramExpression,
    },
    /// `base.field` or `base->field` of a C object the base points to or
    /// names: the read the front end resolved, which has the field's type.
    Field { read: super::ProgramExpression },
    /// `base.field` or `base->field` where the base reads another state
    /// (`old`, `at`, `exact`) or the call's `result`: the field at
    /// `offset_bytes` from the typed base, read as the front end's `read`
    /// resolved it.
    StateField {
        base: Box<SurfaceTerm>,
        read: super::ProgramExpression,
        offset_bytes: crate::kernel::LayoutOffset,
    },
    /// The Integer application of a Click function, at the definition
    /// elaboration instantiated for this call: an Integer parameter's
    /// argument is typed, any other's stays as written.
    Apply {
        definition: Box<super::ClickFunctionDefinition>,
        arguments: Vec<SurfaceArgument>,
    },
    /// An Integer application lowering inlines, because the function takes
    /// a callback or returns a proposition: its body specialized for the
    /// call's arguments, elaborated where the call is.
    Specialized { body: Box<SurfaceTerm> },
    /// `let name = value in body` of a native body: the value an algebraic
    /// value or a native one, at the type the `let` declares when it
    /// declares one, and the body elaborated with `name` at the value's
    /// type.
    NativeLet {
        name: super::binders::SurfaceBinder,
        click_type: Option<super::ClickType>,
        value: Box<SurfaceLetValue>,
        body: Box<SurfaceTerm>,
    },
    /// `let name = value in body` of an Integer body: the value an Integer,
    /// or a native value the body reads by name, and the body elaborated
    /// with `name` at the value's type.
    IntegerLet {
        name: super::binders::SurfaceBinder,
        value: Box<SurfaceLetValue>,
        body: Box<SurfaceTerm>,
    },
    /// `match scrutinee { arms }` of Integer arm bodies: the scrutinee an
    /// algebraic term, and each arm's body elaborated with its bindings at
    /// the types of its variant's fields.
    IntegerMatch {
        scrutinee: Box<SurfaceTerm>,
        arms: Vec<SurfaceMatchArm>,
    },
    /// `if condition { then_branch } else { else_branch }` of Integer
    /// branches, the condition elaborated as a clause where the term is.
    IntegerIf {
        condition: Box<SurfaceProposition<'static>>,
        then_branch: Box<SurfaceTerm>,
        else_branch: Box<SurfaceTerm>,
    },
    /// `truncating_quotient(left, right)`, or `truncating_remainder` when
    /// `remainder`, of Integer operands.
    Truncating {
        remainder: bool,
        left: Box<SurfaceTerm>,
        right: Box<SurfaceTerm>,
    },
    /// `to_integer(operand)`: an Integer operand is its own value; a native
    /// one, the machine integer it reads (`native`).
    ToInteger {
        operand: Box<SurfaceTerm>,
        native: bool,
    },
    /// The C-valued application of a Click function, at the definition
    /// elaboration instantiated for this call: an Integer parameter's
    /// argument is typed, any other's stays as written.
    NativeApply {
        definition: Box<super::ClickFunctionDefinition>,
        arguments: Vec<SurfaceArgument>,
    },
    /// `to_int32(operand)` and the other conversions of an Integer operand
    /// to the machine integer type `destination`.
    ToMachine {
        operand: Box<SurfaceTerm>,
        destination: crate::kernel::MachineIntegerType,
    },
    /// `old(operand)`: the operand read at the function's entry, typed in
    /// the entry's scope.
    Old { operand: Box<SurfaceTerm> },
    /// `exact(operand)`: the memory read `operand` as its cell's exact
    /// value. `place` is the operand as written, for the refusal of an
    /// operand that is not a memory read.
    Exact {
        operand: Box<SurfaceTerm>,
        place: String,
    },
    /// `at(selector, operand)`: the operand read at the recorded state
    /// `selector` names, typed in that point's scope.
    At {
        selector: super::ProgramPointSelector,
        operand: Box<SurfaceTerm>,
    },
    /// A term elaboration has not typed yet; lowering reads it the old way,
    /// as the surrounding typed node says.
    Untyped(SyntaxTerm),
    /// A term elaboration refused, with the reason; lowering reports it
    /// where it reaches the term.
    Refused { message: String },
}

/// An arm of a typed `match`: the variant it matches, the names it binds
/// to the variant's fields, and its body.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct SurfaceMatchArm {
    pub(crate) variant: String,
    pub(crate) bindings: Vec<super::binders::SurfaceBinder>,
    pub(crate) body: SurfaceTerm,
}

/// A constructor's C-valued field, at its field's type.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum SurfaceProgramField {
    /// A value elaboration fixed: the null pointer constant at a pointer
    /// field's type, or an integer constant at an integer field's.
    Value(crate::kernel::ProgramValue),
    /// A native operand, converted to the field's type as `conversion`
    /// says.
    Native {
        term: SurfaceTerm,
        conversion: FieldConversion,
    },
}

/// How a native operand becomes a value of its field's type.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum FieldConversion {
    /// The operand already has the field's type.
    None,
    /// A pointer coerced to the field's untyped pointer type.
    Coerce(super::ProgramType),
    /// An integer of another type widened to the field's.
    Widen(super::ProgramType),
}

/// A constructor's field, by the kind its type's definition gives it.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum SurfaceField {
    Integer(SurfaceTerm),
    /// An algebraic field, or one of a type parameter.
    Algebraic(SurfaceTerm),
    /// A C-valued field, read at its field type.
    Program(SurfaceProgramField),
}

/// The value a `let` claimed as a proposition binds.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum SurfaceLetValue {
    Integer(SurfaceTerm),
    /// An algebraic value, elaborated as an algebraic term.
    Algebraic(SurfaceTerm),
    /// A native value, at the type the `let` declares when it declares one.
    Native {
        term: SurfaceTerm,
        click_type: Option<super::ClickType>,
    },
}

/// An array reference: a pointer read through, element by element, at
/// `element_type`, which elaboration chose.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct SurfaceArrayRef {
    pub(crate) form: SurfaceArrayRefForm,
    pub(crate) element_type: super::ProgramType,
}

/// How an array reference reaches its pointer.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum SurfaceArrayRefForm {
    /// A name, read where it is bound.
    Name(String),
    /// `old(array)`: the array as it is at the function's entry.
    Old(Box<SurfaceArrayRef>),
    /// `at(selector, array)`: the array as it is at the state `selector`
    /// names.
    At {
        selector: super::ProgramPointSelector,
        array: Box<SurfaceArrayRef>,
    },
    /// `array + offset`, or `array - offset` when `backward`: the array
    /// moved by whole elements.
    Step {
        array: Box<SurfaceArrayRef>,
        offset: SurfaceTerm,
        backward: bool,
    },
    /// Any other pointer, read in the current state.
    Pointer(SurfaceTerm),
}

/// The function pointer a contract predicate is applied to.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum SurfaceContractFunction {
    /// A written function, resolved to its execution's address at the
    /// contract's signature type.
    Address(crate::kernel::ProgramValue),
    /// Any other native function pointer.
    Native(SurfaceTerm),
}

/// A resource subject, as lowering reads it.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum SurfaceResource {
    /// `at(selector, resource)`: the resource read at the state `selector`
    /// names, elaborated in that point's scope.
    At {
        selector: super::ProgramPointSelector,
        resource: Box<SurfaceResource>,
    },
    Star(Box<SurfaceResource>, Box<SurfaceResource>),
    Emp,
    /// A held resource instance, read at the state lowering is in, or at
    /// the recorded state `at` names.
    Instance {
        name: String,
        identity: crate::kernel::InstanceId,
        at: Option<super::ProgramPointSelector>,
    },
    Footprint(super::CodeRegionRef),
    Parameter {
        name: String,
        index: usize,
    },
    Captured {
        value: crate::kernel::Resource,
    },
    /// A pointer range of native terms, `element_width` bytes an element,
    /// from `start` to `end`, or the one cell at `start`.
    SavedMemory {
        base: SurfaceTerm,
        start: SurfaceTerm,
        end: Option<SurfaceTerm>,
        element_width: u32,
    },
    /// A contract segment as the front end resolved it, at the element
    /// width its declared base gives it.
    Memory {
        segment: Box<super::ContractSegment>,
        element_width: u32,
    },
    /// A declared resource applied to native arguments.
    Declared {
        kind: super::ResourceKind,
        name: String,
        arguments: Vec<SurfaceTerm>,
    },
}

/// An argument of a Click function application, by its parameter's type.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum SurfaceArgument {
    /// An argument at an Integer parameter.
    Integer(SurfaceTerm),
    /// An argument at an algebraic parameter.
    Algebraic(SurfaceTerm),
    /// A native argument at a C-valued parameter that is no array
    /// reference, which lowering converts to the parameter's type.
    Native(SurfaceTerm),
    /// The C null pointer constant at a pointer-typed parameter.
    NullPointer,
    /// An array reference at an array-reference parameter, viewed as an
    /// array of `view` when its elements are of the other signedness.
    ArrayRef {
        array: SurfaceArrayRef,
        view: Option<super::ProgramType>,
    },
    /// An argument at a parameter of another type, which lowering reads at
    /// that type.
    Untyped(SyntaxTerm),
}

/// The array an element is read from: a C name, read here or at a state.
/// The values a range fold's index ranges over.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RangeFoldIndex {
    Integer,
    Int32,
    UInt64,
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum SurfaceArray {
    Name(String),
    /// `old(array)`: the array as it is at the function's entry.
    Old(Box<SurfaceArray>),
    /// `at(selector, array)`: the array as it is at the state `selector`
    /// names.
    At {
        selector: super::ProgramPointSelector,
        array: Box<SurfaceArray>,
    },
    /// `array + elements`, or `array - elements` when `backward`: the
    /// array moved by whole elements, read where `array` is.
    Step {
        array: Box<SurfaceArray>,
        elements: Box<SurfaceTerm>,
        backward: bool,
    },
    /// A pointer-valued native term, read at the current state.
    Pointer(Box<SurfaceTerm>),
}

impl SurfaceTerm {
    /// The Syntax of a term not yet typed. Only Integer and native
    /// comparisons' operands have typed forms so far, so every other
    /// comparison's operands are `Untyped`.
    pub(crate) fn untyped_syntax(&self) -> &SyntaxTerm {
        match self {
            Self::Untyped(term) => term,
            typed => unreachable!("only Integer and native operands are typed so far: {typed:?}"),
        }
    }
}

/// The Syntax a Surface proposition keeps of a construct: borrowed from
/// the clause as written, or owned when lowering builds the proposition
/// itself, as an inlined `Prop` body.
pub(crate) type SyntaxRef<'s> = std::borrow::Cow<'s, super::SyntaxProposition>;

/// A typed Surface proposition.
///
/// Constructs not yet moved to Surface are carried as `Untyped`, the Syntax
/// they were elaborated from, which lowering reads the old way. That Syntax
/// is borrowed from a clause as written and owned for a proposition built
/// during elaboration (`into_owned`). It is transitional: once every
/// construct is typed, Surface owns all of its parts and the lifetime goes
/// away.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum SurfaceProposition<'s> {
    Comparison {
        kind: ComparisonKind,
        left: SurfaceTerm,
        operator: ComparisonOperator,
        right: SurfaceTerm,
    },
    And(Box<SurfaceProposition<'s>>, Box<SurfaceProposition<'s>>),
    Or(Box<SurfaceProposition<'s>>, Box<SurfaceProposition<'s>>),
    Implies(Box<SurfaceProposition<'s>>, Box<SurfaceProposition<'s>>),
    Not(Box<SurfaceProposition<'s>>),
    /// `forall` or `exists` over `name` at its declared type, with the body
    /// elaborated where `name` has that type. `syntax` is the quantifier as
    /// written, which lowering reads until it lowers the Surface body.
    Quantified {
        quantifier: Quantifier,
        name: super::binders::SurfaceBinder,
        click_type: super::ClickType,
        body: Box<SurfaceProposition<'s>>,
        syntax: SyntaxRef<'s>,
    },
    /// A written `true` or `false` claimed as a proposition.
    Truth(bool),
    /// `let name = value in body` claimed as a proposition: the body,
    /// elaborated with `name` at the value's type, read with `name` bound
    /// to the value.
    Let {
        name: super::binders::SurfaceBinder,
        value: SurfaceLetValue,
        body: Box<SurfaceProposition<'static>>,
    },
    /// `defined(operand)` of a native operand: its operations are defined,
    /// the operand elaborated as a native comparison's operand is.
    Defined {
        operand: SurfaceTerm,
    },
    /// A floating-point classification of a native operand, such as
    /// `isnan(x)`.
    FloatClassification {
        operand: SurfaceTerm,
        classification: crate::kernel::FloatClassification,
    },
    /// `is_a<class>(pointer)` of a native pointer: the type evidence a
    /// typed call's domain records.
    IsA {
        class: crate::kernel::effective_type::CAccessClass,
        pointer: SurfaceTerm,
    },
    /// A termination atom inside a `termination by` proof, resolved to the
    /// predicate it names.
    TerminationAtom {
        predicate: String,
    },
    /// The contract predicate `name` applied to a function pointer and its
    /// value parameters' native arguments.
    ContractPredicate {
        predicate: String,
        function: SurfaceContractFunction,
        values: Vec<SurfaceTerm>,
    },
    /// A user predicate whose parameters are all C values, instantiated for
    /// its arguments: each an array reference, viewed as the parameter's
    /// own elements when its elements are of the other signedness, or a
    /// native value.
    UserPredicate {
        definition: Box<super::PredicateDefinition>,
        arguments: Vec<SurfaceArgument>,
    },
    /// A user predicate with an algebraic parameter, which lowering inlines:
    /// its definition instantiated for its arguments, each an algebraic
    /// value, an array reference or a native value, and its body elaborated
    /// in the scope of its parameters at their declared types.
    InlinedPredicate {
        definition: Box<super::PredicateDefinition>,
        arguments: Vec<SurfaceArgument>,
        body: Box<SurfaceProposition<'static>>,
    },
    /// `loadable(segment)`: the segment as the front end resolved it, at the
    /// element width its declared base gives it.
    Loadable {
        segment: Box<super::ContractSegment>,
        element_width: u32,
    },
    /// A clause elaboration refuses, with the reason it gives: lowering
    /// reports it instead of lowering the clause.
    Refused {
        message: String,
    },
    /// `held(mutex)` of a native mutex pointer.
    MutexHeld {
        mutex: SurfaceTerm,
    },
    /// `little_endian()`.
    LittleEndian,
    /// `same_allocation(left, right)` of two native pointers.
    SameAllocation {
        left: SurfaceTerm,
        right: SurfaceTerm,
    },
    /// `separate(left, right)` of two resources.
    Separate {
        left: SurfaceResource,
        right: SurfaceResource,
    },
    /// `contains(parent, child)` of two resources.
    Contains {
        parent: SurfaceResource,
        child: SurfaceResource,
    },
    /// `viewable(resource)` at the current point.
    ResourceViewable {
        resource: SurfaceResource,
    },
    /// A range form over `item`, which ranges over `item_type`, the type
    /// elaboration gives the range from its endpoints, with the body
    /// elaborated where `item` has that type. `syntax` is the range as
    /// written, which lowering reads until it lowers the Surface body.
    Range {
        quantifier: Quantifier,
        item: super::binders::SurfaceBinder,
        item_type: super::ProgramType,
        /// The range's endpoints, native terms.
        start: SurfaceTerm,
        end: SurfaceTerm,
        body: Box<SurfaceProposition<'s>>,
        syntax: SyntaxRef<'s>,
    },
    /// `at(selector, body)`: the body read at the state `selector` names,
    /// elaborated in that point's scope. `syntax` is the form as written: a
    /// written `at(p, P)`, or the value `at(p, v)` claimed as a
    /// proposition.
    At {
        selector: super::ProgramPointSelector,
        body: Box<SurfaceProposition<'s>>,
        syntax: SyntaxRef<'s>,
    },
    Untyped(SyntaxRef<'s>),
}

/// Whether a binder form states its body for every value or for some value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Quantifier {
    All,
    Some,
}

impl<'s> SurfaceProposition<'s> {
    /// This proposition owning the Syntax it keeps, so it outlives the
    /// Syntax it was elaborated from: what elaboration gives a proposition
    /// built while elaborating, as an inlined `Prop` body, which no written
    /// clause holds. Only such built propositions take this; one elaborated
    /// from a written clause keeps borrowing it. Iterative, so a long chain
    /// needs no deep stack.
    pub(crate) fn into_owned(self) -> SurfaceProposition<'static> {
        enum Frame<'s> {
            Visit(SurfaceProposition<'s>),
            BuildAnd,
            BuildOr,
            BuildImplies,
            BuildNot,
            BuildQuantified {
                quantifier: Quantifier,
                name: super::binders::SurfaceBinder,
                click_type: super::ClickType,
                syntax: super::SyntaxProposition,
            },
            BuildRange {
                quantifier: Quantifier,
                item: super::binders::SurfaceBinder,
                item_type: super::ProgramType,
                start: SurfaceTerm,
                end: SurfaceTerm,
                syntax: super::SyntaxProposition,
            },
            BuildAt {
                selector: super::ProgramPointSelector,
                syntax: super::SyntaxProposition,
            },
        }
        let owned = |syntax: SyntaxRef<'s>| -> SyntaxRef<'static> {
            std::borrow::Cow::Owned(syntax.into_owned())
        };
        let mut frames = vec![Frame::Visit(self)];
        let mut built: Vec<SurfaceProposition<'static>> = Vec::new();
        while let Some(frame) = frames.pop() {
            match frame {
                Frame::Visit(SurfaceProposition::And(left, right)) => {
                    frames.extend([Frame::BuildAnd, Frame::Visit(*right), Frame::Visit(*left)]);
                }
                Frame::Visit(SurfaceProposition::Or(left, right)) => {
                    frames.extend([Frame::BuildOr, Frame::Visit(*right), Frame::Visit(*left)]);
                }
                Frame::Visit(SurfaceProposition::Implies(left, right)) => {
                    frames.extend([
                        Frame::BuildImplies,
                        Frame::Visit(*right),
                        Frame::Visit(*left),
                    ]);
                }
                Frame::Visit(SurfaceProposition::Not(body)) => {
                    frames.extend([Frame::BuildNot, Frame::Visit(*body)]);
                }
                Frame::Visit(SurfaceProposition::Quantified {
                    quantifier,
                    name,
                    click_type,
                    body,
                    syntax,
                }) => frames.extend([
                    Frame::BuildQuantified {
                        quantifier,
                        name,
                        click_type,
                        syntax: syntax.into_owned(),
                    },
                    Frame::Visit(*body),
                ]),
                Frame::Visit(SurfaceProposition::Range {
                    quantifier,
                    item,
                    item_type,
                    start,
                    end,
                    body,
                    syntax,
                }) => frames.extend([
                    Frame::BuildRange {
                        quantifier,
                        item,
                        item_type,
                        start,
                        end,
                        syntax: syntax.into_owned(),
                    },
                    Frame::Visit(*body),
                ]),
                Frame::Visit(SurfaceProposition::At {
                    selector,
                    body,
                    syntax,
                }) => frames.extend([
                    Frame::BuildAt {
                        selector,
                        syntax: syntax.into_owned(),
                    },
                    Frame::Visit(*body),
                ]),
                Frame::Visit(SurfaceProposition::Untyped(syntax)) => {
                    built.push(SurfaceProposition::Untyped(owned(syntax)));
                }
                Frame::Visit(SurfaceProposition::Comparison {
                    kind,
                    left,
                    operator,
                    right,
                }) => built.push(SurfaceProposition::Comparison {
                    kind,
                    left,
                    operator,
                    right,
                }),
                Frame::Visit(SurfaceProposition::Truth(value)) => {
                    built.push(SurfaceProposition::Truth(value));
                }
                Frame::Visit(SurfaceProposition::Let { name, value, body }) => {
                    built.push(SurfaceProposition::Let { name, value, body });
                }
                Frame::Visit(SurfaceProposition::Defined { operand }) => {
                    built.push(SurfaceProposition::Defined { operand });
                }
                Frame::Visit(SurfaceProposition::FloatClassification {
                    operand,
                    classification,
                }) => {
                    built.push(SurfaceProposition::FloatClassification {
                        operand,
                        classification,
                    });
                }
                Frame::Visit(SurfaceProposition::IsA { class, pointer }) => {
                    built.push(SurfaceProposition::IsA { class, pointer });
                }
                Frame::Visit(SurfaceProposition::MutexHeld { mutex }) => {
                    built.push(SurfaceProposition::MutexHeld { mutex });
                }
                Frame::Visit(SurfaceProposition::TerminationAtom { predicate }) => {
                    built.push(SurfaceProposition::TerminationAtom { predicate });
                }
                Frame::Visit(SurfaceProposition::ContractPredicate {
                    predicate,
                    function,
                    values,
                }) => {
                    built.push(SurfaceProposition::ContractPredicate {
                        predicate,
                        function,
                        values,
                    });
                }
                Frame::Visit(SurfaceProposition::UserPredicate {
                    definition,
                    arguments,
                }) => {
                    built.push(SurfaceProposition::UserPredicate {
                        definition,
                        arguments,
                    });
                }
                Frame::Visit(SurfaceProposition::InlinedPredicate {
                    definition,
                    arguments,
                    body,
                }) => {
                    built.push(SurfaceProposition::InlinedPredicate {
                        definition,
                        arguments,
                        body,
                    });
                }
                Frame::Visit(SurfaceProposition::Loadable {
                    segment,
                    element_width,
                }) => {
                    built.push(SurfaceProposition::Loadable {
                        segment,
                        element_width,
                    });
                }
                Frame::Visit(SurfaceProposition::Refused { message }) => {
                    built.push(SurfaceProposition::Refused { message });
                }
                Frame::Visit(SurfaceProposition::LittleEndian) => {
                    built.push(SurfaceProposition::LittleEndian);
                }
                Frame::Visit(SurfaceProposition::SameAllocation { left, right }) => {
                    built.push(SurfaceProposition::SameAllocation { left, right });
                }
                Frame::Visit(SurfaceProposition::Separate { left, right }) => {
                    built.push(SurfaceProposition::Separate { left, right });
                }
                Frame::Visit(SurfaceProposition::Contains { parent, child }) => {
                    built.push(SurfaceProposition::Contains { parent, child });
                }
                Frame::Visit(SurfaceProposition::ResourceViewable { resource }) => {
                    built.push(SurfaceProposition::ResourceViewable { resource });
                }
                Frame::BuildNot => {
                    let body = built.pop().expect("owned negation body");
                    built.push(SurfaceProposition::Not(Box::new(body)));
                }
                Frame::BuildQuantified {
                    quantifier,
                    name,
                    click_type,
                    syntax,
                } => {
                    let body = Box::new(built.pop().expect("owned quantifier body"));
                    built.push(SurfaceProposition::Quantified {
                        quantifier,
                        name,
                        click_type,
                        body,
                        syntax: std::borrow::Cow::Owned(syntax),
                    });
                }
                Frame::BuildRange {
                    quantifier,
                    item,
                    item_type,
                    start,
                    end,
                    syntax,
                } => {
                    let body = Box::new(built.pop().expect("owned range body"));
                    built.push(SurfaceProposition::Range {
                        quantifier,
                        item,
                        item_type,
                        start,
                        end,
                        body,
                        syntax: std::borrow::Cow::Owned(syntax),
                    });
                }
                Frame::BuildAt { selector, syntax } => {
                    let body = Box::new(built.pop().expect("owned at body"));
                    built.push(SurfaceProposition::At {
                        selector,
                        body,
                        syntax: std::borrow::Cow::Owned(syntax),
                    });
                }
                frame => {
                    let right = Box::new(built.pop().expect("owned right operand"));
                    let left = Box::new(built.pop().expect("owned left operand"));
                    built.push(match frame {
                        Frame::BuildAnd => SurfaceProposition::And(left, right),
                        Frame::BuildOr => SurfaceProposition::Or(left, right),
                        _ => SurfaceProposition::Implies(left, right),
                    });
                }
            }
        }
        built.pop().expect("an owned proposition has one root")
    }

    /// Debug builds: whether this proposition, elaborated from
    /// declarations, refines `lowering_context`, its elaboration in the
    /// lowering context: equal, except that where the lowering context
    /// leaves a proposition or a comparison operand `Untyped`, because it
    /// knows less than the declarations do, this one may type it. Where
    /// both type a construct they must agree. Iterative, so a long chain
    /// needs no deep stack.
    #[cfg(debug_assertions)]
    pub(crate) fn refines(&self, lowering_context: &SurfaceProposition<'_>) -> bool {
        let mut pending = vec![(self, lowering_context)];
        let mut terms: Vec<(&SurfaceTerm, &SurfaceTerm)> = Vec::new();
        let mut renaming = BinderRenaming::default();
        loop {
            if let Some((stored, context)) = terms.pop() {
                if !refines_term(stored, context, &mut renaming, &mut terms, &mut pending) {
                    return false;
                }
                continue;
            }
            let Some((stored, context)) = pending.pop() else {
                return true;
            };
            match (stored, context) {
                (_, SurfaceProposition::Untyped(_)) => {}
                // Both elaborations refuse the clause for the same reason.
                (
                    SurfaceProposition::Refused { message },
                    SurfaceProposition::Refused {
                        message: context_message,
                    },
                ) if message == context_message => {}
                (SurfaceProposition::And(a, b), SurfaceProposition::And(c, d))
                | (SurfaceProposition::Or(a, b), SurfaceProposition::Or(c, d))
                | (SurfaceProposition::Implies(a, b), SurfaceProposition::Implies(c, d)) => {
                    pending.push((a, c));
                    pending.push((b, d));
                }
                (SurfaceProposition::Not(a), SurfaceProposition::Not(c)) => pending.push((a, c)),
                (
                    SurfaceProposition::Comparison {
                        kind,
                        left,
                        operator,
                        right,
                    },
                    SurfaceProposition::Comparison {
                        kind: context_kind,
                        left: context_left,
                        operator: context_operator,
                        right: context_right,
                    },
                ) => {
                    if kind != context_kind || operator != context_operator {
                        return false;
                    }
                    terms.push((left, context_left));
                    terms.push((right, context_right));
                }
                (
                    SurfaceProposition::Quantified {
                        quantifier,
                        name,
                        click_type,
                        body,
                        ..
                    },
                    SurfaceProposition::Quantified {
                        quantifier: context_quantifier,
                        name: context_name,
                        click_type: context_click_type,
                        body: context_body,
                        ..
                    },
                ) if quantifier == context_quantifier
                    && renaming.binders(name, context_name)
                    && click_type == context_click_type =>
                {
                    pending.push((body, context_body));
                }
                (
                    SurfaceProposition::Range {
                        quantifier,
                        item,
                        item_type,
                        start,
                        end,
                        body,
                        ..
                    },
                    SurfaceProposition::Range {
                        quantifier: context_quantifier,
                        item: context_item,
                        item_type: context_item_type,
                        start: context_start,
                        end: context_end,
                        body: context_body,
                        ..
                    },
                ) if quantifier == context_quantifier
                    && renaming.binders(item, context_item)
                    && item_type == context_item_type =>
                {
                    terms.push((start, context_start));
                    terms.push((end, context_end));
                    pending.push((body, context_body));
                }
                (
                    SurfaceProposition::At { selector, body, .. },
                    SurfaceProposition::At {
                        selector: context_selector,
                        body: context_body,
                        ..
                    },
                ) if selector == context_selector => pending.push((body, context_body)),
                (
                    SurfaceProposition::Defined { operand },
                    SurfaceProposition::Defined {
                        operand: context_operand,
                    },
                ) => terms.push((operand, context_operand)),
                (
                    SurfaceProposition::FloatClassification {
                        operand,
                        classification,
                    },
                    SurfaceProposition::FloatClassification {
                        operand: context_operand,
                        classification: context_classification,
                    },
                ) if classification == context_classification => {
                    terms.push((operand, context_operand));
                }
                (
                    SurfaceProposition::IsA { class, pointer },
                    SurfaceProposition::IsA {
                        class: context_class,
                        pointer: context_pointer,
                    },
                ) if class == context_class => terms.push((pointer, context_pointer)),
                (
                    SurfaceProposition::Separate { left, right },
                    SurfaceProposition::Separate {
                        left: context_left,
                        right: context_right,
                    },
                )
                | (
                    SurfaceProposition::Contains {
                        parent: left,
                        child: right,
                    },
                    SurfaceProposition::Contains {
                        parent: context_left,
                        child: context_right,
                    },
                ) => {
                    if !resource_refines(left, context_left, &mut terms)
                        || !resource_refines(right, context_right, &mut terms)
                    {
                        return false;
                    }
                }
                (
                    SurfaceProposition::MutexHeld { mutex },
                    SurfaceProposition::MutexHeld {
                        mutex: context_mutex,
                    },
                ) => terms.push((mutex, context_mutex)),
                (
                    SurfaceProposition::ContractPredicate {
                        predicate,
                        function,
                        values,
                    },
                    SurfaceProposition::ContractPredicate {
                        predicate: context_predicate,
                        function: context_function,
                        values: context_values,
                    },
                ) if predicate == context_predicate && values.len() == context_values.len() => {
                    match (function, context_function) {
                        (
                            SurfaceContractFunction::Native(function),
                            SurfaceContractFunction::Native(context_function),
                        ) => terms.push((function, context_function)),
                        (function, context_function) if function == context_function => {}
                        _ => return false,
                    }
                    terms.extend(values.iter().zip(context_values));
                }
                (
                    SurfaceProposition::UserPredicate {
                        definition,
                        arguments,
                    },
                    SurfaceProposition::UserPredicate {
                        definition: context_definition,
                        arguments: context_arguments,
                    },
                ) if definition == context_definition => {
                    if !arguments_refine(arguments, context_arguments, &mut terms) {
                        return false;
                    }
                }
                (
                    SurfaceProposition::SameAllocation { left, right },
                    SurfaceProposition::SameAllocation {
                        left: context_left,
                        right: context_right,
                    },
                ) => {
                    terms.push((left, context_left));
                    terms.push((right, context_right));
                }
                (
                    SurfaceProposition::ResourceViewable { resource },
                    SurfaceProposition::ResourceViewable {
                        resource: context_resource,
                    },
                ) => {
                    if !resource_refines(resource, context_resource, &mut terms) {
                        return false;
                    }
                }
                (
                    SurfaceProposition::InlinedPredicate {
                        definition,
                        arguments,
                        body,
                    },
                    SurfaceProposition::InlinedPredicate {
                        definition: context_definition,
                        arguments: context_arguments,
                        body: context_body,
                    },
                ) if definition == context_definition => {
                    if !arguments_refine(arguments, context_arguments, &mut terms) {
                        return false;
                    }
                    pending.push((body, context_body));
                }
                (
                    SurfaceProposition::Let { name, value, body },
                    SurfaceProposition::Let {
                        name: context_name,
                        value: context_value,
                        body: context_body,
                    },
                ) if renaming.binders(name, context_name) => {
                    if !let_value_refines(value, context_value, &mut terms) {
                        return false;
                    }
                    pending.push((body, context_body));
                }
                (stored, context) => {
                    if stored != context {
                        return false;
                    }
                }
            }
        }
    }

    /// This proposition with each binder form read as written, as the
    /// connective-only elaboration (`elaborate_proposition`) leaves it.
    /// Iterative, so a long chain needs no deep stack.
    #[cfg(debug_assertions)]
    pub(crate) fn with_binder_forms_as_written(&self) -> SurfaceProposition<'s> {
        enum Frame<'a, 's> {
            Visit(&'a SurfaceProposition<'s>),
            BuildAnd,
            BuildOr,
            BuildImplies,
            BuildNot,
        }
        let mut frames = vec![Frame::Visit(self)];
        let mut built = Vec::new();
        while let Some(frame) = frames.pop() {
            match frame {
                Frame::Visit(SurfaceProposition::And(left, right)) => {
                    frames.extend([Frame::BuildAnd, Frame::Visit(right), Frame::Visit(left)]);
                }
                Frame::Visit(SurfaceProposition::Or(left, right)) => {
                    frames.extend([Frame::BuildOr, Frame::Visit(right), Frame::Visit(left)]);
                }
                Frame::Visit(SurfaceProposition::Implies(left, right)) => {
                    frames.extend([Frame::BuildImplies, Frame::Visit(right), Frame::Visit(left)]);
                }
                Frame::Visit(SurfaceProposition::Not(body)) => {
                    frames.extend([Frame::BuildNot, Frame::Visit(body)]);
                }
                // A written `at(p, P)` is a binder form; an `at` a value
                // reads is elaborated where `elaborate_proposition` reaches
                // it, so it stays.
                Frame::Visit(
                    SurfaceProposition::Quantified { syntax, .. }
                    | SurfaceProposition::Range { syntax, .. },
                ) => built.push(SurfaceProposition::Untyped(syntax.clone())),
                Frame::Visit(SurfaceProposition::At { syntax, .. })
                    if matches!(&**syntax, super::SyntaxProposition::At { .. }) =>
                {
                    built.push(SurfaceProposition::Untyped(syntax.clone()))
                }
                Frame::Visit(other) => built.push(other.clone()),
                Frame::BuildNot => {
                    let body = built.pop().expect("negation body");
                    built.push(SurfaceProposition::Not(Box::new(body)));
                }
                frame => {
                    let right = Box::new(built.pop().expect("right operand"));
                    let left = Box::new(built.pop().expect("left operand"));
                    built.push(match frame {
                        Frame::BuildAnd => SurfaceProposition::And(left, right),
                        Frame::BuildOr => SurfaceProposition::Or(left, right),
                        _ => SurfaceProposition::Implies(left, right),
                    });
                }
            }
        }
        built.pop().expect("one root")
    }
}

/// Elaborate a proposition's connective structure: `&&`, `||`, `implies` and
/// `!` become Surface connectives, and every other construct is carried as
/// `Untyped`. No connective needs a type, so this reads nothing but the
/// proposition. Iterative, so a long chain needs no deep stack.
pub(crate) fn elaborate_connectives(
    proposition: &super::SyntaxProposition,
) -> SurfaceProposition<'_> {
    use super::SyntaxProposition as Syntax;
    enum Frame<'s> {
        Visit(&'s Syntax),
        BuildAnd,
        BuildOr,
        BuildImplies,
        BuildNot,
    }
    let mut frames = vec![Frame::Visit(proposition)];
    let mut built = Vec::new();
    while let Some(frame) = frames.pop() {
        match frame {
            Frame::Visit(Syntax::And(left, right)) => {
                frames.extend([Frame::BuildAnd, Frame::Visit(right), Frame::Visit(left)]);
            }
            Frame::Visit(Syntax::Or(left, right)) => {
                frames.extend([Frame::BuildOr, Frame::Visit(right), Frame::Visit(left)]);
            }
            Frame::Visit(Syntax::Implies(left, right)) => {
                frames.extend([Frame::BuildImplies, Frame::Visit(right), Frame::Visit(left)]);
            }
            Frame::Visit(Syntax::Not(body)) => {
                frames.extend([Frame::BuildNot, Frame::Visit(body)]);
            }
            Frame::Visit(other) => built.push(SurfaceProposition::Untyped(
                std::borrow::Cow::Borrowed(other),
            )),
            Frame::BuildNot => {
                let body = built.pop().expect("elaborated negation body");
                built.push(SurfaceProposition::Not(Box::new(body)));
            }
            frame => {
                let right = Box::new(built.pop().expect("elaborated right operand"));
                let left = Box::new(built.pop().expect("elaborated left operand"));
                built.push(match frame {
                    Frame::BuildAnd => SurfaceProposition::And(left, right),
                    Frame::BuildOr => SurfaceProposition::Or(left, right),
                    _ => SurfaceProposition::Implies(left, right),
                });
            }
        }
    }
    built.pop().expect("elaborated proposition has one root")
}

/// Whether a term is an Integer by its own spelling, whatever its context:
/// an explicit `(.. : Integer)`, a `to_integer(..)` or a named truncation, a
/// call to a function returning Integer, or arithmetic, a negation or a state
/// of such a term.
///
/// Elaboration's type synthesis (`contract_expression_click_type_in_scope`)
/// gives Integer for every such term; it may give Integer for more, such as a
/// name bound to an Integer. Printing uses only this test, so a comparison it
/// prints without an Integer marking reads back as Integer exactly when
/// elaboration would say so from the spelling alone.
pub(crate) fn spells_integer(term: &SyntaxTerm, returns_integer: &dyn Fn(&str) -> bool) -> bool {
    let mut pending = vec![term];
    while let Some(term) = pending.pop() {
        match term {
            SyntaxTerm::IntegerContext(_) => return true,
            SyntaxTerm::Call { name, .. }
                if name == "to_integer"
                    || super::integer_truncation::is_integer_truncation(name)
                    || returns_integer(name) =>
            {
                return true;
            }
            SyntaxTerm::Negate(inner)
            | SyntaxTerm::Old(inner)
            | SyntaxTerm::Exact(inner)
            | SyntaxTerm::At {
                expression: inner, ..
            } => pending.push(inner),
            SyntaxTerm::Add(left, right)
            | SyntaxTerm::Subtract(left, right)
            | SyntaxTerm::Multiply(left, right) => {
                pending.push(left);
                pending.push(right);
            }
            _ => {}
        }
    }
    false
}

/// The Syntax that prints a Surface comparison: its operands as written,
/// with an Integer marking on the left exactly when the kind is Integer and
/// neither operand spells an Integer (`spells_integer`), so that elaborating
/// the printed form gives the same kind back.
pub(crate) fn print_comparison(
    kind: ComparisonKind,
    left: SyntaxTerm,
    operator: ComparisonOperator,
    right: SyntaxTerm,
    returns_integer: &dyn Fn(&str) -> bool,
) -> super::SyntaxProposition {
    let left = if kind == ComparisonKind::Integer
        && !spells_integer(&left, returns_integer)
        && !spells_integer(&right, returns_integer)
    {
        SyntaxTerm::IntegerContext(Box::new(left))
    } else {
        left
    };
    super::SyntaxProposition::Comparison {
        left,
        operator,
        right,
    }
}

/// Whether a stored array reference refines the lowering context's: the
/// same form and element type, its terms queued on `terms`.
/// Whether an array read refines its context's, pairing the native terms
/// it holds.
fn surface_array_refines<'a>(
    stored: &'a SurfaceArray,
    context: &'a SurfaceArray,
    terms: &mut Vec<(&'a SurfaceTerm, &'a SurfaceTerm)>,
) -> bool {
    match (stored, context) {
        (SurfaceArray::Name(name), SurfaceArray::Name(context)) => name == context,
        (SurfaceArray::Old(array), SurfaceArray::Old(context)) => {
            surface_array_refines(array, context, terms)
        }
        (
            SurfaceArray::At { selector, array },
            SurfaceArray::At {
                selector: context_selector,
                array: context_array,
            },
        ) => selector == context_selector && surface_array_refines(array, context_array, terms),
        (
            SurfaceArray::Step {
                array,
                elements,
                backward,
            },
            SurfaceArray::Step {
                array: context_array,
                elements: context_elements,
                backward: context_backward,
            },
        ) if backward == context_backward => {
            terms.push((elements, context_elements));
            surface_array_refines(array, context_array, terms)
        }
        (SurfaceArray::Pointer(pointer), SurfaceArray::Pointer(context)) => {
            terms.push((pointer, context));
            true
        }
        _ => false,
    }
}

/// Whether each of an application's elaborated arguments refines its
/// context's, pairing the terms they hold.
fn arguments_refine<'a>(
    arguments: &'a [SurfaceArgument],
    context_arguments: &'a [SurfaceArgument],
    terms: &mut Vec<(&'a SurfaceTerm, &'a SurfaceTerm)>,
) -> bool {
    arguments.len() == context_arguments.len()
        && arguments
            .iter()
            .zip(context_arguments)
            .all(
                |(argument, context_argument)| match (argument, context_argument) {
                    (_, SurfaceArgument::Untyped(_)) => true,
                    (SurfaceArgument::Integer(argument), SurfaceArgument::Integer(context))
                    | (SurfaceArgument::Algebraic(argument), SurfaceArgument::Algebraic(context))
                    | (SurfaceArgument::Native(argument), SurfaceArgument::Native(context)) => {
                        terms.push((argument, context));
                        true
                    }
                    (SurfaceArgument::NullPointer, SurfaceArgument::NullPointer) => true,
                    (
                        SurfaceArgument::ArrayRef { array, view },
                        SurfaceArgument::ArrayRef {
                            array: context_array,
                            view: context_view,
                        },
                    ) => view == context_view && array_ref_refines(array, context_array, terms),
                    _ => false,
                },
            )
}

fn array_ref_refines<'a>(
    stored: &'a SurfaceArrayRef,
    context: &'a SurfaceArrayRef,
    terms: &mut Vec<(&'a SurfaceTerm, &'a SurfaceTerm)>,
) -> bool {
    let mut pending = vec![(stored, context)];
    while let Some((stored, context)) = pending.pop() {
        if stored.element_type != context.element_type {
            return false;
        }
        match (&stored.form, &context.form) {
            (SurfaceArrayRefForm::Name(name), SurfaceArrayRefForm::Name(context_name))
                if name == context_name => {}
            (SurfaceArrayRefForm::Old(array), SurfaceArrayRefForm::Old(context_array)) => {
                pending.push((array, context_array));
            }
            (
                SurfaceArrayRefForm::At { selector, array },
                SurfaceArrayRefForm::At {
                    selector: context_selector,
                    array: context_array,
                },
            ) if selector == context_selector => pending.push((array, context_array)),
            (
                SurfaceArrayRefForm::Step {
                    array,
                    offset,
                    backward,
                },
                SurfaceArrayRefForm::Step {
                    array: context_array,
                    offset: context_offset,
                    backward: context_backward,
                },
            ) if backward == context_backward => {
                pending.push((array, context_array));
                terms.push((offset, context_offset));
            }
            (
                SurfaceArrayRefForm::Pointer(pointer),
                SurfaceArrayRefForm::Pointer(context_pointer),
            ) => {
                terms.push((pointer, context_pointer));
            }
            _ => return false,
        }
    }
    true
}

/// Whether a stored resource refines the lowering context's: the same form
/// with the same non-term parts, its terms queued on `terms`.
fn resource_refines<'a>(
    stored: &'a SurfaceResource,
    context: &'a SurfaceResource,
    terms: &mut Vec<(&'a SurfaceTerm, &'a SurfaceTerm)>,
) -> bool {
    let mut pending = vec![(stored, context)];
    while let Some((stored, context)) = pending.pop() {
        match (stored, context) {
            (
                SurfaceResource::At { selector, resource },
                SurfaceResource::At {
                    selector: context_selector,
                    resource: context_resource,
                },
            ) if selector == context_selector => pending.push((resource, context_resource)),
            (SurfaceResource::Star(left, right), SurfaceResource::Star(c_left, c_right)) => {
                pending.push((left, c_left));
                pending.push((right, c_right));
            }
            (
                SurfaceResource::SavedMemory {
                    base,
                    start,
                    end,
                    element_width,
                },
                SurfaceResource::SavedMemory {
                    base: context_base,
                    start: context_start,
                    end: context_end,
                    element_width: context_element_width,
                },
            ) if element_width == context_element_width
                && end.is_some() == context_end.is_some() =>
            {
                terms.push((base, context_base));
                terms.push((start, context_start));
                if let (Some(end), Some(context_end)) = (end, context_end) {
                    terms.push((end, context_end));
                }
            }
            (
                SurfaceResource::Declared {
                    kind,
                    name,
                    arguments,
                },
                SurfaceResource::Declared {
                    kind: context_kind,
                    name: context_name,
                    arguments: context_arguments,
                },
            ) if kind == context_kind
                && name == context_name
                && arguments.len() == context_arguments.len() =>
            {
                terms.extend(arguments.iter().zip(context_arguments));
            }
            (stored, context) => {
                if stored != context {
                    return false;
                }
            }
        }
    }
    true
}

/// Debug builds: the pairing between the generated binders of two
/// elaborations of one clause. Generated binders are drawn from a
/// process-wide counter, so the same declaration elaborated twice can carry
/// different identities. The first binder or reference that meets a pair of
/// identities pairs them; every later occurrence must follow that pairing in
/// both directions. Written names compare as written.
#[derive(Default)]
struct BinderRenaming {
    forward: std::collections::BTreeMap<
        crate::kernel::GeneratedBinderId,
        crate::kernel::GeneratedBinderId,
    >,
    backward: std::collections::BTreeMap<
        crate::kernel::GeneratedBinderId,
        crate::kernel::GeneratedBinderId,
    >,
    /// Whether some pair renames. Until one does, equal terms are equal up
    /// to the pairing: a binder's references are inside its body, which is
    /// compared after the binder pairs them.
    renames: bool,
}

impl BinderRenaming {
    fn ids(
        &mut self,
        stored: crate::kernel::GeneratedBinderId,
        context: crate::kernel::GeneratedBinderId,
    ) -> bool {
        match (self.forward.get(&stored), self.backward.get(&context)) {
            (Some(paired), _) => *paired == context,
            (None, Some(_)) => false,
            (None, None) => {
                self.forward.insert(stored, context);
                self.backward.insert(context, stored);
                self.renames |= stored != context;
                true
            }
        }
    }

    fn binders(
        &mut self,
        stored: &super::binders::SurfaceBinder,
        context: &super::binders::SurfaceBinder,
    ) -> bool {
        use super::binders::SurfaceBinder as B;
        match (stored, context) {
            (B::Generated(stored), B::Generated(context)) => self.ids(*stored, *context),
            (stored, context) => stored == context,
        }
    }

    fn binder_lists(
        &mut self,
        stored: &[super::binders::SurfaceBinder],
        context: &[super::binders::SurfaceBinder],
    ) -> bool {
        stored.len() == context.len()
            && stored
                .iter()
                .zip(context)
                .all(|(stored, context)| self.binders(stored, context))
    }
}

/// Whether a let's stored value refines the lowering context's: the same
/// kind, its terms queued on `terms`.
fn let_value_refines<'a>(
    stored: &'a SurfaceLetValue,
    context: &'a SurfaceLetValue,
    terms: &mut Vec<(&'a SurfaceTerm, &'a SurfaceTerm)>,
) -> bool {
    match (stored, context) {
        (SurfaceLetValue::Integer(stored), SurfaceLetValue::Integer(context))
        | (SurfaceLetValue::Algebraic(stored), SurfaceLetValue::Algebraic(context)) => {
            terms.push((stored, context));
            true
        }
        (
            SurfaceLetValue::Native { term, click_type },
            SurfaceLetValue::Native {
                term: context_term,
                click_type: context_click_type,
            },
        ) if click_type == context_click_type => {
            terms.push((term, context_term));
            true
        }
        (stored, context) => stored == context,
    }
}

/// Whether the stored term refines the lowering context's at this node:
/// the context leaves it `Untyped`, or both are the same form with the same
/// non-term parts. Its subterms are queued on `terms`, and its clauses on
/// `propositions`.
fn refines_term<'a, 'c>(
    stored: &'a SurfaceTerm,
    context: &'a SurfaceTerm,
    renaming: &mut BinderRenaming,
    terms: &mut Vec<(&'a SurfaceTerm, &'a SurfaceTerm)>,
    propositions: &mut Vec<(&'a SurfaceProposition<'a>, &'a SurfaceProposition<'c>)>,
) -> bool
where
    'a: 'c,
{
    use SurfaceTerm as T;
    if matches!(context, T::Untyped(_)) || (!renaming.renames && stored == context) {
        return true;
    }
    let mut pair =
        |stored: &'a SurfaceTerm, context: &'a SurfaceTerm| terms.push((stored, context));
    match (stored, context) {
        // A reference to a generated binder follows the binders' pairing.
        (
            T::Program {
                expression:
                    super::ProgramExpression::Variable(crate::kernel::BindingName::Generated(binder)),
            },
            T::Program {
                expression:
                    super::ProgramExpression::Variable(crate::kernel::BindingName::Generated(
                        context_binder,
                    )),
            },
        )
        | (
            T::GeneratedInteger { binder },
            T::GeneratedInteger {
                binder: context_binder,
            },
        ) => return renaming.ids(*binder, *context_binder),
        (
            T::GeneratedAlgebraic {
                binder,
                algebraic_type,
            },
            T::GeneratedAlgebraic {
                binder: context_binder,
                algebraic_type: context_algebraic_type,
            },
        ) => {
            return algebraic_type == context_algebraic_type
                && renaming.ids(*binder, *context_binder);
        }
        (
            T::Binary {
                op,
                kind,
                left,
                right,
            },
            T::Binary {
                op: context_op,
                kind: context_kind,
                left: context_left,
                right: context_right,
            },
        ) if op == context_op && kind == context_kind => {
            pair(left, context_left);
            pair(right, context_right);
        }
        (
            T::Truncating {
                remainder,
                left,
                right,
            },
            T::Truncating {
                remainder: context_remainder,
                left: context_left,
                right: context_right,
            },
        ) if remainder == context_remainder => {
            pair(left, context_left);
            pair(right, context_right);
        }
        (
            T::Negate { kind, operand },
            T::Negate {
                kind: context_kind,
                operand: context_operand,
            },
        ) if kind == context_kind => pair(operand, context_operand),
        (
            T::BitwiseNot { operand },
            T::BitwiseNot {
                operand: context_operand,
            },
        )
        | (
            T::ToNat { operand },
            T::ToNat {
                operand: context_operand,
            },
        )
        | (
            T::NatToInteger { operand },
            T::NatToInteger {
                operand: context_operand,
            },
        )
        | (
            T::Old { operand },
            T::Old {
                operand: context_operand,
            },
        )
        | (
            T::StateField { base: operand, .. },
            T::StateField {
                base: context_operand,
                ..
            },
        )
        | (
            T::Exact { operand, .. },
            T::Exact {
                operand: context_operand,
                ..
            },
        )
        | (
            T::Specialized { body: operand },
            T::Specialized {
                body: context_operand,
            },
        )
        | (
            T::IntegerContext { operand },
            T::IntegerContext {
                operand: context_operand,
            },
        ) => pair(operand, context_operand),
        (
            T::PointerStep {
                pointer,
                elements,
                element_width,
                backward,
            },
            T::PointerStep {
                pointer: context_pointer,
                elements: context_elements,
                element_width: context_element_width,
                backward: context_backward,
            },
        ) if element_width == context_element_width && backward == context_backward => {
            pair(pointer, context_pointer);
            pair(elements, context_elements);
        }
        (
            T::Element {
                array,
                index,
                element,
            },
            T::Element {
                array: context_array,
                index: context_index,
                element: context_element,
            },
        ) if element == context_element => {
            if !surface_array_refines(array, context_array, terms) {
                return false;
            }
            terms.push((index, context_index));
        }
        (
            T::Cast {
                operand,
                target_type,
                integer_mode,
            },
            T::Cast {
                operand: context_operand,
                target_type: context_target_type,
                integer_mode: context_integer_mode,
            },
        ) if target_type == context_target_type && integer_mode == context_integer_mode => {
            pair(operand, context_operand)
        }
        (
            T::EnumValue { enum_type, value },
            T::EnumValue {
                enum_type: context_enum_type,
                value: context_value,
            },
        ) if enum_type == context_enum_type => pair(value, context_value),
        (
            T::Dereference {
                pointer,
                value_type,
            },
            T::Dereference {
                pointer: context_pointer,
                value_type: context_value_type,
            },
        ) if value_type == context_value_type => pair(pointer, context_pointer),
        (
            T::PointerOffsetBytes { pointer, bytes },
            T::PointerOffsetBytes {
                pointer: context_pointer,
                bytes: context_bytes,
            },
        ) if bytes == context_bytes => pair(pointer, context_pointer),
        (
            T::Subobject { pointer, width },
            T::Subobject {
                pointer: context_pointer,
                width: context_width,
            },
        ) if width == context_width => pair(pointer, context_pointer),
        (
            T::MultiIndex {
                base,
                indexes,
                dimensions,
                element,
            },
            T::MultiIndex {
                base: context_base,
                indexes: context_indexes,
                dimensions: context_dimensions,
                element: context_element,
            },
        ) if dimensions == context_dimensions
            && element == context_element
            && indexes.len() == context_indexes.len() =>
        {
            pair(base, context_base);
            for (index, context_index) in indexes.iter().zip(context_indexes) {
                pair(index, context_index);
            }
        }
        (
            T::FieldElement {
                base,
                root,
                index,
                element,
            },
            T::FieldElement {
                base: context_base,
                root: context_root,
                index: context_index,
                element: context_element,
            },
        ) if root == context_root && element == context_element => {
            pair(base, context_base);
            pair(index, context_index);
        }
        (
            T::SliceLength { slice },
            T::SliceLength {
                slice: context_slice,
            },
        )
        | (
            T::SliceData { slice },
            T::SliceData {
                slice: context_slice,
            },
        ) => pair(slice, context_slice),
        (
            T::SliceCast { slice, element },
            T::SliceCast {
                slice: context_slice,
                element: context_element,
            },
        ) if element == context_element => pair(slice, context_slice),
        (
            T::SliceFromRawParts { data, count },
            T::SliceFromRawParts {
                data: context_data,
                count: context_count,
            },
        ) => {
            pair(data, context_data);
            pair(count, context_count);
        }
        (
            T::Requires { requirement, value },
            T::Requires {
                requirement: context_requirement,
                value: context_value,
            },
        ) => {
            pair(value, context_value);
            propositions.push((requirement, context_requirement));
        }
        (
            T::AddChain { base, addends },
            T::AddChain {
                base: context_base,
                addends: context_addends,
            },
        ) if addends.len() == context_addends.len() => {
            pair(base, context_base);
            for (addend, context_addend) in addends.iter().zip(context_addends) {
                pair(addend, context_addend);
            }
        }
        (
            T::SequenceLiteral { elements },
            T::SequenceLiteral {
                elements: context_elements,
            },
        ) if elements.len() == context_elements.len() => {
            for (element, context_element) in elements.iter().zip(context_elements) {
                pair(element, context_element);
            }
        }
        (
            T::SequenceConcat { left, right },
            T::SequenceConcat {
                left: context_left,
                right: context_right,
            },
        ) => {
            pair(left, context_left);
            pair(right, context_right);
        }
        (
            T::Read {
                pointer,
                value_type,
                volatile,
                pointee_constant,
            },
            T::Read {
                pointer: context_pointer,
                value_type: context_value_type,
                volatile: context_volatile,
                pointee_constant: context_pointee_constant,
            },
        ) if value_type == context_value_type
            && volatile == context_volatile
            && pointee_constant == context_pointee_constant =>
        {
            pair(pointer, context_pointer)
        }
        (
            T::ToInteger { operand, native },
            T::ToInteger {
                operand: context_operand,
                native: context_native,
            },
        ) if native == context_native => pair(operand, context_operand),
        (
            T::ToMachine {
                operand,
                destination,
            },
            T::ToMachine {
                operand: context_operand,
                destination: context_destination,
            },
        ) if destination == context_destination => pair(operand, context_operand),
        (
            T::At { selector, operand },
            T::At {
                selector: context_selector,
                operand: context_operand,
            },
        ) if selector == context_selector => pair(operand, context_operand),
        (
            T::RangeFold {
                index,
                start,
                end,
                initial,
                accumulator,
                item,
                body,
            },
            T::RangeFold {
                index: context_index,
                start: context_start,
                end: context_end,
                initial: context_initial,
                accumulator: context_accumulator,
                item: context_item,
                body: context_body,
            },
        ) if index == context_index
            && renaming.binders(accumulator, context_accumulator)
            && renaming.binders(item, context_item) =>
        {
            terms.push((start, context_start));
            terms.push((end, context_end));
            terms.push((initial, context_initial));
            terms.push((body, context_body));
        }
        (
            T::NativeRangeFold {
                start,
                end,
                initial,
                accumulator,
                item,
                body,
            },
            T::NativeRangeFold {
                start: context_start,
                end: context_end,
                initial: context_initial,
                accumulator: context_accumulator,
                item: context_item,
                body: context_body,
            },
        ) if renaming.binders(accumulator, context_accumulator)
            && renaming.binders(item, context_item) =>
        {
            terms.push((start, context_start));
            terms.push((end, context_end));
            terms.push((initial, context_initial));
            terms.push((body, context_body));
        }
        (
            T::ResourceCount { name, arguments },
            T::ResourceCount {
                name: context_name,
                arguments: context_arguments,
            },
        ) if name == context_name && arguments.len() == context_arguments.len() => {
            for (argument, context_argument) in arguments.iter().zip(context_arguments) {
                match (argument, context_argument) {
                    (None, None) => {}
                    (Some(argument), Some(context)) => pair(argument, context),
                    _ => return false,
                }
            }
        }
        (
            T::Apply {
                definition,
                arguments,
            },
            T::Apply {
                definition: context_definition,
                arguments: context_arguments,
            },
        )
        | (
            T::AlgebraicApply {
                definition,
                arguments,
            },
            T::AlgebraicApply {
                definition: context_definition,
                arguments: context_arguments,
            },
        )
        | (
            T::NativeApply {
                definition,
                arguments,
            },
            T::NativeApply {
                definition: context_definition,
                arguments: context_arguments,
            },
        ) if definition == context_definition => {
            if !arguments_refine(arguments, context_arguments, terms) {
                return false;
            }
        }
        (
            T::AlgebraicConstructor {
                algebraic_type,
                variant,
                fields,
            },
            T::AlgebraicConstructor {
                algebraic_type: context_algebraic_type,
                variant: context_variant,
                fields: context_fields,
            },
        ) if algebraic_type == context_algebraic_type
            && variant == context_variant
            && fields.len() == context_fields.len() =>
        {
            for (field, context_field) in fields.iter().zip(context_fields) {
                match (field, context_field) {
                    (SurfaceField::Integer(field), SurfaceField::Integer(context))
                    | (SurfaceField::Algebraic(field), SurfaceField::Algebraic(context)) => {
                        pair(field, context)
                    }
                    (
                        SurfaceField::Program(SurfaceProgramField::Native { term, conversion }),
                        SurfaceField::Program(SurfaceProgramField::Native {
                            term: context_term,
                            conversion: context_conversion,
                        }),
                    ) if conversion == context_conversion => pair(term, context_term),
                    (field, context) if field == context => {}
                    _ => return false,
                }
            }
        }
        (
            T::IntegerLet { name, value, body },
            T::IntegerLet {
                name: context_name,
                value: context_value,
                body: context_body,
            },
        )
        | (
            T::AlgebraicLet { name, value, body },
            T::AlgebraicLet {
                name: context_name,
                value: context_value,
                body: context_body,
            },
        ) if renaming.binders(name, context_name) => {
            if !let_value_refines(value, context_value, terms) {
                return false;
            }
            terms.push((body, context_body));
        }
        (
            T::NativeLet {
                name,
                click_type,
                value,
                body,
            },
            T::NativeLet {
                name: context_name,
                click_type: context_click_type,
                value: context_value,
                body: context_body,
            },
        ) if renaming.binders(name, context_name) && click_type == context_click_type => {
            if !let_value_refines(value, context_value, terms) {
                return false;
            }
            terms.push((body, context_body));
        }
        (
            T::NativeMatch {
                scrutinee,
                arms,
                leaf_arms,
            },
            T::NativeMatch {
                scrutinee: context_scrutinee,
                arms: context_arms,
                leaf_arms: context_leaf_arms,
            },
        ) if arms.len() == context_arms.len() && leaf_arms == context_leaf_arms => {
            for (arm, context_arm) in arms.iter().zip(context_arms) {
                if arm.variant != context_arm.variant
                    || !renaming.binder_lists(&arm.bindings, &context_arm.bindings)
                {
                    return false;
                }
                pair(&arm.body, &context_arm.body);
            }
            pair(scrutinee, context_scrutinee);
        }
        (
            T::IntegerMatch { scrutinee, arms },
            T::IntegerMatch {
                scrutinee: context_scrutinee,
                arms: context_arms,
            },
        )
        | (
            T::AlgebraicMatch { scrutinee, arms },
            T::AlgebraicMatch {
                scrutinee: context_scrutinee,
                arms: context_arms,
            },
        ) if arms.len() == context_arms.len() => {
            for (arm, context_arm) in arms.iter().zip(context_arms) {
                if arm.variant != context_arm.variant
                    || !renaming.binder_lists(&arm.bindings, &context_arm.bindings)
                {
                    return false;
                }
                pair(&arm.body, &context_arm.body);
            }
            pair(scrutinee, context_scrutinee);
        }
        (
            T::IntegerIf {
                condition,
                then_branch,
                else_branch,
            },
            T::IntegerIf {
                condition: context_condition,
                then_branch: context_then,
                else_branch: context_else,
            },
        )
        | (
            T::AlgebraicIf {
                condition,
                then_branch,
                else_branch,
            },
            T::AlgebraicIf {
                condition: context_condition,
                then_branch: context_then,
                else_branch: context_else,
            },
        )
        | (
            T::NativeIf {
                condition,
                then_branch,
                else_branch,
            },
            T::NativeIf {
                condition: context_condition,
                then_branch: context_then,
                else_branch: context_else,
            },
        ) => {
            pair(then_branch, context_then);
            pair(else_branch, context_else);
            propositions.push((condition, context_condition));
        }
        // A leaf, or forms whose non-term parts differ.
        _ => return stored == context,
    }
    true
}

#[cfg(test)]
mod scaling_tests {
    include!("../scaling_tests/surface/typed_surface.rs");
}

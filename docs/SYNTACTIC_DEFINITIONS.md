# Syntactic Definitions

This document describes the motivation, pitfalls, and design of first-class
support for "user definitions" in proofs.
It borrows heavily from the first-class definitions in metamath zero, but has
one major design nit intended to be corrected in a future version (See
"nits".)

# Motivation

It is often convenient to introduce a new symbol as shorthand for a more complex equation.
For instance, we can define `and` as below.

    and(φ, ψ) := ¬(φ → ¬ψ)

In the same way it is convenient in a proof to replace a lemma by its statement
-- and check the lemma separately -- it is similarly convenient to state a complex
property in terms of shorthand definitions.
This becomes more beneficial as definitions become more complex, for example
the definition of continuity at a point (below).

  continuous-at(f, a) :=
    ∀ ε > 0. ∃ δ > 0. ∀ x ∈ ℝ.
      |x − a| < δ → |f(x) − f(a)| < ε

There are multiple benefits to writing `continuous-at` instead of its full definition:

1. The proof statement is more readable
2. The proof statement is *shorter* (inlining *all* definitions can potentially
   lead to *much* larger code)
3. One can hide quantified variables behind the definition

So how do we work with such definitions?

## Manual Definitions and Trust

In Metamath one simply introduces a definition manually.
For example, we introduce a symbol `and : 2 -> 1`,
and separately an axiom

    df-and : () -> |- and(φ, ψ) ↔ ¬(φ → ¬ψ)

Mechanically, this is fine; the problem is *trust*.

- If we wish to allow a *user* to introduce such a definition, then the user
  must be allowed to declare axioms.
- If the user can declare axioms, user axioms can make our logic inconsistent/unsound
- Thus we have to manually ensure that user proofs are safe to include

This state of affairs is unacceptable if we want to allow users to supply
proofs which we can automatically trust.
We therefore wish to permit users to make this kind of definition,
but limited only to "trustable" forms.

Metamath Zero addresses this problem with *first class support* for definitions.

## Definitions

For now, consider definitions where the symbol takes every metavariable used
by its body as an argument:

    |- def-name(x₀, x₁, ... xₙ) ↔ def-body(x₀, x₁, ... xₙ)

Notice that a definition requires two things:

1. A symbol `def-name` in the syntax category
2. The *axiom* witnessing `def-name ↔ def-body` in the proof category

In metacat, an 'obvious' thing to try is to introduce an isomorphism in the
proof category between the `def-name` and `def-body` terms.
It will be instructive to see why this does not work;
the short answer is *congruence*, but we sketch this out in detail for the
interested reader.

# Definitions Are Not Isomorphisms

Suppose we have our `and` definition `and(φ, ψ) := ¬(φ → ¬ψ)`.
One approach is to interpret this as adding a symbol `and : 2 -> 1`:

    (def and : 2 -> 1 = ({_ ¬} → ¬))

together with a pair of inference rules in the proof category:

    # written in 'infix shorthand'
    (arr def.and.fwd : and(φ, ψ) -> ¬(φ → ¬ψ))
    (arr def.and.rev : ¬(φ → ¬ψ) -> and(φ, ψ))

The problem here is that we cannot apply the definition in any useful context
without adding more axioms.
Even the simplest case, where it appears under a 'provability' marker, the
definition cannot be used:

    (def and.cong : |- and(φ, ψ) -> |- ¬(φ → ¬ψ) = sorry)

So it seems to use this axiom, we need an *infinite* number of congruence rules
defining how we can 'unpack' the and axiom: one for each possible context!

## Solution

Our solution follows Metamath's.
We express the definition using a *biconditional*. For `and`, we want the theorem
(written in infix shorthand):

    dfand : () -> |- and(φ, ψ) ↔ ¬(φ → ¬ψ)

Expanding `and` on the left gives

    |- ¬(φ → ¬ψ) ↔ ¬(φ → ¬ψ)

which is an instance of biconditional reflexivity. Every metavariable in the
body is an argument of `and`, so expansion needs no additional variables.

This is straightforward and works for first order logic.
It unfortunately has some deficiencies.
The first of these is that some theories may have a different internalised notion of definition.
In other words: theories without biconditionals might need a different syntax
to express the idea of a (congruent) definition.

For this reason, the syntactic definition elaboration consists of two parts:

- The checker accepts an optional flag,
  `--allow-defs <judgment-hexpr> [<formation-hexpr>]`.
- Untrusted code supplies a symbol declaration, its application, and its body.

The judgment hexpr must interpret as a `2 -> 1` map in the syntax category, taking the
symbol application and body to the complete judgment, including any provability marker.
The optional second hexpr is a `1 -> 1` formation judgment, described below.

For example, untrusted code can declare `and` as follows:

    (!definition
        (and : 2 -> 1)             # symbol and its type maps
        ([φ ψ] and)                # symbol application
        ([φ ψ] {_ ¬} → ¬)          # body: ¬(φ → ¬ψ)
    )

The symbol has shape `m -> 1`. Its application and body are both `n -> 1` maps
from the same metavariable context. The symbol application MUST have the form
`projection ; symbol-name`, selecting distinct context inputs as arguments.
For `and`, this projection is the identity: both inputs are public arguments.

Like `arr` and `def`, `!definition` accepts optional annotation pairs after the
symbol declaration and before the application and body. In particular,
`(dv <hexpr>)` specifies admissible reachability on their shared metavariable
context. Omitting it adds no user-specified DV restrictions. The justification
construction still imposes its mandatory freshness conditions, described below.

For example, we use `--allow-defs '(↔ |-)'`, supplying the composite `↔ ; |-` directly.
The elaborator introduces `and` in the syntax category and provides the
definition theorem above. Its justification is reflexivity; the next section
makes the justification step explicit when the body uses hidden variables.

# Hidden Variables and Justification

Now consider a definition whose body uses a metavariable that is not an argument
of the defined symbol:

    nonempty(A) := ∃x. x ∈ A

Here `x` is a hidden variable: writing `nonempty(A)` saves us from supplying a
name for the existential binder. The proposed declaration is:

    (!definition
        (nonempty : 1 -> 1)
        (dv (del sel))             # x is bare and disjoint from A
        ([x A . A] nonempty)        # only A is a public argument
        ([x A . x A] {[.x] ∈ } ∃)   # body: ∃x. x ∈ A
    )

Unlike `and`, expanding `nonempty(A)` requires choosing an additional variable.
We must justify that the resulting formula is independent of this choice.
We cannot simply permit arbitrary extra metavariables in the body. For example,

    bad(A) := x ∈ A

would give both `|- (bad(A) ↔ x ∈ A)` and `|- (bad(A) ↔ y ∈ A)`.
Combining these proves `|- (x ∈ A ↔ y ∈ A)`, a false claim in general.
Requiring `x` and `y` to be disjoint from `A` does not fix this problem.

For `nonempty`, the required justification is a theorem of the existing logic:

    nonempty-just : () -> |- ((∃x. x ∈ A) ↔ (∃y. y ∈ A))

This is a bound-variable-renaming theorem, with DV conditions `x # y`,
`x # A`, and `y # A`. Its proof does not use `nonempty`.

The elaborator introduces the syntax generator `nonempty : 1 -> 1` together
with a *conditional* proof rule. Its DV conditions come from lifting the
declaration's annotation to the two-copy context and adding the justification's
mandatory freshness conditions, as described below:

    df-nonempty : |- ((∃x. x ∈ A) ↔ (∃y. y ∈ A))
                   -> |- (nonempty(A) ↔ ∃x. x ∈ A)

Composing the justification with this rule gives the theorem we want:

    dfnonempty : () -> |- (nonempty(A) ↔ ∃x. x ∈ A)
    dfnonempty = nonempty-just ; df-nonempty

Thus `df-nonempty` is a `1 -> 1` proof arrow, while `dfnonempty` is a `0 -> 1`
proof arrow. The latter needs only `x # A`; `y` is internal to its proof.

## Constructing the Premise

The macro determines the justification from the body and the projection in the
symbol application. It does not need to recognize quantifiers:

1. Inputs selected by the projection are public; the remaining inputs are hidden.
2. Make two copies of the body graph, sharing their public inputs but keeping
   the hidden inputs separate. Preserve sharing within each copy.
3. Apply the authorized judgment hexpr to the two body outputs to obtain the
   premise. Apply it to the symbol application and the first body copy to obtain
   the conclusion.

For `nonempty`, this constructs the premise of `df-nonempty` above.
For `bad`, it demands a proof of `|- (x ∈ A ↔ y ∈ A)`.
For `and`, there are no hidden inputs, so both copies have the same arguments
and the justification is biconditional reflexivity.

## DV Annotations

The annotation describes the original context, before copying hidden inputs.
As on `arr` and `def`, a FinRel hexpr `ar : B -> C` partitions that context as
`B + C`: bare variables first, compound metavariables second. Its expanded
permission matrix is `(id_B, ar; 0, 1_C)`.

Lift the declaration's conditions to both body copies, sharing public inputs.
Separately, the auxiliary variables introduced for the justification must be
bare, mutually disjoint, and disjoint from the original context. These
freshness conditions are mandatory; the optional annotation cannot weaken them.

The generated rule must satisfy both sets of conditions: take their union as
DV requirements. Equivalently, intersect their expanded permission relations,
after transporting them to the same context and aligning the bare/compound
partition. This is not a union of the FinRel matrices. Order the resulting
context as `B' + C'`, with permission matrix `(id_B', ar'; 0, 1_C')`.

For `nonempty`, `(dv (del sel))` is the empty relation `1 -> 1`, with context
`[x A]`, requiring `x # A`. Lifting also requires `y # A`; freshness additionally
requires `y # x`. The generated context is `[x y A]`, with empty relation
`2 -> 1`, expressible as `(dv ({del del} sel))`. Thus the rule requires all
three conditions: `x # y`, `x # A`, and `y # A`.

Omitting the annotation removes only the user-specified contribution. It does
not remove the auxiliary variables' bareness or freshness requirements, and
does not permit identifying the two hidden copies to discharge the premise
by reflexivity.

These conditions belong to the whole generated rule, not just its hypothesis.
A proof discharging the premise must respect them. Any further DV assumptions
needed by that proof must also be checked and cannot silently be dropped from
the resulting theorem; conditions involving internal variables are checked
inside the proof.

The user supplies the justification proof in the existing theory, without
using the new definition. The general conservativity conditions on the
authorized judgment map and admissible definition annotations remain to be
specified; an optional DV annotation alone does not establish conservativity.

Finally, in order for definitions to be well-founded, we must
completely disallow recursion.
This amounts to a *cycle check* in definitions.

## Formation Judgments

In the Metamath port, well-formedness is an explicit proof judgment. A defining
equivalence does not itself provide `wff` of the new symbol application, which
other proof rules may require. Previously each constructor had a separate
trusted formation rule, such as:

    wa : wff(φ) ⊗ wff(ψ) -> wff(and(φ, ψ))

Instead, allow the trusted definition configuration to pair its judgment
`J : 2 -> 1` with an optional formation judgment `W : 1 -> 1`. Both are hexprs
in the syntax category. For example, the CLI accepts:

    --allow-defs '(iff |-)' 'wff'

For class definitions the corresponding pair is `'(= |-)'` and `'class'`.
Repeat `--allow-defs` to authorize multiple pairs. A declaration selects one
with an annotation such as `(judgment (iff |-))`, placed alongside `(dv ...)`.
Selection is implicit when only one pair is available. Each judgment must have
one authorized formation choice; conflicting choices are rejected. Untrusted code
cannot independently choose the formation judgment. Without `W`, no formation
rule is generated. The library API accepts the same paired configuration
for loading and checking.

For definitions without hidden inputs, generate a rule named `wf-<symbol>`:

    wf-and : wff(¬(φ → ¬ψ)) -> wff(and(φ, ψ))

The user proves formation of the body using existing rules, then composes with
`wf-and` to recover `wa` as a derived theorem. Expanding `and` makes this
generated rule an identity. The macro does not infer argument sorts or prove
formation of the body itself.

For hidden inputs, retain the defining rule's independence premise. Writing
`body'` for the second body copy constructed above, generate:

    wf-<symbol> : W(body) ⊗ J(body, body') -> W(application)

For example:

    wf-nonempty : wff(∃x. x ∈ A) ⊗ |- ((∃x. x ∈ A) ↔ (∃y. y ∈ A))
                    -> wff(nonempty(A))

Use the same two-copy context and combined DV conditions as `df-nonempty`.
Thus both body formation and independence must be proved before obtaining
formation of the symbol application.

Introduce the symbol, defining rule, and optional formation rule together,
after validating the declaration. Both rules must use the same validated
application, projection, body, and DV policy; the user cannot supply separate
endpoints for the formation rule. This generates a rule for this particular
definition, rather than adding a general axiom transporting `wff` across every
provable biconditional. The general conservativity obligation above still
applies to the authorized judgment and formation pair.

This is our design; nevertheless, some flaws remain- we cover these below.

## Using the Implementation

The executable example is [`examples/syntactic-definitions.hex`](../examples/syntactic-definitions.hex).
The current hexpr parser uses ASCII names, so it writes `iff` for `↔`:

    cargo run -- check --allow-defs '(iff |-)' -- examples/syntactic-definitions.hex

When omitting the optional formation hexpr, put `--` before file paths so they
are not consumed as that argument. Both `check` and `arrow svg` accept the flag.
[`examples/syntactic-definitions-formation.hex`](../examples/syntactic-definitions-formation.hex)
derives formula and class formation, including hidden-variable justification:

    cargo run -- check --allow-defs '(iff |-)' wff --allow-defs '(= |-)' class examples/syntactic-definitions-formation.hex

Inside a proof theory, `!definition` introduces its symbol in that theory's
syntax category and a conditional rule named `df-<symbol>` in the proof theory.
With a formation wrapper it also introduces `wf-<symbol>` as described above.
The symbol profile uses the same source and target hexprs as an `arr`
declaration, interpreted in the syntax category's own base. Over `nat`, write
`(and : 2 -> 1)`; over a category of sorts, write, for example,
`(and : {formula formula} -> formula)`. Compound sort expressions and shared
sort parameters are allowed. The two type maps must have the same domain,
and the interpreted target map must have exactly one output.
The user proves the final theorem by composing a justification with this rule;
even definitions without hidden inputs require a justification, such as reflexivity.
At top level, prefix the declaration with its proof theory:
`(!definition proof (d : 1 -> 1) ...annotations... ...application... ...body...)`.

[`examples/syntactic-definitions-sorted.hex`](../examples/syntactic-definitions-sorted.hex)
uses a separate category of formula, variable, collection, and judgment sorts,
including formation rules and a definition with a hidden variable:

    cargo run -- check --allow-defs '(iff |-)' wff --allow-defs '(= |-)' class examples/syntactic-definitions-sorted.hex

Library callers construct the trusted pairs using `metacat::theory::DefinitionAuthorization`:

```rust
let allowed = [DefinitionAuthorization {
    judgment: "(iff |-)".parse()?,
    formation: Some("wff".parse()?), // None omits the formation rule.
}];
```

Pass `Some(&allowed)` to
`TheorySet::from_raw_with_definitions`, `from_text_with_definitions`, or
`from_files_with_definitions`, and as the final
`Option<&[DefinitionAuthorization]>` argument to `check` or `dv_check`.
Checking requires every pair used during loading, including its formation
choice, matched by hexpr equality; ordering and unused pairs do not matter.
Existing loaders default to no authorization. Use `dv_check` to enforce
the generated freshness conditions; `check` performs ordinary checking only.

# Nits

A minor issue with this design is its restrictiveness: definitions assume some kind of "biconditional shaped" syntax which the symbol and body can be nested under as syntax.
In addition, both the symbol and body must have coarity 1.

More problematically though, this prevents adding definitions to theories which
aren't expressive enough to `internalise` a notion of definition.
For example, in a theory without biimplication, there may be no way to have
definitions at all!

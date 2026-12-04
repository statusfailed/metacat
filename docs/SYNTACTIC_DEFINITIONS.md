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

- The checker accepts an optional flag, `--allow-defs <hexpr>`
- Untrusted code supplies a symbol declaration, its application, and its body.

The hexpr must interpret as a `2 -> 1` map in the syntax category, taking the
symbol application and body to the complete judgment, including any provability marker.

For example, untrusted code can declare `and` as follows:

    (!definition
        (and : 2 -> 1)             # symbol, arity and coarity
        ([φ ψ] and)                # symbol application
        ([φ ψ] {_ ¬} → ¬)          # body: ¬(φ → ¬ψ)
    )

The symbol has shape `m -> 1`. Its application and body are both `n -> 1` maps
from the same metavariable context. The symbol application MUST have the form
`projection ; symbol-name`, selecting distinct context inputs as arguments.
For `and`, this projection is the identity: both inputs are public arguments.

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
with a *conditional* proof rule, using the same DV conditions:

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

The user supplies the justification proof in the existing theory, without
using the new definition. The exact DV annotation policy and the general
conservativity conditions on the authorized judgment map remain to be specified.

Finally, in order for definitions to be well-founded, we must
completely disallow recursion.
This amounts to a *cycle check* in definitions.

This is our design; nevertheless, some flaws remain- we cover these below.

# Nits

A minor issue with this design is its restrictiveness: definitions assume some kind of "biconditional shaped" syntax which the symbol and body can be nested under as syntax.
In addition, both the symbol and body must have coarity 1.

More problematically though, this prevents adding definitions to theories which
aren't expressive enough to `internalise` a notion of definition.
For example, in a theory without biimplication, there may be no way to have
definitions at all!

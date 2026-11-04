# Syntactic Definitions

This document describes the motivation, pitfalls, and design of first-class
support for "user definitions" in proofs.
It borrows heavily from the first-class definitions in metamath zero, but has
one major design flaw intended to be corrected in a future version (See
"flaws".)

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
3. One can hide existential variables behind the definition

With regards to (3), notice that we can write a definition like "nonempty" below.

    nonempty(A) :=  ∃x. x ∈ A

Here, when we write `nonempty` in a proof, we need not let the existential
binder metavar `x` clutter our proof; we can simply ignore it until it's time
to unpack the definition.

So how do we work with such definitions?

## Manual Definitions and Trust

In Metamath one simply introduces a definition manually.
For example, we introduce a symbol `nonempty : 1 -> 1`,
and separately an axiom

    df-nonempty : () -> |- nonempty(A) ↔ ∃ x . x ∈ A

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

In Metamath, the general form of a definition is below (modulo metavariable
ordering):

    |- def-name(x₀, x₁, ... xₙ) ↔ def-body(x₀, x₁, ... xₙ, xₙ₊₁, ..., xₙ₊ₘ)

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

of inference rules to the proof category:

    # written in 'infix shorthand'
    (arr def.and.fwd : and(φ, ψ) -> ¬(φ → ¬ψ))
    (arr def.and.rev : ¬(φ → ¬ψ) -> and(φ, ψ))

The problem here is that we cannot apply the definition in any useful context
without adding more axioms.
Even the simplest case, where it appears under a 'provability' marker, the
definition cannot be used:

    (def and.cong : |- and(φ, ψ) -> |- ¬(φ → ¬ψ) = ??? how to prove ???)

So it seems to use this axiom, we need an *infinite* number of congruence rules
defining how we can 'unpack' the and axiom: one for each possible context!

## Solution

Our solution follows Metamath's.
Each definition introduces a *biconditional*.
Returning to our `and` example, this means an arrow

    (arr def.and : () -> |- and(φ, ψ) ↔ ¬(φ → ¬ψ))

This is straightforward and works for first order logic.
It unfortunately has some deficiencies.
The first of these is that some theories may have a different internalised notion of definition.
In other words: theories without biconditionals might need a different syntax
to express the idea of a (congruent) definition.

For this reason, the syntactic definition elaboration consists of two parts:

- Trusted code defines a 'macro' which defines how definitions are expanded
- Untrusted code 'calls' the macro to make a definition.

In our example, there are then two parts.

    (declare syntax                      # a syntactic definition
        (!name : !m -> !n)               # variable arity definition
        (() -> |- !def-name ↔ !def-body) # written in shorthand, but
    )

A user then writes

    (define syntax (and : 2 -> 1) and ({_ ¬} → ¬))

Notice that the user declaration specifies *precisely* these parts:

- The symbol name, `and`
- The arity and coarity `2` and `1`
- The *hexpr* for the symbol name *in metavariable context of the body*
    - (Note: this must *always* be of the form `([...] !name)`
- The body of the definiton, as a hexpr from the metavariable context.

Lastly, note that in order for a definition to be well-founded, we must
completely disallow recursion. This amounts to a *cycle check* in definitions.

This is our design; nevertheless, some flaws remain- we cover these below.

# Flaws

- Some theories aren't even expressive enough to 'internalise' a notion of
  definition in this manner.
- In this case, we cannot have definitions at all!
- We need a better way...

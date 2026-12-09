# The Pythagorean Theorem in Lean 4

A complete, machine-checked proof of the Pythagorean theorem, with a
plain-English explanation of every step. The proof compiles with no errors,
uses no `sorry`, and introduces no new axioms.

## Check it yourself

- Lean version: `leanprover/lean4:v4.36.0` (see `lean-toolchain`)
- Mathlib version: pinned in `lakefile.toml` / `lake-manifest.json`
- Command:

```bash
lake exe cache get   # download prebuilt Mathlib (optional but recommended)
lake build
```

`lake build` finishing without errors means the kernel accepted every proof.
The build also prints the output of two `#print axioms` commands at the end of
`Pythagoras/Pythagoras.lean`, which report only Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), in particular, no `sorryAx`,
which is what a hidden `sorry` would show up as.

## What is proved

Two statements, in `Pythagoras/Pythagoras.lean`:

1. `pythagoras_vectors`: if vectors `u` and `v` in the Euclidean plane are
   perpendicular, then `‖u + v‖² = ‖u‖² + ‖v‖²`.
2. `pythagoras_triangle`: if the angle at `B` in a triangle `A B C` is a
   right angle, then `AC² = AB² + BC²`.

Neither proof calls a ready-made Pythagorean theorem from Mathlib. The first
is derived from the definition of length via the inner product; the second is
reduced to the first.

## How the proof works, step by step

Think of the inner product `⟪u, v⟫` as a machine that measures how much two
arrows point in the same direction. It is zero exactly when the arrows are
perpendicular, and `⟪x, x⟫` is the squared length of `x`. The whole proof is
what happens when you feed `u + v` into that machine and expand.

**Step 1: turn lengths into inner products.** The goal mentions squared
lengths. The lemma `real_inner_self_eq_norm_sq` says `⟪x, x⟫ = ‖x‖²`, so we
rewrite each squared length as an inner product. In the code this is the
first `rw` line. Now everything is stated in one language: inner products.

**Step 2: expand.** The inner product is linear in each argument, like
multiplication distributing over addition: `(a + b)(c + d) = ac + ad + bc + bd`.
Applying `inner_add_left` and `inner_add_right` expands `⟪u + v, u + v⟫` into
four terms: `⟪u, u⟫ + ⟪u, v⟫ + ⟪v, u⟫ + ⟪v, v⟫`. The first and last are the
squared lengths we want. The middle two are the cross terms, and Pythagoras
is precisely the statement that they contribute nothing.

**Step 3: kill the cross terms.** `⟪u, v⟫ = 0` is our hypothesis (the vectors
are perpendicular). The other cross term, `⟪v, u⟫`, is the same measurement
with the arrows swapped, and for real vectors swapping changes nothing
(`real_inner_comm`), so it is zero too.

**Step 4: tidy up.** What remains is `⟪u, u⟫ + 0 + (0 + ⟪v, v⟫)`. The `ring`
tactic finishes: it is a computer-algebra routine that checks two expressions
are equal by the rules of arithmetic, here just "adding zero and regrouping
doesn't change a sum". That completes the vector form.

**From vectors to triangles.** In a triangle `A B C` with the right angle at
`B`, the two legs are the vectors `A - B` and `C - B`, and "right angle" means
their inner product is zero, that is the hypothesis `h`. The hypotenuse
vector is `A - C`, and it splits as `(A - B) + (B - C)`: walk from `A` to `B`,
then from `B` to `C`. The second leg vector `B - C` is just `-(C - B)`, and
negating a vector only flips the sign of its inner products, so
`⟪A - B, B - C⟫ = -⟪A - B, C - B⟫ = 0`. So the vector form applies to the two
leg vectors. The identity `(A - B) + (B - C) = A - C` is pure bookkeeping,
closed by the `abel` tactic (which proves identities in commutative groups, 
here, "the `B`s cancel"). Finally, distance in the plane is defined as the
length of the difference vector, `dist X Y = ‖X - Y‖`, so the vector statement
rewrites directly into `AC² = AB² + BC²`.

**Sanity check.** The file ends with the 3–4–5 triangle: the vectors `(3, 0)`
and `(0, 4)` are perpendicular, and the theorem gives
`‖(3, 0) + (0, 4)‖² = 3² + 4² = 25`. If the theorem were misstated, this
example would very likely catch it.

## How Lean works, for beginners

**A proof assistant** is a program that checks mathematical proofs the way a
compiler checks code. You write a statement and a proof; the program verifies
every step. Unlike a human referee, it cannot be charmed, rushed, or fooled by
a plausible-looking gap, either each step follows the rules or the proof is
rejected.

**Types and propositions.** In Lean, everything has a *type*: `3` has type
`ℕ` (natural numbers), `u` above has type `EuclideanSpace ℝ (Fin 2)` (points
of the plane, i.e. pairs of real numbers). A *proposition* is a statement that
may be true or false, like `‖u + v‖² = ‖u‖² + ‖v‖²`. Lean's central idea,
inherited from type theory, is that a proof of a proposition is itself an
object whose type is that proposition. So "proving `P`" means "building an
object of type `P`", and the checker just has to confirm the object really has
the claimed type, the same kind of check as confirming a program returns a
number where a number is expected.

**Tactics.** Writing proof objects by hand would be unreadable, so proofs are
usually built with *tactics*: commands like `rw` (rewrite using an equation),
`exact` (supply the finished object), `ring` (solve by arithmetic), and
`abel` (solve by group algebra). Each tactic transforms the goal, what
remains to be proved, into simpler goals, until none remain. The `by` block
in this file is a tactic proof: read top to bottom, each line makes progress
that the comments describe.

**The kernel.** Tactics are just a convenient front end. Underneath, the
finished proof is a single explicit term, and a small, trusted core program, 
the *kernel*, re-checks that term from scratch against Lean's basic rules.
This is the security model: tactics, libraries, and even AI-generated proof
scripts can be arbitrarily clever or buggy, but nothing counts as proved
unless the kernel accepts the final term. When `lake build` succeeds, the
kernel has verified the proof.

**Mathlib** is Lean's community mathematics library: hundreds of thousands of
definitions and lemmas (inner products, Euclidean geometry, algebra, analysis,
…) built up by hundreds of contributors. This proof imports two Mathlib files
for the Euclidean plane and its inner product, and uses a handful of its
lemmas (`real_inner_self_eq_norm_sq`, `inner_add_left`, `dist_eq_norm`, …).
Using a library lemma is not cheating, each lemma was itself kernel-checked, 
but note that this proof deliberately avoids Mathlib's own Pythagorean
theorem and derives the result from the inner-product expansion instead.

## Where Lean is used beyond this

- **Research mathematics.** Large formalization projects (for example the
  Liquid Tensor Experiment and the ongoing formalization of Fermat's Last
  Theorem) use Lean to verify research-level proofs that are too long for
  humans to check reliably by eye.
- **Software and hardware verification.** The same kernel-checked approach
  proves properties of programs and circuits, that a compiler preserves
  meaning, that a cryptographic routine implements its specification, that a
  protocol cannot reach a bad state.
- **Cryptography.** Formal proofs that implementations match their mathematical
  specifications, ruling out whole classes of implementation bugs.
- **AI theorem proving.** Lean is a standard testbed for AI systems that
  search for proofs: because the kernel gives an objective pass/fail signal,
  AI-generated attempts can be graded automatically, which is also why tasks
  like this one can demand "compiles, no `sorry`, no new axioms" and check it
  mechanically.
- **Teaching.** Interactive feedback turns proof-writing into something closer
  to programming: students see immediately which step fails and why, instead
  of waiting for a grader to find the gap.

## Files

- `Pythagoras/Pythagoras.lean`: the proof (theorems, example, axiom checks).
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: pinned Lean and
  Mathlib versions for reproducibility.

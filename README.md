# Strict majority in union-closed families of height at most six

**Theorem.** Let G be a finite, nonempty, union-closed family of nonempty sets. If every strictly increasing inclusion chain in G has at most six members, then there is a point belonging to strictly more than half of the members of G.

The formal entry point is `FranklHeightSix.strict_majority` in [FranklHeightSix.lean](FranklHeightSix.lean). The 31 source modules use Lean and its bundled libraries only.

## Scope, related work, and contributions

This is a reproducible Lean artifact, not a journal publication. It does not claim to be the first proof or first formalization of the six-nonempty-level case, and it does not resolve the unrestricted conjecture.

A [public draft in the project maintained by Christopher D. Long](https://github.com/long-mathematics/frankl-union-closed-sets/blob/859454f3f78be79249846739fccb0b7d6b1624b6/research/height/frankl-height-six.tex) states the same theorem. That draft also uses pair closures and transfers between preimage counts. The structural starting point of this development includes work by [Aafi Khan Malek](https://hexagonmath.org/2612.00751v1); the code here proves its dependencies and does not import that project.

The human project initiator set the scope, organized the work and requested checks. OpenAI AI research and coding agents developed the mathematical argument, wrote the Lean code and carried out the documented internal checks. No claim is made that the initiator personally derived or verified the proof; these checks are not human peer review.

## Reproduce

Use Lean **4.36.0**, release commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The file `lean-toolchain` selects this version with elan. With the toolchain installed, the build needs no network, Mathlib, or prebuilt project files. On a system with Bash, GNU coreutils and Lean available:

```bash
sha256sum -c SHA256SUMS.txt
bash replay-final.sh
```

If necessary, use `LEAN=/absolute/path/to/lean bash replay-final.sh`. The replay script prints the version, creates an empty temporary directory, compiles all 31 modules in dependency order with warnings treated as errors, and removes the temporary outputs. Confirm the version and inspect the final lines, which should include:

```text
'FranklHeightSix.strict_majority' depends on axioms: [propext, Classical.choice, Quot.sound]
FULL CLEAN REPLAY EXIT 0
```

The script runs `#check` and `#print axioms` through the final file; the exit code is the compilation status, not an automated comparison of the printed axiom list.

## Read the statement

- A set is a predicate on any type `α : Type u`. A duplicate-free list represents a finite family. Finiteness of the ambient type and of individual members is **not** assumed.
- `G ≠ []` and `∀ A ∈ G, ∃ x, A x` exclude both the empty family and the empty set. Binary unions use pointwise disjunction.
- [AcceptanceGenerators.lean](AcceptanceGenerators.lean) defines `NoSeven` by excluding seven members joined by six consecutive proper inclusions. Height counts **members**, not edges.
- [AcceptanceProfiles.lean](AcceptanceProfiles.lean) defines `occ` by counting the members that contain the point. The strict inequality is `G.length < 2 * occ (fun y A => A y) G x`. Adjoining the empty set preserves the count and increases the denominator by one, giving *at least* half in that enlarged family. This is not the unrestricted union-closed sets conjecture.

## Follow the composition

The finite incidence reduction, minimality reduction, and structural arguments lead to [AcceptanceUniformGateway.lean](AcceptanceUniformGateway.lean). Its `PendingUniform` is a premise of an **intermediate** implication. The final module discharges it by combining `actual_tickets` in [AcceptanceActualTickets.lean](AcceptanceActualTickets.lean) with `no_minimal_of_events` in [AcceptanceEnumeratedStrict.lean](AcceptanceEnumeratedStrict.lean). In particular, no structural or counting condition remains in the final theorem's hypotheses.

# Verification record

The checked file is `Broom.lean`. It imports only mathlib modules.
The compiler was Lean 4.19.0 (commit `6caaee842e94`), with mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b` (v4.19.0).
All transitive package revisions matched the mathlib manifest.

The proof was compiled with one thread and an empty project output
directory. The only other entries in the Lean search path were the
precompiled dependencies. The independent audit then imported that
freshly built module. Both commands exited successfully without warnings.
The direct build used the following commands with the output directory
and dependencies on `LEAN_PATH`.

```sh
lean -j1 -o clean1/Broom.olean Broom.lean
lean -j1 -o clean1/Audit.olean Audit.lean
```

For the portable Lake workflow see the README. The seven
`#print axioms` commands in `Audit.lean` produced the following output.

```text
'DoubleBroom.probability_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'DoubleBroom.amplitude_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'DoubleBroom.no_pst' depends on axioms: [propext, Classical.choice, Quot.sound]
'DoubleBroom.no_pgst' depends on axioms: [propext, Classical.choice, Quot.sound]
'DoubleBroom.classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'DoubleBroom.readout_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'DoubleBroom.two_sided' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The formal scope is the four-vertex central path with equal leaf counts.
The graph is specified by its full weighted matrix on the disjoint union
of the four path vertices and the two sets of leaves. No spectral data
are supplied as hypotheses. The statement uses a real-time matrix
exponential, a complex entry norm, and the supremum over nonnegative times.
No hypothesis of arithmetic independence is used.

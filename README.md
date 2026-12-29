# The transfer gap on normalized double brooms

[Read the paper](double-broom.pdf) · [LaTeX source](double-broom.tex) · [Lean proof](Broom.lean) · [Audit](AUDIT.md)

Start with a four-vertex path and attach `m` private leaves at each end.
The normalized Laplacian generates the walk. Put `d = m + 1`.
For every integer `m ≥ 2`, the hubs admit neither perfect nor pretty
good state transfer. If `M` is the supremal modulus of the transition
amplitude over nonnegative times, the formalized bounds are

```text
1 / (5408 d) ≤ 1 − M ≤ 1 / d.
```

At time `(3d − 1/2)π` the modulus is at least `1 − 1/d`. The probability
at every real time is at most `1 − 1/(2704 d)`.

## Reproduce the proof

Use Lean 4.19.0 via elan. The toolchain, mathlib revision and transitive
dependency revisions are pinned. Run from the repository root.

```sh
lake exe cache get
lake build Broom
lake env lean -j1 Audit.lean
```

The seven reports should list only `propext`, `Classical.choice` and
`Quot.sound`. The definitions and theorems are in namespace `DoubleBroom`.
Start with `classification`, `no_pst`, `probability_bound`, `readout_bound`
and `two_sided`. The final section of the paper maps proof steps to Lean.

## Rebuild the paper

Use a TeX Live installation with pdfLaTeX, NewTX, TikZ and the packages
listed in the source. No external figure files or bibliography tool are required.

```sh
pdflatex -halt-on-error double-broom.tex
pdflatex -halt-on-error double-broom.tex
```

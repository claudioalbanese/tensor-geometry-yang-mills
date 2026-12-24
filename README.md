# The Tensor Geometry of Yang–Mills

Preprint and Lean 4 companion library.

**Paper.** C. Albanese, *The Tensor Geometry of Yang–Mills*, December 2026 —
`paper/tensor-geometry-yang-mills.tex` (source) and
`paper/tensor-geometry-yang-mills.pdf`.

**Lean library.** `lean/` — the Lean 4 project `YangMills`, which formalises
the finite and algebraic statements on which the main theorem rests
(Theorem 11.1 of the paper and the table in its §11, "Machine verification").

## Layout

| path | contents |
|---|---|
| `paper/tensor-geometry-yang-mills.tex` | the preprint (amsart, self-contained bibliography) |
| `paper/tensor-geometry-yang-mills.pdf` | compiled preprint |
| `lean/` | Lean 4 project: `YangMills.lean`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `README.md` |
| `lean/YangMills/` | the eleven modules (see `lean/README.md` for the module map) |

## Building the Lean library

```
cd lean
lake exe cache get                 # once
lake build
lake env lean YangMills/Audit.lean # axiom audit
```

Toolchain `leanprover/lean4:v4.34.1`; Mathlib pinned at
`d13f23b723b8a846827a245b89c10fc7d3f11612`.  The audit shows that every
declaration depends only on `propext`, `Classical.choice`, `Quot.sound` — no
`sorry`, no extra axioms.

## What is formalised, and what is not

Formalised: the grading in the representation label (the one-column step, the
reachability bound, the level is the number of columns), the Casimir values and
floors for SU(2), SU(3), SU(4) and G₂, the general step lemma for a
compact simple group, and the closure of the circuit algebra for SU(2).

Not formalised: the analytic parts of the theorem — the dressing expansion and
its convergence criterion, the flow of the coupling, and the continuum limit.
The paper states these; the Lean code covers the finite statements they rest
on.

## Licence

- the paper (`paper/`): © 2026 Claudio Albanese, CC BY 4.0 — see `paper/LICENSE`;
- the Lean code (`lean/`): Apache License 2.0 — see `lean/LICENSE`.

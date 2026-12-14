# Unbounded index candidates for a quadratic foliation with a single invariant conic

Amos Poznanski · [Manuscript](paper.pdf) · [LaTeX source](paper.tex) · [Background](https://ic.ufrj.br/~collier/artigos/algoPoincare.pdf)

For an explicit quadratic field over the complex numbers, every nonzero homogeneous invariant form with a linear cofactor is a scalar multiple of a power of one irreducible conic. The only positive squarefree degree is two, yet every positive multiple of ten meets the stated index conditions.

## Proof idea

In the chart with h = y − x² the conic becomes h = 0. Restriction to this line and a transverse derivative constrain the possible cofactors. The local ratios at four rational nodes then give integer pairs that satisfy both index sums at arbitrarily large degrees.

## What Lean checks

- `Conic.coutinho` — The fixed field, its singularities, classification and index mismatch.

The theorem treats the fixed parameter θ = 1/5. It encodes the two sums and local bounds directly. The identification with the published algorithms, the local analytic construction and the family argument remain separate written arguments.

[Challenge.lean](Challenge.lean) defines the problem independently of [Solution.lean](Solution.lean). Each deliberate `sorry` in the challenge marks a target for Comparator. The solution contains the proofs. Section headings in the combined solution identify the earlier modules mentioned in the manuscript.

## Reproduce the checks

Use the pinned Lean and Mathlib versions in this repository. On Linux with elan, git, Python 3 and bubblewrap installed, run

```sh
lake exe cache get
lake build
bash verify-comparator.sh
```

The script uses Lean's Comparator and the bundled NanoDa and con-ron kernels. The GitHub Actions workflow runs the separate Palomar mechanical preflight. A local check alone does not establish registration.

[Supplementary computations](Supplement.zip) accompany the written argument. The supplement contains `audit.py` for arithmetic checks and `Family/` for the parameter experiments. These are separate from the Lean proof.

## Authorship and review

OpenAI ChatGPT and Codex assisted substantially with the mathematical arguments, computations, Lean proofs, checks and writing. Amos Poznanski directed the research. Specific model versions for the earlier work were not consistently recorded. The manuscript is a preprint. No independent peer review, priority or endorsement is claimed. [Formalization metadata](formalization.yaml) records the correspondence to the paper.

Copyright 2026 Amos Poznanski. Released under the [Apache License 2.0](LICENSE).

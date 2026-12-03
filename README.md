# Every Positive-Dimensional Smooth Manifold Admits a Map to $\mathbb{R}^2$ with Nowhere-Vanishing Differential: A Sard-Free Pigeonhole Proof in Lean 4

[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/manifold-nonvanishing-differential-r2/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/manifold-nonvanishing-differential-r2/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24772477.svg)](https://doi.org/10.5281/zenodo.24772477)
[![License: CC BY 4.0 / MIT](https://img.shields.io/badge/License-CC%20BY%204.0%20%2F%20MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blueviolet.svg)](lean/lean-toolchain)

**Authors:** `litangking` ([ORCID 0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), `yv bian` ([ORCID 0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264)), `hanhai bei` ([ORCID 0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X)), `freeman` ([ORCID 0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297)), `12gg` ([ORCID 0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703)), `YAN SANG` ([ORCID 0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572)), `JKLORI` ([ORCID 0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972)), `zorda` ([ORCID 0009-0003-7762-847X](https://orcid.org/0009-0003-7762-847X))  
**Affiliation:** Litang Academic Club (理塘学术俱乐部)  
**Preprint PDF:** [`paper/main.pdf`](paper/main.pdf)   · **Statement Audit:** [`DEVIATIONS.md`](DEVIATIONS.md)  
**Problem Reference:** [MathOverflow Question 423475](https://mathoverflow.net/questions/423475) (posed by `pureorapplied`; open-manifold case noted in comments by Igor Belegradek via Hirsch 1961; MSE cross-post noted by Moishe Kohan; formalized in Lean 4 by Sudharsan Rajendiran as `OMA.S_mo_423475.main` in `lefttosolve2/open-math-agents`)

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_mo_423475.lean`](lean/OMAStatements/S_mo_423475.lean) (third-party frozen statement by `Sudharsan Rajendiran`; see [`DEVIATIONS.md`](DEVIATIONS.md)):

```lean
theorem main :
    ∀ (n : ℕ), 1 ≤ n → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M],
      ∃ f : M → EuclideanSpace ℝ (Fin 2), ContMDiff (𝓡 n) (𝓡 2) ∞ f ∧
        ∀ x : M, mfderiv (𝓡 n) (𝓡 2) f x ≠ 0 := by
  sorry
```

## Main Result

We formally prove `OMA.S_mo_423475.main` (`OMA.solution`): for every integer $n \ge 1$ and every $n$-dimensional smooth ($C^\infty$), Hausdorff, second-countable manifold $M$ without boundary, there exists a smooth map $f : M \to \mathbb{R}^2$ such that `mfderiv (𝓡 n) (𝓡 2) f x ≠ 0` for every $x \in M$.

- **Sard-Free & Measure-Free Pigeonhole Core:** Rather than invoking Sard's theorem, Lebesgue measure, Morse theory, triangulations, or Thom's jet transversality theorem, `exists_small_avoid_lipschitz_closedBall` partitions $[-R, R]^n + c \supseteq \overline{B}(c, r)$ into $K^n = (CM)^n$ cells and samples $M^{2n}$ matrices in an $\varepsilon$-ball of $\mathcal{L}(\mathbb{R}^n, \mathbb{R}^2)$. Choosing $M = C + 1$ yields the strict covering-number gap
  $$K^n = C^n M^n < M^{2n} \qquad (n \ge 1),$$
  guaranteeing an operator $A$ with $\|A\|_{\mathrm{op}} < \varepsilon$ such that $g(y) + A \neq 0$ for all $y \in \overline{B}(c, r)$.
- **Single-Chart Bump Perturbation (`step_perturb`):** On any smooth bump chart $(b, \varphi)$ whose plateau interior $\operatorname{int}\{b = 1\}$ contains a compact set $K$, adding $h(x) = b(x) \cdot A(\varphi(x))$ with $\|A\|_{\mathrm{op}} < \varepsilon = m/(B+1)$ preserves $df_x \neq 0$ on a previously cleared compact set $P$ while clearing all critical points on $K$.
- **Locally Finite Global Assembly (`OMA.solution`):** Using Mathlib's `SmoothBumpCovering.exists_isSubordinate`, metrizability/normality shrinking, `Nat.rec`, and `finsum`, the global map $f_{\mathrm{final}}(x) = \sum^{\mathrm{f}}_k h_k(x)$ agrees with a finite partial sum on a neighborhood of every point, establishing smoothness and $df_{\mathrm{final}, x} \neq 0$ globally (with empty manifolds handled cleanly via `isEmptyElim`).
- **Kernel Hygiene:** `lean/mo-423475.lean` ($740$ lines, $38{,}846$ bytes, $7$ theorems/lemmas, $2$ definitions/structures, $0$ instances; SHA-256 `538bb2167951948d45d11c9c9d47f994f3817e79a9847b9770d306bf61637154`), zero `sorry`, zero `axiom`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only.

## Independent Reproduction (< 4 seconds)

```bash
# 1. Independently verify Lean hygiene, 7 exact rational/integer pigeonhole configurations (n = 1..5),
#    and explicit smooth-bump chart-gluing across S^1, S^2, T^2, and R^3 (16 charts, 10,213 points) (~3.85s)
python3 scripts/01_verify_artifact.py lean/mo-423475.lean lean/OMAStatements/S_mo_423475.lean reports/verification_report.json


# 2. Recompile paper/main.pdf from LaTeX source (requires tectonic)
python3 scripts/04_build_paper.py paper/main.tex
```

### Lean 4 Kernel Verification

```bash
cd lean
lake exe cache get
lake build OMAStatements.S_mo_423475
lake env lean mo-423475.lean
```

## Scope & Methodology Disclosure

- **Catalog Tier**: `formalization` (Substantial Formalization)
- **Statement Fidelity**: Exact match to MathOverflow #423475 for positive-dimensional smooth manifolds without boundary.
- **AI Assistance & Trust Boundary**: Open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, Lean 4 formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests solely on the Lean 4.33.1 kernel check against the frozen third-party statement (`OMA.S_mo_423475.main`) running publicly in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml) and the independent Python replay script. See [`DEVIATIONS.md`](DEVIATIONS.md).

## Repository Layout

| Path | Description |
|---|---|
| `paper/main.pdf`, `paper/main.tex`, `paper/refs.bib` | Publication-grade 11-page A4 preprint PDF & LaTeX/BibTeX source |
| `lean/mo-423475.lean`, `lean/OMAStatements/S_mo_423475.lean` | Self-contained Lean 4.33.1 proof & verbatim upstream statement |
| `scripts/01_verify_artifact.py` | Independent stdlib-only Python verifier (exact pigeonhole + $S^1, S^2, T^2, \mathbb{R}^3$ gluing) |
| `scripts/02_prior_art_audit.py` | Primary-source Zenodo / arXiv / OpenAlex / Left-to-Solve auditor |
| `scripts/03_review_harness.py` | Automated Claim-Evidence, Traceability, & Zenodo-readiness harness |
| `scripts/04_build_paper.py` | Tectonic LaTeX build + log QA + PNG previews |
| `scripts/05_publish_zenodo.py` | Zenodo REST API deposition & DOI publisher |
| `reports/` | Independent verification, prior-art, & review harness JSON reports |

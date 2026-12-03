# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-423475`
- **Catalog Tier**: `formalization` (Substantial Formalization)
- **Original Source**: [https://mathoverflow.net/questions/423475](https://mathoverflow.net/questions/423475) (Classical consequence of Thom transversality; Sard-free elementary Lean 4 proof)
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_423475.lean`](lean/OMAStatements/S_mo_423475.lean)
- **Statement Author**: `Sudharsan Rajendiran` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_mo_423475.main`
- **Verified Resolution**: `OMA.solution : type_of% @OMA.S_mo_423475.main` (`proof`)
- **Proof SHA-256**: `538bb2167951948d45d11c9c9d47f994f3817e79a9847b9770d306bf61637154`

## Frozen Main Theorem (`lean/OMAStatements/S_mo_423475.lean`)

```lean
theorem main :
    ∀ (n : ℕ), 1 ≤ n → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M],
      ∃ f : M → EuclideanSpace ℝ (Fin 2), ContMDiff (𝓡 n) (𝓡 2) ∞ f ∧
        ∀ x : M, mfderiv (𝓡 n) (𝓡 2) f x ≠ 0 := by
  sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: Exact match to MathOverflow #423475 for positive-dimensional smooth manifolds without boundary.
- **Proof Technique Summary**: Sard-free quantitative pigeonhole avoidance and smooth bump-chart perturbations (740 lines).

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-423475.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_mo_423475.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.

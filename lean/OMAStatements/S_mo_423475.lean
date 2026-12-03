import Mathlib

/-!
# Every manifold of positive dimension admits a map to ℝ² with nowhere-vanishing differential

Source: https://mathoverflow.net/questions/423475
Credit: Sudharsan Rajendiran

Motivated by a converse to Sard's theorem, the asker states the claim: for an arbitrary manifold X
with dim X ≥ 1 there is a (smooth) map f : X → ℝ² whose differential df_x is nonzero at every
point x, and says they believe it is true. We state that claim.

Formalisation conventions:
* A manifold of dimension n ≥ 1 is a Hausdorff, second-countable topological space modelled on
  EuclideanSpace ℝ (Fin n) with a C^∞ structure (no boundary); ℝ² is EuclideanSpace ℝ (Fin 2).
* The map f is C^∞ and its manifold derivative `mfderiv` is nonzero at every point.
-/

namespace OMA.S_mo_423475

open scoped Manifold ContDiff

theorem main :
    ∀ (n : ℕ), 1 ≤ n → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M],
      ∃ f : M → EuclideanSpace ℝ (Fin 2), ContMDiff (𝓡 n) (𝓡 2) ∞ f ∧
        ∀ x : M, mfderiv (𝓡 n) (𝓡 2) f x ≠ 0 := by
  sorry

end OMA.S_mo_423475

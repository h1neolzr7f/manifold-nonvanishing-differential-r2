import OMAStatements.S_mo_423475
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter Topology Manifold
open scoped ContDiff NNReal

namespace OMA.Mo423475

private lemma euclidean_norm_le_card_mul_of_forall_abs_le {m : ℕ}
    (u : EuclideanSpace ℝ (Fin m)) {B : ℝ} (hB : 0 ≤ B) (hu : ∀ i, |u i| ≤ B) :
    ‖u‖ ≤ (m : ℝ) * B := by
  have h1 : ‖u‖ ^ 2 ≤ ((m : ℝ) * B) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : Fin m, ‖u i‖ ^ 2 ≤ ∑ _i : Fin m, B ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Real.norm_eq_abs]
        nlinarith [hu i, abs_nonneg (u i)]
      _ = (m : ℝ) * B ^ 2 := by simp
      _ ≤ (m : ℝ) ^ 2 * B ^ 2 := by
        have hm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
          have : m ≤ m * m := Nat.le_mul_self m
          exact_mod_cast (by simpa [pow_two] using this : m ≤ m ^ 2)
        nlinarith [sq_nonneg B]
      _ = ((m : ℝ) * B) ^ 2 := by ring
  nlinarith [norm_nonneg u, mul_nonneg (Nat.cast_nonneg m) hB]

private noncomputable def matToCLM {n : ℕ} (v : Fin 2 × Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (WithLp.equiv 2 (Fin 2 → ℝ)).symm
        (fun i => ∑ j : Fin n, v (i, j) * w j)
      map_add' := fun w₁ w₂ => by
        ext i
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r w => by
        ext i
        simp [Finset.mul_sum, mul_left_comm] }

private lemma matToCLM_apply_single {n : ℕ} (v : Fin 2 × Fin n → ℝ) (i : Fin 2) (j : Fin n) :
    matToCLM v (EuclideanSpace.single j (1 : ℝ)) i = v (i, j) := by
  change (∑ k : Fin n, v (i, k) * (EuclideanSpace.single j (1 : ℝ)) k) = v (i, j)
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [hkj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma matToCLM_norm_le {n : ℕ} (v : Fin 2 × Fin n → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hv : ∀ p, |v p| ≤ δ) :
    ‖matToCLM v‖ ≤ 2 * (n : ℝ) * δ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have hcoord : ∀ i : Fin 2, |(matToCLM v w) i| ≤ (n : ℝ) * δ * ‖w‖ := fun i => by
    change |∑ j : Fin n, v (i, j) * w j| ≤ (n : ℝ) * δ * ‖w‖
    calc
      |∑ j : Fin n, v (i, j) * w j| ≤ ∑ j : Fin n, |v (i, j) * w j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |v (i, j)| * |w j| := by simp_rw [abs_mul]
      _ ≤ ∑ _j : Fin n, δ * ‖w‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hwj : |w j| ≤ ‖w‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w j
        exact mul_le_mul (hv (i, j)) hwj (abs_nonneg _) hδ
      _ = (n : ℝ) * δ * ‖w‖ := by simp [mul_assoc]
  have h2 := euclidean_norm_le_card_mul_of_forall_abs_le (matToCLM v w)
    (by positivity) hcoord
  simpa [mul_assoc] using h2

private lemma exists_small_avoid_lipschitz_closedBall
    {n : ℕ} (hn : 1 ≤ n) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 ≤ r)
    (g : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
    (L : ℝ≥0) (hg : LipschitzOnWith L g (Metric.closedBall c r))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      ‖A‖ < ε ∧ ∀ y ∈ Metric.closedBall c r, g y + A ≠ 0 := by
  set R : ℝ := r + 1
  have hR : 0 < R := by positivity
  set δ : ℝ := ε / (2 * (n : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  set L' : ℝ := (L : ℝ) * (n : ℝ) + 1
  have hL' : 0 < L' := by positivity
  set C : ℕ := Nat.ceil (2 * L' * R / δ) + 1
  have hC_pos : 0 < C := Nat.succ_pos _
  have hC_gt : 2 * L' * R / δ < (C : ℝ) := by
    have h1 : 2 * L' * R / δ ≤ (Nat.ceil (2 * L' * R / δ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 * L' * R / δ) : ℝ) < (C : ℝ) := by
      simp [C]
    linarith
  set M : ℕ := C + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hC_lt_M : C < M := Nat.lt_succ_self C
  set K : ℕ := C * M
  have hK_pos : 0 < K := Nat.mul_pos hC_pos hM_pos
  let grid : (Fin 2 × Fin n → Fin M) → (Fin 2 × Fin n → ℝ) :=
    fun q p => -(δ / 2) + (δ / (M : ℝ)) * (q p : ℝ)
  have hgrid_bound : ∀ q p, |grid q p| ≤ δ := fun q p => by
    have hq_nonneg : (0 : ℝ) ≤ (q p : ℝ) := Nat.cast_nonneg _
    have hq_lt : (q p : ℝ) < (M : ℝ) := Nat.cast_lt.mpr (q p).isLt
    have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hterm_nonneg : 0 ≤ (δ / (M : ℝ)) * (q p : ℝ) := by positivity
    have hterm_lt : (δ / (M : ℝ)) * (q p : ℝ) < δ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hM_real]
      nlinarith
    rw [abs_le]
    constructor <;> dsimp [grid] <;> linarith
  by_contra h_all
  push Not at h_all
  have h_hit : ∀ q : Fin 2 × Fin n → Fin M,
      ∃ y ∈ Metric.closedBall c r, g y + matToCLM (fun p => -grid q p) = 0 := by
    intro q
    have hnorm : ‖matToCLM (fun p => -grid q p)‖ < ε := by
      have hle : ‖matToCLM (fun p => -grid q p)‖ ≤ 2 * (n : ℝ) * δ :=
        matToCLM_norm_le _ hδ.le (fun p => by simpa [abs_neg] using hgrid_bound q p)
      have hlt : 2 * (n : ℝ) * δ < ε := by
        dsimp [δ]
        rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 1)]
        nlinarith
      exact lt_of_le_of_lt hle hlt
    exact h_all (matToCLM (fun p => -grid q p)) hnorm
  choose Y hY_mem hY_eq using h_hit
  have hY_entry : ∀ q (p : Fin 2 × Fin n),
      g (Y q) (EuclideanSpace.single p.2 (1 : ℝ)) p.1 = grid q p := by
    intro q p
    have h0 : (g (Y q) + matToCLM (fun p => -grid q p)) (EuclideanSpace.single p.2 (1 : ℝ)) p.1 = 0 := by
      rw [hY_eq q]
      rfl
    have h1 : g (Y q) (EuclideanSpace.single p.2 (1 : ℝ)) p.1 +
        matToCLM (fun p => -grid q p) (EuclideanSpace.single p.2 (1 : ℝ)) p.1 = 0 := by
      simpa using h0
    rw [matToCLM_apply_single] at h1
    linarith
  let cell : EuclideanSpace ℝ (Fin n) → (Fin n → Fin K) := fun y j =>
    ⟨min (K - 1) (Nat.floor (((y j - c j) + R) / (2 * R) * (K : ℝ))),
      Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hK_pos Nat.one_pos)⟩
  have hcell_inj : Function.Injective (fun q => cell (Y q)) := by
    intro q₁ q₂ hcell
    by_contra hne
    have ⟨p, hp⟩ : ∃ p, q₁ p ≠ q₂ p := by
      by_contra h
      push Not at h
      exact hne (funext h)
    have hcoord_close : ∀ j : Fin n, |(Y q₁ - Y q₂) j| ≤ 2 * R / (K : ℝ) := by
      intro j
      have hK_real : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
      have h_in : ∀ q, 0 ≤ ((Y q j - c j) + R) / (2 * R) * (K : ℝ) ∧
          ((Y q j - c j) + R) / (2 * R) * (K : ℝ) ≤ (K : ℝ) := by
        intro q
        have hdist : ‖Y q - c‖ ≤ r := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hY_mem q
        have hj : |Y q j - c j| ≤ R := by
          have h1 : |Y q j - c j| ≤ ‖Y q - c‖ := by
            simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (Y q - c) j
          linarith
        have hj' := abs_le.mp hj
        constructor
        · have : 0 ≤ (Y q j - c j) + R := by linarith
          positivity
        · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * R)]
          nlinarith
      have h_bounds : ∀ q,
          ((cell (Y q) j : ℕ) : ℝ) ≤ ((Y q j - c j) + R) / (2 * R) * (K : ℝ) ∧
          ((Y q j - c j) + R) / (2 * R) * (K : ℝ) ≤ ((cell (Y q) j : ℕ) : ℝ) + 1 := by
        intro q
        set t : ℝ := ((Y q j - c j) + R) / (2 * R) * (K : ℝ)
        have ht0 : 0 ≤ t := (h_in q).1
        have htK : t ≤ (K : ℝ) := (h_in q).2
        change ((min (K - 1) ⌊t⌋₊ : ℕ) : ℝ) ≤ t ∧ t ≤ ((min (K - 1) ⌊t⌋₊ : ℕ) : ℝ) + 1
        constructor
        · calc
            ((min (K - 1) ⌊t⌋₊ : ℕ) : ℝ) ≤ (⌊t⌋₊ : ℝ) := by
              exact_mod_cast Nat.min_le_right (K - 1) ⌊t⌋₊
            _ ≤ t := Nat.floor_le ht0
        · by_cases hle : ⌊t⌋₊ ≤ K - 1
          · rw [Nat.min_eq_right hle]
            exact (Nat.lt_floor_add_one t).le
          · rw [Nat.min_eq_left (Nat.le_of_not_le hle)]
            have hK1 : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
              rw [Nat.cast_sub hK_pos, Nat.cast_one]
              ring
            linarith
      have heq_j : (cell (Y q₁) j : ℕ) = (cell (Y q₂) j : ℕ) :=
        congrArg Fin.val (congrFun hcell j)
      have hb1 := h_bounds q₁
      have hb2 := h_bounds q₂
      rw [heq_j] at hb1
      have hdiff_t :
          |((Y q₁ j - c j) + R) / (2 * R) * (K : ℝ) -
            ((Y q₂ j - c j) + R) / (2 * R) * (K : ℝ)| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      have hsimp :
          ((Y q₁ j - c j) + R) / (2 * R) * (K : ℝ) -
            ((Y q₂ j - c j) + R) / (2 * R) * (K : ℝ) =
          (Y q₁ j - Y q₂ j) * ((K : ℝ) / (2 * R)) := by
        field_simp [hR.ne']
        ring
      rw [hsimp, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (K : ℝ) / (2 * R))] at hdiff_t
      have hres : |Y q₁ j - Y q₂ j| ≤ 2 * R / (K : ℝ) := by
        rw [le_div_iff₀ hK_real]
        rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < 2 * R)] at hdiff_t
        linarith
      simpa [PiLp.sub_apply] using hres
    have hnorm_Y : dist (Y q₁) (Y q₂) ≤ (n : ℝ) * (2 * R / (K : ℝ)) := by
      rw [dist_eq_norm]
      exact euclidean_norm_le_card_mul_of_forall_abs_le (Y q₁ - Y q₂) (by positivity) hcoord_close
    have hg_close : |grid q₁ p - grid q₂ p| ≤ L' * (2 * R / (K : ℝ)) := by
      rw [← hY_entry q₁ p, ← hY_entry q₂ p]
      have h1 : |g (Y q₁) (EuclideanSpace.single p.2 (1 : ℝ)) p.1 -
          g (Y q₂) (EuclideanSpace.single p.2 (1 : ℝ)) p.1| ≤
          ‖(g (Y q₁) - g (Y q₂)) (EuclideanSpace.single p.2 (1 : ℝ))‖ := by
        simpa [Real.norm_eq_abs, PiLp.sub_apply] using
          PiLp.norm_apply_le ((g (Y q₁) - g (Y q₂)) (EuclideanSpace.single p.2 (1 : ℝ))) p.1
      have h2 : ‖(g (Y q₁) - g (Y q₂)) (EuclideanSpace.single p.2 (1 : ℝ))‖ ≤
          ‖g (Y q₁) - g (Y q₂)‖ * ‖EuclideanSpace.single p.2 (1 : ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have hsingle : ‖EuclideanSpace.single p.2 (1 : ℝ)‖ = 1 := by
        simp
      rw [hsingle, mul_one] at h2
      have hlip : ‖g (Y q₁) - g (Y q₂)‖ ≤ (L : ℝ) * dist (Y q₁) (Y q₂) := by
        rw [← dist_eq_norm]
        exact hg.dist_le_mul (Y q₁) (hY_mem q₁) (Y q₂) (hY_mem q₂)
      have h3 : (L : ℝ) * dist (Y q₁) (Y q₂) ≤ L' * (2 * R / (K : ℝ)) := by
        have hL_nonneg : (0 : ℝ) ≤ (L : ℝ) := L.coe_nonneg
        calc
          (L : ℝ) * dist (Y q₁) (Y q₂) ≤ (L : ℝ) * ((n : ℝ) * (2 * R / (K : ℝ))) :=
            mul_le_mul_of_nonneg_left hnorm_Y hL_nonneg
          _ = ((L : ℝ) * (n : ℝ)) * (2 * R / (K : ℝ)) := by ring
          _ ≤ L' * (2 * R / (K : ℝ)) := by
            have : (L : ℝ) * (n : ℝ) ≤ L' := by dsimp [L']; linarith
            exact mul_le_mul_of_nonneg_right this (by positivity)
      linarith
    have hgrid_far : δ / (M : ℝ) ≤ |grid q₁ p - grid q₂ p| := by
      have hval_ne : (q₁ p : ℕ) ≠ (q₂ p : ℕ) := fun h => hp (Fin.ext h)
      have hdiff_ge : (1 : ℝ) ≤ |(q₁ p : ℝ) - (q₂ p : ℝ)| := by
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · have : ((q₁ p : ℕ) : ℝ) + 1 ≤ ((q₂ p : ℕ) : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]
          linarith
        · have : ((q₂ p : ℕ) : ℝ) + 1 ≤ ((q₁ p : ℕ) : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]
          linarith
      have hsimp : grid q₁ p - grid q₂ p = (δ / (M : ℝ)) * ((q₁ p : ℝ) - (q₂ p : ℝ)) := by
        dsimp [grid]; ring
      rw [hsimp, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < δ / (M : ℝ))]
      nlinarith [div_pos hδ (Nat.cast_pos.mpr hM_pos)]
    have hlt_strict : L' * (2 * R / (K : ℝ)) < δ / (M : ℝ) := by
      have hC_real : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC_pos
      have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
      have hK_eq : (K : ℝ) = (C : ℝ) * (M : ℝ) := by simp [K]
      rw [hK_eq]
      have h1 : 2 * L' * R < (C : ℝ) * δ := (div_lt_iff₀ hδ).mp hC_gt
      have h2 : L' * (2 * R / ((C : ℝ) * (M : ℝ))) = (2 * L' * R) / ((C : ℝ) * (M : ℝ)) := by ring
      rw [h2, div_lt_div_iff₀ (by positivity) hM_real]
      nlinarith
    linarith
  have hcard := Fintype.card_le_of_injective _ hcell_inj
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin] at hcard
  have hpow_lt : K ^ n < M ^ (2 * n) := by
    calc
      K ^ n = (C * M) ^ n := rfl
      _ = C ^ n * M ^ n := Nat.mul_pow C M n
      _ < M ^ n * M ^ n :=
        Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hC_lt_M (by omega)) (Nat.pow_pos hM_pos)
      _ = M ^ (n + n) := (Nat.pow_add M n n).symm
      _ = M ^ (2 * n) := by rw [two_mul]
  omega

private lemma mfderiv_ne_zero_iff_fderiv_comp_symm
    {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] {c x : M}
    (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) c).source)
    {f : M → EuclideanSpace ℝ (Fin 2)} (hf : ContMDiff (𝓡 n) (𝓡 2) ∞ f) :
    mfderiv (𝓡 n) (𝓡 2) f x ≠ 0 ↔
      fderiv ℝ (f ∘ (extChartAt (𝓡 n) c).symm) (extChartAt (𝓡 n) c x) ≠ 0 := by
  let φ := extChartAt (𝓡 n) c
  have hx_src : x ∈ φ.source := by simpa [φ] using hx
  have hy_tgt : φ x ∈ φ.target := φ.map_source hx_src
  have hφ_symm_eq : φ.symm (φ x) = x := φ.left_inv hx_src
  have hopen_src : IsOpen φ.source := isOpen_extChartAt_source c
  have hopen_tgt : IsOpen φ.target := isOpen_extChartAt_target c
  have hf_mdiff : MDifferentiableAt (𝓡 n) (𝓡 2) f x :=
    (hf.mdifferentiable (by simp)) x
  have hφ_mdiff : MDifferentiableAt (𝓡 n) (𝓡 n) φ x :=
    ((contMDiffOn_extChartAt (I := 𝓡 n) (n := ∞) (x := c)).contMDiffAt
      ((chartAt (EuclideanSpace ℝ (Fin n)) c).open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hφs_mdiff : MDifferentiableAt (𝓡 n) (𝓡 n) φ.symm (φ x) :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) c).contMDiffAt
      (hopen_tgt.mem_nhds hy_tgt)).mdifferentiableAt (by simp)
  have hf_mdiff' : MDifferentiableAt (𝓡 n) (𝓡 2) f (φ.symm (φ x)) := by
    rwa [hφ_symm_eq]
  have hcomp_mdiff : MDifferentiableAt (𝓡 n) (𝓡 2) (f ∘ φ.symm) (φ x) :=
    hf_mdiff'.comp (φ x) hφs_mdiff
  have h_fwd : fderiv ℝ (f ∘ φ.symm) (φ x) =
      (mfderiv (𝓡 n) (𝓡 2) f (φ.symm (φ x))).comp (mfderiv (𝓡 n) (𝓡 n) φ.symm (φ x)) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp (φ x) hf_mdiff' hφs_mdiff
  have h_ev : (f ∘ φ.symm) ∘ φ =ᶠ[𝓝 x] f := by
    filter_upwards [hopen_src.mem_nhds hx_src] with z hz
    simp only [Function.comp_apply, φ.left_inv hz]
  have h_bwd : mfderiv (𝓡 n) (𝓡 2) f x =
      (fderiv ℝ (f ∘ φ.symm) (φ x)).comp (mfderiv (𝓡 n) (𝓡 n) φ x) := by
    rw [← h_ev.mfderiv_eq, ← mfderiv_eq_fderiv]
    exact mfderiv_comp x hcomp_mdiff hφ_mdiff
  constructor
  · intro hne hzero
    apply hne
    rw [h_bwd, hzero]
    exact ContinuousLinearMap.zero_comp _
  · intro hne hzero
    apply hne
    have hzero' : mfderiv (𝓡 n) (𝓡 2) f (φ.symm (φ x)) = 0 := by
      rwa [hφ_symm_eq]
    rw [h_fwd, hzero']
    exact ContinuousLinearMap.zero_comp _

private lemma step_perturb
    {n : ℕ} (hn : 1 ≤ n) {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {f : M → EuclideanSpace ℝ (Fin 2)} (hf : ContMDiff (𝓡 n) (𝓡 2) ∞ f)
    {P : Set M} (hP_comp : IsCompact P)
    (hP_nz : ∀ x ∈ P, mfderiv (𝓡 n) (𝓡 2) f x ≠ 0)
    {c : M} (b : SmoothBumpFunction (𝓡 n) c)
    {K : Set M} (hK_comp : IsCompact K) (hK_sub : K ⊆ interior {x | b x = 1}) :
    ∃ h : M → EuclideanSpace ℝ (Fin 2),
      ContMDiff (𝓡 n) (𝓡 2) ∞ h ∧
      Function.support h ⊆ Function.support b ∧
      ∀ x ∈ P ∪ K, mfderiv (𝓡 n) (𝓡 2) (f + h) x ≠ 0 := by
  let φ := extChartAt (𝓡 n) c
  have hopen_tgt : IsOpen φ.target := isOpen_extChartAt_target c
  have hopen_src : IsOpen φ.source := isOpen_extChartAt_source c
  have hφ_cont : ContinuousOn φ φ.source := continuousOn_extChartAt c
  have hcomp_smooth : ContDiffOn ℝ ∞ (f ∘ φ.symm) φ.target := by
    have h1 : ContMDiffOn (𝓡 n) (𝓡 2) ∞ (f ∘ φ.symm) φ.target :=
      hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)
    exact contMDiffOn_iff_contDiffOn.mp h1
  have hg_smooth : ContDiffOn ℝ ∞ (fderiv ℝ (f ∘ φ.symm)) φ.target :=
    hcomp_smooth.fderiv_of_isOpen hopen_tgt (by simp)
  -- Step 1: Compact set S = tsupport b ∩ P inside chart source
  set S : Set M := tsupport b ∩ P
  have hS_comp : IsCompact S := b.hasCompactSupport.inter_right hP_comp.isClosed
  have hS_sub_src : S ⊆ φ.source := Subset.trans inter_subset_left b.tsupport_subset_extChartAt_source
  set S' : Set (EuclideanSpace ℝ (Fin n)) := φ '' S
  have hS'_comp : IsCompact S' := hS_comp.image_of_continuousOn (hφ_cont.mono hS_sub_src)
  have hS'_sub_tgt : S' ⊆ φ.target := by
    rintro y ⟨x, hx, rfl⟩
    exact φ.map_source (hS_sub_src hx)
  -- Choose ε > 0 preserving nonvanishing derivative on S'
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧
      ∀ y ∈ S', ∀ A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2),
        ‖A‖ < ε →
        ‖fderiv ℝ (fun z => b.toContDiffBump z • A z) y‖ < ‖fderiv ℝ (f ∘ φ.symm) y‖ := by
    by_cases hne : S'.Nonempty
    · have hcont_g : ContinuousOn (fun y => ‖fderiv ℝ (f ∘ φ.symm) y‖) S' :=
        (hg_smooth.continuousOn.mono hS'_sub_tgt).norm
      obtain ⟨y_min, hy_min_mem, hy_min⟩ := hS'_comp.exists_isMinOn hne hcont_g
      have hm_pos : 0 < ‖fderiv ℝ (f ∘ φ.symm) y_min‖ := by
        obtain ⟨x_min, hx_min_S, rfl⟩ := hy_min_mem
        have hx_src : x_min ∈ (chartAt (EuclideanSpace ℝ (Fin n)) c).source := by
          simpa [φ] using hS_sub_src hx_min_S
        have hnz : fderiv ℝ (f ∘ φ.symm) (φ x_min) ≠ 0 :=
          (mfderiv_ne_zero_iff_fderiv_comp_symm hx_src hf).mp (hP_nz x_min hx_min_S.2)
        exact norm_pos_iff.mpr hnz
      have hb_smooth : ContDiff ℝ ∞ (b.toContDiffBump : EuclideanSpace ℝ (Fin n) → ℝ) :=
        b.toContDiffBump.contDiff
      have hcont_B : Continuous (fun y : EuclideanSpace ℝ (Fin n) =>
          ‖fderiv ℝ (b.toContDiffBump : EuclideanSpace ℝ (Fin n) → ℝ) y‖ * ‖y‖ +
            |b.toContDiffBump y|) := by
        have h1 : Continuous (fderiv ℝ (b.toContDiffBump : EuclideanSpace ℝ (Fin n) → ℝ)) :=
          (hb_smooth.fderiv_right (m := 0) (by simp)).continuous
        exact (h1.norm.mul continuous_norm).add hb_smooth.continuous.abs
      obtain ⟨y_max, _, hy_max⟩ := hS'_comp.exists_isMaxOn hne hcont_B.continuousOn
      set m : ℝ := ‖fderiv ℝ (f ∘ φ.symm) y_min‖
      set B : ℝ := ‖fderiv ℝ (b.toContDiffBump : EuclideanSpace ℝ (Fin n) → ℝ) y_max‖ * ‖y_max‖ +
        |b.toContDiffBump y_max|
      have hB_nonneg : 0 ≤ B := by positivity
      refine ⟨m / (B + 1), by positivity, fun y hy A hA => ?_⟩
      have hb_diff : HasFDerivAt (b.toContDiffBump : EuclideanSpace ℝ (Fin n) → ℝ)
          (fderiv ℝ (b.toContDiffBump : EuclideanSpace ℝ (Fin n) → ℝ) y) y :=
        (hb_smooth.differentiable (by simp) y).hasFDerivAt
      have hA_diff : HasFDerivAt (fun z => A z) A y := A.hasFDerivAt
      have hderiv := hb_diff.smul hA_diff
      change ‖fderiv ℝ ((b.toContDiffBump : EuclideanSpace ℝ (Fin n) → ℝ) • fun z => A z) y‖ < _
      rw [hderiv.fderiv]
      have hsmulRight_le :
          ‖(fderiv ℝ (b.toContDiffBump : EuclideanSpace ℝ (Fin n) → ℝ) y).smulRight (A y)‖ ≤
            ‖fderiv ℝ (b.toContDiffBump : EuclideanSpace ℝ (Fin n) → ℝ) y‖ * ‖A y‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        simp only [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
        calc
          |(fderiv ℝ (b.toContDiffBump : EuclideanSpace ℝ (Fin n) → ℝ) y) v| * ‖A y‖
            ≤ (‖fderiv ℝ (b.toContDiffBump : EuclideanSpace ℝ (Fin n) → ℝ) y‖ * ‖v‖) * ‖A y‖ := by
              gcongr
              simpa [Real.norm_eq_abs] using
                ContinuousLinearMap.le_opNorm
                  (fderiv ℝ (b.toContDiffBump : EuclideanSpace ℝ (Fin n) → ℝ) y) v
          _ = ‖fderiv ℝ (b.toContDiffBump : EuclideanSpace ℝ (Fin n) → ℝ) y‖ * ‖A y‖ * ‖v‖ := by
              ring
      have hnorm1 : ‖b.toContDiffBump y • A +
          (fderiv ℝ (b.toContDiffBump : EuclideanSpace ℝ (Fin n) → ℝ) y).smulRight (A y)‖ ≤
          (‖fderiv ℝ (b.toContDiffBump : EuclideanSpace ℝ (Fin n) → ℝ) y‖ * ‖y‖ +
            |b.toContDiffBump y|) * ‖A‖ := by
        calc
          ‖b.toContDiffBump y • A +
              (fderiv ℝ (b.toContDiffBump : EuclideanSpace ℝ (Fin n) → ℝ) y).smulRight (A y)‖
            ≤ ‖b.toContDiffBump y • A‖ +
              ‖(fderiv ℝ (b.toContDiffBump : EuclideanSpace ℝ (Fin n) → ℝ) y).smulRight (A y)‖ :=
            norm_add_le _ _
          _ ≤ |b.toContDiffBump y| * ‖A‖ +
              ‖fderiv ℝ (b.toContDiffBump : EuclideanSpace ℝ (Fin n) → ℝ) y‖ * ‖A y‖ := by
            gcongr
            rw [norm_smul, Real.norm_eq_abs]
          _ ≤ |b.toContDiffBump y| * ‖A‖ +
              ‖fderiv ℝ (b.toContDiffBump : EuclideanSpace ℝ (Fin n) → ℝ) y‖ * (‖A‖ * ‖y‖) := by
            gcongr
            exact ContinuousLinearMap.le_opNorm A y
          _ = (‖fderiv ℝ (b.toContDiffBump : EuclideanSpace ℝ (Fin n) → ℝ) y‖ * ‖y‖ +
              |b.toContDiffBump y|) * ‖A‖ := by ring
      have hBy : ‖fderiv ℝ (b.toContDiffBump : EuclideanSpace ℝ (Fin n) → ℝ) y‖ * ‖y‖ +
          |b.toContDiffBump y| ≤ B := hy_max hy
      have hmy : m ≤ ‖fderiv ℝ (f ∘ φ.symm) y‖ := hy_min hy
      have hbound : B * ‖A‖ < m := by
        calc
          B * ‖A‖ ≤ B * (m / (B + 1)) := by
            by_cases hB0 : B = 0
            · simp [hB0]
            · exact (mul_lt_mul_of_pos_left hA (lt_of_le_of_ne hB_nonneg (Ne.symm hB0))).le
          _ < m := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < B + 1)]
            nlinarith
      calc
        ‖b.toContDiffBump y • A +
            (fderiv ℝ (b.toContDiffBump : EuclideanSpace ℝ (Fin n) → ℝ) y).smulRight (A y)‖
          ≤ (‖fderiv ℝ (b.toContDiffBump : EuclideanSpace ℝ (Fin n) → ℝ) y‖ * ‖y‖ +
              |b.toContDiffBump y|) * ‖A‖ := hnorm1
        _ ≤ B * ‖A‖ := mul_le_mul_of_nonneg_right hBy (norm_nonneg A)
        _ < m := hbound
        _ ≤ ‖fderiv ℝ (f ∘ φ.symm) y‖ := hmy
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun y hy => by simp [hne] at hy⟩
  obtain ⟨ε, hε, hε_prop⟩ := hε_ex
  -- Step 2: Fit φ '' K into closedBall (φ c) r with r < b.rOut
  have hK_sub_supp : K ⊆ Function.support b := fun x hx => by
    have hx1 : b x = 1 := show x ∈ {z | b z = 1} from interior_subset (hK_sub hx)
    simp [Function.mem_support, hx1]
  have hK_sub_src : K ⊆ φ.source := fun x hx => by
    have := b.support_subset_source (hK_sub_supp hx)
    simpa [φ] using this
  have hK'_sub_ball : φ '' K ⊆ Metric.ball (φ c) b.rOut := by
    rintro y ⟨x, hx, rfl⟩
    have hx_s : x ∈ Function.support b := hK_sub_supp hx
    rw [b.support_eq_inter_preimage] at hx_s
    exact hx_s.2
  have hK'_comp : IsCompact (φ '' K) := hK_comp.image_of_continuousOn (hφ_cont.mono hK_sub_src)
  have hr_ex : ∃ r : ℝ, 0 ≤ r ∧ r < b.rOut ∧ φ '' K ⊆ Metric.closedBall (φ c) r := by
    by_cases hne : (φ '' K).Nonempty
    · have hcont : ContinuousOn (fun y => dist y (φ c)) (φ '' K) :=
        (continuous_id.dist continuous_const).continuousOn
      obtain ⟨y₀, hy₀_mem, hy₀_max⟩ := hK'_comp.exists_isMaxOn hne hcont
      refine ⟨dist y₀ (φ c), dist_nonneg, hK'_sub_ball hy₀_mem, fun y hy => ?_⟩
      exact hy₀_max hy
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, le_rfl, b.rOut_pos, by simp [hne]⟩
  obtain ⟨r, hr_nonneg, hr_lt, hK'_sub_cb⟩ := hr_ex
  have hcb_sub_tgt : Metric.closedBall (φ c) r ⊆ φ.target := by
    intro y hy
    have hball : y ∈ Metric.ball (φ c) b.rOut := lt_of_le_of_lt hy hr_lt
    have hsub := b.ball_subset
    have hmem : y ∈ Metric.ball (φ c) b.rOut ∩ range (𝓡 n) := ⟨hball, by simp⟩
    exact hsub hmem
  -- Step 3: Lipschitz bound for g = fderiv (f ∘ φ.symm) on closedBall (φ c) r
  have hg_lip : ∃ L : ℝ≥0, LipschitzOnWith L (fderiv ℝ (f ∘ φ.symm)) (Metric.closedBall (φ c) r) := by
    have hg_diff : ∀ y ∈ Metric.closedBall (φ c) r,
        DifferentiableAt ℝ (fderiv ℝ (f ∘ φ.symm)) y := fun y hy =>
      ((hg_smooth.contDiffAt (hopen_tgt.mem_nhds (hcb_sub_tgt hy))).differentiableAt (by simp))
    have hdg_cont : ContinuousOn (fun y => ‖fderiv ℝ (fderiv ℝ (f ∘ φ.symm)) y‖₊)
        (Metric.closedBall (φ c) r) :=
      ((hg_smooth.fderiv_of_isOpen (m := 0) hopen_tgt (by simp)).continuousOn.mono hcb_sub_tgt).nnnorm
    have hcb_ne : (Metric.closedBall (φ c) r).Nonempty := ⟨φ c, Metric.mem_closedBall_self hr_nonneg⟩
    obtain ⟨y₀, _, hy₀_max⟩ := (isCompact_closedBall (φ c) r).exists_isMaxOn hcb_ne hdg_cont
    refine ⟨‖fderiv ℝ (fderiv ℝ (f ∘ φ.symm)) y₀‖₊, ?_⟩
    exact (convex_closedBall (φ c) r).lipschitzOnWith_of_nnnorm_fderiv_le hg_diff
      (fun y hy => hy₀_max hy)
  obtain ⟨L, hL⟩ := hg_lip
  -- Step 4: Apply pigeonhole lemma to pick A
  obtain ⟨A, hA_norm, hA_avoid⟩ :=
    exists_small_avoid_lipschitz_closedBall hn (φ c) r hr_nonneg
      (fderiv ℝ (f ∘ φ.symm)) L hL ε hε
  -- Step 5: Define h(x) = b(x) • A(φ(x)) and verify all properties
  let h : M → EuclideanSpace ℝ (Fin 2) := fun x => b x • A (φ x)
  have hh_smooth : ContMDiff (𝓡 n) (𝓡 2) ∞ h := by
    intro x
    by_cases hx : x ∈ tsupport b
    · have hx_src : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) c).source :=
        b.tsupport_subset_chartAt_source hx
      have hφ_at : ContMDiffAt (𝓡 n) (𝓡 n) ∞ φ x :=
        (contMDiffOn_extChartAt (I := 𝓡 n) (n := ∞) (x := c)).contMDiffAt
          ((chartAt (EuclideanSpace ℝ (Fin n)) c).open_source.mem_nhds hx_src)
      have hA_at : ContMDiffAt (𝓡 n) (𝓡 2) ∞ A (φ x) := A.contMDiff.contMDiffAt
      exact b.contMDiff.contMDiffAt.smul (hA_at.comp x hφ_at)
    · have h0 : h =ᶠ[𝓝 x] 0 := by
        have hb0 : b =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
        filter_upwards [hb0] with z hz
        simp [h, hz]
      exact (contMDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin 2)))).congr_of_eventuallyEq h0
  have hh_supp : Function.support h ⊆ Function.support b :=
    Function.support_smul_subset_left b (fun x => A (φ x))
  have hfh_smooth : ContMDiff (𝓡 n) (𝓡 2) ∞ (f + h) := hf.add hh_smooth
  refine ⟨h, hh_smooth, hh_supp, ?_⟩
  intro x hx
  rcases hx with hxP | hxK
  · by_cases hxb : x ∈ tsupport b
    · have hxS : x ∈ S := ⟨hxb, hxP⟩
      have hx_src : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) c).source := by
        simpa [φ] using hS_sub_src hxS
      rw [mfderiv_ne_zero_iff_fderiv_comp_symm hx_src hfh_smooth]
      have hy_tgt : φ x ∈ φ.target := φ.map_source (hS_sub_src hxS)
      have hev : (f + h) ∘ φ.symm =ᶠ[𝓝 (φ x)]
          (f ∘ φ.symm) + (fun z => b.toContDiffBump z • A z) := by
        filter_upwards [hopen_tgt.mem_nhds hy_tgt] with z hz
        have hzs : φ.symm z ∈ (chartAt (EuclideanSpace ℝ (Fin n)) c).source := by
          simpa [φ] using φ.map_target hz
        simp only [Function.comp_apply, Pi.add_apply, h, b.eqOn_source hzs]
        change f (φ.symm z) + b.toContDiffBump (φ (φ.symm z)) • A (φ (φ.symm z)) =
          f (φ.symm z) + b.toContDiffBump z • A z
        rw [φ.right_inv hz]
      rw [hev.fderiv_eq]
      have hd1 : DifferentiableAt ℝ (f ∘ φ.symm) (φ x) :=
        (hcomp_smooth.contDiffAt (hopen_tgt.mem_nhds hy_tgt)).differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ (fun z => b.toContDiffBump z • A z) (φ x) :=
        ((b.toContDiffBump.contDiff (n := 1)).differentiable (by simp) (φ x)).smul A.differentiableAt
      rw [fderiv_add hd1 hd2]
      have hlt := hε_prop (φ x) ⟨x, hxS, rfl⟩ A hA_norm
      intro hzero
      have heq : fderiv ℝ (f ∘ φ.symm) (φ x) = -fderiv ℝ (fun z => b.toContDiffBump z • A z) (φ x) :=
        eq_neg_of_add_eq_zero_left hzero
      rw [heq, norm_neg] at hlt
      exact lt_irrefl _ hlt
    · have h0 : f + h =ᶠ[𝓝 x] f := by
        have hb0 : b =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxb
        filter_upwards [hb0] with z hz
        simp [h, hz]
      rw [h0.mfderiv_eq]
      exact hP_nz x hxP
  · have hx_src : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) c).source := by
      simpa [φ] using hK_sub_src hxK
    rw [mfderiv_ne_zero_iff_fderiv_comp_symm hx_src hfh_smooth]
    have hy_tgt : φ x ∈ φ.target := φ.map_source (hK_sub_src hxK)
    have hb1 : b =ᶠ[𝓝 x] 1 := by
      filter_upwards [isOpen_interior.mem_nhds (hK_sub hxK)] with z hz
      have hzm : z ∈ {w | b w = 1} := interior_subset hz
      exact hzm
    have hφs_cont : ContinuousAt φ.symm (φ x) :=
      (continuousOn_extChartAt_symm c).continuousAt (hopen_tgt.mem_nhds hy_tgt)
    have hb1_chart : ∀ᶠ z in 𝓝 (φ x), b (φ.symm z) = 1 := by
      have h1 : Tendsto φ.symm (𝓝 (φ x)) (𝓝 x) := by
        simpa [φ.left_inv (hK_sub_src hxK)] using hφs_cont.tendsto
      exact h1.eventually hb1
    have hev : (f + h) ∘ φ.symm =ᶠ[𝓝 (φ x)] (f ∘ φ.symm) + ⇑A := by
      filter_upwards [hopen_tgt.mem_nhds hy_tgt, hb1_chart] with z hz hzb
      simp [h, hzb, φ.right_inv hz]
    rw [hev.fderiv_eq]
    have hd1 : DifferentiableAt ℝ (f ∘ φ.symm) (φ x) :=
      (hcomp_smooth.contDiffAt (hopen_tgt.mem_nhds hy_tgt)).differentiableAt (by simp)
    rw [fderiv_add hd1 A.differentiableAt, A.fderiv]
    exact hA_avoid (φ x) (hK'_sub_cb ⟨x, hxK, rfl⟩)

private structure IndState {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (K_seq : ℕ → Set M) (k : ℕ) where
  f : M → EuclideanSpace ℝ (Fin 2)
  hf : ContMDiff (𝓡 n) (𝓡 2) ∞ f
  hP : ∀ j < k, ∀ x ∈ K_seq j, mfderiv (𝓡 n) (𝓡 2) f x ≠ 0

end OMA.Mo423475

theorem OMA.solution : type_of% @OMA.S_mo_423475.main := by
  intro n hn M _ _ _ _ _
  by_cases hne : Nonempty M
  · have : LocallyCompactSpace M :=
      ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
    have : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
    have : NormalSpace M := by
      let := TopologicalSpace.metrizableSpaceMetric M
      infer_instance
    obtain ⟨ι, fs, _⟩ :=
      SmoothBumpCovering.exists_isSubordinate (I := 𝓡 n) (M := M) (s := univ)
        isClosed_univ (fun x _ => Filter.univ_mem)
    have hι_count : Countable ι := by
      have h := fs.locallyFinite.countable_univ (fun i => (fs i).nonempty_support)
      exact Set.countable_univ_iff.mp h
    obtain ⟨idx, hidx_inj⟩ := Countable.exists_injective_nat ι
    -- Shrink the open cover U_i = interior {x | fs i x = 1} to closed sets K i
    let U : ι → Set M := fun i => interior {x | fs i x = 1}
    have hU_open : ∀ i, IsOpen (U i) := fun _ => isOpen_interior
    have hU_pf : ∀ x ∈ (univ : Set M), {i | x ∈ U i}.Finite := by
      intro x _
      refine (fs.point_finite x).subset fun i hi => ?_
      have hx1 : fs i x = 1 := show x ∈ {z | fs i z = 1} from interior_subset hi
      simp [hx1]
    have hU_cov : (univ : Set M) ⊆ ⋃ i, U i := by
      intro x _
      obtain ⟨i, hi⟩ := fs.eventuallyEq_one' x trivial
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      exact mem_interior_iff_mem_nhds.mpr hi
    obtain ⟨K, hK_cov, hK_closed, hK_sub⟩ :=
      exists_subset_iUnion_closed_subset isClosed_univ hU_open hU_pf hU_cov
    have hK_comp : ∀ i, IsCompact (K i) := fun i => by
      have hsub : K i ⊆ tsupport (fs i) := fun x hx => by
        have hx1 : fs i x = 1 := show x ∈ {z | fs i z = 1} from interior_subset (hK_sub i hx)
        exact subset_closure (by simp [Function.mem_support, hx1])
      exact (fs i).hasCompactSupport.of_isClosed_subset (hK_closed i) hsub
    -- Enumerate indices along ℕ using idx
    classical
    let step : ℕ → Option ι := fun k =>
      if h : ∃ i : ι, idx i = k then some h.choose else none
    have hstep_idx : ∀ i : ι, step (idx i) = some i := by
      intro i
      have hex : ∃ j : ι, idx j = idx i := ⟨i, rfl⟩
      simp only [step, dif_pos hex, Option.some.injEq]
      exact hidx_inj hex.choose_spec
    have hstep_eq : ∀ k i, step k = some i → idx i = k := by
      intro k i h
      by_cases hex : ∃ j : ι, idx j = k
      · simp only [step, dif_pos hex, Option.some.injEq] at h
        rw [← h]
        exact hex.choose_spec
      · simp [step, dif_neg hex] at h
    let K_seq : ℕ → Set M := fun k =>
      match step k with
      | none => ∅
      | some i => K i
    have hK_seq_comp : ∀ k, IsCompact (K_seq k) := fun k => by
      dsimp [K_seq]
      cases step k with
      | none => exact isCompact_empty
      | some i => exact hK_comp i
    -- One-step transition producing perturbation h_k and next state
    let nextH (k : ℕ) (st : OMA.Mo423475.IndState (n := n) K_seq k) :
        { h : M → EuclideanSpace ℝ (Fin 2) //
          ContMDiff (𝓡 n) (𝓡 2) ∞ h ∧
          (∀ i, step k = some i → Function.support h ⊆ Function.support (fs i)) ∧
          (step k = none → h = 0) ∧
          ∀ j < k + 1, ∀ x ∈ K_seq j,
            mfderiv (𝓡 n) (𝓡 2) (st.f + h) x ≠ 0 } := by
      cases hs : step k with
      | none =>
        refine ⟨0, contMDiff_const, fun i hi => by simp at hi, fun _ => rfl, ?_⟩
        intro j hj x hx
        have hjk : j < k := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact hlt
          · simp [K_seq, hs] at hx
        rw [add_zero]
        exact st.hP j hjk x hx
      | some i =>
        set P : Set M := ⋃ j ∈ Finset.range k, K_seq j
        have hP_comp : IsCompact P :=
          (Finset.range k).isCompact_biUnion (fun j _ => hK_seq_comp j)
        have hP_nz : ∀ x ∈ P, mfderiv (𝓡 n) (𝓡 2) st.f x ≠ 0 := by
          intro x hx
          simp only [P, Set.mem_iUnion, Finset.mem_range] at hx
          obtain ⟨j, hj, hxj⟩ := hx
          exact st.hP j hj x hxj
        have hex := OMA.Mo423475.step_perturb hn st.hf hP_comp hP_nz (fs i) (hK_comp i) (hK_sub i)
        refine ⟨hex.choose, hex.choose_spec.1, ?_, fun h => by simp at h, ?_⟩
        · intro i' hi'
          have : i' = i := by simpa [hs] using hi'.symm
          subst this
          exact hex.choose_spec.2.1
        · intro j hj x hx
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact hex.choose_spec.2.2 x (Or.inl (Set.mem_biUnion (Finset.mem_range.mpr hlt) hx))
          · simp only [K_seq, hs] at hx
            exact hex.choose_spec.2.2 x (Or.inr hx)
    let seq : ∀ k, OMA.Mo423475.IndState (n := n) K_seq k :=
      Nat.rec
        ⟨0, contMDiff_const, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
        (fun k st =>
          let nh := nextH k st
          ⟨st.f + nh.1, st.hf.add nh.2.1, nh.2.2.2.2⟩)
    let h_seq : ℕ → M → EuclideanSpace ℝ (Fin 2) := fun k => (nextH k (seq k)).1
    have hseq_sum : ∀ N x, (seq N).f x = ∑ k ∈ Finset.range N, h_seq k x := by
      intro N
      induction N with
      | zero => intro x; simp [seq]
      | succ k ih =>
        intro x
        rw [Finset.sum_range_succ, ← ih x]
        rfl
    let f_final : M → EuclideanSpace ℝ (Fin 2) := fun x => ∑ᶠ k, h_seq k x
    have hloc_ev : ∀ x : M, ∀ N₀ : ℕ, ∃ N ≥ N₀, f_final =ᶠ[𝓝 x] (seq N).f := by
      intro x N₀
      obtain ⟨W, hW_nhds, hW_fin⟩ := fs.locallyFinite x
      let S_idx : Set ℕ := idx '' {i : ι | (Function.support (fs i) ∩ W).Nonempty}
      have hS_fin : S_idx.Finite := hW_fin.image idx
      obtain ⟨B, hB⟩ := hS_fin.bddAbove
      let N := max N₀ (B + 1)
      refine ⟨N, le_max_left _ _, ?_⟩
      filter_upwards [hW_nhds] with z hz
      have hzero_ge : ∀ k ≥ N, h_seq k z = 0 := by
        intro k hk
        cases hs : step k with
        | none =>
          have h0 := (nextH k (seq k)).2.2.2.1 hs
          change (nextH k (seq k)).1 z = 0
          rw [h0]
          rfl
        | some i =>
          by_contra hnz
          have hz_supp : z ∈ Function.support (fs i) :=
            (nextH k (seq k)).2.2.1 i hs hnz
          have hi_mem : i ∈ {j : ι | (Function.support (fs j) ∩ W).Nonempty} :=
            ⟨z, hz_supp, hz⟩
          have hk_mem : k ∈ S_idx := ⟨i, hi_mem, hstep_eq k i hs⟩
          have hk_le : k ≤ B := hB hk_mem
          omega
      rw [hseq_sum N z]
      dsimp [f_final]
      rw [finsum_eq_sum_of_support_subset _ (s := Finset.range N)]
      intro k hk
      simp only [Finset.coe_range, Set.mem_Iio]
      by_contra hge
      push Not at hge
      exact hk (hzero_ge k hge)
    refine ⟨f_final, ?_, ?_⟩
    · intro x
      obtain ⟨N, _, hev⟩ := hloc_ev x 0
      exact (seq N).hf.contMDiffAt.congr_of_eventuallyEq hev
    · intro x
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hK_cov (Set.mem_univ x))
      obtain ⟨N, hN, hev⟩ := hloc_ev x (idx i + 1)
      rw [hev.mfderiv_eq]
      have hxK : x ∈ K_seq (idx i) := by
        simp [K_seq, hstep_idx i, hi]
      exact (seq N).hP (idx i) (by omega) x hxK
  · rw [not_nonempty_iff] at hne
    exact ⟨isEmptyElim, fun x => isEmptyElim x, fun x => isEmptyElim x⟩

import Target

open Finset MeasureTheory Set
open scoped BigOperators

private noncomputable def QuadraticKernel.form {ι : Type} [Fintype ι]
    (c : ι → ℝ) (A : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, c i * A i j * c j

private theorem QuadraticKernel.rankOne {ι : Type} [Fintype ι]
    (c v w : ι → ℝ) (a : ℝ) :
    QuadraticKernel.form c (fun i j => a * v i * w j) =
      a * (∑ i, c i * v i) * ∑ j, c j * w j := by
  unfold QuadraticKernel.form
  rw [mul_assoc, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

private theorem QuadraticKernel.sub_form {ι : Type} [Fintype ι]
    (c : ι → ℝ) (A B : ι → ι → ℝ) :
    QuadraticKernel.form c (fun i j => A i j - B i j) =
    QuadraticKernel.form c A - QuadraticKernel.form c B := by
  simp only [QuadraticKernel.form, mul_sub, sub_mul, Finset.sum_sub_distrib]

private theorem QuadraticKernel.scale_form {ι : Type} [Fintype ι]
    (c : ι → ℝ) (A : ι → ι → ℝ) (a : ℝ) :
    QuadraticKernel.form c (fun i j => a * A i j) = a * QuadraticKernel.form c A := by
  simp only [QuadraticKernel.form, Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

private theorem QuadraticKernel.integral_form {ι : Type} [Fintype ι] {μ : Measure ℝ}
    (c : ι → ℝ) (A : ι → ι → ℝ → ℝ) (hA : ∀ i j, Integrable (A i j) μ) :
    QuadraticKernel.form c (fun i j => ∫ x, A i j x ∂μ) =
      ∫ x, QuadraticKernel.form c (fun i j => A i j x) ∂μ := by
  unfold QuadraticKernel.form
  have hw (i j) : Integrable (fun x => c i * A i j x * c j) μ :=
    ((hA i j).const_mul _).mul_const _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hw i j))]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hw i j)]
  apply sum_congr rfl
  intro j _
  rw [integral_mul_const, integral_const_mul]

private noncomputable def QuadraticKernel.base (t x y : ℝ) :=
  x ^ 2 + t * x * y + y ^ 2

private theorem QuadraticKernel.base_nonneg {t x y : ℝ}
    (ht : -2 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ QuadraticKernel.base t x y := by
  unfold QuadraticKernel.base
  nlinarith [sq_nonneg (x - y), mul_nonneg (show 0 ≤ t + 2 by linarith) (mul_nonneg hx hy)]

private theorem QuadraticKernel.exp_form {ι : Type} [Fintype ι] {a : ℝ} (ha : 0 ≤ a)
    (x c : ι → ℝ) :
    0 ≤ QuadraticKernel.form c (fun i j => Real.exp (a * x i * x j)) := by
  let entry (i j : ι) (m : ℕ) := (a * x i * x j) ^ m / (m.factorial : ℝ)
  have hentry (i j : ι) :
      HasSum (entry i j) (Real.exp (a * x i * x j)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hs : HasSum (fun m => QuadraticKernel.form c (fun i j => entry i j m))
      (QuadraticKernel.form c (fun i j => Real.exp (a * x i * x j))) := by
    unfold QuadraticKernel.form
    apply hasSum_sum
    intro i _
    apply hasSum_sum
    intro j _
    exact ((hentry i j).mul_left (c i)).mul_right (c j)
  rw [← hs.tsum_eq]
  apply tsum_nonneg
  intro m
  have he : (fun i j => entry i j m) =
    fun i j => (a ^ m / (m.factorial : ℝ)) * (x i ^ m) * (x j ^ m) := by
    funext i j
    simp only [entry, mul_pow]
    ring
  rw [he, QuadraticKernel.rankOne, mul_assoc, ← pow_two]
  exact mul_nonneg (div_nonneg (pow_nonneg ha _) (Nat.cast_nonneg _)) (sq_nonneg _)

private theorem QuadraticKernel.exp_base_form {ι : Type} [Fintype ι]
    (x c : ι → ℝ) {t s z : ℝ} (ht : t ≤ 0) (hz : 0 ≤ z) :
    0 ≤ QuadraticKernel.form c
      (fun i j => Real.exp (-(s + QuadraticKernel.base t (x i) (x j)) * z)) := by
  let v (i : ι) := Real.exp (-z * x i ^ 2)
  let a := -t * z
  have hentry (i j : ι) :
      Real.exp (-(s + QuadraticKernel.base t (x i) (x j)) * z) =
        Real.exp (-s * z) * v i * v j * Real.exp (a * x i * x j) := by
    unfold v a QuadraticKernel.base
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp_rw [hentry]
  have he : QuadraticKernel.form c
      (fun i j => Real.exp (-s * z) * v i * v j * Real.exp (a * x i * x j)) =
      Real.exp (-s * z) *
        QuadraticKernel.form (fun i => c i * v i) (fun i j => Real.exp (a * x i * x j)) := by
    unfold QuadraticKernel.form
    simp only [Finset.mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [he]
  exact mul_nonneg (Real.exp_nonneg _) (QuadraticKernel.exp_form
    (mul_nonneg (neg_nonneg.mpr ht) hz) x (fun i => c i * v i))

private theorem QuadraticKernel.inverse_form {ι : Type} [Fintype ι]
    (x c : ι → ℝ) {t s : ℝ} (ht : t ≤ 0) (hs : 0 < s)
    (hbase : ∀ i j, 0 ≤ QuadraticKernel.base t (x i) (x j)) :
    0 ≤ QuadraticKernel.form c (fun i j => (s + QuadraticKernel.base t (x i) (x j))⁻¹) := by
  let A (i j : ι) (z : ℝ) := Real.exp (-(s + QuadraticKernel.base t (x i) (x j)) * z)
  have hneg (i j : ι) : -(s + QuadraticKernel.base t (x i) (x j)) < 0 :=
    neg_neg_of_pos (add_pos_of_pos_of_nonneg hs (hbase i j))
  have he (i j : ι) : (s + QuadraticKernel.base t (x i) (x j))⁻¹ =
    ∫ z in Ioi (0 : ℝ), A i j z := by
    rw [show (∫ z in Ioi (0 : ℝ), A i j z) = _ from integral_exp_mul_Ioi (hneg i j) 0]
    simp only [mul_zero, Real.exp_zero, div_neg, neg_div, neg_neg, one_div]
  simp_rw [he]
  rw [QuadraticKernel.integral_form c A (fun i j => integrableOn_exp_mul_Ioi (hneg i j) 0)]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with z hz
  exact QuadraticKernel.exp_base_form x c ht (le_of_lt hz)

private theorem QuadraticKernel.at_one {ι : Type} [Fintype ι]
    (x c : ι → ℝ) {t : ℝ} (ht : t ≤ 0) (hc : ∑ i, c i = 0) :
    QuadraticKernel.form c (fun i j => QuadraticKernel.base t (x i) (x j)) ≤ 0 := by
  have hsplit : QuadraticKernel.form c (fun i j => QuadraticKernel.base t (x i) (x j)) =
    QuadraticKernel.form c (fun i _ => 1 * x i ^ 2 * 1) +
    QuadraticKernel.form c (fun i j => t * x i * x j) +
    QuadraticKernel.form c (fun _ j => 1 * 1 * x j ^ 2) := by
    simp only [QuadraticKernel.form, ← Finset.sum_add_distrib, QuadraticKernel.base]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [hsplit, QuadraticKernel.rankOne, QuadraticKernel.rankOne, QuadraticKernel.rankOne]
  simp only [mul_one, hc, zero_mul, mul_zero, zero_add, add_zero]
  rw [mul_assoc, ← pow_two]
  exact mul_nonpos_of_nonpos_of_nonneg ht (sq_nonneg _)

theorem wishpool_solution : wishpool_target_prop := by
  intro n x _ hx t r ht₁ ht₂ hr₁ hr₂ _ c hc
  change QuadraticKernel.form c (fun i j => (QuadraticKernel.base t (x i) (x j)) ^ r) ≤ 0
  rcases eq_or_lt_of_le hr₁ with rfl | hr₁
  · simp only [Real.rpow_zero]
    simpa [hc] using
      (QuadraticKernel.rankOne c (fun _ => 1) (fun _ => 1) 1).le
  rcases eq_or_lt_of_le hr₂ with rfl | hr₂
  · simpa only [Real.rpow_one] using QuadraticKernel.at_one x c ht₂ hc
  have hbase (i j) := QuadraticKernel.base_nonneg ht₁ (hx i).le (hx j).le
  obtain ⟨μ, hμ⟩ := Real.exists_measure_rpow_eq_integral_rpowIntegrand₀₁ ⟨hr₁, hr₂⟩
  let A (i j : Fin n) (s : ℝ) := Real.rpowIntegrand₀₁ r s (QuadraticKernel.base t (x i) (x j))
  have ha (i j : Fin n) : Integrable (A i j) (μ.restrict (Ioi 0)) :=
    (hμ _ (hbase i j)).1
  have he (i j : Fin n) : (QuadraticKernel.base t (x i) (x j)) ^ r =
    ∫ s in Ioi (0 : ℝ), A i j s ∂μ := (hμ _ (hbase i j)).2
  simp_rw [he]
  rw [QuadraticKernel.integral_form c A ha]
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_Ioi (a := (0 : ℝ)))] with s hs
  have hzero : QuadraticKernel.form c (fun _ _ => s⁻¹) = 0 := by
    simpa [hc] using (QuadraticKernel.rankOne c (fun _ => 1) (fun _ => 1) s⁻¹)
  change QuadraticKernel.form c
    (fun i j => s ^ r * (s⁻¹ - (s + QuadraticKernel.base t (x i) (x j))⁻¹)) ≤ 0
  rw [QuadraticKernel.scale_form, QuadraticKernel.sub_form, hzero, zero_sub]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hs.le _)
    (neg_nonpos.mpr (QuadraticKernel.inverse_form x c ht₂ hs hbase))

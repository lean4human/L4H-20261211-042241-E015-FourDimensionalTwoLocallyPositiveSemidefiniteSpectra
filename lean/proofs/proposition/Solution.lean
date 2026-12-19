import Mathlib
import Target

private lemma quad2x2_nonneg (x y : ℝ) (z : ℂ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hdet : Complex.normSq z ≤ x * y) (a b : ℂ) :
    0 ≤ (star a * (x : ℂ) * a + star a * z * b + star b * star z * a + star b * (y : ℂ) * b).re := by
  have h1 : (star a * (x : ℂ) * a).re = x * Complex.normSq a := by
    simp [Complex.mul_re, Complex.normSq_apply]
    ring
  have h2 : (star b * (y : ℂ) * b).re = y * Complex.normSq b := by
    simp [Complex.mul_re, Complex.normSq_apply]
    ring
  have h3 : (star a * z * b + star b * star z * a).re = 2 * (star a * z * b).re := by
    have hconj : star (star a * z * b) = star b * star z * a := by
      simp [mul_comm, mul_left_comm]
    rw [← hconj, Complex.add_re, Complex.star_def, Complex.conj_re]
    ring
  have htot : (star a * (x : ℂ) * a + star a * z * b + star b * star z * a + star b * (y : ℂ) * b).re =
      x * Complex.normSq a + y * Complex.normSq b + 2 * (star a * z * b).re := by
    have : star a * (x : ℂ) * a + star a * z * b + star b * star z * a + star b * (y : ℂ) * b =
        star a * (x : ℂ) * a + (star a * z * b + star b * star z * a) + star b * (y : ℂ) * b := by ring
    rw [this, Complex.add_re, Complex.add_re, h1, h2, h3]
    ring
  rw [htot]
  have hcs : |(star a * z * b).re| ^ 2 ≤ Complex.normSq a * Complex.normSq z * Complex.normSq b := by
    have hre_le : |(star a * z * b).re| ^ 2 ≤ Complex.normSq (star a * z * b) := by
      rw [sq_abs, Complex.normSq_apply]
      nlinarith [sq_nonneg (star a * z * b).im]
    calc |(star a * z * b).re| ^ 2
        ≤ Complex.normSq (star a * z * b) := hre_le
      _ = Complex.normSq (star a) * Complex.normSq z * Complex.normSq b := by
          rw [Complex.normSq_mul, Complex.normSq_mul]
      _ = Complex.normSq a * Complex.normSq z * Complex.normSq b := by
          rw [Complex.star_def, Complex.normSq_conj]
  have ha : 0 ≤ Complex.normSq a := Complex.normSq_nonneg a
  have hb : 0 ≤ Complex.normSq b := Complex.normSq_nonneg b
  have hprod : (star a * z * b).re ^ 2 ≤ (x * Complex.normSq a) * (y * Complex.normSq b) := by
    rw [← sq_abs]
    calc |(star a * z * b).re| ^ 2
        ≤ Complex.normSq a * Complex.normSq z * Complex.normSq b := hcs
      _ ≤ Complex.normSq a * (x * y) * Complex.normSq b := by
          have h1' : Complex.normSq a * Complex.normSq z ≤ Complex.normSq a * (x * y) :=
            mul_le_mul_of_nonneg_left hdet ha
          exact mul_le_mul_of_nonneg_right h1' hb
      _ = (x * Complex.normSq a) * (y * Complex.normSq b) := by ring
  have hS_nn : 0 ≤ x * Complex.normSq a + y * Complex.normSq b := by nlinarith
  have h4 : (2 * (star a * z * b).re) ^ 2 ≤ (x * Complex.normSq a + y * Complex.normSq b) ^ 2 := by
    nlinarith [hprod, sq_nonneg (x * Complex.normSq a - y * Complex.normSq b)]
  by_contra hlt
  push Not at hlt
  nlinarith

private lemma e2_explicit (f : Fin 4 → ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4, if i < j then f i * f j else 0) =
      f 0 * f 1 + f 0 * f 2 + f 0 * f 3 + f 1 * f 2 + f 1 * f 3 + f 2 * f 3 := by
  simp only [Fin.sum_univ_four]
  norm_num
  ring

private lemma e2_formula (f : Fin 4 → ℝ) :
    2 * (∑ i : Fin 4, ∑ j : Fin 4, if i < j then f i * f j else 0) =
      (∑ i : Fin 4, f i) ^ 2 - ∑ i : Fin 4, f i ^ 2 := by
  rw [e2_explicit]
  simp only [Fin.sum_univ_four]
  ring

private lemma hermitian_mul_diag_star (V : Matrix (Fin 4) (Fin 4) ℂ) (μ : Fin 4 → ℝ) :
    (V * Matrix.diagonal (fun i => (μ i : ℂ)) * star V).IsHermitian := by
  change (V * Matrix.diagonal (fun i => (μ i : ℂ)) * star V).conjTranspose =
    V * Matrix.diagonal (fun i => (μ i : ℂ)) * star V
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 1
  congr 1
  congr 1
  ext i
  simp

private noncomputable def ωC : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩
private noncomputable def ω2C : ℂ := ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩
private noncomputable def r3R : ℝ := (Real.sqrt 3)⁻¹

private lemma hr3R_sq : r3R ^ 2 = 1 / 3 := by
  dsimp [r3R]
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private lemma hr3C_sq : (r3R : ℂ) ^ 2 = (1 / 3 : ℂ) := by
  rw [← Complex.ofReal_pow, hr3R_sq]
  push_cast
  rfl

private lemma hωC_conj : starRingEnd ℂ ωC = ω2C := by
  apply Complex.ext <;> simp [ωC, ω2C]

private lemma hω2C_conj : starRingEnd ℂ ω2C = ωC := by
  apply Complex.ext <;> simp [ωC, ω2C]

private lemma hωC_star : star ωC = ω2C := hωC_conj
private lemma hω2C_star : star ω2C = ωC := hω2C_conj

private lemma hωC_mul : ωC * ω2C = 1 := by
  apply Complex.ext
  · simp [ωC, ω2C, Complex.mul_re]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linarith
  · simp [ωC, ω2C, Complex.mul_im]
    ring

private lemma hω2C_mul : ω2C * ωC = 1 := by rw [mul_comm]; exact hωC_mul

private lemma hωC_sq : ωC * ωC = ω2C := by
  apply Complex.ext
  · simp [ωC, ω2C, Complex.mul_re]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linarith
  · simp [ωC, ω2C, Complex.mul_im]; ring

private lemma hω2C_sq : ω2C * ω2C = ωC := by
  apply Complex.ext
  · simp [ωC, ω2C, Complex.mul_re]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linarith
  · simp [ωC, ω2C, Complex.mul_im]; ring

private lemma hωC_sum : 1 + ωC + ω2C = 0 := by
  apply Complex.ext
  · simp [ωC, ω2C]; ring
  · simp [ωC, ω2C]

private noncomputable def Vmat (c s : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![
    (c : ℂ), 0, 0, -(s : ℂ);
    (s : ℂ) * (r3R : ℂ), (r3R : ℂ), (r3R : ℂ), (c : ℂ) * (r3R : ℂ);
    (s : ℂ) * (r3R : ℂ), ωC * (r3R : ℂ), ω2C * (r3R : ℂ), (c : ℂ) * (r3R : ℂ);
    (s : ℂ) * (r3R : ℂ), ω2C * (r3R : ℂ), ωC * (r3R : ℂ), (c : ℂ) * (r3R : ℂ)
  ]

private lemma Vmat_unitary (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    Vmat c s ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  have hcsC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, hcs]
    simp
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Vmat, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Fin.sum_univ_four, hωC_conj, hω2C_conj]
  · linear_combination hcsC + 3 * (s : ℂ) ^ 2 * hr3C_sq
  · linear_combination (s : ℂ) * (r3R : ℂ) ^ 2 * hωC_sum
  · linear_combination (s : ℂ) * (r3R : ℂ) ^ 2 * hωC_sum
  · linear_combination 3 * (c : ℂ) * (s : ℂ) * hr3C_sq
  · linear_combination (s : ℂ) * (r3R : ℂ) ^ 2 * hωC_sum
  · linear_combination 3 * hr3C_sq + (r3R : ℂ) ^ 2 * hω2C_mul + (r3R : ℂ) ^ 2 * hωC_mul
  · linear_combination (r3R : ℂ) ^ 2 * hω2C_sq + (r3R : ℂ) ^ 2 * hωC_sq + (r3R : ℂ) ^ 2 * hωC_sum
  · linear_combination (c : ℂ) * (r3R : ℂ) ^ 2 * hωC_sum
  · linear_combination (s : ℂ) * (r3R : ℂ) ^ 2 * hωC_sum
  · linear_combination (r3R : ℂ) ^ 2 * hωC_sq + (r3R : ℂ) ^ 2 * hω2C_sq + (r3R : ℂ) ^ 2 * hωC_sum
  · linear_combination 3 * hr3C_sq + (r3R : ℂ) ^ 2 * hωC_mul + (r3R : ℂ) ^ 2 * hω2C_mul
  · linear_combination (c : ℂ) * (r3R : ℂ) ^ 2 * hωC_sum
  · linear_combination 3 * (c : ℂ) * (s : ℂ) * hr3C_sq
  · linear_combination (c : ℂ) * (r3R : ℂ) ^ 2 * hωC_sum
  · linear_combination (c : ℂ) * (r3R : ℂ) ^ 2 * hωC_sum
  · linear_combination hcsC + 3 * (c : ℂ) ^ 2 * hr3C_sq

private lemma det_0j_bound (l0 l1 l2 l3 M t c s : ℝ)
    (hc2 : c ^ 2 = t) (hs2 : s ^ 2 = 1 - t)
    (hMt : l0 * t + l3 * (1 - t) = M)
    (hP : 0 ≤ l0 * l3 + M * (l1 + l2)) :
    Complex.normSq (((l0 - l3) * c * s * r3R : ℝ) : ℂ) ≤
      M * ((l0 + l3 - M + l1 + l2) / 3) := by
  rw [Complex.normSq_ofReal]
  have hsq : ((l0 - l3) * c * s * r3R) * ((l0 - l3) * c * s * r3R) =
      (l0 - l3) ^ 2 * c ^ 2 * s ^ 2 * r3R ^ 2 := by ring
  rw [hsq, hc2, hs2, hr3R_sq]
  have hprod : (l0 - l3) ^ 2 * t * (1 - t) = l0 * M + l3 * M - M ^ 2 - l0 * l3 := by
    rw [← hMt]; ring
  nlinarith [hP, hprod]

private lemma det_jk_bound (A l1 l2 : ℝ) (hQ : 0 ≤ A * (l1 + l2) + l1 * l2) :
    Complex.normSq (((A / 3 : ℝ) : ℂ) + ((l1 / 3 : ℝ) : ℂ) * ωC + ((l2 / 3 : ℝ) : ℂ) * ω2C) ≤
      ((A + l1 + l2) / 3) * ((A + l1 + l2) / 3) := by
  let z : ℂ := ((A / 3 : ℝ) : ℂ) + ((l1 / 3 : ℝ) : ℂ) * ωC + ((l2 / 3 : ℝ) : ℂ) * ω2C
  have hre : z.re = (2 * A - l1 - l2) / 6 := by
    simp [z, ωC, ω2C]; ring
  have him : z.im = (l1 - l2) * Real.sqrt 3 / 6 := by
    simp [z, ωC, ω2C]; ring
  change Complex.normSq z ≤ ((A + l1 + l2) / 3) * ((A + l1 + l2) / 3)
  rw [Complex.normSq_apply, hre, him]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have him_sq : ((l1 - l2) * Real.sqrt 3 / 6) * ((l1 - l2) * Real.sqrt 3 / 6) =
      (l1 - l2) ^ 2 * 3 / 36 := by
    have : ((l1 - l2) * Real.sqrt 3 / 6) * ((l1 - l2) * Real.sqrt 3 / 6) =
        (l1 - l2) ^ 2 * (Real.sqrt 3 * Real.sqrt 3) / 36 := by ring
    rw [this, h3]
  rw [him_sq]
  linarith [hQ, show ((A + l1 + l2) / 3) * ((A + l1 + l2) / 3) -
      ((2 * A - l1 - l2) / 6 * ((2 * A - l1 - l2) / 6) + (l1 - l2) ^ 2 * 3 / 36) =
      (A * (l1 + l2) + l1 * l2) / 3 by ring]

private lemma sorted_exists_unitary (l0 l1 l2 l3 : ℝ)
    (h01 : l1 ≤ l0) (h12 : l2 ≤ l1) (h23 : l3 ≤ l2)
    (he1 : 0 ≤ l0 + l1 + l2 + l3)
    (he2 : 0 ≤ l0 * l1 + l0 * l2 + l0 * l3 + l1 * l2 + l1 * l3 + l2 * l3) :
    let μ : Fin 4 → ℝ := ![l0, l1, l2, l3]
    ∃ V : Matrix (Fin 4) (Fin 4) ℂ,
      V ∈ Matrix.unitaryGroup (Fin 4) ℂ ∧
      (V * Matrix.diagonal (fun i => (μ i : ℂ)) * star V).IsHermitian ∧
      ∀ i j : Fin 4, i ≠ j → ∀ a b : ℂ,
        0 ≤ (star a * (V * Matrix.diagonal (fun i => (μ i : ℂ)) * star V) i i * a +
             star a * (V * Matrix.diagonal (fun i => (μ i : ℂ)) * star V) i j * b +
             star b * (V * Matrix.diagonal (fun i => (μ i : ℂ)) * star V) j i * a +
             star b * (V * Matrix.diagonal (fun i => (μ i : ℂ)) * star V) j j * b).re := by
  intro μ
  by_cases hl3 : 0 ≤ l3
  · refine ⟨1, one_mem _, hermitian_mul_diag_star 1 μ, ?_⟩
    intro i j hij a b
    have hdiag : (1 : Matrix (Fin 4) (Fin 4) ℂ) * Matrix.diagonal (fun k => (μ k : ℂ)) * star 1 =
        Matrix.diagonal (fun k => (μ k : ℂ)) := by simp
    rw [hdiag]
    have hμ_nn : ∀ k : Fin 4, 0 ≤ μ k := by
      intro k; fin_cases k <;> dsimp [μ] <;> linarith
    have hij' : j ≠ i := hij.symm
    simp only [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ hij,
      Matrix.diagonal_apply_ne _ hij', mul_zero, zero_mul, add_zero]
    have h := quad2x2_nonneg (μ i) (μ j) 0 (hμ_nn i) (hμ_nn j) (by
      rw [Complex.normSq_zero]; exact mul_nonneg (hμ_nn i) (hμ_nn j)) a b
    simpa using h
  · push Not at hl3
    have hs12 : 0 < l1 + l2 := by
      by_contra hle
      push Not at hle
      have hl2_neg : l2 ≤ 0 := by linarith
      have h0 : 0 ≤ l0 := by linarith
      have he2_rew : l0 * l1 + l0 * l2 + l0 * l3 + l1 * l2 + l1 * l3 + l2 * l3 =
          l0 * (l1 + l2 + l3) + l1 * l2 + (l1 + l2) * l3 := by ring
      have h123_neg : l1 + l2 + l3 < 0 := by linarith
      by_cases hl1 : 0 ≤ l1
      · have hprod1 : l0 * (l1 + l2 + l3) ≤ l1 * (l1 + l2 + l3) := by nlinarith
        have hsum_neg : l1 * (l1 + l2 + l3) + l1 * l2 + (l1 + l2) * l3 < 0 := by nlinarith
        linarith
      · push Not at hl1
        have hneg_all : l0 * (l1 + l2 + l3) + l1 * l2 + (l1 + l2) * l3 < 0 := by
          have hl0_ge : -(l1 + l2 + l3) ≤ l0 := by linarith
          have h1 : l0 * (l1 + l2 + l3) ≤ -(l1 + l2 + l3) ^ 2 := by nlinarith
          have h2 : -(l1 + l2 + l3) ^ 2 + l1 * l2 + (l1 + l2) * l3 =
              -(l1 ^ 2 + l2 ^ 2 + l3 ^ 2 + l1 * l2 + l1 * l3 + l2 * l3) := by ring
          have h3 : 0 < l1 ^ 2 + l2 ^ 2 + l3 ^ 2 + l1 * l2 + l1 * l3 + l2 * l3 := by
            have : 2 * (l1 ^ 2 + l2 ^ 2 + l3 ^ 2 + l1 * l2 + l1 * l3 + l2 * l3) =
                (l1 + l2) ^ 2 + (l1 + l3) ^ 2 + (l2 + l3) ^ 2 := by ring
            nlinarith [sq_nonneg (l1 + l3), sq_nonneg (l2 + l3)]
          linarith
        linarith
    have hs123 : 0 ≤ l1 + l2 + l3 := by
      by_contra hlt
      push Not at hlt
      have hl0_ge : -(l1 + l2 + l3) ≤ l0 := by linarith
      have h1 : l0 * (l1 + l2 + l3) ≤ -(l1 + l2 + l3) ^ 2 := by nlinarith
      have h2 : l1 * l2 + l1 * l3 + l2 * l3 - (l1 + l2 + l3) ^ 2 =
          -(l1 ^ 2 + l2 ^ 2 + l3 ^ 2 + l1 * l2 + l1 * l3 + l2 * l3) := by ring
      have h3 : 0 < l1 ^ 2 + l2 ^ 2 + l3 ^ 2 + l1 * l2 + l1 * l3 + l2 * l3 := by
        have : 2 * (l1 ^ 2 + l2 ^ 2 + l3 ^ 2 + l1 * l2 + l1 * l3 + l2 * l3) =
            (l1 + l2) ^ 2 + (l1 + l3) ^ 2 + (l2 + l3) ^ 2 := by ring
        nlinarith [sq_nonneg (l1 + l3), sq_nonneg (l2 + l3)]
      nlinarith
    have hl0_pos : 0 < l0 := by linarith
    have hl03_pos : 0 < l0 - l3 := by linarith
    let M : ℝ := max 0 (-(l0 * l3) / (l1 + l2))
    have hM_nn : 0 ≤ M := le_max_left _ _
    have hM_ge_ratio : -(l0 * l3) / (l1 + l2) ≤ M := le_max_right _ _
    have hM_le_l0 : M ≤ l0 := by
      apply max_le (le_of_lt hl0_pos)
      rw [div_le_iff₀ hs12]
      nlinarith
    have hM_le_e1 : M ≤ l0 + l1 + l2 + l3 := by linarith
    have hP : 0 ≤ l0 * l3 + M * (l1 + l2) := by
      have h := (div_le_iff₀ hs12).mp hM_ge_ratio
      linarith
    have hQ : 0 ≤ (l0 + l3 - M) * (l1 + l2) + l1 * l2 := by
      by_cases hcase : -(l0 * l3) / (l1 + l2) ≤ 0
      · have hM0 : M = 0 := max_eq_left hcase
        rw [hM0]
        nlinarith
      · push Not at hcase
        have hM_eq : M = -(l0 * l3) / (l1 + l2) := max_eq_right (le_of_lt hcase)
        have hM_mul : M * (l1 + l2) = -(l0 * l3) := by
          rw [hM_eq, div_mul_cancel₀ _ (ne_of_gt hs12)]
        have hident2 : (l0 + l3 - M) * (l1 + l2) + l1 * l2 =
            (l0 * l1 + l0 * l2 + l0 * l3 + l1 * l2 + l1 * l3 + l2 * l3) := by
          nlinarith [hM_mul]
        linarith
    let t : ℝ := (M - l3) / (l0 - l3)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hl03_pos)
    have ht1 : t ≤ 1 := by
      dsimp [t]
      rw [div_le_one hl03_pos]
      linarith
    have h1mt : 0 ≤ 1 - t := by linarith
    have hMt : l0 * t + l3 * (1 - t) = M := by
      dsimp [t]
      field_simp [ne_of_gt hl03_pos]
      ring
    have hAt : l0 * (1 - t) + l3 * t = l0 + l3 - M := by linarith
    let c : ℝ := Real.sqrt t
    let s : ℝ := Real.sqrt (1 - t)
    have hc2 : c ^ 2 = t := Real.sq_sqrt ht0
    have hs2 : s ^ 2 = 1 - t := Real.sq_sqrt h1mt
    have hcs1 : c ^ 2 + s ^ 2 = 1 := by linarith
    let V : Matrix (Fin 4) (Fin 4) ℂ := Vmat c s
    have hV_unit : V ∈ Matrix.unitaryGroup (Fin 4) ℂ := Vmat_unitary c s hcs1
    refine ⟨V, hV_unit, hermitian_mul_diag_star V μ, ?_⟩
    set X : Matrix (Fin 4) (Fin 4) ℂ := V * Matrix.diagonal (fun i => (μ i : ℂ)) * star V
    have hX_entry : ∀ i j : Fin 4,
        X i j = V i 0 * (l0 : ℂ) * star (V j 0) + V i 1 * (l1 : ℂ) * star (V j 1) +
          V i 2 * (l2 : ℂ) * star (V j 2) + V i 3 * (l3 : ℂ) * star (V j 3) := by
      intro i j
      simp [X, μ, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four]
    have hX_symm : ∀ i j : Fin 4, X j i = star (X i j) := by
      intro i j
      have hH := hermitian_mul_diag_star V μ
      have h := congr_fun (congr_fun hH j) i
      simpa [X, Matrix.conjTranspose_apply] using h.symm
    let A : ℝ := l0 + l3 - M
    let D1 : ℝ := (A + l1 + l2) / 3
    have hD1_nn : 0 ≤ D1 := by dsimp [D1, A]; linarith
    have hc2c : ((c : ℂ) * (c : ℂ)) = (t : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, hc2]
    have hs2c : ((s : ℂ) * (s : ℂ)) = ((1 - t : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, hs2]
    have hr3c : ((r3R : ℂ) * (r3R : ℂ)) = (1 / 3 : ℂ) := by
      rw [← sq]; exact hr3C_sq
    have hMtc : (l0 : ℂ) * (t : ℂ) + (l3 : ℂ) * ((1 - t : ℝ) : ℂ) = (M : ℂ) := by
      exact_mod_cast hMt
    have hAtc : (l0 : ℂ) * ((1 - t : ℝ) : ℂ) + (l3 : ℂ) * (t : ℂ) = (A : ℂ) := by
      dsimp [A]; exact_mod_cast hAt
    have hD1c : (1 / 3 : ℂ) * ((A : ℂ) + (l1 : ℂ) + (l2 : ℂ)) = (D1 : ℂ) := by
      dsimp [D1]; push_cast; ring
    have hX00 : X 0 0 = (M : ℂ) := by
      rw [hX_entry 0 0]
      simp [V, Vmat]
      have h1 : (c : ℂ) * (l0 : ℂ) * (c : ℂ) + (s : ℂ) * (l3 : ℂ) * (s : ℂ) =
          (l0 : ℂ) * ((c : ℂ) * (c : ℂ)) + (l3 : ℂ) * ((s : ℂ) * (s : ℂ)) := by ring
      rw [h1, hc2c, hs2c, hMtc]
    have hX11 : X 1 1 = (D1 : ℂ) := by
      rw [hX_entry 1 1]
      simp [V, Vmat]
      have h1 : (s : ℂ) * (r3R : ℂ) * (l0 : ℂ) * ((s : ℂ) * (r3R : ℂ)) +
          (r3R : ℂ) * (l1 : ℂ) * (r3R : ℂ) + (r3R : ℂ) * (l2 : ℂ) * (r3R : ℂ) +
          (c : ℂ) * (r3R : ℂ) * (l3 : ℂ) * ((c : ℂ) * (r3R : ℂ)) =
          ((r3R : ℂ) * (r3R : ℂ)) * (((l0 : ℂ) * ((s : ℂ) * (s : ℂ)) +
            (l3 : ℂ) * ((c : ℂ) * (c : ℂ))) + (l1 : ℂ) + (l2 : ℂ)) := by ring
      rw [h1, hr3c, hs2c, hc2c, hAtc, hD1c]
    have hX22 : X 2 2 = (D1 : ℂ) := by
      rw [hX_entry 2 2]
      simp [V, Vmat, hωC_star, hω2C_star]
      have h1 : (s : ℂ) * (r3R : ℂ) * (l0 : ℂ) * ((s : ℂ) * (r3R : ℂ)) +
          ωC * (r3R : ℂ) * (l1 : ℂ) * (ω2C * (r3R : ℂ)) +
          ω2C * (r3R : ℂ) * (l2 : ℂ) * (ωC * (r3R : ℂ)) +
          (c : ℂ) * (r3R : ℂ) * (l3 : ℂ) * ((c : ℂ) * (r3R : ℂ)) =
          ((r3R : ℂ) * (r3R : ℂ)) * (((l0 : ℂ) * ((s : ℂ) * (s : ℂ)) +
            (l3 : ℂ) * ((c : ℂ) * (c : ℂ))) + (l1 : ℂ) * (ωC * ω2C) + (l2 : ℂ) * (ω2C * ωC)) := by ring
      rw [h1, hωC_mul, hω2C_mul, mul_one, mul_one, hr3c, hs2c, hc2c, hAtc, hD1c]
    have hX33 : X 3 3 = (D1 : ℂ) := by
      rw [hX_entry 3 3]
      simp [V, Vmat, hωC_star, hω2C_star]
      have h1 : (s : ℂ) * (r3R : ℂ) * (l0 : ℂ) * ((s : ℂ) * (r3R : ℂ)) +
          ω2C * (r3R : ℂ) * (l1 : ℂ) * (ωC * (r3R : ℂ)) +
          ωC * (r3R : ℂ) * (l2 : ℂ) * (ω2C * (r3R : ℂ)) +
          (c : ℂ) * (r3R : ℂ) * (l3 : ℂ) * ((c : ℂ) * (r3R : ℂ)) =
          ((r3R : ℂ) * (r3R : ℂ)) * (((l0 : ℂ) * ((s : ℂ) * (s : ℂ)) +
            (l3 : ℂ) * ((c : ℂ) * (c : ℂ))) + (l1 : ℂ) * (ω2C * ωC) + (l2 : ℂ) * (ωC * ω2C)) := by ring
      rw [h1, hωC_mul, hω2C_mul, mul_one, mul_one, hr3c, hs2c, hc2c, hAtc, hD1c]
    have hX01 : X 0 1 = (((l0 - l3) * c * s * r3R : ℝ) : ℂ) := by
      rw [hX_entry 0 1]; simp [V, Vmat]; push_cast; ring
    have hX02 : X 0 2 = (((l0 - l3) * c * s * r3R : ℝ) : ℂ) := by
      rw [hX_entry 0 2]; simp [V, Vmat]; push_cast; ring
    have hX03 : X 0 3 = (((l0 - l3) * c * s * r3R : ℝ) : ℂ) := by
      rw [hX_entry 0 3]; simp [V, Vmat]; push_cast; ring
    have h0j_det : Complex.normSq (((l0 - l3) * c * s * r3R : ℝ) : ℂ) ≤ M * D1 :=
      det_0j_bound l0 l1 l2 l3 M t c s hc2 hs2 hMt hP
    let zjk : ℂ := ((A / 3 : ℝ) : ℂ) + ((l1 / 3 : ℝ) : ℂ) * ωC + ((l2 / 3 : ℝ) : ℂ) * ω2C
    have hzjk_norm : Complex.normSq zjk ≤ D1 * D1 := det_jk_bound A l1 l2 hQ
    have hzjk_star_norm : Complex.normSq (star zjk) ≤ D1 * D1 := by
      rw [Complex.star_def, Complex.normSq_conj]
      exact hzjk_norm
    have hX12 : X 1 2 = star zjk := by
      rw [hX_entry 1 2]
      simp [V, Vmat, hωC_star, hω2C_star, zjk]
      have h1 : (s : ℂ) * (r3R : ℂ) * (l0 : ℂ) * ((s : ℂ) * (r3R : ℂ)) +
          (r3R : ℂ) * (l1 : ℂ) * (ω2C * (r3R : ℂ)) +
          (r3R : ℂ) * (l2 : ℂ) * (ωC * (r3R : ℂ)) +
          (c : ℂ) * (r3R : ℂ) * (l3 : ℂ) * ((c : ℂ) * (r3R : ℂ)) =
          ((r3R : ℂ) * (r3R : ℂ)) * (((l0 : ℂ) * ((s : ℂ) * (s : ℂ)) +
            (l3 : ℂ) * ((c : ℂ) * (c : ℂ))) + (l1 : ℂ) * ω2C + (l2 : ℂ) * ωC) := by ring
      rw [h1, hr3c, hs2c, hc2c, hAtc]
      push_cast
      ring
    have hX13 : X 1 3 = zjk := by
      rw [hX_entry 1 3]
      simp [V, Vmat, hωC_star, hω2C_star, zjk]
      have h1 : (s : ℂ) * (r3R : ℂ) * (l0 : ℂ) * ((s : ℂ) * (r3R : ℂ)) +
          (r3R : ℂ) * (l1 : ℂ) * (ωC * (r3R : ℂ)) +
          (r3R : ℂ) * (l2 : ℂ) * (ω2C * (r3R : ℂ)) +
          (c : ℂ) * (r3R : ℂ) * (l3 : ℂ) * ((c : ℂ) * (r3R : ℂ)) =
          ((r3R : ℂ) * (r3R : ℂ)) * (((l0 : ℂ) * ((s : ℂ) * (s : ℂ)) +
            (l3 : ℂ) * ((c : ℂ) * (c : ℂ))) + (l1 : ℂ) * ωC + (l2 : ℂ) * ω2C) := by ring
      rw [h1, hr3c, hs2c, hc2c, hAtc]
      push_cast
      ring
    have hX23 : X 2 3 = star zjk := by
      rw [hX_entry 2 3]
      simp [V, Vmat, hωC_star, hω2C_star, zjk]
      have h1 : (s : ℂ) * (r3R : ℂ) * (l0 : ℂ) * ((s : ℂ) * (r3R : ℂ)) +
          ωC * (r3R : ℂ) * (l1 : ℂ) * (ωC * (r3R : ℂ)) +
          ω2C * (r3R : ℂ) * (l2 : ℂ) * (ω2C * (r3R : ℂ)) +
          (c : ℂ) * (r3R : ℂ) * (l3 : ℂ) * ((c : ℂ) * (r3R : ℂ)) =
          ((r3R : ℂ) * (r3R : ℂ)) * (((l0 : ℂ) * ((s : ℂ) * (s : ℂ)) +
            (l3 : ℂ) * ((c : ℂ) * (c : ℂ))) + (l1 : ℂ) * (ωC * ωC) + (l2 : ℂ) * (ω2C * ω2C)) := by ring
      rw [h1, hωC_sq, hω2C_sq, hr3c, hs2c, hc2c, hAtc]
      push_cast
      ring
    intro i j hij a b
    have hsym := hX_symm i j
    rw [hsym]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
    · exact False.elim (hij rfl)
    · rw [hX00, hX11, hX01]; exact quad2x2_nonneg M D1 _ hM_nn hD1_nn h0j_det a b
    · rw [hX00, hX22, hX02]; exact quad2x2_nonneg M D1 _ hM_nn hD1_nn h0j_det a b
    · rw [hX00, hX33, hX03]; exact quad2x2_nonneg M D1 _ hM_nn hD1_nn h0j_det a b
    · have h10 : X 1 0 = star (X 0 1) := hX_symm 0 1
      rw [hX11, hX00, h10, hX01]
      exact quad2x2_nonneg D1 M _ hD1_nn hM_nn (by
        rw [Complex.star_def, Complex.normSq_conj, mul_comm D1 M]; exact h0j_det) a b
    · exact False.elim (hij rfl)
    · rw [hX11, hX22, hX12]; exact quad2x2_nonneg D1 D1 _ hD1_nn hD1_nn hzjk_star_norm a b
    · rw [hX11, hX33, hX13]; exact quad2x2_nonneg D1 D1 _ hD1_nn hD1_nn hzjk_norm a b
    · have h20 : X 2 0 = star (X 0 2) := hX_symm 0 2
      rw [hX22, hX00, h20, hX02]
      exact quad2x2_nonneg D1 M _ hD1_nn hM_nn (by
        rw [Complex.star_def, Complex.normSq_conj, mul_comm D1 M]; exact h0j_det) a b
    · have h21 : X 2 1 = star (X 1 2) := hX_symm 1 2
      rw [hX22, hX11, h21, hX12]
      exact quad2x2_nonneg D1 D1 _ hD1_nn hD1_nn (by
        rw [Complex.star_def, Complex.normSq_conj]; exact hzjk_star_norm) a b
    · exact False.elim (hij rfl)
    · rw [hX22, hX33, hX23]; exact quad2x2_nonneg D1 D1 _ hD1_nn hD1_nn hzjk_star_norm a b
    · have h30 : X 3 0 = star (X 0 3) := hX_symm 0 3
      rw [hX33, hX00, h30, hX03]
      exact quad2x2_nonneg D1 M _ hD1_nn hM_nn (by
        rw [Complex.star_def, Complex.normSq_conj, mul_comm D1 M]; exact h0j_det) a b
    · have h31 : X 3 1 = star (X 1 3) := hX_symm 1 3
      rw [hX33, hX11, h31, hX13]
      exact quad2x2_nonneg D1 D1 _ hD1_nn hD1_nn (by
        rw [Complex.star_def, Complex.normSq_conj]; exact hzjk_norm) a b
    · have h32 : X 3 2 = star (X 2 3) := hX_symm 2 3
      rw [hX33, hX22, h32, hX23]
      exact quad2x2_nonneg D1 D1 _ hD1_nn hD1_nn (by
        rw [Complex.star_def, Complex.normSq_conj]; exact hzjk_star_norm) a b
    · exact False.elim (hij rfl)

theorem wishpool_solution : wishpool_target_prop := by
  intro lam he1 he2
  let σ : Equiv.Perm (Fin 4) := Tuple.sort (fun i => OrderDual.toDual (lam i))
  have hmono : ∀ i j : Fin 4, i ≤ j → lam (σ j) ≤ lam (σ i) := by
    intro i j hij
    exact Tuple.monotone_sort (fun k => OrderDual.toDual (lam k)) hij
  have h01 : lam (σ 1) ≤ lam (σ 0) := hmono 0 1 (by decide)
  have h12 : lam (σ 2) ≤ lam (σ 1) := hmono 1 2 (by decide)
  have h23 : lam (σ 3) ≤ lam (σ 2) := hmono 2 3 (by decide)
  have hsum_eq : (∑ i : Fin 4, lam (σ i)) = ∑ i : Fin 4, lam i :=
    Equiv.sum_comp σ lam
  have hsq_eq : (∑ i : Fin 4, (lam (σ i)) ^ 2) = ∑ i : Fin 4, (lam i) ^ 2 :=
    Equiv.sum_comp σ (fun i => (lam i) ^ 2)
  have he1' : 0 ≤ lam (σ 0) + lam (σ 1) + lam (σ 2) + lam (σ 3) := by
    have h := hsum_eq
    simp only [Fin.sum_univ_four] at h he1
    linarith
  have he2' : 0 ≤ lam (σ 0) * lam (σ 1) + lam (σ 0) * lam (σ 2) + lam (σ 0) * lam (σ 3) +
      lam (σ 1) * lam (σ 2) + lam (σ 1) * lam (σ 3) + lam (σ 2) * lam (σ 3) := by
    have h1 := e2_formula lam
    have h2 := e2_formula (fun i => lam (σ i))
    have h3 := e2_explicit (fun i => lam (σ i))
    rw [hsum_eq, hsq_eq] at h2
    linarith
  obtain ⟨V, hV_unit, hXH, h2loc⟩ :=
    sorted_exists_unitary (lam (σ 0)) (lam (σ 1)) (lam (σ 2)) (lam (σ 3)) h01 h12 h23 he1' he2'
  let μ : Fin 4 → ℝ := ![lam (σ 0), lam (σ 1), lam (σ 2), lam (σ 3)]
  have hμ_eq : ∀ i : Fin 4, μ i = lam (σ i) := by
    intro i; fin_cases i <;> rfl
  let U : Matrix (Fin 4) (Fin 4) ℂ := fun i j => V i (σ.symm j)
  have hU_unit : U ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have hV' : star V * V = 1 := (Matrix.mem_unitaryGroup_iff').mp hV_unit
    ext i j
    have hsum : (star U * U) i j = (star V * V) (σ.symm i) (σ.symm j) := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose]
      rfl
    rw [hsum, hV']
    simp [Matrix.one_apply]
  have hUX : U * Matrix.diagonal (fun i => (lam i : ℂ)) * star U =
      V * Matrix.diagonal (fun i => (μ i : ℂ)) * star V := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    change ∑ k : Fin 4, V i (σ.symm k) * (lam k : ℂ) * star (V j (σ.symm k)) =
      ∑ m : Fin 4, V i m * (μ m : ℂ) * star (V j m)
    rw [← Equiv.sum_comp σ.symm (fun m : Fin 4 => V i m * (μ m : ℂ) * star (V j m))]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [hμ_eq (σ.symm k), Equiv.apply_symm_apply]
  refine ⟨V * Matrix.diagonal (fun i => (μ i : ℂ)) * star V, hXH, ⟨U, hU_unit, hUX.symm⟩, h2loc⟩

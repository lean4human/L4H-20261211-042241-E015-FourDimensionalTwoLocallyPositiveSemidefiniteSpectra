import Mathlib

def wishpool_target_prop : Prop :=
  ∀ lam : Fin 4 → ℝ,
    0 ≤ Finset.sum Finset.univ lam →
    0 ≤ Finset.sum Finset.univ (fun i : Fin 4 =>
      Finset.sum Finset.univ (fun j : Fin 4 =>
        if i < j then lam i * lam j else 0)) →
    ∃ X : Matrix (Fin 4) (Fin 4) ℂ,
      X.IsHermitian ∧
      (∃ U : Matrix (Fin 4) (Fin 4) ℂ,
        U ∈ Matrix.unitaryGroup (Fin 4) ℂ ∧
          X = U * Matrix.diagonal (fun i => (lam i : ℂ)) * star U) ∧
      ∀ i j : Fin 4, i ≠ j → ∀ a b : ℂ,
        0 ≤ (star a * X i i * a + star a * X i j * b +
          star b * X j i * a + star b * X j j * b).re

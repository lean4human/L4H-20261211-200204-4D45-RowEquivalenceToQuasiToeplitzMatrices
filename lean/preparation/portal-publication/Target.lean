import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ A : Matrix (Fin n) (Fin n) ℂ,
      ∃ (Q T P : Matrix (Fin n) (Fin n) ℂ) (keep : Fin n → Bool),
        (∀ (i j : Fin n) (hi : i.val + 1 < n) (hj : j.val + 1 < n),
          T i j = T ⟨i.val + 1, hi⟩ ⟨j.val + 1, hj⟩) ∧
        (∀ i j, Q i j = (if keep i = true then T i j else 0)) ∧
        IsUnit P ∧ A = P * Q

import Mathlib
import Target

def IsToep (T : Matrix (Fin 6) (Fin 6) ℂ) : Prop :=
  ∀ (i j : Fin 6) (hi : i.val + 1 < 6) (hj : j.val + 1 < 6),
    T i j = T ⟨i.val + 1, hi⟩ ⟨j.val + 1, hj⟩

theorem toep_diag (T : Matrix (Fin 6) (Fin 6) ℂ) (hT : IsToep T) :
    ∀ (i j i' j' : Fin 6), i.val + j'.val = i'.val + j.val → T i j = T i' j' := by
  intro i j i' j' h
  have key : ∀ (a b : Fin 6) (k : ℕ) (hk1 : a.val + k < 6) (hk2 : b.val + k < 6),
      T a b = T ⟨a.val + k, hk1⟩ ⟨b.val + k, hk2⟩ := by
    intro a b k
    induction k generalizing a b with
    | zero => intro hk1 hk2; simp
    | succ k ih =>
      intro hk1 hk2
      have h1 : a.val + 1 < 6 := by omega
      have h2 : b.val + 1 < 6 := by omega
      have h3 : (⟨a.val + 1, h1⟩ : Fin 6).val + k < 6 := by simp; omega
      have h4 : (⟨b.val + 1, h2⟩ : Fin 6).val + k < 6 := by simp; omega
      rw [hT a b h1 h2, ih ⟨a.val + 1, h1⟩ ⟨b.val + 1, h2⟩ h3 h4]
      congr 1 <;> apply Fin.ext <;> simp <;> omega
  rcases le_total i.val i'.val with hle | hle
  · have hk1 : i.val + (i'.val - i.val) < 6 := by omega
    have hk2 : j.val + (i'.val - i.val) < 6 := by omega
    rw [key i j (i'.val - i.val) hk1 hk2]
    congr 1 <;> apply Fin.ext <;> simp <;> omega
  · have hk1 : i'.val + (i.val - i'.val) < 6 := by omega
    have hk2 : j'.val + (i.val - i'.val) < 6 := by omega
    rw [key i' j' (i.val - i'.val) hk1 hk2]
    congr 1 <;> apply Fin.ext <;> simp <;> omega

theorem toep_canon (T : Matrix (Fin 6) (Fin 6) ℂ) (hT : IsToep T) (i j : Fin 6) :
    T i j = if h : i.val ≤ j.val then T 0 ⟨j.val - i.val, by omega⟩
      else T ⟨i.val - j.val, by omega⟩ 0 := by
  split
  · apply toep_diag T hT; simp; omega
  · apply toep_diag T hT; simp; omega



def InV (x : Fin 6 → ℂ) : Prop :=
  x 2 = 0 ∧ x 1 + 2 * x 3 = 0 ∧ x 5 = x 3 + x 4

theorem key_012 (T : Matrix (Fin 6) (Fin 6) ℂ) (hT : IsToep T)
    (ha : InV (T.row 0)) (hb : InV (T.row 1)) (hc : InV (T.row 2)) :
    (∀ j, T 0 j = 0) ∨ (∀ j, T 1 j = 0) ∨ (∀ j, T 2 j = 0) := by
  obtain ⟨hZa, hBa, hEa⟩ := ha
  obtain ⟨hZb, hBb, hEb⟩ := hb
  obtain ⟨hZc, hBc, hEc⟩ := hc
  simp only [Matrix.row_apply] at *
  left; intro j
  fin_cases j
  · have hid : T 0 0 = (-2 : ℂ) * (T 0 2) + (1 : ℂ) * (T 1 1 + 2 * T 1 3) := by
      rw [toep_canon T hT 0 0, toep_canon T hT 0 2, toep_canon T hT 1 1, toep_canon T hT 1 3]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBb]
    ring
  · have hid : T 0 1 = (1 : ℂ) * (T 1 2) := by
      rw [toep_canon T hT 0 1, toep_canon T hT 1 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZb]
    ring
  · have hid : T 0 2 = (1 : ℂ) * (T 0 2) := by
      rw [toep_canon T hT 0 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    ring
  · have hid : T 0 3 = (1/2 : ℂ) * (T 0 1 + 2 * T 0 3) + (-1/2 : ℂ) * (T 1 2) := by
      rw [toep_canon T hT 0 3, toep_canon T hT 0 1, toep_canon T hT 1 2]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hBa]
    try erw [hZb]
    ring
  · have hid : T 0 4 = (1 : ℂ) * (T 0 2) + (1/2 : ℂ) * (T 0 1 + 2 * T 0 3) + (-1/2 : ℂ) * (T 1 2) + (1 : ℂ) * (T 1 5 - T 1 3 - T 1 4) := by
      rw [toep_canon T hT 0 4, toep_canon T hT 0 2, toep_canon T hT 0 1, toep_canon T hT 0 3, toep_canon T hT 1 2, toep_canon T hT 1 5, toep_canon T hT 1 3, toep_canon T hT 1 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hZb]
    try erw [hEb]
    ring
  · have hid : T 0 5 = (1 : ℂ) * (T 0 2) + (1 : ℂ) * (T 0 1 + 2 * T 0 3) + (1 : ℂ) * (T 0 5 - T 0 3 - T 0 4) + (-1 : ℂ) * (T 1 2) + (1 : ℂ) * (T 1 5 - T 1 3 - T 1 4) := by
      rw [toep_canon T hT 0 5, toep_canon T hT 0 2, toep_canon T hT 0 1, toep_canon T hT 0 3, toep_canon T hT 0 4, toep_canon T hT 1 2, toep_canon T hT 1 5, toep_canon T hT 1 3, toep_canon T hT 1 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hEa]
    try erw [hZb]
    try erw [hEb]
    ring

theorem key_013 (T : Matrix (Fin 6) (Fin 6) ℂ) (hT : IsToep T)
    (ha : InV (T.row 0)) (hb : InV (T.row 1)) (hc : InV (T.row 3)) :
    (∀ j, T 0 j = 0) ∨ (∀ j, T 1 j = 0) ∨ (∀ j, T 3 j = 0) := by
  obtain ⟨hZa, hBa, hEa⟩ := ha
  obtain ⟨hZb, hBb, hEb⟩ := hb
  obtain ⟨hZc, hBc, hEc⟩ := hc
  simp only [Matrix.row_apply] at *
  left; intro j
  fin_cases j
  · have hid : T 0 0 = (-2 : ℂ) * (T 0 2) + (1 : ℂ) * (T 1 1 + 2 * T 1 3) := by
      rw [toep_canon T hT 0 0, toep_canon T hT 0 2, toep_canon T hT 1 1, toep_canon T hT 1 3]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBb]
    ring
  · have hid : T 0 1 = (1 : ℂ) * (T 1 2) := by
      rw [toep_canon T hT 0 1, toep_canon T hT 1 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZb]
    ring
  · have hid : T 0 2 = (1 : ℂ) * (T 0 2) := by
      rw [toep_canon T hT 0 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    ring
  · have hid : T 0 3 = (1/2 : ℂ) * (T 0 1 + 2 * T 0 3) + (-1/2 : ℂ) * (T 1 2) := by
      rw [toep_canon T hT 0 3, toep_canon T hT 0 1, toep_canon T hT 1 2]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hBa]
    try erw [hZb]
    ring
  · have hid : T 0 4 = (1 : ℂ) * (T 0 2) + (1/2 : ℂ) * (T 0 1 + 2 * T 0 3) + (-1/2 : ℂ) * (T 1 2) + (1 : ℂ) * (T 1 5 - T 1 3 - T 1 4) := by
      rw [toep_canon T hT 0 4, toep_canon T hT 0 2, toep_canon T hT 0 1, toep_canon T hT 0 3, toep_canon T hT 1 2, toep_canon T hT 1 5, toep_canon T hT 1 3, toep_canon T hT 1 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hZb]
    try erw [hEb]
    ring
  · have hid : T 0 5 = (1 : ℂ) * (T 0 2) + (1 : ℂ) * (T 0 1 + 2 * T 0 3) + (1 : ℂ) * (T 0 5 - T 0 3 - T 0 4) + (-1 : ℂ) * (T 1 2) + (1 : ℂ) * (T 1 5 - T 1 3 - T 1 4) := by
      rw [toep_canon T hT 0 5, toep_canon T hT 0 2, toep_canon T hT 0 1, toep_canon T hT 0 3, toep_canon T hT 0 4, toep_canon T hT 1 2, toep_canon T hT 1 5, toep_canon T hT 1 3, toep_canon T hT 1 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hEa]
    try erw [hZb]
    try erw [hEb]
    ring

theorem key_014 (T : Matrix (Fin 6) (Fin 6) ℂ) (hT : IsToep T)
    (ha : InV (T.row 0)) (hb : InV (T.row 1)) (hc : InV (T.row 4)) :
    (∀ j, T 0 j = 0) ∨ (∀ j, T 1 j = 0) ∨ (∀ j, T 4 j = 0) := by
  obtain ⟨hZa, hBa, hEa⟩ := ha
  obtain ⟨hZb, hBb, hEb⟩ := hb
  obtain ⟨hZc, hBc, hEc⟩ := hc
  simp only [Matrix.row_apply] at *
  left; intro j
  fin_cases j
  · have hid : T 0 0 = (-2 : ℂ) * (T 0 2) + (1 : ℂ) * (T 1 1 + 2 * T 1 3) := by
      rw [toep_canon T hT 0 0, toep_canon T hT 0 2, toep_canon T hT 1 1, toep_canon T hT 1 3]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBb]
    ring
  · have hid : T 0 1 = (1 : ℂ) * (T 1 2) := by
      rw [toep_canon T hT 0 1, toep_canon T hT 1 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZb]
    ring
  · have hid : T 0 2 = (1 : ℂ) * (T 0 2) := by
      rw [toep_canon T hT 0 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    ring
  · have hid : T 0 3 = (1/2 : ℂ) * (T 0 1 + 2 * T 0 3) + (-1/2 : ℂ) * (T 1 2) := by
      rw [toep_canon T hT 0 3, toep_canon T hT 0 1, toep_canon T hT 1 2]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hBa]
    try erw [hZb]
    ring
  · have hid : T 0 4 = (1 : ℂ) * (T 0 2) + (1/2 : ℂ) * (T 0 1 + 2 * T 0 3) + (-1/2 : ℂ) * (T 1 2) + (1 : ℂ) * (T 1 5 - T 1 3 - T 1 4) := by
      rw [toep_canon T hT 0 4, toep_canon T hT 0 2, toep_canon T hT 0 1, toep_canon T hT 0 3, toep_canon T hT 1 2, toep_canon T hT 1 5, toep_canon T hT 1 3, toep_canon T hT 1 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hZb]
    try erw [hEb]
    ring
  · have hid : T 0 5 = (1 : ℂ) * (T 0 2) + (1 : ℂ) * (T 0 1 + 2 * T 0 3) + (1 : ℂ) * (T 0 5 - T 0 3 - T 0 4) + (-1 : ℂ) * (T 1 2) + (1 : ℂ) * (T 1 5 - T 1 3 - T 1 4) := by
      rw [toep_canon T hT 0 5, toep_canon T hT 0 2, toep_canon T hT 0 1, toep_canon T hT 0 3, toep_canon T hT 0 4, toep_canon T hT 1 2, toep_canon T hT 1 5, toep_canon T hT 1 3, toep_canon T hT 1 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hEa]
    try erw [hZb]
    try erw [hEb]
    ring

theorem key_015 (T : Matrix (Fin 6) (Fin 6) ℂ) (hT : IsToep T)
    (ha : InV (T.row 0)) (hb : InV (T.row 1)) (hc : InV (T.row 5)) :
    (∀ j, T 0 j = 0) ∨ (∀ j, T 1 j = 0) ∨ (∀ j, T 5 j = 0) := by
  obtain ⟨hZa, hBa, hEa⟩ := ha
  obtain ⟨hZb, hBb, hEb⟩ := hb
  obtain ⟨hZc, hBc, hEc⟩ := hc
  simp only [Matrix.row_apply] at *
  left; intro j
  fin_cases j
  · have hid : T 0 0 = (-2 : ℂ) * (T 0 2) + (1 : ℂ) * (T 1 1 + 2 * T 1 3) := by
      rw [toep_canon T hT 0 0, toep_canon T hT 0 2, toep_canon T hT 1 1, toep_canon T hT 1 3]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBb]
    ring
  · have hid : T 0 1 = (1 : ℂ) * (T 1 2) := by
      rw [toep_canon T hT 0 1, toep_canon T hT 1 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZb]
    ring
  · have hid : T 0 2 = (1 : ℂ) * (T 0 2) := by
      rw [toep_canon T hT 0 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    ring
  · have hid : T 0 3 = (1/2 : ℂ) * (T 0 1 + 2 * T 0 3) + (-1/2 : ℂ) * (T 1 2) := by
      rw [toep_canon T hT 0 3, toep_canon T hT 0 1, toep_canon T hT 1 2]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hBa]
    try erw [hZb]
    ring
  · have hid : T 0 4 = (1 : ℂ) * (T 0 2) + (1/2 : ℂ) * (T 0 1 + 2 * T 0 3) + (-1/2 : ℂ) * (T 1 2) + (1 : ℂ) * (T 1 5 - T 1 3 - T 1 4) := by
      rw [toep_canon T hT 0 4, toep_canon T hT 0 2, toep_canon T hT 0 1, toep_canon T hT 0 3, toep_canon T hT 1 2, toep_canon T hT 1 5, toep_canon T hT 1 3, toep_canon T hT 1 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hZb]
    try erw [hEb]
    ring
  · have hid : T 0 5 = (1 : ℂ) * (T 0 2) + (1 : ℂ) * (T 0 1 + 2 * T 0 3) + (1 : ℂ) * (T 0 5 - T 0 3 - T 0 4) + (-1 : ℂ) * (T 1 2) + (1 : ℂ) * (T 1 5 - T 1 3 - T 1 4) := by
      rw [toep_canon T hT 0 5, toep_canon T hT 0 2, toep_canon T hT 0 1, toep_canon T hT 0 3, toep_canon T hT 0 4, toep_canon T hT 1 2, toep_canon T hT 1 5, toep_canon T hT 1 3, toep_canon T hT 1 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hEa]
    try erw [hZb]
    try erw [hEb]
    ring

theorem key_023 (T : Matrix (Fin 6) (Fin 6) ℂ) (hT : IsToep T)
    (ha : InV (T.row 0)) (hb : InV (T.row 2)) (hc : InV (T.row 3)) :
    (∀ j, T 0 j = 0) ∨ (∀ j, T 2 j = 0) ∨ (∀ j, T 3 j = 0) := by
  obtain ⟨hZa, hBa, hEa⟩ := ha
  obtain ⟨hZb, hBb, hEb⟩ := hb
  obtain ⟨hZc, hBc, hEc⟩ := hc
  simp only [Matrix.row_apply] at *
  right; left; intro j
  fin_cases j
  · have hid : T 2 0 = (-2 : ℂ) * (T 2 2) + (1 : ℂ) * (T 3 1 + 2 * T 3 3) := by
      rw [toep_canon T hT 2 0, toep_canon T hT 2 2, toep_canon T hT 3 1, toep_canon T hT 3 3]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZb]
    try erw [hBc]
    ring
  · have hid : T 2 1 = (4/3 : ℂ) * (T 0 2) + (-2/3 : ℂ) * (T 0 1 + 2 * T 0 3) + (1 : ℂ) * (T 2 1 + 2 * T 2 3) + (4/3 : ℂ) * (T 2 5 - T 2 3 - T 2 4) := by
      rw [toep_canon T hT 2 1, toep_canon T hT 0 2, toep_canon T hT 0 1, toep_canon T hT 0 3, toep_canon T hT 2 3, toep_canon T hT 2 5, toep_canon T hT 2 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hBb]
    try erw [hEb]
    ring
  · have hid : T 2 2 = (1 : ℂ) * (T 2 2) := by
      rw [toep_canon T hT 2 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZb]
    ring
  · have hid : T 2 3 = (-2/3 : ℂ) * (T 0 2) + (1/3 : ℂ) * (T 0 1 + 2 * T 0 3) + (-2/3 : ℂ) * (T 2 5 - T 2 3 - T 2 4) := by
      rw [toep_canon T hT 2 3, toep_canon T hT 0 2, toep_canon T hT 0 1, toep_canon T hT 0 3, toep_canon T hT 2 5, toep_canon T hT 2 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hEb]
    ring
  · have hid : T 2 4 = (1 : ℂ) * (T 0 2) := by
      rw [toep_canon T hT 2 4, toep_canon T hT 0 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    ring
  · have hid : T 2 5 = (1/3 : ℂ) * (T 0 2) + (1/3 : ℂ) * (T 0 1 + 2 * T 0 3) + (1/3 : ℂ) * (T 2 5 - T 2 3 - T 2 4) := by
      rw [toep_canon T hT 2 5, toep_canon T hT 0 2, toep_canon T hT 0 1, toep_canon T hT 0 3, toep_canon T hT 2 3, toep_canon T hT 2 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hEb]
    ring

theorem key_024 (T : Matrix (Fin 6) (Fin 6) ℂ) (hT : IsToep T)
    (ha : InV (T.row 0)) (hb : InV (T.row 2)) (hc : InV (T.row 4)) :
    (∀ j, T 0 j = 0) ∨ (∀ j, T 2 j = 0) ∨ (∀ j, T 4 j = 0) := by
  obtain ⟨hZa, hBa, hEa⟩ := ha
  obtain ⟨hZb, hBb, hEb⟩ := hb
  obtain ⟨hZc, hBc, hEc⟩ := hc
  simp only [Matrix.row_apply] at *
  right; left; intro j
  fin_cases j
  · have hid : T 2 0 = (1 : ℂ) * (T 4 2) := by
      rw [toep_canon T hT 2 0, toep_canon T hT 4 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZc]
    ring
  · have hid : T 2 1 = (4/3 : ℂ) * (T 0 2) + (-2/3 : ℂ) * (T 0 1 + 2 * T 0 3) + (1 : ℂ) * (T 2 1 + 2 * T 2 3) + (4/3 : ℂ) * (T 2 5 - T 2 3 - T 2 4) := by
      rw [toep_canon T hT 2 1, toep_canon T hT 0 2, toep_canon T hT 0 1, toep_canon T hT 0 3, toep_canon T hT 2 3, toep_canon T hT 2 5, toep_canon T hT 2 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hBb]
    try erw [hEb]
    ring
  · have hid : T 2 2 = (1 : ℂ) * (T 2 2) := by
      rw [toep_canon T hT 2 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZb]
    ring
  · have hid : T 2 3 = (-2/3 : ℂ) * (T 0 2) + (1/3 : ℂ) * (T 0 1 + 2 * T 0 3) + (-2/3 : ℂ) * (T 2 5 - T 2 3 - T 2 4) := by
      rw [toep_canon T hT 2 3, toep_canon T hT 0 2, toep_canon T hT 0 1, toep_canon T hT 0 3, toep_canon T hT 2 5, toep_canon T hT 2 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hEb]
    ring
  · have hid : T 2 4 = (1 : ℂ) * (T 0 2) := by
      rw [toep_canon T hT 2 4, toep_canon T hT 0 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    ring
  · have hid : T 2 5 = (1/3 : ℂ) * (T 0 2) + (1/3 : ℂ) * (T 0 1 + 2 * T 0 3) + (1/3 : ℂ) * (T 2 5 - T 2 3 - T 2 4) := by
      rw [toep_canon T hT 2 5, toep_canon T hT 0 2, toep_canon T hT 0 1, toep_canon T hT 0 3, toep_canon T hT 2 3, toep_canon T hT 2 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hEb]
    ring

theorem key_025 (T : Matrix (Fin 6) (Fin 6) ℂ) (hT : IsToep T)
    (ha : InV (T.row 0)) (hb : InV (T.row 2)) (hc : InV (T.row 5)) :
    (∀ j, T 0 j = 0) ∨ (∀ j, T 2 j = 0) ∨ (∀ j, T 5 j = 0) := by
  obtain ⟨hZa, hBa, hEa⟩ := ha
  obtain ⟨hZb, hBb, hEb⟩ := hb
  obtain ⟨hZc, hBc, hEc⟩ := hc
  simp only [Matrix.row_apply] at *
  right; left; intro j
  fin_cases j
  · have hid : T 2 0 = (-4/3 : ℂ) * (T 0 2) + (2/3 : ℂ) * (T 0 1 + 2 * T 0 3) + (1 : ℂ) * (T 2 2) + (-1 : ℂ) * (T 2 1 + 2 * T 2 3) + (-4/3 : ℂ) * (T 2 5 - T 2 3 - T 2 4) + (-1 : ℂ) * (T 5 5 - T 5 3 - T 5 4) := by
      rw [toep_canon T hT 2 0, toep_canon T hT 0 2, toep_canon T hT 0 1, toep_canon T hT 0 3, toep_canon T hT 2 2, toep_canon T hT 2 1, toep_canon T hT 2 3, toep_canon T hT 2 5, toep_canon T hT 2 4, toep_canon T hT 5 5, toep_canon T hT 5 3, toep_canon T hT 5 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hZb]
    try erw [hBb]
    try erw [hEb]
    try erw [hEc]
    ring
  · have hid : T 2 1 = (4/3 : ℂ) * (T 0 2) + (-2/3 : ℂ) * (T 0 1 + 2 * T 0 3) + (1 : ℂ) * (T 2 1 + 2 * T 2 3) + (4/3 : ℂ) * (T 2 5 - T 2 3 - T 2 4) := by
      rw [toep_canon T hT 2 1, toep_canon T hT 0 2, toep_canon T hT 0 1, toep_canon T hT 0 3, toep_canon T hT 2 3, toep_canon T hT 2 5, toep_canon T hT 2 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hBb]
    try erw [hEb]
    ring
  · have hid : T 2 2 = (1 : ℂ) * (T 2 2) := by
      rw [toep_canon T hT 2 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZb]
    ring
  · have hid : T 2 3 = (-2/3 : ℂ) * (T 0 2) + (1/3 : ℂ) * (T 0 1 + 2 * T 0 3) + (-2/3 : ℂ) * (T 2 5 - T 2 3 - T 2 4) := by
      rw [toep_canon T hT 2 3, toep_canon T hT 0 2, toep_canon T hT 0 1, toep_canon T hT 0 3, toep_canon T hT 2 5, toep_canon T hT 2 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hEb]
    ring
  · have hid : T 2 4 = (1 : ℂ) * (T 0 2) := by
      rw [toep_canon T hT 2 4, toep_canon T hT 0 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    ring
  · have hid : T 2 5 = (1/3 : ℂ) * (T 0 2) + (1/3 : ℂ) * (T 0 1 + 2 * T 0 3) + (1/3 : ℂ) * (T 2 5 - T 2 3 - T 2 4) := by
      rw [toep_canon T hT 2 5, toep_canon T hT 0 2, toep_canon T hT 0 1, toep_canon T hT 0 3, toep_canon T hT 2 3, toep_canon T hT 2 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hEb]
    ring

theorem key_034 (T : Matrix (Fin 6) (Fin 6) ℂ) (hT : IsToep T)
    (ha : InV (T.row 0)) (hb : InV (T.row 3)) (hc : InV (T.row 4)) :
    (∀ j, T 0 j = 0) ∨ (∀ j, T 3 j = 0) ∨ (∀ j, T 4 j = 0) := by
  obtain ⟨hZa, hBa, hEa⟩ := ha
  obtain ⟨hZb, hBb, hEb⟩ := hb
  obtain ⟨hZc, hBc, hEc⟩ := hc
  simp only [Matrix.row_apply] at *
  right; left; intro j
  fin_cases j
  · have hid : T 3 0 = (-2 : ℂ) * (T 3 2) + (1 : ℂ) * (T 4 1 + 2 * T 4 3) := by
      rw [toep_canon T hT 3 0, toep_canon T hT 3 2, toep_canon T hT 4 1, toep_canon T hT 4 3]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZb]
    try erw [hBc]
    ring
  · have hid : T 3 1 = (1 : ℂ) * (T 4 2) := by
      rw [toep_canon T hT 3 1, toep_canon T hT 4 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZc]
    ring
  · have hid : T 3 2 = (1 : ℂ) * (T 3 2) := by
      rw [toep_canon T hT 3 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZb]
    ring
  · have hid : T 3 3 = (1/2 : ℂ) * (T 3 1 + 2 * T 3 3) + (-1/2 : ℂ) * (T 4 2) := by
      rw [toep_canon T hT 3 3, toep_canon T hT 3 1, toep_canon T hT 4 2]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hBb]
    try erw [hZc]
    ring
  · have hid : T 3 4 = (1 : ℂ) * (T 0 2) + (-1/2 : ℂ) * (T 3 1 + 2 * T 3 3) + (-1 : ℂ) * (T 3 5 - T 3 3 - T 3 4) + (1/2 : ℂ) * (T 4 2) := by
      rw [toep_canon T hT 3 4, toep_canon T hT 0 2, toep_canon T hT 3 1, toep_canon T hT 3 3, toep_canon T hT 3 5, toep_canon T hT 4 2]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBb]
    try erw [hEb]
    try erw [hZc]
    ring
  · have hid : T 3 5 = (1 : ℂ) * (T 0 2) := by
      rw [toep_canon T hT 3 5, toep_canon T hT 0 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    ring

theorem key_035 (T : Matrix (Fin 6) (Fin 6) ℂ) (hT : IsToep T)
    (ha : InV (T.row 0)) (hb : InV (T.row 3)) (hc : InV (T.row 5)) :
    (∀ j, T 0 j = 0) ∨ (∀ j, T 3 j = 0) ∨ (∀ j, T 5 j = 0) := by
  obtain ⟨hZa, hBa, hEa⟩ := ha
  obtain ⟨hZb, hBb, hEb⟩ := hb
  obtain ⟨hZc, hBc, hEc⟩ := hc
  simp only [Matrix.row_apply] at *
  right; left; intro j
  fin_cases j
  · have hid : T 3 0 = (1 : ℂ) * (T 5 2) := by
      rw [toep_canon T hT 3 0, toep_canon T hT 5 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZc]
    ring
  · have hid : T 3 1 = (-2/3 : ℂ) * (T 3 2) + (1/3 : ℂ) * (T 3 1 + 2 * T 3 3) + (-2/3 : ℂ) * (T 5 5 - T 5 3 - T 5 4) := by
      rw [toep_canon T hT 3 1, toep_canon T hT 3 2, toep_canon T hT 3 3, toep_canon T hT 5 5, toep_canon T hT 5 3, toep_canon T hT 5 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZb]
    try erw [hBb]
    try erw [hEc]
    ring
  · have hid : T 3 2 = (1 : ℂ) * (T 3 2) := by
      rw [toep_canon T hT 3 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZb]
    ring
  · have hid : T 3 3 = (1/3 : ℂ) * (T 3 2) + (1/3 : ℂ) * (T 3 1 + 2 * T 3 3) + (1/3 : ℂ) * (T 5 5 - T 5 3 - T 5 4) := by
      rw [toep_canon T hT 3 3, toep_canon T hT 3 2, toep_canon T hT 3 1, toep_canon T hT 5 5, toep_canon T hT 5 3, toep_canon T hT 5 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZb]
    try erw [hBb]
    try erw [hEc]
    ring
  · have hid : T 3 4 = (1 : ℂ) * (T 0 2) + (-1/3 : ℂ) * (T 3 2) + (-1/3 : ℂ) * (T 3 1 + 2 * T 3 3) + (-1 : ℂ) * (T 3 5 - T 3 3 - T 3 4) + (-1/3 : ℂ) * (T 5 5 - T 5 3 - T 5 4) := by
      rw [toep_canon T hT 3 4, toep_canon T hT 0 2, toep_canon T hT 3 2, toep_canon T hT 3 1, toep_canon T hT 3 3, toep_canon T hT 3 5, toep_canon T hT 5 5, toep_canon T hT 5 3, toep_canon T hT 5 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hZb]
    try erw [hBb]
    try erw [hEb]
    try erw [hEc]
    ring
  · have hid : T 3 5 = (1 : ℂ) * (T 0 2) := by
      rw [toep_canon T hT 3 5, toep_canon T hT 0 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    ring

theorem key_045 (T : Matrix (Fin 6) (Fin 6) ℂ) (hT : IsToep T)
    (ha : InV (T.row 0)) (hb : InV (T.row 4)) (hc : InV (T.row 5)) :
    (∀ j, T 0 j = 0) ∨ (∀ j, T 4 j = 0) ∨ (∀ j, T 5 j = 0) := by
  obtain ⟨hZa, hBa, hEa⟩ := ha
  obtain ⟨hZb, hBb, hEb⟩ := hb
  obtain ⟨hZc, hBc, hEc⟩ := hc
  simp only [Matrix.row_apply] at *
  right; left; intro j
  fin_cases j
  · have hid : T 4 0 = (-2 : ℂ) * (T 4 2) + (1 : ℂ) * (T 5 1 + 2 * T 5 3) := by
      rw [toep_canon T hT 4 0, toep_canon T hT 4 2, toep_canon T hT 5 1, toep_canon T hT 5 3]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZb]
    try erw [hBc]
    ring
  · have hid : T 4 1 = (1 : ℂ) * (T 5 2) := by
      rw [toep_canon T hT 4 1, toep_canon T hT 5 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZc]
    ring
  · have hid : T 4 2 = (1 : ℂ) * (T 4 2) := by
      rw [toep_canon T hT 4 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZb]
    ring
  · have hid : T 4 3 = (1/2 : ℂ) * (T 4 1 + 2 * T 4 3) + (-1/2 : ℂ) * (T 5 2) := by
      rw [toep_canon T hT 4 3, toep_canon T hT 4 1, toep_canon T hT 5 2]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hBb]
    try erw [hZc]
    ring
  · have hid : T 4 4 = (1 : ℂ) * (T 4 2) + (1/2 : ℂ) * (T 4 1 + 2 * T 4 3) + (-1/2 : ℂ) * (T 5 2) + (1 : ℂ) * (T 5 5 - T 5 3 - T 5 4) := by
      rw [toep_canon T hT 4 4, toep_canon T hT 4 2, toep_canon T hT 4 1, toep_canon T hT 4 3, toep_canon T hT 5 2, toep_canon T hT 5 5, toep_canon T hT 5 3, toep_canon T hT 5 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZb]
    try erw [hBb]
    try erw [hZc]
    try erw [hEc]
    ring
  · have hid : T 4 5 = (1 : ℂ) * (T 4 2) + (1 : ℂ) * (T 4 1 + 2 * T 4 3) + (1 : ℂ) * (T 4 5 - T 4 3 - T 4 4) + (-1 : ℂ) * (T 5 2) + (1 : ℂ) * (T 5 5 - T 5 3 - T 5 4) := by
      rw [toep_canon T hT 4 5, toep_canon T hT 4 2, toep_canon T hT 4 1, toep_canon T hT 4 3, toep_canon T hT 4 4, toep_canon T hT 5 2, toep_canon T hT 5 5, toep_canon T hT 5 3, toep_canon T hT 5 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZb]
    try erw [hBb]
    try erw [hEb]
    try erw [hZc]
    try erw [hEc]
    ring

theorem key_123 (T : Matrix (Fin 6) (Fin 6) ℂ) (hT : IsToep T)
    (ha : InV (T.row 1)) (hb : InV (T.row 2)) (hc : InV (T.row 3)) :
    (∀ j, T 1 j = 0) ∨ (∀ j, T 2 j = 0) ∨ (∀ j, T 3 j = 0) := by
  obtain ⟨hZa, hBa, hEa⟩ := ha
  obtain ⟨hZb, hBb, hEb⟩ := hb
  obtain ⟨hZc, hBc, hEc⟩ := hc
  simp only [Matrix.row_apply] at *
  left; intro j
  fin_cases j
  · have hid : T 1 0 = (-2 : ℂ) * (T 1 2) + (1 : ℂ) * (T 2 1 + 2 * T 2 3) := by
      rw [toep_canon T hT 1 0, toep_canon T hT 1 2, toep_canon T hT 2 1, toep_canon T hT 2 3]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBb]
    ring
  · have hid : T 1 1 = (1 : ℂ) * (T 2 2) := by
      rw [toep_canon T hT 1 1, toep_canon T hT 2 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZb]
    ring
  · have hid : T 1 2 = (1 : ℂ) * (T 1 2) := by
      rw [toep_canon T hT 1 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    ring
  · have hid : T 1 3 = (1/2 : ℂ) * (T 1 1 + 2 * T 1 3) + (-1/2 : ℂ) * (T 2 2) := by
      rw [toep_canon T hT 1 3, toep_canon T hT 1 1, toep_canon T hT 2 2]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hBa]
    try erw [hZb]
    ring
  · have hid : T 1 4 = (1 : ℂ) * (T 1 2) + (1/2 : ℂ) * (T 1 1 + 2 * T 1 3) + (-1/2 : ℂ) * (T 2 2) + (1 : ℂ) * (T 2 5 - T 2 3 - T 2 4) := by
      rw [toep_canon T hT 1 4, toep_canon T hT 1 2, toep_canon T hT 1 1, toep_canon T hT 1 3, toep_canon T hT 2 2, toep_canon T hT 2 5, toep_canon T hT 2 3, toep_canon T hT 2 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hZb]
    try erw [hEb]
    ring
  · have hid : T 1 5 = (1 : ℂ) * (T 1 2) + (1 : ℂ) * (T 1 1 + 2 * T 1 3) + (1 : ℂ) * (T 1 5 - T 1 3 - T 1 4) + (-1 : ℂ) * (T 2 2) + (1 : ℂ) * (T 2 5 - T 2 3 - T 2 4) := by
      rw [toep_canon T hT 1 5, toep_canon T hT 1 2, toep_canon T hT 1 1, toep_canon T hT 1 3, toep_canon T hT 1 4, toep_canon T hT 2 2, toep_canon T hT 2 5, toep_canon T hT 2 3, toep_canon T hT 2 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hEa]
    try erw [hZb]
    try erw [hEb]
    ring

theorem key_124 (T : Matrix (Fin 6) (Fin 6) ℂ) (hT : IsToep T)
    (ha : InV (T.row 1)) (hb : InV (T.row 2)) (hc : InV (T.row 4)) :
    (∀ j, T 1 j = 0) ∨ (∀ j, T 2 j = 0) ∨ (∀ j, T 4 j = 0) := by
  obtain ⟨hZa, hBa, hEa⟩ := ha
  obtain ⟨hZb, hBb, hEb⟩ := hb
  obtain ⟨hZc, hBc, hEc⟩ := hc
  simp only [Matrix.row_apply] at *
  left; intro j
  fin_cases j
  · have hid : T 1 0 = (-2 : ℂ) * (T 1 2) + (1 : ℂ) * (T 2 1 + 2 * T 2 3) := by
      rw [toep_canon T hT 1 0, toep_canon T hT 1 2, toep_canon T hT 2 1, toep_canon T hT 2 3]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBb]
    ring
  · have hid : T 1 1 = (1 : ℂ) * (T 2 2) := by
      rw [toep_canon T hT 1 1, toep_canon T hT 2 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZb]
    ring
  · have hid : T 1 2 = (1 : ℂ) * (T 1 2) := by
      rw [toep_canon T hT 1 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    ring
  · have hid : T 1 3 = (1/2 : ℂ) * (T 1 1 + 2 * T 1 3) + (-1/2 : ℂ) * (T 2 2) := by
      rw [toep_canon T hT 1 3, toep_canon T hT 1 1, toep_canon T hT 2 2]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hBa]
    try erw [hZb]
    ring
  · have hid : T 1 4 = (1 : ℂ) * (T 1 2) + (1/2 : ℂ) * (T 1 1 + 2 * T 1 3) + (-1/2 : ℂ) * (T 2 2) + (1 : ℂ) * (T 2 5 - T 2 3 - T 2 4) := by
      rw [toep_canon T hT 1 4, toep_canon T hT 1 2, toep_canon T hT 1 1, toep_canon T hT 1 3, toep_canon T hT 2 2, toep_canon T hT 2 5, toep_canon T hT 2 3, toep_canon T hT 2 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hZb]
    try erw [hEb]
    ring
  · have hid : T 1 5 = (1 : ℂ) * (T 1 2) + (1 : ℂ) * (T 1 1 + 2 * T 1 3) + (1 : ℂ) * (T 1 5 - T 1 3 - T 1 4) + (-1 : ℂ) * (T 2 2) + (1 : ℂ) * (T 2 5 - T 2 3 - T 2 4) := by
      rw [toep_canon T hT 1 5, toep_canon T hT 1 2, toep_canon T hT 1 1, toep_canon T hT 1 3, toep_canon T hT 1 4, toep_canon T hT 2 2, toep_canon T hT 2 5, toep_canon T hT 2 3, toep_canon T hT 2 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hEa]
    try erw [hZb]
    try erw [hEb]
    ring

theorem key_125 (T : Matrix (Fin 6) (Fin 6) ℂ) (hT : IsToep T)
    (ha : InV (T.row 1)) (hb : InV (T.row 2)) (hc : InV (T.row 5)) :
    (∀ j, T 1 j = 0) ∨ (∀ j, T 2 j = 0) ∨ (∀ j, T 5 j = 0) := by
  obtain ⟨hZa, hBa, hEa⟩ := ha
  obtain ⟨hZb, hBb, hEb⟩ := hb
  obtain ⟨hZc, hBc, hEc⟩ := hc
  simp only [Matrix.row_apply] at *
  left; intro j
  fin_cases j
  · have hid : T 1 0 = (-2 : ℂ) * (T 1 2) + (1 : ℂ) * (T 2 1 + 2 * T 2 3) := by
      rw [toep_canon T hT 1 0, toep_canon T hT 1 2, toep_canon T hT 2 1, toep_canon T hT 2 3]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBb]
    ring
  · have hid : T 1 1 = (1 : ℂ) * (T 2 2) := by
      rw [toep_canon T hT 1 1, toep_canon T hT 2 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZb]
    ring
  · have hid : T 1 2 = (1 : ℂ) * (T 1 2) := by
      rw [toep_canon T hT 1 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    ring
  · have hid : T 1 3 = (1/2 : ℂ) * (T 1 1 + 2 * T 1 3) + (-1/2 : ℂ) * (T 2 2) := by
      rw [toep_canon T hT 1 3, toep_canon T hT 1 1, toep_canon T hT 2 2]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hBa]
    try erw [hZb]
    ring
  · have hid : T 1 4 = (1 : ℂ) * (T 1 2) + (1/2 : ℂ) * (T 1 1 + 2 * T 1 3) + (-1/2 : ℂ) * (T 2 2) + (1 : ℂ) * (T 2 5 - T 2 3 - T 2 4) := by
      rw [toep_canon T hT 1 4, toep_canon T hT 1 2, toep_canon T hT 1 1, toep_canon T hT 1 3, toep_canon T hT 2 2, toep_canon T hT 2 5, toep_canon T hT 2 3, toep_canon T hT 2 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hZb]
    try erw [hEb]
    ring
  · have hid : T 1 5 = (1 : ℂ) * (T 1 2) + (1 : ℂ) * (T 1 1 + 2 * T 1 3) + (1 : ℂ) * (T 1 5 - T 1 3 - T 1 4) + (-1 : ℂ) * (T 2 2) + (1 : ℂ) * (T 2 5 - T 2 3 - T 2 4) := by
      rw [toep_canon T hT 1 5, toep_canon T hT 1 2, toep_canon T hT 1 1, toep_canon T hT 1 3, toep_canon T hT 1 4, toep_canon T hT 2 2, toep_canon T hT 2 5, toep_canon T hT 2 3, toep_canon T hT 2 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hEa]
    try erw [hZb]
    try erw [hEb]
    ring

theorem key_134 (T : Matrix (Fin 6) (Fin 6) ℂ) (hT : IsToep T)
    (ha : InV (T.row 1)) (hb : InV (T.row 3)) (hc : InV (T.row 4)) :
    (∀ j, T 1 j = 0) ∨ (∀ j, T 3 j = 0) ∨ (∀ j, T 4 j = 0) := by
  obtain ⟨hZa, hBa, hEa⟩ := ha
  obtain ⟨hZb, hBb, hEb⟩ := hb
  obtain ⟨hZc, hBc, hEc⟩ := hc
  simp only [Matrix.row_apply] at *
  right; left; intro j
  fin_cases j
  · have hid : T 3 0 = (-2 : ℂ) * (T 3 2) + (1 : ℂ) * (T 4 1 + 2 * T 4 3) := by
      rw [toep_canon T hT 3 0, toep_canon T hT 3 2, toep_canon T hT 4 1, toep_canon T hT 4 3]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZb]
    try erw [hBc]
    ring
  · have hid : T 3 1 = (4/3 : ℂ) * (T 1 2) + (-2/3 : ℂ) * (T 1 1 + 2 * T 1 3) + (1 : ℂ) * (T 3 1 + 2 * T 3 3) + (4/3 : ℂ) * (T 3 5 - T 3 3 - T 3 4) := by
      rw [toep_canon T hT 3 1, toep_canon T hT 1 2, toep_canon T hT 1 1, toep_canon T hT 1 3, toep_canon T hT 3 3, toep_canon T hT 3 5, toep_canon T hT 3 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hBb]
    try erw [hEb]
    ring
  · have hid : T 3 2 = (1 : ℂ) * (T 3 2) := by
      rw [toep_canon T hT 3 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZb]
    ring
  · have hid : T 3 3 = (-2/3 : ℂ) * (T 1 2) + (1/3 : ℂ) * (T 1 1 + 2 * T 1 3) + (-2/3 : ℂ) * (T 3 5 - T 3 3 - T 3 4) := by
      rw [toep_canon T hT 3 3, toep_canon T hT 1 2, toep_canon T hT 1 1, toep_canon T hT 1 3, toep_canon T hT 3 5, toep_canon T hT 3 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hEb]
    ring
  · have hid : T 3 4 = (1 : ℂ) * (T 1 2) := by
      rw [toep_canon T hT 3 4, toep_canon T hT 1 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    ring
  · have hid : T 3 5 = (1/3 : ℂ) * (T 1 2) + (1/3 : ℂ) * (T 1 1 + 2 * T 1 3) + (1/3 : ℂ) * (T 3 5 - T 3 3 - T 3 4) := by
      rw [toep_canon T hT 3 5, toep_canon T hT 1 2, toep_canon T hT 1 1, toep_canon T hT 1 3, toep_canon T hT 3 3, toep_canon T hT 3 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hEb]
    ring

theorem key_135 (T : Matrix (Fin 6) (Fin 6) ℂ) (hT : IsToep T)
    (ha : InV (T.row 1)) (hb : InV (T.row 3)) (hc : InV (T.row 5)) :
    (∀ j, T 1 j = 0) ∨ (∀ j, T 3 j = 0) ∨ (∀ j, T 5 j = 0) := by
  obtain ⟨hZa, hBa, hEa⟩ := ha
  obtain ⟨hZb, hBb, hEb⟩ := hb
  obtain ⟨hZc, hBc, hEc⟩ := hc
  simp only [Matrix.row_apply] at *
  right; left; intro j
  fin_cases j
  · have hid : T 3 0 = (1 : ℂ) * (T 5 2) := by
      rw [toep_canon T hT 3 0, toep_canon T hT 5 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZc]
    ring
  · have hid : T 3 1 = (4/3 : ℂ) * (T 1 2) + (-2/3 : ℂ) * (T 1 1 + 2 * T 1 3) + (1 : ℂ) * (T 3 1 + 2 * T 3 3) + (4/3 : ℂ) * (T 3 5 - T 3 3 - T 3 4) := by
      rw [toep_canon T hT 3 1, toep_canon T hT 1 2, toep_canon T hT 1 1, toep_canon T hT 1 3, toep_canon T hT 3 3, toep_canon T hT 3 5, toep_canon T hT 3 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hBb]
    try erw [hEb]
    ring
  · have hid : T 3 2 = (1 : ℂ) * (T 3 2) := by
      rw [toep_canon T hT 3 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZb]
    ring
  · have hid : T 3 3 = (-2/3 : ℂ) * (T 1 2) + (1/3 : ℂ) * (T 1 1 + 2 * T 1 3) + (-2/3 : ℂ) * (T 3 5 - T 3 3 - T 3 4) := by
      rw [toep_canon T hT 3 3, toep_canon T hT 1 2, toep_canon T hT 1 1, toep_canon T hT 1 3, toep_canon T hT 3 5, toep_canon T hT 3 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hEb]
    ring
  · have hid : T 3 4 = (1 : ℂ) * (T 1 2) := by
      rw [toep_canon T hT 3 4, toep_canon T hT 1 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    ring
  · have hid : T 3 5 = (1/3 : ℂ) * (T 1 2) + (1/3 : ℂ) * (T 1 1 + 2 * T 1 3) + (1/3 : ℂ) * (T 3 5 - T 3 3 - T 3 4) := by
      rw [toep_canon T hT 3 5, toep_canon T hT 1 2, toep_canon T hT 1 1, toep_canon T hT 1 3, toep_canon T hT 3 3, toep_canon T hT 3 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hEb]
    ring

theorem key_145 (T : Matrix (Fin 6) (Fin 6) ℂ) (hT : IsToep T)
    (ha : InV (T.row 1)) (hb : InV (T.row 4)) (hc : InV (T.row 5)) :
    (∀ j, T 1 j = 0) ∨ (∀ j, T 4 j = 0) ∨ (∀ j, T 5 j = 0) := by
  obtain ⟨hZa, hBa, hEa⟩ := ha
  obtain ⟨hZb, hBb, hEb⟩ := hb
  obtain ⟨hZc, hBc, hEc⟩ := hc
  simp only [Matrix.row_apply] at *
  right; left; intro j
  fin_cases j
  · have hid : T 4 0 = (-2 : ℂ) * (T 4 2) + (1 : ℂ) * (T 5 1 + 2 * T 5 3) := by
      rw [toep_canon T hT 4 0, toep_canon T hT 4 2, toep_canon T hT 5 1, toep_canon T hT 5 3]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZb]
    try erw [hBc]
    ring
  · have hid : T 4 1 = (1 : ℂ) * (T 5 2) := by
      rw [toep_canon T hT 4 1, toep_canon T hT 5 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZc]
    ring
  · have hid : T 4 2 = (1 : ℂ) * (T 4 2) := by
      rw [toep_canon T hT 4 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZb]
    ring
  · have hid : T 4 3 = (1/2 : ℂ) * (T 4 1 + 2 * T 4 3) + (-1/2 : ℂ) * (T 5 2) := by
      rw [toep_canon T hT 4 3, toep_canon T hT 4 1, toep_canon T hT 5 2]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hBb]
    try erw [hZc]
    ring
  · have hid : T 4 4 = (1 : ℂ) * (T 1 2) + (-1/2 : ℂ) * (T 4 1 + 2 * T 4 3) + (-1 : ℂ) * (T 4 5 - T 4 3 - T 4 4) + (1/2 : ℂ) * (T 5 2) := by
      rw [toep_canon T hT 4 4, toep_canon T hT 1 2, toep_canon T hT 4 1, toep_canon T hT 4 3, toep_canon T hT 4 5, toep_canon T hT 5 2]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBb]
    try erw [hEb]
    try erw [hZc]
    ring
  · have hid : T 4 5 = (1 : ℂ) * (T 1 2) := by
      rw [toep_canon T hT 4 5, toep_canon T hT 1 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    ring

theorem key_234 (T : Matrix (Fin 6) (Fin 6) ℂ) (hT : IsToep T)
    (ha : InV (T.row 2)) (hb : InV (T.row 3)) (hc : InV (T.row 4)) :
    (∀ j, T 2 j = 0) ∨ (∀ j, T 3 j = 0) ∨ (∀ j, T 4 j = 0) := by
  obtain ⟨hZa, hBa, hEa⟩ := ha
  obtain ⟨hZb, hBb, hEb⟩ := hb
  obtain ⟨hZc, hBc, hEc⟩ := hc
  simp only [Matrix.row_apply] at *
  left; intro j
  fin_cases j
  · have hid : T 2 0 = (-2 : ℂ) * (T 2 2) + (1 : ℂ) * (T 3 1 + 2 * T 3 3) := by
      rw [toep_canon T hT 2 0, toep_canon T hT 2 2, toep_canon T hT 3 1, toep_canon T hT 3 3]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBb]
    ring
  · have hid : T 2 1 = (1 : ℂ) * (T 3 2) := by
      rw [toep_canon T hT 2 1, toep_canon T hT 3 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZb]
    ring
  · have hid : T 2 2 = (1 : ℂ) * (T 2 2) := by
      rw [toep_canon T hT 2 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    ring
  · have hid : T 2 3 = (1/2 : ℂ) * (T 2 1 + 2 * T 2 3) + (-1/2 : ℂ) * (T 3 2) := by
      rw [toep_canon T hT 2 3, toep_canon T hT 2 1, toep_canon T hT 3 2]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hBa]
    try erw [hZb]
    ring
  · have hid : T 2 4 = (1 : ℂ) * (T 2 2) + (1/2 : ℂ) * (T 2 1 + 2 * T 2 3) + (-1/2 : ℂ) * (T 3 2) + (1 : ℂ) * (T 3 5 - T 3 3 - T 3 4) := by
      rw [toep_canon T hT 2 4, toep_canon T hT 2 2, toep_canon T hT 2 1, toep_canon T hT 2 3, toep_canon T hT 3 2, toep_canon T hT 3 5, toep_canon T hT 3 3, toep_canon T hT 3 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hZb]
    try erw [hEb]
    ring
  · have hid : T 2 5 = (1 : ℂ) * (T 2 2) + (1 : ℂ) * (T 2 1 + 2 * T 2 3) + (1 : ℂ) * (T 2 5 - T 2 3 - T 2 4) + (-1 : ℂ) * (T 3 2) + (1 : ℂ) * (T 3 5 - T 3 3 - T 3 4) := by
      rw [toep_canon T hT 2 5, toep_canon T hT 2 2, toep_canon T hT 2 1, toep_canon T hT 2 3, toep_canon T hT 2 4, toep_canon T hT 3 2, toep_canon T hT 3 5, toep_canon T hT 3 3, toep_canon T hT 3 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hEa]
    try erw [hZb]
    try erw [hEb]
    ring

theorem key_235 (T : Matrix (Fin 6) (Fin 6) ℂ) (hT : IsToep T)
    (ha : InV (T.row 2)) (hb : InV (T.row 3)) (hc : InV (T.row 5)) :
    (∀ j, T 2 j = 0) ∨ (∀ j, T 3 j = 0) ∨ (∀ j, T 5 j = 0) := by
  obtain ⟨hZa, hBa, hEa⟩ := ha
  obtain ⟨hZb, hBb, hEb⟩ := hb
  obtain ⟨hZc, hBc, hEc⟩ := hc
  simp only [Matrix.row_apply] at *
  left; intro j
  fin_cases j
  · have hid : T 2 0 = (-2 : ℂ) * (T 2 2) + (1 : ℂ) * (T 3 1 + 2 * T 3 3) := by
      rw [toep_canon T hT 2 0, toep_canon T hT 2 2, toep_canon T hT 3 1, toep_canon T hT 3 3]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBb]
    ring
  · have hid : T 2 1 = (1 : ℂ) * (T 3 2) := by
      rw [toep_canon T hT 2 1, toep_canon T hT 3 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZb]
    ring
  · have hid : T 2 2 = (1 : ℂ) * (T 2 2) := by
      rw [toep_canon T hT 2 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    ring
  · have hid : T 2 3 = (1/2 : ℂ) * (T 2 1 + 2 * T 2 3) + (-1/2 : ℂ) * (T 3 2) := by
      rw [toep_canon T hT 2 3, toep_canon T hT 2 1, toep_canon T hT 3 2]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hBa]
    try erw [hZb]
    ring
  · have hid : T 2 4 = (1 : ℂ) * (T 2 2) + (1/2 : ℂ) * (T 2 1 + 2 * T 2 3) + (-1/2 : ℂ) * (T 3 2) + (1 : ℂ) * (T 3 5 - T 3 3 - T 3 4) := by
      rw [toep_canon T hT 2 4, toep_canon T hT 2 2, toep_canon T hT 2 1, toep_canon T hT 2 3, toep_canon T hT 3 2, toep_canon T hT 3 5, toep_canon T hT 3 3, toep_canon T hT 3 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hZb]
    try erw [hEb]
    ring
  · have hid : T 2 5 = (1 : ℂ) * (T 2 2) + (1 : ℂ) * (T 2 1 + 2 * T 2 3) + (1 : ℂ) * (T 2 5 - T 2 3 - T 2 4) + (-1 : ℂ) * (T 3 2) + (1 : ℂ) * (T 3 5 - T 3 3 - T 3 4) := by
      rw [toep_canon T hT 2 5, toep_canon T hT 2 2, toep_canon T hT 2 1, toep_canon T hT 2 3, toep_canon T hT 2 4, toep_canon T hT 3 2, toep_canon T hT 3 5, toep_canon T hT 3 3, toep_canon T hT 3 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hEa]
    try erw [hZb]
    try erw [hEb]
    ring

theorem key_245 (T : Matrix (Fin 6) (Fin 6) ℂ) (hT : IsToep T)
    (ha : InV (T.row 2)) (hb : InV (T.row 4)) (hc : InV (T.row 5)) :
    (∀ j, T 2 j = 0) ∨ (∀ j, T 4 j = 0) ∨ (∀ j, T 5 j = 0) := by
  obtain ⟨hZa, hBa, hEa⟩ := ha
  obtain ⟨hZb, hBb, hEb⟩ := hb
  obtain ⟨hZc, hBc, hEc⟩ := hc
  simp only [Matrix.row_apply] at *
  right; left; intro j
  fin_cases j
  · have hid : T 4 0 = (-2 : ℂ) * (T 4 2) + (1 : ℂ) * (T 5 1 + 2 * T 5 3) := by
      rw [toep_canon T hT 4 0, toep_canon T hT 4 2, toep_canon T hT 5 1, toep_canon T hT 5 3]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZb]
    try erw [hBc]
    ring
  · have hid : T 4 1 = (4/3 : ℂ) * (T 2 2) + (-2/3 : ℂ) * (T 2 1 + 2 * T 2 3) + (1 : ℂ) * (T 4 1 + 2 * T 4 3) + (4/3 : ℂ) * (T 4 5 - T 4 3 - T 4 4) := by
      rw [toep_canon T hT 4 1, toep_canon T hT 2 2, toep_canon T hT 2 1, toep_canon T hT 2 3, toep_canon T hT 4 3, toep_canon T hT 4 5, toep_canon T hT 4 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hBb]
    try erw [hEb]
    ring
  · have hid : T 4 2 = (1 : ℂ) * (T 4 2) := by
      rw [toep_canon T hT 4 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZb]
    ring
  · have hid : T 4 3 = (-2/3 : ℂ) * (T 2 2) + (1/3 : ℂ) * (T 2 1 + 2 * T 2 3) + (-2/3 : ℂ) * (T 4 5 - T 4 3 - T 4 4) := by
      rw [toep_canon T hT 4 3, toep_canon T hT 2 2, toep_canon T hT 2 1, toep_canon T hT 2 3, toep_canon T hT 4 5, toep_canon T hT 4 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hEb]
    ring
  · have hid : T 4 4 = (1 : ℂ) * (T 2 2) := by
      rw [toep_canon T hT 4 4, toep_canon T hT 2 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    ring
  · have hid : T 4 5 = (1/3 : ℂ) * (T 2 2) + (1/3 : ℂ) * (T 2 1 + 2 * T 2 3) + (1/3 : ℂ) * (T 4 5 - T 4 3 - T 4 4) := by
      rw [toep_canon T hT 4 5, toep_canon T hT 2 2, toep_canon T hT 2 1, toep_canon T hT 2 3, toep_canon T hT 4 3, toep_canon T hT 4 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hEb]
    ring

theorem key_345 (T : Matrix (Fin 6) (Fin 6) ℂ) (hT : IsToep T)
    (ha : InV (T.row 3)) (hb : InV (T.row 4)) (hc : InV (T.row 5)) :
    (∀ j, T 3 j = 0) ∨ (∀ j, T 4 j = 0) ∨ (∀ j, T 5 j = 0) := by
  obtain ⟨hZa, hBa, hEa⟩ := ha
  obtain ⟨hZb, hBb, hEb⟩ := hb
  obtain ⟨hZc, hBc, hEc⟩ := hc
  simp only [Matrix.row_apply] at *
  left; intro j
  fin_cases j
  · have hid : T 3 0 = (-2 : ℂ) * (T 3 2) + (1 : ℂ) * (T 4 1 + 2 * T 4 3) := by
      rw [toep_canon T hT 3 0, toep_canon T hT 3 2, toep_canon T hT 4 1, toep_canon T hT 4 3]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBb]
    ring
  · have hid : T 3 1 = (1 : ℂ) * (T 4 2) := by
      rw [toep_canon T hT 3 1, toep_canon T hT 4 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZb]
    ring
  · have hid : T 3 2 = (1 : ℂ) * (T 3 2) := by
      rw [toep_canon T hT 3 2]
      norm_num
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    ring
  · have hid : T 3 3 = (1/2 : ℂ) * (T 3 1 + 2 * T 3 3) + (-1/2 : ℂ) * (T 4 2) := by
      rw [toep_canon T hT 3 3, toep_canon T hT 3 1, toep_canon T hT 4 2]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hBa]
    try erw [hZb]
    ring
  · have hid : T 3 4 = (1 : ℂ) * (T 3 2) + (1/2 : ℂ) * (T 3 1 + 2 * T 3 3) + (-1/2 : ℂ) * (T 4 2) + (1 : ℂ) * (T 4 5 - T 4 3 - T 4 4) := by
      rw [toep_canon T hT 3 4, toep_canon T hT 3 2, toep_canon T hT 3 1, toep_canon T hT 3 3, toep_canon T hT 4 2, toep_canon T hT 4 5, toep_canon T hT 4 3, toep_canon T hT 4 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hZb]
    try erw [hEb]
    ring
  · have hid : T 3 5 = (1 : ℂ) * (T 3 2) + (1 : ℂ) * (T 3 1 + 2 * T 3 3) + (1 : ℂ) * (T 3 5 - T 3 3 - T 3 4) + (-1 : ℂ) * (T 4 2) + (1 : ℂ) * (T 4 5 - T 4 3 - T 4 4) := by
      rw [toep_canon T hT 3 5, toep_canon T hT 3 2, toep_canon T hT 3 1, toep_canon T hT 3 3, toep_canon T hT 3 4, toep_canon T hT 4 2, toep_canon T hT 4 5, toep_canon T hT 4 3, toep_canon T hT 4 4]
      norm_num; ring
    conv_lhs => rw [show ∀ (x y : Fin 6), T x y = T ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ from fun x y => rfl]
    erw [hid]
    try erw [hZa]
    try erw [hBa]
    try erw [hEa]
    try erw [hZb]
    try erw [hEb]
    ring

theorem key (T : Matrix (Fin 6) (Fin 6) ℂ) (hT : IsToep T) (a b c : Fin 6)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : InV (T.row a)) (hb : InV (T.row b)) (hc : InV (T.row c)) :
    (∀ j, T a j = 0) ∨ (∀ j, T b j = 0) ∨ (∀ j, T c j = 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c

  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · have hres := key_012 T hT ha hb hc
    rcases hres with h | h | h
    · left; exact h
    · right; left; exact h
    · right; right; exact h
  · have hres := key_013 T hT ha hb hc
    rcases hres with h | h | h
    · left; exact h
    · right; left; exact h
    · right; right; exact h
  · have hres := key_014 T hT ha hb hc
    rcases hres with h | h | h
    · left; exact h
    · right; left; exact h
    · right; right; exact h
  · have hres := key_015 T hT ha hb hc
    rcases hres with h | h | h
    · left; exact h
    · right; left; exact h
    · right; right; exact h
  · exact absurd rfl (by assumption)
  · have hres := key_012 T hT ha hc hb
    rcases hres with h | h | h
    · left; exact h
    · right; right; exact h
    · right; left; exact h
  · exact absurd rfl (by assumption)
  · have hres := key_023 T hT ha hb hc
    rcases hres with h | h | h
    · left; exact h
    · right; left; exact h
    · right; right; exact h
  · have hres := key_024 T hT ha hb hc
    rcases hres with h | h | h
    · left; exact h
    · right; left; exact h
    · right; right; exact h
  · have hres := key_025 T hT ha hb hc
    rcases hres with h | h | h
    · left; exact h
    · right; left; exact h
    · right; right; exact h
  · exact absurd rfl (by assumption)
  · have hres := key_013 T hT ha hc hb
    rcases hres with h | h | h
    · left; exact h
    · right; right; exact h
    · right; left; exact h
  · have hres := key_023 T hT ha hc hb
    rcases hres with h | h | h
    · left; exact h
    · right; right; exact h
    · right; left; exact h
  · exact absurd rfl (by assumption)
  · have hres := key_034 T hT ha hb hc
    rcases hres with h | h | h
    · left; exact h
    · right; left; exact h
    · right; right; exact h
  · have hres := key_035 T hT ha hb hc
    rcases hres with h | h | h
    · left; exact h
    · right; left; exact h
    · right; right; exact h
  · exact absurd rfl (by assumption)
  · have hres := key_014 T hT ha hc hb
    rcases hres with h | h | h
    · left; exact h
    · right; right; exact h
    · right; left; exact h
  · have hres := key_024 T hT ha hc hb
    rcases hres with h | h | h
    · left; exact h
    · right; right; exact h
    · right; left; exact h
  · have hres := key_034 T hT ha hc hb
    rcases hres with h | h | h
    · left; exact h
    · right; right; exact h
    · right; left; exact h
  · exact absurd rfl (by assumption)
  · have hres := key_045 T hT ha hb hc
    rcases hres with h | h | h
    · left; exact h
    · right; left; exact h
    · right; right; exact h
  · exact absurd rfl (by assumption)
  · have hres := key_015 T hT ha hc hb
    rcases hres with h | h | h
    · left; exact h
    · right; right; exact h
    · right; left; exact h
  · have hres := key_025 T hT ha hc hb
    rcases hres with h | h | h
    · left; exact h
    · right; right; exact h
    · right; left; exact h
  · have hres := key_035 T hT ha hc hb
    rcases hres with h | h | h
    · left; exact h
    · right; right; exact h
    · right; left; exact h
  · have hres := key_045 T hT ha hc hb
    rcases hres with h | h | h
    · left; exact h
    · right; right; exact h
    · right; left; exact h
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · have hres := key_012 T hT hb ha hc
    rcases hres with h | h | h
    · right; left; exact h
    · left; exact h
    · right; right; exact h
  · have hres := key_013 T hT hb ha hc
    rcases hres with h | h | h
    · right; left; exact h
    · left; exact h
    · right; right; exact h
  · have hres := key_014 T hT hb ha hc
    rcases hres with h | h | h
    · right; left; exact h
    · left; exact h
    · right; right; exact h
  · have hres := key_015 T hT hb ha hc
    rcases hres with h | h | h
    · right; left; exact h
    · left; exact h
    · right; right; exact h
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · have hres := key_012 T hT hc ha hb
    rcases hres with h | h | h
    · right; right; exact h
    · left; exact h
    · right; left; exact h
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · have hres := key_123 T hT ha hb hc
    rcases hres with h | h | h
    · left; exact h
    · right; left; exact h
    · right; right; exact h
  · have hres := key_124 T hT ha hb hc
    rcases hres with h | h | h
    · left; exact h
    · right; left; exact h
    · right; right; exact h
  · have hres := key_125 T hT ha hb hc
    rcases hres with h | h | h
    · left; exact h
    · right; left; exact h
    · right; right; exact h
  · have hres := key_013 T hT hc ha hb
    rcases hres with h | h | h
    · right; right; exact h
    · left; exact h
    · right; left; exact h
  · exact absurd rfl (by assumption)
  · have hres := key_123 T hT ha hc hb
    rcases hres with h | h | h
    · left; exact h
    · right; right; exact h
    · right; left; exact h
  · exact absurd rfl (by assumption)
  · have hres := key_134 T hT ha hb hc
    rcases hres with h | h | h
    · left; exact h
    · right; left; exact h
    · right; right; exact h
  · have hres := key_135 T hT ha hb hc
    rcases hres with h | h | h
    · left; exact h
    · right; left; exact h
    · right; right; exact h
  · have hres := key_014 T hT hc ha hb
    rcases hres with h | h | h
    · right; right; exact h
    · left; exact h
    · right; left; exact h
  · exact absurd rfl (by assumption)
  · have hres := key_124 T hT ha hc hb
    rcases hres with h | h | h
    · left; exact h
    · right; right; exact h
    · right; left; exact h
  · have hres := key_134 T hT ha hc hb
    rcases hres with h | h | h
    · left; exact h
    · right; right; exact h
    · right; left; exact h
  · exact absurd rfl (by assumption)
  · have hres := key_145 T hT ha hb hc
    rcases hres with h | h | h
    · left; exact h
    · right; left; exact h
    · right; right; exact h
  · have hres := key_015 T hT hc ha hb
    rcases hres with h | h | h
    · right; right; exact h
    · left; exact h
    · right; left; exact h
  · exact absurd rfl (by assumption)
  · have hres := key_125 T hT ha hc hb
    rcases hres with h | h | h
    · left; exact h
    · right; right; exact h
    · right; left; exact h
  · have hres := key_135 T hT ha hc hb
    rcases hres with h | h | h
    · left; exact h
    · right; right; exact h
    · right; left; exact h
  · have hres := key_145 T hT ha hc hb
    rcases hres with h | h | h
    · left; exact h
    · right; right; exact h
    · right; left; exact h
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · have hres := key_012 T hT hb hc ha
    rcases hres with h | h | h
    · right; left; exact h
    · right; right; exact h
    · left; exact h
  · exact absurd rfl (by assumption)
  · have hres := key_023 T hT hb ha hc
    rcases hres with h | h | h
    · right; left; exact h
    · left; exact h
    · right; right; exact h
  · have hres := key_024 T hT hb ha hc
    rcases hres with h | h | h
    · right; left; exact h
    · left; exact h
    · right; right; exact h
  · have hres := key_025 T hT hb ha hc
    rcases hres with h | h | h
    · right; left; exact h
    · left; exact h
    · right; right; exact h
  · have hres := key_012 T hT hc hb ha
    rcases hres with h | h | h
    · right; right; exact h
    · right; left; exact h
    · left; exact h
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · have hres := key_123 T hT hb ha hc
    rcases hres with h | h | h
    · right; left; exact h
    · left; exact h
    · right; right; exact h
  · have hres := key_124 T hT hb ha hc
    rcases hres with h | h | h
    · right; left; exact h
    · left; exact h
    · right; right; exact h
  · have hres := key_125 T hT hb ha hc
    rcases hres with h | h | h
    · right; left; exact h
    · left; exact h
    · right; right; exact h
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · have hres := key_023 T hT hc ha hb
    rcases hres with h | h | h
    · right; right; exact h
    · left; exact h
    · right; left; exact h
  · have hres := key_123 T hT hc ha hb
    rcases hres with h | h | h
    · right; right; exact h
    · left; exact h
    · right; left; exact h
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · have hres := key_234 T hT ha hb hc
    rcases hres with h | h | h
    · left; exact h
    · right; left; exact h
    · right; right; exact h
  · have hres := key_235 T hT ha hb hc
    rcases hres with h | h | h
    · left; exact h
    · right; left; exact h
    · right; right; exact h
  · have hres := key_024 T hT hc ha hb
    rcases hres with h | h | h
    · right; right; exact h
    · left; exact h
    · right; left; exact h
  · have hres := key_124 T hT hc ha hb
    rcases hres with h | h | h
    · right; right; exact h
    · left; exact h
    · right; left; exact h
  · exact absurd rfl (by assumption)
  · have hres := key_234 T hT ha hc hb
    rcases hres with h | h | h
    · left; exact h
    · right; right; exact h
    · right; left; exact h
  · exact absurd rfl (by assumption)
  · have hres := key_245 T hT ha hb hc
    rcases hres with h | h | h
    · left; exact h
    · right; left; exact h
    · right; right; exact h
  · have hres := key_025 T hT hc ha hb
    rcases hres with h | h | h
    · right; right; exact h
    · left; exact h
    · right; left; exact h
  · have hres := key_125 T hT hc ha hb
    rcases hres with h | h | h
    · right; right; exact h
    · left; exact h
    · right; left; exact h
  · exact absurd rfl (by assumption)
  · have hres := key_235 T hT ha hc hb
    rcases hres with h | h | h
    · left; exact h
    · right; right; exact h
    · right; left; exact h
  · have hres := key_245 T hT ha hc hb
    rcases hres with h | h | h
    · left; exact h
    · right; right; exact h
    · right; left; exact h
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · have hres := key_013 T hT hb hc ha
    rcases hres with h | h | h
    · right; left; exact h
    · right; right; exact h
    · left; exact h
  · have hres := key_023 T hT hb hc ha
    rcases hres with h | h | h
    · right; left; exact h
    · right; right; exact h
    · left; exact h
  · exact absurd rfl (by assumption)
  · have hres := key_034 T hT hb ha hc
    rcases hres with h | h | h
    · right; left; exact h
    · left; exact h
    · right; right; exact h
  · have hres := key_035 T hT hb ha hc
    rcases hres with h | h | h
    · right; left; exact h
    · left; exact h
    · right; right; exact h
  · have hres := key_013 T hT hc hb ha
    rcases hres with h | h | h
    · right; right; exact h
    · right; left; exact h
    · left; exact h
  · exact absurd rfl (by assumption)
  · have hres := key_123 T hT hb hc ha
    rcases hres with h | h | h
    · right; left; exact h
    · right; right; exact h
    · left; exact h
  · exact absurd rfl (by assumption)
  · have hres := key_134 T hT hb ha hc
    rcases hres with h | h | h
    · right; left; exact h
    · left; exact h
    · right; right; exact h
  · have hres := key_135 T hT hb ha hc
    rcases hres with h | h | h
    · right; left; exact h
    · left; exact h
    · right; right; exact h
  · have hres := key_023 T hT hc hb ha
    rcases hres with h | h | h
    · right; right; exact h
    · right; left; exact h
    · left; exact h
  · have hres := key_123 T hT hc hb ha
    rcases hres with h | h | h
    · right; right; exact h
    · right; left; exact h
    · left; exact h
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · have hres := key_234 T hT hb ha hc
    rcases hres with h | h | h
    · right; left; exact h
    · left; exact h
    · right; right; exact h
  · have hres := key_235 T hT hb ha hc
    rcases hres with h | h | h
    · right; left; exact h
    · left; exact h
    · right; right; exact h
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · have hres := key_034 T hT hc ha hb
    rcases hres with h | h | h
    · right; right; exact h
    · left; exact h
    · right; left; exact h
  · have hres := key_134 T hT hc ha hb
    rcases hres with h | h | h
    · right; right; exact h
    · left; exact h
    · right; left; exact h
  · have hres := key_234 T hT hc ha hb
    rcases hres with h | h | h
    · right; right; exact h
    · left; exact h
    · right; left; exact h
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · have hres := key_345 T hT ha hb hc
    rcases hres with h | h | h
    · left; exact h
    · right; left; exact h
    · right; right; exact h
  · have hres := key_035 T hT hc ha hb
    rcases hres with h | h | h
    · right; right; exact h
    · left; exact h
    · right; left; exact h
  · have hres := key_135 T hT hc ha hb
    rcases hres with h | h | h
    · right; right; exact h
    · left; exact h
    · right; left; exact h
  · have hres := key_235 T hT hc ha hb
    rcases hres with h | h | h
    · right; right; exact h
    · left; exact h
    · right; left; exact h
  · exact absurd rfl (by assumption)
  · have hres := key_345 T hT ha hc hb
    rcases hres with h | h | h
    · left; exact h
    · right; right; exact h
    · right; left; exact h
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · have hres := key_014 T hT hb hc ha
    rcases hres with h | h | h
    · right; left; exact h
    · right; right; exact h
    · left; exact h
  · have hres := key_024 T hT hb hc ha
    rcases hres with h | h | h
    · right; left; exact h
    · right; right; exact h
    · left; exact h
  · have hres := key_034 T hT hb hc ha
    rcases hres with h | h | h
    · right; left; exact h
    · right; right; exact h
    · left; exact h
  · exact absurd rfl (by assumption)
  · have hres := key_045 T hT hb ha hc
    rcases hres with h | h | h
    · right; left; exact h
    · left; exact h
    · right; right; exact h
  · have hres := key_014 T hT hc hb ha
    rcases hres with h | h | h
    · right; right; exact h
    · right; left; exact h
    · left; exact h
  · exact absurd rfl (by assumption)
  · have hres := key_124 T hT hb hc ha
    rcases hres with h | h | h
    · right; left; exact h
    · right; right; exact h
    · left; exact h
  · have hres := key_134 T hT hb hc ha
    rcases hres with h | h | h
    · right; left; exact h
    · right; right; exact h
    · left; exact h
  · exact absurd rfl (by assumption)
  · have hres := key_145 T hT hb ha hc
    rcases hres with h | h | h
    · right; left; exact h
    · left; exact h
    · right; right; exact h
  · have hres := key_024 T hT hc hb ha
    rcases hres with h | h | h
    · right; right; exact h
    · right; left; exact h
    · left; exact h
  · have hres := key_124 T hT hc hb ha
    rcases hres with h | h | h
    · right; right; exact h
    · right; left; exact h
    · left; exact h
  · exact absurd rfl (by assumption)
  · have hres := key_234 T hT hb hc ha
    rcases hres with h | h | h
    · right; left; exact h
    · right; right; exact h
    · left; exact h
  · exact absurd rfl (by assumption)
  · have hres := key_245 T hT hb ha hc
    rcases hres with h | h | h
    · right; left; exact h
    · left; exact h
    · right; right; exact h
  · have hres := key_034 T hT hc hb ha
    rcases hres with h | h | h
    · right; right; exact h
    · right; left; exact h
    · left; exact h
  · have hres := key_134 T hT hc hb ha
    rcases hres with h | h | h
    · right; right; exact h
    · right; left; exact h
    · left; exact h
  · have hres := key_234 T hT hc hb ha
    rcases hres with h | h | h
    · right; right; exact h
    · right; left; exact h
    · left; exact h
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · have hres := key_345 T hT hb ha hc
    rcases hres with h | h | h
    · right; left; exact h
    · left; exact h
    · right; right; exact h
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · have hres := key_045 T hT hc ha hb
    rcases hres with h | h | h
    · right; right; exact h
    · left; exact h
    · right; left; exact h
  · have hres := key_145 T hT hc ha hb
    rcases hres with h | h | h
    · right; right; exact h
    · left; exact h
    · right; left; exact h
  · have hres := key_245 T hT hc ha hb
    rcases hres with h | h | h
    · right; right; exact h
    · left; exact h
    · right; left; exact h
  · have hres := key_345 T hT hc ha hb
    rcases hres with h | h | h
    · right; right; exact h
    · left; exact h
    · right; left; exact h
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · have hres := key_015 T hT hb hc ha
    rcases hres with h | h | h
    · right; left; exact h
    · right; right; exact h
    · left; exact h
  · have hres := key_025 T hT hb hc ha
    rcases hres with h | h | h
    · right; left; exact h
    · right; right; exact h
    · left; exact h
  · have hres := key_035 T hT hb hc ha
    rcases hres with h | h | h
    · right; left; exact h
    · right; right; exact h
    · left; exact h
  · have hres := key_045 T hT hb hc ha
    rcases hres with h | h | h
    · right; left; exact h
    · right; right; exact h
    · left; exact h
  · exact absurd rfl (by assumption)
  · have hres := key_015 T hT hc hb ha
    rcases hres with h | h | h
    · right; right; exact h
    · right; left; exact h
    · left; exact h
  · exact absurd rfl (by assumption)
  · have hres := key_125 T hT hb hc ha
    rcases hres with h | h | h
    · right; left; exact h
    · right; right; exact h
    · left; exact h
  · have hres := key_135 T hT hb hc ha
    rcases hres with h | h | h
    · right; left; exact h
    · right; right; exact h
    · left; exact h
  · have hres := key_145 T hT hb hc ha
    rcases hres with h | h | h
    · right; left; exact h
    · right; right; exact h
    · left; exact h
  · exact absurd rfl (by assumption)
  · have hres := key_025 T hT hc hb ha
    rcases hres with h | h | h
    · right; right; exact h
    · right; left; exact h
    · left; exact h
  · have hres := key_125 T hT hc hb ha
    rcases hres with h | h | h
    · right; right; exact h
    · right; left; exact h
    · left; exact h
  · exact absurd rfl (by assumption)
  · have hres := key_235 T hT hb hc ha
    rcases hres with h | h | h
    · right; left; exact h
    · right; right; exact h
    · left; exact h
  · have hres := key_245 T hT hb hc ha
    rcases hres with h | h | h
    · right; left; exact h
    · right; right; exact h
    · left; exact h
  · exact absurd rfl (by assumption)
  · have hres := key_035 T hT hc hb ha
    rcases hres with h | h | h
    · right; right; exact h
    · right; left; exact h
    · left; exact h
  · have hres := key_135 T hT hc hb ha
    rcases hres with h | h | h
    · right; right; exact h
    · right; left; exact h
    · left; exact h
  · have hres := key_235 T hT hc hb ha
    rcases hres with h | h | h
    · right; right; exact h
    · right; left; exact h
    · left; exact h
  · exact absurd rfl (by assumption)
  · have hres := key_345 T hT hb hc ha
    rcases hres with h | h | h
    · right; left; exact h
    · right; right; exact h
    · left; exact h
  · exact absurd rfl (by assumption)
  · have hres := key_045 T hT hc hb ha
    rcases hres with h | h | h
    · right; right; exact h
    · right; left; exact h
    · left; exact h
  · have hres := key_145 T hT hc hb ha
    rcases hres with h | h | h
    · right; right; exact h
    · right; left; exact h
    · left; exact h
  · have hres := key_245 T hT hc hb ha
    rcases hres with h | h | h
    · right; right; exact h
    · right; left; exact h
    · left; exact h
  · have hres := key_345 T hT hc hb ha
    rcases hres with h | h | h
    · right; right; exact h
    · right; left; exact h
    · left; exact h
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)
  · exact absurd rfl (by assumption)

def u0 : Fin 6 → ℂ := ![1, 0, 0, 0, 0, 0]
def u1 : Fin 6 → ℂ := ![0, -2, 0, 1, 0, 1]
def u2 : Fin 6 → ℂ := ![0, 0, 0, 0, 1, 1]

def cexA : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j => if i = 0 then u0 j else if i = 1 then u1 j else if i = 2 then u2 j else 0

theorem inV_u0 : InV u0 := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [u0]

theorem inV_u1 : InV u1 := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [u1]

theorem inV_u2 : InV u2 := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [u2]

theorem inV_zero : InV (fun _ => (0 : ℂ)) := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp

theorem inV_add {x y : Fin 6 → ℂ} (hx : InV x) (hy : InV y) : InV (fun j => x j + y j) := by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨k1, k2, k3⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · simp [h1, k1]
  · simp only; linear_combination h2 + k2
  · simp only; linear_combination h3 + k3

theorem inV_smul {x : Fin 6 → ℂ} (a : ℂ) (hx : InV x) : InV (fun j => a * x j) := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨?_, ?_, ?_⟩
  · simp [h1]
  · simp only; linear_combination a * h2
  · simp only; linear_combination a * h3

theorem inV_sum {ι : Type} (s : Finset ι) (f : ι → Fin 6 → ℂ) (hf : ∀ k ∈ s, InV (f k)) :
    InV (fun j => ∑ k ∈ s, f k j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inV_zero
  | insert a s ha ih =>
    have h1 : InV (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : InV (fun j => ∑ k ∈ s, f k j) := ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
    have h3 := inV_add h1 h2
    simpa [Finset.sum_insert ha] using h3

theorem inV_comb (M : Matrix (Fin 6) (Fin 6) ℂ) (hM : ∀ k, InV (M.row k)) (x : Fin 6 → ℂ) :
    InV (fun j => ∑ k, x k * M k j) := by
  apply inV_sum
  intro k _
  exact inV_smul (x k) (hM k)

theorem cexA_rows (k : Fin 6) : InV (cexA.row k) := by
  fin_cases k
  · exact inV_u0
  · exact inV_u1
  · exact inV_u2
  · exact inV_zero
  · exact inV_zero
  · exact inV_zero

theorem row_eq_comb (X Y : Matrix (Fin 6) (Fin 6) ℂ) (i : Fin 6) :
    (X * Y).row i = fun j => ∑ k, X i k * Y k j := by
  funext j
  simp [Matrix.row_apply, Matrix.mul_apply]

/-- The three rows of the counterexample are linearly independent. -/
theorem cex_indep (p q r : ℂ)
    (h : ∀ j, p * cexA.row 0 j + q * cexA.row 1 j + r * cexA.row 2 j = 0) :
    p = 0 ∧ q = 0 ∧ r = 0 := by
  have h0 := h 0
  have h3 := h 3
  have h4 := h 4
  simp [Matrix.row_apply, cexA, u0, u1, u2] at h0 h3 h4
  exact ⟨h0, h3, h4⟩

theorem three_in_one (x y z v : Fin 6 → ℂ) (_hx0 : x 0 = 1)
    (hx : ∃ p : ℂ, ∀ j, x j = p * v j) (hy : ∃ p : ℂ, ∀ j, y j = p * v j)
    (hind : ∀ p q r : ℂ, (∀ j, p * x j + q * y j + r * z j = 0) → p = 0 ∧ q = 0 ∧ r = 0) :
    False := by
  obtain ⟨p, hp⟩ := hx
  obtain ⟨q, hq⟩ := hy
  by_cases hp0 : p = 0
  · have hx' : ∀ j, (1 : ℂ) * x j + 0 * y j + 0 * z j = 0 := by
      intro j; rw [hp j, hp0]; ring
    exact one_ne_zero (hind 1 0 0 hx').1
  · have hrel : ∀ j, q * x j + (-p) * y j + 0 * z j = 0 := by
      intro j; rw [hp j, hq j]; ring
    exact hp0 (neg_eq_zero.mp (hind q (-p) 0 hrel).2.1)

theorem three_in_two (x y z v w : Fin 6 → ℂ)
    (hx : ∃ p q : ℂ, ∀ j, x j = p * v j + q * w j)
    (hy : ∃ p q : ℂ, ∀ j, y j = p * v j + q * w j)
    (hz : ∃ p q : ℂ, ∀ j, z j = p * v j + q * w j)
    (hind : ∀ p q r : ℂ, (∀ j, p * x j + q * y j + r * z j = 0) → p = 0 ∧ q = 0 ∧ r = 0) :
    False := by
  obtain ⟨a1, b1, h1⟩ := hx
  obtain ⟨a2, b2, h2⟩ := hy
  obtain ⟨a3, b3, h3⟩ := hz
  by_cases hA : a2 * b3 - a3 * b2 = 0
  · by_cases hB : a3 * b1 - a1 * b3 = 0
    · by_cases hC : a1 * b2 - a2 * b1 = 0
      · by_cases ha1 : a1 = 0
        · by_cases hb1 : b1 = 0
          · have hx' : ∀ j, (1 : ℂ) * x j + 0 * y j + 0 * z j = 0 := by
              intro j; rw [h1 j, ha1, hb1]; ring
            exact one_ne_zero (hind 1 0 0 hx').1
          · have ha2 : a2 = 0 := by
              have hz0 : a2 * b1 = 0 := by linear_combination -hC + b2 * ha1
              exact (mul_eq_zero.mp hz0).resolve_right hb1
            have hrel : ∀ j, b2 * x j + (-b1) * y j + 0 * z j = 0 := by
              intro j; rw [h1 j, h2 j, ha1, ha2]; ring
            exact hb1 (neg_eq_zero.mp (hind b2 (-b1) 0 hrel).2.1)
        · have hrel : ∀ j, a2 * x j + (-a1) * y j + 0 * z j = 0 := by
            intro j; rw [h1 j, h2 j]; linear_combination (-w j) * hC
          exact ha1 (neg_eq_zero.mp (hind a2 (-a1) 0 hrel).2.1)
      · have hrel : ∀ j, (a2 * b3 - a3 * b2) * x j + (a3 * b1 - a1 * b3) * y j +
            (a1 * b2 - a2 * b1) * z j = 0 := by
          intro j; rw [h1 j, h2 j, h3 j]; ring
        exact hC (hind _ _ _ hrel).2.2
    · have hrel : ∀ j, (a2 * b3 - a3 * b2) * x j + (a3 * b1 - a1 * b3) * y j +
          (a1 * b2 - a2 * b1) * z j = 0 := by
        intro j; rw [h1 j, h2 j, h3 j]; ring
      exact hB (hind _ _ _ hrel).2.1
  · have hrel : ∀ j, (a2 * b3 - a3 * b2) * x j + (a3 * b1 - a1 * b3) * y j +
        (a1 * b2 - a2 * b1) * z j = 0 := by
      intro j; rw [h1 j, h2 j, h3 j]; ring
    exact hA (hind _ _ _ hrel).1

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hprop
  obtain ⟨Q, T, P, keep, hT, hQ, hP, hAQ⟩ := hprop 6 (by norm_num) cexA
  have hToep : IsToep T := hT
  -- inverse of P
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hQP : P⁻¹ * cexA = Q := by
    rw [hAQ, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hdet, Matrix.one_mul]
  -- rows of Q lie in V
  have hQrow : ∀ i, InV (Q.row i) := by
    intro i
    rw [← hQP, row_eq_comb]
    exact inV_comb cexA cexA_rows _
  have hTrow : ∀ i, keep i = true → InV (T.row i) := by
    intro i hi
    have h := hQrow i
    have heq : Q.row i = T.row i := by
      funext j
      simp [Matrix.row_apply, hQ i j, hi]
    rwa [heq] at h
  -- the nonzero kept rows
  classical
  let G : Finset (Fin 6) := Finset.univ.filter (fun k => keep k = true ∧ ¬ ∀ j, T k j = 0)
  have hG : G.card ≤ 2 := by
    by_contra hlt
    have h3 : 3 ≤ G.card := by omega
    obtain ⟨S, hSG, hScard⟩ := Finset.exists_subset_card_eq h3
    obtain ⟨a, b, c, hab, hac, hbc, hS⟩ := Finset.card_eq_three.mp hScard
    have ha : a ∈ G := hSG (by rw [hS]; simp)
    have hb : b ∈ G := hSG (by rw [hS]; simp)
    have hc : c ∈ G := hSG (by rw [hS]; simp)
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
    have key' := key T hToep a b c hab hac hbc (hTrow a ha.1) (hTrow b hb.1) (hTrow c hc.1)
    rcases key' with h | h | h
    · exact ha.2 h
    · exact hb.2 h
    · exact hc.2 h
  -- each row of cexA is a combination of the rows indexed by G
  have hcomb : ∀ i : Fin 6, ∃ f : Fin 6 → ℂ, ∀ j, cexA i j = ∑ k ∈ G, f k * T k j := by
    intro i
    refine ⟨fun k => P i k, ?_⟩
    intro j
    have h1 : cexA i j = ∑ k, P i k * Q k j := by
      rw [hAQ]; simp [Matrix.mul_apply]
    rw [h1]
    symm
    calc ∑ k ∈ G, P i k * T k j
        = ∑ k ∈ G, P i k * Q k j := by
          apply Finset.sum_congr rfl
          intro k hk
          simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          rw [hQ k j, hk.1]
          simp
      _ = ∑ k, P i k * Q k j := by
          apply Finset.sum_subset (Finset.subset_univ G)
          intro k _ hk
          simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hk
          by_cases hkk : keep k = true
          · have hz := hk hkk
            rw [hQ k j, hkk]
            simp [hz j]
          · rw [hQ k j]
            simp [hkk]
  have hx0 : cexA.row 0 0 = 1 := by simp [Matrix.row_apply, cexA, u0]
  have hind : ∀ p q r : ℂ, (∀ j, p * cexA.row 0 j + q * cexA.row 1 j + r * cexA.row 2 j = 0) →
      p = 0 ∧ q = 0 ∧ r = 0 := cex_indep
  have hcard : G.card = 0 ∨ G.card = 1 ∨ G.card = 2 := by omega
  rcases hcard with hc0 | hc1 | hc2
  · -- G empty: row 0 of cexA vanishes
    have hG0 : G = ∅ := Finset.card_eq_zero.mp hc0
    obtain ⟨f, hf⟩ := hcomb 0
    have := hf 0
    rw [hG0] at this
    simp at this
    rw [show cexA 0 0 = 1 from hx0] at this
    exact one_ne_zero this
  · obtain ⟨a, hGa⟩ := Finset.card_eq_one.mp hc1
    have hone : ∀ i : Fin 6, ∃ p : ℂ, ∀ j, cexA.row i j = p * T.row a j := by
      intro i
      obtain ⟨f, hf⟩ := hcomb i
      refine ⟨f a, ?_⟩
      intro j
      simp only [Matrix.row_apply]
      rw [hf j, hGa]
      simp
    exact three_in_one (cexA.row 0) (cexA.row 1) (cexA.row 2) (T.row a) hx0
      (hone 0) (hone 1) hind
  · obtain ⟨a, b, hab, hGab⟩ := Finset.card_eq_two.mp hc2
    have htwo : ∀ i : Fin 6, ∃ p q : ℂ, ∀ j, cexA.row i j = p * T.row a j + q * T.row b j := by
      intro i
      obtain ⟨f, hf⟩ := hcomb i
      refine ⟨f a, f b, ?_⟩
      intro j
      simp only [Matrix.row_apply]
      rw [hf j, hGab]
      rw [Finset.sum_pair hab]
    exact three_in_two (cexA.row 0) (cexA.row 1) (cexA.row 2) (T.row a) (T.row b)
      (htwo 0) (htwo 1) (htwo 2) hind

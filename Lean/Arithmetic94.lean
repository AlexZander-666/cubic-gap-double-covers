import Core94

/-! Arithmetic bounds used in the induction on the edge size in problem 94. -/

namespace P94

theorem twice_choose_two (m : ℕ) : 2 * m.choose 2 + m = m^2 := by
  have h := Nat.add_one_mul_choose_eq m 1
  rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right] at h
  grind only

theorem stepB (m : ℕ) : B (m+1) = B m + m^3 := by
  unfold B
  rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right]
  have h := twice_choose_two m
  grind only

theorem cubic (k : ℕ) (hk : 3 ≤ k) : k^3 ≤ 27 * k.choose 3 := by
  have h₁ : 2 * k ≤ 3 * (k - 1) := by omega
  have h₂ : k ≤ 3 * (k - 2) := by omega
  have h := Nat.mul_le_mul_left k (Nat.mul_le_mul h₁ h₂)
  have hq := Nat.choose_succ_right_eq k 1
  rw [Nat.choose_one_right] at hq
  have hl := Nat.choose_succ_right_eq k 2
  have he : k * (3 * (k - 1) * (3 * (k - 2))) = 54 * k.choose 3 := by grind only
  have hf : k * (2 * k * k) = 2 * k^3 := by grind only
  rw [he, hf] at h
  omega

theorem choose_two_add (d r : ℕ) :
    (d + r).choose 2 = d.choose 2 + r.choose 2 + d * r := by
  have hd := twice_choose_two d
  have hr := twice_choose_two r
  have h := twice_choose_two (d + r)
  have he : (d + r)^2 = 2 * (d.choose 2 + r.choose 2 + d * r) + (d + r) := by
    grind only
  omega

/-- The three classes touching the fixed transversal pair have the budget in (5). -/
theorem budget (m : ℕ) : m^2 + 2 * m * m.choose 2 = m^3 := by
  have h := twice_choose_two m
  grind only

/-- The saving from the two classes of pairs in case A, in units of one third. -/
theorem savingA (m d r : ℕ) (hd : 1 ≤ d) (hm : m = d + r) :
    3 * m.choose 2 ≤ 3 * m * d.choose 2 + d * r * (2 * r + 1) := by
  have hr := twice_choose_two r
  have he : d * r * (2 * r + 1) = 4 * d * r.choose 2 + 3 * (d * r) := by
    grind only
  have h₁ := Nat.mul_le_mul_right (d.choose 2) (show 3 ≤ 3 * m by omega)
  have h₂ := Nat.mul_le_mul_right (r.choose 2) (show 3 ≤ 4 * d by omega)
  rw [he, hm, choose_two_add, Nat.mul_add, Nat.mul_add]
  subst m
  omega

/-- The numerical bound for transversal number at least three, including the zero case. -/
theorem tauThree (k n : ℕ) (hk : 2 ≤ k) (hn : 4 * n ≤ k^2 * k.choose 2) :
    n + k.choose 3 ≤ B k := by
  have hq := twice_choose_two k
  have hl := Nat.choose_succ_right_eq k 2
  have ha : k * (k - 2) + 2 * k = k^2 := by
    have : k - 2 + 2 = k := by omega
    grind only
  have hb := Nat.mul_le_mul_right (k - 2) (show 4 ≤ 3 * k by omega)
  rw [Nat.mul_assoc] at hb
  have hc : 3 * k^2 + 4 * (k - 2) ≤ 12 * k.choose 2 := by omega
  have hd := Nat.mul_le_mul_right (k.choose 2) hc
  have he : (3 * k^2 + 4 * (k - 2)) * k.choose 2 =
      3 * (k^2 * k.choose 2) + 12 * k.choose 3 := by grind only
  have hf : 12 * k.choose 2 * k.choose 2 = 12 * B k := by unfold B; grind only
  rw [he, hf] at hd
  omega

end P94

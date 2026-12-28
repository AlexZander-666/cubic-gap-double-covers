import Labels94
namespace P94

def Claim : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    ∃ W : Family, Allowed k W ∧
      (∀ (α : Type) [Fintype α] [DecidableEq α] (F : Finset (Finset α)),
        Labels.admissible k F → (Labels.counted F).card ≤ N W) ∧
      N W + k.choose 3 ≤ B k ∧ B k ≤ N W + (k-1)^3 ∧
      k^3 ≤ 27 * (B k - N W) ∧ B k - N W ≤ k^3

theorem cubicGap : Claim := finiteGround

end P94

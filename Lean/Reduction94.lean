import Foundation94
import Arithmetic94
import Construction94
import Disjoint94
import Tau94
import Projection94

namespace P94
open Finset

def Intersecting (F : Family) : Prop := ∀ E ∈ F, ∀ D ∈ F, (E ∩ D).Nonempty
def NoCommon (F : Family) : Prop := ∀ x : ℕ, ∃ E ∈ F, x ∉ E
def Hits (F : Family) (P : Edge) : Prop := ∀ E ∈ F, (E ∩ P).Nonempty

def CommonStep : Prop :=
  ∀ m ≥ 2, Upper m → ∀ F, Allowed (m + 1) F → Intersecting F →
    ∀ a : ℕ, (∀ E ∈ F, a ∈ E) → N F + (m+1).choose 3 ≤ B (m+1)

def PairSaving : Prop :=
  ∀ m ≥ 2, ∀ F, Allowed (m + 1) F → Intersecting F → NoCommon F →
    (∃ x y : ℕ, Hits F {x,y}) →
    ∃ P : Edge, P.card = 2 ∧ Hits F P ∧
      N F + m.choose 2 ≤ (avoiding F P).card + m^3

theorem usingPair (hs : PairSaving) (m : ℕ) (hm : 2 ≤ m) (ih : Upper m)
    (F : Family) (hf : Allowed (m+1) F) (hi : Intersecting F) (hn : NoCommon F)
    (hp : ∃ x y : ℕ, Hits F {x,y}) : N F + (m+1).choose 3 ≤ B (m+1) := by
  obtain ⟨P,hc,ht,hb⟩ := hs m hm F hf hi hn hp
  have h := project_or_loss hf hc.le ht hi (fun x _ ↦ hn x)
  rw [stepB, Nat.choose_succ_succ m 2]
  change N F + (m.choose 2 + m.choose 3) ≤ B m + m^3
  rcases h with ha | hl
  · have h1 := ih _ ha
    have h2 := avoiding_card_le F P
    omega
  · have h1 := Nat.choose_succ_right_eq m 2
    change m.choose 3 * 3 = m.choose 2 * (m - 2) at h1
    have h2 := Nat.mul_le_mul_left (m.choose 2) (show m - 2 ≤ m - 1 by omega)
    rw [Nat.mul_comm (m.choose 2) (m - 1)] at h2
    omega

theorem upper_of_steps (hs : PairSaving) (hc : CommonStep) (k : ℕ) (hk : 2 ≤ k) :
    Upper k := by
  induction k, hk using Nat.le_induction with
  | base => exact base
  | succ m hm ih =>
    intro F hf
    by_cases hi : Intersecting F
    · by_cases hn : NoCommon F
      · by_cases hp : ∃ x y : ℕ, Hits F {x,y}
        · exact usingPair hs m hm ih F hf hi hn hp
        · apply tauThree _ _ (by omega)
          apply tauCount _ F hf
          intro x y
          by_contra! h
          apply hp
          refine ⟨x,y,fun E he ↦ ?_⟩
          by_cases hx : x ∈ E
          · exact ⟨x,mem_inter.mpr ⟨hx,by simp⟩⟩
          · exact ⟨y,mem_inter.mpr ⟨h E he hx,by simp⟩⟩
      · unfold NoCommon at hn
        push Not at hn
        obtain ⟨x,hx⟩ := hn
        exact hc m hm ih F hf hi x hx
    · unfold Intersecting at hi
      push Not at hi
      obtain ⟨A,ha,D,hd,h⟩ := hi
      apply disjoint_upper _ (by omega) F hf A D ha hd
      exact disjoint_iff_inter_eq_empty.mpr h

theorem target_of_steps (hs : PairSaving) (hc : CommonStep) (k : ℕ) (hk : 3 ≤ k) :
    Target k := by
  have hu := upper_of_steps hs hc k (by omega)
  obtain ⟨F,hf,hmax,hl⟩ := exists_max hu (attain k hk)
  have hh := hu F hf
  have hb := stepB (k-1)
  rw [Nat.sub_add_cancel (show 1 ≤ k by omega)] at hb
  have hq := cubic k hk
  have hp := Nat.pow_le_pow_left (Nat.sub_le k 1) 3
  exact ⟨F,hf,hmax,hh,by omega,by omega,by omega⟩
end P94

import Main94
import Mathlib.Data.Fintype.EquivFin

namespace P94.Labels
open Finset

variable {α : Type*} [DecidableEq α]

def admissible (k : ℕ) (F : Finset (Finset α)) : Prop :=
  F.Nonempty ∧ (∀ E ∈ F, E.card = k) ∧
    ¬ ∃ A B : Finset α, A ≠ B ∧ Disjoint A B ∧ F = {A,B}

def minimal (F : Finset (Finset α)) (C : Finset α) : Prop :=
  (∀ E ∈ F, 2 ≤ (C ∩ E).card) ∧
    ∀ D : Finset α, D ⊂ C → ∃ E ∈ F, (D ∩ E).card < 2

noncomputable def counted (F : Finset (Finset α)) : Finset (Finset α) := by
  classical
  exact ((F.biUnion id).powersetCard 4).filter (minimal F)

def relabel (e : α ↪ ℕ) (F : Finset (Finset α)) : Family :=
  F.map (mapEmbedding e).toEmbedding

omit [DecidableEq α] in
theorem mem_relabel {e : α ↪ ℕ} {F : Finset (Finset α)} {E : Edge} :
    E ∈ relabel e F ↔ ∃ A ∈ F, A.map e = E := mem_map

omit [DecidableEq α] in
theorem pullback {e : α ↪ ℕ} {A : Finset α} {D : Edge} (h : D ⊆ A.map e) :
    ∃ S : Finset α, S.map e = D := by
  have hd := mem_powersetCard.mpr (And.intro h rfl)
  rw [powersetCard_map] at hd
  obtain ⟨S,_,he⟩ := mem_map.mp hd
  exact ⟨S,he⟩

theorem allowed_relabel (e : α ↪ ℕ) {k : ℕ} {F : Finset (Finset α)}
    (h : admissible k F) : Allowed k (relabel e F) := by
  obtain ⟨⟨W,hw⟩,hu,hn⟩ := h
  refine ⟨⟨W.map e,mem_relabel.mpr ⟨W,hw,rfl⟩⟩,?_,?_⟩
  · intro E he
    obtain ⟨A,ha,rfl⟩ := mem_relabel.mp he
    rw [card_map,hu A ha]
  · rintro ⟨X,Y,hne,hd,he⟩
    obtain ⟨A,ha,rfl⟩ := mem_relabel.mp (show X ∈ relabel e F by rw [he]; simp)
    obtain ⟨B,hb,rfl⟩ := mem_relabel.mp (show Y ∈ relabel e F by rw [he]; simp)
    apply hn
    refine ⟨A,B,fun h ↦ hne (congrArg (map e) h),(disjoint_map e).mp hd,?_⟩
    apply map_injective (mapEmbedding e).toEmbedding
    rw [map_insert,map_singleton]
    exact he

theorem minimal_relabel (e : α ↪ ℕ) (F : Finset (Finset α)) (C : Finset α) :
    Minimal (relabel e F) (C.map e) ↔ minimal F C := by
  constructor
  · rintro ⟨h,hmin⟩
    constructor
    · intro E he
      simpa only [← map_inter,card_map] using h (E.map e) (mem_relabel.mpr ⟨E,he,rfl⟩)
    · intro D hd
      obtain ⟨E,he,hbad⟩ := hmin _ (map_ssubset_map.mpr hd)
      obtain ⟨X,hx,rfl⟩ := mem_relabel.mp he
      exact ⟨X,hx,by simpa only [← map_inter,card_map] using hbad⟩
  · rintro ⟨h,hmin⟩
    constructor
    · intro E he
      obtain ⟨X,hx,rfl⟩ := mem_relabel.mp he
      rw [← map_inter,card_map]
      exact h X hx
    · intro D hd
      obtain ⟨S,rfl⟩ := pullback hd.1
      obtain ⟨X,hx,hbad⟩ := hmin S (map_ssubset_map.mp hd)
      exact ⟨X.map e,mem_relabel.mpr ⟨X,hx,rfl⟩,by rw [← map_inter,card_map]; exact hbad⟩

theorem count_relabel (e : α ↪ ℕ) (F : Finset (Finset α)) :
    N (relabel e F) = (counted F).card := by
  classical
  have hg : ground (relabel e F) = (F.biUnion id).map e := by
    ext x
    simp only [ground,mem_biUnion,mem_relabel,id_eq,mem_map]
    constructor
    · rintro ⟨_,⟨E,he,rfl⟩,hx⟩
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      exact ⟨y,⟨E,he,hy⟩,rfl⟩
    · rintro ⟨y,⟨E,he,hy⟩,rfl⟩
      exact ⟨_,⟨E,he,rfl⟩,mem_map.mpr ⟨y,hy,rfl⟩⟩
  have eq : good (relabel e F) = relabel e (counted F) := by
    ext C
    rw [mem_good,hg,mem_relabel]
    constructor
    · rintro ⟨⟨hs,hc⟩,hm⟩
      obtain ⟨A,rfl⟩ := pullback hs
      rw [card_map] at hc
      exact ⟨A,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨map_subset_map.mp hs,hc⟩,
        (minimal_relabel e F A).mp hm⟩,rfl⟩
    · rintro ⟨A,ha,rfl⟩
      obtain ⟨hp,hm⟩ := mem_filter.mp ha
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hp
      exact ⟨⟨map_subset_map.mpr hs,by rw [card_map,hc]⟩,(minimal_relabel e F A).mpr hm⟩
  rw [N,eq,relabel,card_map]

theorem finite_max [Fintype α] {k : ℕ} {W : Family}
    (hw : ∀ G, Allowed k G → N G ≤ N W) {F : Finset (Finset α)}
    (h : admissible k F) : (counted F).card ≤ N W := by
  let e := (Fintype.equivFin α).toEmbedding.trans Fin.valEmbedding
  rw [← count_relabel e]
  exact hw _ (allowed_relabel e h)
end P94.Labels

namespace P94
theorem finiteGround (k : ℕ) (hk : 3 ≤ k) :
    ∃ W : Family, Allowed k W ∧
      (∀ (α : Type*) [Fintype α] [DecidableEq α] (F : Finset (Finset α)),
        Labels.admissible k F → (Labels.counted F).card ≤ N W) ∧
      N W + k.choose 3 ≤ B k ∧ B k ≤ N W + (k-1)^3 ∧
      k^3 ≤ 27 * (B k - N W) ∧ B k - N W ≤ k^3 := by
  obtain ⟨W,hw,hmax,hs⟩ := main k hk
  exact ⟨W,hw,fun _ _ _ _ h ↦ Labels.finite_max hmax h,hs⟩
end P94

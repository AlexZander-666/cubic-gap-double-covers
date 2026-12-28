import Common94
import Classes94
import Mixed94
import Buckets94

namespace P94

theorem pairSaving : PairSaving := by
  apply pairOfSaving
  intro m hm F hf hi hn hp
  obtain ⟨a,b,hab,ht,h⟩ := selectPair m hm F hf hi hn hp
  refine ⟨a,b,hab,ht,?_⟩
  rcases h with ⟨X,hx,Y,hy,hax,hay,hne⟩ | hs
  · exact mixed m hm F hf a b hab ht X Y hx hy hax hay hne
  · exact hs

theorem upper (k : ℕ) (hk : 2 ≤ k) : Upper k :=
  upper_of_steps pairSaving commonStep k hk

theorem main (k : ℕ) (hk : 3 ≤ k) : Target k :=
  target_of_steps pairSaving commonStep k hk
end P94

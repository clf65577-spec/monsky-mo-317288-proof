import Construct
import OddEven
import EvenOdd

namespace Monsky.Assembly
open Ternary

/-- Carry the exponent witnessing the power of three along both transitions.
The odd state's size then identifies the windows in the base-nine indexing. -/
theorem allStates {F : Arr}
    (tri : ∀ i j, j ≤ i → F i j = 0)
    (recu : ∀ k : ℕ, recurrenceAt F (3^k))
    (phase : ∀ k : ℕ, Phase F (3^k)) (hU : F 0 1 = 1) :
    ∀ l, ∃ (C : Common F (3*9^l)) (C' : Common F (3*(3*9^l))), Even C C' l := by
  have next {p k : ℕ} (hp : p = 3^k) : 3*p = 3^(k+1) := by
    rw [hp, pow_succ']
  have advance {p k : ℕ} (hp : p = 3^k) (C : Common F p) (h : ND C) :
      Nonempty (Common F (3*p)) := by
    apply nextCommon C h
    · rw [next hp]; exact recu _
    · rw [next hp]; exact phase _
  have odd : ∀ l, ∃ (p k : ℕ) (C : Common F p), p = 3^k ∧ Odd C l := by
    intro l
    induction l with
    | zero =>
      obtain ⟨C,h⟩ := baseOdd tri (recu 0) (phase 0) (recu 1) (phase 1) hU
      exact ⟨3,1,C,rfl,h⟩
    | succ l ih =>
      obtain ⟨p,k,C,hp,h⟩ := ih
      obtain ⟨C'⟩ := advance hp C h.nd
      have he := oddEven h C'
      obtain ⟨C''⟩ := advance (next hp) C' he.nd
      exact ⟨3*(3*p),k+1+1,C'',next (next hp),evenOdd he C''⟩
  intro l
  obtain ⟨p,k,C,hp,h⟩ := odd l
  obtain ⟨C'⟩ := advance hp C h.nd
  rw [← h.size]
  exact ⟨C,C',oddEven h C'⟩

#print axioms allStates
end Monsky.Assembly

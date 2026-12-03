import EvenState
import Cuts

namespace Monsky.Assembly
open Ternary
variable {F : Arr} {p l : ℕ} {C : Common F p} {C' : Common F (3*p)}

private theorem degreeNext (he : Even C C' l) (n : ℕ) :
    (∃ i, deg (l+1) i = n) ↔ ∃ i, n = deg l i ∨ n = p+deg l i ∨ n = 3*p+deg l i := by
  have h : 3*p = 9 * 9^l := by rw [he.prev.size]; omega
  rw [h, he.prev.size]
  exact DigitOrder.degree_succ_iff l n

private theorem bound (he : Even C C' l) (i : Idx l) : deg l i < p :=
  lt_of_lt_of_eq (DigitOrder.degree_bound l i) he.prev.size.symm

private theorem monic_old {x : V p} {i : ℕ} (hi : i < p) (hm : monic x i) :
    monic (old x) i := by
  rw [monic0 _ hi]
  simp [old, hm]

private theorem monic_lift (C : Common F p) {x : V p} {i : ℕ} (hi : i < p) (hm : monic x i) :
    monic (lift C x) (p+i) := by
  rw [monic1 _ hi]
  simp [lift, hm]

theorem hitNext (he : Even C C' l) (i : Idx (l+1)) :
    ∃ x ∈ N F (3*(3*p)), monic x (deg (l+1) i) := by
  obtain ⟨j,hj⟩ := (degreeNext he _).mp ⟨i,rfl⟩
  obtain ⟨x,hx,hm⟩ := he.prev.hit j
  have hi := bound he j
  have hj' : deg l j < 3*p := by omega
  have hk : p+deg l j < 3*p := by omega
  have ha := old_rad C he.prev.nd hx
  rcases hj with h | h | h <;> rw [h]
  · exact ⟨old (old x),old_mem C' he.nd ha.1,monic_old hj' (monic_old hi hm)⟩
  · exact ⟨old (lift C x),old_mem C' he.nd (lift_mem C he.prev.nd (he.prev.rad x hx)),
      monic_old hk (monic_lift C hi hm)⟩
  · exact ⟨lift C' (old x),lift_mem C' he.nd ha,monic_lift C' hj' (monic_old hi hm)⟩

theorem coverNext (he : Even C C' l) (x : V (3*(3*p))) (hx : x ∈ N F (3*(3*p))) (hn : x ≠ 0) :
    ∃ i : Idx (l+1), cut x (deg (l+1) i) ∧ atC x (deg (l+1) i) ≠ 0 := by
  obtain ⟨h2,h1,h0⟩ := (step C' he.nd x).mp hx
  by_cases hm : vectorBlock x 1 = 0
  · rw [hm,map_zero,add_zero] at h0
    let y := vectorBlock x 0
    have hy : y ≠ 0 := by
      intro h
      exact hn (blocks_ext h hm h2)
    obtain ⟨g2,g1,g0⟩ := (step C he.prev.nd y).mp h0
    by_cases gm : vectorBlock y 1 = 0
    · rw [gm,map_zero,add_zero] at g0
      have gn : vectorBlock y 0 ≠ 0 := fun h => hy (blocks_ext h gm g2)
      obtain ⟨j,hc,ha⟩ := he.prev.cover _ g0 gn
      obtain ⟨i,hi⟩ := (degreeNext he (deg l j)).mpr ⟨j, .inl rfl⟩
      have hj := bound he j
      have hk : deg l j < 3*p := by omega
      refine ⟨i,?_⟩
      rw [hi,cut0 x hk,atC0 x hk]
      change (cut y _ ∧ _ ∧ _) ∧ atC y _ ≠ 0
      rw [cut0 y hj,atC0 y hj]
      exact ⟨⟨⟨hc,gm,g2⟩,hm,h2⟩,ha⟩
    · obtain ⟨j,hc,ha⟩ := he.prev.cover _ g1.1 gm
      obtain ⟨i,hi⟩ := (degreeNext he (p + deg l j)).mpr ⟨j, .inr (.inl rfl)⟩
      have hj := bound he j
      have hk : p + deg l j < 3*p := by omega
      refine ⟨i,?_⟩
      rw [hi,cut0 x hk,atC0 x hk]
      change (cut y _ ∧ _ ∧ _) ∧ atC y _ ≠ 0
      rw [cut1 y hj,atC1 y hj]
      exact ⟨⟨⟨hc,g2⟩,hm,h2⟩,ha⟩
  · obtain ⟨y,hy,heq⟩ := he.rad _ h1
    have hny : y ≠ 0 := by
      intro h
      rw [h,old_zero] at heq
      exact hm heq
    obtain ⟨j,hc,ha⟩ := he.prev.cover y hy hny
    obtain ⟨i,hi⟩ := (degreeNext he (3*p + deg l j)).mpr ⟨j,.inr (.inr rfl)⟩
    have hj := bound he j
    have hk : deg l j < 3*p := by omega
    refine ⟨i,?_⟩
    rw [hi,cut1 x hk,atC1 x hk,heq,cut0 _ hj,atC0 _ hj]
    simp [old,hc,ha,h2]
end Monsky.Assembly

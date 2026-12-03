import EvenState
import Pivot
import Targets

namespace Monsky.Assembly
open Ternary
variable {F : Arr} {p l : ℕ} {C : Common F p} {C' : Common F (3*p)}

private theorem boundIndex (h : Odd C l) (t : Idx l) : deg l t < p :=
  lt_of_lt_of_eq (DigitOrder.degree_bound l t) h.size.symm

theorem Odd.goodRad (h : Odd C l) (t : Idx l) :
    Good (A F p) (beta C) (deg l t) (deg l t.rev) := by
  have hit (i : Idx l) : ∃ x ∈ A F p, monic x (deg l i) := by
    obtain ⟨x,hx,hm⟩ := h.hit i
    exact ⟨x,h.rad x hx,hm⟩
  exact ⟨hit t, hit t.rev, fun x hx y hy cx cy =>
    h.betaGood t x y ⟨hx.1,cx⟩ ⟨hy.1,cy⟩⟩

theorem Even.goodRad (h : Even C C' l) (t : Idx l) :
    Good (A F (3*p)) (beta C') (deg l t) (deg l t.rev) := by
  have hit (i : Idx l) : ∃ x ∈ A F (3*p), monic x (deg l i) := by
    obtain ⟨x,hx,hm⟩ := h.prev.hit i
    refine ⟨old x,old_rad C h.prev.nd hx,?_⟩
    rw [monic0 _ (boundIndex h.prev i)]
    simp [old,hm]
  refine ⟨hit t,hit t.rev,?_⟩
  intro x hx y hy cx cy
  obtain ⟨a,ha,rfl⟩ := h.rad x hx
  obtain ⟨c,hc,rfl⟩ := h.rad y hy
  have hi := boundIndex h.prev t
  have hj := boundIndex h.prev t.rev
  rw [cut0 _ hi] at cx
  rw [cut0 _ hj] at cy
  have ca : cut a (deg l t) := by simpa [old] using cx.1
  have cc : cut c (deg l t.rev) := by simpa [old] using cy.1
  rw [atC0 _ hi,atC0 _ hj]
  simpa only [old,pack0] using h.pair t a c ⟨ha,ca⟩ ⟨hc,cc⟩

/-- Old components pair to zero in either slot. At the middle-block
cutoff the lifted coordinates alone therefore determine the pairing. -/
theorem Odd.goodActive (h : Odd C l) (t : Idx l) :
    Good (↑(N F (3*p))) (Q F (3*p)) (p + deg l t) (p + deg l t.rev) := by
  have hit (i : Idx l) : ∃ x ∈ N F (3*p), monic x (p + deg l i) := by
    obtain ⟨x,hx,hm⟩ := h.hit i
    refine ⟨lift C x,lift_mem C h.nd (h.rad x hx),?_⟩
    rw [monic1 _ (boundIndex h i)]
    simp [lift,hm]
  refine ⟨hit t,hit t.rev,?_⟩
  intro x hx y hy cx cy
  obtain ⟨a,ha,z,hz,rfl⟩ := decomp C h.nd hx
  obtain ⟨c,hc,f,hf,rfl⟩ := decomp C h.nd hy
  have hi := boundIndex h t
  have hj := boundIndex h t.rev
  rw [cut1 _ hi] at cx
  rw [cut1 _ hj] at cy
  have cz : cut z (deg l t) := by simpa [old,lift] using cx.1
  have cf : cut f (deg l t.rev) := by simpa [old,lift] using cy.1
  have h1 := (old_rad C h.nd ha).2 _ hy
  have h2 := liftOldQ C hz hc
  have h3 := (Qlift C hz hf).trans (h.gammaGood t z f ⟨hz.1,cz⟩ ⟨hf.1,cf⟩)
  change Q _ _ _ _ = 0 at h1
  unfold Q at h1 h2 h3 ⊢
  rw [map_add (u _ _),map_add (P _),LinearMap.add_apply,h1,map_add,h2,h3,
    zero_add,zero_add,atC1 _ hi,atC1 _ hj]
  simp only [vb_add,old,lift,pack1,zero_add]

theorem allSharp {F : Arr}
    (states : ∀ l, ∃ (C : Common F (3*9^l)) (C' : Common F (3*(3*9^l))), Even C C' l) :
    AllSharp F := by
  intro l t
  obtain ⟨C,C',h⟩ := states l
  have hi := boundIndex h.prev t
  have hj := boundIndex h.prev t.rev
  have ai : 3*9^l + deg l t < 3*(3*9^l) := by omega
  have aj : 3*9^l + deg l t.rev < 3*(3*9^l) := by omega
  exact ⟨sharpBeta C hi hj (h.prev.goodRad t),
    sharpBeta C' (by omega) (by omega) (h.goodRad t),
    sharpMid C' ai aj (h.prev.goodActive t),
    sharpTop C' ai aj (h.prev.goodActive t)⟩

#print axioms allSharp
end Monsky.Assembly

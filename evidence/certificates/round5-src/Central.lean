import OldPairs
import EvenState

namespace Monsky.Assembly
open Ternary
variable {F : Arr} {p l : ℕ} {C : Common F p} {C' : Common F (3*p)}

private theorem odd_of_delta (nd : ND C) {x y : V p}
    (hx : x ∈ N F p) (hy : y ∈ N F p) {v : K}
    (hq : Q F p x y = v) (hd : delta C' (old x) (old y) = 0) :
    OddPair C' (old x) (old y) v := by
  refine ⟨?_, ?_, hd, old_supp C C' nd hx hy, .inl (old_ell C C' nd hx)⟩
  · rw [old_beta C C' nd hx hy, hd, hq, zero_add]
  · rw [old_alpha C C' nd hx hy, hd, hq, zero_sub]

theorem oldNull (he : Even C C' l) (C'' : Common F (3*(3*p)))
    {x y : V (3*p)} (hx : x ∈ A F (3*p)) (hy : y ∈ N F (3*p)) :
    OddPair C'' (old x) (old y) 0 ∧ OddPair C'' (old y) (old x) 0 := by
  obtain ⟨r,hr,hb,hd⟩ := old_r C' C'' he.nd hx.1
  have h0 := he.nd r hr (fun a ha => (hb a ha).trans (he.g0 x hx a ha))
  have hxy : delta C'' (old x) (old y) = 0 := by
    rw [hd y hy, he.h0 x hx y hy, h0,bigG,map_zero,map_zero,neg_zero,add_zero]
  have hyx : delta C'' (old y) (old x) = 0 := by
    unfold delta
    rw [← C''.ht _ (old_rad C' he.nd hx.1), ← adjD C'', C''.ht _ (old_rad C' he.nd hy), ps]
    exact hxy
  have hq : Q F (3*p) x y = 0 := hx.2 y hy
  exact ⟨odd_of_delta he.nd hx.1 hy hq hxy,
    odd_of_delta he.nd hy hx.1 ((C'.sym y hy x hx.1).trans hq) hyx⟩

theorem center (he : Even C C' l) (C'' : Common F (3*(3*p)))
    {i : Idx l} {x y : V p} (hx : Flag F p l i x) (hy : Flag F p l i.rev y) :
    OddPair C'' (old (lift C x)) (old (lift C y)) (atC x (deg l i)*atC y (deg l i.rev)) := by
  have ax := he.prev.rad x hx.1
  have ay := he.prev.rad y hy.1
  have kx := lift_mem C he.prev.nd ax
  have ky := lift_mem C he.prev.nd ay
  refine odd_of_delta he.nd kx ky ((Qlift C ax ay).trans (he.prev.gammaGood i x y hx hy)) ?_
  obtain ⟨r,hr,hb,hd⟩ := old_r C' C'' he.nd kx
  obtain ⟨z,hz,rfl⟩ := he.rad r hr
  have read : ∀ a, Flag F p l i.rev a →
      beta C' (old z) (old a) = -atC x (deg l i) * atC a (deg l i.rev) := by
    intro a ha
    rw [hb _ (old_rad C he.prev.nd ha.1), he.gg i x a hx ha, neg_mul]
  obtain ⟨fz,az⟩ := he.prev.detect _ he.pair hz _ read
  have hg := he.gg i.rev y z hy (by simpa only [Fin.rev_rev] using fz)
  rw [Fin.rev_rev, az] at hg
  have hh : bigH C' (lift C x) (lift C y) = atC x (deg l i)*atC y (deg l i.rev) :=
    he.hh i x y hx hy
  rw [hd _ ky, hh, hg, mul_neg, neg_neg, mul_comm (atC y _), neg_add_cancel]

end Monsky.Assembly

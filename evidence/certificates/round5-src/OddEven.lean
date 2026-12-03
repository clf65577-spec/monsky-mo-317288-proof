import EvenState
import Extra
import OldPairs

namespace Monsky.Assembly
open Ternary
variable {F : Arr} {p l : ℕ} {C : Common F p}

private theorem oddG (h : Odd C l) {i : Idx l} {x y : V p}
    (hx : Flag F p l i x) (hy : Flag F p l i.rev y) :
    bigG C x y = -(atC x (deg l i) * atC y (deg l i.rev)) := by
  have ax := h.rad _ hx.1
  have ay := h.rad _ hy.1
  have hg : bigG C x y = beta C x y - alpha C x y := by
    unfold bigG beta alpha
    rw [← C.hy _ ay, ← adjD C, ← adjD C, ← adjD C, C.hj _ hx.1, C.hy _ ax, C.ht _ ax,
      diff, LinearMap.sub_apply, map_sub, LinearMap.sub_apply]
  rw [hg, (h.pair _ _ _ hx hy).1, (h.pair _ _ _ hx hy).2.1]
  have h3 : (3 : K) = 0 := by decide
  linear_combination (atC x (deg l i) * atC y (deg l i.rev)) * h3

private theorem oddH (h : Odd C l) {i : Idx l} {x y : V p}
    (hx : Flag F p l i x) (hy : Flag F p l i.rev y) : bigH C x y = 0 := by
  have hu : P p (C.J x) (u F p y) = alpha C y x - delta C y x := by
    rw [← C.ht _ (h.rad _ hy.1), ← adjD C, C.hj _ hx.1, ps, diff,
      LinearMap.sub_apply, map_sub]
    rfl
  unfold bigH diff
  rw [LinearMap.sub_apply, map_sub, hu]
  change bigG C x y - _ = 0
  rw [oddG h hx hy, (h.flipped hx hy).2.1, (h.flipped hx hy).2.2.1, sub_zero, sub_self]

/-- The active summand detects its own coefficients through the old gamma pairing. -/
private theorem radEven (h : Odd C l) (z : V (3*p)) (hz : z ∈ A F (3*p)) :
    ∃ x ∈ N F p, z = old x := by
  obtain ⟨x,hx,y,hy,rfl⟩ := decomp C h.nd hz.1
  have h0 : y = 0 := by
    apply h.nonzero h.gammaGood hy.1
    intro t ht
    have at' := h.rad _ ht
    have hk := lift_mem C h.nd at'
    have qa := hz.2 _ hk
    have qb := (old_rad C h.nd hx).2 _ hk
    change P (3*p) (u F (3*p) (old x + lift C y)) (lift C t) = 0 at qa
    change P (3*p) (u F (3*p) (old x)) (lift C t) = 0 at qb
    rw [map_add, map_add, LinearMap.add_apply, qb, zero_add] at qa
    rw [← Qlift C hy at']
    exact qa
  exact ⟨x, hx, by rw [h0, lift_zero, add_zero]⟩

private theorem evenBeta (h : Odd C l) (C' : Common F (3*p)) :
    Reads F p l (fun x y => beta C' (old x) (old y)) := by
  intro i x y hx hy
  have q0 : Q F p x y = 0 := (h.rad _ hx.1).2 _ hy.1
  obtain ⟨r,hr,hrb,hrd⟩ := old_r C C' h.nd hx.1
  have hc := h.detect (beta C) h.betaGood (i := i) hr.1 (-atC x (deg l i)) (by
    intro z hz
    rw [hrb z (h.rad _ hz.1), oddG h hx hz, neg_mul])
  have hg := oddG h hy (show Flag F p l i.rev.rev r by simpa only [Fin.rev_rev] using hc.1)
  rw [Fin.rev_rev, hc.2, mul_neg, neg_neg, mul_comm] at hg
  change beta C' (old x) (old y) = _
  rw [old_beta C C' h.nd hx.1 hy.1, q0, add_zero, hrd y hy.1, oddH h hx hy,
    neg_zero, zero_add, hg]

/-- Transfer the odd-scale induction hypotheses to the next even scale. -/
theorem oddEven (h : Odd C l) (C' : Common F (3*p)) : Even C C' l := by
  refine ⟨h, radEven h, ?_, evenBeta h C', ?_, ?_, fun _ _ _ => extraG h C',
    fun _ _ _ => extraH h C'⟩
  · intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := radEven h x hx
    obtain ⟨b₁,hb,rfl⟩ := radEven h y hy
    have q0 : Q F p a b₁ = 0 := (h.rad _ ha).2 _ hb
    rw [old_alpha C C' h.nd ha hb, old_beta C C' h.nd ha hb, q0, sub_zero, add_zero]
    exact ⟨rfl, rfl, old_supp C C' h.nd ha hb⟩
  · intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := radEven h x hx
    obtain ⟨b₁,hb,rfl⟩ := radEven h y hy
    have q0 : Q F p a b₁ = 0 := (h.rad _ ha).2 _ hb
    rw [old_bigG C C' h.nd ha hb, q0, neg_zero]
  · intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := radEven h x hx
    obtain ⟨b₁,hb,c,hc,rfl⟩ := decomp C h.nd hy
    unfold bigH
    rw [map_add, map_add]
    change bigH C' (old a) (old b₁) + bigH C' (old a) (lift C c) = 0
    rw [old_bigH C C' h.nd ha hb, old_bigH_lift C C' h.nd ha hc, add_zero]
end Monsky.Assembly

#print axioms Monsky.Assembly.oddEven

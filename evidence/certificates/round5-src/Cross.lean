import OldPairs
import EvenState
import Correction

namespace Monsky.Assembly
open Ternary
variable {F : Arr} {p l : ℕ} (C : Common F p) (C' : Common F (3*p))

private theorem cross_forms {x y a : V p} {v : K}
    (hx : x ∈ A F p) (hy : y ∈ A F p)
    (ha : d F p a = diff F p x)
    (hd : delta C x y = 0)
    (ht : P p (C.T x) (diff F p y) = -v)
    (hu : P p a (u F p y) = -v)
    (hw : P p a (w F p y) = -v)
    (hs : Supp F p x y) (hs' : Supp F p y x)
    (he : ell F p (C.X x) = 0) :
    OddPair C x y v ∧ OddPair C y x v := by
  have flip (r s : V p) : P p r (d F p s) = P p s (d F p r) := by
    rw [← adjD C, ps]
  have hyx : d F p (C.Y x) = d F p (C.T x + a) := by
    rw [C.hy x hx, map_add, C.ht x hx, ha, diff, LinearMap.sub_apply]
    abel
  have haux (r : V p) : P p (C.Y x) (d F p r) =
      P p (C.T x) (d F p r) + P p a (d F p r) := by
    rw [← adjD C, hyx, adjD C, map_add, LinearMap.add_apply]
  have ha₁ : alpha C x y = -v := by
    unfold delta at hd
    rw [diff, LinearMap.sub_apply, map_sub, hd, sub_zero] at ht
    exact ht
  have hb₁ : beta C x y = v := by
    unfold beta
    rw [← C.hy y hy, haux, C.hy y hy, hw]
    change alpha C x y + -v = v
    rw [ha₁]
    have hh : (3 : K) = 0 := by decide
    linear_combination -v * hh
  have ha₂ : alpha C y x = -v := by
    unfold alpha
    rw [← C.hy x hx, flip, haux, C.ht y hy, hu]
    change delta C x y + -v = -v
    rw [hd, zero_add]
  have hb₂ : beta C y x = v := by
    unfold beta
    rw [← C.hy x hx, flip, C.hy y hy]
    exact hb₁
  have hd₂ : delta C y x = 0 := by
    unfold delta
    rw [← C.ht x hx, flip, C.ht y hy]
    exact hd
  exact ⟨⟨hb₁, ha₁, hd, hs, Or.inl he⟩, ⟨hb₂, ha₂, hd₂, hs', Or.inr he⟩⟩

include C in
private theorem cross_test (a c : V (3*p)) (hn : vectorBlock a 2 ∈ N F p)
    (hm : P p (e F p (vectorBlock a 1)) (vectorBlock c 2) = 0) :
    P (3*p) a (b F (3*p) c + d F (3*p) c) = 0 ∧
    P (3*p) a (e F (3*p) c + d F (3*p) c) = 0 := by
  have h₁ : P p (vectorBlock a 2) (e F p (vectorBlock c 1)) = 0 := by
    rw [← adjB, kb hn, map_zero, LinearMap.zero_apply]
  have h₂ : P p (vectorBlock a 2) (d F p (vectorBlock c 2)) = 0 := by
    rw [← adjD C, kd C hn, map_zero, LinearMap.zero_apply]
  rw [adjE] at hm
  constructor <;>
    simp only [pb, b0 C, b1 C, b2 C, e0 C, e1 C, e2 C, d0 C, d1 C, d2 C,
      map_add, map_sub, map_neg, h₁, h₂, hm] <;> abel

include C in
private theorem cross_flip {x y : V p} (h : Supp F p x y) : Supp F p y x := by
  intro a c ha hc
  obtain ⟨hb, he⟩ := h c a hc ha
  rw [map_add] at hb he
  constructor
  · rw [map_add, ← adjE, ← adjD C, ps (e F p a), ps (d F p a)]
    exact he
  · rw [map_add, ← adjB, ← adjD C, ps (b F p a), ps (d F p a)]
    exact hb

include C' in
/-- Four explicit preimages suffice, since the common kernel fixes the last block
and the E-image of the middle block. -/
private theorem cross_pre (nd : ND C) {k t n : V p} (hk : k ∈ N F p)
    (hd : d F p n = diff F p k) (hb : b F p n = -diff F p k)
    (he : e F p n = -diff F p k) (ht : b F p t = e F p n - u F p n)
    (a : V (3*p)) (ha : Pre F (3*p) (old k) a) :
    vectorBlock a 2 ∈ N F p ∧
    (e F p (vectorBlock a 1) = diff F p k ∨ e F p (vectorBlock a 1) = -diff F p k) := by
  have eqs : b F (3*p) (pack (n-t) (-n) k) = u F (3*p) (old k) ∧
      b F (3*p) (pack (-t) (k-n) k) = w F (3*p) (old k) ∧
      d F (3*p) (pack t n (-k)) = u F (3*p) (old k) ∧
      d F (3*p) (pack (t+n) (n-k) (-k)) = w F (3*p) (old k) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply blocks_ext <;>
      simp only [b0 C,b1 C,b2 C,d0 C,d1 C,d2 C,u0 C,u1 C,u2 C,w0 C,w1 C,w2 C,
        old,pack0,pack1,pack2,map_sub,map_add,map_zero,map_neg,
        kb hk,kd C hk,ke C hk,ht,hd,hb,he,diff,LinearMap.sub_apply] <;> abel
  have comp (f : Endo (3*p)) (hf : f.ker = N F (3*p)) {r s v : V p}
      (hv : v ∈ N F p) (hcomp : f a = f (pack r s v)) :
      vectorBlock a 2 ∈ N F p ∧ e F p (vectorBlock a 1) = e F p s := by
    have hn : a - pack r s v ∈ N F (3*p) := by
      rw [← hf, LinearMap.mem_ker, map_sub, hcomp, sub_self]
    obtain ⟨h2,h1,_⟩ := (step C nd _).mp hn
    rw [vb_sub, pack2, sub_eq_zero] at h2
    have h1' := ke C h1.1
    rw [vb_sub,pack1,map_sub,sub_eq_zero] at h1'
    exact ⟨h2.symm ▸ hv, h1'⟩
  rcases ha with ha | ha | ha | ha
  · obtain ⟨hz,hm⟩ := comp _ rfl hk (ha.trans eqs.1.symm)
    exact ⟨hz, Or.inl (by rw [hm,map_neg,he,neg_neg])⟩
  · obtain ⟨hz,hm⟩ := comp _ rfl hk (ha.trans eqs.2.1.symm)
    exact ⟨hz, Or.inl (by rw [hm,map_sub,ke C hk,he,zero_sub,neg_neg])⟩
  · obtain ⟨hz,hm⟩ := comp _ C'.kd ((N F p).neg_mem hk) (ha.trans eqs.2.2.1.symm)
    exact ⟨hz, Or.inr (hm.trans he)⟩
  · obtain ⟨hz,hm⟩ := comp _ C'.kd ((N F p).neg_mem hk) (ha.trans eqs.2.2.2.symm)
    exact ⟨hz, Or.inr (by rw [hm,map_sub,ke C hk,sub_zero,he])⟩

include C' in
private theorem cross_middle {x : V p} (hx : x ∈ A F p) {n : V (3*p)}
    (hd : d F (3*p) n = diff F (3*p) (old x)) :
    b F (3*p) n = -diff F (3*p) (old x) ∧
    e F (3*p) n = -diff F (3*p) (old x) ∧
    b F (3*p) (old (-C.Z x)) = -diff F (3*p) (old x) := by
  let s := old (-C.Z x)
  have hs : d F (3*p) s = diff F (3*p) (old x) ∧
      b F (3*p) s = -diff F (3*p) (old x) ∧
      e F (3*p) s = -diff F (3*p) (old x) := by
    rw [old_Diff C hx.1]
    refine ⟨?_,?_,?_⟩ <;> apply blocks_ext <;>
      simp only [s,old,vb_neg,pack0,pack1,pack2,map_neg,map_zero,C.hz x hx,
        b0 C,b1 C,b2 C,d0 C,d1 C,d2 C,e0 C,e1 C,e2 C] <;> abel
  have hn : n - s ∈ N F (3*p) := by
    rw [← C'.kd,LinearMap.mem_ker,map_sub,hd,hs.1,sub_self]
  have hb := kb hn
  have he := ke C' hn
  rw [map_sub, sub_eq_zero] at hb he
  exact ⟨hb.trans hs.2.1, he.trans hs.2.2,hs.2.1⟩

private def liftSourceTop (k : V p) := -d F p (C.X k) + w F p k

private theorem cross_lift {k : V p} (hk : k ∈ A F p) :
    u F (3*p) (lift C k) = pack 0 (-u F p (C.X k)) (liftSourceTop C k) ∧
    w F (3*p) (lift C k) =
      pack (-w F p (C.X k)) (-e F p (C.X k) - u F p (C.X k)) (liftSourceTop C k) := by
  constructor <;> apply blocks_ext <;>
    simp only [liftSourceTop,lift,pack0,pack1,pack2,kb hk.1,map_zero,map_neg,
      u0 C,u1 C,u2 C,w0 C,w1 C,w2 C] <;> abel

include C in
private theorem cross_top {y : V p} (hy : y ∈ N F p)
    (hX : vectorBlock (C'.X (old y)) 2 ∈ N F p) :
    vectorBlock (liftSourceTop C' (old y)) 2 = 0 := by
  rw [liftSourceTop,vb_add,vb_neg,d2 C,w2 C,ke C hX]
  simp only [old,pack0,pack1,kd C hy,map_zero,add_zero,neg_zero]

include C in
private theorem cross_top_pre {y : V (3*p)} (hy : y ∈ A F (3*p))
    (h2 : vectorBlock (liftSourceTop C' y) 2 = 0)
    {c : V (3*(3*p))} (hc : Pre F (3*(3*p)) (lift C' y) c) :
    vectorBlock (vectorBlock c 2) 2 ∈ N F p := by
  obtain ⟨hu,hw⟩ := cross_lift C' hy
  rw [← C.ke, LinearMap.mem_ker]
  rcases hc with hc | hc | hc | hc <;>
    have hm := congrArg (fun z => vectorBlock (vectorBlock z 2) 2) hc <;>
    simpa only [b2 C',d2 C',vb_neg,e2 C,hu,hw,pack2,h2,neg_eq_zero] using hm

private theorem cross_values {k y t n s : V p} (hk : k ∈ N F p) (hy : y ∈ A F p)
    (hb : b F p n = -diff F p k) (hs : P p s (liftSourceTop C y) = 0) :
    P (3*p) (pack t n (-k)) (diff F (3*p) (lift C y)) = P p (C.X y) (w F p k) ∧
    P (3*p) (pack s (-k) 0) (u F (3*p) (lift C y)) = P p (C.X y) (w F p k) ∧
    P (3*p) (pack s (-k) 0) (w F (3*p) (lift C y)) = P p (C.X y) (w F p k) := by
  obtain ⟨hu,hw⟩ := cross_lift C hy
  have hn : P p n (e F p (C.X y)) = -(P p (C.X y) (w F p k) - P p (C.X y) (u F p k)) := by
    rw [← adjB,hb,ps,diff,LinearMap.sub_apply,map_neg,map_sub]
  have hk₁ : P p k (e F p (C.X y)) = 0 := by rw [← adjB,kb hk,map_zero,LinearMap.zero_apply]
  have hk₂ : P p k (u F p (C.X y)) = P p (C.X y) (w F p k) := by rw [ps,adjU]
  have hk₃ : P p k (w F p (C.X y)) = P p (C.X y) (u F p k) := by rw [ps,adjW]
  refine ⟨?_,?_,?_⟩ <;>
    simp only [diff,LinearMap.sub_apply,map_sub,hu,hw,pb,pack0,pack1,pack2,map_neg,
      map_zero,LinearMap.zero_apply,LinearMap.neg_apply,hs,hn,hk₁,hk₂,hk₃] <;> abel

private theorem cross_orth {k n z : V p} (hk : k ∈ N F p) (hz : z ∈ N F p)
    (hd : d F p n = diff F p k) (hh : bigH C k z = 0) :
    P p n (diff F p z) = 0 := by
  rw [← C.hj z hz, ← adjD C, hd, ← C.hj k hk, adjD C, C.hj z hz]
  exact hh

private theorem cross_delta {k y t n m : V p} (hy : y ∈ A F p)
    (hT : C'.T (old k) = pack t n (-k)) (ht : b F p t = e F p n - u F p n)
    (he : e F p m = -diff F p y) (hle : ell F p (C.X y) = 0)
    (hu : P p n (u F p y) = 0) (hm : P p (e F p n) m = 0)
    (hcor : P p (diff F p n) (C.X y) = P p (u F p n) m) :
    delta C' (old k) (lift C y) = 0 := by
  have hc : liftSourceTop C y = -e F p (C.X y) - e F p m := by
    rw [ell,LinearMap.sub_apply,LinearMap.sub_apply,sub_eq_zero,C.hx y hy] at hle
    rw [liftSourceTop,he,diff,LinearMap.sub_apply,← hle]
    abel
  have hx : P p n (b F p (C.X y)) = 0 := by rw [C.hx y hy,hu]
  have hr := MonskySchur.outer_rectangle (P p) (b F p) (e F p) (u F p) (w F p)
    ps (adjB F) (adjU F) t n m (C.X y) (liftSourceTop C y) ht hc hx hm
  unfold delta
  rw [hT,(cross_lift C hy).1,pb]
  simp only [pack0,pack1,pack2,map_zero,map_neg,add_zero,← sub_eq_add_neg]
  rw [hr]
  change -P p (diff F p n) (C.X y) + P p (u F p n) m = 0
  rw [hcor,neg_add_cancel]

include C in
private theorem cross_supp (C'' : Common F (3*(3*p))) (nd : ND C')
    {x y : V p} {t n : V (3*p)} (hx : x ∈ A F p) (hk : old x ∈ N F (3*p))
    (hy : old y ∈ A F (3*p)) (h2 : vectorBlock (liftSourceTop C' (old y)) 2 = 0)
    (hd : d F (3*p) n = diff F (3*p) (old x))
    (ht : b F (3*p) t = e F (3*p) n - u F (3*p) n) :
    Supp F (3*(3*p)) (old (old x)) (lift C' (old y)) := by
  intro a c ha hc
  obtain ⟨hb,he,_⟩ := cross_middle C C' hx hd
  obtain ⟨hn,hm⟩ := cross_pre C' C'' nd hk hd hb he ht a ha
  have hz := cross_top_pre C C' hy h2 hc
  have hq : P p (w F p x) (vectorBlock (vectorBlock c 2) 2) = 0 := by
    rw [adjW,ps]
    exact (C.sym _ hz _ hx.1).trans (hx.2 _ hz)
  have hv : P (3*p) (diff F (3*p) (old x)) (vectorBlock c 2) = 0 := by
    rw [old_Diff C hx.1,pb]
    simp only [old,pack0,pack1,pack2,map_zero,LinearMap.zero_apply,add_zero,hq]
  apply cross_test C' a c hn
  rcases hm with hm|hm
  · rw [hm,hv]
  · rw [hm,map_neg,LinearMap.neg_apply,hv,neg_zero]

variable {C C'}

/-- The outer two rectangles in the even-to-odd induction step. -/
theorem cross_pair (h : Odd C l) (he : Even C C' l) (C'' : Common F (3*(3*p)))
    {i : Idx l} {x y : V p} (hx : Flag F p l i x) (hy : Flag F p l i.rev y) :
    OddPair C'' (old (old x)) (lift C' (old y)) (atC x (deg l i) * atC y (deg l i.rev)) ∧
    OddPair C'' (lift C' (old y)) (old (old x)) (atC x (deg l i) * atC y (deg l i.rev)) := by
  have ax := old_rad C h.nd hx.1
  have ay := old_rad C h.nd hy.1
  obtain ⟨t,n,hT,hn,hw,ht⟩ := old_T_zero C' C'' he.nd ax.1 (he.g0 _ ax)
  obtain ⟨_,m,_,hm,hw',_⟩ := old_T_zero C' C'' he.nd ay.1 (he.g0 _ ay)
  obtain ⟨hb,hen,hbs⟩ := cross_middle C C' (h.rad _ hx.1) hn
  have hem := (cross_middle C C' (h.rad _ hy.1) hm).2.1
  have hcor := correction_equal h C' hx hy hn
    (fun z hz => (adjU F n z).trans (hw z hz)) hm
    (fun z hz => (adjU F m z).trans (hw' z hz))
  have hu : P (3*p) n (u F (3*p) (old y)) = 0 := by
    have hv := cross_orth C' ax.1 ay.1 hn (he.h0 _ ax _ ay.1)
    rwa [diff,LinearMap.sub_apply,map_sub,hw _ ay.1,zero_sub,neg_eq_zero] at hv
  have hn' : P (3*p) (e F (3*p) n) m = 0 := by
    rw [hen,ps,map_neg,cross_orth C' ay.1 ax.1 hm (he.h0 _ ay _ ax.1),neg_zero]
  have hd := cross_delta C' C'' ay hT ht hem (old_ell C C' h.nd hy.1) hu hn' hcor
  have h2 := cross_top C C' hy.1 (old_top C hy.1 (.inl (C'.hx _ ay)))
  have hs : P (3*p) (old (-C.Z x)) (liftSourceTop C' (old y)) = 0 := by
    rw [pb,h2]
    simp only [old,pack1,pack2,map_zero,LinearMap.zero_apply,add_zero]
  obtain ⟨ha,hv,hwv⟩ := cross_values C' (t := t) ax.1 ay hb hs
  have hp := (he.same _ ay _ ax)
  have hsign := (signRules C' ay ax hp.2.2).2.1
  have boundary : beta C' (old x) (old y) = atC x (deg l i) * atC y (deg l i.rev) :=
    he.pair _ _ _ hx hy
  rw [hp.1,betaSym C' ay ax,boundary] at hsign
  rw [← hT] at ha
  have sup := cross_supp C C' C'' he.nd (h.rad _ hx.1) ax.1 ay h2 hn ht
  exact cross_forms C'' (old_rad C' he.nd ax.1) (he.radNext _ (lift_mem C' he.nd ay))
    (old_J_aux C' ax.1 hbs) hd (ha.trans hsign) (hv.trans hsign) (hwv.trans hsign)
    sup (cross_flip C'' sup) (old_ell C' C'' he.nd ax.1)

#print axioms cross_pair
end Monsky.Assembly

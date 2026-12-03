import Flags
import Outer

namespace Monsky.Assembly
open Ternary
variable {F : Arr} {p l : ℕ} {C : Common F p} (h : Odd C l)
  {i : Idx l} {x y t a : V p}


include h in
private theorem paired_back (hx : Flag F p l i x) (hy : Flag F p l i.rev y) :
    OddPair C y x (atC x (deg l i) * atC y (deg l i.rev)) := by
  simpa only [Fin.rev_rev, mul_comm] using
    h.pair i.rev y x hy (by rwa [Fin.rev_rev])

include h in
private theorem preZ_tests (hx : Flag F p l i x) (hy : Flag F p l i.rev y)
    (ha : b F p a = w F p x) :
    P p a (u F p y) = (atC x (deg l i) * atC y (deg l i.rev)) ∧
    P p a (w F p y) = -(atC x (deg l i) * atC y (deg l i.rev)) ∧
    P p a (d F p (C.X y)) = P p a (w F p y) := by
  have hr := h.rad y hy.1
  have hp := paired_back h hx hy
  have hpa : Pre F p x a := .inr (.inl ha)
  have ht := (hp.2.2.2.1 (C.T y) a (.inr (.inr (.inl (C.ht y hr)))) hpa).1
  have hw := (hp.2.2.2.1 (C.Y y) a (.inr (.inr (.inr (C.hy y hr)))) hpa).1
  have hd := ((h.pair i x y hx hy).2.2.2.1 a (C.X y) hpa (.inl (C.hx y hr))).1
  rw [map_add, ha, ← adjD C, C.ht y hr, ps (u F p y)] at ht
  rw [map_add, ha, ← adjD C, C.hy y hr, ps (w F p y)] at hw
  rw [map_add, C.hx y hr] at hd
  have ha' := hp.2.1
  have hb' := hp.1
  unfold alpha at ha'
  unfold beta at hb'
  rw [ha'] at ht
  rw [hb'] at hw
  exact ⟨by linear_combination ht, by linear_combination hw,
    by linear_combination hd - ht - hw⟩

private def CRep (F : Arr) (p l : ℕ) (i : Idx l) (a x t : V p) :=
  Flag F p l i x ∧ Flag F p l i t ∧ atC t (deg l i) = 0 ∧
  b F p a = -w F p x - u F p t

include h in
private theorem crep_pre (hr : CRep F p l i a x t) :
    b F p (-a - C.X t) = w F p x := by
  rw [map_sub, map_neg, C.hx _ (h.rad _ hr.2.1.1), hr.2.2.2]
  abel

include h in
private theorem crep_supp (hr : CRep F p l i a x t) (hy : Flag F p l i.rev y)
    {z : V p} (hz : Pre F p y z) :
    P p a (b F p z + d F p z) = 0 ∧ P p z (b F p a + d F p a) = 0 := by
  have hZ : Pre F p x (-a - C.X t) := .inr (.inl (crep_pre h hr))
  have hX : Pre F p t (C.X t) := .inl (C.hx _ (h.rad _ hr.2.1.1))
  have h₁ := ((h.pair i _ _ hr.1 hy).2.2.2.1 _ _ hZ hz).1
  have h₂ := ((h.pair i _ _ hr.2.1 hy).2.2.2.1 _ _ hX hz).1
  have h₃ := ((paired_back h hr.1 hy).2.2.2.1 _ _ hz hZ).1
  have h₄ := ((paired_back h hr.2.1 hy).2.2.2.1 _ _ hz hX).1
  simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, h₂, sub_zero] at h₁
  simp only [map_add, map_sub, map_neg] at h₃ h₄
  exact ⟨neg_eq_zero.mp h₁, by rw [map_add]; linear_combination -h₃ - h₄⟩

include h in
private theorem crep_tests (hr : CRep F p l i a x t) (hy : Flag F p l i.rev y) :
    P p a (u F p y) = -(atC x (deg l i) * atC y (deg l i.rev)) ∧
    P p a (w F p y) = atC x (deg l i) * atC y (deg l i.rev) := by
  have hr' := h.rad y hy.1
  have ht := (crep_supp h hr hy (.inr (.inr (.inl (C.ht y hr'))))).2
  have hw := (crep_supp h hr hy (.inr (.inr (.inr (C.hy y hr'))))).2
  have hp := paired_back h hr.1 hy
  have h₁ := hp.2.1
  have h₂ := hp.1
  have h₃ := (paired_back h hr.2.1 hy).2.2.1
  have h₄ := (h.pair i _ _ hr.2.1 hy).2.1
  unfold alpha at h₁ h₄
  unfold beta at h₂
  unfold delta at h₃
  rw [hr.2.2.1, zero_mul, neg_zero, ← C.hy y hr', ← adjD C, C.ht _ (h.rad _ hr.2.1.1), ps] at h₄
  rw [map_add, hr.2.2.2, map_sub, map_neg, ← adjD C, C.ht y hr', ps (u F p y), h₁, h₃] at ht
  rw [map_add, hr.2.2.2, map_sub, map_neg, ← adjD C, C.hy y hr', ps (w F p y), h₂, h₄] at hw
  exact ⟨by linear_combination ht, by linear_combination hw⟩

include h in
private theorem correction_scalar {v s c n : V p}
    (hr : CRep F p l i a x t) (hl : CRep F p l i.rev v y s)
    (hc : Flag F p l i.rev c) (hc' : atC c (deg l i.rev) = -atC y (deg l i.rev))
    (hn : d F p n = u F p y - w F p c) :
    let μ := atC x (deg l i) * atC y (deg l i.rev)
    P p a (u F p c + b F p n) = μ ∧
    P p (d F p a + w F p t) v + P p a (w F p s) = μ := by
  have hcY := C.hy c (h.rad c hc.1)
  have hyT : d F p (n + C.Y c) = u F p y := by rw [map_add, hn, hcY, sub_add_cancel]
  have h₁ := (crep_supp h hr hl.1 (.inr (.inr (.inl hyT)))).1
  have h₂ := (crep_supp h hr hc (.inr (.inr (.inr hcY)))).1
  have hsn : P p a (b F p n + d F p n) = 0 := by
    simp only [map_add] at h₁ h₂ ⊢
    linear_combination h₁ - h₂
  have h₃ := (crep_supp h hr hl.1 (.inr (.inl (crep_pre h hl)))).2
  have h₄ := (crep_supp h hr hl.2.1 (.inl (C.hx s (h.rad s hl.2.1.1)))).2
  have hsa : P p (b F p a + d F p a) v = 0 := by
    rw [ps]
    simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, h₄, sub_zero] at h₃
    exact neg_eq_zero.mp h₃
  have huc := crep_tests h hr hc
  rw [hc', mul_neg, neg_neg] at huc
  have hwk := (crep_tests h hl (y := x) (by rw [Fin.rev_rev]; exact hr.1)).2
  rw [Fin.rev_rev, ps, mul_comm] at hwk
  have hwd := crep_tests h hl (y := t) (by rw [Fin.rev_rev]; exact hr.2.1)
  rw [Fin.rev_rev, hr.2.2.1, mul_zero, neg_zero] at hwd
  have hww := (crep_tests h hr hl.2.1).2
  rw [hl.2.2.1, mul_zero] at hww
  have eqs := MonskySchur.outer_entry (P p) (b F p) (d F p) (u F p) (w F p)
    a v t s c n x y _ hn hr.2.2.2 hsn hsa huc.1 (crep_tests h hr hl.1).1 huc.2 hwk
    ((ps _ _).trans hwd.1) ((ps _ _).trans hwd.2) hww
  exact ⟨eqs.1,eqs.2.1⟩


include h in
private theorem correction_base (C' : Common F (3*p)) (nd : ND C)
    (hx : Flag F p l i x) {bk : V (3*p)}
    (dk : d F (3*p) bk = diff F (3*p) (old x))
    (qk : ∀ z ∈ N F (3*p), Q F (3*p) bk z = 0) :
    let a := vectorBlock bk 0
    let t := vectorBlock bk 1
    vectorBlock bk 2 = 0 ∧ t ∈ N F p ∧ b F p a = -w F p x - u F p t ∧
    ∀ y, Flag F p l i.rev y → gamma C t y = 0 := by
  have hz := C.hz x (h.rad x hx.1)
  have hk : bk + old (C.Z x) ∈ N F (3*p) := by
    rw [← C'.kd, LinearMap.mem_ker, map_add, dk]
    apply blocks_ext <;>
      simp only [diff,LinearMap.sub_apply,vb_sub,vb_add,vb_zero,d0 C,d1 C,d2 C,u0 C,u1 C,u2 C,
        w0 C,w1 C,w2 C,old,pack0,pack1,pack2,map_zero,ke C hx.1,hz] <;> abel
  obtain ⟨h2,ht,ha⟩ := (step C nd _).mp hk
  simp only [old, vb_add, pack0,pack1,pack2,add_zero] at h2 ht ha
  have ha' := kb ha
  rw [map_add, map_add, hz, C.hx _ ht] at ha'
  have he : b F p (vectorBlock bk 0) = -w F p x - u F p (vectorBlock bk 1) := by
    rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero]
    rw [add_right_comm]
    exact ha'
  refine ⟨h2,ht.1,he,?_⟩
  intro y hy
  have hpre : b F p (-vectorBlock bk 0 - C.X (vectorBlock bk 1)) = w F p x := by
    rw [map_sub, map_neg, he, C.hx _ ht]
    abel
  have hval := (preZ_tests h hx hy hpre).2.2
  have hq := qk _ (lift_mem C nd (h.rad _ hy.1))
  unfold Q at hq
  rw [pb,u0 C,u1 C,u2 C] at hq
  simp only [lift,pack0,pack1,pack2,kb ht.1,h2,map_zero,add_zero,zero_add,
    map_neg,map_add,LinearMap.add_apply,adjU,adjD C] at hq
  simp only [map_neg, map_sub, LinearMap.neg_apply, LinearMap.sub_apply] at hval
  unfold gamma
  linear_combination hq - hval

include h in
private theorem correction_X (C' : Common F (3*p)) (nd : ND C)
    (hx : Flag F p l i x) :
    let X := C'.X (old x)
    let c := vectorBlock X 2
    c ∈ N F p ∧ d F p (vectorBlock X 1) = u F p x - w F p c ∧
    ∀ y, Flag F p l i.rev y → beta C c y = -atC x (deg l i) * atC y (deg l i.rev) := by
  let X := C'.X (old x)
  have hpre : b F (3*p) X = u F (3*p) (old x) := C'.hx _ (old_rad C nd hx.1)
  have hc : vectorBlock X 2 ∈ N F p := by
    rw [← C.ke, LinearMap.mem_ker, ← b2 C, hpre, u2 C]
    simp only [old,pack0,pack1,pack2,map_zero,kd C hx.1,add_zero]
  have hn : d F p (vectorBlock X 1) = u F p x - w F p (vectorBlock X 2) := by
    have hh := b1 C X
    rw [hpre,u1 C,old,pack0,kb hc,zero_add] at hh
    exact eq_sub_iff_add_eq.mpr hh.symm
  refine ⟨hc, hn, ?_⟩
  intro y hy
  have hh := b0 C X
  rw [hpre,u0 C] at hh
  have hr := congrArg (fun z : V p => P p z y) hh
  simp only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply, adjB,ke C hy.1,
    adjU,zero_add] at hr
  rw [← C.hy y (h.rad _ hy.1), ← adjD C, hn, ← C.hy _ (h.rad _ hc),
    ← C.ht _ (h.rad _ hx.1),map_sub,LinearMap.sub_apply,adjD C,adjD C,C.hy y (h.rad _ hy.1)] at hr
  change 0 = alpha C x y - beta C (vectorBlock X 2) y at hr
  rw [(h.pair i x y hx hy).2.1, ← neg_mul] at hr
  exact (sub_eq_zero.mp hr.symm).symm

include h in
private theorem correction_rep (C' : Common F (3*p))
    (hx : Flag F p l i x) {bk : V (3*p)}
    (dk : d F (3*p) bk = diff F (3*p) (old x))
    (qk : ∀ z ∈ N F (3*p), Q F (3*p) bk z = 0) :
    vectorBlock bk 2 = 0 ∧ CRep F p l i (vectorBlock bk 0) x (vectorBlock bk 1) := by
  obtain ⟨h2,ht,ha,read⟩ := correction_base h C' h.nd hx dk qk
  obtain ⟨hc,hv⟩ := h.detect (gamma C) h.gammaGood (i := i) ht 0
    (fun z hz => by rw [read z hz,zero_mul])
  exact ⟨h2,hx,hc,hv,ha⟩

/-- Both outer corrections have the same leading coefficient. This holds for
every orthogonal solution of the two difference equations. -/
theorem correction_values (h : Odd C l) (C' : Common F (3*p))
    {i : Idx l} {x y : V p} (hx : Flag F p l i x) (hy : Flag F p l i.rev y)
    {bk bl : V (3*p)}
    (dk : d F (3*p) bk = diff F (3*p) (old x))
    (qk : ∀ z ∈ N F (3*p), Q F (3*p) bk z = 0)
    (dl : d F (3*p) bl = diff F (3*p) (old y))
    (ql : ∀ z ∈ N F (3*p), Q F (3*p) bl z = 0) :
    let μ := atC x (deg l i) * atC y (deg l i.rev)
    P (3*p) (diff F (3*p) bk) (C'.X (old y)) = μ ∧
    P (3*p) (u F (3*p) bk) bl = μ := by
  obtain ⟨h₂,hr⟩ := correction_rep h C' hx dk qk
  obtain ⟨_,hl⟩ := correction_rep h C' hy dl ql
  obtain ⟨hc,hn,read⟩ := correction_X h C' h.nd hy
  obtain ⟨hc₁,hc₂⟩ := h.detect (beta C) h.betaGood hc _ read
  obtain ⟨hk,hj⟩ := correction_scalar h hr hl hc₁ hc₂ hn
  have hb := kb hr.2.1.1
  constructor
  · rw [pb]
    simp only [diff,LinearMap.sub_apply,vb_sub,u0 C,u1 C,u2 C,w0 C,w1 C,w2 C,h₂,hb,
      map_zero,zero_add,add_zero,sub_zero,sub_self,add_sub_cancel_right,LinearMap.zero_apply,
      adjW,adjE]
    rwa [map_add] at hk
  · rw [pb,u0 C,u1 C,u2 C,h₂,hb,adjU]
    simp only [map_zero,LinearMap.zero_apply,zero_add,add_zero]
    rwa [add_comm] at hj

theorem correction_equal (h : Odd C l) (C' : Common F (3*p))
    {i : Idx l} {x y : V p} (hx : Flag F p l i x) (hy : Flag F p l i.rev y)
    {bk bl : V (3*p)}
    (dk : d F (3*p) bk = diff F (3*p) (old x))
    (qk : ∀ z ∈ N F (3*p), Q F (3*p) bk z = 0)
    (dl : d F (3*p) bl = diff F (3*p) (old y))
    (ql : ∀ z ∈ N F (3*p), Q F (3*p) bl z = 0) :
    P (3*p) (diff F (3*p) bk) (C'.X (old y)) = P (3*p) (u F (3*p) bk) bl := by
  obtain ⟨a,b⟩ := correction_values h C' hx hy dk qk dl ql
  exact a.trans b.symm
end Monsky.Assembly
#print axioms Monsky.Assembly.correction_equal

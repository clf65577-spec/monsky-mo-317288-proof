import Core

namespace Monsky.Assembly
open Ternary
variable {F : Arr} {p : ℕ} (C : Common F p) (C' : Common F (3*p))

theorem old_r_beta {k r n : V p} (hk : k ∈ N F p) (hr : r ∈ A F p)
    (hn : d F p n = diff F p k - w F p r)
    (hw : ∀ l ∈ N F p, P p n (w F p l) = 0)
    (a : V p) (ha : a ∈ A F p) : beta C r a = bigG C k a := by
  have h := hw a ha.1
  rw [← C.hy a ha, ← adjD C, hn, ← C.hj k hk, ← C.hy r hr, map_sub,
    LinearMap.sub_apply, adjD C, adjD C, C.hy a ha] at h
  exact (sub_eq_zero.mp h).symm

private theorem old_r_delta {k r n l : V p} (hk : k ∈ N F p) (hl : l ∈ N F p)
    (hn : d F p n = diff F p k - w F p r)
    (hw : P p n (w F p l) = 0) :
    P p n (u F p l) = -bigH C k l + bigG C l r := by
  have h : P p n (diff F p l) = bigH C k l - bigG C l r := by
    unfold bigH bigG
    rw [← C.hj l hl, ← adjD C, hn, ← C.hj k hk, map_sub, LinearMap.sub_apply,
      adjD C, ps (w F p r)]
  rw [diff, LinearMap.sub_apply, map_sub, hw] at h
  linear_combination -h

include C in
theorem old_r_rad {k c n : V p} (hk : k ∈ N F p) (hc : c ∈ N F p)
    (hn : d F p n = -(u F p k) - w F p c) : c + k ∈ A F p := by
  refine ⟨(N F p).add_mem hc hk, fun l hl => ?_⟩
  have hd : d F p l = 0 := LinearMap.mem_ker.mp (by rwa [C.kd])
  have h := adjD C n l
  rw [hn, hd, map_zero, map_sub, LinearMap.sub_apply, map_neg, LinearMap.neg_apply,
    ps (w F p c), ← adjU] at h
  change -(Q F p k l) - Q F p l c = 0 at h
  rw [C.sym l hl c hc] at h
  change P p (u F p (c + k)) l = 0
  rw [map_add, map_add, LinearMap.add_apply]
  change Q F p c l + Q F p k l = 0
  linear_combination -h

include C in
theorem old_U {k : V p} (hk : k ∈ N F p) :
    u F (3*p) (old k) = pack 0 (u F p k) 0 := by
  apply blocks_ext <;> simp only [old,pack0,pack1,pack2,map_zero,add_zero, u0 C, u1 C, u2 C, kd C hk]

include C in
theorem old_W {k : V p} (hk : k ∈ N F p) :
    w F (3*p) (old k) = pack (w F p k) (u F p k) 0 := by
  apply blocks_ext <;> simp only [old,pack0,pack1,pack2,map_zero,zero_add,add_zero, w0 C, w1 C, w2 C, kd C hk, ke C hk]

include C in
theorem old_Diff {k : V p} (hk : k ∈ N F p) :
    diff F (3*p) (old k) = old (w F p k) := by
  rw [diff, LinearMap.sub_apply, old_W C hk, old_U C hk]
  apply blocks_ext <;> simp [old]

include C in
theorem old_top {k : V p} (hk : k ∈ N F p) {a : V (3*p)} (ha : Pre F (3*p) (old k) a) :
    vectorBlock a 2 ∈ N F p := by
  rw [← C.ke, LinearMap.mem_ker]
  rcases ha with h | h | h | h <;>
    have h' := congrArg (fun z => vectorBlock z 2) h <;>
    simpa only [old_U C hk, old_W C hk, b2 C, d2 C, pack2, neg_eq_zero] using h'

theorem old_T (nd : ND C) {k : V p} (hk : k ∈ N F p) :
    ∃ t n c, C'.T (old k) = pack t n c ∧ c+k ∈ A F p ∧
      d F p n = diff F p k - w F p (c+k) ∧
      (∀ l ∈ N F p, P p n (w F p l) = 0) ∧ b F p t = e F p n - u F p n := by
  let a := C'.T (old k)
  let t := vectorBlock a 0
  let n := vectorBlock a 1
  let c := vectorBlock a 2
  have ha : d F (3*p) a = u F (3*p) (old k) := C'.ht _ (old_rad C nd hk)
  have hc : c ∈ N F p := old_top C hk (.inr (.inr (.inl ha)))
  have hT : a = pack t n c := by apply blocks_ext <;> simp [t,n,c]
  rw [hT, old_U C hk] at ha
  have hn : d F p n = -(u F p k) - w F p c := by
    have h1 := congrArg (fun z => vectorBlock z 1) ha
    simp only [d1 C, pack1, pack2, kb hc, zero_sub] at h1
    rw [← h1]
    abel
  have ht : b F p t = e F p n - u F p n := by
    have h0 := congrArg (fun z => vectorBlock z 0) ha
    simp only [d0 C, pack0, pack1, pack2, kd C hc, add_zero] at h0
    exact neg_add_eq_zero.mp h0
  refine ⟨t, n, c, hT, old_r_rad C hk hc hn, ?_, ?_, ht⟩
  · rw [hn, diff, LinearMap.sub_apply, map_add]
    abel
  · intro l hl
    have h := adjB F t l
    rw [ht, map_sub, LinearMap.sub_apply, adjE, adjU, kb hl, ke C hl] at h
    simpa only [map_zero, zero_sub, neg_eq_zero] using h

theorem old_T_zero (nd : ND C) {k : V p} (hk : k ∈ N F p)
    (hG : ∀ a ∈ A F p, bigG C k a = 0) :
    ∃ t n, C'.T (old k) = pack t n (-k) ∧ d F p n = diff F p k ∧
      (∀ l ∈ N F p, P p n (w F p l) = 0) ∧ b F p t = e F p n - u F p n := by
  obtain ⟨t,n,c,hT,hr,hn,hw,ht⟩ := old_T C C' nd hk
  have h := nd _ hr (fun a ha => (old_r_beta C hk hr hn hw a ha).trans (hG a ha))
  rw [h, map_zero, sub_zero] at hn
  rw [eq_neg_of_add_eq_zero_left h] at hT
  exact ⟨t,n,hT,hn,hw,ht⟩

theorem old_r (nd : ND C) {k : V p} (hk : k ∈ N F p) :
    ∃ r ∈ A F p, (∀ a ∈ A F p, beta C r a = bigG C k a) ∧
      ∀ l ∈ N F p, delta C' (old k) (old l) = -bigH C k l + bigG C l r := by
  obtain ⟨t,n,c,hT,hr,hn,hw,_⟩ := old_T C C' nd hk
  refine ⟨c+k, hr, old_r_beta C hk hr hn hw, fun l hl => ?_⟩
  simp only [delta, hT, old_U C hl, pb, pack0, pack1, pack2, map_zero, zero_add, add_zero]
  exact old_r_delta C hk hl hn (hw l hl)

theorem old_alpha (nd : ND C) {k l : V p} (hk : k ∈ N F p) (hl : l ∈ N F p) :
    alpha C' (old k) (old l) = delta C' (old k) (old l) - Q F p k l := by
  obtain ⟨t,n,c,hT,hr,_⟩ := old_T C C' nd hk
  have h : P p (u F p (c+k)) l = 0 := hr.2 l hl
  rw [map_add, map_add, LinearMap.add_apply, adjU] at h
  simp only [alpha, delta, hT, old_U C hl, old_W C hl, pb, pack0, pack1, pack2, map_zero, zero_add, add_zero,Q]
  linear_combination h

include C in
theorem old_J_aux {k s : V p} (hk : k ∈ N F p) (hs : b F p s = -diff F p k) :
    d F (3*p) (pack s (-k) 0) = diff F (3*p) (old k) := by
  rw [old_Diff C hk]
  apply blocks_ext <;> simp only [d0 C, d1 C, d2 C, old, pack0,pack1,pack2, map_neg,
    map_zero, ke C hk, kd C hk, hs, diff, LinearMap.sub_apply] <;> abel

include C in
theorem old_J {k : V p} (hk : k ∈ N F p) :
    ∃ s, d F (3*p) (pack s (-k) 0) = diff F (3*p) (old k) := by
  obtain ⟨hb,hd,_⟩ := coefficient_range_common F C.phase C.kd C.ke
  have hh : -diff F p k ∈ (b F p).range := by
    rw [hb, ← hd]
    exact ⟨-C.J k, by rw [map_neg, C.hj k hk]⟩
  obtain ⟨s, hs⟩ := hh
  exact ⟨s, old_J_aux C hk hs⟩

theorem old_bigG (nd : ND C) {k l : V p} (hk : k ∈ N F p) (hl : l ∈ N F p) :
    bigG C' (old k) (old l) = -Q F p k l := by
  obtain ⟨s,hs⟩ := old_J C hk
  rw [bigG, ← C'.hy _ (old_rad C nd hl), ← adjD C', C'.hj _ (old_mem C nd hk), ← hs,
    adjD C', C'.hy _ (old_rad C nd hl), old_W C hl, pb]
  simp only [pack0,pack1,pack2,map_zero,LinearMap.zero_apply,map_neg,LinearMap.neg_apply,
    add_zero, zero_add]
  rw [ps]
  exact congrArg Neg.neg (C.sym l hl k hk)

theorem old_bigH (nd : ND C) {k l : V p} (hk : k ∈ N F p) (hl : l ∈ N F p) :
    bigH C' (old k) (old l) = 0 := by
  obtain ⟨s,hs⟩ := old_J C hk
  rw [bigH, ← C'.hj _ (old_mem C nd hl), ← adjD C', C'.hj _ (old_mem C nd hk), ← hs,
    adjD C', C'.hj _ (old_mem C nd hl), old_Diff C hl, pb]
  simp only [old,pack0,pack1,pack2,map_zero,LinearMap.zero_apply,add_zero]

theorem old_bigH_lift (nd : ND C) {k l : V p} (hk : k ∈ N F p) (hl : l ∈ A F p) :
    bigH C' (old k) (lift C l) = 0 := by
  obtain ⟨s,hs⟩ := old_J C hk
  rw [bigH, ← C'.hj _ (lift_mem C nd hl), ← adjD C', C'.hj _ (old_mem C nd hk), ← hs,
    adjD C', C'.hj _ (lift_mem C nd hl), pb]
  simp only [diff,LinearMap.sub_apply,vb_sub, w2 C,w1 C,u2 C,u1 C,lift,pack0,pack1,pack2,
    kb hl.1, map_zero,LinearMap.zero_apply,add_zero,zero_add,sub_self,add_sub_cancel_right]
  rw [← adjB, map_neg (b F p), kb hk, neg_zero, map_zero, LinearMap.zero_apply]

theorem old_beta (nd : ND C) {k l : V p} (hk : k ∈ N F p) (hl : l ∈ N F p) :
    beta C' (old k) (old l) = delta C' (old k) (old l) + Q F p k l := by
  have hk' := old_rad C nd hk
  have hl' := old_rad C nd hl
  have hg : bigG C' (old k) (old l) = beta C' (old k) (old l) - alpha C' (old k) (old l) := by
    unfold bigG beta alpha
    rw [← C'.hy _ hl', ← adjD C', C'.hj _ hk'.1, diff, LinearMap.sub_apply,
      ← C'.hy _ hk', ← C'.ht _ hk', map_sub, LinearMap.sub_apply, adjD C', adjD C']
  rw [old_bigG C C' nd hk hl, old_alpha C C' nd hk hl] at hg
  have h3 : (3 : K) = 0 := by decide
  linear_combination -hg - (Q F p k l) * h3

include C in
theorem bd_top {a : V (3*p)} (ha : vectorBlock a 2 ∈ N F p) :
    b F (3*p) a + d F (3*p) a = old (e F p (vectorBlock a 1)) := by
  apply blocks_ext <;> simp only [vb_add,old,pack0,pack1,pack2,b0 C,b1 C,b2 C,d0 C,d1 C,d2 C,
    kb ha,kd C ha] <;> abel

include C in
private theorem bd_top_pair {a c : V (3*p)} (ha : vectorBlock a 2 ∈ N F p)
    (hc : vectorBlock c 2 ∈ N F p) : P (3*p) a (b F (3*p) c + d F (3*p) c) = 0 := by
  rw [bd_top C hc, pb]
  simp only [old,pack0,pack1,pack2,map_zero,zero_add,← adjB,kb ha,LinearMap.zero_apply]

include C' in
theorem old_supp (_nd : ND C) {k l : V p} (hk : k ∈ N F p) (hl : l ∈ N F p) :
    Supp F (3*p) (old k) (old l) := by
  intro a c ha hc
  have hx := old_top C hk ha
  have hy := old_top C hl hc
  refine ⟨bd_top_pair C hx hy, ?_⟩
  rw [map_add, ← adjB, ← adjD C', ps (b F (3*p) a), ps (d F (3*p) a), ← map_add]
  exact bd_top_pair C hy hx

include C in
theorem ell_top {a : V (3*p)} (ha : vectorBlock a 2 ∈ N F p) :
    ell F (3*p) a = 0 := by
  have h3 : (3 : K) = 0 := by decide
  apply blocks_ext <;> simp only [ell,LinearMap.sub_apply,vb_sub,vb_zero,
    b0 C,b1 C,b2 C,d0 C,d1 C,d2 C,e0 C,e1 C,e2 C,kd C ha,kb ha,ke C ha]
  · funext i
    simp only [Pi.sub_apply,Pi.neg_apply,Pi.add_apply,Pi.zero_apply]
    linear_combination -(b F p (vectorBlock a 0) i + u F p (vectorBlock a 1) i)*h3
  · funext i
    simp only [Pi.sub_apply,Pi.neg_apply,Pi.add_apply,Pi.zero_apply]
    linear_combination -(d F p (vectorBlock a 1) i + w F p (vectorBlock a 2) i)*h3
  · abel

theorem old_ell (nd : ND C) {k : V p} (hk : k ∈ N F p) :
    ell F (3*p) (C'.X (old k)) = 0 :=
  ell_top C (old_top C hk (.inl (C'.hx _ (old_rad C nd hk))))

end Monsky.Assembly

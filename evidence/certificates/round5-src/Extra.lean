import Flags

namespace Monsky.Assembly
open Ternary
variable {F : Arr} {p l : ℕ} {C : Common F p}

variable (h : Odd C l) {i : Idx l} {x y : V p}
  (hx : Flag F p l i x) (hy : Flag F p l i.rev y)
include h hx hy

private theorem opp {a z : V p} (ha : Pre F p x a) (hz : Pre F p y z) :
    P p a (e F p z) = -P p a (d F p z) := by
  have ht := ((h.pair i x y hx hy).2.2.2.1 a z ha hz).2
  rw [map_add] at ht
  exact eq_neg_of_add_eq_zero_left ht

private theorem xu_w :
    P p (C.X x) (u F p y) = 0 ∧
    P p (C.X x) (w F p y) = atC x (deg l i) * atC y (deg l i.rev) :=
  ⟨(h.signs hx hy).1, (h.signs hx hy).2.1⟩

private theorem y_eval :
    P p (C.Y x) (u F p y) = -(atC x (deg l i) * atC y (deg l i.rev)) ∧
    P p (C.Y x) (e F p (C.X y)) = -(atC x (deg l i) * atC y (deg l i.rev)) ∧
    P p (C.T x) (e F p (C.X y)) = 0 ∧
    P p (C.X x) (e F p (C.X y)) = 0 := by
  have ax := h.rad _ hx.1
  have ay := h.rad _ hy.1
  have hx' : Flag F p l i.rev.rev x := by rwa [Fin.rev_rev]
  have ht := (h.pair i.rev y x hy hx').2.1
  have hs := xu_w h hy hx'
  rw [Fin.rev_rev, mul_comm] at ht hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← C.ht y ay, ← adjD C, C.hy x ax, ps]
    exact ht
  · rw [opp h hx hy (Or.inr (Or.inr (Or.inr (C.hy x ax)))) (Or.inl (C.hx y ay)),
         ← adjD C, C.hy x ax, ps, hs.2]
  · rw [opp h hx hy (Or.inr (Or.inr (Or.inl (C.ht x ax)))) (Or.inl (C.hx y ay)),
         ← adjD C, C.ht x ax, ps, hs.1, neg_zero]
  · rw [← adjB F, C.hx x ax, ps, hs.1]

-- Evaluate the E term without choosing any inverse of D on LX.
-- When LXy = 0, the middle preimage differs from a sum of named
-- preimages only by a kernel vector.
private theorem suppN {c n : V p} (hc : Flag F p l i.rev c)
    (hd : d F p n = -u F p y - w F p c ∨
      (d F p n = e F p (C.X y) - w F p c ∧ ell F p (C.X y) = 0)) :
    P p (e F p (C.X x)) n = - P p (C.X x) (d F p n) := by
  have ax := h.rad _ hx.1
  have ay := h.rad _ hy.1
  have ac := h.rad _ hc.1
  have ht {z m : V p} (hz : Flag F p l i.rev z) (hm : Pre F p z m) :
      P p (C.X x) (b F p m) = -P p (C.X x) (d F p m) := by
    have hh := ((h.pair i x z hx hz).2.2.2.1 _ m (Or.inl (C.hx x ax)) hm).1
    rw [map_add] at hh
    exact eq_neg_of_add_eq_zero_left hh
  have hT := ht hy (Or.inr (Or.inr (Or.inl (C.ht y ay))))
  have hY := ht hc (Or.inr (Or.inr (Or.inr (C.hy c ac))))
  have hX := ht hy (Or.inl (C.hx y ay))
  have same (m : V p) (eqd : d F p n = d F p m) : b F p n = b F p m := by
    have hk : n - m ∈ (d F p).ker := by rw [LinearMap.mem_ker, map_sub, eqd, sub_self]
    rw [C.kd] at hk
    have hh := kb hk
    rwa [map_sub, sub_eq_zero] at hh
  rw [adjE F]
  rcases hd with hd | ⟨hd, he⟩
  · have eqd : d F p n = d F p (-C.T y - C.Y c) := by
      rw [map_sub, map_neg, C.ht y ay, C.hy c ac, hd]
    rw [same _ eqd, eqd]
    simp only [map_sub, map_neg, hT, hY]
    abel
  · change d F p (C.X y) - b F p (C.X y) - e F p (C.X y) = 0 at he
    rw [sub_eq_zero, C.hx y ay] at he
    have eqd : d F p n = d F p (C.X y - C.T y - C.Y c) := by
      rw [map_sub, map_sub, C.ht y ay, C.hy c ac, hd, he]
    rw [same _ eqd, eqd]
    simp only [map_sub, hT, hY, hX]
    abel

private theorem g_value {c n : V p} (hc : Flag F p l i.rev c)
    (hc' : atC c (deg l i.rev) = atC y (deg l i.rev))
    (hd : d F p n = -u F p y - w F p c) :
    -P p (C.X x) (u F p c) - P p (e F p (C.X x)) n =
      -(atC x (deg l i) * atC y (deg l i.rev)) := by
  rw [suppN h hx hy hc (Or.inl hd), hd, map_sub, map_neg,
    (xu_w h hx hy).1, (xu_w h hx hc).1, (xu_w h hx hc).2, hc']
  abel

private theorem h_value {c n : V p} (hc : Flag F p l i.rev c)
    (hc' : atC c (deg l i.rev) = -atC y (deg l i.rev))
    (hd : d F p n = e F p (C.X y) - w F p c) :
    -P p (C.X x) (u F p c) - P p (e F p (C.X x)) n =
      atC x (deg l i) * atC y (deg l i.rev) := by
  have ax := h.rad _ hx.1
  rw [(xu_w h hx hc).1, neg_zero, zero_sub]
  rcases (h.pair i x y hx hy).2.2.2.2 with he | he
  · change d F p (C.X x) - b F p (C.X x) - e F p (C.X x) = 0 at he
    rw [sub_eq_zero, C.hx x ax, ← C.ht x ax] at he
    have ha := (h.pair i x c hx hc).2.1
    unfold alpha at ha
    rw [← he, map_sub, LinearMap.sub_apply, adjD C, adjD C, hd, map_sub, map_sub,
      (y_eval h hx hy).2.2.2, (y_eval h hx hy).2.2.1, (xu_w h hx hc).2, ha, hc']
    have h3 : (3 : K) = 0 := by decide
    linear_combination -(atC x (deg l i) * atC y (deg l i.rev)) * h3
  · rw [suppN h hx hy hc (Or.inr ⟨hd,he⟩), hd, map_sub,
      (y_eval h hx hy).2.2.2, (xu_w h hx hc).2, hc', mul_neg]
    abel

omit h hx hy

private theorem source (C : Common F p) {t : V (3*p)} {a s : V p}
    (ht : d F (3*p) t = pack a s 0) :
    vectorBlock t 2 ∈ N F p ∧
    d F p (vectorBlock t 1) = -s - w F p (vectorBlock t 2) ∧
    ∀ z ∈ N F p, P p (vectorBlock t 1) (w F p z) = -P p a z := by
  have hc : vectorBlock t 2 ∈ N F p := by
    rw [← C.ke, LinearMap.mem_ker, ← neg_eq_zero, ← d2 C, ht, pack2]
  refine ⟨hc, ?_, ?_⟩
  · have hm := d1 C t
    rw [ht, pack1, kb hc, zero_sub] at hm
    rw [hm]
    abel
  · intro z hz
    have ha := d0 C t
    rw [ht, pack0, kd C hc, add_zero] at ha
    rw [ha, map_add, LinearMap.add_apply, map_neg, LinearMap.neg_apply,
      map_sub, LinearMap.sub_apply, adjB F, adjE F, adjU F, ke C hz, kb hz, map_zero, map_zero]
    abel

private theorem betaTop (h : Odd C l) {n c s a z : V p} (hc : c ∈ N F p)
    (hn : d F p n = -s - w F p c)
    (ha : ∀ z ∈ N F p, P p n (w F p z) = -P p a z) (hz : z ∈ N F p) :
    beta C c z = -P p (C.Y z) s + P p a z := by
  have hw : w F p c = -s - d F p n := by rw [hn]; abel
  unfold beta
  rw [← C.hy z (h.rad _ hz), ← adjD C, C.hy c (h.rad _ hc), hw, ps, map_sub, map_neg,
    ← adjD C, C.hy z (h.rad _ hz), ps (w F p z), ha z hz]
  abel

private theorem diffLift (C : Common F p) {x : V p} (hx : x ∈ N F p) :
    diff F (3*p) (lift C x) = pack (-w F p (C.X x)) (-e F p (C.X x)) 0 := by
  apply blocks_ext <;>
    simp only [diff, LinearMap.sub_apply, vb_sub, w0 C, w1 C, w2 C, u0 C, u1 C, u2 C,
      lift, pack0, pack1, pack2, map_neg, map_zero, kb hx] <;> abel

private theorem wOld (C : Common F p) {y : V p} (hy : y ∈ N F p) :
    w F (3*p) (old y) = pack (w F p y) (u F p y) 0 := by
  rw [wpack C]
  simp only [old, pack0, pack1, ke C hy, kd C hy, map_zero, zero_add]

private theorem diffValue (C : Common F p) {x : V p} (hx : x ∈ N F p) (t : V (3*p)) :
    P (3*p) (diff F (3*p) (lift C x)) t =
      -P p (C.X x) (u F p (vectorBlock t 2)) - P p (e F p (C.X x)) (vectorBlock t 1) := by
  rw [diffLift C hx, pb, pack0, pack1, pack2, map_neg, LinearMap.neg_apply,
    map_neg, LinearMap.neg_apply, map_zero, LinearMap.zero_apply, adjW F]
  abel

/-- Mixed difference-source pairing on the active by radical rectangle. -/
theorem extraG (h : Odd C l) (C' : Common F (3*p)) {i : Idx l} {x y : V p}
    (hx : Flag F p l i x) (hy : Flag F p l i.rev y) :
    bigG C' (lift C x) (old y) = -(atC x (deg l i) * atC y (deg l i.rev)) := by
  have ht := C'.hy _ (old_rad C h.nd hy.1)
  obtain ⟨hc, hn, ha⟩ := source C (ht.trans (wOld C hy.1))
  have H := h.detect (beta C) h.betaGood (i := i.rev) hc (atC y (deg l i.rev)) (by
    intro z hz
    rw [Fin.rev_rev] at hz ⊢
    have hyz : P p (w F p y) z = 0 := by
      rw [adjW F, ps]
      exact (h.rad z hz.1).2 _ hy.1
    rw [betaTop h hc hn ha hz.1, hyz, add_zero, (y_eval h hz hy).1, neg_neg, mul_comm])
  unfold bigG
  rw [← ht, ← adjD C', C'.hj _ (lift_mem C h.nd (h.rad _ hx.1)), diffValue C hx.1]
  exact g_value h hx hy H.1 H.2 hn

/-- Difference-difference pairing on the active by active rectangle. -/
theorem extraH (h : Odd C l) (C' : Common F (3*p)) {i : Idx l} {x y : V p}
    (hx : Flag F p l i x) (hy : Flag F p l i.rev y) :
    bigH C' (lift C x) (lift C y) = atC x (deg l i) * atC y (deg l i.rev) := by
  have ht := C'.hj _ (lift_mem C h.nd (h.rad _ hy.1))
  obtain ⟨hc, hn, ha⟩ := source C (ht.trans (diffLift C hy.1))
  have H := h.detect (beta C) h.betaGood (i := i.rev) hc (-atC y (deg l i.rev)) (by
    intro z hz
    have hyz := (xu_w h hy hz).1
    rw [Fin.rev_rev] at hz ⊢
    rw [betaTop h hc hn ha hz.1, map_neg, neg_neg, map_neg, LinearMap.neg_apply, adjW F,
      hyz, neg_zero, add_zero, (y_eval h hz hy).2.1, neg_mul, mul_comm])
  rw [neg_neg] at hn
  unfold bigH
  rw [← ht, ← adjD C', C'.hj _ (lift_mem C h.nd (h.rad _ hx.1)), diffValue C hx.1]
  exact h_value h hx hy H.1 H.2 hn

end Monsky.Assembly
#print axioms Monsky.Assembly.extraG
#print axioms Monsky.Assembly.extraH

import Core
namespace Monsky.Assembly
open Ternary
variable {F : Arr} {p l : ℕ} {C : Common F p}
theorem cut_mono {x : V p} {i j : ℕ} (h : cut x i) (le : i ≤ j) : cut x j :=
  fun k hk => h k (lt_of_le_of_lt le hk)
theorem over_cut {x : V p} {i j : ℕ} (h : cut x i) (lt : i < j) : atC x j = 0 := by
  unfold atC
  split
  · exact h _ lt
  · rfl
def Reads (F : Arr) (p l : ℕ) (H : V p → V p → K) :=
  ∀ i x y, Flag F p l i x → Flag F p l i.rev y → H x y = atC x (deg l i)*atC y (deg l i.rev)
theorem Odd.detect (h : Odd C l) (H : V p → V p → K) (hH : Reads F p l H)
    {i : Idx l} {x : V p} (hk : x ∈ N F p) (a : K)
    (read : ∀ y, Flag F p l i.rev y → H x y = a * atC y (deg l i.rev)) :
    Flag F p l i x ∧ atC x (deg l i) = a := by
  have hc : cut x (deg l i) := by
    by_cases h0 : x = 0
    · simp [h0,cut]
    obtain ⟨j,hj,hn⟩ := h.cover x hk h0
    by_cases le : j ≤ i
    · exact cut_mono hj ((DigitOrder.degree_strictMono l).monotone le)
    have lt : deg l j.rev < deg l i.rev :=
      DigitOrder.degree_strictMono l (Fin.rev_lt_rev.mpr (lt_of_not_ge le))
    obtain ⟨y,hy,hc,hm⟩ := h.hit j.rev
    have hv := hH j x y ⟨hk,hj⟩ ⟨hy,hc⟩
    rw [read y ⟨hy,cut_mono hc lt.le⟩,over_cut hc lt,hm,mul_zero,mul_one] at hv
    exact (hn hv.symm).elim
  obtain ⟨y,hy,hyc,hym⟩ := h.hit i.rev
  have hv := hH i x y ⟨hk,hc⟩ ⟨hy,hyc⟩
  rw [read y ⟨hy,hyc⟩,hym,mul_one,mul_one] at hv
  exact ⟨⟨hk,hc⟩,hv.symm⟩
theorem Odd.nonzero (h : Odd C l) {H : V p → V p → K} (hH : Reads F p l H)
    {x : V p} (hk : x ∈ N F p) (hz : ∀ y ∈ N F p, H x y = 0) : x = 0 := by
  by_contra hn
  obtain ⟨i,hc,ha⟩ := h.cover x hk hn
  obtain ⟨y,hy,hyc,hym⟩ := h.hit i.rev
  have hv := hH i x y ⟨hk,hc⟩ ⟨hy,hyc⟩
  rw [hz _ hy,hym,mul_one] at hv
  exact ha hv.symm
theorem Odd.betaGood (h : Odd C l) : Reads F p l (beta C) :=
  fun i x y hx hy => (h.pair i x y hx hy).1
theorem Odd.nd (h : Odd C l) : ND C :=
  fun x hx hz => h.nonzero h.betaGood hx.1 (fun y hy => hz y (h.rad y hy))
theorem signRules (C : Common F p) {x y : V p} (hx : x ∈ A F p) (hy : y ∈ A F p)
    (su : Supp F p x y) :
    P p (C.X x) (u F p y) = -delta C x y ∧
    P p (C.X x) (w F p y) = -alpha C x y ∧
    P p (C.Z x) (u F p y) = -alpha C y x ∧
    P p (C.Z x) (w F p y) = -beta C x y := by
  have key (a c t : V p) (ha : Pre F p x a) (hc : Pre F p y c)
      (ht : b F p a = d F p t) : P p a (d F p c) = -P p t (d F p c) := by
    have eq := (su a c ha hc).2
    rw [map_add,← adjB,ht,adjD C] at eq
    exact eq_neg_of_add_eq_zero_right eq
  have hX := C.hx x hx
  have hZ := C.hz x hx
  have hT := C.ht y hy
  have hY := C.hy y hy
  have s1 := key _ _ _ (.inl hX) (.inr (.inr (.inl hT))) (hX.trans (C.ht x hx).symm)
  have s2 := key _ _ _ (.inl hX) (.inr (.inr (.inr hY))) (hX.trans (C.ht x hx).symm)
  have s3 := key _ _ _ (.inr (.inl hZ)) (.inr (.inr (.inl hT))) (hZ.trans (C.hy x hx).symm)
  have s4 := key _ _ _ (.inr (.inl hZ)) (.inr (.inr (.inr hY))) (hZ.trans (C.hy x hx).symm)
  rw [← adjD C (C.Y x),C.hy x hx,ps (w F p x),hT] at s3
  rw [hT] at s1
  rw [hY] at s2 s4
  exact ⟨s1,s2,s3,s4⟩
theorem Odd.flipped (h : Odd C l) {i : Idx l} {x y : V p}
    (hx : Flag F p l i x) (hy : Flag F p l i.rev y) :
    OddPair C y x (atC x (deg l i) * atC y (deg l i.rev)) := by
  simpa only [Fin.rev_rev,mul_comm] using h.pair i.rev y x hy (by simpa using hx)
theorem Odd.signs (h : Odd C l) {i : Idx l} {x y : V p}
    (hx : Flag F p l i x) (hy : Flag F p l i.rev y) :
    let v := atC x (deg l i)*atC y (deg l i.rev)
    P p (C.X x) (u F p y) = 0 ∧ P p (C.X x) (w F p y) = v ∧
    P p (C.Z x) (u F p y) = v ∧ P p (C.Z x) (w F p y) = -v := by
  obtain ⟨hb,ha,hd,hs,_⟩ := h.pair i x y hx hy
  have hr := (h.flipped hx hy).2.1
  simpa only [hb,ha,hd,hr,neg_neg,neg_zero] using signRules C (h.rad _ hx.1) (h.rad _ hy.1) hs
theorem gamma_rule (C : Common F p) {x y : V p} (hx : x ∈ A F p) (hy : y ∈ A F p)
    (su : Supp F p x y) (sv : Supp F p y x) :
    gamma C x y = delta C x y + alpha C x y + alpha C y x := by
  have h := (su _ _ (.inl (C.hx _ hx)) (.inl (C.hx _ hy))).1
  rw [map_add,C.hx _ hy,(signRules C hx hy su).1] at h
  unfold gamma
  rw [ps (w F p x),(signRules C hx hy su).2.1,(signRules C hy hx sv).2.1]
  linear_combination h
theorem Odd.gammaGood (h : Odd C l) : Reads F p l (gamma C) := by
  intro i x y hx hy
  obtain ⟨_,ha,hd,hs,_⟩ := h.pair i x y hx hy
  obtain ⟨_,ha',_,hs',_⟩ := h.flipped hx hy
  rw [gamma_rule C (h.rad _ hx.1) (h.rad _ hy.1) hs hs',hd,ha,ha']
  have hz : (3 : K) = 0 := by decide
  linear_combination -(atC x (deg l i)*atC y (deg l i.rev)) * hz
end Monsky.Assembly

import SchurPivot
import Cuts
import Core

namespace Monsky.Assembly

open Monsky.Ternary

theorem pairing_eq (p : ℕ) : reversePairing p = Schur.reversalPair := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rw [reversePairing_apply, reversePair_symm, Schur.reversalPair_apply]
  simp only [reversePair, mul_comm]

variable {F : Arr} {p i j : ℕ}

private theorem revval (hj : j < p) : (⟨j,hj⟩ : Fin p).rev.val = p-1-j := by
  rw [Fin.val_rev]
  change p - (j + 1) = _
  omega

private theorem coord (x : V p) (t : Fin p) : atC x t.val = x t := by
  simp [atC, t.isLt]

private theorem revAt (hj : j < p) (v y : V p)
    (hv : cut v (p-1-j)) (hy : cut y j) :
    P p v y = atC v (p-1-j) * atC y j := by
  rw [← revval hj] at hv ⊢
  rw [coord, show atC y j = y ⟨j,hj⟩ from coord y ⟨j,hj⟩]
  change reversePairing p v y = _
  rw [pairing_eq]
  exact Schur.reversalPair_at_cutoff v y ⟨j,hj⟩ hv hy

private theorem represent (hj : j < p) (S : Submodule K (V p))
    (f : Module.Dual K (V p)) (y : V p) (hy : y ∈ S) (hmy : monic y j)
    (hf : ∀ g ∈ S, cut g j → atC g j = 0 → f g = 0) (hn : f y ≠ 0) :
    ∃ v : V p, cut v (p-1-j) ∧ atC v (p-1-j) ≠ 0 ∧
      ∀ g ∈ S, P p v g = f g := by
  have hz (x : S) (hx : (x : V p) ∈ Schur.cutoff ⟨j,hj⟩) : f x = 0 := by
    apply hf x x.property
    · exact fun t ht => hx t ht.le
    · rw [show atC (x : V p) j = (x : V p) ⟨j,hj⟩ from coord _ ⟨j,hj⟩]
      exact hx _ le_rfl
  obtain ⟨v,hv,hv',he⟩ := Schur.reversal_represent_exact S ⟨j,hj⟩
    (f.comp S.subtype) hz ⟨y,hy⟩ hmy.1 hn
  rw [← revval hj]
  refine ⟨v,hv,?_,fun g hg => ?_⟩
  · rwa [coord]
  · change reversePairing p v g = f g
    rw [pairing_eq]
    exact he ⟨g,hg⟩

private theorem nonzero_of_good {S : Set (V p)} {H : V p → V p → K}
    (h : Good S H i j) {x y : V p} (hx : x ∈ S) (hy : y ∈ S)
    (hix : monic x i) (hjy : monic y j) : H x y ≠ 0 := by
  rw [h.2.2 x hx y hy hix.1 hjy.1, hix.2, hjy.2, one_mul]
  exact one_ne_zero

private theorem lower {q I : ℕ} (v : V q)
    (h : cut v I → atC v I = 0 → False) : ∃ t : Fin q, I ≤ t.val ∧ v t ≠ 0 := by
  by_contra! hn
  apply h (fun t ht => hn t ht.le)
  unfold atC
  split
  · exact hn _ le_rfl
  · rfl

variable (C : Common F p)

private theorem kerB (x : V p) : b F p x = 0 ↔ x ∈ N F p := Iff.rfl
include C in
private theorem kerD (x : V p) : d F p x = 0 ↔ x ∈ N F p := by
  rw [← LinearMap.mem_ker, C.kd]
include C in
private theorem kerE (x : V p) : e F p x = 0 ↔ x ∈ N F p := by
  rw [← LinearMap.mem_ker, C.ke]
include C in
private theorem orthB (x y : V p) (hy : y ∈ N F p) : P p (b F p x) y = 0 := by
  rw [adjB, ke C hy, map_zero]
include C in
private theorem orthD (x y : V p) (hy : y ∈ N F p) : P p (d F p x) y = 0 := by
  rw [adjD C, kd C hy, map_zero]
include C in
private theorem surjB (y : V p) (hy : ∀ k ∈ N F p, P p y k = 0) :
    ∃ x, b F p x = y := by
  change y ∈ (coefficientOperator (B F p) p).range
  rw [(coefficient_range_common F C.phase C.kd C.ke).1]
  exact fun x hx => (ps x y).trans (hy x hx)
include C in
private theorem surjD (y : V p) (hy : ∀ k ∈ N F p, P p y k = 0) :
    ∃ x, d F p x = y := by
  change y ∈ (coefficientOperator (D F p) p).range
  rw [(coefficient_range_common F C.phase C.kd C.ke).2.1]
  exact fun x hx => (ps x y).trans (hy x hx)

/-- A monic radical input has its first attainable output in the low block. -/
theorem sharpBeta (hi : i < p) (hj : j < p) (h : Good (A F p) (beta C) i j) :
    Sharp F (3*p) (p-1-j) (2*p+i) := by
  have hr : p-1-j < p := by omega
  obtain ⟨y,hy,hmy⟩ := h.2.1
  constructor
  · intro x hx
    apply lower
    intro hc hz
    rw [monic2 x hi] at hx
    rw [cut0 _ hr, b1 C, b2 C] at hc
    rw [atC0 _ hr] at hz
    obtain ⟨ha,he⟩ := Schur.beta_top_test (N F p) (P p) (b F p) (d F p) (e F p)
      (u F p) (w F p) ps (adjU F) C.sym kerB (kerD C) (kerE C) (orthB C) (orthD C)
      C.Y C.hy (vectorBlock x 0) (vectorBlock x 1) (vectorBlock x 2) hc.2.2 hc.2.1
    have hh := he y hy
    rw [← b0 C, revAt hj _ _ hc.1 hmy.1, hz, zero_mul] at hh
    exact nonzero_of_good h ha hy hx hmy (neg_eq_zero.mp hh.symm)
  · obtain ⟨z,hz,hmz⟩ := h.1
    let f := -((P p (C.Y z)).comp (w F p))
    obtain ⟨v,hv,hn,he⟩ := represent hj (coefficientRadicalSubmodule F p) f y
      (mem_coefficientRadicalSubmodule.mpr hy) hmy (by
        intro g hg hg' hg0
        change -beta C z g = 0
        rw [h.2.2 z hz g (mem_coefficientRadicalSubmodule.mp hg) hmz.1 hg', hg0, mul_zero, neg_zero])
      (neg_ne_zero.mpr (nonzero_of_good h hz hy hmz hmy))
    obtain ⟨a,t,h0,h1,h2⟩ := Schur.beta_top_lift (N F p) (P p) (b F p) (d F p)
      (e F p) (u F p) (w F p) (adjU F) kerB (kerD C) (kerE C) (surjB C) C.Y C.hy
      (Schur.solveQ_of_finite _ _ _ C.sym) z v hz
      (fun g hg => he g (mem_coefficientRadicalSubmodule.mpr hg))
    refine ⟨pack a t z,?_,?_,?_⟩
    · rwa [monic2 _ hi,pack2]
    · rw [cut0 _ hr,b0 C,b1 C,b2 C,pack0,pack1,pack2,h0]
      exact ⟨hv,h1,h2⟩
    · rwa [atC0 _ hr,b0 C,pack0,pack1,h0]

private theorem representQ (hj : j < p) (h : Good (↑(N F p)) (Q F p) i j)
    (z : V p) (hz : z ∈ N F p) (hmz : monic z i) :
    ∃ v : V p, cut v (p-1-j) ∧ atC v (p-1-j) ≠ 0 ∧
      ∀ g ∈ N F p, P p v g = Q F p z g := by
  obtain ⟨y,hy,hmy⟩ := h.2.1
  apply represent hj (N F p) (P p (u F p z)) y hy hmy _ (nonzero_of_good h hz hy hmz hmy)
  intro g hg hc ha
  change Q F p z g = 0
  rw [h.2.2 z hz g hg hmz.1 hc, ha, mul_zero]

include C in
/-- The middle input has minimum output degree in the low block. -/
theorem sharpMid (hi : i < p) (hj : j < p) (h : Good (↑(N F p)) (Q F p) i j) :
    Sharp F (3*p) (p-1-j) (p+i) := by
  have hr : p-1-j < p := by omega
  constructor
  · intro x hx
    obtain ⟨y,hy,hmy⟩ := h.2.1
    apply lower
    intro hc hz
    rw [monic1 x hi] at hx
    rw [cut0 _ hr, b1 C, hx.2, map_zero, map_zero, add_zero, add_zero] at hc
    rw [atC0 _ hr] at hz
    obtain ⟨ha,hh⟩ := Schur.Q_middle_test (N F p) (P p) (b F p) (d F p) (u F p)
      (kerD C) (orthB C) (vectorBlock x 0) (vectorBlock x 1) y hc.2.1 hy
    rw [← b0 C, revAt hj _ _ hc.1 hmy.1, hz, zero_mul] at hh
    exact nonzero_of_good h ha hy hx.1 hmy hh.symm
  · obtain ⟨z,hz,hmz⟩ := h.1
    obtain ⟨v,hv,hn,he⟩ := representQ hj h z hz hmz
    obtain ⟨a,h0,h1⟩ := Schur.Q_middle_lift (N F p) (P p) (b F p) (d F p)
      (u F p) (kerD C) (surjB C) z v hz he
    refine ⟨pack a z 0,?_,?_,?_⟩
    · rw [monic1 _ hi,pack1,pack2]
      exact ⟨hmz,rfl⟩
    · rw [cut0 _ hr,b0 C,b1 C,b2 C,pack0,pack1,pack2,h0]
      simp only [map_zero,add_zero,h1,and_true]
      exact hv
    · rwa [atC0 _ hr,b0 C,pack0,pack1,h0]

include C in
/-- For the high input the same Q row determines the middle output. -/
theorem sharpTop (hi : i < p) (hj : j < p) (h : Good (↑(N F p)) (Q F p) i j) :
    Sharp F (3*p) (2*p-1-j) (2*p+i) := by
  have hr : p-1-j < p := by omega
  rw [show 2*p-1-j = p+(p-1-j) by omega]
  constructor
  · intro x hx
    obtain ⟨y,hy,hmy⟩ := h.2.1
    apply lower
    intro hc hz
    rw [monic2 x hi] at hx
    rw [cut1 _ hr, b2 C] at hc
    rw [atC1 _ hr] at hz
    have ha := (kerE C _).mp hc.2
    have hh := Schur.Q_top_test (N F p) (P p) (b F p) (d F p) (e F p) (u F p)
      (w F p) ps (adjU F) kerB (kerE C) (orthD C) (vectorBlock x 1) (vectorBlock x 2) y hc.2 hy
    rw [LinearMap.add_apply, ← b1 C, revAt hj _ _ hc.1 hmy.1, hz, zero_mul] at hh
    exact nonzero_of_good h ha hy hx hmy ((C.sym _ ha y hy).trans hh.symm)
  · obtain ⟨z,hz,hmz⟩ := h.1
    obtain ⟨v,hv,hn,he⟩ := representQ hj h z hz hmz
    obtain ⟨t,h1,h2⟩ := Schur.Q_top_lift (N F p) (P p) (b F p) (d F p) (e F p)
      (u F p) (w F p) ps (adjU F) kerB (kerE C) (surjD C) z v hz
      (fun g hg => (he g hg).trans (C.sym z hz g hg))
    rw [LinearMap.add_apply] at h1
    refine ⟨pack 0 t z,?_,?_,?_⟩
    · rwa [monic2 _ hi,pack2]
    · rw [cut1 _ hr,b1 C,b2 C,pack1,pack2,h1]
      exact ⟨hv,h2⟩
    · rwa [atC1 _ hr,b1 C,pack1,pack2,h1]

#print axioms sharpBeta
#print axioms sharpMid
#print axioms sharpTop
end Monsky.Assembly

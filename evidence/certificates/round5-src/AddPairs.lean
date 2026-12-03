import Core

namespace Monsky.Assembly
open Ternary
variable {F : Arr} {p : ℕ} {C : Common F p} {x x' y y' : V p} {v v' : K}

/-- Subtract the chosen preimage on the radical summand, preserving the
operator and source used by the arbitrary preimage of the sum. -/
private theorem pre_split (C : Common F p) (hx : x ∈ A F p) {a : V p}
    (ha : Pre F p (x+x') a) :
    ∃ z z', Pre F p x z ∧ Pre F p x' z' ∧ a = z + z' := by
  rcases ha with ha | ha | ha | ha
  · refine ⟨C.X x,a-C.X x,.inl (C.hx x hx),.inl ?_,by abel⟩
    rw [map_sub,ha,C.hx x hx,map_add,add_sub_cancel_left]
  · refine ⟨C.Z x,a-C.Z x,.inr (.inl (C.hz x hx)),.inr (.inl ?_),by abel⟩
    rw [map_sub,ha,C.hz x hx,map_add,add_sub_cancel_left]
  · refine ⟨C.T x,a-C.T x,.inr (.inr (.inl (C.ht x hx))),.inr (.inr (.inl ?_)),by abel⟩
    rw [map_sub,ha,C.ht x hx,map_add,add_sub_cancel_left]
  · refine ⟨C.Y x,a-C.Y x,.inr (.inr (.inr (C.hy x hx))),.inr (.inr (.inr ?_)),by abel⟩
    rw [map_sub,ha,C.hy x hx,map_add,add_sub_cancel_left]

theorem pair_add_left (hx : x ∈ A F p) (h : OddPair C x y v)
    (h' : OddPair C x' y v') : OddPair C (x+x') y (v+v') := by
  obtain ⟨hb,ha,hd,hs,he⟩ := h
  obtain ⟨hb',ha',hd',hs',he'⟩ := h'
  unfold beta at hb hb'
  unfold alpha at ha ha'
  unfold delta at hd hd'
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [beta,map_add,LinearMap.add_apply,hb,hb']
  · simp only [alpha,map_add,LinearMap.add_apply,ha,ha',neg_add]
  · simp only [delta,map_add,LinearMap.add_apply,hd,hd',add_zero]
  · intro a c h₁ h₂
    obtain ⟨z,z',hz,hz',rfl⟩ := pre_split C hx h₁
    obtain ⟨hb,he⟩ := hs z c hz h₂
    obtain ⟨hb',he'⟩ := hs' z' c hz' h₂
    constructor <;> rw [map_add (P p),LinearMap.add_apply] <;>
      simp only [hb,he,hb',he',add_zero]
  · rcases he with he | he
    · rcases he' with he' | he'
      · left; rw [map_add,map_add,he,he',add_zero]
      · exact .inr he'
    · exact .inr he

theorem pair_add_right (hy : y ∈ A F p) (h : OddPair C x y v)
    (h' : OddPair C x y' v') : OddPair C x (y+y') (v+v') := by
  obtain ⟨hb,ha,hd,hs,he⟩ := h
  obtain ⟨hb',ha',hd',hs',he'⟩ := h'
  unfold beta at hb hb'
  unfold alpha at ha ha'
  unfold delta at hd hd'
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [beta,map_add,hb,hb']
  · simp only [alpha,map_add,ha,ha',neg_add]
  · simp only [delta,map_add,hd,hd',add_zero]
  · intro a c h₁ h₂
    obtain ⟨z,z',hz,hz',rfl⟩ := pre_split C hy h₂
    obtain ⟨hb,he⟩ := hs a z h₁ hz
    obtain ⟨hb',he'⟩ := hs' a z' h₁ hz'
    constructor
    · rw [map_add (b F p),map_add (d F p),add_add_add_comm,map_add,hb,hb',add_zero]
    · rw [map_add (e F p),map_add (d F p),add_add_add_comm,map_add,he,he',add_zero]
  · rcases he with he | he
    · exact .inl he
    · rcases he' with he' | he'
      · exact .inl he'
      · right; rw [map_add,map_add,he,he',add_zero]

end Monsky.Assembly

import State
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
namespace Monsky.Assembly
open Ternary
variable {F : Arr} {p : ℕ}
@[simp] theorem pack0 (x y z : V p) : vectorBlock (pack x y z) 0 = x := by
  funext j; simp [vectorBlock,pack,blockIndex]
@[simp] theorem pack1 (x y z : V p) : vectorBlock (pack x y z) 1 = y := by
  funext j; simp [vectorBlock,pack,blockIndex]
@[simp] theorem pack2 (x y z : V p) : vectorBlock (pack x y z) 2 = z := by
  funext j; simp [vectorBlock,pack,blockIndex]
theorem blocks_ext {x y : V (3*p)} (h0 : vectorBlock x 0 = vectorBlock y 0)
    (h1 : vectorBlock x 1 = vectorBlock y 1) (h2 : vectorBlock x 2 = vectorBlock y 2) : x = y := by
  apply vectorBlock_injective
  funext r
  exact Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (fun i => nomatch i))) r
@[simp] theorem vb_zero (r : Fin 3) : vectorBlock (0 : V (3*p)) r = 0 := rfl
@[simp] theorem vb_add (x y : V (3*p)) (r : Fin 3) :
    vectorBlock (x+y) r = vectorBlock x r + vectorBlock y r := rfl
@[simp] theorem vb_sub (x y : V (3*p)) (r : Fin 3) :
    vectorBlock (x-y) r = vectorBlock x r - vectorBlock y r := rfl
@[simp] theorem vb_neg (x : V (3*p)) (r : Fin 3) :
    vectorBlock (-x) r = -vectorBlock x r := rfl
theorem ps (x y : V p) : P p x y = P p y x := reversePair_symm x y
theorem pb (x y : V (3*p)) : P (3*p) x y =
    P p (vectorBlock x 0) (vectorBlock y 2) + P p (vectorBlock x 1) (vectorBlock y 1) +
    P p (vectorBlock x 2) (vectorBlock y 0) := reversePair_blocks x y
theorem adjB (F : Arr) (x y : V p) : P p (b F p x) y = P p x (e F p y) :=
  (coefficient_adjoint F p x y).1
theorem adjU (F : Arr) (x y : V p) : P p (u F p x) y = P p x (w F p y) :=
  (coefficient_adjoint F p x y).2
theorem adjE (F : Arr) (x y : V p) : P p (e F p x) y = P p x (b F p y) := by
  rw [ps, ← adjB, ps]
theorem adjW (F : Arr) (x y : V p) : P p (w F p x) y = P p x (u F p y) := by
  rw [ps, ← adjU, ps]
variable (C : Common F p)
include C in
theorem adjD (x y : V p) : P p (d F p x) y = P p x (d F p y) :=
  coefficient_D_selfAdjoint F C.phase x y
theorem kb {x : V p} (h : x ∈ N F p) : b F p x = 0 := h
include C in
theorem kd {x : V p} (h : x ∈ N F p) : d F p x = 0 := by rwa [← LinearMap.mem_ker,C.kd]
include C in
theorem ke {x : V p} (h : x ∈ N F p) : e F p x = 0 := by rwa [← LinearMap.mem_ker,C.ke]
theorem step (nd : ND C) (x : V (3*p)) :
    x ∈ N F (3*p) ↔ vectorBlock x 2 = 0 ∧ vectorBlock x 1 ∈ A F p ∧
      vectorBlock x 0 + C.X (vectorBlock x 1) ∈ N F p :=
  (coefficient_kernel_step F C.tri C.pos C.recu C.phase C.kd C.ke C.sym C.X C.Y C.hx C.hy nd x).1
include C in
theorem b0 (x : V (3*p)) : vectorBlock (b F (3*p) x) 0 = b F p (vectorBlock x 0) + u F p (vectorBlock x 1) :=
  (coefficient_block_action F C.tri C.pos C.recu C.phase x).1.1
include C in
theorem b1 (x : V (3*p)) : vectorBlock (b F (3*p) x) 1 = d F p (vectorBlock x 1) + (b F p (vectorBlock x 2) + w F p (vectorBlock x 2)) :=
  (coefficient_block_action F C.tri C.pos C.recu C.phase x).1.2.1
include C in
theorem b2 (x : V (3*p)) : vectorBlock (b F (3*p) x) 2 = e F p (vectorBlock x 2) :=
  (coefficient_block_action F C.tri C.pos C.recu C.phase x).1.2.2
include C in
theorem d0 (x : V (3*p)) : vectorBlock (d F (3*p) x) 0 = -b F p (vectorBlock x 0) + (e F p (vectorBlock x 1) - u F p (vectorBlock x 1)) + d F p (vectorBlock x 2) :=
  (coefficient_block_action F C.tri C.pos C.recu C.phase x).2.1.1
include C in
theorem d1 (x : V (3*p)) : vectorBlock (d F (3*p) x) 1 = -d F p (vectorBlock x 1) + (b F p (vectorBlock x 2) - w F p (vectorBlock x 2)) :=
  (coefficient_block_action F C.tri C.pos C.recu C.phase x).2.1.2.1
include C in
theorem d2 (x : V (3*p)) : vectorBlock (d F (3*p) x) 2 = -e F p (vectorBlock x 2) :=
  (coefficient_block_action F C.tri C.pos C.recu C.phase x).2.1.2.2
include C in
theorem u0 (x : V (3*p)) : vectorBlock (u F (3*p) x) 0 = 0 :=
  (coefficient_block_action F C.tri C.pos C.recu C.phase x).2.2.1
include C in
theorem u1 (x : V (3*p)) : vectorBlock (u F (3*p) x) 1 = u F p (vectorBlock x 0) :=
  (coefficient_block_action F C.tri C.pos C.recu C.phase x).2.2.2.1
include C in
theorem u2 (x : V (3*p)) : vectorBlock (u F (3*p) x) 2 = d F p (vectorBlock x 0) + (b F p (vectorBlock x 1) + w F p (vectorBlock x 1)) + u F p (vectorBlock x 2) :=
  (coefficient_block_action F C.tri C.pos C.recu C.phase x).2.2.2.2
include C in
theorem e0 (x : V (3*p)) : vectorBlock (e F (3*p) x) 0 = b F p (vectorBlock x 0) + (e F p (vectorBlock x 1) + u F p (vectorBlock x 1)) :=
  (coefficient_E_block_action F C.tri C.pos C.recu C.phase x).1
include C in
theorem e1 (x : V (3*p)) : vectorBlock (e F (3*p) x) 1 = d F p (vectorBlock x 1) + w F p (vectorBlock x 2) :=
  (coefficient_E_block_action F C.tri C.pos C.recu C.phase x).2.1
include C in
theorem e2 (x : V (3*p)) : vectorBlock (e F (3*p) x) 2 = e F p (vectorBlock x 2) :=
  (coefficient_E_block_action F C.tri C.pos C.recu C.phase x).2.2
include C in
theorem wpack (x : V (3*p)) : w F (3*p) x =
    pack (w F p (vectorBlock x 0)) (e F p (vectorBlock x 0) + u F p (vectorBlock x 0))
      (d F p (vectorBlock x 0) + w F p (vectorBlock x 1)) := by
  apply sub_eq_zero.mp
  apply reversePair_nondegenerate
  intro y
  change P (3*p) (_ - _) y = 0
  rw [map_sub, LinearMap.sub_apply, adjW, pb, pb, u0 C, u1 C, u2 C]
  simp only [pack0,pack1,pack2,map_add,LinearMap.add_apply,map_zero,adjD C,adjE,adjU,adjW]
  abel
include C in
theorem w0 (x : V (3*p)) : vectorBlock (w F (3*p) x) 0 = w F p (vectorBlock x 0) := by rw [wpack C,pack0]
include C in
theorem w1 (x : V (3*p)) : vectorBlock (w F (3*p) x) 1 = e F p (vectorBlock x 0) + u F p (vectorBlock x 0) := by rw [wpack C,pack1]
include C in
theorem w2 (x : V (3*p)) : vectorBlock (w F (3*p) x) 2 = d F p (vectorBlock x 0) + w F p (vectorBlock x 1) := by rw [wpack C,pack2]
theorem old_mem (nd : ND C) {x : V p} (hx : x ∈ N F p) : old x ∈ N F (3*p) := by
  rw [step C nd]
  simp only [old, pack0,pack1,pack2,map_zero,add_zero]
  exact ⟨True.intro, mem_coefficientRadicalSubmodule.mp (Submodule.zero_mem _),hx⟩
theorem lift_mem (nd : ND C) {x : V p} (hx : x ∈ A F p) : lift C x ∈ N F (3*p) := by
  rw [step C nd]
  simp [lift,hx]
theorem decomp (nd : ND C) {z : V (3*p)} (hz : z ∈ N F (3*p)) :
    ∃ x ∈ N F p, ∃ y ∈ A F p, z = old x + lift C y := by
  obtain ⟨h2,h1,h0⟩ := (step C nd z).mp hz
  refine ⟨_,h0,_,h1,?_⟩
  apply blocks_ext <;> simp [old,lift,h2]
theorem old_rad (nd : ND C) {x : V p} (hx : x ∈ N F p) : old x ∈ A F (3*p) := by
  refine ⟨old_mem C nd hx, fun y hy => ?_⟩
  obtain ⟨_,hm,_⟩ := (step C nd y).mp hy
  change Q F (3*p) (old x) y = 0
  unfold Q
  rw [pb,u0 C,u1 C,u2 C]
  simp only [old,pack0,pack1,pack2,kd C hx,map_zero,LinearMap.zero_apply,add_zero,zero_add]
  exact (C.sym _ hx _ hm.1).trans (hm.2 _ hx)
theorem Qlift {x y : V p} (hx : x ∈ A F p) (hy : y ∈ A F p) :
    Q F (3*p) (lift C x) (lift C y) = gamma C x y := by
  unfold Q gamma
  rw [pb,u0 C,u1 C,u2 C]
  simp only [lift,pack0,pack1,pack2,kb hx.1,map_zero,LinearMap.zero_apply,add_zero,zero_add,
    map_neg,LinearMap.neg_apply,map_add,LinearMap.add_apply,adjD C,adjU]
  abel
end Monsky.Assembly

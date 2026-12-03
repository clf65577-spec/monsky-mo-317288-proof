import Flags
namespace Monsky.Assembly
open Ternary
variable {F : Arr} {p l : ℕ} {C : Common F p} {C' : Common F (3*p)}
structure Even (C : Common F p) (C' : Common F (3*p)) (l : ℕ) : Prop where
  prev : Odd C l
  rad : ∀ z ∈ A F (3*p), ∃ x ∈ N F p, z = old x
  same : ∀ x ∈ A F (3*p), ∀ y ∈ A F (3*p),
    alpha C' x y = beta C' x y ∧ delta C' x y = beta C' x y ∧ Supp F (3*p) x y
  pair : Reads F p l (fun x y => beta C' (old x) (old y))
  g0 : ∀ x ∈ A F (3*p), ∀ y ∈ A F (3*p), bigG C' x y = 0
  h0 : ∀ x ∈ A F (3*p), ∀ y ∈ N F (3*p), bigH C' x y = 0
  gg : ∀ i x y, Flag F p l i x → Flag F p l i.rev y →
    bigG C' (lift C x) (old y) = -(atC x (deg l i)*atC y (deg l i.rev))
  hh : Reads F p l (fun x y => bigH C' (lift C x) (lift C y))
@[simp] theorem old_zero : old (0 : V p) = 0 := by apply blocks_ext <;> simp [old]
@[simp] theorem lift_zero (C : Common F p) : lift C 0 = 0 := by apply blocks_ext <;> simp [lift]
theorem betaSym (C : Common F p) {x y : V p} (hx : x ∈ A F p) (hy : y ∈ A F p) :
    beta C x y = beta C y x := by
  unfold beta
  rw [← C.hy _ hy, ← adjD C, C.hy _ hx, ps]
theorem Even.nd (he : Even C C' l) : ND C' := by
  intro z hz hv
  obtain ⟨x,hx,rfl⟩ := he.rad _ hz
  have h0 := he.prev.nonzero he.pair hx (fun y hy => hv _ (old_rad C he.prev.nd hy))
  rw [h0,old_zero]
theorem Even.gamma0 (he : Even C C' l) {x y : V (3*p)} (hx : x ∈ A F (3*p)) (hy : y ∈ A F (3*p)) :
    gamma C' x y = 0 := by
  obtain ⟨ha,hd,hs⟩ := he.same _ hx _ hy
  obtain ⟨ha',_,hs'⟩ := he.same _ hy _ hx
  rw [gamma_rule C' hx hy hs hs',ha,hd,ha', betaSym C' hy hx]
  have hz : (3 : K) = 0 := by decide
  linear_combination (beta C' x y)*hz
theorem liftOldQ (C : Common F p) {x y : V p} (hx : x ∈ A F p) (hy : y ∈ N F p) :
    Q F (3*p) (lift C x) (old y) = 0 := by
  unfold Q
  rw [pb,u2 C]
  simp only [old,lift,pack0,pack1,pack2,map_zero,add_zero,zero_add,kb hx.1,
    map_add,LinearMap.add_apply,adjD C,kd C hy,adjW,ps x]
  exact (C.sym _ hy _ hx.1).trans (hx.2 _ hy)
theorem Even.radNext (he : Even C C' l) (x : V (3*(3*p))) (hx : x ∈ N F (3*(3*p))) :
    x ∈ A F (3*(3*p)) := by
  refine ⟨hx, fun y hy => ?_⟩
  obtain ⟨a,ha,b₁,hb,rfl⟩ := decomp C' he.nd hx
  obtain ⟨c,hc,f,hf,rfl⟩ := decomp C' he.nd hy
  have h1 := (old_rad C' he.nd ha).2 _ hy
  have h2 := liftOldQ C' hb hc
  have h3 := (Qlift C' hb hf).trans (he.gamma0 hb hf)
  change Q _ _ _ _ = 0 at h1 ⊢
  unfold Q at h1 h2 h3 ⊢
  rw [map_add (u _ _),map_add (P _),LinearMap.add_apply,h1,map_add,h2,h3,add_zero,add_zero]
end Monsky.Assembly

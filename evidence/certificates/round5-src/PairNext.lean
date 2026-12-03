import Central
import Cross
import Cuts
import AddPairs

namespace Monsky.Assembly
open Ternary DigitOrder
variable {F : Arr} {p l : ℕ} {C : Common F p} {C' : Common F (3*p)}
private theorem expandOld (x y : V p) : old (x+y) = old x + old y := by
  apply blocks_ext <;> simp [old]
private theorem part0 (nd : ND C) {x : V (3*p)} (hx : x ∈ N F (3*p))
    {m : ℕ} (hm : m<p) (hc : cut x m) :
    ∃ a ∈ N F p, cut a m ∧ atC x m = atC a m ∧ x = old a := by
  obtain ⟨_,_,ha⟩ := (step C nd x).mp hx
  obtain ⟨hh,h1,h2⟩ := (cut0 x hm).mp hc
  rw [h1,map_zero,add_zero] at ha
  refine ⟨_,ha,hh,atC0 x hm,?_⟩
  apply blocks_ext <;> simp [old,h1,h2]
private theorem part1 (nd : ND C) {x : V (3*p)} (hx : x ∈ N F (3*p))
    {m : ℕ} (hm : m<p) (hc : cut x (p+m)) :
    ∃ a ∈ N F p, ∃ z ∈ A F p, cut z m ∧ atC x (p+m) = atC z m ∧ x = old a + lift C z := by
  obtain ⟨h2,hz,ha⟩ := (step C nd x).mp hx
  refine ⟨_,ha,_,hz,((cut1 x hm).mp hc).1,atC1 x hm,?_⟩
  apply blocks_ext <;> simp [old,lift,h2]

variable (he : Even C C' l) (C'' : Common F (3*(3*p)))
include he
private theorem smallDeg (i : Idx l) : deg l i < p := he.prev.size.symm ▸ degree_bound l i
private theorem outerNext (i : Idx l) (x y : V (3*(3*p)))
    (hx : x ∈ N F (3*(3*p))) (hy : y ∈ N F (3*(3*p)))
    (cx : cut x (deg l i)) (cy : cut y (3*p + deg l i.rev)) :
    OddPair C'' x y (atC x (deg l i)*atC y (3*p + deg l i.rev)) ∧
    OddPair C'' y x (atC y (3*p + deg l i.rev)*atC x (deg l i)) := by
  have hi := smallDeg he i
  have hj := smallDeg he i.rev
  obtain ⟨a,ha,ca,ea,xa⟩ := part0 he.nd hx (by omega) cx
  obtain ⟨f,hf,cf,ef,af⟩ := part0 he.prev.nd ha hi ca
  obtain ⟨t,ht,z,hz,cz,ez,yz⟩ := part1 he.nd hy (by omega) cy
  obtain ⟨g,hg,cg,eg,zg⟩ := part0 he.prev.nd hz.1 hj cz
  rw [ea,ef,ez,eg,xa,af,yz,zg]
  obtain ⟨h1,h2⟩ := cross_pair he.prev he C'' (i := i) ⟨hf,cf⟩ ⟨hg,cg⟩
  obtain ⟨s,t'⟩ := oldNull he C'' (old_rad C he.prev.nd hf) ht
  have r := old_rad C' he.nd ht
  constructor
  · simpa only [zero_add] using pair_add_right r s h1
  · rw [mul_comm (atC g _) (atC f _)]
    simpa only [zero_add] using pair_add_left r t' h2
private theorem middleNext (i : Idx l) (x y : V (3*(3*p)))
    (hx : x ∈ N F (3*(3*p))) (hy : y ∈ N F (3*(3*p)))
    (cx : cut x (p+deg l i)) (cy : cut y (p + deg l i.rev)) :
    OddPair C'' x y (atC x (p+deg l i)*atC y (p + deg l i.rev)) := by
  have hi := smallDeg he i
  have hj := smallDeg he i.rev
  obtain ⟨a,ha,ca,ea,xa⟩ := part0 he.nd hx (by omega) cx
  obtain ⟨r,hr,f,hf,cf,ef,af⟩ := part1 he.prev.nd ha hi ca
  obtain ⟨t,ht,ct,et,yt⟩ := part0 he.nd hy (by omega) cy
  obtain ⟨s,hs,g,hg,cg,eg,tg⟩ := part1 he.prev.nd ht hj ct
  rw [ea,ef,et,eg,xa,af,yt,expandOld]
  have h1 := (oldNull he C'' (old_rad C he.prev.nd hr) ht).1
  have h2 := (oldNull he C'' (old_rad C he.prev.nd hs) (lift_mem C he.prev.nd hf)).2
  have h3 := center he C'' (i := i) ⟨hf.1,cf⟩ ⟨hg.1,cg⟩
  have rr := old_rad C' he.nd (old_mem C he.prev.nd hr)
  have ss := old_rad C' he.nd (old_mem C he.prev.nd hs)
  have h4 := pair_add_right ss h2 h3
  rw [zero_add,← expandOld,← tg] at h4
  simpa only [zero_add] using pair_add_left rr h1 h4

theorem pairNext (i : Idx (l+1)) (x y : V (3*(3*p)))
    (hx : Flag F (3*(3*p)) (l+1) i x) (hy : Flag F (3*(3*p)) (l+1) i.rev y) :
    OddPair C'' x y (atC x (deg (l+1) i)*atC y (deg (l+1) i.rev)) := by
  obtain ⟨hx,cx⟩ := hx
  obtain ⟨hy,cy⟩ := hy
  have hp := he.prev.size
  have h9 : 9*9^l = 3*p := by omega
  have id (j : Idx (l+1)) : deg (l+1) j = offset (top l j)*9^l+deg l (low l j) := rfl
  rw [id] at cx cy
  rw [id i,id i.rev,top_rev,low_rev]
  rw [top_rev,low_rev] at cy
  generalize top l i = z at cx cy ⊢
  fin_cases z
  · simp [offset,h9] at cx cy ⊢
    exact (outerNext he C'' _ x y hx hy cx cy).1
  · simp [offset,←hp] at cx cy ⊢
    exact middleNext he C'' _ x y hx hy cx cy
  · simp [offset,h9] at cx cy ⊢
    simpa only [Fin.rev_rev] using
      (outerNext he C'' (low l i).rev y x hy hx cy (by simpa only [Fin.rev_rev] using cx)).2
end Monsky.Assembly
#print axioms Monsky.Assembly.pairNext

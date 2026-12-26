import ScaleCeiling

/-!
The reverse lexicographic condition holds already for physical
row paths, before any choice of names for them.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Canonical Expansion
variable {front : List Nat} {last : Nat} {p : Preparation front last}
  {a : Row} {i j k q : Nat}
local notation "I" => Frame.ofMountain p.initial
local notation "R" => Frame.ofMountain p.reduced

theorem down_sorted (pos : 1 < last) (g : RootGeometry p)
    (o : Sorted (I) k) : Sorted (R) k := by
  have z := p.root_before_last
  have w := Cut.share p
  have f := Cut.n p
  have n := Cut.l p
  intro i0 j0 ij
  refine extend_sorted f n w o p.reduced_size_eq ?_ ij
  intro i l r a t u e b
  have fail := mt (shared_walk f n w l).mp b
  rcases lt_or_ge p.root.column i with high|low
  · rcases lt_or_ge r p.root.column with h|h
    · by_cases v : SmallRow k p.lastTop.row
      · by_cases s : Walk (I) p.lastTop.row p.root.column i
        · refine ⟨_,_,h,high,v,(shared_walk f n w l).mp s,?_⟩
          exact fun y => lt_irrefl _ (Cut.right_below pos g le_rfl y)
        obtain ⟨j,α,bj,ji,y,r',n'⟩ := o l high v (Cut.edge g).walk s
        exact ⟨j,α,h.trans bj,ji,y,(shared_walk f n w l).mp r',
          fun t' => n' ((Cut.lower_walk pos g (Cut.right_below pos g bj.le t')).mp t')⟩
      have low' : ∀ {a}, SmallRow k a → a < p.lastTop.row :=
        fun m => lt_of_not_ge (fun r => v (m.mono r))
      obtain ⟨j,α,bj,ji,y,r',n'⟩ := o l t u ((Cut.lower_walk pos g (low' u)).mp e) fail
      exact ⟨j,α,bj,ji,y,(shared_walk f n w l).mp r',mt (Cut.lower_walk pos g (low' y)).mp n'⟩
    · obtain ⟨j,α,bj,ji,y,r',n'⟩ := o l t u
        ((Cut.lower_walk pos g (Cut.right_below pos g h e)).mp e) fail
      exact ⟨j,α,bj,ji,y,(shared_walk f n w l).mp r',
        fun t' => n' ((Cut.lower_walk pos g (Cut.right_below pos g (h.trans bj.le) t')).mp t')⟩
  · have d := t.trans_le low
    have r0 := (Cut.walks_left pos g d).mp e
    rcases low.eq_or_lt with rfl|lt
    · exact (fail r0).elim
    obtain ⟨j,b,v,y,e,w1,w2⟩ := o lt t u r0 fail
    exact ⟨j,b,v,y,e,(shared_walk f n w l).mp w1,mt (Cut.walks_left pos g (y.trans lt)).mp w2⟩


section
open Canonical
variable {A B : Mountain} {a b : Row} {k q i j t m : Nat}
local notation "F" => Frame.ofMountain A
local notation "G" => Frame.ofMountain B
variable {front w : List Nat} {last : Nat}
variable {d : Nat}

theorem arbitrary (h : build front = .ok A)
    (o : Sorted (F) d)
    (r : 0 < front.length) (k : Nat) :
    ∃ m, k ≤ m ∧ ∃ B : Mountain, ∃ _f : build (front ++ [m]) = .ok B,
      Sorted (Frame.ofMountain B) d := by
  let n := build_normal_of_success h
  have a : (F).width = front.length := build_size h
  let i : Fin (F).width := ⟨front.length-1,by omega⟩
  let m := ((d+1) * (F).length i + 1) * (F).value (bottom n i) + k + 1
  have pos : 0 < m := Nat.zero_lt_succ _
  obtain ⟨C,f,_,_⟩ := build_total (legal_add (build_success_legal h) r pos)
  refine ⟨m,by unfold m; omega,C,f,?_⟩
  let H := Frame.ofMountain C
  let z := build_normal_of_success f
  have b : H.width = front.length + 1 := by
    change C.size = _
    simp [build_size f]
  let x : Fin H.width := ⟨front.length-1,by omega⟩
  let y : Fin H.width := ⟨front.length,by omega⟩
  have sh := initial_shared h f
  have c : i.val = x.val := rfl
  have d0 : i.val < front.length := Nat.sub_lt r Nat.zero_lt_one
  have ne : x.val + 1 = y.val := Nat.sub_add_cancel r
  have bound :
      (fuel d (bottom z x) (bottom z y) + 1) * H.value (bottom z x) <
        H.value (bottom z y) := by
    have t : fuel d (bottom z x) (bottom z y) ≤ (d+1) * (F).length i := by
      unfold fuel
      rw [length_eq sh c d0]
      exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    rw [bottom_num f z (x:=y) rfl,← shared_num sh n z c d0]
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_right t 1))
    unfold m
    omega
  obtain ⟨a',g,p⟩ := large_leg z (show Real (bottom z y) from Nat.zero_lt_one)
    (bottom_Q f z ne) bound
  intro i j ij
  refine extend_sorted n z sh o b ?_ ij
  exact high_suffix z p g ne (fun i l => pre_sorted n z sh o l d0)

theorem descend (f : build (front ++ [last]) = .ok A)
    (s : Sorted (F) d)
    (w : build (front ++ [k]) = .ok B) (e : k ≤ last) :
    Sorted (G) d := by
  intro i j ij r b u v y z
  induction last using Nat.strongRecOn generalizing A with
  | ind last ih =>
    rcases lt_or_eq_of_le e with lt|rfl
    · have pos := last_pos (build_success_legal w)
      have high : 1 < last := by omega
      obtain ⟨p⟩ := prepare_word (build_success_legal f) high
      have eq := Except.ok.inj (f.symm.trans p.initial_build)
      subst A
      refine ih (last-1) (by omega) p.reduced_build ?_ (by omega)
      obtain ⟨g⟩ := p.root_geometry high
      exact fun {_ _} l => down_sorted high g s l
    have eq := Except.ok.inj (f.symm.trans w)
    subst A
    exact s ij u v y z

theorem thin {H : Frame} (w : H.width ≤ 1) : Sorted H d := by
  rintro i j l r a t s ⟨_,v,_,rfl,_⟩
  omega

theorem sorted (h : build w = .ok A) : Sorted (F) d := by
  induction w using List.reverseRecOn generalizing A with
  | nil =>
    apply thin
    change A.size ≤ 1
    simp [build_size h]
  | append_singleton u v ih =>
    by_cases hs : 0 < u.length
    · obtain ⟨B,f⟩ := (build_succeeds_iff_legal u).mpr (build_success_legal h).front
      obtain ⟨m,ge,C,g,o⟩ := arbitrary (d:=d) f (ih f) hs v
      intro l r a t s x y
      exact descend g o h ge l t s x y
    apply thin
    change A.size ≤ 1
    rw [build_size h,List.length_append,List.length_singleton]
    omega

end


def Disciplined (F : Frame) : Prop :=
  ∀ {i j}, i < j → ∀ {r a}, r < i → Walk F a r j → ¬ Walk F a r i →
    ∃ s b, r < s ∧ s < i ∧ Walk F b s i ∧ ¬ Walk F b s j

theorem disciplined {A : Mountain} {w : List Nat} (h : build w = .ok A) :
    Disciplined (Frame.ofMountain A) := by
  intro i j ij r a ri w f
  have s : SmallRow (Row.jump a 0) a := by
    intro i hi
    exact (Row.jump_le_iff.mp (le_refl (Row.jump a 0)) i hi.le).trans (Row.coeff_zero _)
  obtain ⟨v,b,t,l,_,e,n⟩ := sorted h ij ri s w f
  exact ⟨v,b,t,l,e,n⟩

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.disciplined

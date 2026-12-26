import ScalePeak

/-!
The native preparation sets the rightmost maximal bit, and the
entire physical decrement is exactly the abstract seam.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000


open Expansion
section
variable {F : Frame} {a : Row} {h : Addr} {i j : ℕ}

def At (F : Frame) (i : ℕ) (a : Row) (h : Addr) : Prop :=
  ∃ x : Fin F.width, x.val = i ∧ Event F x a h

theorem At.path (m : At F i a h) (p : Walk F a i j) : Marked F h i j := by
  obtain ⟨x,rfl,t⟩ := m
  obtain ⟨r,y,f,g,k⟩ := p
  rw [Fin.ext f] at k
  exact ⟨_,_,_,rfl,g,t,k⟩

theorem At.follow (m : At F i a h) (p : Walk F a i j) : At F j a h := by
  obtain ⟨x,rfl,t⟩ := m
  obtain ⟨r,y,f,g,k⟩ := p
  rw [Fin.ext f] at k
  exact ⟨_,g,.inr (t.travel k)⟩

theorem At.lt (s : At F i a h) (n : F.Normal) (o : Disciplined F)
    {b : Row} {g : Addr} (v : At F i b g) : a < b ↔ h < g := by
  obtain ⟨x,rfl,t⟩ := s
  obtain ⟨z,d,w⟩ := v
  rw [Fin.ext d] at w
  exact t.lt n o w

theorem Marked.at_walk (s : Marked F h i j) :
    ∃ a, At F i a h ∧ Walk F a i j := by
  obtain ⟨x,y,a,rfl,rfl,t,w⟩ := s
  exact ⟨a,⟨x,rfl,t⟩,walk_iff.mpr w⟩

open Canonical in
theorem At.shared {A B : Mountain} {m : ℕ}
    (s : Shared A B m) (n : (Frame.ofMountain A).Normal) (g : (Frame.ofMountain B).Normal)
    (l : i < m) (c : i < B.size) (e : At (Frame.ofMountain A) i a h) :
    At (Frame.ofMountain B) i a h := by
  obtain ⟨x,rfl,t⟩ := e
  let z : Fin (Frame.ofMountain B).width := ⟨_,c⟩
  exact ⟨z,rfl,t.shared n g s l rfl⟩
end

open Canonical Expansion
variable {front : List Nat} {last : Nat} {p : Preparation front last}
  {a : Row} {i j k q : Nat}
local notation "I" => Frame.ofMountain p.initial
local notation "R" => Frame.ofMountain p.reduced
variable {h g : Addr}
local notation "T" => ofBuild p.initial_build
local notation "S" => ofBuild p.reduced_build
namespace Seam
open Low.Cut

theorem highest (r : RootGeometry p) :
    ∃ h, At (I) p.root.column p.lastTop.row h ∧
      (T).Peak front.length h p.root.column := by
  obtain ⟨h,e⟩ := event_exists (n p) ((top_leg r).ready (n p)).1
  have t : At (I) p.root.column p.lastTop.row h := ⟨_,root_col r,e⟩
  have b := t.follow (edge r).walk
  refine ⟨h,t,t.path (edge r).walk,?_⟩
  intro g i f
  obtain ⟨a,s,v⟩ := Marked.at_walk f
  have y := s.follow v
  have o : Disciplined (I) := disciplined p.initial_build
  have l := initial_bounded r v
  refine ⟨le_of_not_gt fun z => l.not_gt ((b.lt (n p) o y).mpr z),?_⟩
  intro eq
  have ae : a = p.lastTop.row := l.eq_of_not_lt fun z => eq.not_lt ((y.lt (n p) o b).mp z)
  exact at_height r (ae ▸ v)

theorem original (r : RootGeometry p) (e : (T).Peak front.length h p.root.column) :
    At (I) p.root.column p.lastTop.row h := by
  obtain ⟨g,y,t⟩ := highest r
  exact (t.unique e).1 ▸ y

theorem right (pos : 1 < last) (r : RootGeometry p)
    (e : (T).Peak front.length h p.root.column) (y : p.root.column ≤ i) :
    Marked (R) g i front.length ↔ Marked (I) g i front.length ∧ g < h := by
  have f := (original r e).follow (edge r).walk
  have o : Disciplined (I) := disciplined p.initial_build
  constructor
  · intro b
    obtain ⟨a,z,v⟩ := b.at_walk
    have l' := v.lt (l p)
    have c : i < p.initial.size := by rw [build_size p.initial_build]; simp; omega
    have u := z.shared (shared_symm (share p)) (l p) (n p) l' c
    have s := right_below pos r y v
    have a' := (lower_walk pos r s).mp v
    exact ⟨u.path a', ((u.follow a').lt (n p) o f).mp s⟩
  rintro ⟨b,t⟩
  obtain ⟨a,z,v⟩ := b.at_walk
  have l' := v.lt (n p)
  have c : i < p.reduced.size := by rw [p.reduced_size_eq]; omega
  have u := z.shared (share p) (n p) (l p) l' c
  have s := ((z.follow v).lt (n p) o f).mpr t
  exact u.path ((lower_walk pos r s).mpr v)

theorem actual (pos : 1 < last) (r : RootGeometry p)
    (e : (T).Peak front.length h p.root.column) : (S) = e.down := by
  refine Table.column_ext ((shared_table _ _ (shared_symm (share p))).trans e.down_same.symm)
    p.reduced_size_eq e.down_n ?_
  intro g i
  rcases lt_or_ge i p.root.column with t|t
  · rw [e.left_iff t]
    have u := t.trans p.root_before_last
    exact ⟨fun v => Marked.move v (l p) (n p) (shared_symm (share p)) u
        (fun _ => (walks_left pos r t).mp),
      fun v => Marked.move v (n p) (l p) (share p) u
        (fun _ => (walks_left pos r t).mpr)⟩
  rw [e.right_iff t]
  exact right pos r e t

theorem exists_peak (pos : 1 < last) :
    ∃ h, ∃ e : (T).Peak front.length h p.root.column, (S) = e.down := by
  obtain ⟨r⟩ := p.root_geometry pos
  obtain ⟨h,_,e⟩ := highest r
  exact ⟨h,e,actual pos r e⟩

end Seam

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Seam.exists_peak

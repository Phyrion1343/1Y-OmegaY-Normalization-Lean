import ScaleGapOrigin

/-!
Strict control of every new reference in the last common group throughout a mixed expansion.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
open OneY.Normalization (push pull push_strict pull_push)
variable {d e : Nat} {f g : ℕ → ℕ}
namespace Scene
variable {P Q R : Scene d e}

theorem Mapped.base (t : Mapped P Q f) : Span P.S Q.S f P.m := by
  have h := t.left.packed.restrict t.left.size
  exact (h.source P.leftS.symm).target Q.leftS (fun j l => (h.strict l).trans_eq t.at_m)

def Used (P : Scene d e) (k : Addr) := ∃ j, P.S k P.a j

structure Tracks (P Q : Scene d e) (f : ℕ → ℕ) : Prop where
  along : ∀ {k}, Used Q k → ∃ h, Used P h ∧ k ≤ h.map f
  gap : ∀ {k i}, Group f P.a i → Q.S k i (f P.a) → ∃ h, Used P h ∧ k < h.map f

theorem Tracks.id {P Q : Scene d e}
    (t : ∀ {k}, Used Q k → Used P k) : Tracks P Q id := by
  constructor
  · rintro k ⟨j,l⟩
    exact ⟨k,t ⟨j,l⟩,(Addr.fixed (valid l) (f:=_root_.id) (fun _ _ => rfl)).ge⟩
  intro k i h l
  exact (h.low (lt l)).ne rfl |>.elim

theorem Here.along (t : Here P Q) (eq : Q.a = P.a)
    {k : Addr} (b : Used Q k) : Used P k := by
  obtain ⟨j,b⟩ := b
  rw [eq] at b
  cases t with
  | shorter _ _ h => rw [h] at b; exact ⟨j,b.2⟩
  | seam _ _ p h => rw [h] at b; exact pull_witness p b
  | kept _ l p s move =>
    rcases move with ⟨v,g⟩|⟨v,g,w⟩
    · exact g.witness v b
    · exact copied_witness p s (Nat.le_of_lt_succ v) l g w b

theorem Move.tracks (t : Move P Q f) : Tracks P Q f := by
  cases t with
  | here eq _ _ mov => exact .id (mov.along eq)
  | @there x K y w l p v eq h _ _ c =>
    let f := twice y (x-y) P.m d
    have lin : Linear f P.a := linear_twice l v
    obtain ⟨V,b,a,_⟩ := c
    constructor
    · rintro k ⟨j,t⟩
      rw [eq] at t
      have z : f P.a < j := lt t
      have ej := lin.back z.le
      rw [← ej] at t z
      obtain ⟨_,u,r,n⟩ := (h.rel (h.mono.lt_iff_lt.mp z) (Group.last h.mono _)).mp t
      exact ⟨u,⟨_,r⟩,n⟩
    · intro k i u z
      obtain ⟨ay,_,_,r,e⟩ := copied_gap b a z u
      exact ⟨K,⟨x,by rw [ay];exact p.bit⟩,e.trans_lt (Addr.strict h.mono r)⟩

theorem Tracks.comp (b : Mapped P Q f) (c : Mapped Q R g)
    (t : Tracks P Q f) (u : Tracks Q R g) : Tracks P R (g ∘ f) := by
  have s := c.base.strict
  constructor
  · intro k z
    obtain ⟨a,w,e⟩ := u.along z
    obtain ⟨h,r,v⟩ := t.along w
    exact ⟨h,r,by rw [← Addr.map_map];exact e.trans ((Addr.strict s).monotone v)⟩
  intro k i a z
  obtain ⟨j,o,y⟩ := a.factor s
  change R.S k i (g (f P.a)) at z
  rcases o.cap.eq_or_lt with rfl|l
  · rw [b.at_a] at y z
    obtain ⟨v,w,e⟩ := u.gap y z
    obtain ⟨h,r,l⟩ := t.along w
    exact ⟨h,r,by rw [← Addr.map_map];exact e.trans_le ((Addr.strict s).monotone l)⟩
  obtain ⟨_,v,w,e⟩ := c.base.back (by rw [b.at_a];exact Nat.lt_succ_self _) l y z
  obtain ⟨h,r,l⟩ := t.gap o w
  exact ⟨h,r,by rw [← Addr.map_map];exact e.trans_lt (Addr.strict s l)⟩

theorem Walk.tracks (h : Walk P Q f) : Tracks P Q f := by
  induction h with
  | refl => exact .id (fun t => t)
  | step b c ih => exact ih.comp b.maps c.maps c.tracks

theorem Walk.within (h : Walk P Q f) {X B : Table} {n : Nat}
    (top : ∀ {k}, Used P k → X k P.a (P.a+n))
    (s : Same B Q.S Q.m) : Within X B f P.a n := by
  intro k i a z
  obtain ⟨u,b,c⟩ := h.tracks.gap a ((s (by rw [h.maps.at_a];exact Nat.lt_succ_self _)).mp z)
  exact ⟨u,top b,c.le⟩

end Scene
end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Scene.Walk.tracks

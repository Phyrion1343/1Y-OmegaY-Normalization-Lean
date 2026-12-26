import Scene
import GapOrigin
import Frame

/-! # Origin and strict ceiling of the rows used by a suffix -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {d e : Nat} {f g : Stretch}

namespace Scene

variable {P Q R : Scene d e}

theorem Mapped.base (t : Mapped P Q f) : Packed P.S Q.S f P.m := by
  have h := t.left.packed.restrict t.left.size
  exact (h.congr P.leftS).same Q.leftS (fun j l => t.at_m ▸ f.strict l)

def Used (P : Scene d e) (k q : Nat) := ∃ j, P.S k q P.a j
def Below (P : Scene d e) (k q : Nat) :=
  ∃ K r, Used P K r ∧ (k < K ∨ k = K ∧ q < r)

/-- A reference in the new group comes from a reference in the old
suffix. When its row root is an image, the old suffix even visited
a strictly higher row at the same anchor. -/
structure Tracks (P Q : Scene d e) (f : Stretch) : Prop where
  along : ∀ {k q}, Used Q k q → Used P k (f.dn q)
  gap : ∀ {k q i}, f.dn i = P.a → i < f P.a → Q.S k q i (f P.a) → Used P k (f.dn q)
  strict : ∀ {k q i}, f.dn i = P.a → i < f P.a → Q.S k (f q) i (f P.a) → Below P k q

theorem Tracks.id {P Q : Scene d e}
    (t : ∀ {k q}, Used Q k q → Used P k q) : Tracks P Q Stretch.one :=
  ⟨t,fun u l _ => False.elim (Nat.ne_of_lt l u),
     fun u l _ => False.elim (Nat.ne_of_lt l u)⟩

theorem Here.along (t : Here P Q) (eq : Q.a = P.a)
    {k q : Nat} (b : Used Q k q) : Used P k q := by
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
  | @there x K r y w l p v eq h _ _ c =>
    let f := twice y (x-y) P.m d
    have lin : f.Linear P.a := linear_twice l v
    obtain ⟨V,b,a,_⟩ := c
    constructor
    · rintro k q ⟨j,t⟩
      rw [eq] at t
      have u : f P.a < j := lt t
      have ej := (lin.back (Nat.le_of_lt u)).1
      rw [← ej] at t
      have z := ((h.rel (f.follows u)).mp t).2
      rw [f.project] at z
      exact ⟨_,z⟩
    · intro k q i u _ z
      obtain ⟨ay,a'⟩ := copied_gap b a z u
      unfold Used
      rw [ay]
      exact pull_witness p a'
    · intro k q i u _ z
      obtain ⟨ay,a'⟩ := copied_gap b a z u
      rw [f.project] at a'
      obtain ⟨bb,c'⟩ := (p.right_iff (Nat.le_refl _)).mp a'
      refine ⟨K,r,⟨x,by rw [ay];exact p.bit⟩,?_⟩
      rcases Nat.eq_or_lt_of_le (p.high bb).1 with k'|k'
      · exact .inr ⟨k',Nat.lt_of_le_of_ne ((p.high bb).2.1 k') (fun e => c' ⟨rfl,k',e⟩)⟩
      · exact .inl k'

theorem Tracks.comp (b : Mapped P Q f) (c : Mapped Q R g)
    (t : Tracks P Q f) (u : Tracks Q R g) : Tracks P R (g.comp f) := by
  refine ⟨fun z => t.along (u.along z),?_,?_⟩
  · intro k q i a l z
    change i < g (f P.a) at l
    change R.S k q i (g (f P.a)) at z
    rw [b.at_a] at l z
    rcases Nat.eq_or_lt_of_le (g.adj.mpr (Nat.le_of_lt l)) with h|h
    · exact t.along (u.gap h l z)
    · rw [← b.at_a] at h
      exact t.gap a h (by rw [b.at_a]; exact c.base.under z (Nat.lt_succ_self _) (b.at_a ▸ h))
  · intro k q i a l z
    change i < g (f P.a) at l
    change R.S k (g (f q)) i (g (f P.a)) at z
    rw [b.at_a] at l z
    rcases Nat.eq_or_lt_of_le (g.adj.mpr (Nat.le_of_lt l)) with h|h
    · obtain ⟨K,r,w,s⟩ := u.strict h l z
      exact ⟨K,f.dn r,t.along w,s.imp (fun z => z) (fun e => ⟨e.1,f.follows e.2⟩)⟩
    · have v := c.base.under z (Nat.lt_succ_self _) h
      rw [g.project,← b.at_a] at v
      rw [← b.at_a] at h
      exact t.strict a h v

theorem Walk.tracks (h : Walk P Q f) : Tracks P Q f := by
  induction h with
  | refl => exact .id (fun t => t)
  | step b c ih => exact ih.comp b.maps c.maps c.tracks

theorem Walk.within (h : Walk P Q f) {X B : Table} {n : Nat}
    (top : ∀ {k q}, Used P k q → X k q P.a (P.a+n))
    (s : Same B Q.S Q.m) : Within X B f P.a n := by
  intro k q i a l z
  exact top (h.tracks.gap a l ((s (by rw [h.maps.at_a];exact Nat.lt_succ_self _)).mp z))

end Scene

end OneY.Normalization.Table

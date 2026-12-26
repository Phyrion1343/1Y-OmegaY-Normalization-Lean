import Tracks
import Cap

/-! # Row ceilings survive an arbitrary walk -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {r K c d e : Nat} {f g : Stretch}

theorem Cap.past {S T B : Table} {m : Nat} (h : Cap S r K c)
    (w : Rebase S T f m) (a : Cap B r K c) (s : Same T B (f m))
    (l : c ≤ m) (z : ∀ i, i < c → f i = i) : Cap T r K c := by
  refine ⟨h.valid,?_⟩
  intro k q i j jc ri ic b
  rcases Nat.lt_or_ge j (f m) with u|u
  · exact a.check jc ri ic ((s u).mp b)
  have t := (w.linear.back u).1
  rw [← t] at b u
  rw [← z i ic] at b
  have b' := ((w.rel (f.reflects u)).mp b).2
  rw [f.project] at b'
  exact h.check (Nat.le_trans l (f.reflects u)) ri ic b'

theorem Clear.comp {A B : Table} {n : Nat} (h : Clear A f K r)
    (z : Clear B g K (f r)) (b : Packed A B g n) (l : f r < n) :
    Clear B (g.comp f) K r := by
  intro i u t
  change f.dn (g.dn i) = r at u
  unfold Stop at t
  change i = g (f (f.dn (g.dn i))) ∨ B K i i (g (f (f.dn (g.dn i)))) at t
  rw [u] at t
  rcases t with v|v
  · exact v
  have s : g.dn i = f r := by
    rcases Nat.eq_or_lt_of_le (g.adj.mpr (Nat.le_of_lt (lt v))) with t|t
    · exact t
    exact h u (.inr (by rw [u];exact b.under v l t))
  exact z s (.inr (by rw [s]; exact v))

namespace Scene
variable {P Q : Scene d e}

/-- When c=m the cut is the start of the common suffix. In that case
the two detached intervals are unconstrained. -/
structure Guard (P : Scene d e) (r K c : Nat) : Prop where
  before : c ≤ P.m
  common : Cap P.S r K c
  both : c < P.m → Cap P.A r K c ∧ Cap P.B r K c

theorem Guard.lt (t : Guard P r K c) : r < P.m :=
  Nat.lt_of_lt_of_le t.common.valid t.before

theorem Guard.here (t : Guard P r K c) (eq : Q.a = P.a)
    (ha : Same Q.A P.A (P.m+d)) (hb : Same Q.B P.B (P.m+e)) (h : Here P Q) :
    Guard Q r K c := by
  have s : Cap Q.S r K c := by
    cases h with
    | shorter w l v =>
      rw [v]
      exact ⟨t.common.valid,fun u a b z => t.common.check u a b z.2⟩
    | seam w l p v =>
      rw [v]
      exact t.common.down (Nat.le_trans t.before l) p
    | @kept x L u y w l p s b =>
      rcases b with ⟨_,g'⟩|⟨yl,z,v⟩
      · exact t.common.virt (Nat.le_trans t.before l) g'
      · exact t.common.copied (Nat.le_trans t.before l) p s z v
          (fun h => (t.both (Nat.lt_of_le_of_lt h yl)).2)
  have a : Q.m = P.m := congrArg Nat.succ eq
  have l : c ≤ Q.m := a.symm ▸ t.before
  refine ⟨l,s,?_⟩
  intro v
  rw [a] at v
  obtain ⟨p,q⟩ := t.both v
  have i : Ins Q.S Q.A P.m d := a ▸ Q.left
  have j : Ins Q.S Q.B P.m e := a ▸ Q.right
  exact ⟨s.inserted t.before i (fun u z r' c' b =>
      p.check (Nat.le_trans t.before u) r' c' ((ha z).mp b)),
    s.inserted t.before j (fun u z r' c' b =>
      q.check (Nat.le_trans t.before u) r' c' ((hb z).mp b))⟩

theorem Guard.move (t : Guard P r K c) (h : Move P Q f) :
    ∃ c', Guard Q (f r) K c' := by
  have hm := h.maps.at_m
  cases h with
  | here eq a b z => exact ⟨c,t.here eq a b z⟩
  | @there x L u y w l p v eq b ha hb hx =>
    let f := twice y (x-y) P.m d
    have l' := Nat.le_trans t.before l
    rcases t.common.root_side l' p with z|z
    · have lin : f.Linear r := by
        apply ((Stretch.linear_shift y (x-y)).sub z).comp
        apply (Stretch.linear_shift P.m d).sub
        change P.m ≤ push y (x-y) r
        rw [push_right _ z]; omega
      refine ⟨f c,by rw [← hm];exact f.mono t.before,t.common.mapped b lin,?_⟩
      intro u
      rw [← hm] at u
      obtain ⟨s,g⟩ := t.both (Nat.lt_of_not_ge (fun a => Nat.not_le.mpr u (f.mono a)))
      exact ⟨s.mapped ha lin,g.mapped hb lin⟩
    · have fix : ∀ i, i < c → f i = i := by
        intro i h
        change push P.m d (push y (x-y) i) = i
        rw [push_left _ (by omega : i < y),push_left _ (by omega : i < P.m)]
      obtain ⟨s,g⟩ := t.both (Nat.lt_of_le_of_lt z v)
      obtain ⟨V,virt,ins,pre⟩ := hx
      have cap := (t.common.virt l' virt).inserted t.before ins (fun h j r' c' bb =>
        s.check (Nat.le_trans t.before h) r' c' ((pre j).mp bb))
      have yc : c ≤ Q.m := by
        rw [← hm,twice_cut v]
        omega
      rw [fix r t.common.valid]
      exact ⟨c,yc,cap,fun _ =>
        ⟨s.past ha cap (by rw [hm];exact Q.left.same) t.before fix,
         g.past hb cap (by rw [hm];exact Q.right.same) t.before fix⟩⟩

theorem Guard.clear (t : Guard P r K c) (h : Move P Q f) : Clear Q.S f K r := by
  cases h with
  | here => exact fun ⦃_⦄ l _ => l
  | @there x L u y w l p v eq b ha hb hx =>
    intro i z a
    unfold Stop at a
    rw [z] at a
    rcases a with e|a
    · exact e
    obtain ⟨V,virt,ins,_⟩ := hx
    obtain ⟨e,a'⟩ := copied_gap virt ins a z
    rw [z] at a'
    have v' := p.root_le
    have w' := t.common.valid
    have cap := (t.common.check (Nat.le_trans t.before l)
      (Nat.le_of_eq e) (by omega) p.bit).2
    rcases p.right_low (Nat.le_refl _) a' with g|⟨_,g⟩ <;> omega

theorem Guard.walk (t : Guard P r K c) (h : Walk P Q f) :
    (∃ c', Guard Q (f r) K c') ∧ Clear Q.S f K r := by
  induction h with
  | refl => exact ⟨⟨_,t⟩,fun ⦃_⦄ a _ => a⟩
  | step b z ih =>
    obtain ⟨⟨_,t'⟩,u⟩ := ih
    exact ⟨t'.move z,u.comp (t'.clear z) z.maps.base t'.lt⟩

theorem Guard.on (t : Guard P r K c) (h : Walk P Q f) {B : Table}
    (s : Same B Q.S Q.m) : Clear B f K r :=
  (t.walk h).2.same (by rw [h.maps.at_a];exact s) h.maps.linear

/-- The top row may occur in the old suffix without having to be
available as a new row in the stretched group. -/
theorem Guard.within (t : Guard P r K c) (h : Walk P Q f) {B X : Table} {n : Nat}
    (s : Same B Q.S Q.m)
    (top : ∀ {k q}, Used P k q → X k q P.a (P.a+n) ∨ k = K ∧ q = r)
    (maximal : ¬ Below P K r) : Within X B f P.a n := by
  intro k q i a l z
  have b := (s (by rw [h.maps.at_a];exact Nat.lt_succ_self _)).mp z
  rcases top (h.tracks.gap a l b) with u|⟨k',q'⟩
  · exact u
  subst k
  have g := h.maps.base.root_stop (root b) (Nat.lt_succ_self _)
  have u := (t.walk h).2 q' g
  rw [u] at b
  exact False.elim (maximal (h.tracks.strict a l b))

end Scene

end OneY.Normalization.Table

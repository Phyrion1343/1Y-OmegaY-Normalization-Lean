import ScaleTracks

/-!
A shared cut follows its protected address under every local expansion.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
open OneY.Normalization (push pull push_strict pull_push)
variable {d e c r : ℕ} {K : Addr} {f : ℕ → ℕ}
theorem Cap.past {S T B : Table} {m : Nat} (h : Cap S r K c)
    (w : Rebase S T f m) (a : Cap B r K c) (s : Same T B (f m))
    (l : c ≤ m) (z : ∀ i, i < c → f i = i) : Cap T r K c := by
  refine ⟨h.valid,?_⟩
  intro k i j jc ri ic b
  rcases Nat.lt_or_ge j (f m) with u|u
  · exact a.check jc ri ic ((s u).mp b)
  have t := w.linear.back u
  rw [← t] at b u
  rw [← z i ic] at b
  have r := (size b)
  rw [z i ic] at r
  have eq := Addr.fixed (Table.valid b) (f:=f) (fun _ e => z _ (e.trans_le (r.trans ic)))
  have p := (w.packed.base (h:=k) (i:=i) (w.below (bound b))).mp (by rwa [eq])
  exact h.check (l.trans (w.mono.le_iff_le.mp u)) ri ic p

namespace Scene
variable {P Q : Scene d e}

/-- If the cut is at the start of the common suffix, there is no
restriction on the interiors of the private intervals. -/
structure Guard (P : Scene d e) (K : Addr) (c : Nat) : Prop where
  shape : K.Valid
  pos : K ≠ .sky
  before : c ≤ P.m
  common : Cap P.S K.q K c
  both : c < P.m → Cap P.A K.q K c ∧ Cap P.B K.q K c

theorem Guard.lt (t : Guard P K c) : K.q < P.m :=
  Nat.lt_of_lt_of_le t.common.valid t.before

theorem Guard.here (t : Guard P K c) (eq : Q.a = P.a)
    (ha : Same Q.A P.A (P.m+d)) (hb : Same Q.B P.B (P.m+e)) (h : Here P Q) :
    Guard Q K c := by
  have s : Cap Q.S K.q K c := by
    cases h with
    | shorter w l v =>
      rw [v]
      exact ⟨t.common.valid,fun u a b z => t.common.check u a b z.2⟩
    | seam w l p v =>
      rw [v]
      exact t.common.down (Nat.le_trans t.before l) p
    | @kept x L y w l p s b =>
      rcases b with ⟨_,g'⟩|⟨yl,z,v⟩
      · exact t.common.virt (Nat.le_trans t.before l) g'
      · exact t.common.copied (Nat.le_trans t.before l) p s z v
          (fun h => (t.both (Nat.lt_of_le_of_lt h yl)).2)
  have a : Q.m = P.m := congrArg Nat.succ eq
  have l : c ≤ Q.m := a.symm ▸ t.before
  refine ⟨t.shape,t.pos,l,s,?_⟩
  intro v
  rw [a] at v
  obtain ⟨p,q⟩ := t.both v
  have i : Ins Q.S Q.A P.m d := a ▸ Q.left
  have j : Ins Q.S Q.B P.m e := a ▸ Q.right
  exact ⟨s.inserted t.before i (fun u z r' c' b =>
      p.check (Nat.le_trans t.before u) r' c' ((ha z).mp b)),
    s.inserted t.before j (fun u z r' c' b =>
      q.check (Nat.le_trans t.before u) r' c' ((hb z).mp b))⟩

theorem Guard.move (t : Guard P K c) (h : Move P Q f) :
    ∃ c', Guard Q (K.map f) c' := by
  have hm := h.maps.at_m
  cases h with
  | here eq a b z => rw [Addr.fixed t.shape (f:=id) (fun _ _ => rfl)];exact ⟨c,t.here eq a b z⟩
  | @there x L y w l p v eq b ha hb hx =>
    let f := twice y (x-y) P.m d
    have l' := Nat.le_trans t.before l
    rcases t.common.root_side l' p with z|z
    · have lin : Linear f K.q := by
        apply ((linear_shift y (x-y)).sub z).comp
        apply (linear_shift P.m d).sub
        rw [push_right z]; omega
      refine ⟨f c,(Addr.map_valid b.mono).mpr t.shape,((Addr.strict b.mono) (Addr.lt_sky t.pos)).ne,
        by rw [← hm];exact b.mono.monotone t.before,by rw [Addr.q_map t.pos];exact t.common.mapped b lin,?_⟩
      intro u
      rw [← hm] at u
      obtain ⟨s,g⟩ := t.both (Nat.lt_of_not_ge (fun a => Nat.not_le.mpr u (b.mono.monotone a)))
      rw [Addr.q_map t.pos];exact ⟨s.mapped ha lin,g.mapped hb lin⟩
    · have fix : ∀ i, i < c → f i = i := by
        intro i h
        change push P.m d (push y (x-y) i) = i
        rw [push_left (by omega : i < y),push_left (by omega : i < P.m)]
      obtain ⟨s,g⟩ := t.both (Nat.lt_of_le_of_lt z v)
      obtain ⟨V,virt,ins,pre⟩ := hx
      have cap := (t.common.virt l' virt).inserted t.before ins (fun h j r' c' bb =>
        s.check (Nat.le_trans t.before h) r' c' ((pre j).mp bb))
      have yc : c ≤ Q.m := by
        rw [← hm,twice_cut v]
        omega
      rw [Addr.fixed t.shape (f:=f) (fun i h => fix i
        (h.trans_le ((Addr.size_eq t.pos).trans_le t.common.valid)))]
      exact ⟨c,t.shape,t.pos,yc,cap,fun _ =>
        ⟨s.past ha cap (by rw [hm];exact Q.left.same) t.before fix,
         g.past hb cap (by rw [hm];exact Q.right.same) t.before fix⟩⟩

theorem Guard.clear (t : Guard P K c) (h : Move P Q f) : Clear Q.S f K := by
  have m := h.maps.base.strict
  cases h with
  | here => exact .one _ _
  | @there x L y w l p v eq b ha hb hx =>
    apply Clear.of_group m
    intro k o a r
    obtain ⟨V,virt,ins,_⟩ := hx
    obtain ⟨e,u,z,g,i⟩ := copied_gap virt ins a o
    have cap := (t.common.check (t.before.trans l) e.le
      (e.symm.trans_lt t.common.valid) p.bit).2
    exact ((r.iff_le m z.valid).mp i).not_gt (g.trans_le cap)

theorem Guard.walk (t : Guard P K c) (h : Walk P Q f) :
    (∃ c', Guard Q (K.map f) c') ∧ Clear Q.S f K := by
  induction h with
  | refl => exact ⟨⟨c,by rw [Addr.fixed t.shape (f:=id) (fun _ _ => rfl)];exact t⟩,.one _ _⟩
  | step b z ih =>
    obtain ⟨⟨_,t'⟩,u⟩ := ih
    exact ⟨by rw [← Addr.map_map];exact t'.move z,
      u.comp (t'.clear z) b.maps.base.strict z.maps.base
        (by rw [← b.maps.at_m];exact b.maps.base.strict t.lt)⟩

theorem Guard.on (t : Guard P K c) (h : Walk P Q f) {B : Table}
    (s : Same B Q.S Q.m) : Clear B f K :=
  (t.walk h).2.same (s.restrict ((h.maps.base.strict t.lt).trans_eq h.maps.at_m))

end Scene
end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Scene.Guard.walk

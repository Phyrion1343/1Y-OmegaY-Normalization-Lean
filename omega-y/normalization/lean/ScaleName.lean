import ScaleAddress

/-!
The port of a physical connected component is named by its column,
the exponent of the jump and the address of the immediately higher real
step, if any. Only the recursive call at a strictly earlier column is used.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {F : Frame} {x y z i j q r : Fin F.width} {a b c : Row}
  {u v w : F.Node} {h g P : Addr} {d k : ℕ}
inductive Tag (F : Frame) : Fin F.width → Row → Addr → Prop where
  | top {u : F.Node} (real : Real u) (stop : F.upper u = none) (d : Nat) :
      Tag F u.1 ((F.height u).bump d) (.tip .sky u.1.val d)
  | gap {u v : F.Node} {r : Fin F.width} {P : Addr} {d : Nat}
      (real : Real u) (up : F.upper u = some v)
      (before : (F.height u).bump d < F.height v)
      (parent : Tag F r (F.height v) P) (path : Path F (F.height v) r u.1) :
      Tag F u.1 ((F.height u).bump d) (.tip P u.1.val d)

def Solid (F : Frame) (x : Fin F.width) (a : Row) (h : Addr) : Prop :=
  ∃ r, Tag F r a h ∧ Path F a r x

def Event (F : Frame) (x : Fin F.width) (a : Row) (h : Addr) : Prop :=
  Tag F x a h ∨ Solid F x a h

def Roof (F : Frame) (u : F.Node) (h : Addr) : Prop :=
  (F.upper u = none ∧ h = .sky) ∨ ∃ v, F.upper u = some v ∧ Solid F u.1 (F.height v) h

theorem Tag.opened (t : Tag F q a h) :
    ∃ (u : F.Node) (P : Addr) (d : ℕ), u.1 = q ∧ h = P.tip q.val d ∧
      a = (F.height u).bump d ∧ Real u ∧ Roof F u P ∧
      ∀ z, F.upper u = some z → a < F.height z := by
  cases t with
  | top r e d =>
    exact ⟨_,.sky,d,rfl,rfl,rfl,r,.inl ⟨e,rfl⟩,by simp [e]⟩
  | gap r e b p w =>
    exact ⟨_,_,_,rfl,rfl,rfl,r,.inr ⟨_,e,_,p,w⟩,by simpa [e] using b⟩

theorem Tag.port (t : Tag F q a h) (n : F.Normal) : Port F a q := by
  obtain ⟨u,_,d,rfl,_,rfl,r,_,f⟩ := t.opened
  refine ⟨⟨u,rfl,⟨r,Row.lt_bump _ _,fun z w => (f z w).le⟩,d,rfl⟩,?_⟩
  rintro ⟨w,e,_,g⟩
  exact (Row.lt_bump _ _).not_ge
    (g.symm.trans_le (column_le n e fun z w => g.trans_lt (f z w)))

theorem Tag.size (t : Tag F q a h) : h.size = q.val + 1 := by cases t <;> rfl
theorem Tag.root (t : Tag F q a h) : h.q = q.val := by cases t <;> rfl
theorem Tag.pos (t : Tag F q a h) : h ≠ .sky := by cases t <;> simp
theorem Tag.degree (t : Tag F q a h) {b : Row} (l : a = b.bump d) : h.deg = d := by
  cases t <;> exact bump_degree l

theorem Solid.size (s : Solid F q a h) (n : F.Normal) : h.size ≤ q.val := by
  obtain ⟨i,t,p⟩ := s
  rw [t.size]
  exact p.lt n.toOrdered

theorem Solid.root (s : Solid F q a h) (n : F.Normal) : h.q < q.val := by
  obtain ⟨i,t,p⟩ := s
  rw [t.root]
  exact p.lt n.toOrdered

theorem Solid.occurs (s : Solid F q a h) (n : F.Normal) : Occurs F q a := by
  obtain ⟨i,t,p⟩ := s
  exact p.occurs n

theorem Event.ready (s : Event F q a h) (n : F.Normal) : Ready F a q := by
  rcases s with s|⟨r,t,p⟩
  · exact (s.port n).1
  exact (p.ready n).2

theorem Event.degree (s : Event F q a h) (l : a = b.bump d) : h.deg = d := by
  rcases s with s|⟨_,s,_⟩ <;> exact s.degree l

theorem Event.pos (s : Event F q a h) : h ≠ .sky := by
  rcases s with s|⟨_,s,_⟩ <;> exact s.pos

theorem Tag.valid (s : Tag F q a h) (n : F.Normal) : h.Valid := by
  induction s with
  | top => exact ⟨trivial,Nat.zero_le _,trivial⟩
  | @gap u v i P d real up b t p ih =>
    refine ⟨ih,Solid.size ⟨i,t,p⟩ n,(Addr.permits_iff t.pos).mpr ?_⟩
    obtain ⟨w,e,f,_,_⟩ := n.upper_step u v real up
    rw [t.degree (show F.height v = (F.height u).bump _ from f)]
    exact (Row.bump_strictMono_exponent _).lt_iff_lt.mp (b.trans_eq f)

theorem Event.valid (s : Event F q a h) (n : F.Normal) : h.Valid := by
  rcases s with s|⟨_,s,_⟩ <;> exact s.valid n

theorem Event.size (s : Event F q a h) (n : F.Normal) : h.size ≤ q.val + 1 := by
  rcases s with s|s
  · exact s.size.le
  exact (s.size n).trans (Nat.le_succ _)

theorem Roof.slot (s : Roof F u P) (n : F.Normal) (r : Real u)
    (l : P.permits d) : Tag F u.1 ((F.height u).bump d) (P.tip u.1.val d) := by
  rcases s with ⟨e,rfl⟩|⟨v,f,i,t,p⟩
  · exact .top r e d
  refine .gap r f ?_ t p
  obtain ⟨w,e,b,_,_⟩ := n.upper_step u v r f
  have lt := (Addr.permits_iff t.pos).mp l
  rw [t.degree (show F.height v = (F.height u).bump _ from b)] at lt
  exact ((Row.bump_strictMono_exponent _) lt).trans_eq b.symm

theorem tag_exists (n : F.Normal) (p : Port F a q) : ∃ h, Tag F q a h := by
  induction q using WellFounded.induction (wellFounded_lt (α := Fin F.width)) generalizing a with
  | h q ih =>
    obtain ⟨⟨u,rfl,b,d,rfl⟩,miss⟩ := p
    cases e : F.upper u with
    | none => exact ⟨_,.top b.real e d⟩
    | some v =>
      obtain ⟨w,z,_,_,_⟩ := upper_values n b.real e
      have l : Leg F (F.height v) w.1 u.1 := ⟨u,w,rfl,rfl,z,aboveHeight_of_upper e⟩
      obtain ⟨r,y⟩ := trace_of_path n (.one l)
      obtain ⟨P,s⟩ := ih r (y.full.lt n.toOrdered) y.port
      refine ⟨_,.gap b.real e ((b.barrier v e).lt_of_ne ?_) s y.full⟩
      intro t
      have rv : Real v := by unfold Real; rw [(upper_spec e).2]; omega
      exact miss ⟨v,(upper_spec e).1,rv,t.symm⟩

theorem event_exists (n : F.Normal) (p : Ready F a q) : ∃ h, Event F q a h := by
  obtain ⟨r,g,w⟩ := port_exists n p
  obtain ⟨h,t⟩ := tag_exists n g
  rcases w with rfl|w
  · exact ⟨h,.inl t⟩
  exact ⟨h,.inr ⟨r,t,w⟩⟩


theorem Solid.trace (s : Solid F j a h) (n : F.Normal) :
    ∃ r, Tag F r a h ∧ Trace F a r r j := by
  obtain ⟨r,t,p⟩ := s
  exact ⟨r,t,t.port n,.inl rfl,p⟩

theorem slot_below (r : Real u) (e : a = (F.height u).bump d)
    (f : ∀ v, F.upper u = some v → a < F.height v) : Below F a u :=
  ⟨r,(Row.lt_bump _ _).trans_eq e.symm,fun v t => (f v t).le⟩

theorem Tag.unique (s : Tag F q a h) (n : F.Normal) (t : Tag F q a g) : h = g := by
  induction q using WellFounded.induction (wellFounded_lt (α := Fin F.width)) generalizing a h g with
  | h q ih =>
    obtain ⟨u,P,d,rfl,rfl,e,r,k,f⟩ := s.opened
    obtain ⟨w,Q,m,c,rfl,l,y,b,z⟩ := t.opened
    have eq := (slot_below r e f).unique (slot_below y l z) n.toOrdered c
    subst w
    have dm := bump_degree (e.symm.trans l)
    suffices P = Q by rw [this,dm]
    rcases k with ⟨no,rfl⟩|⟨v,o,h⟩ <;> rcases b with ⟨no',rfl⟩|⟨w,o',g⟩
    · rfl
    · simp [no] at o'
    · simp [no'] at o
    have vw := Option.some.inj (o.symm.trans o')
    subst w
    obtain ⟨i,c,s⟩ := h.trace n
    obtain ⟨j,t,b⟩ := g.trace n
    have eq := s.unique b n rfl
    subst j
    exact ih i (s.full.lt n.toOrdered) c t

theorem Event.unique (s : Event F q a h) (n : F.Normal) (t : Event F q a g) : h = g := by
  rcases s with s|s <;> rcases t with t|t
  · exact s.unique n t
  · exact ((s.port n).2 (t.occurs n)).elim
  · exact ((t.port n).2 (s.occurs n)).elim
  obtain ⟨i,c,v⟩ := s.trace n
  obtain ⟨j,r,w⟩ := t.trace n
  rw [v.unique w n rfl] at c
  exact c.unique n r

theorem Event.travel (s : Event F i a h) (p : Path F a i j) : Solid F j a h := by
  rcases s with s|⟨r,t,f⟩
  · exact ⟨i,s,p⟩
  exact ⟨r,t,f.trans p⟩

theorem Event.exact (s : Event F i a h) (n : F.Normal) (p : Path F a i j)
    (t : Event F j a g) : h = g :=
  Event.unique (.inr (s.travel p)) n t

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.event_exists
#print axioms OmegaY.Normalization.Scale.Event.unique

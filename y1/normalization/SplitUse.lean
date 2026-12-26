import Provision

/-! # Attaching a corrected prefix before a split branch -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B S F X D Y T : Table} {K r m a x n k q i j y H g : Nat} {V W : Table} {c d : Nat}

/-- Side conditions at the new cut. A lower peak strictly to the
right of it never acquires extra rows under a common rebase. -/
def SupportAt (B X : Table) (c a d : Nat) :=
  c < a ∨ (a = c ∧ Secured B X (a+1) a d)

def SafeAt (B X : Table) (c x a d K r y : Nat) :=
  y = a → X K r a (a+d) → ¬ X K r (a+d) (x+d) → r ≤ c → ¬Risk B (c+1) r K

theorem Scene.by_division {P : Scene n m} {p : Peak F x K r y} (h : Slice p X D Y a d)
    (v : ShiftCover X V c 1) (s : SupportAt P.S X c a d)
    (l : SafeAt P.S X c x a d K r y) (top : Secured P.S V (c+1) c 1)
    (o : Proper P) (f : P.lhs = F) (t : P.rhs = V) (z : P.a = c) :
    P.A.rho ≤ P.B.rho := by
  subst F;subst V;subst c
  have sup := o.secure top
  have adm : Admissible P X a d := by
    rcases s with e|⟨e,u⟩
    · exact .inl e
    subst a;exact .inr ⟨rfl,o.secure u⟩
  have st : Stage P X :=
    ⟨Nat.le_trans adm.cut (by rw [h.width];have := h.cut;omega),
      h.pre.restrict adm.cut,.inr ⟨v,sup⟩⟩
  rcases h.classify with j'|⟨rfl,w,u⟩
  · exact via_proxy st adm h.pre j' h.pos
  refine via_low st adm (h.low w) h.left ⟨_,_,sup,?_⟩
  rcases Nat.lt_or_ge P.a r with g'|g'
  · exact .inl g'
  exact o.safe g' (l rfl w u g')

theorem SupportAt.same (h : SupportAt B X c a d) (k : Same F X (a+d+1)) :
    SupportAt B F c a d :=
  h.imp_right (fun v => ⟨v.1,v.2.same k⟩)

namespace Plan
variable {u : Gate A} (p : Plan u)

theorem prepare_split (e : Division A B c H g j) (ca : c ≤ u.a) (l : u.last ≤ j) :
    ∃ W, Paste B p.F W (c+1) ∧ Ordered W ∧ Same W A u.x ∧ Short A u.x W u.x u.x := by
  have v : c < u.x := Nat.lt_of_le_of_lt ca u.cut
  have b : c+1 ≤ B.n := Nat.le_of_lt (bound e.link)
  obtain ⟨W,q⟩ := Paste.build ((p.prev.restrict v).trans e.same.symm)
    (by rw [p.slice.left];omega) b
  have le : u.x ≤ j := Nat.le_trans (Nat.le_add_right _ _) l
  exact ⟨W,q,q.ordered e.valid p.ordered (e.accept u.valid p.prev p.slice.left p.advance le),
    q.advance p.prev p.advance p.slice.left⟩

theorem lower_cover (s : p.Seam) (e : Division A B c H g u.last) (ca : c ≤ u.a) :
    ∃ V, ShiftCover p.old.down V c 1 ∧ Available B V (c+1) (u.last+1) := by
  have l := (p.lower s).2.path
  have z : c < p.b := Nat.lt_of_le_of_lt ca p.base
  have t := u.valid.interval e.high.1.path z (Nat.le_of_lt p.path.lt)
  have t' := (t.change u.start.symm (Nat.lt_succ_of_lt p.path.lt)).change p.old.down_same p.path.lt
  have r : A.take (u.last+1) = u.X := u.source
  have k : ∀ X, A.take (u.last+1) = X → ∀ q k z, ∀ b : Peak X u.last k q z,
      Touch b.down c u.last → ∃ V, ShiftCover b.down V c 1 ∧ Available B V (c+1) (u.last+1) := by
    intro X r' q k z b h
    subst X
    exact e.behind b h
  exact k _ r _ _ _ p.old (t'.trans l)

theorem split_use (e : Division A B c H g j) (ca : c ≤ u.a) (l : u.last ≤ j)
    (h : Slice p.top X p.D p.Y u.a u.d) (v : ShiftCover X V c 1)
    (t : Available B V (c+1) (u.last+1)) (s : SupportAt B X c u.a u.d)
    (r' : SafeAt B X c u.x u.a u.d p.K p.r p.y) :
    ∃ W, Paste B p.F W (c+1) ∧ Change A W u.x := by
  obtain ⟨W,f,o,w,w'⟩ := p.prepare_split e ca l
  refine ⟨W,f,o,w,w',t.retain e f o ?_⟩
  intro n P ps pa pl pr po
  refine Scene.by_division h v ?_ ?_ ?_ po pl pr pa
  · rw [ps];exact s
  · rw [ps];exact r'
  · rw [ps];exact e.provision t

theorem split_change (e : Division A B c H g j) (ca : c ≤ u.a) (l : u.last ≤ j)
    (s : SupportAt B u.X c u.a u.d)
    (safe : u.last < j → SafeAt B u.X c u.x u.a u.d p.K p.r p.y)
    (finish : u.last = j → p.Seam ∧ SafeAt B p.old.down c u.x u.a u.d p.K p.r p.y) :
    ∃ W, Paste B p.F W (c+1) ∧ Change A W u.x := by
  rcases Nat.eq_or_lt_of_le l with rfl|v
  · obtain ⟨z,r'⟩ := finish rfl
    obtain ⟨V,q,t⟩ := p.lower_cover z e ca
    exact p.split_use e ca l (p.lower z).1 q t (s.same (p.old.down_same.restrict u.axis)) r'
  obtain ⟨V,q,t⟩ := e.before (Nat.lt_of_le_of_lt ca (Nat.lt_trans u.cut
    (Nat.lt_add_of_pos_right u.offset))) v
  have w : A.take (u.last+1) = u.X := u.source
  rw [w] at q
  exact p.split_use e ca l p.slice q t s (safe v)
end Plan

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.Plan.split_change

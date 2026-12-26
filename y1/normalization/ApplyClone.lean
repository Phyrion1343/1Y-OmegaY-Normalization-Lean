import ClonePath

/-! # Reattaching the suffix after splitting the last high branch -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B S F X D Y T : Table} {K r m a x n k q i j y H g : Nat}

theorem Accept.clone (i : Ins S A (a+1) n) (o : Ordered A)
    (s : Same T A (a+1)) (w : T.n = x+1+1) (v : Touch T (a+1) (x+1))
    (u : ∀ {k q}, Uses A (a+1+n) a k q → T k q a (a+1))
    (h : ∀ {k q i}, i < a → (T k q i (a+1) ↔ T k q i a)) (ot : Ordered T) :
    Accept S T (a+1) := by
  intro j t l b c _
  rw [w] at b
  rcases Nat.eq_or_lt_of_le l with r|r
  case inr => exact allows_touch (ot.interval v r (by omega)) (Nat.le_refl _) _ _
  subst j
  intro k q z e v' m
  have eq : a+1+n ≤ push (a+1) n t := by rw [push_right _ c];omega
  have b' := (i.early_bit e).mpr v'
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with j|j
  · subst z;exact False.elim (m (u ⟨_,eq,b'⟩))
  obtain ⟨b,k',q',f,g,y,w'⟩ := o (show a < push (a+1) n t by omega) j b'
    (fun d => m ((h j).mpr ((s (Nat.lt_succ_self _)).mpr d)))
  exact ⟨_,_,_,f,(h g).mpr ((s (Nat.lt_succ_self _)).mpr y),
    fun x' z' => w' ((i.early_bit x').mpr z')⟩

theorem Scene.cloned {P : Scene n m} {p : Peak F x K r y} (b : Peak T (x+1) k q i)
    (h : Slice p T D Y a 1) (c : Clone F Y a H g) (high : TallAt F a H g x)
    (j : Joint P.A T D b a K r y) (f : F = P.lhs) (t : T = P.rhs)
    (z : a = P.a) (o : Proper P) (v : Ordered F) (top : Secured P.S T (a+1) a 1) :
    P.B.rho = P.A.rho := by
  subst F;subst T;subst a
  have sup := o.secure top
  have eq : P.a+1+n = x+1 := P.lenL.symm.trans h.left
  rcases h.clone_power c high v with ctrl|⟨rfl,m,h'⟩
  case inr => exact split_tall p h.left sup m (by rw [h.width,h.left]) h'
  rcases j with ⟨e,l⟩|⟨e,w',l,g',b'⟩
  · refine exact_projection (u:=b) h (.inl ctrl) sup e ?_
    rintro rfl w' m'
    apply o.safe p.root_le
    intro risk
    have r' := (P.left.risk (Nat.lt_succ_of_le p.root_le)).mp risk
    rw [eq] at r'
    exact l rfl w' m' r'
  subst y
  exact cap_projection h (.inl ctrl) sup b w' l g' o
    ((P.left.risk (Nat.lt_succ_of_le p.root_le)).mpr (by rw [eq];exact b'))

theorem TallAt.change (h : TallAt A a H g x) (s : Same F A (x+1)) : TallAt F a H g x := by
  obtain ⟨i,k,q,v,b,u⟩ := h
  exact ⟨i,k,q,(s (Nat.lt_succ_of_le u.le)).mpr v,b,u.change s (Nat.lt_succ_self _)⟩

theorem apply_clone {p : Peak F x K r y} (b : Peak T (x+1) k q i)
    (h : Slice p T D Y a 1) (c : Clone F Y a H g)
    (j : Joint A T D b a K r y) (s : A.take (x+1) = F) (o : Ordered A)
    (e : EndAt A a H g x) :
    ∃ S B, Ins S A (a+1) (x-a) ∧ Paste S T B (a+1) ∧ Ordered B ∧ B.rho = A.rho := by
  have l := h.cut
  have w := e.1.path.bound
  have eq : a+1+(x-a) = x+1 := by omega
  have old : Same F A (x+1) := by rw [← s];exact take_same _ _
  have f : Ordered F := by rw [← s];exact o.trim _
  have pre := h.pre.trans (old.restrict (by omega))
  have u := e.1.change old
  obtain ⟨S,v⟩ := (e.no_later o).omit (by omega)
  obtain ⟨B,b'⟩ := Paste.build (pre.trans v.same) (by rw [h.width];omega) v.size
  have sup : ∀ {k q}, Uses A (a+1+(x-a)) a k q → T k q a (a+1) := by
    intro k q z
    rw [eq] at z
    have bit := (h.end' (Nat.succ_lt_succ l)).mpr c.link
    have y' := not_tall e.2 z
    obtain ⟨_,_,n'⟩ := z
    exact bit_below pre.symm (Nat.lt_succ_self _) n' bit y'
  have ob := b'.ordered (v.ordered o) h.ordered
    (Accept.clone v o pre h.width (h.clone_path c u f) sup (fun l' => h.clone_earlier l') h.ordered)
  let P : Scene (x-a) (T.n-(a+1)) := ⟨S,A,B,a,v,b'.ins⟩
  have fl : F = P.lhs := by change F = A.take (a+1+(x-a));rw [eq,s]
  exact ⟨S,B,v,b',ob,Scene.cloned (P:=P) b h c u j fl b'.prefix.symm rfl
    ⟨o,ob⟩ f (.inl (fun z => sup ((v.uses (Nat.lt_succ_self _)).mp z)))⟩

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.apply_clone

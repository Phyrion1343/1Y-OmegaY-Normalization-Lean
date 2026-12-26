import ScaleMarkMap

/-!
Weakening isolated columns never lowers the rank of the target below that of the source.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
open OneY.Normalization (push pull push_strict pull_push)
variable {A B V U T X F D S Y W : Table} {x y z u r i j k q c d e a m t n b : ℕ}
  {f g : ℕ → ℕ} {K L J D₀ M N H h : Addr}
local notation "α" => push y (x-y)
local notation "β" => push (f y) (f x-f y)
theorem select_preserving (w : B.n = x+1) (b : B K y x) :
    ∃ U, U.n = x+1 ∧ Same U B x ∧ Peak U x K y ∧ U.rho ≤ B.rho ∧
      ∀ {k i}, B k i x → k ≤ K → (k = K → i ≤ y) → U k i x := by
  induction B using (InvImage.wf Table.rho Ordinal.lt_wf).induction with
  | h B ih =>
    rcases split_last B x with z|⟨L,u,p⟩
    · exact False.elim (z b)
    by_cases eq : y = u ∧ K = L
    · obtain ⟨rfl,rfl⟩ := eq
      exact ⟨B,w,Same.refl _ _,p,le_rfl,fun e _ _ => e⟩
    have lo := desc_lt (p.desc w)
    obtain ⟨U,l,a,v,r',f'⟩ := ih p.down lo p.down_n (p.persist b eq)
    refine ⟨U,l,a.trans p.down_same,v,le_trans r' (le_of_lt lo),?_⟩
    intro k i e k' i'
    apply f' _ k' i'
    apply p.persist e
    rintro ⟨rfl,rfl⟩
    obtain ⟨h,j⟩ := p.high b
    have k1 := h.antisymm k'
    exact eq ⟨(j k1).antisymm (i' k1.symm),k1⟩

namespace Weaker
variable {p : Peak A x K y}

theorem prepare (h : Weaker A B f) (p : Peak A x K y) :
    ∃ U s, ∃ a : Peak U (f x) s (f y),
      U.n = f x+1 ∧ U.rho ≤ B.rho ∧ Ready A U f p a := by
  have l := Table.bound p.bit
  have w := h.bound l
  let T := B.take (f x+1)
  have t : T.n = f x+1 := Nat.min_eq_left w
  have e : Same T B (f x+1) := take_same _ _
  have hh : ∃ s, Proxy p B f s ∧ (Isolated A x y K ∨ s = K.map f ∧ MapsAt A B f x) := by
    rcases h.atCol l with z|⟨_,_,s,v,d,b⟩
    · exact ⟨_,Proxy.direct p z h.inc,.inr ⟨rfl,z⟩⟩
    · obtain ⟨rfl,rfl⟩ := p.unique v
      exact ⟨s,b,.inl d⟩
  obtain ⟨s,b,h'⟩ := hh
  obtain ⟨U,u,d,a,le',bits⟩ := select_preserving t ((e (Nat.lt_succ_self _)).mpr b.hit)
  have du : Same U B (f x) := d.trans (e.restrict (Nat.le_succ _))
  have proxy : Proxy p U f s := by
    refine ⟨a.bit,?_⟩
    intro k i il z
    obtain ⟨j,k'⟩ := b.right il z
    exact ⟨bits ((e (Nat.lt_succ_self _)).mpr j) k'.le (fun v => (k'.ne v).elim),k'⟩
  refine ⟨U,s,a,u,le_trans le' (take_le B _),h.inc,?_,?_,?_⟩
  · intro i t'
    exact (h.atCol (Nat.lt_trans t' l)).same (Same.refl _ _)
      (du.restrict (h.inc t')) (fun z => z) (fun _ _ => rfl)
  · rcases h' with i|⟨rfl,q⟩
    · exact .inr ⟨_,_,_,p,i,proxy⟩
    left
    intro k i z
    obtain ⟨j,r'⟩ := p.high z
    have m := Addr.strict h.inc
    exact bits ((e (Nat.lt_succ_self _)).mpr (q z)) (m.monotone j)
      (fun t => h.inc.monotone (r' (m.injective t)))
  · apply proxy.lower a h.inc
    have o := (h.atCol (Nat.lt_trans p.left l)).normal p.bit
    exact fun ⦃_ _⦄ j => (du (h.inc p.left)).mpr (o j)

/-- The proof uses induction on the rank on the right, with a
subsidiary induction on the number of virtual copies on the left. -/
theorem le (h : Weaker A B f) : A.rho ≤ B.rho := by
  induction B using (InvImage.wf Table.rho Ordinal.lt_wf).induction generalizing A f with
  | h B ih =>
    rcases Nat.eq_zero_or_pos A.n with u|u
    · apply le_of_children
      intro X g
      obtain ⟨_,v⟩ := step_width g
      omega
    have aux : ∀ n, ∀ {X Y : Table} {g : Nat → Nat}, Weaker X Y g →
        0 < X.n → Y.rho ≤ B.rho → (X.probe n).rho < B.rho := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n hn =>
        intro X Y g t size l
        obtain ⟨x,w⟩ : ∃ x, X.n = x+1 := ⟨X.n-1,by omega⟩
        rcases split_last X x with b|⟨k,y,p⟩
        · have op := (Opened.pop w b).eq
          have lt' := desc_lt (desc_take (t.bound (by rw [w];exact Nat.lt_succ_self x)))
          have small := lt_of_lt_of_le lt' l
          have q := lt_of_le_of_lt (ih _ small (t.zero w)) small
          cases n with
          | zero => rw [probe,op.1];exact q
          | succ m =>
            rw [probe,op.2]
            exact hn m (Nat.lt_succ_self m) t size l
        obtain ⟨U,s,a,wu,le',v⟩ := t.prepare p
        have l' := le_trans le' l
        obtain ⟨V,e,_⟩ := p.virtual_exists
        have op := (Opened.copy w _ e).eq
        cases n with
        | zero =>
          rw [probe,op.1]
          have small := lt_of_lt_of_le (desc_lt (a.desc wu)) l'
          exact lt_of_le_of_lt (ih _ small v.down) small
        | succ m =>
          rw [probe,op.2]
          obtain ⟨D,d,_⟩ := a.virtual_exists
          obtain ⟨g',z⟩ := v.virt w e d
          exact hn m (Nat.lt_succ_self m) z (by rw [e.width];omega)
            (le_trans (le_of_eq (d.equal wu)) l')
    exact le_of_probes (fun n => aux n h u le_rfl)

end Weaker

theorem Proxy.le (p : Peak A x K y) (t : Proxy p X g L)
    (w : A.n = x+1) (l : StrictMono g) (h : Carries A X g x) :
    A.rho ≤ X.rho := by
  apply Weaker.le (f:=g)
  refine ⟨l,fun u => (l.monotone (by omega : _ ≤ x)).trans_lt (bound t.hit),?_⟩
  intro i hi
  rcases (show i ≤ x by omega).eq_or_lt with rfl|e
  · exact .inr ⟨_,_,_,p,Isolated.last w p.root_le p.left,t⟩
  exact .inl (fun ⦃_ _⦄ v => h e v)

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Weaker.le
#print axioms OmegaY.Normalization.Scale.Table.Proxy.le

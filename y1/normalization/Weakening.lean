import MarkMap
import AlignPeak
import Probe

/-! # The isolated-column weakening theorem -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B U V : Table} {f : Nat → Nat} {x y K r s : Nat}

/-- Select a specified peak while retaining every required lower bit
to its right, including ties at earlier endpoints. -/
theorem select_preserving (w : B.n = x+1) (b : B K s y x) :
    ∃ U, U.n = x+1 ∧ Same U B x ∧ Peak U x K s y ∧ U.rho ≤ B.rho ∧
      ∀ {k q i}, B k q i x → k ≤ K → (k = K → q ≤ s) →
        (k = K → q = s → i ≤ y) → U k q i x := by
  induction B using (InvImage.wf Table.rho Ordinal.lt_wf).induction with
  | h B ih =>
    rcases split_last B x with z|⟨L,t,u,p⟩
    · exact False.elim (z b)
    by_cases eq : y = u ∧ K = L ∧ s = t
    · obtain ⟨rfl,rfl,rfl⟩ := eq
      exact ⟨B,w,Same.refl _ _,p,le_rfl,fun e _ _ _ => e⟩
    have lo := desc_lt (p.desc w)
    obtain ⟨U,l,a,v,r',f'⟩ := ih p.down lo p.down_n (p.persist b eq)
    refine ⟨U,l,a.trans p.down_same,v,le_trans r' (le_of_lt lo),?_⟩
    intro k q i e k' q' i'
    apply f' _ k' q' i'
    apply p.persist e
    rintro ⟨e1,e2,e3⟩
    obtain ⟨j,v,z⟩ := p.high b
    have k1 : K = k := by omega
    have q1 := v (by omega)
    have q2 := q' k1.symm
    have e' : s = q := by omega
    have z1 := z (by omega) (by omega)
    have z2 := i' k1.symm e'.symm
    exact eq ⟨by omega,by omega,by omega⟩

namespace Weaker
variable {p : Peak A x K r y}

theorem prepare (h : Weaker A B f) (p : Peak A x K r y) :
    ∃ U s, ∃ a : Peak U (f x) K s (f y),
      U.n = f x+1 ∧ U.rho ≤ B.rho ∧ Ready A U f p a := by
  have l := Table.bound p.bit
  have w := h.bound l
  let T := B.take (f x+1)
  have t : T.n = f x+1 := Nat.min_eq_left w
  have e : Same T B (f x+1) := take_same _ _
  have hh : ∃ s, Proxy p B f s ∧
      (Isolated A x y K r ∨ s = f r ∧ MapsAt A B f x) := by
    rcases h.atCol l with z|⟨_,_,_,s,v,d,b⟩
    · exact ⟨_,Proxy.direct p z h.inc,.inr ⟨rfl,z⟩⟩
    · obtain ⟨rfl,rfl,rfl⟩ := p.unique v
      exact ⟨s,b,.inl d⟩
  obtain ⟨s,b,h'⟩ := hh
  obtain ⟨U,u,d,a,le',bits⟩ := select_preserving t ((e (Nat.lt_succ_self _)).mpr b.hit)
  have du : Same U B (f x) := d.trans (e.restrict (Nat.le_succ _))
  have proxy : Proxy p U f s := by
    refine ⟨a.bit,?_⟩
    intro k q i il z
    obtain ⟨j,k'⟩ := b.right il z
    exact ⟨bits ((e (Nat.lt_succ_self _)).mpr j) (by omega) (by omega) (by omega),k'⟩
  refine ⟨U,s,a,u,le_trans le' (take_le B _),h.inc,?_,?_,?_⟩
  · intro i t'
    exact (h.atCol (Nat.lt_trans t' l)).same (Same.refl _ _)
      (du.restrict (h.inc t')) (fun z => z) (fun _ _ => rfl)
  · rcases h' with i|⟨rfl,q⟩
    · exact .inr ⟨_,_,_,_,p,i,proxy⟩
    left
    intro k g i z
    obtain ⟨j,r',s'⟩ := p.high z
    refine bits ((e (Nat.lt_succ_self _)).mpr (q z)) j (fun c => h.inc.le (r' c)) ?_
    intro c hgt
    have gr : g = r := Nat.le_antisymm (r' c)
      (Nat.le_of_not_lt (fun t => Nat.ne_of_lt (h.inc t) hgt))
    exact h.inc.le (s' c gr)
  · apply proxy.lower a h.inc
    have o := (h.atCol (Nat.lt_trans p.left l)).normal p.bit
    exact fun ⦃_ _ _⦄ j => (du (h.inc p.left)).mpr (o j)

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
        rcases split_last X x with b|⟨k,r,y,p⟩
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
        obtain ⟨V,e⟩ := p.virtual_exists
        have op := (Opened.copy w _ e).eq
        cases n with
        | zero =>
          rw [probe,op.1]
          have small := lt_of_lt_of_le (desc_lt (a.desc wu)) l'
          exact lt_of_le_of_lt (ih _ small v.down) small
        | succ m =>
          rw [probe,op.2]
          obtain ⟨D,d⟩ := a.virtual_exists
          obtain ⟨g',z⟩ := v.virt w e d
          exact hn m (Nat.lt_succ_self m) z (by rw [e.width];omega)
            (le_trans (le_of_eq (d.equal wu)) l')
    exact le_of_probes (fun n => aux n h u le_rfl)

end Weaker

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.Weaker.le

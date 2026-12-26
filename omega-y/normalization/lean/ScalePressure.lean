import ScaleDeep

/-!
A high reference surviving in the common suffix implies comparison, by nested induction on the rank of the right table and the number of retained copies.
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
variable {x y r : ℕ} {L K : Addr} {o : Ordinal.{0}}

def BelowBound (d e : Nat) (o : Ordinal.{0}) := ∀ ⦃P : Scene d e⦄ ⦃r : ℕ⦄ ⦃K : Addr⦄,
  Prepared P r K → High P r K → P.B.rho < o → P.A.rho ≤ P.B.rho

theorem Walk.fixed (h : Walk P Q id) : Same P.B Q.B P.m := by
  have a : Same P.S Q.S P.m := by
    intro k i j l
    have z := h.maps.base.base (h:=k) (i:=i) l
    rw [Addr.map_id] at z
    exact z.symm
  have m : Q.m = P.m := h.maps.at_m.symm
  exact P.right.same.trans (a.trans (m ▸ Q.right.same.symm))

/-- If the witness is lost then the parent itself can supply the
extra column on any probe of its right-hand side. -/
theorem loss (ih : BelowBound d e o) (t : Prepared P r K) (l : P.B.rho ≤ o)
    (w : P.S.n = x+1) (p : Peak P.S x L y) (mx : P.m ≤ x)
    (h : Walk P Q id) (desc : Desc Q.B P.B)
    (survives : ¬(y = r ∧ K < L) → High Q r K) : Q.A.rho < o := by
  have a : Prepared Q r K := by simpa only [Addr.map_id,id_eq] using t.walk h
  have s := lt_of_lt_of_le (desc_lt desc) l
  by_cases z : High Q r K
  · exact lt_of_le_of_lt (ih a z s) s
  obtain ⟨c,k⟩ := a.proper.cut a.shape a.pos (by rw [a.eq]; exact a.early) (by rw [a.eq]; exact z)
  have b := a.low Walk.refl (c:=c) (by rw [Addr.map_id]; exact k)
  rw [Addr.map_id] at b
  obtain ⟨rfl,high⟩ := Classical.byContradiction (fun g' => z (survives g'))
  have e' := P.right.peak mx p
  rw [push_left (show y < P.a+1 from t.early),Addr.fixed (valid p.bit)
    (f:=push (P.a+1) e) (fun _ a => push_left ((a.trans_le (Table.size p.bit)).trans_le t.early))] at e'
  exact lt_of_lt_of_le (b.strict (by rw [P.right.width,w];omega : P.B.n = x+e+1) e' high
    (h.fixed.restrict t.early) desc) l

theorem front_bound (ih : BelowBound d e o) (t : Prepared P r K) (l : P.B.rho ≤ o)
    (h : High P r K) (w : P.S.n = x+1) (p : Peak P.S x L y) :
    P.A.front.rho < o := by
  have mx : P.m ≤ x := by have := h.live;omega
  obtain ⟨Q,v,m,s,a,b⟩ := front_copy w mx p
  rw [← a]
  apply loss ih t l w p mx (Walk.step Walk.refl v)
  · rw [b]
    exact probe_desc (by rw [P.right.width,w];omega) 0
  intro z
  exact h.decrement w p m.symm (by rw [s];exact .refl _ _) z

theorem first_bound (ih : BelowBound d e o) (t : Prepared P r K) (l : P.B.rho ≤ o)
    (h : High P r K) (w : P.S.n = x+1) (p : Peak P.S x L y)
    (v : Move P Q id) (m : Q.m = P.m) (s : Same Q.S p.down (x+1))
    (dep : Deep Q) (eq : Q.B = P.B.keep) : Q.A.rho ≤ o := by
  have mx : P.m ≤ x := by have := h.live;omega
  apply le_of_probes
  intro n
  obtain ⟨R,b,_,u,r',hi⟩ := dep.probes n
  rw [← u]
  apply loss ih t l w p mx ((Walk.step Walk.refl v).extend b)
  · rw [r',eq]
    exact probe_desc (by rw [P.right.width,w];omega) (n+1)
  intro z
  exact hi (by rw [m];exact t.early) (h.decrement w p m.symm s z)

theorem pop_bound (ih : BelowBound d e o) (t : Prepared P r K) (l : P.B.rho ≤ o)
    (h : High P r K) (w : P.S.n = x+1) (b : Blank P.S x) (n : Nat) :
    (P.A.probe n).rho < o := by
  have mx : P.m ≤ x := by have := h.live;omega
  have wa : P.A.n = x+d+1 := by rw [P.left.width,w];omega
  have wb : P.B.n = x+e+1 := by rw [P.right.width,w];omega
  let R : Scene d e := ⟨P.S.take x,P.A.take (x+d),P.B.take (x+e),P.a,
    P.left.trim mx (by omega),P.right.trim mx (by omega)⟩
  have v : Move P R id :=
    .here rfl ((take_same _ _).restrict (Nat.add_le_add_right mx _))
      ((take_same _ _).restrict (Nat.add_le_add_right mx _)) (.shorter w mx rfl)
  have z : R.B.rho < o := lt_of_lt_of_le
    (desc_lt (desc_take (by omega : x+e < P.B.n))) l
  have s : R.A.rho < o := lt_of_le_of_lt (ih (by simpa only [Addr.map_id,id_eq] using t.move v : Prepared R r K) (h.pop w b rfl rfl) z) z
  have a := (Opened.pop wa (P.left.blank mx b)).eq
  induction n with
  | zero => rw [probe,a.1];exact s
  | succ n g => rw [probe,a.2];exact g

theorem bound_probes (ih : BelowBound d e o) (n : Nat)
    (t : Prepared P r K) (h : High P r K) (l : P.B.rho ≤ o) :
    (P.A.probe n).rho < o := by
  induction n using Nat.strongRecOn generalizing P r K with
  | ind n hn =>
    obtain ⟨x,w⟩ : ∃ x, P.S.n = x+1 := ⟨P.S.n-1,by have := h.live;omega⟩
    have mx : P.m ≤ x := by have := h.live;omega
    rcases split_last P.S x with b|⟨L,y,p⟩
    · exact pop_bound ih t l h w b n
    cases n with
    | zero => exact front_bound ih t l h w p
    | succ n =>
      rw [probe]
      have wb : 0 < P.B.n := by rw [P.right.width,w];omega
      rcases Nat.lt_or_ge y P.m with a|a
      · obtain ⟨Q,R,f,q,s,c,z,v,b,g,u,j⟩ := keep_twice w mx p a
        have l' := first_bound ih t l h w p q s c z v
        rw [← u]
        exact hn n (Nat.lt_succ_self n) (t.move b)
          (h.rebase g b.maps.at_m) (by rw [j];exact l')
      · obtain ⟨Q,q,m,v,a',b',_⟩ := keep_deep w p a
        have early := t.early
        have h' := h.decrement w p m.symm v.start (by omega)
        rw [← a']
        exact hn n (Nat.lt_succ_self n) (by simpa only [Addr.map_id,id_eq] using t.move q : Prepared Q r K) h'
          (by rw [b',(opened wb).next];exact l)

theorem High.compare (h : High P r K) (t : Prepared P r K) : P.A.rho ≤ P.B.rho := by
  suffices aux : ∀ o, ∀ ⦃Q : Scene d e⦄ ⦃r : ℕ⦄ ⦃K : Addr⦄,
      Prepared Q r K → High Q r K → Q.B.rho ≤ o → Q.A.rho ≤ Q.B.rho by
    exact aux _ t h le_rfl
  intro o
  induction o using Ordinal.lt_wf.induction with
  | h o ih =>
    have lower : BelowBound d e o :=
      fun ⦃Q r K⦄ a b v => ih _ v a b le_rfl
    intro Q r K a b l
    rcases lt_or_eq_of_le l with u|u
    · exact lower a b u
    rw [u]
    exact le_of_probes fun n => bound_probes lower n a b l

end Scene
end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Scene.High.compare

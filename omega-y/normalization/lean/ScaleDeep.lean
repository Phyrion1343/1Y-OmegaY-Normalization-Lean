import ScaleRemedy

/-!
Moving a probe through the shared suffix. Once the active root is inside the suffix, no private column is duplicated.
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
variable {x y : ℕ} {L : Addr}

/-- The active root is in the common suffix. Subsequent virtual
copies do not duplicate the private interval. -/
def Deep (P : Scene d e) :=
  ∃ x L y, P.S.n = x+1 ∧ Peak P.S x L y ∧ P.m ≤ y

theorem front_copy (w : P.S.n = x+1) (l : P.m ≤ x) (p : Peak P.S x L y) :
    ∃ Q, Move P Q id ∧ Q.m = P.m ∧ Q.S = p.down ∧
      Q.A = P.A.front ∧ Q.B = P.B.front := by
  have wa : P.A.n = x+d+1 := by rw [P.left.width,w];omega
  have wb : P.B.n = x+e+1 := by rw [P.right.width,w];omega
  obtain ⟨V,v,_⟩ := (P.left.peak l p).virtual_exists
  obtain ⟨U,u,_⟩ := (P.right.peak l p).virtual_exists
  exact ⟨⟨_,_,_,P.a,P.left.down l p,P.right.down l p⟩,
    .here rfl ((P.left.peak l p).down_same.restrict (Nat.add_le_add_right l _))
      ((P.right.peak l p).down_same.restrict (Nat.add_le_add_right l _)) (.seam w l p rfl),
    rfl,rfl,(Opened.copy wa _ v).eq.1.symm,(Opened.copy wb _ u).eq.1.symm⟩

theorem keep_deep (w : P.S.n = x+1) (p : Peak P.S x L y) (o : P.m ≤ y) :
    ∃ Q, Move P Q id ∧ Q.m = P.m ∧ Virtual p Q.S ∧
      Q.A = P.A.keep ∧ Q.B = P.B.keep ∧ Deep Q := by
  have l := Nat.le_trans o (Nat.le_of_lt p.left)
  have wa : P.A.n = x+d+1 := by rw [P.left.width,w];omega
  have wb : P.B.n = x+e+1 := by rw [P.right.width,w];omega
  obtain ⟨V,v,_⟩ := (P.left.peak l p).virtual_exists
  obtain ⟨U,u,_⟩ := (P.right.peak l p).virtual_exists
  obtain ⟨T,t,a⟩ := P.left.inside_virtual l p v o
  obtain ⟨T',t',b⟩ := P.right.inside_virtual l p u o
  have eq := t.unique t'
  subst T'
  let Q : Scene d e := ⟨T,V,U,P.a,a,b⟩
  refine ⟨Q,.here rfl ?_ ?_ (.kept w l p t.start (.inl ⟨o,t⟩)),rfl,t,
    (Opened.copy wa _ v).eq.2.symm,(Opened.copy wb _ u).eq.2.symm,?_⟩
  · exact (v.start.restrict (by omega)).trans ((P.left.peak l p).down_same.restrict (by omega))
  · exact (u.start.restrict (by omega)).trans ((P.right.peak l p).down_same.restrict (by omega))
  exact ⟨_,_,_,t.last,t.peak,by rw [t.first];exact l⟩

theorem Deep.probes (t : Deep P) (n : Nat) :
    ∃ Q, Walk P Q id ∧ Q.m = P.m ∧ Q.A = P.A.probe n ∧ Q.B = P.B.probe n ∧
      (∀ {r K}, r < P.m → High P r K → High Q r K) := by
  induction n generalizing P with
  | zero =>
    obtain ⟨x,L,y,w,p,a⟩ := t
    obtain ⟨Q,h,m,s,l,u⟩ := front_copy w (Nat.le_trans a (Nat.le_of_lt p.left)) p
    have walk := Walk.step Walk.refl h
    refine ⟨Q,walk,m,l,u,?_⟩
    intro r K v z
    exact z.decrement w p m.symm (by rw [s];exact .refl _ _) (by omega)
  | succ n ih =>
    obtain ⟨x,L,y,w,p,a⟩ := t
    obtain ⟨Q,h,m,s,l,u,z⟩ := keep_deep w p a
    obtain ⟨R,t',w',l',u',h'⟩ := ih z
    have walk := (Walk.step Walk.refl h).extend t'
    refine ⟨R,walk,w'.trans m,by rw [l',l];rfl,by rw [u',u];rfl,?_⟩
    intro r K v b
    exact h' (by omega) (b.decrement w p m.symm s.start (by omega))



theorem keep_twice (w : P.S.n = x+1) (l : P.m ≤ x) (p : Peak P.S x L y)
    (o : y < P.m) :
    ∃ (Q R : Scene d e) (f : (ℕ → ℕ)), Move P Q id ∧ Q.m = P.m ∧
      Same Q.S p.down (x+1) ∧ Deep Q ∧ Q.B = P.B.keep ∧
      Move P R f ∧ Rebase P.S R.S f P.m ∧ R.A = P.A.keep ∧ R.B = Q.A := by
  have wa : P.A.n = x+d+1 := by rw [P.left.width,w];omega
  have wb : P.B.n = x+e+1 := by rw [P.right.width,w];omega
  obtain ⟨V,v,_⟩ := (P.left.peak l p).virtual_exists
  obtain ⟨U,u,_⟩ := (P.right.peak l p).virtual_exists
  obtain ⟨H,T,N,th,tu,ts,ha,ub,nv,nh,sn,av,bh,sk,bt,tw⟩ :=
    mix P.left P.right w l p o v u
  let f := twice y (x-y) P.m d
  have fm : f P.m = f P.a+1 := (linear_twice l o).succ (Nat.le_refl _)
  let Q : Scene d e := ⟨T,H,U,P.a,th,tu⟩
  let R : Scene d e := ⟨N,V,H,f P.a,by rw [← fm];exact nv,by rw [← fm];exact nh⟩
  refine ⟨Q,R,f,.here rfl ha ub (.kept w l p ts (.inr ⟨o,bt,tw⟩)),rfl,ts,?_,
    (Opened.copy wb _ u).eq.2.symm,.there w l p o rfl sn av bh sk,sn,
    (Opened.copy wa _ v).eq.2.symm,rfl⟩
  have a : y < x+e := by omega
  have b := bt.peak (Single.push a _) (P.right.peak l p)
  refine ⟨_,_,_,?_,b,?_⟩
  · change T.n = push y (x-y) (x+e)+1
    rw [push_right (Nat.le_of_lt a),tw]
  · change P.m ≤ push y (x-y) (push P.m e y)
    rw [push_left o,push_at];omega

end Scene
end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Scene.keep_twice

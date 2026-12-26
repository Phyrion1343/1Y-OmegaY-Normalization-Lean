import OmegaDomain

/-!
An arbitrary finite cutoff suffices to compare the incoming
edges of two physical columns. All dimension bounds below are local.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {F : Frame} {x y z i j q r : Fin F.width} {a b c : Row} {k : Nat}

def SmallRow (K : Nat) (a : Row) : Prop := ∀ t, K < t → a.coeff t = 0

theorem SmallRow.mono {K : Nat} (s : SmallRow K b) (l : a ≤ b) : SmallRow K a :=
  (Small.mono (show Small K (b.coeff K) b from ⟨s,le_rfl⟩) l le_rfl).1

variable {K : Nat} {u v p r : F.Node}

def fuel (K : Nat) (p u : F.Node) : Nat :=
  (K+1) * (F.length p.1 - p.2.val) - Row.jump (F.height u) (F.height p)

theorem fuel_less (n : F.Normal) (w : F.P u = some p) (t : F.upper u = some v)
    (e : (F.cell v).left = some (ref p)) (f : F.Q v = some r)
    (s : SmallRow K (F.height v)) :
    r.1 = p.1 ∧ fuel K r v < fuel K p u := by
  obtain ⟨z,a,_,_,g,i,_⟩ := Q_spec n.toOrdered f
  have eq : z = p := by
    have y := Option.some.inj (a.symm.trans e)
    apply Option.some.inj (show some z = some p by rw [← F.lookup_ref z,y,F.lookup_ref])
  subst z
  have upper : F.height v = Row.bump (F.height p) (Row.jump (F.height u) (F.height p)) := by
    rw [← aboveHeight_of_upper t,n.above_row w,Row.B,Row.bump_eq_of_jump_le
      (a:=F.height u) (b:=F.height p) le_rfl]
  have one : Row.jump (F.height u) (F.height p) ≤ K := by
    by_contra! k
    have b := s _ k
    rw [upper,Row.coeff_bump_at] at b
    omega
  refine ⟨g,?_⟩
  rcases lt_or_eq_of_le i with l|l
  · unfold fuel
    have len := congrArg F.length g
    have gap := r.2.isLt
    have hi : F.length r.1 - r.2.val + 1 ≤ F.length p.1 - p.2.val := by omega
    have hh := Nat.mul_le_mul_left (K+1) hi
    rw [Nat.mul_add,Nat.mul_one] at hh
    omega
  have same : r = p := by
    rcases r with ⟨x,k⟩
    dsimp only at g
    subst x
    exact congrArg (fun h => Sigma.mk p.1 h) (Fin.ext l.symm)
  subst r
  unfold fuel
  rw [upper,Row.jump_comm (Row.bump _ _),Row.jump_bump]
  have ip := Nat.le_mul_of_pos_right (K+1) (show 0 < F.length p.1 - p.2.val from Nat.sub_pos_of_lt p.2.isLt)
  omega

theorem large_leg (n : F.Normal) {u p : F.Node} (r : Real u) (e : F.Q u = some p)
    (h : (fuel K p u + 1) * F.value (bottom n p.1) < F.value u) :
    ∃ a, ¬ SmallRow K a ∧ Leg F a p.1 u.1 := by
  have rp := Q_real n.toOrdered r e
  have pos := n.real_positive p rp
  have le := value_bottom_le n rp
  rw [Nat.succ_mul] at h
  have w := (P_iff n.toOrdered).mpr ⟨p,e,Hit.here pos (by omega)⟩
  obtain ⟨v,t⟩ := n.upper_of_parent w
  obtain ⟨z,eq,_,g,d⟩ := n.upper_step u v r t
  have cz := Option.some.inj (eq.symm.trans w)
  subst z
  by_cases s : SmallRow K (F.height v)
  · obtain ⟨y,f⟩ := Q_exists_of_left n.toOrdered ⟨_,d⟩
    obtain ⟨c,b⟩ := fuel_less n w t d f s
    have rv : Real v := by unfold Real; rw [(upper_spec t).2]; omega
    have q : (fuel K y v + 1) * F.value (bottom n y.1) < F.value v := by
      rw [c]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right (F.value (bottom n p.1)) b) (by omega)
    rw [← c,← (upper_spec t).1]
    exact large_leg n rv f q
  exact ⟨_,s,u,p,rfl,rfl,w,aboveHeight_of_upper t⟩
termination_by F.value u
decreasing_by omega


def Behind (F : Frame) (K : Nat) (i j : Nat) : Prop :=
  ∀ {r a}, r < i → SmallRow K a → Walk F a r j → ¬ Walk F a r i →
    ∃ s b, r < s ∧ s < i ∧ SmallRow K b ∧ Walk F b s i ∧ ¬ Walk F b s j

def Sorted (F : Frame) (K : Nat) : Prop := ∀ {i j}, i < j → Behind F K i j

theorem pre_sorted {A B : Canonical.Mountain} {m : Nat}
    (n : (Frame.ofMountain A).Normal) (g : (Frame.ofMountain B).Normal)
    (s : Shared A B m) (o : Sorted (Frame.ofMountain A) K)
    {i j : Nat} (l : i < j) (e : j < m) :
    Behind (Frame.ofMountain B) K i j := by
  intro r a t small h f
  obtain ⟨p,b,rp,pi,z,w,u⟩ := o l t small ((shared_walk n g s e).mpr h)
    (mt (shared_walk n g s (l.trans e)).mp f)
  exact ⟨p,b,rp,pi,z,(shared_walk n g s (l.trans e)).mp w,mt (shared_walk n g s e).mpr u⟩

theorem extend_sorted {A B : Canonical.Mountain} {m : Nat}
    (n : (Frame.ofMountain A).Normal) (g : (Frame.ofMountain B).Normal)
    (s : Shared A B m) (o : Sorted (Frame.ofMountain A) K)
    (w : B.size = m+1)
    (last : ∀ i, i < m → Behind (Frame.ofMountain B) K i m) :
    Sorted (Frame.ofMountain B) K := by
  intro i j l
  rcases lt_trichotomy j m with z|rfl|z
  · exact pre_sorted n g s o l z
  · exact last i l
  rintro r a _ _ ⟨_,v,_,cv,_⟩
  have e : v.val < B.size := v.isLt
  omega

theorem high_suffix (n : F.Normal) (s : Leg F a x y) (g : ¬ SmallRow K a)
    (c : x.val+1 = y.val) (o : ∀ i, i < x.val → Behind F K i x.val)
    (j : Nat) (l : j < y.val) : Behind F K j y.val := by
  intro r b t f h w
  have u : ∀ {v d}, v < x.val → SmallRow K d → (Walk F d v y.val ↔ Walk F d v x.val) :=
    fun e k => walk_inherit n (walk_iff.mpr (Path.one s)) e
      (le_of_not_gt (fun r => g (k.mono r.le)))
  have p := (u (show r < x.val by omega) f).mp h
  rcases Nat.eq_or_lt_of_le (show j ≤ x.val by omega) with rfl|lt
  · exact (w p).elim
  obtain ⟨i,d,ri,ij,e,v,q⟩ := o _ lt t f p w
  exact ⟨i,d,ri,ij,e,v,mt (u (ij.trans lt) e).mp q⟩

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.large_leg

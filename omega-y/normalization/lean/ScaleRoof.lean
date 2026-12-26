import ScaleGuard

/-!
How the lip of a peak bounds every new reference, including a positive self degree and the empty prefix.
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
variable {K : Addr} {A X : Table} {c n : ℕ}
def swap (P : Scene d e) : Scene e d := ⟨P.S,P.B,P.A,P.a,P.right,P.left⟩

theorem Guard.swap (t : Guard P K c) : Guard P.swap K c :=
  ⟨t.shape,t.pos,t.before,t.common,fun a => (t.both a).symm⟩

theorem Guard.at_end (h : K.Valid) (p : K ≠ .sky) (r : K.q = P.a)
    (l : ∀ {k}, Used P k → k ≤ K) : Guard P K P.m := by
  refine ⟨h,p,le_rfl,⟨by rw [r];exact Nat.lt_succ_self _,?_⟩,fun w => (lt_irrefl _ w).elim⟩
  intro k i j _ a b z
  have e := a.antisymm (r.symm ▸ Nat.le_of_lt_succ b)
  exact ⟨e.symm,l ⟨j,by rwa [← r,e]⟩⟩

def Supports (P : Scene d e) (X : Table) (n : Nat) :=
  ∀ ⦃B : Table⦄ ⦃f : ℕ → ℕ⦄, Span P.S B f P.m →
  (∀ {K c}, Guard P K c → Clear B f K) →
    ∀ ⦃k i u⦄, Group f P.a i → B k i (f P.a) → Used P u → k < u.map f →
      X.Covered f P.a (P.a+n) k

theorem Supports.swap (t : Supports P X n) : Supports P.swap X n := by
  intro B f h c
  exact t h (fun x => c x.swap)

theorem Supports.within (t : Supports P X n) (w : Walk P Q f) (s : Same A Q.S Q.m) :
    Within X A f P.a n := by
  have z := w.maps.base.target s.symm (fun j l => (w.maps.base.strict l).trans_eq w.maps.at_m)
  intro k i h b
  obtain ⟨u,v,g⟩ := w.tracks.gap h ((s (by rw [w.maps.at_a];exact Nat.lt_succ_self _)).mp b)
  exact t z (fun q => q.on w s) h b v g

theorem Supports.all (h : ∀ {k}, Used P k → X k P.a (P.a+n)) : Supports P X n :=
  fun ⦃_ _⦄ _ _ ⦃_ _ _⦄ _ _ u z => ⟨_,h u,z.le⟩

/-- A possible strict rounding to the ceiling needs a cut only when the ceiling
ends in degree zero, is actually used, and has its last root left of the anchor. -/
theorem Supports.roof (v : Loc P.S P.a K)
    (s : ∀ {k}, Loc P.S P.a k → k < K → X k P.a (P.a+n))
    (b : ∀ {k}, Used P k → k ≤ K.lip P.a)
    (cut : K.deg = 0 → K.q < P.a → Used P K → ∃ c, Guard P K c) : Supports P X n := by
  intro B f h c k i u _ t w e
  have z := h.strict
  have l : k < K.map f := by
    have a := e.trans_le ((Addr.strict z).monotone (b w))
    rcases Addr.lip_cases (h:=K) (a:=P.a) with r|⟨M,j,r,y⟩
    · rwa [r] at a
    rw [y] at a
    rw [r,Addr.map_tip]
    exact Addr.lt_tip (valid t) ((Table.size t).trans (lt t)) a _
  obtain ⟨x,r,y,q⟩ := (h.round (Nat.lt_succ_self P.a)).iff_le z (dest t) v.valid l.le
  refine ⟨x,s r (q.lt_of_ne ?_),y.cap⟩
  rintro rfl
  have d := (y.new l.ne).2
  have eq : x.lip P.a = x := by
    rcases Addr.lip_cases (h:=x) (a:=P.a) with m|⟨_,_,m,_⟩
    · exact m
    rw [m,Addr.deg_tip] at d;omega
  have m : ∀ {j}, Used P j → j ≤ x := fun p => (b p).trans_eq eq
  have a : x = u := ((y.iff_le z (by obtain ⟨_,a⟩ := w;exact valid a)).mp e.le).antisymm (m w)
  have p : Clear B f x := by
    rcases v.root.eq_or_lt with p|p
    · exact c (Guard.at_end v.valid v.pos p m)
    obtain ⟨_,g⟩ := cut d p (a.symm ▸ w)
    exact c g
  exact l.ne (p.at_col h (Nat.lt_succ_self _) v.root (dest t) y)

end Scene
end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Scene.Supports.roof

import ScaleSaturated

/-!
Only an absent but locally available address needs a guard. This version of the reference bound is stable under walks and local inserts.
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
variable {K : Addr} {X : Table} {n : ℕ}

def Robust (P : Scene d e) (X : Table) (n : Nat) :=
  ∀ ⦃B : Table⦄ ⦃f : ℕ → ℕ⦄, Span P.S B f P.m →
  (∀ {K c}, Guard P K c → Loc P.S P.a K → ¬ X K P.a (P.a+n) → Clear B f K) →
    ∀ ⦃k i u⦄, Group f P.a i → B k i (f P.a) → Used P u → k < u.map f →
      X.Covered f P.a (P.a+n) k

theorem Robust.supports (h : Robust P X n) : Supports P X n :=
  fun ⦃_ _⦄ t c => h t (fun w _ _ => c w)

theorem Robust.roof (v : Loc P.S P.a K)
    (s : ∀ {k}, Loc P.S P.a k → k < K → X k P.a (P.a+n))
    (b : ∀ {k}, Used P k → k ≤ K.lip P.a)
    (cut : K.deg = 0 → K.q < P.a → Used P K → ∃ c, Guard P K c) : Robust P X n := by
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
  refine ⟨x,?_,y.cap⟩
  rcases q.eq_or_lt with q|q
  swap; · exact s r q
  by_contra miss
  revert q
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
    · exact c (Guard.at_end v.valid v.pos p m) v miss
    obtain ⟨_,g⟩ := cut d p (a.symm ▸ w)
    exact c g v miss
  exact l.ne (p.at_col h (Nat.lt_succ_self _) v.root (dest t) y)

theorem Proper.robust (o : Proper P) (h : Secured P.S X P.m P.a n) : Robust P X n := by
  rcases h with h|⟨K,v,b,t,u⟩
  · exact fun ⦃_ _⦄ _ _ ⦃_ _ _⦄ _ _ u z => ⟨_,h (used_iff.mp u),z.le⟩
  exact .roof v b (fun z => t (used_iff.mp z)) (fun l q z =>
    o.cut v.valid v.pos (Nat.lt_succ_of_le v.root) (u l q (used_iff.mp z)))

theorem Robust.transfer (h : Robust P P.lhs n) (m : Mapped P Q f)
    (along : ∀ {k}, Used Q k → ∃ u, Used P u ∧ k ≤ u.map f)
    (guards : ∀ {K c}, Guard P K c → Loc P.S P.a K → ¬ P.lhs K P.a (P.a+n) →
      (∃ b, Guard Q (K.map f) b) ∧ Clear Q.S f K)
    (len : P.a+n < P.lhs.n) : Robust Q Q.lhs n := by
  intro B g z clear k i u o b t l
  have r := m.base.strict
  have s := m.base.join z (fun _ e => (r e).trans_eq m.at_m)
  have c : ∀ {K c}, Guard P K c → Loc P.S P.a K → ¬ P.lhs K P.a (P.a+n) →
      Clear B (g ∘ f) K := by
    intro L j a v w
    obtain ⟨⟨_,y⟩,p⟩ := guards a v w
    apply p.comp _ r z ((r a.lt).trans_eq m.at_m)
    apply clear y
    · rw [← m.at_a];exact m.base.loc_map (Nat.lt_succ_self _) v
    intro q
    rw [← m.at_a,← m.linear.add (Nat.le_refl _)] at q
    exact w (m.left.packed.reflect len q)
  obtain ⟨j,p,e⟩ := along t
  rw [← m.at_a] at o b ⊢
  have v := o.comp (Group.last r _) z.strict
  obtain ⟨a,w,y⟩ := h s c v b p (by
    rw [← Addr.map_map];exact l.trans_le ((Addr.strict z.strict).monotone e))
  rw [← m.linear.add (Nat.le_refl _)]
  exact ⟨_,m.left.injects.apply w,by rw [Addr.map_map];exact y⟩

theorem Robust.walk (h : Robust P P.lhs n) (w : Walk P Q f)
    (len : P.a+n < P.lhs.n) : Robust Q Q.lhs n :=
  h.transfer w.maps w.tracks.along (fun u _ _ => u.walk w) len

end Scene
end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Scene.Robust.transfer
#print axioms OmegaY.Normalization.Scale.Table.Scene.Proper.robust

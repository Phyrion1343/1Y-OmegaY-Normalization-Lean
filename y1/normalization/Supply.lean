import Absorb
import Anchor

/-! # Fitting a controller after an arbitrary child, uniformly at the cut -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {F G U X Y : Table} {x K r y c : Nat} {f : Stretch}

/-- The cut c is just before the part to be repeated. A child of F
uniformly dominates the controller G at that cut. -/
structure Supply (F G : Table) (c : Nat) : Prop where
  size : c ≤ G.n
  same : Same F G c
  cap : ∃ R, Goes R F ∧ Uniform G R c
  cut : ∃ x K r y, ∃ p : Peak F x K r y, F.n = x+1 ∧
    (Touch F c x ∨ (c = x ∧ Touch p.down y x))

namespace Supply
theorem of_desc {p : Peak F x K r y} (h : Desc G F) (s : c ≤ G.n)
    (t : Same F G c) (w : F.n = x+1)
    (b : Touch F c x ∨ (c = x ∧ Touch p.down y x)) : Supply F G c := by
  refine ⟨s,t,?_,x,K,r,y,p,w,b⟩
  cases h with
  | single a => exact ⟨_,a,Uniform.refl _ _⟩
  | tail h a => exact ⟨_,a,Desc.uniform h _⟩

theorem before (h : Supply F G c) : c < F.n := by
  obtain ⟨x,K,r,y,p,w,t⟩ := h.cut
  rcases t with z|⟨z,_⟩
  · have := z.lt; omega
  · omega

theorem change (h : Supply F G c) (a : Rebase F X f c) (b : Rebase G Y f c)
    (t : Same X Y (f c)) : Supply X Y (f c) := by
  refine ⟨b.before,t,?_,?_⟩
  · obtain ⟨R,v,u⟩ := h.cap
    obtain ⟨l,r⟩ := v.start h.before
    obtain ⟨Z,z,q⟩ := a.change l r
    obtain ⟨C,g,s⟩ := a.reserve h.before v z q
    exact ⟨C,g,(u.change b z).trans s z.before (q.trans t)⟩
  · obtain ⟨x,K,r,y,p,w,u⟩ := h.cut
    have l : c ≤ x := by have := h.before; omega
    have v := a.peak l p
    refine ⟨_,_,_,_,v,a.end_eq l w,?_⟩
    rcases u with z|⟨z,d⟩
    · exact .inl (z.map a.injects)
    · exact .inr ⟨congrArg f.up z,d.map (a.injects.both_down p v rfl)⟩

/-- Beneath F one can fit an arbitrary specified child as a prefix,
followed by the independent tail of G. -/
theorem append (h : Supply F G c) (u : Goes U F) :
    ∃ T b, Ins G T c b ∧ U.n ≤ c+b ∧ Same T U U.n ∧ T.rho < F.rho := by
  obtain ⟨x,K,r,y,p,w,t⟩ := h.cut
  obtain ⟨R,v,z⟩ := h.cap
  obtain ⟨C,q,l,g,_⟩ := p.long_child w (max R.n U.n)
  have k := h.before
  have b : c+(C.n-c) = C.n := by omega
  have cg : Same C G c := (q.start k).2.trans h.same
  obtain ⟨D,d,e⟩ := Ins.build (Same.refl C c) (d:=C.n-c) (by omega) (by omega)
  obtain ⟨T,a,s⟩ := Ins.build cg (d:=C.n-c) (by omega) h.size
  have dl := two_branches (p:=p) w q d b.symm (by rw [b] at e; exact e) t l
  have right : Uniform G C c :=
    z.trans (Uniform.initial (p.nested w v q (by omega)) (by omega) c)
      (v.start k).1 ((v.start k).2.trans h.same)
  have comp : T.rho ≤ D.rho :=
    (right.change a.rebase d.rebase).apply a.rebase.before d.rebase.before
      (by change Same T D (push c (C.n-c) c); rw [push_base]; exact s.trans e.symm)
  exact ⟨T,_,a,by omega,(s.restrict (by omega)).trans (p.nested w u q (by omega)).symm,
    lt_of_le_of_lt comp dl⟩
end Supply

end OneY.Normalization.Table

#print axioms OneY.Normalization.Table.Supply.append

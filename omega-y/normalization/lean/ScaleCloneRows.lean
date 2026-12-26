import ScaleCloneEdge

/-!
The restrictions on the old endpoint of a newly created mark.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W D U V : Table}
  {i j q d t u v x y a b c r p m n g s z w e f : Nat}
  {K J H P k l L R Q M N : Addr}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
local notation "μ" => push a 1
local notation "π₀" => pull a 1

theorem Slide.next_follows (v : Slide A B a 1 n) (t : j < n) (l : a < j)
    (b : B k a (j+1)) : B k (a+1) (j+1) := by
  have q := Group.pushPull a 1 a
  rw [pull_gap le_rfl (Nat.le_succ _)] at q
  rw [← push_right l.le] at b
  obtain ⟨f,d⟩ := v.back t l q b
  rw [← push_at,← push_right l.le]
  exact (v.member t l (Group.last v.strict a)).mpr ⟨.self f.arrive,d⟩
namespace Division
variable (v' : Division A B a H x)
include v'
theorem face_clone : Faces B a (a+1) := by
  intro k t w b n
  have l := w.lt
  have m := v'.closed (Nat.lt_succ_self _) (Nat.succ_le_succ v'.left.le) w
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have r : a < j := by omega
  rcases (show j ≤ x by omega).eq_or_lt with eq|eq
  case inr => exact (n (v'.slide.next_follows eq r b)).elim
  subst j
  refine ⟨v'.stops (Nat.lt_succ_self _) (Nat.succ_le_succ v'.left.le),?_⟩
  intro L z p
  obtain ⟨K,y,R,u,e⟩ := v'.ending
  obtain ⟨rfl,rfl⟩ := p.unique e.top
  obtain ⟨Y,v,f⟩ := e.info
  by_contra! g
  rcases e.shape with ⟨s,h⟩|⟨_,h,_⟩
  case inr => omega
  have q := (v.peak (.push r 1) e.old)
  rw [push_right r.le,← s] at q
  have u' : L ≤ K.map (μ) := h.elim (fun t => t.le)
    (fun t => t.1.trans_le (map_up v.strict _))
  have c := (p.before g).mp b
  have d := (q.before g).mpr ⟨(f.trim.pre p.left).mp c.1,c.2.trans u'⟩
  have r' := v.next_follows (Nat.lt_succ_self _) r d
  rcases (f.trim.missing (Nat.lt_succ_self _) r' n).2.2 with
    ⟨_,_,_,q',t⟩|⟨_,_,z'⟩
  · exact t.not_ge (c.2.trans_eq q')
  omega

theorem clone_rows : OldRows B a (a+1) := by
  intro P j t k w l h e b g
  have m := v'.closed (Nat.lt_succ_self _) (Nat.succ_le_succ v'.left.le) h
  have z := h.lt
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have l' : a ≤ i := by omega
  have p := Table.valid w
  have eq : (P.tip a 0).map (μ) = P.tip (a+1) 0 := by
    rw [Addr.map_tip,map_left p.1 p.2.1,push_at]
  have f := round_start p (Table.pos w) rfl rfl (Nat.zero_lt_succ 0)
  have c := v'.old_image l' (by omega : u ≤ x) e.bit
    (K:=P.tip a 0) ⟨p,g.le.trans_eq eq.symm,
      fun v y => (f.least v y).trans_le b,fun _ => ⟨Table.pos w,rfl⟩⟩
  have n : ¬ B ((P.tip a 0).map (μ)) (μ i) (u+1) := by
    rw [eq,push_right l']
    exact fun v => g.not_ge (e.high v)
  obtain ⟨rfl,y,M,q,r,_⟩ := v'.image_miss l' (by omega) c n
  have peak : Peak B (u+1) (P.tip a 0) q := r.lower rfl rfl w ▸ r.top
  have ht := le_antisymm (peak.high e.bit).1 b
  have l'' := v'.stops (Nat.lt_succ_self _) (Nat.succ_le_succ v'.left.le)
  exact ⟨ht,fun _ => ⟨l'',_,peak⟩,fun _ => ⟨l''.leaf (.inr h),_,peak⟩⟩

theorem high_end (o : Ordered A) (b : B (P.tip a 0) a (a+1)) :
    EndAt B (a+1) (P.tip (a+1) 0) (x+1) := by
  have v := v'.left
  have c := (shiftMono a 1).monotone (v'.cap b)
  have f := Table.valid b
  rw [Addr.map_tip,map_left f.1 f.2.1,push_at] at c
  obtain ⟨_,e,w⟩ := v'.end_path.child
  have k := v'.high_child o e
  rw [renew_map (Table.valid v'.link) (le v'.link) (Nat.le_succ _),
    show a.succ-a = 1 by omega] at k
  exact ⟨(k.lower_key c).trans w,by
    rintro ⟨_,l,u⟩
    have := v'.closed (Nat.lt_succ_self a) (Nat.succ_le_succ v.le) u.path
    omega⟩

theorem shield_clone (o : Ordered A) : Shields B a (a+1) := by
  intro P t b e y
  obtain rfl := e.unique (v'.high_end o b)
  obtain ⟨K,j,L,z,h⟩ := v'.ending
  obtain ⟨_,p⟩ := y
  obtain ⟨rfl,_⟩ := p.unique h.top
  exfalso
  rcases h.shape with ⟨_,f|⟨g,_,_,u⟩⟩|⟨_,_,_,u⟩
  · have w := Table.valid b
    have g : K = P.tip a 0 := by
      apply (shiftMono a 1).injective
      rw [Addr.map_tip,map_left w.1 w.2.1,push_at,← f]
    subst K
    exact (Nat.succ_ne_self _ (congrArg Addr.q (h.lower rfl rfl b)))
  · rw [← g] at u;exact Nat.not_succ_le_self _ (le u)
  exact Nat.not_succ_le_self _ (le u)

theorem mark (o : Ordered A) (l : Static A a H) (r : Admissible a H) :
    Mark B a (a+1) H :=
  ⟨v'.clone,fun ⦃_ _⦄ t => (v'.earlier t).symm,
    v'.self_edge,l.change v'.same (Nat.lt_succ_self _),r,
    fun ⦃_⦄ c _ => v'.high_child o c,v'.face_clone,v'.clone_rows,v'.shield_clone o⟩

end Division

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Division.mark

import ScaleAfterHead

/-!
A new child in an unchanged prefix forces a strictly higher old grade, hence a short interval.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C X Y Z F G S T W : Table}
  {i j q d t u v x y a b c r p m n g s z e M N D L : Nat}
  {K J H P k l R Q U V : Addr}
  {o o' p₀ f : ℕ → ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
variable {h h' : Bar}
variable {w : Gate A} {plan : Plan w}
theorem Plan.Pick.short_span (p' : plan.Pick i K) (l : i < w.a)
    (z : Source A o n M L g) (m : Chart B p₀ n M) (ps : Labels w o p₀)
    (v : Same B A w.x) (s : Zone B p₀ n i h t) (e : g ≤ h.grade B p₀ n M i)
    (d' : Division A S i K j) (u : plan.cutAt ≤ j) (q : h.cut A i K) :
    w.x ≤ i+L := by
  have g' := p'.within u d'
  have a := w.current
  have b := Nat.lt_trans l w.cut
  have k := d'.high.1.path.live w.valid
  have y : h.rate B p₀ n i < price A o i K := by
    cases h with
    | base =>
      exact lt_of_le_of_lt (z.toChart.pre_fee v b k
        (fun j t => ps.left j (by omega))) (z.toChart.split_above p' k)
    | row H =>
      have f : Loc A i H := (v.loc b).mp s.valid.1.1
      change H < K ∨ H = K ∧ ¬Static A i H at q
      have ht := q.resolve_right (fun e => e.2 (e.1.symm ▸ p'.static))
      change price B p₀ i H < _
      rw [v.pre_price b (fun j t => ps.left j (by omega)) f]
      exact WithBot.coe_lt_coe.mpr (p'.barrier.strict z.tags z.ord k f ht)
  obtain ⟨_,_,f,d,_⟩ := d'.high.1
  have pool := z.tags.pool z.ord k p'.location (z.levels (Table.lower f p'.location d.le))
  have v' : g < (Bar.row K).grade A o n M i :=
    Nat.lt_of_le_of_lt e (grade.lt (ps.left _ l.le).le pool y)
  have := z.short d'.high.1.under (show (Bar.row K).allowed A i from ⟨p'.location,p'.proper⟩) v'
  omega

theorem Assembly.suffix_case (a' : Assembly plan S F B c)
    (z : Source A o n M L g) (m : Chart B p₀ n M) (ps : Labels w o p₀)
    (s : Zone B p₀ n i h t) (e : g ≤ h.grade B p₀ n M i) (l : i ≤ w.a) :
    ∃ b, ∀ ⦃j⦄, F.n ≤ j → j ≤ t → Child B i j →
      (j = F.n ∧ (i = w.a ∨ w.x ≤ i+L)) ∨
      (w.a < j-F.n+b ∧ Child A i (j-F.n+b) ∧ Strong A i h (j-F.n+b)) := by
  have f := a'.paste.size
  have y := Bar.allowed_of_valid s.valid
  have v := Bar.change_allowed y a'.pre.symm (Nat.lt_of_le_of_lt l w.cut)
  have t' := plan.first
  rcases a'.shape with ⟨eq,_,_,ins⟩|⟨K,b,p',q,d',_⟩
  · subst c
    refine ⟨plan.cutAt,?_⟩
    intro j k w' u
    obtain ⟨_,g',m'⟩ := a'.bring k u l (s.under.at_child m.ord u w') y
    right
    have pl := Nat.lt_succ_of_le l
    have eq : j-F.n+plan.cutAt =
        push (w.a+1) (plan.cutAt-(w.a+1)) (j-(F.n-(w.a+1))) := by
      rw [push_right (by omega : w.a+1 ≤ j-(F.n-(w.a+1)))];omega
    exact ⟨by omega,by rw [eq];exact (ins.left_branch pl).mpr g',
      by rw [eq];exact (ins.left_strong pl (Bar.change_allowed v ins.same.symm pl)).mpr m'⟩
  refine ⟨c,?_⟩
  intro j k w' u
  obtain ⟨ic,g',m'⟩ := a'.bring k u l (s.under.at_child m.ord u w') y
  rw [show j-(F.n-(c+1)) = j-F.n+c+1 by omega] at g' m'
  rcases Nat.eq_or_lt_of_le k with f'|f'
  · subst j
    rw [Nat.sub_self,Nat.zero_add] at g' m'
    have eq := g'.only_parent d'.clone
    subst c
    refine .inl ⟨rfl,?_⟩
    rcases Nat.eq_or_lt_of_le l with e'|e'
    · exact .inl e'
    have b' := (h.change_cut d'.same.symm (Nat.lt_succ_self _)).mp (d'.self_edge.strong m')
    exact .inr (p'.short_span e' z m ps a'.pre s e d' q b')
  have a := d'.early_child ic v g' m' (by omega)
  exact .inr ⟨by have := a.1;omega,a.2⟩

end Table

end OmegaY.Normalization.Scale

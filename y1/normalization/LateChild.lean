import Redirect
import AfterHead

/-! # An extra child on a split forces the first edit into bounded distance -/
namespace OneY.Normalization.Table
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {A B X Y Z F S T W : Table} {i j k q d t u v x y a b c r p m n L K J H g s z : Nat} {o p₀ : Nat → Nat} {M N D U V R : Nat}

variable {w : Gate A} {plan : Plan w} {h : Bar}

theorem Plan.Pick.self (f : plan.Pick c K r) (l : c < w.a) : r = c := by
  cases f with
  | low => rfl
  | inherited => rfl
  | direct => omega

theorem Plan.Pick.short_span (p' : plan.Pick i K r) (l : i < w.a)
    (z : Source A o n M L g) (m : Chart B p₀ n M) (ps : Labels w o p₀)
    (v : Same B A w.x) (s : Span B p₀ n i h t) (e : g ≤ h.grade B p₀ n M i)
    (d' : Division A S i K r j) (u : plan.cutAt ≤ j) (q : h.cut A i K r) :
    w.x ≤ i+L := by
  have g' := p'.within u d'
  have a := w.current
  have b := Nat.lt_trans l w.cut
  have k := d'.high.1.path.live w.valid
  have r' := p'.self l
  subst r
  have y : h.rate B p₀ n i < price o n K i := by
    cases h with
    | base =>
      exact Nat.lt_of_le_of_lt (z.toChart.pre_fee v b k
        (fun j t => ps.left j (by omega))) (z.toChart.split_above p' k)
    | row H q' =>
      have f : RowAt B i H q' := s.valid.1
      have x := f.le
      change H < K ∨ H = K ∧ (q' < i ∨ q' = i ∧ HighAt A q' H i) at q
      change price p₀ n H q' < _
      rcases q with e'|⟨rfl,q''|⟨rfl,h'⟩⟩
      · exact price.up (m.tags (f.live m.ord (s.path.live m.ord))).bound e'
      · have d := m.lower_root s.valid (s.path.live m.ord) q''
        rw [ps.left _ (Nat.le_of_lt l)] at d
        unfold price;omega
      exact False.elim (p'.static h')
  have v' : g < (Bar.row K i).grade A o n M i :=
    Nat.lt_of_le_of_lt e (grade.lt (Nat.le_of_eq (ps.left _ (Nat.le_of_lt l))) y)
  have := z.short d'.high.1.under p'.at_row v'
  omega


theorem Assembly.suffix_case (a' : Assembly plan S F B c)
    (z : Source A o n M L g) (m : Chart B p₀ n M) (ps : Labels w o p₀)
    (s : Span B p₀ n i h t) (e : g ≤ h.grade B p₀ n M i) (l : i ≤ w.a) :
    ∃ b, ∀ ⦃j⦄, F.n ≤ j → j ≤ t → Child B i j →
      (j = F.n ∧ (i = w.a ∨ w.x ≤ i+L)) ∨
      (w.a < j-F.n+b ∧ Child A i (j-F.n+b) ∧ Strong A i h (j-F.n+b)) := by
  have f := a'.paste.size
  have y := Bar.allowed_of_valid s.valid
  have v := Bar.change_allowed y a'.pre.symm (Nat.lt_of_le_of_lt l w.cut)
  have t' := plan.first
  rcases a'.shape with ⟨eq,_,_,ins⟩|⟨K,r,b,p',q,d',_⟩
  · subst c
    refine ⟨plan.cutAt,?_⟩
    intro j k w' u
    obtain ⟨_,g',m'⟩ := a'.bring k u l (s.under.at_child m.ord u w') y
    right
    have pl := Nat.lt_succ_of_le l
    have eq : j-F.n+plan.cutAt =
        push (w.a+1) (plan.cutAt-(w.a+1)) (j-(F.n-(w.a+1))) := by
      rw [push_right _ (by omega : w.a+1 ≤ j-(F.n-(w.a+1)))];omega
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

end OneY.Normalization.Table

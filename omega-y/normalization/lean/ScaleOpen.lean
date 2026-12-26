import ScaleMappedPeak

/-!
At the moving root every new position lies below a real incoming
position from the gap. The seam bounds these rows strictly below the
mapped maximum.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {f s : ℕ → ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
local notation "μ" => push a d
local notation "π₀" => pull a d
local notation "ξ" => a+d
theorem map_up {f : ℕ → ℕ} (s : StrictMono f) (h : Addr) : h ≤ h.map f := by
  apply le_of_not_gt
  rw [Addr.lt_word,Addr.word_map]
  have q : ∀ y : Addr.Letter, Addr.replace f y ≤ y := by
    intro y
    have lt := s.id_le (OrderDual.ofDual (ofLex y).1)
    apply le_of_not_gt
    intro e
    rcases Prod.Lex.lt_iff.mp e with z|⟨_,z⟩
    · exact lt.not_gt z
    exact (lt_irrefl _ z)
  generalize h.word = w
  induction w with
  | nil => exact lt_irrefl _
  | cons c w ih =>
    rw [List.map_cons,List.cons_lt_cons_iff]
    exact fun e => e.elim (q c).not_gt (fun y => ih y.2)

theorem Slide.cut_real (v : A.Slide B a d n) (l : a < n)
    (p : B g g.q (μ a)) (e : g.q < a) :
    A g g.q a ∧ g.map (μ) = g :=
  ⟨(v.early l e).mp p,map_left (valid p) ((Addr.size_eq (pos p)).trans_le e)⟩

theorem Slide.cut_cases (v : A.Slide B a d n) (l : a < n) (w : Loc B (μ a) g) :
    (∃ h, Loc A a h ∧ g = h.map (μ)) ∨
       ∃ b, a ≤ b.q ∧ B b b.q (μ a) ∧ g ≤ b := by
  rcases w.atCol with p|⟨P,k,rfl,t⟩
  · rcases lt_or_ge g.q a with e|e
    · obtain ⟨c,m⟩ := v.cut_real l p e
      exact .inl ⟨g,Loc.of_bit c,m.symm⟩
    exact .inr ⟨g,e,p,le_rfl⟩
  rcases t with rfl|p
  · exact .inl ⟨_,Loc.head a k A,rfl⟩
  rcases lt_or_ge P.q a with e|e
  · obtain ⟨c,m⟩ := v.cut_real l p e
    exact .inl ⟨_,Loc.after c w.valid.2.2,by rw [Addr.map_tip,m]⟩
  exact .inr ⟨P,e,p,(Addr.tip_lt _ _ _).le⟩

theorem Slide.open_of_stop (v : A.Slide B a d n) (l : a < n)
    (s : StopBelow A B (μ) a h) : OpenBelow A B (μ) a h := by
  intro g p r
  rcases v.cut_cases l p with ⟨b,c,rfl⟩|⟨b,k,y,t⟩
  · exact ⟨b,c,(Addr.strict v.strict).lt_iff_lt.mp r,le_rfl⟩
  have w : Group (μ) a b.q := ⟨(lt y).le,fun ⦃_⦄ e => by rw [push_left e]; exact e.trans_le k⟩
  obtain ⟨u,f,e,z⟩ := s w y
  exact ⟨u,f,e,t.trans z⟩

theorem Slide.below_of_early (v : A.Slide B a d n) (l : a < n)
    (e : ∀ ⦃g i⦄, a ≤ i → B g i (μ a) → g < h) :
    StopBelow A B (μ) a h := by
  intro g t o p
  have y : a ≤ t := le_of_not_gt fun r => (o.low r).ne (push_left r)
  obtain ⟨u,f,b⟩ := v.round l (dest p)
  have k : u ≤ g := (b.iff_le v.strict (valid p)).mp (map_up v.strict g)
  exact ⟨u,f,k.trans_lt (e y p),b.cap⟩

theorem Peak.anchor (p : A.Peak x h a) : A.Anchor p.down a (x-a) := by
  have eq := Nat.add_sub_of_le p.left.le
  refine ⟨p.down_same.symm.restrict p.left.le,?_,?_⟩
  · rw [eq]
    exact fun ⦃_ _⦄ k => (p.left_iff k).symm
  intro i l v
  rw [eq] at v
  refine ⟨p.down_same.colEq p.left,?_⟩
  rcases l.eq_or_lt with rfl|t
  · exact .inl rfl
  exact .inr (.inr ((p.hook l v).chain v t))

end Table

end OmegaY.Normalization.Scale

import ScaleSplitRound

/-!
Pulling a selection threshold through a division, including equality at a nonstatic cut.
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
namespace Division
variable (v' : Division A B a H x)
include v'
local notation "μ" => push a 1
local notation "π" => pull a 1

theorem old_row (l : a ≤ i) (u : i < x) (b : Loc B (i+1) k) :
    ∃ K, Loc A i K ∧ Round (μ) k K := by
  apply v'.slide.round u
  rw [push_right l];exact b

omit v' in
theorem admissible_old (l : a ≤ i) (b : Loc B (i+1) k)
    (v : Admissible (i+1) k) (r : Round (μ) k K) : Admissible i K := by
  intro e
  by_cases y : k = K.map (μ)
  · subst k
    have z := v (by rw [Addr.q_map (mt Addr.map_eq_sky.mpr b.pos),e,push_right l])
    rwa [Addr.deg_map] at z
  exact (r.new y).2

theorem pull_key (v : Chart A o n M) (quiet : Static A a H) (adm : Admissible a H)
    (l : a ≤ i) (u : i < x) (b : (Bar.row k).valid B (o ∘ π) n (i+1))
    (g : Loc A i K) (r : Round (μ) k K)
    (h : (Bar.row k).cut B (i+1) J) (r' : Round (μ) J Q) :
    (Bar.row K).cut A i Q := by
  have m : k ≤ J := Or.elim h le_of_lt (fun y => y.1.le)
  rcases (r.mono r' m).eq_or_lt with rfl|e
  case inr => exact .inl e
  refine .inr ⟨rfl,?_⟩
  obtain ⟨eq,y|⟨y,d,t⟩⟩ := v'.rounded_price (o:=o) l u b.1.1 r
  · subst k
    obtain rfl := le_antisymm r'.cap m
    have z := v'.slide.static l u v'.valid v'.same
      (v.ord.between (.inr v'.high.1.path) l u.le) g.valid g.pos
    rw [push_right l] at z
    exact fun f => (h.resolve_left (lt_irrefl _)).2 (z.mpr f)
  rcases l.eq_or_lt with rfl|l
  · have q := b.2
    rw [v'.clone_fee v.ord quiet adm,eq] at q
    exact (q.not_ge (v.row_price (v'.high.1.path.live v.ord) g
      ((v'.same.loc (Nat.lt_succ_self _)).mp (loc v'.link)) t)).elim
  intro f
  have z := f d
  rw [y] at z
  exact z ((v'.high.1.earlier v.ord l u.le).lower_key t)

theorem select_row (z : Chart A o n M) (quiet : Static A a H) (adm : Admissible a H)
    (l : a ≤ i) (u : t ≤ x) (v : Zone B (o ∘ π) n (i+1) (.row k) (t+1))
    (g : Loc A i K) (r : Round (μ) k K) :
    SelectedAt A i (.row K) t := by
  obtain ⟨j,⟨J,b,h⟩,f⟩ := v.under
  have e := lt b
  have t' := f.le
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  obtain ⟨Q,_,r'⟩ := v'.old_row l (by omega) (loc b)
  exact ⟨j,⟨_,v'.old_image l (by omega : j ≤ x) b r',
    v'.pull_key z quiet adm l (by omega) v.valid g r h r'⟩,(v'.route' z.ord (by omega) u).mp f⟩

end Division

end Table

end OmegaY.Normalization.Scale

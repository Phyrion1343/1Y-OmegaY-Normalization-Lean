import ScaleFinite

/-!
Grouped image of a column. The truncation in the inserted part is
a conjunction of two predicates. Different thresholds witnessing a
witnessed bound can be compared using the same local ceiling.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {f s : ℕ → ℕ} {U V W : Column} {b c : ℕ}
def spread (B : Table) (f : ℕ → ℕ) (U : Column) : Column :=
  fun g t => ∃ i, Group f i t ∧ B.Foot g t (f i) ∧ ∃ h, U h i ∧ g ≤ h.map f

theorem spread_iff (z : Group f i t) :
    spread B f U g t ↔ B.Foot g t (f i) ∧ ∃ h, U h i ∧ g ≤ h.map f := by
  refine ⟨?_,fun v => ⟨i,z,v⟩⟩
  rintro ⟨j,y,a⟩
  exact y.unique z ▸ a

theorem spread_congr (p : Same A B m) (l : f i < m) (z : Group f i t) :
    spread A f U g t ↔ spread B f U g t := by
  rw [spread_iff z,spread_iff z,Foot.same p l]

namespace Span
theorem image (p : A.Span B f n) (l : j < n) (e : i < j) (o : Group f i t) :
    B g t (f j) ↔ spread B f (col A j) g t :=
  (p.member l e o).trans (spread_iff (B:=B) (U:=col A j) (g:=g) o).symm

theorem spread_at (p : A.Span B f n) (l : i < n) (z : Group f i t)
    (v : Fits A j U) (r : Round f g h) :
    spread B f U g t ↔ B.Foot g t (f i) ∧ U h i := by
  rw [spread_iff z]
  refine ⟨?_,fun ⟨y,w⟩ => ⟨y,h,w,r.cap⟩⟩
  rintro ⟨y,b,x,c⟩
  obtain ⟨u,a,s⟩ := p.round l y.arrive
  have d := (r.iff_le p.strict (v.shape x).1.valid).mp c
  exact ⟨y,v.lower x (s.unique r ▸ a) d⟩

theorem spread_leader (p : A.Span B f n) (l : i < n) (v : Fits A j U) :
    spread B f U (h.map f) (f i) ↔ U h i := by
  have e := Group.last p.strict i
  constructor
  · intro g
    have c := ((spread_iff e).mp g).1.start
    exact ((p.spread_at l e v (Round.same p.strict (p.loc_iff l |>.mp c).valid)).mp g).2
  intro y
  exact (spread_iff e).mpr ⟨.self (p.loc_map l (v.shape y).1),h,y,le_rfl⟩

theorem spread_shape (p : A.Span B f j) (v : Fits A j U) (e : spread B f U g t) :
    Loc B t g ∧ t < f j := by
  obtain ⟨i,o,b,h,w,z⟩ := e
  exact ⟨b.start,o.cap.trans_lt (p.strict (v.shape w).2)⟩

theorem spread_finite (p : A.Span B f j) (v : Fits A j U) :
    Finitely (spread B f U) := by
  let R (i : ℕ) (h : Addr) := {g | Loc B (f i) g ∧ g ≤ h.map f}
  have u : (⋃ i ∈ Set.Iio j, ⋃ h ∈ {h | U h i}, R i h).Finite := by
    apply (Set.finite_Iio j).biUnion
    intro i l
    have b : {h | U h i}.Finite := v.finite.subset fun _ e => ⟨i,e⟩
    exact b.biUnion fun _ s => local_finite (p.loc_map l (v.shape s).1)
  refine u.subset ?_
  rintro g ⟨t,i,z,a,h,q,r⟩
  exact Set.mem_biUnion (show i ∈ Set.Iio j from (v.shape q).2)
    (Set.mem_biUnion (show h ∈ {h | U h i} from q) (show g ∈ R i h from ⟨a.arrive,r⟩))

theorem spread_branch (p : A.Span B f j) (v : Fits A j U)
    (o : spread B f U h t) (l : k < t) (e : g ≤ h) :
    spread B f U g k ↔ B g k t := by
  obtain ⟨i,y,b,x,w,r⟩ := o
  have ij := (v.shape w).2
  rw [← b.branch l e]
  obtain ⟨a,z⟩ : ∃ a, Group f a k := by
    let S := {u | u ≤ i ∧ k ≤ f u}
    have fin : S.Finite := (Set.finite_Iic i).subset fun _ h => h.1
    have n : S.Nonempty := ⟨i,le_rfl,l.le.trans y.cap⟩
    obtain ⟨a,⟨a',z⟩,r⟩ := fin.exists_minimalFor id S n
    exact ⟨a,z,fun ⦃b⦄ c => lt_of_not_ge fun m => c.not_ge (r ⟨c.le.trans a',m⟩ c.le)⟩
  have ai : a ≤ i := le_of_not_gt fun q => (z.low q).not_ge (l.le.trans y.cap)
  rcases ai.eq_or_lt with rfl|ai
  · rw [spread_iff z]
    exact ⟨fun f => f.1.resolve_left (fun v => (l.trans_le y.cap).ne v.1),
      fun s => ⟨.inr s,x,w,e.trans r⟩⟩
  have aj := ai.trans ij
  by_cases q : B.Foot g k (f a)
  · obtain ⟨s,m,d⟩ := p.round aj q.arrive
    have sx := (d.iff_le p.strict (v.shape w).1.valid).mp (e.trans r)
    rw [p.spread_at aj z v d,and_iff_right q,v.branch w ai sx,
      p.image ij ai z,p.spread_at aj z (A.fits i) d,and_iff_right q]
    rfl
  exact iff_of_false (fun u => q ((spread_iff z).mp u).1)
    (fun u => q (p.back ij ai z u).1)

end Span

theorem spread_lower (v : spread B f U h t) (s : Loc B t g) (e : g ≤ h) :
    spread B f U g t := by
  obtain ⟨i,y,w,a,k,z⟩ := v
  exact ⟨i,y,w.lower s e,a,k,e.trans z⟩

end Table

end OmegaY.Normalization.Scale

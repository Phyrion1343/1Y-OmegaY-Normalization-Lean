import ScaleAlgoSample

/-!
The last defective group is the projected peak parent. Its first missing address is the projected peak, including a crossing inside the inserted block.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Machine
open Table
open Expansion.Dynamics (Expr)
open OneY.Normalization (push pull pull_push)
open OneY.Normalization.Machine (first last first_bound first_ok first_le first_eq first_miss last_bound last_ok last_eq last_found last_miss)
variable {A B X Y Z F S T W G D V : Table}
  {i j q d t u v x y a b c r m n L g s z f e N : Nat}
  {K J H P k l R Q U h : Addr}
variable {C E C' : Col} {M M' O : Mat} {w : Gate A} {p : Plan w}
local notation "μ" => push a d
local notation "π" => pull a d
variable {peak' : Peak A x K y}
theorem defect_at (s : Slice peak' X D Y a d) (r : Reads X (x+d) C)
    (h : ¬X (K.map (μ)) (μ y) (x+d)) :
    defect C (sample C a d) a d y := by
  have m : ∀ ⦃b⦄, (b,y) ∈ sample C a d → b.Valid ∧ b < K := by
    intro b e
    have f := (sample_mid s r h).mp e
    exact ⟨valid f,(peak'.edge_iff.mp f).2⟩
  rcases s.classify with (g|⟨q,v,_,g⟩)|⟨eq,_,g,_⟩
  · exact (h g).elim
  · refine ⟨(K,μ y),r.mpr g,pull_push _ _ _,?_⟩
    rintro ⟨⟨b,j⟩,e,z,t⟩
    obtain rfl : j = y := z
    have b' := m e
    exact ((round_start (valid peak'.bit) (pos peak'.bit) q v s.pos).least b'.1 b'.2).not_ge t
  subst y
  refine ⟨(K.lip a,a),r.mpr g,pull_gap le_rfl (Nat.le_add_right _ _),?_⟩
  rintro ⟨⟨b,j⟩,e,z,t⟩
  obtain rfl : j = a := z
  have b' := m e
  exact (Addr.old_below (d:=d) (valid peak'.bit) b'.1 peak'.root_le
    (pos peak'.bit) b'.2).not_ge t

theorem next_at (p : Peak A x k i) (m : Reads A i (M i))
    (e : ∀ ⦃g⦄, (g,i) ∈ C ↔ p.down g i x) :
    nextKey M i C = k := by
  have y : ((slots (M i) i (roof C+1)).filter (fun g => decide ((g,i) ∉ C))).min? =
      some k := by
    have s := loc p.bit
    have z : ∀ d, k = Addr.sky.tip i d → d < roof C+1 := by
      rintro d rfl
      by_contra! h
      have v : Addr.sky.tip i (roof C) < Addr.sky.tip i d :=
        (Addr.tip_mono _ _ (Nat.le_of_succ_le h)).lt_of_ne (by simp;omega)
      have l := roof_bound (e.mpr (p.edge_iff.mpr ⟨Loc.head _ _ _,v⟩))
      rw [Addr.height_first] at l;omega
    apply List.min?_eq_some_iff.mpr
    refine ⟨List.mem_filter.mpr ⟨slots_mem m s z,decide_eq_true ?_⟩,?_⟩
    · exact fun b => (lt_irrefl k) (p.edge_iff.mp (e.mp b)).2
    intro g t
    obtain ⟨a,b⟩ := List.mem_filter.mp t
    exact le_of_not_gt fun l =>
      (of_decide_eq_true b) (e.mpr (p.edge_iff.mpr ⟨slots_loc m a,l⟩))
  rw [next_spec,y];rfl

theorem project_ok (s : Slice peak' X D Y a d) (u : Shows A M x) (r : Reads X (x+d) (M (x+d))) :
    Reads A x (project M a d x) := by
  unfold project
  dsimp only
  by_cases h : X (K.map (μ)) (μ y) (x+d)
  · obtain ⟨v,b⟩ := sample_all s r h
    rw [last_miss b,if_neg (lt_irrefl _)]
    exact v
  have b := last_eq peak'.left (defect_at s r h) (fun _ => no_later_defect s r)
  rw [b,if_pos peak'.left,next_at peak' (u peak'.left) (fun ⦃_⦄ => sample_mid s r h)]
  exact lead_column peak' u (fun ⦃_ _⦄ l => sample_right s r l)

end Machine

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Machine.project_ok

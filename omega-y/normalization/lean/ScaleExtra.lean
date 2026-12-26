import ScaleFrame

/-!
To the right of the moved root every bit in the lowered image is old, except possibly for a strictly new threshold exactly at the root.
-/
namespace OmegaY.Normalization.Scale
open Geometry Geometry.Frame PTO Low
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Table
variable {A B C : Table} {h g u v P : Addr} {i j k t r q x a z w m n d : ℕ}
variable {A' B' X Y : Table} {f s : ℕ → ℕ} {y b c : ℕ}
variable {F G S Z H D V W T U : Table} {K L J M : Addr} {e x₀ y₀ z₀ : ℕ}
open OneY.Normalization (push pull pull_push push_strict pull_mono)
local notation "μ" => push a d
local notation "π₀" => pull a d
local notation "ξ" => a+d
def Extra (f : ℕ → ℕ) (K : Addr) (y : ℕ) (g : Addr) (t : ℕ) :=
  t = f y ∧ Round f g K ∧ g < K.map f

theorem Span.after_peak (h : Span A B f (x+1)) (p : Peak A x K y)
    (u : Peak B (f x) (K.map f) (f y)) (s : Single f x)
    (v : f y ≤ t) (e : u.down g t (f x)) :
    Predecessor p.down f x t g ∨ Extra f K y g t := by
  obtain ⟨b,l⟩ := (u.right_iff v).mp e
  obtain ⟨j,r,o⟩ := s (lt b)
  obtain ⟨foot,k,t₀,m⟩ := h.back (Nat.lt_succ_self _) r o b
  obtain ⟨c,w,q,z⟩ := (h.round (Nat.lt_succ_of_lt r)).iff_le h.strict foot.arrive (valid t₀) m
  have d := lower t₀ w z
  by_cases y' : j = y ∧ c = K
  · obtain ⟨rfl,rfl⟩ := y'
    exact .inr ⟨le_antisymm o.cap v,q,l⟩
  exact .inl ⟨j,o.cap,c,p.persist d y',q.cap⟩

theorem Clear.no (c : Clear B f K) (z : Span A B f n)
    (l : y < n) (v : K.q ≤ y) (e : Loc B t g) (b : Extra f K y g t) : False := by
  obtain ⟨rfl,r,p⟩ := b
  exact p.ne (c.at_col z l v e r)

def PairRows (B Y : Table) (f : ℕ → ℕ) (a d : ℕ) (K : Addr) (y : ℕ) (L : Addr) (z : ℕ) : Prop :=
  (Clear B f K ∧ Clear Y f L) ∨
    z = push a d y ∧ (L = K ∨ L = K.map (push a d) ∧ a < L.q)

theorem PairRows.left (h : PairRows B Y f a d K y L z)
    (b : Span A B f (x+1)) (p : Peak A x K y) (v : Loc B t g)
    (e : Extra f K y g t) (l : Linear f a) :
    z = μ y ∧ g.map (push (f a) d) < L.map f := by
  rcases h with ⟨c,_⟩|⟨rfl,r⟩
  · exact (c.no b (Nat.lt_succ_of_lt p.left) p.root_le v e).elim
  refine ⟨rfl,?_⟩
  rcases r with j|⟨j,_⟩
  · subst L
    have fK := (b.loc_map (Nat.lt_succ_of_lt p.left) (loc p.bit))
    have q : K.q ≤ a := le_of_not_gt fun m =>
      (Clear.high b.strict l m).no b (Nat.lt_succ_of_lt p.left) p.root_le v e
    have r := Addr.old_below (d:=d) fK.valid v.valid (a:=f a)
      ((Addr.q_map (pos p.bit)).trans_le (b.strict.monotone q)) fK.pos e.2.2
    have z := (e.2.1.new e.2.2.ne).2
    have j : (K.map f).lip (f a) = K.map f := by
      rcases Addr.lip_cases (h:=K.map f) (a:=f a) with j|⟨P,k,j,_⟩
      · exact j
      have u : (K.map f).deg = 0 := by rw [Addr.deg_map,z]
      rw [j,Addr.deg_tip] at u
      omega
    exact r.trans_eq j
  rw [j,commute_map l b.strict]
  exact shiftMono _ _ e.2.2

theorem PairRows.right (h : PairRows B Y f a d K y L z)
    (b : Span X Y f (m+1)) (p : Peak X m L z) (v : Loc Y t g)
    (e : Extra f L z g t) (l : Linear f a) : z = μ y ∧ L = K := by
  rcases h with ⟨_,c⟩|⟨rfl,r⟩
  · exact (c.no b (Nat.lt_succ_of_lt p.left) p.root_le v e).elim
  exact ⟨rfl,r.resolve_right fun v' =>
    (Clear.high b.strict l v'.2).no b (Nat.lt_succ_of_lt p.left) p.root_le v e⟩

end Table

end OmegaY.Normalization.Scale

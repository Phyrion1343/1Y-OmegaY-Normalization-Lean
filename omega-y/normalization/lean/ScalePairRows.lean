import ScaleAfter

/-!
Only an old-root return of degree zero can require protection of a single extra row in an exact projection.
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
variable {p : Peak A x K y} {u₀ : Peak X (x+d) L z}
local notation "ν" => push (f a) d

theorem PairRows.image (m : K.Valid) (v : K ≠ .sky) (p : 0 < d) :
    PairRows B Y f a d K y (K.map (μ)) (μ y) := by
  refine .inr ⟨rfl,?_⟩
  rcases lt_or_ge K.q a with h|h
  · exact .inl (map_left m ((Addr.size_eq v).trans_le h))
  exact .inr ⟨rfl,by rw [Addr.q_map v,push_right h];omega⟩

def Shield (_p : Peak A x K y) (X : Table) (a d : ℕ) (B : Table) (f : ℕ → ℕ) : Prop :=
  y = a → K.deg = 0 → X K a (a+d) → ¬ X K (a+d) (x+d) → Clear B f K

theorem Slice.pair (t : Slice p X D Y a d) (u : Peak X (x+d) L z) (e : u.down = D)
    (m : StrictMono f) (q : Same W B (f a+1)) (safe : Shield p X a d B f) :
    PairRows B W f a d K y L z := by
  rcases (t.immediate u e).2 with ⟨r,s⟩|⟨r,w,o,k⟩
  · rw [r]
    rcases s with s|⟨s,_⟩
    · rw [s]
      exact PairRows.image (valid p.bit) (Table.pos p.bit) t.pos
    exact .inr ⟨rfl,.inl s⟩
  left
  rcases Nat.eq_zero_or_pos K.deg with h|h
  · have eq : L = K := by
      rcases Addr.lip_cases (h:=K) (a:=a) with v|⟨P,b,v,_⟩
      · exact o.trans v
      rw [v,Addr.deg_tip] at h;omega
    clear o
    subst L
    have c := safe r h k (fun b => by
      have h₀ := (u.high b).2 rfl
      have j := t.pos
      omega)
    exact ⟨c,c.same (q.restrict (Nat.succ_le_succ (m.monotone (p.root_le.trans_eq r))))⟩
  refine ⟨.degree h,.degree ?_⟩
  rcases Addr.lip_cases (h:=K) (a:=a) with v|⟨P,b,v,g⟩
  · rwa [o,v]
  have lh := o.trans g
  have z' : P ≠ .sky := fun c => Table.pos k (lh.trans c)
  have a' := valid p.bit
  rw [v] at a'
  rw [lh]
  exact lt_of_le_of_lt (Nat.zero_le _) ((Addr.permits_iff z').mp a'.2.2)

theorem Slice.equal_after (t : Slice p X D Y a d) (u : Peak X (x+d) L z) (e : u.down = D)
    (power : Powered A X a d)
    (b : Rebase A B f (a+1)) (c : Rebase X W f (a+1)) (l : Linear f a)
    (pre : Same W B (f a+1)) (gap : Within X B f a d)
    (safe : Shield p X a d B f) (hit : Touch X a (a+d)) : W.rho = B.rho := by
  rcases power with h|h
  · exact (t.immediate u e).1.equal_after h b c l pre gap (t.pair u e b.mono pre safe) hit
  exact h.stable b c l pre gap hit t.pre

end Table

end OmegaY.Normalization.Scale

#print axioms OmegaY.Normalization.Scale.Table.Slice.equal_after

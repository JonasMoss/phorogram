module
public import Penalised.FastFlankTheorem
import Mathlib.Tactic

/-! Nonvacuity for the grid specified in oracle/notes/response-tubes.md, The finite experiment. The unit tiling supplies an explicit legal menu element. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankExample
open Real Set Filter Topology PressureGrid PressureSlope RigidityTheorem FlankBudget SurvivalGrid SurvivalMenu FlankMesh SurvivalConfidence SurvivalWindow
open scoped Classical

variable {m D L : ℕ} {G : Grid m} {p : ℝ}

theorem unit_tiling (ha : aligned G 1) (b : ℕ) (hb : (b:ℝ) ≤ m*G.step) :
    ∃ S, piece G 0 b S := by
  have hv (i : ℕ) (hi : (i:ℝ) ≤ m*G.step) : vertex G i := by
    apply vertex_of_aligned _ hi
    obtain ⟨j,hj⟩ := ha
    refine ⟨i*j,?_⟩
    rw [Nat.cast_mul,mul_assoc,← hj,mul_one]
  induction b with
  | zero => exact ⟨∅,⟨by simp,by simp,by simp,by simp⟩,by simp⟩
  | succ b ih =>
    have he : (b:ℝ) ≤ b.succ := by push_cast; linarith
    obtain ⟨S,hS⟩ := ih (he.trans hb)
    have hw : (b.succ:ℝ) - b ∈ Icc (1/2:ℝ) 2 := by push_cast; constructor <;> linarith
    exact ⟨_,FlankLocal.append hS (FlankLocal.single (hv b (he.trans hb)) (hv _ hb) hw)
      (Nat.cast_nonneg _) he⟩

theorem menu (b D : ℕ) (hb : 0 < b) :
    ∃ G : Grid (b*2^D), Full G ∧ (2:ℝ)^D*G.step = 1 ∧ ((b*2^D:ℕ):ℝ)*G.step = b := by
  let G : Grid (b*2^D) :=
    ⟨1/2^D,by positivity,by positivity,{∅},Finset.singleton_nonempty _⟩
  have hd : (2:ℝ)^D*G.step = 1 := by
    change (2:ℝ)^D*(1/2^D) = 1
    field_simp
  have he : ((b*2^D:ℕ):ℝ)*G.step = b := by push_cast; rw [mul_assoc,hd,mul_one]
  obtain ⟨S,hs⟩ := unit_tiling (G := G) ⟨2^D,by push_cast; exact hd.symm⟩ b he.ge
  have hv : legal G S := by change piece G 0 _ S; rw [he]; exact hs
  exact ⟨SurvivalMenu.complete G hv,SurvivalMenu.full G hv,hd,he⟩

def blocks (p : ℝ) := ⌈p^8 / len p⌉₊

theorem lengths (hp : 125 ≤ p) :
    2 ≤ blocks p ∧ (blocks p:ℝ)*len p ≤ 2*p^8 ∧ 4*len p ≤ p^30 := by
  have hk : 0 < len p := lt_of_lt_of_le (by norm_num : (0:ℝ) < 5) (RigidityScale.large hp)
  have hp' : 1 ≤ p := by linarith
  have hu : len p ≤ p+1 := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ p ^ ((1:ℝ)/3))).le.trans ?_
    simpa using add_le_add_left (rpow_le_rpow_of_exponent_le hp'
      (show (1:ℝ)/3 ≤ 1 by norm_num)) (1:ℝ)
  have ha : 4*len p ≤ p^8 := by
    have h : p^2 ≤ p^8 := pow_le_pow_right₀ hp' (by decide)
    nlinarith
  have hL : p^8 / len p ≤ (blocks p:ℝ) := Nat.le_ceil _
  have hL' : (blocks p:ℝ) < p^8 / len p + 1 := Nat.ceil_lt_add_one (by positivity)
  have h₂ : (2:ℝ) ≤ blocks p := le_trans ((le_div_iff₀ hk).mpr (by linarith)) hL
  refine ⟨by exact_mod_cast h₂,?_,ha.trans (pow_le_pow_right₀ hp' (by decide))⟩
  have hb := mul_le_mul_of_nonneg_right hL'.le hk.le
  rw [add_mul,div_mul_cancel₀ _ hk.ne'] at hb
  linarith

theorem exists_grid (hp : 125 ≤ p) :
    ∃ (m D : ℕ) (G : Grid m), Family G p D (blocks p) ∧
      G.step ∈ Icc (1/(2*p^30)) (1/p^30) := by
  obtain ⟨hL,hh,hk⟩ := lengths hp
  have hp' : 1 ≤ p := by linarith
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near (one_le_pow₀ hp' (n := 30)) (by norm_num : (1:ℝ) < 2)
  let b := blocks p * RigidityScale.length p
  have hb : 0 < b := Nat.mul_pos (by omega)
    (Nat.cast_pos.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 5) (RigidityScale.large hp)))
  obtain ⟨G,hg,hd,hb'⟩ := menu b (j+1) hb
  have hl : (2:ℝ)^(j+1) ≤ 2*p^30 := by rw [pow_succ']; gcongr
  refine ⟨_,j+1,G,⟨hg,hd,?_,hL,?_,?_⟩,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (hk.trans hj'.le) G.pos.le).trans_eq hd
  · rw [hb',show b = blocks p * RigidityScale.length p from rfl,Nat.cast_mul]
    rfl
  · have h' : (b:ℝ) ≤ 2*p^8 := by simpa only [b,Nat.cast_mul,len] using hh
    have hw := mul_le_mul h' hl (by positivity) (by positivity)
    rw [rpow_ofNat]
    push_cast
    calc
      _ ≤ 4 * (2*p^8*(2*p^30)) := by linarith only [hw]
      _ = 16*p^38 := by ring
      _ ≤ p^2*p^38 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = _ := by ring
  · exact (div_le_iff₀ (by positivity)).mpr (by linarith [mul_le_mul_of_nonneg_right hl G.pos.le])
  exact (le_div_iff₀ (by positivity)).mpr (by linarith [mul_le_mul_of_nonneg_right hj'.le G.pos.le])

/-- One choice of the full experiments for every price, with the prescribed
horizon and mesh bounds throughout the large-price regime. -/
theorem family :
    ∃ (d : ℝ → ℕ) (G : ∀ p, Grid (d p)),
      (∀ p ≥ (125:ℝ), ∃ D, Family (G p) p D (blocks p) ∧
        (G p).step ∈ Icc (1/(2*p^30)) (1/p^30)) ∧ RefreshPowers.Experiments G := by
  choose d D G hg using fun p : ℝ => exists_grid (p := max 125 p) (le_max_left _ _)
  have h (p : ℝ) (hp : 125 ≤ p) : Family (G p) p (D p) (blocks p) ∧
      (G p).step ∈ Icc (1/(2*p^30)) (1/p^30) := by
    simpa only [max_eq_right hp] using hg p
  refine ⟨d,G,fun p hp => ⟨_,h p hp⟩,FlankTheorem.experiments ?_⟩
  filter_upwards [eventually_ge_atTop (125:ℝ)] with p hp
  exact ⟨_,_,(h p hp).1⟩

end OracleCount.Penalised.Extreme.Fast.FlankExample

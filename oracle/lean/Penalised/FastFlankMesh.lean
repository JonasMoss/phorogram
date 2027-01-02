module
public import Penalised.FastFlankFinite
public import Penalised.FastSurvivalScale
import Mathlib.Tactic

/-! Choose the coarse-cell and pruning scales directly on an inverse-power-of-two mesh. See oracle/notes/response-tubes.md, Finite Gaussian score bound. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankMesh
open Real Set Filter Topology PressureGrid PressureSlope RigidityTheorem FlankBudget SurvivalGrid SurvivalMenu
open scoped Classical

variable {m D L J K N : ℕ} {p : ℝ} {G : Grid m}

structure Family (G : Grid m) (p : ℝ) (D L : ℕ) : Prop where
  full : Full G
  dyadic : (2:ℝ)^D * G.step = 1
  mesh : 4*len p * G.step ≤ 1
  blocks : 2 ≤ L
  horizon : (m:ℝ)*G.step = L*len p
  dimension : 4*(m:ℝ) ≤ p^(40:ℝ)

theorem growing : Tendsto len atTop atTop :=
  tendsto_atTop_mono (fun x => Nat.le_ceil _) (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3))

theorem pick {d x : ℝ} (hd : 0 < d) (hx : d ≤ x) :
    ∃ i : ℕ, (2:ℝ)^i*d ≤ x ∧ x ≤ 2*((2:ℝ)^i*d) := by
  obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near ((one_le_div hd).mpr hx) (by norm_num : (1:ℝ) < 2)
  rw [pow_succ',div_lt_iff₀ hd,mul_assoc] at hi'
  exact ⟨i,(le_div_iff₀ hd).mp hi,hi'.le⟩

theorem divs (h : Family G p D L) (hk : 1025 ≤ len p) :
    aligned G (1/1024) ∧ aligned G 1 := by
  have hd : (2:ℝ)^10 ≤ 2^D := by
    apply le_of_mul_le_mul_right _ G.pos
    rw [h.dyadic]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith : (2:ℝ)^10 ≤ 4*len p)
      G.pos.le) h.mesh
  have he : 10 ≤ D := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hd
  refine ⟨⟨2^(D-10),?_⟩,⟨2^D,by push_cast; exact h.dyadic.symm⟩⟩
  push_cast
  apply mul_left_cancel₀ (by norm_num : (2:ℝ)^10 ≠ 0)
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le he,h.dyadic]
  norm_num

theorem factor (h : Family G p D L) (hk : 1025 ≤ len p) (he : (2:ℝ)^K * G.step ≤ 1) :
    ∃ N : ℕ, 0 < N ∧ m = L*N*2^K ∧ (N:ℝ)*CombMesh.step (2^K) G.step = len p := by
  have hkd : K ≤ D := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    (le_of_mul_le_mul_right (he.trans_eq h.dyadic.symm) G.pos)
  let N := RigidityScale.length p * 2^(D-K)
  have hlen : (N:ℝ)*CombMesh.step (2^K) G.step = len p := by
    unfold N CombMesh.step len
    push_cast
    rw [mul_assoc,← mul_assoc ((2:ℝ)^(D-K)),← pow_add,Nat.sub_add_cancel hkd,h.dyadic,mul_one]
  have hn : 0 < (N:ℝ) := pos_of_mul_pos_left
    (by rw [hlen]; linarith : 0 < (N:ℝ)*CombMesh.step (2^K) G.step)
    (CombMesh.pos (by positivity) G.pos).le
  refine ⟨N,Nat.cast_pos.mp hn,?_,hlen⟩
  apply Nat.cast_injective (R := ℝ)
  apply mul_right_cancel₀ G.pos.ne'
  rw [h.horizon,Nat.cast_mul,Nat.cast_mul,mul_assoc,mul_assoc,← hlen]
  rfl

theorem group_size (h : Family G p D L) (hk : 1025 ≤ len p) :
    ((L*3+m:ℕ):ℝ) ≤ p^(40:ℝ) := by
  have hd : G.step ≤ 1 :=
    (le_mul_of_one_le_left G.pos.le (by linarith : 1 ≤ 4*len p)).trans h.mesh
  have hL : (L:ℝ) ≤ m := (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith : 1 ≤ len p)).trans
    (h.horizon.symm.trans_le (mul_le_of_le_one_right (Nat.cast_nonneg _) hd))
  push_cast
  linarith [h.dimension]

theorem experiment (h : Family G p D L) (hk : 1025 ≤ len p) : Experiment G p := by
  have hL : (2:ℝ) ≤ L := by exact_mod_cast h.blocks
  refine ⟨h.full,(divs h hk).2,(le_div_iff₀ (by change 0 < len p; linarith)).mpr ?_,
    (mul_le_mul_of_nonneg_right hL (by change 0 ≤ len p; linarith)).trans_eq h.horizon.symm,?_⟩
  · change G.step*len p ≤ 1
    linarith [h.mesh]
  linarith [h.dimension,Nat.cast_nonneg (α := ℝ) m]

end OracleCount.Penalised.Extreme.Fast.FlankMesh

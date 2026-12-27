module
public import Penalised.FastCombMesh
import Mathlib.Tactic

/-! On the fine-grid step path, both interpolation nodes lie within b of the query point. This gives the plateau and the support, including segment boundaries. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.CombShape
open Real Set CombTent CombMesh
open scoped Classical

variable {q i : ℕ} {d x y w b u : ℝ}

structure Setup (q : ℕ) (d x y b : ℝ) : Prop where
  count : 0 < q
  mesh : 0 < d
  fine : step q d ≤ b
  small : b ≤ 1/2
  long : 8 < y-x

theorem Setup.positive (h : Setup q d x y b) : 0 < b := (pos h.count h.mesh).trans_le h.fine

theorem Setup.mesh_le (h : Setup q d x y b) : d ≤ b :=
  (le_mul_of_one_le_left h.mesh.le (by exact_mod_cast h.count : (1:ℝ) ≤ q)).trans h.fine

theorem neighbors (h : Setup q d x y b) (hu : u ∈ Icc ((i:ℝ)*d) (i*d+d)) :
    |base q d i-u| ≤ b ∧ |base q d i + step q d-u| ≤ b := by
  obtain ⟨ha,hb⟩ := cover h.count h.mesh i
  have hh := h.fine
  constructor <;> rw [abs_le] <;> constructor <;> linarith [hu.1,hu.2,h.positive]

theorem equal (h : Setup q d x y b) {F : ℝ → ℝ} {c : ℝ}
    (hu : u ∈ Icc ((i:ℝ)*d) (i*d+d)) (hf : ∀ v, |v-u| ≤ b → F v = c) :
    node F q d i = c := by
  obtain ⟨ha,hb⟩ := neighbors h hu
  rw [node,interpolate,hf _ ha,hf _ hb,div_eq_iff (pos h.count h.mesh).ne']
  ring

theorem nonneg (h : Setup q d x y b) (w : ℝ) (i : ℕ) :
    0 ≤ node (tent x y b w) q d i := by
  obtain ⟨ha,hb⟩ := cover h.count h.mesh i
  exact div_nonneg (add_nonneg
    (mul_nonneg (by linarith [h.mesh]) (bounds h.positive.le _ _ _ _).1)
    (mul_nonneg (sub_nonneg.mpr ha) (bounds h.positive.le _ _ _ _).1))
    (pos h.count h.mesh).le

theorem support (h : Setup q d x y b) (hu : u ∈ Icc ((i:ℝ)*d) (i*d+d))
    (hn : node (tent x y b w) q d i ≠ 0) : u ∈ Ioo x y ∧ phase w u ≤ 4*b := by
  by_contra hc
  apply hn
  refine equal h hu ?_
  intro v hv
  by_contra hf
  obtain ⟨hl,hr,hw⟩ := active hf
  apply hc
  have hh := shift w v u
  rw [abs_sub_comm u v] at hh
  exact ⟨⟨by linarith [abs_le.mp hv],by linarith [abs_le.mp hv]⟩,by linarith⟩

theorem plateau (h : Setup q d x y b) (hu : u ∈ Icc ((i:ℝ)*d) (i*d+d))
    (hc : u ∈ Icc (x+2) (y-2)) (hw : phase w u ≤ b) :
    node (tent x y b w) q d i = b := by
  apply equal h hu
  intro v hv
  exact peak h.positive.le (by linarith [abs_le.mp hv,hc.1,h.small])
    (by linarith [abs_le.mp hv,hc.2,h.small]) (by linarith [shift w u v])

theorem charged (h : Setup q d x y b) (hn : slope (tent x y b w) q d i ≠ 0) :
    (i:ℝ)*d ∈ Ioo x y ∧ phase w (i*d) ≤ 4*b := by
  have hh := neighbors h (i := i) (u := i*d) ⟨le_rfl,le_add_of_nonneg_right h.mesh.le⟩
  have aux (v) (hv : |v-i*d| ≤ b) (hv' : tent x y b w v ≠ 0) :
      (i:ℝ)*d ∈ Ioo x y ∧ phase w (i*d) ≤ 4*b := by
    obtain ⟨hl,hr,hw⟩ := active hv'
    have h' := shift w v (i*d)
    rw [abs_sub_comm] at h'
    exact ⟨⟨by linarith [abs_le.mp hv],by linarith [abs_le.mp hv]⟩,by linarith⟩
  by_cases ha : tent x y b w (base q d i) = 0
  · exact aux _ hh.2 (fun he => hn (by simp [CombMesh.slope,ha,he]))
  exact aux _ hh.1 ha

theorem center (h : Setup q d x y b) (w : ℝ) :
    ∃ v ∈ Icc (x+2) (y-2), phase w v ≤ b := by
  let a := ⌈x+2-w⌉
  have hl : x+2-w ≤ (a:ℝ) := Int.le_ceil _
  have hr : (a:ℝ) < x+2-w+1 := Int.ceil_lt_add_one _
  refine ⟨w+a,⟨by linarith,by linarith [h.long]⟩,(near _ _ a).trans ?_⟩
  simpa using h.positive.le

end OracleCount.Penalised.Extreme.Fast.CombShape

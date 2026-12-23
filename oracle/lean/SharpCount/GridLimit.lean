module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.Order.Floor

/-! # Limits along fine and long grids

`GridLim v A` says that v δ m is close to A times the length m δ when δ is small and m δ is large.
`grid_limit` gives such a limit for nonnegative subadditive v that do not grow much when a grid is
refined. The limit is the infimum of the values per length, corrected by the refinement error. -/

open Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount.Mesh

/-- The value per length tends to A for fine and long grids. -/
def GridLim (v : ℝ → ℕ → ℝ) (A : ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ L δ₀ : ℝ, 0 < L ∧ 0 < δ₀ ∧
  ∀ (δ : ℝ) (m : ℕ), 0 < δ → δ ≤ δ₀ → L ≤ m*δ → |v δ m - A*(m*δ)| ≤ ε*(m*δ)

section
variable {v w : ℝ → ℕ → ℝ} {A B : ℝ}

theorem GridLim.add (hv : GridLim v A) (hw : GridLim w B) (r s : ℝ) :
    GridLim (fun δ m => r * v δ m + s * w δ m) (r*A + s*B) := by
  intro ε hε
  obtain ⟨L₁, δ₁, hL₁, hδ₁, h₁⟩ := hv (ε/(2*(|r|+1))) (by positivity)
  obtain ⟨L₂, δ₂, hL₂, hδ₂, h₂⟩ := hw (ε/(2*(|s|+1))) (by positivity)
  refine ⟨max L₁ L₂, min δ₁ δ₂, by positivity, by positivity, fun δ m hδ h3 h4 => ?_⟩
  have e1 := h₁ δ m hδ (h3.trans (min_le_left _ _)) ((le_max_left _ _).trans h4)
  have e2 := h₂ δ m hδ (h3.trans (min_le_right _ _)) ((le_max_right _ _).trans h4)
  set M := m*δ
  have hM : 0 ≤ M := by positivity
  have key (r x : ℝ) (h : |x| ≤ ε/(2*(|r|+1))*M) : |r*x| ≤ ε/2*M := by
    rw [abs_mul]
    calc |r| * |x| ≤ (|r|+1)*(ε/(2*(|r|+1))*M) := by gcongr; linarith
      _ = _ := by field_simp
  have : r * v δ m + s * w δ m - (r*A+s*B)*M = r*(v δ m - A*M) + s*(w δ m - B*M) := by ring
  rw [this]
  linarith [abs_add_le (r*(v δ m - A*M)) (s*(w δ m - B*M)), key r _ e1, key s _ e2]

/-- Limits of nonnegative values are nonnegative. -/
theorem GridLim.nonneg (hv : GridLim v A) (h : ∀ δ m, 0 < δ → 0 ≤ v δ m) : 0 ≤ A := by
  by_contra hA
  obtain ⟨L, δ₀, hL, hδ₀, h1⟩ := hv (-A/2) (by linarith)
  have h2 := (div_le_iff₀ hδ₀).1 (Nat.le_ceil (L/δ₀))
  have h3 := (abs_le.1 (h1 δ₀ ⌈L/δ₀⌉₊ hδ₀ le_rfl h2)).2
  have h4 := h δ₀ ⌈L/δ₀⌉₊ hδ₀
  nlinarith

/-- The length itself. -/
theorem gridLim_length (A : ℝ) : GridLim (fun δ m => A*(m*δ)) A := fun ε hε =>
  ⟨1, 1, one_pos, one_pos, fun δ m hδ _ _ => by simp only [sub_self, abs_zero]; positivity⟩

end

/-- **Existence of the limit.** U is an upper bound for refined grids, and it exceeds v by at most
c √δ per length. -/
theorem grid_limit {v U : ℝ → ℕ → ℝ} {c L₀ δ₀ : ℝ} (hc : 0 ≤ c) (hδ₀ : 0 < δ₀) (hL₀ : 0 < L₀)
    (zero : ∀ δ, v δ 0 = 0) (nonneg : ∀ δ m, 0 < δ → 0 ≤ v δ m)
    (add : ∀ δ m m', 0 < δ → v δ (m+m') ≤ v δ m + v δ m')
    (one : ∀ R, ∃ ρ, ∀ (δ : ℝ) (m : ℕ), 0 < δ → m*δ ≤ R → v δ m ≤ ρ)
    (refine_le : ∀ (δ : ℝ) (q m : ℕ), 0 < δ → 0 < q → v δ (q*m) ≤ U (q*δ) m)
    (cont : ∀ (m : ℕ) (D : ℝ), 0 < D → ContinuousAt (fun δ => U δ m) D)
    (hU : ∀ (δ : ℝ) (m : ℕ), 0 < δ → δ ≤ δ₀ → L₀ ≤ m*δ → U δ m ≤ v δ m + c*√δ*(m*δ)) :
    ∃ A, GridLim v A := by
  let I := {p : ℕ × ℝ // 0 < p.2 ∧ p.2 ≤ δ₀ ∧ L₀ ≤ p.1*p.2}
  let f : I → ℝ := fun p => v p.1.2 p.1.1 / (p.1.1*p.1.2) + c*√p.1.2
  have hI : Nonempty I := ⟨⟨(⌈L₀/δ₀⌉₊, δ₀), hδ₀, le_rfl, (div_le_iff₀ hδ₀).1 (Nat.le_ceil _)⟩⟩
  have hf : ∀ p, 0 ≤ f p := fun p =>
    add_nonneg (div_nonneg (nonneg _ _ p.2.1) (hL₀.le.trans p.2.2.2)) (by positivity)
  have hbd : BddBelow (range f) := ⟨0, forall_mem_range.2 hf⟩
  set A := ⨅ p, f p with hAdef
  have hA : 0 ≤ A := Real.iInf_nonneg hf
  refine ⟨A, fun ε hε => ?_⟩
  obtain ⟨⟨⟨M, D⟩, hD, hDδ, hML⟩, hp⟩ := exists_lt_of_ciInf_lt (show A < A + ε/4 by linarith)
  simp only at hD hDδ hML
  have hMD : 0 < M*D := hL₀.trans_le hML
  have hM : 0 < M := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.cast_zero, zero_mul] at hMD; exact lt_irrefl _ hMD
  have hUD : U D M < (A+ε/2)*(M*D) := by
    have h1 := hU D M hD hDδ hML
    have h2 : v D M / (M*D) + c*√D < A + ε/4 := hp
    have h3 : (v D M / (M*D) + c*√D)*(M*D) = v D M + c*√D*(M*D) := by
      rw [add_mul, div_mul_cancel₀ _ hMD.ne']
    have h4 := mul_lt_mul_of_pos_right h2 hMD
    have h5 : (A+ε/4)*(M*D) ≤ (A+ε/2)*(M*D) := by gcongr; linarith
    linarith
  obtain ⟨r, hr, hr1⟩ := Metric.eventually_nhds_iff.1 ((cont M D hD).eventually_lt_const hUD)
  obtain ⟨ρ', hρ'⟩ := one (2*(M*D))
  set ρ := max ρ' 1
  have hρ0 : 0 < ρ := lt_max_of_lt_right one_pos
  refine ⟨max L₀ (2*ρ/ε), min (min δ₀ ((ε/(c+1))^2)) (min (r/2) D), by positivity, by positivity,
    fun δ m hδ hδ1 hm => ?_⟩
  have d1 : δ ≤ δ₀ := hδ1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have d2 : δ ≤ (ε/(c+1))^2 := hδ1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have d3 : δ ≤ r/2 := hδ1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have d4 : δ ≤ D := hδ1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have m1 : L₀ ≤ m*δ := (le_max_left _ _).trans hm
  have m2 : 2*ρ/ε ≤ m*δ := (le_max_right _ _).trans hm
  have hmδ : 0 < m*δ := hL₀.trans_le m1
  rw [abs_le]
  constructor
  · -- the lower bound
    have h1 : A ≤ v δ m / (m*δ) + c*√δ := ciInf_le hbd (⟨(m, δ), hδ, d1, m1⟩ : I)
    have h2 := mul_le_mul_of_nonneg_right h1 hmδ.le
    rw [add_mul, div_mul_cancel₀ _ hmδ.ne'] at h2
    have h3 : c*√δ ≤ ε := by
      have h4 : √δ ≤ ε/(c+1) := Real.sqrt_le_iff.2 ⟨by positivity, d2⟩
      calc c*√δ ≤ (c+1)*(ε/(c+1)) := by gcongr; linarith
        _ = ε := by field_simp
    have h4 : c*√δ*(m*δ) ≤ ε*(m*δ) := by gcongr
    linarith
  · -- the upper bound
    set q := ⌈D/δ⌉₊
    have hq0 : 0 < q := Nat.ceil_pos.2 (by positivity)
    have hq1 : D ≤ q*δ := (div_le_iff₀ hδ).1 (Nat.le_ceil _)
    have hq2 : q*δ ≤ D + δ := by
      have h := (Nat.ceil_lt_add_one (show 0 ≤ D/δ by positivity)).le
      calc (q:ℝ)*δ ≤ (D/δ+1)*δ := by gcongr
        _ = _ := by field_simp
    have hB : v δ (q*M) ≤ (A+ε/2)*(M*D) := by
      refine (refine_le δ q M hδ hq0).trans (hr1 ?_).le
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    set u := m / (q*M)
    set s := m % (q*M)
    have hqM : 0 < q*M := Nat.mul_pos hq0 hM
    have hms : u*(q*M) + s = m := Nat.div_add_mod' m (q*M)
    have hs : v δ s ≤ ρ := by
      refine (hρ' δ s hδ ?_).trans (le_max_left _ _)
      have h3 : (s:ℝ) ≤ q*M := by exact_mod_cast (Nat.mod_lt m hqM).le
      calc (s:ℝ)*δ ≤ (q*M)*δ := by gcongr
        _ = M*(q*δ) := by ring
        _ ≤ M*(2*D) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        _ = _ := by ring
    have hu : (u:ℝ)*(M*D) ≤ m*δ := by
      have h1 : ((u*(q*M) : ℕ):ℝ) ≤ m := Nat.cast_le.2 (Nat.div_mul_le_self m (q*M))
      calc (u:ℝ)*(M*D) ≤ u*(M*(q*δ)) := by gcongr
        _ = ((u*(q*M) : ℕ):ℝ)*δ := by push_cast; ring
        _ ≤ _ := by gcongr
    have hmul : ∀ u : ℕ, v δ (u*(q*M)) ≤ u * v δ (q*M) := by
      intro u
      induction u with
      | zero => simp [zero]
      | succ u ih =>
        rw [Nat.succ_mul]
        push_cast
        linarith [add δ (u*(q*M)) (q*M) hδ]
    have h1 : v δ m ≤ v δ (u*(q*M)) + v δ s := by
      conv_lhs => rw [← hms]
      exact add _ _ _ hδ
    have h2 : (u:ℝ) * v δ (q*M) ≤ u*((A+ε/2)*(M*D)) := by gcongr
    have h3 : (A+ε/2)*(u*(M*D)) ≤ (A+ε/2)*(m*δ) := by gcongr
    have h4 : ρ ≤ ε/2*(m*δ) := by
      have := (div_le_iff₀ hε).1 m2
      linarith
    linarith [hmul u]

end OracleCount.SharpCount.Mesh

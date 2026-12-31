import StringBins.GridPeak
import TautString.Compare
import Mathlib.Tactic

/-! # The event `Peaked` for a sample

`PeakAt U x w ρ`: for some line, a point within ρ of x is higher over it than all points of the window
[x-w,x+w] outside. For the empirical distribution function near a point where the density falls, its
probability is asymptotically at least that of `Peaked` in the local model (`sample_peak`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace OracleCount.StringBins
open StringShare TautString SharpRisk MeshExcess GeneralPilot
open OracleCount.Penalised.Local (Path)

/-- For some line, a point within ρ of x is higher over it than all points of the window outside. -/
def PeakAt (U : ℝ → ℝ) (x w ρ : ℝ) : Prop :=
  ∃ c z, |z-x| < ρ ∧ ∀ y ∈ Icc (x-w) (x+w), ρ ≤ |y-x| → U y - c*y < U z - c*z

variable {f g : ℝ → ℝ} {x θ lam : ℝ} {K l n : ℕ} {η γ r R δ : ℝ}

/-- One sample: from the mesh to the window. -/
theorem peak_of_grid (h : Falls f g x θ lam) (hn : 0 < n) (hK : 0 < K) (hl : 0 < l) {X : Fin n → ℝ}
    (hX : ∀ j ≤ 2*(K*l), ∀ i, X i ≠ mesh x lam (K*l) l n j)
    (hc : TautString.Calm f X (rho θ lam n) η (mesh x lam (K*l) l n) (2*(K*l)))
    (hd : ∀ t : ℝ, |t| ≤ K → |rho θ lam n * (prim f (at_ x lam n t) - prim f x -
      line f x θ lam 0 n * (at_ x lam n t - x)) + (t^2 + 2*0*t)| ≤ η/4)
    (hη : (2*K+2*|(0:ℝ)|)/l ≤ η/2) (hγ : 6*η ≤ γ) (hη0 : 0 < η) (hγl : (1/γ)/l ≤ η)
    (hrR : r + 1/l ≤ R)
    (H : GridPeak γ r (K*l) l (hillVec (K*l) l 0
      (errVec f (√l*(rho θ lam n/n)) (mesh x lam (K*l) l n) (2*(K*l)) X))) :
    PeakAt (upCdf X) x (width lam K n) (R*(lam/cube n)) := by
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hσ : 0 < lam/cube n := div_pos h.len (cube_pos hn)
  have hρ : 0 < rho θ lam n := div_pos (by have := cube_pos hn; positivity) h.unit
  have hm : 0 < K*l := Nat.mul_pos hK hl
  obtain ⟨a, ha⟩ := mesh_close (η := η) (u := 0) (m := K*l) h hn hl hX fun j hj => by
    have h1 := hd (((j:ℝ)-(K*l:ℕ))/l) (by
      rw [abs_le, le_div_iff₀ hl', div_le_iff₀ hl']
      have : (j:ℝ) ≤ 2*(K*l) := by exact_mod_cast hj
      have : (0:ℝ) ≤ j := Nat.cast_nonneg j
      push_cast
      constructor <;> linarith)
    exact h1.trans (by linarith)
  have hcell := cell_move h hn hl hc hd hη
  obtain ⟨u, hu, i, hi, hir, H⟩ := H
  set σ := lam/cube n
  set ρ := rho θ lam n
  set z := mesh x lam (K*l) l n
  set c₀ := line f x θ lam 0 n
  set Y := hillVec (K*l) l 0 (errVec f (√l*(ρ/n)) z (2*(K*l)) X)
  have ez (j : ℕ) : z j = x + pt (K*l) l j * σ := rfl
  refine ⟨c₀ + u/(ρ*σ), z i, ?_, fun y hy hyR => ?_⟩
  · rw [ez, add_sub_cancel_left, abs_mul, abs_of_pos hσ]
    refine mul_lt_mul_of_pos_right (hir.trans_le ?_) hσ
    have : 0 < 1/(l:ℝ) := by positivity
    linarith
  obtain ⟨j, -, hj, hyj⟩ := find_cell (z := z) (a := 0) (b := 2*(K*l)) (by omega) (y := y)
    (by rw [show z 0 = x - width lam K n from mesh_first hl,
          show z (2*(K*l)) = x + width lam K n from mesh_last hl]; exact hy)
  have h1 := (abs_le.1 (hcell j hj y hyj)).2
  have h2 := (abs_le.1 (ha j hj.le)).2
  have h3 := (abs_le.1 (ha i hi)).1
  -- the scaled place of y
  set t := (y-x)/σ
  have et : y = x + t*σ := by simp only [t]; rw [div_mul_cancel₀ _ hσ.ne']; ring
  have hpt : pt (K*l) l (j+1) = pt (K*l) l j + 1/l := by unfold pt; push_cast; ring
  rw [ez, ez, hpt, et, mem_Icc, add_le_add_iff_left, add_le_add_iff_left, mul_le_mul_iff_left₀ hσ,
    mul_le_mul_iff_left₀ hσ] at hyj
  have htR : R ≤ |t| := by
    simp only [t]; rw [abs_div, abs_of_pos hσ, le_div_iff₀ hσ]; exact hyR
  have hpj : r ≤ |pt (K*l) l j| := by
    have h4 : |t - pt (K*l) l j| ≤ 1/l := abs_le.2 ⟨by
      have : 0 < 1/(l:ℝ) := by positivity
      linarith [hyj.1], by linarith [hyj.2]⟩
    have h5 := abs_sub_abs_le_abs_sub t (pt (K*l) l j)
    linarith
  have h6 := H j hj.le hpj
  have h7 : -(u*t) ≤ -(u*pt (K*l) l j) + η := by
    have h8 : |u*(t - pt (K*l) l j)| ≤ 1/γ*(1/l) := by
      rw [abs_mul]
      refine mul_le_mul hu (abs_le.2 ⟨?_, by linarith [hyj.2]⟩) (abs_nonneg _) ((abs_nonneg _).trans hu)
      have : 0 < 1/(l:ℝ) := by positivity
      linarith [hyj.1]
    rw [← div_eq_mul_one_div] at h8
    have := (abs_le.1 h8).1
    rw [mul_sub] at this
    linarith
  refine lt_of_mul_lt_mul_left ?_ hρ.le
  have e (s : ℝ) : ρ*(u/(ρ*σ)*(x + s*σ)) = u*(x/σ) + u*s := by field_simp
  have e1 : ρ*(upCdf X y - (c₀ + u/(ρ*σ))*y) = ρ*(upCdf X y - c₀*y) - (u*(x/σ) + u*t) := by
    rw [← e t, ← et]; ring
  have e2 : ρ*(upCdf X (z i) - (c₀ + u/(ρ*σ))*z i) =
      ρ*(upCdf X (z i) - c₀*z i) - (u*(x/σ) + u*pt (K*l) l i) := by
    rw [← e (pt (K*l) l i), ← ez]; ring
  rw [e1, e2]
  linarith

/-- **From the local model to samples.** -/
theorem sample_peak (h : Falls f g x θ lam) (hK : 0 < K) (hr : 0 < r) (hrK : r ≤ K) (hrR : r < R)
    (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, motion.real {w | Peaked r w} - δ ≤
      (iidLaw (densLaw f) n).real {X | PeakAt (upCdf X) x (width lam K n) (R*(lam/cube n))} := by
  have := h.dens.prob
  obtain ⟨γ, hγ, hgrid⟩ := grid_prob hr hrK (show 0 < δ/3 by positivity)
  obtain ⟨C, hC, hosc⟩ := osc_bound
  set η := γ/6
  have hη : 0 < η := by positivity
  have hlim (c : ℝ) : Tendsto (fun l : ℕ => c*(1/(l:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c
  obtain ⟨l, hl0, l1, l2, l3, l4, l5⟩ := ((eventually_gt_atTop 0).and (hgrid.and
    (((hlim (C*K/η^4)).eventually_le_const (show 0 < δ/3 by positivity)).and
    (((hlim (2*K+2*|(0:ℝ)|)).eventually_le_const (show 0 < η/2 by positivity)).and
    (((hlim (1/γ)).eventually_le_const hη).and
    ((hlim 1).eventually_le_const (show 0 < R-r by linarith))))))).exists
  have hl' : (0:ℝ) < l := by exact_mod_cast hl0
  let A := {v : EuclideanSpace ℝ (Fin (2*(K*l))) | ¬ GridPeak γ r (K*l) l (hillVec (K*l) l 0 v)}
  have hA : IsClosed A := (gridPeak_open γ r (K*l) l).isClosed_compl
  filter_upwards [hosc h K l hl0 η hη, h.drift_limit K 0 (show 0 < η/4 by positivity),
    h.point_closed (K*l) hl0 hA (show 0 < δ/3 by positivity), eventually_gt_atTop 0] with n n1 n2 n3 hn
  set P := iidLaw (densLaw f) n
  have hPp : IsProbabilityMeasure P := by unfold P iidLaw; infer_instance
  let ξ (X : Fin n → ℝ) := errVec f (√l*(rho θ lam n/n)) (mesh x lam (K*l) l n) (2*(K*l)) X
  let N := {X : Fin n → ℝ | ¬ ∀ j ≤ 2*(K*l), ∀ i, X i ≠ mesh x lam (K*l) l n j}
  let Q := {X : Fin n → ℝ | ¬ TautString.Calm f X (rho θ lam n) η (mesh x lam (K*l) l n) (2*(K*l))}
  have hN : P.real N = 0 := by
    have : ∀ᵐ X ∂P, ∀ j ≤ 2*(K*l), ∀ i, X i ≠ mesh x lam (K*l) l n j :=
      ae_all_iff.mpr fun j => by
        filter_upwards [ae_ne_point h.dens n (mesh x lam (K*l) l n j)] with X hX _ using hX
    rw [measureReal_def, show P N = 0 from ae_iff.mp this, ENNReal.toReal_zero]
  have hQ : P.real Q ≤ δ/3 := n1.trans (le_of_eq_of_le (by field_simp) l2)
  have hG : gaussLaw.real {g | limitVec 1 (2*(K*l)) g ∈ A} =
      1 - gaussLaw.real {g | GridPeak γ r (K*l) l (hill (K*l) l 0 g)} := by
    rw [← probReal_compl_eq_one_sub gridPeak_meas]
    congr 1; ext g; exact not_congr (gridPeak_limit g)
  rw [hG] at n3
  let E := {X : Fin n → ℝ | PeakAt (upCdf X) x (width lam K n) (R*(lam/cube n))}
  have cover : (univ : Set (Fin n → ℝ)) ⊆ E ∪ ((N ∪ Q) ∪ {X | ξ X ∈ A}) := by
    intro X _
    by_contra hX
    simp only [mem_union, not_or] at hX
    obtain ⟨a1, ⟨a2, a3⟩, a4⟩ := hX
    exact a1 (peak_of_grid h hn hK hl0 (not_not.1 a2) (not_not.1 a3) n2
      (by rw [div_eq_mul_one_div]; exact l3) (by simp only [η]; linarith) hη
      (by rw [div_eq_mul_one_div]; exact l4) (by linarith) (not_not.1 a4))
  have b1 := measureReal_mono (μ := P) cover
  have b2 := measureReal_union_le (μ := P) E ((N ∪ Q) ∪ {X | ξ X ∈ A})
  have b3 := measureReal_union_le (μ := P) (N ∪ Q) {X | ξ X ∈ A}
  have b4 := measureReal_union_le (μ := P) N Q
  have n3 : P.real {X | ξ X ∈ A} ≤ _ := n3
  rw [probReal_univ] at b1
  change _ ≤ P.real E
  linarith

end OracleCount.StringBins

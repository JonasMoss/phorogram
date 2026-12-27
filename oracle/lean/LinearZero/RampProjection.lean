module

public import LinearZero.RampExpectedOracle

/-! # Accuracy and feasibility of the executable projection -/

noncomputable section
@[expose] public section
namespace LinearZero.GridPath
open FreeCuts Adaptive Scan.Q Cone.Graph
open Scan.Q.Bits (common common_pos)

variable {n b D k : ℕ} {Y : Fin n → ℚ} {a z : Mark}

theorem common_two (hn : 0 < n) (hy : spaced Y 0) : 2 ≤ common Y := by
  have h := LossBits.aligned_of_dvd (Y := Y) (E := common Y)
    (fun i => Finset.dvd_lcm (Finset.mem_univ i))
  let i : Fin n := ⟨0,hn⟩
  obtain ⟨r,hr⟩ := h i
  have hi := (spaced_zero.mp hy).1 i
  change real Y i * common Y = (r:ℝ) at hr
  have hp := common_pos Y
  by_contra! hlt
  rw [show common Y = 1 by omega,Nat.cast_one,mul_one] at hr
  rw [hr] at hi
  have hl : 0 < r := by exact_mod_cast hi.1
  have hu : r < 1 := by exact_mod_cast hi.2
  omega

theorem scale_error (hn : 0 < n) (hy : spaced Y 0) (b : ℕ) :
    1/(scale b Y:ℝ) ≤ 2*n / Approx.mesh n b := by
  have hp := scale_pos b Y
  have hm : 0 < Approx.mesh n b := by unfold Approx.mesh; positivity
  have h : (2:ℝ) ≤ common Y := by exact_mod_cast common_two hn hy
  have hs : (scale b Y:ℝ) ≥ 1024*n*2^b*2 := by
    change 1024*(n:ℝ)*2^b*2 ≤ ↑(Approx.denominator n b * common Y)
    rw [Nat.cast_mul]
    exact mul_le_mul (Approx.denominator_bounds hn b).1 h (by norm_num) (by positivity)
  rw [div_le_div_iff₀ (by positivity) hm]
  exact le_trans (by unfold Approx.mesh; apply le_of_eq; ring)
    (mul_le_mul_of_nonneg_left hs (by positivity))

theorem tick_exact {q : ℚ} (hd : 0 < D) (hq : 0 ≤ q) (hg : q.den ∣ D) :
    (tick D q:ℝ)/D = q := by
  obtain ⟨r,hr⟩ := LossBits.aligned_of_dvd (Y := fun _ : Fin 1 => q) (fun _ => hg) 0
  change (q:ℝ) * D = r at hr
  have eq : q * D = (r:ℚ) := by exact_mod_cast hr
  have pos : 0 ≤ r := by
    have h : (0:ℚ) ≤ r := eq ▸ (show 0 ≤ q * (D:ℚ) by positivity)
    exact_mod_cast h
  rw [tick,eq,div_eq_iff (by positivity),hr]
  lift r to ℕ using pos
  simp

theorem tick_error {q : ℚ} (hd : 0 < D) (hq : 0 ≤ q) :
    (tick D q:ℝ)/D ≤ q ∧ (q:ℝ) < (tick D q:ℝ)/D + 1/D := by
  rw [div_le_iff₀ (by positivity), ← add_div,lt_div_iff₀ (by positivity)]
  constructor
  · exact_mod_cast Nat.floor_le (show 0 ≤ q * (D:ℚ) by positivity)
  · exact_mod_cast Nat.lt_floor_add_one (q * (D:ℚ))

theorem lower_grid (ha : a ∈ vertices Y) (hz : z ∈ vertices Y) (k b : ℕ) :
    (bounds Y a z k).1.den ∣ scale b Y := by
  apply dvd_mul_of_dvd_right
  unfold bounds
  dsimp only
  split
  · rename_i h
    have hm := (Finset.mem_filter.mp ((choices Y a z k).min'_mem h)).1
    simp only [Finset.mem_insert, Finset.mem_image] at hm
    rcases hm with he|he|he|he|⟨i,hi,he⟩
    · simp [he]
    · simp [he]
    · rw [he]; exact vertex_grid ha
    · rw [he]; exact vertex_grid hz
    · rw [← he]; exact Finset.dvd_lcm hi
  simp

/-- The lower endpoint is a grid point. Thus flooring after clamping
cannot cross it, even when the count interval is a singleton. -/
theorem project_spec (hn : 0 < n) (hy : spaced Y 0)
    (ha : a ∈ vertices Y) (hz : z ∈ vertices Y)
    {x : ℝ} {q : ℚ} (hx : x ∈ Run.locus (real Y) (knot a) (knot z) k)
    (he : |(q:ℝ) - x| ≤ 2*n / Approx.mesh n b) :
    let u := (project Y (scale b Y) a z k q:ℝ) / scale b Y
    u ∈ Run.locus (real Y) (knot a) (knot z) k ∧
    |u-x| ≤ 4*n / Approx.mesh n b := by
  let L := Run.locus (real Y) (knot a) (knot z) k
  have hne : L.Nonempty := ⟨x,hx⟩
  have h0 := ((Run.locus_compact _ _ _ _).sInf_mem hne).1.1
  obtain ⟨hl,hu⟩ := bounds_real Y a z k
  let l := (bounds Y a z k).1
  let r := (bounds Y a z k).2
  have hi : x ∈ Set.Icc (l:ℝ) r := by
    unfold l r
    rw [hl,hu,← Run.locus_interval hne]
    exact hx
  obtain ⟨h1,h2⟩ := hi
  have lp : 0 ≤ l := by
    rw [← Rat.cast_nonneg (K := ℝ),hl]
    exact h0
  let y := max l (min r q)
  have hly : l ≤ y := le_max_left ..
  have hy' : (y:ℝ) = max (l:ℝ) (min (r:ℝ) (q:ℝ)) := by simp [y]
  have yup : (y:ℝ) ≤ r := by rw [hy']; exact max_le (h1.trans h2) (min_le_left ..)
  have hd := scale_pos b Y
  have low : (l:ℝ) ≤ (tick (scale b Y) y:ℝ) / scale b Y := by
    rw [← tick_exact hd lp (lower_grid ha hz k b)]
    gcongr
    exact Nat.floor_mono (mul_le_mul_of_nonneg_right hly (by positivity))
  obtain ⟨up,err⟩ := tick_error hd (lp.trans hly)
  change ((tick (scale b Y) y:ℝ) / scale b Y) ∈ L ∧
    |(tick (scale b Y) y:ℝ) / scale b Y - x| ≤ _
  constructor
  · rw [show L = _ from Run.locus_interval hne,← hl,← hu]
    exact ⟨low,up.trans yup⟩
  obtain ⟨e₁,e₂⟩ := abs_le.mp he
  have hs := scale_error hn hy b
  have lo : x - 2*n / Approx.mesh n b ≤ (y:ℝ) := by
    rw [hy']
    exact le_max_of_le_right (le_min (by linarith) (by linarith))
  have hi : (y:ℝ) ≤ x + 2*n / Approx.mesh n b := by
    rw [hy']
    exact max_le (by linarith) (min_le_of_right_le (by linarith))
  rw [show (4:ℝ)*n / Approx.mesh n b = 2*(2*n / Approx.mesh n b) by ring]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end LinearZero.GridPath

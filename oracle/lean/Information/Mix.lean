module

public import Information.Design
public import Information.Assembly

@[expose] public section
open MeasureTheory Filter
open scoped Topology
namespace OracleCount.Information
open SharpRisk GeneralPilot
noncomputable section
variable {f g : ℝ → ℝ} {T k n d : ℕ}

/-- Choose a subset of blocks before seeing X. The expected gain is at least
the average over residue classes. A block can also be left entirely fixed. -/
theorem assembled (hD : Dens f g) (hT : 0 < T) (hk : 0 < k) (hn : 0 < n)
    (S : Finset ℕ) {budget R : ℝ}
    (hc : ∀ z : ℕ, 0 < z → z ≤ (2^(T*k+1))^S.card → Real.log z ≤ budget)
    (hR : (∑ j ∈ Finset.range (blocks T n), if j ∈ S then adaptive f T k n j
      else detBlock f T n j) / widthScale n ≤ R) :
    menuBound f n budget R := by
  choose b hb _ he using (fun j => detBlock_attained f hT n j)
  obtain ⟨menu,hB,hc',hit⟩ := assemble_menu f n (blocks_pos hT hn) (Nat.mul_pos hT hk)
    b (fun j _ => hb j) S
  have hne : menu.Nonempty := by
    obtain ⟨B,h,_⟩ := hit (fun _ => 0)
    exact ⟨B,h⟩
  let L := fun X j => designLoss f T k n b S X j
  have hi : ∀ j ∈ Finset.range (blocks T n),
      Integrable (fun X => L X j) (sampleLaw f n) :=
    fun j hj => (design_integral hD hT hk hn hb he S (Finset.mem_range.mp hj)).1
  refine ⟨menu,hB,hc _ (Finset.card_pos.mpr hne) hc',
    fun X => (∑ j ∈ Finset.range (blocks T n), L X j) / widthScale n,
    (integrable_finsetSum _ hi).div_const _,?_,?_⟩
  · intro X
    obtain ⟨B,h,h'⟩ := hit X
    have hsum : (n:ℝ)*lossOf f X B = ∑ j ∈ Finset.range (blocks T n), L X j := h'
    refine ⟨B,h,le_of_eq ?_⟩
    dsimp only
    rw [← hsum, eq_div_iff (show widthScale n ≠ 0 by unfold widthScale; positivity)]
    rw [mul_right_comm,← pow_succ,scale_cube]
  · rw [integral_div,integral_finsetSum _ hi]
    apply le_trans _ hR
    apply le_of_eq
    congr 1
    exact Finset.sum_congr rfl fun j hj =>
      (design_integral hD hT hk hn hb he S (Finset.mem_range.mp hj)).2

theorem mix_menu (hD : Dens f g) (hT : 0 < T) (hk : 0 < k) (hd : 0 < d)
    {r : ℝ} (hr : ((k:ℝ)+1)/d < r) :
    ∀ᶠ n in atTop, menuBound f n (widthScale n * r)
      (mix d (blockTotal T (adaptive f T k) n) (blockTotal T (detBlock f T) n)) := by
  filter_upwards [spread_budget hT hd hr, eventually_gt_atTop 0] with n hc hn
  obtain ⟨S,hS,h⟩ := spread (N := blocks T n) hd (adaptive f T k n) (detBlock f T n)
  refine assembled hD hT hk hn S (hc _ hS) ?_
  refine (div_le_div_of_nonneg_right h (by unfold widthScale; positivity)).trans_eq ?_
  unfold mix blockTotal
  ring

theorem singleton_menu (hD : Dens f g) (hT : 0 < T) (hn : 0 < n) :
    menuBound f n 0 (blockTotal T (detBlock f T) n) := by
  apply assembled hD hT (k := 1) one_pos hn ∅
  · intro z hz hz'
    simp at hz'
    exact Real.log_nonpos (by positivity) (by exact_mod_cast hz')
  · simp [blockTotal]

/-- The upper envelope is unaffected by extension of the density off the interval. -/
theorem unextend (hf : H1Density f) {w R R' : ℝ} (h : menuBound (ext f) n w R)
    (hr : R ≤ R') : menuBound f n w R' := by
  obtain ⟨m,hb,hc,L,hi,hx,he⟩ := h
  simp only [sampleLaw,hf.law_ext] at hi he
  refine ⟨m,hb,hc,L,hi,fun X => ?_,he.trans hr⟩
  obtain ⟨B,hB,hL⟩ := hx X
  refine ⟨B,hB,?_⟩
  have hh : lossOf f X B = lossOf (ext f) X B := by
    apply Finset.sum_congr rfl
    intro e he'
    obtain ⟨hl,hlr,hr'⟩ := (hb B hB).proper e he'
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hlr.le]
    intro x hx'
    dsimp only
    rw [ext_eq (show x ∈ Set.Icc (0:ℝ) 1 from ⟨hl.trans hx'.1, hx'.2.trans hr'⟩)]
  rwa [hh]
end
end OracleCount.Information

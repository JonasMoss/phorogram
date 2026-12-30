module
public import RegularSecond.AIC.LogMenuRate
public import RegularSecond.Select.Localize

/-! # Localization of every minimizing count on the full menu
See oracle/notes/regular-ranking.md sections 13.2 and 15.13. -/
open MeasureTheory Real Finset Filter
open OracleCount.RegularSecond.Noise
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n M : ℕ} {c d : ℝ}

variable {k i j : ℕ}
variable {v : ℝ → ℝ} {A C : ℝ}

/-- The squared-error localization lemma only uses the slope through its energy. -/
def surrogate (f f' : ℝ → ℝ) (_ : ℝ) := √(fisher f f')

theorem surrogate_energy (h : 0 < fisher f f') :
    slopeEnergy (surrogate f f') = fisher f f' := by
  simp [slopeEnergy,surrogate,sq_sqrt h.le]

theorem radius_vs {p δ : ℝ} (h : 0 < fisher f f')
    (hp : 1/6+δ < p/3) (D : ℝ) :
    ∀ᶠ n in atTop, D * radius δ n ≤ (optimum f f' n)^p / n := by
  set C := (fisher f f'/6)^(1/3:ℝ)
  have cp : 0 < C := by unfold C; positivity
  filter_upwards [(tendsto_natCast_rpow (sub_pos.mpr hp)).eventually_ge_atTop (D/C^p),
    eventually_gt_atTop 0] with n u hn
  have np : (0:ℝ) < n := by positivity
  have e : optimum f f' n = C*(n:ℝ)^(1/3:ℝ) := by
    rw [optimum, show fisher f f' * n / 6 = fisher f f'/6*n by ring,
      mul_rpow (by positivity) np.le]
  rw [radius,← mul_div_assoc,e,mul_rpow cp.le (by positivity),← rpow_mul np.le]
  refine div_le_div_of_nonneg_right ?_ np.le
  rw [div_le_iff₀ (by positivity)] at u
  refine (mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ (n:ℝ)^(1/6+δ:ℝ))).trans_eq ?_
  rw [mul_comm _ (C^p),mul_assoc,← rpow_add np,sub_add_cancel]
  congr 2
  ring

def localized (a : ℕ → ℝ) (η : ℝ) (n : ℕ) (S : ℕ → ℝ) :=
  ∀ m ∈ menu n, (∀ k ∈ menu n, S m ≤ S k) → m ∈ band a (3/4+η) n

def slack (η : ℝ) := min (η/6) (1/12)

theorem slack_pos {η : ℝ} (hη : 0 < η) : 0 < slack η := by unfold slack; positivity

theorem local_of_fit (h : 0 < fisher f f') {η α : ℝ} (hη : 0 < η) (hα : 0 < α)
    (D : ℝ) : ∀ᶠ n in atTop, ∀ S : ℕ → ℝ,
    fitsMenu n S (fun m => α*leading f f' n m) (D*radius (slack η) n) →
    localized (optimum f f') η n S := by
  set v := surrogate f f'
  have ve : slopeEnergy v = fisher f f' := surrogate_energy h
  have vp : 0 < slopeEnergy v := ve.symm ▸ h
  have veq : bestCount v = optimum f f' := by funext n; rw [bestCount,ve,optimum]
  have sm (n m : ℕ) : α*leading f f' n m = α/2*smoothRisk v n m := by
    rw [smoothRisk,ve,leading]
    ring
  have u := radius_vs h (δ := slack η) (p := 1/2+η)
    (by unfold slack; linarith [min_le_left (η/6) (1/12:ℝ)]) D
  have w := radius_vs h (δ := slack η) (p := 1)
    (by unfold slack; linarith [min_le_right (η/6) (1/12:ℝ)]) (80*D/α)
  filter_upwards [localize vp (half_pos hα) hη,u,w,OracleCount.RegularSecond.near_menu vp,
    ceil_facts vp,menu_facts,eventually_gt_atTop 0] with n loc near far sub ceil facts hn S fit
  let k := ⌈bestCount v n⌉₊
  let Y (m : ℕ) := S m - S k - (α*leading f f' n m - α*leading f f' n k)
  have b (m) (hm : m ∈ menu n) : |Y m| ≤ D * radius (slack η) n :=
    fit m hm k (sub k ceil.1)
  have g (m) (hm : m ∈ menu n) : |Y m| ≤ α/2/60 * smoothRisk v n m := by
    have mp : (0:ℝ) < m := by exact_mod_cast (facts.2 m hm).1
    have lower : floorRisk v n ≤ smoothRisk v n m := sub_nonneg.mp (gap_nonneg vp hn mp)
    refine (b m hm).trans (le_trans ?_ (mul_le_mul_of_nonneg_left lower (by positivity)))
    rw [floorRisk,veq]
    rw [rpow_one,div_mul_eq_mul_div,div_le_iff₀ hα] at far
    rw [mul_div_assoc (3/2:ℝ)]
    linarith only [far]
  have g' (m) (hm : CloseTo v n m) : |Y m| ≤ bestCount v n ^ (1/2+η:ℝ)/n := by
    rw [veq]
    exact (b m (sub m hm)).trans near
  intro m hm win
  have r := loc Y g g' m hm (fun i hi => by
    unfold Y
    rw [sm,sm,sm]
    linarith only [win i hi])
  rw [window,veq] at r
  exact r

theorem menu_localization (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) {η : ℝ} (hη : 0 < η) (r : Option Bool) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, sampleLaw f n
      {X | ¬ (localized (optimum f f') η n (scores f r X) ∧
        localized (optimum f f') η n (losses f X))} ≤ ENNReal.ofReal (B/(n:ℝ)^12) := by
  have h := fisher_pos hf.toUnitH1 hc hb
  obtain ⟨B,bp,b⟩ := joint_rate hf hc hb (slack_pos hη) r
  refine ⟨B,bp,?_⟩
  filter_upwards [b,local_of_fit h hη one_pos 6,local_of_fit h hη one_pos 12]
    with n u v w
  refine (measure_mono ?_).trans u
  intro X bad good
  apply bad
  exact ⟨v _ (by simpa only [one_mul] using good.1),
    w _ (by simpa only [one_mul] using good.2)⟩

theorem tilted_localization (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) {η t : ℝ} (hη : 0 < η)
    (r : Option Bool) (ht : t < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, sampleLaw f n
      {X | ¬ localized (optimum f f') η n (fun m => observed f r t m X)} ≤
      ENNReal.ofReal (B/(n:ℝ)^12) := by
  obtain ⟨B,bp,b⟩ := sample_rate hf hc hb (slack_pos hη) r t
  refine ⟨B,bp,?_⟩
  filter_upwards [b,local_of_fit (fisher_pos hf.toUnitH1 hc hb) hη (sub_pos.mpr ht) 6]
    with n u v
  refine (measure_mono ?_).trans u
  intro X bad good
  exact bad (v _ good)

end OracleCount.RegularSecond.AIC.LogScore

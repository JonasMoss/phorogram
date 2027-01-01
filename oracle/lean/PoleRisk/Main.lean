import PoleRisk.Above

/-! # Equal bins at poles

`equal_rate`: let f be a square integrable density on [0,1] with finitely many monotone pieces. Let f be O(|x-p|^(-β)) at
every point p of [0,1], and f ~ a|x-p|^(-β) on one side of one point. Then the least mean loss of k equal bins, over all
k ≥ 1, is of order n^(-(1-2β)/(2(1-β))). -/

open MeasureTheory Set Filter Asymptotics
open scoped Topology
noncomputable section
namespace OracleCount.PoleRisk
open GeneralPilot hiding bias
open SharpRisk JumpRisk SquareRisk.Lower TameRisk FrequencyRule FixedPlaces

variable {f : ℝ → ℝ} {p a β D : ℝ} {E : Finset ℝ}

/-- f ~ a|x-p|^(-β) for some a > 0, on the side of p that F stands for. -/
def PowerAt (f : ℝ → ℝ) (β p : ℝ) (F : Filter ℝ) : Prop := ∃ a : ℝ, 0 < a ∧ f ~[F] fun x => a*|x-p|^(-β)

/-- On one side of one point of [0,1], f ~ a|x-p|^(-β) with a > 0. -/
def HasPole (f : ℝ → ℝ) (β : ℝ) : Prop :=
  (∃ p ∈ Ico (0:ℝ) 1, PowerAt f β p (𝓝[>] p)) ∨ ∃ p ∈ Ioc (0:ℝ) 1, PowerAt f β p (𝓝[<] p)

/-- At every point p of [0,1], f is O(|x-p|^(-β)) within (0,1). -/
def NoSteeper (f : ℝ → ℝ) (β : ℝ) : Prop :=
  ∀ p ∈ Icc (0:ℝ) 1, f =O[𝓝[Ioo 0 1 \ {p}] p] fun x => |x-p|^(-β)

/-- The exponent for equal bins. -/
def equalRate (β : ℝ) : ℝ := (1-2*β)/(2*(1-β))

/-- L is of order n^(-s). -/
def OfOrder (L : ℕ → ℝ) (s : ℝ) : Prop :=
  ∃ c A : ℝ, 0 < c ∧ c < A ∧ ∀ᶠ n : ℕ in atTop, c * (n:ℝ)^(-s) ≤ L n ∧ L n ≤ A * (n:ℝ)^(-s)

/-- One bound for all of (0,1), by compactness. -/
theorem NoSteeper.bound (h : NoSteeper f β) : ∃ (T : Finset ℝ) (D : ℝ), 0 ≤ D ∧
    ∀ E : Finset ℝ, T ⊆ E → PowerBound f E β D := by
  have h1 : ∀ p : ℝ, ∃ C : ℝ, 0 ≤ C ∧ (p ∈ Icc (0:ℝ) 1 →
      ∀ᶠ x in 𝓝 p, x ∈ Ioo (0:ℝ) 1 \ {p} → f x ≤ C * |x-p|^(-β)) := fun p => by
    by_cases hp : p ∈ Icc (0:ℝ) 1
    · obtain ⟨C, hC, h2⟩ := (h p hp).exists_nonneg
      refine ⟨C, hC, fun _ => ?_⟩
      filter_upwards [eventually_nhdsWithin_iff.mp h2.bound] with x hx hx'
      have h3 := hx hx'
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |x-p|^(-β))] at h3
      exact (le_abs_self _).trans h3
    · exact ⟨0, le_rfl, fun h => absurd h hp⟩
  choose C hC h2 using h1
  obtain ⟨T, hT, h3⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).elim_nhds_subcover
    (fun p => {x | x ∈ Ioo (0:ℝ) 1 \ {p} → f x ≤ C p * |x-p|^(-β)}) fun p hp => h2 p hp
  refine ⟨T, ∑ p ∈ T, C p, Finset.sum_nonneg fun p _ => hC p, fun E hE x hx hxE => ?_⟩
  obtain ⟨p, hp, h4⟩ := mem_iUnion₂.mp (h3 (Ioo_subset_Icc_self hx))
  have h5 : x ≠ p := fun he => hxE (he ▸ hE hp)
  refine (h4 ⟨hx, h5⟩).trans (mul_le_mul ?_ ?_ (by positivity) (Finset.sum_nonneg fun p _ => hC p))
  · exact Finset.single_le_sum (fun p _ => hC p) hp
  · exact Finset.single_le_sum (f := fun p => |x-p|^(-β)) (fun p _ => by positivity) (hE hp)

theorem cut_equal (f : ℝ → ℝ) (n : ℕ) : equalRisk (cut f) n = equalRisk f n := by
  simp only [equalRisk, GeneralPilot.sampleLaw, cut_law, histLoss_congr_ae (cut_ae f)]

theorem cut_side {F : Filter ℝ} (hF : Ioo (0:ℝ) 1 ∈ F) (h : PowerAt f β p F) : PowerAt (cut f) β p F := by
  obtain ⟨a, ha, h⟩ := h
  refine ⟨a, ha, h.congr_left ?_⟩
  filter_upwards [hF] with x hx using (cut_eq (Ioo_subset_Ioc_self hx)).symm

theorem rate_eq : (1-2*β)/(1+(1-2*β)) = equalRate β := by
  rw [equalRate]; congr 1; ring

/-- **Equal bins at poles.** -/
theorem equal_rate (h : L2Dens f) (hm : MonoPieces f) (hβ : 0 < β) (hβ1 : β < 1/2) (hO : NoSteeper f β)
    (hp : HasPole f β) : OfOrder (equalRisk f) (equalRate β) := by
  classical
  have hg := Infinite.cut_sDens h
  have hγ : 0 < 1-2*β := by linarith
  -- from above
  obtain ⟨T, D, hD, hT⟩ := hO.bound
  obtain ⟨Z, hZ⟩ := hm
  set E : Finset ℝ := insert 0 (insert 1 (T ∪ Z))
  have hTE : T ⊆ E := fun x hx => by simp [E, hx]
  have hZE : Z ⊆ E := fun x hx => by simp [E, hx]
  have hb : PowerBound (cut f) E β D := fun x hx hxE => by
    rw [cut_eq (Ioo_subset_Ioc_self hx)]; exact hT E hTE x hx hxE
  have hmo : MonoOff (cut f) E := fun u v hu huv hv hd => by
    have h1 := hZ u v hu huv hv (hd.mono_right (by exact_mod_cast hZE))
    have h2 : EqOn f (cut f) (Ioo u v) := fun x hx =>
      (cut_eq ⟨hu.trans_lt hx.1, hx.2.le.trans hv⟩).symm
    exact h1.imp (·.congr h2) (·.congr h2)
  obtain ⟨A, hA⟩ := bias_above hg hβ.le hβ1 hD hb hmo (by simp [E]) (by simp [E])
  -- from below
  obtain ⟨c, hc, K, hK⟩ : ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 0 < k →
      c * (k:ℝ)^(-(1-2*β)) ≤ evenBias (cut f) k := by
    rcases hp with ⟨p, hp, h1⟩ | ⟨p, hp, h1⟩
    · obtain ⟨a, ha, h2⟩ := cut_side (mem_of_superset (Ioo_mem_nhdsGT hp.2) (Ioo_subset_Ioo_left hp.1)) h1
      exact pole_below hg hβ ha (Or.inl ⟨hp.1, hp.2, h2⟩)
    · obtain ⟨a, ha, h2⟩ := cut_side (mem_of_superset (Ioo_mem_nhdsLT hp.1) (Ioo_subset_Ioo_right hp.2)) h1
      exact pole_below hg hβ ha (Or.inr ⟨hp.1, hp.2, h2⟩)
  obtain ⟨c', hc', hlo⟩ := below_all hg hc hK
  obtain ⟨c₁, A₁, h1, h2, h3⟩ := equal_order hg hγ hc' hlo hA
  refine ⟨c₁, A₁, h1, h2, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  simpa only [cut_equal, rate_eq] using h3 n hn

end OracleCount.PoleRisk

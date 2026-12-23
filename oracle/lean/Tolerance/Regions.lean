module

public import Threshold.QuietCells
public import SharpCount.DeficitSetup
public import SharpCount.SampleSmall
import Mathlib.Tactic

/-! # Steep regions and good cells

`exists_steep` is `exists_good` with a better order of the constants. The bound c for the slopes
does not depend on the accuracy ρ of the slopes. A time interval is cut into fine cells. The cell j
is good if the window of M cells that starts there lies in one of the steep intervals, and if the
cell has a point at which f' is close to the slope at all scales. The cells that meet a steep
interval and are not good have a small total length (`bad_set`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance
open GeneralPilot SharpRisk SharpCount Threshold

/-- `exists_good` with c and C chosen before ρ. -/
theorem exists_steep {f : ℝ → ℝ} (h : H1Density f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Finset (ℝ × ℝ)) (c C : ℝ), 0 < c ∧ 0 ≤ C ∧
    (∀ q ∈ K, 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ 1 ∧ ∀ x ∈ Icc q.1 q.2, 0 < f x) ∧
    ∀ ρ : ℝ, 0 < ρ → ∃ (G : Finset (ℝ × ℝ)) (a : ℝ × ℝ → ℝ), Family G ∧
      (∀ p ∈ G, p.1 < p.2 ∧ c ≤ |a p| ∧ ∃ q ∈ K, q.1 ≤ p.1 ∧ p.2 ≤ q.2) ∧
      ∑ p ∈ G, (∫ x in p.1..p.2, |deriv f x - a p|) ≤ ρ*c ∧
      ∀ᶠ n : ℕ in atTop, ∃ V : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ V X) ∧
        Integrable V (sampleLaw f n) ∧ (∫ X, V X ∂sampleLaw f n) ≤ ε*(n:ℝ)^(2/3:ℝ) ∧
        ∀ᵐ X ∂sampleLaw f n, ∀ B e, Excess f X B e →
          (ups X B (pieces G)ᶜ : ℝ) ≤ V X + C*e*(n:ℝ)^(2/3:ℝ) := by
  obtain ⟨θ, hθ, h1⟩ := thin_flat h hε
  obtain ⟨K, lo, hlo, hK, -, hf, hKθ, h2⟩ := exists_regions h hθ
  obtain ⟨c, ς, C, hc, hς, hC, h3⟩ := h1 K lo hlo hK hf hKθ
  refine ⟨K, c, C, hc, hC.le, fun q hq => ⟨(hK.mem q hq).1, (hK.mem q hq).2.1, (hK.mem q hq).2.2,
    fun x hx => hlo.trans_le (hf x (mem_cover.mpr ⟨q, hq, hx⟩))⟩, fun ρ hρ => ?_⟩
  obtain ⟨I, a, hI, hIK, hsub, hsum⟩ := h2 (min ς (ρ*c)) (by positivity)
  refine ⟨steepPieces I a c, a, ⟨fun p hp => hI.mem p (Finset.mem_of_mem_filter p hp),
    fun p hp q hq => hI.sep p (Finset.mem_of_mem_filter p hp) q (Finset.mem_of_mem_filter q hq)⟩,
    fun p hp => ?_, ?_,
    h3 c le_rfl I a hI hIK (hsum.trans (min_le_left _ _))⟩
  · obtain ⟨hp, hpc⟩ := Finset.mem_filter.mp hp
    obtain ⟨q, hq, hpq⟩ := hsub p hp
    have hp12 := (hI.mem p hp).2.1
    exact ⟨hp12, hpc, q, hq, (hpq (left_mem_Icc.mpr hp12.le)).1,
      (hpq (right_mem_Icc.mpr hp12.le)).2⟩
  · refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun p hp _ => ?_).trans (hsum.trans (min_le_right _ _))
    exact intervalIntegral.integral_nonneg (hI.mem p hp).2.1.le fun _ _ => abs_nonneg _

variable {f g : ℝ → ℝ} {lo hi l r h : ℝ} {N M : ℕ} {x : ℕ → ℝ} {G : Finset (ℝ × ℝ)}
  {O : ℝ × ℝ → Set ℝ}

/-- Length is at most time divided by the lower bound of f. -/
theorem length_le (hD : Dens f g) (s : Spot f lo hi l r) {y z : ℝ} (hy : l ≤ y) (hyz : y ≤ z)
    (hz : z ≤ r) : z - y ≤ (prim f z - prim f y)/lo := by
  rw [le_div_iff₀' s.pos, prim_sub hD.cont]
  calc lo*(z-y) = ∫ _t in y..z, lo := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    _ ≤ _ := intervalIntegral.integral_mono_on hyz intervalIntegrable_const
        (hD.cont.intervalIntegrable _ _) fun t ht => s.lower t ⟨hy.trans ht.1, ht.2.trans hz⟩

/-- The window of M cells from the cell j lies in a steep interval p, and the cell j contains a
point outside of the exceptional set of p. -/
def GoodCell (G : Finset (ℝ × ℝ)) (O : ℝ × ℝ → Set ℝ) (x : ℕ → ℝ) (M N j : ℕ) : Prop :=
  j + M ≤ N ∧ ∃ p ∈ G, p.1 ≤ x j ∧ x (j+M) ≤ p.2 ∧ ∃ y ∈ Icc (x j) (x (j+1)), y ∉ O p

/-- The cells that are not good are contained in a small set. -/
theorem bad_set (hD : Dens f g) (s : Spot f lo hi l r) (k : Threshold.Cuts f l r h N x) (hh : 0 < h)
    (hM : 0 < M) (hN : prim f r < prim f l + (N+1:ℕ)*h) {m : ℝ}
    (hOf : volume (⋃ p ∈ G, O p) ≠ ⊤) (hOm : volume.real (⋃ p ∈ G, O p) ≤ m) :
    ∃ s : Finset (ℝ × ℝ), volume.real (pieces s) ≤ m + (4*G.card+2)*(M*h/lo) ∧
      Icc (x N) r ⊆ pieces s ∧
      ∀ j < N, ∀ z ∈ Icc (x j) (x (j+1)), z ∈ pieces G → z ∉ pieces s → GoodCell G O x M N j := by
  classical
  obtain ⟨w, hw⟩ : ∃ w, w = M*h/lo := ⟨_, rfl⟩
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hw0 : 0 < w := by rw [hw]; have := s.pos; positivity
  let J := (Finset.range N).filter fun j =>
    ¬ GoodCell G O x M N j ∧ ∃ z ∈ Icc (x j) (x (j+1)), z ∈ pieces G
  let E : Set ℝ := (⋃ p ∈ G, O p) ∪ ((⋃ e ∈ endsOf G, Icc (e-w) (e+w)) ∪ Icc (r-w) r)
  have hE1 : volume (⋃ e ∈ endsOf G, Icc (e-w) (e+w)) ≠ ⊤ :=
    (measure_biUnion_lt_top (endsOf G).finite_toSet fun e _ => by simp).ne
  have hEf : volume E ≠ ⊤ := measure_union_ne_top hOf (measure_union_ne_top hE1 (by simp))
  have hEm : volume.real E ≤ m + (4*G.card+2)*w := by
    have h1 : volume.real (⋃ e ∈ endsOf G, Icc (e-w) (e+w)) ≤ (2*G.card)*(2*w) := by
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (2*w) fun e _ => ?_).trans ?_
      · rw [Real.volume_real_Icc_of_le (by linarith)]; linarith
      · rw [nsmul_eq_mul]
        have : ((endsOf G).card:ℝ) ≤ 2*G.card := by exact_mod_cast endsOf_card G
        gcongr
    have h2 : volume.real (Icc (r-w) r) = w := by
      rw [Real.volume_real_Icc_of_le (by linarith)]; ring
    have h3 := measureReal_union_le (μ := volume) (⋃ p ∈ G, O p)
      ((⋃ e ∈ endsOf G, Icc (e-w) (e+w)) ∪ Icc (r-w) r)
    have h4 := measureReal_union_le (μ := volume) (⋃ e ∈ endsOf G, Icc (e-w) (e+w)) (Icc (r-w) r)
    change volume.real E ≤ _ at h3
    linarith
  -- lengths of cells and windows
  have len {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) (hjM : j ≤ i + M) : x j - x i ≤ w := by
    refine (length_le hD s (k.mem i (hij.trans hj)).1 (k.mono hD s hh hij hj)
      (k.mem j hj).2).trans ?_
    rw [hw, k.time j hj, k.time i (hij.trans hj)]
    refine div_le_div_of_nonneg_right ?_ s.pos.le
    have : (j:ℝ) ≤ i + M := by exact_mod_cast hjM
    nlinarith
  have hsub (j) (hj : j ∈ J) : Icc (x j) (x (j+1)) ⊆ E := by
    obtain ⟨hjN, hbad, z, hz, hzG⟩ := Finset.mem_filter.mp hj
    have hjN := Finset.mem_range.mp hjN
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hzG
    have l1 := len (Nat.le_succ j) hjN (by omega)
    intro y hy
    by_cases hjM : j + M ≤ N
    · by_cases h1 : p.1 ≤ x j
      · by_cases h2 : x (j+M) ≤ p.2
        · refine .inl (mem_iUnion₂.mpr ⟨p, hp, ?_⟩)
          by_contra h3
          exact hbad ⟨hjM, p, hp, h1, h2, y, hy, h3⟩
        · refine .inr (.inl (mem_iUnion₂.mpr ⟨p.2, snd_endsOf hp, ?_⟩))
          have l2 := len (Nat.le_add_right j M) hjM le_rfl
          have l3 := k.mono hD s hh (show j+1 ≤ j+M by omega) hjM
          have := hzp.2
          constructor <;> linarith [hy.1, hy.2, hz.1, hz.2]
      · refine .inr (.inl (mem_iUnion₂.mpr ⟨p.1, fst_endsOf hp, ?_⟩))
        have := hzp.1
        constructor <;> linarith [hy.1, hy.2, hz.1, hz.2]
    · refine .inr (.inr ⟨?_, hy.2.trans (k.mem _ hjN).2⟩)
      have l2 := length_le hD s (k.mem j hjN.le).1 (k.mem j hjN.le).2 le_rfl
      have l3 : (prim f r - prim f (x j))/lo ≤ w := by
        rw [hw, k.time j hjN.le]
        refine div_le_div_of_nonneg_right ?_ s.pos.le
        have : ((N+1:ℕ):ℝ) ≤ j + M := by exact_mod_cast (by omega : N+1 ≤ j+M)
        nlinarith
      linarith [hy.1]
  have hend : Icc (x N) r ⊆ Icc (r-w) r := by
    refine Icc_subset_Icc_left ?_
    have l2 := length_le hD s (k.mem N le_rfl).1 (k.mem N le_rfl).2 le_rfl
    have l3 : (prim f r - prim f (x N))/lo ≤ w := by
      rw [hw, k.time N le_rfl]
      refine div_le_div_of_nonneg_right ?_ s.pos.le
      push_cast at hN
      nlinarith
    linarith
  refine ⟨insert (x N, r) (J.image fun j => (x j, x (j+1))), ?_, fun y hy =>
    mem_iUnion₂.mpr ⟨_, Finset.mem_insert_self _ _, hy⟩, fun j hj z hz hzG hzs => ?_⟩
  · rw [← hw]
    refine le_trans (measureReal_mono ?_ hEf) hEm
    intro y hy
    obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.mp hy
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact .inr (.inr (hend hyq))
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
      exact hsub j hj hyq
  · by_contra hbad
    exact hzs (mem_iUnion₂.mpr ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hbad, z, hz, hzG⟩)), hz⟩)

/-- In a good window f' is close to one slope, between points that are far apart. -/
theorem good_near (hD : Dens f g) (s : Spot f lo hi l r) (k : Threshold.Cuts f l r h N x)
    (hh : 0 < h) {c : ℝ} (a : ℝ × ℝ → ℝ) (ha : ∀ p ∈ G, p.1 < p.2 ∧ c ≤ |a p|)
    (hO : ∀ p ∈ G, Calm g (a p) p.1 p.2 (O p)) {j m : ℕ} (hm : 0 < m)
    (hosc : ∀ y ∈ Icc (x j) (x (j+8*m)), ∀ z ∈ Icc (x j) (x (j+8*m)), f y ≤ 6/5*f z)
    (hG : GoodCell G O x (8*m) N j) : ∃ a₀ : ℝ, c ≤ |a₀| ∧
      ∀ p ∈ Icc (x (j+m)) (x (j+2*m)), ∀ q ∈ Icc (x (j+5*m)) (x (j+6*m)), NearSlope g a₀ p q := by
  obtain ⟨hN, p₀, hp, h1, h2, y, hy, hyO⟩ := hG
  obtain ⟨hp12, hca⟩ := ha p₀ hp
  refine ⟨a p₀, hca, fun p hp' q hq => ?_⟩
  have mono {i i' : ℕ} (hii : i ≤ i') (hi' : i' ≤ j+8*m) := k.mono hD s hh hii (hi'.trans hN)
  have m1 := mono (show j ≤ j+m by omega) (by omega)
  have m2 := mono (show j+1 ≤ j+m by omega) (by omega)
  have m3 := mono (show j+2*m ≤ j+5*m by omega) (by omega)
  have m4 := mono (show j+6*m ≤ j+8*m by omega) le_rfl
  have m5 := mono (show j ≤ j+2*m by omega) (by omega)
  have m6 := mono (show j+5*m ≤ j+8*m by omega) (by omega)
  have m7 := mono (show j ≤ j+8*m by omega) (by omega)
  -- compare lengths by time
  have t0 := k.time j (by omega)
  have t2 := k.time (j+2*m) (by omega)
  have t5 := k.time (j+5*m) (by omega)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  let F := f (x j)
  have hF : 0 < F := s.fpos (k.mem j (by omega))
  have e1 : (x (j+2*m) - x j)*(5/6*F) ≤ 2*m*h := by
    have : (x (j+2*m) - x j)*(5/6*F) ≤ prim f (x (j+2*m)) - prim f (x j) := by
      rw [prim_sub hD.cont]
      calc (x (j+2*m) - x j)*(5/6*F) = ∫ _t in (x j)..(x (j+2*m)), 5/6*F := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ _ := intervalIntegral.integral_mono_on m5 intervalIntegrable_const
            (hD.cont.intervalIntegrable _ _) fun t ht => by
              have := hosc (x j) ⟨le_rfl, m7⟩ t ⟨ht.1, by linarith [ht.2]⟩
              simp only [F]; linarith
    rw [t0, t2] at this; push_cast at this; linarith
  have e2 : 3*m*h ≤ (x (j+5*m) - x (j+2*m))*(6/5*F) := by
    have : prim f (x (j+5*m)) - prim f (x (j+2*m)) ≤ (x (j+5*m) - x (j+2*m))*(6/5*F) := by
      rw [prim_sub hD.cont]
      refine (intervalIntegral.integral_mono_on m3 (hD.cont.intervalIntegrable _ _)
        intervalIntegrable_const fun t ht => hosc t ⟨by linarith [ht.1], by linarith [ht.2]⟩
          (x j) ⟨le_rfl, m7⟩).trans_eq ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [t2, t5] at this; push_cast at this; linarith
  have e3 : x (j+2*m) - x j ≤ x (j+5*m) - x (j+2*m) := by
    refine le_of_mul_le_mul_right ?_ hF
    nlinarith
  have e4 : p - y ≤ x (j+2*m) - x j := by linarith [hp'.2, hy.1]
  have e5 : x (j+5*m) - x (j+2*m) ≤ q - p := by linarith [hp'.2, hq.1]
  have m8 := mono (show j+1 ≤ j+5*m by omega) (by omega)
  have hyq : y ≤ q := by linarith [hy.2, hq.1]
  have e6 : (∫ z in p..q, |g z - a p₀|) ≤ ∫ z in y..q, |g z - a p₀| :=
    intervalIntegral.integral_mono_interval (by linarith [hy.2, hp'.1])
      (by linarith [hp'.2, hq.1]) le_rfl (Eventually.of_forall fun _ => abs_nonneg _)
      (hD.dev_int _ _ _)
  have e7 := hO p₀ hp y hyO y q (h1.trans hy.1) le_rfl hyq (by linarith [hq.2])
  unfold NearSlope
  have e8 := mul_le_mul_of_nonneg_left (show q - y ≤ 2*(q-p) by linarith)
    (show 0 ≤ |a p₀|/8 by positivity)
  linarith

end OracleCount.Tolerance

module

public import CountClt.PiecesGrid
import CountClt.PiecesCutter
import CountClt.PiecesNormal
import CountClt.PiecesZone
import CountClt.DefectVar
import CountClt.Envelope
import Mathlib.Tactic

/-! # The normal limit for densities with critical points

Lemma 9 of `oracle/notes/clt-class-lean.md`. The variance of the count of a short zone around a
critical point is small (`ZoneVar`, from `zone_variance`). So the count is close to a sum of centred
counts over the windows outside of the zones (`Bumpy.exists_approx`). First the zones are made
short, then the windows long, then n large. With `Bumpy.variance_low` this gives the order of the
variance and the normal limit (`count_normal_bumpy`, `count_normal_bumpy_cdf`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot OracleCount.AlmostSure

variable {f : ℝ → ℝ} {Z : Finset ℝ} {ε : ℝ}
  {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ} {count : (ℝ → ℝ) → ∀ n : ℕ, (Fin n → ℝ) → ℝ}

/-- The variance of the count of a short zone around x₀ is at most a constant times the length of
the zone times n. The constant does not depend on J. -/
def ZoneVar (f : ℝ → ℝ) (x₀ : ℝ) : Prop :=
  ∃ ϑ₁ : ℝ, 0 < ϑ₁ ∧ ∀ ϑ₀, 0 < ϑ₀ → ϑ₀ ≤ ϑ₁ → ∃ C : ℝ, ∀ J : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ win, IsWin win → Var[win f n (zl x₀ (ϑ₀/2^J)) (zr x₀ (ϑ₀/2^J));
      poissonSample (densLaw f) n] ≤ C*(ϑ₀/2^J)*n

/-- Short zones with small variances. The number of gaps of the frame has a bound that is fixed
before the zones. -/
theorem exists_zones (hz : ∀ z ∈ Z, ZoneVar f z) (hZ : ∀ z ∈ Z, z ∈ Icc (0:ℝ) 1) {q₁ q₂ ϑ₂ δ : ℝ}
    (h0 : 0 < q₁) (h12 : q₁ < q₂) (h1 : q₂ < 1) (hq1 : q₁ ∉ Z) (hq2 : q₂ ∉ Z) (hϑ₂ : 0 < ϑ₂)
    (hδ : 0 < δ) : ∃ (ϑ : ℝ) (N i₁ i₂ : ℕ) (s : ℕ → ℝ), 0 < ϑ ∧ ϑ ≤ ϑ₂ ∧ N ≤ 2*Z.card+3 ∧
      Frame Z ϑ q₁ q₂ N i₁ i₂ s ∧ ∀ᶠ n : ℕ in atTop, ∀ z ∈ Z, ∀ win, IsWin win →
        Var[win f n (zl z ϑ) (zr z ϑ); poissonSample (densLaw f) n] ≤ δ*n := by
  have hz' : ∀ z, ∃ ϑ₁ : ℝ, 0 < ϑ₁ ∧ (z ∈ Z → ∀ ϑ₀, 0 < ϑ₀ → ϑ₀ ≤ ϑ₁ → ∃ C : ℝ, ∀ J : ℕ,
      ∀ᶠ n : ℕ in atTop, ∀ win, IsWin win → Var[win f n (zl z (ϑ₀/2^J)) (zr z (ϑ₀/2^J));
        poissonSample (densLaw f) n] ≤ C*(ϑ₀/2^J)*n) := fun z => by
    by_cases h : z ∈ Z
    · obtain ⟨t, h1, h2⟩ := hz z h; exact ⟨t, h1, fun _ => h2⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  choose t ht hz' using hz'
  obtain ⟨t₀, ht₀, htZ⟩ := exists_pos_le Z (g := t) fun z _ => ht z
  obtain ⟨t₁, ht₁, o1⟩ := exists_off hq1
  obtain ⟨t₂, ht₂, o2⟩ := exists_off hq2
  obtain ⟨d, hd, hsep⟩ := exists_sep Z
  set ϑ₀ := min (min t₀ ϑ₂) (min (min t₁ t₂) (d/4)) with hϑ₀
  have hpos : 0 < ϑ₀ := lt_min (lt_min ht₀ hϑ₂) (lt_min (lt_min ht₁ ht₂) (by positivity))
  have l1 : ϑ₀ ≤ t₀ := (min_le_left _ _).trans (min_le_left _ _)
  have l2 : ϑ₀ ≤ ϑ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have l3 : ϑ₀ ≤ t₁ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have l4 : ϑ₀ ≤ t₂ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have l5 : ϑ₀ ≤ d/4 := (min_le_right _ _).trans (min_le_right _ _)
  have hC : ∀ z, ∃ C : ℝ, z ∈ Z → ∀ J : ℕ, ∀ᶠ n : ℕ in atTop, ∀ win, IsWin win →
      Var[win f n (zl z (ϑ₀/2^J)) (zr z (ϑ₀/2^J)); poissonSample (densLaw f) n] ≤
        C*(ϑ₀/2^J)*n := fun z => by
    by_cases h : z ∈ Z
    · obtain ⟨C, h1⟩ := hz' z h ϑ₀ hpos (l1.trans (htZ z h)); exact ⟨C, fun _ => h1⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose C hC using hC
  set S := ∑ z ∈ Z, |C z| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun z _ => abs_nonneg _
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (S*ϑ₀/δ) one_lt_two
  have hp : (0:ℝ) < 2^J := by positivity
  set ϑ := ϑ₀/2^J with hϑ
  have hϑ0 : 0 < ϑ := by positivity
  have hle : ϑ ≤ ϑ₀ := div_le_self hpos.le (one_le_pow₀ one_le_two)
  have hsmall : S*ϑ ≤ δ := by
    rw [hϑ, mul_div_assoc', div_le_iff₀ hp]
    rw [div_lt_iff₀ hδ] at hJ
    linarith
  obtain ⟨N, i₁, i₂, s, hN, hs⟩ := exists_frame hϑ0 hZ
    (fun z hz z' hz' hne => by linarith [hsep z hz z' hz' hne]) h0 h12 h1
    (fun z hz => (hle.trans l3).trans (o1 z hz)) (fun z hz => (hle.trans l4).trans (o2 z hz))
  refine ⟨ϑ, N, i₁, i₂, s, hϑ0, hle.trans l2, hN, hs, ?_⟩
  refine (Finset.eventually_all Z).mpr fun z hz => ?_
  filter_upwards [hC z hz J] with n hn win hw
  refine (hn win hw).trans (mul_le_mul_of_nonneg_right ?_ n.cast_nonneg)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hϑ0.le) hsmall
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun z => |C z|)
    (fun z _ => abs_nonneg _) hz)

/-- **The approximation by the windows outside of the zones.** The rest has a standard deviation of
at most ε √n. The variance of the normal law is bounded, and it inherits every lower bound of the
count. -/
theorem Bumpy.exists_approx (h : Bumpy f) (hf : Continuous f) [IsProbabilityMeasure (densLaw f)]
    (hw : IsWin win) (hε : 0 < ε) {X : ∀ n, (Fin n → ℝ) → ℝ}
    (hX : ∀ n, 0 < n → X n = fun x => win f n 0 1 (draw n x)) :
    ∃ (S : ∀ n, (Fin n → ℝ) → ℝ) (w : ℕ → ℝ), Approx (fun n => iidLaw (densLaw f) n) X S w ε ∧
      (∃ D, ∀ᶠ n in atTop, w n ≤ D) ∧
      ∀ c : ℝ, 0 ≤ c → (∀ᶠ n : ℕ in atTop, ∀ β : ℝ,
        c * n ≤ Var[fun w => win f n 0 1 w - β * (w.1:ℝ); poissonSample (densLaw f) n]) →
        ∀ᶠ n in atTop, √c - ε ≤ √(w n) := by
  have hr := h.regular hf
  have hd := hr.h1
  obtain ⟨Z, hcrit, hK⟩ := h.crit
  have hZ : ∀ z ∈ Z, z ∈ Icc (0:ℝ) 1 := fun z hz => (hcrit z hz).choose_spec.1
  obtain ⟨lo, hi, Λ, hb⟩ := exists_bounds hf hr.pos hr.lip
  have hhi : 0 < hi := hb.lo_pos.trans_le ((hb.low 0 (by simp)).trans (hb.high 0 (by simp)))
  obtain ⟨M, hM⟩ := envelope hf hd hr.pos hr.lip one_pos
  obtain ⟨q₁, q₂, h0, h12, h1, hq1, hq2, m1, m2, m3⟩ := exists_quarters hr Z
  obtain ⟨ϑ₂, hϑ₂, hO⟩ := exists_outer hr hZ hK
  -- the size of each of the errors
  set N₀ : ℝ := 2*Z.card+3 with hN₀
  have hN₀' : 0 < N₀ := by positivity
  set δ := ε/(8*N₀) with hδ
  have hδ0 : 0 < δ := by positivity
  -- the zones
  obtain ⟨ϑ, N, i₁, i₂, s, hϑ, hϑle, hN, F, hzone⟩ := exists_zones
    (fun z hz => (hcrit z hz).elim fun α hα => zone_variance hr hα) hZ h0 h12 h1 hq1 hq2 hϑ₂
    (show 0 < δ^2 by positivity)
  have hNle : (N:ℝ) ≤ N₀ := by rw [hN₀]; exact_mod_cast hN
  have hi1 : 0 < i₁ := by
    refine Nat.pos_of_ne_zero fun e => ?_
    have := F.cut1; rw [e, F.zero] at this; exact h0.ne this
  have hi12 : i₁ < i₂ := F.le12.lt_of_ne fun e => by
    have := F.cut1; rw [e, F.cut2] at this; exact h12.ne' this
  have hi2 : i₂ < N := F.le2.lt_of_ne fun e => by
    have := F.cut2; rw [e, F.one] at this; exact h1.ne' this
  -- the density with kinks and the length of the windows
  obtain ⟨G, hG, hGc, hGf⟩ := hO ϑ hϑ hϑle
  obtain ⟨b, C, hb0, hv⟩ := defect_variance (hG.regular hGc) (hG.hasCutter hGc)
  set L := 1 + b + |C|/δ^2 with hLdef
  have hq : 0 ≤ |C|/δ^2 := by positivity
  have hL1 : 1 ≤ L := by linarith
  have hL : 0 < L := by linarith
  have hbL : b ≤ L := by linarith
  have hCL : |C| ≤ δ^2*L := by
    rw [← div_le_iff₀' (by positivity)]; linarith
  -- the defects at the points of the frame
  have hdef : ∀ᶠ n : ℕ in atTop, ∀ i l, i < l → l < N → ∀ win, IsWin win →
      √Var[cutDefect win f n (s i) (s l) (s (l+1)); poissonSample (densLaw f) n] ≤ δ*√n := by
    have h3 : ∀ᶠ n : ℕ in atTop, ∀ e ∈ Finset.range N ×ˢ Finset.range N, e.1 < e.2 →
        ∀ win, IsWin win → ∫ w, cutDefect win f n (s e.1) (s e.2) (s (e.2+1)) w ^ 2
          ∂poissonSample (densLaw f) n ≤ δ^2*n := by
      refine (Finset.eventually_all _).mpr fun e he => ?_
      obtain ⟨-, h5⟩ := Finset.mem_product.mp he
      have h5 := Finset.mem_range.mp h5
      by_cases h6 : e.1 < e.2
      · have a1 : s e.1 < s e.2 :=
          (F.lt e.1 (by omega)).trans_le (F.mono h6 h5.le)
        filter_upwards [(small_off hr hK (F.mem (h6.le.trans h5.le)).1 a1 (F.lt e.2 h5)
          (F.mem h5).2 (F.out e.2 (by omega) h5)).sq hf (ε := δ^2) (by positivity)] with n hn _
        exact hn
      · exact .of_forall fun n h7 => absurd h7 h6
    filter_upwards [h3, eventually_gt_atTop 0] with n h3 hn i l hil hl win hw
    have h4 := h3 (i, l) (Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (hil.trans hl), Finset.mem_range.mpr hl⟩) hil win hw
    have m := cutDefect_memLp (x := s i) (y := s l) (z := s (l+1)) hw hf hn
    refine (Real.sqrt_le_sqrt ((variance_le_expectation_sq m.aestronglyMeasurable).trans h4)).trans
      (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hδ0.le]
  -- the grid
  have hgrid : ∀ n : ℕ, ∃ e : ℕ × (ℕ → ℝ) × (ℕ → ℕ), (∃ K p r, IsGrid n L N s K p r) →
      IsGrid n L N s e.1 e.2.1 e.2.2 := fun n => by
    by_cases h3 : ∃ K p r, IsGrid n L N s K p r
    · obtain ⟨K, p, r, g⟩ := h3; exact ⟨(K, p, r), fun _ => g⟩
    · exact ⟨(0, fun _ => 0, fun _ => 0), fun h' => absurd h' h3⟩
  choose e he using hgrid
  let K (n : ℕ) : ℕ := (e n).1
  let p (n : ℕ) : ℕ → ℝ := (e n).2.1
  let r (n : ℕ) : ℕ → ℕ := (e n).2.2
  let Y (n : ℕ) := offCen win f n Z ϑ (p n) (K n)
  have hg : ∀ᶠ n : ℕ in atTop, 0 < n ∧ IsGrid n L N s (K n) (p n) (r n) := by
    filter_upwards [exists_isGrid hL F.zero F.one F.lt, eventually_gt_atTop 0] with n h3 hn
    exact ⟨hn, he n h3⟩
  -- the rests of the gaps
  have hrun : ∀ᶠ n : ℕ in atTop, ∀ i j, i < j → j ≤ N →
      √Var[fun w => win f n (s i) (s j) w - offSum win f n Z ϑ (p n) (r n) i j w;
        poissonSample (densLaw f) n] ≤ 2*(j - i)*(δ*√n) := by
    filter_upwards [hg, hdef, hzone, hv] with n ⟨hn, g⟩ hdef hzone hv i j hij hj
    refine g.run_sd hL F.lt hw hf hn (fun l hl => ?_) (fun i l hil hl => hdef i l hil hl win hw)
      hij hj
    have h3 : Var[fun w => win f n (s l) (s (l+1)) w - offSum win f n Z ϑ (p n) (r n) l (l+1) w;
        poissonSample (densLaw f) n] ≤ δ^2*n := by
      rcases F.zone l hl with ⟨z, hz, e1, e2⟩ | hoff
      · simp only [offSum_zone g hL hl hz e1 e2, sub_zero]
        rw [e1, e2]
        exact hzone z hz win hw
      · exact g.gap_var F.zero F.one hd hG.h1 hGc hw hn hL hbL hCL hl hoff hGf hv.1
    refine (Real.sqrt_le_sqrt h3).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hδ0.le]
  have hNδ : 2*N*δ ≤ ε/4 := by
    calc 2*N*δ ≤ 2*N₀*δ := by gcongr
      _ = ε/4 := by rw [hδ]; field_simp; norm_num
  have hcut := sd_cuts hf hd h0 h12 h1 m1 m2 m3
    (small_off hr hK le_rfl h0 (h12.trans h1) le_rfl hq1)
    (small_off hr hK h0.le h12 h1 le_rfl hq2) (half_pos hε)
  -- the normal limit
  have hc : 0 < gridConst lo hi L := by
    have := hb.lo_pos
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hW : ∀ᶠ n in atTop, Windows (densLaw f) (16*(|M 4| * (2*L)^4)) (gridConst lo hi L) n
      (HalfGrid.region (p n) (K n)) (Y n) := by
    filter_upwards [hg, hM] with n ⟨hn, g⟩ hM
    refine g.windows F.zero F.one hb hhi hf hd hn hL1 (abs_nonneg _) hw fun x z h0 h1 hxz => ?_
    obtain ⟨V, hV, hle⟩ := hM x z h0 h1 hxz
    have hxz' : x < z := by
      have : 0 < 1*(n:ℝ)^(-(1/3):ℝ) := by positivity
      linarith
    refine (integral_mono_of_nonneg (ae_of_all _ fun w => by positivity) (hV.int 4) ?_).trans
      ((hV.le 4).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
    filter_upwards [hle] with w hle
    exact pow_le_pow_left₀ (hw.range hf hn hxz' w).1 (hle x z le_rfl le_rfl hxz win hw) 4
  obtain ⟨c1, c2, c3⟩ := Windows.clt hc hW
  refine ⟨fun n x => total (Y n) (draw n x), fun n => sigP (densLaw f) n (Y n),
    ⟨?_, fun t => ?_, c2, c3, ?_, ?_⟩,
    ⟨(1+8*(16*(|M 4| * (2*L)^4)))/gridConst lo hi L, ?_⟩, fun c hc0 hlow => ?_⟩
  · filter_upwards [hg] with n ⟨hn, g⟩
    have c := g.cuts hL F.zero F.one
    exact four_two (memLp_iid (offCen_memLp c hw hf hn) (offCen_meas c hw hf hn))
  · simpa only [Complex.ofReal_neg] using c1 t
  · filter_upwards [hg, hrun, hcut] with n ⟨hn, g⟩ hrun hcut
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have k1 := hcut win hw (offSum win f n Z ϑ (p n) (r n) 0 i₁)
      (offSum win f n Z ϑ (p n) (r n) i₁ i₂) (offSum win f n Z ϑ (p n) (r n) i₂ N)
      (by have := offSum_meas (Z := Z) (ϑ := ϑ) g hL hw hf hn i₁.zero_le (hi12.trans hi2).le
          rwa [F.zero, F.cut1] at this)
      (by have := offSum_meas (Z := Z) (ϑ := ϑ) g hL hw hf hn hi12.le hi2.le
          rwa [F.cut1, F.cut2] at this)
      (by have := offSum_meas (Z := Z) (ϑ := ϑ) g hL hw hf hn hi2.le le_rfl
          rwa [F.cut2, F.one] at this)
      (offSum_memLp g hL hw hf hn _ (hi12.trans hi2).le) (offSum_memLp g hL hw hf hn _ hi2.le)
      (offSum_memLp g hL hw hf hn _ le_rfl)
    have r1 := hrun 0 i₁ hi1 (hi12.trans hi2).le
    have r2 := hrun i₁ i₂ hi12 hi2.le
    have r3 := hrun i₂ N hi2 le_rfl
    rw [F.zero, F.cut1] at r1
    rw [F.cut1, F.cut2] at r2
    rw [F.cut2, F.one] at r3
    have h3 : √3 ≤ (2:ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have k2 := k1.trans (add_le_add_left (mul_le_mul h3 (add_le_add (add_le_add r1 r2) r3)
      (by positivity) (by norm_num)) _)
    have k3 : 2*(2*((i₁:ℝ) - (0:ℕ))*(δ*√n) + 2*((i₂:ℝ) - i₁)*(δ*√n) + 2*((N:ℝ) - i₂)*(δ*√n)) +
        ε/2*√n ≤ ε*√n := by
      calc _ = 2*(2*N*δ)*√n + ε/2*√n := by push_cast; ring
        _ ≤ 2*(ε/4)*√n + ε/2*√n := by gcongr
        _ = _ := by ring
    have e1 : (fun x => win f n 0 1 (draw n x) - total (Y n) (draw n x)) = fun x =>
        (win f n 0 1 (draw n x) - (offSum win f n Z ϑ (p n) (r n) 0 i₁ (draw n x) +
          offSum win f n Z ϑ (p n) (r n) i₁ i₂ (draw n x) +
          offSum win f n Z ϑ (p n) (r n) i₂ N (draw n x))) +
          ∑ a ∈ Finset.range (K n), ∫ v, offPart win f n Z ϑ (p n) a v
            ∂poissonSample (densLaw f) n := by
      funext x
      rw [total_offCen, offSum_add g i₁.zero_le hi12.le hi2.le,
        offSum_add g i₂.zero_le hi2.le le_rfl, offSum, g.zero, g.one, Finset.range_eq_Ico]
      ring
    have mm : Measurable fun x => win f n 0 1 (draw n x) -
        (offSum win f n Z ϑ (p n) (r n) 0 i₁ (draw n x) +
          offSum win f n Z ϑ (p n) (r n) i₁ i₂ (draw n x) +
          offSum win f n Z ϑ (p n) (r n) i₂ N (draw n x)) := by
      have mo {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
          Measurable (offSum win f n Z ϑ (p n) (r n) i j) :=
        (offSum_meas g hL hw hf hn hij hj).mono (countField_le _) le_rfl
      exact ((hw.meas hf hn zero_lt_one).sub (((mo i₁.zero_le (hi12.trans hi2).le).add
        (mo hi12.le hi2.le)).add (mo hi2.le le_rfl))).comp (measurable_draw n)
    rw [hX n hn]
    simp only
    rw [e1, variance_add_const mm.aestronglyMeasurable]
    have a4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (k2.trans k3) 2
    rwa [Real.sq_sqrt (variance_nonneg _ _), mul_pow, Real.sq_sqrt hn'.le] at a4
  · filter_upwards [hW, hg] with n hW ⟨hn, _⟩
    exact (hW.var_bounds hc hn).1
  · filter_upwards [hW, hg] with n hW ⟨hn, _⟩
    have := hW.var_bounds hc hn
    refine le_trans ?_ this.2.2
    unfold sigP; linarith [sq_nonneg (covP (densLaw f) n (Y n))]
  · filter_upwards [hg, hrun, hlow] with n ⟨hn, g⟩ hrun hlow
    have c := g.cuts hL F.zero F.one
    refine total_low hf hn hw (four_two (offCen_memLp c hw hf hn)) hc0 hlow ?_
    have r1 := hrun 0 N (by omega) le_rfl
    rw [F.zero, F.one] at r1
    have e1 : (fun w => win f n 0 1 w - total (Y n) w) = fun w =>
        (win f n 0 1 w - offSum win f n Z ϑ (p n) (r n) 0 N w) +
          ∑ a ∈ Finset.range (K n), ∫ v, offPart win f n Z ϑ (p n) a v
            ∂poissonSample (densLaw f) n := by
      funext w
      rw [total_offCen, offSum, g.zero, g.one, Finset.range_eq_Ico]
      ring
    have mm : AEStronglyMeasurable (fun w => win f n 0 1 w - offSum win f n Z ϑ (p n) (r n) 0 N w)
        (poissonSample (densLaw f) n) :=
      ((four_two (hw.four hf hn zero_lt_one)).sub
        (offSum_memLp g hL hw hf hn 0 le_rfl)).aestronglyMeasurable
    rw [e1, variance_add_const mm]
    refine r1.trans ?_
    calc 2*((N:ℝ) - (0:ℕ))*(δ*√n) = 2*N*δ*√n := by push_cast; ring
      _ ≤ ε/4*√n := by gcongr
      _ ≤ _ := by gcongr; linarith

/-! ### The normal limit -/

/-- The order of the variance and the normal limit, from approximations by windows and the lower
bound of the variance in the Poisson model. -/
theorem count_normal_from [IsProbabilityMeasure (densLaw f)] (hr : Regular f)
    (ha : ∀ win, IsWin win → ∀ ε : ℝ, 0 < ε → ∀ X : ∀ n, (Fin n → ℝ) → ℝ,
      (∀ n, 0 < n → X n = fun x => win f n 0 1 (draw n x)) →
      ∃ (S : ∀ n, (Fin n → ℝ) → ℝ) (w : ℕ → ℝ), Approx (fun n => iidLaw (densLaw f) n) X S w ε ∧
        (∃ D, ∀ᶠ n in atTop, w n ≤ D) ∧
        ∀ c : ℝ, 0 ≤ c → (∀ᶠ n : ℕ in atTop, ∀ β : ℝ,
          c * n ≤ Var[fun w => win f n 0 1 w - β * (w.1:ℝ); poissonSample (densLaw f) n]) →
          ∀ᶠ n in atTop, √c - ε ≤ √(w n))
    (hv : VarianceLow f) (hc : IsExtreme count) :
    (∃ c C : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * n ≤ Var[count f n; sampleLaw f n] ∧ Var[count f n; sampleLaw f n] ≤ C * n) ∧
    TendstoInDistribution (fun (n : ℕ) (X : Fin n → ℝ) =>
        (count f n X - ∫ Y, count f n Y ∂sampleLaw f n) / √(Var[count f n; sampleLaw f n]))
      atTop (id : ℝ → ℝ) (fun n => sampleLaw f n) (gaussianReal 0 1) := by
  obtain ⟨win, hw, hX⟩ := hc.exists_win hr.cont
  obtain ⟨c, hc0, hlow⟩ := hv
  have hsq : 0 < √c := Real.sqrt_pos.mpr hc0
  have mX (n : ℕ) : MemLp (count f n) 2 (sampleLaw f n) := hc.memLp hr.h1 n
  have key : ∀ ε, 0 < ε → ∃ S w, Approx (fun n => sampleLaw f n) (count f) S w ε ∧
      (∃ D, ∀ᶠ n in atTop, w n ≤ D) ∧ ∀ᶠ n in atTop, √c - ε ≤ √(w n) := fun ε hε => by
    obtain ⟨S, w, h1, h2, h3⟩ := ha win hw ε hε (count f) hX
    exact ⟨S, w, h1, h2, h3 c hc0.le (hlow.mono fun n h => h win hw)⟩
  refine ⟨?_, normal_limit mX hsq key⟩
  obtain ⟨C, -, h1⟩ := var_order mX hsq key
  refine ⟨(√c/4)^2, C^2, by positivity, ?_⟩
  filter_upwards [h1, eventually_gt_atTop 0] with n ⟨h2, h3⟩ hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h4 := pow_le_pow_left₀ (by positivity) h2 2
  have h5 := pow_le_pow_left₀ (dev_nonneg _) h3 2
  rw [dev_sq] at h4 h5
  exact ⟨(le_div_iff₀ hn').mp h4, (div_le_iff₀ hn').mp h5⟩

/-- The normal limit in elementary form. -/
theorem cdf_of_normal [IsProbabilityMeasure (densLaw f)]
    (h : (∃ c C : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * n ≤ Var[count f n; sampleLaw f n] ∧ Var[count f n; sampleLaw f n] ≤ C * n) ∧
    TendstoInDistribution (fun (n : ℕ) (X : Fin n → ℝ) =>
        (count f n X - ∫ Y, count f n Y ∂sampleLaw f n) / √(Var[count f n; sampleLaw f n]))
      atTop (id : ℝ → ℝ) (fun n => sampleLaw f n) (gaussianReal 0 1)) (x : ℝ) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real {X | count f n X ≤
      (∫ Y, count f n Y ∂sampleLaw f n) + x * √(Var[count f n; sampleLaw f n])}) atTop
      (𝓝 ((gaussianReal 0 1).real (Iic x))) := by
  obtain ⟨⟨c, C, hc0, h1⟩, h2⟩ := h
  have hm := h2.forall_aemeasurable
  have h3 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h2.tendsto
    (E := Iic x) (by
      have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
      simp)
  have h4 := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h3
  simp only [Measure.map_id] at h4
  refine Tendsto.congr' ?_ h4
  filter_upwards [h1, eventually_gt_atTop 0] with n hn hn0
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hs : 0 < √(Var[count f n; sampleLaw f n]) :=
    Real.sqrt_pos.mpr ((by positivity : 0 < c*n).trans_le hn.1)
  simp only [Function.comp_apply, Measure.coe_toProbabilityMeasure]
  rw [Measure.map_apply_of_aemeasurable (hm n) measurableSet_Iic]
  congr 1
  congr 1
  ext X
  simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
  rw [div_le_iff₀ hs, sub_le_iff_le_add']

/-- **The normal limit for densities with critical points.** The variance of the least and of the
greatest optimal number of bins has the exact order n, and the standardized count is normal in the
limit. -/
theorem count_normal_bumpy {f : ℝ → ℝ} [hF : Fact (Bumpy f)] (hc : IsExtreme count) :
    (∃ c C : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * n ≤ Var[count f n; sampleLaw f n] ∧ Var[count f n; sampleLaw f n] ≤ C * n) ∧
    TendstoInDistribution (fun (n : ℕ) (X : Fin n → ℝ) =>
        (count f n X - ∫ Y, count f n Y ∂sampleLaw f n) / √(Var[count f n; sampleLaw f n]))
      atTop (id : ℝ → ℝ) (fun n => sampleLaw f n) (gaussianReal 0 1) := by
  obtain ⟨g, hg, hs, hl, he⟩ := hF.out.exists_cont
  have := hs.h1.prob
  have h1 := count_normal_from (hs.regular hg)
    (fun _ hw _ hε _ hX => hs.exists_approx hg hw hε hX) (hs.variance_low hg) hc
  have e : count g = count f := funext fun n => hc.congr he n
  simpa only [sampleLaw, e, hl] using h1

/-- `count_normal_bumpy` in elementary form. -/
theorem count_normal_bumpy_cdf {f : ℝ → ℝ} (h : Bumpy f) (hc : IsExtreme count) (x : ℝ) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real {X | count f n X ≤
      (∫ Y, count f n Y ∂sampleLaw f n) + x * √(Var[count f n; sampleLaw f n])}) atTop
      (𝓝 ((gaussianReal 0 1).real (Iic x))) := by
  have : Fact (Bumpy f) := ⟨h⟩
  exact cdf_of_normal (count_normal_bumpy hc) x

end OracleCount.CLT

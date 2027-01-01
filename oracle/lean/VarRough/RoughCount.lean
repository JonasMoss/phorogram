module

public import VarRough.WindowSmall
public import CountClt.LimitCount
public import SharpCount.DeficitCalm
public import SharpCount.DeficitCharge
import Mathlib.Tactic

/-! # The count in a window for a rough target

The data come from a density φ of the class `Smooth`, but the histogram is fitted to another target
F. In the window F is close to φ, and the slope of F is close to the slope of φ in the mean
(`RoughOn`). `rough_count`: the number of bins of a best partition for F is its number of
up-crossings, up to weak up-crossings, a part of the cost, and up-crossings in a small set. The bins
where the slope of F is bad lie in this set, which does not depend on the sample. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.VarRough
open GeneralPilot SharpRisk SharpCount OracleCount.AlmostSure OracleCount.CLT

variable {f g F G φ γ : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B P : Bins} {u v e x β M : ℝ}

/-- In the windows the target F with slope G is close to the density φ with slope γ. -/
structure RoughOn (F G φ γ : ℝ → ℝ) (u v : ℕ → ℝ) : Prop where
  cont : Continuous F
  int : ∀ s t, IntervalIntegrable G volume s t
  prim : ∀ s t, F t - F s = ∫ z in s..t, G z
  slope : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (∫ z in (u n)..(v n), |G z - γ (u n)|) ≤ ε*(v n - u n)
  near : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Icc (u n) (v n), |F x - φ x| ≤ ε*(v n - u n)

/-- `contacts_window` with an exceptional set D. A contact in a bin of moderate height may also have
its bin in D. -/
theorem contacts_rough {D : Set ℝ} {F : ℝ} (hf : Continuous f) (hn : 0 < n) (hB : WinFit f X u v e B)
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hi : Function.Injective X) (hXv : ∀ i, X i ≠ v) (huv : u < v)
    (hβ1 : β < 1) (hF : 0 < F) (hFM : F ≤ M/4) (hfM : ∀ x ∈ Icc u v, f x ≤ M/2)
    (hno : (∀ d ∈ winPart u v B, ∀ x ∈ contacts X B, x ∈ Ioo d.1 d.2 → sampleHeight X d.1 d.2 ≤ M →
        (∃ i, X i ∈ Ico x (x + β/(n*sampleHeight X d.1 d.2))) ∨ Ioo d.1 d.2 ⊆ D) ∨
      (∀ d ∈ winPart u v B, ∀ x ∈ contacts X B, x ∈ Ioo d.1 d.2 → sampleHeight X d.1 d.2 ≤ M →
        (∃ i, X i ∈ Ico (x - β/(n*sampleHeight X d.1 d.2)) x) ∨ Ioo d.1 d.2 ⊆ D)) :
    (ups X B (Ico u v) : ℝ) ≤ occIn X u v B + weakUps β X B (Ico u v) +
      n*sqErr f X B u v/F + ups X B (D ∩ Ico u v) := by
  classical
  have hX0 (i) : 0 ≤ X i := (hX i).1.le
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨P, hP, hh, h0, -, -, href⟩ := exists_noContact hB.part hX0
  have hfin := contacts_finite hB.part hX0
  let N := hfin.toFinset.filter fun x => x ∈ Ioo u v
  have hN0 {x : ℝ} (hx : x ∈ N) : x ∈ contacts X B ∧ x ∈ Ioo u v := by simpa [N] using hx
  have hpiece (x) (hx : x ∈ N) := contact_piece hP hB.part h0 hh (hN0 hx).1
  choose! l r h hN using hpiece
  have hPu := knot_refine hB.part hP href hB.left
  have hPv := knot_refine hB.part hP href hB.right
  -- the piece of a contact lies in the window
  have hbin (x) (hx : x ∈ N) : (l x,x) ∈ winPart u v P ∧ (x,r x) ∈ winPart u v P := by
    obtain ⟨p0, p1, p2, p3⟩ := (hN x hx).lt hP
    have hx' := (hN0 hx).2
    refine ⟨Finset.mem_filter.mpr ⟨(hN x hx).left, ?_, hx'.2.le⟩,
      in_window hP hPu hPv (hN x hx).right ⟨le_rfl, p2⟩ ⟨hx'.1.le, hx'.2⟩⟩
    exact (knot_side hP hPu (hN x hx).left).resolve_left hx'.1.not_ge
  have hB' (x) (hx : x ∈ N) : ∃ d ∈ winPart u v B, x ∈ Ioo d.1 d.2 ∧
      h x = sampleHeight X d.1 d.2 ∧ r x ≤ d.2 := by
    obtain ⟨⟨d, hd, ho, hxd, -⟩, hx'⟩ := hN0 hx
    refine ⟨d, in_window hB.part hB.left hB.right hd ⟨hxd.1.le, hxd.2⟩ ⟨hx'.1.le, hx'.2⟩, hxd,
      piece_height hP hB.part hh (hN x hx) hd hxd, ?_⟩
    obtain ⟨d', hd', d1, d2⟩ := href _ (hN x hx).right
    have h3 := ((hN x hx).lt hP).2.2.1
    have h4 : d' = d := by
      by_contra hne
      exact Set.disjoint_left.mp (hB.part.disjoint hd' hd hne) ⟨d1, h3.trans_le d2⟩
        ⟨hxd.1.le, hxd.2⟩
    rw [← h4]; exact d2
  let N₁ := N.filter fun x => h x ≤ M ∧ ¬ Ico x (r x) ⊆ D
  let N₂ := N.filter fun x => M < h x
  let N₃ := N.filter fun x => Ico x (r x) ⊆ D
  have hc : N.card ≤ N₁.card + N₂.card + N₃.card := by
    refine (Finset.card_le_card (t := N₁ ∪ N₂ ∪ N₃) fun x hx => ?_).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    simp only [Finset.mem_union, N₁, N₂, N₃, Finset.mem_filter, hx, true_and]
    by_cases h1 : Ico x (r x) ⊆ D
    · exact .inr h1
    · rcases le_or_gt (h x) M with h2 | h2
      exacts [.inl (.inl ⟨h2, h1⟩), .inl (.inr h2)]
  have c3 : N₃.card ≤ ups X B (D ∩ Ico u v) := by
    rw [← ups_eq_of_histogram hX hh]
    refine card_inside hP hX0 hi (fun x hx => hN x (Finset.mem_filter.mp hx).1) fun x hx y hy => ?_
    obtain ⟨hx, h1⟩ := Finset.mem_filter.mp hx
    have b2 := (Finset.mem_filter.mp (hbin x hx).2).2.2
    exact ⟨h1 hy, (hN0 hx).2.1.le.trans hy.1, hy.2.trans_le b2⟩
  -- low bins
  have c1 : N₁.card ≤ weakUps β X B (Ico u v) := by
    have e1 : weakUps β X P (Icc u v) = weakUps β X B (Ico u v) := by
      rw [weakUps_eq_of_histogram hX hh]
      unfold weakUps
      congr 1; ext i
      simp only [mem_ofPred_eq, mem_Icc, mem_Ico, (hXv i).le_iff_lt]
    rw [← e1]
    have sub : ∀ x ∈ N₁, Piece X P (l x) x (r x) (h x) :=
      fun x hx => hN x (Finset.mem_filter.mp hx).1
    have hI : ∀ x ∈ N₁, Icc (l x) (r x) ⊆ Icc u v := fun x hx => by
      obtain ⟨b1, b2⟩ := hbin x (Finset.mem_filter.mp hx).1
      exact Icc_subset_Icc (Finset.mem_filter.mp b1).2.1 (Finset.mem_filter.mp b2).2.2
    rcases hno with hno | hno
    · refine card_weak_right hP hX0 sub hβ1 hI fun x hx => ?_
      obtain ⟨hx, hM, hD⟩ := Finset.mem_filter.mp hx
      obtain ⟨d, hd, hxd, he, hr⟩ := hB' x hx
      rw [he] at hM ⊢
      exact (hno d hd x (hN0 hx).1 hxd hM).resolve_right fun h1 =>
        hD fun y hy => h1 ⟨hxd.1.trans_le hy.1, hy.2.trans_le hr⟩
    · refine card_weak_left hP hX0 hi sub hβ1 hI fun x hx => ?_
      obtain ⟨hx, hM, hD⟩ := Finset.mem_filter.mp hx
      obtain ⟨d, hd, hxd, he, hr⟩ := hB' x hx
      rw [he] at hM ⊢
      exact (hno d hd x (hN0 hx).1 hxd hM).resolve_right fun h1 =>
        hD fun y hy => h1 ⟨hxd.1.trans_le hy.1, hy.2.trans_le hr⟩
  -- high bins
  have c2 : (N₂.card:ℝ) ≤ n*sqErr f X B u v/F := by
    rw [le_div_iff₀ hF]
    have h1 (x) (hx : x ∈ N₂) : F ≤ binCost f n (draw n X) (x, r x) := by
      obtain ⟨hx, hM⟩ := Finset.mem_filter.mp hx
      have p := hN x hx
      have h2 := (p.lt hP).2.2.1
      have hw := sub_pos.mpr h2
      have b2 := (Finset.mem_filter.mp (hbin x hx).2).2.2
      have e : sampleHeight X x (r x) = h x := by
        rw [sampleHeight, p.mass_right, mul_div_cancel_right₀ _ hw.ne']
      have h3 : (r x - x)*(h x/2)^2 ≤ binLossOf f X x (r x) := by
        rw [binLossOf, ← smul_eq_mul, ← intervalIntegral.integral_const]
        refine intervalIntegral.integral_mono_on h2.le intervalIntegrable_const
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun z hz => ?_
        rw [e, sub_sq_comm]
        have := hfM z ⟨(hN0 hx).2.1.le.trans hz.1, hz.2.trans b2⟩
        exact pow_le_pow_left₀ (by linarith [p.pos]) (by linarith) 2
      have h4 := (p.width hP).2
      rw [binCost_draw hn]
      have h5 := mul_le_mul_of_nonneg_left h3 hn'.le
      have h6 : M/4*1 ≤ h x/4*(n*h x*(r x - x)) :=
        mul_le_mul (by linarith) h4 zero_le_one (by linarith [p.pos])
      calc F ≤ M/4*1 := by linarith
        _ ≤ _ := h6
        _ = n*((r x - x)*(h x/2)^2) := by ring
        _ ≤ _ := h5
    have h2 := Finset.card_nsmul_le_sum N₂ _ F h1
    rw [nsmul_eq_mul] at h2
    refine h2.trans ?_
    have h3 : sqErr f X B u v = sqErr f X P u v := by
      rw [sqErr, sqErr, intervalIntegral.integral_of_le huv.le,
        intervalIntegral.integral_of_le huv.le, ← integral_Ico_eq_integral_Ioc,
        ← integral_Ico_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Ico fun z hz => ?_
      rw [hh z ⟨(hB.left.mem hB.part).1.trans hz.1, hz.2.trans_le (hB.right.mem hB.part).2⟩]
    have hinj : (N₂ : Set ℝ).InjOn fun x => (x, r x) := fun _ _ _ _ h => congrArg Prod.fst h
    rw [h3, ← winCost_part hf hP hPu hPv huv.le, winCost,
      ← Finset.sum_image (f := fun e : ℝ × ℝ => binCost f n (draw n X) e) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun x hx =>
      (hbin x (Finset.mem_filter.mp hx).1).2) fun d hd _ => ?_
    rw [binCost_draw hn]
    exact mul_nonneg hn'.le (intervalIntegral.integral_nonneg
      (hP.proper d (Finset.mem_filter.mp hd).1).2.1.le fun _ _ => sq_nonneg _)
  have h1 := ups_le_occIn hB.part hB.left hB.right hX hi (N := N) fun x h1 h2 => by
    simp [N, h1, h2.1, h2.2]
  have h2 : (ups X B (Ico u v) : ℝ) ≤ occIn X u v B + (N₁.card + N₂.card + N₃.card) := by
    exact_mod_cast h1.trans (Nat.add_le_add_left hc _)
  have c3' : (N₃.card:ℝ) ≤ ups X B (D ∩ Ico u v) := by exact_mod_cast c3
  have c1' : (N₁.card:ℝ) ≤ weakUps β X B (Ico u v) := by exact_mod_cast c1
  linarith

/-- The bins of length η or more with a bad slope lie in a small set. -/
theorem RoughOn.exists_bad {L : ℝ} {u v : ℕ → ℝ} (hR : RoughOn F G φ γ u v) (h : Smooth φ γ)
    (hs : WinSeq φ γ L u v) {η : ℕ → ℝ} (hη : ∀ᶠ n in atTop, 0 < η n) :
    ∃ s : ℕ → Finset (ℝ × ℝ),
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        volume.real (pieces (s n) ∩ Icc (u n) (v n)) ≤ ε*(v n - u n)) ∧
      ∀ᶠ n in atTop, ∀ l r, u n ≤ l → r ≤ v n → η n ≤ r-l →
        |γ (u n)|/4*(r-l) < (∫ z in l..r, |G z - γ (u n)|) → Icc l r ⊆ pieces (s n) := by
  classical
  obtain ⟨σ, c, C, hσ, hc, hC, hb⟩ := h.bounds
  have hga (n) : c ≤ |γ (u n)| := (hb _ (hs.mem_left n)).2.2.1.trans ((le_abs_self _).trans_eq (by
    rcases hσ with rfl | rfl <;> simp))
  let E (n : ℕ) : ℝ → ℝ := (Ioc (u n) (v n)).indicator fun z => |G z - γ (u n)|
  have hE0 n z : 0 ≤ E n z := indicator_nonneg (fun _ _ => abs_nonneg _) _
  have hi (n : ℕ) (s t : ℝ) : IntervalIntegrable (fun z => |G z - γ (u n)|) volume s t :=
    ((hR.int s t).sub intervalIntegrable_const).abs
  have hEi n : IntervalIntegrable (E n) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hi n 0 1)).indicator
      measurableSet_Ioc
  have hsum {n : ℕ} {l r : ℝ} (hl : u n ≤ l) (hlr : l ≤ r) (hr : r ≤ v n) :
      ∫ z in l..r, E n z = ∫ z in l..r, |G z - γ (u n)| := by
    rw [intervalIntegral.integral_of_le hlr, intervalIntegral.integral_of_le hlr]
    refine setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
    exact indicator_of_mem (show z ∈ Ioc (u n) (v n) from ⟨hl.trans_lt hz.1, hz.2.trans hr⟩) _
  have htot n : ∫ z in (0:ℝ)..1, E n z = ∫ z in (u n)..(v n), |G z - γ (u n)| := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le (hs.lt n).le]
    simp only [E]
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc (hs.low n) (hs.high n))]
  have hκ n : 0 < |γ (u n)|/4 := by linarith [hga n]
  have hex (n : ℕ) : ∃ s : Finset (ℝ × ℝ), 0 < η n →
      volume.real (⋃ p ∈ s, Icc p.1 p.2) ≤ 4/(|γ (u n)|/4) * ∫ x in (0:ℝ)..1, E n x ∧
      ∀ l r, 0 ≤ l → r ≤ 1 → η n ≤ r-l → |γ (u n)|/4*(r-l) < ∫ x in l..r, E n x →
        Icc l r ⊆ ⋃ p ∈ s, Icc p.1 p.2 := by
    by_cases h0 : 0 < η n
    · obtain ⟨s, hs⟩ := exists_cover (hE0 n) (hEi n) (hκ n) h0
      exact ⟨s, fun _ => hs⟩
    · exact ⟨∅, fun h1 => (h0 h1).elim⟩
  choose s hs' using hex
  refine ⟨s, fun ε hε => ?_, ?_⟩
  · filter_upwards [hη, hR.slope (ε*c/16) (by positivity)] with n h0 h1
    obtain ⟨h2, -⟩ := hs' n h0
    rw [htot] at h2
    have hw := sub_pos.mpr (hs.lt n)
    refine (measureReal_mono inter_subset_left ?_).trans (h2.trans ?_)
    · exact ((measure_biUnion_lt_top (Finset.finite_toSet _) fun p _ => measure_Icc_lt_top)).ne
    · have h3 : 4/(|γ (u n)|/4) ≤ 16/c := by
        rw [div_div_eq_mul_div]; norm_num
        exact div_le_div_of_nonneg_left (by norm_num) hc (hga n)
      have h4 : 0 ≤ ∫ z in (u n)..(v n), |G z - γ (u n)| :=
        intervalIntegral.integral_nonneg (hs.lt n).le fun _ _ => abs_nonneg _
      calc _ ≤ 16/c*(ε*c/16*(v n - u n)) := by gcongr
        _ = _ := by field_simp
  · filter_upwards [hη] with n h0 l r hl hr hlr hbad
    refine (hs' n h0).2 l r ((hs.low n).trans hl) (hr.trans (hs.high n)) hlr ?_
    rwa [hsum hl (by linarith) hr]

/-- **The count of a best partition for F is its number of up-crossings**, up to weak up-crossings,
a part of the cost, and up-crossings in a small set. -/
theorem rough_count {β L : ℝ} {u v : ℕ → ℝ} (hR : RoughOn F G φ γ u v) (h : Smooth φ γ)
    (hβ : 0 < β) (hβ1 : β < 1) (hs : WinSeq φ γ L u v) : ∃ s : ℕ → Finset (ℝ × ℝ),
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        volume.real (pieces (s n) ∩ Icc (u n) (v n)) ≤ ε*(v n - u n)) ∧
      ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂iidLaw (densLaw φ) n, ∀ B,
      WinFit F X (u n) (v n) ((n:ℝ)⁻¹^3) B →
      (occIn X (u n) (v n) B : ℝ) ≤ ups X B (Ico (u n) (v n)) ∧
      (ups X B (Ico (u n) (v n)) : ℝ) ≤ occIn X (u n) (v n) B +
        weakUps β X B (Ico (u n) (v n)) + (n*sqErr F X B (u n) (v n))/φ (u n) +
        ups X B (pieces (s n) ∩ Ico (u n) (v n)) := by
  obtain ⟨σ, c, C, hss, hc, hC, hb⟩ := h.bounds
  have hη : ∀ᶠ n : ℕ in atTop, 0 < 1/((n:ℝ)*(4*C)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0:ℝ) < n := by exact_mod_cast hn
    positivity
  obtain ⟨s, hs1, hs2⟩ := hR.exists_bad h hs hη
  refine ⟨s, hs1, ?_⟩
  obtain ⟨c₁, hc₁, hgain⟩ := contact_gain hc (show 0 < 4*C by positivity) hβ hβ1
  have hbig : ∀ᶠ n : ℕ in atTop, 1/c₁ < n := tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  filter_upwards [hgain, hbig, eventually_gt_atTop 0, hs2,
    hR.near C hC] with n hgain hbig hn hs2 hFn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have huv := hs.lt n
  obtain ⟨b1, b2, b3, b4⟩ := hb _ (hs.mem_left n)
  have hga : c ≤ |γ (u n)| := b3.trans ((le_abs_self _).trans_eq (by
    rcases hss with rfl | rfl <;> simp))
  filter_upwards [h.obs n (v n)] with X ⟨hX, hi, hXv⟩ B hB
  have hX0 (i) : 0 ≤ X i := (hX i).1.le
  refine ⟨by exact_mod_cast occIn_le_ups hB.part hX0 hi, ?_⟩
  -- a contact without observation close to it gives a gain
  have main (d) (hd : d ∈ winPart (u n) (v n) B) (x) (hx : x ∈ contacts X B)
      (hxd : x ∈ Ioo d.1 d.2) (hM : sampleHeight X d.1 d.2 ≤ 4*C)
      (h1 : 0 < γ (u n) → ∀ i, X i ∉ Ico x (x + β/(n*sampleHeight X d.1 d.2)))
      (h2 : γ (u n) < 0 → ∀ i, X i ∉ Ico (x - β/(n*sampleHeight X d.1 d.2)) x) :
      Ioo d.1 d.2 ⊆ pieces (s n) := by
    obtain ⟨l, r⟩ := d
    obtain ⟨hdB, w1, w2⟩ := Finset.mem_filter.mp hd
    simp only at hxd hM h1 h2 w1 w2
    obtain ⟨p0, p1, p2⟩ := hB.part.proper _ hdB
    simp only at p0 p1 p2
    have ho : 0 < sampleMass X l r := by
      obtain ⟨d', hd', ho, hxd', -⟩ := hx
      rcases hB.part.sep _ hd' _ hdB with rfl | h3 | h3
      · exact ho
      · linarith [hxd'.2, hxd.1]
      · linarith [hxd'.1, hxd.2]
    have h0 : gap X B x = 0 := by obtain ⟨d', _, _, _, h0⟩ := hx; exact h0
    obtain ⟨e1, e2⟩ := contact_heights hB.part hX0 hdB hxd h0
    have a1 := sub_pos.mpr hxd.1
    have a2 := sub_pos.mpr hxd.2
    have hlen : 1/((n:ℝ)*(4*C)) ≤ r-l := by
      have h3 : 0 < sampleMass X l r := ho
      have h4 : 1/(n:ℝ) ≤ sampleMass X l r := by
        have e : sampleMass X l r = cnt (draw n X) l r/(n:ℝ) := sampleMass_eq_cnt (draw n X) l r
        rw [e] at h3 ⊢
        have h5 : 0 < cnt (draw n X) l r := by
          by_contra h6
          rw [Nat.eq_zero_of_not_pos h6] at h3; simp at h3
        gcongr; exact_mod_cast h5
      have h5 : sampleMass X l r = sampleHeight X l r*(r-l) := by
        rw [sampleHeight, div_mul_cancel₀ _ (sub_pos.mpr p1).ne']
      have h6 := mul_le_mul_of_nonneg_right hM (sub_pos.mpr p1).le
      rw [← div_div, div_le_iff₀ (by positivity)]
      linarith
    by_contra hnot
    have hsl : (∫ z in l..r, |G z - γ (u n)|) ≤ |γ (u n)|/4*(r-l) := by
      by_contra! hlt
      exact hnot (Ioo_subset_Icc_self.trans (hs2 l r w1 w2 hlen hlt))
    obtain ⟨y, hy, h3⟩ := hgain X F G (γ (u n)) l x r (sampleHeight X l r) hR.cont hR.int
      hR.prim hga hsl hxd.1 hxd.2 (div_pos ho (sub_pos.mpr p1)) hM
      (by rw [← e1, sampleHeight, div_mul_cancel₀ _ a1.ne'])
      (by rw [← e2, sampleHeight, div_mul_cancel₀ _ a2.ne']) h1 h2
    have h4 := hB.gain_le hR.cont hn huv.le hd hy.1 hy.2
    have h5 := (mul_le_mul_of_nonneg_left h3 hn'.le).trans h4
    have h6 : 1 < c₁*n := by rwa [div_lt_iff₀ hc₁, mul_comm] at hbig
    have h7 : (n:ℝ)*(c₁/(n:ℝ)^3) = (c₁*n)*(n:ℝ)⁻¹^3 := by field_simp
    rw [h7] at h5
    have h8 : (0:ℝ) < (n:ℝ)⁻¹^3 := by positivity
    nlinarith
  have hFM x (hx : x ∈ Icc (u n) (v n)) : F x ≤ 4*C/2 := by
    have h1 := (abs_le.mp (hFn x hx)).2
    have h2 := (hb x (hs.sub n hx)).2.1
    have h3 : v n - u n ≤ 1 := by linarith [hs.low n, hs.high n]
    have h4 : C*(v n - u n) ≤ C*1 := by gcongr
    linarith
  exact contacts_rough (β := β) (F := φ (u n)) (M := 4*C) hR.cont hn hB hX hi hXv huv hβ1
    (by linarith) (by linarith) hFM (by
      have hne := h.ne (hs.mem_left n)
      rcases lt_or_gt_of_ne hne with h3 | h3
      · refine .inr fun d hd x hx hxd hM => ?_
        by_contra! h4
        exact h4.2 (main d hd x hx hxd hM (fun h5 => (h5.not_gt h3).elim) fun _ => h4.1)
      · refine .inl fun d hd x hx hxd hM => ?_
        by_contra! h4
        exact h4.2 (main d hd x hx hxd hM (fun _ => h4.1) fun h5 => (h5.not_gt h3).elim))

end OracleCount.VarRough

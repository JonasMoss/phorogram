module

public import CountClt.LimitFit
public import CountClt.LimitUnits
public import CountClt.Envelope
public import SharpCount.DeficitCount
import Mathlib.Tactic

/-! # The count in a window and the up-crossings

Step 1 of section 10.3 of `oracle/notes/clt-lean.md`. In a window, the up-crossings of a partition are
its occupied bins and its contacts. A contact of a nearly optimal partition has an observation close
to it, which gives a weak up-crossing, or lies in a high bin. High bins are expensive. -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot SharpRisk SharpCount OracleCount.AlmostSure

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B P : Bins} {u v e x β M F : ℝ}

/-- A refinement keeps the knots. -/
theorem knot_refine (hB : FreePartition B) (hP : FreePartition P)
    (h : ∀ e ∈ P, ∃ d ∈ B, d.1 ≤ e.1 ∧ e.2 ≤ d.2) (hx : SharpRisk.IsKnot B x) :
    SharpRisk.IsKnot P x := by
  have hm := hx.mem hB
  rcases hm.2.lt_or_eq with h1 | rfl
  · obtain ⟨e, he, h2⟩ := hP.covers x ⟨hm.1, h1⟩
    obtain ⟨d, hd, h3, h4⟩ := h e he
    refine ⟨e, he, .inl (le_antisymm ?_ h2.1)⟩
    exact ((knot_side hB hx hd).resolve_left (h2.2.trans_le h4).not_ge).trans h3
  · obtain ⟨e, he, -⟩ := hP.covers 0 ⟨le_rfl, one_pos⟩
    obtain ⟨d, hd, hmax⟩ := P.exists_max_image (fun d => d.2) ⟨e, he⟩
    refine ⟨d, hd, .inr (le_antisymm ?_ (hP.proper d hd).2.2)⟩
    by_contra! h1
    obtain ⟨d', hd', h2⟩ := hP.next hd h1
    have := (hP.proper d' hd').2.1
    have := hmax d' hd'
    linarith

/-- The observations of a window lie in bins of the window. -/
theorem in_window (hB : FreePartition B) (hu : SharpRisk.IsKnot B u) (hv : SharpRisk.IsKnot B v)
    {d : ℝ × ℝ} (hd : d ∈ B) (h1 : x ∈ Ico d.1 d.2) (h2 : x ∈ Ico u v) : d ∈ winPart u v B := by
  refine Finset.mem_filter.mpr ⟨hd, ?_, ?_⟩
  · exact (knot_side hB hu hd).resolve_left (h2.1.trans_lt h1.2).not_ge
  · exact (knot_side hB hv hd).resolve_right (h1.1.trans_lt h2.2).not_ge

theorem occIn_part (X : Fin n → ℝ) (u v : ℝ) (B : Bins) :
    occIn X u v B = ((winPart u v B).filter fun e => 0 < sampleMass X e.1 e.2).card := by
  rw [occIn, winPart, Finset.filter_filter]
  simp only [and_assoc]

/-- There are at least as many up-crossings as occupied bins. -/
theorem occIn_le_ups (hB : FreePartition B) (hX : ∀ i, 0 ≤ X i) (hi : Function.Injective X) :
    occIn X u v B ≤ ups X B (Ico u v) := by
  classical
  have h (d) (hd : d ∈ (winPart u v B).filter fun e => 0 < sampleMass X e.1 e.2) :
      ∃ i, X i ∈ Ico d.1 d.2 ∧ gap X B (X i) ∈ Ioc (-1:ℝ) 0 := by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hd
    exact bin_exists_up hB hX hi (Finset.mem_filter.mp h1).1 h2
  rw [occIn_part]
  rcases Finset.eq_empty_or_nonempty ((winPart u v B).filter fun e => 0 < sampleMass X e.1 e.2)
    with h0 | ⟨d₀, hd₀⟩
  · simp [h0]
  have : Nonempty (Fin n) := ⟨(h d₀ hd₀).choose⟩
  choose! j hj hg using h
  rw [← ncard_coe_finset]
  refine ncard_le_ncard_of_injOn j (fun d hd => ?_) (fun d hd d' hd' hdd => ?_) (toFinite _)
  · have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2
    exact ⟨⟨h1.1.trans (hj d hd).1, (hj d hd).2.trans_le h1.2⟩, hg d hd⟩
  · by_contra hne
    have h1 := hj d hd
    rw [hdd] at h1
    exact Set.disjoint_left.mp (hB.disjoint (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp hd').1).1 hne) h1 (hj d' hd')

/-- The up-crossings are at most the occupied bins and the contacts of the window. -/
theorem ups_le_occIn (hB : FreePartition B) (hu : SharpRisk.IsKnot B u) (hv : SharpRisk.IsKnot B v)
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hi : Function.Injective X) {N : Finset ℝ}
    (hN : ∀ x ∈ contacts X B, x ∈ Ioo u v → x ∈ N) :
    ups X B (Ico u v) ≤ occIn X u v B + N.card := by
  classical
  have hX0 (i) : 0 ≤ X i := (hX i).1.le
  obtain ⟨P, hP, hh, h0, -, -, href⟩ := exists_noContact hB hX0
  obtain ⟨b, h1, h2, h3⟩ := exists_index hP hX hi h0
  rw [← ups_eq_of_histogram hX hh, occIn_part]
  set O := (winPart u v B).filter fun e => 0 < sampleMass X e.1 e.2
  have key (i) (hx : X i ∈ Ico u v) : (b i).1 ∈ O.image Prod.fst ∪ N := by
    obtain ⟨d, hd, d1, d2⟩ := href _ (h1 i).1
    have hm := (h1 i).2
    have hm' : X i ∈ Ico d.1 d.2 := ⟨d1.trans hm.1, hm.2.trans_le d2⟩
    have hw := in_window hB hu hv hd hm' hx
    have hw' := (Finset.mem_filter.mp hw).2
    have ho := occupied_of_mem hm'
    rcases d1.eq_or_lt with h | h
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hw, ho⟩, h⟩)
    · have h4 := hP.proper _ (h1 i).1
      refine Finset.mem_union_right _ (hN _ ⟨d, hd, ho, ⟨h, h4.2.1.trans_le d2⟩, ?_⟩
        ⟨hw'.1.trans_lt h, (h4.2.1.trans_le d2).trans_le hw'.2⟩)
      rw [← gap_congr hh ⟨h4.1, h4.2.1.le.trans h4.2.2⟩]
      exact (gap_knot hP hX0 (h1 i).1).1
  refine le_trans ?_ ((Finset.card_union_le (O.image Prod.fst) N).trans
    (Nat.add_le_add_right Finset.card_image_le _))
  rw [← ncard_coe_finset]
  refine ncard_le_ncard_of_injOn (fun i => (b i).1) (fun i hi => key i hi.1)
    (fun i hi j hj hij => h2 hi.2 hj.2 ?_) (Finset.finite_toSet _)
  rcases hP.sep _ (h1 i).1 _ (h1 j).1 with h | h | h
  · exact h
  · have := (hP.proper _ (h1 i).1).2.1
    simp only at hij; linarith
  · have := (hP.proper _ (h1 j).1).2.1
    simp only at hij; linarith

theorem binCost_draw (hn : 0 < n) (X : Fin n → ℝ) (d : ℝ × ℝ) :
    binCost f n (draw n X) d = n*binLossOf f X d.1 d.2 := by
  simpa [winCost, lossOf] using winCost_draw (f := f) hn X {d}

/-- An added knot gains at most the excess. -/
theorem WinFit.gain_le (hB : WinFit f X u v e B) (hf : Continuous f) (hn : 0 < n) (huv : u ≤ v)
    {l y r : ℝ} (hd : (l,r) ∈ winPart u v B) (h1 : l < y) (h2 : y < r) :
    n*(binLossOf f X l r - binLossOf f X l y - binLossOf f X y r) ≤ e := by
  classical
  obtain ⟨hd, h3, h4⟩ := Finset.mem_filter.mp hd
  simp only at h3 h4
  have hS := hB.part.split hd h1 h2 trivial
  have knot {x : ℝ} (hx : SharpRisk.IsKnot B x) : SharpRisk.IsKnot (splitBin B l y r) x := by
    obtain ⟨d, hd', h5⟩ := hx
    by_cases h6 : d = (l,r)
    · subst h6
      rcases h5 with h5 | h5
      · exact ⟨(l,y), by simp [splitBin], .inl h5⟩
      · exact ⟨(y,r), by simp [splitBin], .inr h5⟩
    · exact ⟨d, by simp [splitBin, h6, hd'], h5⟩
  have h5 := hB.near _ (winPart_on hS (knot hB.left) (knot hB.right))
  rw [← winCost_part hf hB.part hB.left hB.right huv] at h5
  have h6 := split_sum hB.part hd h1 h2 fun d : ℝ × ℝ =>
    if u ≤ d.1 ∧ d.2 ≤ v then binCost f n (draw n X) d else 0
  simp only [h3, h4, h3.trans h1.le, h2.le.trans h4, and_self, ite_true,
    ← Finset.sum_filter] at h6
  simp only [winCost, winPart, binCost_draw hn] at h5 h6
  linarith

theorem piece_height {l y w h : ℝ} (hP : FreePartition P) (hB : FreePartition B)
    (hh : ∀ z ∈ Ico (0:ℝ) 1, histogram X P z = histogram X B z) (p : Piece X P l y w h)
    {d : ℝ × ℝ} (hd : d ∈ B) (hy : y ∈ Ioo d.1 d.2) : h = sampleHeight X d.1 d.2 := by
  obtain ⟨p0, p1, p2, p3⟩ := p.lt hP
  have h1 := hP.histogram_eq X p.right (x := y) ⟨le_rfl, p2⟩
  rw [hh y ⟨(p0.trans p1.le), p2.trans_le p3⟩, hB.histogram_eq X hd ⟨hy.1.le, hy.2⟩] at h1
  rw [h1, sampleHeight, p.mass_right, mul_div_cancel_right₀ _ (sub_pos.mpr p2).ne']

/-- **Contacts of a nearly optimal partition**, for one sample. The hypothesis `hno` says that each
contact in a bin of moderate height has an observation close to it, always on the same side. -/
theorem contacts_window (hf : Continuous f) (hn : 0 < n) (hB : WinFit f X u v e B)
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hi : Function.Injective X) (hXv : ∀ i, X i ≠ v) (huv : u < v)
    (hβ1 : β < 1) (hF : 0 < F) (hFM : F ≤ M/4) (hfM : ∀ x ∈ Icc u v, f x ≤ M/2)
    (hno : (∀ d ∈ winPart u v B, ∀ x ∈ contacts X B, x ∈ Ioo d.1 d.2 → sampleHeight X d.1 d.2 ≤ M →
        ∃ i, X i ∈ Ico x (x + β/(n*sampleHeight X d.1 d.2))) ∨
      (∀ d ∈ winPart u v B, ∀ x ∈ contacts X B, x ∈ Ioo d.1 d.2 → sampleHeight X d.1 d.2 ≤ M →
        ∃ i, X i ∈ Ico (x - β/(n*sampleHeight X d.1 d.2)) x)) :
    (ups X B (Ico u v) : ℝ) ≤ occIn X u v B + weakUps β X B (Ico u v) +
      n*sqErr f X B u v/F := by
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
      h x = sampleHeight X d.1 d.2 := by
    obtain ⟨⟨d, hd, ho, hxd, -⟩, hx'⟩ := hN0 hx
    exact ⟨d, in_window hB.part hB.left hB.right hd ⟨hxd.1.le, hxd.2⟩ ⟨hx'.1.le, hx'.2⟩, hxd,
      piece_height hP hB.part hh (hN x hx) hd hxd⟩
  let N₁ := N.filter fun x => h x ≤ M
  let N₂ := N.filter fun x => M < h x
  have hc : N.card = N₁.card + N₂.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := N) fun x => h x ≤ M]
    simp only [not_le, N₁, N₂]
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
      obtain ⟨hx, hM⟩ := Finset.mem_filter.mp hx
      obtain ⟨d, hd, hxd, he⟩ := hB' x hx
      rw [he] at hM ⊢
      exact hno d hd x (hN0 hx).1 hxd hM
    · refine card_weak_left hP hX0 hi sub hβ1 hI fun x hx => ?_
      obtain ⟨hx, hM⟩ := Finset.mem_filter.mp hx
      obtain ⟨d, hd, hxd, he⟩ := hB' x hx
      rw [he] at hM ⊢
      exact hno d hd x (hN0 hx).1 hxd hM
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
  have h2 : (ups X B (Ico u v) : ℝ) ≤ occIn X u v B + (N₁.card + N₂.card) := by
    rw [hc] at h1; exact_mod_cast h1
  have c1' : (N₁.card:ℝ) ≤ weakUps β X B (Ico u v) := by exact_mod_cast c1
  linarith

theorem Smooth.obs (h : Smooth f g) (n : ℕ) (v : ℝ) : ∀ᵐ X ∂iidLaw (densLaw f) n,
    (∀ i, X i ∈ Ioo (0:ℝ) 1) ∧ Function.Injective X ∧ ∀ i, X i ≠ v := by
  have := h.prob
  have h1 := sample_regular h.sloped.h1 n
  have h2 : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ i, X i ≠ v := by
    refine ae_all_iff.mpr fun i => ?_
    have h3 : ∀ᵐ x ∂densLaw f, x ≠ v := by simp [ae_iff]
    exact (measurePreserving_eval (fun _ : Fin n => densLaw f) i).quasiMeasurePreserving.ae h3
  filter_upwards [h1, h2] with X h1 h2
  exact ⟨h1.1.mem, reg_injective h1.1, h2⟩

/-- **The count of a nearly optimal partition is its number of up-crossings**, up to weak
up-crossings and a part of the cost. -/
theorem winFit_count (h : Smooth f g) {β L : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {u v : ℕ → ℝ}
    (hs : WinSeq f g L u v) : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B,
      WinFit f X (u n) (v n) ((n:ℝ)⁻¹^3) B →
      (occIn X (u n) (v n) B : ℝ) ≤ ups X B (Ico (u n) (v n)) ∧
      (ups X B (Ico (u n) (v n)) : ℝ) ≤ occIn X (u n) (v n) B +
        weakUps β X B (Ico (u n) (v n)) + 2*(n*sqErr f X B (u n) (v n))/f (u n) := by
  obtain ⟨s, c, C, hss, hc, hC, hb⟩ := h.bounds
  obtain ⟨c₁, hc₁, hgain⟩ := contact_gain hc (show 0 < 4*C by positivity) hβ hβ1
  have hbig : ∀ᶠ n : ℕ in atTop, 1/c₁ < n := tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  filter_upwards [hgain, hbig, eventually_gt_atTop 0,
    hs.near_deriv h (show 0 < c/4 by positivity)] with n hgain hbig hn hg
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have huv := hs.lt n
  obtain ⟨b1, b2, b3, b4⟩ := hb _ (hs.mem_left n)
  have hga : c ≤ |g (u n)| := b3.trans ((le_abs_self _).trans_eq (by
    rcases hss with rfl | rfl <;> simp))
  filter_upwards [h.obs n (v n)] with X ⟨hX, hi, hXv⟩ B hB
  have hX0 (i) : 0 ≤ X i := (hX i).1.le
  refine ⟨by exact_mod_cast occIn_le_ups hB.part hX0 hi, ?_⟩
  have hq := mul_nonneg hn'.le (sqErr_nonneg (f := f) (X := X) (B := B) huv.le)
  let φ (y : ℝ) := f 0 + ∫ z in (0:ℝ)..y, g z
  have hgi (s t : ℝ) : IntervalIntegrable g volume s t := h.deriv_cont.intervalIntegrable s t
  have hφ : Continuous φ := continuous_const.add (intervalIntegral.continuous_primitive hgi 0)
  have hloss {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
      binLossOf φ X l r = binLossOf f X l r := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le hlr] at hz
    simp only [φ]
    rw [← h.prim z ⟨hl.trans hz.1, hz.2.trans hr⟩]
  -- a contact without observation close to it gives a gain
  have main (d) (hd : d ∈ winPart (u n) (v n) B) (x) (hx : x ∈ contacts X B)
      (hxd : x ∈ Ioo d.1 d.2) (hM : sampleHeight X d.1 d.2 ≤ 4*C)
      (h1 : 0 < g (u n) → ∀ i, X i ∉ Ico x (x + β/(n*sampleHeight X d.1 d.2)))
      (h2 : g (u n) < 0 → ∀ i, X i ∉ Ico (x - β/(n*sampleHeight X d.1 d.2)) x) : False := by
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
    have hsl : (∫ z in l..r, |g z - g (u n)|) ≤ |g (u n)|/4*(r-l) := by
      calc (∫ z in l..r, |g z - g (u n)|) ≤ ∫ z in l..r, c/4 := by
            refine intervalIntegral.integral_mono_on p1.le ?_ intervalIntegrable_const
              fun z hz => hg z ⟨w1.trans hz.1, hz.2.trans w2⟩
            exact ((h.deriv_cont.sub continuous_const).abs).intervalIntegrable _ _
        _ = c/4*(r-l) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        _ ≤ _ := by gcongr
    obtain ⟨y, hy, h3⟩ := hgain X φ g (g (u n)) l x r (sampleHeight X l r) hφ hgi
      (fun s t => by
        simp only [φ]
        rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left (hgi _ _)
          (hgi _ _)]) hga hsl hxd.1 hxd.2 (div_pos ho (sub_pos.mpr p1)) hM
      (by rw [← e1, sampleHeight, div_mul_cancel₀ _ a1.ne'])
      (by rw [← e2, sampleHeight, div_mul_cancel₀ _ a2.ne']) h1 h2
    rw [hloss p0 p1.le p2, hloss p0 hy.1.le (hy.2.le.trans p2),
      hloss (p0.trans hy.1.le) hy.2.le p2] at h3
    have h4 := hB.gain_le h.cont hn huv.le hd hy.1 hy.2
    have h5 := (mul_le_mul_of_nonneg_left h3 hn'.le).trans h4
    have h6 : 1 < c₁*n := by rwa [div_lt_iff₀ hc₁, mul_comm] at hbig
    have h7 : (n:ℝ)*(c₁/(n:ℝ)^3) = (c₁*n)*(n:ℝ)⁻¹^3 := by field_simp
    rw [h7] at h5
    have h8 : (0:ℝ) < (n:ℝ)⁻¹^3 := by positivity
    nlinarith
  have h1 := contacts_window (β := β) (F := f (u n)) (M := 4*C) h.cont hn hB hX hi hXv huv hβ1
    (by linarith) (by linarith) (fun x hx => by linarith [(hb x (hs.sub n hx)).2.1]) (by
      have hne := h.ne (hs.mem_left n)
      rcases lt_or_gt_of_ne hne with h3 | h3
      · refine .inr fun d hd x hx hxd hM => ?_
        by_contra! h4
        exact main d hd x hx hxd hM (fun h5 => (h5.not_gt h3).elim) fun _ => h4
      · refine .inl fun d hd x hx hxd hM => ?_
        by_contra! h4
        exact main d hd x hx hxd hM (fun _ => h4) fun h5 => (h5.not_gt h3).elim)
  have hfu : 0 < f (u n) := by linarith
  have h2 := div_le_div_of_nonneg_right (show n*sqErr f X B (u n) (v n) ≤
    2*(n*sqErr f X B (u n) (v n)) by linarith) hfu.le
  linarith

end OracleCount.CLT

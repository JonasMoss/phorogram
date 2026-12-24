module

public import FreeCuts.ChanceParts

/-!
# From the four parts to the two good ends

If the empirical law is close to the uniform law, the four conditions of Daniels imply `Good` at
`α` and at `β`. For a given sample the possible index sets correspond to different meetings.
-/

open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace FreeCuts

variable {n : ℕ} {U : Fin n → ℝ} {α β τ : ℝ} {T S A : Finset (Fin n)}

theorem cntIoo_le (U : Fin n → ℝ) (a b : ℝ) : cntIoo U a b ≤ n :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

theorem meetings_le (U : Fin n → ℝ) (α β : ℝ) : meetings U α β ≤ n := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Nat.card_Ioo]
  have := cntIoo_le U α β
  omega

/-- The places of the observations in the four parts. -/
theorem parts_places (hU : U ∈ parts α β T S A) :
    (∀ i ∈ S, α < U i ∧ U i < cutPlace α β S.card T.card) ∧
    (∀ i ∈ T, i ∉ S → cutPlace α β S.card T.card < U i ∧ U i < β) ∧
    (∀ i ∈ A, 0 < U i ∧ U i < α) ∧ ∀ i ∉ T, i ∉ A → β < U i ∧ U i < 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hU
  refine ⟨fun i hi => ?_, fun i hi hi' => ?_, fun i hi => ?_, fun i hi hi' => ?_⟩
  · have := h1.1 i hi; exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · have := h2.1 i (Finset.mem_sdiff.mpr ⟨hi, hi'⟩)
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  · have := h3.1 i hi; exact ⟨by linarith [this.2], by linarith [this.1]⟩
  · have := h4.1 i (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hi, hi'⟩)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem place_bounds (hαβ : α < β) {i c : ℕ} (hi : 0 < i) (hic : i < c) :
    α < cutPlace α β i c ∧ cutPlace α β i c < β := by
  have hc : (0 : ℝ) < c := by exact_mod_cast hi.trans hic
  have h0 : 0 < (i : ℝ) / c := by positivity
  have h1 : (i : ℝ) / c < 1 := (div_lt_one hc).mpr (by exact_mod_cast hic)
  unfold cutPlace
  constructor <;> nlinarith

/-- The sample determines the index sets, up to the number of elements of `S`. -/
theorem parts_unique (hαβ : α < β) (h0 : 0 < S.card) (h1 : S.card < T.card)
    (hU : U ∈ parts α β T S A) :
    T = (Finset.univ.filter fun i => U i ∈ Ioo α β) ∧
    S = (Finset.univ.filter fun i => U i ∈ Ioo α (cutPlace α β S.card T.card)) ∧
    A = Finset.univ.filter fun i => U i < α := by
  obtain ⟨p1, p2, p3, p4⟩ := parts_places hU
  obtain ⟨z1, z2⟩ := place_bounds hαβ h0 h1
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_Ioo]
  · refine ⟨fun hT => ?_, fun h => by_contra fun hT => ?_⟩
    · by_cases hi : i ∈ S
      · exact ⟨(p1 i hi).1, (p1 i hi).2.trans z2⟩
      · exact ⟨z1.trans (p2 i hT hi).1, (p2 i hT hi).2⟩
    · by_cases hi : i ∈ A
      · linarith [p3 i hi]
      · linarith [p4 i hT hi]
  · refine ⟨p1 i, fun h => by_contra fun hi => ?_⟩
    by_cases hT : i ∈ T
    · linarith [p2 i hT hi]
    · by_cases hiA : i ∈ A
      · linarith [p3 i hiA]
      · linarith [p4 i hT hiA]
  · refine ⟨fun hi => (p3 i hi).2, fun h => by_contra fun hi => ?_⟩
    by_cases hT : i ∈ T
    · by_cases hiS : i ∈ S
      · linarith [p1 i hiS]
      · linarith [p2 i hT hiS]
    · linarith [p4 i hT hi]

/-- The index sets with at least a third of the observations of `(α,β)` on each side of the cut. -/
def partIdx (n : ℕ) : Finset (Σ _ : Finset (Fin n), Finset (Fin n) × Finset (Fin n)) :=
  Finset.univ.sigma fun T => (T.powerset.filter fun S => S.card ∈ Finset.Ioo 0 T.card ∧
    T.card ≤ 3 * S.card ∧ 3 * S.card ≤ 2 * T.card) ×ˢ Tᶜ.powerset

theorem mem_partIdx {p : Σ _ : Finset (Fin n), Finset (Fin n) × Finset (Fin n)} :
    p ∈ partIdx n ↔ (p.2.1 ⊆ p.1 ∧ (0 < p.2.1.card ∧ p.2.1.card < p.1.card) ∧
      p.1.card ≤ 3 * p.2.1.card ∧ 3 * p.2.1.card ≤ 2 * p.1.card) ∧ p.2.2 ⊆ p.1ᶜ := by
  simp only [partIdx, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product,
    Finset.mem_filter, Finset.mem_powerset, Finset.mem_Ioo]

/-- Each sample lies in at most `meetings U α β` of the events. -/
theorem card_parts_le (hαβ : α < β) (U : Fin n → ℝ) :
    ((partIdx n).filter fun p => U ∈ parts α β p.1 p.2.1 p.2.2).card ≤ meetings U α β := by
  refine Finset.card_le_card_of_injOn (fun p => p.2.1.card) ?_ ?_
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
    rw [mem_partIdx] at h1
    obtain ⟨e1, e2, -⟩ := parts_unique hαβ h1.1.2.1.1 h1.1.2.1.2 h2
    have c1 : cntIoo U α β = p.1.card := (congrArg Finset.card e1).symm
    have c2 : cntIoo U α (cutPlace α β p.2.1.card p.1.card) = p.2.1.card :=
      (congrArg Finset.card e2).symm
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, ?_⟩)
    · rw [c1]; exact Finset.mem_Ioo.mpr h1.1.2.1
    · rw [c1]; exact c2
  · rintro ⟨T, S, A⟩ hp ⟨T', S', A'⟩ hp' (h : S.card = S'.card)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1', h2'⟩ := Finset.mem_filter.mp hp'
    rw [mem_partIdx] at h1 h1'
    obtain ⟨e1, e2, e3⟩ := parts_unique hαβ h1.1.2.1.1 h1.1.2.1.2 h2
    obtain ⟨e1', e2', e3'⟩ := parts_unique hαβ h1'.1.2.1.1 h1'.1.2.1.2 h2'
    have a1 : T = T' := e1.trans e1'.symm
    have a3 : A = A' := e3.trans e3'.symm
    simp only at e2 e2'
    rw [h, a1] at e2
    have a2 : S = S' := e2.trans e2'.symm
    rw [a1, a2, a3]

/-- Daniels' condition with at most `6/5` times the expected number of observations in the whole
interval gives the factor `3/2`. -/
theorem dan_count {φ : ℝ → ℝ} {w : ℝ} (hU : U ∈ dan φ w S) (hw : 0 < w)
    (hm : 5 * (S.card : ℝ) ≤ 6 * n * w) {s : ℝ} (hs : 0 ≤ s) :
    ((S.filter fun j => φ (U j) ≤ s).card : ℝ) ≤ 3 / 2 * n * s := by
  rcases (S.filter fun j => φ (U j) ≤ s).eq_empty_or_nonempty with h | h
  · rw [h]; simp; positivity
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _ (fun j => φ (U j)) h
    obtain ⟨hiS, his⟩ := Finset.mem_filter.mp hi
    have h1 := hU.2 i hiS
    have h0 := (hU.1 i hiS).1
    have h2 : ((S.filter fun j => φ (U j) ≤ s).card : ℝ) ≤
        (S.filter fun j => φ (U j) ≤ φ (U i)).card := by
      exact_mod_cast Finset.card_le_card fun j hj =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, hmax j hj⟩
    have h3 : 5 * (S.card : ℝ) * φ (U i) ≤ 6 * n * w * φ (U i) := by gcongr
    have h4 : 6 * n * w * φ (U i) ≤ 6 * n * w * s := by gcongr
    have h5 : 4 * w * ((S.filter fun j => φ (U j) ≤ s).card : ℝ) ≤ 4 * w * (3 / 2 * n * s) := by
      calc _ ≤ 4 * w * ((S.filter fun j => φ (U j) ≤ φ (U i)).card : ℝ) := by gcongr
        _ ≤ 6 * n * w * s := (h1.trans h3).trans h4
        _ = _ := by ring
    exact le_of_mul_le_mul_left h5 (by positivity)

/-- Small `s` are handled by Daniels' condition, large `s` by closeness. -/
theorem good_side (hn : 0 < n) {K s s₀ δ : ℝ} (hK : 0 ≤ K) (hs : 0 < s) (h0 : 0 < s₀) (hτ : s₀ ≤ τ)
    (hδ : 5 * δ = s₀) (h1 : s ≤ s₀ → K ≤ 3 / 2 * n * s) (h2 : |K - n * s| ≤ δ * n) :
    K ≤ 3 / 2 * n * s ∧ (K / n - s) ^ 2 ≤ τ * s := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : K / n * n = K := div_mul_cancel₀ _ hn'.ne'
  have hr : 0 ≤ K / n := by positivity
  set r := K / n
  rw [← e] at h1 h2 ⊢
  have h3 : |r - s| ≤ δ := by
    rw [show r * n - n * s = (r - s) * n by ring, abs_mul, abs_of_pos hn'] at h2
    exact le_of_mul_le_mul_right h2 hn'
  rw [abs_le] at h3
  have k1 : r ≤ 3 / 2 * s := by
    rcases le_total s s₀ with h | h
    · have := h1 h
      refine le_of_mul_le_mul_right (this.trans_eq ?_) hn'; ring
    · linarith [h3.2]
  refine ⟨by nlinarith, ?_⟩
  rcases le_total s s₀ with h | h
  · have : (r - s) ^ 2 ≤ s ^ 2 := by apply sq_le_sq' <;> linarith
    nlinarith
  · have : (r - s) ^ 2 ≤ δ ^ 2 := by apply sq_le_sq' <;> linarith
    nlinarith

/-- **The four parts imply both good ends**, if the empirical law is close to the uniform law. -/
theorem parts_good (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1) (hn : 0 < n) {s₀ δ : ℝ} (h0 : 0 < s₀)
    (hδ : 5 * δ = s₀) (hτ : s₀ ≤ τ) (hq : 4 * s₀ ≤ β - α) (ha : 0 < α → s₀ ≤ α)
    (hb : β < 1 → s₀ ≤ 1 - β)
    (hc : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → |cnt U s t - n * (t - s)| ≤ δ * n)
    (c0 : 0 < S.card) (c1 : S.card < T.card) (c2 : T.card ≤ 3 * S.card)
    (c3 : 3 * S.card ≤ 2 * T.card) (hS : S ⊆ T) (hU : U ∈ parts α β T S A) :
    Good τ U α ∧ Good τ U β := by
  obtain ⟨p1, p2, p3, p4⟩ := parts_places hU
  obtain ⟨z1, z2⟩ := place_bounds hαβ c0 c1
  obtain ⟨⟨d1, d2⟩, d3, d4⟩ := hU
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hT0 : (0 : ℝ) < T.card := by exact_mod_cast c0.trans c1
  have hq0 : 0 < β - α := sub_pos.mpr hαβ
  set z := cutPlace α β S.card T.card with hz
  have hz1 : z - α = (S.card : ℝ) / T.card * (β - α) := by rw [hz, cutPlace]; ring
  have hz2 : β - z = (1 - (S.card : ℝ) / T.card) * (β - α) := by rw [hz, cutPlace]; ring
  have r1 : 1 / 3 ≤ (S.card : ℝ) / T.card := by
    rw [div_le_div_iff₀ (by norm_num) hT0]; norm_cast; omega
  have r2 : (S.card : ℝ) / T.card ≤ 2 / 3 := by
    rw [div_le_div_iff₀ hT0 (by norm_num)]; norm_cast; omega
  have w1 : s₀ < z - α := by rw [hz1]; nlinarith
  have w2 : s₀ < β - z := by rw [hz2]; nlinarith
  -- the four densities
  have card_le {B : Finset (Fin n)} {a b : ℝ} (h : ∀ i ∈ B, U i ∈ Icc a b) (h1 : 0 ≤ a)
      (h2 : a ≤ b) (h3 : b ≤ 1) (h4 : s₀ ≤ b - a) : 5 * (B.card : ℝ) ≤ 6 * n * (b - a) := by
    have e1 : (B.card : ℝ) ≤ cnt U a b := by
      exact_mod_cast Finset.card_le_card fun i hi => by simpa using h i hi
    have e2 := (abs_le.mp (hc a b h1 h2 h3)).2
    nlinarith
  have hT : 5 * (T.card : ℝ) ≤ 6 * n * (β - α) := by
    refine card_le (fun i hi => ?_) hα hαβ.le hβ (by linarith)
    by_cases h : i ∈ S
    · have := p1 i h; exact ⟨by linarith, by linarith⟩
    · have := p2 i hi h; exact ⟨by linarith, by linarith⟩
  have q1 : 5 * (S.card : ℝ) ≤ 6 * n * (z - α) := by
    calc _ = (S.card : ℝ) / T.card * (5 * T.card) := by field_simp
      _ ≤ (S.card : ℝ) / T.card * (6 * n * (β - α)) := by gcongr
      _ = _ := by rw [hz1]; ring
  have q2 : 5 * ((T \ S).card : ℝ) ≤ 6 * n * (β - z) := by
    rw [Finset.cast_card_sdiff hS]
    calc _ = (1 - (S.card : ℝ) / T.card) * (5 * T.card) := by field_simp
      _ ≤ (1 - (S.card : ℝ) / T.card) * (6 * n * (β - α)) :=
        mul_le_mul_of_nonneg_left hT (by linarith)
      _ = _ := by rw [hz2]; ring
  -- where an observation belongs
  have side {φ : ℝ → ℝ} {w s : ℝ} {B : Finset (Fin n)} {a b : ℝ} (hd : U ∈ dan φ w B)
      (hw : 0 < w) (hm : 5 * (B.card : ℝ) ≤ 6 * n * w) (hs : 0 ≤ s)
      (h : ∀ i, U i ∈ Icc a b → i ∈ B ∧ φ (U i) ≤ s) : (cnt U a b : ℝ) ≤ 3 / 2 * n * s := by
    refine le_trans ?_ (dan_count hd hw hm hs)
    exact_mod_cast Finset.card_le_card fun i hi =>
      Finset.mem_filter.mpr (h i (Finset.mem_filter.mp hi).2)
  constructor <;> intro s hs <;> constructor <;> intro hs1
  · refine good_side hn (by positivity) hs h0 hτ hδ (fun hss => ?_) ?_
    · refine side d1 (by linarith) q1 hs.le fun i hi => ⟨?_, by linarith [hi.2]⟩
      by_contra h
      by_cases hiT : i ∈ T
      · linarith [p2 i hiT h, hi.2]
      · by_cases hiA : i ∈ A
        · linarith [p3 i hiA, hi.1]
        · linarith [p4 i hiT hiA, hi.2]
    · have := hc α (α + s) hα (by linarith) hs1
      rwa [add_sub_cancel_left] at this
  · have hα0 : 0 < α := by linarith
    refine good_side hn (by positivity) hs h0 hτ hδ (fun _ => ?_) ?_
    · refine side d3 hα0 ?_ hs.le fun i hi => ⟨?_, by linarith [hi.1]⟩
      · have := card_le (B := A) (a := 0) (b := α)
          (fun i hi => ⟨(p3 i hi).1.le, (p3 i hi).2.le⟩) le_rfl hα (by linarith)
          (by linarith [ha hα0])
        rwa [sub_zero] at this
      · by_contra h
        by_cases hiT : i ∈ T
        · by_cases hiS : i ∈ S
          · linarith [p1 i hiS, hi.2]
          · linarith [p2 i hiT hiS, hi.2]
        · linarith [p4 i hiT h, hi.2]
    · have := hc (α - s) α hs1 (by linarith) (by linarith)
      rwa [sub_sub_cancel] at this
  · have hβ0 : β < 1 := by linarith
    refine good_side hn (by positivity) hs h0 hτ hδ (fun _ => ?_) ?_
    · refine side d4 (sub_pos.mpr hβ0) ?_ hs.le fun i hi => ⟨?_, by linarith [hi.2]⟩
      · refine card_le (fun i hi => ?_) (by linarith) hβ le_rfl (hb hβ0)
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hi
        have := p4 i (Finset.mem_compl.mp h1) h2
        exact ⟨this.1.le, this.2.le⟩
      · rw [Finset.mem_sdiff, Finset.mem_compl]
        constructor
        · intro hiT
          by_cases hiS : i ∈ S
          · linarith [p1 i hiS, hi.1]
          · linarith [p2 i hiT hiS, hi.1]
        · intro hiA; linarith [p3 i hiA, hi.1]
    · have := hc β (β + s) (by linarith) (by linarith) hs1
      rwa [add_sub_cancel_left] at this
  · refine good_side hn (by positivity) hs h0 hτ hδ (fun hss => ?_) ?_
    · refine side d2 (by linarith) q2 hs.le fun i hi => ⟨?_, by linarith [hi.1]⟩
      rw [Finset.mem_sdiff]
      by_contra h
      by_cases hiT : i ∈ T
      · by_cases hiS : i ∈ S
        · linarith [p1 i hiS, hi.1]
        · exact h ⟨hiT, hiS⟩
      · by_cases hiA : i ∈ A
        · linarith [p3 i hiA, hi.1]
        · linarith [p4 i hiT hiA, hi.2]
    · have := hc (β - s) β hs1 (by linarith) hβ
      rwa [sub_sub_cancel] at this

end FreeCuts

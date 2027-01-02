module

public import SlopeNeeded.Cases
import Mathlib.Tactic

/-! # Many windows on one sample

`many_windows`: if a partition is within ε of the best one both for f and for S, then the number of
good windows is at most a constant times n ε. `few_unmet`: only few windows contain a long stretch
inside a small set. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.SlopeNeeded
open NoUniform FrequencyRule PilotFine

variable {f g s : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins}
  {a σ lo hi H L h κ ϑ d μ A A' T t θ w ε G : ℝ} {M : ℕ} {O : Set ℝ} {y : ℝ → ℝ} {I : Finset ℝ}

/-- B is within ε of the best partition for F with bins of length at most w. -/
def NearBest (F : ℝ → ℝ) (X : Fin n → ℝ) (w ε : ℝ) (B : Bins) : Prop :=
  ∀ C, Short w C → lossOf F X B ≤ lossOf F X C + ε

theorem inside_self (hB : FreePartition B) {e : ℝ × ℝ} (he : e ∈ B) : insideBins B e.1 e.2 = {e} := by
  ext e'
  simp only [insideBins, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have := (hB.proper e' h1).2.1
    rcases hB.sep e' h1 e he with h | h | h
    · exact h
    · linarith
    · linarith
  · rintro rfl; exact ⟨he, le_rfl, le_rfl⟩

/-- Disjoint intervals of length ℓ inside an interval. -/
theorem card_stretches (J : Finset ℝ) (q : ℝ → ℝ) {ℓ b c : ℝ} (hℓ : 0 < ℓ) (hbc : b ≤ c)
    (hdis : (J : Set ℝ).PairwiseDisjoint fun p => Ioc (q p) (q p+ℓ))
    (hin : ∀ p ∈ J, b ≤ q p ∧ q p+ℓ ≤ c) : (J.card:ℝ)*ℓ ≤ c-b := by
  have h1 : volume.real (⋃ p ∈ J, Ioc (q p) (q p+ℓ)) = J.card*ℓ := by
    rw [measureReal_biUnion_finset hdis (fun _ _ => measurableSet_Ioc) fun _ _ => by simp,
      Finset.sum_congr rfl fun p _ => (by
        rw [Real.volume_real_Ioc_of_le (by linarith)]; ring :
          volume.real (Ioc (q p) (q p+ℓ)) = ℓ)]
    simp
  have h2 : volume.real (⋃ p ∈ J, Ioc (q p) (q p+ℓ)) ≤ volume.real (Ioc b c) :=
    measureReal_mono (iUnion₂_subset fun p hp => Ioc_subset_Ioc (hin p hp).1 (hin p hp).2) (by simp)
  rwa [h1, Real.volume_real_Ioc_of_le hbc] at h2

/-- Changes in different windows. -/
theorem few_changes (hD : Dens f g) (sp : Spot f lo hi A A') (hT : 0 < T) (hB : Short w B)
    {F S : ℝ → ℝ} (hF : NearBest F X w ε B) (hd : 0 < d) (J : Finset ℝ)
    (hdis : (J : Set ℝ).PairwiseDisjoint fun p => Ioc p (p+d)) (u v : ℝ → ℝ) (C : ℝ → Bins)
    (hC : ∀ p ∈ J, Change f S X A A' T d p w G B (u p) (v p) (C p))
    (hG : ∀ p ∈ J, G ≤ n*(lossOf F X (insideBins B (u p) (v p)) - lossOf F X (C p))) :
    J.card*G ≤ n*ε := by
  have hsep : ∀ p ∈ J, ∀ r ∈ J, p ≠ r → v p ≤ u r ∨ v r ≤ u p := by
    intro p hp r hr hpr
    have h1 : p+d ≤ r ∨ r+d ≤ p := by
      by_contra! hc
      exact disjoint_left.mp (hdis hp hr hpr)
        (show min (p+d) (r+d) ∈ Ioc p (p+d) from ⟨lt_min (by linarith) hc.2, min_le_left _ _⟩)
        ⟨lt_min hc.1 (by linarith), min_le_right _ _⟩
    have key {p r : ℝ} (hp : p ∈ J) (hr : r ∈ J) (h : p+d ≤ r) : v p ≤ u r := by
      by_contra! hc
      have c1 := hC p hp
      have c2 := hC r hr
      have := mul_lt_mul_of_pos_left (hD.prim_lt hc (.inr (sp.fpos
        ⟨c1.left.trans c1.le, c1.right⟩))) hT
      linarith [c1.time.2, c2.time.1]
    exact h1.imp (key hp hr) (key hr hp)
  obtain ⟨B', hB', hl⟩ := swap_many (n := n) J u v C hB
    (fun p hp => ⟨sp.left.trans (hC p hp).left, (hC p hp).le, (hC p hp).right.trans sp.right⟩)
    (fun p hp => (hC p hp).knots) hsep (fun p hp => ⟨(hC p hp).patch, (hC p hp).short⟩)
  have h1 := hF B' hB'
  rw [hl F X] at h1
  have h2 := Finset.sum_le_sum hG
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n))

/-- Long bins. -/
theorem few_long (hD : Dens f g) (sp : Spot f lo hi A A') (hT : 0 < T) (hhi : 1 ≤ hi) (hL : 1 ≤ L)
    (hB : Short w B) (hF : NearBest f X w ε B) (J : Finset ℝ)
    (hdis : (J : Set ℝ).PairwiseDisjoint fun p => Ioc p (p+d))
    (hJ : ∀ p ∈ J, ∃ e ∈ B, LongBin f X A A' hi T L d p e) : (J.card:ℝ) ≤ n*ε := by
  choose! e he hl using hJ
  let E := J.image e
  have hE : ∀ b ∈ E, ∃ p ∈ J, e p = b := fun b hb => by simpa [E] using hb
  have hcut : ∀ b ∈ E, ∃ x, b.1 < x ∧ x < b.2 ∧ 8*hi^2*(T*(b.2-b.1)) ≤
      n*(binLossOf f X b.1 b.2 - binLossOf f X b.1 x - binLossOf f X x b.2) := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := hE b hb
    exact (hl p hp).2.2.2
  choose! x x1 x2 x3 using hcut
  have hEB : ∀ b ∈ E, b ∈ B := fun b hb => by
    obtain ⟨p, hp, rfl⟩ := hE b hb; exact he p hp
  have hloss (b) (hb : b ∈ E) : lossOf f X {(b.1,x b), (x b,b.2)} =
      binLossOf f X b.1 (x b) + binLossOf f X (x b) b.2 := by
    rw [lossOf, Finset.sum_pair]
    intro h'
    have := congrArg Prod.fst h'
    simp only at this
    linarith [x1 b hb]
  obtain ⟨B', hB', hl'⟩ := swap_many (n := n) E Prod.fst Prod.snd
    (fun b => {(b.1,x b), (x b,b.2)}) hB
    (fun b hb => by
      obtain ⟨h1, h2, h3⟩ := hB.1.proper b (hEB b hb); exact ⟨h1, h2.le, h3⟩)
    (fun b hb => bin_knots hB.1 (hEB b hb))
    (fun b hb c hc hbc => (hB.1.sep b (hEB b hb) c (hEB c hc)).resolve_left hbc)
    (fun b hb => ⟨(bin_patch (x1 b hb)).append (bin_patch (x2 b hb)) (x1 b hb).le (x2 b hb).le,
      fun c hc => by
        have h1 := hB.2 b (hEB b hb)
        have := x1 b hb
        have := x2 b hb
        rcases Finset.mem_insert.mp hc with rfl | hc
        · simp only; linarith
        · rw [Finset.mem_singleton.mp hc]; simp only; linarith⟩)
  have h1 := hF B' hB'
  rw [hl' f X, Finset.sum_congr rfl fun b hb => by
    rw [inside_self hB.1 (hEB b hb), hloss b hb, lossOf, Finset.sum_singleton, ← sub_sub]] at h1
  have h2 := (Finset.sum_le_sum x3).trans_eq (Finset.mul_sum _ _ _).symm
  have h3 : (J.card:ℝ) ≤ ∑ b ∈ E, 8*hi^2*(T*(b.2-b.1)) := by
    rw [Finset.card_eq_sum_card_image e J, Nat.cast_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    set J' := J.filter fun p => e p = b
    have hJ' (p) (hp : p ∈ J') : p ∈ J ∧ e p = b := Finset.mem_filter.mp hp
    have hq : ∀ p ∈ J', ∃ q, p ≤ q ∧ q+2*L ≤ p+d ∧ T*prim f b.1 ≤ q ∧ q+2*L ≤ T*prim f b.2 :=
      fun p hp => by
        have := (hl p (hJ' p hp).1).2.2.1
        rwa [(hJ' p hp).2] at this
    choose! q hq using hq
    obtain ⟨p₀, hp₀, rfl⟩ := hE b hb
    have hlt := (hB.1.proper _ (he p₀ hp₀)).2.1
    have k1 := card_stretches J' q (show 0 < 2*L by linarith)
      (mul_le_mul_of_nonneg_left (hD.mono hlt.le) hT.le)
      (fun p hp r hr hpr => (hdis (hJ' p hp).1 (hJ' r hr).1 hpr).mono
        (Ioc_subset_Ioc (hq p hp).1 (hq p hp).2.1) (Ioc_subset_Ioc (hq r hr).1 (hq r hr).2.1))
      (fun p hp => (hq p hp).2.2)
    have k2 := (sp.time hD.cont hT.le (hl p₀ hp₀).1 hlt.le (hl p₀ hp₀).2.1).2
    have k3 : 0 ≤ T*((e p₀).2-(e p₀).1) := mul_nonneg hT.le (by linarith)
    have k4 : (J'.card:ℝ) ≤ J'.card*(2*L) := le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
    have k5 : hi*(T*((e p₀).2-(e p₀).1)) ≤ 8*hi^2*(T*((e p₀).2-(e p₀).1)) :=
      mul_le_mul_of_nonneg_right (by nlinarith) k3
    linarith
  exact (h3.trans h2).trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n))

/-- **The count on one sample.** -/
theorem many_windows (hD : Dens f g) (sp : Spot f lo hi A A') (Z : Size a σ lo hi H L h κ ϑ d μ M)
    (hT : 0 < T) (hn : (n:ℝ) = T^3) (hs : ∀ a b, IntervalIntegrable s volume a b)
    (hO : Flat (slopeDev g s a t) A A' ϑ O) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hσ : θ*(t-a) = σ)
    (hB : Short w B) (hw : 2*(h/T) ≤ w)
    (h1 : NearBest f X w ε B) (h2 : NearBest (primit s) X w ε B)
    (hdis : (I : Set ℝ).PairwiseDisjoint fun p => Ioc p (p+d))
    (hI : ∀ p ∈ I, Place f A A' hi L h d T p (y p) ∧
      (∃ c, Quiet f X A A' σ hi H L h κ d T p (y p) c M) ∧ Meets f A A' T L d p O ∧
      Inside f A A' T d p B) : I.card*min 1 (winGain σ h M) ≤ 3*(n*ε) := by
  set G := winGain σ h M
  have hG : 0 < G := Z.gain_pos
  have hcase : ∀ p ∈ I, (∃ e ∈ B, LongBin f X A A' hi T L d p e) ∨
      ∃ u v C, Change f (primit s) X A A' T d p w G B u v C := fun p hp => by
    obtain ⟨P, ⟨c, Q⟩, hm, hin⟩ := hI p hp
    exact window_cases hD sp Z P Q hT hn hs hO hm hθ hθ1 hσ hB.1 hin hw
  let J₁ := I.filter fun p => ∃ e ∈ B, LongBin f X A A' hi T L d p e
  let K := I.filter fun p => ¬ ∃ e ∈ B, LongBin f X A A' hi T L d p e
  have hK : ∀ p ∈ K, ∃ u v C, Change f (primit s) X A A' T d p w G B u v C := fun p hp =>
    (hcase p (Finset.mem_filter.mp hp).1).resolve_left (Finset.mem_filter.mp hp).2
  choose! u v C hC using hK
  let good (F : ℝ → ℝ) (p : ℝ) := G ≤ n*(lossOf F X (insideBins B (u p) (v p)) - lossOf F X (C p))
  have hdis' (J : Finset ℝ) (hJ : J ⊆ I) : (J : Set ℝ).PairwiseDisjoint fun p => Ioc p (p+d) :=
    hdis.subset (by exact_mod_cast hJ)
  have hKI : K ⊆ I := Finset.filter_subset _ _
  have c1 : (J₁.card:ℝ) ≤ n*ε := few_long hD sp hT Z.wide.hi_one Z.wide.one hB h1 J₁
    (hdis' _ (Finset.filter_subset _ _)) fun p hp => (Finset.mem_filter.mp hp).2
  have c2 : ((K.filter (good f)).card:ℝ)*G ≤ n*ε := few_changes hD sp hT hB h1 Z.d_pos _
    (hdis' _ ((Finset.filter_subset _ _).trans hKI)) u v C
    (fun p hp => hC p (Finset.mem_filter.mp hp).1) fun p hp => (Finset.mem_filter.mp hp).2
  have c3 : ((K.filter fun p => ¬ good f p).card:ℝ)*G ≤ n*ε := few_changes hD sp hT hB h2 Z.d_pos _
    (hdis' _ ((Finset.filter_subset _ _).trans hKI)) u v C
    (fun p hp => hC p (Finset.mem_filter.mp hp).1) fun p hp =>
      (hC p (Finset.mem_filter.mp hp).1).gain.resolve_left (Finset.mem_filter.mp hp).2
  have e1 : (J₁.card:ℝ) + K.card = I.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := I) _
  have e2 : ((K.filter (good f)).card:ℝ) + (K.filter fun p => ¬ good f p).card = K.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := K) _
  have m1 : min 1 G ≤ 1 := min_le_left _ _
  have m2 : min 1 G ≤ G := min_le_right _ _
  have k1 := mul_le_mul_of_nonneg_left m1 (Nat.cast_nonneg (α := ℝ) J₁.card)
  have k2 := mul_le_mul_of_nonneg_left m2 (Nat.cast_nonneg (α := ℝ) K.card)
  have k3 : (K.card:ℝ)*G = (K.filter (good f)).card*G + (K.filter fun p => ¬ good f p).card*G := by
    rw [← e2, add_mul]
  rw [← e1, add_mul]
  linarith

/-- Only few windows contain a long stretch inside O. -/
theorem few_unmet (hD : Dens f g) (sp : Spot f lo hi A A') (hT : 0 < T) (hL : 1 ≤ L)
    (hO : MeasurableSet O)
    (hdis : (I : Set ℝ).PairwiseDisjoint fun p => Ioc p (p+d))
    (hI : ∀ p ∈ I, T*prim f A ≤ p ∧ p+d ≤ T*prim f A' ∧ ¬ Meets f A A' T L d p O) :
    (I.card:ℝ) ≤ T*hi*volume.real (O ∩ Icc A A') := by
  have hhi := sp.hi_pos
  let V (p : ℝ) := (O ∩ Icc A A') ∩ {x | T*prim f x ∈ Ioc p (p+d)}
  have hV (p) : MeasurableSet (V p) := (hO.inter measurableSet_Icc).inter
    ((continuous_const.mul (prim_cont hD.cont)).measurable measurableSet_Ioc)
  have hfin : volume (O ∩ Icc A A') ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right (by simp : volume (Icc A A') ≠ ⊤)
  have hVd : (I : Set ℝ).PairwiseDisjoint V := fun p hp r hr hpr =>
    disjoint_left.mpr fun x hx hy => disjoint_left.mp (hdis hp hr hpr) hx.2 hy.2
  have hone (p) (hp : p ∈ I) : 1 ≤ T*hi*volume.real (V p) := by
    obtain ⟨h1, h2, h3⟩ := hI p hp
    unfold Meets at h3
    push Not at h3
    obtain ⟨q, hq1, hq2, hq⟩ := h3
    obtain ⟨x, hx, hxt⟩ := time_onto (T := T) (t := q) hD.cont sp.lt.le ⟨by linarith, by linarith⟩
    obtain ⟨z, hz, hzt⟩ := time_onto (T := T) (t := q+2*L) hD.cont sp.lt.le
      ⟨by linarith, by linarith⟩
    have hxz : x < z := lt_of_not_ge fun hle => by
      have := mul_le_mul_of_nonneg_left (hD.mono hle) hT.le; linarith
    have hsub : Ioc x z ⊆ V p := fun r hr => by
      have hr' : r ∈ Icc A A' := ⟨hx.1.trans hr.1.le, hr.2.trans hz.2⟩
      have e1 := mul_lt_mul_of_pos_left (hD.prim_lt hr.1 (.inl (sp.fpos hx))) hT
      have e2 := mul_le_mul_of_nonneg_left (hD.mono hr.2) hT.le
      exact ⟨⟨hq r hr' ⟨by linarith, by linarith⟩, hr'⟩, by linarith, by linarith⟩
    have h4 : volume.real (Ioc x z) ≤ volume.real (V p) :=
      measureReal_mono hsub (measure_ne_top_of_subset inter_subset_left hfin)
    rw [Real.volume_real_Ioc_of_le hxz.le] at h4
    have h5 := (sp.time hD.cont hT.le hx.1 hxz.le hz.2).2
    have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ T*hi by positivity)
    linarith
  have h1 := Finset.sum_le_sum hone
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
    ← measureReal_biUnion_finset hVd (fun p _ => hV p)
      fun p _ => measure_ne_top_of_subset inter_subset_left hfin] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left
    (measureReal_mono (iUnion₂_subset fun p _ => inter_subset_left) hfin) (by positivity))

end OracleCount.SlopeNeeded

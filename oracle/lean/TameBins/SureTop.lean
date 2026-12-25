module

public import TameBins.SureParts
public import TameBins.SureSwap
import Mathlib.Tactic

/-!
# The greatest sum over the bins of a block

Limits of lists keep their contents (`limit_contents`), so each member of `parts` belongs to a best part
(`best_of_parts`). `top g f n a b Z w` is the greatest sum of the weights `g k` over the best partitions
of `[a,b)`. It is measurable for the data in `[a,b)`, and at most the envelope `Z`. For all best
histograms the sum over the block is at most `top` up to the error of the ends, and some best histogram
attains it (`block_top`).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sure
open FreeCuts (Knot below upto loss)
open OracleCount (Bins Batch draw)
open OracleCount.CLT (countField)
open Rigid (IsSeg)
open Gap (knots seg_lower seg_split seg_cons seg_one seg_sum seg_le knots_limit loss_nil)
open Zone (Setting Envelops)

variable {n : ℕ} {f F : ℝ → ℝ} {a b y ε : ℝ} {w : Batch} {X : Fin n → ℝ} {D : Set ℝ}
  {s t : List Knot} {c : Multiset ℕ} {g : ℕ → ℝ} {Z : Batch → ℝ}

/-- Limits of lists with the same contents have these contents. -/
theorem limit_contents (hf : Density f) (hD : IsClosed D) (hn : 0 < n) (N : ℕ) (c : List ℕ) :
    ∀ (i : ℕ) (t r v : ℕ → ℝ) (t₀ r₀ v₀ : ℝ), Tendsto t atTop (𝓝 t₀) → Tendsto r atTop (𝓝 r₀) →
      Tendsto v atTop (𝓝 v₀) →
      (∀ k, ∃ s, IsSeg (knots D X) (t k, i) (r k, N) ((t k, i) :: s) ∧
        contents ((t k, i) :: s) = c ∧ loss f n ((t k, i) :: s) ≤ v k) →
      ∃ s, IsSeg (knots D X) (t₀, i) (r₀, N) ((t₀, i) :: s) ∧ contents ((t₀, i) :: s) = c ∧
        loss f n ((t₀, i) :: s) ≤ v₀ := by
  obtain ⟨C, hC⟩ := seg_lower hf n
  induction c with
  | nil =>
    intro i t r v t₀ r₀ v₀ ht hr hv h
    choose s hs hc hl using h
    have hi : i = N := by simpa [hc 0] using seg_sum (hs 0)
    subst hi
    have h0 := knots_limit hD (i := i) ht fun k => (hs k).mem _ (by simp)
    have h1 := knots_limit hD hr fun k => (hs k).mem _ (List.mem_of_getLast? (hs k).last)
    have h2 : 0 ≤ v₀ := ge_of_tendsto hv (.of_forall fun k => by
      have := hl k; rwa [loss_nil (hs k).chain (hc k)] at this)
    rcases (le_of_tendsto_of_tendsto' ht hr fun k => (seg_le (hs k)).1).eq_or_lt with rfl | hlt
    · exact ⟨[], seg_one h0, by simp [contents], by simpa [loss] using h2⟩
    · refine ⟨[(r₀, i)], seg_cons (seg_one h1) h0 hlt le_rfl, by simp [contents], ?_⟩
      rw [loss, FreeCuts.binLoss_empty (by rfl), zero_add]; simpa [loss] using h2
  | cons m c ih =>
    intro i t r v t₀ r₀ v₀ ht hr hv h
    choose s hs hc hl using h
    have hm := (seg_split (f := f) (n := n) (hs 0) (hc 0)).1
    choose a b s' h1 h2 h3 h5 h6 h7 using fun k =>
      (seg_split (f := f) (n := n) (hs k) (hc k)).2
    simp only at h1 h3 h5 h6 h7
    have hD₀ := knots_limit hD (i := i) ht fun k => (hs k).mem _ (by simp)
    obtain ⟨T, hT⟩ := ht.bddBelow_range
    obtain ⟨M, hM⟩ := hr.bddAbove_range
    have hTa (k) : T ≤ a k := (hT ⟨k, rfl⟩).trans (h1 k)
    have hbM (k) : b k ≤ M := (seg_le (h5 k)).1.trans (hM ⟨k, rfl⟩)
    obtain ⟨a₀, -, φ, hφ, la⟩ := isCompact_Icc.tendsto_subseq fun k =>
      ⟨hTa k, (h2 k).le.trans (hbM k)⟩
    obtain ⟨b₀, -, ψ, hψ, lb⟩ := isCompact_Icc.tendsto_subseq (x := fun k => b (φ k)) fun k =>
      ⟨(hTa _).trans (h2 _).le, hbM _⟩
    have ht₀ : t₀ ≤ a₀ := le_of_tendsto_of_tendsto' (ht.comp hφ.tendsto_atTop) la fun k => h1 _
    have haD := knots_limit hD la fun k => h3 (φ k)
    have la' := la.comp hψ.tendsto_atTop
    have lv := hv.comp (hφ.comp hψ).tendsto_atTop
    have hle (k) : FreeCuts.binLoss f n (a (φ (ψ k)), i) (b (φ (ψ k)), i + m) +
        loss f n ((b (φ (ψ k)), i + m) :: s' (φ (ψ k))) ≤ v (φ (ψ k)) := h7 _ ▸ hl _
    have hab : a₀ < b₀ := by
      refine lt_of_le_of_ne (le_of_tendsto_of_tendsto' la' lb fun k => (h2 _).le) ?_
      rintro rfl
      have l1 := Gap.bin_short hf hn (i := i) (j := i + m) (by omega) la' lb fun k => h2 _
      obtain ⟨k, k1, k2⟩ := ((l1.eventually_gt_atTop (v₀ + 1 + C)).and
        (lv.eventually_lt_const (lt_add_one v₀))).exists
      have := hC _ _ _ _ _ (h5 (φ (ψ k)))
      have := hle k
      simp only [Function.comp] at k1 k2; linarith
    have l1 := (tendsto_bin (n := n) hf.integrable (p := (a₀, i)) (q := (b₀, i + m)) hab).comp
      (la'.prodMk_nhds lb)
    obtain ⟨s₁, k1, k2, k3⟩ := ih (i + m) _ _ _ b₀ r₀ _ lb (hr.comp (hφ.comp hψ).tendsto_atTop)
      (lv.sub l1) fun k =>
      ⟨s' (φ (ψ k)), h5 _, h6 _, by have := hle k; simp only [Function.comp]; linarith⟩
    have k4 := seg_cons k1 haD hab (by simp)
    have k5 : contents ((a₀, i) :: (b₀, i + m) :: s₁) = m :: c := by
      rw [contents, k2, ite_eq_left (by simp only; omega)]; simp
    rcases ht₀.eq_or_lt with rfl | hlt
    · exact ⟨_, k4, k5, by rw [loss]; linarith⟩
    · refine ⟨_, seg_cons k4 hD₀ hlt le_rfl, by simpa [contents] using k5, ?_⟩
      rw [loss, FreeCuts.binLoss_empty (by rfl), zero_add, loss]; linarith

theorem finite_perm (c : Multiset ℕ) : {l : List ℕ | (l : Multiset ℕ) = c}.Finite := by
  induction c using Quotient.inductionOn with
  | h l₀ =>
    refine (List.finite_toSet l₀.permutations).subset fun l hl => ?_
    exact List.mem_permutations.2 (Multiset.coe_eq_coe.1 hl)

/-- **Each member of `parts` belongs to a best part.** -/
theorem best_of_parts (hf : Density f) (hn : 0 < n) (hF : Continuous F)
    (h : ∀ x ∈ Icc a b, f x = F x) (hab : a < b) (hD : IsClosed D) (hI : Icc a b ⊆ D)
    (hX : Function.Injective X) (ha : ∀ i, X i ≠ a) (hb : ∀ i, X i ≠ b)
    (hc : c ∈ parts F n a b (draw n X)) :
    ∃ t, Rigid.IsBest f n (knots D X) (a, below X a) (b, below X b) t ∧
      (contents t : Multiset ℕ) = c := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  choose P hP hPc using fun k : ℕ => hc (1 / ((k : ℝ) + 1)) (by positivity)
  choose t ht1 ht2 ht3 using fun k => list_of_part (X := X) hab (hP k).part hI
  obtain ⟨u, hu⟩ := Gap.seg_exists hf hD hn (ht1 0)
  -- the losses tend to the least one
  have hl (k) : loss f n (t k) ≤ loss f n u + 1 / ((k : ℝ) + 1) / n := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨s, hs, hs', -, hs''⟩ := left_approx hf hX ha hb hI hu.1 hδ
    obtain ⟨c1, c2⟩ := list_cost hF h hs.first hs.chain hs.last hs'
    have := (hP k).best _ c1
    rw [← ht3 k, c2, (list_cost hF h (ht1 k).first (ht1 k).chain (ht1 k).last (ht2 k)).2] at this
    have h6 : (n : ℝ) * (1 / ((k : ℝ) + 1) / n) = 1 / ((k : ℝ) + 1) := by field_simp
    have : loss f n (t k) ≤ loss f n s + 1 / ((k : ℝ) + 1) / n := by
      refine le_of_mul_le_mul_left ?_ hn'
      rw [mul_add, h6]; linarith
    linarith
  obtain ⟨c', h1, h2⟩ : ∃ c' : List ℕ, (c' : Multiset ℕ) = c ∧ ∃ᶠ k in atTop, contents (t k) = c' := by
    have hm (k) : (contents (t k) : Multiset ℕ) = c := by
      rw [← hPc k, ← ht3 k, sizes_binsOf X _ (ht1 k).chain fun z hz => (ht2 k z hz).2]
    by_contra! hno
    have h1 := (eventually_all_finite (finite_perm c)).2 fun c' hc' => hno c' hc'
    obtain ⟨k, hk⟩ := h1.exists
    exact hk _ (hm k) rfl
  obtain ⟨φ, hφ, h3⟩ := extraction_of_frequently_atTop h2
  have hv : Tendsto (fun k : ℕ => loss f n u + 1 / ((φ k : ℝ) + 1) / n) atTop (𝓝 (loss f n u)) := by
    have := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop).div_const
      (n : ℝ)).const_add (loss f n u)
    simpa using this
  obtain ⟨s, k1, k2, k3⟩ := limit_contents (X := X) hf hD hn (below X b) c' (below X a) _ _ _ a b _
    tendsto_const_nhds tendsto_const_nhds hv fun k => by
      obtain ⟨s, hs⟩ := List.head?_eq_some_iff.1 (ht1 (φ k)).first
      exact ⟨s, hs ▸ ht1 (φ k), hs ▸ h3 k, hs ▸ hl (φ k)⟩
  exact ⟨_, ⟨k1, fun s' hs' => k3.trans (hu.2 s' hs')⟩, by rw [k2, h1]⟩

/-! ## The greatest sum -/

/-- The sum of the weights over a multiset. -/
def totM (g : ℕ → ℝ) (c : Multiset ℕ) : ℝ := (c.map g).sum

theorem totM_coe (g : ℕ → ℝ) (l : List ℕ) : totM g (l : Multiset ℕ) = tot g l := by
  simp [totM, tot]

theorem totM_le (hg : ∀ k, |g k| ≤ 1) (c : Multiset ℕ) : |totM g c| ≤ c.card := by
  induction c using Quotient.inductionOn with
  | h l => exact (totM_coe g l) ▸ tot_le hg l

/-- The greatest sum over the bins of a best partition of `[a,b)`. `Z` is a bound for the number of
bins. -/
def top (g : ℕ → ℝ) (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) (Z : Batch → ℝ) (w : Batch) : ℝ :=
  ⨆ c : Multiset ℕ, (open Classical in if c ∈ parts f n a b w then totM g c else -Z w)

theorem top_measurable (hf : Continuous f) (hn : 0 < n) (hab : a < b)
    (hZ : Measurable[countField (Ico a b)] Z) :
    Measurable[countField (Ico a b)] (top g f n a b Z) := by
  let _ : MeasurableSpace Batch := countField (Ico a b)
  exact Measurable.iSup fun c => Measurable.ite (parts_measurable hf hn hab c) measurable_const hZ.neg

/-- `Z` bounds the numbers of bins of the best partitions. -/
def Dominates (Z : Batch → ℝ) (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) (w : Batch) : Prop :=
  0 ≤ Z w ∧ ∀ c ∈ parts f n a b w, (c.card : ℝ) ≤ Z w

theorem top_term (hg : ∀ k, |g k| ≤ 1) (hZ : Dominates Z f n a b w) (c : Multiset ℕ) :
    |(open Classical in if c ∈ parts f n a b w then totM g c else -Z w)| ≤ Z w := by
  split_ifs with h
  · exact (totM_le hg c).trans (hZ.2 c h)
  · rw [abs_neg, abs_of_nonneg hZ.1]

theorem top_bdd (hg : ∀ k, |g k| ≤ 1) (hZ : Dominates Z f n a b w) : BddAbove (range fun c =>
    (open Classical in if c ∈ parts f n a b w then totM g c else -Z w)) :=
  ⟨Z w, by rintro _ ⟨c, rfl⟩; exact (abs_le.1 (top_term hg hZ c)).2⟩

theorem top_abs (hg : ∀ k, |g k| ≤ 1) (hZ : Dominates Z f n a b w) : |top g f n a b Z w| ≤ Z w :=
  abs_le.2 ⟨(abs_le.1 (top_term hg hZ 0)).1.trans (le_ciSup (top_bdd hg hZ) 0),
    ciSup_le fun c => (abs_le.1 (top_term hg hZ c)).2⟩

theorem le_top (hg : ∀ k, |g k| ≤ 1) (hZ : Dominates Z f n a b w) (hc : c ∈ parts f n a b w) :
    totM g c ≤ top g f n a b Z w := by
  refine le_of_eq_of_le ?_ (le_ciSup (top_bdd hg hZ) c)
  exact (ite_eq_left hc).symm

theorem exists_top (hg : ∀ k, |g k| ≤ 1) (hZ : Dominates Z f n a b w)
    (hne : (parts f n a b w).Nonempty) : ∃ c ∈ parts f n a b w, top g f n a b Z w - 1 ≤ totM g c := by
  obtain ⟨c, hc⟩ := exists_lt_of_lt_ciSup (sub_one_lt (top g f n a b Z w))
  by_cases h : c ∈ parts f n a b w
  · rw [ite_eq_left h] at hc; exact ⟨c, h, hc.le⟩
  · rw [ite_eq_right h] at hc
    obtain ⟨c', hc'⟩ := hne
    refine ⟨c', hc', hc.le.trans ?_⟩
    linarith [(abs_le.1 (totM_le hg c')).1, hZ.2 c' hc']

/-- **Best histograms in a block** (Lemma 12). -/
theorem block_top {a₃ b₃ Y₁ Y₂ : ℝ} (hg : ∀ k, |g k| ≤ 1) (h : Setting f D X a b a₃ b₃ Y₁ Y₂)
    (hab : a < b) (hF : Continuous F) (hFf : ∀ x ∈ Icc a b, f x = F x) (ha : ∀ i, X i ≠ a)
    (hb : ∀ i, X i ≠ b) (hZ : Dominates Z F n a b (draw n X)) {s : List Knot}
    (hs : Gap.IsBest f D X s) :
    tot g (cont (Icc a b) s) ≤ top g F n a b Z (draw n X) + 4 * (Y₁ + Y₂) ∧
    ∃ s', Gap.IsBest f D X s' ∧ (∀ z : Knot, z.1 ∉ Ioo a b → (z ∈ s ↔ z ∈ s')) ∧
      top g F n a b Z (draw n X) - (4 * (Y₁ + Y₂) + 1) ≤ tot g (cont (Icc a b) s') := by
  obtain ⟨hf, hD, hn, hX, hI, -⟩ := id h
  -- there is a best part
  obtain ⟨u, hu⟩ : ∃ u, Rigid.IsBest f n (knots D X) (a, below X a) (b, below X b) u := by
    obtain ⟨t, ht, -⟩ := list_of_part (X := X) hab (OracleCount.AlmostSure.PartOn.single hab) hI
    exact Gap.seg_exists hf hD hn ht
  have mem {t : List Knot}
      (ht : Rigid.IsBest f n (knots D X) (a, below X a) (b, below X b) t) :=
    parts_of_best hf hn hX ha hb hF hFf hab hI ht
  constructor
  · obtain ⟨⟨t, ht, h1⟩, -⟩ := block_swap hg h hs hu
    have := le_top hg hZ (mem ht)
    rw [totM_coe] at this
    linarith [(abs_le.1 h1).2]
  · obtain ⟨c, hc, h1⟩ := exists_top hg hZ ⟨_, mem hu⟩
    obtain ⟨t, ht, rfl⟩ := best_of_parts hf hn hF hFf hab hD hI hX ha hb hc
    obtain ⟨-, s', h2, h3, h4⟩ := block_swap hg h hs ht
    rw [totM_coe] at h1
    exact ⟨s', h2, h3, by linarith [(abs_le.1 h4).1]⟩

end TameBins.Sure

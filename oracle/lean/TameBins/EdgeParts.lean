module

public import TameBins.EdgeEnvelopePad
public import TameBins.ZoneCompCount
import Mathlib.Tactic

/-!
# Best lists for a sample of any size

Best lists can be cut and joined at a knot (`split`, `join`). By padding
(`EdgeEnvelopePad.lean`) the counts of a window are those of the best lists (`partsWin`), and best
lists between two knots exist. For lists to infinity (`optExists`) a bin that ends far away costs
almost nothing, so it does not help to go beyond some place `T`, and the lists up to `T` are compact.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Edge.Parts
open OracleCount (draw)
open OracleCount.CLT (winCounts)
open FreeCuts (Knot below upto)

variable {f : ℝ → ℝ} {V : ℝ → ℝ} {n m : ℕ} {X : Fin m → ℝ} {I : Set ℝ} {p q z : Knot}
  {e : Option Knot} {s t u v : List Knot} {M T : ℝ}

/-! ### Cutting and joining -/

theorem total_append (V : ℝ → ℝ) (z : Knot) (v : List Knot) :
    ∀ u, total V (u ++ z :: v) = total V (u ++ [z]) + total V (z :: v)
  | [] => by simp [total]
  | [a] => by cases v <;> simp [total]
  | a :: b :: u => by
    have := total_append V z v (b :: u)
    simp only [List.cons_append, total] at this ⊢
    rw [this]; ring

theorem length_append (z : Knot) (u v : List Knot) : (contents (u ++ z :: v)).length =
    (contents (u ++ [z])).length + (contents (z :: v)).length := by
  simp only [contents_length, FreeCuts.bins_append u z v]

theorem eq_cons (h : IsPart I X p e s) : ∃ v, s = p :: v := List.head?_eq_some_iff.1 h.first

theorem eq_snoc (h : IsPart I X p (some z) s) : ∃ u, s = u ++ [z] :=
  List.getLast?_eq_some_iff.1 (h.last z rfl)

theorem isPart_iff : IsPart I X p e (u ++ z :: v) ↔
    IsPart I X p (some z) (u ++ [z]) ∧ IsPart I X z e (z :: v) := by
  have e1 : (u ++ z :: v).head? = (u ++ [z]).head? := by cases u <;> simp
  have e2 : (u ++ z :: v).getLast? = (z :: v).getLast? :=
    List.getLast?_append_of_ne_nil _ (by simp)
  constructor
  · intro h
    have hc := List.isChain_split.1 h.chain
    exact ⟨⟨hc.1, e1 ▸ h.first, by simp, fun x hx => h.mem x (by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto)⟩,
      ⟨hc.2, rfl, fun q hq => e2 ▸ h.last q hq, fun x hx => h.mem x (List.mem_append_right _ hx)⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨List.isChain_split.2 ⟨h1.chain, h2.chain⟩, e1 ▸ h1.first, fun q hq => e2 ▸ h2.last q hq,
      fun x hx => ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    exacts [h1.mem x (List.mem_append_left _ hx), h2.mem x hx]

/-- Both parts of a best list are best lists. -/
theorem split (h : Opt V I X p e (u ++ z :: v)) :
    Opt V I X p (some z) (u ++ [z]) ∧ Opt V I X z e (z :: v) := by
  obtain ⟨h1, h2⟩ := isPart_iff.1 h.1
  refine ⟨⟨h1, fun s hs => ?_⟩, ⟨h2, fun s hs => ?_⟩⟩
  · obtain ⟨u', rfl⟩ := eq_snoc hs
    have := h.2 _ (isPart_iff.2 ⟨hs, h2⟩)
    rw [total_append, total_append V z v u'] at this
    linarith
  · obtain ⟨v', rfl⟩ := eq_cons hs
    have := h.2 _ (isPart_iff.2 ⟨h1, hs⟩)
    rw [total_append, total_append V z v' u] at this
    linarith

/-- Best parts at a knot `z` of some best list give a best list. -/
theorem join (h : Opt V I X p e s) (hz : z ∈ s) (h1 : Opt V I X p (some z) (u ++ [z]))
    (h2 : Opt V I X z e (z :: v)) : Opt V I X p e (u ++ z :: v) := by
  obtain ⟨u', v', rfl⟩ := List.append_of_mem hz
  obtain ⟨h3, h4⟩ := isPart_iff.1 h.1
  refine ⟨isPart_iff.2 ⟨h1.1, h2.1⟩, fun s' hs' => le_trans ?_ (h.2 s' hs')⟩
  rw [total_append, total_append V z v' u']
  exact add_le_add (h1.2 _ h3) (h2.2 _ h4)

/-- A best list to infinity is a best list to its last knot, and conversely. -/
theorem toLast (h : Opt V I X p e s) : ∃ q, Opt V I X p (some q) s := by
  obtain ⟨v, rfl⟩ := eq_cons h.1
  obtain ⟨u, q, hq⟩ := (p :: v).eq_nil_or_concat.resolve_left (by simp)
  rw [hq, List.concat_eq_append] at h ⊢
  exact ⟨q, (split h).1⟩

/-! ### Windows -/

theorem _root_.TameBins.Edge.partsWin : PartsWin := by
  intro f I n m X a b hf hn hX hab hI hc
  obtain ⟨g, Y, h⟩ := exists_pad hf hn hX b
  ext k
  rw [← h.winCounts le_rfl, Zone.mem_counts hab hI (h.contOn hc) h.size' h.inj, h.below le_rfl,
    h.below hab.le]
  exact exists_congr fun s => and_congr_left fun _ => (h.opt_iff le_rfl).symm

/-! ### Existence -/

theorem isSeg_iff {A : Set Knot} (hA : A = Gap.knots I X) :
    Rigid.IsSeg A p q s ↔ IsPart I X p (some q) s := by
  subst hA
  exact ⟨fun h => ⟨h.chain, h.first, fun r hr => by cases hr; exact h.last, h.mem⟩,
    fun h => ⟨h.chain, h.first, h.last q rfl, h.mem⟩⟩

theorem exists_some (hf : Density f) (hn : 0 < n) (hX : Function.Injective X) (hI : IsClosed I)
    (h : IsPart I X p (some q) s) : ∃ s', Opt (mass f n) I X p (some q) s' := by
  obtain ⟨g, Y, hY⟩ := exists_pad hf hn hX q.1
  obtain ⟨s', hs'⟩ := Gap.seg_exists hY.dens' hI hY.size'
    ((isSeg_iff rfl).2 ((hY.isPart le_rfl).2 h))
  exact ⟨s', (hY.opt_iff le_rfl).2 hs'⟩

/-- Among the lists that do not go beyond `T` there is a best one. -/
theorem exists_upTo (hf : Density f) (hn : 0 < n) (hX : Function.Injective X) (hI : IsClosed I)
    (hp : p ∈ Gap.knots I X) (hT : p.1 ≤ T) : ∃ s, (IsPart I X p none s ∧ ∀ z ∈ s, z.1 ≤ T) ∧
      ∀ s', IsPart I X p none s' → (∀ z ∈ s', z.1 ≤ T) →
        total (mass f n) s ≤ total (mass f n) s' := by
  obtain ⟨g, Y, hY⟩ := exists_pad hf hn hX T
  have hk : (0 : ℝ) < ((m + n : ℕ) : ℝ) ^ 2 := by have := hY.size'; positivity
  have seg {s} (h1 : IsPart I X p none s) (h2 : ∀ z ∈ s, z.1 ≤ T) :
      ∃ q ∈ s, Rigid.IsSeg (Gap.knots I Y) p q s := by
    obtain ⟨u, q, hq⟩ := s.eq_nil_or_concat.resolve_left (by rintro rfl; simpa using h1.first)
    have hq' : q ∈ s := by simp [hq]
    exact ⟨q, hq', h1.chain, h1.first, by simp [hq], fun z hz =>
      (hY.knots (h2 z hz)).2 (h1.mem z hz)⟩
  have hloss {s} (h2 : ∀ z ∈ s, z.1 ≤ T) :
      FreeCuts.loss g (m + n) s = total (mass f n) s / ((m + n : ℕ) : ℝ) ^ 2 := by
    rw [loss_eq hY.dens'.integrable hY.size', hY.total s h2]
  obtain ⟨C, hC⟩ := Gap.seg_lower hY.dens' (m + n)
  let S : Set ℝ := FreeCuts.loss g (m + n) '' {s | IsPart I X p none s ∧ ∀ z ∈ s, z.1 ≤ T}
  have hb : BddBelow S := ⟨-C, by
    rintro _ ⟨s, ⟨h1, h2⟩, rfl⟩
    obtain ⟨q, -, h3⟩ := seg h1 h2
    obtain ⟨t, rfl⟩ := eq_cons h1
    exact hC Y I _ _ _ h3⟩
  have hne : S.Nonempty := ⟨_, [p], ⟨⟨by simp, rfl, by simp, by simpa using hp⟩, by simpa using hT⟩, rfl⟩
  have key (k : ℕ) : ∃ s, (IsPart I X p none s ∧ ∀ z ∈ s, z.1 ≤ T) ∧
      FreeCuts.loss g (m + n) s ≤ sInf S + 1 / ((k : ℝ) + 1) := by
    obtain ⟨_, ⟨s, h, rfl⟩, h1⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right (sInf S) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
    exact ⟨s, h, h1.le⟩
  choose s hs hle using key
  choose q hq hseg using fun k => seg (hs k).1 (hs k).2
  have hv : Tendsto (fun k : ℕ => sInf S + 1 / ((k : ℝ) + 1)) atTop (𝓝 (sInf S)) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ).const_add (sInf S)
  obtain ⟨r, -, φ, hφ, hr⟩ := (isCompact_Icc.prod (finite_Iic m).isCompact).tendsto_subseq
    (x := q) (s := Icc p.1 T ×ˢ Iic m) fun k =>
      ⟨⟨(Rest.seg_places (hseg k) _ (hq k)).1, (hs k).2 _ (hq k)⟩,
        ((hs k).1.mem _ (hq k)).2.2.trans (FreeCuts.upto_le X _)⟩
  have hr1 := (continuous_fst.tendsto r).comp hr
  have hr2 := ((continuous_snd.tendsto r).comp hr).eventually_mem (IsOpen.mem_nhds
    (isOpen_discrete {r.2}) rfl)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hr2
  have hl := tendsto_add_atTop_nat N
  obtain ⟨s', h1, h2⟩ := Gap.seg_limit (X := Y) (i := p.2) (N := r.2) hY.dens' hI hY.size'
    (tendsto_const_nhds (x := p.1)) (hr1.comp hl) ((hv.comp hφ.tendsto_atTop).comp hl) fun k => by
      have h3 : (q (φ (k + N))).2 = r.2 := hN (k + N) (by omega)
      refine ⟨s (φ (k + N)), ?_, hle _⟩
      have h4 := hseg (φ (k + N))
      rwa [show q (φ (k + N)) = ((q (φ (k + N))).1, r.2) from Prod.ext rfl h3] at h4
  have hrT : r.1 ≤ T := le_of_tendsto hr1 (.of_forall fun k => (hs _).2 _ (hq _))
  have h3 : ∀ z ∈ s', z.1 ≤ T := fun z hz => (Rest.seg_places h1 z hz).2.trans hrT
  refine ⟨s', ⟨⟨h1.chain, h1.first, by simp, fun z hz => (hY.knots (h3 z hz)).1 (h1.mem z hz)⟩, h3⟩,
    fun t ht ht' => ?_⟩
  have h4 := h2.trans (csInf_le hb ⟨t, ⟨ht, ht'⟩, rfl⟩)
  rwa [hloss h3, hloss ht', div_le_div_iff_of_pos_right hk] at h4

theorem total_flat (hs : ∀ z ∈ s, z.2 = m) : total V s = 0 := by
  induction s with
  | nil => rfl
  | cons p s ih => cases s with
    | nil => rfl
    | cons q s =>
      rw [total, ih fun z hz => hs z (List.mem_cons_of_mem _ hz), price, hs p (by simp),
        hs q (by simp)]
      simp

/-- Beyond the sample all counts are `m`. A bin that ends beyond `T` gains at most
`2 m n / (T - M)`. -/
theorem drop (hf : Density f) (hX : ∀ i, X i ≤ M) (hT : M < T) (s : List Knot) : ∀ p : Knot,
    p.1 ≤ M → IsPart I X p none (p :: s) → ∃ s', IsPart I X p none s' ∧
      ((∀ z ∈ s', z.1 ≤ T) ∧ total (mass f n) s' ≤ total (mass f n) (p :: s) ∨
      (∀ z ∈ s', z.1 ≤ M) ∧
        total (mass f n) s' ≤ total (mass f n) (p :: s) + 2 * m * n / (T - M)) := by
  induction s with
  | nil => exact fun p hp h => ⟨[p], h, .inl ⟨by simpa using hp.trans hT.le, le_rfl⟩⟩
  | cons z s ih =>
    intro p hp h
    obtain ⟨h1, h2⟩ := isPart_iff (u := [p]).1 h
    have hstep := (List.isChain_cons_cons.1 h.chain).1
    rcases le_or_gt z.1 M with hz | hz
    · obtain ⟨s', h3, h4⟩ := ih z hz h2
      obtain ⟨v, rfl⟩ := eq_cons h3
      refine ⟨_, isPart_iff (u := [p]).2 ⟨h1, h3⟩, ?_⟩
      simp only [List.cons_append, List.nil_append, List.mem_cons, forall_eq_or_imp, total] at h4 ⊢
      rcases h4 with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · exact .inl ⟨⟨hp.trans hT.le, h4⟩, by linarith⟩
      · exact .inr ⟨⟨hp, h4⟩, by linarith⟩
    · have hm : ∀ x ∈ z :: s, x.2 = m := fun x hx => by
        have h3 : M < x.1 := hz.trans_le (by
          rcases List.mem_cons.1 hx with rfl | hx
          exacts [le_rfl, ((List.pairwise_cons.1 (Rest.steps_iff.1 h2.chain)).1 x hx).1.le])
        have h4 := h2.mem x hx
        refine le_antisymm (h4.2.2.trans (FreeCuts.upto_le X _)) (le_trans ?_ h4.2.1)
        rw [below, Finset.filter_true_of_mem fun i _ => (hX i).trans_lt h3]; simp
      have h0 := total_flat (V := mass f n) hm
      rcases le_or_gt z.1 T with hz' | hz'
      · refine ⟨[p, z], ⟨h1.chain, rfl, by simp, h1.mem⟩, .inl ⟨by simp [hp.trans hT.le, hz'], ?_⟩⟩
        simp [total, h0]
      · refine ⟨[p], ⟨by simp, rfl, by simp, by simpa using h.mem p (by simp)⟩, .inr ⟨by simpa using hp, ?_⟩⟩
        rw [total, h0, total, price]
        · have a1 : 0 < z.1 - p.1 := sub_pos.2 hstep.1
          have a2 : (0 : ℝ) ≤ (z.2 : ℝ) - p.2 := sub_nonneg.2 (Nat.cast_le.2 hstep.2)
          have a3 : (z.2 : ℝ) - p.2 ≤ m := by rw [hm z (by simp)]; simp
          have a4 := mass_mono hf n hstep.1.le
          have a5 : mass f n z.1 - mass f n p.1 ≤ n := by
            rw [mass_sub hf]
            refine mul_le_of_le_one_right n.cast_nonneg ?_
            rw [intervalIntegral.integral_of_le hstep.1.le, ← hf.total]
            exact setIntegral_le_integral hf.integrable (.of_forall hf.nonneg)
          have a6 : 2 * (m : ℝ) * n / (z.1 - p.1) ≤ 2 * m * n / (T - M) := by
            gcongr
          have a7 : -(2 * (m : ℝ) * n / (z.1 - p.1)) ≤ ((z.2 : ℝ) - p.2) *
              ((z.2 : ℝ) - p.2 - 2 * (mass f n z.1 - mass f n p.1)) / (z.1 - p.1) := by
            rw [← neg_div]
            gcongr
            nlinarith [mul_le_mul a3 a5 (sub_nonneg.2 a4) m.cast_nonneg]
          linarith
        · simp

theorem exists_none (hf : Density f) (hn : 0 < n) (hX : Function.Injective X) (hI : IsClosed I)
    (hp : p ∈ Gap.knots I X) : ∃ s, Opt (mass f n) I X p none s := by
  obtain ⟨K, hK⟩ := (finite_range X).bddAbove
  set M := max K p.1 with hM
  have hXM (i) : X i ≤ M := (hK ⟨i, rfl⟩).trans (le_max_left _ _)
  have hpM : p.1 ≤ M := le_max_right _ _
  obtain ⟨s₀, ⟨a1, -⟩, a3⟩ := exists_upTo hf hn hX hI hp hpM
  by_cases H : Opt (mass f n) I X p none s₀
  · exact ⟨s₀, H⟩
  obtain ⟨s₁, b1, b2⟩ : ∃ s₁, IsPart I X p none s₁ ∧ total (mass f n) s₁ < total (mass f n) s₀ := by
    simpa [Opt, a1] using H
  set δ := total (mass f n) s₀ - total (mass f n) s₁
  have hδ : 0 < δ := sub_pos.2 b2
  set T := M + (2 * m * n / δ + 1)
  have hT : M < T := lt_add_of_pos_right _ (by positivity)
  have hTδ : 2 * m * n / (T - M) < δ := by
    have : T - M = 2 * m * n / δ + 1 := by simp [T]
    rw [this, div_lt_iff₀ (by positivity), mul_add, mul_div_cancel₀ _ hδ.ne']
    linarith
  obtain ⟨s, ⟨c1, -⟩, c3⟩ := exists_upTo hf hn hX hI hp (hpM.trans hT.le)
  have key {t} (ht : IsPart I X p none t) : total (mass f n) s ≤ total (mass f n) t ∨
      total (mass f n) s₁ < total (mass f n) t := by
    obtain ⟨v, rfl⟩ := eq_cons ht
    obtain ⟨t', d1, ⟨d2, d3⟩ | ⟨d2, d3⟩⟩ := drop hf hXM hT v p hpM ht
    · exact .inl ((c3 _ d1 d2).trans d3)
    · have := a3 _ d1 d2
      exact .inr (by simp only [δ] at hTδ; linarith)
  refine ⟨s, c1, fun t ht => (key ht).elim id fun h => ?_⟩
  exact ((key b1).resolve_right (lt_irrefl _)).trans h.le

theorem _root_.TameBins.Edge.optExists : OptExists := by
  intro f I n m X p e hf hn hX hI ⟨s, hs⟩
  obtain ⟨s', hs'⟩ : ∃ s, Opt (mass f n) I X p e s := by
    cases e with
    | none => exact exists_none hf hn hX hI (hs.mem p (List.mem_of_head? hs.first))
    | some q => exact exists_some hf hn hX hI hs
  exact ⟨_, s', hs', rfl⟩

end TameBins.Edge.Parts

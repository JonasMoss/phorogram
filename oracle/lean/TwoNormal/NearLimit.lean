module

public import TwoNormal.NearContact
import Mathlib.Tactic

/-!
# Best histograms of densities close to `g`

`near_full`: all best lists of a density close enough to `g` are lists of best cores of `g` with a
bounded number of contacts. Namely, best cores of densities `f k` close to `g` have a limit, and
three contacts or ends of one bin of the limit are not in one piece of `g` (`spot_cut`). So there is
a cut between the first and the last of seven contacts (`seven`).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TwoNormal.Near
open TameBins CantorBins
open CantorBins.Stair (Bin Track rest_track hist_of_core count_const)
open TameBins.Gap (Rest IsCore IsBest cells)
open TameBins.FlatPiece (sl core_iff)
open FreeCuts (Knot below loss mean)
open FreeCuts.Notch (Rel)

variable {n C : ℕ} {X : Fin n → ℝ} {f g : ℝ → ℝ} {s : List Knot} {p q p' q' : Knot} {x : ℝ}
  {Z : Finset ℝ}

/-- The cuts `Z` divide [0,1] into flat and curved pieces of `g`. -/
def Cuts (g : ℝ → ℝ) (Z : Finset ℝ) : Prop := ∀ a b, 0 ≤ a → a < b → b ≤ 1 →
  (∀ z ∈ Z, z ∉ Ioo a b) → (∃ c, 0 < c ∧ ∀ x ∈ Ioo a b, g x = c) ∨ Curved g a b

theorem mem_contacts : x ∈ contacts X s ↔ ∃ p q, Bin p q s ∧ p.2 < q.2 ∧ Meet X p q x :=
  ⟨fun ⟨h, u, p, q, v, e, h0, h1, h2, h3⟩ => ⟨p, q, ⟨u, v, e⟩, h0, h1, h2, h, h3⟩,
    fun ⟨p, q, ⟨u, v, e⟩, h0, h1, h2, h, h3⟩ => ⟨h, u, p, q, v, e, h0, h1, h2, h3⟩⟩

/-! ## The limit -/

/-- **Best cores of densities that tend to `g` have a limit**, and its bins are limits of bins. -/
theorem track_limit (hg : Density g) (hn : 0 < n) {c : List ℕ} {f : ℕ → ℝ → ℝ} {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hf : ∀ k, Density (f k))
    (hfg : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1, |f k x - g x| ≤ δ k)
    (hc : ∀ k, c ∈ best (f k) (Icc 0 1) X) :
    ∃ (s : List Knot) (φ : ℕ → ℕ) (S : ℕ → List Knot), IsBest g (Icc 0 1) X s ∧ cells n s = c ∧
      StrictMono φ ∧ (∀ k, IsBest (f (φ k)) (Icc 0 1) X (S k)) ∧ Track s S := by
  choose S hS hSc using fun k => Gap.exists_core (hf k) isClosed_Icc hn (hc k)
  have h0 (k) : 0 ≤ δ k := (abs_nonneg _).trans (hfg k 0 (by simp))
  obtain ⟨C, hC⟩ := loss_lower hg n
  let L : Set ℝ := loss g n '' {s | IsHist (Icc 0 1) X s}
  have hb : BddBelow L := ⟨-C, by rintro _ ⟨s, h, rfl⟩; exact hC X _ s h⟩
  have hSh (k) := (hist_of_core (hS k).1).1
  have hl (k) : loss g n (S k) ≤ sInf L + 4 * δ k := by
    refine sub_le_iff_le_add.1 (le_csInf ⟨_, _, hSh k, rfl⟩ ?_)
    rintro _ ⟨s', h', rfl⟩
    have a1 := abs_le.1 (hist_close (h0 k) (hf k).integrable hg.integrable (hfg k) (hSh k))
    have a2 := abs_le.1 (hist_close (h0 k) (hf k).integrable hg.integrable (hfg k) h')
    have a3 := (hS k).2 s' (Gap.core_of_hist h').1
    linarith [a1.1, a2.2]
  choose p t hst hp0 hpn using fun k => (hSh k).exists_cons
  have e (k) : ((p k).1, 0) :: t k = S k := by
    rw [hst]; congr 1; exact Prod.ext rfl (hp0 k).symm
  have hR (k) : Rest False (Icc 0 1) X ((p k).1, 0) (t k) := by
    have h := hSh k
    rw [← e] at h
    refine ⟨h.chain, .inl ?_, h.place, h.count⟩
    have h1 := hpn k
    have e' : p k = ((p k).1, 0) := Prod.ext rfl (hp0 k)
    simpa only [← e'] using h1
  obtain ⟨t₀, -, φ, hφ, lt⟩ := isCompact_Icc.tendsto_subseq fun k => (hR k).mem
  have lt : Tendsto (fun k => (p (φ k)).1) atTop (𝓝 t₀) := lt
  obtain ⟨s, k1, k2, k3, k4⟩ := rest_track hg hn c 0 _ (fun k => sInf L + 4 * δ (φ k)) t₀ (sInf L)
    (fun k => t (φ k)) lt
    (by simpa using ((hδ.comp hφ.tendsto_atTop).const_mul 4).const_add (sInf L)) fun k =>
      ⟨hR _, by rw [e, (hist_of_core (hS _).1).2, hSc], by rw [e]; exact hl _⟩
  have hs := k1.hist rfl
  simp only [e] at k4
  exact ⟨_, φ, fun k => S (φ k), Gap.isBest_of_hist hg (Gap.core_of_hist hs).1 fun s' h' =>
    k3.trans (csInf_le hb ⟨s', h', rfl⟩), by rw [(Gap.core_of_hist hs).2, k2], hφ, fun k => hS _,
    k4⟩

/-! ## Three places in one bin -/

/-- The place in the bin `(p',q')` that corresponds to `x`. -/
def carry (p q p' q' : Knot) (x : ℝ) : ℝ :=
  p'.1 + (x - p.1) / (q.1 - p.1) * (q'.1 - p'.1)

theorem carry_lt (h : p.1 < q.1) (h' : p'.1 < q'.1) {x y : ℝ} (hxy : x < y) :
    carry p q p' q' x < carry p q p' q' y := by
  have g := sub_pos.2 h
  have g' := sub_pos.2 h'
  unfold carry; gcongr

theorem carry_close (h : p.1 < q.1) {r : ℝ} (h1 : |p'.1 - p.1| < r) (h2 : |q'.1 - q.1| < r)
    (hx : x ∈ Icc p.1 q.1) : |carry p q p' q' x - x| < r := by
  have g := sub_pos.2 h
  set θ := (x - p.1) / (q.1 - p.1) with hθ
  have t0 : 0 ≤ θ := div_nonneg (sub_nonneg.2 hx.1) g.le
  have t1 : θ ≤ 1 := (div_le_one g).2 (by linarith [hx.2])
  have ex : x = p.1 + θ * (q.1 - p.1) := by rw [hθ]; field_simp; ring
  have e : carry p q p' q' x - x = (1 - θ) * (p'.1 - p.1) + θ * (q'.1 - q.1) := by
    rw [carry, ← hθ]; linear_combination -ex
  rw [abs_lt] at h1 h2 ⊢
  rw [e]
  rcases t0.eq_or_lt with h3 | h3
  · rw [← h3]; constructor <;> linarith
  · constructor <;> nlinarith [sub_nonneg.2 t1]

theorem Spot.mem (h : Spot X p q x) (h0 : p.1 < q.1) : x ∈ Icc p.1 q.1 := by
  rcases h with rfl | rfl | h
  · exact left_mem_Icc.2 h0.le
  · exact right_mem_Icc.2 h0.le
  · exact ⟨h.1.le, h.2.1.le⟩

/-- Bins close by with the same counts have a contact close to each contact. -/
theorem Spot.carry (h : Spot X p q x) (h0 : p.1 < q.1) : ∃ r : ℝ, 0 < r ∧ ∀ p' q' : Knot,
    p'.1 < q'.1 → p'.2 = p.2 → q'.2 = q.2 → |p'.1 - p.1| < r → |q'.1 - q.1| < r →
      Spot X p' q' (carry p q p' q' x) := by
  have g := (sub_pos.2 h0).ne'
  rcases h with rfl | rfl | h
  · exact ⟨1, one_pos, fun p' q' _ _ _ _ _ => .inl (by simp [Near.carry])⟩
  · exact ⟨1, one_pos, fun p' q' _ _ _ _ _ => .inr (.inl (by simp [Near.carry, div_self g]))⟩
  obtain ⟨r, r0, hr⟩ := count_const h.2.2.1
  refine ⟨r, r0, fun p' q' h1 e1 e2 d1 d2 => .inr (.inr ?_)⟩
  obtain ⟨c1, c2, -⟩ := hr _ (carry_close h0 d1 d2 ⟨h.1.le, h.2.1.le⟩)
  have k1 := carry_lt h0 h1 h.1
  have k2 := carry_lt h0 h1 h.2.1
  have g' := (sub_pos.2 h1).ne'
  refine ⟨?_, ?_, c1, ?_⟩
  · simpa [Near.carry] using k1
  · simpa [Near.carry, div_self g] using k2
  · rw [c2, h.2.2.2, sl, sl, e1, e2, Near.carry]; field_simp; ring

theorem bin_lt (h : IsCore (Icc 0 1) X s) (hb : Bin p q s) :
    p.1 < q.1 ∧ 0 ≤ p.1 ∧ q.1 ≤ 1 := by
  obtain ⟨u, v, rfl⟩ := hb
  obtain ⟨-, g1, g2, -⟩ := core_iff.1 h
  have b1 : p.1 ∈ Icc (0 : ℝ) 1 := (g2 p (by simp)).1
  have b2 : q.1 ∈ Icc (0 : ℝ) 1 := (g2 q (by simp)).1
  exact ⟨((List.pairwise_cons.1 (List.pairwise_append.1 g1).2.1).1 q (by simp)).1, b1.1, b2.2⟩

/-- **Three ends or contacts of one bin** of the limit are not in one piece of `g`. -/
theorem spot_cut (hZ : Cuts g Z) (hn : 0 < n) {f : ℕ → ℝ → ℝ} {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hf : ∀ k, Tilted g (δ k) (f k)) {S : ℕ → List Knot}
    (hS : ∀ k, IsBest (f k) (Icc 0 1) X (S k)) (hT : Track s S) (hb : Bin p q s) (hpq : p.2 < q.2)
    (h0 : p.1 < q.1) {a b c : ℝ} (hab : a < b) (hbc : b < c) (ha : Spot X p q a)
    (hb' : Spot X p q b) (hc : Spot X p q c) : ∃ z ∈ Z, z ∈ Icc a c := by
  by_contra! hno
  -- a cut is not close to the interval
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z ∈ Z, z ∉ Ioo (a - r) (c + r) := by
    refine (Filter.eventually_all_finset Z).2 fun z hz => ?_
    have h2 := hno z hz
    rw [mem_Icc, not_and_or, not_le, not_le] at h2
    rcases h2 with h2 | h2
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h2)] with r hr h3; linarith [hr.2, h3.1]
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h2)] with r hr h3; linarith [hr.2, h3.2]
  obtain ⟨r, hr, r0⟩ := (h1.and self_mem_nhdsWithin).exists
  obtain ⟨r₁, r1, k1⟩ := ha.carry h0
  obtain ⟨r₂, r2, k2⟩ := hb'.carry h0
  obtain ⟨r₃, r3, k3⟩ := hc.carry h0
  have hac := sub_pos.2 (hab.trans hbc)
  have r0 : 0 < r := r0
  set ε : ℝ := min r (min (min r₁ r₂) (min r₃ ((c - a) / 8)))
  have hε : 0 < ε := by positivity
  have e0 : ε ≤ r := min_le_left _ _
  have e1 : ε ≤ r₁ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : ε ≤ r₂ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : ε ≤ r₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : ε ≤ (c - a) / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨k, ⟨p', q', hB, m1, m2, d1, d2⟩, hk⟩ := ((hT p q hb hpq ε hε).and_eventually
    (hδ.eventually_lt_const (show (0 : ℝ) < (c - a) / 8 by positivity))).exists
  obtain ⟨h0', l0, l1⟩ := bin_lt (hS k).1 hB
  have j1 := k1 p' q' h0' m1 m2 (d1.trans_le e1) (d2.trans_le e1)
  have j2 := k2 p' q' h0' m1 m2 (d1.trans_le e2) (d2.trans_le e2)
  have j3 := k3 p' q' h0' m1 m2 (d1.trans_le e3) (d2.trans_le e3)
  have n1 := abs_lt.1 (carry_close h0 d1 d2 (ha.mem h0))
  have n3 := abs_lt.1 (carry_close h0 d1 d2 (hc.mem h0))
  obtain ⟨u, v, e⟩ := hB
  have hB' := hS k
  rw [e] at hB'
  have hi := (hf k).density.integrable
  have mm {x : ℝ} (hx : Spot X p' q' x) := meet_mean hi hn hB' (by omega) h0' hx
  have dd {x y : ℝ} (hx : Spot X p' q' x) (hy : Spot X p' q' y) :
      ∫ t in x..y, f k t = mean (f k) p' q' * (y - x) := by
    have := intervalIntegral.integral_add_adjacent_intervals (a := p'.1) (b := x) (c := y)
      (hi.intervalIntegrable (μ := volume)) hi.intervalIntegrable
    rw [mm hx, mm hy] at this; linarith
  obtain ⟨z, z1, z2⟩ := no_three (hf k) hZ (l0.trans (j1.mem h0').1) (carry_lt h0 h0' hab)
    (carry_lt h0 h0' hbc) ((j3.mem h0').2.trans l1) (by linarith) (dd j1 j2) (dd j2 j3)
  exact hr z z1 ⟨by linarith [z2.1], by linarith [z2.2]⟩

/-! ## Counting the contacts -/

/-- A place lies in at most one bin. -/
theorem same_bin (hs : s.Pairwise Rel) (h : Bin p q s) (h' : Bin p' q' s) (h1 : p.1 < x)
    (h2 : x < q.1) (h3 : p'.1 < x) (h4 : x < q'.1) : p' = p ∧ q' = q := by
  have key {p q : Knot} (h : Bin p q s) : ∀ z ∈ s, z = p ∨ z = q ∨ z.1 < p.1 ∨ q.1 < z.1 := by
    obtain ⟨u, v, rfl⟩ := h
    obtain ⟨-, k1, k2⟩ := List.pairwise_append.1 hs
    intro z hz
    simp only [List.mem_append, List.mem_cons] at hz
    rcases hz with hz | rfl | rfl | hz
    · exact .inr (.inr (.inl (k2 z hz p (by simp)).1))
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inr ((List.pairwise_cons.1 (List.pairwise_cons.1 k1).2).1 z hz).1))
  have mem {p q : Knot} (h : Bin p q s) : p ∈ s ∧ q ∈ s := by
    obtain ⟨u, v, rfl⟩ := h; simp
  constructor
  · rcases key h p' (mem h').1 with e | rfl | e | e
    · exact e
    · linarith
    · rcases key h' p (mem h).1 with e' | rfl | e' | e'
      · exact e'.symm
      all_goals linarith
    · linarith
  · rcases key h q' (mem h').2 with rfl | e | e | e
    · linarith
    · exact e
    · linarith
    · rcases key h' q (mem h).2 with rfl | e' | e' | e'
      · linarith
      · exact e'.symm
      all_goals linarith

/-- **Among seven contacts there is a cut.** -/
theorem seven (hs : s.Pairwise Rel) (H : ∀ p q, Bin p q s → p.2 < q.2 → ∀ a b c : ℝ, a < b → b < c →
      Spot X p q a → Spot X p q b → Spot X p q c → ∃ z ∈ Z, z ∈ Icc a c)
    {x₁ x₂ x₃ x₄ x₅ x₆ x₇ : ℝ} (h2 : x₂ ∈ contacts X s) (h3 : x₃ ∈ contacts X s)
    (h4 : x₄ ∈ contacts X s) (h5 : x₅ ∈ contacts X s) (h6 : x₆ ∈ contacts X s) (l1 : x₁ < x₂)
    (l2 : x₂ < x₃) (l3 : x₃ < x₄) (l4 : x₄ < x₅) (l5 : x₅ < x₆) (l6 : x₆ < x₇) :
    ∃ z ∈ Z, z ∈ Ioo x₁ x₇ := by
  obtain ⟨p, q, hb, hpq, hm⟩ := mem_contacts.1 h4
  have same {x : ℝ} (hx : x ∈ contacts X s) (k1 : p.1 < x) (k2 : x < q.1) : Spot X p q x := by
    obtain ⟨p', q', hb', -, hm'⟩ := mem_contacts.1 hx
    obtain ⟨rfl, rfl⟩ := same_bin hs hb hb' k1 k2 hm'.1 hm'.2.1
    exact .inr (.inr hm')
  have m1 := hm.1
  have m2 := hm.2.1
  rcases lt_or_ge p.1 x₂ with k1 | k1
  · obtain ⟨z, z1, z2⟩ := H p q hb hpq x₂ x₃ x₄ l2 l3 (same h2 k1 (by linarith))
      (same h3 (by linarith) (by linarith)) (.inr (.inr hm))
    exact ⟨z, z1, by linarith [z2.1], by linarith [z2.2]⟩
  rcases lt_or_ge x₆ q.1 with k2 | k2
  · obtain ⟨z, z1, z2⟩ := H p q hb hpq x₄ x₅ x₆ l4 l5 (.inr (.inr hm))
      (same h5 (by linarith) (by linarith)) (same h6 (by linarith) k2)
    exact ⟨z, z1, by linarith [z2.1], by linarith [z2.2]⟩
  · obtain ⟨z, z1, z2⟩ := H p q hb hpq _ _ _ m1 m2 (.inl rfl) (.inr (.inr hm)) (.inr (.inl rfl))
    exact ⟨z, z1, by linarith [z2.1], by linarith [z2.2]⟩

/-- A set on the line with a point of `Z` between the ends of any seven of its points is small. -/
theorem few {A : Set ℝ} (hZ : Z.card ≤ C)
    (H : ∀ x : Fin 7 → ℝ, StrictMono x → (∀ i, x i ∈ A) → ∃ z ∈ Z, z ∈ Ioo (x 0) (x 6)) :
    A.encard ≤ (6 * (C + 1) : ℕ) := by
  by_contra! h
  obtain ⟨T, hT, hc⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt h)
  have hfin : T.Finite := finite_of_encard_eq_coe (k := 6 * (C + 1) + 1) (by rw [hc]; norm_cast)
  lift T to Finset ℝ using hfin
  rw [encard_coe_eq_coe_finsetCard] at hc
  have hc : T.card = 6 * (C + 1) + 1 := by exact_mod_cast hc
  have hb (j : Fin (C + 1)) (i : Fin 7) : 6 * (j : ℕ) + i < 6 * (C + 1) + 1 := by omega
  let e := T.orderEmbOfFin hc
  have key (j : Fin (C + 1)) : ∃ z ∈ Z, z ∈ Ioo (e ⟨_, hb j 0⟩) (e ⟨_, hb j 6⟩) := by
    refine H (fun i => e ⟨_, hb j i⟩) (fun i i' hi => e.strictMono ?_) fun i => ?_
    · simp only [Fin.mk_lt_mk]; exact Nat.add_lt_add_left hi _
    · exact hT (T.orderEmbOfFin_mem hc _)
  choose z z1 z2 using key
  have hz : StrictMono z := fun i j hij => by
    refine (z2 i).2.trans_le ((e.monotone ?_).trans (z2 j).1.le)
    simp only [Fin.mk_le_mk]
    have : (i : ℕ) < j := hij
    change 6 * (i : ℕ) + 6 ≤ 6 * j + 0
    omega
  have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := Z) z (fun j _ => z1 j)
    hz.injective.injOn
  simp at this; omega

/-! ## The result -/

/-- **Best lists of nearby densities come from best cores of `g` with few contacts.** -/
theorem near_full (hg : Density g) (hP : Pieces g C) (hn : 0 < n) (X : Fin n → ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ f, Tilted g ρ f → ∀ c ∈ best f (Icc 0 1) X,
      ∃ s, IsBest g (Icc 0 1) X s ∧ cells n s = c ∧ NearFull (6 * (C + 1)) X s := by
  obtain ⟨Z, hZ, hcut⟩ := hP
  have hcut : Cuts g Z := hcut
  by_contra! h
  choose f hf c hc hbad using fun k : ℕ => h (1 / ((k : ℝ) + 1)) (by positivity)
  -- one list occurs infinitely often
  obtain ⟨c₀, h1⟩ : ∃ c₀, ∃ᶠ k in atTop, c k = c₀ := by
    by_contra! h
    have h2 : ∀ᶠ k in atTop, ∀ d ∈ lists n, c k ≠ d :=
      (eventually_all_finite (finite_lists n)).2 fun d _ => h d
    obtain ⟨k, hk⟩ := h2.exists
    exact hk _ (best_subset (hc k)) rfl
  obtain ⟨φ, hφ, h2⟩ := extraction_of_frequently_atTop h1
  have hδ : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  obtain ⟨s, ψ, S, h3, h4, h5, h6, h7⟩ := track_limit hg hn (c := c₀) (f := fun k => f (φ k))
    hδ (fun k => (hf _).density) (fun k => (hf _).close) fun k => h2 k ▸ hc _
  refine hbad (φ 0) s h3 (h4.trans (h2 0).symm) (few hZ fun x hx hxA => ?_)
  have l {i j : Fin 7} (h : i < j) := hx h
  exact seven (core_iff.1 h3.1).2.1 (fun p q hb hpq a b c hab hbc ha hb' hc =>
    spot_cut hcut hn (hδ.comp h5.tendsto_atTop) (fun k => hf _) h6 h7 hb hpq (bin_lt h3.1 hb).1
      hab hbc ha hb' hc) (hxA 1) (hxA 2) (hxA 3) (hxA 4) (hxA 5) (l (by decide)) (l (by decide))
    (l (by decide)) (l (by decide)) (l (by decide)) (l (by decide))

end TwoNormal.Near

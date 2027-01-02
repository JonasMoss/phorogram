import Greedy.GrownBalance
import Greedy.GrownMenu
import Mathlib.Topology.Semicontinuity.Basic

/-!
# The fitted trees exist

The rate theorems speak about all fitted trees. Here we show that there are some: almost every
sample has the bin [0,1], a best cut exists whenever a cut is allowed, and growing ends. So does
each kind of pruning, and the global fit.
-/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised

variable {f : ℝ → ℝ} {X : List ℝ} {l r : Cut X} {A : Rule X} {w : ℝ}
  {gain : Cut X → Cut X → Cut X → ℝ}

theorem exists_root (h : ∀ x ∈ X, x ∈ Icc (0:ℝ) 1) : ∃ l r : Cut X, Root l r := by
  refine ⟨⟨0, 0, ?_, Nat.zero_le _⟩, ⟨1, X.length, List.countP_le_length, ?_⟩, rfl, rfl, rfl, rfl⟩
  · rw [Nat.le_zero, List.countP_eq_zero]
    intro x hx
    simpa using (h x hx).1
  · rw [List.countP_eq_length.mpr]
    intro x hx
    simpa using (h x hx).2

theorem exists_root_ae (hf : H1Density f) (n : ℕ) :
    ∀ᵐ Y ∂iidLaw (densLaw f) n, ∃ l r : Cut (List.ofFn Y), Root l r := by
  have := hf.prob
  have h1 : ∀ᵐ x ∂densLaw f, x ∈ Ioc (0:ℝ) 1 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  have h2 : ∀ᵐ Y ∂iidLaw (densLaw f) n, ∀ i, Y i ∈ Ioc (0:ℝ) 1 := ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin n => densLaw f) i).quasiMeasurePreserving.ae h1
  filter_upwards [h2] with Y hY
  refine exists_root fun x hx => ?_
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hx
  exact ⟨(hY i).1.le, (hY i).2⟩

theorem count_le (c : Cut X) : c.k ≤ X.length := c.above.trans List.countP_le_length

/-- Cuts with places in a finite set are finitely many. -/
theorem finite_cuts {s : Set ℝ} (hs : s.Finite) : {c : Cut X | c.x ∈ s}.Finite := by
  refine Finite.of_injOn (f := fun c : Cut X => (c.x, c.k)) (t := s ×ˢ Iic X.length) ?_ ?_
    (hs.prod (finite_Iic _))
  · exact fun c hc => ⟨hc, count_le c⟩
  · intro c _ d _ h
    cases c; cases d
    simp only [Prod.mk.injEq] at h
    simp only [h.1, h.2]

theorem exists_best (h : {c | A l c r}.Finite) (hc : ∃ c, A l c r) : ∃ c, Best A gain l c r := by
  obtain ⟨c, h1, h2⟩ := h.exists_maximalFor (fun c => gain l c r) _ hc
  exact ⟨c, h1, fun d hd => le_of_not_gt fun h => (h2 hd h.le).not_gt h⟩

/-- Growing ends if a size in the natural numbers drops at each cut. -/
theorem exists_grown (hb : ∀ l r, (∃ c, A l c r) → ∃ c, Best A gain l c r) (m : Cut X → Cut X → ℕ)
    (hm : ∀ l c r, A l c r → m l c < m l r ∧ m c r < m l r) (l r : Cut X) :
    ∃ T, Grown A gain l T r := by
  induction h : m l r using Nat.strong_induction_on generalizing l r with
  | _ k ih =>
    by_cases hc : ∃ c, A l c r
    · obtain ⟨c, hc⟩ := hb l r hc
      obtain ⟨h1, h2⟩ := hm _ _ _ hc.1
      obtain ⟨L, hL⟩ := ih _ (h ▸ h1) l c rfl
      obtain ⟨R, hR⟩ := ih _ (h ▸ h2) c r rfl
      exact ⟨.node c L R, .node hc hL hR⟩
    · exact ⟨.leaf, .leaf fun c h => hc ⟨c, h⟩⟩

theorem width_drops (hw : 0 < w) {l c r : Cut X} (h : WideParts w l c r) :
    ⌊(c.x - l.x)/w⌋₊ < ⌊(r.x - l.x)/w⌋₊ ∧ ⌊(r.x - c.x)/w⌋₊ < ⌊(r.x - l.x)/w⌋₊ := by
  have key {a b : ℝ} (ha : 0 ≤ a) (h : a + w ≤ b) : ⌊a/w⌋₊ < ⌊b/w⌋₊ := by
    have h1 : a/w + 1 ≤ b/w := by
      rw [← div_self hw.ne', ← add_div]
      exact div_le_div_of_nonneg_right h hw.le
    rw [← Nat.add_one_le_iff, ← Nat.floor_add_one (div_nonneg ha hw.le)]
    exact Nat.floor_mono h1
  exact ⟨key (by linarith [h.1]) (by linarith [h.2]), key (by linarith [h.2]) (by linarith [h.1])⟩

theorem midpoints_finite : {c : Cut X | Midpoint c}.Finite := by
  classical
  refine (finite_cuts (X := X) (s := ((X.toFinset ×ˢ X.toFinset).image
    fun p => (p.1+p.2)/2 : Finset ℝ)) (Finset.finite_toSet _)).subset fun c hc => ?_
  obtain ⟨y, hy, z, hz, -, -, e⟩ := hc
  simp only [Finset.coe_image, mem_image, mem_ofPred_eq, Finset.mem_coe, Finset.mem_product]
  exact ⟨(y,z), ⟨by simpa using hy, by simpa using hz⟩, e.symm⟩

theorem exists_grown_floor {k : ℕ} (h : 0 < w ∨ 1 ≤ k) (l r : Cut X) :
    ∃ T, Grown (floorRule w k) gain l T r := by
  have hb : ∀ l r : Cut X, (∃ c, floorRule w k l c r) → ∃ c, Best (floorRule w k) gain l c r :=
    fun l r => exists_best (midpoints_finite.subset fun c h => h.2.1)
  rcases h with h | h
  · exact exists_grown hb (fun l r => ⌊(r.x - l.x)/w⌋₊) (fun l c r hc => width_drops h hc.2.2.1) l r
  · refine exists_grown hb (fun l r => r.k - l.k) (fun l c r hc => ?_) l r
    have := hc.2.2.2
    omega

theorem exists_grown_share (η : ℝ) (l r : Cut X) : ∃ T, Grown (shareRule η) gain l T r := by
  refine exists_grown (fun l r => exists_best (midpoints_finite.subset fun c h => h.2.1))
    (fun l r => r.k - l.k) (fun l c r hc => ?_) l r
  have h1 := hc.2.2.1
  have h2 := hc.2.2.2.1
  omega

theorem menu_finite (S : Finset ℝ) (w : ℝ) (l r : Cut X) : {c | menuRule S w l c r}.Finite := by
  refine (finite_cuts (X := X) (s := (S.image fun p => l.x + p*(r.x-l.x) : Finset ℝ))
    (Finset.finite_toSet _)).subset fun c hc => ?_
  obtain ⟨p, hp, e⟩ := hc.2.2
  simp only [Finset.coe_image, mem_image, mem_ofPred_eq, Finset.mem_coe]
  exact ⟨p, hp, e.symm⟩

theorem exists_grown_menu (S : Finset ℝ) (hw : 0 < w) (l r : Cut X) :
    ∃ T, Grown (menuRule S w) gain l T r :=
  exists_grown (fun l r => exists_best (menu_finite S w l r)) (fun l r => ⌊(r.x - l.x)/w⌋₊)
    (fun _ _ _ hc => width_drops hw hc.2.1) l r

/-! ### All real cuts: the best cut exists because the gain is continuous for a fixed count -/

theorem closed_countP (P : ℝ → ℝ → Prop) [∀ x y, Decidable (P x y)] (hP : ∀ y, IsOpen {x | P x y})
    (Z : List ℝ) (k : ℕ) : IsClosed {x | Z.countP (fun y => P x y) ≤ k} := by
  have h : LowerSemicontinuous fun x => Z.countP fun y => P x y := by
    induction Z with
    | nil => exact lowerSemicontinuous_const
    | cons z Z ih =>
      have h1 : LowerSemicontinuous fun x => if P x z then 1 else 0 := by
        have := (hP z).lowerSemicontinuous_indicator (y := (1:ℕ)) (Nat.zero_le 1)
        convert this using 2 with x
        simp [indicator]
      have h2 := ih.add h1
      convert h2 using 2 with x
      simp [List.countP_cons]
  exact h.isClosed_preimage k

theorem closed_places (X : List ℝ) (k : ℕ) :
    IsClosed {x : ℝ | X.countP (fun y => y < x) ≤ k ∧ k ≤ X.countP fun y => y ≤ x} := by
  have h1 := closed_countP (fun x y => y < x) (fun y => isOpen_Ioi) X k
  have h2 := closed_countP (fun x y => x < y) (fun y => isOpen_Iio) X (X.length - k)
  by_cases hk : k ≤ X.length
  · convert h1.inter h2 using 1
    ext x
    have e : X.length = X.countP (fun y => y ≤ x) + X.countP fun y => x < y := by
      rw [List.length_eq_countP_add_countP (fun y => decide (y ≤ x))]
      congr 1
      exact List.countP_congr fun y _ => by simp
    simp only [mem_ofPred_eq, mem_inter_iff]
    refine and_congr_right fun _ => ?_
    omega
  · convert isClosed_empty (X := ℝ) using 1
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    exact fun _ h => hk (h.trans List.countP_le_length)

/-- With a least width and all real cuts there is a best cut, if the gain is continuous in the place
of the cut for a fixed count. -/
theorem exists_best_real (hw : 0 < w) (l r : Cut X) (Φ : ℕ → ℝ → ℝ)
    (hΦ : ∀ k, ContinuousOn (Φ k) (Icc (l.x+w) (r.x-w)))
    (hgain : ∀ c : Cut X, gain l c r = Φ c.k c.x) (hc : ∃ c, realRule w l c r) :
    ∃ c, Best (realRule w) gain l c r := by
  have iff (c : Cut X) : realRule w l c r ↔ c.x ∈ Icc (l.x+w) (r.x-w) := by
    constructor
    · exact fun h => ⟨by linarith [h.2.1], by linarith [h.2.2]⟩
    · exact fun h => ⟨⟨by linarith [h.1], by linarith [h.2]⟩, by linarith [h.1], by linarith [h.2]⟩
  have one (k : ℕ) : ∃ c : Cut X, (∃ d, realRule w l d r ∧ d.k = k) →
      realRule w l c r ∧ ∀ d, realRule w l d r → d.k = k → gain l d r ≤ gain l c r := by
    by_cases h : ∃ d, realRule w l d r ∧ d.k = k
    · obtain ⟨d, hd, rfl⟩ := h
      have hK := isCompact_Icc.inter_right (closed_places X d.k) (s := Icc (l.x+w) (r.x-w))
      obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn ⟨d.x, (iff d).mp hd, d.below, d.above⟩
        ((hΦ d.k).mono inter_subset_left)
      refine ⟨⟨x, d.k, hx.2.1, hx.2.2⟩, fun _ => ⟨(iff _).mpr hx.1, fun e he hk => ?_⟩⟩
      rw [hgain, hgain, hk]
      exact hmax ⟨(iff e).mp he, hk ▸ e.below, hk ▸ e.above⟩
    · exact ⟨l, fun h' => absurd h' h⟩
  choose C hC using one
  obtain ⟨c₀, hc₀⟩ := hc
  have hfin : {k | ∃ d, realRule w l d r ∧ d.k = k}.Finite :=
    (finite_Iic X.length).subset fun k ⟨d, _, h⟩ => h ▸ count_le d
  obtain ⟨k, hk, hmax⟩ := hfin.exists_maximalFor (fun k => gain l (C k) r) _ ⟨c₀.k, c₀, hc₀, rfl⟩
  refine ⟨C k, (hC k hk).1, fun d hd => ?_⟩
  have hd' : ∃ e, realRule w l e r ∧ e.k = d.k := ⟨d, hd, rfl⟩
  refine ((hC d.k hd').2 d hd rfl).trans ?_
  exact le_of_not_gt fun h => (hmax hd' h.le).not_gt h

theorem exists_grown_real (hw : 0 < w) {s : Cut X → Cut X → ℝ} (hs : s = lsScore ∨ s = logScore)
    (l r : Cut X) : ∃ T, Grown (realRule w) (scoreGain s) l T r := by
  refine exists_grown (fun l r hc => ?_) (fun l r => ⌊(r.x - l.x)/w⌋₊)
    (fun l c r hc => width_drops hw hc.2) l r
  have p1 (x : ℝ) (hx : x ∈ Icc (l.x+w) (r.x-w)) : x - l.x ≠ 0 := by linarith [hx.1] |> ne_of_gt
  have p2 (x : ℝ) (hx : x ∈ Icc (l.x+w) (r.x-w)) : r.x - x ≠ 0 := by linarith [hx.2] |> ne_of_gt
  have clog (a : ℝ) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (l.x+w) (r.x-w)))
      (h0 : ∀ x ∈ Icc (l.x+w) (r.x-w), φ x ≠ 0) :
      ContinuousOn (fun x => Real.log (a / X.length / φ x)) (Icc (l.x+w) (r.x-w)) := by
    by_cases ha : a / X.length = 0
    · simp only [ha, zero_div]; exact continuousOn_const
    · exact (continuousOn_const.div hφ h0).log fun x hx => div_ne_zero ha (h0 x hx)
  have c1 : ContinuousOn (fun x => x - l.x) (Icc (l.x+w) (r.x-w)) := by fun_prop
  have c2 : ContinuousOn (fun x => r.x - x) (Icc (l.x+w) (r.x-w)) := by fun_prop
  rcases hs with rfl | rfl
  · refine exists_best_real hw l r (fun k x => ((k:ℝ)-l.k)^2 / (X.length * (x-l.x)) +
      ((r.k:ℝ)-k)^2 / (X.length * (r.x-x)) - lsScore l r) (fun k => ?_) (fun c => rfl) hc
    by_cases hn : (X.length:ℝ) = 0
    · simp only [hn, zero_mul, div_zero]; exact continuousOn_const
    · exact ((continuousOn_const.div (continuousOn_const.mul c1)
        fun x hx => mul_ne_zero hn (p1 x hx)).add (continuousOn_const.div (continuousOn_const.mul c2)
        fun x hx => mul_ne_zero hn (p2 x hx))).sub continuousOn_const
  · refine exists_best_real hw l r (fun k x => 2*((k:ℝ)-l.k)*Real.log (((k:ℝ)-l.k)/X.length/(x-l.x)) +
      2*((r.k:ℝ)-k)*Real.log (((r.k:ℝ)-k)/X.length/(r.x-x)) - logScore l r) (fun k => ?_)
      (fun c => rfl) hc
    exact ((continuousOn_const.mul (clog _ c1 p1)).add
      (continuousOn_const.mul (clog _ c2 p2))).sub continuousOn_const

/-! ### Prunings and the global fit -/

theorem prunings_finite (T : Tree X) : {P | Prunes P T}.Finite := by
  induction T with
  | leaf =>
    refine (finite_singleton Tree.leaf).subset fun P hP => ?_
    cases hP; rfl
  | node c L R hL hR =>
    refine ((finite_singleton Tree.leaf).union (hL.image2 (Tree.node c) hR)).subset fun P hP => ?_
    cases hP with
    | stop => exact .inl rfl
    | keep _ h1 h2 => exact .inr ⟨_, h1, _, h2, rfl⟩

theorem exists_priced {Q : Tree X → Prop} (h : {P | Q P}.Finite) (h0 : ∃ P, Q P)
    (s : Cut X → Cut X → ℝ) (lam : ℝ) (l r : Cut X) : ∃ P, MaxPriced s lam Q l P r := by
  obtain ⟨P, h1, h2⟩ := h.exists_maximalFor (fun P => P.sum s l r - lam * P.leaves) _ h0
  exact ⟨P, h1, fun P' h' => le_of_not_gt fun h => (h2 h' h.le).not_gt h⟩

theorem exists_bestPruning (f : ℝ → ℝ) (T : Tree X) (l r : Cut X) :
    ∃ P, BestPruning f l P T r := by
  obtain ⟨P, h1, h2⟩ := (prunings_finite T).exists_minimalFor (fun P => treeLoss f l P r) _
    ⟨T, .refl T⟩
  exact ⟨P, h1, fun P' h' => le_of_not_gt fun h => (h2 h' h.le).not_gt h⟩

theorem legal_finite (hfin : ∀ l r : Cut X, {c | A l c r}.Finite) (m : Cut X → Cut X → ℕ)
    (hm : ∀ l c r, A l c r → m l c < m l r ∧ m c r < m l r) (l r : Cut X) :
    {P | Legal A l P r}.Finite := by
  induction h : m l r using Nat.strong_induction_on generalizing l r with
  | _ k ih =>
    refine ((finite_singleton Tree.leaf).union ((hfin l r).biUnion (t := fun c =>
      image2 (Tree.node c) {P | Legal A l P c ∧ A l c r} {P | Legal A c P r ∧ A l c r})
      fun c hc => ?_)).subset fun P hP => ?_
    · obtain ⟨h1, h2⟩ := hm _ _ _ hc
      exact ((ih _ (h ▸ h1) l c rfl).subset fun _ h' => And.left h').image2 _
        ((ih _ (h ▸ h2) c r rfl).subset fun _ h' => And.left h')
    · cases P with
      | leaf => exact .inl rfl
      | node c L R =>
        exact .inr (mem_biUnion (x := c) hP.1 ⟨L, ⟨hP.2.1, hP.1⟩, R, ⟨hP.2.2, hP.1⟩, rfl⟩)

theorem exists_global (S : Finset ℝ) (hw : 0 < w) (lam : ℝ) (l r : Cut X) :
    ∃ P, GlobalFit lam (menuRule S w) l P r := by
  obtain ⟨P, hP⟩ := exists_priced (legal_finite (A := menuRule S w) (menu_finite S w)
    (fun l r => ⌊(r.x - l.x)/w⌋₊) (fun l c r hc => width_drops hw hc.2.1) l r)
    ⟨.leaf, trivial⟩ lsScore lam l r
  exact ⟨P, lsScore, .inl rfl, hP⟩

end GrownTree

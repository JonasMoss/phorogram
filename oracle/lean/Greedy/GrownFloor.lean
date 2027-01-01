import Greedy.GrownFit

/-!
# CART with a floor of order n^(-1/3)

Theorem 2, upper parts, of oracle/entries/fitted-trees.md, as a case of Theorem 1.
`floor_rate`: cuts at midpoints, least width w, least count k. If h = max(w, k/n) is at least
c n^(-1/3), the expected loss is of order h^2 at most. Section 1 of oracle/note/cart-width.tex.
-/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised

variable {f g : ℝ → ℝ} {X : List ℝ} {l r c : Cut X} {t η κ : ℝ}

/-- The cut at t with all observations at t on the left. -/
def cutAt (X : List ℝ) (t : ℝ) : Cut X :=
  ⟨t, X.countP fun y => y ≤ t, List.countP_mono_left fun y _ h => by
    simp only [decide_eq_true_eq] at h ⊢; exact h.le, le_rfl⟩

theorem exists_between_cuts {a b : ℝ} (h : X.countP (fun y => y < a) < X.countP fun y => y ≤ b) :
    ∃ v ∈ X, a ≤ v ∧ v ≤ b := by
  by_contra hn
  push Not at hn
  refine absurd h (not_lt.mpr (List.countP_mono_left fun y hy h' => ?_))
  simp only [decide_eq_true_eq] at h' ⊢
  exact not_le.mp fun h2 => (hn y hy h2).not_ge h'

/-- If there are observations of the bin on both sides of t, there is a midpoint of consecutive
observations inside the bin that divides them in the same way as t. -/
theorem exists_midpoint (hl : l.x < t) (hr : t < r.x) (h1 : l.k < (cutAt X t).k)
    (h2 : (cutAt X t).k < r.k) :
    ∃ c : Cut X, Midpoint c ∧ Inside l c r ∧ c.k = (cutAt X t).k := by
  classical
  obtain ⟨u, hu, hu1, hu2⟩ := exists_between_cuts (X := X) (a := l.x) (b := t)
    (l.below.trans_lt h1)
  obtain ⟨v, hv, hv1, hv2⟩ : ∃ v ∈ X, t < v ∧ v ≤ r.x := by
    by_contra hn
    push Not at hn
    refine absurd (h2.trans_le r.above) (not_lt.mpr (List.countP_mono_left fun y hy h' => ?_))
    simp only [decide_eq_true_eq] at h' ⊢
    exact not_lt.mp fun h2 => (hn y hy h2).not_ge h'
  obtain ⟨y, hy, hymax⟩ := (X.toFinset.filter fun y => y ≤ t).exists_max_image id
    ⟨u, by simp [hu, hu2]⟩
  obtain ⟨z, hz, hzmin⟩ := (X.toFinset.filter fun y => t < y).exists_min_image id
    ⟨v, by simp [hv, hv1]⟩
  simp only [Finset.mem_filter, List.mem_toFinset, id] at hy hz hymax hzmin
  have split : ∀ v ∈ X, v ≤ y ∨ z ≤ v := fun v hv => by
    rcases le_or_gt v t with h | h
    · exact .inl (hymax v ⟨hv, h⟩)
    · exact .inr (hzmin v ⟨hv, h⟩)
  have e1 : X.countP (fun v => v < (y+z)/2) = X.countP fun v => v ≤ t := by
    refine List.countP_congr fun v hv => ?_
    simp only [decide_eq_true_eq]
    constructor
    · intro h; rcases split v hv with h' | h' <;> linarith [hy.2, hz.2]
    · intro h; linarith [hymax v ⟨hv, h⟩, hz.2]
  have e2 : X.countP (fun v => v ≤ (y+z)/2) = X.countP fun v => v ≤ t := by
    refine List.countP_congr fun v hv => ?_
    simp only [decide_eq_true_eq]
    constructor
    · intro h; rcases split v hv with h' | h' <;> linarith [hy.2, hz.2]
    · intro h; linarith [hymax v ⟨hv, h⟩, hz.2]
  refine ⟨⟨(y+z)/2, (cutAt X t).k, e1.le, e2.ge⟩, ⟨y, hy.1, z, hz.1, by linarith [hy.2, hz.2],
    split, rfl⟩, ⟨?_, ?_⟩, rfl⟩
  · linarith [hymax u ⟨hu, hu2⟩, hz.2]
  · linarith [hzmin v ⟨hv, hv1⟩, hy.2]

/-- On the good event, cuts with the same count are close. -/
theorem same_count (hg : Good f X η) (h0 : 0 ≤ l.x) {c d : Cut X} (hc : l.x ≤ c.x) (hd : l.x ≤ d.x)
    (hc1 : c.x ≤ 1) (hd1 : d.x ≤ 1) (h : c.k = d.k) : |prim f c.x - prim f d.x| ≤ 2*η := by
  have h1 := abs_le.mp (hg l c h0 hc hc1)
  have h2 := abs_le.mp (hg l d h0 hd hd1)
  have e : mass l c = mass l d := by unfold mass; rw [h]
  rw [err, e] at h1
  rw [err] at h2
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem prim_ge (hf : Continuous f) (hκ : ∀ x ∈ Icc (0:ℝ) 1, κ ≤ f x) {a b : ℝ} (h0 : 0 ≤ a)
    (hab : a ≤ b) (h1 : b ≤ 1) : κ * (b - a) ≤ prim f b - prim f a := by
  rw [prim_sub hf]
  have := intervalIntegral.integral_mono_on (μ := volume) hab intervalIntegrable_const
    (hf.intervalIntegrable _ _) fun x hx => hκ x ⟨h0.trans hx.1, hx.2.trans h1⟩
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

/-- On the good event, a bin of [0,1] wider than 8h/κ has a midpoint cut that leaves width h and
mass h on both sides. -/
theorem wide_cut (hf : Continuous f) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hκ : ∀ x ∈ Icc (0:ℝ) 1, κ ≤ f x) {h : ℝ} (hh : 0 < h) (hg : Good f X (κ/16*h))
    (h0 : 0 ≤ l.x) (h1 : r.x ≤ 1) (hw : 8/κ*h < r.x - l.x) :
    ∃ c : Cut X, Midpoint c ∧ Inside l c r ∧ h ≤ c.x - l.x ∧ h ≤ r.x - c.x ∧
      h ≤ mass l c ∧ h ≤ mass c r := by
  have hw' : 8*h < κ*(r.x - l.x) := by
    have := mul_lt_mul_of_pos_left hw hκ0
    calc 8*h = κ*(8/κ*h) := by field_simp
      _ < _ := this
  set t := (l.x + r.x)/2
  have hwpos : 0 < r.x - l.x := by nlinarith
  have hl : l.x < t := by unfold t; linarith
  have hr : t < r.x := by unfold t; linarith
  have a1 := prim_ge hf hκ h0 hl.le (by linarith)
  have a2 := prim_ge hf hκ (h0.trans hl.le) hr.le h1
  have b1 := (abs_le.mp (hg l (cutAt X t) h0 hl.le (by change t ≤ 1; linarith))).1
  have b2 := (abs_le.mp (hg (cutAt X t) r (h0.trans hl.le) hr.le h1)).1
  rw [err] at b1 b2
  change -(κ/16*h) ≤ _ - (prim f t - prim f l.x) at b1
  change -(κ/16*h) ≤ _ - (prim f r.x - prim f t) at b2
  have e1 : κ*(t - l.x) = κ*(r.x-l.x)/2 := by unfold t; ring
  have e2 : κ*(r.x - t) = κ*(r.x-l.x)/2 := by unfold t; ring
  have hs : κ/16*h ≤ h/16 := by nlinarith
  have c1 : h ≤ mass l (cutAt X t) := by linarith
  have c2 : h ≤ mass (cutAt X t) r := by linarith
  have pos {a b : Cut X} (h' : h ≤ mass a b) : a.k < b.k := by
    by_contra hn
    have : (b.k:ℝ) ≤ a.k := by exact_mod_cast not_lt.mp hn
    have : mass a b ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
    linarith
  obtain ⟨c, hm, hi, hk⟩ := exists_midpoint hl hr (pos c1) (pos c2)
  have hd := abs_le.mp (same_count hg h0 (c := c) (d := cutAt X t) hi.1.le hl.le
    (hi.2.le.trans h1) (hr.le.trans h1) hk)
  change -(2*(κ/16*h)) ≤ prim f c.x - prim f t ∧ prim f c.x - prim f t ≤ _ at hd
  have d1 : t - h/8 ≤ c.x := by
    by_contra hn
    have := prim_ge hf hκ (h0.trans hi.1.le) (by linarith : c.x ≤ t) (by linarith)
    nlinarith [hd.1]
  have d2 : c.x ≤ t + h/8 := by
    by_contra hn
    have := prim_ge hf hκ (h0.trans hl.le) (by linarith : t ≤ c.x) (hi.2.le.trans h1)
    nlinarith [hd.2]
  have w1 : 8*h < r.x - l.x := hw'.trans_le (by nlinarith)
  have m1 : mass l c = mass l (cutAt X t) := by unfold mass; rw [hk]
  have m2 : mass c r = mass (cutAt X t) r := by unfold mass; rw [hk]
  refine ⟨c, hm, hi, ?_, ?_, m1 ▸ c1, m2 ▸ c2⟩ <;> unfold t at d1 d2 <;> linarith

theorem bins_in_unit {A : Rule X} (hA : ∀ l c r, A l c r → Inside l c r) (hR : Root l r)
    {T : Tree X} (h : Legal A l T r) :
    Leaves (fun l r => 0 ≤ l.x ∧ l.x < r.x ∧ r.x ≤ 1) l T r :=
  h.leaves (S := fun l r => 0 ≤ l.x ∧ l.x < r.x ∧ r.x ≤ 1) (fun l c r hc h => by
    have := hA l c r hc
    exact ⟨⟨h.1, this.1, this.2.le.trans h.2.2⟩, h.1.trans this.1.le, this.2, h.2.2⟩)
    ⟨hR.left.ge, by rw [hR.left, hR.right]; exact zero_lt_one, hR.right.le⟩

/-- On the good event, a bin of mass at least h is not short. -/
theorem width_of_mass (hf : Dens f g) {h ε : ℝ} (hh : 0 < h) (hε : ε ≤ 1/2) (hg : Good f X (ε*h))
    (h0 : 0 ≤ l.x) (hlr : l.x ≤ r.x) (h1 : r.x ≤ 1) (hm : h ≤ mass l r) :
    1/(2*(2 + ∫ x in (0:ℝ)..1, g x ^ 2)) * h ≤ r.x - l.x := by
  have hE : 0 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  have a1 := SharpRisk.dens_mass_le hf h0 hlr h1
  have a2 := (abs_le.mp (hg l r h0 hlr h1)).2
  rw [err] at a2
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

theorem H1Density.lower_le_one (hf : H1Density f) (hκ : ∀ x ∈ Icc (0:ℝ) 1, κ ≤ f x) : κ ≤ 1 := by
  have h := prim_ge hf.dens.cont (κ := κ) (fun x hx => by rw [ext_eq hx]; exact hκ x hx)
    le_rfl zero_le_one le_rfl
  rw [hf.dens.prim_one, prim_zero] at h
  linarith

/-- **CART with a floor.** Let f be a density in H^1[0,1] that is bounded away from zero. Cuts are at
midpoints of consecutive observations, and each part keeps width at least w and at least k
observations. Put h = max(w, k/n). As long as h stays above c n^(-1/3), the full tree, its best
pruning and price pruning at lam have expected loss at most K h^2, for least squares and likelihood,
however ties are broken. -/
theorem floor_rate (hf : H1Density f) (hκ0 : 0 < κ) (hκ : ∀ x ∈ Icc (0:ℝ) 1, κ ≤ f x) {c lam : ℝ}
    (hc : 0 < c) (hlam : 0 ≤ lam) : ∃ (K : ℝ) (N : ℕ), 0 ≤ K ∧ ∀ n : ℕ, N ≤ n →
      ∀ (w : ℝ) (k : ℕ), c * (n:ℝ)^(-(1/3):ℝ) ≤ max w (k/n) → max w (k/n) ≤ 1 →
        RiskLe f n (K * max w (k/n) ^ 2) fun _ => CartFit f lam (floorRule w k) := by
  have hκ1 := H1Density.lower_le_one hf hκ
  have hκ' : ∀ x ∈ Icc (0:ℝ) 1, κ ≤ ext f x := fun x hx => by rw [ext_eq hx]; exact hκ x hx
  set S := 2 + ∫ x in (0:ℝ)..1, ((Ioc (0:ℝ) 1).indicator (deriv f)) x ^ 2
  have hE : 0 ≤ ∫ x in (0:ℝ)..1, ((Ioc (0:ℝ) 1).indicator (deriv f)) x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  have hS : 0 < S := by positivity
  obtain ⟨K, N, hK, H⟩ := rule_rate hf (C := 8/κ) hc (show 0 < 1/(2*S) by positivity)
    (show 0 < κ/16 by positivity) hlam
  have hlarge : ∀ᶠ n : ℕ in atTop, max 1 (4/c) ≤ (n:ℝ)^(1/3:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨N', hN'⟩ := eventually_atTop.mp hlarge
  refine ⟨K, max 1 (max N N'), hK, fun n hn w k hch h1 => ?_⟩
  simp only [max_le_iff] at hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn.1
  have ht := hN' n hn.2.2
  have ht3 := cube_root n
  have ht0 : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  have hch' : c ≤ max w (k/n) * (n:ℝ)^(1/3:ℝ) := by
    rwa [Real.rpow_neg hn0.le, ← div_eq_mul_inv, div_le_iff₀ ht0] at hch
  have hh : 0 < max w ((k:ℝ)/n) := lt_of_lt_of_le (by positivity) hch
  have hinside : ∀ (X : List ℝ) (l c r : Cut X), floorRule w k l c r → Inside l c r :=
    fun _ _ _ _ h => h.1
  have hsize : ∀ (X : List ℝ) (l r : Cut X) (G : Tree X), X.length = n → Root l r →
      Legal (floorRule w k) l G r → Leaves (fun l r => w ≤ r.x - l.x ∧ l.k + k ≤ r.k) l G r := by
    intro X l r G hX hR hG
    refine hG.leaves (S := fun l r => w ≤ r.x - l.x ∧ l.k + k ≤ r.k)
      (fun l c r h _ => ⟨⟨h.2.2.1.1, h.2.2.2.1⟩, h.2.2.1.2, h.2.2.2.2⟩) ⟨?_, ?_⟩
    · rw [hR.left, hR.right, sub_zero]; exact (le_max_left _ _).trans h1
    · have := (le_max_right _ _).trans h1
      rw [div_le_one hn0] at this
      rw [hR.none, hR.all, hX, zero_add]; exact_mod_cast this
  refine (H n hn.2.1 _ hch' h1 (fun X => floorRule w k) hinside ?_ ?_).cart
  · intro X l r G hX hR hG
    refine (hsize X l r G hX hR hG).mono fun l r h => ?_
    rcases max_choice w ((k:ℝ)/n) with e | e <;> rw [e]
    · exact .inl h.1
    · right
      rw [e, div_mul_eq_mul_div, le_div_iff₀ hn0] at hch'
      have : (4:ℝ) ≤ k := by
        simp only [max_le_iff] at ht
        rw [div_le_iff₀ hc] at ht
        generalize (n:ℝ)^(1/3:ℝ) = t at *
        rw [← ht3] at hch'
        have h2 : c*t^2 ≤ k := le_of_mul_le_mul_right (by nlinarith) ht0
        nlinarith [mul_le_mul_of_nonneg_right ht.1 (by positivity : 0 ≤ t*c)]
      have : 4 ≤ k := by exact_mod_cast this
      omega
  · intro X l r G hX hR hG hfull hg
    refine (((bins_in_unit (hinside X) hR hG).and (hsize X l r G hX hR hG)).and hfull).mono
      fun l r h => ?_
    obtain ⟨⟨⟨h2, h3, h4⟩, h5, h6⟩, h7⟩ := h
    have hXn : (X.length:ℝ) = n := by rw [hX]
    constructor
    · rcases max_choice w ((k:ℝ)/n) with e | e
      · rw [e] at hh ⊢
        refine le_trans ?_ h5
        refine mul_le_of_le_one_left hh.le ?_
        rw [div_le_one (by positivity)]; linarith
      · refine width_of_mass hf.dens hh (by linarith) hg h2 h3.le h4 ?_
        rw [e, mass, hXn]
        refine div_le_div_of_nonneg_right ?_ hn0.le
        have : (l.k:ℝ) + k ≤ r.k := by exact_mod_cast h6
        linarith
    · by_contra hwide
      obtain ⟨c, c1, c2, c3, c4, c5, c6⟩ :=
        wide_cut hf.dens.cont hκ0 hκ1 hκ' hh hg h2 h4 (not_le.mp hwide)
      have count {a b : Cut X} (h : max w ((k:ℝ)/n) ≤ mass a b) : a.k + k ≤ b.k := by
        have := (le_max_right _ _).trans h
        rw [mass, hXn, div_le_div_iff_of_pos_right hn0] at this
        have : (a.k:ℝ) + k ≤ b.k := by linarith
        exact_mod_cast this
      exact h7 c ⟨c2, c1, ⟨(le_max_left _ _).trans c3, (le_max_left _ _).trans c4⟩,
        count c5, count c6⟩

end GrownTree

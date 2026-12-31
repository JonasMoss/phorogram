import StringShare.Law

/-! # The bins of the least concave majorant of w(t) - t²

`IsTop w c z` says that w(t) - t² - ct is largest at z. The vertices of the majorant are the points z
with this property for some slope c (`Touch`). `lft w x` and `rgt w x` are the nearest ones to the left
and to the right of x. Both belong to one slope (`bin_spec`). -/

open Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.StringShare
open OracleCount.Penalised.Local (Path)

variable {w : Path} {a b c c' x y z z' t : ℝ}

/-- The path minus the parabola. -/
def V (w : Path) (t : ℝ) : ℝ := w t - t^2

/-- w(t) - t² - ct is largest at z. -/
def IsTop (w : Path) (c z : ℝ) : Prop := ∀ s, V w s - c*s ≤ V w z - c*z

/-- z is a vertex of the least concave majorant of w(t) - t². -/
def Touch (w : Path) (z : ℝ) : Prop := ∃ c, IsTop w c z

/-- The last vertex before x. -/
def lft (w : Path) (x : ℝ) : ℝ := sSup {t | t ≤ x ∧ Touch w t}

/-- The first vertex after x. -/
def rgt (w : Path) (x : ℝ) : ℝ := sInf {t | x ≤ t ∧ Touch w t}

/-- The path is small against the parabola. -/
def Tame (w : Path) : Prop := ∃ C, 0 ≤ C ∧ ∀ t, w t ≤ C*(1+|t|) + t^2/2

theorem V_cont (w : Path) : Continuous (V w) := by unfold V; fun_prop

theorem top_mono (h : IsTop w c z) (h' : IsTop w c' z') (hc : c < c') : z' ≤ z := by
  have h1 := h z'
  have h2 := h' z
  by_contra hn
  nlinarith [mul_pos (sub_pos.2 hc) (sub_pos.2 (not_le.1 hn))]

/-- Points with a large value are in a bounded set. -/
theorem far (hw : Tame w) (K : ℝ) : ∃ R, 0 ≤ R ∧ ∀ c, |c| ≤ K → ∀ z, V w 0 ≤ V w z - c*z → |z| ≤ R := by
  obtain ⟨C, hC, h⟩ := hw
  let K' := |K|
  let q := C + K'
  let r := C + |V w 0|
  refine ⟨2*q + 2*r + 2, by positivity, fun c hc z hz => ?_⟩
  have h1 := h z
  have h2 : -(c*z) ≤ K'*|z| := (neg_le_abs _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hc.trans (le_abs_self K)) (abs_nonneg z))
  have h3 := neg_abs_le (V w 0)
  have h4 : V w z = w z - z^2 := rfl
  have h5 : |z|^2/2 ≤ q*|z| + r := by rw [sq_abs]; simp only [q, r]; linarith
  by_contra hn
  have hq : 0 ≤ q := by positivity
  have hr : 0 ≤ r := by positivity
  nlinarith [abs_nonneg z]

theorem top_exists (hw : Tame w) (c : ℝ) : ∃ z, IsTop w c z := by
  obtain ⟨R, hR, h⟩ := far hw |c|
  obtain ⟨z, -, hz⟩ := isCompact_Icc.exists_isMaxOn (s := Icc (-R) R) ⟨0, by simp [hR]⟩
    (((V_cont w).sub (continuous_const_mul c)).continuousOn)
  refine ⟨z, fun s => ?_⟩
  by_cases hs : V w 0 ≤ V w s - c*s
  · exact hz (abs_le.1 (h c le_rfl s hs))
  · have := hz (show (0:ℝ) ∈ Icc (-R) R by simp [hR])
    simp only [mem_ofPred_eq, Pi.sub_apply, mul_zero, sub_zero] at this
    linarith

theorem top_bdd (hw : Tame w) (K : ℝ) : ∃ R, 0 ≤ R ∧ ∀ c, |c| ≤ K → ∀ z, IsTop w c z → |z| ≤ R := by
  obtain ⟨R, hR, h⟩ := far hw K
  exact ⟨R, hR, fun c hc z hz => h c hc z (by have := hz 0; simpa using this)⟩

theorem top_limit {C Z : ℕ → ℝ} (h : ∀ n, IsTop w (C n) (Z n)) (hC : Tendsto C atTop (𝓝 c))
    (hZ : Tendsto Z atTop (𝓝 z)) : IsTop w c z := fun s =>
  le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub (hC.mul_const s))
    ((((V_cont w).tendsto z).comp hZ).sub (hC.mul hZ)) fun n => h n s

/-- Tops of a sequence of slopes have a limit point, which is a top. -/
theorem top_sub (hw : Tame w) {C Z : ℕ → ℝ} (h : ∀ n, IsTop w (C n) (Z n))
    (hC : Tendsto C atTop (𝓝 c)) {I : Set ℝ} (hI : IsClosed I) (hZ : ∀ n, Z n ∈ I) :
    ∃ z ∈ I, IsTop w c z := by
  obtain ⟨M, hM⟩ := hC.abs.bddAbove_range
  obtain ⟨R, -, hR⟩ := top_bdd hw M
  obtain ⟨z, hz, φ, hφ, hl⟩ := (isCompact_Icc (a := -R) (b := R)).inter_right hI |>.tendsto_subseq
    (x := Z) fun n => ⟨abs_le.1 (hR _ (hM ⟨n, rfl⟩) _ (h n)), hZ n⟩
  exact ⟨z, hz.2, top_limit (fun n => h (φ n)) (hC.comp hφ.tendsto_atTop) hl⟩

/-- **One line touches on both sides of x.** -/
theorem exists_bin (hw : Tame w) (x : ℝ) : ∃ c a b, a ≤ x ∧ x ≤ b ∧ IsTop w c a ∧ IsTop w c b := by
  obtain ⟨z₀, h0⟩ := top_exists hw 0
  have hT (z : ℝ) : V w z ≤ V w z₀ := by have := h0 z; simpa using this
  let S : Set ℝ := {c | ∃ z, x ≤ z ∧ IsTop w c z}
  have hne : S.Nonempty := by
    let k := |V w z₀ - V w (x+1)| + 1
    obtain ⟨z, hz⟩ := top_exists hw (-k)
    refine ⟨-k, z, ?_, hz⟩
    by_contra hn
    have h1 := hz (x+1)
    have h2 := le_abs_self (V w z₀ - V w (x+1))
    have h3 : k ≤ k*(x+1-z) := le_mul_of_one_le_right (by positivity) (by linarith)
    have h4 : k = |V w z₀ - V w (x+1)| + 1 := rfl
    linarith [hT z]
  have hbd : BddAbove S := by
    let k := |V w z₀ - V w (x-1)| + 1
    refine ⟨k, fun c ⟨z, hxz, hz⟩ => ?_⟩
    by_contra hn
    have hk : 0 ≤ k := by positivity
    have h1 := hz (x-1)
    have h2 := le_abs_self (V w z₀ - V w (x-1))
    have h3 : c ≤ c*(z-(x-1)) := le_mul_of_one_le_right (by linarith) (by linarith)
    have h4 : k = |V w z₀ - V w (x-1)| + 1 := rfl
    linarith [hT z]
  obtain ⟨C, -, hC, hCS⟩ := exists_seq_tendsto_sSup hne hbd
  choose Z hZ1 hZ2 using hCS
  obtain ⟨b, hb, hb'⟩ := top_sub hw hZ2 hC isClosed_Ici hZ1
  have hC' : Tendsto (fun n : ℕ => sSup S + 1/((n:ℝ)+1)) atTop (𝓝 (sSup S)) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (sSup S)
  choose A hA using fun n : ℕ => top_exists hw (sSup S + 1/((n:ℝ)+1))
  obtain ⟨a, ha, ha'⟩ := top_sub hw hA hC' (isClosed_Iic (a := x)) fun n => by
    by_contra hn
    have := le_csSup hbd (show sSup S + 1/((n:ℝ)+1) ∈ S from ⟨A n, (not_le.1 hn).le, hA n⟩)
    have h1 : 0 < 1/((n:ℝ)+1) := by positivity
    linarith
  exact ⟨_, a, b, ha, hb, ha', hb'⟩

theorem between (ha : IsTop w c a) (hb : IsTop w c b) (h1 : a ≤ t) (h2 : t ≤ b) (ht : Touch w t) :
    IsTop w c t := by
  obtain ⟨c', hc'⟩ := ht
  rcases lt_trichotomy c' c with h | h | h
  · exact le_antisymm h2 (top_mono hc' hb h) ▸ hb
  · exact h ▸ hc'
  · exact le_antisymm (top_mono ha hc' h) h1 ▸ ha

/-- The vertices form a closed set. -/
theorem touch_closed (hw : Tame w) : IsClosed {t | Touch w t} := by
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨T, hT, hl⟩ := mem_closure_iff_seq_limit.1 hx
  choose C hC using hT
  have hb1 : BddAbove (range fun n => |V w (T n + 1) - V w (T n)| + |V w (T n - 1) - V w (T n)|) := by
    have hc := V_cont w
    have h : Continuous fun t => |V w (t+1) - V w t| + |V w (t-1) - V w t| := by fun_prop
    exact ((h.tendsto x).comp hl).bddAbove_range
  obtain ⟨M, hM⟩ := hb1
  have hCM (n : ℕ) : C n ∈ Icc (-M) M := by
    have h1 := hC n (T n + 1)
    have h2 := hC n (T n - 1)
    have h3 : |V w (T n + 1) - V w (T n)| + |V w (T n - 1) - V w (T n)| ≤ M := hM ⟨n, rfl⟩
    have h4 := neg_abs_le (V w (T n + 1) - V w (T n))
    have h5 := neg_abs_le (V w (T n - 1) - V w (T n))
    have h6 := abs_nonneg (V w (T n + 1) - V w (T n))
    have h7 := abs_nonneg (V w (T n - 1) - V w (T n))
    constructor <;> linarith
  obtain ⟨c, -, φ, hφ, hc⟩ := isCompact_Icc.tendsto_subseq hCM
  exact ⟨c, top_limit (fun n => hC (φ n)) hc (hl.comp hφ.tendsto_atTop)⟩

/-- **The bin of x.** -/
theorem bin_spec (hw : Tame w) (x : ℝ) : ∃ c, lft w x ≤ x ∧ x ≤ rgt w x ∧
    IsTop w c (lft w x) ∧ IsTop w c (rgt w x) := by
  obtain ⟨c, a, b, ha, hb, ha', hb'⟩ := exists_bin hw x
  have b1 : BddAbove {t | t ≤ x ∧ Touch w t} := ⟨x, fun t h => h.1⟩
  have b2 : BddBelow {t | x ≤ t ∧ Touch w t} := ⟨x, fun t h => h.1⟩
  have h1 : lft w x ≤ x ∧ Touch w (lft w x) :=
    (isClosed_Iic.inter (touch_closed hw)).csSup_mem ⟨a, ha, c, ha'⟩ b1
  have h2 : x ≤ rgt w x ∧ Touch w (rgt w x) :=
    (isClosed_Ici.inter (touch_closed hw)).csInf_mem ⟨b, hb, c, hb'⟩ b2
  exact ⟨c, h1.1, h2.1, between ha' hb' (le_csSup b1 ⟨ha, c, ha'⟩) (h1.1.trans hb) h1.2,
    between ha' hb' (ha.trans h2.1) (csInf_le b2 ⟨hb, c, hb'⟩) h2.2⟩

theorem le_lft (ht : Touch w t) (h : t ≤ x) : t ≤ lft w x :=
  le_csSup ⟨x, fun _ h => h.1⟩ ⟨h, ht⟩

theorem rgt_le (ht : Touch w t) (h : x ≤ t) : rgt w x ≤ t :=
  csInf_le ⟨x, fun _ h => h.1⟩ ⟨h, ht⟩

theorem lft_eq (h1 : t ≤ x) (h2 : Touch w t) (h : ∀ s ≤ x, Touch w s → s ≤ t) : lft w x = t :=
  IsGreatest.csSup_eq ⟨⟨h1, h2⟩, fun s hs => h s hs.1 hs.2⟩

theorem rgt_eq (h1 : x ≤ t) (h2 : Touch w t) (h : ∀ s, x ≤ s → Touch w s → t ≤ s) : rgt w x = t :=
  IsLeast.csInf_eq ⟨⟨h1, h2⟩, fun s hs => h s hs.1 hs.2⟩

/-- Points of one bin have the same bin. -/
theorem same_bin (hw : Tame w) (h1 : lft w x < y) (h2 : y < rgt w x) :
    lft w y = lft w x ∧ rgt w y = rgt w x := by
  obtain ⟨c, a1, a2, a3, a4⟩ := bin_spec hw x
  constructor
  · refine lft_eq h1.le ⟨c, a3⟩ fun s hs ht => ?_
    rcases le_total s x with h | h
    · exact le_lft ht h
    · exact absurd (rgt_le ht h) (by linarith)
  · refine rgt_eq h2.le ⟨c, a4⟩ fun s hs ht => ?_
    rcases le_total s x with h | h
    · exact absurd (le_lft ht h) (by linarith)
    · exact rgt_le ht h

/-- The slope of the majorant on the bin of x. -/
def slope (w : Path) (x : ℝ) : ℝ := (V w (rgt w x) - V w (lft w x))/(rgt w x - lft w x)

/-- The least concave majorant at x. -/
def hull (w : Path) (x : ℝ) : ℝ := V w (lft w x) + slope w x*(x - lft w x)

/-- The line through the two ends of the bin is above the path. -/
theorem line_above (hw : Tame w) (h : ¬ Touch w x) : lft w x < x ∧ x < rgt w x ∧
    IsTop w (slope w x) (lft w x) ∧ IsTop w (slope w x) (rgt w x) ∧
    ∀ s, V w s ≤ hull w x + slope w x*(s-x) := by
  obtain ⟨c, a1, a2, a3, a4⟩ := bin_spec hw x
  have b1 : lft w x < x := lt_of_le_of_ne a1 fun e => h (e ▸ ⟨c, a3⟩)
  have b2 : x < rgt w x := lt_of_le_of_ne a2 fun e => h (e ▸ ⟨c, a4⟩)
  have hc : slope w x = c := by
    have h1 := a3 (rgt w x)
    have h2 := a4 (lft w x)
    unfold slope
    rw [div_eq_iff (by linarith)]
    linarith
  refine ⟨b1, b2, hc ▸ a3, hc ▸ a4, fun s => ?_⟩
  have := a3 s
  unfold hull; rw [hc]; linarith

theorem hull_touch (h : Touch w x) : lft w x = x ∧ rgt w x = x ∧ hull w x = V w x ∧ slope w x = 0 := by
  have h1 := lft_eq le_rfl h fun s hs _ => hs
  have h2 := rgt_eq le_rfl h fun s hs _ => hs
  refine ⟨h1, h2, ?_, ?_⟩ <;> simp [hull, slope, h1, h2]

/-- Some line through (x, hull x) is above the path. -/
theorem exists_line (hw : Tame w) (x : ℝ) : ∃ c, ∀ s, V w s ≤ hull w x + c*(s-x) := by
  by_cases h : Touch w x
  · obtain ⟨c, hc⟩ := h
    refine ⟨c, fun s => ?_⟩
    rw [(hull_touch ⟨c, hc⟩).2.2.1]; linarith [hc s]
  · exact ⟨_, (line_above hw h).2.2.2.2⟩

/-- Every line above the path is above the majorant. -/
theorem hull_le {m c : ℝ} (hw : Tame w) (h : ∀ s, V w s ≤ m + c*s) (x : ℝ) : hull w x ≤ m + c*x := by
  by_cases ht : Touch w x
  · rw [(hull_touch ht).2.2.1]; exact h x
  · obtain ⟨h1, h2, h3, h4, -⟩ := line_above hw ht
    have e1 : hull w x = V w (lft w x) + slope w x*(x - lft w x) := rfl
    have e2 : hull w x = V w (rgt w x) + slope w x*(x - rgt w x) := by
      have a := h3 (rgt w x); have b := h4 (lft w x); rw [e1]; linarith
    have l1 := h (lft w x)
    have l2 := h (rgt w x)
    by_contra hn
    rcases le_total (slope w x) c with hc | hc
    · nlinarith
    · nlinarith

theorem hull_ge (hw : Tame w) (x : ℝ) : V w x ≤ hull w x := by
  obtain ⟨c, hc⟩ := exists_line hw x
  simpa using hc x

end OracleCount.StringShare

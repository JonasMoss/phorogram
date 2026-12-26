module

public import OneCount.Interface
public import TameBins.GapCurved
public import CountClt.PiecesFill

/-!
# The shape of a plain density

A plain density `f` has finitely many break points, and between them it is curved (`exists_parts`).
So it is strictly monotone there, also up to the ends (`Parts.strict`). In front of the first break
point `f` increases from the left end, or `D` starts at a point `α`, and `f` decreases from `α`
(`left_end`). In a compact part of `D` there is a continuous `w` such that `w + f` and `w - f`
increase (`Parts.exists_var`). So `w` controls the variation of `f`.
-/

open MeasureTheory Set TameBins
noncomputable section
@[expose] public section
namespace OneCount

variable {f w w' : ℝ → ℝ} {D : Set ℝ} {Z : Finset ℝ} {a b c A B : ℝ}

/-- Outside of the break points `Z` the density is curved. -/
def Parts (f : ℝ → ℝ) (D : Set ℝ) (Z : Finset ℝ) : Prop :=
  ∀ a b, a < b → Ioo a b ⊆ D → (∀ z ∈ Z, z ∉ Ioo a b) → Curved f a b

theorem exists_parts (h : Plain f D) : ∃ Z, Parts f D Z := by
  obtain ⟨Z, hZ⟩ := h.shape.pieces
  refine ⟨Z, fun a b hab hI hz => ?_⟩
  obtain ⟨x, hx⟩ := nonempty_Ioo.2 hab
  rcases hZ a b hab hz with h0 | ⟨c, hc, h1⟩ | h2
  · exact absurd (h0 x hx) (h.pos x (interior_maximal hI isOpen_Ioo hx)).ne'
  · exact absurd ⟨isOpen_Ioo, ⟨x, hx⟩, ordConnected_Ioo, c, hc,
      (finite_empty.subset fun y hy => hy.2 (h1 y hy.1))⟩ (h.noFlat (Ioo a b))
  · exact h2

/-- A curved piece in each interval. -/
theorem Parts.exists_curved (h : Parts f D Z) (hab : a < b) (hI : Ioo a b ⊆ D) :
    ∃ p q, a ≤ p ∧ p < q ∧ q ≤ b ∧ Curved f p q := by
  obtain ⟨p, q, h1, h2, h3, -, h5⟩ := OracleCount.CLT.exists_gap Z hab
  exact ⟨p, q, h1, h2, h3, h p q h2 ((Ioo_subset_Ioo h1 h3).trans hI) h5⟩

theorem strict_of_curved (h : Curved f a b) (hc : ContinuousOn f (Icc a b)) :
    StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b) := by
  obtain ⟨-, -, -, h2, -⟩ := Gap.curved_deriv h
  refine h2.imp (fun h2 => ?_) fun h2 => ?_
  · refine strictMonoOn_of_deriv_pos (convex_Icc a b) hc fun x hx => h2 x ?_
    rwa [interior_Icc] at hx
  · refine strictAntiOn_of_deriv_neg (convex_Icc a b) hc fun x hx => h2 x ?_
    rwa [interior_Icc] at hx

/-- Between the break points `f` is strictly monotone. -/
theorem Parts.strict (h : Parts f D Z) (hc : ContinuousOn f D) (hab : a < b) (hI : Icc a b ⊆ D)
    (hz : ∀ z ∈ Z, z ∉ Ioo a b) : StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b) :=
  strict_of_curved (h a b hab (Ioo_subset_Icc_self.trans hI) hz) (hc.mono hI)

/-- No break points close to `a` on its right. -/
theorem exists_free (Z : Finset ℝ) (hab : a < b) : ∃ c ∈ Ioo a b, ∀ z ∈ Z, z ∉ Ioo a c := by
  have h : ∀ᶠ c in nhdsWithin a (Ioi a), c ∈ Ioo a b ∧ ∀ z ∈ Z, z ∉ Ioo a c := by
    refine Filter.eventually_and.2 ⟨Ioo_mem_nhdsGT hab, ?_⟩
    refine (Filter.eventually_all_finset Z).2 fun z _ => ?_
    rcases le_or_gt z a with h | h
    · exact .of_forall fun c hc => (hc.1.trans_le h).false
    · filter_upwards [Ioo_mem_nhdsGT h] with c hc hz using (hc.2.trans hz.2).false
  obtain ⟨c, h1, h2⟩ := h.exists
  exact ⟨c, h1, h2⟩

/-- **The left end.** Either `f` increases from the left end, or `D` has a first point, and `f`
decreases from there. -/
theorem left_end (h : Plain f D) : ∃ c ∈ interior D, StrictMonoOn f (D ∩ Iic c) ∨
    ∃ α, IsLeast D α ∧ α < c ∧ StrictAntiOn f (Icc α c) := by
  obtain ⟨Z, hZ⟩ := exists_parts h
  have hd := h.shape.density
  obtain ⟨x, hx⟩ : (interior D).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have h1 : D.Subsingleton := by
      by_contra hs
      obtain ⟨x, hx, y, hy, hxy⟩ := (not_subsingleton_iff.1 hs).exists_lt
      have := interior_maximal (Ioo_subset_Icc_self.trans (h.domain.interval.out hx hy)) isOpen_Ioo
      rw [hne] at this
      obtain ⟨z, hz⟩ := nonempty_Ioo.2 hxy
      exact this hz
    have h2 : f =ᵐ[volume] 0 := by
      refine measure_mono_null (fun x hx => ?_) (h1.measure_zero volume)
      by_contra hxD
      exact hx (h.domain.support x hxD)
    have := hd.total
    rw [integral_congr_ae h2] at this
    simp at this
  have hxD := interior_subset hx
  by_cases hb : BddBelow D
  · obtain ⟨α, hα⟩ : ∃ α, IsLeast D α :=
      ⟨sInf D, h.domain.closed.csInf_mem ⟨x, hxD⟩ hb, fun y hy => csInf_le hb hy⟩
    have hαx : α < x := lt_of_le_of_ne (hα.2 hxD) fun e => by
      obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
      have := hα.2 (interior_subset (hs (show x - ε / 2 ∈ Metric.ball x ε by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)))
      linarith
    obtain ⟨c, hc, hz⟩ := exists_free Z hαx
    have hI : Icc α c ⊆ D := (Icc_subset_Icc le_rfl hc.2.le).trans (h.domain.interval.out hα.1 hxD)
    refine ⟨c, interior_maximal (Ioo_subset_Icc_self.trans (h.domain.interval.out hα.1 hxD))
      isOpen_Ioo hc, ?_⟩
    rcases hZ.strict h.cont hc.1 hI hz with k | k
    · exact .inl (k.mono fun y hy => ⟨hα.2 hy.1, hy.2⟩)
    · exact .inr ⟨α, hα, hc.1, k⟩
  · -- no first point
    have low (y : ℝ) (hy : y ≤ x) : y ∈ D := by
      obtain ⟨z, hz, hzy⟩ := not_bddBelow_iff.1 hb y
      exact h.domain.interval.out hz hxD ⟨hzy.le, hy⟩
    obtain ⟨c, hcx, hcZ⟩ : ∃ c < x, ∀ z ∈ Z, c ≤ z := by
      obtain ⟨m, hm⟩ := Z.bddBelow
      exact ⟨min m (x - 1), by linarith [min_le_right m (x - 1)],
        fun z hz => (min_le_left _ _).trans (hm hz)⟩
    have str (a : ℝ) (ha : a < c) := hZ.strict h.cont ha (fun y hy => low y (hy.2.trans hcx.le))
      fun z hz hz' => (hcZ z hz).not_gt hz'.2
    refine ⟨c, interior_maximal (fun y hy => low y (le_of_lt hy)) isOpen_Iio hcx, .inl ?_⟩
    by_cases hall : ∀ a < c, StrictMonoOn f (Icc a c)
    · intro y hy z hz hyz
      exact hall y (hyz.trans_le hz.2) ⟨le_rfl, hy.2⟩ ⟨hyz.le, hz.2⟩ hyz
    · exfalso
      push Not at hall
      obtain ⟨a, ha, hna⟩ := hall
      have ge (y : ℝ) (hy : y ≤ c) : f c ≤ f y := by
        have hm : min y a < c := (min_le_right _ _).trans_lt ha
        rcases str _ hm with k | k
        · exact absurd (k.mono (Icc_subset_Icc (min_le_right _ _) le_rfl)) hna
        · exact k.antitoneOn ⟨min_le_left _ _, hy⟩ ⟨hm.le, le_rfl⟩ hy
      have fc : 0 < f c :=
        h.pos c (interior_maximal (fun y hy => low y (le_of_lt hy)) isOpen_Iio hcx)
      have hi : IntegrableOn (fun _ => f c) (Iic c) := by
        refine Integrable.mono' (hd.integrable.integrableOn (s := Iic c))
          aestronglyMeasurable_const ?_
        filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
        rw [Real.norm_of_nonneg fc.le]; exact ge y hy
      rw [integrableOn_const_iff] at hi
      simp [fc.ne'] at hi

/-! ## The variation -/

/-- `w` controls the variation of `f` on `[A, B]`. -/
structure Var (f w : ℝ → ℝ) (A B : ℝ) : Prop where
  cont : ContinuousOn w (Icc A B)
  add : MonotoneOn (fun x => w x + f x) (Icc A B)
  sub : MonotoneOn (fun x => w x - f x) (Icc A B)

theorem Var.osc (h : Var f w A B) {x y : ℝ} (hx : A ≤ x) (hxy : x ≤ y) (hy : y ≤ B) :
    |f y - f x| ≤ w y - w x := by
  have h1 := h.add ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy
  have h2 := h.sub ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy
  simp only at h1 h2
  rw [abs_le]; constructor <;> linarith

theorem Var.mono (h : Var f w A B) : MonotoneOn w (Icc A B) := fun x hx y hy hxy => by
  have := (abs_nonneg _).trans (h.osc hx.1 hxy hy.2); linarith

theorem Var.of_osc (hc : ContinuousOn w (Icc A B))
    (h : ∀ x y, A ≤ x → x ≤ y → y ≤ B → |f y - f x| ≤ w y - w x) : Var f w A B :=
  ⟨hc, fun x hx y hy hxy => by have := abs_le.1 (h x y hx.1 hxy hy.2); simp only; linarith [this.1],
    fun x hx y hy hxy => by have := abs_le.1 (h x y hx.1 hxy hy.2); simp only; linarith [this.2]⟩

theorem Var.glue (h : Var f w A c) (h' : Var f w' c B) (h1 : A ≤ c) (h2 : c ≤ B) :
    ∃ w, Var f w A B := by
  let W : ℝ → ℝ := fun x => if x ≤ c then w x else w' x - w' c + w c
  have e1 {x : ℝ} (h : x ≤ c) : W x = w x := ite_eq_left h
  have e2 {x : ℝ} (h : c ≤ x) : W x = w' x - w' c + w c := by
    rcases h.eq_or_lt with rfl | h
    · rw [e1 le_rfl]; ring
    · exact ite_eq_right h.not_ge
  refine ⟨W, .of_osc ?_ fun x y hx hxy hy => ?_⟩
  · rw [← Icc_union_Icc_eq_Icc h1 h2]
    refine ContinuousOn.union_of_isClosed (h.cont.congr fun x hx => e1 hx.2) ?_ isClosed_Icc
      isClosed_Icc
    exact (((h'.cont.sub continuousOn_const).add continuousOn_const).congr fun x hx => e2 hx.1)
  · rcases le_total y c with hyc | hyc
    · rw [e1 hyc, e1 (hxy.trans hyc)]; exact h.osc hx hxy hyc
    · rcases le_total x c with hxc | hxc
      · rw [e2 hyc, e1 hxc]
        have k1 := h.osc hx hxc le_rfl
        have k2 := h'.osc le_rfl hyc hy
        have := abs_sub_le (f y) (f c) (f x)
        linarith
      · rw [e2 hyc, e2 hxc]
        have := h'.osc hxc hxy hy
        linarith

/-- **The variation is controlled** in a compact part of `D`. -/
theorem Parts.exists_var (h : Parts f D Z) (hc : ContinuousOn f D) : ∀ (N : ℕ) (A B : ℝ), A < B →
    Icc A B ⊆ D → (Z.filter (· ∈ Ioo A B)).card ≤ N → ∃ w, Var f w A B := by
  intro N
  induction N with
  | zero =>
    intro A B hAB hI hN
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hN
    rcases h.strict hc hAB hI fun z hz => hN hz with k | k
    · refine ⟨f, .of_osc (hc.mono hI) fun x y hx hxy hy => (abs_of_nonneg ?_).le⟩
      exact sub_nonneg.2 (k.monotoneOn ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy)
    · refine ⟨fun x => -f x, .of_osc (hc.mono hI).neg fun x y hx hxy hy => ?_⟩
      have := k.antitoneOn ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy
      rw [abs_of_nonpos (sub_nonpos.2 this)]; linarith
  | succ N ih =>
    intro A B hAB hI hN
    by_cases hz : ∃ z ∈ Z, z ∈ Ioo A B
    · obtain ⟨z, hz, hz'⟩ := hz
      have less {A' B' : ℝ} (hA : A ≤ A') (hB : B' ≤ B) (hn : z ∉ Ioo A' B') :
          (Z.filter (· ∈ Ioo A' B')).card ≤ N := by
        refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ?_) hN)
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun e => ?_⟩
        · simp only [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, Ioo_subset_Ioo hA hB hx.2⟩
        · have : z ∈ Z.filter (· ∈ Ioo A' B') := by rw [e]; simp [hz, hz'.1, hz'.2]
          exact hn (Finset.mem_filter.1 this).2
      obtain ⟨w, hw⟩ := ih A z hz'.1 ((Icc_subset_Icc le_rfl hz'.2.le).trans hI)
        (less le_rfl hz'.2.le (by simp))
      obtain ⟨w', hw'⟩ := ih z B hz'.2 ((Icc_subset_Icc hz'.1.le le_rfl).trans hI)
        (less hz'.1.le le_rfl (by simp))
      exact hw.glue hw' hz'.1.le hz'.2.le
    · push Not at hz
      refine ih A B hAB hI (le_of_eq_of_le (Finset.card_eq_zero.2 ?_) (Nat.zero_le _))
      exact Finset.filter_eq_empty_iff.2 fun x hx => hz x hx

end OneCount

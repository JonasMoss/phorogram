module

public import FreeCuts.NotchList

/-!
# A cut at the end of a flat costs nothing

Lemma 2 of `oracle/notes/notched-density.md`. Beside the end `e` of a flat there is a dip (`f = 0`)
and beyond it a ramp (`f ≥ 1`). If the empirical law is close to the true one at `e` (`Good`),
then cuts at both ends of the dip do not increase the loss.
-/

open MeasureTheory Set Filter
open scoped Classical Topology
noncomputable section
@[expose] public section
namespace FreeCuts.Notch

variable {n : ℕ} {X U : Fin n → ℝ} {f F : ℝ → ℝ} {p q : Knot} {s u v : List Knot}

/-! ## The inequality between numbers -/

/-- A bin that begins or ends inside the dip: its empty part can be cut off. -/
theorem core_one {r h A P : ℝ} (hr : 0 < r) (hrh : r ≤ h) (hA : 0 ≤ A) (hAP : A ≤ 2 * P) :
    A ^ 2 / r - 2 * (A / r) * P ≤ A ^ 2 / h - 2 * (A / h) * P := by
  have h0 : 0 < h := hr.trans_le hrh
  have e : ∀ t : ℝ, A ^ 2 / t - 2 * (A / t) * P = -(A * (2 * P - A) / t) := fun t => by ring
  rw [e, e, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (mul_nonneg hA (by linarith)) hr hrh

/-- A bin over the whole dip. Index 1 is the ramp side, index 2 is the side of the flat. `A` are
frequencies, `P` are probabilities, `l`, `v`, `r` are the lengths of the three parts. -/
theorem core_two {l v r A₁ A₂ P₁ P₂ δ T : ℝ} (hl : 0 < l) (hr : 0 < r) (hδ : 0 < δ) (hv : δ ≤ v)
    (h1 : l + v + r ≤ 1) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (hT : T ≤ δ ^ 3 / 4096) (e₁ : A₁ ≤ 3 / 2 * P₁) (e₂ : A₂ ≤ 3 / 2 * P₂)
    (d₁ : (A₁ - P₁) ^ 2 ≤ T * l) (d₂ : (A₂ - P₂) ^ 2 ≤ T * r)
    (r₁ : l ≤ P₁ ∨ δ / 16 < P₁) (r₂ : r / 2 ≤ P₂ ∨ δ / 16 < P₂) :
    (A₁ ^ 2 / l - 2 * (A₁ / l) * P₁) + (A₂ ^ 2 / r - 2 * (A₂ / r) * P₂) ≤
      (A₁ + A₂) ^ 2 / (l + v + r) - 2 * ((A₁ + A₂) / (l + v + r)) * (P₁ + P₂) := by
  have hv0 : 0 < v := hδ.trans_le hv
  obtain ⟨h, hh⟩ : ∃ h, h = l + v + r := ⟨_, rfl⟩
  have h0 : 0 < h := by rw [hh]; positivity
  rw [← hh] at h1 ⊢
  rcases le_or_gt (P₁ + P₂) (δ / 16) with hP | hP
  · have r₁' : l ≤ P₁ := r₁.resolve_right (by linarith)
    have r₂' : r / 2 ≤ P₂ := r₂.resolve_right (by linarith)
    have b1 : A₁ ^ 2 / l - 2 * (A₁ / l) * P₁ ≤ -(A₁ / 4) := by
      have : A₁ ^ 2 / l - 2 * (A₁ / l) * P₁ = A₁ * (A₁ - 2 * P₁) / l := by ring
      rw [this, div_le_iff₀ hl]
      nlinarith
    have b2 : A₂ ^ 2 / r - 2 * (A₂ / r) * P₂ ≤ -(A₂ / 4) := by
      have : A₂ ^ 2 / r - 2 * (A₂ / r) * P₂ = A₂ * (A₂ - 2 * P₂) / r := by ring
      rw [this, div_le_iff₀ hr]
      nlinarith
    have b3 : -((A₁ + A₂) / 4) ≤ (A₁ + A₂) ^ 2 / h - 2 * ((A₁ + A₂) / h) * (P₁ + P₂) := by
      have : (A₁ + A₂) ^ 2 / h - 2 * ((A₁ + A₂) / h) * (P₁ + P₂) =
        (A₁ + A₂) * ((A₁ + A₂) - 2 * (P₁ + P₂)) / h := by ring
      rw [this, le_div_iff₀ h0]
      have h8 : 2 * (P₁ + P₂) ≤ h / 4 := by linarith
      nlinarith [mul_nonneg (add_nonneg hA₁ hA₂) (sub_nonneg.2 h8), sq_nonneg (A₁ + A₂)]
    linarith
  · have T0 : 0 ≤ T := by
      by_contra hc
      nlinarith [sq_nonneg (A₁ - P₁)]
    have δ1 : δ ≤ 1 := by linarith
    have hT' : T ≤ (δ / 64) ^ 2 := by nlinarith [sq_nonneg δ]
    have w₁ : P₁ - δ / 64 ≤ A₁ := by
      have : |A₁ - P₁| ≤ δ / 64 := abs_le_of_sq_le_sq (by nlinarith) (by positivity)
      linarith [(abs_le.1 this).1]
    have w₂ : P₂ - δ / 64 ≤ A₂ := by
      have : |A₂ - P₂| ≤ δ / 64 := abs_le_of_sq_le_sq (by nlinarith) (by positivity)
      linarith [(abs_le.1 this).1]
    obtain ⟨H, hH⟩ : ∃ H, H = (A₁ + A₂) / h := ⟨_, rfl⟩
    have hH1 : δ / 32 ≤ H := by
      rw [hH, le_div_iff₀ h0]
      nlinarith
    have hvH : 2 * T ≤ v * H ^ 2 := by
      have a1 : (δ / 32) ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ (by positivity) hH1 2
      have a2 : δ * (δ / 32) ^ 2 ≤ v * H ^ 2 := mul_le_mul hv a1 (by positivity) hv0.le
      have a3 : δ * (δ / 32) ^ 2 = 4 * (δ ^ 3 / 4096) := by ring
      linarith
    have part : ∀ {t A P : ℝ}, 0 < t → (A - P) ^ 2 ≤ T * t →
        A ^ 2 / t - 2 * (A / t) * P ≤ T + (t * H ^ 2 - 2 * H * P) := by
      intro t A P ht hd
      have a1 : A ^ 2 / t - 2 * (A / t) * P = ((A - P) ^ 2 - P ^ 2) / t := by ring
      rw [a1, div_le_iff₀ ht]
      nlinarith [sq_nonneg (t * H - P)]
    have p1 := part hl d₁
    have p2 := part hr d₂
    have e : (A₁ + A₂) ^ 2 / h - 2 * ((A₁ + A₂) / h) * (P₁ + P₂) =
        h * H ^ 2 - 2 * H * (P₁ + P₂) := by rw [hH]; field_simp
    rw [e, hh]
    nlinarith

/-! ## `Good` for a knot, whether or not an observation at the knot is counted -/

theorem sq_between {a b c P t : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : (a - P) ^ 2 ≤ t)
    (h4 : (c - P) ^ 2 ≤ t) : (b - P) ^ 2 ≤ t := by
  rcases le_total P b with h | h <;> nlinarith

/-- A quadratic bound at all smaller scales passes to the limit. -/
theorem limit_bound {b τ t : ℝ} (ht : 0 < t) {g : ℝ → ℝ}
    (h : ∀ x, 0 < x → x < t → (g x - x) ^ 2 ≤ τ * x) (hg : ∀ᶠ x in 𝓝[<] t, g x = b) :
    (b - t) ^ 2 ≤ τ * t := by
  have h1 : Tendsto (fun x => (b - x) ^ 2) (𝓝[<] t) (𝓝 ((b - t) ^ 2)) :=
    ((continuous_const.sub continuous_id).pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun x => τ * x) (𝓝[<] t) (𝓝 (τ * t)) :=
    (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [hg, Ioo_mem_nhdsLT ht] with x hx hx'
  rw [← hx]; exact h x hx'.1 hx'.2

theorem Good.right {τ a t : ℝ} (hG : Good τ U a) (hn : 0 < n) (ht : 0 < t) (h1 : a + t ≤ 1)
    {c : ℕ} (hc : (Finset.univ.filter fun i => U i ∈ Ico a (a + t)).card ≤ c)
    (hc' : c ≤ cnt U a (a + t)) :
    (c : ℝ) / n ≤ 3 / 2 * t ∧ ((c : ℝ) / n - t) ^ 2 ≤ τ * t := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc2 : (c : ℝ) ≤ cnt U a (a + t) := by exact_mod_cast hc'
  have hc1 : ((Finset.univ.filter fun i => U i ∈ Ico a (a + t)).card : ℝ) ≤ c := by
    exact_mod_cast hc
  obtain ⟨g1, g2⟩ := (hG t ht).1 h1
  refine ⟨by rw [div_le_iff₀ n0]; nlinarith, ?_⟩
  refine sq_between (div_le_div_of_nonneg_right hc1 n0.le) (div_le_div_of_nonneg_right hc2 n0.le)
    ?_ g2
  refine limit_bound (g := fun x => (cnt U a (a + x) : ℝ) / n) ht
    (fun x hx hx' => ((hG x hx).1 (by linarith)).2) ?_
  have : ∀ i, ∀ᶠ x in 𝓝[<] t, (U i ∈ Icc a (a + x) ↔ U i ∈ Ico a (a + t)) := by
    intro i
    rcases lt_or_ge (U i - a) t with h | h
    · filter_upwards [Ioo_mem_nhdsLT h] with x hx
      simp only [mem_Icc, mem_Ico]
      exact ⟨fun h => ⟨h.1, by linarith [hx.2]⟩, fun h => ⟨h.1, by linarith [hx.1]⟩⟩
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx : x < t := hx
      simp only [mem_Icc, mem_Ico]
      exact ⟨fun h => by linarith [h.2], fun h => by linarith [h.2]⟩
  filter_upwards [eventually_all.2 this] with x hx
  simp only [cnt, hx]

theorem Good.left {τ a t : ℝ} (hG : Good τ U a) (hn : 0 < n) (ht : 0 < t) (h1 : 0 ≤ a - t)
    {c : ℕ} (hc : (Finset.univ.filter fun i => U i ∈ Ioc (a - t) a).card ≤ c)
    (hc' : c ≤ cnt U (a - t) a) :
    (c : ℝ) / n ≤ 3 / 2 * t ∧ ((c : ℝ) / n - t) ^ 2 ≤ τ * t := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc2 : (c : ℝ) ≤ cnt U (a - t) a := by exact_mod_cast hc'
  have hc1 : ((Finset.univ.filter fun i => U i ∈ Ioc (a - t) a).card : ℝ) ≤ c := by
    exact_mod_cast hc
  obtain ⟨g1, g2⟩ := (hG t ht).2 h1
  refine ⟨by rw [div_le_iff₀ n0]; nlinarith, ?_⟩
  refine sq_between (div_le_div_of_nonneg_right hc1 n0.le) (div_le_div_of_nonneg_right hc2 n0.le)
    ?_ g2
  refine limit_bound (g := fun x => (cnt U (a - x) a : ℝ) / n) ht
    (fun x hx hx' => ((hG x hx).2 (by linarith)).2) ?_
  have : ∀ i, ∀ᶠ x in 𝓝[<] t, (U i ∈ Icc (a - x) a ↔ U i ∈ Ioc (a - t) a) := by
    intro i
    rcases lt_or_ge (a - U i) t with h | h
    · filter_upwards [Ioo_mem_nhdsLT h] with x hx
      simp only [mem_Icc, mem_Ioc]
      exact ⟨fun h => ⟨by linarith [hx.2], h.2⟩, fun h => ⟨by linarith [hx.1], h.2⟩⟩
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx : x < t := hx
      simp only [mem_Icc, mem_Ioc]
      exact ⟨fun h => by linarith [h.1], fun h => by linarith [h.1]⟩
  filter_upwards [eventually_all.2 this] with x hx
  simp only [cnt, hx]

/-! ## From the sample `X` to `U = F(X)` -/

/-- What is needed of a distribution function on [0,1] with a density of at most 3. -/
structure Reg (f F : ℝ → ℝ) : Prop where
  int : ∀ x y, ∫ t in x..y, f t = F y - F x
  mono : ∀ x y, x ≤ y → F x ≤ F y
  lip : ∀ x y, x ≤ y → F y - F x ≤ 3 * (y - x)
  zero : F 0 = 0
  one : F 1 = 1

/-- The place `e` is fixed by `F`, no observation is there, and `F` keeps the order at `e`. -/
structure Fixed (F : ℝ → ℝ) (X : Fin n → ℝ) (e : ℝ) : Prop where
  eq : F e = e
  ne : ∀ i, X i ≠ e
  lt : ∀ i, X i < e → F (X i) < e
  gt : ∀ i, e < X i → e < F (X i)

theorem right_count {τ e : ℝ} (hF : Reg f F) (he : Fixed F X e) (hn : 0 < n)
    (hG : Good τ (fun i => F (X i)) e) (hq : e < q.1) (hq1 : q.1 ≤ 1) (hP : 0 < F q.1 - e)
    (hc : below X q.1 ≤ q.2 ∧ q.2 ≤ upto X q.1) :
    0 ≤ ((q.2 : ℝ) - below X e) / n ∧ ((q.2 : ℝ) - below X e) / n ≤ 3 / 2 * (F q.1 - e) ∧
      (((q.2 : ℝ) - below X e) / n - (F q.1 - e)) ^ 2 ≤ τ * (F q.1 - e) := by
  have hle : below X e ≤ q.2 := (below_mono X hq.le).trans hc.1
  have a1 : (Finset.univ.filter fun i => F (X i) ∈ Ico e (e + (F q.1 - e))).card + below X e ≤
      below X q.1 := by
    unfold below
    rw [← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card fun i => ?_
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_Ico]
      rintro (h | h)
      · by_contra hc; linarith [hF.mono _ _ (not_lt.1 hc)]
      · exact h.trans hq
    · rw [Finset.disjoint_left]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_Ico]
      intro i h h'; linarith [he.lt i h']
  have a2 : upto X q.1 ≤ cnt (fun i => F (X i)) e (e + (F q.1 - e)) + below X e := by
    unfold upto below cnt
    refine (Finset.card_le_card fun i => ?_).trans (Finset.card_union_le _ _)
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_Icc]
    intro h
    rcases lt_or_gt_of_ne (he.ne i) with h' | h'
    · exact .inr h'
    · exact .inl ⟨(he.gt i h').le, by linarith [hF.mono _ _ h]⟩
  have := Good.right hG hn hP (by linarith [hF.mono _ _ hq1, hF.one])
    (c := q.2 - below X e) (by omega) (by omega)
  rw [Nat.cast_sub hle] at this
  exact ⟨div_nonneg (sub_nonneg.2 (by exact_mod_cast hle)) (Nat.cast_nonneg n), this⟩

theorem left_count {τ e : ℝ} (hF : Reg f F) (he : Fixed F X e) (hn : 0 < n)
    (hG : Good τ (fun i => F (X i)) e) (hp : p.1 < e) (hp0 : 0 ≤ p.1) (hP : 0 < e - F p.1)
    (hc : below X p.1 ≤ p.2 ∧ p.2 ≤ upto X p.1) :
    0 ≤ ((below X e : ℝ) - p.2) / n ∧ ((below X e : ℝ) - p.2) / n ≤ 3 / 2 * (e - F p.1) ∧
      (((below X e : ℝ) - p.2) / n - (e - F p.1)) ^ 2 ≤ τ * (e - F p.1) := by
  have hle : p.2 ≤ below X e := hc.2.trans (upto_le_below X hp)
  have a1 : (Finset.univ.filter fun i => F (X i) ∈ Ioc (e - (e - F p.1)) e).card + upto X p.1 ≤
      below X e := by
    unfold below upto
    rw [← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card fun i => ?_
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_Ioc]
      rintro (h | h)
      · refine lt_of_le_of_ne ?_ (he.ne i)
        by_contra hc; linarith [he.gt i (not_le.1 hc)]
      · exact h.trans_lt hp
    · rw [Finset.disjoint_left]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_Ioc]
      intro i h h'; linarith [hF.mono _ _ h']
  have a2 : below X e ≤ cnt (fun i => F (X i)) (e - (e - F p.1)) e + below X p.1 := by
    unfold below cnt
    refine (Finset.card_le_card fun i => ?_).trans (Finset.card_union_le _ _)
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_Icc]
    intro h
    rcases lt_or_ge (X i) p.1 with h' | h'
    · exact .inr h'
    · exact .inl ⟨by linarith [hF.mono _ _ h'], (he.lt i h).le⟩
  have := Good.left hG hn hP (by linarith [hF.mono _ _ hp0, hF.zero])
    (c := below X e - p.2) (by omega) (by omega)
  rw [Nat.cast_sub hle] at this
  exact ⟨div_nonneg (sub_nonneg.2 (by exact_mod_cast hle)) (Nat.cast_nonneg n), this⟩

theorem binLoss_form (hF : Reg f F) (hn : 0 < n) (h : p.1 < q.1) :
    binLoss f n p q = (((q.2 : ℝ) - p.2) / n) ^ 2 / (q.1 - p.1) -
      2 * (((q.2 : ℝ) - p.2) / n / (q.1 - p.1)) * (F q.1 - F p.1) := by
  have : 0 < q.1 - p.1 := sub_pos.2 h
  rw [binLoss, height, hF.int]; field_simp

end FreeCuts.Notch

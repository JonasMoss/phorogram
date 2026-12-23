module

public import PhiFinite.RunCount

/-! # Isolated clusters with at least two knots are rare

Part D of stage 5 in `oracle/notes/phi-law-finite.md`: Lemma 8(c), from Lemma 9 and the count of
twins. The statements of the parts A and B are hypotheses here. -/

open MeasureTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {c : ℕ → ℕ → ℝ} {δ e ρ d σ Y : ℝ} {b : ℕ → ℝ} {g : ℕ → ℝ} {P : Finset ℕ}

/-- The first knot determines the cluster. -/
theorem Isolated.fst_eq {p q q' : ℕ} (h : Isolated δ ρ d P p q) (h' : Isolated δ ρ d P p q') :
    q = q' := by
  have key {q q' : ℕ} (h : Isolated δ ρ d P p q) (h' : Isolated δ ρ d P p q') : q' ≤ q := by
    obtain ⟨h1, -, -, i, j, -, h3, -, h5⟩ := h
    obtain ⟨-, -, h2', i', j', -, h3', -⟩ := h'
    by_contra! hlt
    have h6 : j ≤ q' := (h3.2.2.2 q' h3'.1).resolve_left (by omega)
    exact absurd (h2' q j h3 h1 h6) (not_lt.2 h5)
  exact le_antisymm (key h' h) (key h h')

/-- The last knot determines the cluster. -/
theorem Isolated.snd_eq {p p' q : ℕ} (h : Isolated δ ρ d P p q) (h' : Isolated δ ρ d P p' q) :
    p = p' := by
  have key {p p' : ℕ} (h : Isolated δ ρ d P p q) (h' : Isolated δ ρ d P p' q) : p ≤ p' := by
    obtain ⟨h1, -, -, i, j, h3, -, h5, -⟩ := h
    obtain ⟨-, -, h2', i', j', h3', -⟩ := h'
    by_contra! hlt
    have h6 : p' ≤ i := (h3.2.2.2 p' h3'.2.1).resolve_right (by omega)
    exact absurd (h2' i p h3 h6 h1) (not_lt.2 h5)
  exact le_antisymm (key h h') (key h' h)

/-- A bin of length at least ρ that is steep or longer than Y is dear. -/
theorem outer_cost (hδ : 0 < δ) (he : 0 < e) (hρ1 : ρ ≤ 1) (hY : 12 ≤ Y) (hb : Site b) (g : ℕ → ℝ)
    {i j : ℕ} (hij : i < j) (hL : ρ ≤ δ * ((j:ℝ) - i))
    (h : Y < δ * ((j:ℝ) - i) ∨ Y * √δ < |MeshExcess.slope g i j|) :
    ρ * Y^2 ≤ finCost δ e b g i j := by
  rcases h with h | h
  · have hn := len_pos hij
    have h1 : ρ*Y^2 ≤ (δ * ((j:ℝ) - i))^3/12 := by
      calc ρ*Y^2 ≤ 1*Y^2 := by gcongr
        _ ≤ Y^3/12 := by nlinarith [sq_nonneg Y]
        _ ≤ _ := by gcongr
    have h2 := base_real hδ g hij
    have h3 : 0 ≤ (√δ * (psum g j - psum g i))^2 / (δ * ((j:ℝ) - i)) := by positivity
    have f1 := flagF_nonneg g i
    have f2 := flagF_nonneg g j
    have f3 := hb.1 j
    have h4 : 0 ≤ e/((j:ℝ) - i) := by positivity
    have h5 : 0 ≤ √e*(δ*√δ)*((j:ℝ) - i)*(flagF g i + flagF g j) := by positivity
    unfold finCost; linarith
  · exact steep_cost hδ he (by linarith) hb g hij hL h

open scoped Classical in
/-- The clusters of one path: flat ones, those with a dear outer bin, and the others, of which the
first knots are the set A. -/
theorem pair_split (hδ : 0 < δ) (he : 0 < e) (hρ1 : ρ ≤ 1) (hY : 12 ≤ Y)
    (hb : Site b) {M : ℕ} {d₀ : ℝ} (hd : d ≤ d₀) :
    ∃ A : Finset ℕ, pairCount δ ρ d (pts (finCost δ e b g) M) ≤
        flatCount δ ρ d₀ σ g (pts (finCost δ e b g) M) +
          2 * (dear (finCost δ e b g) (ρ*Y^2) M).card + A.card ∧
      (∀ p ∈ A, ∀ p' ∈ A, p < p' → ρ ≤ δ * ((p':ℝ) - p)) ∧
      ∀ p ∈ A, ∃ i q j, Next (pts (finCost δ e b g) M) i p ∧
        Next (pts (finCost δ e b g) M) q j ∧ p < q ∧ δ * ((q:ℝ) - p) ≤ d ∧
        ρ ≤ δ * ((p:ℝ) - i) ∧ δ * ((p:ℝ) - i) ≤ Y ∧ ρ ≤ δ * ((j:ℝ) - q) ∧ δ * ((j:ℝ) - q) ≤ Y ∧
        |MeshExcess.slope g i p| ≤ Y * √δ ∧ |MeshExcess.slope g q j| ≤ Y * √δ ∧
        σ * √δ ≤ |MeshExcess.slope g q j - MeshExcess.slope g i p| := by
  set c := finCost δ e b g with hc
  set P := pts c M with hP
  set Q := (P ×ˢ P).filter fun x : ℕ × ℕ => x.1 < x.2 ∧ Isolated δ ρ d P x.1 x.2 with hQ
  have hQ' (x) (hx : x ∈ Q) : x.1 < x.2 ∧ Isolated δ ρ d P x.1 x.2 := (Finset.mem_filter.1 hx).2
  let L (x : ℕ × ℕ) : Prop := ∃ i, Next P i x.1 ∧ ρ*Y^2 ≤ c i x.1
  let R (x : ℕ × ℕ) : Prop := ∃ j, Next P x.2 j ∧ ρ*Y^2 ≤ c x.2 j
  let F (x : ℕ × ℕ) : Prop := FlatCluster δ ρ d₀ σ g P x.1 x.2
  set A := (Q.filter fun x => ¬ F x ∧ ¬ L x ∧ ¬ R x).image Prod.fst with hA
  have inj1 : Set.InjOn Prod.fst (Q : Set (ℕ × ℕ)) := by
    rintro ⟨p, q⟩ hx ⟨p', q'⟩ hx' (rfl : p = p')
    exact Prod.ext rfl ((hQ' _ hx).2.fst_eq (hQ' _ hx').2)
  have hF : (Q.filter F).card ≤ flatCount δ ρ d₀ σ g P := by
    refine Finset.card_le_card fun x hx => ?_
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨(Finset.mem_filter.1 hx.1).1, hx.2⟩
  have hL : (Q.filter L).card ≤ (dear c (ρ*Y^2) M).card := by
    refine Finset.card_le_card_of_injOn Prod.fst (fun x hx => ?_) fun x hx y hy =>
      inj1 (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hy).1
    obtain ⟨-, i, h1, h2⟩ := Finset.mem_filter.1 hx
    have h3 := next_prev h1
    refine Finset.mem_filter.2 ⟨h1.2.1, by have := h1.2.2.1; omega, ?_⟩
    rwa [← h3]
  have hR : (Q.filter R).card ≤ (dear c (ρ*Y^2) M).card := by
    have h0 : ∀ x ∈ Q.filter R, ∃ j, Next P x.2 j ∧ ρ*Y^2 ≤ c x.2 j :=
      fun x hx => (Finset.mem_filter.1 hx).2
    choose! f hf using h0
    refine Finset.card_le_card_of_injOn f (fun x hx => ?_) fun x hx y hy hxy => ?_
    · obtain ⟨h1, h2⟩ := hf x hx
      have h3 := next_prev h1
      refine Finset.mem_filter.2 ⟨h1.2.1, by have := h1.2.2.1; omega, ?_⟩
      rwa [← h3]
    · have h1 := (hf x hx).1
      have h2 := (hf y hy).1
      rw [hxy] at h1
      have h3 := h1.left_eq h2
      have h4 := (hQ' x (Finset.mem_filter.1 hx).1).2
      have h5 := (hQ' y (Finset.mem_filter.1 hy).1).2
      rw [← h3] at h5
      exact Prod.ext (h4.snd_eq h5) h3
  have hAc : A.card = (Q.filter fun x => ¬ F x ∧ ¬ L x ∧ ¬ R x).card :=
    Finset.card_image_of_injOn (inj1.mono fun x hx => (Finset.mem_filter.1 hx).1)
  refine ⟨A, ?_, ?_, ?_⟩
  · have h1 : Q ⊆ (Q.filter F ∪ (Q.filter L ∪ Q.filter R)) ∪
        Q.filter fun x => ¬ F x ∧ ¬ L x ∧ ¬ R x := fun x hx => by
      simp only [Finset.mem_union, Finset.mem_filter, hx, true_and]
      by_cases h1 : F x
      · exact .inl (.inl h1)
      by_cases h2 : L x
      · exact .inl (.inr (.inl h2))
      by_cases h3 : R x
      · exact .inl (.inr (.inr h3))
      exact .inr ⟨h1, h2, h3⟩
    have h2 := Finset.card_le_card h1
    have h3 := Finset.card_union_le (Q.filter F ∪ (Q.filter L ∪ Q.filter R))
      (Q.filter fun x => ¬ F x ∧ ¬ L x ∧ ¬ R x)
    have h4 := Finset.card_union_le (Q.filter F) (Q.filter L ∪ Q.filter R)
    have h5 := Finset.card_union_le (Q.filter L) (Q.filter R)
    change Q.card ≤ _
    omega
  · intro p hp p' hp' hpp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hp'
    have h1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1
    obtain ⟨-, -, -, -, i, j, h2, -, h3, -⟩ := hQ' y (Finset.mem_filter.1 hy).1
    have h4 : x.1 ≤ i := (h2.2.2.2 x.1 (Finset.mem_product.1 h1).1).resolve_right (by omega)
    have h5 : (x.1:ℝ) ≤ i := by exact_mod_cast h4
    exact h3.trans (by gcongr)
  · intro p hp
    obtain ⟨⟨p, q⟩, hx, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨hx, h1, h2, h3⟩ := Finset.mem_filter.1 hx
    obtain ⟨hpq, h4, h5, h6, i, j, h7, h8, h9, h10⟩ := hQ' _ hx
    have k1 : ¬ (Y < δ * ((p:ℝ) - i) ∨ Y * √δ < |MeshExcess.slope g i p|) := fun h =>
      h2 ⟨i, h7, outer_cost hδ he hρ1 hY hb g h7.2.2.1 h9 h⟩
    have k2 : ¬ (Y < δ * ((j:ℝ) - q) ∨ Y * √δ < |MeshExcess.slope g q j|) := fun h =>
      h3 ⟨j, h8, outer_cost hδ he hρ1 hY hb g h8.2.2.1 h10 h⟩
    push Not at k1 k2
    refine ⟨i, q, j, h7, h8, hpq, h5, h9, k1.1, h10, k2.1, k1.2, k2.2, ?_⟩
    by_contra! h
    exact h1 ⟨h4, h5.trans hd, h6, i, j, h7, h8, h9, h10, h.le⟩

/-- **Clusters with at least two knots are rare.** Lemma 8(c). -/
theorem clusters_rare_of (hT : TwinRare) (hC : CalmRare) (hTC : TwinOfCluster)
    (hB : BinGeRight) : ∀ e ρ ε : ℝ, 0 < e → e ≤ 1 → 0 < ρ → ρ ≤ 1 → 0 < ε →
    ∃ d δ₀ : ℝ, 0 < d ∧ 0 < δ₀ ∧ ∀ (δ : ℝ) (M : ℕ) (S : Set ℕ), 0 < δ → δ ≤ δ₀ → Even M →
      1 ≤ δ * M → (∀ k ∈ S, Odd k) →
        ∫⁻ g, (pairCount δ ρ d (pts (finCost δ e (wall δ e S M g) g) M) : ℝ≥0∞) ∂gaussLaw ≤
          ENNReal.ofReal (ε * (δ * M)) := by
  intro e ρ ε he he1 hρ hρ1 hε
  obtain ⟨d₀, σ, δ₁, hd₀, hσ, hδ₁, hflat⟩ :=
    flat_clusters_rare e ρ (ε/4) he he1 hρ hρ1 (by positivity)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 12 + 32/(ρ*ε) := ⟨_, rfl⟩
  have hq : 0 < 32/(ρ*ε) := by positivity
  have hY12 : 12 ≤ Y := by linarith
  have hY0 : 0 < Y := by linarith
  have hκ : 0 < ρ*Y^2 := by positivity
  have hκ1 : 8/(ρ*Y^2) ≤ ε/4 := by
    have h1 : 32/(ρ*ε) ≤ Y^2 := by nlinarith
    rw [div_le_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ hκ]; linarith
  obtain ⟨K, w, s, d₁, δ₂, hK, hw, hs, hd₁, hδ₂, htw⟩ := hTC e Y σ ρ he he1 hY0 hσ hρ
  have hc : 0 < √e/(2*Y) := by have := Real.sqrt_pos.2 he; positivity
  obtain ⟨d₂, δ₃, hd₂, hδ₃, hmark⟩ := mark_count hT hC hK hw hc hs (η := ε*ρ/48) (by positivity)
  obtain ⟨d, hd, hdl⟩ := small_all [d₀, d₁, d₂] (by simp [hd₀, hd₁, hd₂])
  obtain ⟨δ₀, hδ₀, hδl⟩ := small_all [δ₁, δ₂, δ₃, 1/8] (by simp [hδ₁, hδ₂, hδ₃])
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hdl hδl
  refine ⟨d, δ₀, hd, hδ₀, fun δ M S hδ hδ' hM hl hS => ?_⟩
  obtain ⟨G, hG, hG1, hG2⟩ := hmark δ ρ M hδ (hδ'.trans hδl.2.2.1) hρ hρ1 hl
  have hsite (g : ℕ → ℝ) : Site (wall δ e S M g) := wall_site hδ he hS M g
  have hopt : Measurable fun g => opt (finCost δ e (wall δ e S M g) g) M :=
    opt_measurable (finCost_measurable δ e (wall_measurable δ e S M)) M
  have h1 (g : ℕ → ℝ) : (pairCount δ ρ d (pts (finCost δ e (wall δ e S M g) g) M) : ℝ≥0∞) ≤
      (flatCount δ ρ d₀ σ g (pts (finCost δ e (wall δ e S M g) g) M) : ℝ≥0∞) +
        ENNReal.ofReal (2/(ρ*Y^2)) *
          ENNReal.ofReal (opt (finCost δ e (wall δ e S M g) g) M) + G g := by
    obtain ⟨A, hA1, hA2, hA3⟩ := pair_split (g := g) (M := M) (σ := σ) hδ he hρ1 hY12
      (hsite g) hdl.1
    set c := finCost δ e (wall δ e S M g) g
    have h2 := dear_card (c := c) hκ.le (m := M)
      fun i j h _ => finCost_nonneg hδ he ((hsite g).1 j) g h
    have h3 : (A.card : ℝ≥0∞) ≤ G g := by
      refine hG2 g A (fun p hp => ?_) hA2 fun p hp => ?_
      · obtain ⟨i, q, j, h1, -⟩ := hA3 p hp
        exact pts_le h1.2.1
      · obtain ⟨i, q, j, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩ := hA3 p hp
        refine or_iff_not_imp_left.2 fun hcalm => ⟨p, q, le_rfl, by simp, ?_, k4.trans hdl.2.2, ?_⟩
        · obtain ⟨j', h5, h6⟩ := exists_right k1.2.1 k2.1 k3
          have h7 := hB hδ he he1 (hsite g) g k1 h6 k6
          have h8 : (j':ℝ) ≤ q := by exact_mod_cast h5
          exact h7.trans (by gcongr)
        · exact htw δ M _ g i p q j hδ (hδ'.trans hδl.2.1) (hsite g) k1 k2 k3 (k4.trans hdl.2.1)
            k5 k6 k7 k8 k9 k10 k11 (not_not.1 hcalm)
    calc _ ≤ ((flatCount δ ρ d₀ σ g (pts c M) + 2 * (dear c (ρ*Y^2) M).card + A.card : ℕ) :
          ℝ≥0∞) := by exact_mod_cast hA1
      _ = (flatCount δ ρ d₀ σ g (pts c M) : ℝ≥0∞) +
          ENNReal.ofReal (2 * (dear c (ρ*Y^2) M).card) + A.card := by
          rw [Nat.cast_add, Nat.cast_add, ← ENNReal.ofReal_natCast (2 * _)]; push_cast; rfl
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine add_le_add (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)) h3
          rw [div_mul_eq_mul_div, le_div_iff₀ hκ]; linarith
  have h2 := mean_price hδ (hδ'.trans hδl.2.2.2) he he1 hM hl (b := fun g => wall δ e S M g) hsite
  have h3 := hflat δ M S hδ (hδ'.trans hδl.1) hM hl hS
  have h4 : 0 < δ*(M:ℝ) := by linarith
  calc _ ≤ ∫⁻ g, ((flatCount δ ρ d₀ σ g (pts (finCost δ e (wall δ e S M g) g) M) : ℝ≥0∞) +
        ENNReal.ofReal (2/(ρ*Y^2)) *
          ENNReal.ofReal (opt (finCost δ e (wall δ e S M g) g) M) + G g) ∂gaussLaw :=
        lintegral_mono h1
    _ = ∫⁻ g, (flatCount δ ρ d₀ σ g (pts (finCost δ e (wall δ e S M g) g) M) : ℝ≥0∞) ∂gaussLaw +
        ENNReal.ofReal (2/(ρ*Y^2)) *
          ∫⁻ g, ENNReal.ofReal (opt (finCost δ e (wall δ e S M g) g) M) ∂gaussLaw +
        ∫⁻ g, G g ∂gaussLaw := by
        rw [lintegral_add_right _ hG, lintegral_add_right _ (hopt.ennreal_ofReal.const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (ε/4*(δ*M)) + ENNReal.ofReal (2/(ρ*Y^2)) * ENNReal.ofReal (4*(δ*M)) +
        ENNReal.ofReal (12*(ε*ρ/48)/ρ*(δ*M)) := by gcongr
    _ = ENNReal.ofReal (ε/4*(δ*M) + 8/(ρ*Y^2)*(δ*M) + ε/4*(δ*M)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; field_simp; ring
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [mul_le_mul_of_nonneg_right hκ1 h4.le, mul_pos hε h4]

end OracleCount.PhiFinite

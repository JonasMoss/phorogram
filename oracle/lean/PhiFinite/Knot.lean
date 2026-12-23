module

public import PhiFinite.Defs

/-! # Shape at a knot of the optimal chain

Stage 3 of `oracle/notes/phi-law-finite.md`, section 10, for every path. The costs are `finCost`.

* `flag_left`: an odd point has the flag of its left neighbour.
* `knot_shape`: Lemma 1, the bins and the kink at an optimal knot.
* `one_side`: (5.1), the path keeps a distance from the chord of a long bin.
* `pts_cost`: a point of the optimal chain, with the cost of the bin at its left.
* `wall_avoid`: a wall forbids the points of S. -/

open Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e : ℝ} {b : ℕ → ℝ} {g : ℕ → ℝ} {i j k m : ℕ}

/-! ### The cost -/

theorem flagF_nonneg (g : ℕ → ℝ) (k : ℕ) : 0 ≤ flagF g k := by
  unfold flagF; split_ifs <;> norm_num

theorem flagF_le_one (g : ℕ → ℝ) (k : ℕ) : flagF g k ≤ 1 := by
  unfold flagF; split_ifs <;> norm_num

/-- (2.1). -/
theorem flag_left (g : ℕ → ℝ) {k : ℕ} (hk : Odd k) : flagF g (k-1) ≤ flagF g k := by
  by_cases h : (1 ≤ k ∧ 8 < |g (k-1)|) ∨ (Odd k ∧ 2 ≤ k ∧ 8 < |g (k-2)|)
  · rw [flagF.eq_1 g k, ite_eq_left h]; exact flagF_le_one _ _
  · have h1 : ¬((1 ≤ k-1 ∧ 8 < |g (k-1-1)|) ∨ (Odd (k-1) ∧ 2 ≤ k-1 ∧ 8 < |g (k-1-2)|)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
      · exact h (.inr ⟨hk, by omega, h2⟩)
      · obtain ⟨a, ha⟩ := hk
        obtain ⟨c, hc⟩ := h1
        omega
    rw [flagF, ite_eq_right h1]; exact flagF_nonneg _ _

theorem unit_pos (hδ : 0 < δ) : 0 < δ * √δ := mul_pos hδ (Real.sqrt_pos.2 hδ)

theorem finCost_nonneg (hδ : 0 < δ) (he : 0 < e) (hb : 0 ≤ b j) (g : ℕ → ℝ) (h : i < j) :
    0 ≤ finCost δ e b g i j := by
  have h1 := len_pos h
  have h2 := baseCost_nonneg (δ * √δ) g h
  have h3 := flagF_nonneg g i
  have h4 := flagF_nonneg g j
  unfold finCost; positivity

theorem finCost_site (δ e : ℝ) (b : ℕ → ℝ) (g : ℕ → ℝ) (i j : ℕ) :
    finCost δ e b g i j = finCost δ e 0 g i j + b j := by simp [finCost]

/-! ### Optimal knots -/

/-- **Lemma 1.** Here i, p, m are three neighbours in a chain of least cost, for every path. -/
theorem knot_shape {δ e : ℝ} (hδ : 0 < δ) (he : 0 < e) (_he1 : e ≤ 1) {b : ℕ → ℝ} (hb : Site b)
    (g : ℕ → ℝ) {i p m : ℕ} (hm : 0 < m) (hp : p = prev (finCost δ e b g) m) (hp0 : 0 < p)
    (hi : i = prev (finCost δ e b g) p) :
    √e / (2 * (δ * √δ)) ≤ ((p:ℝ) - i) * ((m:ℝ) - p) ∧
    |slope g p m - slope g i p| ≤ 3/2 * (δ * √δ) * ((m:ℝ) - i) ∧
    1 / ((p:ℝ) - i) + 1 / ((m:ℝ) - p) ≤ 2 * (δ * √δ) * ((m:ℝ) - i) / √e := by
  have h := knot_opt (finCost δ e b g) hm (hp ▸ hp0)
  have h1 := prev_lt (finCost δ e b g) hp0
  have h2 := prev_lt (finCost δ e b g) hm
  rw [← hp, ← hi] at h
  rw [← hi] at h1
  rw [← hp] at h2
  have ha := len_pos h1
  have hB := len_pos h2
  have hη := unit_pos hδ
  have hs : 0 < √e := Real.sqrt_pos.2 he
  have hse : √e * √e = e := Real.mul_self_sqrt he.le
  have hbp := hb.1 p
  unfold finCost baseCost at h
  unfold MeshExcess.slope
  set η := δ * √δ
  set w := √e
  have e1 : (m:ℝ) - i = ((p:ℝ) - i) + ((m:ℝ) - p) := by ring
  have e2 : psum g m - psum g i = (psum g p - psum g i) + (psum g m - psum g p) := by ring
  rw [e1, e2] at h
  rw [e1]
  set a := (p:ℝ) - i
  set c := (m:ℝ) - p
  set A := psum g p - psum g i
  set B := psum g m - psum g p
  have f1 := sub_nonneg.2 (flagF_le_one g i)
  have f2 := sub_nonneg.2 (flagF_le_one g m)
  have f3 := flagF_nonneg g p
  have f4 := flagF_nonneg g i
  have f5 := flagF_nonneg g m
  have h3 : a*c * ((B/c - A/a) / (a+c))^2 + e*(3/4 / (a*c)) ≤ η^2 * (a*c) / 4 + w*η := by
    refine knot_core he.le ha hB ?_
    have h4 : 0 ≤ w*η*(c*(1 - flagF g i) + a*(1 - flagF g m) + (a+c)*flagF g p) := by positivity
    linear_combination h + h4 + hbp
  have hac : 0 < a*c := by positivity
  have hq : 0 ≤ a*c * ((B/c - A/a) / (a+c))^2 := by positivity
  have h5 : w ≤ 2*η*(a*c) := by
    by_contra hc
    push Not at hc
    have h6 : e*(3/4) ≤ (η^2 * (a*c) / 4 + w*η) * (a*c) := by
      rw [← div_le_iff₀ hac, mul_div_assoc]; linarith
    have h7 : 0 < η * (a*c) := by positivity
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]; linarith
  · have h6 : ((B/c - A/a) / (a+c))^2 ≤ (3/2*η)^2 := by
      have h7 : a*c * ((B/c - A/a) / (a+c))^2 ≤ a*c * (3/2*η)^2 := by
        have h8 : 0 ≤ e*(3/4 / (a*c)) := by positivity
        have h9 : w*η ≤ 2*η*(a*c)*η := mul_le_mul_of_nonneg_right h5 hη.le
        linarith
      exact le_of_mul_le_mul_left h7 hac
    have h7 := abs_le_of_sq_le_sq h6 (by positivity)
    have h9 : 0 < a + c := by positivity
    rwa [abs_div, abs_of_pos h9, div_le_iff₀ h9] at h7
  · have h6 : 1/a + 1/c = (a+c)/(a*c) := by field_simp; ring
    rw [h6, div_le_div_iff₀ hac hs]
    have h7 : 0 < a + c := by positivity
    calc (a+c)*w ≤ (a+c)*(2*η*(a*c)) := by gcongr
      _ = _ := by ring

/-- The insertion of an even point into the last bin does not help. -/
theorem insert_opt {b : ℕ → ℝ} (hb : Site b) (g : ℕ → ℝ) {i q m : ℕ}
    (hi : i = prev (finCost δ e b g) m) (hiq : i < q) (hqm : q < m) (hq : Even q) :
    finCost δ e 0 g i m ≤ finCost δ e 0 g i q + finCost δ e 0 g q m := by
  have h1 := opt_prev (finCost δ e b g) (m := m) (by omega)
  have h2 := opt_le (finCost δ e b g) hiq
  have h3 := opt_le (finCost δ e b g) hqm
  rw [← hi] at h1
  rw [finCost_site δ e b] at h1 h2 h3
  rw [hb.2 q hq] at h2
  linarith

/-- The numbers in (5.1). U and V are the two parts of the bin, Y is the distance from the chord. -/
theorem one_side_core {U V Y s ρ : ℝ} (hU : 0 < U) (hUV : U ≤ V) (hL : ρ ≤ U + V)
    (hY : 0 ≤ Y) (hs : 0 ≤ s) (h1 : 32*s ≤ ρ*U) (h2 : Y < ρ*U/6) :
    (U+V)*(Y^2/(U*V)) + 2*s^2/U + s*(U+V) < U*V*(U+V)/4 := by
  have hV : 0 < V := hU.trans_le hUV
  set L := U + V
  have hL0 : 0 < L := by positivity
  have hVL : L/2 ≤ V := by simp only [L]; linarith
  have g1 : ρ*U ≤ L*U := by gcongr
  have g2 : Y ≤ L*U/6 := by linarith
  have g3 : s ≤ L*U/32 := by linarith
  have g4 : 0 < L^2*U := by positivity
  have g5 : L*(Y^2/(U*V)) ≤ L^2*U/18 := by
    calc L*(Y^2/(U*V)) ≤ L*((L*U/6)^2/(U*(L/2))) := by gcongr
      _ = _ := by field_simp; norm_num
  have g6 : 2*s^2/U ≤ L^2*U/512 := by
    calc 2*s^2/U ≤ 2*(L*U/32)^2/U := by gcongr
      _ = _ := by field_simp; norm_num
  have g7 : s*L ≤ L^2*U/32 := by
    calc s*L ≤ L*U/32*L := by gcongr
      _ = _ := by ring
  have g8 : L^2*U/8 ≤ U*V*L/4 := by
    calc L^2*U/8 = U*(L/2)*L/4 := by ring
      _ ≤ _ := by gcongr
  linarith

/-- (5.1). A coarse point q in a bin (i, m) of length at least ρ, at distance u from the near end,
has distance at least ρu/6 from the chord, if u is not too small. -/
theorem one_side {δ e ρ : ℝ} (hδ : 0 < δ) (he : 0 < e) (_he1 : e ≤ 1) (_hρ : 0 < ρ) {b : ℕ → ℝ}
    (hb : Site b) (g : ℕ → ℝ) {i q m : ℕ} (hi : i = prev (finCost δ e b g) m) (hiq : i < q)
    (hqm : q < m) (hq : Even q) (hL : ρ ≤ δ * ((m:ℝ) - i)) {u : ℝ}
    (hu : u = δ * min ((q:ℝ) - i) ((m:ℝ) - q)) (hu1 : 32 * √(e * δ) ≤ ρ * u) :
    ρ * u / 6 ≤ √δ * |psum g q - psum g i - ((q:ℝ) - i) * slope g i m| := by
  have h := insert_opt hb g hi hiq hqm hq
  have ha := len_pos hiq
  have hc := len_pos hqm
  have hr : 0 < √δ := Real.sqrt_pos.2 hδ
  have hrδ : √δ^2 = δ := Real.sq_sqrt hδ.le
  have hw : 0 < √e := Real.sqrt_pos.2 he
  have hwe : √e^2 = e := Real.sq_sqrt he.le
  rw [Real.sqrt_mul he.le] at hu1
  unfold finCost baseCost at h
  unfold MeshExcess.slope
  have e1 : (m:ℝ) - i = ((q:ℝ) - i) + ((m:ℝ) - q) := by ring
  have e2 : psum g m - psum g i = (psum g q - psum g i) + (psum g m - psum g q) := by ring
  rw [e1, e2] at h ⊢
  rw [e1] at hL
  simp only [Pi.zero_apply, add_zero] at h
  set a := (q:ℝ) - i
  set c := (m:ℝ) - q
  set A := psum g q - psum g i
  set B := psum g m - psum g q
  set r := √δ
  set w := √e
  have f1 := flagF_nonneg g i
  have f2 := flagF_nonneg g m
  have f3 := sub_nonneg.2 (flagF_le_one g q)
  -- y is the distance from the chord
  obtain ⟨y, hy⟩ : ∃ y, y = |A - a*((A+B)/(a+c))| := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := hy ▸ abs_nonneg _
  have hy2 : y^2 = (a*c)^2*((B/c - A/a)/(a+c))^2 := by
    rw [hy, sq_abs]; field_simp; ring
  rw [← hy]
  have k1 := cut_change (δ*r) A B ha hc
  have k2 : (δ*r)^2 = δ^3 := by rw [mul_pow, hrδ]; ring
  rw [k2] at k1 h
  -- the inequality in cells
  have k3 : δ^3*(a*c)*(a+c)/4 ≤ (a+c)*(y^2/(a*c)) + e*(1/a + 1/c - 1/(a+c)) + w*(δ*r)*(a+c) := by
    have k4 : (a+c)*(y^2/(a*c)) = (a+c)*(a*c*((B/c - A/a)/(a+c))^2) := by
      rw [hy2]; field_simp
    have k5 : 0 ≤ w*(δ*r)*((a+c)*(1 - flagF g q)) := by positivity
    have k7 : 0 ≤ w*(δ*r)*(c*flagF g i + a*flagF g m) := by positivity
    rw [k4]
    linear_combination h + k1 + k5 + k7
  by_contra! hlt
  -- the shorter part x and the longer part z
  obtain ⟨x, z, hx, hxz, hux, hsum, hprod⟩ : ∃ x z, 0 < x ∧ x ≤ z ∧ u = δ*x ∧ a + c = x + z ∧
      a*c = x*z := by
    rcases le_total a c with h1 | h1
    · exact ⟨a, c, ha, h1, by rw [hu, min_eq_left h1], rfl, rfl⟩
    · exact ⟨c, a, hc, h1, by rw [hu, min_eq_right h1], add_comm _ _, mul_comm _ _⟩
  have hz : 0 < z := hx.trans_le hxz
  have k8 : 1/a + 1/c - 1/(a+c) ≤ 2/x := by
    have h1 : 1/a + 1/c = (a+c)/(a*c) := by field_simp; ring
    have h2 : 0 < 1/(a+c) := by positivity
    rw [h1, hsum, hprod]
    have h3 : (x+z)/(x*z) ≤ 2/x := by
      rw [div_le_div_iff₀ (by positivity) hx]; nlinarith
    rw [hsum] at h2; linarith
  rw [hprod, hsum] at k3
  rw [hsum] at hL
  rw [hsum] at k8
  have k9 := mul_le_mul_of_nonneg_left k8 he.le
  refine absurd (one_side_core (U := δ*x) (V := δ*z) (Y := r*y) (s := w*r) (ρ := ρ) (by positivity)
    (by gcongr) (by linarith) (by positivity) (by positivity) (by rwa [← hux])
    (by rwa [← hux])) (not_lt.2 ?_)
  have e3 : (δ*x+δ*z)*((r*y)^2/(δ*x*(δ*z))) = (x+z)*(y^2/(x*z)) := by
    rw [mul_pow, hrδ]; field_simp
  have e4 : 2*(w*r)^2/(δ*x) = e*(2/x) := by
    rw [mul_pow, hrδ, hwe]; field_simp
  rw [e3, e4]
  linarith

/-! ### Forbidden points -/

theorem pts_pos (c : ℕ → ℕ → ℝ) (hm : 0 < m) : pts c m = insert m (pts c (prev c m)) := by
  rw [pts, dite_eq_left hm]

theorem pts_zero (c : ℕ → ℕ → ℝ) : pts c 0 = {0} := by
  rw [pts, dite_eq_right (lt_irrefl 0)]

/-- A point of the chain has a cost of at most the whole. The bin at its left is a bin of the
chain. -/
theorem pts_cost {c : ℕ → ℕ → ℝ} (hc : ∀ i j, i < j → j ≤ m → 0 ≤ c i j) (hk : k ∈ pts c m) :
    k ≤ m ∧ opt c k ≤ opt c m := by
  revert hc hk
  induction m using chain_ind c with
  | h0 => intro _ hk; rw [pts_zero, Finset.mem_singleton] at hk; subst hk; exact ⟨le_rfl, le_rfl⟩
  | hs m hm ih =>
    intro hc hk
    rw [pts_pos c hm, Finset.mem_insert] at hk
    have h1 := prev_lt c hm
    rcases hk with rfl | hk
    · exact ⟨le_rfl, le_rfl⟩
    · obtain ⟨h2, h3⟩ := ih (fun i j h h' => hc i j h (h'.trans h1.le)) hk
      have h4 := hc _ m h1 le_rfl
      have h5 := opt_prev c hm
      exact ⟨h2.trans h1.le, by linarith⟩

theorem wall_nonneg {S : Set ℕ} {M : ℕ} (hδ : 0 < δ) (he : 0 < e) (g : ℕ → ℝ) (k : ℕ) :
    0 ≤ wall δ e S M g k := by
  unfold wall
  split_ifs
  · rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp [finCost, baseCost]
    · linarith [finCost_nonneg (b := 0) hδ he le_rfl g hM]
  · exact le_rfl

/-- The walls are site costs in the sense of `Site`. -/
theorem wall_site {S : Set ℕ} (hδ : 0 < δ) (he : 0 < e) (hS : ∀ k ∈ S, Odd k) (M : ℕ)
    (g : ℕ → ℝ) : Site (wall δ e S M g) :=
  ⟨wall_nonneg hδ he g, fun k hk => by
    unfold wall; exact ite_eq_right fun h => Nat.not_even_iff_odd.2 (hS k h) hk⟩

/-- The points of S are not used, and the chain is optimal among those that do not use them. -/
theorem wall_avoid {δ e : ℝ} (hδ : 0 < δ) (he : 0 < e) {S : Set ℕ} (hS : ∀ k ∈ S, Odd k) {M : ℕ}
    (hM : Even M) (g : ℕ → ℝ) (k : ℕ) (hk : k ∈ pts (finCost δ e (wall δ e S M g) g) M) :
    k ∉ S := by
  intro hkS
  have hb := wall_site hδ he hS M g
  have hko := hS k hkS
  have hc (i j : ℕ) (h : i < j) : 0 ≤ finCost δ e (wall δ e S M g) g i j :=
    finCost_nonneg hδ he (hb.1 j) g h
  obtain ⟨h1, h2⟩ := pts_cost (fun i j h _ => hc i j h) hk
  have hk0 : 0 < k := hko.pos
  have hM0 : 0 < M := hk0.trans_le h1
  have h3 := opt_prev (finCost δ e (wall δ e S M g) g) hk0
  have h4 := prev_lt (finCost δ e (wall δ e S M g) g) hk0
  have h5 : 0 ≤ opt (finCost δ e (wall δ e S M g) g) (prev (finCost δ e (wall δ e S M g) g) k) := by
    rw [← binSum_self]; exact binSum_nonneg fun i j h _ => hc i j h
  have h6 := finCost_nonneg (b := 0) hδ he le_rfl g h4
  have h7 := opt_le_one (finCost δ e (wall δ e S M g) g) hM0
  rw [finCost_site, hb.2 M hM] at h7
  rw [finCost_site] at h3
  have h8 : wall δ e S M g k = 1 + finCost δ e 0 g 0 M := by
    unfold wall; exact ite_eq_left hkS
  linarith

end OracleCount.PhiFinite

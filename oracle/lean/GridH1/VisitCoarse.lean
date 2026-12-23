module

public import GridH1.UniformCells
public import GridH1.VisitScales

/-! # Stopped cells and cells that are not fine

A stopped cell of depth N+1 has a parent that is not fine. So the visited stopped cells are counted
by the visited cells of each depth that are not fine. These form a fixed set, and its share at
depth N is at most C w^(-5) 32^(-N). -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
variable {f g : ℝ → ℝ} {lam w : ℝ} {N Q p : ℕ}

/-- The cells of depth N in [0,1] that are not fine. -/
def coarseCells (g : ℝ → ℝ) (w : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.range (2^N)).filter fun j => ¬ Fine g w N j

theorem coarse_card (hg : ∀ u v, IntervalIntegrable (fun x => g x ^ 2) volume u v) (hw : 0 < w)
    (N : ℕ) : ((coarseCells g w N).card:ℝ) ≤
      min 1 (((∫ x in (0:ℝ)..1, g x ^ 2) + 1)/w^5/32^N)*2^N := by
  set Γ := ∫ x in (0:ℝ)..1, g x ^ 2
  have hΓ : 0 ≤ Γ := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  have hW := width_pos N
  have h1 : ((coarseCells g w N).card:ℝ) ≤ 2^N := by
    have := Finset.card_le_card (Finset.filter_subset (fun j => ¬ Fine g w N j)
      (Finset.range (2^N)))
    rw [Finset.card_range] at this
    exact_mod_cast this
  have hw32 : width N^5*32^N = 1 := by
    unfold width; rw [← pow_mul, mul_comm N 5, pow_mul, ← mul_pow]; norm_num
  rw [min_mul_of_nonneg _ _ (by positivity), one_mul]
  refine le_min h1 ?_
  rcases lt_or_ge w (width N) with h | h
  · refine h1.trans (le_mul_of_one_le_left (by positivity) ?_)
    rw [div_div, le_div_iff₀ (by positivity), one_mul]
    calc w^5*32^N ≤ width N^5*32^N := by gcongr
      _ = 1 := hw32
      _ ≤ _ := by linarith
  · let I (j : ℕ) : ℝ := ∫ x in left N j..left N (j+1), g x ^ 2
    have h2 : ((coarseCells g w N).card:ℝ)*w^5 ≤ ∑ j ∈ coarseCells g w N, width N^4*I j := by
      rw [← nsmul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun j hj => ?_
      have h3 := (Finset.mem_filter.mp hj).2
      exact (not_le.mp fun h4 => h3 ⟨h, h4⟩).le
    have h3 : ∑ j ∈ coarseCells g w N, width N^4*I j ≤ width N^4*Γ := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
        intervalIntegral.integral_nonneg_of_forall (left_lt_right N j).le
          fun _ => sq_nonneg _).trans (le_of_eq ?_)
      have e := intervalIntegral.sum_integral_adjacent_intervals (n := 2^N) (a := left N)
        (f := fun x => g x ^ 2) (μ := volume) fun i _ => hg _ _
      refine e.trans ?_
      have e0 : left N 0 = 0 := by simp [left]
      have e1 : left N (2^N) = 1 := width_mul N
      rw [e0, e1]
    rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h4 : (width N^4*Γ)*32^N = Γ*2^N := by
      have : width N^4*32^N = 2^N := by
        unfold width; rw [← pow_mul, mul_comm N 4, pow_mul, ← mul_pow]; norm_num
      rw [mul_right_comm, this, mul_comm]
    calc _ = (coarseCells g w N).card*w^5*32^N := by ring
      _ ≤ width N^4*Γ*32^N := mul_le_mul_of_nonneg_right (h2.trans h3) (by positivity)
      _ = Γ*2^N := h4
      _ ≤ _ := by gcongr; linarith

/-- The visited stopped cells, counted by their parents. Points of P in one cell of depth Q are
equal, so that cells below depth Q can be counted there. -/
theorem stop_count {P : Finset ℝ} (hP : ∀ x ∈ P, 0 < x ∧ x ≤ 1)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, cellOf Q x = cellOf Q y → x = y) :
    (P.image (stopCell g w)).card ≤
      1 + 2*∑ N ∈ Finset.range (Q+1), (P.image (cellOf N) ∩ coarseCells g w N).card := by
  let s (x : ℝ) := stopDepth g w x
  let F (N : ℕ) := P.filter fun x => s x ≠ 0 ∧ min (s x-1) Q = N
  have hsub : P.image (stopCell g w) ⊆
      {(0, 0)} ∪ (Finset.range (Q+1)).biUnion fun N => (F N).image (stopCell g w) := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    by_cases h0 : s x = 0
    · refine Finset.mem_union_left _ (Finset.mem_singleton.mpr ?_)
      have h1 := cellOf_lt (N := 0) (hP x hx).1 (hP x hx).2
      change stopDepth g w x = 0 at h0
      unfold stopCell
      rw [h0]
      simpa using h1
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨min (s x-1) Q,
        Finset.mem_range.mpr (by omega), Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨hx, h0, rfl⟩)⟩)
  have hF (N : ℕ) : ((F N).image (stopCell g w)).card ≤
      2*(P.image (cellOf N) ∩ coarseCells g w N).card := by
    have h1 : (F N).image (stopCell g w) ⊆ ((F N).image (cellOf N)).biUnion fun i =>
        ((F N).filter fun x => cellOf N x = i).image (stopCell g w) := by
      intro c hc
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
      exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_image_of_mem _ hx,
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, rfl⟩)⟩
    have h2 (i : ℕ) : (((F N).filter fun x => cellOf N x = i).image (stopCell g w)).card ≤ 2 := by
      rcases lt_or_ge N Q with hNQ | hNQ
      · have : ((F N).filter fun x => cellOf N x = i).image (stopCell g w) ⊆
            {(N+1, 2*i), (N+1, 2*i+1)} := by
          intro c hc
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
          obtain ⟨hx, hi⟩ := Finset.mem_filter.mp hx
          obtain ⟨hx, h3, h4⟩ := Finset.mem_filter.mp hx
          have h5 : stopDepth g w x = N+1 := by change s x = N+1; omega
          have h6 := cellOf_div (N := N+1) (j := 1) (by omega) (hP x hx).1
          rw [Nat.add_sub_cancel, hi, pow_one] at h6
          unfold stopCell
          rw [h5]
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and]
          omega
        exact (Finset.card_le_card this).trans Finset.card_le_two
      · refine le_trans (Finset.card_le_one.mpr fun c hc c' hc' => ?_) (by norm_num)
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc'
        obtain ⟨hx, hi⟩ := Finset.mem_filter.mp hx
        obtain ⟨hy, hj⟩ := Finset.mem_filter.mp hy
        obtain ⟨hx, h3, h4⟩ := Finset.mem_filter.mp hx
        have hy := (Finset.mem_filter.mp hy).1
        have h5 : N = Q := by omega
        rw [h5] at hi hj
        rw [hsep x hx y hy (hi.trans hj.symm)]
    have h3 : (F N).image (cellOf N) ⊆ P.image (cellOf N) ∩ coarseCells g w N := by
      intro i hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hx, h4, h5⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (cellOf_lt (hP x hx).1 (hP x hx).2), fun h6 => ?_⟩⟩
      have h7 : s x ≤ N := Nat.sInf_le h6
      omega
    calc _ ≤ _ := Finset.card_le_card h1
      _ ≤ ((F N).image (cellOf N)).card*2 := Finset.card_biUnion_le_card_mul _ _ _ fun i _ => h2 i
      _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul_left 2 (Finset.card_le_card h3)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (by simp) ?_))
  rw [Finset.mul_sum]
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun N _ => hF N)

/-- The cells of depth N+p in probability time that meet a cell of A. -/
def timeCells (f : ℝ → ℝ) (N p : ℕ) (A : Finset ℕ) : Finset ℕ := (A.biUnion fun j =>
  Finset.Icc (cellOf (N+p) (prim f (left N j))) (cellOf (N+p) (prim f (right N j)))) ∩
    Finset.range (2^(N+p))

theorem timeCells_card (hf : PosDens f g lam) {hi : ℝ} (s : Spot f lam hi 0 1) (N p : ℕ)
    {A : Finset ℕ} (hA : ∀ j ∈ A, j < 2^N) :
    ((timeCells f N p A).card:ℝ) ≤ min (2^(N+p)) (A.card*((hi+2)*2^p)) := by
  refine le_min ?_ ?_
  · have := Finset.card_le_card (Finset.inter_subset_right : timeCells f N p A ⊆ _)
    rw [Finset.card_range] at this
    exact_mod_cast this
  have h1 (j : ℕ) (hj : j ∈ A) : ((Finset.Icc (cellOf (N+p) (prim f (left N j)))
      (cellOf (N+p) (prim f (right N j)))).card:ℝ) ≤ (hi+2)*2^p := by
    have h0 := left_nonneg N j
    have hlr := left_lt_right N j
    have hr := right_le (hA j hj)
    have h2 := (s.time hf.cont zero_le_one h0 hlr.le hr).2
    rw [one_mul, one_mul, one_mul, right_sub_left] at h2
    set a := prim f (left N j)
    set b := prim f (right N j)
    have hb : 0 < b := by
      have := hf.strict (h0.trans_lt hlr)
      rwa [prim_zero] at this
    have h3 := (cellOf_spec (N := N+p) hb).1
    have h4 : a*2^(N+p) ≤ (cellOf (N+p) a:ℝ)+1 := by
      rcases (hf.strict.monotone h0).eq_or_lt with h5 | h5
      · rw [prim_zero] at h5
        have : a = 0 := h5.symm
        rw [this, zero_mul]; positivity
      · rw [prim_zero] at h5; exact (cellOf_spec h5).2
    have h5 : (b-a)*2^(N+p) ≤ hi*2^p := by
      have h6 := width_mul N
      push_cast at h6
      calc _ ≤ hi*width N*2^(N+p) := by gcongr
        _ = hi*2^p*(2^N*width N) := by rw [pow_add]; ring
        _ = _ := by rw [h6, mul_one]
    have h6 : (1:ℝ) ≤ 2^p := one_le_pow₀ (by norm_num)
    have h7 : (0:ℝ) ≤ (hi+2)*2^p := by have := s.hi_pos; positivity
    rw [Nat.card_Icc]
    rcases le_total (cellOf (N+p) a) (cellOf (N+p) b + 1) with h8 | h8
    · rw [Nat.cast_sub h8]; push_cast; linarith
    · rw [Nat.sub_eq_zero_of_le h8, Nat.cast_zero]; exact h7
  calc _ ≤ ((A.biUnion fun j => Finset.Icc (cellOf (N+p) (prim f (left N j)))
        (cellOf (N+p) (prim f (right N j)))).card:ℝ) := by
          exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    _ ≤ ∑ j ∈ A, ((Finset.Icc (cellOf (N+p) (prim f (left N j)))
        (cellOf (N+p) (prim f (right N j)))).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ _ := (Finset.sum_le_sum h1).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])

/-- Visited cells of A in space against visited cells in probability time. -/
theorem visited_time (hf : PosDens f g lam) {P : Finset ℝ} (hP : ∀ x ∈ P, 0 < x ∧ x ≤ 1)
    (hp : (1/2:ℝ)^p ≤ lam) (A : Finset ℕ) :
    (P.image (cellOf N) ∩ A).card ≤
      2*((P.image (prim f)).image (cellOf (N+p)) ∩ timeCells f N p A).card := by
  let P' := P.filter fun x => cellOf N x ∈ A
  have h1 : P.image (cellOf N) ∩ A ⊆ P'.image (cellOf N) := by
    intro i hi
    obtain ⟨hi, hA⟩ := Finset.mem_inter.mp hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, hA⟩)
  have h2 := uniform_cells (N := N) (M := N+p) hf (P := P')
    (fun x hx => hP x (Finset.mem_filter.mp hx).1) (by
      unfold width; rw [pow_add, mul_comm]; gcongr)
  refine (Finset.card_le_card h1).trans (h2.trans (Nat.mul_le_mul_left 2
    (Finset.card_le_card ?_)))
  intro i hi
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hx, hA⟩ := Finset.mem_filter.mp hx
  obtain ⟨h0, h1⟩ := hP x hx
  have h3 := cellOf_mem (N := N) h0
  have h4 : 0 < prim f x := by have := hf.strict h0; rwa [prim_zero] at this
  have h5 : prim f x ≤ 1 := by have := hf.strict.monotone h1; rwa [hf.prim_one] at this
  refine Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx),
    Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨_, hA, Finset.mem_Icc.mpr
      ⟨cellOf_mono _ (hf.strict.monotone h3.1.le), cellOf_mono _ (hf.strict.monotone h3.2)⟩⟩,
      Finset.mem_range.mpr (cellOf_lt h4 h5)⟩⟩

/-- Distinct grid points lie in distinct cells of length below 1/G. -/
theorem grid_separated {G : ℕ} {P : Finset ℝ} (hG : 0 < G)
    (hP : ∀ x ∈ P, 0 < x ∧ ∃ i : ℕ, x = (i:ℝ)/G) (hQ : width Q < 1/G) :
    ∀ x ∈ P, ∀ y ∈ P, cellOf Q x = cellOf Q y → x = y := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have key {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : cellOf Q x = cellOf Q y) {i j : ℕ}
      (hi : x = (i:ℝ)/G) (hj : y = (j:ℝ)/G) : i ≤ j := by
    by_contra! hlt
    have h1 := cellOf_mem (N := Q) hx
    have h2 := cellOf_mem (N := Q) hy
    rw [h] at h1
    have h3 := right_sub_left Q (cellOf Q y)
    have h4 : (j:ℝ)+1 ≤ i := by exact_mod_cast hlt
    have h5 : y+1/G ≤ x := by
      rw [hi, hj, ← add_div]; exact div_le_div_of_nonneg_right h4 hG'.le
    linarith [h1.2, h2.1]
  intro x hx y hy h
  obtain ⟨h1, i, hi⟩ := hP x hx
  obtain ⟨h2, j, hj⟩ := hP y hy
  rw [hi, hj, le_antisymm (key h1 h2 h hi hj) (key h2 h1 h.symm hj hi)]

/-- A depth at which the cells separate the grid points. -/
theorem separating_depth {G : ℕ} (hG : 0 < G) :
    ∃ Q, width Q < 1/G ∧ 1/(2*(G:ℝ)) ≤ width Q := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hex : ∃ Q, width Q < 1/G := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1/G by positivity)
      (show (1/2:ℝ) < 1 by norm_num)
    exact ⟨N, hN⟩
  have hQ : width (Nat.find hex) < 1/G := Nat.find_spec hex
  refine ⟨Nat.find hex, hQ, ?_⟩
  have h0 : Nat.find hex ≠ 0 := fun h0 => by
    have h1 : (1:ℝ)/G ≤ 1 := (div_le_one hG').mpr (by exact_mod_cast hG)
    rw [h0, width, pow_zero] at hQ; linarith
  have h1 := not_lt.mp (Nat.find_min hex (show Nat.find hex-1 < Nat.find hex by omega))
  have h2 := width_succ (Nat.find hex-1)
  rw [Nat.sub_add_cancel (by omega)] at h2
  have h3 : 1/(2*(G:ℝ)) = 1/G/2 := by field_simp
  rw [h3]; linarith

/-- The number of all stopped cells that contain points of the grid. For grids with about n^(1/3)
points this is enough. -/
theorem stopped_all (hg : ∀ u v, IntervalIntegrable (fun x => g x ^ 2) volume u v) (hw : 0 < w)
    {G : ℕ} (hG : 0 < G) {P : Finset ℝ}
    (hP : ∀ x ∈ P, (0 < x ∧ x ≤ 1) ∧ ∃ i : ℕ, x = (i:ℝ)/G) :
    ((P.image (stopCell g w)).card:ℝ) ≤
      1 + 38*((∫ x in (0:ℝ)..1, g x ^ 2) + 1)^(1/10:ℝ)*√(2*G/w) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  obtain ⟨Q, hQ, hQ2⟩ := separating_depth hG
  set Γ := ∫ x in (0:ℝ)..1, g x ^ 2
  have hΓ : 0 ≤ Γ := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  have h1 := stop_count (g := g) (w := w) (fun x hx => (hP x hx).1)
    (grid_separated hG (fun x hx => ⟨(hP x hx).1.1, (hP x hx).2⟩) hQ)
  have hQG : (2:ℝ)^Q ≤ 2*G := by
    have h2 := width_mul Q
    push_cast at h2
    rw [div_le_iff₀ (by positivity)] at hQ2
    have := mul_le_mul_of_nonneg_left hQ2 (show (0:ℝ) ≤ 2^Q by positivity)
    calc (2:ℝ)^Q ≤ 2^Q*(width Q*(2*G)) := by linarith
      _ = 2*G := by rw [← mul_assoc, h2, one_mul]
  set M := (Γ+1)/w^5
  have hM : 0 < M := by positivity
  have h2 (N : ℕ) (hN : N ∈ Finset.range (Q+1)) :
      ((P.image (cellOf N) ∩ coarseCells g w N).card:ℝ) ≤
        √(2*G)*(√((2:ℝ)^N)*(min 1 (M/32^N))^(1/8:ℝ)) := by
    have h3 : ((P.image (cellOf N) ∩ coarseCells g w N).card:ℝ) ≤ (coarseCells g w N).card := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    refine (h3.trans (coarse_card hg hw N)).trans ?_
    have h4 : √((2:ℝ)^N) ≤ √(2*G) := sqrt_le_sqrt ((pow_le_pow_right₀ (by norm_num)
      (Finset.mem_range_succ_iff.mp hN)).trans hQG)
    have h5 : min 1 (M/32^N) ≤ (min 1 (M/32^N))^(1/8:ℝ) := by
      have := rpow_le_rpow_of_exponent_ge (show 0 < min 1 (M/32^N) by positivity)
        (min_le_left _ _) (show (1/8:ℝ) ≤ 1 by norm_num)
      rwa [rpow_one] at this
    calc min 1 (M/32^N)*2^N = min 1 (M/32^N)*(√((2:ℝ)^N)*√((2:ℝ)^N)) := by
          rw [mul_self_sqrt (by positivity)]
      _ ≤ (min 1 (M/32^N))^(1/8:ℝ)*(√(2*G)*√((2:ℝ)^N)) := by gcongr
      _ = _ := by ring
  have h3 := Finset.sum_le_sum h2
  rw [← Finset.mul_sum] at h3
  have h4 := mul_le_mul_of_nonneg_left (sum_shares hM (Q+1)) (sqrt_nonneg (2*(G:ℝ)))
  have h5 : √(2*(G:ℝ))*(19*M^(1/10:ℝ)) = 19*(Γ+1)^(1/10:ℝ)*√(2*G/w) := by
    have : (w^5)^(1/10:ℝ) = √w := by
      rw [← rpow_natCast, ← rpow_mul hw.le, sqrt_eq_rpow]; norm_num
    simp only [M]
    rw [div_rpow (by positivity) (by positivity), this, sqrt_div (by positivity)]; ring
  refine (Nat.cast_le.mpr h1).trans ?_
  push_cast
  linarith

end OracleCount.GridH1

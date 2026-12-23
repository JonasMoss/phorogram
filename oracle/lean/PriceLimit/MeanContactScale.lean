module

public import PriceLimit.MeanContact
public import SharpCount.Refine
import Mathlib.Tactic

/-! # The cost of one block in units of σ

The points a + jk are a coarse mesh. The cost of thinning the contacts on this mesh, at price c³s,
is c³ times the cost on the mesh k at price s (`blk_image`). So the mean cost of the i-th block J'
is given by `mN`, at the height of the walk at the start of the block (`blk_mean`). -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open SharpRisk SharpCount.Mesh

variable {s c d d' : ℝ} {a j k l p q : ℕ} {K Z : Finset ℕ}

/-! ### The coarse mesh -/

theorem coarse_inj (a : ℕ) (hj : 0 < j) : Function.Injective fun k => a + j*k :=
  fun _ _ h => Nat.eq_of_mul_eq_mul_left hj (Nat.add_left_cancel h)

theorem coarse_le (hl : l < j) {k' : ℕ} : a + j*k' ≤ a + j*k + l ↔ k' ≤ k := by
  constructor
  · intro h
    by_contra h1
    have h2 : j*(k+1) ≤ j*k' := Nat.mul_le_mul_left j (by omega)
    rw [mul_add_one] at h2
    omega
  · intro h
    have := Nat.mul_le_mul_left j h
    omega

theorem lo_image (hp : p ∈ K) (hk : p ≤ k) (hl : l < j) :
    lo (K.image fun k => a + j*k) (a + j*k + l) = a + j*lo K k := by
  have h1 : a + j*p ∈ K.image fun k => a + j*k := Finset.mem_image_of_mem _ hp
  refine le_antisymm ?_ (le_lo (Finset.mem_image_of_mem _ (lo_mem hp hk))
    ((coarse_le hl).2 (lo_le K k)))
  obtain ⟨m, hm, h2⟩ := Finset.mem_image.1 (lo_mem h1 ((coarse_le hl).2 hk))
  have h3 := lo_le (K.image fun k => a + j*k) (a + j*k + l)
  rw [← h2] at h3 ⊢
  exact Nat.add_le_add_left (Nat.mul_le_mul_left j (le_lo hm ((coarse_le hl).1 h3))) a

theorem hi_image (hq : q ∈ K) (hk : k < q) (hl : l < j) :
    hi (K.image fun k => a + j*k) (a + j*k + l) = a + j*hi K k := by
  have h1 : a + j*q ∈ K.image fun k => a + j*k := Finset.mem_image_of_mem _ hq
  have h0 {k' : ℕ} : a + j*k + l < a + j*k' ↔ k < k' := by
    rw [← not_le, coarse_le hl, not_le]
  refine le_antisymm (hi_le (Finset.mem_image_of_mem _ (hi_mem hq hk)) (h0.2 (lt_hi hq hk))) ?_
  obtain ⟨m, hm, h2⟩ := Finset.mem_image.1 (hi_mem h1 (h0.2 hk))
  have h3 := lt_hi h1 (h0.2 hk)
  rw [← h2] at h3 ⊢
  exact Nat.add_le_add_left (Nat.mul_le_mul_left j (hi_le hm (h0.1 h3))) a

theorem tot_image (hj : 0 < j) (h : j*d = c*d') (s : ℝ) (hp : p ∈ K) (hq : q ∈ K) (hpq : p ≤ q) :
    tot (pen (c^3*s) d) (K.image fun k => a + j*k) (a + j*p) (a + j*q) =
      c^3 * tot (pen s d') K p q := by
  have hj0 : (j:ℝ) ≠ 0 := by positivity
  unfold tot
  rw [Finset.mul_sum, Nat.add_comm a (j*p), Nat.add_comm a (j*q), ← Finset.sum_Ico_add,
    sum_refine _ j hpq]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hk
  have h3 : ∀ l ∈ Finset.range j, pen (c^3*s) d
      (lo (K.image fun k => a + j*k) (a + (j*k+l))) (hi (K.image fun k => a + j*k) (a + (j*k+l)))
        (a + (j*k+l)) = d*((j*((hi K k:ℝ) - lo K k)*d)^2/12) +
          c^3*s/(j*((hi K k:ℝ) - lo K k)) := by
    intro l hl
    rw [← add_assoc, lo_image hp h1 (Finset.mem_range.1 hl), hi_image hq h2 (Finset.mem_range.1 hl)]
    unfold pen wid
    push_cast
    rw [show (a:ℝ) + j*hi K k - (a + j*lo K k) = j*((hi K k:ℝ) - lo K k) by ring]
  rw [Finset.sum_congr rfl h3, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add]
  unfold pen wid
  set D := (hi K k:ℝ) - lo K k
  have e1 : (j:ℝ)*(c^3*s/(j*D)) = c^3*(s/D) := by
    rw [← mul_div_assoc, mul_div_mul_left _ _ hj0, mul_div_assoc]
  have e2 : (j:ℝ)*(d*((j*D*d)^2/12)) = c^3*(d'*((D*d')^2/12)) := by
    calc _ = (j*d)*(D*(j*d))^2/12 := by ring
      _ = _ := by rw [h]; ring
  rw [e1, e2]; ring

theorem cub_image (hj : 0 < j) (h : j*d = c*d') (hp : p ∈ K) (hq : q ∈ K) (hpq : p ≤ q) :
    cub d (K.image fun k => a + j*k) (a + j*p) (a + j*q) = c^3 * cub d' K p q := by
  have := tot_image (a := a) hj h 0 hp hq hpq
  rwa [mul_zero] at this

theorem mrg_image (hj : 0 < j) (hc : 0 < c) (h : j*d = c*d') (s : ℝ) (hp : p ∈ Z) (hq : q ∈ Z)
    (hpq : p ≤ q) : mrg (c^3*s) d (Z.image fun k => a + j*k) (a + j*p) (a + j*q) =
      c^3 * mrg s d' Z p q := by
  have hp' : a + j*p ∈ Z.image fun k => a + j*k := Finset.mem_image_of_mem _ hp
  have hq' : a + j*q ∈ Z.image fun k => a + j*k := Finset.mem_image_of_mem _ hq
  refine le_antisymm ?_ ?_
  · obtain ⟨K, hK, h1, h2, h3⟩ := exists_mrg s d' hp hq
    have h4 := mrg_le_of (s := c^3*s) (d := d)
      (Finset.image_subset_image (f := fun k => a + j*k) hK)
      (Finset.mem_image_of_mem _ h1) (Finset.mem_image_of_mem _ h2)
    rwa [tot_image hj h s h1 h2 hpq, cub_image hj h hp hq hpq, ← mul_sub, ← h3] at h4
  · obtain ⟨K', hK', h1, h2, h3⟩ := exists_mrg (c^3*s) d hp' hq'
    obtain ⟨K, hK, rfl⟩ := Finset.subset_image_iff.1 hK'
    have h1' : p ∈ K := (coarse_inj a hj).mem_finset_image.1 h1
    have h2' : q ∈ K := (coarse_inj a hj).mem_finset_image.1 h2
    rw [h3, tot_image hj h s h1' h2' hpq, cub_image hj h hp hq hpq, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (mrg_le_of hK h1' h2') (by positivity)

theorem zer_image (hj : 0 < j) (ha : j ∣ a) (e : ℕ → ℝ) (p q : ℕ) :
    zer e j (a + j*p) (a + j*q) =
      (zer (fun k => e (a + j*k)) 1 p q).image fun k => a + j*k := by
  have h0 {x y : ℕ} : a + j*x ≤ a + j*y ↔ x ≤ y := by simpa using coarse_le (a := a) (l := 0) hj
  have h0' {x y : ℕ} : a + j*x < a + j*y ↔ x < y := by rw [← not_le, h0, not_le]
  ext y
  simp only [zer, Finset.image_insert, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_Ico]
  refine or_congr Iff.rfl (or_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right a (j*p)).trans h1)
    obtain ⟨k, rfl⟩ : j ∣ z := (Nat.dvd_add_right ha).1 (hz ▸ h3)
    subst hz
    exact ⟨k, ⟨⟨h0.1 h1, h0'.1 h2⟩, one_dvd _, by rwa [mul_add_one, ← add_assoc]⟩, rfl⟩
  · rintro ⟨k, ⟨⟨h1, h2⟩, -, h3⟩, rfl⟩
    refine ⟨⟨h0.2 h1, h0'.2 h2⟩, dvd_add ha (dvd_mul_right j k), ?_⟩
    rwa [mul_add_one, ← add_assoc] at h3

/-- The cost on the coarse mesh. -/
theorem blk_image (hj : 0 < j) (ha : j ∣ a) (hc : 0 < c) (h : j*d = c*d') (s : ℝ) (e : ℕ → ℝ)
    (hpq : p ≤ q) : blk (c^3*s) d e j (a + j*p) (a + j*q) =
      c^3 * blk s d' (fun k => e (a + j*k)) 1 p q := by
  rw [blk, zer_image hj ha, mrg_image hj hc h s (left_mem_zer _ _ _ _) (right_mem_zer _ _ _ _) hpq,
    blk, mul_sub]

/-- The contacts do not change if e is multiplied by t > 0. -/
theorem blk_mul {t : ℝ} (ht : 0 < t) (s d : ℝ) (e : ℕ → ℝ) (j p q : ℕ) :
    blk s d (fun k => t * e k) j p q = blk s d e j p q := by
  have h (x : ℕ) : t * e x * (t * e (x+j)) ≤ 0 ↔ e x * e (x+j) ≤ 0 := by
    rw [show t * e x * (t * e (x+j)) = t^2 * (e x * e (x+j)) by ring]
    exact ⟨fun h1 => by_contra fun h2 => absurd (mul_pos (pow_pos ht 2) (not_le.1 h2))
      (not_lt.2 h1), fun h1 => mul_nonpos_of_nonneg_of_nonpos (by positivity) h1⟩
  simp only [blk, zer, h]

/-! ### The mean -/

theorem path_scale {t : ℝ} (ht : 0 ≤ t) (d : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    path (t*d) g k = √t * path d g k := by
  rw [path, path, Real.sqrt_mul ht, mul_assoc]

theorem blk_path_integrable (hd : 0 < d) (hs : 0 ≤ s) (z : ℝ) (j : ℕ) (h : p < q) :
    Integrable (fun g => blk s d (fun x => z + path d g x) j p q) gaussLaw := by
  refine (integrable_const (wid d p q^3/12)).mono'
    (blk_measurable (fun x => (path_measurable d x).const_add z) s d j p q).aestronglyMeasurable
    (ae_of_all _ fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (blk_nonneg hs hd _ _ h)]
  exact blk_le hd _ _ h

/-- The mean cost of a block that starts at height y. -/
theorem blk_mean_zero {N p j : ℕ} {σ d : ℝ} (hN : 0 < N) (hp : 0 < p) (hj : 0 < j) (hσ : 0 < σ)
    (hd : p*j*d = σ) (y : ℝ) :
    ∫ g, blk 1 (1/p) (fun k => y + path d g (j*k)) 1 0 (N*p) ∂gaussLaw =
      √N * mN N p (y/√(N*σ)) := by
  have hN0 : 0 < √(N:ℝ) := by positivity
  have hjd : j*d = σ*(1/p) := by rw [← hd]; field_simp
  have hG : Measurable fun g => blk 1 (1/p) (fun k => y + path (j*d) g k) 1 0 (N*p) :=
    blk_measurable (fun x => (path_measurable _ x).const_add y) _ _ _ _ _
  have h1 : ∫ g, blk 1 (1/p) (fun k => y + path d g (j*k)) 1 0 (N*p) ∂gaussLaw =
      ∫ g, blk 1 (1/p) (fun k => y + path (j*d) g k) 1 0 (N*p) ∂gaussLaw := by
    conv_rhs => rw [← gaussLaw_group hj]
    rw [integral_map (groupSum_measurable j).aemeasurable hG.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    simp only [← path_group]
  rw [h1, mN, mul_inv_cancel_left₀ hN0.ne']
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only
  rw [← blk_mul (Real.sqrt_pos.2 hσ) 1 (1/p) (fun k => √N*(y/√(N*σ)) + path (1/p) g k)]
  congr 1
  funext k
  rw [hjd, path_scale hσ.le, mul_add, Real.sqrt_mul (Nat.cast_nonneg N)]
  have := Real.sqrt_pos.2 hσ
  congr 1
  field_simp

/-- **The mean cost of the i-th block.** -/
theorem blk_mean {N p j n : ℕ} {σ d : ℝ} (hN : 0 < N) (hp : 0 < p) (hj : 0 < j) (hσ : 0 < σ)
    (hd : p*j*d = σ) (hn : n = N*p*j) (i : ℕ) (z : ℝ) :
    ∫ g, blk (σ^3) d (fun x => z + path d g x) j (i*n) ((i+1)*n) ∂gaussLaw =
      σ^3 * (√N * ∫ g, mN N p ((z + path d g (i*n))/√(N*σ)) ∂gaussLaw) := by
  have hpj : (0:ℝ) < p*j := by positivity
  have hd0 : 0 < d := pos_of_mul_pos_right (hd ▸ hσ) hpj.le
  have hn0 : 0 < n := by rw [hn]; positivity
  have hjd : j*d = σ*(1/p) := by rw [← hd]; field_simp
  have h1 (e : ℕ → ℝ) : blk (σ^3) d e j (i*n) ((i+1)*n) =
      σ^3 * blk 1 (1/p) (fun k => e (i*n + j*k)) 1 0 (N*p) := by
    have h2 := blk_image (a := i*n) (d := d) (d' := 1/p) hj
      (by rw [hn]; exact Dvd.intro_left (i*(N*p)) (by ring)) hσ hjd 1 e (Nat.zero_le (N*p))
    rw [mul_one, mul_zero, add_zero, show i*n + j*(N*p) = (i+1)*n by rw [hn]; ring] at h2
    exact h2
  rw [glue_integral (i*n) (blk_path_integrable hd0 (by positivity) z j (by gcongr; omega))]
  simp only [h1, path_glue, ← add_assoc]
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only
  rw [integral_const_mul, blk_mean_zero hN hp hj hσ hd]

end OracleCount.PriceLimit

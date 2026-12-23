module

public import PriceLimit.MeanContactD
public import PriceLimit.Constant
public import PriceLimit.Stable
public import PriceLimit.CutBlocks
public import PriceLimit.Lists
import Mathlib.Tactic

/-! # The functionals of one block

The cost of the coarse contacts `XM`, the number of visited blocks `XV` and the event of Lemma E
satisfy the conditions of Lemma B (`local_XM`, `local_XV`, `local_XE`). In one block the cost of the
fine contacts with a curve differs from `XM` at a constant level by a small multiple of `XV`, and a
large multiple of the event of Lemma E (`fine_coarse`). -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open SharpRisk SharpCount.Mesh

variable {N R p j n b x i : ℕ} {σ d δ r s z B B' : ℝ} {g e e' : ℕ → ℝ}

theorem Local.mono {X : (ℕ → ℝ) → ℝ → ℝ} (h : Local d b B X) (hB : B ≤ B') : Local d b B' X where
  meas := h.meas
  dep := h.dep
  nonneg := h.nonneg
  le g z := (h.le g z).trans (by gcongr)
  mean z := (h.mean z).trans (by gcongr)
  far g z h1 h2 := (h.far g z h1 h2).trans (by gcongr)

theorem len_small (hd : p*j*d = σ) : ((N*p*j:ℕ):ℝ)*d = N*σ := by
  rw [← hd]; push_cast; ring

theorem len_block (hd : p*j*d = σ) : ((R*(N*p*j):ℕ):ℝ)*d = R*N*σ := by
  rw [← hd]; push_cast; ring

theorem mesh_pos (hp : 0 < p) (hj : 0 < j) (hσ : 0 < σ) (hd : p*j*d = σ) : 0 < d :=
  pos_of_mul_pos_right (hd ▸ hσ) (by positivity : (0:ℝ) ≤ p*j)

theorem cube_split (hσ : 0 < σ) : σ^3 = σ^(5/2:ℝ) * √σ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hσ, ← Real.rpow_natCast]; norm_num

theorem num_split (hN : 0 < N) : (N:ℝ)^3 = N^(5/2:ℝ) * √N := cube_split (Nat.cast_pos.2 hN)

/-! ### Paths far from the level -/

theorem far_not_near {c : ℝ} (hr : r < c) (hz : 2*c < |z|) (hg : ∀ k ≤ b, |path d g k| ≤ c)
    (hx : x < b) : ¬ Near r (fun x => z + path d g x) x := by
  have h1 := abs_le.1 (hg x hx.le)
  have h2 := abs_le.1 (hg (x+1) hx)
  unfold Near
  rcases lt_abs.1 hz with h | h
  · exact fun h3 => h3.1 ⟨by linarith, by linarith⟩
  · exact fun h3 => h3.2 ⟨by linarith, by linarith⟩

theorem blk_zero {q : ℕ} (hs : 0 ≤ s) (hd : 0 < d) (hj : 0 < j) (hr : 0 ≤ r) (hp : j ∣ p)
    (hq : j ∣ q) (hpq : p < q) (h : ∀ x, p ≤ x → x < q → ¬ Near r e x) : blk s d e j p q = 0 := by
  have h1 := (zer_of_not_near (u := fun _ => 0) hj hr hp hq h fun _ _ _ => by simpa using hr).2
  rw [blk, h1, mrg_pair hs hd hpq, sub_self]

theorem zer_congr {q : ℕ} (hq : j ∣ q) (h : ∀ x ≤ q, e x = e' x) : zer e j p q = zer e' j p q := by
  ext y
  rw [mem_zer_step, mem_zer_step]
  refine or_congr_right (or_congr_right (and_congr_right fun h1 => and_congr_right fun h2 => ?_))
  rw [h y h1.2.le, h (y+j) (step_le hq h2 h1.2)]

theorem level_congr {g' : ℕ → ℝ} (hg : ∀ l ∈ Iio b, g l = g' l) (hx : x ≤ b) (z : ℝ) :
    z + path d g x = z + path d g' x := by
  have h := path_dep d hx hg
  simp only at h
  rw [h]

theorem wid_small (d : ℝ) (i n : ℕ) : wid d (i*n) ((i+1)*n) = n*d := by
  unfold wid; push_cast; ring

theorem small_le (hx : x ≤ (i+1)*n) (hi : i < R) : x ≤ R*n :=
  hx.trans (Nat.mul_le_mul_right n hi)

theorem small_lt (hn : 0 < n) (i : ℕ) : i*n < (i+1)*n :=
  Nat.mul_lt_mul_of_pos_right i.lt_succ_self hn

/-- The bound for the cost in one block J. -/
theorem cost_bound (hN : 0 < N) (hR : 0 < R) (hσ : 0 < σ) :
    R*((N*σ)^3/12)/σ^(5/2:ℝ) ≤ √R*N^(5/2:ℝ)*√(R*N*σ) := by
  have hS : 0 < σ^(5/2:ℝ) := by positivity
  rw [div_le_iff₀ hS, mul_pow, cube_split hσ, num_split hN, mul_assoc (R:ℝ) N σ,
    Real.sqrt_mul (Nat.cast_nonneg R), Real.sqrt_mul (Nat.cast_nonneg N)]
  have h : (R:ℝ) = √R*√R := (Real.mul_self_sqrt (Nat.cast_nonneg R)).symm
  calc _ = (√R*√R)*(N^(5/2:ℝ)*√N*(σ^(5/2:ℝ)*√σ))/12 := by rw [← h]; ring
    _ ≤ (√R*√R)*(N^(5/2:ℝ)*√N*(σ^(5/2:ℝ)*√σ)) := div_le_self (by positivity) (by norm_num)
    _ = _ := by ring

/-- The cost of the contacts of e on every j-th point, summed over R blocks of n cells. -/
def FM (σ d : ℝ) (R n j : ℕ) (e : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range R, blk (σ^3) d e j (i*n) ((i+1)*n)) / σ^(5/2:ℝ)

theorem FM_nonneg (hσ : 0 < σ) (hd : 0 < d) (hn : 0 < n) (j : ℕ) (e : ℕ → ℝ) :
    0 ≤ FM σ d R n j e :=
  div_nonneg (Finset.sum_nonneg fun i _ => blk_nonneg (by positivity) hd e j (small_lt hn i))
    (by positivity)

theorem FM_le (hN : 0 < N) (hR : 0 < R) (hσ : 0 < σ) (hd : 0 < d) (hn : 0 < n)
    (hnd : (n:ℝ)*d = N*σ) (j : ℕ) (e : ℕ → ℝ) :
    FM σ d R n j e ≤ √R*N^(5/2:ℝ)*√(R*N*σ) := by
  refine le_trans ?_ (cost_bound hN hR hσ)
  unfold FM
  gcongr
  refine (Finset.sum_le_card_nsmul _ _ ((N*σ)^3/12) fun i _ => ?_).trans (by simp)
  have := blk_le (s := σ^3) hd e j (small_lt hn i)
  rwa [wid_small, hnd] at this

/-- For a high start and a small motion there is no near cell. -/
theorem far_blocks {r : ℝ} (hτ : 0 < b*d) (hτ1 : b*d ≤ 1) (hr : r ≤ √(b*d))
    (hz : 2*(4*lgt (b*d))*√(b*d) < |z|) (hg : ∀ k ≤ b, |path d g k| ≤ 4*lgt (b*d)*√(b*d))
    (hx : x < b) : ¬ Near r (fun x => z + path d g x) x := by
  have hL := one_le_lgt hτ.le hτ1
  have hw : 0 < √(b*d) := by positivity
  exact far_not_near (c := 4*lgt (b*d)*√(b*d)) (by nlinarith) (by rwa [← mul_assoc]) hg hx

/-- **X^M is a local functional.** -/
theorem local_XM (hN : 0 < N) (hR : 0 < R) (hp : 0 < p) (hj : 0 < j)
    (hσ : 0 < σ) (hd : p*j*d = σ) (h1 : R*N*σ < 1) :
    Local d (R*(N*p*j)) (40 + √R*N^(5/2:ℝ)) (XM σ d R (N*p*j) j) := by
  have hd0 := mesh_pos hp hj hσ hd
  have hlen := len_block (N := N) (R := R) hd
  have hnd := len_small (N := N) hd
  have hjn : j ∣ N*p*j := Dvd.intro_left _ rfl
  obtain ⟨n, hn⟩ : ∃ n, n = N*p*j := ⟨_, rfl⟩
  have hn0 : 0 < n := by rw [hn]; positivity
  rw [← hn] at hlen hnd hjn ⊢
  have hτ : 0 < R*N*σ := by positivity
  have hR0 : (0:ℝ) < R := Nat.cast_pos.2 hR
  have hW : 0 < √(R*N*σ) := by positivity
  refine ⟨?_, fun z g g' hg => ?_, fun g z => FM_nonneg hσ hd0 hn0 j _, fun g z => ?_,
    fun z => ?_, fun g z hz hg => ?_⟩
  · refine (Finset.measurable_fun_sum _ fun i _ => ?_).div_const _
    have h2 := blk_path_measurable (σ^3) d d 1 j (i*n) ((i+1)*n)
    simp only [one_mul, Function.uncurry_def] at h2
    exact h2
  · simp only [XM]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    unfold blk
    rw [zer_congr (hjn.mul_left _) fun x hx =>
      level_congr hg (small_le hx (Finset.mem_range.1 hi)) z]
  · rw [hlen]
    refine (FM_le hN hR hσ hd0 hn0 hnd j _).trans ?_
    gcongr
    linarith
  · rw [hlen, XM_mean hN hp hj hσ hd hn]
    have h2 : ∑ i ∈ Finset.range R, ∫ g, mN N p ((z + path d g (i*n))/√(N*σ)) ∂gaussLaw ≤
        24*√R*Real.exp (-((z/√(N*σ))^2/(2*R))) := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (mN_sum_le hN hp R _)
      have := start_law hd0 hn0 (mN_measurable N p) i z
      rwa [hnd] at this
    have h3 : (z/√(N*σ))^2/(2*R) = (z/√(R*N*σ))^2/2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hτ.le]; field_simp
    have h4 : Real.exp (-((z/√(R*N*σ))^2/2)) ≤ 5/3*Real.exp (-(|z|/√(R*N*σ))) := by
      have h5 : Real.exp (1/2) ≤ 5/3 := by
        have h6 : Real.exp (1/2)^2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
        refine le_of_sq_le_sq ?_ (by norm_num)
        rw [h6]; linarith [Real.exp_one_lt_d9]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le)
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h6 : |z|/√(R*N*σ) = |z/√(R*N*σ)| := by rw [abs_div, abs_of_pos hW]
      rw [h6]
      nlinarith [sq_nonneg (|z/√(R*N*σ)| - 1), sq_abs (z/√(R*N*σ))]
    rw [h3] at h2
    have h5 : √(R*N*σ) = √(N*σ)*√R := by
      rw [mul_assoc, Real.sqrt_mul hR0.le]; ring
    calc _ ≤ √(N*σ)*(24*√R*(5/3*Real.exp (-(|z|/√(R*N*σ))))) := by
          gcongr; exact h2.trans (by gcongr)
      _ = 40*(√(N*σ)*√R)*Real.exp (-(|z|/√(R*N*σ))) := by ring
      _ = 40*√(R*N*σ)*Real.exp (-(|z|/√(R*N*σ))) := by rw [← h5]
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · have h2 : XM σ d R n j g z = 0 := by
      unfold XM
      rw [Finset.sum_eq_zero fun i hi => ?_, zero_div]
      refine blk_zero (by positivity) hd0 hj le_rfl (hjn.mul_left _) (hjn.mul_left _)
        (small_lt hn0 i) fun x _ hx => ?_
      exact far_blocks (by rw [hlen]; exact hτ) (by rw [hlen]; exact h1.le) (by positivity) hz hg
        (hx.trans_le (small_le le_rfl (Finset.mem_range.1 hi)))
    rw [h2]
    positivity

theorem vis_dep {n : ℕ} (hg : ∀ l ∈ Iio (R*n), g l = e l) (hi : i < R) (r z : ℝ) :
    (∃ x ∈ Finset.Ico (i*n) ((i+1)*n), Near r (fun x => z + path d g x) x) ↔
      ∃ x ∈ Finset.Ico (i*n) ((i+1)*n), Near r (fun x => z + path d e x) x := by
  refine exists_congr fun x => and_congr_right fun hx => ?_
  exact Near.congr (m := R*n) (fun x hx => level_congr hg hx z)
    ((Finset.mem_Ico.1 hx).2.trans_le (small_le le_rfl hi))

theorem r_le (hR : 0 < R) (hδ1 : δ ≤ 1/(2*√R)) : 2*δ*√(R*N*σ) ≤ √(R*N*σ) := by
  have h1 : 1 ≤ √(R:ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hR)
  have h2 : 1/(2*√(R:ℝ)) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (by linarith)

/-- **X^V is a local functional.** -/
theorem local_XV (hN : 0 < N) (hR : 0 < R) (hp : 0 < p) (hj : 0 < j)
    (hσ : 0 < σ) (hd : p*j*d = σ) (h1 : R*N*σ < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1/(2*√R))
    (hV : LemV) : Local d (R*(N*p*j)) (28 + √R) (XV d (2*δ*√(R*N*σ)) R (N*p*j)) := by
  classical
  have hd0 := mesh_pos hp hj hσ hd
  have hlen := len_block (N := N) (R := R) hd
  have hnd := len_small (N := N) hd
  have hmean := hV N R p j σ d δ
  obtain ⟨n, hn⟩ : ∃ n, n = N*p*j := ⟨_, rfl⟩
  have hn0 : 0 < n := by rw [hn]; positivity
  rw [← hn] at hlen hnd hmean ⊢
  have hτ : 0 < R*N*σ := by positivity
  have hW : 0 < √(R*N*σ) := by positivity
  have hrW := r_le (N := N) (σ := σ) hR hδ1
  set r := 2*δ*√(R*N*σ)
  refine ⟨?_, fun z g g' hg => ?_, fun g z => by unfold XV; positivity, fun g z => ?_,
    fun z => ?_, fun g z hz hg => ?_⟩
  · refine Measurable.const_mul ?_ _
    simp only [Finset.card_filter, Nat.cast_sum]
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    have h2 : Measurable fun w : (ℕ → ℝ) × ℝ => ∃ x ∈ Finset.Ico (i*n) ((i+1)*n),
        Near r (fun x => w.2 + path d w.1 x) x := by
      have h3 (x : ℕ) := near_meas (f := fun (w : (ℕ → ℝ) × ℝ) x => w.2 + path d w.1 x)
        (fun x => measurable_snd.add ((path_measurable d x).comp measurable_fst)) r x
      exact Measurable.exists fun x => measurable_const.and (h3 x)
    exact (measurable_from_top (f := fun k : ℕ => (k:ℝ))).comp
      (Measurable.ite (measurableSet_setOfPred.2 h2) measurable_const measurable_const)
  · simp only [XV]
    congr 3
    exact Finset.filter_congr fun i hi => vis_dep hg (Finset.mem_range.1 hi) r z
  · rw [hlen]
    unfold XV
    have h2 : (((Finset.range R).filter fun i => ∃ x ∈ Finset.Ico (i*n) ((i+1)*n),
        Near r (fun x => z + path d g x) x).card : ℝ) ≤ R := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range R).le
    have h : (R:ℝ) = √R*√R := (Real.mul_self_sqrt (Nat.cast_nonneg R)).symm
    calc _ ≤ √(n*d)*R := by gcongr
      _ = √(N*σ)*(√R*√R) := by rw [hnd, ← h]
      _ = √R*√(R*N*σ) := by rw [mul_assoc (R:ℝ), Real.sqrt_mul (Nat.cast_nonneg R)]; ring
      _ ≤ _ := by gcongr; linarith
  · rw [hlen]
    refine (hmean z hN hR hp hj hσ hd hδ hδ1).trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · have h2 : XV d r R n g z = 0 := by
      unfold XV
      rw [Finset.filter_eq_empty_iff.2 fun i hi h => ?_]
      · simp
      obtain ⟨x, hx, h3⟩ := h
      exact far_blocks (by rw [hlen]; exact hτ) (by rw [hlen]; exact h1.le) (by rwa [hlen]) hz hg
        ((Finset.mem_Ico.1 hx).2.trans_le (small_le le_rfl (Finset.mem_range.1 hi))) h3
    rw [h2]
    positivity

open Classical in
/-- The event of Lemma E, times the root of the length of the block. -/
def XE (w : ℝ) (E : Set ((ℕ → ℝ) × ℝ)) (g : ℕ → ℝ) (z : ℝ) : ℝ := if (g, z) ∈ E then w else 0

/-- **The event of Lemma E is a local functional.** -/
theorem local_XE {E : Set ((ℕ → ℝ) × ℝ)} {ps : ℝ} (hτ : 0 < b*d) (h1 : b*d < 1)
    (hr : r ≤ √(b*d)) (hps1 : ps ≤ 1) (hE : MeasurableSet E)
    (hdep : ∀ z, DependsOn (fun g => (g, z) ∈ E) (Iio b))
    (hP : ∀ z, gaussLaw.real {g | (g, z) ∈ E} ≤ 15*√ps*Real.exp (-(|z|/√(b*d))))
    (hnear : ∀ g z, (g, z) ∈ E → ∃ x < b, Near r (fun x => z + path d g x) x) :
    Local d b 15 (XE √(b*d) E) ∧ ∀ z, ∫ g, XE √(b*d) E g z ∂gaussLaw ≤
      15*√ps*(√(b*d)*Real.exp (-(|z|/√(b*d)))) := by
  classical
  have hW : 0 < √(b*d) := by positivity
  have hm : ∀ z, ∫ g, XE √(b*d) E g z ∂gaussLaw ≤
      15*√ps*(√(b*d)*Real.exp (-(|z|/√(b*d)))) := fun z => by
    have h2 : (fun g => XE √(b*d) E g z) = {g | (g, z) ∈ E}.indicator fun _ => √(b*d) := by
      ext g; simp only [XE, indicator, mem_ofPred_eq]
    have h3 : MeasurableSet {g : ℕ → ℝ | (g, z) ∈ E} := measurable_prodMk_right hE
    rw [h2, integral_indicator_const _ h3, smul_eq_mul]
    calc _ ≤ 15*√ps*Real.exp (-(|z|/√(b*d)))*√(b*d) := by gcongr; exact hP z
      _ = _ := by ring
  refine ⟨⟨?_, fun z g g' hg => ?_, fun g z => ?_, fun g z => ?_, fun z => (hm z).trans ?_,
    fun g z hz hg => ?_⟩, hm⟩
  · exact Measurable.ite hE measurable_const measurable_const
  · have := hdep z hg
    simp only at this
    simp only [XE, this]
  · unfold XE; split_ifs <;> positivity
  · unfold XE; split_ifs <;> linarith
  · have : √ps ≤ 1 := Real.sqrt_le_one.2 hps1
    calc _ ≤ 15*1*(√(b*d)*Real.exp (-(|z|/√(b*d)))) := by gcongr
      _ = _ := by ring
  · have h2 : (g, z) ∉ E := fun h => by
      obtain ⟨x, hx, h3⟩ := hnear g z h
      exact far_blocks hτ h1.le hr hz hg hx h3
    simp only [XE, h2, ite_false]
    positivity

/-! ### From a curve to a constant level -/

theorem zer_sub {q : ℕ} (h : p ≤ q) : zer e j p q ⊆ Finset.Icc p q := fun y hy => by
  rw [mem_zer_step] at hy
  rw [Finset.mem_Icc]
  omega

/-- **From a curve to a constant level, in one block J.** -/
theorem fine_coarse {E : Set ((ℕ → ℝ) × ℝ)} {η : ℝ} {u : ℕ → ℝ} (hN : 0 < N) (hR : 0 < R)
    (hp : 0 < p) (hj : 0 < j) (hσ : 0 < σ) (hd : p*j*d = σ) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hr : 0 ≤ r) (hu : ∀ x ≤ R*(N*p*j), |u x| ≤ r)
    (h : (g, z) ∉ E → ∀ i < R, Close d (η*σ)
      (zer (fun x => z + path d g x - u x) 1 (i*(N*p*j)) ((i+1)*(N*p*j)))
      (zer (fun x => z + path d g x) j (i*(N*p*j)) ((i+1)*(N*p*j)))) :
    |FM σ d R (N*p*j) 1 (fun x => z + path d g x - u x) - XM σ d R (N*p*j) j g z| ≤
      4*N^(5/2:ℝ)*η*XV d r R (N*p*j) g z + √R*N^(5/2:ℝ)*XE √(R*N*σ) E g z := by
  classical
  have hd0 := mesh_pos hp hj hσ hd
  have hnd := len_small (N := N) hd
  have hjn : j ∣ N*p*j := Dvd.intro_left _ rfl
  obtain ⟨n, hn⟩ : ∃ n, n = N*p*j := ⟨_, rfl⟩
  have hn0 : 0 < n := by rw [hn]; positivity
  rw [← hn] at hnd hjn hu h ⊢
  have hV0 : 0 ≤ XV d r R n g z := by unfold XV; positivity
  have hS : 0 < σ^(5/2:ℝ) := by positivity
  by_cases hE : (g, z) ∈ E
  · have h1 : XE √(R*N*σ) E g z = √(R*N*σ) := by simp only [XE, hE, ite_true]
    rw [h1]
    refine (abs_sub_le_of_nonneg_of_le (FM_nonneg hσ hd0 hn0 1 _)
      (FM_le hN hR hσ hd0 hn0 hnd 1 _) (FM_nonneg hσ hd0 hn0 j _)
      (FM_le hN hR hσ hd0 hn0 hnd j _)).trans (le_add_of_nonneg_left (by positivity))
  · have h1 : XE √(R*N*σ) E g z = 0 := by simp only [XE, hE, ite_false]
    rw [h1, mul_zero, add_zero]
    have h2 : ∀ i ∈ Finset.range R,
        |blk (σ^3) d (fun x => z + path d g x - u x) 1 (i*n) ((i+1)*n) -
          blk (σ^3) d (fun x => z + path d g x) j (i*n) ((i+1)*n)| ≤
        if ∃ x ∈ Finset.Ico (i*n) ((i+1)*n), Near r (fun x => z + path d g x) x then
          4*N^3*η*σ^3 else 0 := fun i hi => by
      have hi' := Finset.mem_range.1 hi
      have h3 := small_lt hn0 i
      unfold blk
      rw [sub_sub_sub_cancel_right]
      split_ifs with h4
      · exact mrg_stable hd0 hσ hη hη1 (by exact_mod_cast hN) h3 (by rw [wid_small, hnd])
          (zer_sub h3.le) (zer_sub h3.le) (left_mem_zer _ _ _ _) (right_mem_zer _ _ _ _)
          (left_mem_zer _ _ _ _) (right_mem_zer _ _ _ _) (h hE i hi')
      · have h5 := zer_of_not_near (u := u) (e := fun x => z + path d g x) hj hr
          (hjn.mul_left i) (hjn.mul_left (i+1))
          (fun x h6 h7 h8 => h4 ⟨x, Finset.mem_Ico.2 ⟨h6, h7⟩, h8⟩)
          fun x _ h7 => hu x (small_le h7 hi')
        rw [h5.1, h5.2, sub_self, abs_zero]
    change |_/σ^(5/2:ℝ) - _/σ^(5/2:ℝ)| ≤ _
    rw [← sub_div, abs_div, abs_of_pos hS, ← Finset.sum_sub_distrib, div_le_iff₀ hS]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h2).trans (le_of_eq ?_))
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, XV, hnd, cube_split hσ,
      num_split hN, Real.sqrt_mul (Nat.cast_nonneg N)]
    have key (c A S : ℝ) : c*(4*(A*√N)*η*(S*√σ)) = 4*A*η*(√N*√σ*c)*S := by ring
    exact key _ _ _

end OracleCount.PriceLimit

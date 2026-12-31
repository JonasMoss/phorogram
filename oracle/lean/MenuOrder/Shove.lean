import MenuOrder.Sum
import MenuOrder.Moved

/-! # Moving the knots across an empty cell

With the rule for flagged points, every knot of the best chain has an empty cell on one side. If every
closed cell holds an allowed knot, then the knot moves to it, inside the empty cell. All moves together
cost at most 1 in units of (ν thk)² (`shove`). -/

open Set
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral MeasureTheory

variable {f f' : ℝ → ℝ} {n N : ℕ} {α g : ℕ → ℝ} {c : ℕ → ℕ → ℝ} {i j k q m M : ℕ} {X : Fin n → ℝ}

theorem knotSum_mono_on {h h' : ℕ → ℕ → ℕ → ℝ} (hh : ∀ j, On c M j → 0 < j → 0 < prev c j →
    h (prev c (prev c j)) (prev c j) j ≤ h' (prev c (prev c j)) (prev c j) j) :
    knotSum c h M ≤ knotSum c h' M := by
  revert hh
  induction M using chain_ind c with
  | h0 => intro _; simp only [knotSum_zero, le_refl]
  | hs M hM ih =>
    intro hh
    rw [knotSum_pos c h hM, knotSum_pos c h' hM]
    refine add_le_add (ih fun j h1 h2 => hh j ((On.top.step hM).trans h1) h2) ?_
    split_ifs with h0
    · exact hh M On.top hM h0
    · exact le_rfl

/-- Terms at the ends of the bins, sorted by knots. -/
theorem ends_eq (e : ℕ → ℕ → ℕ → ℝ) (h0 : ∀ i j, e i j 0 = 0) (hM : 0 < M) :
    binSum c (fun i j => e i j j - e i j i) M =
      knotSum c (fun i k j => e i k k - e k j k) M + e (prev c M) M M := by
  induction M using chain_ind c with
  | h0 => omega
  | hs M _ ih =>
    rw [binSum_pos _ _ hM, knotSum_pos _ _ hM]
    rcases Nat.eq_zero_or_pos (prev c M) with h | h
    · rw [ite_eq_right (by omega), h, binSum_zero, knotSum_zero, h0]; ring
    · rw [ih h, ite_eq_left h]; ring

/-- One bin with both ends moved by at most one cell, in units of r. -/
theorem moved_noise {L v x x' s r : ℝ} (hL : 4 ≤ L) (hr : 0 < r) (hv : |v| ≤ 2) (hx : |x| ≤ r/32)
    (hx' : |x'| ≤ r/32) (hs : |s| ≤ r/4) : (x' - x - s*v)^2/(L+v) ≤ r^2*(1/L) := by
  have hv' := (abs_le.1 hv).1
  have h1 : |x' - x - s*v| ≤ r*(9/16) := by
    have h2 : |s*v| ≤ r/4*2 := by rw [abs_mul]; exact mul_le_mul hs hv (abs_nonneg _) (by positivity)
    exact (abs_sub _ _).trans ((add_le_add (abs_sub _ _) h2).trans (by linarith))
  have h3 : (x' - x - s*v)^2 ≤ r^2*(1/2) := by
    have := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    have : 0 ≤ r^2 := sq_nonneg r
    linarith
  rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
  have : 0 < r^2 := by positivity
  calc _ ≤ r^2*(1/2)*L := mul_le_mul_of_nonneg_right h3 (by linarith)
    _ ≤ r^2*(L+v) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) this.le

/-- The two bins at a knot that moves inside an empty cell. -/
theorem moved_first {a s a' s' u y z φ r : ℝ} (hr : 0 < r) (hu : |u| ≤ 1) (hy : |y| ≤ r/32)
    (ha : |a| ≤ r/32) (ha' : |a'| ≤ r/32) (hs : |s| ≤ r/4) (hs' : |s'| ≤ r/4) (h1 : |a' - a| ≤ r*φ)
    (h2 : |s' - s| ≤ r*φ) : first a s u (-y) y z - first a' s' u (-y) y z ≤ r^2*φ := by
  have hφ : 0 ≤ r*φ := (abs_nonneg _).trans h1
  have e : first a s u (-y) y z - first a' s' u (-y) y z =
      (s' - s)*(2*y + (s+s')*u) + (a' - a)*(2*y - (a+a')*u) := by unfold first; ring
  have b {p q R : ℝ} (hp : |p| ≤ R) (hq : |q| ≤ R) : |(p+q)*u| ≤ 2*R := by
    rw [abs_mul]
    have : |p+q| ≤ 2*R := (abs_add_le _ _).trans (by linarith)
    exact (mul_le_mul this hu (abs_nonneg _) ((abs_nonneg _).trans this)).trans (by linarith)
  have y2 : |2*y| ≤ r/16 := by rw [abs_mul, abs_two]; linarith
  have k1 : |2*y + (s+s')*u| ≤ r*(9/16) :=
    (abs_add_le _ _).trans ((add_le_add y2 (b hs hs')).trans (by linarith))
  have k2 : |2*y - (a+a')*u| ≤ r*(1/8) :=
    (abs_sub _ _).trans ((add_le_add y2 (b ha ha')).trans (by linarith))
  rw [e]
  calc _ ≤ |(s' - s)*(2*y + (s+s')*u)| + |(a' - a)*(2*y - (a+a')*u)| :=
        (le_abs_self _).trans (abs_add_le _ _)
    _ ≤ r*φ*(r*(9/16)) + r*φ*(r*(1/8)) := by rw [abs_mul, abs_mul]; gcongr
    _ ≤ r^2*φ := by
      have : 0 ≤ r*(r*φ) := by positivity
      nlinarith

/-- No observations between two points of an empty cell. -/
theorem empty_part (hD : Dens f f') (hn : 0 < n) (hN : 0 < N) {l : ℕ} (hl : l < N) (h : ¬ occ X N l)
    {p q : ℝ} (hp : (l:ℝ) ≤ p) (hpq : p ≤ q) (hq : q ≤ l+1) :
    noiAt f X N q - noiAt f X N p = -(levAt f n N q - levAt f n N p) ∧
      0 ≤ levAt f n N q - levAt f n N p ∧
      levAt f n N q - levAt f n N p ≤ nu n N * thk f' / 32 * (q-p) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hν := nu_pos hn hN
  have hν2 := nu_sq n N
  have l0 : (0:ℝ) ≤ l := by positivity
  have hle : p/N ≤ q/N := by gcongr
  have hq1 : q/N ≤ 1 := by
    rw [div_le_one hN']
    have : (l:ℝ)+1 ≤ N := by exact_mod_cast hl
    linarith
  have e0 : levAt f n N q - levAt f n N p = nu n N * (N * (prim f (q/N) - prim f (p/N))) := by
    unfold levAt; ring
  have m1 := sub_nonneg.2 (hD.mono hle)
  have m2 : prim f (q/N) - prim f (p/N) ≤ top f' * (q/N - p/N) := dens_mass_le hD (div_nonneg (by linarith) hN'.le) hle hq1
  rw [e0]
  refine ⟨?_, by positivity, ?_⟩
  · rw [noiAt_sub hpq (by linarith), dev_eq hn]
    have : ∀ i, (Ico (p/N) (q/N)).indicator (fun _ => (1:ℝ)) (X i) = 0 := fun i =>
      indicator_of_notMem (fun hi => h ⟨i, by
        refine ⟨le_trans ?_ hi.1, hi.2.trans_le ?_⟩
        · unfold gp; gcongr
        · unfold gp; push_cast; gcongr⟩) _
    simp only [this, zero_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [div_eq_iff hν.ne']
    have : nu n N * (N * (prim f (q/N) - prim f (p/N))) * nu n N =
        nu n N^2 * N * (prim f (q/N) - prim f (p/N)) := by ring
    rw [neg_mul, this, hν2]; field_simp
  · have e : nu n N * thk f' / 32 * (q-p) = nu n N * (N * (top f' * (q/N - p/N))) := by
      unfold thk; field_simp
    rw [e]
    gcongr

variable (hD : Dens f f') (hn : 0 < n) (hN0 : 0 < N) (h1 : ∀ x, 1 < x → f' x = 0)
  (hX : Unit X)
include hD hn hN0 h1 hX

/-- No flagged point is a knot. -/
theorem not_flagged (hq : On (rul f f' ∅ X N) N q) (hq0 : 0 < q) : ¬ Flag X N q := by
  intro hF
  have pos : ∀ i j, i < j → 0 ≤ rul f f' ∅ X N i j := fun i j hij => by
    have := len_pos hij
    have := base_nonneg (al f f' N) (ga f f' X N) hij
    have := price_nonneg ∅ X N i; have := price_nonneg ∅ X N j
    unfold rul ruled pen; positivity
  have a1 := binSum_tail (rul f f' ∅ X N) hq
  rw [binSum_self, binSum_self] at a1
  have a2 : 0 ≤ binSum (rul f f' ∅ X N) (fun i j => if q ≤ i then rul f f' ∅ X N i j else 0) N :=
    binSum_nonneg fun i j hij _ => by split_ifs; exacts [pos i j hij, le_rfl]
  have a3 := opt_prev (rul f f' ∅ X N) hq0
  have a4 := opt_nonneg pos (prev (rul f f' ∅ X N) q)
  have hp := prev_lt (rul f f' ∅ X N) hq0
  have a5 : (N:ℝ) + 2 ≤ rul f f' ∅ X N (prev (rul f f' ∅ X N) q) q := by
    have := len_pos hp
    have b1 := base_nonneg (al f f' N) (ga f f' X N) hp
    have b2 := price_nonneg ∅ X N (prev (rul f f' ∅ X N) q)
    have b3 : price ∅ X N q = N + 2 := by unfold price; exact ite_eq_left ⟨hF, Finset.notMem_empty _⟩
    have b4 : 0 ≤ 1 * (1/((q:ℝ) - prev (rul f f' ∅ X N) q)) := by positivity
    unfold rul ruled pen at *; linarith
  have a6 := opt_le_one (rul f f' ∅ X N) hN0
  have a7 : rul f f' ∅ X N 0 N ≤ N + 1 := by
    have b1 : price ∅ X N 0 = 0 := by unfold price; exact ite_eq_right fun h => absurd h.1.1 (lt_irrefl 0)
    have b2 : price ∅ X N N = 0 := by unfold price; exact ite_eq_right fun h => flag_end hN0 hX le_rfl h.1
    have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN0
    have b3 : 1/((N:ℝ) - (0:ℕ)) ≤ 1 := by
      rw [Nat.cast_zero, sub_zero, div_le_one (by positivity)]; exact hN'
    have b4 : psum (fun l => al f f' N l ^ 2) N - psum (fun l => al f f' N l ^ 2) 0 ≤ N := by
      rw [psum_sub _ (Nat.zero_le N)]
      refine (Finset.sum_le_card_nsmul _ _ 1 fun l hl => ?_).trans (by simp)
      have := al_mem hD l (Finset.mem_Ico.1 hl).2
      nlinarith
    have b5 : ((psum (ga f f' X N) N - psum (ga f f' X N) 0)^2 -
        (psum (al f f' N) N - psum (al f f' N) 0)^2)/((N:ℝ) - (0:ℕ)) ≤ 0 := by
      rw [ga_total hD hn hN0 hX, psum_zero, sub_self, zero_pow two_ne_zero, zero_sub]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by simp)
    unfold rul ruled pen base
    rw [b1, b2]; linarith
  linarith

/-- **The best allowed knots.** Every closed cell of the grid with N cells holds a point of S. -/
theorem shove {S : Set ℝ} (hN4 : 4 ≤ N) (h0 : (0:ℝ) ∈ S) (hS1 : (1:ℝ) ∈ S)
    (hS : ∀ l < N, ∃ p : ℝ, (l:ℝ) ≤ p ∧ p ≤ l+1 ∧ p/N ∈ S) :
    n * knotLoss f X S ≤ (nu n N * thk f')^2 * (opt (rul f f' ∅ X N) N + 1) + rest f n N N := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN0
  have hN4' : (4:ℝ) ≤ N := by exact_mod_cast hN4
  have hν := nu_pos hn hN0
  have hκ := thk_ge f'
  set r := nu n N * thk f' with hr
  have hr0 : 0 < r := by positivity
  set c := rul f f' ∅ X N with hc
  set α := al f f' N with hα
  set g := ga f f' X N with hg
  have hV := var_al hD hN0 h1
  have eα : lev f n N = fun l => r * α l := by
    funext l; simp only [hα, hr, al, lev_mea]; field_simp
  have eg : noi f X N = fun l => r * g l := by
    rw [noi_exc hn hN0]; funext l; simp only [hg, hr, ga]; field_simp
  have slope_scale (h : ℕ → ℝ) (i j : ℕ) : MeshExcess.slope (fun l => r * h l) i j = r * MeshExcess.slope h i j := by
    unfold MeshExcess.slope; rw [psum_scale, psum_scale]; ring
  -- where a knot goes
  have go (q : ℕ) (hq : On c N q) (hq0 : 0 < q) (hqN : q < N) : ∃ p : ℝ, p/N ∈ S ∧ |p - q| ≤ 1 ∧
      noiAt f X N p - noiAt f X N q = -(levAt f n N p - levAt f n N q) ∧
      |levAt f n N p - levAt f n N q| ≤ r/32 := by
    by_cases h3 : occ X N q
    · have h4 : ¬ occ X N (q-1) := fun h => not_flagged hD hn hN0 h1 hX hq hq0 ⟨hq0, h, h3⟩
      obtain ⟨p, p1, p2, p3⟩ := hS (q-1) (by omega)
      have e : ((q-1:ℕ):ℝ) + 1 = q := by exact_mod_cast Nat.sub_add_cancel hq0
      obtain ⟨a1, a2, a3⟩ := empty_part hD hn hN0 (by omega) h4 p1 (p2.trans e.le) e.ge
      rw [e] at p2
      refine ⟨p, p3, by rw [abs_le]; constructor <;> linarith, by linarith, ?_⟩
      have : r/32*(q-p) ≤ r/32*1 := by gcongr; linarith
      rw [abs_le]; constructor <;> linarith
    · obtain ⟨p, p1, p2, p3⟩ := hS q hqN
      obtain ⟨a1, a2, a3⟩ := empty_part hD hn hN0 hqN h3 le_rfl p1 p2
      refine ⟨p, p3, by rw [abs_le]; constructor <;> linarith, by linarith, ?_⟩
      have : r/32*(p-q) ≤ r/32*1 := by gcongr; linarith
      rw [abs_le]; constructor <;> linarith
  have ex (q : ℕ) : ∃ p : ℝ, On c N q → (p/N ∈ S ∧ |p - q| ≤ 1 ∧
      noiAt f X N p - noiAt f X N q = -(levAt f n N p - levAt f n N q) ∧
      |levAt f n N p - levAt f n N q| ≤ r/32) ∧ (q = 0 ∨ q = N → p = q) := by
    by_cases hq : On c N q
    swap
    · exact ⟨0, fun h => absurd h hq⟩
    by_cases hq' : q = 0 ∨ q = N
    · refine ⟨q, fun _ => ⟨⟨?_, by simp, by simp, by simp; positivity⟩, fun _ => rfl⟩⟩
      rcases hq' with rfl | rfl
      · simpa using h0
      · rwa [div_self hN'.ne']
    · have := hq.le
      obtain ⟨p, hp⟩ := go q hq (by omega) (by omega)
      exact ⟨p, fun _ => ⟨hp, fun h => absurd h hq'⟩⟩
  choose ρ hρ using ex
  have onN : On c N N := On.top
  have on0 : On c N 0 := by
    obtain ⟨j, j1, j2, j3⟩ := hit c (show 0 < 1 by norm_num) (show 1 ≤ N by omega)
    have := j1.step (by omega : 0 < j)
    rwa [show prev c j = 0 by omega] at this
  have ρ0 : ρ 0 = 0 := by simpa using (hρ 0 on0).2 (Or.inl rfl)
  have ρN : ρ N = N := (hρ N onN).2 (Or.inr rfl)
  -- length of the bins
  have len (j : ℕ) (hj : On c N j) (hj0 : 0 < j) : (4:ℝ) ≤ (j:ℝ) - prev c j := by
    have hp := prev_lt c hj0
    have hl := len_pos hp
    have inv {x : ℝ} (hx : 0 < x) (h : 1/x ≤ 1/4) : 4 ≤ x := (one_div_le_one_div hx (by norm_num)).1 h
    rcases Nat.eq_zero_or_pos (prev c j) with h2 | h2
    · rcases hj.le.eq_or_lt with h3 | h3
      · rw [h2, h3]; simpa using hN4'
      · obtain ⟨j', o1, o2, o3, -⟩ := hj.next h3
        have h4 := knot_opt c o2 (by omega)
        rw [o3] at h4
        have h5 := prev_lt c o2
        have h6 := rul_long hD hn hN0 h1 hX hp (by omega) o1.le h4
        have : 0 < 1/((j':ℝ) - j) := one_div_pos.2 (len_pos (by omega))
        exact inv hl (by linarith)
    · have h4 := knot_opt c hj0 h2
      have h6 := rul_long hD hn hN0 h1 hX (prev_lt c h2) hp hj.le h4
      have : 0 < 1/((prev c j:ℝ) - prev c (prev c j)) := one_div_pos.2 (len_pos (prev_lt c h2))
      exact inv hl (by linarith)
  have inc (j : ℕ) (hj : On c N j) (hj0 : 0 < j) : ρ (prev c j) < ρ j := by
    have h2 := len j hj hj0
    have h3 := (abs_le.1 (hρ j hj).1.2.1).1
    have h4 := (abs_le.1 (hρ _ (hj.step hj0)).1.2.1).2
    linarith
  have slg (j : ℕ) (hj : On c N j) (hj0 : 0 < j) :
      |MeshExcess.slope (noi f X N) (prev c j) j| ≤ r/4 := by
    have := rul_slope hD hn hN0 h1 hX hj hj0
    rw [eg, slope_scale, abs_mul, abs_of_pos hr0]
    have := mul_le_mul_of_nonneg_left this hr0.le
    linarith
  have sla (j : ℕ) (hj : On c N j) (hj0 : 0 < j) :
      |MeshExcess.slope (lev f n N) (prev c j) j| ≤ r/32 := by
    have h2 := slope_mem (al_mem hD) (prev_lt c hj0) hj.le
    rw [eα, slope_scale, abs_mul, abs_of_pos hr0, abs_of_nonneg h2.1]
    have := mul_le_mul_of_nonneg_left h2.2 hr0.le
    linarith
  -- the moved chain
  let e (i j q : ℕ) : ℝ := first (MeshExcess.slope (lev f n N) i j) (MeshExcess.slope (noi f X N) i j)
    (ρ q - q) (noiAt f X N (ρ q) - noiAt f X N q) (levAt f n N (ρ q) - levAt f n N q)
    (sqAt f n N (ρ q) - psum (fun l => lev f n N l ^ 2) q)
  have s1 := menu_chain (c := c) hD.cont hn hN0 X ρ0 ρN (fun j hj hj0 => (inc j hj hj0).le)
    fun q hq => (hρ q hq).1.1
  have s2 : binSum c (fun i j => if ρ i = ρ j then 0 else binAt f X N (ρ i) (ρ j)) N ≤
      binSum c (fun i j => r^2 * c i j + (e i j j - e i j i)) N := by
    refine binSum_mono_on fun j hj hj0 => ?_
    have h2 := inc j hj hj0
    have hj' := hj.step hj0
    rw [ite_eq_right h2.ne]
    refine (binAt_le (prev_lt c hj0) h2 X).trans ?_
    obtain ⟨-, u1, x1, y1⟩ := (hρ j hj).1
    obtain ⟨-, u2, x2, y2⟩ := (hρ _ hj').1
    have h3 := moved_noise (v := (ρ j - j) - (ρ (prev c j) - prev c j)) (len j hj hj0) hr0
      ((abs_sub _ _).trans (by linarith)) (x := noiAt f X N (ρ (prev c j)) - noiAt f X N (prev c j))
      (x' := noiAt f X N (ρ j) - noiAt f X N j) (by rw [x2, abs_neg]; exact y2)
      (by rw [x1, abs_neg]; exact y1) (slg j hj hj0)
    rw [show ((j:ℝ) - prev c j) + ((ρ j - j) - (ρ (prev c j) - prev c j)) = ρ j - ρ (prev c j) by ring] at h3
    have h4 : base (lev f n N) (noi f X N) (prev c j) j + r^2*(1/((j:ℝ) - prev c j)) ≤ r^2 * c (prev c j) j := by
      have p1 := price_nonneg ∅ X N (prev c j)
      have p2 := price_nonneg ∅ X N j
      have e1 : c (prev c j) j = base α g (prev c j) j + 1*(1/((j:ℝ) - prev c j)) +
        (price ∅ X N (prev c j) + price ∅ X N j) := rfl
      rw [eα, eg, base_scale, e1]
      have : 0 ≤ r^2 * (price ∅ X N (prev c j) + price ∅ X N j) := by positivity
      linarith
    simp only [e]
    linarith
  rw [binSum_add, binSum_mul, binSum_self] at s2
  have s5 := ends_eq (c := c) (M := N) e (fun i j => by
    simp only [e, ρ0, first, Nat.cast_zero, sub_self, psum_zero]; simp [sqAt]) hN0
  have s6 : knotSum c (fun i k j => e i k k - e k j k) N ≤ knotSum c (fun i k j => r^2 * ph α i k j) N := by
    refine knotSum_mono_on fun j hj hj0 hp0 => ?_
    have hj' := hj.step hj0
    have h3 := prev_lt c hj0
    have h4 := prev_lt c hp0
    obtain ⟨-, u1, x1, y1⟩ := (hρ _ hj').1
    simp only [e]
    rw [x1]
    refine moved_first hr0 u1 y1 (sla _ hj' hp0) (sla _ hj hj0) (slg _ hj' hp0) (slg _ hj hj0) ?_ ?_
    · rw [eα, slope_scale, slope_scale, ← mul_sub, abs_mul, abs_of_pos hr0]
      exact mul_le_mul_of_nonneg_left (jump_le h4 h3) hr0.le
    · rw [eg, slope_scale, slope_scale, ← mul_sub, abs_mul, abs_of_pos hr0]
      exact mul_le_mul_of_nonneg_left (ruled_knot (price_nonneg ∅ X N _) h4 h3 (knot_opt c hj0 hp0)).1 hr0.le
  rw [knotSum_mul c (ph α)] at s6
  have s7 := ph_sum c α N
  have s8 : e (prev c N) N N = rest f n N N := by
    simp only [e, ρN, first, sub_self, sqAt_nat]; ring
  have s9 : r^2 * knotSum c (ph α) N ≤ r^2 * 1 := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg r)
  linarith

end OracleCount.MenuOrder

module
public import Penalised.FastScanExchange
public import Penalised.FastScanReflection
import Mathlib.Tactic

/-! Exchange the bridges on a regular mesh. The first path keeps the
coarse increments. The second keeps the fine fluctuations. Both errors
are controlled simultaneously by cell oscillations of the input pair. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanMeshSwap
open MeasureTheory ProbabilityTheory Real Set Filter ScanExchange ScanReflection
open OracleCount.Penalised.Local
open scoped NNReal

variable {h τ s t M y L K : ℝ} {i n : ℕ} {q : Path × Path}

def cell (hh : 0 < h) (i : ℕ) : Cell where
  left := i*h
  right := (↑(i+1) : ℝ)*h
  nonneg := by positivity
  lt := by push_cast; linarith

def mesh (hh : 0 < h) (n : ℕ) := (List.range n).map (cell hh)

def count (τ h : ℝ) : ℕ := ⌈τ/h⌉₊

def swap (hh : 0 < h) (n : ℕ) := exchange (mesh hh n)

theorem swap_law (hh : 0 < h) (n : ℕ) : MeasurePreserving (swap hh n) law law :=
  exchange_law _

theorem cell_mem (hh : 0 < h) (hi : i < n) : cell hh i ∈ mesh hh n :=
  List.mem_map_of_mem (List.mem_range.mpr hi)

theorem mesh_separated (hh : 0 < h) (n : ℕ) : separated (mesh hh n) := by
  refine List.pairwise_map.mpr (List.pairwise_lt_range.imp ?_)
  intro i j hij
  have hm : (↑(i+1) : ℝ)*h ≤ j*h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hh.le
  exact disjoint_left.mpr fun t hi hj => (not_lt.mpr hm) (hj.1.trans hi.2)

theorem width (hh : 0 < h) (i : ℕ) : (cell hh i).right - (cell hh i).left = h := by
  simp [cell,add_mul]

theorem count_pos (hh : 0 < h) (ht : 0 < τ) : 0 < count τ h :=
  Nat.ceil_pos.mpr (div_pos ht hh)

theorem covers (hh : 0 < h) (τ : ℝ) : τ ≤ count τ h * h :=
  (div_le_iff₀ hh).mp (Nat.le_ceil _)

theorem count_lt (hh : 0 < h) (ht : 0 < τ) : (count τ h : ℝ) < τ/h + 1 :=
  Nat.ceil_lt_add_one (div_nonneg ht.le hh.le)

theorem locate (hh : 0 < h) (hn : 0 < n) (ht : t ∈ Icc 0 (n*h)) :
    ∃ i < n, t ∈ Icc (cell hh i).left (cell hh i).right := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases ha : n*h ≤ t
    · exact ⟨n,Nat.lt_succ_self _,ha,ht.2⟩
    have hp : n ≠ 0 := by
      rintro rfl
      simp [ht.1] at ha
    obtain ⟨i,hi,he⟩ := ih (Nat.pos_of_ne_zero hp) ⟨ht.1,(not_le.mp ha).le⟩
    exact ⟨i,hi.trans (Nat.lt_succ_self n),he⟩

theorem knot (hh : 0 < h) (hn : 0 < n) (hi : i ≤ n) (q : Path × Path) :
    (swap hh n q).1 (i*h) = q.1 (i*h) ∧ (swap hh n q).2 (i*h) = q.2 (i*h) := by
  rcases lt_or_eq_of_le hi with hlt|rfl
  · have he := exchange_ends (mesh_separated hh n) (cell_mem hh hlt) q
    exact ⟨he.1,he.2.2.1⟩
  cases i with
  | zero => omega
  | succ i =>
    have he := exchange_ends (mesh_separated hh (i+1)) (cell_mem hh (Nat.lt_succ_self i)) q
    exact ⟨he.2.1,he.2.2.2⟩

def oscillation (c : Cell) (M : ℝ) (W : Path) : Prop :=
  ∀ x ∈ Icc c.left c.right, ∀ y ∈ Icc c.left c.right, |W x - W y| ≤ M

def controlled (hh : 0 < h) (n : ℕ) (M : ℝ) : Set (Path × Path) :=
  {q | ∀ i < n, oscillation (cell hh i) M q.1 ∧ oscillation (cell hh i) M q.2}

theorem bridge_bound {c : Cell} {W : Path} (hw : oscillation c M W)
    (ht : t ∈ Icc c.left c.right) : |bridge c W t| ≤ M := by
  let α := (t-c.left)/(c.right-c.left)
  have hd := sub_pos.mpr c.lt
  have ha : 0 ≤ α := div_nonneg (sub_nonneg.mpr ht.1) hd.le
  have hb : α ≤ 1 := (div_le_one hd).mpr (sub_le_sub ht.2 le_rfl)
  have he : bridge c W t = (1-α)*(W t - W c.left) + α*(W t - W c.right) := by
    rw [bridge_in c ht]
    unfold α Cell.line
    ring
  rw [he]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hb),abs_of_nonneg ha]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hw t ht c.left ⟨le_rfl,c.lt.le⟩)
    (sub_nonneg.mpr hb)) (mul_le_mul_of_nonneg_left (hw t ht c.right ⟨c.lt.le,le_rfl⟩)
      ha)).trans_eq ?_
  ring

theorem long_bound (hh : 0 < h) (hn : 0 < n) (hq : q ∈ controlled hh n M)
    (ht : t ∈ Icc 0 (n*h)) : |(swap hh n q).1 t - q.1 t| ≤ 2*M := by
  obtain ⟨i,hi,hit⟩ := locate hh hn ht
  rw [swap,long_error (mesh_separated hh n) (cell_mem hh hi) hit q,two_mul]
  exact (abs_sub ..).trans (add_le_add (bridge_bound (hq i hi).2 hit)
    (bridge_bound (hq i hi).1 hit))


theorem line_bound {c : Cell} {W : Path} (hw : oscillation c M W) (hst : s ≤ t) :
    |c.line W t - c.line W s| ≤ M*(t-s)/(c.right-c.left) := by
  have hd := sub_pos.mpr c.lt
  have he : c.line W t - c.line W s =
      (W c.right-W c.left) * (t-s)/(c.right-c.left) := by
    unfold Cell.line
    ring
  rw [he,abs_div,abs_mul,abs_of_nonneg (sub_nonneg.mpr hst),abs_of_pos hd]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (hw c.right ⟨c.lt.le,le_rfl⟩ c.left ⟨le_rfl,c.lt.le⟩) (sub_nonneg.mpr hst)) hd.le

private theorem join_cells (hh : 0 < h) (F : ℝ → ℝ)
    (bound : ∀ i < n, ∀ x ∈ Icc (cell hh i).left (cell hh i).right,
      ∀ y ∈ Icc (cell hh i).left (cell hh i).right, x ≤ y → |F y - F x| ≤ K*(y-x)/h)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ n*h) : |F t - F s| ≤ K*(t-s)/h := by
  induction n generalizing t with
  | zero =>
    have h : s = t := by simp at ht; linarith
    simp [h]
  | succ n ih =>
    have prev {u : ℝ} := ih (t := u) (fun i hi => bound i (hi.trans (Nat.lt_succ_self n)))
    rcases le_total t (n*h) with ht'|ht'
    · exact prev hst ht'
    have next := bound n (Nat.lt_succ_self n)
    rcases le_total (n*h) s with h'|h'
    · exact next s ⟨h',hst.trans ht⟩ t ⟨ht',ht⟩ hst
    have h₁ := prev h' le_rfl
    have h₂ := next (n*h) ⟨le_rfl,ht'.trans ht⟩ t ⟨ht',ht⟩ ht'
    rw [show F t - F s = F t - F (n*h) + (F (n*h) - F s) by ring]
    refine (abs_add_le ..).trans ((add_le_add h₂ h₁).trans_eq ?_)
    ring

/-- This estimate also controls intervals crossing any number of mesh
knots. In particular no exception is needed for a short bin straddling
a knot. -/
theorem short_bound (hh : 0 < h) (hq : q ∈ controlled hh n M)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ n*h) :
    |((swap hh n q).2 t - (swap hh n q).2 s) - (q.1 t - q.1 s)| ≤ 2*M*(t-s)/h := by
  rw [sub_sub_sub_comm]
  refine join_cells hh (fun x => (swap hh n q).2 x - q.1 x) ?_ hs hst ht
  intro i hi x hx y hy hxy
  simp only [swap,short_error (mesh_separated hh n) (cell_mem hh hi) hx,
    short_error (mesh_separated hh n) (cell_mem hh hi) hy]
  rw [sub_sub_sub_comm]
  refine (abs_sub ..).trans ((add_le_add (line_bound (hq i hi).2 hxy)
    (line_bound (hq i hi).1 hxy)).trans_eq ?_)
  rw [width]
  ring

theorem on_tile (hh : 0 < h) (ht : 0 < τ) (hq : q ∈ controlled hh (count τ h) M) :
    (∀ t ∈ Icc 0 τ, |(swap hh (count τ h) q).1 t - q.1 t| ≤ 2*M) ∧
    ∀ s t, 0 ≤ s → s ≤ t → t ≤ τ →
      |((swap hh (count τ h) q).2 t - (swap hh (count τ h) q).2 s) -
        (q.1 t - q.1 s)| ≤ 2*M*(t-s)/h :=
  ⟨fun _ h => long_bound hh (count_pos hh ht) hq ⟨h.1,h.2.trans (covers hh _)⟩,
    fun _ _ hs hst ht => short_bound hh hq hs hst (ht.trans (covers hh _))⟩


theorem osc_meas (c : Cell) (M : ℝ) : MeasurableSet {W | oscillation c M W} := by
  apply MeasurableSet.of_compl
  apply IsOpen.measurableSet
  refine isOpen_iff_forall_mem_open.mpr ?_
  intro W h
  change ¬oscillation c M W at h
  unfold oscillation at h
  push Not at h
  obtain ⟨x,hx,y,hy,h⟩ := h
  exact ⟨{Y : Path | M < |Y x - Y y|},
    fun Y hY ho => (ho x hx y hy).not_gt hY,
    isOpen_lt continuous_const (by fun_prop),h⟩

theorem controlled_meas (hh : 0 < h) (n : ℕ) (M : ℝ) :
    MeasurableSet (controlled hh n M) := by
  have he : controlled hh n M = ⋂ i, ⋂ (_ : i < n), {q : Path × Path |
        oscillation (cell hh i) M q.1 ∧ oscillation (cell hh i) M q.2} := by
    ext
    simp [controlled]
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    (measurable_fst (osc_meas _ _)).inter (measurable_snd (osc_meas _ _))

theorem single_tail (c : Cell) (hy : 0 ≤ y) :
    wiener.real {W | ¬oscillation c (y * √(c.right-c.left)) W} ≤
      4 * exp (-(1/8)*y^2) := by
  let B := fun r : ℝ≥0 => fun W : Path => W (c.left+r.val) - W c.left
  let T : ℝ≥0 := ⟨c.right-c.left,sub_nonneg.mpr c.lt.le⟩
  have ht : 0 < T := sub_pos.mpr c.lt
  have hb : IsPreBrownianReal B wiener :=
    wiener_brownian.toIsPreBrownianReal.shift ⟨c.left,c.nonneg⟩
  have hm (r) : StronglyMeasurable (B r) :=
    ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).stronglyMeasurable
  have hc (W : Path) : Continuous (B · W) := by unfold B; fun_prop
  obtain ⟨hi,hp⟩ := strip_moment (hb.isFilteredPreBrownianReal_natural hm)
    hc (fun W => by simp [B]) ht (y/4)
  let E := {W | exp (y^2/4) ≤ exp (strip B T (y/4) W)}
  have hE : wiener.real E ≤ 4 * exp (-(1/8)*y^2) := by
    apply le_of_mul_le_mul_left _ (exp_pos (y^2/4))
    refine (mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun _ => (exp_pos _).le) hi _).trans (hp.trans_eq ?_)
    rw [mul_left_comm, ← exp_add]
    congr 2
    ring
  refine le_trans ?_ hE
  refine measureReal_mono ?_
  intro W hW
  have aux (x z : ℝ) (hx : x ∈ Icc c.left c.right) (hz : z ∈ Icc c.left c.right)
      (h : y * √(c.right-c.left) < W z - W x) : W ∈ E := by
    have hs := strip_controls hc
      (x := ⟨x-c.left,sub_nonneg.mpr hx.1⟩) (y := ⟨z-c.left,sub_nonneg.mpr hz.1⟩)
      (T := T) (show x-c.left ≤ c.right-c.left from sub_le_sub hx.2 le_rfl)
      (show z-c.left ≤ c.right-c.left from sub_le_sub hz.2 le_rfl) W
    simp only [B,add_sub_cancel,sub_sub_sub_cancel_right] at hs
    have hd := (le_div_iff₀ (sqrt_pos.mpr (sub_pos.mpr c.lt))).mpr (h.le.trans hs)
    apply exp_le_exp.mpr
    unfold strip
    exact le_trans (le_of_eq (by ring : y^2/4 = y/4*y))
      (mul_le_mul_of_nonneg_left hd (by positivity))
  change ¬oscillation c (y * √(c.right-c.left)) W at hW
  unfold oscillation at hW
  push Not at hW
  obtain ⟨x,hx,z,hz,h⟩ := hW
  rcases lt_abs.mp h with h|h
  · exact aux z x hz hx h
  exact aux x z hx hz (by linarith)


theorem mesh_tail (hh : 0 < h) (n : ℕ) (hy : 0 ≤ y) :
    law.real (controlled hh n (y*√h))ᶜ ≤ 8*n * exp (-(1/8)*y^2) := by
  induction n with
  | zero =>
    have he : controlled hh 0 (y*√h) = univ := by ext; simp [controlled]
    simp [he]
  | succ n ih =>
    let E := {W | ¬oscillation (cell hh n) (y*√h) W}
    have he : MeasurableSet E := (osc_meas _ _).compl
    have hb : wiener.real E ≤ 4 * exp (-(1/8)*y^2) := by
      simpa only [width] using single_tail (cell hh n) hy
    have hu : (controlled hh (n+1) (y*√h))ᶜ ⊆
        (controlled hh n (y*√h))ᶜ ∪ (Prod.fst ⁻¹' E ∪ Prod.snd ⁻¹' E) := by
      intro q hq
      by_cases ha : q ∈ controlled hh n (y*√h)
      · right
        by_contra hn
        apply hq
        intro i hi
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
        · exact ha i hlt
        exact ⟨of_not_not fun h => hn (.inl h),of_not_not fun h => hn (.inr h)⟩
      exact .inl ha
    refine (measureReal_mono hu).trans ((measureReal_union_le ..).trans
      ((add_le_add ih (measureReal_union_le ..)).trans ?_))
    rw [show law.real (Prod.fst ⁻¹' E) = wiener.real E from
      measurePreserving_fst.measureReal_preimage he.nullMeasurableSet,
      show law.real (Prod.snd ⁻¹' E) = wiener.real E from
      measurePreserving_snd.measureReal_preimage he.nullMeasurableSet]
    push_cast
    linarith

theorem log_tail (hh : 0 < h) (n : ℕ) (hL : 1 ≤ L) (hK : 0 ≤ K) :
    law.real (controlled hh n (K*√(h*log L)))ᶜ ≤ 8*n * L^(-(K^2)/8 : ℝ) := by
  have hl := log_nonneg hL
  have he := mesh_tail hh n (mul_nonneg hK (sqrt_nonneg (log L)))
  rw [sqrt_mul hh.le,mul_comm (√h),← mul_assoc]
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hL),mul_pow,sq_sqrt hl] at *
  convert he using 3
  ring


/-- On increments of length at most h² the same error bound is valid
for the standardized difference as for the unstandardized long path. -/
theorem standardized (hh : 0 < h) (hq : q ∈ controlled hh n M)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ n*h) (hd : t-s ≤ h^2) :
    |((swap hh n q).2 t - (swap hh n q).2 s) - (q.1 t - q.1 s)| / √(t-s) ≤ 2*M := by
  have hp := sub_pos.mpr hst
  have he := short_bound hh hq hs hst.le ht
  have hM : 0 ≤ 2*M := by
    have h₁ := (le_div_iff₀ hh).mp ((abs_nonneg _).trans he)
    rw [zero_mul] at h₁
    exact nonneg_of_mul_nonneg_left h₁ hp
  rw [div_le_iff₀ (sqrt_pos.mpr hp)]
  refine he.trans ?_
  rw [div_le_iff₀ hh,mul_assoc (2*M) (√(t-s)) h]
  refine mul_le_mul_of_nonneg_left ?_ hM
  exact le_trans (sq_sqrt hp.le).symm.le (by
    rw [sq]
    exact mul_le_mul_of_nonneg_left ((sqrt_le_iff).mpr ⟨hh.le,hd⟩) (sqrt_nonneg _))

/-- With spacing L⁻³ the two-input failure budget is of order L⁻⁶.
The ceiling in the number of cells is included. -/
theorem tile_tail (hL : 1 ≤ L) (ht : 0 < τ) (hh : h = 1/L^3) (hp : 0 < h) :
    law.real (controlled hp (count τ h) (√72*√(h*log L)))ᶜ ≤ 8*(τ+1)/L^6 := by
  have h₀ := zero_lt_one.trans_le hL
  have hq := log_tail hp (count τ h) hL (sqrt_nonneg 72)
  have hs : (count τ h : ℝ) ≤ (τ+1)*L^3 := by
    refine (count_lt hp ht).le.trans ?_
    rw [hh,div_div_eq_mul_div,div_one,add_mul,one_mul]
    exact add_le_add le_rfl (one_le_pow₀ hL)
  rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 72),
    show -(72:ℝ)/8 = -(↑(9:ℕ) : ℝ) by norm_num,
    Real.rpow_neg h₀.le,Real.rpow_natCast] at hq
  refine hq.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 8)) (by positivity)).trans_eq ?_)
  field_simp

end OracleCount.Penalised.Extreme.Fast.ScanMeshSwap

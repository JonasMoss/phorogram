module
public import BestWidth.Law
public import WidthLog.Key
import Mathlib.Tactic

/-! The best total cost on [0,x] for a real length x. Divided by x it converges in mean. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.BestWidth
open Penalised Penalised.Local

variable {θ p q x : ℝ}

/-- For all large L, some integrable function above F has mean at most c. No measurability of F is
asked for, so for F ≥ 0 this bounds the outer integral. -/
def Dom (F : ℝ → Path → ℝ) (c : ℝ) : Prop :=
  ∀ᶠ L in atTop, ∃ Y : Path → ℝ, Integrable Y wiener ∧ (∀ W, F L W ≤ Y W) ∧ ∫ W, Y W ∂wiener ≤ c

theorem Dom.add {F G : ℝ → Path → ℝ} {a b : ℝ} (hF : Dom F a) (hG : Dom G b) :
    Dom (fun L W => F L W+G L W) (a+b) := by
  filter_upwards [hF,hG] with L ⟨Y,h1,h2,h3⟩ ⟨Z,g1,g2,g3⟩
  exact ⟨fun W => Y W+Z W,h1.add g1,fun W => add_le_add (h2 W) (g2 W),by
    rw [integral_add h1 g1]; exact add_le_add h3 g3⟩

theorem Dom.mul {F : ℝ → Path → ℝ} {a : ℝ} (hF : Dom F a) {k : ℝ} (hk : 0 ≤ k) :
    Dom (fun L W => k*F L W) (k*a) := by
  filter_upwards [hF] with L ⟨Y,h1,h2,h3⟩
  exact ⟨fun W => k*Y W,h1.const_mul k,fun W => mul_le_mul_of_nonneg_left (h2 W) hk,by
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h3 hk⟩

theorem Dom.const (c : ℝ) : Dom (fun _ _ => c) c :=
  Eventually.of_forall fun _ => ⟨fun _ => c,integrable_const c,fun _ => le_rfl,by simp⟩

theorem Dom.mono {F G : ℝ → Path → ℝ} {a b : ℝ} (hF : Dom F a) (hab : a ≤ b)
    (h : ∀ᶠ L in atTop, ∀ W, G L W ≤ F L W) : Dom G b := by
  filter_upwards [hF,h] with L ⟨Y,h1,h2,h3⟩ h4
  exact ⟨Y,h1,fun W => (h4 W).trans (h2 W),h3.trans hab⟩

theorem Dom.sum {ι : Type} (s : Finset ι) {F : ι → ℝ → Path → ℝ} {a : ℝ} (h : ∀ i ∈ s, Dom (F i) a) :
    Dom (fun L W => ∑ i ∈ s, F i L W) (s.card*a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Dom.const 0
  | insert i s hi ih =>
    have h1 := (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine h1.mono (le_of_eq ?_) (Eventually.of_forall fun L W => ?_)
    · rw [Finset.card_insert_of_notMem hi]; push_cast; ring
    · rw [Finset.sum_insert hi]

private theorem budget {a b : ℝ} {l : List Bin} (h : Tiles a b l) : a+l.length ≤ b := by
  induction h with
  | nil => simp
  | cons hab _ ih => rw [List.length_cons,Nat.cast_add,Nat.cast_one]; linarith

theorem exists_min_real (W : Path) (θ p q : ℝ) (hx : 1 ≤ x) :
    ∃ l : List Bin, Tiles 0 x l ∧ ∀ k, Tiles 0 x k → total (cost W θ p q) l ≤ total (cost W θ p q) k := by
  set F := cost W θ p q
  have hx0 : 0 ≤ x := by linarith
  let S := records F x ⌈x⌉₊ ∩ {z | z.1 = 0}
  have hs : IsCompact S := (compact_records F (cost_continuousOn W θ p q) x hx0 _).inter_right
    (isClosed_eq continuous_fst continuous_const)
  have hm (l : List Bin) (h : Tiles 0 x l) : (0,total F l) ∈ S := by
    refine ⟨⟨le_rfl,l,h,?_,rfl⟩,rfl⟩
    have hl := budget h
    rw [zero_add] at hl
    exact_mod_cast hl.trans (Nat.le_ceil x)
  obtain ⟨z,⟨⟨_,l,h,_,ht⟩,hz⟩,hmin⟩ := hs.exists_isMinOn
    ⟨_,hm [(0,x)] (Tiles.cons (by linarith) (Tiles.nil x))⟩ continuous_snd.continuousOn
  change z.1 = 0 at hz
  rw [hz] at h
  exact ⟨l,h,fun k hk => ht.le.trans (hmin (hm k hk))⟩

/-- The least total cost on [0,x]. -/
def least (θ p q x : ℝ) (W : Path) : ℝ := sInf {z | ∃ l, Tiles 0 x l ∧ total (cost W θ p q) l = z}

theorem least_attained (θ p q : ℝ) (hx : 1 ≤ x) (W : Path) :
    ∃ l, Tiles 0 x l ∧ total (cost W θ p q) l = least θ p q x W := by
  obtain ⟨l,hl,h⟩ := exists_min_real W θ p q hx
  refine ⟨l,hl,Eq.symm (IsLeast.csInf_eq ⟨⟨l,hl,rfl⟩,?_⟩)⟩
  rintro _ ⟨k,hk,rfl⟩; exact h k hk

theorem least_le (θ p q : ℝ) (hx : 1 ≤ x) (W : Path) {l : List Bin} (hl : Tiles 0 x l) :
    least θ p q x W ≤ total (cost W θ p q) l := by
  obtain ⟨k,_,h⟩ := exists_min_real W θ p q hx
  exact csInf_le ⟨_,by rintro _ ⟨j,hj,rfl⟩; exact h j hj⟩ ⟨l,hl,rfl⟩

private def near (M : ℕ) (W : Path) := ∑ i ∈ Finset.range 4, stepOsc W (M+i)^2

private theorem near_int (M : ℕ) : Integrable (near M) wiener :=
  integrable_finsetSum _ fun _ _ => (stationary_shift _).integrable_comp_of_integrable sq_integrable

private theorem near_mean (M : ℕ) : ∫ W, near M W ∂wiener = 4*V := by
  unfold near
  rw [integral_finsetSum _ fun i _ => show Integrable (fun W => stepOsc W (M+i)^2) wiener from
    (stationary_shift _).integrable_comp_of_integrable sq_integrable]
  have he (i : ℕ) : (∫ W, stepOsc W (M+i)^2 ∂wiener) = V := integral_shift (M+i) sq_integrable
  simp [he]

private theorem charge_near (W : Path) {M : ℕ} {a b : ℝ} (ha : M ≤ a) (hb : b ≤ M+3) :
    charge W a b ≤ near M W := by
  have e : near M W = ∑ i ∈ Finset.Ico M (M+4), stepOsc W i^2 := by
    rw [Finset.sum_Ico_eq_sum_range]; simp [near]
  rw [e]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (Nat.le_floor ha) ?_)
    fun _ _ _ => sq_nonneg _
  have : ⌊b⌋₊ ≤ M+3 := Nat.floor_le_of_le (by push_cast; linarith)
  omega

theorem Tiles.last {a b c : ℝ} {l : List Bin} (h : Tiles a b l) (hbc : b+1 ≤ c) :
    Tiles a c (l++[(b,c)]) := h.join (Tiles.cons hbc (Tiles.nil c))

private theorem sandwich (hp : 0 ≤ p) (hq : |q| ≤ 1/2) {M : ℕ} (hM : (M:ℝ)+1 ≤ x) (hM' : x ≤ M+2) (W : Path) :
    |least θ p q x W-x*H θ p q| ≤ |value θ p q M W-M*H θ p q|+
      |value θ p q (M+3) W-(M+3)*H θ p q|+(3*|H θ p q|+2*θ^2+p)+600*near M W := by
  have hM0 : (0:ℝ) ≤ M := Nat.cast_nonneg M
  have hx : 1 ≤ x := by linarith
  obtain ⟨l,hl,he⟩ := attained θ p q M W
  have h1 := least_le θ p q hx W (Tiles.last hl hM)
  obtain ⟨k,hk,hk'⟩ := least_attained θ p q hx W
  have h2 := value_le θ p q (n := M+3) W (l := k++[(x,(M:ℝ)+3)])
    (by push_cast; exact Tiles.last hk (by linarith))
  have e (l : List Bin) (e : Bin) : total (cost W θ p q) (l++[e]) = total (cost W θ p q) l+cost W θ p q e := by
    simp [total]
  rw [e] at h1 h2
  rw [hk'] at h2
  have g1 := (bin_coercive W θ hM0 hM hp hq).2
  have g2 := (bin_coercive W θ (by linarith) (show x+1 ≤ (M:ℝ)+3 by linarith) hp hq).2
  have c1 := charge_near W (M := M) (a := M) (b := x) le_rfl (by linarith)
  have c2 := charge_near W (M := M) (a := x) (b := (M:ℝ)+3) (by linarith) le_rfl
  have b0 {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 2) : 2*(θ^2*t^3/12) ≤ 2*θ^2 := by
    have : t^3 ≤ 2^3 := pow_le_pow_left₀ h0 h 3
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg θ)]
  have b1 := b0 (t := x-M) (by linarith) (by linarith)
  have b2 := b0 (t := (M:ℝ)+3-x) (by linarith) (by linarith)
  unfold bias at g1 g2
  have a1 := le_abs_self (value θ p q M W-M*H θ p q)
  have a2 := neg_abs_le (value θ p q (M+3) W-(M+3)*H θ p q)
  have a3 := abs_nonneg (value θ p q M W-M*H θ p q)
  have a4 := abs_nonneg (value θ p q (M+3) W-(M+3)*H θ p q)
  set h := H θ p q
  have d (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 3) : |t*h| ≤ 3*|h| := by
    rw [abs_mul,abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_right h1 (abs_nonneg h)
  have d1 := abs_le.mp (d (x-M) (by linarith) (by linarith))
  have d2 := abs_le.mp (d ((M:ℝ)+3-x) (by linarith) (by linarith))
  dsimp only at g1 g2
  rw [abs_le]
  constructor
  · linarith [d2.1,d2.2]
  · linarith [d1.1,d1.2]

/-- **The least cost per unit of length converges in mean, along real lengths.** -/
theorem least_l1 (θ : ℝ) (hp : 0 ≤ p) (hq : |q| ≤ 1/2) {ε : ℝ} (hε : 0 < ε) :
    Dom (fun x W => |least θ p q x W/x-H θ p q|) ε := by
  set h := H θ p q
  have hV := V_nonneg
  let A (n : ℕ) := ∫ W, |value θ p q n W/n-h| ∂wiener
  have hA : Tendsto A atTop (𝓝 0) := value_l1 θ hp hq
  have hfl : Tendsto (fun x : ℝ => ⌊x⌋₊-1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp tendsto_nat_floor_atTop
  let C := 3*|h|+2*θ^2+p+600*(4*V)
  have ht : Tendsto (fun x : ℝ => A (⌊x⌋₊-1)+2*A (⌊x⌋₊-1+3)+C/x) atTop (𝓝 (0+2*0+0)) :=
    ((hA.comp hfl).add ((hA.comp ((tendsto_add_atTop_nat 3).comp hfl)).const_mul 2)).add
      (tendsto_const_nhds.div_atTop tendsto_id)
  rw [mul_zero,add_zero,add_zero] at ht
  filter_upwards [ht.eventually_lt_const hε,eventually_ge_atTop 2] with x hx hx2
  set M := ⌊x⌋₊-1
  have hx0 : 0 < x := by linarith
  have hfl1 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx2)
  have eM : (M:ℝ)+1 = ⌊x⌋₊ := by
    have : M+1 = ⌊x⌋₊ := by omega
    exact_mod_cast this
  have hM1 : (M:ℝ)+1 ≤ x := by rw [eM]; exact Nat.floor_le hx0.le
  have hM2 : x ≤ M+2 := by have := Nat.lt_floor_add_one x; linarith
  have hM0 : (0:ℝ) < M := by
    have : 0 < M := by omega
    exact_mod_cast this
  have i1 (n : ℕ) : Integrable (fun W => |value θ p q n W/n-h|) wiener :=
    (((value_int θ hp hq n).div_const _).sub (integrable_const h)).abs
  have e1 (n : ℕ) (hn : (0:ℝ) < n) (W : Path) : |value θ p q n W-n*h| = n*|value θ p q n W/n-h| := by
    rw [← abs_of_pos hn,← abs_mul,abs_of_pos hn]; congr 1; field_simp
  refine ⟨fun W => |value θ p q M W/M-h|+2*|value θ p q (M+3) W/(M+3:ℕ)-h|+
    ((3*|h|+2*θ^2+p)+600*near M W)/x,?_,fun W => ?_,?_⟩
  · exact ((i1 M).add ((i1 (M+3)).const_mul 2)).add
      (((integrable_const _).add ((near_int M).const_mul 600)).div_const x)
  · have g := sandwich (θ := θ) hp hq hM1 hM2 W
    change _ ≤ |value θ p q M W-M*h|+|value θ p q (M+3) W-(M+3)*h|+_+_ at g
    have e2 := e1 (M+3) (by push_cast; linarith) W
    rw [show ((M+3:ℕ):ℝ)*h = (M+3)*h by push_cast; ring] at e2
    rw [e1 M hM0 W,e2] at g
    have e3 : least θ p q x W/x-h = (least θ p q x W-x*h)/x := by field_simp
    rw [e3,abs_div,abs_of_pos hx0,div_le_iff₀ hx0,add_mul,div_mul_cancel₀ _ hx0.ne']
    set u := |value θ p q M W/M-h|
    set v := |value θ p q (M+3) W/(M+3:ℕ)-h|
    have hu : 0 ≤ u := abs_nonneg _
    have hv : 0 ≤ v := abs_nonneg _
    have k1 : (M:ℝ)*u ≤ x*u := by gcongr; linarith
    have k2 : ((M+3:ℕ):ℝ)*v ≤ (2*x)*v := by gcongr; push_cast; linarith
    linarith
  · rw [integral_add (by exact (i1 M).add ((i1 (M+3)).const_mul 2))
      (by exact ((integrable_const _).add ((near_int M).const_mul 600)).div_const x),
      integral_add (i1 M) ((i1 (M+3)).const_mul 2),integral_const_mul,integral_div,
      integral_add (integrable_const _) ((near_int M).const_mul 600),integral_const_mul,near_mean,
      integral_const,probReal_univ,one_smul]
    exact hx.le

end OracleCount.BestWidth

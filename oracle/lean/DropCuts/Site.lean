module
public import DropCuts.Pieces
import Mathlib.Tactic

/-! A site is good if the path is nearly flat there and has a large increment of each sign.
The chance of a bad site is small if the width and the price are small enough. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.DropCuts
open Penalised.Local BestWidth
open Penalised.Extreme.Fast.WienerClock (look law amp amp_int amp_avg point)
open Penalised.Extreme.Fast.ScanCompact (signed signed_meas)

variable {W V : Path} {σ w d D h ω : ℝ} {n k : ℕ}

theorem jump_open (σ w d D u : ℝ) : IsOpen {W : Path | Jump σ w d D u W} := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro W ⟨s,t,h1,h2,h3,h4,h5⟩
  exact ⟨{X : Path | w*√(t-s) < σ*(X t-X s)},fun X hX => ⟨s,t,h1,h2,h3,h4,hX⟩,
    isOpen_lt continuous_const (by fun_prop),h5⟩

/-- The good paths at a site. -/
def Good (ω w d D : ℝ) : Set Path :=
  {V | (∀ x ∈ Icc 0 D, |V x-V 0| ≤ ω) ∧ Jump 1 w d D 0 V ∧ Jump (-1) w d D 0 V}

theorem good_measurable (ω w d D : ℝ) : MeasurableSet (Good ω w d D) := by
  have h : IsClosed {V : Path | ∀ x ∈ Icc 0 D, |V x-V 0| ≤ ω} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  exact h.measurableSet.inter
    ((jump_open 1 w d D 0).measurableSet.inter (jump_open (-1) w d D 0).measurableSet)

/-- Only increments on [0,D] matter. -/
theorem good_congr (hd : 0 < d) (e : ∀ x ∈ Icc 0 D, V x-V 0 = W x-W 0) (h : V ∈ Good ω w d D) :
    W ∈ Good ω w d D := by
  have j (σ : ℝ) : Jump σ w d D 0 V → Jump σ w d D 0 W := by
    rintro ⟨s,t,h1,h2,h3,h4,h5⟩
    have e1 := e s ⟨by linarith,by linarith⟩
    have e2 := e t ⟨by linarith,by linarith⟩
    refine ⟨s,t,h1,h2,h3,h4,?_⟩
    rwa [show W t-W s = V t-V s by linarith]
  exact ⟨fun x hx => by rw [← e x hx]; exact h.1 x hx,j _ h.2.1,j _ h.2.2⟩

theorem good_flat (hh : D ≤ h) (hg : piece h k W ∈ Good ω w d D) {x : ℝ} (h0 : k*h ≤ x) (h1 : x ≤ k*h+D) :
    |W x-W (k*h)| ≤ ω := by
  have hx := hg.1 (x-k*h) ⟨by linarith,by linarith⟩
  rw [piece_eq W k (by linarith) (by linarith),piece_eq W k le_rfl (by linarith)] at hx
  simpa using hx

theorem good_jump (hd : 0 < d) (hh : D ≤ h) (hj : Jump σ w d D 0 (piece h k W)) : Jump σ w d D (k*h) W := by
  obtain ⟨s,t,h1,h2,h3,h4,h5⟩ := hj
  refine ⟨k*h+s,k*h+t,by linarith,by linarith,by linarith,by linarith,?_⟩
  rw [piece_eq W k (by linarith) (by linarith),piece_eq W k (by linarith) (by linarith)] at h5
  rw [show k*h+t-(k*h+s) = t-s by ring]
  convert h5 using 2; ring

/-- A fit has a cut just after every good site. -/
theorem good_cut {p L : ℝ} {l : List Bin} (hf : IsFit d p L W l) (hd : 0 < d) (hp : 0 ≤ p) (hD : 0 < D) (hh : D ≤ h)
    (hL : k*h+D ≤ L) (hw : √(2*p)+√(2*d)*D ≤ w) (hg : piece h k W ∈ Good ω w d D) :
    ∃ x ∈ ends l, k*h < x ∧ x ≤ k*h+D :=
  hf.cut_in hd hp (by have := hD.trans_le hh; positivity) hD hL hw (good_jump hd hh hg.2.1) (good_jump hd hh hg.2.2)

private def far (σ w d : ℝ) : Set Path := look d d ⁻¹' signed σ 2 w

private theorem far_measurable (hd : 0 < d) : MeasurableSet (far σ w d) := (law hd.le hd).measurable (signed_meas ..)

private theorem look_piece (hd : 0 < d) (j : ℕ) (V : Path) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 7) :
    look d d (piece (8*d) j V) x = look (j*(8*d)+d) d V x := by
  change (piece (8*d) j V (d+d*max x 0)-piece (8*d) j V d)/√d = (V (j*(8*d)+d+d*max x 0)-V (j*(8*d)+d))/√d
  have : d*x ≤ d*7 := by gcongr
  rw [max_eq_left h0,piece_eq V j (by positivity) (by linarith),piece_eq V j hd.le (by linarith)]
  rw [sub_sub_sub_cancel_right,add_assoc]

private theorem far_iff (hd : 0 < d) (j : ℕ) (V : Path) :
    piece (8*d) j V ∈ far σ w d ↔ V ∈ look (j*(8*d)+d) d ⁻¹' signed σ 2 w := by
  constructor
  · rintro ⟨s,t,h1,h2,h3,h4,h5⟩
    norm_num at h2
    rw [look_piece hd j V (by linarith) (by linarith),look_piece hd j V (by linarith) (by linarith)] at h5
    exact ⟨s,t,h1,by norm_num; exact h2,h3,h4,h5⟩
  · rintro ⟨s,t,h1,h2,h3,h4,h5⟩
    norm_num at h2
    rw [← look_piece hd j V (by linarith) (by linarith),← look_piece hd j V (by linarith) (by linarith)] at h5
    exact ⟨s,t,h1,by norm_num; exact h2,h3,h4,h5⟩

private theorem far_jump (hd : 0 < d) {j : ℕ} (hn : (j+1)*(8*d) ≤ D) (h : piece (8*d) j V ∈ far σ w d) :
    Jump σ w d D 0 V := by
  obtain ⟨s,t,h1,h2,h3,h4,h5⟩ := (far_iff hd j V).mp h
  norm_num at h2
  have e (x : ℝ) (hx : 0 ≤ x) : look (j*(8*d)+d) d V x = (V (j*(8*d)+d+d*x)-V (j*(8*d)+d))/√d := by
    change (V (j*(8*d)+d+d*max x 0)-_)/_ = _; rw [max_eq_left hx]
  rw [e s h1,e (s+t) (by linarith),← sub_div,sub_sub_sub_cancel_right,← mul_div_assoc,lt_div_iff₀ (Real.sqrt_pos.mpr hd)] at h5
  have hj : (0:ℝ) ≤ j*(8*d) := by positivity
  have a1 : 0 ≤ d*s := by positivity
  have a2 : d*s ≤ d*4 := by gcongr
  have a3 : d*1 ≤ d*t := by gcongr
  have a4 : d*t ≤ d*2 := by gcongr
  refine ⟨j*(8*d)+d+d*s,j*(8*d)+d+d*(s+t),by linarith,by linarith,by linarith,by linarith,?_⟩
  rw [show j*(8*d)+d+d*(s+t)-(j*(8*d)+d+d*s) = t*d by ring,Real.sqrt_mul (by linarith),← mul_assoc]
  exact h5

/-- The chance of no large increment on a stretch of n cells of width 8d. -/
theorem no_jump (hd : 0 < d) (hσ : σ = 1 ∨ σ = -1) (hn : n*(8*d) ≤ D) :
    wiener.real {V | ¬Jump σ w d D 0 V} ≤ Real.exp (-(n*wiener.real (signed 1 2 w))) := by
  set q := wiener.real (signed 1 2 w)
  have h (i : ℕ) : wiener.real (piece (8*d) i ⁻¹' (far σ w d)ᶜ) ≤ 1-q := by
    have hi : (0:ℝ) ≤ i*(8*d)+d := by positivity
    have e : piece (8*d) i ⁻¹' (far σ w d)ᶜ = (look (i*(8*d)+d) d ⁻¹' signed σ 2 w)ᶜ := by
      ext V; exact not_congr (far_iff hd i V)
    rw [e,probReal_compl_eq_one_sub ((law hi hd).measurable (signed_meas ..)),
      (law hi hd).measureReal_preimage (signed_meas ..).nullMeasurableSet,signed_sigma hσ]
  have hq : 0 ≤ 1-q := measureReal_nonneg.trans (h 0)
  calc wiener.real {V | ¬Jump σ w d D 0 V}
      ≤ wiener.real {V | ∀ i ∈ Finset.range n, piece (8*d) i V ∈ (far σ w d)ᶜ} := by
        refine measureReal_mono fun V hV i hi hf => hV (far_jump hd ?_ hf)
        have : ((i:ℝ)+1) ≤ n := by exact_mod_cast Finset.mem_range.mp hi
        exact (mul_le_mul_of_nonneg_right this (by positivity)).trans hn
    _ ≤ (1-q)^n := by
        simpa using all_pieces (by positivity) (far_measurable hd).compl h (Finset.range n)
    _ ≤ Real.exp (-q)^n := pow_le_pow_left₀ hq (by linarith [Real.add_one_le_exp (-q)]) n
    _ = _ := by rw [← Real.exp_natCast_mul]; ring_nf

/-- The chance of a bad site. -/
theorem bad_site (hd : 0 < d) (hω : 0 < ω) (hD : 0 < D) (hh : D ≤ h) (hn : n*(8*d) ≤ D) (k : ℕ) :
    wiener.real (piece h k ⁻¹' (Good ω w d D)ᶜ) ≤
      D*Penalised.Extreme.Fast.WienerClock.moment 2/ω^2+2*Real.exp (-(n*wiener.real (signed 1 2 w))) := by
  have hk : (0:ℝ) ≤ k*h := by have := hD.trans_le hh; positivity
  have h1 : piece h k ⁻¹' (Good ω w d D)ᶜ ⊆ look (k*h) 1 ⁻¹' (Good ω w d D)ᶜ := by
    intro W hW hg
    refine hW (good_congr hd (fun x hx => ?_) hg)
    rw [piece_eq W k hx.1 (hx.2.trans hh),piece_eq W k le_rfl (hD.le.trans hh)]
    simp [look,max_eq_left hx.1]
  refine (measureReal_mono h1).trans ?_
  rw [(law hk one_pos).measureReal_preimage (good_measurable ..).compl.nullMeasurableSet]
  have h2 : (Good ω w d D)ᶜ ⊆ {V | ω^2 ≤ amp 0 D V^2} ∪ ({V | ¬Jump 1 w d D 0 V} ∪ {V | ¬Jump (-1) w d D 0 V}) := by
    intro V hV
    by_contra hc
    simp only [mem_union,mem_ofPred_eq,not_or,not_not,not_le] at hc
    refine hV ⟨fun x hx => ?_,hc.2.1,hc.2.2⟩
    have g := point V (a := 0) hD (x := x) (by simpa using hx)
    exact g.trans (lt_of_pow_lt_pow_left₀ 2 hω.le hc.1).le
  refine (measureReal_mono h2).trans ((measureReal_union_le _ _).trans (add_le_add ?_ ((measureReal_union_le _ _).trans ?_)))
  · have m := mul_meas_ge_le_integral_of_nonneg (μ := wiener) (f := fun V => amp 0 D V^2)
      (ae_of_all _ fun V => sq_nonneg _) (amp_int le_rfl hD 2) (ω^2)
    rw [amp_avg le_rfl hD 2,Real.sq_sqrt hD.le] at m
    rw [le_div_iff₀ (by positivity),mul_comm]; exact m
  · rw [two_mul]
    exact add_le_add (no_jump hd (.inl rfl) hn) (no_jump hd (.inr rfl) hn)

theorem price_room {η p : ℝ} (hd : 0 < d) (hp : 0 ≤ p) (hη : 0 < η) (h : d*Real.exp p ≤ η*√(1+p)^3) :
    d ≤ 27*η ∧ d*p ≤ 27*η := by
  have hr : 1 ≤ √(1+p) := Real.one_le_sqrt.mpr (by linarith)
  have hr2 : √(1+p)^2 = 1+p := Real.sq_sqrt (by linarith)
  have h1 : √(1+p)^3 ≤ (1+p)^2 := by
    calc √(1+p)^3 ≤ √(1+p)^4 := pow_le_pow_right₀ hr (by norm_num)
      _ = _ := by rw [show √(1+p)^4 = (√(1+p)^2)^2 by ring,hr2]
  have h2 : (1+p)^3 ≤ 27*Real.exp p := by
    have := Real.add_one_le_exp (p/3)
    calc (1+p)^3 ≤ (3*Real.exp (p/3))^3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      _ = 27*Real.exp p := by rw [mul_pow,← Real.exp_natCast_mul]; norm_num; ring_nf
  have he := Real.exp_pos p
  have h3 : d*(1+p)*Real.exp p ≤ 27*η*Real.exp p := by
    calc d*(1+p)*Real.exp p = d*Real.exp p*(1+p) := by ring
      _ ≤ η*√(1+p)^3*(1+p) := by gcongr
      _ ≤ η*(1+p)^2*(1+p) := by gcongr
      _ = η*(1+p)^3 := by ring
      _ ≤ η*(27*Real.exp p) := by gcongr
      _ = _ := by ring
  have h4 := le_of_mul_le_mul_right h3 he
  constructor <;> nlinarith [mul_nonneg hd.le hp]

/-- **Bad sites are rare**, uniformly in all widths and prices with d·exp(p) ≤ η(1+p)^(3/2). -/
theorem site_small (hω : 0 < ω) {D₀ β : ℝ} (hD₀ : 0 < D₀) (hβ : 0 < β) :
    ∃ D, 0 < D ∧ D ≤ D₀ ∧ ∃ η > 0, ∀ d p : ℝ, 0 < d → 0 ≤ p → d*Real.exp p ≤ η*√(1+p)^3 →
      ∀ h, D ≤ h → ∀ k : ℕ, wiener.real (piece h k ⁻¹' (Good ω (√(2*p)+√(2*d)*D) d D)ᶜ) ≤ β := by
  obtain ⟨c,hc,hq⟩ := jump_chance
  set m := Penalised.Extreme.Fast.WienerClock.moment 2
  have hm : 0 ≤ m := integral_nonneg fun W => sq_nonneg _
  set D := min (min D₀ 1) (β*ω^2/(2*(m+1)))
  have hD : 0 < D := by positivity
  have hD1 : D ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hDm : D*m/ω^2 ≤ β/2 := by
    have h1 : D*(2*(m+1)) ≤ β*ω^2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    rw [div_le_iff₀ (by positivity)]; nlinarith
  set η := min (min (1/27) (D/216)) (β*D*c*Real.exp (-3)/64)
  have hη : 0 < η := by positivity
  refine ⟨D,hD,(min_le_left _ _).trans (min_le_left _ _),η,hη,fun d p hd hp h g hg k => ?_⟩
  obtain ⟨r1,r2⟩ := price_room hd hp hη h
  have e1 : η ≤ 1/27 := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : η ≤ D/216 := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : η ≤ β*D*c*Real.exp (-3)/64 := min_le_right _ _
  set w := √(2*p)+√(2*d)*D
  have hw0 : 0 ≤ √(2*p) := Real.sqrt_nonneg _
  have hw1 : 0 ≤ √(2*d)*D := by positivity
  have hw : w^2/2 ≤ p+3 := by
    have a1 : √(2*p)^2 = 2*p := Real.sq_sqrt (by linarith)
    have a2 : √(2*d)^2 = 2*d := Real.sq_sqrt (by linarith)
    have a3 : √(2*p)*√(2*d) ≤ 2 := by
      rw [← Real.sqrt_mul (by linarith)]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith⟩
    have a4 : √(2*p)*√(2*d)*D ≤ 2*1 := by gcongr
    have a5 : d*D^2 ≤ 1*1 := by gcongr; linarith; exact pow_le_one₀ hD.le hD1
    calc w^2/2 = √(2*p)^2/2+√(2*p)*√(2*d)*D+√(2*d)^2*D^2/2 := by ring
      _ ≤ p+3 := by rw [a1,a2]; linarith
  have hr0 : 0 < √(1+p) := Real.sqrt_pos.mpr (by linarith)
  have hr : √(1+p) ≤ 1+w := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have a1 : √(2*p)^2 = 2*p := Real.sq_sqrt (by linarith)
    calc 1+p ≤ (1+√(2*p))^2 := by nlinarith
      _ ≤ (1+w)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  set q := wiener.real (signed 1 2 w)
  have hq1 : c*(√(1+p)^3*(Real.exp (-3)*Real.exp (-p))) ≤ q := by
    refine le_trans ?_ (hq w (by positivity))
    rw [← Real.exp_add]
    gcongr
    linarith
  set n := ⌊D/(8*d)⌋₊
  have h8 : 1 ≤ D/(8*d) := (one_le_div (by positivity)).mpr (by linarith)
  have hn1 : (n:ℝ) ≤ D/(8*d) := Nat.floor_le (by positivity)
  have hn2 : D/(16*d) ≤ n := by
    have a1 : D/(8*d) < n+1 := Nat.lt_floor_add_one _
    have a2 : (1:ℝ) ≤ n := by exact_mod_cast Nat.floor_pos.mpr h8
    have : D/(16*d) = D/(8*d)/2 := by field_simp; ring
    linarith
  have key : 4/β ≤ n*q := by
    have he : Real.exp p*Real.exp (-p) = 1 := by rw [← Real.exp_add]; simp
    have hE := Real.exp_pos (-p)
    calc 4/β ≤ D*c*Real.exp (-3)/(16*η) := by
          rw [div_le_div_iff₀ hβ (by positivity)]; linarith
      _ ≤ D/(16*d)*(c*(√(1+p)^3*(Real.exp (-3)*Real.exp (-p)))) := by
          have a1 : d ≤ η*√(1+p)^3*Real.exp (-p) := by
            calc d = d*Real.exp p*Real.exp (-p) := by rw [mul_assoc,he,mul_one]
              _ ≤ _ := by gcongr
          rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
          have : 0 ≤ D*c*Real.exp (-3)*16 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left a1 this]
      _ ≤ n*q := by gcongr
  refine (bad_site hd hω hD hg ((le_div_iff₀ (by positivity)).mp hn1) k).trans ?_
  have a1 : 0 < n*q := lt_of_lt_of_le (by positivity) key
  have a2 : Real.exp (-(n*q)) ≤ β/4 := by
    rw [Real.exp_neg]
    have : 4/β ≤ Real.exp (n*q) := key.trans (by linarith [Real.add_one_le_exp (n*q)])
    calc (Real.exp (n*q))⁻¹ ≤ (4/β)⁻¹ := inv_anti₀ (by positivity) this
      _ = _ := inv_div _ _
  linarith

end OracleCount.DropCuts

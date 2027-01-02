module
public import BestWidth.Crossing
import Mathlib.Tactic

/-! The gap event for slopes θ and (1+t)θ has probability at least a constant times t. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.BestWidth
open Penalised Penalised.Local

variable {θ p t M z : ℝ} {W : Path}

/-- Sharp peaks in the first and third block, and small increments in the second. -/
def quiet (M : ℝ) : Set Path := {W | (∃ x y, Flank M (1/10^9) W x y) ∧ ∀ x : Clock, |block 1 W x/M| ≤ 1/4}

def twoSpikes (M z : ℝ) (W : Path) : Path := addSpike (37/2) (-(M*z)) (addSpike 18 (1000*M) W)

theorem twoSpikes_eq (M z : ℝ) (W : Path) {x : ℝ} (hx : 0 ≤ x) :
    twoSpikes M z W x = W x+1000*M*spike 18 x-M*z*spike (37/2) x := by
  unfold twoSpikes; rw [addSpike_eq _ _ _ hx,addSpike_eq _ _ _ hx]; ring

theorem twoSpikes_flank {x y : Clock} (h : Flank M (1/10^9) W x y) (z : ℝ) : Flank M (1/10^9) (twoSpikes M z W) x y := by
  have off {c x : ℝ} (hc : 35/2 ≤ c ∧ c ≤ 19) (h : x ≤ 12 ∨ 24 ≤ x) : spike c x = 0 :=
    spike_off (le_abs.mpr (by rcases h with h|h; right; linarith; left; linarith))
  have same {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 12 ∨ 24 ≤ x) : twoSpikes M z W x = W x := by
    rw [twoSpikes_eq _ _ _ h0,off (by norm_num) h,off (by norm_num) h]; ring
  have e0 : block 0 (twoSpikes M z W) = block 0 W := by
    ext ⟨x,h0,h1⟩
    rw [block_eq _ _ h0 h1,block_eq _ _ h0 h1]
    norm_num
    rw [same h0 (Or.inl h1),same le_rfl (Or.inl (by norm_num))]
  have e2 : block 2 (twoSpikes M z W) = block 2 W := by
    ext ⟨x,h0,h1⟩
    rw [block_eq _ _ h0 h1,block_eq _ _ h0 h1]
    norm_num
    rw [same (by linarith) (Or.inr (by linarith)),same (by norm_num) (Or.inr le_rfl)]
  exact ⟨e0 ▸ h.1,e2 ▸ h.2⟩

/-- One of the first n steps lands in the gap event. -/
theorem quiet_gap {n : ℕ} (hθ : 0 < θ) (hp : 0 ≤ p) (hM : 0 < M) (hθM : θ ≤ M/10^5) (hpM : 2*p ≤ M^2) (hpθ : p ≤ θ*M)
    (ht : 0 < t) (ht1 : t ≤ 1) (hn : 16*10^6*M ≤ n*(t*θ)) (hW : W ∈ quiet M) :
    ∃ k ≤ n, twoSpikes M (k*(2000/n)) W ∈
      gapEvent (fun W => cost W θ p 0) (fun W => cost W ((1+t)*θ) ((1+t)*p) 0) M (1/10^9) (60*(t*θ*M)) := by
  obtain ⟨⟨a,b,hab⟩,h1⟩ := hW
  have hM2 : 0 < M^2 := by positivity
  have htθ : 0 < t*θ := by positivity
  have hn0 : 0 < n := by
    by_contra h
    have : n = 0 := by omega
    subst this
    push_cast at hn; nlinarith
  have ha := abs_le.mp hab.1.1
  have hb := abs_le.mp hab.2.1
  set κ := t*θ/(2*M)
  have hκ : 0 < κ := by positivity
  have eκ : κ*M = t*θ/2 := by unfold κ; field_simp
  set y : ℝ → ℝ := fun x => (W x-W 0)/M+θ/(2*M)*x^2+1000*spike 18 x
  have hy (x : ℝ) (g1 : (a:ℝ) ≤ x) (g2 : x ≤ 24+b) : |y x-1000*spike 18 x| ≤ 2 := by
    have e : y x-1000*spike 18 x = (W x-W 0)/M+θ/(2*M)*x^2 := by unfold y; ring
    have g3 : 0 ≤ θ/(2*M)*x^2 := by positivity
    have g4 : θ/(2*M)*x^2 ≤ 1/100 := by
      have k1 : θ/(2*M) ≤ 1/(2*10^5) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have k2 : x^2 ≤ 961 := by nlinarith
      nlinarith [sq_nonneg x,show 0 ≤ θ/(2*M) by positivity]
    have tb (c x : ℝ) : 0 ≤ tent c x ∧ tent c x ≤ 3/2 := by
      unfold tent; exact ⟨le_max_right _ _,max_le (by linarith [abs_nonneg (x-c)]) (by norm_num)⟩
    have e0 : (12:ℝ)*((0:ℕ):ℝ) = 0 := by norm_num
    have e1 : (12:ℝ)*((1:ℕ):ℝ) = 12 := by norm_num
    have e2 : (12:ℝ)*((2:ℕ):ℝ) = 24 := by norm_num
    have b0 (x : ℝ) (k0 : 0 ≤ x) (k1 : x ≤ 12) : -(1/10^9) ≤ (W x-W 0)/M-tent 6 x ∧ (W x-W 0)/M-tent 6 x ≤ 1/10^9 := by
      have := abs_le.mp (hab.1.2.1 ⟨x,k0,k1⟩)
      rwa [block_eq _ _ k0 k1,e0,zero_add] at this
    have b1 (x : ℝ) (k0 : 0 ≤ x) (k1 : x ≤ 12) : -(1/4) ≤ (W (12+x)-W 12)/M ∧ (W (12+x)-W 12)/M ≤ 1/4 := by
      have := abs_le.mp (h1 ⟨x,k0,k1⟩)
      rwa [block_eq _ _ k0 k1,e1] at this
    have b2 (x : ℝ) (k0 : 0 ≤ x) (k1 : x ≤ 12) :
        -(1/10^9) ≤ (W (24+x)-W 24)/M-tent 6 x ∧ (W (24+x)-W 24)/M-tent 6 x ≤ 1/10^9 := by
      have := abs_le.mp (hab.2.2.1 ⟨x,k0,k1⟩)
      rwa [block_eq _ _ k0 k1,e2] at this
    have split (a b c : ℝ) : (a-c)/M = (a-b)/M+(b-c)/M := by ring
    have c0 := b0 12 (by norm_num) le_rfl
    rw [tent_right (c := 6) (by norm_num)] at c0
    have c1 := b1 12 (by norm_num) le_rfl
    rw [show (12:ℝ)+12 = 24 by norm_num] at c1
    rw [e]
    rcases le_or_gt x 12 with g|g
    · have := b0 x (by linarith) g
      have := tb 6 x
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    rcases le_or_gt x 24 with g'|g'
    · have := b1 (x-12) (by linarith) (by linarith)
      rw [show 12+(x-12) = x by ring] at this
      have := split (W x) (W 12) (W 0)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · have := b2 (x-24) (by linarith) (by linarith)
      rw [show 24+(x-24) = x by ring] at this
      have := tb 6 (x-24)
      have := split (W x) (W 24) (W 0)
      have := split (W 24) (W 12) (W 0)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hpp : 0 ≤ p/M^2 := by positivity
  obtain ⟨k,hk,H⟩ := spike_gap (s := (a:ℝ)) (t := 24+b) (y := y) (κ := κ) (P := p/M^2) (π := t*p/M^2) (n := n)
    ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ hy hκ
    (by unfold κ; rw [div_le_iff₀ (by positivity)]; nlinarith) hpp (by positivity)
    (by rw [← add_div,div_le_iff₀ hM2]; nlinarith)
    (by
      have e : 200*κ = 100*(t*θ)*M/M^2 := by unfold κ; field_simp; ring
      rw [e,mul_div_assoc',div_le_div_iff_of_pos_right hM2]
      nlinarith [mul_le_mul_of_nonneg_left hpθ ht.le]) hn0
    (by
      have : (n:ℝ)*κ = n*(t*θ)/(2*M) := by unfold κ; ring
      rw [this,le_div_iff₀ (by positivity)]; linarith)
  refine ⟨k,hk,gap_intro (by positivity) (twoSpikes_flank hab _) fun l hl => ?_⟩
  obtain ⟨u,v,hu,hv,g⟩ := H l hl
  refine ⟨u,v,hu,hv,?_⟩
  set z := (k:ℝ)*(2000/n)
  set X := twoSpikes M z W
  have hX0 : X 0 = W 0 := by
    unfold X
    rw [twoSpikes_eq _ _ _ le_rfl,spike_off (by norm_num [abs_le,abs_of_nonneg]),spike_off (by norm_num [abs_of_nonneg])]; ring
  have rec_eq (s : ℝ) {l : List Bin} (hl : Tiles (a:ℝ) (24+b) l) : total (Local.energy (recentered X ((1+s)*θ) M 0 (W 0))) l =
      total (Local.energy fun x => lowered y z x+s*θ/(2*M)*x^2) l := by
    unfold total
    congr 1
    refine List.map_congr_left fun e he => ?_
    obtain ⟨g1,g2,g3⟩ := tiles_mem hl e he
    have q (x : ℝ) (hx : 0 ≤ x) : recentered X ((1+s)*θ) M 0 (W 0) x = lowered y z x+s*θ/(2*M)*x^2 := by
      unfold recentered X
      rw [twoSpikes_eq _ _ _ hx]
      unfold lowered y
      field_simp
      ring
    unfold Local.energy
    rw [q _ (by linarith),q _ (by linarith)]
  have c1 := cost_energy le_rfl (Tiles.wide_one hl) (Tiles.wide_one hu) X θ p 0 (W 0) hM
  have c2 := cost_energy le_rfl (Tiles.wide_one hl) (Tiles.wide_one hv) X ((1+t)*θ) ((1+t)*p) 0 (W 0) hM
  have r0 {l : List Bin} (hl : Tiles (a:ℝ) (24+b) l) := rec_eq 0 hl
  simp only [add_zero,one_mul,zero_mul,zero_div] at r0
  rw [r0 hl,r0 hu] at c1
  rw [rec_eq t hl,rec_eq t hv] at c2
  have eP : (1+t)*p/M^2 = p/M^2+t*p/M^2 := by ring
  rw [eP] at c2
  unfold net at g
  have g' := mul_le_mul_of_nonneg_left g hM2.le
  have e3 : M^2*(250*κ) = 125*(t*θ*M) := by
    calc M^2*(250*κ) = 250*M*(κ*M) := by ring
      _ = _ := by rw [eκ]; ring
  have : 0 < t*θ*M := by positivity
  change _ = M^2*(_-(total (Local.energy fun x => lowered y z x+κ*x^2) l-_)) at c2
  change total (cost X θ p 0) u+total (cost X ((1+t)*θ) ((1+t)*p) 0) v+_ ≤ total (cost X θ p 0) l+total (cost X ((1+t)*θ) ((1+t)*p) 0) l
  nlinarith

theorem quiet_measurable (M : ℝ) : MeasurableSet (quiet M) := by
  have hc : IsClosed {b : Block | ∀ x : Clock, |b x/M| ≤ 1/4} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le (by fun_prop) continuous_const
  have e : quiet M = (block 0 ⁻¹' peakEvent M (1/10^9) (1/16) ∩ block 2 ⁻¹' peakEvent M (1/10^9) (1/16)) ∩
      block 1 ⁻¹' {b : Block | ∀ x : Clock, |b x/M| ≤ 1/4} := by
    ext W
    exact ⟨fun ⟨⟨x,y,h1,h2⟩,h3⟩ => ⟨⟨⟨x,h1⟩,⟨y,h2⟩⟩,h3⟩,fun ⟨⟨⟨x,h1⟩,⟨y,h2⟩⟩,h3⟩ => ⟨⟨x,y,h1,h2⟩,h3⟩⟩
  rw [e]
  exact ((block_measurable _ (peak_closed _ _ _).measurableSet).inter
    (block_measurable _ (peak_closed _ _ _).measurableSet)).inter (block_measurable _ hc.measurableSet)

theorem quiet_pos : ∀ᶠ M : ℝ in atTop, 0 < wiener.real (quiet M) := by
  obtain ⟨A,hA,hA'⟩ := band_tail (show (0:ℝ) < 1/2 by norm_num)
  have hband : 0 < wiener.real (band A) := by
    have := probReal_compl_eq_one_sub (μ := wiener) (band_meas A)
    linarith
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (8*A),
    brownian_peak (show (0:ℝ) < 1/10^9 by norm_num) (r := 1/16) (by norm_num) (by norm_num)] with M hM hM' hpk
  let S : Set Block := {b : Block | ∀ x : Clock, |b x/M| ≤ 1/4}
  have hS : MeasurableSet S := by
    refine IsClosed.measurableSet ?_
    unfold S
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le (by fun_prop) continuous_const
  have hS0 : 0 < wiener.real (block 0 ⁻¹' S) := by
    refine hband.trans_le (measureReal_mono fun W hW => ?_)
    rintro ⟨x,h0,h1⟩
    rw [block_eq _ _ h0 h1]
    norm_num
    have a1 := abs_le.mp (hW x ⟨h0,h1⟩)
    have a2 := abs_le.mp (hW 0 ⟨le_rfl,by norm_num⟩)
    rw [abs_div,abs_of_pos hM,div_le_iff₀ hM]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  let E : ℕ → Set Block := fun i => if i = 1 then S else peakEvent M (1/10^9) (1/16)
  have hE (i : ℕ) : MeasurableSet (E i) := by
    unfold E; split_ifs
    · exact hS
    · exact (peak_closed _ _ _).measurableSet
  have h := (iIndepSet_iff_meas_biInter (fun i => (block_measurable i) (hE i))).mp (blocks_independent hE) {0,1,2}
  rw [Finset.set_biInter_insert,Finset.set_biInter_insert,Finset.set_biInter_singleton,
    Finset.prod_insert (by simp),Finset.prod_insert (by simp),Finset.prod_singleton] at h
  have sub : block 0 ⁻¹' E 0 ∩ (block 1 ⁻¹' E 1 ∩ block 2 ⁻¹' E 2) ⊆ quiet M := by
    rintro W ⟨⟨x,h1⟩,h2,⟨y,h3⟩⟩
    exact ⟨⟨x,y,h1,h3⟩,h2⟩
  refine lt_of_lt_of_le ?_ (measureReal_mono sub)
  rw [Measure.real,h,ENNReal.toReal_mul,ENNReal.toReal_mul]
  change 0 < wiener.real _*(wiener.real _*wiener.real _)
  rw [block_mass 1 (hE 1),block_mass 2 (hE 2)]
  exact mul_pos hpk (mul_pos hS0 hpk)

/-- **The gap has probability of order t.** -/
theorem gap_mass (hθ : 0 < θ) (hp : 0 ≤ p) :
    ∃ M : ℝ, 0 < M ∧ θ ≤ M/10^12 ∧ p ≤ M^2/2000 ∧ ∃ c > 0, ∀ t : ℝ, 0 < t → t ≤ 1 → c*t ≤ wiener.real
      (gapEvent (fun W => cost W θ p 0) (fun W => cost W ((1+t)*θ) ((1+t)*p) 0) M (1/10^9) (60*(t*θ*M))) := by
  obtain ⟨M,⟨hM1,hM2⟩,hM3,hM4⟩ := (((eventually_ge_atTop (10^12*θ)).and (eventually_ge_atTop (2000*p+1))).and
    ((eventually_ge_atTop (p/θ)).and quiet_pos)).exists
  have hM : 0 < M := by linarith
  have hpM : p ≤ M^2/2000 := by nlinarith
  refine ⟨M,hM,by linarith,hpM,?_⟩
  -- a bound on the paths
  obtain ⟨A,hA⟩ : ∃ A : ℕ, wiener (quiet M ∩ farBand A) ≠ 0 := by
    by_contra h
    push Not at h
    have hu : quiet M = ⋃ A : ℕ, quiet M ∩ farBand A := by
      rw [← inter_iUnion,eq_comm,inter_eq_left]
      intro W _
      obtain ⟨a,ha⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 24)).bddAbove_image W.continuous.abs.continuousOn
      obtain ⟨n,hn⟩ := exists_nat_gt a
      exact mem_iUnion.mpr ⟨n,fun t ht => (ha (mem_image_of_mem _ ht)).trans hn.le⟩
    have : wiener (quiet M) = 0 := by rw [hu]; exact measure_iUnion_null h
    rw [Measure.real,this] at hM4
    simp at hM4
  set E := quiet M ∩ farBand A
  have hfar : MeasurableSet (farBand A) := by
    refine IsClosed.measurableSet ?_
    unfold farBand
    simp only [ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  have hEm : MeasurableSet E := (quiet_measurable M).inter hfar
  have hE : 0 < wiener.real E := ENNReal.toReal_pos hA (measure_ne_top _ _)
  obtain ⟨k1,hk1,s1⟩ := spike_shift (A := A) (B := 1000*M) (by positivity) (by positivity)
  obtain ⟨k2,hk2,s2⟩ := spike_shift (A := A+576*(1000*M)) (B := 2000*M) (by positivity) (by positivity)
  refine ⟨k2*k1*wiener.real E/(16*10^6*M/θ+2),by positivity,fun t ht ht1 => ?_⟩
  set F := gapEvent (fun W => cost W θ p 0) (fun W => cost W ((1+t)*θ) ((1+t)*p) 0) M (1/10^9) (60*(t*θ*M))
  have hF : MeasurableSet F := gap_measurable (cost_steady θ p 0) (cost_steady _ _ 0) _ _ _
  set n := ⌈16*10^6*M/(t*θ)⌉₊
  have hn : 16*10^6*M ≤ n*(t*θ) := by
    have := Nat.le_ceil (16*10^6*M/(t*θ)); rwa [div_le_iff₀ (by positivity)] at this
  have hn' : (n:ℝ)+1 ≤ (16*10^6*M/θ+2)/t := by
    have h1 : (n:ℝ) < _ := Nat.ceil_lt_add_one (show 0 ≤ 16*10^6*M/(t*θ) by positivity)
    have h2 : (16*10^6*M/θ+2)/t = 16*10^6*M/(t*θ)+2/t := by field_simp
    have h3 : 2 ≤ 2/t := by rw [le_div_iff₀ ht]; linarith
    rw [h2]; linarith
  have hcont (z : ℝ) : Continuous (twoSpikes M z) := by unfold twoSpikes addSpike; fun_prop
  let G (k : ℕ) : Set Path := E ∩ twoSpikes M (k*(2000/n)) ⁻¹' F
  have hG (k : ℕ) : MeasurableSet (G k) := hEm.inter ((hcont _).measurable hF)
  have cover : E ⊆ ⋃ k ∈ Finset.range (n+1), G k := by
    intro W hW
    obtain ⟨k,hk,h⟩ := quiet_gap (n := n) hθ hp hM (by linarith) (by linarith)
      (by rw [div_le_iff₀ hθ] at hM3; linarith) ht ht1 hn hW.1
    exact mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr (by omega),hW,h⟩
  have each (k : ℕ) (hk : k ∈ Finset.range (n+1)) : k2*k1*wiener.real (G k) ≤ wiener.real F := by
    have hk' : (k:ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hn0 : (0:ℝ) < n := by
      by_contra h
      have : (n:ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
      rw [this] at hn; nlinarith
    have hz : (k:ℝ)*(2000/n) ≤ 2000 := by rw [← mul_div_assoc,div_le_iff₀ hn0]; linarith
    have hz0 : 0 ≤ (k:ℝ)*(2000/n) := by positivity
    obtain ⟨a1,a2,a3⟩ := s1 18 (1000*M) (by norm_num) (by norm_num) (abs_of_pos (by positivity)).le (G k) (hG k)
      fun W hW => hW.1.2
    obtain ⟨b1,_,_⟩ := s2 (37/2) (-(M*(k*(2000/n)))) (by norm_num) (by norm_num)
      (by rw [abs_neg,abs_of_nonneg (by positivity)]; nlinarith) _ a2 a3
    refine le_trans ?_ (b1.trans (measureReal_mono ?_))
    · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left a1 hk2.le
    · rintro _ ⟨_,⟨W,hW,rfl⟩,rfl⟩; exact hW.2
  have total : k2*k1*wiener.real E ≤ (n+1)*wiener.real F := by
    calc k2*k1*wiener.real E ≤ k2*k1*∑ k ∈ Finset.range (n+1), wiener.real (G k) :=
        mul_le_mul_of_nonneg_left ((measureReal_mono cover (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)) (by positivity)
      _ = ∑ k ∈ Finset.range (n+1), k2*k1*wiener.real (G k) := Finset.mul_sum _ _ _
      _ ≤ ∑ _k ∈ Finset.range (n+1), wiener.real F := Finset.sum_le_sum each
      _ = _ := by simp
  have h4 := total.trans (mul_le_mul_of_nonneg_right hn' measureReal_nonneg)
  have hD : 0 < 16*10^6*M/θ+2 := by positivity
  rw [div_mul_eq_mul_div,div_le_iff₀ hD]
  rw [div_mul_eq_mul_div,le_div_iff₀ ht] at h4
  linarith

end OracleCount.BestWidth

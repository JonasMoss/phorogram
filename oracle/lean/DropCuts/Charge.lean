module
public import DropCuts.PathBound
public import PseudoRegular.BinGridLimit
public import Budget.PriceOpt
import Mathlib.Tactic

/-! The mean of the charge of a block: the Gaussian chain on the mesh, and little for the bad events. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.DropCuts
open Penalised.Local BestWidth SharpRisk
open Penalised.Extreme.Fast.WienerClock (look law amp amp_int amp_avg avg)

variable {W : Path} {h : ℝ} {m : ℕ}

theorem mesh_grid (hh : 0 < h) (hm : 0 < m) (V : Path) :
    opt (meshRisk V h 0) m = PseudoRegular.binGrid 0 (m*h) m
      (PseudoRegular.pathRescale (m*h) (fun t => V t.toNNReal)) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  unfold PseudoRegular.binGrid
  congr 1
  ext i j
  rw [← PseudoRegular.pathCost_rescale (by positivity)]
  have e (i : ℕ) : (m:ℝ)*h*((i:ℝ)/m) = i*h := by field_simp
  have e' (i : ℕ) : ((((i:ℝ)*h).toNNReal : NNReal):ℝ) = i*h := Real.coe_toNNReal _ (by positivity)
  simp only [PseudoRegular.pathCost,PseudoRegular.thinAffine,e,e',add_zero,meshRisk,risk,Penalised.Local.bias,noise,
    zero_add,one_pow,one_mul,mul_one]

theorem mesh_mean (hh : 0 < h) (hm : 0 < m) (j : ℕ) :
    Integrable (fun W => opt (meshRisk W h (j*(m*h))) m) wiener ∧
      ∫ W, opt (meshRisk W h (j*(m*h))) m ∂wiener = modelRisk 1 1 h m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hj : (0:ℝ) ≤ j*(m*h) := by positivity
  have hl := PseudoRegular.binGrid_law (PseudoRegular.gridLaw_rescale wiener_brownian (L := m*h) (by positivity)) 0 (m*h) hm
  simp only [← mesh_grid hh hm] at hl
  rw [Budget.priceRisk_free,mul_div_cancel_left₀ _ hm'.ne'] at hl
  have e (W : Path) : opt (meshRisk W h (j*(m*h))) m = opt (meshRisk (look (j*(m*h)) 1 W) h 0) m := by
    congr 1
    ext a b
    have ha (a : ℕ) : max ((a:ℝ)*h) 0 = a*h := max_eq_left (by positivity)
    simp only [meshRisk,risk,Penalised.Local.bias,noise,look,ContinuousMap.coe_mk,zero_add,ha,one_mul,Real.sqrt_one,div_one,
      sub_sub_sub_cancel_right,add_sub_add_left_eq_sub]
  simp only [e]
  exact ⟨(law hj one_pos).integrable_comp_of_integrable hl.1,(avg (law hj one_pos) hl.1).trans hl.2⟩

variable {A : Set Path} {β : ℝ}

theorem bad_measurable (hA : MeasurableSet A) (h : ℝ) (m j k : ℕ) : MeasurableSet (Bad A h m j k) := by
  cases k with
  | zero =>
    have : Bad A h m j 0 = ⋃ a : ℕ, ⋃ _ : a ≤ m, piece h (j*m+a) ⁻¹' Aᶜ := by
      ext W; simp [Bad]
    rw [this]
    exact .iUnion fun a => .iUnion fun _ => piece_measurable _ _ hA.compl
  | succ k =>
    have : Bad A h m j (k+1) = ⋂ a : ℕ, ⋂ _ : 1 ≤ a, ⋂ _ : a ≤ k+1, piece h ((j+a)*m) ⁻¹' Aᶜ := by
      ext W; simp [Bad]
    rw [this]
    exact .iInter fun a => .iInter fun _ => .iInter fun _ => piece_measurable _ _ hA.compl

theorem bad_mass (hA : MeasurableSet A) (hh : 0 < h) (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1/4)
    (hb : ∀ k, wiener.real (piece h k ⁻¹' Aᶜ) ≤ γ^2) (j k : ℕ) :
    wiener.real (Bad A h m j k) ≤ (m+1)*γ*(1/4)^k := by
  cases k with
  | zero =>
    have : Bad A h m j 0 ⊆ ⋃ a ∈ Finset.range (m+1), piece h (j*m+a) ⁻¹' Aᶜ := by
      rintro W ⟨a,ha,h1⟩
      simp only [mem_iUnion]
      exact ⟨a,Finset.mem_range.mpr (by omega),h1⟩
    refine (measureReal_mono this (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun a _ => hb (j*m+a)).trans ?_
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,pow_zero,mul_one]
    push_cast
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  | succ k =>
    let t := (Finset.Icc 1 (k+1)).image fun a => (j+a)*m
    have ht : t.card = k+1 := by
      rw [Finset.card_image_of_injective _ fun a b hab => by
        have := Nat.eq_of_mul_eq_mul_right hm hab; omega]
      simp
    have h1 : wiener.real (Bad A h m j (k+1)) ≤ (γ^2)^(k+1) := by
      refine le_trans (measureReal_mono (s₂ := {W | ∀ i ∈ t, piece h i W ∈ Aᶜ}) fun W hW i hi => ?_)
        ((all_pieces hh.le hA.compl hb t).trans_eq (by rw [ht]))
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
      rw [Finset.mem_Icc] at ha
      exact hW a ha.1 ha.2
    have h2 : (γ^2)^(k+1) = γ*(γ^(k+1)*γ^k) := by ring
    have h3 : γ^(k+1)*γ^k ≤ (1/4)^(k+1)*1 := by
      gcongr; exact pow_le_one₀ hγ.le (by linarith)
    calc wiener.real (Bad A h m j (k+1)) ≤ γ*(γ^(k+1)*γ^k) := h1.trans h2.le
      _ ≤ 1*(γ*(1/4)^(k+1)) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left (by linarith) hγ.le
      _ ≤ (m+1)*(γ*(1/4)^(k+1)) := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) m]
      _ = _ := by ring

theorem crude_int (hh : 0 < h) (hm : 0 < m) (j s : ℕ) : Integrable (crude h m j s) wiener := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  unfold crude
  exact (integrable_const _).add (((amp_int (by positivity) (by positivity) 2).const_mul 8).div_const h)

abbrev four := Penalised.Extreme.Fast.WienerClock.moment 4

theorem bad_term (hA : MeasurableSet A) (hh : 0 < h) (hm : 0 < m) (j k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ W, (Bad A h m j k).indicator (crude h m j (k+1)) W ∂wiener ≤
      wiener.real (Bad A h m j k)*((((k+3)*(m*h))^3)/12+a)+16*(((k+3)*(m*h))^2*four)/(h^2*a) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  set E := ((k:ℝ)+3)*(m*h)
  have hE : 0 < E := by positivity
  have hu : (0:ℝ) ≤ j*(m*h) := by positivity
  have hB := bad_measurable hA h m j k
  have e : ((k+1:ℕ):ℝ)+2 = k+3 := by push_cast; ring
  have pt (W : Path) : (Bad A h m j k).indicator (crude h m j (k+1)) W ≤
      (Bad A h m j k).indicator (fun _ => E^3/12+a) W+16*(amp (j*(m*h)) E W^4)/(h^2*a) := by
    by_cases hW : W ∈ Bad A h m j k
    · rw [indicator_of_mem hW,indicator_of_mem hW]
      simp only [crude,e]
      change E^3/12+8*amp (j*(m*h)) E W^2/h ≤ _
      set y := amp (j*(m*h)) E W
      have : 0 ≤ (4*y^2/h-a)^2/a := by positivity
      have e2 : (4*y^2/h-a)^2/a = 16*y^4/(h^2*a)-8*y^2/h+a := by field_simp; ring
      linarith
    · rw [indicator_of_notMem hW,indicator_of_notMem hW]; positivity
  have i1 : Integrable ((Bad A h m j k).indicator fun _ : Path => E^3/12+a) wiener := (integrable_const _).indicator hB
  have i2 : Integrable (fun W => 16*(amp (j*(m*h)) E W^4)/(h^2*a)) wiener :=
    ((amp_int hu hE 4).const_mul 16).div_const _
  refine (integral_mono ((crude_int hh hm j (k+1)).indicator hB) (i1.add i2) pt).trans (le_of_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_add i1 i2,integral_indicator_const _ hB,integral_div,integral_const_mul,amp_avg hu hE 4,smul_eq_mul]
  have : √E^4 = E^2 := by rw [show √E^4 = (√E^2)^2 by ring,Real.sq_sqrt hE.le]
  rw [this]

theorem sum_cubes : ∃ C > 0, ∀ N : ℕ, ∑ k ∈ Finset.range N, ((k:ℝ)+3)^3*(1/2)^k ≤ C := by
  have hs : Summable fun k : ℕ => ((k:ℝ)+3)^3*(1/2)^k := by
    have s (i : ℕ) := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) i (r := 1/2) (by norm_num)
    refine ((((s 3).add ((s 2).mul_left 9)).add ((s 1).mul_left 27)).add ((s 0).mul_left 27)).congr fun k => ?_
    ring
  refine ⟨(∑' k : ℕ, ((k:ℝ)+3)^3*(1/2)^k)+1,?_,fun N => ?_⟩
  · have : 0 ≤ ∑' k : ℕ, ((k:ℝ)+3)^3*(1/2:ℝ)^k := tsum_nonneg fun k => by positivity
    linarith
  · linarith [hs.sum_le_tsum (Finset.range N) fun k _ => by positivity]

/-- **Bad events cost little**, if bad sites are rare enough. -/
theorem bad_sum (hh : 0 < h) (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) : ∃ β > 0, ∀ A : Set Path, MeasurableSet A →
    (∀ k, wiener.real (piece h k ⁻¹' Aᶜ) ≤ β) → ∀ j N : ℕ,
      ∫ W, ∑ k ∈ Finset.range N, (Bad A h m j k).indicator (crude h m j (k+1)) W ∂wiener ≤ ε := by
  obtain ⟨C,hC,hs⟩ := sum_cubes
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hf : 0 ≤ four := integral_nonneg fun W => by positivity
  set T := (m:ℝ)*h
  have hT : 0 < T := by positivity
  set a := 32*T^2*(four+1)*C/(h^2*ε)
  have ha : 0 < a := by positivity
  set γ := min (1/4) (ε/(2*((m+1)*(T^3/12+a)*C)))
  have hγ : 0 < γ := by positivity
  have hγ1 : γ*(2*((m+1)*(T^3/12+a)*C)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨γ^2,by positivity,fun A hA hb j N => ?_⟩
  rw [integral_finsetSum _ fun k _ => (crude_int hh hm j (k+1)).indicator (bad_measurable hA h m j k)]
  have term (k : ℕ) : ∫ W, (Bad A h m j k).indicator (crude h m j (k+1)) W ∂wiener ≤
      ε/C*(((k:ℝ)+3)^3*(1/2)^k) := by
    have h2 : (0:ℝ) < 2^k := by positivity
    refine (bad_term hA hh hm j k (a := a*2^k) (by positivity)).trans ?_
    have h3 : (1:ℝ) ≤ (k:ℝ)+3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h4 : ((k:ℝ)+3)^2 ≤ ((k:ℝ)+3)^3 := pow_le_pow_right₀ h3 (by norm_num)
    have h5 : (1:ℝ) ≤ ((k:ℝ)+3)^3 := one_le_pow₀ h3
    have h6 : (1/4:ℝ)^k*2^k = (1/2)^k := by rw [← mul_pow]; norm_num
    have h7 : (1/4:ℝ)^k ≤ (1/2)^k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have h8 : (1/2:ℝ)^k = 1/2^k := by rw [one_div_pow]
    have p1 : wiener.real (Bad A h m j k)*((((k+3)*T)^3)/12+a*2^k) ≤ ε/(2*C)*(((k:ℝ)+3)^3*(1/2)^k) := by
      calc wiener.real (Bad A h m j k)*((((k+3)*T)^3)/12+a*2^k)
          ≤ (m+1)*γ*(1/4)^k*((((k+3)*T)^3)/12+a*2^k) := by
            gcongr; exact bad_mass hA hh hm hγ (min_le_left _ _) hb j k
        _ = (m+1)*γ*((1/4)^k*(((k:ℝ)+3)^3*(T^3/12))+a*(1*((1/4)^k*2^k))) := by ring
        _ ≤ (m+1)*γ*((1/2)^k*(((k:ℝ)+3)^3*(T^3/12))+a*(((k:ℝ)+3)^3*((1/4)^k*2^k))) := by gcongr
        _ = γ*(2*((m+1)*(T^3/12+a)*C))/(2*C)*(((k:ℝ)+3)^3*(1/2)^k) := by rw [h6]; field_simp
        _ ≤ _ := by gcongr
    have p2 : 16*(((k+3)*T)^2*four)/(h^2*(a*2^k)) ≤ ε/(2*C)*(((k:ℝ)+3)^3*(1/2)^k) := by
      calc 16*(((k+3)*T)^2*four)/(h^2*(a*2^k)) = 16*T^2*four/(h^2*a)*(((k:ℝ)+3)^2*(1/2)^k) := by
            rw [h8]; field_simp
        _ ≤ 16*T^2*(four+1)/(h^2*a)*(((k:ℝ)+3)^3*(1/2)^k) := by gcongr; linarith
        _ = _ := by
          congr 1
          simp only [a]; field_simp; norm_num
    calc _ ≤ ε/(2*C)*(((k:ℝ)+3)^3*(1/2)^k)+ε/(2*C)*(((k:ℝ)+3)^3*(1/2)^k) := add_le_add p1 p2
      _ = _ := by field_simp; ring
  refine (Finset.sum_le_sum fun k _ => term k).trans ?_
  rw [← Finset.mul_sum]
  calc ε/C*∑ k ∈ Finset.range N, ((k:ℝ)+3)^3*(1/2)^k ≤ ε/C*C := by gcongr; exact hs N
    _ = ε := by field_simp

end OracleCount.DropCuts

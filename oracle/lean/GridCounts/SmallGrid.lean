module

public import GridCounts.CellMax
public import GridCounts.Join
public import Mathlib.Algebra.Order.Chebyshev

/-! Lower bound when G is of order T = n^{1/3}. The partition into all cells
has loss of order T/n, and a partition into m bins has loss at least 1/(12m²). -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

variable {n G m : ℕ} {X : Fin n → ℝ} {B : Bins} {g : ℕ → ℕ}

/-- All bins except possibly the first are occupied. -/
theorem GridSeq.le_occupied (s : GridSeq B G m g) (hn : 0 < n) (hG : 0 < G)
    (h : ∀ l x r, (l,x) ∈ B → (x,r) ∈ B → 0 < sampleGain X l x r) : m ≤ occupied X B + 1 := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have key : m-1 ≤ occupied X B := by
    rw [← Finset.card_range (m-1)]
    refine Finset.card_le_card_of_injOn (fun i => ((g (i+1):ℝ)/G,(g (i+2):ℝ)/G)) ?_ ?_
    · intro i hi
      have hi' := Finset.mem_range.mp (Finset.mem_coe.mp hi)
      have h1 := s.lt i (by omega)
      have h2 := s.lt (i+1) (by omega)
      have h3 := ((grid_gain X hn hG h1 h2).1.mp (h _ _ _ (s.mem i (by omega)) (s.mem (i+1) (by omega)))).1
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨s.mem (i+1) (by omega),?_⟩)
      rw [grid_mass X h2.le]
      have h4 : (gridCum X G (g i):ℝ) ≤ gridCum X G (g (i+1)) := by exact_mod_cast gridCum_mono X G h1.le
      have h5 : (0:ℝ) < (g (i+1):ℝ)-g i := sub_pos.mpr (by exact_mod_cast h1)
      have h6 : (0:ℝ) < (g (i+1+1):ℝ)-g (i+1) := sub_pos.mpr (by exact_mod_cast h2)
      refine div_pos ?_ hn'
      have h7 := mul_nonneg (sub_nonneg.mpr h4) h6.le
      exact pos_of_mul_pos_left (by linarith) h5.le
    · intro i hi j hj hij
      have hi' := Finset.mem_range.mp (Finset.mem_coe.mp hi)
      have hj' := Finset.mem_range.mp (Finset.mem_coe.mp hj)
      have h1 : (g (i+1):ℝ)/G = (g (j+1):ℝ)/G := congrArg Prod.fst hij
      have h2 : g (i+1) = g (j+1) := by
        have := (div_left_inj₀ hG'.ne').mp h1
        exact_mod_cast this
      rcases lt_trichotomy i j with h|h|h
      · have := s.lt_of_lt (show i+1 < j+1 by omega) (by omega); omega
      · exact h
      · have := s.lt_of_lt (show j+1 < i+1 by omega) (by omega); omega
  omega

/-- m bins cannot approximate the line better than 1/(12m²). -/
theorem PartitionOn.loss_lower {allowed : ℝ → Prop} (h : PartitionOn allowed B) (hm : B.card ≤ m) (X : Fin n → ℝ) :
    1 ≤ 12*(m:ℝ)^2*totalLoss X B := by
  have hsum : ∑ e ∈ B, (e.2-e.1) = 1 := by
    have h1 := (h.integrate X (fun _ _ => 1) fun _ => continuous_const).2
    simp only [intervalIntegral.integral_const,smul_eq_mul,mul_one,sub_zero] at h1
    exact h1.symm
  have hcube : 1 ≤ (B.card:ℝ)^2*∑ e ∈ B, (e.2-e.1)^3 := by
    have h1 := pow_sum_div_card_le_sum_pow (s := B) (f := fun e => e.2-e.1)
      (fun e he => sub_nonneg.mpr (h.proper e he).2.1.le) 2
    have hne : 0 < B.card := Finset.card_pos.mpr (Finset.nonempty_of_sum_ne_zero (by rw [hsum]; norm_num))
    have hne' : (0:ℝ) < B.card := by exact_mod_cast hne
    rw [hsum,div_le_iff₀ (by positivity)] at h1
    norm_num at h1
    linarith
  have hloss : (∑ e ∈ B, (e.2-e.1)^3)/12 ≤ totalLoss X B := by
    rw [totalLoss,Finset.sum_div]
    refine Finset.sum_le_sum fun e he => ?_
    rw [sampleLoss,binLoss_eq (h.proper e he).2.1]
    have : 0 < e.2-e.1 := sub_pos.mpr (h.proper e he).2.1
    have : 0 ≤ (sampleMass X e.1 e.2 - (cdf e.2 - cdf e.1))^2/(e.2-e.1) := by positivity
    linarith
  have h0 : 0 ≤ ∑ e ∈ B, (e.2-e.1)^3 :=
    Finset.sum_nonneg fun e he => pow_nonneg (sub_nonneg.mpr (h.proper e he).2.1.le) 3
  have hm' : (B.card:ℝ) ≤ m := by exact_mod_cast hm
  calc 1 ≤ (B.card:ℝ)^2*∑ e ∈ B, (e.2-e.1)^3 := hcube
    _ ≤ (m:ℝ)^2*∑ e ∈ B, (e.2-e.1)^3 := by gcongr
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hloss (sq_nonneg (m:ℝ))]

def allCells (G : ℕ) : Bins := (Finset.range G).image fun e : ℕ => ((e:ℝ)/G,((e:ℝ)+1)/G)

theorem allCells_partition (hG : 0 < G) : PartitionOn (OnGrid G) (allCells G) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hmem {e} (he : e ∈ allCells G) : ∃ i < G, e = ((i:ℝ)/G,((i:ℝ)+1)/G) := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    exact ⟨i,Finset.mem_range.mp hi,rfl⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨i,hi,rfl⟩ := hmem he
    have h1 : ((i+1:ℕ):ℝ) ≤ G := by exact_mod_cast hi
    push_cast at h1
    exact ⟨by positivity,div_lt_div_of_pos_right (lt_add_one _) hG',(div_le_one hG').mpr h1⟩
  · intro e he
    obtain ⟨i,hi,rfl⟩ := hmem he
    exact ⟨⟨i,hi.le,rfl⟩,⟨i+1,hi,by push_cast; rfl⟩⟩
  · intro e he f hf
    obtain ⟨i,hi,rfl⟩ := hmem he
    obtain ⟨j,hj,rfl⟩ := hmem hf
    rcases lt_trichotomy i j with h|h|h
    · right; left
      have : ((i+1:ℕ):ℝ) ≤ j := by exact_mod_cast h
      push_cast at this
      exact div_le_div_of_nonneg_right this hG'.le
    · left; rw [h]
    · right; right
      have : ((j+1:ℕ):ℝ) ≤ i := by exact_mod_cast h
      push_cast at this
      exact div_le_div_of_nonneg_right this hG'.le
  · intro t ht
    have h0 : 0 ≤ t*G := mul_nonneg ht.1 hG'.le
    have h1 := Nat.floor_le h0
    have h2 := Nat.lt_floor_add_one (t*G)
    refine ⟨_,Finset.mem_image_of_mem _ (Finset.mem_range.mpr ((Nat.floor_lt h0).mpr ?_)),?_,?_⟩
    · nlinarith [ht.2]
    · exact (div_le_iff₀ hG').mpr h1
    · exact (lt_div_iff₀ hG').mpr h2

theorem small_grid_lower (D : ℝ) (hD : 1 ≤ D) : ∃ A : ℝ, 0 < A ∧ ∀ (n G : ℕ) (T : ℝ), 3 ≤ G → 2*G ≤ n →
    0 < T → (n:ℝ) = T^3 → T ≤ G → (G:ℝ) ≤ D*T →
    ∃ Y : (Fin n → ℝ) → ℝ, Integrable Y (iidLaw linearLaw n) ∧ (∀ X, 0 ≤ Y X) ∧
      ∫ X, Y X ∂iidLaw linearLaw n ≤ A*T ∧
      ∀ᵐ X ∂iidLaw linearLaw n, T^3 ≤ 12*(gridMinCount G X + 1)^2*Y X := by
  obtain ⟨M,hM,hcell⟩ := cell_max
  let A := 1+2*M*D
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A,hA,?_⟩
  intro n G T hG3 hGn hT hn hTG hGD
  obtain ⟨K,hK1,hK2,hK3,hK4⟩ := hcell n G hG3 hGn
  have hG0 : 0 < G := by omega
  have hG' : (0:ℝ) < G := by exact_mod_cast hG0
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  let Y (X : Fin n → ℝ) := (n:ℝ)/(12*(G:ℝ)^2) + 2*∑ e ∈ Finset.range G, K e X
  have hYi : Integrable Y (iidLaw linearLaw n) :=
    (integrable_const _).add ((integrable_finsetSum _ fun e _ => hK1 e).const_mul 2)
  have hY : ∫ X, Y X ∂iidLaw linearLaw n ≤ A*T := by
    have e : ∫ X, Y X ∂iidLaw linearLaw n = (n:ℝ)/(12*(G:ℝ)^2) +
        2*∑ e ∈ Finset.range G, ∫ X, K e X ∂iidLaw linearLaw n := by
      unfold Y
      rw [integral_add (f := fun _ => (n:ℝ)/(12*(G:ℝ)^2)) (g := fun X => 2*∑ e ∈ Finset.range G, K e X)
        (integrable_const _) ((integrable_finsetSum _ fun e _ => hK1 e).const_mul 2),
        integral_const_mul,integral_finsetSum _ fun e _ => hK1 e]
      simp
    rw [e]
    have h1 : (n:ℝ)/(12*(G:ℝ)^2) ≤ T := by
      rw [div_le_iff₀ (by positivity),hn]
      have : T^2 ≤ (G:ℝ)^2 := by gcongr
      nlinarith [mul_le_mul_of_nonneg_left this hT.le]
    have h2 : ∑ e ∈ Finset.range G, ∫ X, K e X ∂iidLaw linearLaw n ≤ G*M := by
      refine (Finset.sum_le_sum fun e _ => hK3 e).trans ?_
      simp
    have h3 : (G:ℝ)*M ≤ D*T*M := by gcongr
    unfold A; nlinarith
  have hY00 (X : Fin n → ℝ) : 0 ≤ Y X := by
    have := Finset.sum_nonneg fun e (_ : e ∈ Finset.range G) => hK2 e X
    unfold Y; positivity
  refine ⟨Y,hYi,hY00,hY,?_⟩
  · filter_upwards [hK4] with X hX
    obtain ⟨B,hB,hcount,hstrict⟩ := gridMin_strict X hG0
    obtain ⟨m,g,s⟩ := hB.valid.gridSeq hG0
    have hm := s.le_occupied hn0 hG0 hstrict
    have hcard : B.card ≤ m := by
      have hsub : B ⊆ (Finset.range m).image fun i => ((g i:ℝ)/G,(g (i+1):ℝ)/G) := by
        intro e he
        obtain ⟨i,hi,rfl⟩ := s.all e he
        exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range m).le)
    have h1 := hB.valid.loss_lower hcard X
    have h2 := hB.bound _ (allCells_partition hG0)
    rw [add_zero] at h2
    have hYb : (n:ℝ)*totalLoss X (allCells G) ≤ Y X := by
      unfold totalLoss allCells
      rw [Finset.sum_image (by
        intro i _ j _ hij
        have h3 : (i:ℝ)/G = (j:ℝ)/G := congrArg Prod.fst hij
        exact_mod_cast (div_left_inj₀ hG'.ne').mp h3),Finset.mul_sum]
      have h3 (e : ℕ) (he : e ∈ Finset.range G) :
          (n:ℝ)*sampleLoss X ((e:ℝ)/G) (((e:ℝ)+1)/G) ≤ (n:ℝ)/(12*(G:ℝ)^3) + 2*K e X := by
        have hlt : (e:ℝ)/G < ((e:ℝ)+1)/G := div_lt_div_of_pos_right (lt_add_one _) hG'
        have h4 := hX e (Finset.mem_range.mp he) (((e:ℝ)+1)/G) ⟨hlt,le_rfl⟩
        have h5 : leftCDF X (((e:ℝ)+1)/G) = (gridCum X G (e+1):ℝ)/n := by
          have := leftCDF_gridCum X G (e+1)
          push_cast at this; exact this
        have h6 : sampleMass X ((e:ℝ)/G) (((e:ℝ)+1)/G) = ((gridCum X G (e+1):ℝ) - gridCum X G e)/n := by
          have := grid_mass X (G := G) (Nat.le_succ e)
          push_cast at this; exact this
        rw [h5,mul_div_cancel₀ _ hn'.ne'] at h4
        rw [sampleLoss,binLoss_eq hlt,h6]
        have h7 : ((e:ℝ)+1)/G - (e:ℝ)/G = 1/G := by ring
        rw [h7]
        have h8 : (n:ℝ)*((1/(G:ℝ))^3/12 + (((gridCum X G (e+1):ℝ) - gridCum X G e)/n -
            (cdf (((e:ℝ)+1)/G) - cdf ((e:ℝ)/G)))^2/(1/G)) = (n:ℝ)/(12*(G:ℝ)^3) +
            ((gridCum X G (e+1):ℝ) - n*cdf (((e:ℝ)+1)/G) - (gridCum X G e - n*cdf ((e:ℝ)/G)))^2*(G/n) := by
          field_simp
          ring
        rw [h8]
        have h9 : (0:ℝ) < G/n := by positivity
        have h10 := mul_le_mul_of_nonneg_right h4 h9.le
        have h11 : K e X*(2*((n:ℝ)/G))*(G/n) = 2*K e X := by field_simp
        linarith
      refine (Finset.sum_le_sum h3).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      unfold Y
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      field_simp
    have hY0 := hY00 X
    have hmr : (m:ℝ) ≤ gridMinCount G X + 1 := by rw [hcount]; exact_mod_cast hm
    have hmc : 12*(m:ℝ)^2*Y X ≤ 12*(gridMinCount G X + 1)^2*Y X := by gcongr
    refine le_trans ?_ hmc
    have h12 := mul_le_mul_of_nonneg_left h2 hn'.le
    calc T^3 = n*1 := by rw [hn,mul_one]
      _ ≤ n*(12*(m:ℝ)^2*totalLoss X B) := by gcongr
      _ = 12*(m:ℝ)^2*(n*totalLoss X B) := by ring
      _ ≤ _ := by gcongr; exact h12.trans hYb

end OracleCount

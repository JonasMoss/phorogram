module

public import PseudoRegular.RunStep
public import PseudoRegular.RunWalk
public import PseudoRegular.RunLocal
public import PseudoRegular.RunPrice
import Mathlib.Tactic

/-! # Comparing a sample block to the factorial mesh
The coarse mesh controls the endpoint errors. Its factorial refinement
realizes each interior run while keeping the same coarse endpoints. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ}

theorem local_good {θ : ℝ} (ht : 0 ≤ θ) (hD : Dens f g) : LocalGood θ f g := by
  intro n N J T k K X ε η W ρ d ω₁ ω₂ ω₃ ω R hn hJ hT hk hε hε1 hη hw h1 h2 h3 hb o1 o2 o3
    hX B hB
  have hd : 2*d ≤ η := by
    have hr : ρ ≤ W := by nlinarith [hw.rle, hw.wp, hw.rp]
    nlinarith [hw.dle, hw.rp, hw.wle, hw.wp]
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN : (0:ℝ) < N := by exact_mod_cast (Nat.zero_le J).trans_lt hJ
  have hT0 : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hnode (i : ℕ) : node N (T*k) J i = pt ((J:ℝ)/N) (1/((N:ℝ)*(T*k))) i := by
    rw [node, pt]; push_cast; ring
  have he : (J:ℝ)/N + T*(1/((N:ℝ)*T)) = ((J:ℝ)+1)/N := by field_simp
  have S : Setting f g X B T k ((J:ℝ)/N) (1/((N:ℝ)*(T*k))) (1/((N:ℝ)*T)) ε d ω R :=
    { dens := hD, n_pos := hn, obs := hX, part := hB, k_pos := hk, five := hT
      D_pos := by positivity
      unit := by field_simp
      left := by positivity
      right := by
        rw [he, div_le_one hN]; exact_mod_cast hJ
      ε_pos := hε, ε_le := hε1, η_le := by linarith [hw.dp], fine := hw.fine
      cell := fun i hi y hy => by
        have h := hb.cell i hi y (by rwa [hnode, hnode])
        rw [hnode, div_le_iff₀ hn', ← le_div_iff₀ (by positivity)] at h
        exact h.trans_eq (by ring)
      base := fun i j hj hij h => by
        have hik : i ≤ T*k := by omega
        have h1 : ∃ b ∈ ({0, k, T*k-k, T*k} : Finset ℕ), i = b ∨ j = b := by
          rcases hij with h | h | h | h
          · exact ⟨_, by simp, Or.inl h⟩
          · exact ⟨k, by simp, Or.inl h⟩
          · exact ⟨T*k-k, by simp, Or.inr h⟩
          · exact ⟨T*k, by simp, Or.inr h⟩
        obtain ⟨b, hbm, h1⟩ := h1
        have h2 := hb.base b hbm i hik j hj h1 h
        have h3 : (0:ℝ) < (j:ℝ)-i := by
          rw [sub_pos]; exact_mod_cast (show i < j by omega)
        rw [hnode, hnode] at h2
        refine le_of_eq_of_le ?_ h2
        field_simp }
  let V := runV f X θ N T k K J
  have step : ∀ {i j : ℕ}, i < j →
      V j ≤ V i + (cellCost f X ((J:ℝ)/N) (1/((N:ℝ)*(T*k))) i j + θ) := by
    intro i j hij
    have base (i : ℕ) : node N (T*k*K.factorial) J (i*K.factorial) = node N (T*k) J i := by
      simp only [node,Nat.cast_mul,← mul_assoc]
      rw [mul_div_mul_right _ _ (show (K.factorial:ℝ) ≠ 0 by positivity)]
    have hij' := Nat.mul_lt_mul_of_pos_right hij (Nat.factorial_pos K)
    unfold V runV
    refine (opt_le _ hij').trans (add_le_add le_rfl (add_le_add ?_ le_rfl))
    refine (runEdge_single _ hij').trans_eq ?_
    rw [blockCost,base,base,hnode,hnode,cellCost]
  have jump : Jump f g X B T k ((J:ℝ)/N) (1/((N:ℝ)*(T*k))) (1/((N:ℝ)*T)) ε d θ η
      (oscCost ε W ρ d ω₁ ω₂ ω₃) V := by
    intro s u t i j M hs ht' hsu hu hst htb hm hc hij _ hi hj
    rw [he] at htb ⊢
    have hp {x : ℝ} {l : ℕ}
        (hx : x ∈ Ico (pt ((J:ℝ)/N) (1/((N:ℝ)*(T*k))) l)
          (pt ((J:ℝ)/N) (1/((N:ℝ)*(T*k))) (l+1))) :
        x - node N (T*k) J l ∈ Icc (0:ℝ) ((1/(k:ℝ))*(1/((N:ℝ)*T))) := by
      rw [hnode, show (1/(k:ℝ))*(1/((N:ℝ)*T)) = 1/((N:ℝ)*(T*k)) by field_simp]
      rw [pt_succ] at hx
      exact ⟨sub_nonneg.mpr hx.1, sub_le_iff_le_add'.mpr hx.2.le⟩
    exact run_step hD hn hX hB hε hε1 hw hk S.U_pos (by linarith) h1 h2 h3 o1 o2 o3
      hs ht' hsu hu hst htb hm hc hij (node_ge_first _ _ _ _) (hp hi) (hp hj)
  have hz : V 0 = 0 := by simp [V,runV,opt_zero]
  have ha : 0 ≤ oscCost ε W ρ d ω₁ ω₂ ω₃ := by unfold oscCost; positivity
  have h := compareU S step jump hz ht ha hd
  rw [he] at h
  have hv : blockU θ f X N (T*(k*K.factorial)) J = V (T*k) := by
    rw [← Nat.mul_assoc]
    rfl
  have e1 : 2*η*n*(1/((N:ℝ)*T))*(T*(1/((N:ℝ)*T))) = 2*η*n/((N:ℝ)^2*T) := by field_simp
  have e2 : 9*(n:ℝ)*(1/((N:ℝ)*T))^2 = 9*n/((N:ℝ)*T)^2 := by field_simp
  have e3 : 3*(1/((N:ℝ)*T)) = 3/((N:ℝ)*T) := by ring
  rw [e1, e2, e3] at h
  rw [hv]
  exact h

end OracleCount.PseudoRegular

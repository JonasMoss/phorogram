module

public import LineRisk.LineCompare

/-! # Block comparison between a line fit and mesh partitions on [0,1]

The blocks and the count errors are those of the copy on [0,1]. The fit is on the line. -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.LineRisk
open SharpRisk
variable {f φ γ : ℝ → ℝ} {o W : ℝ} {n N m J : ℕ} {X Y : Fin n → ℝ} {B : Bins}

theorem node_pt (N m J i : ℕ) : node N m J i = pt ((J:ℝ)/N) (1/((N:ℝ)*m)) i := by
  rw [node, pt]; ring

theorem blockOpt_eq (φ : ℝ → ℝ) (Y : Fin n → ℝ) (N m J : ℕ) :
    blockOpt φ Y N m J = opt (cellCost φ Y ((J:ℝ)/N) (1/((N:ℝ)*m))) m := by
  rw [blockOpt]; congr 1; ext i j
  rw [blockCost, node_pt, node_pt, cellCost]

/-- The block optimum of the copy is a function of the sample on the line. -/
theorem copy_blockOpt (h : Copy f φ X Y o W (1/8) (7/8)) (hN : 0 < N) (hm : 0 < m)
    (h1 : 1/4 ≤ (J:ℝ)/N) (h2 : ((J:ℝ)+1)/N ≤ 3/4) :
    blockOpt φ Y N m J = W * opt (cellCost f X (o+W*((J:ℝ)/N)) (W*(1/((N:ℝ)*m)))) m := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [blockOpt_eq, copy_opt h (by positivity) (by linarith)]
  rw [← node_pt, node_end N J hm]; linarith

/-- **One block.** B is any fit on the line. -/
theorem copy_block_compare (h : LineH1 f) (hφD : Dens φ γ)
    (hγ : ∀ y ∈ Ioo (1/8:ℝ) (7/8), γ y = W^2*deriv f (o+W*y))
    (hc : Copy f φ X Y o W (1/8) (7/8)) (hn : 0 < n) (hB : LineFit X B) {T k : ℕ} (hT : 5 ≤ T)
    (hk : 0 < k) (hN : 0 < N) (h1 : 1/4 ≤ (J:ℝ)/N) (h2 : ((J:ℝ)+1)/N ≤ 3/4) {ω R ε η : ℝ}
    (hb : BlockBounds φ Y N T k J ω R) (hε : 0 < ε) (hε1 : ε ≤ 1/3) (hη : η ≤ 1)
    (hkη : 1 ≤ ε*η*k) :
    blockOpt φ Y N (T*k) J ≤
      (1+3*ε) * (n * (W * sqErr f X B (o+W*((J:ℝ)/N)) (o+W*(((J:ℝ)+1)/N)))) +
      8*T/(ε*η^2)*ω + R + 2*η*n/((N:ℝ)^2*T) * (∫ x in (J:ℝ)/N..((J:ℝ)+1)/N, γ x ^ 2) +
      9*n/((N:ℝ)*T)^2 * ((∫ x in (J:ℝ)/N..(J:ℝ)/N+3/((N:ℝ)*T), γ x ^ 2) +
        ∫ x in ((J:ℝ)+1)/N-3/((N:ℝ)*T)..((J:ℝ)+1)/N, γ x ^ 2) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hT5 : (5:ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0:ℝ) < T := by linarith
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hW := hc.hW
  have hm : 0 < T*k := Nat.mul_pos (by omega) hk
  have hfc := lineH1_cont h
  have hnode (i : ℕ) : o+W*node N (T*k) J i =
      pt (o+W*((J:ℝ)/N)) (W/((N:ℝ)*(T*k))) i := by
    rw [node, pt]; push_cast; ring
  have hnl (i : ℕ) : 1/8 ≤ node N (T*k) J i := by linarith [node_ge_first N (T*k) J i]
  have hnr (i : ℕ) (hi : i ≤ T*k) : node N (T*k) J i ≤ 7/8 := by
    linarith [node_le_last hm hi N J]
  have h0 := line_compare h hn hB hT hk (z := o+W*((J:ℝ)/N)) (D := W/((N:ℝ)*(T*k)))
    (U := W/((N:ℝ)*T)) (ε := ε) (η := η) (ω := ω/W) (R := R/W) (by positivity) (by field_simp)
    hε hε1 hη hkη (fun i hi y hy => by
      rw [← hnode, ← hnode] at hy
      have hy1 : (y-o)/W ∈ Icc (node N (T*k) J i) (node N (T*k) J (i+1)) := by
        rw [mem_Icc, le_div_iff₀ hW, div_le_iff₀ hW]
        constructor <;> linarith [hy.1, hy.2]
      have h3 := hb.cell i hi _ hy1
      rw [copy_massErr hc hfc hφD.cont (hnl i) hy1.1 (hy1.2.trans (hnr _ hi)), hnode,
        show o+W*((y-o)/W) = y by field_simp; ring, div_le_iff₀ hn',
        ← le_div_iff₀ (by positivity)] at h3
      refine h3.trans_eq ?_
      field_simp) (fun i j hj hij hle => by
      have hik : i ≤ T*k := by omega
      have h3 : ∃ b ∈ ({0, k, T*k-k, T*k} : Finset ℕ), i = b ∨ j = b := by
        rcases hij with h | h | h | h
        · exact ⟨_, by simp, Or.inl h⟩
        · exact ⟨k, by simp, Or.inl h⟩
        · exact ⟨T*k-k, by simp, Or.inr h⟩
        · exact ⟨T*k, by simp, Or.inr h⟩
      obtain ⟨b, hbm, h3⟩ := h3
      have h4 := hb.base b hbm i hik j hj h3 hle
      have h5 : (0:ℝ) < (j:ℝ)-i := by
        rw [sub_pos]; exact_mod_cast (show i < j by omega)
      rw [copy_massErr hc hfc hφD.cont (hnl i) (node_mono N (T*k) J (by omega)) (hnr j hj),
        hnode, hnode] at h4
      rw [div_right_comm R W 4, le_div_iff₀ hW]
      refine le_of_eq_of_le ?_ h4
      field_simp)
  have hw : 3/((N:ℝ)*T) ≤ 1/N := by
    rw [div_le_div_iff₀ (by positivity) hN']; nlinarith
  have hw0 : 0 < 3/((N:ℝ)*T) := by positivity
  have hsp : ((J:ℝ)+1)/N = (J:ℝ)/N + 1/N := by ring
  have h1N : 0 < 1/(N:ℝ) := by positivity
  have he1 : o+W*((J:ℝ)/N)+T*(W/((N:ℝ)*T)) = o+W*(((J:ℝ)+1)/N) := by
    field_simp; ring
  have he2 : o+W*((J:ℝ)/N)+3*(W/((N:ℝ)*T)) = o+W*((J:ℝ)/N+3/((N:ℝ)*T)) := by ring
  have he3 : o+W*(((J:ℝ)+1)/N)-3*(W/((N:ℝ)*T)) = o+W*(((J:ℝ)+1)/N-3/((N:ℝ)*T)) := by ring
  have e1 := copy_en hγ (l := (J:ℝ)/N) (r := ((J:ℝ)+1)/N) (by linarith) (by linarith)
    (by linarith)
  have e2 := copy_en hγ (l := (J:ℝ)/N) (r := (J:ℝ)/N+3/((N:ℝ)*T)) (by linarith) (by linarith)
    (by linarith)
  have e3 := copy_en hγ (l := ((J:ℝ)+1)/N-3/((N:ℝ)*T)) (r := ((J:ℝ)+1)/N) (by linarith)
    (by linarith) (by linarith)
  rw [he1, he2, he3] at h0
  rw [en] at e1 e2 e3
  rw [copy_blockOpt hc hN hm h1 h2, e1, e2, e3]
  have hD : W*(1/((N:ℝ)*((T*k:ℕ):ℝ))) = W/((N:ℝ)*(T*k)) := by push_cast; ring
  rw [hD]
  refine (mul_le_mul_of_nonneg_left h0 hW.le).trans_eq ?_
  field_simp

end OracleCount.LineRisk

module

public import PilotLower.Active
public import PilotFine.Upper
public import GridH1.LowerPath

/-! # The lower bound for a pilot on one sample

`scale_exists` and `lower_path` of `GridH1` for best fits to a pilot, on grids with G ≤ E n^(3/4). -/

open MeasureTheory Set Filter Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.PilotLower
open SharpRisk GridGeneral GridH1 PilotFine
variable {f g : ℝ → ℝ} {lam hi : ℝ}

set_option maxHeartbeats 1000000 in
/-- `scale_exists` of `GridH1` for grids with G ≤ E n^(3/4). -/
theorem scale_exists_mul {n G : ℕ} {T lam M α E : ℝ} (hE : 1 ≤ E) (hT : 1 ≤ T) (hn : (n:ℝ) = T^3) (hG : T ≤ (G:ℝ))
    (htie : criticalSize n G ≤ E^2*((n:ℝ)/G)) (hl : 1 ≤ lam) (hM : 1 ≤ M) (hα : 0 < α) (hαM : 2*E ≤ α*M)
    (hlq : (2*M*(E*lam)^2)^2 ≤ criticalSize n G) :
    ∃ Q, Scale n G Q T lam (E^2*M) α := by
  have hT' : 0 < T := by linarith
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have hn1 : 0 < n := by exact_mod_cast hn0
  have hG' : (0:ℝ) < G := by linarith
  have hG0 : 0 < G := by exact_mod_cast hG'
  have hq := criticalSize_pos hn1 hG0
  have hq5 := criticalSize_pow (n := n) (G := G)
  have hJsq := gridOrder_sq hn1 hG0 hT' hn
  have hdrift := critical_drift hn1 hG0
  set q := criticalSize n G with hqd
  let L := 2*M*(E*lam)^2
  have hE0 : 0 < E := by linarith
  have hEl : 1 ≤ E*lam := one_le_mul_of_one_le_of_one_le hE hl
  have hlE : lam ≤ E*lam := by nlinarith
  have hl2 : 1 ≤ (E*lam)^2 := one_le_pow₀ hEl
  have hlam : E*lam ≤ (E*lam)^2 := by nlinarith
  have hE2 : 1 ≤ E^2 := one_le_pow₀ hE
  have hMM : M ≤ E^2*M := le_mul_of_one_le_left (by linarith) hE2
  have hML : 2*M ≤ L := by unfold L; nlinarith
  have hL : 2 ≤ L := by linarith
  have hlL : (E*lam)^2 ≤ L := by unfold L; nlinarith
  have hLq : L^2 ≤ q := hlq
  have hLq1 : L ≤ q := by nlinarith
  have hq1 : 2 ≤ q := by linarith
  have hG3 : (G:ℝ)^3 = q^5*T^3 := by rw [hq5, ← hn]; field_simp
  have hL3 : L^3 ≤ q^2 := by
    calc L^3 ≤ L^4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = (L^2)^2 := by ring
      _ ≤ q^2 := by gcongr
  have hTqL : L*(T*q) ≤ G := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hG'.le ?_
    rw [hG3]
    calc (L*(T*q))^3 = L^3*(q^3*T^3) := by ring
      _ ≤ q^2*(q^3*T^3) := by gcongr
      _ = _ := by ring
  have hLG : L*G ≤ T*q^3 := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
    calc (L*G)^3 = L^3*(q^5*T^3) := by rw [mul_pow, hG3]
      _ ≤ q^4*(q^5*T^3) := by
        gcongr
        exact hL3.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
      _ = _ := by ring
  have hMq : q ≤ M*q := by nlinarith
  let Q := ⌈M*q⌉₊
  have hQ1 : M*q ≤ Q := Nat.le_ceil _
  have hQ2 : (Q:ℝ) ≤ 2*M*q := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ M*q by positivity)).le
    change (Q:ℝ) ≤ _ at this; linarith
  have hQ' : (0:ℝ) < Q := by linarith
  set s := √((n:ℝ)/G) with hs
  have hs0 : 0 < s := by positivity
  have hss : s^2 = (n:ℝ)/G := sq_sqrt (by positivity)
  have hr0 : 0 < √q := by positivity
  have hrr : √q^2 = q := sq_sqrt hq.le
  have hrs : √q ≤ E*s := by
    rw [sqrt_le_left (by positivity), mul_pow, hss]; exact htie
  have hRR : √(Q:ℝ)^2 = Q := sq_sqrt hQ'.le
  have hR1 : √q ≤ √(Q:ℝ) := sqrt_le_sqrt (by linarith)
  have hr1 : 1 ≤ √q := one_le_sqrt.mpr (by linarith)
  -- the drift over q² cells
  have hrho : (n:ℝ)/G^2*q^2*√q = s := by
    have e : (n:ℝ)/G^2 = s^2/G := by rw [hss]; field_simp
    rw [e]
    calc s^2/G*q^2*√q = s*(s/G*(√q*q*q)) := by ring
      _ = s := by rw [hdrift, mul_one]
  have hrho0 : 0 < (n:ℝ)/G^2 := by positivity
  have hαM2 : 2*E ≤ α*M^2 := by nlinarith
  have hlow : α*M^2*s ≤ α*((n:ℝ)/G^2*(Q:ℝ)^2)*√q := by
    calc α*M^2*s = α*((n:ℝ)/G^2*(M*q)^2)*√q := by rw [← hrho]; ring
      _ ≤ _ := by gcongr
  have hqs : q ≤ E*(s*√(Q:ℝ)) := by
    calc q = √q*√q := by rw [← sq, hrr]
      _ ≤ E*s*√(Q:ℝ) := by gcongr
      _ = _ := by ring
  have hTGQ : T*G/(2*M*q) ≤ T*G/Q := by gcongr
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (2:ℝ) ≤ Q := by linarith
    exact_mod_cast this
  · refine hQ2.trans ?_
    calc 2*M*q ≤ 2*M*(E^2*((n:ℝ)/G)) := by gcongr
      _ = _ := by ring
  · refine le_of_mul_le_mul_right (le_trans ?_ hlow) hr0
    calc 2*√q ≤ 2*(E*s) := by gcongr
      _ = 2*E*s := by ring
      _ ≤ _ := by gcongr
  · refine le_of_mul_le_mul_right ?_ hr0
    calc α*((n:ℝ)/G^2*(Q:ℝ)^2)*√q ≤ α*((n:ℝ)/G^2*(2*M*q)^2)*√q := by gcongr
      _ = 4*α*M^2*s*1 := by rw [← hrho]; ring
      _ ≤ 4*α*M^2*s*(√(Q:ℝ)*√q) := by
        gcongr; nlinarith
      _ ≤ 4*α*(E^2*M)^2*s*(√(Q:ℝ)*√q) := by gcongr
      _ = _ := by ring
  · calc s ≤ α*M^2*s := le_mul_of_one_le_left hs0.le (by linarith)
      _ ≤ _ := hlow
      _ ≤ _ := by gcongr
  · refine le_of_mul_le_mul_left (le_trans ?_ hqs) hE0
    linarith
  · refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    rw [mul_pow, hss, hRR, hn, div_mul_eq_mul_div, div_le_iff₀ hG']
    have h1 : 2*M*(T*q) ≤ G := (mul_le_mul_of_nonneg_right hML (by positivity)).trans hTqL
    calc T^3*Q ≤ T^3*(2*M*q) := by gcongr
      _ = T^2*(2*M*(T*q)) := by ring
      _ ≤ T^2*G := by gcongr
      _ ≤ _ := by have : 0 < T^2*G := by positivity
                  nlinarith
  · refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_sqrt (by positivity : 0 ≤ T*G/Q), hss, hRR, hn]
    field_simp
  · refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    rw [mul_pow, sq_sqrt (by positivity)]
    have h1 : gridOrder n G^2 = T*G/q := by rw [← hJsq]; field_simp
    rw [h1]
    calc T*G/q = 2*M*(T*G/(2*M*q)) := by field_simp
      _ ≤ 2*M*(T*G/Q) := by gcongr
      _ ≤ (2*(E^2*M))^2*(T*G/Q) := by
        have : 2*M ≤ (2*(E^2*M))^2 := by nlinarith
        gcongr
  · apply le_sqrt_of_sq_le
    refine le_trans ?_ hTGQ
    rw [le_div_iff₀ (by positivity)]
    calc (lam*T)^2*(2*M*q) ≤ (E*lam*T)^2*(2*M*q) := by gcongr
      _ = T*(L*(T*q)) := by unfold L; ring
      _ ≤ T*G := by gcongr
  · apply le_sqrt_of_sq_le
    refine le_trans ?_ hTGQ
    have h1 : (G:ℝ)/Q^2 ≤ G/q^2 := by gcongr; linarith
    calc (lam*((G:ℝ)/Q^2))^2 ≤ (E*lam*((G:ℝ)/q^2))^2 := by gcongr
      _ = (L*G)*G/(2*M*q^4) := by unfold L; field_simp
      _ ≤ (T*q^3)*G/(2*M*q^4) := by gcongr
      _ = _ := by field_simp

/-- **The lower bound on one sample**, for a best fit to any target. The set I of cells contains the
bins around the marked cells, and lv is the sum of the levels. -/
theorem pilot_path {q : ℝ → ℝ} {I : Finset ℕ} {lv : ℕ} {d : Walker} {X : Fin d.n → ℝ} {B : Bins} {m k₀ K : ℕ} {t : ℕ → ℕ}
    {T M α ν c₁ A₂ D₀ Z : ℝ} {Kc V : ℕ → ℝ} {p : ℕ → Prop} {N : ℕ → ℕ → Prop}
    (hf : PosDens f g lam) (sp : Spot f lam hi 0 1) (hi1 : 1 ≤ hi) (hM : 2*M ≤ hi)
    (w : Scale d.n d.G d.Q T ν M α) (hd : d.Good lam hi) (hτ : d.τ = gridTime f d.G)
    (hda : d.a = √((d.n:ℝ)/d.G)*√(d.Q:ℝ)) (hA₂ : 0 < A₂)
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hB : GridFit q X d.G B) (s : GridSeq B d.G m t)
    (hstrip : c₁*(√((d.n:ℝ)/d.G)*√(d.Q:ℝ)/4)*T^2 ≤ ((Finset.univ.filter fun i : Fin d.n =>
      p ⌊X i*d.G⌋₊ ∧ |drift X B (X i)| ≤ √((d.n:ℝ)/d.G)*√(d.Q:ℝ)/4).card:ℝ))
    (hN : ∀ i < m, ∀ e, p e → t i+d.Q ≤ e → e+d.Q ≤ t (i+1) → N (t i) (t (i+1)) ∧
      Finset.Ico (t i) (t (i+1)) ⊆ I)
    (hI : I ⊆ Finset.range d.G) (hpI : ∀ e, p e → e ∈ I)
    (hKc : CellSup f X d.G hi Kc) (hKc0 : ∀ e, 0 ≤ Kc e) (hloss : (d.n:ℝ)*∑ e ∈ I, GridH1.cellErr f X B d.G e ≤ D₀)
    (hch : ∀ dir, (rewarded d N X (times f X) m t dir:ℝ) ≤ Z + A₂*d.Q*
      (m + lv))
    (hV : (lv:ℝ) ≤
      k₀*(2*m+1) + ∑ k ∈ Finset.Ico k₀ K, (2*V k + 1)) :
    c₁/(8*hi)*√(T*d.G/d.Q) ≤ 64*hi*(∑ e ∈ Finset.range d.G, Kc e)/d.Q^2 + 64*D₀/d.Q^2 +
      2*Z/d.Q + 2*D₀ + 4*A₂*∑ k ∈ Finset.Ico k₀ K, V k + 2*A₂*K +
      (2*A₂+6+4*A₂*k₀)*(m+1) := by
  have hG := hd.clock.gpos
  have hn := hd.clock.npos
  have hQ0 := hd.qpos
  have hG' : (0:ℝ) < d.G := by exact_mod_cast hG
  have hn' : (0:ℝ) < d.n := by exact_mod_cast hn
  have hQ : (0:ℝ) < d.Q := by exact_mod_cast hQ0
  have hhi : 0 < hi := by linarith
  have h1 := active_count_in (p := p) hI hpI hf.toDens sp hi1 hB.1 hn hG hQ0
    (w.size.trans (mul_le_mul_of_nonneg_right hM (by positivity))) (hKc.on hG le_rfl) hKc0 hX
    fun e he => inSpot_unit (Finset.mem_range.mp (hI (hpI e he)))
  have hC : Counted f d.G X := fun a b hab => gridTime_count hf X d.G hab
  have hle (i : ℕ) (hi' : i < m) : t (i+1) ≤ d.G := by
    have := s.le_of_le (show i+1 ≤ m by omega) le_rfl
    rwa [s.last] at this
  have h2 := active_rewarded_in hf.toDens hd (a₀ := 0) (b₀ := d.G) (fun a _ _ => by rw [hτ]) hda hX
    hC s hB.1 (p := p) (N := N) (I := I) fun i hi' e h1 h2 h3 =>
      ⟨(hN i hi' e h1 h2 h3).1, (hN i hi' e h1 h2 h3).2, Nat.zero_le _, hle i hi'⟩
  rw [hda] at h2
  set Ac := ((activeAt p X B d.G (√((d.n:ℝ)/d.G)*√(d.Q:ℝ))).card:ℝ)
  set R := √(T*d.G/d.Q)
  set SK := ∑ e ∈ Finset.range d.G, Kc e
  set Ls := ∑ e ∈ I, GridH1.cellErr f X B d.G e
  set Vs := ∑ k ∈ Finset.Ico k₀ K, V k
  have h3 : c₁/(8*hi)*(d.Q*R) ≤ 64*hi*SK/d.Q + 64*(d.n*Ls)/d.Q + Ac := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2*hi*((d.n:ℝ)/d.G))
    calc 2*hi*((d.n:ℝ)/d.G)*(c₁/(8*hi)*(d.Q*R)) = c₁/4*((d.n:ℝ)/d.G*(d.Q*R)) := by
          field_simp; ring
      _ = c₁*(√((d.n:ℝ)/d.G)*√(d.Q:ℝ)/4)*T^2 := by rw [← w.balance]; ring
      _ ≤ _ := hstrip.trans h1
  have hlv : (lv:ℝ) ≤ 2*k₀*(m+1) + 2*Vs + K := by
    refine hV.trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h4 : (∑ k ∈ Finset.Ico k₀ K, (1:ℝ)) ≤ K := by
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      exact_mod_cast Nat.sub_le _ _
    have h5 : (0:ℝ) ≤ k₀ := Nat.cast_nonneg _
    linarith
  have h4 : (rewarded d N X (times f X) m t true:ℝ) + rewarded d N X (times f X) m t false ≤
      2*Z + 2*A₂*d.Q*((m:ℝ)+lv) := by linarith [hch true, hch false]
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have h5 : c₁/(8*hi)*(d.Q*R) ≤ 64*hi*SK/d.Q + 64*D₀/d.Q + 2*Z + 2*A₂*d.Q*((m:ℝ)+lv) +
      6*d.Q*m + 2*(d.Q*D₀) := by
    have e1 : 64*(d.n*Ls)/d.Q ≤ 64*D₀/d.Q := by gcongr
    have e2 : 2*(d.Q*(d.n*Ls)) ≤ 2*(d.Q*D₀) := by gcongr
    linarith
  have h6 : c₁/(8*hi)*R ≤ 64*hi*SK/d.Q^2 + 64*D₀/d.Q^2 + 2*Z/d.Q + 2*A₂*((m:ℝ)+lv) + 6*m + 2*D₀ := by
    refine le_of_mul_le_mul_left ?_ hQ
    calc d.Q*(c₁/(8*hi)*R) = c₁/(8*hi)*(d.Q*R) := by ring
      _ ≤ _ := h5
      _ = _ := by field_simp
  have h7 : 2*A₂*((m:ℝ)+lv) ≤ 2*A₂*(m+(2*k₀*(m+1) + 2*Vs + K)) := by gcongr
  have h8 : 0 ≤ A₂ := hA₂.le
  refine h6.trans ?_
  linarith

end OracleCount.PilotLower

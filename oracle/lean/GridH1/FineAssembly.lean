module
public import GridH1.DyadicSupply
public import GridH1.CappedSplit
public import GridH1.CappedLift
public import GridH1.StrictPhaseSites

/-! The final least-count inequality at a fixed grid and sample.
The two alternatives correspond to the first width being capped or free. -/
open Set MeasureTheory Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridFine GridMiddle GridGeneral
private theorem absorb_four {B C c m Q S N V : ℝ}
    (bp : 0 < B) (cp : 0 < C) (hc : 0 < c) (qp : 0 < Q)
    (_vp : 0 ≤ V) (ms : m ≤ 2*N+1)
    (big : 32*B*C/c ≤ S) (cmp : Q*S ≤ B*V)
    (bound : c/4*V ≤ 6*Q*N + (Q*(C*m+c/(32*B)*S) +
      (c/32*V+c/32*V+c/32*V+c/32*V))) :
    c/(16*B*(6+2*C))*S ≤ N := by
  have h : C ≤ c/(32*B)*S := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ hc).mp big]
  have cost : Q*(C*m+c/(32*B)*S) ≤ 2*Q*C*N+c/16*V := by
    calc
      _ ≤ Q*(2*C*N+2*(c/(32*B))*S) := by
        apply mul_le_mul_of_nonneg_left _ qp.le
        linarith only [h,mul_le_mul_of_nonneg_left ms cp.le]
      _ = 2*Q*C*N + c/(16*B)*(Q*S) := by ring
      _ ≤ 2*Q*C*N + c/(16*B)*(B*V) := by gcongr
      _ = _ := by field_simp
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ qp
  linarith only [mul_le_mul_of_nonneg_left cmp hc.le,
    mul_le_mul_of_nonneg_left bound bp.le,mul_le_mul_of_nonneg_left cost bp.le,
    show 0 ≤ B*c*V by positivity]

set_option maxHeartbeats 1200000 in
theorem fine_count_at {f g : ℝ → ℝ} {n G Q N : ℕ} {X : Fin n → ℝ}
    {A B a lam M c D C J T h H e w₁ w₂ w₃ R₁ R₂ R₃ : ℝ} {O : Set ℝ}
    (hf : PosDens f g lam) (bound : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (hn : 0 < n) (hg : 0 < G) (qp : 0 < Q) (te : (n:ℝ)^(1/3:ℝ) = T)
    (jp : 0 < J) (cp : 0 < C) (hc : 0 < c)
    (big : 32*J*C/c ≤ gridOrder n G) (cmp : Q*gridOrder n G ≤ J*(H*G/T))
    (bd : D ≤ H/4) (bk : (M+1)*((n:ℝ)/G) ≤ H/4) (bt : H/4 ≤ T)
    (bn : H/4 ≤ √(n*width N)) (bq : H ≤ Q*((n:ℝ)/G)) (wg : 8 ≤ w₃*G)
    (depth : width N ≤ lam*w₃/4)
    (hh : H = h*Q) (large : 64 ≤ H) (ep : 0 < e)
    (p₁ : 0 < R₁) (p₂ : 0 < R₂) (v₁ : 0 < w₁) (v₂ : 0 < w₂) (v₃ : 0 < w₃)
    (w31 : w₃ ≤ w₁) (w32 : w₃ ≤ w₂) (cut : 4/h ≤ R₃)
    (mid : 64 ≤ e*w₂*((n:ℝ)/G)*R₁^2*H) (last : 64 ≤ e*w₃*((n:ℝ)/G)*R₂^2*H)
    (first : 256*(M+1)^2*((n:ℝ)/G) ≤ e*w₁*H ∨
      ∃ b K : ℝ, w₃ ≤ b/T ∧ 64 ≤ e*w₁*K*T ∧ CappedSites f A B O b K X G T H (c/32))
    (supply : DyadicSupply X f g G N A B a O lam M c D)
    (ordinary : NonresonantBound f g A B a X G Q h H C (c/(32*J)))
    (b₁ : BandBound f A B O X G (M+1) R₁ (e*w₁) w₁ H (c/32*(H*G/T)))
    (b₂ : BandBound f A B O X G (M+1) R₂ (e*w₂) w₂ H (c/32*(H*G/T)))
    (b₃ : BandBound f A B O X G (M+1) R₃ (e*w₃) w₃ H (c/32*(H*G/T))) :
    c/(16*J*(6+2*C))*gridOrder n G ≤ gridMinOf f G X := by
  obtain ⟨P,fit,mn,strict⟩ := min_strict hf.cont X hg
  obtain ⟨m,s,seq⟩ := fit.1.gridSeq hg
  have tp : 0 < T := by rw [← te]; positivity
  have hp : 0 < H := by linarith
  have np : 0 < (n:ℝ)/G := by positivity
  have total := supply.apply_width fit seq bd bk (bt.trans_eq te.symm) bn Q
    (by linarith only [bq]) hf.pos wg depth
  rw [show 4*(H/4) = H by ring,te] at total
  have count := unmergeable_seq_le_twice hf.cont fit strict seq
  have nonres := ordinary P fit strict m s seq
  rw [mn]
  refine absorb_four (m := m) jp cp hc (by positivity : 0 < (Q:ℝ))
    (by positivity) (by exact_mod_cast count) big cmp ?_
  rw [show c/4*(H*G/T) = c*(H/4)*G/T by ring]
  refine total.trans (add_le_add le_rfl ?_)
  rcases first with free|⟨b,K,wc,first,capped⟩
  · have split := certified_split_of_cover (g := g) (a := a) hn hg fit seq hf.cont bound
      w31 w32 (fun _ height bad => uncapped_three_bands hh large np ep p₁ p₂ v₁ v₂ v₃
        cut mid last free height bad) b₁ b₂ b₃
    exact split.trans (add_le_add nonres (le_add_of_nonneg_right (by positivity)))
  · have split := certified_split_of_capped_cover (g := g) (a := a) hn hg fit seq hf.cont bound
      w31 w32 wc (fun _ _ bad => capped_three_bands hh large np ep p₁ p₂ v₁ v₂ v₃
        cut mid last first bad) b₁ b₂ b₃ capped
    exact split.trans (add_le_add nonres le_rfl)

set_option maxHeartbeats 1200000 in
theorem fine_count_probability {f g : ℝ → ℝ} {n G Q N : ℕ} {ε : ℝ}
    {A B a lam M c D C J T h H e w₁ w₂ w₃ R₁ R₂ R₃ : ℝ} {O : Set ℝ}
    (hf : PosDens f g lam) (bound : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (hn : 0 < n) (hg : 0 < G) (qp : 0 < Q) (te : (n:ℝ)^(1/3:ℝ) = T)
    (jp : 0 < J) (cp : 0 < C) (hc : 0 < c)
    (big : 32*J*C/c ≤ gridOrder n G) (cmp : Q*gridOrder n G ≤ J*(H*G/T))
    (bd : D ≤ H/4) (bk : (M+1)*((n:ℝ)/G) ≤ H/4) (bt : H/4 ≤ T)
    (bn : H/4 ≤ √(n*width N)) (bq : H ≤ Q*((n:ℝ)/G)) (wg : 8 ≤ w₃*G)
    (depth : width N ≤ lam*w₃/4)
    (hh : H = h*Q) (large : 64 ≤ H) (ep : 0 < e)
    (p₁ : 0 < R₁) (p₂ : 0 < R₂) (v₁ : 0 < w₁) (v₂ : 0 < w₂) (v₃ : 0 < w₃)
    (w31 : w₃ ≤ w₁) (w32 : w₃ ≤ w₂) (cut : 4/h ≤ R₃)
    (mid : 64 ≤ e*w₂*((n:ℝ)/G)*R₁^2*H) (last : 64 ≤ e*w₃*((n:ℝ)/G)*R₂^2*H)
    (first : (iidLaw (densLaw f) n).real {X | ¬ (256*(M+1)^2*((n:ℝ)/G) ≤ e*w₁*H ∨
      ∃ b K : ℝ, w₃ ≤ b/T ∧ 64 ≤ e*w₁*K*T ∧ CappedSites f A B O b K X G T H (c/32))} ≤ ε)
    (supply : (iidLaw (densLaw f) n).real {X | ¬ DyadicSupply X f g G N A B a O lam M c D} ≤ ε)
    (ordinary : (iidLaw (densLaw f) n).real {X | ¬ NonresonantBound f g A B a X G Q h H C (c/(32*J))} ≤ ε)
    (b₁ : (iidLaw (densLaw f) n).real {X | ¬ BandBound f A B O X G (M+1) R₁ (e*w₁) w₁ H (c/32*(H*G/T))} ≤ ε)
    (b₂ : (iidLaw (densLaw f) n).real {X | ¬ BandBound f A B O X G (M+1) R₂ (e*w₂) w₂ H (c/32*(H*G/T))} ≤ ε)
    (b₃ : (iidLaw (densLaw f) n).real {X | ¬ BandBound f A B O X G (M+1) R₃ (e*w₃) w₃ H (c/32*(H*G/T))} ≤ ε) :
    (iidLaw (densLaw f) n).real
      {X | gridMinOf f G X < c/(16*J*(6+2*C))*gridOrder n G} ≤ 6*ε := by
  have := hf.prob
  have u := (measureReal_union_le _ _).trans (add_le_add first supply)
  have v := (measureReal_union_le _ _).trans (add_le_add ordinary b₁)
  have z := (measureReal_union_le _ _).trans (add_le_add b₂ b₃)
  have uv := (measureReal_union_le _ _).trans (add_le_add u v)
  have all := (measureReal_union_le _ _).trans (add_le_add uv z)
  refine le_trans ?_ (all.trans_eq (by ring))
  refine measureReal_mono ?_
  intro X small
  by_contra out
  obtain ⟨uv',z'⟩ := not_or.mp out
  obtain ⟨u',v'⟩ := not_or.mp uv'
  obtain ⟨i,j⟩ := not_or.mp u'
  obtain ⟨k,l⟩ := not_or.mp v'
  obtain ⟨m,o⟩ := not_or.mp z'
  exact (not_lt.mpr (fine_count_at hf bound hn hg qp te jp cp hc big cmp bd bk bt bn bq wg depth
    hh large ep p₁ p₂ v₁ v₂ v₃ w31 w32 cut mid last (not_not.mp i) (not_not.mp j)
    (not_not.mp k) (not_not.mp l) (not_not.mp m) (not_not.mp o))) small

end OracleCount.GridH1

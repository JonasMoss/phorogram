module
public import GridH1.LargestBand
public import GridH1.ArithmeticPath

/-! Lift unreduced rationals to group bounded resonances in three bands. -/
open Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open GridMiddle GridFine SharpRisk

variable {ν R u v h Q x K : ℝ}

theorem lift_denominator {r p : ℕ} (hr : 0 < r) (hR : (r:ℝ) ≤ R)
    (close : |u/ν - p/(ν*r)| ≤ v/2) : band ν R v u := by
  have rp : 0 < (r:ℝ) := by exact_mod_cast hr
  have pos := rp.trans_le hR
  let k := ⌈R/r⌉₊
  have kp : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have lo : R ≤ (k:ℝ)*r := (div_le_iff₀ rp).mp (Nat.le_ceil _)
  have hi := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
    (by positivity : 0 ≤ R/(r:ℝ))) rp
  rw [add_mul,div_mul_cancel₀ _ rp.ne',one_mul] at hi
  refine ⟨k*r,p*k,by positivity,by push_cast; exact lo,?_,?_⟩
  · push_cast
    unfold k
    linarith
  push_cast
  rw [mul_left_comm ν (k:ℝ),mul_comm (k:ℝ) (ν*r),mul_div_mul_right _ _ (by positivity : (k:ℝ) ≠ 0)]
  exact close

private theorem lift_close {r p : ℕ} (hp : 0 < ν) (hh : 0 < h*Q) (hr : 0 < r)
    (hR : (r:ℝ) ≤ R) (close : |u*r-p| < 32/(r*(h*Q)))
    (size : 64 ≤ v*(ν*(r:ℝ)^2*(h*Q))) : band ν R v u := by
  refine lift_denominator (p := p) hr hR ?_
  calc
    _ = |u*r-p|/(ν*r) := by
      rw [show u/ν-p/(ν*r) = (u*r-p)/(ν*r) by field_simp,abs_div,abs_of_pos (by positivity : 0 < ν*r)]
    _ ≤ 32/(r*(h*Q))/(ν*r) := div_le_div_of_nonneg_right close.le (by positivity)
    _ = 64/(ν*(r:ℝ)^2*(h*Q))/2 := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr size) (by norm_num)

/-- With x = n^(1/240), K absorbs the fixed grid and height constants. -/
theorem three_bands (hk : 1 ≤ K) (big : 256*K^6 ≤ x)
    (low : 1/(K*x^80) ≤ ν) (high : ν ≤ K/x^80)
    (cut : 4/h ≤ K*x^112) (depth : x^32/K ≤ h*Q) (height : u/ν ≤ K)
    (bad : BadHeight h Q u) :
    band ν (x^92) (1/x^111) u ∨ band ν (x^102) (1/x^131) u ∨
      band ν (K*x^112) (1/x^151) u := by
  have kp : 0 < K := by linarith
  have xp : 0 < x := lt_of_lt_of_le (by positivity) big
  have k6 : K ≤ K^6 := by simpa using pow_le_pow_right₀ hk (by decide : 1 ≤ 6)
  have xo : 1 ≤ x := by linarith
  have np : 0 < ν := lt_of_lt_of_le (by positivity) low
  have hp : 0 < h*Q := lt_of_lt_of_le (by positivity) depth
  obtain ⟨r,p,hr,hr',pp,close⟩ := bad
  have ro : (1:ℝ) ≤ r := by exact_mod_cast hr
  have large : 64 ≤ h*Q := by
    refine le_trans ?_ depth
    rw [le_div_iff₀ kp]
    have xx : x ≤ x^32 := by simpa using pow_le_pow_right₀ xo (by decide : 1 ≤ 32)
    linarith
  have near : |u*r-p| < 1/2 := close.trans_le ((div_le_iff₀ (by positivity)).mpr
      (by linarith [le_mul_of_one_le_left hp.le ro]))
  have ur : 1/2 ≤ u*r := by
    linarith [(abs_lt.mp near).1,show (1:ℝ) ≤ p by exact_mod_cast pp]
  have bound : u ≤ K*(K/x^80) := ((div_le_iff₀ np).mp height).trans
    (mul_le_mul_of_nonneg_left high kp.le)
  have first : x^80/(2*K^2) ≤ r := by
    have z := ur.trans (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg r))
    field_simp at z ⊢
    linarith
  have e : 64*K^2 ≤ x^5 := by
    have xx : x ≤ x^5 := by simpa using pow_le_pow_right₀ xo (by decide : 1 ≤ 5)
    linarith [pow_le_pow_right₀ hk (by decide : 2 ≤ 6),sq_nonneg K]
  rcases le_or_gt (r:ℝ) (x^92) with a|a
  · left
    refine lift_close np hp hr a close ?_
    calc
      _ ≤ 1/x^111*(1/(K*x^80)*(x^80/(2*K^2))^2*(x^32/K)) := by field_simp; linarith
      _ ≤ _ := by gcongr
  right
  rcases le_or_gt (r:ℝ) (x^102) with b|b
  · left
    refine lift_close np hp hr b close ?_
    calc
      _ ≤ 1/x^131*(1/(K*x^80)*(x^92)^2*(x^32/K)) := by field_simp; exact e
      _ ≤ _ := by gcongr
  right
  refine lift_close np hp hr (hr'.trans cut) close ?_
  calc
    _ ≤ 1/x^151*(1/(K*x^80)*(x^102)^2*(x^32/K)) := by field_simp; exact e
    _ ≤ _ := by gcongr

/-- A deterministic union bound. Every site has a bounded fitted height,
a nearby Calm witness and a resonant rate. The three windows may overlap. -/
theorem three_band_sites_of_cover {R₁ R₂ R₃ v₁ v₂ v₃ w₁ w₂ w₃ : ℝ} {n G m : ℕ} {X : Fin n → ℝ} {P : Bins} {s : ℕ → ℕ}
    {f : ℝ → ℝ} {A B C H z₁ z₂ z₃ : ℝ} {O : Set ℝ} {S : Finset ℕ}
    (hn : 0 < n) (hg : 0 < G) (fit : GridFit f X G P) (seq : GridSeq P G m s)
    (w31 : w₃ ≤ w₁) (w32 : w₃ ≤ w₂)
    (cover : ∀ u : ℝ, u/((n:ℝ)/G) ≤ C → BadHeight h Q u →
      band ((n:ℝ)/G) R₁ v₁ u ∨ band ((n:ℝ)/G) R₂ v₂ u ∨
        band ((n:ℝ)/G) R₃ v₃ u)
    (b₁ : BandBound f A B O X G C R₁ v₁ w₁ H z₁)
    (b₂ : BandBound f A B O X G C R₂ v₂ w₂ H z₂)
    (b₃ : BandBound f A B O X G C R₃ v₃ w₃ H z₃)
    (sites : ∀ k ∈ S, ∃ i, i < m ∧ A ≤ (s i:ℝ)/G ∧ (s (i+1):ℝ)/G ≤ B ∧
      seqHeight X G s i ≤ C ∧ BadHeight h Q (binHeight X G s i) ∧
      (k:ℝ)/G ∈ Set.Icc ((s i:ℝ)/G) ((s (i+1):ℝ)/G) ∧ |drift X P ((k:ℝ)/G)| ≤ H ∧
      ∃ y ∈ Set.Icc A B, y ∉ O ∧ |y-(k:ℝ)/G| ≤ w₃) :
    (S.card:ℝ) ≤ z₁+z₂+z₃ := by
  let F (R v w : ℝ) := S.filter fun k => ∃ i, BandSite X P G m s A B C R v w H O i k
  let U := F R₁ v₁ w₁
  let V := F R₂ v₂ w₂
  let W := F R₃ v₃ w₃
  have sub : S ⊆ U ∪ V ∪ W := by
    intro k ks
    obtain ⟨i,im,l,r,c,bad,loc,d,y,ym,out,near⟩ := sites k ks
    have cap := c
    rw [← bin_density hn hg seq X i im] at cap
    rcases cover _ cap bad with a|a|a
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨ks,i,im,l,r,c,a,loc,d,y,ym,out,near.trans w31⟩))
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨ks,i,im,l,r,c,a,loc,d,y,ym,out,near.trans w32⟩))
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ks,i,im,l,r,c,a,loc,d,y,ym,out,near⟩)
  have bound := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_union_le _ _) le_rfl))
  have cast := Nat.cast_le (α := ℝ) |>.mpr bound
  push_cast at cast
  exact cast.trans (add_le_add (add_le_add
    (b₁ P fit m s seq U fun _ h => (Finset.mem_filter.mp h).2)
    (b₂ P fit m s seq V fun _ h => (Finset.mem_filter.mp h).2))
    (b₃ P fit m s seq W fun _ h => (Finset.mem_filter.mp h).2))

theorem three_band_sites {n G m : ℕ} {X : Fin n → ℝ} {P : Bins} {s : ℕ → ℕ}
    {f : ℝ → ℝ} {A B C H z₁ z₂ z₃ : ℝ} {O : Set ℝ} {S : Finset ℕ}
    (hn : 0 < n) (hg : 0 < G) (fit : GridFit f X G P) (seq : GridSeq P G m s)
    (hk : 1 ≤ K) (big : 256*K^6 ≤ x)
    (low : 1/(K*x^80) ≤ (n:ℝ)/G) (high : (n:ℝ)/G ≤ K/x^80)
    (cut : 4/h ≤ K*x^112) (depth : x^32/K ≤ h*Q) (ceiling : C ≤ K)
    (b₁ : BandBound f A B O X G C (x^92) (1/x^111) (1/x^110) H z₁)
    (b₂ : BandBound f A B O X G C (x^102) (1/x^131) (1/x^130) H z₂)
    (b₃ : BandBound f A B O X G C (K*x^112) (1/x^151) (1/x^150) H z₃)
    (sites : ∀ k ∈ S, ∃ i, i < m ∧ A ≤ (s i:ℝ)/G ∧ (s (i+1):ℝ)/G ≤ B ∧
      seqHeight X G s i ≤ C ∧ BadHeight h Q (binHeight X G s i) ∧
      (k:ℝ)/G ∈ Set.Icc ((s i:ℝ)/G) ((s (i+1):ℝ)/G) ∧ |drift X P ((k:ℝ)/G)| ≤ H ∧
      ∃ y ∈ Set.Icc A B, y ∉ O ∧ |y-(k:ℝ)/G| ≤ 1/x^150) :
    (S.card:ℝ) ≤ z₁+z₂+z₃ := by
  have xo : 1 ≤ x := by linarith [one_le_pow₀ (n := 6) hk]
  exact three_band_sites_of_cover hn hg fit seq (by gcongr; norm_num : 1/x^150 ≤ 1/x^110)
    (by gcongr; norm_num : 1/x^150 ≤ 1/x^130)
    (fun _ cap bad => three_bands hk big low high cut depth (cap.trans ceiling) bad)
    b₁ b₂ b₃ sites

/-- The two overlap tests and the lower bound on the first denominator
suffice for arbitrary tolerances and cutoffs. -/
theorem witness_cover {C R₁ R₂ v₂ v₃ : ℝ} (xp : 0 < x) (np : 0 < ν) (cp : 0 < C)
    (large : 64 ≤ h*Q) (first : 256*C^2*x^111 ≤ h*Q/ν)
    (p₁ : 0 < R₁) (p₂ : 0 < R₂) (v₂p : 0 < v₂) (v₃p : 0 < v₃)
    (mid : 64 ≤ v₂*(ν*R₁^2*(h*Q))) (last : 64 ≤ v₃*(ν*R₂^2*(h*Q)))
    (height : u/ν ≤ C) (bad : BadHeight h Q u) :
    band ν R₁ (1/x^111) u ∨ band ν R₂ v₂ u ∨ band ν (4/h) v₃ u := by
  have hp : 0 < h*Q := by linarith
  obtain ⟨r,p,hr,cut,pp,close⟩ := bad
  have ro : (1:ℝ) ≤ r := by exact_mod_cast hr
  have near : |u*r-p| < 1/2 := close.trans_le ((div_le_iff₀ (by positivity)).mpr
    (by linarith [le_mul_of_one_le_left hp.le ro]))
  have ur : 1/2 ≤ u*r := by
    linarith [(abs_lt.mp near).1,show (1:ℝ) ≤ p by exact_mod_cast pp]
  have low : 1/(2*C*ν) ≤ r := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [ur,mul_le_mul_of_nonneg_right ((div_le_iff₀ np).mp height) (Nat.cast_nonneg r)]
  rcases le_or_gt (r:ℝ) R₁ with a|a
  · left
    refine lift_close np hp hr a close ?_
    calc
      _ ≤ 1/x^111*(ν*(1/(2*C*ν))^2*(h*Q)) := by
        field_simp at first ⊢
        linarith only [first]
      _ ≤ _ := by gcongr
  right
  rcases le_or_gt (r:ℝ) R₂ with b|b
  · left
    refine lift_close np hp hr b close ?_
    calc
      _ ≤ v₂*(ν*R₁^2*(h*Q)) := mid
      _ ≤ _ := by gcongr
  right
  refine lift_close np hp hr cut close (last.trans ?_)
  gcongr

/-- Moving cutoffs keep the product ν R² independent of the mesh in the
first two bands. The last band ends at the actual arithmetic cutoff. -/
theorem adaptive_cover {C : ℝ} (big : 64 ≤ x) (np : 0 < ν) (cp : 0 < C)
    (depth : x^30 ≤ h*Q) (first : 256*C^2*x^111 ≤ h*Q/ν)
    (height : u/ν ≤ C) (bad : BadHeight h Q u) :
    band ν (x^52/√ν) (1/x^111) u ∨ band ν (x^62/√ν) (1/x^131) u ∨
      band ν (4/h) (1/x^151) u := by
  have xo : 1 ≤ x := by linarith
  have xp : 0 < x := by linarith
  have hp : 0 < h*Q := lt_of_lt_of_le (by positivity) depth
  have large : 64 ≤ h*Q :=
    big.trans ((show x ≤ x^30 by simpa using pow_le_pow_right₀ xo (by decide : 1 ≤ 30)).trans depth)
  have slack : 64 ≤ x^3 := big.trans (by simpa using pow_le_pow_right₀ xo (by decide : 1 ≤ 3))
  refine witness_cover xp np cp large first (by positivity) (by positivity)
    (by positivity) (by positivity) ?_ ?_ height bad
  · calc
      _ ≤ 1/x^131*(ν*(x^52/√ν)^2*x^30) := by
        rw [div_pow,sq_sqrt np.le]; field_simp; exact slack
      _ ≤ _ := by gcongr
  calc
    _ ≤ 1/x^151*(ν*(x^62/√ν)^2*x^30) := by
      rw [div_pow,sq_sqrt np.le]; field_simp; exact slack
    _ ≤ _ := by gcongr

end OracleCount.GridH1

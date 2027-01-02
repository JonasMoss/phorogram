module

public import GridMiddle.Conditional
public import GridMiddle.StripSupply
public import GridMiddle.Parameters

/-! After deletion, only resonances with spacing G/r² below K n/(16 T)
can still cost sites. All constants are uniform over deterministic grids. -/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle
open GridFine

/-- The surviving part of BadHeight, with the original numerator tolerance. -/
def residualHeight (n G Q : ℕ) (K v : ℝ) : Prop :=
  let h := strip n G Q
  ∃ r p : ℕ, 1 ≤ r ∧ (r:ℝ) ≤ 4/h ∧ 1 ≤ p ∧ |v*r-p| < 32/(r*(h*Q)) ∧
    16*(n:ℝ)^(1/3:ℝ) < K*((n:ℝ)/G)*r^2

private theorem mem_sites {n G m k : ℕ} {X : Fin n → ℝ} {B : Bins} {g : ℕ → ℕ}
    {ok : ℝ → Prop} {radius : ℝ} :
    k ∈ okActive X B G m g ok radius ↔ k ∈ Finset.range G ∧
      |drift X B ((k:ℝ)/G)| ≤ radius ∧
      ∃ j < m, g j ≤ k ∧ k < g (j+1) ∧ ok (binHeight X G g j) := Finset.mem_filter

private theorem split_sites {n G Q W m : ℕ} {X : Fin n → ℝ} {B : Bins} {g : ℕ → ℕ}
    {β K radius tol : ℝ} (hn : 0 < n) (hβ : 0 < β)
    (he : β^2 = K*((n:ℝ)/G)/((n:ℝ)^(1/3:ℝ)))
    (hw : 64 ≤ β*W) (hle : β*W ≤ strip n G Q*Q) :
    (nearSites X B G m g (fun v => ¬ BadHeight β W v) radius tol).card ≤
      (okActive X B G m g (fun v => ¬ BadHeight (strip n G Q) Q v) radius).card +
      (nearSites X B G m g (residualHeight n G Q K) radius tol).card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro k hk
  obtain ⟨hk,hnear⟩ := Finset.mem_filter.mp hk
  obtain ⟨hk,hd,j,hj,h1,h2,hok⟩ := mem_sites.mp hk
  by_cases h : BadHeight (strip n G Q) Q (binHeight X G g j)
  · obtain ⟨r,p,hr,hr',hp,hp'⟩ := h
    have hr0 : (0:ℝ) < r := by exact_mod_cast hr
    have hmul : 4 < r*β := by
      by_contra! hh
      exact hok ⟨r,p,hr,(le_div_iff₀ hβ).mpr hh,hp,hp'.trans_le
        (div_le_div_of_nonneg_left (by norm_num) (mul_pos hr0 (by linarith))
          (mul_le_mul_of_nonneg_left hle hr0.le))⟩
    have hsq : 16 < β^2*r^2 := by nlinarith only [hmul,sq_nonneg (r*β-4)]
    rw [he,div_mul_eq_mul_div,lt_div_iff₀ (by positivity)] at hsq
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_sites.mpr
      ⟨hk,hd,j,hj,h1,h2,r,p,hr,hr',hp,hp',hsq⟩,hnear⟩)
  · exact Finset.mem_union_left _ (mem_sites.mpr ⟨hk,hd,j,hj,h1,h2,h⟩)

/-- High probability lower bound for the combined count, without any
hypothesis on oscillations or visits. -/
theorem site_supply :
    ∃ κ K L : ℝ, 0 < κ ∧ 1 ≤ K ∧ 1 ≤ L ∧ ∀ l : ℝ, 32 ≤ l → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, n^3 ≤ G^4 → Room n G →
    let T := (n:ℝ)^(1/3:ℝ)
    let Q := window n G l
    let radius := √((n:ℝ)/G)*√(Q:ℝ)
    ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ (iidLaw linearLaw n).real Eᶜ ≤ ε ∧
      ∀ X ∈ E, ∀ B, GridMinimizer X G B → ∀ m g, GridSeq B G m g → (m:ℝ) < κ*√(T*G/Q) →
        2*κ*(Q*√(T*G/Q)) ≤
          ((okActive X B G m g (fun v => ¬ BadHeight (strip n G Q) Q v) radius).card:ℝ) +
          ((nearSites X B G m g (residualHeight n G Q K) radius (L/T)).card:ℝ) := by
  obtain ⟨c,D,M,θ,hc,hD,hM,hθ,hs⟩ := strip_sites
  let K := max 1 (512*(M+1)/θ)
  have hk : 1 ≤ K := le_max_left _ _
  have hkθ : 512*(M+1) ≤ θ*K := by
    rw [mul_comm θ,← div_le_iff₀ hθ]; exact le_max_right _ _
  let lam := max (max 2 K) D
  have hlam : 2 ≤ lam := (le_max_left _ _).trans (le_max_left _ _)
  have hk' : K ≤ lam := (le_max_right _ _).trans (le_max_left _ _)
  have hd : D ≤ lam := le_max_right _ _
  refine ⟨c/1024,K,M+1,by positivity,hk,by linarith,?_⟩
  intro l hl
  obtain ⟨N,hscale⟩ := middle_scale (by linarith : 6 ≤ l) (by linarith : 1 ≤ lam)
  intro ε hε
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hs (ε/2) (half_pos hε),log_slack hθ (half_pos hε),
    ht.eventually_ge_atTop (max 1 N),eventually_ge_atTop 4]
    with n hs' hlog ht' hn G hG hGn T Q radius
  obtain ⟨ht1,htN⟩ := max_le_iff.mp ht'
  change 1 ≤ T at ht1
  have ht0 : 0 < T := by linarith
  have hn0 : 0 < n := by omega
  have hnt : (n:ℝ) = T^3 := (cube_scale n).2.1
  have hG' : (n:ℝ)^3 ≤ (G:ℝ)^4 := by exact_mod_cast hG
  have w := hscale n G T htN hnt (by rw [hnt] at hG'; convert hG' using 1; ring)
    hGn
  have hg0 : 0 < G := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hG
    exact (by positivity : 0 < n^3).not_ge (by simpa using hG)
  have hsq : G ≤ n^2 := hGn.1
  have hr : 64*lam ≤ radius := w.height
  have hr0 : 0 < radius := by linarith
  obtain ⟨hrT,hrQ,b,hb,hba,hbs⟩ := transfer_parameters w hl hlam hnt ht0 hg0
  obtain ⟨hlg,htail⟩ := hlog radius hr0 w.growth
  obtain ⟨β,W,hβ,he,hw,hle,hbudget⟩ := cover_parameters hn hg0 hsq ht1 hnt
    ((mul_le_mul_of_nonneg_right hk' (sq_nonneg T)).trans w.sparse) hθ hk hkθ
    (by linarith : 128 ≤ radius) hrQ hlg
  obtain ⟨E,hm,hp,hE⟩ := hs' G W b β (radius/16) radius
    ((mul_le_mul_of_nonneg_right hd ht0.le).trans w.coarse) (by linarith)
    (by change radius ≤ T at hrT; linarith) hβ hw hbudget hba (by linarith)
  refine ⟨E,hm,hp.trans ?_,?_⟩
  · have hsqr : (G:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hsq
    linarith only [htail,mul_le_mul_of_nonneg_right hsqr (exp_pos (-4*(radius/16))).le]
  intro X hx B h m g s hsmall
  have ha := hE X hx B h m g s
  have hsplit := split_sites (X := X) (B := B) (g := g) (m := m) (radius := radius) (tol := (M+1)/T)
    hn0 hβ he hw hle
  have hf := (Nat.cast_le (α := ℝ)).mpr hsplit
  rw [Nat.cast_add] at hf
  have hmb : (m:ℝ)*b ≤ c/1024*√(T*G/Q)*Q :=
    mul_le_mul hsmall.le (by exact_mod_cast hb) (by positivity) (by positivity)
  change c*T^2*b ≤ _ at ha
  change (Q:ℝ)*√(T*G/Q) ≤ 32*T^2*b at hbs
  linarith only [ha,hf,hmb,mul_le_mul_of_nonneg_left hbs hc.le,
    show 0 ≤ c*(Q*√(T*G/Q)) by positivity]

end OracleCount.GridMiddle

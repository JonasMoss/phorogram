module
public import GridH1.TwoRadius
public import GridH1.LargestBand

/-! A band estimate in which the swing radius R can exceed
the drift radius H used by the original certificates. -/
open Set MeasureTheory Filter Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridMiddle GridFine

variable {f g : ℝ → ℝ} {lam M A B a lo hi d : ℝ} {O : Set ℝ}

theorem TwoRadiusRuns.band {n G : ℕ} {X : Fin n → ℝ} {w H R m z C r v : ℝ}
    (runs : TwoRadiusRuns f g A B O X G w H R m z)
    (hA : 0 < A) (hB : B < 1) (hg : 0 < G) (le : H ≤ R)
    (few : FewBandRuns f g A B O X G C r v w R m) :
    BandBound f A B O X G C r v w H z := by
  intro P fit k s seq S sites
  have valid (i) (hi : i ∈ S) : 0 < i ∧ i < G := by
    obtain ⟨l,t⟩ := sites i hi
    have a := hA.trans_le (t.left.trans t.loc.1)
    have b := (t.loc.2.trans t.right).trans_lt hB
    exact ⟨Nat.pos_of_ne_zero fun h => by simp [h] at a,
      by exact_mod_cast (div_lt_one (by positivity : (0:ℝ) < G)).mp b⟩
  obtain ⟨I,V,cov,sel,cnt⟩ := few P fit k s seq S (fun i hi => by
    obtain ⟨l,t⟩ := sites i hi
    exact ⟨l,{t with small := t.small.trans le}⟩)
  exact runs P fit S valid (fun i hi => (sites i hi).choose_spec.small) I V cov sel cnt

theorem grid_band_two_radius (hf : PosDens f g lam) (whole : Spot f lam M 0 1)
    (spot : Spot f lo hi A B) (hA : 0 < A) (hB : B < 1)
    (calm : OracleCount.Calm g a A B O) (hd : 0 < d)
    {δ ε : ℝ} (hδ : 0 < δ) (he : 0 < ε) :
    ∃ η C K R₀ : ℝ, 0 < η ∧ 1 ≤ C ∧ 0 < K ∧ 1 ≤ R₀ ∧
    ∀ ρ > 0, ∃ J Z τ : ℝ, 0 < J ∧ 0 < Z ∧ 0 < τ ∧
    ∀ᶠ n : ℕ in atTop, ∀ (G N j D Q c : ℕ) (T H R w e L U r v : ℝ),
      2 ≤ T → (n:ℝ) = T^3 → 2*T ≤ G → (n:ℝ)^(3/4:ℝ) ≤ G → G ≤ n^2 →
      2 ≤ H → (n:ℝ)^2 ≤ H^5*G → 16*M*((n:ℝ)/G) ≤ H →
      RunScales n G N j D Q c lam M η C K R₀ T H R w e L (ρ*U) →
      w < τ → 0 < U → U^2*w = T → 1+log n ≤ τ*U →
      Z ≤ n*w → 2*(Q:ℝ)/G ≤ w → Z ≤ R →
      (∀ k, width k ≤ J*w → BandGeometry n G k a (M+1) r v (d*w) w R) →
      (iidLaw (densLaw f) n).real
        {X | ¬ BandBound f A B O X G (M+1) r v w H (δ*(H*G/T))} ≤ ε := by
  have := hf.prob
  obtain ⟨η,C,K,R₀,ep,cp,kp,rp,runs⟩ :=
    grid_two_radius_runs (O := O) hf whole hA hB hδ (half_pos he)
  refine ⟨η,C,K,R₀,ep,cp,kp,rp,?_⟩
  intro ρ hp
  obtain ⟨J,Z,τ,jp,zp,tp,few⟩ := few_band_runs hf spot hA hB calm hd (half_pos he) hp
  refine ⟨J,Z,τ,jp,zp,tp,?_⟩
  filter_upwards [runs,few] with n bound count G N j D Q c T H R w e L U r v
    ht hn hg gl up hh h5 rate s small hu eq lg big span zr geom
  have gp : 0 < G := by exact_mod_cast (show (0:ℝ) < G by linarith)
  have b := bound G N j D Q c T H R w e L (ρ*U) ht hn (by linarith) gl up hh h5 rate s
  have a := count T U G Q ht hn hg up s.hq (M+1) r v w R s.hw small hu eq lg big span zr s.sq geom
  refine le_trans ?_ ((measureReal_union_le _ _).trans ((add_le_add b a).trans_eq (add_halves ε)))
  refine measureReal_mono ?_
  intro X bad
  by_contra out
  obtain ⟨x,y⟩ := not_or.mp out
  exact bad (TwoRadiusRuns.band (not_not.mp x) hA hB gp s.le (not_not.mp y))

end OracleCount.GridH1

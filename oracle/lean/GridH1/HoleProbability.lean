module

public import GridH1.ExcursionHoles
public import GridH1.SparseVisits

/-! A single event for excursions in a sparse deterministic family of cells. -/
open Set Real MeasureTheory Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridFine GridMiddle

variable {n G N Q k K m : ℕ} {X : Fin n → ℝ} {P : Bins} {s : ℕ → ℕ}
  {f g : ℝ → ℝ} {A B C R v w H η a M W L lo hi lam : ℝ} {O : Set ℝ} {S : Finset ℕ}

def holeCandidates (N : ℕ) (A B w L : ℝ) (O : Set ℝ) :=
  (Finset.range (2^N)).filter fun z => HoleCell N z A B w L O

theorem holeCells_subset (fit : GridFit f X G P) {L' : ℝ} (le : L' ≤ L) :
    holeCells P N A B w L' O ⊆
      (posKnots P).image (cellOf N) ∩ holeCandidates N A B w L O := by
  intro z hz
  obtain ⟨patch,witness,l,r,hl,hr,al,lr,rb,big,iso⟩ := Finset.mem_filter.mp hz
  have mem := (Finset.mem_filter.mp patch).1
  refine Finset.mem_inter.mpr ⟨mem,Finset.mem_filter.mpr ⟨?_,witness,l,r,hl,hr,al,lr,rb,
    big.trans_le (mul_le_mul_of_nonneg_right le (sub_nonneg.mpr lr.le)),iso⟩⟩
  exact image_cell_lt (fun _ hx => posKnots_mem fit.1 hx) N mem

structure SparseBandVisits (f g : ℝ → ℝ) (A B : ℝ) (O : Set ℝ) (X : Fin n → ℝ)
    (G Q k K N : ℕ) (w H L M W : ℝ) : Prop where
  band : BandVisits f g A B O X G Q k K N w H M
  holes : ∀ P, GridFit f X G P → ∀ L' ≤ L, ((holeCells P N A B w L' O).card:ℝ) ≤ W

theorem SparseBandVisits.sites (ev : SparseBandVisits f g A B O X G Q k K N w H L M W)
    (geom : BandGeometry n G N a C R v η w H) (cap : holeScale n N a R v w ≤ L)
    (seq : GridSeq P G m s) (fit : GridFit f X G P)
    (hf : Dens f g) (calm : OracleCount.Calm g a A B O)
    (hn : 0 < n) (hg : 0 < G) (hA : 0 < A)
    (sites : ∀ x ∈ S, ∃ i, BandSite X P G m s A B C R v w H O i x) :
    (S.card:ℝ) ≤ (2*M + W*(⌊2*(|a| *(width N+(width N+w)/8))/η⌋₊:ℝ)) *
      (2*(K:ℝ)+2*Q*k) + 2*Q*(n*lossOf f X P) := by
  refine (ev.band.fitted_sites geom seq fit calm hg hA sites).trans
    (add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (by positivity)) le_rfl)
  exact (fittedCharge_le_holes geom seq fit hf calm hn hg hA).trans
    (mul_le_mul_of_nonneg_right (ev.holes P fit _ cap) (by positivity))

theorem sparse_band_probability (hf : PosDens f g lam) (spot : Spot f lo hi A B)
    (hA : 0 < A) (hB : B < 1) :
    ∃ q D C J F U : ℝ, 0 < q ∧ q ≤ 1 ∧ 1 ≤ D ∧ 0 < C ∧ 0 < J ∧ 0 < F ∧ 0 < U ∧
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ (T : ℝ) (G N Q : ℕ), 2 ≤ T → (n:ℝ) = T^3 →
    2*T ≤ (G:ℝ) → G ≤ n^2 → U ≤ n*width N → 0 < Q →
    ∀ w H : ℝ, 0 < w → 2*(Q:ℝ)/G ≤ w → D ≤ H → H^2 = (n:ℝ)/G*Q →
    ∀ (O : Set ℝ) (L μ : ℝ), 0 < μ → ((holeCandidates N A B w L O).card:ℝ) ≤ μ*2^N →
    (iidLaw (densLaw f) n).real {X | ¬ SparseBandVisits f g A B O X G Q (trialBudget q n)
      (edgeBudget C n G ⌈2*(2*w)*G⌉₊ (logBudget n) (2*H)) N w H L
      (J/ε*√(T/width N)) (F/ε*sparseBudget n N T μ)} ≤ ε := by
  have := hf.prob
  have hlam := hf.pos
  obtain ⟨q,D,C,J,hq,hq',hD,hC,hJ,band⟩ := band_visits_probability hf spot hA hB
  obtain ⟨F,U,hF,hU,sparse⟩ := visited_sparse hf
  refine ⟨q,D,C,2*J,2*F,max U (2/lam),hq,hq',hD,hC,by positivity,by positivity,
    lt_max_of_lt_left hU,fun ε hε => ?_⟩
  filter_upwards [band (ε/2) (by positivity)] with n ev T G N Q ht he hg up hw hQ w H hw' span hh eq O L μ hμ size
  obtain ⟨hu,hl⟩ := max_le_iff.mp hw
  have hsize : 2 ≤ n*(lam*width N) := by
    linarith only [(div_le_iff₀ hlam).mp hl]
  have bad := ev T G N Q ht he hg up hsize hQ w H hw' span hh eq O
  rw [show J/(ε/2) = 2*J/ε by ring] at bad
  obtain ⟨V,int,nn,mean,all⟩ := sparse n T ht he G (by linarith) N hu _ μ hμ
    (fun _ hz => Finset.mem_range.mp (Finset.mem_filter.mp hz).1) size
  let W := 2*F/ε*sparseBudget n N T μ
  have pos : 0 < W := by
    have ht' : 0 < T := by linarith
    have := log_natCast_nonneg n
    unfold W sparseBudget
    positivity
  have tail : (iidLaw (densLaw f) n).real {X | W ≤ V X} ≤ ε/2 := by
    apply le_of_mul_le_mul_left _ pos
    refine (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ nn) int W).trans (mean.trans_eq ?_)
    unfold W
    field_simp
  refine le_trans ?_ ((measureReal_union_le _ _).trans
    ((add_le_add bad tail).trans_eq (by ring)))
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [all] with X cnt h
  by_contra hnot
  obtain ⟨h1,h2⟩ := not_or.mp hnot
  apply h
  refine ⟨not_not.mp h1,fun P fit L' le => ?_⟩
  exact (Nat.cast_le.mpr (Finset.card_le_card (holeCells_subset fit le))).trans
    ((cnt P fit).trans (not_le.mp h2).le)

/-- For every sufficiently long exceptional interval, enclose it in an
exceptional interval whose two endpoints are approximated by the net.
The enclosing interval may be open, closed or half-open. -/
def HoleNet (N : ℕ) (A B L : ℝ) (O : Set ℝ) (E : Finset ℝ) : Prop :=
  ∀ l r : ℝ, A ≤ l → l < r → r ≤ B → 1 < L*(r-l) → Icc l r ⊆ O →
    ∃ u v : ℝ, u ≤ l ∧ r ≤ v ∧ Ioo u v ⊆ O ∧
      (∃ e ∈ E, |e-u| ≤ width N) ∧ (∃ e ∈ E, |e-v| ≤ width N)

theorem HoleNet.card {E : Finset ℝ} (net : HoleNet N A B L O E) (hw : w ≤ width N) :
    (holeCandidates N A B w L O).card ≤ 6*E.card := by
  let near (e : ℝ) := (Finset.range (2^N)).filter fun z =>
    left N z - 2*width N ≤ e ∧ e ≤ right N z + 2*width N
  have sub : holeCandidates N A B w L O ⊆ E.biUnion near := by
    intro z hz
    obtain ⟨hz,⟨x,hx,y,_,out,dist⟩,l,r,hl,hr,al,lr,rb,big,iso⟩ := Finset.mem_filter.mp hz
    obtain ⟨u,v,ul,rv,inside,⟨a,ha,da⟩,⟨b,hb,db⟩⟩ := net l r al lr rb big (by
      intro t ht
      exact iso t ⟨al.trans ht.1,ht.2.trans rb⟩ (by linarith [ht.1]) (by linarith [ht.2]))
    have h : y ≤ u ∨ v ≤ y := by
      by_contra! h
      exact out (inside h)
    rcases h with h|h
    · refine Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr ⟨hz,?_⟩⟩
      constructor <;> linarith [abs_le.mp da,abs_le.mp dist,hx.1,hx.2]
    · refine Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_filter.mpr ⟨hz,?_⟩⟩
      constructor <;> linarith [abs_le.mp db,abs_le.mp dist,hx.1,hx.2]
  have six (e : ℝ) (_ : e ∈ E) : (near e).card ≤ 6 := by
    rcases (near e).eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨a,ha,least⟩ := Finset.exists_min_image _ id h
    have small : near e ⊆ Finset.Icc a (a+5) := by
      intro z hz
      refine Finset.mem_Icc.mpr ⟨least z hz,?_⟩
      have bound : left N z ≤ left N a + 5*width N := by
        linarith only [(Finset.mem_filter.mp hz).2.1,(Finset.mem_filter.mp ha).2.2,right_sub_left N a]
      have h' : (z:ℝ) ≤ ((a+5:ℕ):ℝ) := by
        apply le_of_mul_le_mul_right _ (width_pos N)
        push_cast
        unfold left at bound
        linarith
      exact_mod_cast h'
    exact (Finset.card_le_card small).trans (by rw [Nat.card_Icc]; omega)
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum six).trans_eq ?_))
  simp [mul_comm]

theorem HoleNet.share {E : Finset ℝ} {μ : ℝ} (net : HoleNet N A B L O E)
    (hw : w ≤ width N) (size : 6*(E.card:ℝ)*width N ≤ μ) :
    ((holeCandidates N A B w L O).card:ℝ) ≤ μ*2^N := by
  have h : ((holeCandidates N A B w L O).card:ℝ) ≤ 6*E.card := by exact_mod_cast net.card hw
  have eq := width_mul N
  push_cast at eq
  apply le_of_mul_le_mul_right _ (width_pos N)
  rw [mul_assoc μ,eq,mul_one]
  exact (mul_le_mul_of_nonneg_right h (width_pos N).le).trans size

/-- Feasibility of the polynomial exponents for the largest band at G of
order n^(4/3). This checks the scale inequalities, without an asymptotic
assumption on the exceptional set. -/
theorem sparse_exponents {α : ℝ} (ha : 0 ≤ α) :
    (∃ b u : ℝ, 3/5 < b ∧ b < u ∧ u < 2/3 ∧
      1/6+b/2 + (α*(22/15-b)-b)/8 + (u-b) < 1/6+u/2) ↔ α < 5/6 := by
  constructor
  · rintro ⟨b,u,_,hb,hu,slack⟩
    nlinarith [mul_nonneg ha (sub_nonneg.mpr (hb.trans hu).le)]
  · intro h
    let δ := (2/3-4*α/5)/24
    have hd : 0 < δ := by unfold δ; linarith
    have hd' : δ ≤ 1/36 := by unfold δ; linarith
    have eq : 24*δ = 2/3-4*α/5 := by unfold δ; ring
    refine ⟨2/3-2*δ,2/3-δ,by linarith,by linarith,by linarith,?_⟩
    linarith only [mul_lt_mul_of_pos_right h hd,hd,eq]

end OracleCount.GridH1

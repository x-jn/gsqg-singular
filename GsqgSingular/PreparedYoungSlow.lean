/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungAnalytic
public import GsqgSingular.PreparedYoungParity
public import GsqgSingular.SlowGraphSelection
public import GsqgSingular.YoungStripInversion

@[expose] public section

/-!
# Inserting the slow solution on the moving grid

The exact solution in the original time variable supplies the mean,
the reflected sign, and the analytic first moment. Downgrading one
vertical derivative preserves its pointwise graph, including the two
outer endpoints of each band.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 950000
open Set MeasureTheory Real
open scoped ENNReal ComplexConjugate
namespace GsqgSingular.PreparedYoung.Slow
open Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Moving)
open LateIteration (Parity)
open YoungStrip (atom atom_value atom_conj eval eval_inverse flip phase_flip)
open Causal (Time Scalar)

variable {T ε K r R : ℝ} {m : ℕ} {G : Grid} {P : Moving} {S : P.Stretch}
    {κ : ℝ → ℝ → ℝ} {φ L : ℝ → ℝ} {ν β : Scalar T} {Ψ : Time T → Field}
    {D : SlowGraph.Clock T} {u : D.Paths G (domain ε) m}

theorem one (h : SlowGraph.Clock.Conclusion κ φ L ν β Ψ r R 1 u)
    (hl : ∀ t : Time T, L t = D.scale t) :
    AnalyticScale R r D.scale u := by
  let g i := D.realMoment R 1 (G.freq i) (Horizontal.Capped.coeff u i)
  have hw (i : ℤ) (t : Time T) : exp (R*|G.freq i|) * Horizontal.P (D.scale t) (G.freq i)
      * ‖Horizontal.Capped.coeff u i t‖ ≤ g i := by
    let z : Time T → ℝ := fun s => exp (R*|G.freq i|) * Horizontal.P (D.scale s) (G.freq i) *
      ‖Horizontal.Capped.coeff u i s‖
    have hc : Continuous z := by unfold z Horizontal.P; fun_prop
    unfold g SlowGraph.Clock.realMoment
    simpa only [Real.rpow_one] using le_ciSup (isCompact_range hc).bddAbove t

  refine ⟨D.pos,g,h.summable,fun i => ?_,?_,hw⟩
  · exact (mul_nonneg (mul_nonneg (exp_pos _).le (P_nonneg (D.pos D.start).le _))
      (norm_nonneg _)).trans (hw i D.start)
  · have he := h.moment
    simp_rw [hl] at he
    exact he

theorem odd_inverse {J : ℝ≥0∞} {W : Weights P.Time}
    (v : Space G J W (domain ε) m) (t : P.Time) (y : domain ε)
    (h : ∀ x, eval G J W m (-x) t (flip y) v = -eval G J W m x t y v) (j : ℤ) :
    atom v t (flip y) (-j) = -atom v t y j := by
  rw [eval_inverse,eval_inverse]
  have he : Neg.neg ⁻¹' G.cell = G.cell := by
    ext x
    simp only [mem_preimage,Grid.cell,mem_Icc,← abs_le,abs_neg]
  have hn := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    measurableEmbedding_neg (fun x => phase G (- -j) x * eval G J W m x t (flip y) v) G.cell
  rw [he] at hn
  simp only [phase_flip,h,mul_neg,integral_neg] at hn
  rw [← hn,mul_neg]

theorem parity {v : P.Paths G K (domain ε) m} {τ : C(P.Time,Time T)}
    (h : Reclock τ u v) (hu : SlowGraph.Clock.RealOdd u) : Parity (-1) v := by
  constructor
  · intro j t y
    rw [← atom_value,← atom_value]
    apply atom_conj
    intro x
    rw [h.eval_eq]
    exact Complex.ext rfl (by
      rw [Complex.conj_im,show (eval G ∞ D.weights m x (τ t) y u).im = 0 from
        (hu (τ t) x y).1,neg_zero])

  intro j t y
  have ho : ∀ x, eval G (ENNReal.ofReal K) P.W m (-x) t (flip y) v =
      -eval G (ENNReal.ofReal K) P.W m x t y v := by
    intro x
    rw [h.eval_eq,h.eval_eq]
    exact (hu (τ t) x y).2
  have he := odd_inverse (P:=P) v t y ho j
  rw [atom_value,atom_value] at he
  rw [neg_one_mul]
  exact he

theorem order {u : D.Paths G (domain ε) (m+1)}
    (h : SlowGraph.Clock.Conclusion κ φ L ν β Ψ r R 1 u)
    (hl : ∀ t : Time T, L t = D.scale t) (hr : 0 < r)
    (hR : P.base + ((m+1:ℕ):ℝ) ≤ R) (K : ℝ) (τ : C(P.Time,Time T))
    (S : P.Stretch) (hS : ∀ t, S.lam t = L (τ t)) :
    ∃ v : P.Paths G K (domain ε) (m+1),
      Reclock τ u v ∧ Strong P S (m+1:ℝ) (fun _ => r) (project v) ∧
      Parity (-1) (project v) ∧ Horizontal.Capped.coeff (project v) 0 = 0 ∧
      (∀ t x y, eval G (ENNReal.ofReal K) P.W m x t y (project v) =
        SlowGraph.evaluation G D.weights (m+1) x (τ t) y u) ∧
      (∀ t i y, atom (project v) t y i =
        SlowGraph.Clock.hat G (SlowGraph.Clock.graphPath u) (τ t) i y) ∧
      ∀ (W : Weights P.Time) (w : Space G (ENNReal.ofReal K) W (domain ε) m),
        (∀ i, Horizontal.Capped.coeff w i = Horizontal.Capped.coeff (project v) i) → (∀ t, W.w t = 1) →
        (∀ t, W.ω t ≤ 1) → (∀ t, W.ρ t ≤ P.base) → ‖w‖ ≤ r := by

  let : Nonempty (Time T) := ⟨D.start⟩
  have ha := one h hl
  obtain ⟨v,hv,hs⟩ := ha.produce hr hR K τ S (fun t => (hS t).trans (hl _))
  refine ⟨v,hv,hs,Packet.parity_project (parity hv h.parity),?_,?_,?_,?_⟩
  · refine ContinuousMap.ext fun t => ?_
    rw [project_coeff,hv.mean h.mean,zero_apply,map_zero,zero_apply]
  · intro t x y
    rw [project_eval,hv.eval_eq]
    rfl
  · intro t i y
    rw [atom,coordCLM_apply,project_coeff,coord_derivativeCLM,hv i,ContinuousMap.comp_apply]
    exact h.fourier (τ t) i y
  intro W w hw hw' hω hρ
  have hwv : Reclock τ (project u) w := by
    intro i
    rw [hw i]
    refine ContinuousMap.ext fun t => ?_
    rw [ContinuousMap.comp_apply,project_coeff,project_coeff,hv i,ContinuousMap.comp_apply]
  have hA : AnalyticScale R r D.scale (project u) := by
    obtain ⟨hD,g,hg,hg',he,hu⟩ := ha
    refine ⟨hD,g,hg,hg',he,fun i t => ?_⟩
    rw [project_coeff]
    refine le_trans ?_ (hu i t)
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (exp_pos _).le (P_nonneg (hD t).le _))
    exact (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul_of_nonneg_right
      (norm_derivativeCLM_le ..) (norm_nonneg _)).trans_eq (one_mul _))
  have hV : Reserve W m R 1 := by
    refine ⟨zero_lt_one,fun t => ⟨(hw' t).ge,hω t,?_⟩⟩
    push_cast at hR
    linarith only [hρ t,hR]
  simpa only [inv_one,one_mul] using hwv.norm_le hA.rows hV

end GsqgSingular.PreparedYoung.Slow

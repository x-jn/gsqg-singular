/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateLipschitzTangent
public import GsqgSingular.LateAnalyticDerivative
public import GsqgSingular.LateStartNorm
public import GsqgSingular.Horizontal.LatticeAllowance
public import GsqgSingular.Horizontal.LatticeWeighted

@[expose] public section

/-!
# The quadratic remainder in the moving graph norm

The two increments carry distinct time allowances in the analytic
series. After multiplying their allowances, the early and late output
slices have separate prices. Only the early price contains D.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateLipschitz
open scoped LateGraph.Moving
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph Propagator GraphKernel

variable {P : Moving} {G : Grid} {K ε : ℝ} {m : ℕ}
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {E : Set ℝ} [CompactSpace E]

def jets (P : Moving) (m : ℕ) : C(P.Time,ℝ) :=
  ⟨fun t => P.B^(m+1) * P.re + (P.η⁻¹)^(m+1) * P.r t,
    by unfold Moving.r amplitude; fun_prop⟩

theorem jets_le (P : Moving) (m : ℕ) (t : P.Time) : P.w m t ≤ jets P m t := by
  rw [Moving.w,jetWeight]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
    (pow_nonneg (inv_nonneg.mpr P.ηpos.le) _))
  unfold activeAmplitude
  split
  · exact (P.r_pos _).le
  · exact le_rfl

theorem jets_pos (P : Moving) (m : ℕ) (t : P.Time) : 0 < jets P m t :=
  (P.w_pos m t).trans_le (jets_le P m t)

theorem jets_early (P : Moving) (m : ℕ) (t : P.Time) (ht : (t:ℝ) ∈ P.I) :
    jets P m t ≤ P.jetCost m * P.re := by
  rw [Moving.jetCost,add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (P.r_mono ht.2)
    (pow_nonneg (inv_nonneg.mpr P.ηpos.le) _))

def scales (S : P.Stretch) (m : ℕ) : C(P.Time,ℝ) :=
  ⟨fun t => (max 1 (S.lam t))^m * jets P m t,by fun_prop⟩

theorem scales_pos (S : P.Stretch) (m : ℕ) (t : P.Time) :
    0 < scales S m t :=
  mul_pos (pow_pos (zero_lt_one.trans_le (le_max_left ..)) _) (jets_pos ..)

theorem plain_mode (S : P.Stretch) (O : Observation E m H)
    (K k : ℝ) (u : C(P.Time,Jet E m)) (t : P.Time) :
    S.plainWork K k u t ≤ scales S m t * (P.Z O).mode K k u := by
  have h := Moving.A_compare (le_max_left 1 (S.lam t)) (S.pos _).le zero_le_one
    (by rw [mul_one]; exact le_max_right _ _) k (u t)
  have hz := (free_full P O K k u t).trans
    (mul_le_mul_of_nonneg_right (jets_le P m t) ((P.Z O).mode_nonneg ..))
  refine (mul_le_mul_of_nonneg_left h (multiplier_pos P K k t).le).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq (by
    change _ = (max 1 (S.lam t))^m * jets P m t * _
    ring)

theorem input_bound (S : P.Stretch) (O : Observation E m H)
    (u : P.Paths G K E m) :
    ‖(reweight G (ENNReal.ofReal K) S.plain (scales S m)
      (scales_pos S m)).map E m (S.toPlain u)‖ ≤ (P.Z O).mass u := by
  refine hasSum_le (fun i => ?_) (hasSum_weight _) ((P.Z O).summable u).hasSum
  rw [reweight_coeff,S.coeff_toPlain]
  refine Weights.envelope_le _ _ _ ((P.Z O).mode_nonneg ..) (fun t => ?_)
  rw [factor_eq]
  change multiplier P K (G.freq i) t / (1 * scales S m t) * A (S.lam t) _ _ ≤ _
  rw [one_mul,div_mul_eq_mul_div,div_le_iff₀ (scales_pos ..),mul_comm _ (scales S m t)]
  exact plain_mode S O K _ _ t

theorem output_bound (S : P.Stretch) (u : S.Plain G K E m)
    {R b : ℝ} (hR : 1 ≤ R) (hlam : ∀ t, 1 ≤ R * S.lam t)
    (U : Set ℝ) (hb : 0 ≤ b)
    (h : ∀ t : P.Time, (t:ℝ) ∈ U → R^m * (scales S m t)^2 ≤ b * P.allowance t) :
    P.sliceMass U (S.ofPlain u) ≤ b *
      ‖(reweight G (ENNReal.ofReal K) S.plain (scales S m * scales S m)
        (fun t => mul_pos (scales_pos S m t) (scales_pos S m t))).map E m u‖ := by
  refine hasSum_le (fun i => ?_) (P.slice_summable U (S.ofPlain u)).hasSum
    ((hasSum_weight _).mul_left b)
  rw [reweight_coeff,S.coeff_ofPlain]
  refine P.slice_le (mul_nonneg hb (weight_nonneg ..)) fun t ht => ?_
  let k := G.freq i
  let V := allowance S.plain (scales S m * scales S m)
    (fun s => mul_pos (scales_pos S m s) (scales_pos S m s))
  have ha := Moving.A_compare hR zero_le_one (S.pos t).le (hlam t) k (coeff u i t)
  have he := (atFreq V (ENNReal.ofReal K) k).le_envelope k (coeff u i) t
  rw [factor_eq] at he
  change multiplier P K k t / (1 * (scales S m t * scales S m t)) *
      A (S.lam t) k (coeff u i t) ≤ _ at he
  rw [one_mul,← sq] at he
  have hw := P.allowance_pos t
  have hs := scales_pos S m t
  have hx : multiplier P K k t / P.allowance t * R^m ≤
      b * (multiplier P K k t / scales S m t ^ 2) := by
    rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_div_iff₀ hw (by positivity)]
    exact le_trans (le_of_eq (by ring))
      ((mul_le_mul_of_nonneg_left (h t ht) (multiplier_pos P K k t).le).trans_eq (by ring))
  refine (mul_le_mul_of_nonneg_left ha (div_nonneg (multiplier_pos P K k t).le hw.le)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hx (A_nonneg (S.pos t).le _ _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left he hb

def squarePrice (P : Moving) (m : ℕ) (cost a b r : ℝ) :=
  (LateStart.outerCost m * b + P.D * a) * Series.constant m cost 8 (1/16) * (r+r)

/-- The product of the two increment allowances is paid at the output. -/
def squareNorm (S : P.Stretch) (u : S.Plain G K E m) :=
  ‖(reweight G (ENNReal.ofReal K) S.plain (scales S m * scales S m)
    (fun t => mul_pos (scales_pos S m t) (scales_pos S m t))).map E m u‖

theorem square_output (S : P.Stretch) (O : Observation E m H) (u : S.Plain G K E m)
    {R a b : ℝ} (hR : 1 ≤ R) (hlam : ∀ t, 1 ≤ R * S.lam t)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : ∀ t : P.Time, (t:ℝ) ∈ P.I → R^m * (scales S m t)^2 ≤ a * P.allowance t)
    (hj : ∀ t : P.Time, (t:ℝ) ∈ P.J → R^m * (scales S m t)^2 ≤ P.r₀ * b * P.allowance t) :
    P.Y O (S.ofPlain u) ≤ (LateStart.outerCost m * b + P.D * a) * squareNorm S u := by
  have hi' : P.sliceMass P.I (S.ofPlain u) ≤ a * squareNorm S u :=
    output_bound S u hR hlam P.I ha hi
  have hj' : P.sliceMass P.J (S.ofPlain u) ≤ P.r₀ * (b * squareNorm S u) :=
    (output_bound S u hR hlam P.J (mul_nonneg P.rpos.le hb) hj).trans_eq (mul_assoc ..)
  rw [add_mul,mul_assoc (LateStart.outerCost m),mul_assoc P.D]
  exact LateStart.price_of_slices P O hi' hj'

private theorem plain_norm_sub (S : P.Stretch) (O : Observation E m H)
    (u v : P.Paths G K E m) :
    ‖(reweight G (ENNReal.ofReal K) S.plain (scales S m)
      (scales_pos S m)).map E m (S.toPlain u - S.toPlain v)‖ ≤ (P.Z O).mass (u-v) := by
  rw [← map_sub]
  exact input_bound S O (u-v)

private theorem square_comparison {A B C D X Y r : ℝ}
    (h : A ≤ B * (C+D) * X) (hb : 0 ≤ B) (hc : C ≤ r) (hd : D ≤ r)
    (hx : X ≤ Y) (hx' : 0 ≤ X) (hr : 0 ≤ r) :
    A ≤ B * (r+r) * Y :=
  h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hc hd) hb) hx
    hx' (mul_nonneg hb (add_nonneg hr hr)))

set_option maxHeartbeats 1700000 in
theorem square_remainder (S : P.Stretch) (O : Observation (domain ε) m H)
    (D : KernelData ε m) {x u v : P.Paths G K (domain ε) m} {r : ℝ}
    (hu : (P.Z O).mass u ≤ r) (hv : (P.Z O).mass v ≤ r)
    (hx : ‖S.toPlain x‖ + (‖S.toPlain u‖ + ‖S.toPlain v‖) ≤ 1/16) :
    squareNorm S (S.toPlain (S.Q D (x+u) - S.Q D (x+v) - fderiv ℂ (S.Q D) x (u-v))) ≤
      Series.constant m D.cost 8 (1/16) * (r+r) * (P.Z O).mass (u-v) := by
  have hlin : 8 * ‖S.toPlain x‖ < 1 := by
    linarith only [hx,norm_nonneg (S.toPlain u),norm_nonneg (S.toPlain v)]
  have h := (graph_local G S.plain D S.plain_le).reweighted_remainder
    (scales S m) (scales S m) (scales_pos S m) (scales_pos S m)
    (by norm_num : (8:ℝ)*(1/16)<1) (S.toPlain x) (S.toPlain u) (S.toPlain v) hx
  have hc := ((graph G S.plain D S.plain_le).nonlinear_bounds (ENNReal.ofReal K)).constant_nonneg
    (show (0:ℝ) ≤ 1/16 by norm_num)
  have h' := square_comparison h hc ((input_bound S O u).trans hu) ((input_bound S O v).trans hv)
    (plain_norm_sub S O u v) (norm_nonneg _) (((P.Z O).mass_nonneg u).trans hu)
  rw [map_sub,map_sub,S.toPlain_Q,S.toPlain_Q,S.toPlain_Q_derivative D hlin,
    map_add,map_add,map_sub]
  exact h'

theorem remainder (S : P.Stretch) (O : Observation (domain ε) m H) (D : KernelData ε m)
    {x u v : P.Paths G K (domain ε) m} {R a b r : ℝ}
    (hR : 1 ≤ R) (hlam : ∀ t, 1 ≤ R * S.lam t)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : ∀ t : P.Time, (t:ℝ) ∈ P.I → R^m * (scales S m t)^2 ≤ a * P.allowance t)
    (hj : ∀ t : P.Time, (t:ℝ) ∈ P.J → R^m * (scales S m t)^2 ≤ P.r₀ * b * P.allowance t)
    (hu : (P.Z O).mass u ≤ r) (hv : (P.Z O).mass v ≤ r)
    (hx : ‖S.toPlain x‖ + (‖S.toPlain u‖ + ‖S.toPlain v‖) ≤ 1/16) :
    P.Y O (S.Q D (x+u) - S.Q D (x+v) - fderiv ℂ (S.Q D) x (u-v)) ≤
      squarePrice P m D.cost a b r * (P.Z O).mass (u-v) := by
  have h := square_output S O
    (S.toPlain (S.Q D (x+u) - S.Q D (x+v) - fderiv ℂ (S.Q D) x (u-v))) hR hlam ha hb hi hj
  rw [S.ofPlain_toPlain] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (square_remainder S O D hu hv hx)
    (add_nonneg (mul_nonneg (LateStart.outerCost_pos m).le hb)
      (mul_nonneg P.Dpos.le ha))).trans_eq ?_)
  rw [squarePrice,← mul_assoc,← mul_assoc]

theorem linearized (S : P.Stretch) (O : Observation (domain ε) m H) (D : KernelData ε m)
    {x : P.Paths G K (domain ε) m} {A : ℝ} {g : ℤ → ℝ}
    (hμ : 1/P.L^40 < 1/4) (hτ : ∀ y, ‖O.embed y‖ = tau D.q (value 0 y))
    (hg : Charged P S.lam x g) (ht : (∑' j, g j) ≤ A)
    (hs : 8 * growth P * A ≤ 1/2) (hlin : 8 * ‖S.toPlain x‖ < 1)
    (z : P.Paths G K (domain ε) m) :
    P.Y O (fderiv ℂ (S.Q D) x z) ≤ tangentPrice m D.cost A / P.L * (P.Z O).mass z := by
  have h₁ : Charged P S.plain.ω (S.ofPlain (S.toPlain x)) g := by
    rw [S.ofPlain_toPlain]
    exact hg
  have h := tangent P O D S.plain S.plain_le S.ofPlain S.coeff_ofPlain
    hμ hτ h₁ ht hs hlin (S.toPlain z)
  rw [(S.Q_derivative D hlin).fderiv,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  rw [S.ofPlain_toPlain] at h
  exact h

theorem Q_difference (S : P.Stretch) (O : Observation (domain ε) m H) (D : KernelData ε m)
    {x u v : P.Paths G K (domain ε) m} {R a b r A : ℝ} {g : ℤ → ℝ}
    (hμ : 1/P.L^40 < 1/4) (hτ : ∀ y, ‖O.embed y‖ = tau D.q (value 0 y))
    (hg : Charged P S.lam x g) (ht : (∑' j, g j) ≤ A)
    (hs : 8 * growth P * A ≤ 1/2)
    (hR : 1 ≤ R) (hlam : ∀ t, 1 ≤ R * S.lam t)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : ∀ t : P.Time, (t:ℝ) ∈ P.I → R^m * (scales S m t)^2 ≤ a * P.allowance t)
    (hj : ∀ t : P.Time, (t:ℝ) ∈ P.J → R^m * (scales S m t)^2 ≤ P.r₀ * b * P.allowance t)
    (hu : (P.Z O).mass u ≤ r) (hv : (P.Z O).mass v ≤ r)
    (hx : ‖S.toPlain x‖ + (‖S.toPlain u‖ + ‖S.toPlain v‖) ≤ 1/16) :
    P.Y O (S.Q D (x+u) - S.Q D (x+v)) ≤
      (tangentPrice m D.cost A / P.L + squarePrice P m D.cost a b r) *
        (P.Z O).mass (u-v) := by
  have h₂ : 8 * ‖S.toPlain x‖ < 1 := by
    linarith only [hx,norm_nonneg (S.toPlain u),norm_nonneg (S.toPlain v)]
  have h := linearized S O D hμ hτ hg ht hs h₂ (u-v)
  let d := fderiv ℂ (S.Q D) x (u-v)
  let y := S.Q D (x+u) - S.Q D (x+v)
  have he := P.Y_add O d (y - d)
  rw [show d + (y-d) = y by abel] at he
  rw [add_mul]
  exact he.trans (add_le_add h (remainder S O D hR hlam ha hb hi hj hu hv hx))

end GsqgSingular.LateLipschitz

/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszRootMagnitude
public import GsqgSingular.RieszRootTuning
public import GsqgSingular.RieszResonance

@[expose] public section

/-!
# The growth exponent at exact resonance

At width b/n the last positive block is the one with zero line
growth. The leading square of the periodic reduced rate is the
product of the two independent slope and shift coefficients.
-/

noncomputable section
open Set Filter MeasureTheory Real
open scoped RealInnerProductSpace Topology
namespace GsqgSingular.Riesz
open Band (Space Bump Scales density kc d floorK Response edgeSlope tauSq Y)

variable {α R ε b : ℝ} {φ : ℝ → ℝ}

private theorem resonance_identity {S A U X Y : ℝ} (hS : 0 < S) (hU : 0 < U) :
    |X - S/U*(A/S*Y)| = |X*U - A*Y|/U := by
  rw [show X-S/U*(A/S*Y) = (X*U-A*Y)/U by field_simp,abs_div,abs_of_pos hU]

theorem resonance_estimate (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    {v z : Space (density φ)} (hv : OriginVector (density φ) (α-1) (kc (density φ) (α-1) 0) v)
    (hz : Response (density φ) (α-1) (kc (density φ) (α-1) 0) 0 v z) :
    let ν := density φ
    let b := kc ν (α-1) 0
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ μ : ℝ,
    AtRate ν (periodicWeak ν α (movingLength n b) b) μ →
    |μ^2-edgeSlope ν (α-1) b v z*tuneLeading ν α b v*(n:ℝ)^(-(α+1))| ≤
      C*(n:ℝ)^(-(α+3)) := by
  intro ν b
  have hb : 0 < b := Band.kc_pos s p.profile le_rfl (Band.Bstar_pos s p.profile)
  have hR : b ≤ R := (Band.kc_lt s p.profile le_rfl).le
  have hs := hv.slope s p.profile
  have hp := (hv.reduced_slope s p.profile hz).1
  have h₀ := jointBound_pos ha hu s hb v
  have h₁ := scaleWeight_pos hb (α+3)
  obtain ⟨W,hW,h⟩ := resonant_size ha hu s p hb rfl
  refine ⟨jointBound ν α b R v * (W^2+1)*scaleWeight (α+3) b/⟪v,z⟫,by positivity,?_⟩
  filter_upwards [h,joint_expansion ha hu s p hb le_rfl hv hz,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (5*b))]
    with n hn ht hn'
  intro μ hat
  have hj := ht b ⟨le_rfl,hR⟩ μ hat
  rw [sub_self,mul_zero,zero_add] at hj
  have hL : 1 ≤ movingLength n b := by
    linarith only [two_le_pi,(movingLength_facts hb hn').2.2.2.1]
  have ht' := pow_le_pow_left₀ (sq_nonneg _) (hn μ hat) 2
  rw [mul_pow,← pow_mul,show (2:ℕ)*2=4 by decide] at ht'
  have hh := ht'.trans (mul_le_mul_of_nonneg_left (squared_small ha hL) (sq_nonneg _))
  have he : μ^4+(movingLength n b)^(-(α+3)) ≤
      (W^2+1)*(movingLength n b)^(-(α+3)) := by linarith only [hh]
  have hd := hj.trans (mul_le_mul_of_nonneg_left he h₀.le)
  rw [moving_power hb,moving_power hb] at hd
  have hs' : edgeSlope ν (α-1) b v z = lineSlope ν (α-1) b v / ⟪v,z⟫ := rfl
  have hr : leadingShift ν (α-1) b v =
      shearLead ν (α-1)*Y ν v/lineSlope ν (α-1) b v := by
    rw [leadingShift,hs.2.deriv]
  rw [tuneLeading,hr,hs',mul_assoc (_ / _) (_ * _),mul_assoc (_ / _) (scaleWeight _ _),
    resonance_identity hs.1 hp,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hp]
  simpa only [mul_assoc] using hd

theorem resonance_rate (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)] :
    let ν := density φ
    let b := kc ν (α-1) 0
    0 < b ∧ ∃ (v : Space ν) (c C : ℝ), OriginVector ν (α-1) b v ∧
    0 < tuneLeading ν α b v ∧ 0 < c ∧ 0 < C ∧
    HasDerivWithinAt (fun k => tauSq ν (α-1) k 0) (-c) (Iic b) b ∧
    ∀ᶠ n : ℕ in atTop,
      let L := movingLength n b
      let δ := b/n
      let f := steadyScalar φ α L δ
      let u := steadyVelocity φ α L δ
      0 < n ∧ 0 < δ ∧ δ*L = 2*π ∧ δ*n = b ∧ mean f = 0 ∧ Function.Even f ∧
      (∀ T : ℝ, 0 < T → Solves α f T (fun _ => f) (fun _ => u)) ∧
      0 < (fderiv ℝ u 0 (0,1)).1 ∧
      Module.Finite ℝ (fieldSpan α f u) ∧ Module.finrank ℝ (fieldSpan α f u) = 2*n ∧
      ∃ μ > 0, AtRate ν (periodicWeak ν α L b) μ ∧ PhysicalMode φ α L δ ε n μ ∧
        |μ^2-c*tuneLeading ν α b v*(n:ℝ)^(-(α+1))| ≤ C*(n:ℝ)^(-(α+3)) := by
  intro ν b
  have hb : 0 < b := Band.kc_pos s p.profile le_rfl (Band.Bstar_pos s p.profile)
  have hR : b ≤ R := (Band.kc_lt s p.profile le_rfl).le
  obtain ⟨v,hv⟩ := origin_exists s p.profile
  obtain ⟨z,hz⟩ := Band.response_exists s p.profile hb hR (le_refl 0) v
  obtain ⟨_,hc,hd⟩ := hv.reduced_slope s p.profile hz
  obtain ⟨C,hC,h⟩ := resonance_estimate ha hu s p hv hz
  refine ⟨hb,v,_,C,hv,mul_pos (hv.leading_pos s p.profile) (scaleWeight_pos hb _),
    hc,hC,hd,?_⟩
  have ht := (movingPrice_limit ha R).const_mul 2
  rw [mul_zero] at ht
  filter_upwards [h,resonant_lattice ha hu s p,
    ht.eventually (gt_mem_nhds (half_pos (Band.floorK_pos s hb))),
    ht.eventually (gt_mem_nhds (Band.d_pos s.exponent)),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (5*R))]
    with n hn hr hK hd' hn'
  intro L δ f u
  obtain ⟨hn₀,hδ,hper,hm,hev,hsol,hβ,hg,hf,he⟩ := hr
  obtain ⟨M⟩ := movingBlock_exists ha hu s p hb hn' (le_of_lt hK) ⟨le_rfl,hR⟩
  obtain ⟨μ,x,y,hμ,hx,heq,hh⟩ :=
    ((periodic_simple ha hu s p hn' ⟨hb,hR⟩ M hd').mp hg).2
  have hat : AtRate ν (periodicWeak ν α L b) μ := ⟨x,y,hx,heq,hh⟩
  have hL := (movingLength_facts hb (by linarith : 5*b < n)).2.2.2.1
  have hk : δ*n = b := div_mul_cancel₀ _ (by positivity)
  have hk' : δ*((n:ℤ):ℝ) = b := by rwa [Int.cast_natCast]
  refine ⟨hn₀,hδ,hper,hk,hm,hev,hsol,hβ,hf,he,μ,hμ,hat,?_,hn μ hat⟩
  have hw : periodicWeak ν α L (δ*((n:ℤ):ℝ)) μ x y := by rw [hk']; exact heq
  exact hw.physical ha hu hL hδ hper (hk'.symm ▸ hb) hμ
    (fun h => by simp [h] at hx) s p

end GsqgSingular.Riesz

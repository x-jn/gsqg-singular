/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierGrowth
public import GsqgSingular.GraphLevelIdentity

@[expose] public section

/-!
# A smooth scalar associated with the finite approximation

We use the two closed strips and the uncut planar potential. The
horizontal variable is physical after multiplication of the phase by
the chosen frequency. The amplitude runs from zero at negative infinity
to the full packet size at time zero.
-/

noncomputable section
namespace GsqgSingular.Carrier

open Horizontal.VerticalJet PacketBudget Filter GraphLevel
open scoped ContDiff

variable {α ε R ρ B L Ω c κ r y μ t : ℝ} {φ : ℝ → ℝ} {h : Band.Bump ε φ}
    {p : ℕ} {D : coefficientData} {C₂ C₁ CQ : ℕ → ℕ → ℝ} {f : ℝ → ℂ} {Z : Coeff}

def carrierAmplitude (L κ t : ℝ) :=
  L^(-78:ℝ) * Real.exp ((κ*L^(-40:ℝ))*t)

def motion (p : ℕ) (Z : Coeff) (L κ : ℝ) (z : Event) :=
  displacement p Z (carrierAmplitude L κ z.1.1) (z.1.2,z.2)

def sheet (φ : ℝ → ℝ) (p : ℕ) (Z : Coeff) (L κ : ℝ) : Path :=
  scalarPath (signedDensity φ) (fun _ => κ) (motion p Z L κ)

def uncut (α : ℝ) : ℝ → ℝ → ℝ :=
  GraphKernel.potential α (GraphKernel.greenConstant α)

theorem carrier_domain (ε : ℝ) : bands ε = domain ε :=
  Set.union_comm _ _

theorem amplitude_smooth (L κ : ℝ) : ContDiff ℝ ∞ (carrierAmplitude L κ) := by
  unfold carrierAmplitude
  fun_prop

theorem amplitude_derivative (L κ t : ℝ) :
    HasDerivAt (carrierAmplitude L κ) (κ*L^(-40:ℝ)*carrierAmplitude L κ t) t := by
  have he := (((hasDerivAt_id' t).const_mul (κ*L^(-40:ℝ))).exp).const_mul (L^(-78:ℝ))
  exact he.congr_deriv (by unfold carrierAmplitude; ring)

theorem amplitude_bounds (hL : 1 ≤ L) (hκ : 0 ≤ κ) (ht : t ≤ 0) :
    carrierAmplitude L κ t ∈ Set.Ioc 0 (L^(-78:ℝ)) := by
  have hl : 0 < L := zero_lt_one.trans_le hL
  refine ⟨mul_pos (Real.rpow_pos_of_pos hl _) (Real.exp_pos _),?_⟩
  exact mul_le_of_le_one_right (Real.rpow_pos_of_pos hl _).le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht))

theorem motion_time (p : ℕ) (Z : Coeff) (L κ t x y : ℝ) :
    let r := carrierAmplitude L κ t
    HasDerivAt (fun s => motion p Z L κ ((s,x),y))
      (κ*L^(-40:ℝ)*r * deriv (fun u => displacement p Z u (x,y)) r) t := by
  intro r
  have hd : HasDerivAt (fun u => displacement p Z u (x,y)) (dr p Z r x y).re r :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (polynomial_hasDerivAt_r _ _ _ _ _)
  rw [hd.deriv,mul_comm]
  exact hd.comp t (amplitude_derivative L κ t)

theorem motion_smooth (hZ : ∀ j k, Regular ε (Z j k)) (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    (p : ℕ) (L κ : ℝ) (I : Set ℝ) :
    ContDiffOn ℝ ∞ (motion p Z L κ) (shape I (bands ε)) := by
  rw [contDiffOn_infty,carrier_domain]
  intro m
  suffices hh : ContDiffOn ℝ m (fun z : Event =>
      polynomial p Z (carrierAmplitude L κ z.1.1) z.1.2 z.2) (shape I (domain ε)) from
    Complex.reCLM.contDiff.comp_contDiffOn hh
  unfold polynomial
  refine ContDiffOn.sum fun j _ => ContDiffOn.mul ?_ ?_
  · have hg : ContDiff ℝ m (fun z : Event => carrierAmplitude L κ z.1.1) :=
      ((amplitude_smooth L κ).comp contDiff_fst.fst).of_le (by simp)
    exact ((Complex.ofRealCLM.contDiff.comp hg).pow j).contDiffOn
  · unfold synth
    refine ContDiffOn.sum fun k _ => ContDiffOn.mul ?_ ?_
    · exact (((phase_smooth k).comp contDiff_fst.snd).of_le (by simp)).contDiffOn
    · exact ((hZ j k).smooth h₀ hε m).comp contDiffOn_snd (fun _ hz => hz.2)

theorem motion_horizontal {I : Set ℝ} (ht : t ∈ I) (x : ℝ) (hy : y ∈ bands ε)
    (hz : ContDiffOn ℝ 1 (motion p Z L κ) (shape I (bands ε))) :
    fderivWithin ℝ (motion p Z L κ) (shape I (bands ε)) ((t,x),y) ((0,1),0) =
      mixed ε 1 0 (displacement p Z (carrierAmplitude L κ t)) x y := by
  rw [mixed,iteratedDerivWithin_zero,iteratedDeriv_one]
  have hd := (hz.differentiableOn one_ne_zero ((t,x),y) ⟨⟨ht,trivial⟩,hy⟩).hasFDerivWithinAt
  exact (hd.comp_hasDerivAt (t := shape I (bands ε)) x
    (((hasDerivAt_const x t).prodMk (hasDerivAt_id' x)).prodMk (hasDerivAt_const x y))
    (Eventually.of_forall (fun _ => ⟨⟨ht,trivial⟩,hy⟩))).deriv.symm

theorem motion_vertical {I : Set ℝ} (ht : t ∈ I) (x : ℝ) (hy : y ∈ bands ε)
    (he : 0 < ε) (hz : ContDiffOn ℝ 1 (motion p Z L κ) (shape I (bands ε))) :
    fderivWithin ℝ (motion p Z L κ) (shape I (bands ε)) ((t,x),y) ((0,0),1) =
      mixed ε 0 1 (displacement p Z (carrierAmplitude L κ t)) x y := by
  simp only [mixed,iteratedDeriv_zero,iteratedDerivWithin_one,←carrier_domain]
  have hd := (hz.differentiableOn one_ne_zero ((t,x),y) ⟨⟨ht,trivial⟩,hy⟩).hasFDerivWithinAt
  exact ((hd.comp_hasDerivWithinAt (t := shape I (bands ε)) y
    ((((hasDerivAt_const y t).prodMk (hasDerivAt_const y x)).prodMk
      (hasDerivAt_id' y)).hasDerivWithinAt) (fun _ h' => ⟨⟨ht,trivial⟩,h'⟩)).derivWithin
      (unique_bands he _ hy)).symm

theorem WaveAt.admissible (w : WaveAt α ε R ρ B L Ω c φ h p D C₂ C₁ CQ κ f Z)
    (hD : ∀ m, ∀ z ∈ pairs p, 0 ≤ D m z) (hL : 1 ≤ L)
    (hc : waveTraceCost p 1 D * L^(-78:ℝ) ≤ 1/16) :
    Admissible ε (Set.Iic 0) (signedDensity φ) (motion p Z L κ) ∧
    ∀ t ≤ 0, HorizontalBound (Set.Iic 0) ε (motion p Z L κ) t (1/16) := by
  have hprob := h.probability
  obtain ⟨H,hκ,_,ht,_,_,_,_,hR,s,hZ,_⟩ := w
  have hg : ContDiffOn ℝ 1 (motion p Z L κ) (shape (Set.Iic 0) (bands ε)) :=
    (motion_smooth s.regular H.small H.upper p L κ _).of_le (by simp)
  have ht₁ : 0 ≤ waveTraceCost p 1 D :=
    traceCost_nonneg zero_le_one (fun _ _ => le_max_right _ _) _ _ _
  have hh (t : ℝ) (ht' : t ≤ 0) (x y : ℝ) (hy : y ∈ bands ε)
      (a b : ℕ) (hab : a+b ≤ 1) :
      ‖mixed ε a b (displacement p Z (carrierAmplitude L κ t)) x y‖ ≤ 1/16 := by
    have hr := amplitude_bounds hL hκ.le ht'
    have hr' : carrierAmplitude L κ t ≤ L^(-40:ℝ) :=
      hr.2.trans (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
    have hb := s.displacement_trace H hR ht.small.1 ht.small.2 hD hZ hr.1.le hr' 1
    exact (hb.2 a b hab x y (carrier_domain ε ▸ hy)).trans
      ((mul_le_mul_of_nonneg_left hr.2 ht₁).trans hc)
  refine ⟨⟨H.small,H.upper,(signedDensity_smooth h).continuous,signedDensity_odd φ,
    signedDensity_support h,hg,?_,?_⟩,?_⟩
  · rintro ⟨⟨t,x⟩,y⟩ hz
    simpa only [motion,mixed,iteratedDerivWithin_zero,iteratedDeriv_zero,Real.norm_eq_abs] using
      hh t hz.1.1 x y hz.2 0 0 (by decide)
  · rintro ⟨⟨t,x⟩,y⟩ hz
    rw [motion_vertical hz.1.1 x hz.2 H.small hg]
    exact hh t hz.1.1 x y hz.2 0 1 (by decide)
  · intro t ht' x y hy
    rw [motion_horizontal (show t ∈ Set.Iic 0 from ht') x hy hg]
    exact hh t ht' x y hy 1 0 (by decide)

theorem WaveAt.sheet_identity (w : WaveAt α ε R ρ B L Ω c φ h p D C₂ C₁ CQ κ f Z)
    (hD : ∀ m, ∀ z ∈ pairs p, 0 ≤ D m z) (hL : 1 ≤ L)
    (hc : waveTraceCost p 1 D * L^(-78:ℝ) ≤ 1/16) :
    GraphLevel.Identity (Set.Iic 0) ε φ (fun _ => κ) (motion p Z L κ) (uncut α) (sheet φ p Z L κ) ∧
    ContDiffOn ℝ ∞ (Function.uncurry (sheet φ p Z L κ)) (Set.Iic 0 ×ˢ Set.univ) ∧
    ∀ t ≤ 0, Function.Even (sheet φ p Z L κ t) := by
  have hprob := h.probability
  obtain ⟨A,hA⟩ := w.admissible hD hL hc
  obtain ⟨H,_,_,_,_,_,_,_,_,s,_,_,_,_,hodd,_⟩ := w
  have hi := uniqueDiffOn_Iic (0:ℝ)
  have hw := A.identity (lam := fun _ => κ) h hi contDiffOn_const
    (GreenKernel.full.strip H.ha H.hb) (by norm_num : (0:ℝ) ≤ 1/16) hA
  refine ⟨hw,?_,fun t ht => hw.even t ht fun x y _ => hodd _ x y⟩
  rw [contDiffOn_infty]
  intro m
  have hs := A.W_smooth (lam := fun _ => κ) hi m contDiffOn_const (signedDensity_smooth h)
    ((motion_smooth s.regular H.small H.upper p L κ _).of_le (by simp))
  exact (hs.of_le (le_add_of_nonneg_right zero_le_one)).comp
    ((contDiffOn_fst.prodMk contDiffOn_snd.fst).prodMk contDiffOn_snd.snd)
    (fun _ ht => ⟨⟨ht.1,trivial⟩,trivial⟩)

end GsqgSingular.Carrier

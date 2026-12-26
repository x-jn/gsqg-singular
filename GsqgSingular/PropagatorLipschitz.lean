module

public import GsqgSingular.PropagatorGenerator

@[expose] public section

/-! # Local Lipschitz continuity of the physical generator, including k = 0

The integral operator by itself has a modulus controlled by differences
of q-powers. The smaller of the two absolute frequencies converts this
modulus into a linear one, cancelling the derivative singularity at zero.
-/

noncomputable section
namespace GsqgSingular.Propagator.StripProfile

open Set Horizontal.VerticalJet

variable {ε α q k l K H B D : ℝ} {φ : ℝ → ℝ} {M : ℕ} (w : StripProfile α ε φ)

private theorem rpow_slope (hq : q ∈ Ioo (0:ℝ) 1) (hk : |k| ≤ K) (hl : |l| ≤ |k|) :
    |l| * |(|k|^q - |l|^q)| ≤ K^q*|k-l| := by
  have hm : |l| * |k|^q ≤ |k| * |l|^q := by
    rcases (abs_nonneg l).eq_or_lt with hz|hp
    · rw [← hz,zero_mul,Real.zero_rpow hq.1.ne',mul_zero]
    have hk' := hp.trans_le hl
    have h := Real.rpow_le_rpow_of_nonpos hp hl (sub_nonpos.mpr hq.2.le)
    rw [Real.rpow_sub_one hk'.ne',Real.rpow_sub_one hp.ne',div_le_div_iff₀ hk' hp] at h
    rwa [mul_comm,mul_comm (|k|)]
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg l) hl hq.1.le))]
  calc
    _ ≤ |l|^q * (|k|-|l|) := by linarith only [hm]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow (abs_nonneg l) (hl.trans hk) hq.1.le)
      (abs_sub_abs_le_abs_sub k l) (sub_nonneg.mpr hl)
      (Real.rpow_nonneg ((abs_nonneg k).trans hk) _)

theorem kernel_cost (M : ℕ) (hK : 0 ≤ K) :
    ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧ (∀ k, ‖w.kernel M k‖ ≤ U) ∧
      ∀ k l : ℝ, |k| ≤ K → |l| ≤ |k| →
        |l| * ‖w.kernel M k - w.kernel M l‖ ≤ V*|k-l| := by
  obtain ⟨Q,hQ⟩ := GraphKernel.signed_profileJet w.bump M
  have hp := (hQ.profile (Nat.zero_le M)).nonneg
  have hG := greenMass_nonneg w.range
  have hL := Band.L_nonneg w.range 1 0
  let U := ((M:ℝ)+1) * (greenMass (α-1) * (2^M * Q))
  let V := ((M:ℝ)+1) * (6 * (K^(α-1) * Band.L (α-1) 1 0) * (2^M * Q))
  have hU : 0 ≤ U := by unfold U; positivity
  refine ⟨U,V,hU,by unfold V; positivity,?_,?_⟩
  · intro k
    exact ContinuousLinearMap.opNorm_le_bound _ hU (w.kernelLinear_bound hQ k)
  intro k l hk hl
  refine (mul_le_mul_of_nonneg_left (w.kernel_diff hQ k l) (abs_nonneg l)).trans ?_
  let c := ((M:ℝ)+1) * (6 * Band.L (α-1) 1 0 * (2^M * Q))
  have hs := mul_le_mul_of_nonneg_left (rpow_slope w.range hk hl)
    (show 0 ≤ c by unfold c; positivity)
  unfold c at hs
  unfold greenModulus V
  linarith only [hs]

private theorem smul_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x y : E) (k l : ℝ) :
    ‖(Complex.I*k) • x - (Complex.I*l) • y‖ ≤
      |k-l| * ‖x‖ + |l| * ‖x-y‖ := by
  have he : (Complex.I*k) • x - (Complex.I*l) • y =
      (Complex.I*↑(k-l)) • x + (Complex.I*l) • (x-y) := by
    rw [Complex.ofReal_sub,mul_sub,sub_smul,smul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul,norm_smul,norm_mul,norm_mul,Complex.norm_I,one_mul,one_mul,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T₀ : E →L[ℂ] E →L[ℂ] E) (x y : E)

private theorem velocity_cost (hB : |B| ≤ H) (D : ℝ) :
    ‖T₀ (x + (B:ℂ) • y)‖ ≤
      ‖T₀‖ * (‖x‖ + H * ‖y‖) ∧
    ‖T₀ (x + (B:ℂ) • y) - T₀ (x + (D:ℂ) • y)‖ ≤
      ‖T₀‖ * ‖y‖ * |B-D| := by
  constructor
  · refine (T₀.le_opNorm (x + (B:ℂ) • y)).trans
      (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _))
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  rw [← map_sub,add_sub_add_left_eq_sub,← sub_smul,← Complex.ofReal_sub]
  refine (T₀.le_opNorm _).trans_eq ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  ring

private theorem generator_lipschitz (A : ℝ → E →L[ℂ] E) (hK : 0 ≤ K) (hH : 0 ≤ H)
    {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hk : ∀ k, ‖A k‖ ≤ U)
    (hkl : ∀ k l : ℝ, |k| ≤ K → |l| ≤ |k| → |l| * ‖A k - A l‖ ≤ V*|k-l|) :
    let G := fun (k B : ℝ) => (Complex.I*k) • (A k - T₀ (x + (B:ℂ) • y))
    ∃ C > 0, ∀ k B l D : ℝ, |k| ≤ K → |l| ≤ K → |B| ≤ H → |D| ≤ H →
      ‖G k B - G l D‖ ≤ C*(|k-l|+|B-D|) := by
  intro G
  let T := ‖T₀‖ * (‖x‖ + H * ‖y‖)
  let R := ‖T₀‖ * ‖y‖
  let C := (U+T+V) + K*R + 1
  have hT : 0 ≤ T := by unfold T; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  have h₀ : 0 < C := by unfold C; positivity
  have hc (k B l D : ℝ) (hk' : |k| ≤ K) (hl : |l| ≤ |k|) (hB : |B| ≤ H) :
      ‖G k B - G l D‖ ≤ C*(|k-l|+|B-D|) := by
    obtain ⟨h₁,h₂⟩ := velocity_cost T₀ x y hB D
    have hA : ‖A k - T₀ (x + (B:ℂ) • y)‖ ≤ U+T :=
      (_root_.norm_sub_le _ _).trans (add_le_add (hk k) h₁)
    have hA' : ‖(A k - T₀ (x + (B:ℂ) • y)) - (A l - T₀ (x + (D:ℂ) • y))‖ ≤
        ‖A k-A l‖ + R*|B-D| := by
      rw [sub_sub_sub_comm]
      exact (_root_.norm_sub_le _ _).trans (add_le_add le_rfl h₂)
    refine (smul_diff (A k - T₀ (x + (B:ℂ) • y)) (A l - T₀ (x + (D:ℂ) • y)) k l).trans
      ((add_le_add (mul_le_mul_of_nonneg_left hA (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hA' (abs_nonneg _))).trans ?_)
    rw [mul_add |l|]
    have hD := mul_le_mul_of_nonneg_right (hl.trans hk')
      (show 0 ≤ R*|B-D| by positivity)
    have h₃ := hkl k l hk' hl
    unfold C
    linarith only [hD,h₃,show 0 ≤ (K*R+1)*|k-l| by positivity,
      show 0 ≤ (U+T+V+1)*|B-D| by positivity]
  refine ⟨C,h₀,?_⟩
  intro k B l D hk' hl hB hD
  rcases le_total |l| |k| with h|h
  · exact hc k B l D hk' h hB
  rw [norm_sub_rev,abs_sub_comm k,abs_sub_comm B]
  exact hc l D k B hl h hD

end Abstract

theorem generatorCLM_lipschitz (M : ℕ) (hK : 0 ≤ K) (hH : 0 ≤ H) :
    ∃ C > 0, ∀ k B l D : ℝ, |k| ≤ K → |l| ≤ K → |B| ≤ H → |D| ≤ H →
      ‖w.generatorCLM M k B - w.generatorCLM M l D‖ ≤ C*(|k-l|+|B-D|) := by
  obtain ⟨U,V,hU,hV,hk,hkl⟩ := w.kernel_cost M hK
  exact generator_lipschitz (prodCLM (domain ε) M) (w.shearJet M) (w.heightJet M)
    (w.kernel M) hK hH hU hV hk hkl

theorem graphMatrix_lipschitz (M : ℕ) (hK : 0 ≤ K) (hH : 0 ≤ H) :
    ∃ C > 0, ∀ k B l D : ℝ, |k| ≤ K → |l| ≤ K → |B| ≤ H → |D| ≤ H →
      ∀ x, ‖(w.graphMatrix M (k,B) - w.graphMatrix M (l,D)) x‖ ≤
        C*(|k-l|+|B-D|)*‖x‖ := by
  obtain ⟨C,hC,h⟩ := w.generatorCLM_lipschitz M hK hH
  refine ⟨C,hC,?_⟩
  intro k B l D hk hl hB hD x
  exact ((w.generatorCLM M k B - w.generatorCLM M l D).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (h k B l D hk hl hB hD) (norm_nonneg _))

end GsqgSingular.Propagator.StripProfile

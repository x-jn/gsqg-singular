/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelResponseInitial
public import GsqgSingular.Horizontal.LatticeEquiv

@[expose] public section

/-!
# Raising the order of a fixed physical trace

At a single time an absolutely summable higher-order lift of the
coefficients suffices. Equality of the values on the closed bands
identifies the real function in both representations. There is no
extension assumption on the graph outside the bands.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.LateProfile.Initial
open Horizontal Horizontal.VerticalJet Horizontal.Capped
open GraphLevel GraphLevel.ErrorMode


variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {W : Weights T} {G : Grid} {K : ℝ≥0∞} {ε : ℝ} {m n : ℕ}
    {f : Field} {B : ℝ}

theorem physical_series (X : Space G K W (domain ε) m) (t : T)
    (x : ℝ) (y : domain ε) :
    HasSum (fun j => phase G j x * value 0 (coeff X j t) y)
      (value 0 (synth G K W (domain ε) m x t X) y) := by
  have h := (coordCLM (domain ε) m 0 y).hasSum (synth_hasSum X x t)
  simp only [wave,map_smul,smul_eq_mul] at h
  simp only [value,Compactness.rep_of_mem _ y.property,component_eq _ _ (Nat.zero_le m)]
  exact h

theorem same_value {U : Type*} [TopologicalSpace U] [CompactSpace U]
    {V : Weights U} {J : ℝ≥0∞}
    {X : Space G K W (domain ε) m} {Y : Space G J V (domain ε) n}
    {t : T} {s : U}
    (he : ∀ j (y : domain ε), value 0 (coeff X j t) y = value 0 (coeff Y j s) y)
    (x : ℝ) (y : domain ε) :
    value 0 (synth G K W _ m x t X) y = value 0 (synth G J V _ n x s Y) y := by
  have h := physical_series X t x y
  simp_rw [he] at h
  exact h.unique (physical_series Y s x y)

theorem raised_bound {X : Space G K W (domain ε) m} {t : T}
    (hε : 0 < ε) (hε' : ε ≤ 1/10)
    (hu : ∀ z : Point, z.2 ∈ domain ε →
      (value 0 (synth G K W (domain ε) m z.1 t X) z.2).re = f z)
    {g : ℤ → Jet (domain ε) n}
    (hg : ∀ j (y : domain ε), value 0 (g j) y = value 0 (coeff X j t) y)
    (hs : Summable (Time.startWeight G.N n g))
    (hb : ∑' j, Time.startWeight G.N n g j ≤ B) :
    Estimates.Bounded (Estimates.domain ε) n (4^n * B) f := by
  let V := Time.startWeights 0 zero_lt_one
  let s : Time.J 0 := ⟨0,le_rfl,le_rfl⟩
  obtain ⟨u,hc,hn⟩ := Time.start_extension (S := 0) G.positive zero_lt_one g hs hb
  let Y := (firstIso G V (domain ε) n).symm u
  have he (j : ℤ) (y : domain ε) :
      value 0 (coeff Y j s) y = value 0 (coeff X j t) y := by
    rw [show coeff Y j = Weights.coeff u (G.freq j) from firstIso_symm_coeff _ _,
      Grid.freq,hc]
    exact hg j y
  have hr := Time.rescaled_bound le_rfl hε hε' u s
  have hm : 2^n * V.w s * ‖u‖ ≤ 4^n * B := by
    change 2^n * 1 * ‖u‖ ≤ _
    rw [mul_one]
    exact (mul_le_mul_of_nonneg_left hn (by positivity : (0:ℝ) ≤ 2^n)).trans_eq
      (by rw [← mul_assoc,← mul_pow]; norm_num)

  apply (hr.enlarge hm).congr
  intro z hz
  have hz' : z.2 ∈ domain ε := bands_eq_domain ε ▸ (show z.2 ∈ bands ε from hz.2)
  have ha : StarProduct.synth G.measure (Weights.coeff u) z.1 s =
      synth G ∞ V (domain ε) n z.1 s Y := by
    rw [← synth_firstIso]
    unfold Y
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hw : V.ω s = 1 := rfl
  change f z = Time.column le_rfl u 0 ((s.val,V.ω s*z.1),z.2)
  simp only [hw,one_mul,Time.column,projIcc_of_mem le_rfl s.property]
  change f z = (value 0 (StarProduct.synth G.measure (Weights.coeff u) z.1 s) z.2).re
  rw [ha]
  exact (hu z hz').symm.trans (congrArg Complex.re (same_value he z.1 ⟨_,hz'⟩)).symm

end GsqgSingular.LateProfile.Initial

/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripExact
public import GsqgSingular.CarrierStripLattice
public import GsqgSingular.CarrierStripRemainderWeight
public import GsqgSingular.CarrierStripScale
public import GsqgSingular.CarrierActual

@[expose] public section

/-!
# The defect before and after the moving change of weights

The quadratic norm is taken on the entire moving interval. The
identification with the analytic response uses a different weight where
the complete displacement is small. Fourier inversion relates the two.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open PacketBudget Filter
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1400000

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {α ε ω μ Ω L C : ℝ} {m p : ℕ} {V W : Weights T} {G : Capped.Grid}
    {Z : Coeff} {φ : ℝ → ℝ} {f : ℝ → ℂ} {D : coefficientData}
    {r : C(T, ℝ)}

theorem transfer_grid (h₀ : 0 < ε) (hε : ε ≤ 1/10)
    {u : Strip V G.measure ε m} {v : Strip W G.measure ε m}
    (h : ∀ t x (y : domain ε), sample V G.measure m t x y u =
      sample W G.measure m t x y v) :
    coeff u =ᵐ[G.measure] coeff v := by
  apply (Capped.atoms_eq (G := G)).mpr
  intro i
  apply ContinuousMap.ext
  intro t
  rw [← toGrid_coeff (K := ∞) u,← toGrid_coeff (K := ∞) v,
    Capped.inversion,Capped.inversion]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [toGrid_synth,toGrid_synth]
  congr 1
  obtain ⟨hp,hd⟩ := domain_geometry h₀ hε
  apply coord_zero_injective (domain ε) m hp hd
  exact ContinuousMap.ext fun y => h t x y

def TrueError (G : Capped.Grid) (W : Weights T)
    (s : Solution α ε ω μ φ f p Z) (H : Region α ε ω φ)
    (r : C(T, ℝ)) (e : Strip W G.measure ε m) : Prop :=
  HasSum (omitted W (integers G) m s H r) e ∧
  KernelData.Hermitian e ∧ Reflected 1 e ∧
  ∀ t x (y : domain ε), sample W G.measure m t x y e =
    (potentialChange α ω φ p Z (r t) x y:ℂ) -
      polynomial p (bundle α ε ω φ p Z) (r t) x y

theorem TrueError.transfer [FirstCountableTopology T] {P : KernelData ε m}
    {s : Solution α ε ω μ φ f p Z} {H : Region α ε ω φ}
    {e : Strip W G.measure ε m} (he : TrueError G W s H r e)
    (A : P.Response V G.measure)
    (res : Resolves α ε ω μ φ) (hf : Band.SmoothWave ε φ (α-1) ω μ f)
    (hα : P.α = α) (hc : P.c = GraphKernel.greenConstant α)
    (hχ : P.χ = fun _ => 1) (hq : P.q = fun y => (GraphLevel.signedDensity φ y : ℂ))
    (hw : ∀ t, V.w t ≤ 1) (hω : ∀ t, V.ω t = ω)
    (hu : ‖wave V (integers G) m s.regular r p‖ ≤ 1/32) :
    coeff e =ᵐ[G.measure] coeff (defect (integers G) A s H r) := by
  apply transfer_grid H.small H.upper
  exact fun t x y => (he.2.2.2 t x y).trans
    (sample_defect (integers G) A s H res hf hα hc hχ hq hw hω hu t x y).symm


theorem normalized_error (G : Capped.Grid) (m : ℕ)
    (s : Solution α ε ω (L^(-40:ℝ)) φ f p Z) (H : Region α ε ω φ)
    (res : Resolves α ε ω (L^(-40:ℝ)) φ) (hf : Band.SmoothWave ε φ (α-1) ω (L^(-40:ℝ)) f)
    (hp : 1 ≤ p) (hL : 1 ≤ L) (hω : ω ≤ Ω)
    (hd : ∀ a, ∀ z ∈ pairs p, 0 ≤ D a z) (hsize : Entries p ε (L^(-40:ℝ)) Z D)
    (ha : 2 * waveRadius p 1 Ω D * L^(-40:ℝ) ≤ 1/2)
    (hb : waveRadius p (1*Real.exp Ω) Ω D * L^(-40:ℝ) ≤ 1/2)
    {Q : ℝ} (hq : GraphKernel.ProfileJet ε (m+1) (fun t => (GraphLevel.signedDensity φ t : ℂ)) Q)
    (hV : ∀ t, V.ω t ≤ 1) (hρ : ∀ t, V.ρ t ≤ Ω)
    (hw : ∀ t, |r t|^2 ≤ V.w t) (hr : ∀ t, |r t| ≤ L^(-78:ℝ)) :
    ∃ e : Strip V G.measure ε m, TrueError G V s H r e ∧
      ‖e‖ ≤ 2^m * waveConstant p m m α Ω Q Ω 1 D * (1/L^38)^(p-1) := by
  have h₀ := (scale_budget hL).2.1
  obtain ⟨hi,he,hf'⟩ := marked_defect H hω s.regular (B := 1) zero_le_one
    (H.scale.trans hω) hp hL hd hb hsize m hq h₀.le le_rfl
  have hu := he.trans hf'
  rw [mul_right_comm _ ((L^(-78:ℝ))^2),loss_eq (zero_lt_one.trans_le hL)] at hu
  obtain ⟨hs,hn⟩ := normalized_omitted (integers G) m s H hp hV zero_le_one hρ
    (B := 1) le_rfl h₀ hw hr hi hu
  have hs' := hs.of_norm.hasSum
  obtain ⟨hc,he'⟩ := symmetry_omitted_first s H res hf hs'
  refine ⟨_,⟨hs',hc,he',?_⟩,?_⟩
  · intro t x y
    exact omitted_value (integers G) s H t x y hs' (tail_identity
      (s.actual_series H hω hL hp hf res hd hsize ha (hr t) x y.property))
  · rwa [one_add_one_eq_two,← mul_assoc] at hn


theorem uniform_error (α Ω : ℝ) (b : Band.Bump ε φ) (m : ℕ) (hp : 1 ≤ p)
    (hd : ∀ a, ∀ z ∈ pairs p, 0 ≤ D a z) :
    ∃ C : ℝ, ∀ᶠ L : ℝ in atTop,
      ∀ {ω : ℝ} {f : ℝ → ℂ} {Z : Coeff}
        (s : Solution α ε ω (L^(-40:ℝ)) φ f p Z) (H : Region α ε ω φ),
      Resolves α ε ω (L^(-40:ℝ)) φ →
      Band.SmoothWave ε φ (α-1) ω (L^(-40:ℝ)) f →
      Entries p ε (L^(-40:ℝ)) Z D → ω ≤ Ω →
      ∀ {U : Type*} [TopologicalSpace U] [CompactSpace U] (G : Capped.Grid)
        (V : Weights U) (r : C(U, ℝ)),
        (∀ t, V.ω t ≤ 1) → (∀ t, V.ρ t ≤ Ω) →
        (∀ t, |r t|^2 ≤ V.w t) → (∀ t, |r t| ≤ L^(-78:ℝ)) →
        ∃ e : Strip V G.measure ε m, TrueError G V s H r e ∧
          ‖e‖ ≤ C * (1/L^38)^(p-1) := by
  obtain ⟨Q,hq⟩ := GraphKernel.signed_profileJet b (m+1)
  refine ⟨2^m * waveConstant p m m α Ω Q Ω 1 D,?_⟩
  filter_upwards [PacketBudget.threshold (2 * waveRadius p 1 Ω D),
    wave_threshold p (1*Real.exp Ω) Ω D] with L ha hb
  intro ω f Z s H res hf hsize hω U _ _ G V r hV hρ hw hr
  exact normalized_error G m s H res hf hp ha.1 hω hd hsize ha.2 hb.2 hq hV hρ hw hr

end GsqgSingular.Carrier.Lift

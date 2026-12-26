/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileScales
public import GsqgSingular.LateProfileLip

@[expose] public section

/-!
# Error and support of a single physical packet

The circle and background equations are hypotheses. All constants
in the transfer to the plane are chosen before these equations, the
external fields and the particular observation time.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace GsqgSingular.LateProfile
open GraphLevel GraphLevel.Estimates

variable {I : Set ℝ} {e t ν χ β : ℝ} {Z : Event → ℝ}
  {p lam : ℝ → ℝ} {K : ℝ → ℝ → ℝ}

def defect (I : Set ℝ) (ν : ℝ) (U V : Point → Point) (W : Path) (t : ℝ) : Field :=
  fun z => derivWithin (fun s => W s z) I t +
    fderiv ℝ (W t) z ((U + ν • V) z)

theorem representative (A : Admissible e I p Z) (hi : UniqueDiffOn ℝ I)
    (hl : ContDiffOn ℝ 1 lam I) (ht : t ∈ I)
    {U V : Point → Point} {D : Point → Point →L[ℝ] ℝ}
    (hU : ∀ z : Point, 3/4 < |z.2| → |z.2| < 5/4 →
      U z = (2*χ*z.1 + β*z.2,0) + GraphLevel.hamiltonian (D z))
    (hV : ∀ z : Point, 3/4 < |z.2| → |z.2| < 5/4 →
      V z = GraphLevel.velocity K (scalarPath p lam Z t) z) :
    defect I ν U V (scalarPath p lam Z) t =
      material I K (scalarPath p lam Z) t ν χ β D := by
  funext z
  rw [defect,material]
  by_cases hz : 3/4 < |z.2| ∧ |z.2| < 5/4
  · rw [Pi.add_apply,Pi.smul_apply,hU z hz.1 hz.2,hV z hz.1 hz.2,GraphLevel.drift,
      add_right_comm ((2*χ*z.1+β*z.2,0) : Point)]
  · rw [scalarPath,A.gradient_vanishes hi hl ht hz]
    rfl

namespace Plane
open Real PacketBudget StripTimes

/-- The physical Cᵐ bound (pk:error). The phase residual is the
horizontal derivative of the final primitive. The requested order
m = 10 needs a primitive of order 11 and graphs of order 12. -/
theorem packet_error {φ : ℝ → ℝ} {A B C : ℝ}
    (h : Band.Bump e φ) (he : 0 < e) (he' : e ≤ 1/10)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 < C) (m : ℕ) :
    ∀ᶠ s : ℝ in atTop, ∀ {I : Set ℝ} {Z b : Event → ℝ} {lam : ℝ → ℝ}
      {K : ℝ → ℝ → ℝ} {t ν χ β P r H d M : ℝ}
      {F Ψ Ψ₀ Ψb : Field} {D : Point → Point →L[ℝ] ℝ} {U V : Point → Point},
      Admissible e I (signedDensity φ) Z → Admissible e I (signedDensity φ) b →
      UniqueDiffOn ℝ I → ContDiffOn ℝ 1 lam I →
      t ∈ I → lam t ≠ 0 → HasDerivWithinAt lam (-2*χ*lam t) I t →
      |ν| ≤ q s ^ A → |lam t| ≤ q s ^ A →
      StripKernel K → Range K d → 0 ≤ d →
      Overlap e I r P Z b → H + |lam t| * d < P → r + |lam t| * d < H →
      AgreeInner e t (lam t) P Z Ψ Ψ₀ → AgreeOuter e t (lam t) r b Ψ Ψb →
      InteriorEquation P I e K (signedDensity φ) lam Z t ν β Ψ₀ (differentiated ν (lam t) F) →
      GraphEquation I e K (signedDensity φ) lam b t ν β Ψb →
      0 ≤ M → HorizontalBound I e Z t M → HorizontalBound I e b t M →
      (∀ z : Point, 3/4 < |z.2| → |z.2| < 5/4 → HasFDerivAt Ψ (D z) z) →
      (∀ z : Point, 3/4 < |z.2| → |z.2| < 5/4 →
        U z = (2*χ*z.1 + β*z.2,0) + GraphLevel.hamiltonian (D z)) →
      Bounded (domain e) (m+2) B (rescale Z t (lam t)) →
      Bounded (domain e) (m+2) B (rescale b t (lam t)) →
      Bounded (domain e) (m+1) (exp (-60000 * mass C s)) F →
      let W := scalarPath (signedDensity φ) lam (copy P Z b)
      (∀ z : Point, 3/4 < |z.2| → |z.2| < 5/4 → V z = GraphLevel.velocity K (W t) z) →
      let u := defect I ν U V W t
      ContDiff ℝ m u ∧ (∀ j ≤ m, ∀ z, ‖iteratedFDeriv ℝ j u z‖ ≤ exp (-2000*mass C s)) ∧
        GlobalEnergy.SupBound 1 m u (exp (-2000*mass C s)) := by
  obtain ⟨a,_,ha⟩ := material_estimate h he he' m hB
  filter_upwards [scaled_budget he hA hC m,loss_budget hC a] with s hs hs'
  intro I Z b lam K t ν χ β P r H d M F Ψ Ψ₀ Ψb D U V hZ hb hi hl ht hne hl'
    hν hlt hk hk' hd ho hin hout h₀ h₁ hZ' hb' hm hM hM' hΨ hU hf hf' hF W hV
  have hr : r < P := by linarith [show 0 ≤ |lam t| * d by positivity]
  have hA' := admissible ho hr hZ hb
  have hp : ∀ y, y ∉ bands e → signedDensity φ y = 0 :=
    fun _ hy => hZ.support_bands hy
  have hres := residual hk' hd hp h₀ h₁ hZ' hb' ho ht hin hout
  have hscale := error_bound hk' hd hp h₀ h₁ hZ' hb' ho hi ht hin hout (exp_pos _).le
    (hs ν (lam t) F hν hlt hF)
  have hsmall : exp (-55000 * mass C s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (mass_pos C s).le)
  have hbound := ha hA' hi hl hk ht hne hl' hm (horizontal ho hr ht hM hM') hres hΨ
    (rescaled_bound ho hr ht hf hf') (exp_pos _).le hsmall hscale
  obtain ⟨hu,hj,_⟩ := hbound
  rw [← representative hA' hi hl ht hU hV] at hu hj
  have hlim (j : ℕ) (hj' : j ≤ m) (z : Point) := (hj j hj' z).trans hs'
  exact ⟨hu,hlim,of_spatial hu hlim⟩

/-- The strict margin at R gives vanishing at the boundary itself. -/
theorem packet_tail {P r R L : ℝ} (A : Admissible e I p Z) {b : Event → ℝ}
    (Ab : Admissible e I p b) (hn : Normalized e p)
    (ho : Overlap e I r P Z b) (hr : r < P)
    (hL : 0 < L) (hl : ∀ s ∈ I, L ≤ lam s) (hR : r < L*R)
    (hZ : ∀ s ∈ I, Thin e Z s) (hb : ∀ s ∈ I, Thin e b s)
    (ht : t ∈ I) (k : ℕ) (z : Point) (hz : R ≤ |z.1|) :
    let u := scalarPath p lam (copy P Z b) - scalarPath p lam b
    iteratedFDeriv ℝ k (u t) z = 0 ∧
      iteratedFDeriv ℝ k (fun x => derivWithin (fun s => u s x) I t) z = 0 := by
  intro u
  obtain ⟨R',hR',hR''⟩ := exists_between ((div_lt_iff₀' hL).mpr hR)
  have hs (s : ℝ) (hs : s ∈ I) : tsupport (u s) ⊆ shell R' :=
    profile_support hL (hl s hs) ((div_lt_iff₀' hL).mp hR') ho hr hs A Ab hn
      (hZ s hs) (hb s hs)
  obtain ⟨ha,hb'⟩ := derivative_support ht hs k
  have hout : z ∉ shell R' := fun h => (hR''.trans_le hz).not_ge h.1
  exact ⟨of_not_not fun h => hout (ha (subset_tsupport _ h)),
    of_not_not fun h => hout (hb' (subset_tsupport _ h))⟩

theorem confined {P r R L : ℝ} (A : Admissible e I p Z) {b : Event → ℝ}
    (Ab : Admissible e I p b) (hn : Normalized e p)
    (ho : Overlap e I r P Z b) (hr : r < P)
    (hL : 0 < L) (hl : L ≤ lam t) (hR : r < L*R) (hR' : 2 ≤ R)
    (hZ : Thin e Z t) (hb : Thin e b t) (ht : t ∈ I) :
    ∀ z, (scalarPath p lam (copy P Z b) t - scalarPath p lam b t) z ≠ 0 → ‖z‖ ≤ R := by
  intro z hz
  have hs := profile_support hL hl hR ho hr ht A Ab hn hZ hb
  obtain ⟨hx,_,hy⟩ := hs (subset_tsupport _ hz)
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le hx (by linarith)

end Plane
end GsqgSingular.LateProfile

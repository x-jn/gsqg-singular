/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowTerms
public import GsqgSingular.OldFlowTrajectories
public import GsqgSingular.OldFlowFundamental

@[expose] public section

/-!
# Applying the physical plateau expansions

The assumptions on the two fields are local, prior to any chord averaging
or selection. The time and central-frame estimates have already been
proved from the corresponding strip inequalities.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MeasureTheory Filter MovingFrame Stretch
set_option maxRecDepth 4096

variable {T a b l Q q C f K β β₁ κ r w ξ d m : ℝ} {M D A : ℝ → Mat}
  {F : Frame T M} {G : Frame T D} {s ν : ℝ → ℝ} {P : ℝ → Set Point}
  {x y : Point} {U V : Velocity}

def EarlyDerivative (F : Frame T M) (U : Velocity) (w r K Q : ℝ) (x : Point) : Prop :=
  DifferentiableAt ℝ (U r) x ∧ ∃ γ : ℝ, |γ| ≤ K*Q^3 ∧
    ‖fderiv ℝ (F.residual w U r) (F.B w r x) - EarlyStretch.base γ‖ ≤ K*(Q⁻¹)^500

def WaveMatrix (K β β₁ l f z ξ : ℝ) (A : Mat) : Prop :=
  Expansion (entries A) (K/2) β β₁ 1 (wave l⁻¹ f z) ((l⁻¹)^30) ((l⁻¹)^100) ξ

def LateDerivative (F : Frame T M) (U : Velocity) (w r K β β₁ l f : ℝ)
    (s ν : ℝ → ℝ) (x : Point) : Prop :=
  DifferentiableAt ℝ (U r) x ∧ ∃ ξ : ℝ, |ξ| ≤ 1 ∧
    WaveMatrix K β β₁ l f (s r) ξ
      ((ν r)⁻¹ • fderiv ℝ (F.residual w U r) (F.B w r x))

theorem EarlyDerivative.shear (h : EarlyDerivative F U w r K Q x)
    (hF : FrameBounds F G a l Q C f K s ν) (hr : r ∈ Icc 0 T)
    (hs : Range K l Q q T) (hc : C ≤ K) (hw : 0 < w) :
    Shear (localEntry F r (fderiv ℝ (U r) x)) (chi (M r) (F.e r)) (Q^4) ((Q⁻¹)^10) := by
  obtain ⟨hd,γ,hγ,he⟩ := h
  rw [residual_derivative F hw hr hd] at he
  exact hF.early_shear hr hs hc hγ he

theorem LateDerivative.wave (h : LateDerivative F U w r K β β₁ l f s ν x)
    (hF : FrameBounds F G a l Q C f K s ν) (hr : r ∈ Icc a T)
    (hk : 8 ≤ K) (hw : 0 < w) :
    ∃ ξ, |ξ| ≤ 1 ∧ WaveEntry F r l⁻¹ f K β β₁ ξ s ν (fderiv ℝ (U r) x) := by
  obtain ⟨hd,ξ,hξ,he⟩ := h
  rw [residual_derivative F hw (Icc_subset_Icc_left hF.entry.1 hr) hd] at he
  exact ⟨ξ,hξ,hF.wave_entry hr hk he⟩

theorem samples_forall {r : ℝ} {H : Mat → Prop}
    (h : ∀ W : Velocity, W = U ∨ W = V → ∀ z ∈ P r, H (fderiv ℝ (W r) z)) :
    ∀ A ∈ samples U V P r, H A := by
  rintro _ (⟨z,hz,rfl⟩|⟨z,hz,rfl⟩)
  · exact h _ (Or.inl rfl) z hz
  · exact h _ (Or.inr rfl) z hz

theorem growth_of_derivatives
    (hF : FrameBounds F G a l Q C f K s ν) (hs : Range K l Q q T)
    (hc : C ≤ K) (hk : 8 ≤ K) (hw : 0 < w) (hb : b ∈ Icc 0 T)
    (hp : Coefficients K β β₁ κ)
    (he : ∀ r ∈ Ioo 0 (min a b), ∀ W : Velocity, W = U ∨ W = V → ∀ z ∈ P r,
      EarlyDerivative F W w r K Q z)
    (hl : ∀ r ∈ Icc a b, ∀ W : Velocity, W = U ∨ W = V → ∀ z ∈ P r,
      LateDerivative F W w r K β β₁ l f s ν z)
    (hD : ∀ r ∈ Icc a b, WaveMatrix K β β₁ l f (s r) 1 ((ν r)⁻¹ • rotated F r (D r))) :
    CommonGrowth (samples U V P) G.g 0 b (q^5) := by
  have ht : Icc 0 b ⊆ Icc 0 T := Icc_subset_Icc_right hb.2
  have ht' : Icc a b ⊆ Icc a T := Icc_subset_Icc_right hb.2
  refine common_prefix F G hs hF.entry hb (hF.old.mono ht) (hF.new.mono ht) hF.clock hp
    hF.ratio hF.close ?_ (fun _ hr => hF.slope _ (ht' hr))
    (fun _ hr => hF.wave_entry (ht' hr) hk (hD _ hr)) ?_
  · intro r hr
    have hr' : r ∈ Icc 0 T := ⟨hr.1.le,hr.2.le.trans ((min_le_right _ _).trans hb.2)⟩
    exact samples_forall fun W hW z hz =>
      (he r hr W hW z hz).shear hF hr' hs hc hw
  · intro r hr
    exact samples_forall fun W hW z hz =>
      (hl r hr W hW z hz).wave hF (ht' hr) hk hw

/-- Fundamental matrix estimate with the same constant on every
subinterval, for every bounded measurable convexified derivative. -/
theorem propagator_of_derivatives
    (hF : FrameBounds F G a l Q C f K s ν) (hs : Range K l Q q T)
    (hc : C ≤ K) (hk : 8 ≤ K) (hw : 0 < w) (hb : b ∈ Icc 0 T)
    (hp : Coefficients K β β₁ κ)
    (he : ∀ r ∈ Ioo 0 (min a b), ∀ W : Velocity, W = U ∨ W = V → ∀ z ∈ P r,
      EarlyDerivative F W w r K Q z)
    (hl : ∀ r ∈ Icc a b, ∀ W : Velocity, W = U ∨ W = V → ∀ z ∈ P r,
      LateDerivative F W w r K β β₁ l f s ν z)
    (hD : ∀ r ∈ Icc a b, WaveMatrix K β β₁ l f (s r) 1 ((ν r)⁻¹ • rotated F r (D r)))
    (ht : ∀ r ∈ Icc 0 b, ∀ W : Velocity, W = U ∨ W = V → ∀ z ∈ P r,
      traceless (fderiv ℝ (W r) z))
    (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 b)))
    (hB : ∀ᵐ r, r ∈ Icc 0 b → ‖A r‖ ≤ d)
    (hsel : Selected (samples U V P) 0 b A) :
    ∃ Φ, Fundamental A 0 b Φ ∧ ∀ u ∈ Icc 0 b, ∀ v ∈ Icc u b,
      opE (Φ u v) = opE (Φ v u) ∧ opE (Φ u v) ≤ q^5 * (G.g v / G.g u) := by
  have hQ : 0 < Q := by linarith only [hs.old_large]
  exact (growth_of_derivatives hF hs hc hk hw hb hp he hl hD).measurable hb.1 hA hB hsel
    (fun r hr => samples_forall (ht r hr))
    (fun r hr => G.positive _ (Icc_subset_Icc_right hb.2 hr))
    ((pow_pos hQ 7).le.trans hs.next)

variable {u : ℝ → ℝ} {t : ℝ}

/-- The velocity remainder in the normalized strip variables, before
adding the motion of the coordinate axes. -/
def LateVelocity (F : Frame T M) (U : Velocity) (w a b l K f : ℝ)
    (s ν u : ℝ → ℝ) : Prop :=
  (∀ y : ℝ, |y| < (l⁻¹)^37 → |u y| ≤ (K/8)*|y|) ∧
  (∀ r ∈ Ioo a b, ∀ z : Point, |z.1| < l^6 → |z.2| < (l⁻¹)^37 →
    ‖F.residual w U r z - ν r • (u z.2, (0:ℝ))‖ ≤
      (K/8)*(wave l⁻¹ f (s r) + (l⁻¹)^400)*ν r)

theorem LateVelocity.plateau (h : LateVelocity F U w a b l K f s ν u)
    (hF : FrameBounds F G a l Q C f K s ν) (hk : 8 ≤ K) (hb : b ≤ T) :
    Plateau F U w a b l⁻¹ f K s ν u := by
  have ht : Ioo a b ⊆ Icc a T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hb)
  refine ⟨fun _ hr => (hF.small_terms (ht hr) hk).2.2.1,
    fun _ hr => (hF.small_terms (ht hr) hk).2.2.2,h.1,?_⟩
  simpa only [inv_inv] using h.2

/-- A physical prefix charged at the actual next width. -/
theorem physical_confinement
    (hF : FrameBounds F G a l Q C f K s ν) (hs : Range K l Q q T)
    (hm : Margins K C l Q) (hc : C ≤ K) (hk : 8 ≤ K) (hb : b ∈ Icc 0 T)
    (hw : 0 < w) (hd : 0 < d) (hsep : 2*d/w ≤ separation l)
    (hu : ∀ r ∈ Ioo 0 (min a b), U r 0 = 0)
    (hU : ∀ r ∈ Ioo 0 (min a b), ContinuousOn (fderiv ℝ (U r)) (centre F w r))
    (he : ∀ r ∈ Ioo 0 (min a b), ∀ z ∈ centre F w r, EarlyDerivative F U w r K Q z)
    (hv : LateVelocity F U w a b l K f s ν u)
    (h : Reach U (G.δ d) 0 x t y m) (ht : t ≤ b)
    (hbudget : normE x / G.δ d 0 + m ≤ allowance l) :
    (t ≤ a → |(F.B w t y).1| + |(F.B w t y).2| ≤ target l) ∧
    (a ≤ t → |(F.B w t y).1| < l^6 ∧ |(F.B w t y).2| < (l⁻¹)^37) := by
  have hsub : Icc 0 (min a b) ⊆ Icc 0 T :=
    Icc_subset_Icc_right ((min_le_right _ _).trans hb.2)
  exact trajectories F hs hm hF.entry hb hw hF.old hF.clock hF.ratio
    (fun r hr => hF.height _ (hsub hr))
    (fun r hr => hF.delta hw hd hsep (Icc_subset_Icc_right hb.2 hr)) hu hU
    (fun r hr z hz => (he r hr z hz).1)
    (fun r hr z hz => (he r hr z hz).shear hF (hsub (Ioo_subset_Icc_self hr)) hs hc hw)
    (hv.plateau hF hk hb.2) h ht (G.δ_pos hd (left_mem_Icc.mpr (hb.1.trans hb.2))) hbudget

end GsqgSingular.OldFlow
end

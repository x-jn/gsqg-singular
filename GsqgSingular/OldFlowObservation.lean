/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowDefect
public import GsqgSingular.OldFlowTube
public import GsqgSingular.OldFlowChain

@[expose] public section

/-!
# From the strip approximation to local drift and a common propagator

Both observations use the same background strip and signed harmonic. The
central phase is computed only for the cumulative velocity. In particular
the exterior correction does not enter the matrix driving the axes.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MovingFrame Stretch
open OldField (Uniform Control Harmonic Solenoidal shearField β₀ β₁)
set_option maxRecDepth 4096

variable {α T K A B C J N l f t a S w β p q R κ : ℝ} {ξ : ℝ → ℝ}
    {x z : Point} {b : Field} {g : Path} {U V : Velocity}
    {M D : ℝ → Mat} {F : Frame T M} {G : Frame T D} {s ν : ℝ → ℝ}

def Approximation (F : Frame T M) (U : Velocity) (w α a S l p R f N : ℝ)
    (s ν : ℝ → ℝ) (b : Field) (g : Path) : Prop :=
  (∀ t ∈ Ioo 0 (min a S), ∀ z : Point, |z.1| ≤ R → |z.2| ≤ 1/4 →
    ∃ ε E, 0 ≤ ε ∧ ε ≤ (p⁻¹)^510 ∧
      Defect α (ν t) 0 E (mismatch p (ν t) N ε) b (g t) (F.residual w U t) z) ∧
  (∀ t ∈ Icc a S, ∀ z : Point, |z.1| ≤ R → |z.2| ≤ (l⁻¹)^30 →
    WaveDefect α l (ν t) (wave l⁻¹ f (s t)) N b (g t) (F.residual w U t) z)

theorem Approximation.early
    (h : Approximation F U w α a S l p R f N s ν b g)
    (hF : FrameBounds F G a l p J f K s ν)
    (hb : OldField.Shear A b) (ha : 1 < α) (hc : Control α C)
    (hu : Solenoidal (U t)) (ht : t ∈ Ioo 0 (min a S)) (hs : S ≤ T)
    (hp : 1 ≤ p) (hN : 0 ≤ N) (hk : 4*C*A ≤ K) (hk' : 1+4*N ≤ K)
    (hx : |(F.B w t x).1| ≤ R) (hy : |(F.B w t x).2| ≤ 1/4) :
    EarlyDerivative F U w t K p x := by
  obtain ⟨ε,E,he,he',hj⟩ := h.1 _ ht _ hx hy
  exact hF.early_of_defect hj hb ha hc hu
    ⟨ht.1.le,ht.2.le.trans ((min_le_right _ _).trans hs)⟩ hp hN he he' hk hk'


theorem Approximation.drift
    (h : Approximation F U w α a S l p R f N s ν b g)
    (hF : FrameBounds F G a l p J f K s ν)
    (hb : OldField.Shear A b) (hB : 0 ≤ B)
    (hg : ∀ t ∈ Icc a S, Uniform B (g t)) (ha : 1 < α) (hc : Control α C)
    (hs : S ≤ T) (hN : 0 ≤ N) (hk : N+C*(A+B) ≤ K/8) (hR : l^6 ≤ R) :
    LateVelocity F U w a S l K f s ν (shearField α b) := by
  refine lateVelocity_of_defect hb hB hg ha hc hF.clock hs ?_ hN hk ?_
  · intro t ht
    linarith only [hF.speed_lower t ht]
  · intro t ht z hx hy
    exact h.2 _ (Ioo_subset_Icc_self ht) _ (hx.le.trans hR)
      (hy.le.trans (pow_le_pow_of_le_one hF.clock.pos.le hF.clock.small (by decide)))

theorem approximation_growth
    (hU : Approximation F U w α a S l p R f N s ν b g)
    (hV : Approximation F V w α a S l p R f N s ν b g)
    (hF : FrameBounds F G a l p J f K s ν) (hr : Range K l p q T)
    (hb : OldField.Shear A b) (hg : ∀ t ∈ Icc a S, Harmonic B (ξ t) (g t)) (ha : 1 < α) (hc : Control α C)
    (hs : S ∈ Icc 0 T) (hw : 0 < w) (hN : 0 ≤ N) (hR : 0 ≤ R)
    (hk : 8 ≤ K) (hJ : J ≤ K) (hk₀ : 4*C*A ≤ K) (hk₁ : 1+4*N ≤ K)
    (hk₂ : 2*N+C*(A+B) ≤ K/2)
    (hβ : ∀ t ∈ Icc a S, |β₁ α (g t) - β| ≤ N*(l⁻¹)^30) (hp : Coefficients K (β₀ α b) β κ)
    (hu : ∀ t ∈ Icc 0 S, Solenoidal (U t)) (hv : ∀ t ∈ Icc 0 S, Solenoidal (V t))
    (hD : ∀ t ∈ Icc a S, D t = fderiv ℝ (V t) 0) :
    CommonGrowth (samples U V (narrow F w l R)) G.g 0 S (q^5) := by
  have hl : 4 ≤ l := by linarith only [hr.large]
  have hl' : 1 ≤ l := by linarith only [hl]
  have hp' := (one_le_pow₀ hl' (n := 201)).trans hr.room
  have hν (t : ℝ) (ht : t ∈ Icc a T) : 0 < ν t := by
    linarith only [hF.speed_lower t ht]
  have hwf (W : Velocity) (hW : W = U ∨ W = V) :
      Approximation F W w α a S l p R f N s ν b g ∧
        ∀ t ∈ Icc 0 S, Solenoidal (W t) := by
    rcases hW with rfl|rfl
    · exact ⟨hU,hu⟩
    · exact ⟨hV,hv⟩
  refine growth_of_derivatives hF hr hJ hk hw hs hp ?_ ?_ ?_
  · intro t ht W hW x hx
    have ht₀ : t ∈ Icc 0 S := ⟨ht.1.le,ht.2.le.trans (min_le_right _ _)⟩
    obtain ⟨hz₁,hz₂⟩ := (narrow_mem hw (Icc_subset_Icc_right hs.2 ht₀)).mp hx
    have hi : l⁻¹ ≤ 1/4 :=
      (inv_le_iff_one_le_mul₀ (zero_lt_one.trans_le hl')).mpr (by linarith only [hl])
    have hv' := (pow_le_of_le_one hF.clock.pos.le hF.clock.small
      (by decide : (30:ℕ) ≠ 0)).trans hi
    exact (hwf W hW).1.early hF hb ha hc ((hwf W hW).2 _ ht₀) ht hs.2 hp'
      hN hk₀ hk₁ hz₁ (hz₂.trans hv')
  · intro t ht W hW x hx
    have ht₀ := Icc_subset_Icc_left hF.entry.1 ht
    have ht₁ := Icc_subset_Icc_right hs.2 ht
    obtain ⟨hz₁,hz₂⟩ := (narrow_mem hw (Icc_subset_Icc_right hs.2 ht₀)).mp hx
    exact ((hwf W hW).1.2 _ ht _ hz₁ hz₂).late hb (hg t ht) ha hc ((hwf W hW).2 _ ht₀)
      hF.clock ht₁ (hν _ ht₁) hl' hz₂ hN (hβ t ht) hk₂
  · intro t ht
    have ht₀ := Icc_subset_Icc_left hF.entry.1 ht
    have ht₁ := Icc_subset_Icc_right hs.2 ht
    have he := hV.2 _ ht 0 (by simpa only [Prod.fst_zero,abs_zero] using hR)
      (by simpa only [Prod.snd_zero,abs_zero] using pow_nonneg hF.clock.pos.le 30)
    exact he.central hb (hg t ht) ha hc (hv _ ht₀) hF.clock ht₁ hF.entry.1 hw
      (hν _ ht₁) hl' hN (hβ t ht) hk₂ (hD _ ht)

open Scales FrameChain
open Causal.Observed (speed speed_solenoidal)
open TrialUpdate (Trials)

variable {c c' B₀ b₀ first : ℝ} {hα : 1 < α} {hu : α < 2} {W : ℕ → Schauder.Window}
    {n i : ℕ} {z₀ : Trials W α b₀ first c c'} {y : ℕ → Stage b₀}
    {F₀ : Frame (Scales.T b₀) M}

theorem Approximation.local
    (h : Approximation F₀ (speed hα hu.le B₀ (T_pos b₀) n z₀ i)
      w α a S (L b₀ i) (Q b₀ i) R f N s ν b g)
    (hF : FrameBounds F₀ (y i).F a (L b₀ i) (Q b₀ i) J f K s ν)
    (hr : Range K (L b₀ i) (Q b₀ i) (Q b₀ (i+1)) (Scales.T b₀))
    (hb : OldField.Shear A b) (hB : 0 ≤ B)
    (hg : ∀ t ∈ Icc a S, Uniform B (g t)) (hc : Control α C)
    (hs : S ≤ Scales.T b₀) (hN : 0 ≤ N) (hR : L b₀ i ^ 6 ≤ R)
    (hk₀ : 4*C*A ≤ K) (hk₁ : 1+4*N ≤ K) (hk₂ : N+C*(A+B) ≤ K/8) :
    Local hα hu B₀ S K n z₀ i F₀ w a f s ν := by
  refine ⟨?_,_,h.drift hF hb hB hg hα hc hs hN hk₂ hR⟩
  intro t ht x hx
  rw [centre,mem_preimage,mem_closedBall_zero_iff] at hx
  have hl : 1 ≤ L b₀ i := by linarith only [hr.large]
  have hp := (one_le_pow₀ hl (n := 201)).trans hr.room
  have h₀ : 1/4 ≤ R :=
    (show 1/4 ≤ (1:ℝ) by norm_num).trans ((one_le_pow₀ hl).trans hR)
  have ht₀ : t ∈ Icc 0 (Scales.T b₀) := ⟨ht.1.le,ht.2.le.trans ((min_le_right _ _).trans hs)⟩
  exact h.early hF hb hα hc (speed_solenoidal hα hu B₀ (T_pos b₀) n z₀ i ht₀) ht hs hp
    hN hk₀ hk₁ ((norm_fst_le _).trans (hx.trans h₀)) ((norm_snd_le _).trans hx)

end GsqgSingular.OldFlow
end

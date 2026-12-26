/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldTransition
public import GsqgSingular.OldFieldAccuracy
public import GsqgSingular.EarlyProfileSupport

@[expose] public section

/-!
# From the three physical profile regimes to the row comparison

The early transport uses the margins and the energy estimate for the
difference from the background. The two graph regimes use only the
displacement on the central box. Values outside that box need no
Fourier representation.
-/

noncomputable section
open Set Real Filter
namespace GsqgSingular.OldField
open GraphLevel FirstProfile StripTimes Scales
open GraphKernel (firstWave)

variable {α e d s A B E J K f l r t T q₀ G c S : ℝ} {φ lam : ℝ → ℝ}
    {P F : Field} {W : Path} {u : ℝ → ℂ} {Z : Event → ℝ} {I : Set ℝ}

theorem freeze_slice (p lam : ℝ → ℝ) (Z : Event → ℝ) (s : ℝ) :
    slice (GraphLevel.W p lam Z) s = slice (GraphLevel.W p (fun _ => lam s) Z) s := by
  funext z
  rw [graph_eq,graph_eq]

theorem slice_input (hp : Band.Bump e φ) (h : Admissible e I (signedDensity φ) Z)
    (hi : UniqueDiffOn ℝ I) (hs : s ∈ I) (lam : ℝ → ℝ) :
    let W₀ := slice (GraphLevel.W (signedDensity φ) lam Z) s
    Measurable W₀ ∧ ∀ z, W₀ z ∈ Icc 0 1 := by
  intro W₀
  refine ⟨?_,(graph_flat h (normalized hp h.narrow) hs lam 1).1⟩
  unfold W₀
  rw [freeze_slice]
  exact (slice_smooth (h.W_smooth hi 0 contDiffOn_const (signedDensity_smooth hp)
    (by simpa using h.smooth)) hs).continuous.measurable

theorem transport_input (h : EarlyProfile.Admissible S W) (ht : t ∈ Icc 0 S) :
    Measurable (W t) ∧ ∀ z, W t z ∈ Icc 0 1 := by
  let τ : Icc 0 S := ⟨t,ht⟩
  exact ⟨(h.continuous.comp ((continuous_const (y := τ)).prodMk continuous_id)).measurable,
    h.range t ht⟩

theorem test_transport (hm : EarlyProfile.Margins P) (hb : GlobalEnergy.SupBound 1 2 (P-F) J)
    (hs : ∀ z ∈ GlobalEnergy.box d, |F z - strip φ z| ≤ K)
    (h : J+K ≤ (q₀⁻¹)^510) (u : ℝ → ℂ) (e f : ℝ) :
    ∃ E ∈ Icc 0 ((q₀⁻¹)^510), Tested e φ u f 0 E P d := by
  refine ⟨_,⟨by positivity,le_rfl⟩,Or.inl ⟨rfl,fun z _ hz => hm.1 z (by linarith),?_⟩⟩
  intro z hz
  have hh : |P z-F z| ≤ J := hb [] (by decide) z
  exact (abs_sub_le _ _ _).trans ((add_le_add hh (hs z hz)).trans h)

theorem test_before (hp : Band.Bump e φ) (h : Admissible e I (signedDensity φ) Z)
    (hs : s ∈ I) (hd : 1/2 ≤ d) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hb : ∀ y, |signedDensity φ y| ≤ B)
    (hW : EqOn P (slice (GraphLevel.W (signedDensity φ) lam Z) s) (GlobalEnergy.box d))
    (hz : ∀ X : ℝ, |X| ≤ d → ∀ y ∈ bands e, |Z ((s,lam s*X),y)| ≤ E)
    (hcost : 2*B*E ≤ (q₀⁻¹)^510) (u : ℝ → ℂ) (f : ℝ) :
    ∃ E ∈ Icc 0 ((q₀⁻¹)^510), Tested e φ u f 0 E P d := by
  refine ⟨2*B*E,⟨by positivity,hcost⟩,Or.inl ⟨rfl,?_,?_⟩⟩
  · intro z hx hy
    have hm : z ∈ GlobalEnergy.box d := by
      rw [← test_box,mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
      exact max_le hx (hy.trans hd)
    exact (hW hm).trans ((graph_flat h (normalized hp h.narrow) hs lam d).2 z hx hy)
  intro z hz'
  rw [hW hz',graph_eq,strip,← zero_column hp h.narrow]
  have hx : |z.1| ≤ d := abs_le.mpr ⟨hz'.1.1,hz'.2.1⟩
  exact column_small (u := fun y => Z ((s,lam s*z.1),y)) h.integrable hB hE hb
    (fun _ hy => hz z.1 hx _ (supported h hy)) (h.integrable_levels hs _ _)

theorem test_late (h : Admissible e I (signedDensity φ) Z) (hs : s ∈ I)
    (hW : EqOn P (slice (GraphLevel.W (signedDensity φ) lam Z) s) (GlobalEnergy.box d))
    (hz : ∀ X : ℝ, |X| ≤ d → ∀ y ∈ bands e,
      |Z ((s,lam s*X),y) - r*firstWave u (lam s*X,y)| ≤ E) :
    Tested e φ u (lam s) r E P d := by
  rw [freeze_slice] at hW
  exact Or.inr ⟨I,s,Z,hs,h,hW,hz⟩

theorem late_input (h : Admissible e I (signedDensity φ) Z) (hs : s ∈ I)
    (hW : EqOn P (slice (GraphLevel.W (signedDensity φ) lam Z) s) (GlobalEnergy.box d))
    (hE : 0 ≤ E) (hc : E ≤ (l⁻¹)^40*r+(q₀⁻¹)^510)
    (hf : |lam s-f| ≤ K*(l⁻¹)^30)
    (hz : ∀ X : ℝ, |X| ≤ d → ∀ y ∈ bands e,
      |Z ((s,lam s*X),y) - r*firstWave u (lam s*X,y)| ≤ E) :
    ∃ ξ E, 0 ≤ E ∧ E ≤ (l⁻¹)^40*r+(q₀⁻¹)^510 ∧ |ξ-f| ≤ K*(l⁻¹)^30 ∧
      Tested e φ u ξ r E P d :=
  ⟨lam s,E,hE,hc,hf,test_late h hs hW hz⟩

theorem terminal_input (ha : 1 < α) (hu : α < 2) (hA : 0 ≤ A)
    (hB : B = 10*(A+100)) (hc : 0 < c) (hG : 0 < G) (D : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ i : ℕ,
      let l := L b (i+1)
      let q₀ := Q b (i+1)
      ∀ {e s₀ S f H s r d : ℝ} {φ lam Y : ℝ → ℝ} {u : ℝ → ℂ}
        {P : Field} {I : Set ℝ} {Z : Event → ℝ},
        Admissible e I (signedDensity φ) Z → s ∈ I → s ∈ Icc (-2*S) 0 →
        TimeChange.Evolution s₀ q₀ S f H lam Y → 0 ≤ r →
        EqOn P (slice (GraphLevel.W (signedDensity φ) lam Z) s) (GlobalEnergy.box d) →
        (∀ X : ℝ, |X| ≤ d → ∀ y ∈ bands e,
          |Z ((s,lam s*X),y) - r*firstWave u (lam s*X,y)| ≤ packetCost α A B c G D (L b i) r) →
        ∃ ξ E, 0 ≤ E ∧ E ≤ (l⁻¹)^40*r+(q₀⁻¹)^510 ∧ |ξ-f| ≤ 1*(l⁻¹)^30 ∧
          Tested e φ u ξ r E P d := by
  filter_upwards [eventually_packet ha hu hA hB hc hG D] with b hb
  intro i l q₀ e s₀ S f H s r d φ lam Y u P I Z h hs hs' he hr hW hz
  have hp : 0 ≤ (l⁻¹)^40*r+(q₀⁻¹)^510 := by positivity
  apply late_input h hs hW hp le_rfl
  · rw [one_mul]
    exact (late_frequency he hs').trans (hb i).1
  intro X hX y hy
  exact (hz X hX y hy).trans ((hb i).2 _ hr)

end GsqgSingular.OldField
end

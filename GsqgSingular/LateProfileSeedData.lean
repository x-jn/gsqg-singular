/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileRegular
public import GsqgSingular.LateProfileSeedPrice
public import GsqgSingular.LateProfilePacket
public import GsqgSingular.CarrierStripPacket
public import GsqgSingular.CarrierStripLocalTrace
public import GsqgSingular.LateProfileHarmonic
public import GsqgSingular.LateLipschitzSeed

@[expose] public section

/-!
# Physical estimates for the actual initial row

At the center we compare the full synthesized row directly with the
unlocalized linear solution plus the localized displacement. This
retains the quadratic power in the carrier price.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2500000
set_option maxRecDepth 7500
open Set Filter
open scoped ContDiff ENNReal
namespace GsqgSingular.LateProfile.Lattice
open Horizontal Horizontal.Capped LateGraph
open GraphLevel.Estimates (Bounded domain rescale)
open StripTimes PacketBudget
open Carrier Carrier.Lift
open Carrier.Lift.Allowance (Evaluates)
open Carrier.Principal (ell InTime)
open PreparedYoung.Packet (win dx initial series derivativePart)

variable {P : Moving} {G : Grid} {K Δ e B c t a w₀ α μ R H d M Ω : ℝ} {p m i : ℕ}
    {f : ℝ → ℂ} {φ σ : ℝ → ℝ} {Z : Coeff}
    {u v : P.Paths G K (VerticalJet.domain e) m}
    {X U : ℕ → P.Paths G K (VerticalJet.domain e) m}
    {D : coefficientData}

theorem seed_surface (hK : 0 ≤ K) (hb : CutBound G Δ 0 m K P.base B c)
    (s : Solution α e w₀ μ φ f p Z) (h : Region α e w₀ φ) (hω : 0 < w₀) (hμ : 0 < μ)
    (hs : σ t ∈ Icc P.a 0) (u v : P.Paths G K (VerticalJet.domain e) m)
    (hX : Evaluates p ⟨σ t,hs⟩ X Z (P.r (σ t)))
    (hU : Evaluates p ⟨σ t,hs⟩ U (prim α e w₀ μ φ p Z) (P.r (σ t))) (a : ℝ) :
    let b := P.admissible hK
    let r := P.r (σ t)
    let F := win b Δ u + dx b Δ v
    let T := localizedDerivative p (prim α e w₀ μ φ p Z) (eta G Δ 0) r
    EqOn (rescale (sheet σ (initial b Δ p u v X U)) t a)
      (fun z : Point => (field F ⟨σ t,hs⟩ + T) (a*z.1,z.2)) (domain e) := by
  intro b r F T z hz
  have hy : z.2 ∈ VerticalJet.domain e := by
    rw [← bands_eq_domain]
    exact hz.2
  unfold rescale
  rw [sheet_eq _ hs,initial,add_assoc (win _ _ _ + _),field_add]
  exact congrArg (fun q => field F ⟨σ t,hs⟩ (a*z.1,z.2) + q)
    ((atom_field (series b Δ p X + derivativePart b Δ p U)
      ⟨σ t,hs⟩ (a*z.1) ⟨z.2,hy⟩).trans (Allowance.packet_derivative hK hb s h
        hω hμ hX hU (a*z.1) ⟨z.2,hy⟩))

theorem seed_core (hK : 0 ≤ K) (hb : CutBound G Δ 0 m K P.base B c)
    (hΔ : 0 < Δ) (hs : σ t ∈ Icc P.a 0)
    (u v : P.Paths G K (VerticalJet.domain e) m)
    (hX : Evaluates p ⟨σ t,hs⟩ X Z (P.r (σ t)))
    (U : ℕ → P.Paths G K (VerticalJet.domain e) m)
    (a : ℝ) (z : Point) (hz : z ∈ domain e) (hx : |a*z.1| ≤ Δ/8) :
    let b := P.admissible hK
    rescale (sheet σ (initial b Δ p u v X U)) t a z =
      field u ⟨σ t,hs⟩ (a*z.1,z.2) +
        traceValue 2 p 0 Z (eta G Δ 0) (P.r (σ t)) (a*z.1,z.2) := by
  intro b
  have hy : z.2 ∈ VerticalJet.domain e := by
    rw [← bands_eq_domain]
    exact hz.2
  let y : VerticalJet.domain e := ⟨z.2,hy⟩
  have h₁ := (PreparedYoung.local_eta hΔ hb.fits hx).eq_of_nhds
  have h₂ := Allowance.packet_series hK hb hX (a*z.1) y
  rw [PreparedYoung.Packet.eval_series _ hb] at h₂
  simp only [h₁,Complex.ofReal_one,one_pow,one_mul] at h₂
  unfold rescale
  rw [sheet_eq _ hs,atom_field _ _ _ ⟨z.2,hy⟩,atom_field u _ _ ⟨z.2,hy⟩,
    PreparedYoung.Packet.center b hb hΔ hx,Complex.add_re]
  exact congrArg (fun q => (YoungStrip.eval G (ENNReal.ofReal K) P.W m
    (a*z.1) ⟨σ t,hs⟩ y u).re + q) h₂

theorem central_room (ha : 1 < α) (H : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ a : ℝ, |a| ≤ H →
      |a| * centerSpan α l < radius α 30 l / 8 := by
  filter_upwards [radius_gap ha (by norm_num : (0:ℝ) < 20)
    (by norm_num : (20:ℝ) < 30) (by norm_num : (0:ℝ) < 1/8) 1,
    radius_gap ha (by norm_num : (0:ℝ) < 25)
      (by norm_num : (25:ℝ) < 30) (by norm_num : (0:ℝ) < 1/8) 1,
    tendsto_q.eventually_gt_atTop (2*H)] with l h h' hq
  intro a ha'
  rw [Real.rpow_one] at h h'
  unfold centerSpan
  rcases le_total (2*radius α 20 l) (radius α 25 l) with hr|hr
  · rw [max_eq_right hr]
    linarith only [h',mul_lt_mul_of_pos_right
      (show |a| < q l by linarith only [hq,ha',abs_nonneg a]) (radius_pos α 25 l)]
  · rw [max_eq_left hr]
    linarith only [h,mul_lt_mul_of_pos_right (show 2*|a| < q l by linarith only [hq,ha'])
      (radius_pos α 20 l)]

theorem physical_seed
    (ha : 1 < α) (hu : α < 2) (hφ : Band.Bump e φ) (he : 0 < e) (he' : e ≤ 1/10)
    (hH : 1 ≤ H) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hd : ∀ j, ∀ z ∈ pairs p, 0 ≤ D j z) (_hm : 1 ≤ m) (Ω : ℝ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ {d : ℝ}, 0 < d → ∀ i b : ℕ,
    ∀ᶠ l : ℝ in atTop, ∀ {G : Grid} {P : Moving} {K c w₀ a t : ℝ}
      {σ : ℝ → ℝ} {Z : Coeff} {f : ℝ → ℂ}
      {X U : ℕ → P.Paths G K (VerticalJet.domain e) m}
      {u : VerticalJet.Jet (VerticalJet.domain e) m}
      {V : C(P.Time,VerticalJet.Jet (VerticalJet.domain e) m)}
      (hK : 0 ≤ K),
      let Δ := radius α 30 l
      let L := nextScale l
      let μ := L ^ (-40:ℝ)
      let F := ell G (ENNReal.ofReal K) P.W he he' V
      let A := Principal.primitive G (ENNReal.ofReal K) P.W he he' V
      let Y := initial (P.admissible hK) Δ p F A X U
      P.Q = q l → P.r₀ = start l → d*L ≤ P.h*P.S → P.f ≤ H →
      CutBound G Δ 0 m K P.base B c → Primitive.radius Δ 0 < G.period/2 →
      Solution α e w₀ μ φ f p Z → Region α e w₀ φ → Resolves α e w₀ μ φ →
      0 < w₀ → w₀ ≤ Ω → Entries p e μ Z D →
      InTime P i u V → value 0 u = Z 1 1 → ‖u‖ ≤ M →
      ∀ hs : σ t ∈ Icc P.a 0,
      Evaluates p ⟨σ t,hs⟩ X Z (P.r (σ t)) →
      Evaluates p ⟨σ t,hs⟩ U (prim α e w₀ μ φ p Z) (P.r (σ t)) →
      |a| ≤ q l^b → (-P.S ≤ σ t → |a| ≤ H) →
      SeedBounds e l L₀ (centerSpan α l) m P ⟨σ t,hs⟩
        (rescale (sheet σ Y) t a) (principal a (P.r (σ t)) f) := by
  obtain ⟨T,hT,htrace⟩ := local_trace α Ω hφ m hd
  let C₁ := LateLipschitz.seedPrice m H B
  let C := T + C₁*(1+M) + harmonicPrice m H
  have h₁ : 0 ≤ C₁ := LateLipschitz.seedPrice_nonneg m H hB
  have h₂ := mul_nonneg h₁ (show 0 ≤ 1+M by positivity)
  have hh := harmonicPrice_pos m H
  have hc : 0 < C := by unfold C; linarith only [hT,h₂,hh]
  have hct : T ≤ C := by unfold C; linarith only [h₂,hh]
  have hc₀ : C₁*(1+M) ≤ C := by unfold C; linarith only [hT,hh]
  have hc₁ : harmonicPrice m H ≤ C := by unfold C; linarith only [hT,h₂]
  refine ⟨seedPrice m C H,seedPrice_one hc.le hH m,?_⟩
  intro d hd' i b
  filter_upwards [seed_bounds hd' hc hH (i+1) b m,central_room ha H,
    tendsto_next.eventually_ge_atTop 1,tendsto_q.eventually_ge_atTop C₁,
    radius_large (zero_lt_one.trans ha) hu (by norm_num : (1:ℝ) ≤ 30)
      zero_lt_one 0] with l hprice hroom hL hq hΔ
  rw [Real.rpow_zero,one_mul] at hΔ
  intro G P K c w₀ a t σ Z f X U u V hK Δ L μ F A Y hQ hr hS hf hb hP
    s h hres hω hΩ hsize hv hmatch hu' hs hX hU ha' ha''
  let τ : P.Time := ⟨σ t,hs⟩
  have h₀ : 0 < μ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _
  have h₃ : 0 < Δ := zero_lt_one.trans_le hΔ
  have h₄ := P.r_pos (σ t)
  have h₅ : P.r (σ t) ≤ start l := by
    rw [← hr]
    exact (P.r_mono hs.2).trans (by simp [Moving.r,Propagator.amplitude])
  obtain ⟨hT₀,hT₁⟩ := htrace G Δ hΔ hP (L := L) s h hres hω hΩ hL hsize h₄.le h₅
  obtain ⟨hI,hJ⟩ := LateLipschitz.seed_mass P he he' G hK hb hB hΔ hv hf hu'
    ((q_ge_one l).trans_eq hQ.symm) (hq.trans_eq hQ.symm)
  rw [hQ] at hI
  have hP₀ : 0 ≤ L := zero_le_one.trans hL
  have hT' (j : ℕ) : T * L^j * (P.r (σ t))^2 ≤ C * L^j * (P.r (σ t))^2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hct (by positivity)) (sq_nonneg _)
  refine hprice (s := τ) (Δ := Δ/8) (F := fun z => field F τ (a*z.1,z.2))
    he he' hr hS ha' ha'' hI (hJ.trans hc₀) (hT₁.enlarge (hT' 40))
    (seed_surface hK hb s h hω h₀ hs F A hX hU a)
    (fun ht => hroom a (ha'' ht)) ?_ (hT₀.enlarge (hT' 2))
    (seed_core hK hb h₃ hs F A hX U a)
  intro ht
  apply (harmonic_error hv he he' G K (Principal.seed_value s hmatch)
    (ha'' ht) τ ⟨ht,hs.2⟩).enlarge
  rw [hQ]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc₁
    (Real.rpow_pos_of_pos (q_pos _) _).le) h₄.le

end GsqgSingular.LateProfile.Lattice

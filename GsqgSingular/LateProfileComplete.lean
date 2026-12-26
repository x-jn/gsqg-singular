/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileClock
public import GsqgSingular.LateProfilePacketData
public import GsqgSingular.MovingProfileNarrow
public import GsqgSingular.SlowGraphRate

@[expose] public section

/-!
# One packet with simultaneous space, clock and material estimates

The same finite run supplies all the estimates at the prescribed
scale. The assumptions on the selected source concern the primitive
on the central cell. All estimates concern the physical copy on
the whole plane.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000
open Set Filter MeasureTheory
namespace GsqgSingular.TrialChoice.Responses
open Horizontal Horizontal.Capped Propagator LateGraph
open LateProfile.Lattice
open LateProfile (clockSpeed halfPeriod)
open StripTimes PacketBudget
open EarlyEnergy (FrameData Tuning)
open Band (density)
open GraphLevel (Event bands signedDensity)
open GraphLevel.Estimates (Bounded domain rescale)
open LateIteration (Controlled)

variable {e R c₀ η H lo : ℝ} {φ : ℝ → ℝ} {p : Tuning} {m : ℕ}
    {J : ℕ → ℝ} {w : StripProfile p.α e φ} {σ : Band.Scales (p.α-1) R e}
    [IsProbabilityMeasure (density φ)]

theorem selected_packet (Z : Program w σ c₀ η J) (P₀ : SlowGraph.Profile p.α e m)
    (h14 : 14 ≤ m) (hH : 0 ≤ H) (hlo : 0 < lo) (B hi : ℝ) (hB : 1 ≤ B)
    (hφ : P₀.φ = φ) (htaper : P₀.ρ = PV.Convolution.taper) :
    ∃ C₁ C₂ : ℝ, 1 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ᶠ l : ℝ in atTop,
      ∀ {I : Type} [TopologicalSpace I] {W : Z.Cell l}
        {D : I → Motion (nextScale l) (clockPower p.α)}
        (v : Responses W D) (x : I)
        (f : Column p.α e (D x) H p.C)
        (Bhat : C((clockAt (D x)).Time,ℝ))
        (E₀ E₁ : Column p.α e (D x) H p.C → Column p.α e (D x) H p.C)
        {gain R₀ : ℝ} {k : ℕ}
        (h : SlowGraph.Prepared P₀ p.C H B lo hi R₀ k l)
        (d : FrameData p H lo hi l) (ht : 0 < d.T)
        {X : ℝ → PreparedOld.Input p.α B l}
        (hX : ContinuousOn X (Icc 0 d.T)) (θ : Path),
        let ν := clockSpeed d
        let τ := TimeChange.clock d.T ν
        let T := Icc d.S d.T
        let P := clockAt (D x)
        let N := rounds (mass p.C l)
        let y := v.run x H p.C τ f Bhat E₀ E₁
        let Zb := h.sheet d ht hX
        let Ψb := fun t => PreparedOld.stream p.C H (d.lam t) (X t)
        let δ := radius p.α 20 l
        d.S < d.T → 0 ≤ R₀ → m ≤ k →
        (∀ t ∈ T, Integrable (θ t)) →
        (∀ t ∈ T, PreparedYoung.confined (q l ^ (2:ℝ)) (θ t)) →
        Controlled y.scheme (observation w σ 14) y.row (ballPower p.α 14) gain →
        (∀ j ≤ N, (y.scheme.run y.row j).Reflects ∧ (y.scheme.run y.row j).Derivatives) →
        ∀ hs : MapsTo τ T (Icc P.a 0),
        (∀ t, ∀ ht' : t ∈ T,
          ((D x).stretch p.α (energyOrder p.α) (jetOrder p.α)).lam ⟨τ t,hs ht'⟩ = d.lam t) →
        (∀ t, ∀ ht' : t ∈ T, ExactSource y.scheme y.row τ ν Zb N t ⟨τ t,hs ht'⟩
          (EarlyKernel.Gd p.α δ) (signedDensity φ) (d.lam t) (TimeChange.transverse d.F t)
          (LateProfile.Forcing.stream p.α δ (Ψb t) (θ t)) (Ψb t)) →
        LateProfile.Lattice.Packet e φ d P W.f C₁ C₂ (slicePrice w.bump w.width w.thin)
          X θ (y.graph Zb) Zb hs := by
  let U := tunedRange w σ
  let E := clockPower p.α
  let n₀ := energyOrder p.α
  let n₁ := jetOrder p.α
  have hm := zero_lt_one.trans_le p.mass
  obtain ⟨C,hC,hprice⟩ := selected_price Z p.lower p.upper hm hH
  obtain ⟨Dg,hDg,htime⟩ := selected_clock (p := p) Z P₀ h14 hH hlo B hi
  obtain ⟨n,hn,hn',hwork⟩ := motion_price U E p.α n₀ n₁ 14
  obtain ⟨B₁,hB₁,c,hc,hcells⟩ := motion_cells U p.lower p.upper hH hm E n₀ n₁ 14
  have hρ : 0 < U.lo / 16 := div_pos U.pos (by norm_num)
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have herror := full_defect (k := 10) p.lower p.upper hH hm hB hlo hρ w.bump
    w.width w.thin hn₀ zero_le_one 2 (by decide : 10+1 ≤ 14)
  refine ⟨C,Dg,hC,hDg,?_⟩
  filter_upwards [hprice,htime,hwork,hcells,herror] with l hp hder hw hcell herr
  intro I _ W D v x f Bhat E₀ E₁ gain R₀ k h d ht X hX θ ν τ T P N y Zb Ψb δ
    hS hR hk hθ hθ' hball hd hs hFreq hsource
  obtain ⟨hnv,hv,hl',hχ,hdl⟩ := LateProfile.strip_phase d hS
  have hbounds := LateProfile.strip_motion (b := n₀) (c := n₁) d hS hlo (D x) hs hFreq
  have hU := v.interval x
  have hl (t) (ht' : t ∈ T) := (hbounds t ht').1
  have hFreq₀ (t) (ht' : t ∈ T) : 0 < d.lam t := hlo.trans_le (hl t ht')
  have hFreq₁ (t) (ht' : t ∈ T) : |d.lam t| ≤ q l^n := by
    apply le_trans _ (pow_le_pow_right₀ (q_ge_one _) hn')
    exact (motion_window U (D x) hU p.α n₀ n₁ (hs ht') (d.lam t) (hFreq t ht')).1
  have hν₁ (t) (ht' : t ∈ T) : |ν t| ≤ q l ^ (n:ℝ) := by
    rw [Real.rpow_natCast,abs_of_pos (hnv.pos t ht')]
    exact (hbounds t ht').2.trans (pow_le_pow_right₀ (q_ge_one _) hn)
  have hFreq₂ (t) (ht' : t ∈ T) : |d.lam t| ≤ q l ^ (n:ℝ) := by
    rw [Real.rpow_natCast]
    exact hFreq₁ t ht'
  have hβ : (nextScale l)^(-2*ballPower p.α 14) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos W.large
      (by linarith only [ballPower_ge p.α 14])
  have hy (j : ℕ) (hj : j ≤ N) :
      P.Y (observation w σ 14) (y.scheme.run y.row j).f ≤ (1/2:ℝ)^j :=
    (hball j hj).2.1.trans (mul_le_of_le_one_right (by positivity) hβ)
  let Y := y.scheme.run y.row N
  have hY := (hd N le_rfl).2
  have hi' : T ⊆ Icc 0 d.T := Icc_subset_Icc_left d.time.1
  have hbg (t) (ht' : t ∈ T) := h.sheet_size_at d ht hX h14 hR hk (hi' ht')
  have hslow (t) (ht' : t ∈ T) := h.sheet_bound d ht hX hR hk
    ((by decide : 13 ≤ 14).trans h14) (hi' ht')
  have hodd (t) (ht' : t ∈ T) := h.sheet_odd d ht hX (hi' ht')
  have hb := h.window_admissible d ht hX hS
  rw [hφ] at hb
  have hrate₀ (t) (ht' : t ∈ T) :=
    h.window_rate d ht hX hS hR hk (n := 11) (by omega) ht'
  have heq (t) (ht' : t ∈ T) :
      GraphLevel.GraphEquation T e (EarlyKernel.Gd p.α δ) (signedDensity φ) d.lam Zb t
        (ν t) (TimeChange.transverse d.F t) (Ψb t) := by
    have hh : P₀.physical δ = EarlyKernel.Gd p.α δ := by
      rw [SlowGraph.Profile.physical,htaper]
      rfl
    have hg := h.window_equation d ht hX ht'
    rw [hφ,show P₀.physical (radius p.α 20 l) = EarlyKernel.Gd p.α δ from hh] at hg
    exact hg
  have hfinal (t) (ht' : t ∈ T) :=
    hp v x τ f Bhat E₀ E₁ (b := Zb) (a := d.lam t) (t := t)
      hball hY (hs ht') (hFreq t ht') (hbg t ht')
  have hz' (t) (ht' : t ∈ T) :
      Bounded (domain e) 14 (1/32) (rescale (y.graph Zb) t (d.lam t)) := (hfinal t ht').1.1
  have hL := (one_le_pow₀ (q_ge_one l) : 1 ≤ q l ^ n)
  have hq (t) (ht' : t ∈ T) := And.intro (hFreq₀ t ht') (hFreq₁ t ht')
  obtain ⟨hZ,_,_,hZj⟩ :=
    physical_regularity (n := 13) (k := 11) (u := Y.u) (v := Y.v)
      (lam := d.lam) hS hnv hv hs hL hq w.bump hb hrate₀ (by decide) (by decide : 13 ≤ 14)
      hY.1 (hY.evolves (by decide : 11+1 ≤ 14)).2 (le_refl 1) hz'
  have hP : halfPeriod H l = (grid H l).period/2 := motion_period H l
  obtain ⟨hroom,hcuts⟩ := hcell (D x) hU
  have hΔ := radius_pos p.α 30 l
  have hInit (t) (ht' : t ∈ T) :
      LateProfile.Primitive.Localized ((grid H l).period/2)
        (LateProfile.Primitive.radius (radius p.α 30 l) 0)
        (GraphLevel.slice (sheet τ y.row.u) t) e :=
    seed_localized (cap_nonneg p.C l) (P := P) (σ := τ) (t := t) (hs ht')
      (hcuts 0 (Nat.zero_le _)) hΔ y.lead (truncation p.α) y.tail
  have hη (j : ℕ) (hj : j < N) := hcuts (j+1) hj
  have hOverlap := overlap y.scheme y.row (b := Zb) hΔ hroom hs hInit hη
  have hfit := (LateProfile.Primitive.radius_le_edge hΔ _).trans_lt hroom
  have hrate (j : ℕ) (_ : j < N) :=
    ((v.solver x).picked (by decide) Z.profile (cap_nonneg p.C l)
      (y.scheme.run y.row j).f).temporal
  have h₀ : P.r₀ ≤ 1 :=
    (div_le_one (pow_pos (D x).positive 78)).mpr (one_le_pow₀ (D x).large)
  have hD := herr (a := d.S) (T := d.T) (ν := ν) (lam := d.lam)
    (χ := TimeChange.longitudinal d.F) (β := TimeChange.transverse d.F) (b := Zb)
    (O := X) (θ := θ) (observation w σ 14) y.scheme y.row hP.le hS
    hnv hv hν₁ hFreq₂ hl hl' hdl hθ hθ' hZ hb
    (fun t ht' => ⟨(hZj t ht').1,(hZj t ht').2.1.truncate (by decide)⟩)
    (fun t ht' => ⟨h.sheet_thin d ht hX _,(hslow t ht').truncate (by decide)⟩)
    heq hs hFreq (motion_base U (D x) hU p.α n₀ n₁).1 h₀ (hw (D x) hU)
    hInit hη (fun j hj => (hd j hj).2) hrate hy hsource
  unfold LateProfile.Lattice.Packet
  rw [hP]
  refine ⟨LateProfile.Plane.admissible hOverlap hfit hZ hb,?_,?_,?_,?_,hD⟩
  · intro t ht'
    exact LateProfile.Plane.odd _ (graph_odd y.scheme y.row τ (N := N) (b := Zb)
      (t := t) (hs ht') (hd N le_rfl).1.1 (hodd t ht')) (hodd t ht')
  · exact fun t ht' => (hfinal t ht').2 hOverlap hfit ht'
  · exact hder v x f Bhat E₀ E₁ h d ht hX hS hR hk hnv hv hball hY hOverlap hfit hs hFreq
  · exact (regular_pair w.bump w.width w.thin).choose_spec.2 (lam := d.lam) Y
      hS hnv hv hs hL hq hl' hχ hdl hb (fun t _ => h.sheet_thin d ht hX t)
      hodd hslow hrate₀ (hd N le_rfl).1.1 hY hz' hOverlap hfit

end GsqgSingular.TrialChoice.Responses

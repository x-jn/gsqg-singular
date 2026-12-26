/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileStage
public import GsqgSingular.LateProfilePhysical
public import GsqgSingular.MovingProfileLateInput

@[expose] public section

/-!
# Physical late packet for the actual trial row

The clock, the final graph, the primitive, the old and younger
potentials and the projection are those of a single selected run.
Only the forcing identity and the already prepared background are
read on the closed physical interval.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 4000000
set_option maxRecDepth 11000
open Set Filter MeasureTheory
open scoped ENNReal ContDiff
namespace GsqgSingular.TrialChoice.Responses
open Horizontal Horizontal.Capped Propagator LateGraph
open LateProfile.Lattice
open LateProfile (halfPeriod)
open StripTimes PacketBudget
open Band (density)
open GraphLevel (Event signedDensity bands)
open GraphLevel.Estimates (Bounded domain rescale)
open LateIteration (Controlled)
open TimeChange (longitudinal transverse)
open Scales (L T eventually_all_L)
open EarlyEnergy (Parameters)
open MovingProfile (LateInput graphJets)

variable {a : Parameters} {e R c η C₀ κ K : ℝ} {φ : ℝ → ℝ}
    {J : ℕ → ℝ} {w : StripProfile a.α e φ} {σ : Band.Scales (a.α-1) R e}
    [IsProbabilityMeasure (density φ)]

theorem late_input (Z : Program w σ a.c η J)
    (hκ : κ ≤ η) (hK : J 1 ≤ K) (hc : a.c = TrialUpdate.packetRate a.α c)
    (hC₀ : 1 ≤ C₀) :
    ∃ Dg : ℝ, 1 ≤ Dg ∧ ∀ᶠ b : ℝ in atTop,
      ∀ {i : ℕ} {X : Type} [TopologicalSpace X] {W : Z.Cell (L b i)}
        {D : X → Motion (nextScale (L b i)) (clockPower a.α)}
        (v : Responses W D) (x : X) (p : FrameChain.Stage b)
        (F : Column a.α e (D x) a.H a.C) (Bh : C((clockAt (D x)).Time,ℝ))
        (E₀ E₁ : Column a.α e (D x) a.H a.C → Column a.α e (D x) a.H a.C)
        {f cut gain Bt : ℝ} (O : ℝ → PreparedOld.Input a.α C₀ (L b i))
        (θ : Path) (Zb : Event → ℝ),
        let l := L b i
        let I := Icc cut (T b)
        let ν := p.speed a.α i
        let τ := TimeChange.clock (T b) ν
        let lam := TimeChange.freq f (T b) p.F.g
        let P := clockAt (D x)
        let y := v.run x a.H a.C τ F Bh E₀ E₁
        let N := rounds (mass a.C l)
        let d := radius a.α 20 l
        let Ψb := fun t => PreparedOld.stream a.C a.H (lam t) (O t)
        f = W.l → cut < T b → TimeChange.Change cut (T b) ν → ContinuousOn ν I →
        (∀ t ∈ I, ν t ≤ q l ^ (3:ℕ)) →
        (∀ t ∈ I, a.lo ≤ lam t) → ContDiffOn ℝ 1 lam I →
        (∀ t ∈ I, HasDerivWithinAt lam (-2*longitudinal p.F t*lam t) I t) →
        (∀ t ∈ I, Integrable (θ t)) →
        (∀ t ∈ I, PreparedYoung.confined (q l ^ (2:ℝ)) (θ t)) →
        GraphLevel.Admissible e I (signedDensity φ) Zb →
        (∀ t ∈ I, ∀ x, ∀ z ∈ bands e, Zb ((t,-x),-z) = -Zb ((t,x),z)) →
        graphJets e 1 Bt cut (T b) lam Zb →
        (∀ t ∈ I, Bounded (domain e) 14 (2^14*epsilon l^3) (rescale Zb t (lam t))) →
        (∀ t ∈ I, GraphLevel.GraphEquation I e (EarlyKernel.Gd a.α d) (signedDensity φ)
          lam Zb t (ν t) (transverse p.F t) (Ψb t)) →
        ∀ hs : MapsTo τ I (Icc P.a 0),
        (∀ t, ∀ ht : t ∈ I,
          ((D x).stretch a.α (energyOrder a.α) (jetOrder a.α)).lam ⟨τ t,hs ht⟩ = lam t) →
        Controlled y.scheme (observation w σ 14) y.row (ballPower a.α 14) gain →
        (∀ j ≤ N, (y.scheme.run y.row j).Reflects ∧ (y.scheme.run y.row j).Derivatives) →
        (∀ t, ∀ ht : t ∈ I, ExactSource y.scheme y.row τ ν Zb N t ⟨τ t,hs ht⟩
          (EarlyKernel.Gd a.α d) (signedDensity φ) (lam t) (transverse p.F t)
          (LateProfile.Forcing.stream a.α d (Ψb t) (θ t)) (Ψb t)) →
        LateInput a e κ K C₀ c Dg 1 f cut φ i p O θ (y.graph Zb) Zb := by
  let U := tunedRange w σ
  let E := clockPower a.α
  let n₀ := energyOrder a.α
  let n₁ := jetOrder a.α
  have hm := zero_lt_one.trans_le a.mass
  have hh := zero_le_one.trans a.strain
  obtain ⟨C,hC,hprice⟩ := selected_price Z a.lower a.upper hm hh
  obtain ⟨n,hn,hn',hwork⟩ := motion_price U E a.α n₀ n₁ 14
  obtain ⟨B,hB,δ,hδ,hcells⟩ := motion_cells U a.lower a.upper hh hm E n₀ n₁ 14
  have hρ : 0 < U.lo / 16 := div_pos U.pos (by norm_num)
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have herror := full_defect (k := 10) a.lower a.upper hh hm hC₀ a.positive hρ w.bump
    w.width w.thin hn₀ (by positivity : (0:ℝ) ≤ 2^14) 2 (by decide : 10+1 ≤ 14)
  refine ⟨graphPrice C 14,graphPrice_one (zero_le_one.trans hC) _,?_⟩
  filter_upwards [eventually_all_L hprice,eventually_all_L hwork,
    eventually_all_L hcells,eventually_all_L herror] with b hp hw hcell herr
  intro i X _ W D v x p F Bh E₀ E₁ f cut gain Bt O θ Zb
    l I ν τ lam P y N d Ψb hf haT htime hv hν hl hl' hdl hθ hθ' hb ho hbj
    hbg heq hs hFreq hball hd hsource
  have hU := v.interval x
  have hscale := v.freq x
  have hfreq : (D x).f = f := hscale.trans hf.symm
  have hFreq₀ (t : ℝ) (ht : t ∈ I) : 0 < lam t := a.positive.trans_le (hl t ht)
  have hFreq₁ (t : ℝ) (ht : t ∈ I) : |lam t| ≤ q l^n := by
    apply le_trans _ (pow_le_pow_right₀ (q_ge_one _) hn')
    exact (motion_window U (D x) hU a.α n₀ n₁ (hs ht) (lam t) (hFreq t ht)).1
  have hν₁ (t : ℝ) (ht : t ∈ I) : |ν t| ≤ q l ^ (n:ℝ) := by
    rw [Real.rpow_natCast,abs_of_pos (htime.pos t ht)]
    exact (hν t ht).trans (pow_le_pow_right₀ (q_ge_one _) hn)
  have hFreq₂ (t : ℝ) (ht : t ∈ I) : |lam t| ≤ q l ^ (n:ℝ) := by
    rw [Real.rpow_natCast]
    exact hFreq₁ t ht
  have hβ : (nextScale l)^(-2*ballPower a.α 14) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos W.large
      (by linarith only [ballPower_ge a.α 14])
  have hy (j : ℕ) (hj : j ≤ N) :
      P.Y (observation w σ 14) (y.scheme.run y.row j).f ≤ (1/2:ℝ)^j :=
    (hball j hj).2.1.trans (mul_le_of_le_one_right (by positivity) hβ)
  let Y := y.scheme.run y.row N
  have hY := (hd N le_rfl).2
  have hfinal (t : ℝ) (ht : t ∈ I) :=
    (hp i v x τ F Bh E₀ E₁ (b := Zb) (a := lam t) (t := t)
      hball hY (hs ht) (hFreq t ht) (hbg t ht)).1
  have hz' (t : ℝ) (ht : t ∈ I) :
      Bounded (domain e) 14 (1/32) (rescale (y.graph Zb) t (lam t)) := (hfinal t ht).1
  obtain ⟨hZ,B₁,hB₁,hZj⟩ := physical_regularity (n := 9) (k := 7) (u := Y.u) (v := Y.v)
    (lam := lam) haT htime hv hs (one_le_pow₀ (q_ge_one l) : 1 ≤ q l ^ n)
    (fun t ht => ⟨hFreq₀ t ht,hFreq₁ t ht⟩) w.bump hb
    (fun t ht => (hbj t ht).2.2) (by decide) (by decide : 9 ≤ 14) hY.1
    (hY.evolves (by decide : 7+1 ≤ 14)).2 le_rfl hz'
  have hS : P.S = FirstScale.duration (TrialUpdate.packetRate a.α c) f (nextScale l) := by
    change FirstScale.duration (D x).c₀ (D x).f (nextScale l) = _
    rw [v.rate_eq,hc,hfreq]
  have hr (t : ℝ) : P.r t = MovingProfile.amplitude l f t := by
    rw [← hfreq]
    exact motion_amplitude (D x) a.α n₀ n₁ t
  have hodd (t : ℝ) (ht : t ∈ I) :=
    graph_odd y.scheme y.row τ (N := N) (b := Zb) (t := t) (hs ht)
      (hd N le_rfl).1.1 (ho t ht)
  obtain ⟨hNorm,hLocal⟩ := physical_shape (α := a.α) (U := W.f) (e := e)
    (P := P) (D := C) (Z := y.graph Zb) (m := 14)
    (by decide) le_rfl le_rfl hs hS hr hFreq₀ hodd hfinal
  have hP : halfPeriod a.H l = (grid a.H l).period/2 := motion_period a.H l
  obtain ⟨hroom,hcuts⟩ := hcell i (D x) hU
  have hΔ := radius_pos a.α 30 l
  have hInit (t : ℝ) (ht : t ∈ I) :
      LateProfile.Primitive.Localized ((grid a.H l).period/2)
        (LateProfile.Primitive.radius (radius a.α 30 l) 0)
        (GraphLevel.slice (sheet τ y.row.u) t) e :=
    seed_localized (cap_nonneg a.C l) (P := P) (σ := τ) (t := t) (hs ht)
      (hcuts 0 (Nat.zero_le _)) hΔ y.lead (truncation a.α) y.tail
  have hη (j : ℕ) (hj : j < N) := hcuts (j+1) hj
  have hOverlap := overlap y.scheme y.row (b := Zb) hΔ hroom hs hInit hη
  have hrate (j : ℕ) (_ : j < N) :=
    ((v.solver x).picked (by decide) Z.profile (cap_nonneg a.C l)
      (y.scheme.run y.row j).f).temporal
  have h₀ : P.r₀ ≤ 1 :=
    (div_le_one (pow_pos (D x).positive 78)).mpr (one_le_pow₀ (D x).large)
  have heb : epsilon l ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (Real.rpow_nonneg (zero_le_one.trans W.large) _))
  have hbg' : (2:ℝ)^14 * epsilon l^3 ≤ 2^14 :=
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ (epsilon_pos _).le heb)
  have hD := herr i (a := cut) (T := T b) (ν := ν) (lam := lam)
    (χ := longitudinal p.F) (β := transverse p.F) (b := Zb)
    (O := O) (θ := θ) (observation w σ 14) y.scheme y.row hP.le haT
    htime hv hν₁ hFreq₂ hl hl' hdl hθ hθ' hZ hb
    (fun t ht => ⟨(hZj t ht).1,((hz' t ht).truncate (by decide)).enlarge (by norm_num)⟩)
    (fun t ht => ⟨(hbj t ht).1,((hbg t ht).truncate (by decide)).enlarge hbg'⟩)
    heq hs hFreq
    (motion_base U (D x) hU a.α n₀ n₁).1 h₀ (hw i (D x) hU)
    hInit hη (fun j hj => (hd j hj).2) hrate hy hsource
  obtain ⟨hWave,hJet,hPos⟩ := Z.wave_data W hκ hK
  rw [← hf] at hWave
  refine ⟨_,W.f,B₁,hWave,hJet,hPos,hZ,?_,hNorm,hLocal,hB₁,hZj,?_⟩
  · rw [motion_period]
    exact hOverlap
  · rw [motion_period]
    exact ⟨fun t ht => (hD.1 t ht).of_le (by norm_num),
      fun t ht j hj => hD.2.1 t ht j (hj.trans (by decide : 6 ≤ 10))⟩

end GsqgSingular.TrialChoice.Responses

/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedOldLateFamily
public import GsqgSingular.PreparedOldVertical
public import GsqgSingular.YoungStripLateParity

@[expose] public section

/-!
# A nonconstant old-field substitution with a mean-free test graph

A Fourier pair with an odd label gives the displacement rY at x = 0.
The prepared vertical shear has nonzero vertical stream derivative
there. Thus the nonlinear map takes different values arbitrarily
close to zero. This is a test of the actual lattice composition,
independent of any singularity assertion.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

open Real Set Filter
open scoped ENNReal Topology ContDiff
namespace GsqgSingular.PreparedOld.Late
open Horizontal Horizontal.VerticalJet
open StripTimes (q q_pos epsilon nextScale)
open PacketBudget (boxSize cap)
open PeriodicYoung (target)
open YoungStrip.Late (Family price)

variable {α C₀ C H ε l lo A : ℝ} {m : ℕ}
open LateGraph (Moving)
open LateIteration (Parity)
open YoungStrip (atom atom_value flip)
open YoungStrip.Late (plain)
open scoped ComplexConjugate

theorem test_path (P : Moving) (C H l : ℝ) (m : ℕ) (hε : 0 < ε) (hε' : ε ≤ 1/10) :
    ∃ v : Graph P ε C H l m, ∀ r : ℝ, let u := (r:ℂ) • v
      Parity (-1) u ∧ Capped.coeff u 0 = 0 ∧
        ∀ t (y : domain ε), Capped.field u t (0,y.val) = r*y.val := by
  obtain ⟨z,hz,_⟩ := (domain_iff_unique_jet m hε hε' (fun x => (x:ℂ))).mp
    Complex.ofRealCLM.contDiff.contDiffOn
  let G := PreparedYoung.packetGrid H l
  let K := ENNReal.ofReal (cap C l)
  let w := ContinuousMap.const P.Time z
  let a : ℤ → Graph P ε C H l m := fun j => Capped.place G K P.W j w
  let v := (1/2:ℂ) • (a 1 + a (-1))
  have he (j : ℤ) (x : ℝ) (t : P.Time) (y : domain ε) :
      Form.atPoint P ε C H l m x t y (a j) = Capped.phase G j x * (y.val:ℂ) := by
    rw [Form.atPoint,YoungStrip.eval,ContinuousLinearMap.comp_apply]
    rw [Capped.synth_place,map_smul,smul_eq_mul,coordCLM_apply]
    exact congrArg (_ * ·) (hz y)
  refine ⟨v,?_⟩
  intro r u
  have hh (x : ℝ) (t : P.Time) (y : domain ε) :
      Form.atPoint P ε C H l m x t y u =
        (r:ℂ) * ((1/2:ℂ) * (Capped.phase G 1 x * (y.val:ℂ) +
          Capped.phase G (-1) x * (y.val:ℂ))) := by
    simp only [u,v,map_smul,map_add,smul_eq_mul,he]

  have hreal : Capped.Hermitian u := by
    refine (YoungStrip.Late.hermitian_iff _).mpr fun t y j =>
      YoungStrip.atom_conj u t y (fun x => ?_) j
    change conj (Form.atPoint P ε C H l m x t y u) = Form.atPoint P ε C H l m x t y u
    rw [hh]
    simp only [map_mul,map_div₀,map_add,map_one,map_ofNat,Complex.conj_ofReal,
      ← YoungStrip.phase_conj,neg_neg]
    rw [add_comm]
  have hodd : YoungStrip.Late.Signed (-1) u := by
    refine YoungStrip.Late.signed_of_eval fun t y x => ?_
    change Form.atPoint P ε C H l m (-x) t (flip y) u = -1 * Form.atPoint P ε C H l m x t y u
    have hp : Capped.phase G 1 (-x) = Capped.phase G (-1) x := by
      simpa only [neg_neg] using YoungStrip.phase_flip G (-1) x
    rw [hh,hh,show (flip y).val = -y.val from rfl,Complex.ofReal_neg,hp,
      YoungStrip.phase_flip]
    ring
  refine ⟨⟨hreal,fun j t y => ?_⟩,?_,?_⟩
  · have ho := hodd t y j
    rw [atom_value,atom_value] at ho
    exact ho
  · have hc (j : ℤ) (hj : (0:ℤ) ≠ j) : Capped.coeff (a j) 0 = 0 :=
      (Capped.coeff_place G K P.W j w 0).trans (ite_eq_right hj)
    simp only [u,v,Capped.coeff_smul,Capped.coeff_add]
    rw [hc 1 (by norm_num),hc (-1) (by norm_num),zero_add]
    have hzero (c : ℂ) : c • (0 : C(P.Time,Jet (domain ε) m)) = 0 :=
      ContinuousMap.ext fun _ => smul_zero (A := Jet (domain ε) m) c
    exact (congrArg (fun q : C(P.Time,Jet (domain ε) m) => (r:ℂ) • q)
      (hzero (1/2))).trans (hzero r)
  · intro t y
    have hc := hh 0 t y
    unfold Form.atPoint at hc
    rw [YoungStrip.Late.eval_field hreal] at hc
    apply Complex.ofReal_injective
    have hp (j : ℤ) : Capped.phase G j 0 = 1 := by simp [Capped.phase]
    rw [hc,hp 1,hp (-1),Complex.ofReal_mul]
    ring

variable {P : Moving} {R : Input α C₀ l} {g : Graph P ε C H l m → Graph P ε C H l m}

theorem responds (hε : 0 < ε) (hε' : ε ≤ 1/10)
    (hg : Represents P ε C H l m (fun _ => R) (fun _ => 1) (fun _ => 1) g)
    (hs : ContDiff ℝ ∞ (stream C H 1 R)) (hp : 0 < (speed C H 1 R (0,1)).1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ u, Parity (-1) u ∧ Capped.coeff u 0 = 0 ∧ ‖u‖ ≤ δ ∧
      ‖plain P.W ε C H l m u‖ ≤ 1/32 ∧ g u ≠ g 0 := by
  obtain ⟨v,hv⟩ := test_path P C H l m hε hε'
  let t : P.Time := ⟨P.a,left_mem_Icc.mpr P.interval⟩
  let y : domain ε := ⟨1,Or.inr ⟨by linarith,by linarith⟩⟩
  let u := fun r : ℝ => ((r-1:ℝ):ℂ) • v
  have hu : Continuous u :=
    (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).smul continuous_const
  have hu₀ : u 1 = 0 := by simp [u]
  let M := plain P.W ε C H l m
  have hsmall : ∀ᶠ r in 𝓝 (1:ℝ), ‖u r‖ < δ :=
    hu.norm.continuousAt.eventually (gt_mem_nhds (by simpa [hu₀] using hδ))
  have hfit : ∀ᶠ r in 𝓝 (1:ℝ), ‖M (u r)‖ < 1/32 :=
    (M.continuous.comp hu).norm.continuousAt.eventually (gt_mem_nhds (by norm_num [Function.comp_apply,hu₀]))
  have hbase := hv 0
  dsimp only at hbase
  rw [Complex.ofReal_zero,zero_smul] at hbase
  have hz : ‖M 0‖ ≤ 1/32 := by norm_num
  by_contra h
  have hconst : (fun r => stream C H 1 R (0,r)) =ᶠ[𝓝 1]
      (fun _ => stream C H 1 R (0,1)) := by
    filter_upwards [hsmall,hfit] with r hr hm
    have h₁ : Parity (-1) (u r) := (hv (r-1)).1
    have h₀ : g (u r) = g 0 := by
      by_contra hne
      exact h ⟨_,h₁,(hv (r-1)).2.1,hr.le,hm.le,hne⟩
    have h₂ := hg.difference hm.le hz h₁.1 hbase.1.1 t 0 y
    have h₃ : Capped.field (u r) t (0,y.val) = (r-1)*y.val := (hv (r-1)).2.2 t y
    rw [h₀,sub_self,map_zero,h₃,hbase.2.2 t y] at h₂
    have h₄ : (1:ℝ)+(r-1)*1 = r := by ring
    rw [show y.val = 1 from rfl,zero_div,h₄,zero_mul,add_zero,one_mul] at h₂
    exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h₂.symm)
  have hd := (hasDerivAt_const (1:ℝ) (stream C H 1 R (0,1))).congr_of_eventuallyEq hconst
  have he : pD true (stream C H 1 R) (0,1) = 0 := (hasDerivAt_pD_one hs (0,1)).unique hd
  change 0 < -pD true (stream C H 1 R) (0,1) at hp
  simp [he] at hp

/-- Fixed nondegenerate time interval for testing the substitution.
It is an auxiliary graph weight, not an assertion about the inverse
clock of a trial. -/
def sampleClock : Moving where
  a := -2
  Q := 2
  S := 1
  f := 1
  L := 1
  Γ := 1
  B := 1
  η := 1
  D := 1
  r₀ := 1
  h := 1
  start := by norm_num
  early := by norm_num
  Qpos := by norm_num
  Spos := zero_lt_one
  fpos := zero_lt_one
  large := le_rfl
  energy := le_rfl
  jet := le_rfl
  step := ⟨zero_lt_one,le_rfl⟩
  source := le_rfl
  rpos := zero_lt_one
  growth := zero_le_one

theorem nonconstant (ha : 1 < α) (hu : α < 2) (hε : 0 < ε) (hε' : ε ≤ 1/10)
    (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∃ (R : Input α 1 l)
        (g : Graph sampleClock ε 1 1 l m → Graph sampleClock ε 1 1 l m),
      Represents sampleClock ε 1 1 l m (fun _ => R) (fun _ => 1) (fun _ => 1) g ∧
      Control sampleClock ε 1 1 l m g ∧
      ∀ δ > 0, ∃ u, Parity (-1) u ∧ Capped.coeff u 0 = 0 ∧ ‖u‖ ≤ δ ∧
        ‖plain sampleClock.W ε 1 1 l m u‖ ≤ 1/32 ∧ g u ≠ g 0 := by
  filter_upwards [vertical_test ha hu (C := 1) zero_lt_one,
    platform ha hu (H := 1) zero_le_one (C := 1) zero_lt_one (C₀ := 1) le_rfl
      (lo := 1) zero_lt_one,affordable ha (lo := 1) zero_lt_one 1 0 1 m,
    StripTimes.tendsto_q.eventually_ge_atTop (sampleClock.yCost m),
    StripTimes.tendsto_q.eventually_ge_atTop (sampleClock.jetCost m),eventually_ge_atTop 0]
      with l h₁ p h₂ hy hj hl
  obtain ⟨R,_,hp⟩ := h₁
  let _ : Nonempty sampleClock.Time := ⟨⟨sampleClock.a,left_mem_Icc.mpr sampleClock.interval⟩⟩
  let B := fun _ : sampleClock.Time => R
  let a := fun _ : sampleClock.Time => (1:ℝ)
  have hmin : ∀ t, (1:ℝ) ≤ a t := fun _ => le_rfl
  have hmax : ∀ t, a t ≤ exp ((2*1+1)*l) := fun _ => Real.one_le_exp (by positivity)
  have hb : ∀ t, a t ∈ Icc 0 (q l ^ (0:ℝ)) := fun _ => ⟨zero_le_one,by simp [a]⟩
  have hf : ∀ t, sampleClock.base ≤ a t := fun _ => by norm_num [Moving.base,sampleClock,a]
  have h := p.form (P := sampleClock) (R := B) hmin hmax m hε hε'
    continuous_const continuous_const continuous_const hb hf
  have hΞ := p.2.2.2.2.1
  have hr : Represents sampleClock ε 1 1 l m B a a h.send :=
    fun _ hu hs t x y => h.physical hu hΞ t zero_lt_one x y hs
  rw [pow_one] at h₂
  have hc := p.controlled hmin hmax h (h₂ sampleClock hy hj)
  have hs : ContDiff ℝ ∞ (stream 1 1 1 R) :=
    plane_smooth hΞ (div_pos zero_lt_one (PacketBudget.cells_pos 1 l)) _ _
  exact ⟨R,h.send,hr,hc,fun _ hδ => responds hε hε' hr hs hp hδ⟩

end GsqgSingular.PreparedOld.Late

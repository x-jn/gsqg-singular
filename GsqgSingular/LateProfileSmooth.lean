/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileFixed
public import GsqgSingular.LateProfileContinuation

@[expose] public section

/-!
# The initial graph on the plane

The initial difference has uniform derivatives of every order.
Its continuity in those jets follows from the spatial samples and
one order of interpolation on the two closed label bands.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 145000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1400000
open Set Filter
open scoped Topology
namespace GsqgSingular.LateProfile.Fixed
open EarlyEnergy EarlyEnergy.Stream
open GraphLevel GraphLevel.Estimates
open StripTimes (q q_pos q_ge_one nextScale tendsto_q)
open PacketBudget (rounds mass radius coefficientData)

variable {a : Parameters} {e l Ω : ℝ} {φ : ℝ → ℝ} {p : ℕ}
    {T : coefficientData} {A : ℕ → ℝ}

def difference (z : Trace a e l φ) : Field :=
  slice (Plane.copy (halfPeriod a.H l) (raw (a := a) z) z.b) z.t - slice z.b z.t

theorem fixed_bound (he : 0 < e) (h : Band.Bump e φ)
    (hT : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ T b z)
    (a : Parameters) (A : ℕ → ℝ) (Ω : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l : ℝ}, ready a l → ∀ z : Trace a e l φ,
      Joining.CarrierPart z Ω p T → Joining.PairJets z A →
      Bounded (domain e) (m+1) (C * (q l ^ max 0 (A m) * z.re))
        (difference (a := a) z) := by
  obtain ⟨C,hC,hg⟩ := graph_bound he h hT a A Ω m
  refine ⟨C,hC,?_⟩
  intro l hh z hc hj
  have hB := mul_nonneg hC (mul_nonneg
    (Real.rpow_pos_of_pos (q_pos l) (max 0 (A m))).le z.amp)
  unfold difference
  have h₁ := Plane.difference_bound (l := 1) (m := m+1)
    (overlap hh z) (room hh) z.time hB
  have heq (p : Event → ℝ) : rescale p z.t 1 = slice p z.t := by
    funext x
    simp only [rescale,one_mul,slice]
  simp only [heq] at h₁
  exact h₁ (hg hh z hc hj)

theorem eventual_price (he : 0 < e) (h : Band.Bump e φ)
    (hT : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ T b z)
    (a : Parameters) (A : ℕ → ℝ) (Ω : ℝ) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ z : Trace a e l φ,
      Joining.CarrierPart z Ω p T → Joining.PairJets z A →
      Bounded (domain e) (m+1) (q l ^ (1+max 0 (A m)) * z.re)
        (difference (a := a) z) := by
  obtain ⟨C,_,hg⟩ := fixed_bound he h hT a A Ω m
  filter_upwards [eventually_ready a,tendsto_q.eventually_ge_atTop C] with l hh hC z hc hj
  apply (hg hh z hc hj).enlarge
  rw [Real.rpow_add (q_pos _),Real.rpow_one,mul_assoc (q l)]
  exact mul_le_mul_of_nonneg_right hC
    (mul_nonneg (Real.rpow_pos_of_pos (q_pos _) _).le z.amp)

theorem endpoint (he : 0 < e) (h : Band.Bump e φ)
    (hT : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ T b z) (hh : ready a l)
    {X : Type*} [TopologicalSpace X] (z : X → Trace a e l φ)
    (hc : ∀ x, Joining.CarrierPart (z x) Ω p T)
    (hj : ∀ x, Joining.PairJets (z x) A)
    (hu : Plane.Samples e (fun x => (z x).lam) (fun x => (z x).t)
      (fun x => raw (a := a) (z x)))
    (hb : Plane.Samples e (fun x => (z x).lam) (fun x => (z x).t)
      (fun x => (z x).b)) :
    ∀ m : ℕ, ∀ x : X, ∀ d : ℝ, 0 < d → ∀ᶠ w in 𝓝 x, Bounded (domain e) m d
      (difference (a := a) (z w) - difference (a := a) (z x)) := by
  intro m x d hd
  obtain ⟨C,hC,hg⟩ := graph_bound he h hT a A Ω m
  let E := Real.exp (-a.c*nextScale l)
  let B := C * (q l ^ max 0 (A m) * E)
  let L := q l ^ StripTimes.exponent a.α
  have hL : 1 ≤ L := hh.2.2.lower
  have hL' := zero_lt_one.trans_le hL
  have hQ := Real.rpow_pos_of_pos (q_pos l) (max 0 (A m))
  have hB : 0 ≤ B := mul_nonneg hC (mul_nonneg hQ.le (Real.exp_pos _).le)
  let g (w : X × Unit) := z w.1
  let lam (w : X × Unit) := (g w).lam
  let t (w : X × Unit) := (g w).t
  have hu' : Plane.Samples e lam t (fun w => raw (a := a) (g w)) :=
    Continuous.comp hu ((continuous_fst.fst.fst.prodMk continuous_fst.snd).prodMk continuous_snd)
  have hb' : Plane.Samples e lam t (fun w => (g w).b) :=
    Continuous.comp hb ((continuous_fst.fst.fst.prodMk continuous_fst.snd).prodMk continuous_snd)
  have hfreq (w) : lam w (t w) = L := (g w).frequency
  have hl : Continuous fun w => lam w (t w) :=
    (continuous_const (y := L)).congr (fun w => (hfreq w).symm)
  have hs (w) : Bounded (domain e) (m+1) (B * L^(m+1))
      (rescale (raw (a := a) (g w)) (t w) (lam w (t w)) -
        rescale (g w).b (t w) (lam w (t w))) := by
    have hr : Bounded (domain e) (m+1) B
        (slice (raw (a := a) (g w)) (t w) - slice (g w).b (t w)) :=
      (hg hh (g w) (hc w.1) (hj w.1)).enlarge (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (g w).small hQ.le) hC)
    exact stretch_bound he hL (show |lam w (t w)| ≤ L by rw [hfreq,abs_of_pos hL']) hB hr
  have H := Plane.sample_difference (I := fun w : X × Unit => (g w).I) he hL'
    (mul_nonneg hB (pow_nonneg hL'.le (m+1))) hu' hb' hl (fun w => (hfreq w).ge)
    (room hh) (fun w => (g w).time) (fun w => overlap hh (g w)) hs
  filter_upwards [H x d hd] with w hw
  exact hw ()

end GsqgSingular.LateProfile.Fixed

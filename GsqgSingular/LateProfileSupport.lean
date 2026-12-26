/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfilePrimitive

@[expose] public section

/-!
# Support during the finite primitive iteration

The primitive is periodic, so vanishing in the outer part of a
closed cell implies vanishing in a full neighbourhood of each
seam, also after a horizontal derivative. This matters for samples
of the finite-range kernel close to the seam.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace GsqgSingular.LateProfile.Primitive
open GraphLevel Plane

variable {I : Set ℝ} {P r d l ν β e t x y Δ : ℝ}
  {b U D : Event → ℝ} {p : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {Ψ Ψb : Field}

def Localized (P r : ℝ) (f : Field) (e : ℝ) : Prop :=
  ∀ x, r < |x| → |x| ≤ P → ∀ y ∈ bands e, f (x,y) = 0

def HorizontalPeriod (P : ℝ) (U : Event → ℝ) (t e : ℝ) : Prop :=
  ∀ y ∈ bands e, Function.Periodic (fun x => U ((t,x),y)) (2*P)

theorem seam {f : ℝ → ℝ} (hr : 0 ≤ r) (hp : Function.Periodic f (2*P))
    (h : ∀ x, r < |x| → |x| ≤ P → f x = 0)
    (hx : r < |x|) (hx' : |x| < 2*P-r) : f x = 0 := by
  rcases lt_or_ge P |x| with hw | hw
  · rcases lt_abs.mp hw with hv | hv
    · have hh : f x = f (x-2*P) := by
        simpa only [sub_add_cancel] using hp (x-2*P)
      rw [hh]
      apply h
      · exact lt_of_lt_of_le (by linarith [(abs_lt.mp hx').2]) (neg_le_abs _)
      · exact abs_le.mpr ⟨by linarith,by linarith [(abs_lt.mp hx').2]⟩
    · rw [← hp x]
      apply h
      · exact lt_of_lt_of_le (by linarith [(abs_lt.mp hx').1]) (le_abs_self _)
      · exact abs_le.mpr ⟨by linarith [(abs_lt.mp hx').1],by linarith⟩
  · exact h x hx hw

theorem graph_outside (b : Event → ℝ) (hr : 0 ≤ r)
    (hp : HorizontalPeriod P U t e) (h : Localized P r (slice U t) e)
    (hx : r < |x|) (hx' : |x| < 2*P-r) (hy : y ∈ bands e) :
    graph b U ((t,x),y) = b ((t,x),y) := by
  have he : (fun s => U ((t,s),y)) =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hx),
      continuous_abs.continuousAt.eventually (gt_mem_nhds hx')] with s hs hs'
    exact seam hr (hp y hy) (fun z hz hz' => h z hz hz' y hy) hs hs'
  change b ((t,x),y) + deriv (fun s => U ((t,s),y)) x = _
  rw [he.deriv_eq,deriv_const,add_zero]

theorem overlap (b : Event → ℝ) (hr : 0 ≤ r) (hP : r < P)
    (hp : ∀ t ∈ I, HorizontalPeriod P U t e)
    (h : ∀ t ∈ I, Localized P r (slice U t) e) :
    Overlap e I r P (graph b U) b :=
  fun t ht _ hx hx' _ hy =>
    graph_outside b hr (hp t ht) (h t ht) hx (by linarith) hy

theorem dot_localized (hi : UniqueDiffOn ℝ I) (ht : t ∈ I)
    (h : ∀ s ∈ I, Localized P r (slice U s) e)
    (hd : ∀ x, ∀ y ∈ bands e,
      HasDerivWithinAt (fun s => U ((s,x),y)) (D ((t,x),y)) I t) :
    Localized P r (slice D t) e := by
  intro x hx hx' y hy
  have h' : HasDerivWithinAt (fun s => U ((s,x),y)) 0 I t :=
    (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt.congr_of_mem
      (fun s hs => h s hs x hx hx' y hy) ht
  exact ((hd x y hy).derivWithin (hi _ ht)).symm.trans (h'.derivWithin (hi _ ht))

theorem source_localized (hr : 0 ≤ r) (hP : r+|l| * d < P)
    (hk : Range K d) (hd : 0 ≤ d)
    (hp : ∀ y, y ∉ bands e → p y = 0)
    (hper : HorizontalPeriod P U t e) (h : Localized P r (slice U t) e)
    (ho : ∀ x, r < |x| → |x| ≤ P → ∀ y ∈ bands e,
      Ψ (x/l,y+b ((t,x),y)) = Ψb (x/l,y+b ((t,x),y))) (ν β : ℝ) :
    Localized P (r+|l| * d) (source K p l ν β (slice (graph b U) t) (slice b t) Ψ Ψb) e := by
  intro x hx hx' y hy
  have hfg (w : ℝ) (hw : |w-x| ≤ |l| * d) (u : ℝ) (hu : u ∈ bands e) :
      slice (graph b U) t (w,u) = slice b t (w,u) := by
    have ha := abs_sub_abs_le_abs_sub x w
    rw [abs_sub_comm x w] at ha
    have hb := abs_add_le (w-x) x
    rw [sub_add_cancel] at hb
    exact graph_outside b hr hper h (show r < |w| by linarith) (show |w| < 2*P-r by linarith) hu
  have hψ : Ψ (x/l,y+slice b t (x,y)) = Ψb (x/l,y+slice b t (x,y)) :=
    ho x (by linarith [show 0 ≤ |l| * d by positivity]) hx' y hy
  have he := bracket_local (ν := ν) (β := β) hk hd hp hy hfg hψ
  simp only [source,he,sub_self,mul_zero]

def radius (Δ : ℝ) (i : ℕ) := ((i:ℝ)+2+1/8)*Δ

def edge (Δ : ℝ) (i : ℕ) := ((i:ℝ)+2+1/4)*Δ

theorem radius_mono (hΔ : 0 < Δ) : Monotone (radius Δ) := by
  intro i j hij
  unfold radius
  gcongr

theorem edge_mono (hΔ : 0 < Δ) : Monotone (edge Δ) := by
  intro i j hij
  unfold edge
  gcongr

theorem radius_le_edge (hΔ : 0 < Δ) (i : ℕ) : radius Δ i ≤ edge Δ i := by
  unfold radius edge
  exact mul_le_mul_of_nonneg_right (by linarith) hΔ.le

theorem radius_margin (hL : |l| * d ≤ Δ/8) (i : ℕ) :
    radius Δ i + |l| * d ≤ edge Δ i := by
  unfold edge radius
  linarith

theorem margins (hΔ : 0 < Δ) (hL : |l| * d ≤ Δ/8)
    {n : ℕ} (hn : ((n:ℝ)+4)*Δ < P) :
    ((n:ℝ)+3)*Δ + |l| * d < P ∧
    radius Δ n + |l| * d < ((n:ℝ)+3)*Δ ∧ edge Δ n < P := by
  unfold radius edge
  constructor
  · linarith
  constructor <;> linarith

variable {η : ℕ → ℝ → ℝ} {N : ℕ} {u v : ℕ → Event → ℝ}

def maskedSeed (η : ℕ → ℝ → ℝ) (p : ℕ) (r : ℝ → ℝ)
    (L : Event → ℝ) (P : ℕ → Event → ℝ) (w : Event) :=
  η 0 w.1.2 * L w + ∑ j ∈ Finset.Icc 2 p, (r w.1.1 * η 0 w.1.2)^j * P j w

theorem seed_support
    (hη : ∀ x, |x| ≤ P → radius Δ 0 ≤ |x| → η 0 x = 0)
    (p : ℕ) (r : ℝ → ℝ) (L : Event → ℝ) (F : ℕ → Event → ℝ) (t e : ℝ) :
    Localized P (radius Δ 0) (slice (maskedSeed η p r L F) t) e := by
  intro x hx hx' y _
  simp only [slice,maskedSeed,hη x hx' hx.le,zero_mul,mul_zero,zero_add]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' := (Finset.mem_Icc.mp hj).1
  rw [zero_pow (show j ≠ 0 by omega),zero_mul]

theorem supported (hΔ : 0 < Δ)
    (hη : ∀ i ≤ N, ∀ x, |x| ≤ P → radius Δ i ≤ |x| → η i x = 0)
    (h₀ : Localized P (radius Δ 0) (slice (u 0) t) e)
    (hstep : ∀ i < N, ∀ x, ∀ y ∈ bands e, u (i+1) ((t,x),y) =
      u i ((t,x),y) + η (i+1) x * v i ((t,x),y)) :
    ∀ i ≤ N, Localized P (radius Δ i) (slice (u i) t) e := by
  intro i hi
  induction i with
  | zero => exact h₀
  | succ i ih =>
    intro x hx hx' y hy
    have hz := ih (Nat.le_of_succ_le hi) x
      ((radius_mono hΔ (Nat.le_succ i)).trans_lt hx) hx' y hy
    change u i ((t,x),y) = 0 at hz
    rw [slice,hstep i hi x y hy,hη (i+1) hi x hx' hx.le,hz,zero_mul,add_zero]

end GsqgSingular.LateProfile.Primitive

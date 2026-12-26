/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileTime

@[expose] public section

/-!
# One copy of the packet on the plane

P is the half-period. The circle graph coincides with the background
on the part of the central cell beyond radius r. This overlap supplies a
neighbourhood of both cuts, including for one-sided time derivatives.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace GsqgSingular.LateProfile.Plane
open GraphLevel GraphLevel.Estimates

variable {I : Set ℝ} {e t r P B l : ℝ} {Z b : Event → ℝ}
  {p lam : ℝ → ℝ} {m : ℕ}

def copy (P : ℝ) (Z b : Event → ℝ) (w : Event) : ℝ :=
  if |w.1.2| ≤ P then Z w else b w

def Overlap (e : ℝ) (I : Set ℝ) (r P : ℝ) (Z b : Event → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x, r < |x| → |x| ≤ P → ∀ y ∈ bands e, Z ((t,x),y) = b ((t,x),y)

theorem center (h : |l| ≤ P) (Z b : Event → ℝ) (t y : ℝ) :
    copy P Z b ((t,l),y) = Z ((t,l),y) := ite_eq_left h

theorem outside (h : Overlap e I r P Z b) (ht : t ∈ I) (x : ℝ) (hx : r < |x|) :
    ∀ y ∈ bands e, copy P Z b ((t,x),y) = b ((t,x),y) := by
  intro y hy
  by_cases h' : |x| ≤ P
  · exact (center h' Z b t y).trans (h t ht x hx h' y hy)
  · exact ite_eq_right h'

theorem near_center (Z b : Event → ℝ) {w : Event} (h : |w.1.2| < P) :
    copy P Z b =ᶠ[𝓝[shape I (bands e)] w] Z := by
  have hc : Continuous (fun q : Event => |q.1.2|) := continuous_fst.snd.abs
  filter_upwards [(hc.continuousWithinAt (x := w) (s := shape I (bands e))).eventually
    (gt_mem_nhds h)] with q hq
  exact ite_eq_left (le_of_lt hq)

theorem near_outside (h : Overlap e I r P Z b) {w : Event} (hx : r < |w.1.2|) :
    copy P Z b =ᶠ[𝓝[shape I (bands e)] w] b := by
  have hc : Continuous (fun q : Event => |q.1.2|) := continuous_fst.snd.abs
  filter_upwards [self_mem_nhdsWithin, (hc.continuousWithinAt (x := w) (s := shape I (bands e))).eventually
    (lt_mem_nhds hx)] with q hq hq'
  exact outside h hq.1.1 _ hq' _ hq.2

theorem locally (h : Overlap e I r P Z b) (hr : r < P) (w : Event) :
    copy P Z b =ᶠ[𝓝[shape I (bands e)] w] Z ∨
      copy P Z b =ᶠ[𝓝[shape I (bands e)] w] b := by
  rcases lt_or_ge |w.1.2| P with hx | hx
  · exact Or.inl (near_center _ _ hx)
  · exact Or.inr (near_outside h (hr.trans_le hx))

theorem admissible (h : Overlap e I r P Z b) (hr : r < P)
    (A : Admissible e I p Z) (Ab : Admissible e I p b) :
    Admissible e I p (copy P Z b) := by
  refine ⟨A.positive,A.narrow,A.density,A.odd,A.support,?_,?_,?_⟩
  · intro w hw
    rcases locally h hr w with hc | hc
    · exact (A.smooth w hw).congr_of_eventuallyEq_of_mem hc hw
    · exact (Ab.smooth w hw).congr_of_eventuallyEq_of_mem hc hw
  · intro w hw
    rcases locally h hr w with hc | hc
    · rw [hc.self_of_nhdsWithin hw]
      exact A.small _ hw
    · rw [hc.self_of_nhdsWithin hw]
      exact Ab.small _ hw
  · intro w hw
    rcases locally h hr w with hc | hc
    · rw [hc.fderivWithin_eq_of_mem hw]
      exact A.slope _ hw
    · rw [hc.fderivWithin_eq_of_mem hw]
      exact Ab.slope _ hw

theorem thin (P : ℝ) (h : Thin e Z t) (hb : Thin e b t) :
    Thin e (copy P Z b) t := by
  intro x y hy
  by_cases hx : |x| ≤ P
  · rw [center hx]
    exact h x y hy
  · simpa [copy,hx] using hb x y hy

theorem odd (P : ℝ) (h : ∀ x, ∀ y ∈ bands e, Z ((t,-x),-y) = -Z ((t,x),y))
    (hb : ∀ x, ∀ y ∈ bands e, b ((t,-x),-y) = -b ((t,x),y)) :
    ∀ x, ∀ y ∈ bands e, copy P Z b ((t,-x),-y) = -copy P Z b ((t,x),y) := by
  intro x y hy
  by_cases hx : |x| ≤ P <;> simp [copy,hx,h x y hy,hb x y hy]

theorem horizontal (h : Overlap e I r P Z b) (hr : r < P) (ht : t ∈ I)
    (hz : HorizontalBound I e Z t B) (hb : HorizontalBound I e b t B) :
    HorizontalBound I e (copy P Z b) t B := by
  intro x y hy
  have hw : ((t,x),y) ∈ shape I (bands e) := ⟨⟨ht,trivial⟩,hy⟩
  rcases locally h hr ((t,x),y) with hc | hc
  · rw [hc.fderivWithin_eq_of_mem hw]
    exact hz x y hy
  · rw [hc.fderivWithin_eq_of_mem hw]
    exact hb x y hy

theorem local_bound {s : Set Point} {u : Field}
    (h : ∀ z ∈ s, ∃ v : Field, Bounded s m B v ∧ u =ᶠ[𝓝[s] z] v) :
    Bounded s m B u := by
  constructor
  · intro x hx
    obtain ⟨v,hv,he⟩ := h x hx
    exact (hv.reg x hx).congr_of_eventuallyEq_of_mem he hx
  · intro k hk x hx
    obtain ⟨v,hv,he⟩ := h x hx
    rw [he.iteratedFDerivWithin_eq (he.self_of_nhdsWithin hx)]
    exact hv.bound k hk x hx

theorem scaled_local (h : Overlap e I r P Z b) (hr : r < P)
    (l : ℝ) (t : ℝ) (z : Point) :
    ∃ v : Event → ℝ, (v = Z ∨ v = b) ∧
      ∀ᶠ w in 𝓝[domain e] z,
        copy P Z b =ᶠ[𝓝[shape I (bands e)] ((t,l*w.1),w.2)] v := by
  have hc : Continuous (fun q : Point => |l*q.1|) := (continuous_const.mul continuous_fst).abs
  rcases lt_or_ge |l*z.1| P with hx | hx
  · refine ⟨Z,Or.inl rfl,?_⟩
    filter_upwards [(hc.continuousWithinAt (x := z) (s := domain e)).eventually
      (gt_mem_nhds hx)] with w hw
    exact near_center _ _ hw
  · refine ⟨b,Or.inr rfl,?_⟩
    filter_upwards [(hc.continuousWithinAt (x := z) (s := domain e)).eventually
      (lt_mem_nhds (hr.trans_le hx))] with w hw
    exact near_outside h hw

theorem rescaled_bound (h : Overlap e I r P Z b) (hr : r < P) (ht : t ∈ I)
    (hz : Bounded (domain e) m B (rescale Z t l))
    (hb : Bounded (domain e) m B (rescale b t l)) :
    Bounded (domain e) m B (rescale (copy P Z b) t l) := by
  apply local_bound
  intro z _
  obtain ⟨v,hv,he⟩ := scaled_local h hr l t z
  refine ⟨rescale v t l,hv.elim (fun eq => eq.symm ▸ hz) (fun eq => eq.symm ▸ hb),?_⟩
  filter_upwards [self_mem_nhdsWithin,he] with w hw hw'
  exact hw'.self_of_nhdsWithin ⟨⟨ht,trivial⟩,hw.2⟩

theorem dot_bound (h : Overlap e I r P Z b) (hr : r < P) (ht : t ∈ I)
    (hz : Bounded (domain e) m B (graphDot e I Z t l))
    (hb : Bounded (domain e) m B (graphDot e I b t l)) :
    Bounded (domain e) m B (graphDot e I (copy P Z b) t l) := by
  apply local_bound
  intro z _
  obtain ⟨v,hv,he⟩ := scaled_local h hr l t z
  refine ⟨graphDot e I v t l,hv.elim (fun eq => eq.symm ▸ hz) (fun eq => eq.symm ▸ hb),?_⟩
  filter_upwards [self_mem_nhdsWithin,he] with w hw hw'
  rw [graphDot,graphDot,hw'.fderivWithin_eq_of_mem ⟨⟨ht,trivial⟩,hw.2⟩]

theorem difference_bound (h : Overlap e I r P Z b) (hr : r < P) (ht : t ∈ I)
    (hB : 0 ≤ B)
    (hz : Bounded (domain e) m B (rescale Z t l - rescale b t l)) :
    Bounded (domain e) m B (rescale (copy P Z b) t l - rescale b t l) := by
  apply local_bound
  intro z _
  obtain ⟨v,hv,he⟩ := scaled_local h hr l t z
  refine ⟨rescale v t l - rescale b t l,?_,?_⟩
  · rcases hv with rfl | rfl
    · exact hz
    · rw [sub_self]
      exact bounded_zero hB
  · filter_upwards [self_mem_nhdsWithin,he] with w hw hw'
    exact congrArg (fun r : ℝ => r - rescale b t l w)
      (hw'.self_of_nhdsWithin ⟨⟨ht,trivial⟩,hw.2⟩)

theorem profile_support {L R : ℝ} (hl : 0 < L) (hfreq : L ≤ lam t) (hR : r < L*R)
    (h : Overlap e I r P Z b) (hr : r < P) (ht : t ∈ I)
    (A : Admissible e I p Z) (Ab : Admissible e I p b) (hn : Normalized e p)
    (hz : Thin e Z t) (hb : Thin e b t) :
    tsupport (scalarPath p lam (copy P Z b) t - scalarPath p lam b t) ⊆ shell R :=
  localized (admissible h hr A Ab) Ab hn (thin P hz hb) hb
    (fun X hX => from_packet hl hfreq hR (outside h ht) X hX.le)

end GsqgSingular.LateProfile.Plane

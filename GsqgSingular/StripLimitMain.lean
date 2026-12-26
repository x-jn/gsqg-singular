/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitRows
public import GsqgSingular.TrialClosure
public import GsqgSingular.StripLimitOperator

@[expose] public section

/-!
# One-step hypotheses for symmetric singularity with a sharp trace

The geometry is tested on the comparison rectangle of each frame.
A single fourth-order bound on every physical prefix suffices. For the
extra trace and rate conclusions the plateau and the rectangle estimate
are needed on all layers of each completed row.
-/

noncomputable section
open Set Filter
namespace GsqgSingular.StripLimit
open SmoothStability Scales LayerScale FrameChain TrialUpdate
open FiniteHistory (strip physical controlled datum)

variable {α b first c C D r τ c₀ : ℝ} {K : ℕ → ℝ} {d : WaveBounds}

theorem Shape.of_small {δ : ℝ} {f : Field} {e : Point} (he : MovingFrame.dot e e = 1)
    (hr : 0 < r) (hd : 0 < δ) (hc : Continuous f) (hf : ∀ x, f x ∈ Icc 0 1)
    (hp : ∀ x, PV.radius x < r * δ → f x = 1) (hg : TrialGap.small f e δ) :
    Shape f δ (min r (1/2)) 3 := by
  have h₀ := hp 0 (by simpa [PV.radius,PV.sqLen] using mul_pos hr hd)
  obtain ⟨_,E,hE,hvol,h⟩ := TrialGap.loss he hd hc
    (fun x => (hf x).2.trans_eq h₀.symm) h₀ hg
  refine ⟨fun x hx => hp x (hx.trans_le
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hd.le)),
    E,hE,(mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hvol,
    fun x hx => ⟨(h x hx).1,?_⟩⟩
  linarith only [h₀,(h x hx).2]

/-- A unit direction for the rectangle may depend on the layer and
time. Every such rotated rectangle has the same area. -/
def rectangleTest (f : Field) (δ r : ℝ) : Prop :=
  (∀ x, PV.radius x < r * δ → f x = 1) ∧
    ∃ e : Point, MovingFrame.dot e e = 1 ∧ TrialGap.small f e δ

def comparison (hα : 1 < α) (hu : α < 2) (b first D r : ℝ)
    {W : ℕ → Schauder.Window} {lo hi : ℕ → ℝ} (n : ℕ) (B : ℝ)
    (z : Schauder.Trials W lo hi) (g : Lengths) : Prop :=
  let q := strip hα hu.le B (T_pos b) n z
  ∀ s ∈ Ioc 0 (T b), physical hα hu n B z s →
    (∀ t ∈ Icc 0 s, controlled b first D n g q t) ∧
    (s = T b → ∀ i ≤ n, ∀ t ∈ Icc 0 (T b), rectangleTest (q i t) (width b first g i t) r)

/-- Strict improvement of finitely many non-strict estimates on the
past suffices. The geometric test is needed only on the completed slab. -/
theorem comparison_of_improvement (hα : 1 < α) (hu : α < 2)
    {W : ℕ → Schauder.Window} {n : ℕ} {B : ℝ} {x : Trials W α b first c C}
    (y : ℕ → Stage b) {J : Type*} [Finite J] [Nonempty J] (E : J → ℝ → ℝ)
    (hc : ∀ j, ContinuousOn (E j) (Icc 0 (T b))) (h₀ : ∀ j, E j 0 < 1)
    (himprove : ∀ t ∈ Ioc 0 (T b), physical hα hu n B x t →
      (∀ j, ∀ u ∈ Icc 0 t, E j u ≤ 1) →
      (∀ j, E j t < 1) ∧
      (∀ u ∈ Icc 0 t, controlled b first D n (lengths y)
        (strip hα hu.le B (T_pos b) n x) u) ∧
      (t = T b → ∀ i ≤ n, ∀ s ∈ Icc 0 (T b),
        (∀ z, PV.radius z < r * width b first (lengths y) i s →
          strip hα hu.le B (T_pos b) n x i s z = 1) ∧
        TrialGap.small (strip hα hu.le B (T_pos b) n x i s)
          (TrialUpdate.axis y i s) (width b first (lengths y) i s))) :
    comparison hα hu b first D r n B x (lengths y) := by
  intro s hs hp
  have hall := prefix_bounds E (fun j => (hc j).mono (Icc_subset_Icc_right hs.2)) h₀
    (fun t ht hh => (himprove t ⟨ht.1,ht.2.le.trans hs.2⟩
      (physical_le hα hu hp ht.1 ht.2.le) hh).1)
  obtain ⟨_,hbound,htest⟩ := himprove s hs hp hall
  refine ⟨hbound,fun hh i hi t ht => ?_⟩
  exact ⟨(htest hh i hi t ht).1,TrialUpdate.axis y i t,axis_unit y i ht,
    (htest hh i hi t ht).2⟩

theorem comparison.prefixEstimates {hα : 1 < α} {hu : α < 2}
    {W : ℕ → Schauder.Window} {lo hi : ℕ → ℝ} {n : ℕ} {B : ℝ} {g : Lengths}
    {z : Schauder.Trials W lo hi} (h : comparison hα hu b first D r n B z g)
    (hf : 0 < first) (hr : 0 < r) (hg : Growth b c C n g) :
    prefixEstimates hα hu b first D (min r (1/2)) 3 n B z g := by
  intro s hs hp
  obtain ⟨hc,hg'⟩ := h s hs hp
  refine ⟨hc,fun he i hi t ht => ?_⟩
  obtain ⟨hp',e,he',hl⟩ := hg' he i hi t ht
  exact Shape.of_small he' hr (hg.width hf hi ht)
    (FiniteHistory.strip_regular hα hu.le B (T_pos b) n z i ht).1.continuous
    (strip_range hα hu B (T_pos b) n z i ht) hp' hl

/-- The unresolved choices are finite. There is no singular limit,
true solution sequence or compatibility across truncations assumed.
Each row may use its own unbounded set of clock thresholds. -/
def finiteChoices (hα : 1 < α) (hu : α < 2) (b first c C D r τ c₀ : ℝ)
    (K : ℕ → ℝ) (d : WaveBounds) : Prop :=
  let W := box b first K
  let X := Trials W α b first c C
  ∀ n : ℕ, ∃ᶠ B : ℝ in atTop,
    ∃ (s : X → Wave → Smooth → Prop) (u : ℕ → X → Stage b → Wave → Smooth → Prop),
      firstChoice (seedRule W s) d b τ ∧
      (∀ i, i+1 ≤ n → nextChoice (stepRule W u) d α c C τ c₀ i) ∧
      ∀ p : ℕ → Entry X b, phased W s u d α c C τ c₀ n p →
        ∀ x, agrees n p x → comparison hα hu b first D r n B x (rowLengths p x)

theorem from_finite_choices (hα : 1 < α) (hu : α < 2) (hb : 40 ≤ b)
    (hf : 0 < first) (hf' : first ≤ 1) (hK : ∀ m, 1 ≤ K m)
    (hr : 0 < r) (hD : 0 < D) (hc : 0 < c) (hc' : c ≤ 1)
    (hC : 1 ≤ C) (hroom : room α b c) (hd : d.good)
    (ht : 0 < τ) (ht' : τ ≤ 1) (h₀ : 0 < c₀) (hl : laws d α b c C τ c₀)
    (h : finiteChoices hα hu b first c C D r τ c₀ K d) : SymmetricSingularity α (T b) := by
  have hsteps := from_steps_ordered hα hu hb hf (show 0 < min r (1/2) by positivity)
    (show (0:ℝ) < 3 by norm_num) hD hc hc' hC hroom hd ht ht' h₀ hl
    (box_nonempty hf hf' hK b) (box_caps hf hf' hK)
  have hh : ∃ (B : ℕ → ℝ) (z : ℕ → Trials (box b first K) α b first c C),
      SingularLimit α (T b) (fun n => datum n (z n))
        (fun n => Clock.transported hα hu.le (B n) (datum n (z n))) := by
    apply hsteps
    intro n
    refine (h n).mono fun B hB => ?_
    obtain ⟨s,u,hs,hn,hp⟩ := hB
    refine ⟨s,u,hs,hn,fun p hph x hx => ?_⟩
    exact (hp p hph x hx).prefixEstimates hf hr (hph.growth_at hl x)
  obtain ⟨_,z,hz⟩ := hh
  exact hz.even hα hu.le (fun n => FiniteHistory.datum_even n (z n))

/-- Choose the common scale before the first width, all derivative caps
and all the finite truncations. The range of admissible windows is
nonempty for every good set of wave bounds. -/
theorem finite_reduction (hα : 1 < α) (hu : α < 2) (hd : d.good) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ 0 < Stretch.window d.hi ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ Stretch.window d.hi →
      ∀ᶠ b : ℝ in atTop, 40 ≤ b ∧ room α b c ∧ laws d α b c C τ (packetRate α c) ∧
        ∀ (first D r : ℝ) (K : ℕ → ℝ), 0 < first → first ≤ 1 → (∀ m, 1 ≤ K m) →
          0 < D → 0 < r → finiteChoices hα hu b first c C D r τ (packetRate α c) K d →
            SymmetricSingularity α (T b) := by
  obtain ⟨c,C,hc,hc',hC,hs⟩ := common_scales hα hu hd
  have hh := hd.2.2.1.trans_le hd.2.2.2.1
  have h₀ := (packetRate_bounds (zero_lt_one.trans hα) hc).1
  refine ⟨c,C,hc,hc',hC,by unfold Stretch.window; positivity,fun τ ht ht' => ?_⟩
  have hτ : τ ≤ 1 := ht'.trans ((min_le_left _ _).trans (by norm_num))
  filter_upwards [eventually_ge_atTop 40,hs τ ht ht'] with b hb hl
  exact ⟨hb,hl.2.1,hl.2.2,fun _ _ _ _ hf hf' hK hD hr =>
    from_finite_choices hα hu hb hf hf' hK hr hD hc hc' hC hl.2.1 hd ht hτ h₀ hl.2.2⟩

/-- Amplitude rescaling preserves a uniform speed bound and oddness of
the velocity, including the chosen trace at the prescribed endpoint. -/
theorem SymmetricSingularity.prescribed {S P : ℝ} (h : SymmetricSingularity α S)
    (hp : 0 < P) :
    ∃ f : Field, BlowupAt α P f ∧ Function.Even f ∧
      ∃ (χ : Path) (v : Velocity) (M : ℝ), Maximal α f χ v ∧ Diverges α χ P ∧
        ∀ t ∈ Icc 0 P, Function.Odd (v t) ∧ (∀ x, ‖v t x‖ ≤ M) ∧
          speedSqMean (v t) ≤ 2 * M ^ 2 := by
  obtain ⟨f,hbl,he,χ,v,z,M,A,B,hm,hd,hs,hv,_⟩ := h
  have hS := hbl.2.1
  let a := S / P
  have ha : 0 < a := div_pos hS hp
  have he' : Function.Even (a • f) := fun x => congrArg (a * ·) (he x)
  refine ⟨a • f,hbl.rescale hp,he',_,_,a*M,Rescale.maximal ha hm,?_,?_⟩
  · have hdiv := (DatumScale.diverges_iff ha α χ S).mpr hd
    rwa [show S / a = P from div_div_cancel₀ hS.ne'] at hdiv
  intro t ht
  have ht' : a * t ∈ Icc 0 S := by
    apply Rescale.maps_interval ha S
    rwa [show S / a = P from div_div_cancel₀ hS.ne']
  have hb : ∀ x, ‖(a • v (a*t)) x‖ ≤ a*M := by
    intro x
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left (hv.2.2.2.2.1 _ ht' x) ha.le
  have hc : Continuous (v (a*t)) :=
    hv.1.comp_continuous (f := fun x => (a*t,x)) (continuous_const.prodMk continuous_id)
      (fun _ => ⟨ht',trivial⟩)
  refine ⟨?_,hb,SmoothTrace.speed_le (hc.const_smul a) hb⟩
  intro x
  simp only [Pi.smul_apply,(hs _ ht').2 x,smul_neg]

end GsqgSingular.StripLimit

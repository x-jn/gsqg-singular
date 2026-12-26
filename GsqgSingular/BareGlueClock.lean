/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileDifference
public import GsqgSingular.EarlyProfileDrift
public import GsqgSingular.EarlyEnergyMixed
public import GsqgSingular.RecoveryEnergy
public import GsqgSingular.BareTangentCell

@[expose] public section

/-!
# Closed time pieces, moving charts and periodization

One-sided time derivatives are tracked at the two endpoints of each
piece. Time derivatives are required only at fixed points. Their
commutation with spatial jets follows from the integral along a line.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology Real
namespace GsqgSingular.BareGlue
open MovingFrame
open EarlyProfile (Spatial spatial_iff CJets)
open GlobalEnergy (Word FinReg shifted shift_mem)
open UniformDecay (time)
open BareTangent (fold fold_cell fold_periodic)

variable {n m : ℕ} {τ S T t : ℝ} {u v p q : Path}
variable {L H : ℝ → Mat}

section Spatial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : ℝ → Point → E}

theorem spatial_mono (h : Spatial T n f) (hm : m ≤ n) : Spatial T m f :=
  ⟨fun s hs => (h.1 s hs).of_le (by exact_mod_cast hm),
    fun j hj => h.2 j (hj.trans hm)⟩

theorem spatial_congr (h : Spatial T n f) (he : EqOn f g (Icc 0 T)) : Spatial T n g := by
  refine ⟨fun s hs => he hs ▸ h.1 s hs,fun j hj => ?_⟩
  exact (h.2 j hj).congr fun z hz => by rw [← he hz.1]

theorem spatial_slide (h : Spatial S n f) (hτ : 0 ≤ τ) (hs : T+τ ≤ S) :
    Spatial T n (fun s => f (s+τ)) := by
  refine ⟨fun s hs' => h.1 _ (shift_mem hτ hs hs'),fun j hj => ?_⟩
  exact (h.2 j hj).comp ((continuous_fst.add continuous_const).prodMk
    continuous_snd).continuousOn (fun _ hz => ⟨shift_mem hτ hs hz.1,hz.2⟩)

theorem spatial_linear (hc : ContinuousOn L (Icc 0 T)) (n : ℕ) :
    Spatial T n (fun s => ⇑(L s)) := by
  have hl := CJets.param (E := Point) (n := n) hc.domRestrict
  have hi : CJets n (fun _ : Icc 0 T => fun x : Point => x) :=
    CJets.constant contDiff_id
  exact spatial_iff.mpr ((hl.prod hi).post_smooth
    (g := fun z : Mat × Point => z.1 z.2) (contDiff_fst.clm_apply contDiff_snd))

theorem spatial_comp (h : Spatial T n f) {X : Velocity} (hX : Spatial T n X) :
    Spatial T n (fun s => f s ∘ X s) :=
  spatial_iff.mpr ((spatial_iff.mp h).comp (spatial_iff.mp hX))

theorem spatial_smul (h : Spatial T n f) {c : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 T)) :
    Spatial T n (fun s => c s • f s) := by
  exact spatial_iff.mpr
    (((CJets.param (E := Point) hc.domRestrict).prod (spatial_iff.mp h)).post_smooth
      (g := fun z : ℝ × E => z.1 • z.2) (contDiff_fst.smul contDiff_snd))

theorem spatial_apply {a : ℝ → Point → (Point →L[ℝ] ℝ)} {X : Velocity}
    (ha : Spatial T n a) (hX : Spatial T n X) :
    Spatial T n (fun s x => a s x (X s x)) :=
  spatial_iff.mpr (((spatial_iff.mp ha).prod (spatial_iff.mp hX)).post_smooth
    (g := fun z : (Point →L[ℝ] ℝ) × Point => z.1 z.2) (contDiff_fst.clm_apply contDiff_snd))

theorem family_spatial (h : TorusFlow.Family (fun s : Icc 0 T => f s)) (n : ℕ) :
    Spatial T n f :=
  spatial_iff.mpr ⟨fun s => ((h n).slice s).of_le (by simp), (h n).jet⟩

end Spatial

/-- The time rates are concrete functions. No space-time smoothness
off the interval is imposed. -/
def Track (T : ℝ) (n : ℕ) (u p : Path) : Prop :=
  Spatial T (n+1) u ∧ Spatial T n p ∧
  ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s => u s x) (p t x) (Icc 0 T) t

theorem Track.value (h : Track T n u p) (ht : t ∈ Icc 0 T) :
    ContDiff ℝ (n+1 : ℕ) (u t) := h.1.1 _ ht

theorem Track.rate (h : Track T n u p) (ht : t ∈ Icc 0 T) :
    ContDiff ℝ n (p t) := h.2.1.1 _ ht

theorem Track.actual (h : Track T n u p) (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    time T u t = p t := by
  funext x
  exact (h.2.2 _ ht x).derivWithin (uniqueDiffOn_Icc hT _ ht)

theorem Track.lower (h : Track T n u p) (hm : m ≤ n) : Track T m u p :=
  ⟨spatial_mono h.1 (Nat.succ_le_succ hm), spatial_mono h.2.1 hm, h.2.2⟩

theorem Track.with_time (h : Track T n u p) (hT : 0 < T) :
    Track T n u (time T u) :=
  ⟨h.1, spatial_congr h.2.1 (fun _ ht => (h.actual hT ht).symm),
   fun s hs x => by rw [h.actual hT hs]; exact h.2.2 s hs x⟩

theorem Track.add (h : Track T n u p) (k : Track T n v q) : Track T n (u+v) (p+q) :=
  ⟨h.1.add k.1,h.2.1.add k.2.1,fun t ht x => (h.2.2 t ht x).add (k.2.2 t ht x)⟩

theorem Track.sub (h : Track T n u p) (k : Track T n v q) : Track T n (u-v) (p-q) :=
  ⟨h.1.sub k.1,h.2.1.sub k.2.1,fun t ht x => (h.2.2 t ht x).sub (k.2.2 t ht x)⟩

theorem Track.slide (h : Track S n u p) (hτ : 0 ≤ τ) (hs : T+τ ≤ S) :
    Track T n (shifted τ u) (shifted τ p) := by
  refine ⟨spatial_slide h.1 hτ hs,spatial_slide h.2.1 hτ hs,?_⟩
  intro s ht x
  have hr : HasDerivWithinAt (fun r => r+τ) 1 (Icc 0 T) s :=
    ((hasDerivAt_id' s).add_const τ).hasDerivWithinAt
  exact ((h.2.2 _ (shift_mem hτ hs ht) x).comp s hr (shift_mem hτ hs)).congr_deriv
    (mul_one _)

/-- L is a time-dependent matrix and H its derivative on fixed test
vectors. -/
def Chart (T : ℝ) (L H : ℝ → Mat) : Prop :=
  ContinuousOn L (Icc 0 T) ∧ ContinuousOn H (Icc 0 T) ∧
  ∀ x, ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun r => L r x) (H s x) (Icc 0 T) s

theorem Chart.slide (h : Chart S L H) (hτ : 0 ≤ τ) (hs : T+τ ≤ S) :
    Chart T (fun r => L (r+τ)) (fun r => H (r+τ)) := by
  have hc : ContinuousOn (fun s => s+τ) (Icc 0 T) := continuousOn_id.add continuousOn_const
  refine ⟨h.1.comp hc (shift_mem hτ hs),h.2.1.comp hc (shift_mem hτ hs),?_⟩
  intro x s ht
  have hr : HasDerivWithinAt (fun r => r+τ) 1 (Icc 0 T) s :=
    ((hasDerivAt_id' s).add_const τ).hasDerivWithinAt
  exact ((h.2.2 x _ (shift_mem hτ hs ht)).scomp s hr (shift_mem hτ hs)).congr_deriv
    (one_smul _ _)

def pullRate (L H : Mat) (f p : Field) : Field :=
  fun x => p (L x) + fderiv ℝ f (L x) (H x)

theorem Track.pull (h : Track T n u p) (hl : Chart T L H) :
    Track T n (fun s => u s ∘ L s) (fun s => pullRate (L s) (H s) (u s) (p s)) := by
  refine ⟨spatial_comp h.1 (spatial_linear hl.1 _),
    (spatial_comp h.2.1 (spatial_linear hl.1 _)).add
      (spatial_apply (spatial_comp h.1.deriv (spatial_linear hl.1 _))
        (spatial_linear hl.2.1 _)),?_⟩
  intro s hs x
  have hx : TorusFlow.Trajectory T (fun r _ => H r x) (fun r => L r x) := hl.2.2 x
  have hd := (EarlyProfile.spatial_increment h.1 hx hs).fun_add (h.2.2 s hs (L s x))
  rw [add_comm] at hd
  simpa only [sub_add_cancel, pullRate, Function.comp_apply] using! hd

theorem Track.rate_eq (h : Track T n u p) (k : Track T m v q)
    (hT : 0 < T) (ht : t ∈ Icc 0 T) {x : Point}
    (he : ∀ s ∈ Icc 0 T, u s x = v s x) :
    p t x = q t x := by
  have hc : HasDerivWithinAt (fun r => u r x) (q t x) (Icc 0 T) t :=
    (k.2.2 t ht x).congr_of_mem he ht
  exact ((h.2.2 t ht x).derivWithin (uniqueDiffOn_Icc hT _ ht)).symm.trans
    (hc.derivWithin (uniqueDiffOn_Icc hT _ ht))

theorem Track.rate_zero (h : Track T n u p) (hT : 0 < T) (ht : t ∈ Icc 0 T)
    {x : Point} (he : ∀ s ∈ Icc 0 T, u s x = 0) : p t x = 0 := by
  have hc : HasDerivWithinAt (fun r => u r x) 0 (Icc 0 T) t :=
    (hasDerivWithinAt_const _ _ (0:ℝ)).congr_of_mem he ht
  exact ((h.2.2 t ht x).derivWithin (uniqueDiffOn_Icc hT _ ht)).symm.trans
    (hc.derivWithin (uniqueDiffOn_Icc hT _ ht))

/-- The translation can be chosen independently of time even for
points on a cell boundary. -/
theorem folded_spatial (h : Spatial T n u)
    (hz : ∀ s ∈ Icc 0 T, ∀ x, 1 ≤ ‖x‖ → u s x = 0) :
    Spatial T n (fun s => fold (u s)) := by
  refine ⟨?_,?_⟩
  · intro s hs
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    obtain ⟨k,hk⟩ := BareTangent.fold_local (hz _ hs) x
    exact ((h.1 s hs).comp
      (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq hk
  intro j hj z hmem
  obtain ⟨y,hy,k,hk⟩ := Quotient.exists_cell z.2
  have hnorm : ‖z.2 - lattice k‖ < π+1 := by
    rw [hk,add_sub_cancel_right]
    exact (BareTangent.cell_norm hy).trans_lt (by linarith)
  let L : ℝ × Point → ℝ × Point := fun p => (p.1,p.2-lattice k)
  have hL : Continuous L := continuous_fst.prodMk (continuous_snd.sub continuous_const)
  have hc := ((h.2 j hj).comp hL.continuousOn
    (show MapsTo L (Icc 0 T ×ˢ univ) (Icc 0 T ×ˢ univ) from
      fun _ hp => ⟨hp.1,trivial⟩)) z hmem
  refine hc.congr_of_eventuallyEq_of_mem ?_ hmem
  have hn : Continuous (fun p : ℝ × Point => ‖p.2 - lattice k‖) :=
    (continuous_snd.sub continuous_const).norm
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (hn.continuousAt.eventually (gt_mem_nhds hnorm))] with p hp hpn
  have hlocal : fold (u p.1) =ᶠ[𝓝 p.2] fun a => u p.1 (a-lattice k) := by
    have hnk : Continuous (fun a : Point => ‖a-lattice k‖) :=
      (continuous_id.sub continuous_const).norm
    filter_upwards [hnk.continuousAt.eventually (gt_mem_nhds hpn)] with b hb
    have he := fold_periodic (u p.1) (b-lattice k) k
    rw [sub_add_cancel] at he
    exact he.trans (fold_cell (hz _ hp.1) hb)
  change iteratedFDeriv ℝ j (fold (u p.1)) p.2 =
    iteratedFDeriv ℝ j (u p.1) (p.2-lattice k)
  rw [(hlocal.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_comp_sub]

theorem Track.folded (h : Track T n u p) (hT : 0 < T)
    (hz : ∀ s ∈ Icc 0 T, ∀ x, 1 ≤ ‖x‖ → u s x = 0) :
    Track T n (fun s => fold (u s)) (fun s => fold (p s)) :=
  ⟨folded_spatial h.1 hz,
    folded_spatial h.2.1 (fun _ hs x hx =>
      h.rate_zero hT hs (x := x) (fun _ ht => hz _ ht x hx)),
    fun s hs x => h.2.2 s hs (Quotient.rep (Quotient.project x))⟩

theorem Track.periodic_rate (h : Track T n u p) (hT : 0 < T)
    (hper : ∀ s ∈ Icc 0 T, Periodic (u s)) (ht : t ∈ Icc 0 T) :
    Periodic (p t) := by
  intro x k
  have hc : HasDerivWithinAt (fun s => u s (x+lattice k)) (p t x) (Icc 0 T) t :=
    (h.2.2 t ht x).congr_of_mem (fun s hs => hper s hs x k) ht
  exact ((h.2.2 t ht _).derivWithin (uniqueDiffOn_Icc hT _ ht)).symm.trans
    (hc.derivWithin (uniqueDiffOn_Icc hT _ ht))

theorem spatial_trajectory (h : Spatial T n u) {w : Word} (hw : w.length ≤ n) :
    ContinuousOn (Function.uncurry (GlobalEnergy.FiniteTime.trajectory w u))
      (Icc 0 T ×ˢ cell) :=
  (EarlyEnergy.joint_jet h hw).mono (prod_mono_right (subset_univ _))

theorem Track.classical (h : Track T 6 u p) (hT : 0 < T)
    (hper : ∀ s ∈ Icc 0 T, Periodic (u s)) :
    GlobalEnergy.FiniteTime.ClassicalPath T u (time T u) := by
  have h' := h.with_time hT
  refine ⟨fun s hs => ⟨h'.value hs,hper s hs⟩,
    fun s hs => ⟨h'.rate hs,h'.periodic_rate hT hper hs⟩,?_⟩
  intro w hw
  refine ⟨spatial_trajectory h'.1 (by omega),spatial_trajectory h'.2.1 hw,?_⟩
  intro s hs x _
  exact EarlyEnergy.jet_time h'.1.lower h'.2.1 h'.2.2 hw s hs x

end GsqgSingular.BareGlue

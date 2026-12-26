/- Jianuo Xu. CC BY 4.0. -/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp

@[expose] public section

/-!
# One-sided envelopes with bounded memory

The input is a continuous path on the closed interval. At time `t` the
admissible history is the singleton `{t}` before `a` and `[a,t]` afterwards.
Both extrema range over nonempty compact sets. All stability estimates
hold on every prefix with no bound on either path after the prefix.
-/

noncomputable section

open Set
open scoped NNReal
namespace GsqgSingular.Causal

abbrev Time (T : ℝ) := ↥(Icc 0 T)
abbrev Scalar (T : ℝ) := C(Time T, ℝ)

variable {T : ℝ} {a b s t : Time T} {L : ℝ≥0} {f g : Scalar T} {d : ℝ}

/-- The history always contains the current observation. -/
def history (a t : Time T) := Icc (min a t) t

theorem now (a t : Time T) : t ∈ history a t := ⟨min_le_right _ _, le_rfl⟩

theorem history_compact (a t : Time T) : IsCompact (history a t) :=
  isClosed_Icc.isCompact

private theorem history_eq (a t : Time T) :
    history a t = (fun s => min t (max a s)) '' univ := by
  ext s
  constructor
  · intro h
    refine ⟨s, mem_univ _, le_antisymm ?_ (le_min h.2 (le_max_right _ _))⟩
    rcases le_total a t with ha | ha
    · have he : a ≤ s := (min_eq_left ha).symm.le.trans h.1
      exact (min_le_right _ _).trans (max_le he le_rfl)
    · exact (min_le_left _ _).trans ((min_eq_right ha).symm.le.trans h.1)
  · rintro ⟨u, -, rfl⟩
    exact ⟨le_min (min_le_right _ _) ((min_le_left _ _).trans (le_max_left _ _)),
      min_le_left _ _⟩

/-- Running infimum with upward slope constraint. -/
def lower (a : Time T) (L : ℝ≥0) (f : Scalar T) : Scalar T where
  toFun t := sInf ((fun s : Time T => f s + L * ((t : ℝ) - s)) '' history a t)
  continuous_toFun := by
    simp_rw [history_eq, image_image]
    apply isCompact_univ.continuous_sInf
    change Continuous (fun x : Time T × Time T =>
      f (min x.1 (max a x.2)) + L * ((x.1 : ℝ) - (min x.1 (max a x.2) : Time T)))
    fun_prop

/-- Running supremum with downward slope constraint. -/
def upper (a : Time T) (L : ℝ≥0) (f : Scalar T) : Scalar T where
  toFun t := sSup ((fun s : Time T => f s - L * ((t : ℝ) - s)) '' history a t)
  continuous_toFun := by
    simp_rw [history_eq, image_image]
    apply isCompact_univ.continuous_sSup
    change Continuous (fun x : Time T × Time T =>
      f (min x.1 (max a x.2)) - L * ((x.1 : ℝ) - (min x.1 (max a x.2) : Time T)))
    fun_prop

theorem lower_le (L : ℝ≥0) (f : Scalar T) (hs : s ∈ history a t) :
    lower a L f t ≤ f s + L * ((t : ℝ) - s) := by
  refine csInf_le ((history_compact a t).bddBelow_image ?_) (mem_image_of_mem _ hs)
  exact (show Continuous (fun u : Time T => f u + L * ((t : ℝ) - u)) by fun_prop).continuousOn

theorem le_upper (L : ℝ≥0) (f : Scalar T) (hs : s ∈ history a t) :
    f s - L * ((t : ℝ) - s) ≤ upper a L f t := by
  refine le_csSup ((history_compact a t).bddAbove_image ?_) (mem_image_of_mem _ hs)
  exact (show Continuous (fun u : Time T => f u - L * ((t : ℝ) - u)) by fun_prop).continuousOn

theorem le_lower (h : ∀ s ∈ history a t, d ≤ f s + L * ((t : ℝ) - s)) :
    d ≤ lower a L f t := by
  refine le_csInf (Set.Nonempty.image _ ⟨t, now a t⟩) ?_
  rintro _ ⟨s, hs, rfl⟩
  exact h s hs

theorem upper_le (h : ∀ s ∈ history a t, f s - L * ((t : ℝ) - s) ≤ d) :
    upper a L f t ≤ d := by
  refine csSup_le (Set.Nonempty.image _ ⟨t, now a t⟩) ?_
  rintro _ ⟨s, hs, rfl⟩
  exact h s hs

theorem lower_le_self (a : Time T) (L : ℝ≥0) (f : Scalar T) (t : Time T) :
    lower a L f t ≤ f t := by simpa using lower_le L f (now a t)

theorem self_le_upper (a : Time T) (L : ℝ≥0) (f : Scalar T) (t : Time T) :
    f t ≤ upper a L f t := by simpa using le_upper L f (now a t)

theorem lower_bounded (a : Time T) (L : ℝ≥0) (hf : ∀ t, |f t| ≤ d) (t : Time T) :
    |lower a L f t| ≤ d := by
  refine abs_le.mpr ⟨le_lower ?_, (lower_le_self a L f t).trans (abs_le.mp (hf t)).2⟩
  intro s hs
  exact (abs_le.mp (hf s)).1.trans (le_add_of_nonneg_right
    (mul_nonneg L.coe_nonneg (sub_nonneg.mpr hs.2)))

theorem upper_bounded (a : Time T) (L : ℝ≥0) (hf : ∀ t, |f t| ≤ d) (t : Time T) :
    |upper a L f t| ≤ d := by
  refine abs_le.mpr ⟨(abs_le.mp (hf t)).1.trans (self_le_upper a L f t), upper_le ?_⟩
  intro s hs
  exact (sub_le_self _ (mul_nonneg L.coe_nonneg (sub_nonneg.mpr
    (show (s : ℝ) ≤ t from hs.2)))).trans (abs_le.mp (hf s)).2

theorem lower_le_add (a : Time T) (L : ℝ≥0) (h : ∀ s ≤ t, f s ≤ g s + d) :
    lower a L f t ≤ lower a L g t + d := by
  apply sub_le_iff_le_add.mp
  apply le_lower
  intro s hs
  linarith only [lower_le L f hs, h s hs.2]

theorem upper_le_add (a : Time T) (L : ℝ≥0) (h : ∀ s ≤ t, f s ≤ g s + d) :
    upper a L f t ≤ upper a L g t + d := by
  apply upper_le
  intro s hs
  linarith only [le_upper L g hs, h s hs.2]

/-- A distance estimate on every prefix, stronger than stability on the
entire time interval. In particular later observations have no effect. -/
def PrefixStable {E : Type*} [PseudoMetricSpace E]
    (F : C(Time T, E) → C(Time T, E)) : Prop :=
  ∀ ⦃t : Time T⦄ ⦃d : ℝ⦄ ⦃f g : C(Time T, E)⦄,
    (∀ s ≤ t, dist (f s) (g s) ≤ d) → dist (F f t) (F g t) ≤ d

namespace PrefixStable

variable {E : Type*} [MetricSpace E] {F G : C(Time T, E) → C(Time T, E)}

theorem comp (hF : PrefixStable F) (hG : PrefixStable G) :
    PrefixStable (F ∘ G) := by
  intro t d f g h
  exact hF (fun _ hs => hG (fun _ hu => h _ (hu.trans hs)))

theorem nonexpansive (hF : PrefixStable F) : LipschitzWith 1 F := by
  refine LipschitzWith.mk_one fun f g => (ContinuousMap.dist_le dist_nonneg).mpr ?_
  exact fun _ => hF (fun s _ => ContinuousMap.dist_apply_le_dist s)

theorem causal (hF : PrefixStable F) {f g : C(Time T, E)}
    (h : EqOn f g (Iic b)) : EqOn (F f) (F g) (Iic b) := by
  intro t ht
  refine dist_le_zero.mp (hF ?_)
  intro s hs
  rw [h (show s ∈ Iic b from hs.trans ht), dist_self]

theorem of_order {A : Scalar T → Scalar T}
    (hA : ∀ ⦃t : Time T⦄ ⦃d : ℝ⦄ ⦃f g : Scalar T⦄, 0 ≤ d →
      (∀ s ≤ t, f s ≤ g s + d) → A f t ≤ A g t + d) :
    PrefixStable A := by
  intro t d f g h
  have hd : 0 ≤ d := dist_nonneg.trans (h t le_rfl)
  rw [Real.dist_eq, abs_sub_le_iff]
  refine ⟨sub_le_iff_le_add'.mpr (hA hd ?_), sub_le_iff_le_add'.mpr (hA hd ?_)⟩
  · exact fun s hs => sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (h s hs)).1
  · exact fun s hs => sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (h s hs)).2

end PrefixStable

theorem lower_stable (a : Time T) (L : ℝ≥0) : PrefixStable (lower a L) :=
  PrefixStable.of_order (fun _ _ _ _ _ h => lower_le_add a L h)

theorem upper_stable (a : Time T) (L : ℝ≥0) : PrefixStable (upper a L) :=
  PrefixStable.of_order (fun _ _ _ _ _ h => upper_le_add a L h)

private theorem mem_history {u : Time T} (has : a ≤ s) (hst : s ≤ t)
    (hu : u ∈ history a s) : u ∈ history a t :=
  ⟨(min_le_left _ _).trans ((min_eq_left has).symm.le.trans hu.1), hu.2.trans hst⟩

/-- The infimum imposes a one-sided constraint on upward increments. -/
theorem lower_growth (L : ℝ≥0) (f : Scalar T) (has : a ≤ s) (hst : s ≤ t) :
    lower a L f t ≤ lower a L f s + L * ((t : ℝ) - s) := by
  apply sub_le_iff_le_add.mp
  apply le_lower
  intro u hu
  linarith only [lower_le L f (mem_history has hst hu)]

/-- The supremum imposes the opposite one-sided constraint. -/
theorem upper_decay (L : ℝ≥0) (f : Scalar T) (has : a ≤ s) (hst : s ≤ t) :
    upper a L f s ≤ upper a L f t + L * ((t : ℝ) - s) := by
  apply upper_le
  intro u hu
  linarith only [le_upper L f (mem_history has hst hu)]

/-- When the upward constraint already holds, it survives the supremum. -/
theorem upper_growth (hg : ∀ ⦃u v : Time T⦄, a ≤ u → u ≤ v →
    f v ≤ f u + L * ((v : ℝ) - u)) (has : a ≤ s) (hst : s ≤ t) :
    upper a L f t ≤ upper a L f s + L * ((t : ℝ) - s) := by
  apply upper_le
  intro u hu
  have hst' : (s : ℝ) ≤ t := hst
  rcases le_total u s with hus | hus
  · have hu' : u ∈ history a s :=
      ⟨(min_le_left _ _).trans ((min_eq_left (has.trans hst)).symm.le.trans hu.1), hus⟩
    linarith only [le_upper L f hu', mul_nonneg L.coe_nonneg (sub_nonneg.mpr hst')]
  · have hut : (u : ℝ) ≤ t := hu.2
    linarith only [hg has hus, self_le_upper a L f s,
      mul_nonneg L.coe_nonneg (sub_nonneg.mpr hut)]

theorem dist_of_le (hst : s ≤ t) : dist t s = (t : ℝ) - s :=
  abs_of_nonneg (sub_nonneg.mpr hst)

theorem envelopes_lipschitz (a : Time T) (L : ℝ≥0) (f : Scalar T) :
    LipschitzOnWith L (upper a L (lower a L f)) (Ici a) := by
  apply LipschitzOnWith.of_le_add_mul
  intro t ht s hs
  rcases le_total s t with hst | hts
  · rw [dist_of_le hst]
    exact upper_growth (fun _ _ hu huv => lower_growth L f hu huv) hs hst
  · rw [dist_comm t s, dist_of_le hts]
    exact upper_decay L _ ht hts

private theorem history_modulus (h : LipschitzOnWith L f (Icc a b))
    (ht : t ≤ b) (hs : s ∈ history a t) :
    dist (f t) (f s) ≤ L * ((t : ℝ) - s) := by
  rcases le_total a t with hat | hta
  · have has := (min_eq_left hat).symm.le.trans hs.1
    rw [← dist_of_le hs.2]
    exact h.dist_le_mul t ⟨hat, ht⟩ s ⟨has, hs.2.trans ht⟩
  · have he : t = s := le_antisymm ((min_eq_right hta).symm.le.trans hs.1) hs.2
    simp [he]

/-- Prefix recovery also covers a prefix ending before the onset. -/
theorem lower_fixed (h : LipschitzOnWith L f (Icc a b)) :
    EqOn (lower a L f) f (Iic b) := by
  intro t ht
  refine le_antisymm (lower_le_self a L f t) (le_lower ?_)
  intro s hs
  exact sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (history_modulus h ht hs)).1

theorem upper_fixed (h : LipschitzOnWith L f (Icc a b)) :
    EqOn (upper a L f) f (Iic b) := by
  intro t ht
  refine le_antisymm (upper_le ?_) (self_le_upper a L f t)
  intro s hs
  exact sub_le_comm.mp (abs_sub_le_iff.mp (history_modulus h ht hs)).2

end GsqgSingular.Causal

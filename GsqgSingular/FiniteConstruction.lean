/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.FiniteCaps
public import GsqgSingular.FiniteHistory

@[expose] public section

/-!
# From a continuous strip update and prefix estimates to singularity

The continuous update is defined on every trial point. Recovery
estimates are tested only at fixed points on physical prefixes.
We prove that those prefixes cover the entire interval.
-/

noncomputable section
open Set Real Filter
open scoped Topology
namespace GsqgSingular.FiniteHistory
open SmoothStability SmoothLimit Schauder Scales LayerScale

variable {α b first c C D r R : ℝ} {W : ℕ → Window} {lo hi : ℕ → ℝ}
  (hα : 1 < α) (hu : α < 2)

def physical (n : ℕ) (B : ℝ) (z : Trials W lo hi) (s : ℝ) : Prop :=
  EqOn (Clock.sigma hα hu.le B (datum n z)) id (Icc 0 s) ∧
  Solves α (datum n z).val s (Clock.transported hα hu.le B (datum n z))
    (Clock.physicalVelocity hα hu.le B (datum n z))

def recovery (b first D r R : ℝ) (n : ℕ) (B : ℝ) (z : Trials W lo hi)
    (g : Lengths) : Prop :=
  let q := strip hα hu.le B (T_pos b) n z
  ∀ s ∈ Ioc 0 (T b), physical hα hu n B z s →
    (∀ t ∈ Icc 0 s, controlled b first D n g q t) ∧
    (s = T b → Terminal.AreaDrop (q n (T b)) 1 (width b first g n (T b)) r R)

theorem recover_full (hf : 0 < first) (hD : 0 < D)
    {n : ℕ} {B : ℝ} {g : Lengths} {z : Trials W lo hi}
    (hB : threshold b first C D lo hi n < B) (hi₀ : Clock.h4 (datum n z).val < B)
    (hg : Growth b c C n g)
    (h : recovery hα hu b first D r R n B z g) :
    let q := strip hα hu.le B (T_pos b) n z
    physical hα hu n B z (T b) ∧
    (∀ t ∈ Icc 0 (T b), controlled b first D n g q t) ∧
    Terminal.AreaDrop (q n (T b)) 1 (width b first g n (T b)) r R := by
  have hfull : physical hα hu n B z (T b) := by
    suffices hstep : ∀ s ∈ Ioc 0 (T b), physical hα hu n B z s →
        Clock.h4 (Clock.transported hα hu.le B (datum n z) s) < B by
      obtain ⟨_,he,_,hs⟩ := Clock.bootstrap hα hu.le B (T_pos b) hi₀
        (fun s hs he hp _ => hstep s hs ⟨he,hp⟩)
      exact ⟨he,hs⟩
    intro s hs hp
    have ht : s ∈ Icc 0 (T b) := ⟨hs.1.le,hs.2⟩
    have hv := (h s hs hp).1 s (right_mem_Icc.mpr hs.1.le)
    exact (h4_bound hD hf hg ht hv (a := Schauder.amplitude z)
      (lo := lo) (hi := hi) (fun i => (z.2 i).property)
      (fun i => strip_regular hα hu.le B (T_pos b) n z i ht)
      (Clock.state hα hu.le B (datum n z) s)
      (superposition hα hu.le B (T_pos b) n z ht)).trans_lt hB
  obtain ⟨hv,hd⟩ := h _ (right_mem_Ioc.mpr (T_pos b)) hfull
  exact ⟨hfull,hv,hd rfl⟩

/-- The outstanding finite problem for one row. -/
def update (b first c C D r R : ℝ) (W : ℕ → Window) (lo hi : ℕ → ℝ)
    (n : ℕ) (B : ℝ) : Prop :=
  ∃ F : Trials W lo hi → Trials W lo hi,
    (∀ i x, Continuous fun z => (profile (F z) i).val x) ∧
    (∀ i, Continuous fun z => Schauder.amplitude (F z) i) ∧
    ∀ z, F z = z → ∃ g : Lengths, Growth b c C n g ∧
      (∀ i ≤ n, Schauder.amplitude z i = LayerScale.amplitude α b first g i) ∧
      recovery hα hu b first D r R n B z g

theorem row (hf : 0 < first) (hD : 0 < D) (hW : ∀ i, (W i).profiles.Nonempty)
    (hI : lo ≤ hi) (n : ℕ)
    (h : ∀ B > 0, update hα hu b first c C D r R W lo hi n B) :
    ∃ (B : ℝ) (z : Trials W lo hi) (g : Lengths),
      let q := strip hα hu.le B (T_pos b) n z
      Growth b c C n g ∧
      (∀ i ≤ n, Schauder.amplitude z i = LayerScale.amplitude α b first g i) ∧
      physical hα hu n B z (T b) ∧
      (∀ t ∈ Icc 0 (T b), controlled b first D n g q t) ∧
      Terminal.AreaDrop (q n (T b)) 1 (width b first g n (T b)) r R := by
  obtain ⟨B,hB,hi₀⟩ := datum_bounded (W := W) (lo := lo) (hi := hi) n
    (threshold b first C D lo hi n)
  obtain ⟨F,hq,ha,hh⟩ := h B ((sqrt_nonneg _).trans_lt hB)
  obtain ⟨z,hz⟩ := trial_fixed_point hW hI F hq ha
  obtain ⟨g,hg,he,hr⟩ := hh z hz
  exact ⟨B,z,g,hg,he,recover_full hα hu hf hD hB (hi₀ _) hg hr⟩

def referenceWidth (b first : ℝ) : ℕ → ℝ
  | 0 => first
  | i+1 => w b i

def caps (b first : ℝ) (W : ℕ → Window) : Prop :=
  ∀ m : ℕ, ∃ D > (0:ℝ), ∀ i, ∀ v : List Bool, v.length ≤ m →
    referenceWidth b first i ^ m * (W i).cap v ≤ D * Q b i ^ D

/-- One smooth centered datum, even if the fixed points bear no
compatibility relation across the truncations. -/
theorem from_update (hb : 0 < b) (hf : 0 < first) (hc : 0 < c) (hC : 0 < C)
    (hD : 0 < D) (hr : 0 < r) (hR : 0 < R)
    (hW : ∀ i, (W i).profiles.Nonempty) (h₀ : ∀ i, (0 : Point) ∈ (W i).plateau)
    (hcap : caps b first W) (hI : lo ≤ hi)
    (h : ∀ n, ∀ B > 0, update hα hu b first c C D r R W lo hi n B) :
    ∃ f : Smooth, BlowupAt α (T b) (center f.val) := by
  choose B z g hh using fun n => row hα hu hf hD hW hI n (h n)
  let q := fun n => strip hα hu.le (B n) (T_pos b) n (z n)
  let θ := fun n => Clock.transported hα hu.le (B n) (datum n (z n))
  have hg : ∀ n, Growth b c C n (g n) := fun n => (hh n).1
  have he : StripLimit.Expansion (T b) (amplitudes α b first g) q θ := by
    refine ⟨fun n i _ t ht => strip_regular hα hu.le (B n) (T_pos b) n (z n) i ht, ?_⟩
    intro n t ht x
    apply (superposition hα hu.le (B n) (T_pos b) n (z n) ht x).trans
    refine Finset.sum_congr rfl fun i hi' => ?_
    rw [(hh n).2.1 i (Nat.le_of_lt_succ (Finset.mem_range.mp hi'))]
    rfl
  have hinit : ∀ m, ScaledJets b first g q {0} m := by
    intro m
    obtain ⟨D',hD',hm⟩ := hcap m
    refine ⟨D',hD',?_⟩
    intro n i hi' t ht v hv x hx
    have h₁ : width b first (g n) i 0 = referenceWidth b first i := by
      cases i with
      | zero => rfl
      | succ j => exact (hg n).initial_width (Nat.le_of_succ_le hi')
    rw [mem_singleton_iff] at ht
    rw [ht, h₁]
    apply le_trans _ (hm i v hv)
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg
      (h₁ ▸ ((hg n).width hf hi' (left_mem_Icc.mpr (T_pos _).le)).le) m)
    change |differential v (strip hα hu.le (B n) (T_pos b) n (z n) i 0) x| ≤ _
    rw [strip_initial, ← Real.norm_eq_abs]
    have hj := (jet v (profile (z n) i)).norm_coe_le_norm ⟨x,hx⟩
    rw [jet_eq] at hj
    exact hj.trans (((z n).1 i).property.2.2.2.2 v)
  have hp : ScaledJets b first g q (Icc 0 (T b)) 4 :=
    ⟨D,hD,fun n i hi' t ht => (hh n).2.2.2.1 t ht i hi'⟩
  obtain ⟨f,_,_,_,hbl⟩ := from_lengths hα hu hb hc hC hf hr hR
    (f := fun n => datum n (z n))
    (u := fun n => Clock.physicalVelocity hα hu.le (B n) (datum n (z n)))
    (fun n => (hh n).2.2.1.2) he hg hinit hp
    (fun n i _ => strip_max hα hu.le (B n) (T_pos b) n h₀ (z n) i
      (right_mem_Icc.mpr (T_pos _).le)) (fun n => (hh n).2.2.2.2)
  exact ⟨f,hbl⟩

end GsqgSingular.FiniteHistory

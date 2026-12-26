/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.StripLimitJets
public import GsqgSingular.StripLimitLengths
public import GsqgSingular.FiniteConstruction

@[expose] public section

/-!
# Terminal traces from a continuous finite update

The trial profile is pulled back by the clock flow. Its height remains
bounded by one. Interpolation then supplies every lower derivative
estimate needed for the subcritical traces from the same fourth-order
bound as in the clock bootstrap.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.StripLimit
open SmoothStability SmoothLimit Scales LayerScale Schauder FiniteHistory

variable {α b first c C D r R : ℝ} {W : ℕ → Window} {lo hi : ℕ → ℝ}
variable (hα : 1 < α) (hu : α < 2)

theorem strip_range (B : ℝ) {S : ℝ} (hS : 0 < S) (n : ℕ)
    (z : Trials W lo hi) (i : ℕ) {t : ℝ} (ht : t ∈ Icc 0 S) (x : Point) :
    strip hα hu.le B hS n z i t x ∈ Icc 0 1 := by
  let t' : Icc (0:ℝ) S := ⟨t,ht⟩
  let t₀ : Icc (0:ℝ) S := ⟨0,left_mem_Icc.mpr hS.le⟩
  let φ := Clock.clockFlow hα hu.le B hS (datum n z) t' t₀
  have he : strip hα hu.le B hS n z i t = (profile z i).val ∘ φ :=
    Clock.clockPassive_pullback hα hu.le B hS (datum n z) (profile z i) t'
  rw [he, Function.comp_apply]
  exact (z.1 i).property.1 (φ x)

theorem strip_height (B : ℝ) {S : ℝ} (hS : 0 < S) (n : ℕ)
    (z : Trials W lo hi) (i : ℕ) {t : ℝ} (ht : t ∈ Icc 0 S) (x : Point) :
    |strip hα hu.le B hS n z i t x| ≤ 1 := by
  have h := strip_range hα hu B hS n z i ht x
  rw [abs_of_nonneg h.1]
  exact h.2

/-- Assemble the compactness and trace estimates from the recovered
physical slabs. -/
theorem recovered_estimates (hb : 0 < b) (hf : 0 < first) (hc : 0 < c)
    (hC : 0 < C) (hD : 0 < D) (hcap : caps b first W)
    {B : ℕ → ℝ} {z : ℕ → Trials W lo hi} {g : Rows}
    (hg : ∀ n, Growth b c C n (g n))
    (ha : ∀ n i, i ≤ n → Schauder.amplitude (z n) i = LayerScale.amplitude α b first (g n) i)
    (hs : ∀ n, physical hα hu n (B n) (z n) (T b))
    (hv : ∀ n, ∀ t ∈ Icc 0 (T b), controlled b first D n (g n)
      (strip hα hu.le (B n) (T_pos b) n (z n)) t) :
    let q := fun n => strip hα hu.le (B n) (T_pos b) n (z n)
    let θ := fun n => Clock.transported hα hu.le (B n) (datum n (z n))
    Expansion (T b) (amplitudes α b first g) q θ ∧
    BoundedJets (fun n => datum n (z n)) ∧
    ScaledJets b first g q (Icc 0 (T b)) 4 ∧
    ∀ m ≤ 2, ScaledJets b first g q (Icc 0 (T b)) m := by
  intro q θ
  have he : Expansion (T b) (amplitudes α b first g) q θ := by
    refine ⟨fun n i _ t ht => strip_regular hα hu.le (B n) (T_pos b) n (z n) i ht, ?_⟩
    intro n t ht x
    apply (superposition hα hu.le (B n) (T_pos b) n (z n) ht x).trans
    refine Finset.sum_congr rfl fun i hi' => ?_
    rw [ha n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi'))]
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
    ⟨D,hD,fun n i hi' t ht => hv n t ht i hi'⟩
  exact ⟨he,(initial hb (zero_lt_one.trans hα) hc hC hf hg hinit).bounded
    (fun n => (hs n).2) he,hp,scaledJets_of_four hf he hg
      (fun n i _ _ ht => strip_height hα hu (B n) (T_pos b) n (z n) i ht) hp⟩

/-- Exactly the finite update of FiniteConstruction already gives
the uniform velocity bound and both subcritical traces. -/
theorem from_update_trace (hb : 0 < b) (hf : 0 < first) (hc : 0 < c) (hC : 0 < C)
    (hD : 0 < D) (hr : 0 < r) (hR : 0 < R)
    (hW : ∀ i, (W i).profiles.Nonempty) (h₀ : ∀ i, (0 : Point) ∈ (W i).plateau)
    (hcap : caps b first W) (hI : lo ≤ hi)
    (h : ∀ n, ∀ B > 0, FiniteHistory.update hα hu b first c C D r R W lo hi n B) :
    ∃ f : Smooth, BlowupAt α (T b) (center f.val) ∧
      ∃ χ v, Maximal α (center f.val) χ v ∧ Diverges α χ (T b) ∧
        ∃ A M P, ScalarTrace (T b) χ (Ioo 0 (α-1)) A ∧
          VelocityTrace (T b) v (Ioo 0 1) M P := by
  choose B z g hh using fun n => row hα hu hf hD hW hI n (h n)
  have hg : ∀ n, Growth b c C n (g n) := fun n => (hh n).1
  obtain ⟨he, hinit, hp, hj⟩ := recovered_estimates hα hu hb hf hc hC hD hcap
    (B := B) (z := z) hg (fun n => (hh n).2.1)
    (fun n => (hh n).2.2.1) (fun n => (hh n).2.2.2.1)
  obtain ⟨f,_,_,_,hbl,hrest⟩ := from_lengths_trace_bounded hα hu hb hc hC hf hr hR
    (f := fun n => datum n (z n))
    (u := fun n => Clock.physicalVelocity hα hu.le (B n) (datum n (z n)))
    (fun n => (hh n).2.2.1.2) he hg hinit hp hj
    (fun n i _ => strip_max hα hu.le (B n) (T_pos b) n h₀ (z n) i
      (right_mem_Icc.mpr (T_pos _).le)) (fun n => (hh n).2.2.2.2)
  exact ⟨f,hbl,hrest⟩

end GsqgSingular.StripLimit

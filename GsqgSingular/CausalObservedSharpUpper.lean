/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedSharpTail

@[expose] public section

/-!
# Pointwise control at the peak down to the actual terminal scales
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology Real ContDiff
namespace GsqgSingular.Causal.Observed.EndMap.Sharp

open Scales Terminal LayerScale SmoothStability SmoothLimit StripLimit

variable {α b first c C c' C' r R A D t P : ℝ} {g : Rows} {q : Profile}
  {u : ℕ → Velocity} {θ : ℕ → Path} {f : ℕ → Smooth}
  {p : Smooth} {χ : Path} {v : Velocity} {φ : ℕ → ℕ} {i j n : ℕ}

def Upper (b S : ℝ) (v : Velocity) : Prop :=
  ∃ c > 0, ∃ D > 0, ∀ i t, t ∈ Icc 0 S → ∀ x, coreRadius b c i ≤ ‖x‖ →
    1 + dist (v t x) (v t 0) / ‖x‖ ≤ D * H b i

theorem Upper.scale {a S : ℝ} (ha : 0 < a) (he : a*P = S) (h : Upper b S v) :
    Upper b P (fun t => a • v (a*t)) := by
  obtain ⟨c,hc,D,hD,hd⟩ := h
  refine ⟨c,hc,(1+a)*D,by positivity,?_⟩
  intro i t ht x hx
  have ht' : a*t ∈ Icc 0 S :=
    ⟨mul_nonneg ha.le ht.1,(mul_le_mul_of_nonneg_left ht.2 ha.le).trans_eq he⟩
  have h₁ := hd i (a*t) ht' x hx
  simp only [Pi.smul_apply,dist_eq_norm,← _root_.smul_sub,norm_smul,Real.norm_of_nonneg ha.le]
  rw [← dist_eq_norm,mul_div_assoc,mul_assoc]
  have h₂ := mul_le_mul_of_nonneg_left h₁ ha.le
  have h₃ : 1 ≤ D * H b i := (le_add_of_nonneg_right (div_nonneg dist_nonneg (norm_nonneg _))).trans h₁
  linarith only [h₂,ha,h₃]

theorem old_size {R : ℝ} (hb : 1 ≤ b) (hR : 0 < R)
    (h : RadialOn α b first R n (g n) (q n)) (hi : i ≤ n) (ht : t ∈ Icc 0 (T b)) (x : Point) :
    ‖old α (amplitudes α b first g) q n i t x‖ ≤ (2*R)*H b i * ‖x‖ := by
  unfold old
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (s := Finset.range (i+1))
    (fun j hj => h j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hi) t ht x)) ?_
  rw [← Finset.sum_mul,← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (H_sum_le hb i) hR.le) (norm_nonneg x)).trans_eq ?_
  ring

theorem upper (ha : 1 < α) (hu : α < 2) (hb : 1 ≤ b) (hf : 0 < first) (hc : 0 < c)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n))
    (hj : ∀ m ≤ 2, ScaledJets b first g q (Icc 0 (T b)) m)
    (hrad : ∃ R > 0, ∀ n, RadialOn α b first R n (g n) (q n))
    (hφ : StrictMono φ) (hc' : Tendsto (f ∘ φ) atTop (𝓝 p))
    (hm : Maximal α (center p.val) χ v)
    (hl : lifetime α (center p.val) = ENNReal.ofReal (T b))
    (hv : TendstoUniformly v (v (T b)) (𝓝[<] (T b))) : Upper b (T b) v := by
  obtain ⟨J,hJ,hj'⟩ := tail_gain ha hu (zero_lt_one.trans_le hb) hf hc hs he hg hj
  obtain ⟨R,hR,hr⟩ := hrad
  have hs' (n i) (hi : i ≤ n) (t) (ht : t ∈ Icc 0 (T b)) (x : Point) :
      ‖u n t x‖ ≤ J * coreRadius b c i + (2*R)*H b i * ‖x‖ :=
    (norm_le_norm_sub_add _ _).trans (add_le_add (hj' n i hi t ht x)
      (old_size (g := g) (q := q) hb hR (hr n) hi ht x))
  have hu' (i : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (T b)) (x : Point) :
      ‖v t x‖ ≤ J * coreRadius b c i + (2*R)*H b i * ‖x‖ := by
    obtain ⟨s,hts,hst⟩ := exists_between ht.2
    have hp := ht.1.trans_lt hts
    have ht' : t ∈ Icc 0 s := ⟨ht.1,hts.le⟩
    have hsol := hm.solves s hp
      (((ENNReal.ofReal_lt_ofReal_iff (T_pos b)).mpr hst).trans_eq hl.symm)
    have h' := Shift.solves_sub_const hsol (-mean p.val)
    rw [show (fun x => center p.val x - -mean p.val) = p.val by
      funext x; simp [center]] at h'
    have hlim := SmoothLimit.velocity_limit ha hu.le hc'
      (fun n => Lifetime.restrict (hs (φ n)) hp hst.le) h' ht'
    exact le_of_tendsto (hlim x).norm
      ((hφ.tendsto_atTop.eventually_ge_atTop i).mono fun n hn =>
        hs' (φ n) i hn t (Ico_subset_Icc_self ht) x)
  refine ⟨c,hc,1+2*J+2*R,by positivity,?_⟩
  intro i t ht x hx
  have hw (z : Point) : ‖v t z‖ ≤ J * coreRadius b c i + (2*R)*H b i * ‖z‖ := by
    rcases ht.2.eq_or_lt with h|h
    · subst t
      have ht' : ∀ᶠ s in 𝓝[<] (T b), s ∈ Ico 0 (T b) := Ico_mem_nhdsLT (T_pos b)
      exact le_of_tendsto (hv.tendsto_at z).norm (ht'.mono fun s hs => hu' i s hs z)
    exact hu' i t ⟨ht.1,h⟩ z
  have h₁ := (norm_sub_le _ _).trans (add_le_add (hw x) (hw 0))
  rw [norm_zero,mul_zero,← dist_eq_norm] at h₁
  have hH := one_le_H b i
  have hn := (core_pos b c i).trans_le hx
  rw [← le_sub_iff_add_le',div_le_iff₀ hn]
  linarith only [h₁,mul_le_mul_of_nonneg_left hx hJ.le,
    mul_le_mul_of_nonneg_right hH hn.le,mul_le_mul_of_nonneg_right hH (mul_pos hJ hn).le]

end GsqgSingular.Causal.Observed.EndMap.Sharp

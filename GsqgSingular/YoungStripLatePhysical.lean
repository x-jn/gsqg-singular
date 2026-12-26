/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripLateSeries
public import GsqgSingular.YoungStripLateModes
public import GsqgSingular.PreparedYoungRecovery

@[expose] public section

/-!
# The complete physical period cell of the moving exterior graph

The support condition controls every translated copy, including at both
endpoints. We recover reality and parity at the exact Fourier atoms.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Horizontal.Capped MeasureTheory
open PreparedYoung (mesh narrow confined)
open scoped ComplexConjugate Real

namespace Late

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {W : Weights T} {ε α d lo ρ K R x y : ℝ} {m : ℕ}
    {F : T → Field} {a b : T → ℝ} {A : ℤ → ℝ}

theorem outside {p : ℝ} (hp : 0 < p) (hx : |x| ≤ p) {n : ℤ} (hn : n ≠ 0) :
    p ≤ |x + n * (2*p)| := by
  have ht : 1 ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have h := abs_sub (x+n*(2*p)) x
  rw [add_sub_cancel_left,abs_mul,abs_of_pos (show 0 < 2*p by positivity)] at h
  linarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ 2*p by positivity)]

theorem cell_sum {f : Field} {k : ℝ} (ha : 1 < α) (hb : α < 2) (hd : 8 ≤ d)
    (hi : Integrable f) (hf : narrow f) (hs : confined R f)
    (hy : 1/2 ≤ |y|) (hy' : |y| ≤ 3/2)
    (hk : 0 < k) (hr : d+R ≤ π/k) (hx : |x| ≤ π/k) :
    HasSum (fun j => PreparedYoung.mode α d k f j y * PreparedOld.phase k j x)
      (PreparedYoung.potential α d f (x,y):ℂ) := by
  have h := PreparedYoung.mode_periodization ha hb hd hi hf hs hy hy' hk x
  rw [tsum_eq_single 0] at h
  · simpa using h
  · intro n hn
    have ho : d+R ≤ |x+n*(2*π/k)| := by
      rw [mul_div_assoc]
      exact hr.trans (outside (by positivity) hx hn)
    rw [PreparedYoung.potential_zero α (by linarith) hs (z := (x+n*(2*π/k),y)) ho,
      Complex.ofReal_zero]

theorem eval_hermitian {K : ℝ≥0∞} (u : Space G K W (domain ε) m)
    (t : T) (y : domain ε) (h : ∀ j, atom u t y (-j) = conj (atom u t y j)) (x : ℝ) :
    eval G K W m x t y u = ((eval G K W m x t y u).re:ℂ) := by
  have hc : eval G K W m x t y u = conj (eval G K W m x t y u) := by
    rw [← (eval_hasSum u t y x).tsum_eq,Complex.conj_tsum,← (Equiv.neg ℤ).tsum_eq]
    exact tsum_congr fun j => by rw [Equiv.neg_apply,phase_conj,h,map_mul]
  have hi := congrArg Complex.im hc
  rw [Complex.conj_im] at hi
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)

namespace Window

variable (P : Window W ε α d lo ρ K R)
    (h : Input G (ENNReal.ofReal K) W ε m (modes α d G F a b) A)
    {u : Space G (ENNReal.ofReal K) W (domain ε) m} {v : ℝ}

include P
theorem shifted (hu : ‖u‖ ≤ 1/32) (t : T) (y : domain ε)
    (he : eval G (ENNReal.ofReal K) W m x t y u = (v:ℂ)) :
    1/2 ≤ |y.val+v| ∧ |y.val+v| ≤ 3/2 := by
  have hv : ‖(v : ℂ)‖ ≤ 1/32 := by
    rw [← he]
    exact (eval_le _ _ _ _).trans (by rw [P.time,one_mul]; exact hu)
  have hy : ((y.val+v : ℝ) : ℂ) ∈ PeriodicYoung.target := by
    apply circle_inside P.upper y.property
    rw [mem_closedBall_iff_norm,Complex.ofReal_add,add_sub_cancel_left]
    linarith
  simp only [PeriodicYoung.target,mem_ofPred_eq,Complex.ofReal_re] at hy
  exact ⟨hy.1,hy.2.1⟩

include h
theorem eval_cell (hu : ‖u‖ ≤ 1/32) (t : T) (y : domain ε)
    (he : eval G (ENNReal.ofReal K) W m x t y u = (v:ℂ))
    (ha : 0 < a t) (hi : Integrable (F t)) (hf : narrow (F t)) (hs : confined R (F t))
    (hr : d+R ≤ π/mesh G (a t)) (hx : |x| ≤ π*G.N) :
    eval G (ENNReal.ofReal K) W m x t y (h.compose u) =
      ((b t * PreparedYoung.potential α d (F t) (x/a t,y.val+v):ℝ):ℂ) := by
  have hy := P.shifted hu t y he
  have hx' : |x/a t| ≤ π/mesh G (a t) := by
    rw [abs_div,abs_of_pos ha,mesh,div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right hx ha.le
  have hz := cell_sum P.lower P.singular P.large hi hf hs hy.1 hy.2
    (PreparedYoung.mesh_pos G ha) hr hx'
  rw [h.eval_compose hu,he,← Complex.ofReal_add,Complex.ofReal_mul,
    ← (hz.mul_left (b t:ℂ)).tsum_eq]
  refine tsum_congr fun j => ?_
  have hp : PreparedOld.phase (mesh G (a t)) j (x/a t) = phase G j x := by
    rw [PreparedOld.phase,phase,PreparedYoung.mesh_freq,
      show a t*G.freq j*(x/a t) = G.freq j*x by field_simp]
  rw [hp]
  unfold modes PreparedYoung.coeff
  ring


theorem atom_hermitian (hu : ‖u‖ ≤ 1/32) (t : T) (y : domain ε)
    (ho : ∀ j, atom u t y (-j) = conj (atom u t y j)) (hf : narrow (F t)) (j : ℤ) :
    atom (h.compose u) t y (-j) = conj (atom (h.compose u) t y j) := by
  refine atom_conj _ _ _ (fun x => ?_) j
  have he := eval_hermitian u t y ho x
  have hy := P.shifted hu t y he
  rw [h.eval_compose hu,he,← Complex.ofReal_add,Complex.conj_tsum,← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun i => ?_
  simp only [Equiv.neg_apply,map_mul,← phase_conj,modes,PreparedYoung.coeff,
    Complex.conj_ofReal,PreparedYoung.mode_conj P.lower P.singular P.large hf hy.1 hy.2,
    neg_neg]

omit P in
theorem atom_symmetric (hu : ‖u‖ ≤ 1/32) (t : T) (y : domain ε)
    (ho : ∀ j, atom u t (flip y) (-j) = -atom u t y j) (hf : narrow (F t))
    (hs : ∀ q, F t (-q) = F t q) (j : ℤ) :
    atom (h.compose u) t (flip y) (-j) = atom (h.compose u) t y j := by
  refine atom_even _ _ _ (fun x => ?_) j
  rw [h.eval_compose hu,h.eval_compose hu,← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun i => ?_
  rw [Equiv.neg_apply,phase_flip,eval_odd u t y ho x]
  have hflip : (flip y).val = -y.val := rfl
  rw [hflip,Complex.ofReal_neg,← neg_add]
  simp only [modes,PreparedYoung.coeff,PreparedYoung.mode_even _ _ _ hf hs,neg_neg]

end Window
end Late
end GsqgSingular.YoungStrip


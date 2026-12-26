/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszIndependent
public import GsqgSingular.RieszLatticeEdge

@[expose] public section

/-!
# Simultaneous physical instability at all growing lattice modes

For a fixed large period, the positive integer blocks with a growing
real graph mode form precisely the initial interval stated below.
Every such block supplies two linearly independent real solutions of
the scalar linearization. The result makes no completeness claim on
the spectrum of the complex scalar generator.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Riesz
open Band (Scales Bump density kc)

variable {α R ε c L δ : ℝ} {φ : ℝ → ℝ}

def latticeCount (c δ : ℝ) := ⌈c/δ⌉₊ - 1

theorem latticeCount_lt (hδ : 0 < δ) (i : Fin (latticeCount c δ)) :
    δ * (i.val+1:ℝ) < c := by
  have hi := i.isLt
  unfold latticeCount at hi
  have h := Nat.lt_ceil.mp (show i.val+1 < ⌈c/δ⌉₊ by omega)
  rw [Nat.cast_add,Nat.cast_one,lt_div_iff₀ hδ,mul_comm] at h
  exact h

theorem latticeCount_iff (hδ : 0 < δ) {n : ℕ} (hn : 0 < n) :
    δ*n < c ↔ n ≤ latticeCount c δ := by
  rw [mul_comm,← lt_div_iff₀ hδ,← Nat.lt_ceil,latticeCount]
  omega

theorem counted_modes (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hL : 10*π < L) (hδ : 0 < δ) (hper : δ*L = 2*π) (hc : 0 < c)
    (h : ∀ n : ℕ, 0 < n → δ*n < c →
      Growing (density φ) (periodicWeak (density φ) α L (δ*n))) :
    let I := Fin (latticeCount c δ)
    ∃ (w : I ⊕ I → Path) (v : I ⊕ I → Velocity) (r : I ⊕ I → ℝ),
      (∀ i, LinearizedScalar α (steadyScalar φ α L δ) (steadyVelocity φ α L δ) (w i) (v i)) ∧
      (∀ i, 0 < r i) ∧ (∀ i t, w i t = exp (r i*t) • w i 0) ∧
      (∀ i, ∃ z, Tendsto (fun t => |w i t z|) atTop atTop) ∧
      (∀ t, LinearIndependent ℝ (fun i => w i t)) := by
  intro I
  let n (i : I) : ℤ := i.val+1
  have hi : Function.Injective n := by
    intro i j he
    apply Fin.ext
    exact_mod_cast add_right_cancel (show (i.val:ℤ)+1 = (j.val:ℤ)+1 from he)
  have hn (i : I) : δ*n i ∈ Ioc 0 c := by
    unfold n
    rw [Int.cast_add,Int.cast_natCast,Int.cast_one]
    exact ⟨by positivity,(latticeCount_lt hδ i).le⟩
  have hm (i : I) : PhysicalGrowth φ α L δ ε (n i) := by
    have h₀ : Growing (density φ) (periodicWeak (density φ) α L (δ*n i)) := by
      have hh := h (i.val+1) (Nat.succ_pos _) (by
        rw [Nat.cast_add,Nat.cast_one]; exact latticeCount_lt hδ i)
      simpa only [n,Int.cast_add,Int.cast_natCast,Int.cast_one,Nat.cast_add,Nat.cast_one] using hh
    obtain ⟨a,x,y,hp,hx,hg⟩ := h₀
    exact ⟨a,hp,hg.physical ha hu hL hδ hper (hn i).1 hp hx s p⟩
  choose a ha' hv using hm
  obtain ⟨w,v,hs,he,hz,hli⟩ := paired_modes ha hu s p (by linarith [two_le_pi]) hδ hper
    hc n hi hn a hv
  refine ⟨w,v,Sum.elim (fun i => δ*n i*a i) (fun i => δ*n i*a i),hs,?_,he,hz,hli⟩
  rintro (i|i) <;> exact mul_pos (hn i).1 (ha' i)

theorem lattice_physical (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)] :
    let b := kc (density φ) (α-1) 0
    ∃ C > 0, ∀ᶠ L : ℝ in atTop,
      let δ := 2*π/L
      let f := steadyScalar φ α L δ
      let u := steadyVelocity φ α L δ
      0 < δ ∧ δ*L = 2*π ∧ mean f = 0 ∧ Function.Even f ∧
      (∀ T : ℝ, 0 < T → Solves α f T (fun _ => f) (fun _ => u)) ∧
      0 < (fderiv ℝ u 0 (0,1)).1 ∧
      ∃ c > 0, |c-b| ≤ C*δ^(α+1) ∧
        (∀ n : ℕ, 0 < n →
          let P := periodicWeak (density φ) α L (δ*n)
          (Growing (density φ) P ↔ n ≤ latticeCount c δ) ∧
            (Growing (density φ) P → SimpleGrowth (density φ) P)) ∧
        let I := Fin (latticeCount c δ)
        ∃ (w : I ⊕ I → Path) (v : I ⊕ I → Velocity) (r : I ⊕ I → ℝ),
          (∀ i, LinearizedScalar α f u (w i) (v i)) ∧
          (∀ i, 0 < r i) ∧ (∀ i t, w i t = exp (r i*t) • w i 0) ∧
          (∀ i, ∃ z, Tendsto (fun t => |w i t z|) atTop atTop) ∧
          (∀ t, LinearIndependent ℝ (fun i => w i t)) := by
  intro b
  obtain ⟨C,hC,h⟩ := lattice_cutoff ha hu s p
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop (10*π),positive_shear ha hu s p] with L hl hL hβ
  intro δ f u
  have hL' : 10 < L := by linarith [two_le_pi]
  have hδ : 0 < δ := div_pos two_pi_pos (by linarith)
  have hper : δ*L = 2*π := div_mul_cancel₀ _ (by linarith)
  obtain ⟨c,hc,hw,ht⟩ := hl δ hδ hper
  refine ⟨hδ,hper,steady_mean hL' hδ hper s.thin p,steady_even _ _ _ _,
    fun T hT => steady_solves ha hu hL' hδ hper s.thin p hT,?_,c,hc,hw,?_,
    counted_modes ha hu s p hL hδ hper hc (fun n hn => (ht n hn).1.mpr)⟩
  · unfold u
    rw [steady_matrix ha hu hL hδ hper s p]
    simp only [mul_one]
    exact (half_pos (Band.beta_pos s p.profile)).trans hβ
  intro n hn
  exact ⟨(ht n hn).1.trans (latticeCount_iff hδ hn),(ht n hn).2⟩

end GsqgSingular.Riesz

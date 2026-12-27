import Dual

/- Nechita and Laurent, arXiv:2612.36545v1, Lemma 5.2.
   Recover a convex combination of signs by finite-dimensional separation. -/
noncomputable section
def sixCut {g : ℕ} (C : Matrix (Fin g) (Fin g) ℝ) : Prop :=
  ∃ w : (Fin g → Bool) → ℝ, (∀ s, 0 ≤ w s) ∧ (∑ s, w s) = 1 ∧
    ∀ i j, C i j = ∑ s, w s * sixSign (s i) * sixSign (s j)

namespace ElliptopeSix
open Finset SixAxes

def vertex (e : S) : Mat := fun i j => sixSign (e i) * sixSign (e j)

lemma as_weights (C : Matrix I I ℝ) (h : (fun i j => C i j) ∈
    convexHull ℝ (Set.range vertex)) : sixCut C := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at h
  obtain ⟨s,w,hw,ht,he⟩ := h
  rw [affineCombination_eq_linear_combination _ _ _ ht] at he
  refine ⟨fun e => if e ∈ s then w e else 0,?_,?_,?_⟩
  · intro e
    change 0 ≤ if e ∈ s then w e else 0
    split
    · exact hw _ ‹_›
    · exact le_rfl
  · simpa [← sum_filter] using ht
  intro i j
  have ha := congrFun (congrFun he i) j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,vertex] at ha
  rw [← ha]
  simp [ite_mul,mul_assoc]

lemma represent (L : StrongDual ℝ Mat) :
    ∃ A : Mat, ∀ B : Mat, L B = ∑ i, ∑ j, B i j * A i j := by
  let E : I → I → Mat := fun i j a b => if i=a ∧ j=b then 1 else 0
  refine ⟨fun i j => L (E i j),fun B => ?_⟩
  have he : (∑ i, ∑ j, B i j • E i j) = B := by
    funext a b
    simp [Finset.sum_apply,Pi.smul_apply,E,ite_and]
  calc
    _ = L (∑ i, ∑ j, B i j • E i j) := congrArg L he.symm
    _ = _ := by simp [map_sum]

theorem cut_of_dual (cov : Cover) (C : Matrix I I ℝ) (hd : ∀ i, C i i = 1)
    (hs : ∀ i j, C i j = C j i)
    (ha : ∀ b : I → ℤ, 3 ≤ ∑ i, b i ^ 2 → 0 ≤ obj (-1) (outer b) (fun i j => C i j)) :
    sixCut C := by
  apply as_weights
  by_contra hn
  obtain ⟨L,t,ht,hL⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((Set.finite_range vertex).isCompact_convexHull ℝ).isClosed hn
  obtain ⟨A,hA⟩ := represent L
  have hp (e : S) : 0 ≤ q (-t) A e := by
    have hh := hL _ (subset_convexHull ℝ _ (Set.mem_range_self (f := vertex) e))
    rw [hA] at hh
    unfold q
    change t < ∑ i, ∑ j, sixSign (e i) * sixSign (e j) * A i j at hh
    linarith only [hh]
  have hh := dual cov (fun i j => C i j) hd hs ha (-t) A hp
  rw [hA] at ht
  unfold obj at hh
  linarith only [ht,hh]

theorem contraction_six (cov : Cover) (X : Matrix I I ℝ) (hx : X.PosSemidef)
    (hd : ∀ i, X i i = 1) : sixCut ((1/3 : ℝ) • 1 + (2/3 : ℝ) • X) := by
  apply cut_of_dual cov
  · intro i
    norm_num [hd]
  · intro i j
    have hs : X j i = X i j := by simpa using hx.isHermitian.apply i j
    simp only [Matrix.add_apply,Matrix.smul_apply, Matrix.one_apply,hs,eq_comm]
  intro b hb
  let v : I → ℝ := fun i => b i
  have hh : 3 ≤ ∑ i, v i ^ 2 := by unfold v; exact_mod_cast hb
  have hp : 0 ≤ ∑ i, ∑ j, v i * X i j * v j := by
    simpa [Matrix.mulVec,dotProduct,mul_sum,mul_assoc] using hx.dotProduct_mulVec_nonneg v
  have he : obj (-1) (outer b)
      (fun i j => ((1/3 : ℝ) • (1 : Matrix I I ℝ) + (2/3 : ℝ) • X) i j) =
      -1 + (1/3) * (∑ i, v i ^ 2) + (2/3) * (∑ i, ∑ j, v i * X i j * v j) := by
    rw [obj,add_assoc, mul_sum,mul_sum,← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    conv_rhs =>
      lhs
      rw [show 1 / 3 * v i ^ 2 = ∑ j : I, (if i = j then 1/3 * v i ^ 2 else 0) by simp]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst j; simp [outer,v]; ring
    · simp [outer,v,h]; ring
  rw [he]
  linarith only [hh,hp]

end ElliptopeSix
end

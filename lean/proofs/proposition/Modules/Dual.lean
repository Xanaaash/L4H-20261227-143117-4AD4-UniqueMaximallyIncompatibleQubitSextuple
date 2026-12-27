import Mathlib

def sixSign (b : Bool) : ℝ := if b then 1 else -1

/- Nechita & Laurent arXiv:2612.36545v1, Theorem 5.3 (5.8).
   Dualize Lemma 5.2 on the cone of quadratics nonnegative on the sign cube.
   No spectral theorem or polyhedral duality is needed. -/
noncomputable section
namespace SixAxes
open Finset
abbrev I := Fin 6
abbrev S := I → Bool
abbrev Mat := I → I → ℝ
abbrev Family := Fin 6 → Fin 3 → ℝ

def zz (e : S) (i : I) : ℤ := if e i then 1 else -1
def neg (e : S) : S := fun i => !(e i)
def q (c : ℝ) (A : Mat) (e : S) :=
  c + ∑ i, ∑ j, sixSign (e i) * sixSign (e j) * A i j
def obj (c : ℝ) (A D : Mat) := c + ∑ i, ∑ j, D i j * A i j
def atom (b : I → ℤ) (e : S) : ℤ := (∑ i, zz e i * b i)^2 - 1
def outer (b : I → ℤ) : Mat := fun i j => (b i : ℝ) * b j

-- Only a finite, integral condition remains. Fold antipodal pairs together.
def Alternative (U : Finset S) : Prop :=
  (∃ b : I → ℤ, (∀ i, |b i| ≤ 2) ∧ 3 ≤ ∑ i, b i ^ 2 ∧
    (∀ e, 0 ≤ atom b e) ∧ (∃ e, 0 < atom b e) ∧ (∀ e, 0 < atom b e → e ∈ U)) ∨
  (∃ z : S → ℤ, (∀ e, |z e| ≤ 1000000) ∧ (∑ e, z e) = 0 ∧
    (∀ i j, ∑ e, z e * zz e i * zz e j = 0) ∧
    (∀ e ∈ U, 0 ≤ z e) ∧ ∃ e ∈ U, 0 < z e)

def Cover : Prop := ∀ U : Finset S, U.Nonempty → (∀ e ∈ U, neg e ∈ U) → Alternative U

-- Sound rules for replaying a finite cover certificate.
def Safe (X : Finset S) : Prop :=
  ∀ U : Finset S, U ⊆ X → U.Nonempty → (∀ e ∈ U, neg e ∈ U) → Alternative U

lemma top_cover (h : Safe univ) : Cover :=
  fun U => h U (subset_univ _)

lemma empty_safe : Safe ∅ := by
  rintro U h ⟨e,he⟩
  exact False.elim (notMem_empty e (h he))

lemma prune {X Y : Finset S} (z : S → ℤ) (hb : ∀ e, |z e| ≤ 1000000)
    (h0 : (∑ e, z e) = 0) (h2 : ∀ i j, ∑ e, z e * zz e i * zz e j = 0)
    (hn : ∀ e ∈ X, 0 ≤ z e) (hy : ∀ e ∈ X, z e = 0 → e ∈ Y)
    (next : Safe Y) : Safe X := by
  intro U sub ne sym
  by_cases he : ∃ e ∈ U, 0 < z e
  · exact Or.inr ⟨z,hb,h0,h2,fun e h => hn e (sub h),he⟩
  push Not at he
  exact next U (fun e h => hy e (sub h) ((he e h).antisymm (hn e (sub h)))) ne sym

lemma split_atom {X : Finset S} (b : I → ℤ) (hb : ∀ i, |b i| ≤ 2)
    (hn : 3 ≤ ∑ i, b i ^ 2) (hp : ∀ e, 0 ≤ atom b e) (he : ∃ e, 0 < atom b e)
    (next : ∀ e, 0 < atom b e → Safe ((X.erase e).erase (neg e))) : Safe X := by
  intro U sub ne sym
  by_cases h : ∀ e, 0 < atom b e → e ∈ U
  · exact Or.inl ⟨b,hb,hn,hp,he,h⟩
  push Not at h
  obtain ⟨e,hes,hu⟩ := h
  refine next e hes U ?_ ne sym
  intro f hf
  refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_,sub hf⟩⟩
  · rintro rfl
    have hh := sym _ hf
    have hneg : neg (neg e) = e := by funext i; simp [neg]
    exact hu (hneg ▸ hh)
  · rintro rfl
    contradiction

lemma transport {X Y : Finset S} (T : S ≃ S) (p : I ≃ I) (m : I → ℤ)
    (hm : ∀ i, |m i| = 1) (ht : ∀ e i, zz (T e) i = m i * zz e (p i))
    (hc : ∀ e, T (neg e) = neg (T e)) (hxy : ∀ e ∈ X, T e ∈ Y)
    (next : Safe Y) : Safe X := by
  intro U sub ne sym
  have hh : Alternative (U.image T) := by
    refine next _ (image_subset_iff.mpr fun e h => hxy e (sub h)) (ne.image _) ?_
    intro f hf
    obtain ⟨e,h,rfl⟩ := mem_image.mp hf
    rw [← hc]
    exact mem_image_of_mem T (sym e h)
  have hm2 (i) : m i ^ 2 = 1 := by rw [← sq_abs,hm,one_pow]
  rcases hh with ⟨b,hb,hn,hp,he,hu⟩ | ⟨z,hb,h0,h2,hp,he⟩
  · let d (i : I) := m (p.symm i) * b (p.symm i)
    have eq (e : S) : atom d e = atom b (T e) := by
      unfold atom
      rw [← Equiv.sum_comp p (fun i => zz e i * d i)]
      simp only [d,Equiv.symm_apply_apply,ht]
      congr 2
      exact sum_congr rfl fun i _ => by ring
    refine Or.inl ⟨d,?_,?_,fun e => (eq e).symm ▸ hp (T e),?_,?_⟩
    · intro i
      simpa only [d,abs_mul,hm,one_mul] using hb (p.symm i)
    · rw [← Equiv.sum_comp p (fun i => d i ^ 2)]
      simpa only [d,Equiv.symm_apply_apply,mul_pow,hm2,one_mul] using hn
    · obtain ⟨e,he⟩ := he
      exact ⟨T.symm e,by rwa [eq,T.apply_symm_apply]⟩
    intro e h
    rw [eq] at h
    obtain ⟨j,hj,hj'⟩ := mem_image.mp (hu _ h)
    exact T.injective hj' ▸ hj
  obtain ⟨f,hf,hf'⟩ := he
  obtain ⟨e,he,rfl⟩ := mem_image.mp hf
  refine Or.inr ⟨fun s => z (T s),fun s => hb _, (Equiv.sum_comp T z).trans h0,?_,
    fun s h => hp _ (mem_image_of_mem T h),e,he,hf'⟩
  intro i j
  obtain ⟨i,rfl⟩ := p.surjective i
  obtain ⟨j,rfl⟩ := p.surjective j
  have hh' := (Equiv.sum_comp T (fun f => z f * zz f i * zz f j)).trans (h2 i j)
  calc
    _ = (m i * m j) * ∑ s, z (T s) * zz (T s) i * zz (T s) j := by
      rw [mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [ht,ht]
      linear_combination -z (T s) * zz s (p i) * zz s (p j) * (m j)^2 * hm2 i -
        z (T s) * zz s (p i) * zz s (p j) * hm2 j
    _ = 0 := by rw [hh',mul_zero]

lemma cast_sign (e : S) (i : I) : (zz e i : ℝ) = sixSign (e i) := by
  simp [zz, sixSign]

lemma q_neg (c : ℝ) (A : Mat) (e : S) : q c A (neg e) = q c A e := by
  have h (i : I) : sixSign (neg e i) = -sixSign (e i) := by
    unfold neg sixSign
    cases e i <;> norm_num
  simp only [q,h,neg_mul_neg]

lemma atom_q (b : I → ℤ) (e : S) :
    q (-1) (outer b) e = (atom b e : ℝ) := by
  simp only [q,outer,atom,Int.cast_sub,Int.cast_pow,Int.cast_sum,Int.cast_mul,
    cast_sign,Int.cast_one]
  simp only [pow_two,sum_mul_sum,sub_eq_add_neg]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma cancel (c : ℝ) (A : Mat) (z : S → ℤ) (h0 : ∑ e, z e = 0)
    (h2 : ∀ i j, ∑ e, z e * zz e i * zz e j = 0) :
    ∑ e, (z e : ℝ) * q c A e = 0 := by
  have ht : ∑ e, (z e : ℝ) = 0 := by exact_mod_cast h0
  have hh (i j : I) : ∑ e, (z e : ℝ) * sixSign (e i) * sixSign (e j) = 0 := by
    simp only [← cast_sign]
    exact_mod_cast h2 i j
  simp only [q,mul_add,mul_sum,sum_add_distrib]
  rw [← sum_mul,ht,zero_mul,zero_add,sum_comm]
  refine sum_eq_zero fun i _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  simp only [← mul_assoc,← sum_mul,hh,zero_mul]

def flip (i : I) (e : S) : S := fun k => if k=i then !(e k) else e k

lemma flip_diff (c : ℝ) (A : Mat) (i : I) (e : S) :
    q c A e - q c A (flip i e) =
      ∑ j, if j = i then 0 else 2 * sixSign (e i) * sixSign (e j) * (A i j + A j i) := by
  have h (k : I) : sixSign (flip i e k) = if k = i then -sixSign (e k) else sixSign (e k) := by
    by_cases hk : k=i
    · subst k; cases h' : e i <;> norm_num [flip,sixSign,h']
    simp [flip,hk]
  let f (k l : I) := if k = i ∧ l ≠ i then 2 * sixSign (e k) * sixSign (e l) * A k l else 0
  let g (k l : I) := if l = i ∧ k ≠ i then 2 * sixSign (e k) * sixSign (e l) * A k l else 0
  have hd (k l : I) : sixSign (e k) * sixSign (e l) * A k l -
      sixSign (flip i e k) * sixSign (flip i e l) * A k l = f k l + g k l := by
    rw [h,h]
    by_cases hk : k=i <;> by_cases hl : l=i <;> simp [f,g,hk,hl] <;> ring
  rw [q,q,add_sub_add_left_eq_sub,← sum_sub_distrib]
  simp_rw [← sum_sub_distrib,hd,sum_add_distrib]
  rw [sum_comm (f := f),← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j=i <;> simp [f,g,hj]
  ring

lemma zero_obj (c : ℝ) (A D : Mat) (hd : ∀ i, D i i = 1)
    (hs : ∀ i j, D i j = D j i) (h : ∀ e, q c A e = 0) :
    obj c A D = 0 := by
  have hr (i : I) (e : S) :
      (∑ j, if j = i then 0 else 2 * sixSign (e i) * sixSign (e j) * (A i j + A j i)) = 0 := by
    rw [← flip_diff,h,h,sub_zero]
  have ha (i j : I) (hne : j ≠ i) : A i j + A j i = 0 := by
    have ht := sub_eq_zero.mpr ((hr i (fun _ => true)).trans (hr i (fun k => decide (k ≠ j))).symm)
    rw [← sum_sub_distrib, sum_eq_single j] at ht
    · norm_num [hne,Ne.symm hne,sixSign] at ht
      linarith
    · intro k _ hk
      simp [hk,Ne.symm hne]
    · simp
  have eq (i j : I) : D i j * A i j + D j i * A j i = A i j + A j i := by
    by_cases he : j = i
    · subst j; simp [hd]
    rw [hs j i,← mul_add,ha i j he,mul_zero]
  have hh := sum_congr (s₁ := univ) rfl fun i _ =>
    sum_congr (s₁ := univ) rfl fun j _ => eq i j
  simp only [sum_add_distrib] at hh
  rw [sum_comm (f := fun i j => D j i * A j i),sum_comm (f := fun i j => A j i)] at hh
  have he := h (fun _ => true)
  simp [q,sixSign] at he
  unfold obj
  linarith

lemma obj_sub (c d t : ℝ) (A B D : Mat) :
    obj (c - t*d) (fun i j => A i j - t * B i j) D =
      obj c A D - t * obj d B D := by
  simp only [obj,mul_add,mul_sum,mul_sub,sum_sub_distrib]
  have he (i j : I) : D i j * (t * B i j) = t * (D i j * B i j) := by ring
  simp only [he]
  ring

lemma dual (cov : Cover) (D : Mat) (hd : ∀ i, D i i = 1)
    (hs : ∀ i j, D i j = D j i)
    (ha : ∀ b : I → ℤ, 3 ≤ ∑ i, b i ^ 2 → 0 ≤ obj (-1) (outer b) D)
    (c : ℝ) (A : Mat) (h : ∀ e, 0 ≤ q c A e) : 0 ≤ obj c A D := by
  classical
  let supp (a : ℝ) (B : Mat) := univ.filter fun e => 0 < q a B e
  suffices hh : ∀ n : ℕ, ∀ a B, (supp a B).card = n →
      (∀ e, 0 ≤ q a B e) → 0 ≤ obj a B D from hh _ c A rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a B hn hp
    by_cases h0 : ∀ e, q a B e = 0
    · exact (zero_obj a B D hd hs h0).ge
    have ex : (supp a B).Nonempty := by
      push Not at h0
      obtain ⟨e,he⟩ := h0
      exact ⟨e,mem_filter.mpr ⟨mem_univ _,(hp e).lt_of_ne he.symm⟩⟩
    have sym : ∀ e ∈ supp a B, neg e ∈ supp a B := by
      simp only [supp,mem_filter,mem_univ,true_and,q_neg,imp_self,implies_true]
    rcases cov _ ex sym with ⟨b,_,hb,hw,hw',sub⟩ | ⟨z,_,hz,hz',hnn,e,he,he'⟩
    · let r := q (-1) (outer b)
      have hr (e) : 0 ≤ r e := by
        unfold r
        rw [atom_q]
        exact_mod_cast hw e
      have hx : (supp (-1) (outer b)).Nonempty := by
        obtain ⟨e,he⟩ := hw'
        exact ⟨e,mem_filter.mpr ⟨mem_univ _,by rw [atom_q]; exact_mod_cast he⟩⟩
      have incl (e) (he : 0 < r e) : 0 < q a B e := by
        unfold r at he
        rw [atom_q] at he
        exact (mem_filter.mp (sub e (by exact_mod_cast he))).2
      obtain ⟨v,hv,hmin⟩ := exists_min_image _ (fun e => q a B e / r e) hx
      have hvp : 0 < r v := (mem_filter.mp hv).2
      let t := q a B v / r v
      have ht : 0 < t := div_pos (incl v hvp) hvp
      let a' := a - t * (-1)
      let B' : Mat := fun i j => B i j - t * outer b i j
      have eq (e) : q a' B' e = q a B e - t * r e :=
        obj_sub a (-1) t B (outer b) (fun i j => sixSign (e i) * sixSign (e j))
      have nn (e) : 0 ≤ q a' B' e := by
        rw [eq,sub_nonneg]
        rcases (hr e).eq_or_lt with he|he
        · rw [← he,mul_zero]; exact hp e
        exact (le_div_iff₀ he).mp (hmin e (mem_filter.mpr ⟨mem_univ _,he⟩))
      have ss : supp a' B' ⊂ supp a B := by
        constructor
        · intro e he
          have he' := (mem_filter.mp he).2
          rw [eq] at he'
          exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt
            (mul_nonneg ht.le (hr e)) (sub_pos.mp he')⟩
        intro hh
        have hh' := (mem_filter.mp (hh (mem_filter.mpr ⟨mem_univ v,incl v hvp⟩))).2
        rw [eq,show t * r v = q a B v from div_mul_cancel₀ _ hvp.ne',sub_self] at hh'
        exact (lt_irrefl _) hh'
      have hi := ih _ ((card_lt_card ss).trans_eq hn) a' B' rfl nn
      unfold a' B' at hi
      rw [obj_sub] at hi
      exact le_trans (mul_nonneg ht.le (ha b hb)) (sub_nonneg.mp hi)
    · have nn (v : S) (_ : v ∈ univ) : 0 ≤ (z v : ℝ) * q a B v := by
        rcases (hp v).eq_or_lt with hv|hv
        · rw [← hv,mul_zero]
        apply mul_nonneg _ hv.le
        exact_mod_cast hnn v (mem_filter.mpr ⟨mem_univ _,hv⟩)
      have pp : 0 < (z e : ℝ) * q a B e :=
        mul_pos (by exact_mod_cast he') (mem_filter.mp he).2
      exact False.elim ((sum_pos' nn ⟨e,mem_univ _,pp⟩).ne (cancel a B z hz hz').symm)
end SixAxes
end

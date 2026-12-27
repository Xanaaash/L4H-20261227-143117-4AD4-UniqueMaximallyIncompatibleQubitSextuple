import Target
import Contraction

/- Ion Nechita and Monique Laurent, arXiv:2612.36545v1, Remark 5.6.
   Reduce the rigidity question to the polar description of CUT6. -/
namespace Rigidity
open Finset
abbrev V := Fin 3 → ℝ
abbrev I := Fin 6
abbrev Family := I → V

noncomputable def r := Real.sqrt 2
lemma rpos : 0 < r := by unfold r; positivity
lemma rsq : r^2 = 2 := Real.sq_sqrt (by norm_num)
lemma sym (a b : V) : blochDot a b = blochDot b a :=
  sum_congr rfl fun _ _ => mul_comm _ _

noncomputable def basis (a b : V) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun k => ![(a k + b k)/r, (a k - b k)/r,
    (![a 1*b 2-a 2*b 1, a 2*b 0-a 0*b 2, a 0*b 1-a 1*b 0] : V) k]

lemma orthogonal {a b : V} (ha : blochDot a a = 1) (hb : blochDot b b = 1)
    (hab : blochDot a b = 0) : (basis a b).transpose * basis a b = 1 := by
  have cross : (a 1*b 2-a 2*b 1)^2 + (a 2*b 0-a 0*b 2)^2 + (a 0*b 1-a 1*b 0)^2 = 1 := by
    rw [show (1:ℝ) = blochDot a a * blochDot b b - blochDot a b ^ 2 by rw [ha,hb,hab]; norm_num]
    simp [blochDot, Fin.sum_univ_succ]
    ring
  have hr := rpos.ne'
  norm_num [blochDot,Fin.sum_univ_succ] at ha hb hab
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [basis, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ] <;>
    field_simp <;> linarith only [ha,hb,hab,cross,rsq]

lemma coordinates (a b x : V) :
    ((basis a b).transpose.mulVec x) 0 = (blochDot a x + blochDot b x)/r ∧
    ((basis a b).transpose.mulVec x) 1 = (blochDot a x - blochDot b x)/r ∧
    ((basis a b).transpose.mulVec x) 2 =
      (a 1*b 2-a 2*b 1)*x 0 + (a 2*b 0-a 0*b 2)*x 1 + (a 0*b 1-a 1*b 0)*x 2 := by
  refine ⟨?_,?_,?_⟩ <;> simp [Matrix.mulVec, dotProduct, basis,blochDot, Fin.sum_univ_succ] <;> ring

lemma preserve {O : Matrix (Fin 3) (Fin 3) ℝ} (h : O.transpose * O = 1)
    (x y : V) : blochDot (O.mulVec x) (O.mulVec y) = blochDot x y := by
  change (O.mulVec x) ⬝ᵥ (O.mulVec y) = x ⬝ᵥ y
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

lemma classify {p q : ℝ} {y : V} (hp : p = 1/2 ∨ p = -1/2)
    (hq : q = 1/2 ∨ q = -1/2) (h0 : y 0 = (p+q)/r) (h1 : y 1 = (p-q)/r)
    (hy : blochDot y y = 1) :
    ∃ i : I, ∃ s : Bool, y = (blochSign s / Real.sqrt 2) • blochReference i := by
  have hr := rpos.ne'
  have p2 : p^2 = 1/4 := by rcases hp with h|h <;> rw [h] <;> norm_num
  have q2 : q^2 = 1/4 := by rcases hq with h|h <;> rw [h] <;> norm_num
  have z : (r*y 2)^2 = 1 := by
    simp [blochDot,Fin.sum_univ_succ,h0,h1] at hy
    field_simp at hy
    linarith only [hy,p2,q2,rsq]
  have hz : r*y 2 = 1 ∨ r*y 2 = -1 := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    simpa using z
  rcases hp with hp|hp <;> rcases hq with hq|hq <;> rcases hz with hz|hz <;>
    [refine ⟨2,true,?_⟩; refine ⟨3,true,?_⟩; refine ⟨4,true,?_⟩; refine ⟨5,true,?_⟩;
     refine ⟨5,false,?_⟩; refine ⟨4,false,?_⟩; refine ⟨3,false,?_⟩; refine ⟨2,false,?_⟩]
  all_goals
    change y = (blochSign _ / r) • blochReference _
    funext k
    fin_cases k <;> norm_num [blochReference, blochSign,h0,h1,hp,hq]
    field_simp
    linarith

def Discrete (u : Family) : Prop :=
  ∀ i j, i ≠ j → blochDot (u i) (u j) = 0 ∨
    blochDot (u i) (u j) = 1/2 ∨ blochDot (u i) (u j) = -1/2

def Tight (u : Family) : Prop :=
  ∀ i, ∑ j, (blochDot (u i) (u j))^2 = 2

lemma partner {u : Family} (unit : ∀ i, blochDot (u i) (u i) = 1)
    (hd : Discrete u) (ht : Tight u) (i : I) :
    ∃! j, blochDot (u i) (u j) = 0 := by
  let S := univ.filter fun j => blochDot (u i) (u j) = 0
  have e (j : I) : 4 * (blochDot (u i) (u j))^2 +
      (if blochDot (u i) (u j) = 0 then (1:ℝ) else 0) = 1 + (if i = j then 3 else 0) := by
    by_cases hij : i = j
    · subst j; norm_num [unit]
    rcases hd i j hij with h|h|h <;> norm_num [h,hij]
  have h := sum_congr (s₁:=univ) rfl (fun j _ => e j)
  rw [sum_add_distrib, ← mul_sum, ht, ← sum_filter, sum_add_distrib] at h
  have c : S.card = 1 := by
    change 4 * 2 + ∑ _j ∈ S, (1:ℝ) = _ at h
    simp [I] at h
    have t : (S.card:ℝ) = 1 := by linarith
    exact_mod_cast t
  obtain ⟨j,hj⟩ := card_eq_one.mp c
  have iff' (k : I) : blochDot (u i) (u k) = 0 ↔ k = j := by
    have t : k ∈ S ↔ k = j := by rw [hj,mem_singleton]
    simpa [S] using t
  exact ⟨j,(iff' j).mpr rfl,fun k => (iff' k).mp⟩

def Matches (u : Family) : Prop :=
  ∃ (O : Matrix (Fin 3) (Fin 3) ℝ) (π : Equiv.Perm I) (ε : I → Bool),
    O.transpose * O = 1 ∧
    ∀ i, u i = (blochSign (ε i) / Real.sqrt 2) • O.mulVec (blochReference (π i))

theorem geometry {u : Family} (unit : ∀ i, blochDot (u i) (u i) = 1)
    (hd : Discrete u) (ht : Tight u) : Matches u := by
  obtain ⟨b,hb,ub⟩ := partner unit hd ht 0
  have h0 := sym (u b) (u 0) |>.trans hb
  obtain ⟨_,_,ub'⟩ := partner unit hd ht b
  let O := basis (u 0) (u b)
  have ortho : O.transpose * O = 1 := orthogonal (unit 0) (unit b) hb
  have both : O * O.transpose = 1 := mul_eq_one_comm.mp ortho
  have localize (i : I) :
      ∃ t : I, ∃ s : Bool, O.transpose.mulVec (u i) =
        (blochSign s / Real.sqrt 2) • blochReference t := by
    obtain ⟨e,f,g⟩ := coordinates (u 0) (u b) (u i)
    by_cases hi : i = 0
    · subst i
      refine ⟨0,true,?_⟩
      unfold O
      funext k
      fin_cases k <;> norm_num [e,f,g,blochSign,blochReference,unit,h0,r]
      ring
    by_cases hj : i = b
    · subst i
      refine ⟨1,true,?_⟩
      unfold O
      funext k
      fin_cases k <;> norm_num [e,f,g,blochSign,blochReference,unit,hb,r] <;> ring
    have hp := (hd 0 i (Ne.symm hi)).resolve_left (fun h => hj (ub i h))
    have hq := (hd b i (Ne.symm hj)).resolve_left (fun h => hi ((ub' i h).trans (ub' 0 h0).symm))
    exact classify hp hq e f ((preserve (O:=O.transpose) (by rw [Matrix.transpose_transpose,both]) _ _).trans (unit _))
  choose label s hs using localize
  have form (i : I) : u i = (blochSign (s i) / Real.sqrt 2) • O.mulVec (blochReference (label i)) := by
    have z := congrArg (fun v => O.mulVec v) (hs i)
    simpa only [Matrix.mulVec_mulVec, both, Matrix.one_mulVec, Matrix.mulVec_smul] using z
  have inj : Function.Injective label := by
    intro i j eq
    by_contra ne
    have alt : u i = u j ∨ u i = -u j := by
      rw [form i,form j,eq]
      cases s i <;> cases s j <;> simp [blochSign,neg_div]
    have a : blochDot (u i) (u j) = 1 ∨ blochDot (u i) (u j) = -1 := by
      rcases alt with h|h
      · exact Or.inl (by rw [h,unit])
      · right
        rw [h, ← unit j]
        simp [blochDot,neg_mul,sum_neg_distrib]
    rcases hd i j ne with h|h|h <;> rcases a with ha|ha <;> linarith
  exact ⟨O,Equiv.ofBijective label (Finite.injective_iff_bijective.mp inj),s,ortho,form⟩

def F (u : Family) (k l : Fin 3) : ℝ := ∑ i, u i k * u i l
def E (u : Family) : ℝ := ∑ i, ∑ j, blochDot (u i) (u j)^2

lemma row_energy (u : Family) (v : V) :
    (∑ j, blochDot v (u j)^2) = ∑ k, ∑ l, (v k * v l) * F u k l := by
  simp only [blochDot,pow_two,sum_mul_sum,F]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun j _ => by ring

lemma total_energy (u : Family) : E u = ∑ k, ∑ l, F u k l ^ 2 := by
  unfold E
  simp_rw [row_energy]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_mul,pow_two]
  rfl

lemma frame_gap {u : Family} (unit : ∀ i, blochDot (u i) (u i) = 1) :
    E u - 12 = ∑ k, ∑ l, (F u k l - (if k = l then 2 else 0))^2 := by
  have tr : ∑ k, F u k k = 6 := by
    unfold F
    rw [sum_comm]
    change ∑ i, blochDot (u i) (u i) = _
    simp [unit,I]
  have row (k : Fin 3) :
      (∑ l, (F u k l - (if k = l then 2 else 0))^2) =
        (∑ l, F u k l ^ 2) + (4 - 4 * F u k k) := by
    have e (l : Fin 3) : (F u k l - (if k = l then 2 else 0))^2 =
        F u k l ^ 2 + (if k = l then 4 - 4 * F u k k else 0) := by
      split
      · subst l; ring
      · ring
    simp [e,sum_add_distrib]
  simp_rw [row]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum,tr,total_energy]
  norm_num
  ring

lemma tight {u : Family} (unit : ∀ i, blochDot (u i) (u i) = 1) (low : E u ≤ 12) :
    Tight u := by
  let A := fun k l => (F u k l - (if k = l then 2 else 0))^2
  have p (k l) (_ : l ∈ univ) : 0 ≤ A k l := sq_nonneg _
  have q (k) (_ : k ∈ univ) : 0 ≤ ∑ l, A k l := sum_nonneg (p k)
  have h : ∑ k, ∑ l, A k l = 0 :=
    le_antisymm ((frame_gap unit).symm.le.trans (sub_nonpos.mpr low)) (sum_nonneg q)
  have e (k l : Fin 3) : F u k l = if k = l then 2 else 0 := by
    have s := (sum_eq_zero_iff_of_nonneg q).mp h k (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (p k)).mp s l (mem_univ _)))
  intro i
  rw [row_energy]
  simp only [e,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true,← sum_mul]
  change blochDot (u i) (u i) * 2 = 2
  rw [unit,one_mul]

abbrev Coeff := I → ℝ
def cost (b : Coeff) : ℝ := ∑ i, b i ^ 2
def S (u : Family) (b : Coeff) : V := fun k => ∑ i, b i * u i k

/-- On a triangle facet, after selecting any two support indices, the
    remaining coefficient is a single sign. The functional identity
    expresses the support condition without an ordering of the triangle. -/
def Triangle (b : Coeff) : Prop :=
  ∀ i j, i ≠ j → b i ≠ 0 → b j ≠ 0 →
    b i ^ 2 = 1 ∧ b j ^ 2 = 1 ∧ ∃ k, b k ^ 2 = 1 ∧
      ∀ f : Coeff, (∑ l, b l * f l) = b i * f i + b j * f j + b k * f k

/-- Polar form of the finite CUT6 facet description. The diagonal of A
    is ignored. The cost budget corresponds to the bound 4 on the
    off-diagonal signed quadratic form. -/
def Polar : Prop :=
  ∀ A : I → I → ℝ, (∀ i j, A i j = A j i) →
    (∀ e : I → Bool, (∑ i, ∑ j, if i = j then 0 else
      blochSign (e i) * blochSign (e j) * A i j) ≤ 4) →
    ∃ (n : ℕ) (w : Fin n → ℝ) (b : Fin n → Coeff),
      (∀ t, 0 < w t) ∧ (∀ t, 3 ≤ cost (b t)) ∧
      (∀ t, cost (b t) = 3 → Triangle (b t)) ∧
      (∑ t, w t * (cost (b t) - 1)) ≤ 4 ∧
      ∀ i j, i ≠ j → A i j = -(∑ t, w t * b t i * b t j)

lemma signed {u : Family} (unit : ∀ i, blochDot (u i) (u i) = 1)
    (e : I → Bool) :
    blochDot (blochSignedSum e u) (blochSignedSum e u) = 6 +
      ∑ i, ∑ j, if i = j then 0 else
        blochSign (e i) * blochSign (e j) * blochDot (u i) (u j) := by
  have exp : blochDot (blochSignedSum e u) (blochSignedSum e u) =
      ∑ i, ∑ j, blochSign (e i) * blochSign (e j) * blochDot (u i) (u j) := by
    simp only [blochDot,blochSignedSum,sum_mul_sum]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  rw [exp,show (6:ℝ) = ∑ _i : I, (1:ℝ) by simp [I],← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs =>
    lhs
    rw [show (1:ℝ) = ∑ j : I, (if i = j then (1:ℝ) else 0) by simp]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j; cases hi : e i <;> simp [unit,blochSign]
  · simp [h]

lemma sexpand (u : Family) (b : Coeff) :
    blochDot (S u b) (S u b) = ∑ i, ∑ j, b i * b j * blochDot (u i) (u j) := by
  simp only [blochDot,S,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

lemma polar_identity {n : ℕ} {u : Family} (unit : ∀ i, blochDot (u i) (u i) = 1)
    (w : Fin n → ℝ) (b : Fin n → Coeff)
    (off : ∀ i j, i ≠ j → blochDot (u i) (u j) = -(∑ t, w t * b t i * b t j)) :
    E u + (∑ t, w t * blochDot (S u (b t)) (S u (b t))) =
      6 + ∑ t, w t * cost (b t) := by
  unfold E cost
  simp only [sexpand, mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset I)),
    sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset I)),
    show (6:ℝ) = ∑ _i : I, (1:ℝ) by simp [I], ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset I)), ← sum_add_distrib]
  conv_rhs =>
    rw [show (1:ℝ) + ∑ t, w t * b t i ^ 2 =
       ∑ j : I, (if i = j then (1:ℝ) + ∑ t, w t * b t i ^ 2 else 0) by simp]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j; simp [unit,pow_two]
  · rw [ite_eq_right h]
    have eq : (∑ t, w t * (b t i * b t j * blochDot (u i) (u j))) =
        (∑ t, w t * b t i * b t j) * blochDot (u i) (u j) := by
      rw [sum_mul]
      exact sum_congr rfl fun t _ => by ring
    rw [eq,off i j h]; ring

lemma triangle_entry {u : Family} (unit : ∀ i, blochDot (u i) (u i) = 1)
    {b : Coeff} (tri : Triangle b) (zero : blochDot (S u b) (S u b) = 0)
    {i j : I} (ij : i ≠ j) (bi : b i ≠ 0) (bj : b j ≠ 0) :
    blochDot (u i) (u j) = 1/2 ∨ blochDot (u i) (u j) = -1/2 := by
  obtain ⟨pi,pj,k,pk,hk⟩ := tri i j ij bi bj
  have rel (l : Fin 3) : b i * u i l + b j * u j l = -(b k * u k l) := by
    have h := (sum_eq_zero_iff_of_nonneg (fun l _ => mul_self_nonneg (S u b l))).mp zero l (mem_univ _)
    have z : S u b l = 0 := by simpa using h
    unfold S at z
    rw [hk (fun t => u t l)] at z
    exact eq_neg_of_add_eq_zero_left z
  have id : b i ^ 2 * blochDot (u i) (u i) + b j ^ 2 * blochDot (u j) (u j) +
      2 * b i * b j * blochDot (u i) (u j) = b k ^ 2 * blochDot (u k) (u k) := by
    simp only [blochDot,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    have q := congrArg (fun z : ℝ => z^2) (rel l)
    linarith only [q]
  rw [unit,unit,unit,pi,pj,pk] at id
  have s : (b i * b j)^2 = 1^2 := by rw [mul_pow,pi,pj]; norm_num
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp s with h|h
  · right; rw [mul_assoc 2, h] at id; linarith
  · left; rw [mul_assoc 2, h] at id; linarith

theorem of_polar (pol : Polar) : (∀ u : Fin 6 → Fin 3 → ℝ,
         (∀ i, blochDot (u i) (u i) = 1) →
         (∀ ε : Fin 6 → Bool,
           blochDot (blochSignedSum ε u) (blochSignedSum ε u) ≤ 10) →
         ∃ (O : Matrix (Fin 3) (Fin 3) ℝ)
           (π : Equiv.Perm (Fin 6)) (ε : Fin 6 → Bool),
           O.transpose * O = 1 ∧
           ∀ i, u i = (blochSign (ε i) / Real.sqrt 2) • O.mulVec (blochReference (π i))) := by
  intro u unit bound
  have valid := signed unit
  have le (e : I → Bool) : (∑ i, ∑ j, if i = j then 0 else
      blochSign (e i) * blochSign (e j) * blochDot (u i) (u j)) ≤ 4 := by
    linarith only [bound e,valid e]
  obtain ⟨n,w,b,hw,hc,tri,budget,off⟩ :=
    pol (fun i j => blochDot (u i) (u j)) (fun _ _ => sym _ _) le
  have id := polar_identity unit w b off
  have lb : 12 ≤ E u := by
    rw [← sub_nonneg,frame_gap unit]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  let gap := fun t => w t * ((cost (b t)-3) + 2 * blochDot (S u (b t)) (S u (b t)))
  have pos (t) : 0 ≤ blochDot (S u (b t)) (S u (b t)) :=
    sum_nonneg fun _ _ => mul_self_nonneg _
  have hp (t) (_ : t ∈ univ) : 0 ≤ gap t :=
    mul_nonneg (hw t).le (add_nonneg (sub_nonneg.mpr (hc t))
      (mul_nonneg (by norm_num) (pos t)))
  have balance : (∑ t, gap t) + 2 * (E u - 12) =
      3 * (∑ t, w t * (cost (b t)-1)) - 12 := by
    have h : (∑ t, gap t) =
        3 * (∑ t, w t * (cost (b t)-1)) - 2 * (∑ t, w t * cost (b t)) +
        2 * (∑ t, w t * blochDot (S u (b t)) (S u (b t))) := by
      rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
      exact sum_congr rfl fun t _ => by unfold gap; ring
    linarith only [h,id]
  have zero := (sum_eq_zero_iff_of_nonneg hp).mp
    (show ∑ t, gap t = 0 by linarith only [balance,budget,lb,sum_nonneg hp])
  apply geometry unit _ (tight unit (by linarith only [balance,budget,sum_nonneg hp]))
  intro i j hij
  by_cases h : blochDot (u i) (u j) = 0
  · exact .inl h
  right
  obtain ⟨t,_,hn⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ t, w t * b t i * b t j) ≠ 0 by
    intro e; apply h; rw [off i j hij,e,neg_zero])
  have z := zero t (mem_univ _)
  unfold gap at z
  have a := (mul_eq_zero.mp z).resolve_left (hw t).ne'
  exact triangle_entry unit (tri t (by linarith only [hc t,pos t,a]))
    (by linarith only [hc t,pos t,a]) hij
    (by intro e; simp [e] at hn) (by intro e; simp [e] at hn)

lemma small_triangle (z : I → ℤ) (h : ∑ i, z i ^ 2 = 3) :
    Triangle (fun i => z i) := by
  have one (i : I) (hi : z i ≠ 0) : (z i)^2 = 1 := by
    have ub : z i ^ 2 ≤ 3 := by
      rw [← h]
      exact single_le_sum (f:=fun i => z i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
    have h1 : -1 ≤ z i ∧ z i ≤ 1 := by
      constructor
      · by_contra! hn; nlinarith [show z i ≤ -2 by omega]
      · by_contra! hn; nlinarith [show z i ≥ 2 by omega]
    rcases (show z i = 1 ∨ z i = -1 by omega) with he|he <;> rw [he] <;> norm_num
  intro i j hij hi hj
  dsimp at hi hj ⊢
  have pi := one i (by exact_mod_cast hi)
  have pj := one j (by exact_mod_cast hj)
  have hj' : j ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm hij,mem_univ _⟩
  let R := (univ.erase i).erase j
  have hr : ∑ k ∈ R, (z k)^2 = 1 := by
    rw [← add_sum_erase _ (fun k => (z k)^2) (mem_univ i),
        ← add_sum_erase _ (fun k => (z k)^2) hj', pi,pj] at h
    unfold R
    omega
  obtain ⟨k,hk,hn⟩ := exists_ne_zero_of_sum_ne_zero (hr.trans_ne one_ne_zero)
  have pk := one k (by intro zz; simp [zz] at hn)
  have rem : ∑ l ∈ R.erase k, z l ^ 2 = 0 := by
    rw [← add_sum_erase _ (fun t => (z t)^2) hk,pk] at hr
    omega
  refine ⟨by exact_mod_cast pi,by exact_mod_cast pj,k,by exact_mod_cast pk,?_⟩
  intro f
  have emp : ∑ l ∈ R.erase k, (z l:ℝ)*f l = 0 := by
    apply sum_eq_zero
    intro l hl
    have e : z l = 0 := sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg (z l))).mp rem l hl)
    simp [e]
  rw [← add_sum_erase _ (fun l => (z l:ℝ)*f l) (mem_univ i),
      ← add_sum_erase _ (fun l => (z l:ℝ)*f l) hj',
      ← add_sum_erase _ (fun l => (z l:ℝ)*f l) hk,emp]
  ring

def Cut (C : Matrix I I ℝ) : Prop :=
  ∃ w : (I → Bool) → ℝ, (∀ s, 0 ≤ w s) ∧ (∑ s, w s) = 1 ∧
    ∀ i j, C i j = ∑ s, w s * blochSign (s i) * blochSign (s j)

/- Sufficient finite integer tests for the perturbation argument. -/
def BoundedCriterion : Prop :=
  ∀ C : Matrix I I ℝ, (∀ i j, C i j = C j i) → (∀ i, C i i = 1) →
    (∀ b : I → ℤ, (∀ i, |b i| ≤ 2) → 3 ≤ ∑ i, b i ^ 2 →
      1 ≤ ∑ i, ∑ j, (b i : ℝ) * C i j * (b j : ℝ)) → Cut C

def score (C : Matrix I I ℝ) (D : I → I → ℝ) : ℝ := ∑ i, ∑ j, C i j * D i j

def quad (C : Matrix I I ℝ) (b : Coeff) : ℝ := ∑ i, ∑ j, b i * C i j * b j
noncomputable def contracted (u : Family) : Matrix I I ℝ :=
  fun i j => ((if i = j then 1 else 0) + 2 * blochDot (u i) (u j))/3

lemma quad_contract (u : Family) (b : Coeff) :
    3 * quad (contracted u) b = cost b + 2 * blochDot (S u b) (S u b) := by
  unfold quad contracted cost
  rw [sexpand,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum]
  conv_rhs =>
    lhs
    rw [show b i ^ 2 = ∑ j : I, (if i = j then b i ^ 2 else 0) by simp]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j; simp; ring
  · simp [h]; ring

lemma score_contract {u : Family} (unit : ∀ i, blochDot (u i) (u i) = 1) :
    3 * score (contracted u) (fun i j => blochDot (u i) (u j)) = 6 + 2 * E u := by
  unfold score contracted E
  rw [show (6:ℝ) = ∑ _i : I, (1:ℝ) by simp [I],mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum]
  conv_rhs =>
    lhs
    rw [show (1:ℝ) = ∑ j : I, (if i = j then (1:ℝ) else 0) by simp]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j; norm_num [unit]
  · simp [h]; ring

lemma score_le {C : Matrix I I ℝ} (h : Cut C) (u : Family)
    (bound : ∀ e, blochDot (blochSignedSum e u) (blochSignedSum e u) ≤ 10) :
    score C (fun i j => blochDot (u i) (u j)) ≤ 10 := by
  obtain ⟨w,hw,ht,he⟩ := h
  unfold score
  calc
    _ = ∑ e, w e * blochDot (S u (fun i => blochSign (e i))) (S u (fun i => blochSign (e i))) := by
      simp only [he, sum_mul, sexpand, mul_sum]
      rw [sum_comm (f := fun e i => ∑ j, w e * (blochSign (e i) * blochSign (e j) * blochDot (u i) (u j)))]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun e _ => sum_congr rfl fun j _ => by ring
    _ ≤ ∑ e, w e * 10 := sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (bound e) (hw e)
    _ = _ := by rw [← sum_mul,ht,one_mul]

noncomputable def adjust (C : Matrix I I ℝ) (i j : I) (t : ℝ) : Matrix I I ℝ :=
  fun k l => C k l + (if i = k ∧ j = l then t else 0) + (if j = k ∧ i = l then t else 0)

lemma score_adjust (C : Matrix I I ℝ) (D : I → I → ℝ) (i j : I) (t : ℝ) :
    score (adjust C i j t) D = score C D + t * D i j + t * D j i := by
  simp [score,adjust,add_mul,ite_mul,sum_add_distrib,ite_and]

lemma quad_adjust (C : Matrix I I ℝ) (b : Coeff) (i j : I) (t : ℝ) :
    quad (adjust C i j t) b = quad C b + 2 * (b i * b j) * t := by
  have eq (M : Matrix I I ℝ) : quad M b = score M (fun k l => b k * b l) := by
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  rw [eq,score_adjust,eq]; ring

open Filter Topology
def allowed (z : I → ℤ) : Prop := 3 ≤ ∑ i, z i ^ 2

lemma oneTest (C : Matrix I I ℝ) (i j : I) (d : ℝ) (z : I → ℤ)
    (ok : allowed z →
      1 < quad C (fun l => z l) ∨ (1 ≤ quad C (fun l => z l) ∧ ((z i:ℝ) * z j = 0))) :
    ∀ᶠ t in 𝓝 (0:ℝ), allowed z →
      1 ≤ quad (adjust C i j (d*t)) (fun l => z l) := by
  by_cases hz : allowed z
  · rcases ok hz with h|⟨h,p⟩
    · let f := fun t : ℝ => quad C (fun l => z l) + 2 * ((z i:ℝ) * z j) * (d*t)
      have hc : Continuous f := by unfold f; fun_prop
      have gt : 1 < f 0 := by simpa [f] using h
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds gt)] with t ht _
      rw [quad_adjust]
      exact le_of_lt ht
    · exact Eventually.of_forall fun t _ => by rw [quad_adjust]; simpa [p] using h
  · exact Eventually.of_forall fun _ hh => (hz hh).elim

lemma uniformStep {α : Type} (R : Finset α) (P : ℝ → α → Prop)
    (h : ∀ z, ∀ᶠ t in 𝓝 (0:ℝ), P t z) :
    ∃ t : ℝ, 0 < t ∧ ∀ z ∈ R, P t z := by
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z ∈ R, P t z :=
    by rw [eventually_all_finset]; exact fun z _ => h z
  have pr : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  exact (pr.and (ev.filter_mono nhdsWithin_le_nhds)).exists

lemma stable (C : Matrix I I ℝ) (i j : I) (d : ℝ)
    (ok : ∀ z : I → ℤ, allowed z →
      1 < quad C (fun l => z l) ∨ (1 ≤ quad C (fun l => z l) ∧ ((z i:ℝ) * z j = 0))) :
    ∃ t : ℝ, 0 < t ∧ ∀ z : I → ℤ, (∀ k, |z k| ≤ 2) → allowed z →
      1 ≤ quad (adjust C i j (d*t)) (fun l => z l) := by
  let P := fun (t : ℝ) (z : I → ℤ) => allowed z →
      1 ≤ quad (adjust C i j (d*t)) (fun l => z l)
  obtain ⟨t,ht,h⟩ := uniformStep (Fintype.piFinset (fun _ : I => Icc (-2:ℤ) 2))
    P (fun z => oneTest C i j d z (ok z))
  exact ⟨t,ht,fun z hz => h z (Fintype.mem_piFinset.mpr fun k =>
    mem_Icc.mpr (abs_le.mp (hz k)))⟩

theorem of_facets (fac : BoundedCriterion) : (∀ u : Fin 6 → Fin 3 → ℝ,
         (∀ i, blochDot (u i) (u i) = 1) →
         (∀ ε : Fin 6 → Bool,
           blochDot (blochSignedSum ε u) (blochSignedSum ε u) ≤ 10) →
         ∃ (O : Matrix (Fin 3) (Fin 3) ℝ)
           (π : Equiv.Perm (Fin 6)) (ε : Fin 6 → Bool),
           O.transpose * O = 1 ∧
           ∀ i, u i = (blochSign (ε i) / Real.sqrt 2) • O.mulVec (blochReference (π i))) := by
  intro u unit bound
  have lb : 12 ≤ E u := by
    rw [← sub_nonneg, frame_gap unit]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  let C := contracted u
  let G := fun i j => blochDot (u i) (u j)
  have cs (i j : I) : C i j = C j i := by
    by_cases h : i = j
    · subst j; rfl
    · simp [C,contracted,h,Ne.symm h,sym (u i) (u j)]
  have cd (i : I) : C i i = 1 := by norm_num [C,contracted,unit]
  have feasible (z : I → ℤ) (hz : allowed z) :
      1 ≤ quad C (fun l => z l) ∧
      (quad C (fun l => z l) = 1 →
        Triangle (fun l => z l) ∧ blochDot (S u (fun l => z l)) (S u (fun l => z l)) = 0) := by
    let b : Coeff := fun l => z l
    have id : 3 * quad C b = cost b + 2 * blochDot (S u b) (S u b) := quad_contract u b
    have non : 0 ≤ blochDot (S u b) (S u b) := sum_nonneg fun _ _ => mul_self_nonneg _
    have bot : 3 ≤ ∑ i, z i ^ 2 := hz
    have low : 3 ≤ cost b := by unfold cost b; exact_mod_cast bot
    change 1 ≤ quad C b ∧ (quad C b = 1 → Triangle b ∧ blochDot (S u b) (S u b) = 0)
    refine ⟨by linarith only [id,non,low],fun eq => ⟨?_,by linarith only [id,non,low,eq]⟩⟩
    have e : cost b = 3 := by linarith only [id,non,low,eq]
    apply small_triangle
    unfold cost b at e
    exact_mod_cast e
  have ccut := fac C cs cd (fun z _ hz => (feasible z hz).1)
  have val : score C G = 10 := by
    have e : 3 * score C G = 6 + 2 * E u := score_contract unit
    have hi : score C G ≤ 10 := score_le ccut u bound
    linarith only [e,hi,lb]
  apply geometry unit _ (tight unit (by
    have e : 3 * score C G = 6 + 2 * E u := score_contract unit
    linarith only [val,e]))
  intro i j ij
  by_cases zero : G i j = 0
  · exact Or.inl zero
  right
  by_contra bad
  have inactive (z : I → ℤ) (hz : allowed z) :
      1 < quad C (fun l => z l) ∨ (1 ≤ quad C (fun l => z l) ∧ ((z i:ℝ) * z j = 0)) := by
    obtain ⟨lo,eq⟩ := feasible z hz
    rcases lo.eq_or_lt with h|h
    · refine Or.inr ⟨lo,?_⟩
      by_contra nz
      obtain ⟨tri,kernel⟩ := eq h.symm
      exact bad (triangle_entry unit tri kernel ij (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz))
    · exact Or.inl h
  obtain ⟨t,ht,tests⟩ := stable C i j (G i j) inactive
  have perturb : Cut (adjust C i j (G i j * t)) := by
    apply fac
    · intro k l
      unfold adjust
      rw [cs k l]
      simp only [and_comm]
      split_ifs <;> ring
    · intro k
      have h : ¬ (i = k ∧ j = k) := fun ⟨x,y⟩ => ij (x.trans y.symm)
      simp [adjust,cd,h,show ¬(j = k ∧ i = k) by tauto]
    · exact tests
  have ub : score (adjust C i j (G i j * t)) G ≤ 10 := score_le perturb u bound
  rw [score_adjust,val,show G j i = G i j from sym _ _] at ub
  linarith only [ub,mul_pos (sq_pos_of_ne_zero zero) ht]

noncomputable def ref : Family := fun i => r⁻¹ • blochReference i
lemma ref_unit (i : I) : blochDot (ref i) (ref i) = 1 := by
  have hr := rpos.ne'
  fin_cases i <;> norm_num [ref,blochDot,blochReference,Fin.sum_univ_succ] <;>
    field_simp <;> linarith only [rsq]

def signZ (a : Bool) : ℤ := if a then 1 else -1
lemma table : ∀ a b c d e f : Bool,
    (signZ a + signZ b + signZ c + signZ d)^2 +
    (signZ a - signZ b + signZ e + signZ f)^2 +
    (signZ c - signZ d + signZ e - signZ f)^2 ≤ 20 := by decide

lemma ref_bound (s : I → Bool) :
    blochDot (blochSignedSum s ref) (blochSignedSum s ref) ≤ 10 := by
  have e (i : I) : blochSign (s i) = (signZ (s i) : ℝ) := by
    cases s i <;> simp [blochSign,signZ]
  have h :
      ((signZ (s 0):ℝ) + signZ (s 1) + signZ (s 2) + signZ (s 3))^2 +
      ((signZ (s 0):ℝ) - signZ (s 1) + signZ (s 4) + signZ (s 5))^2 +
      ((signZ (s 2):ℝ) - signZ (s 3) + signZ (s 4) - signZ (s 5))^2 ≤ 20 := by
    exact_mod_cast table (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)
  have hr := rpos
  norm_num [blochDot,blochSignedSum,ref,blochReference,Fin.sum_univ_succ,e]
  field_simp
  linarith only [h,rsq]

theorem ref_matches : Matches ref := by
  refine ⟨1,Equiv.refl _,fun _ => true,by simp,?_⟩
  intro i
  simp [ref,r,blochSign]

end Rigidity

namespace SixAxes
open Finset
lemma boundedDual (cov : Cover) (D : Mat) (hd : ∀ i, D i i = 1)
    (hs : ∀ i j, D i j = D j i)
    (ha : ∀ b : I → ℤ, (∀ i, |b i| ≤ 2) → 3 ≤ ∑ i, b i ^ 2 → 0 ≤ obj (-1) (outer b) D)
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
    rcases cov _ ex sym with ⟨b,hbound,hb,hw,hw',sub⟩ | ⟨z,_,hz,hz',hnn,e,he,he'⟩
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
      exact le_trans (mul_nonneg ht.le (ha b hbound hb)) (sub_nonneg.mp hi)
    · have nn (v : S) (_ : v ∈ univ) : 0 ≤ (z v : ℝ) * q a B v := by
        rcases (hp v).eq_or_lt with hv|hv
        · rw [← hv,mul_zero]
        apply mul_nonneg _ hv.le
        exact_mod_cast hnn v (mem_filter.mpr ⟨mem_univ _,hv⟩)
      have pp : 0 < (z e : ℝ) * q a B e :=
        mul_pos (by exact_mod_cast he') (mem_filter.mp he).2
      exact False.elim ((sum_pos' nn ⟨e,mem_univ _,pp⟩).ne (cancel a B z hz hz').symm)

end SixAxes
namespace ElliptopeSix
open SixAxes Finset
theorem cut_of_bounded (cov : Cover) (C : Matrix I I ℝ) (hd : ∀ i, C i i = 1)
    (hs : ∀ i j, C i j = C j i)
    (ha : ∀ b : I → ℤ, (∀ i, |b i| ≤ 2) → 3 ≤ ∑ i, b i ^ 2 → 0 ≤ obj (-1) (outer b) (fun i j => C i j)) :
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
  have hh := boundedDual cov (fun i j => C i j) hd hs ha (-t) A hp
  rw [hA] at ht
  unfold obj at hh
  linarith only [ht,hh]

end ElliptopeSix

theorem rigidity_of_cover (cov : SixAxes.Cover) : (∀ u : Fin 6 → Fin 3 → ℝ,
         (∀ i, blochDot (u i) (u i) = 1) →
         (∀ ε : Fin 6 → Bool,
           blochDot (blochSignedSum ε u) (blochSignedSum ε u) ≤ 10) →
         ∃ (O : Matrix (Fin 3) (Fin 3) ℝ)
           (π : Equiv.Perm (Fin 6)) (ε : Fin 6 → Bool),
           O.transpose * O = 1 ∧
           ∀ i, u i = (blochSign (ε i) / Real.sqrt 2) • O.mulVec (blochReference (π i))) := by
  apply Rigidity.of_facets
  intro C hs hd tests
  apply ElliptopeSix.cut_of_bounded cov C hd hs
  intro b hb hn
  have h := tests b hb hn
  unfold SixAxes.obj SixAxes.outer
  rw [add_comm, ← sub_eq_add_neg, sub_nonneg]
  refine le_trans h ?_
  apply le_of_eq
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

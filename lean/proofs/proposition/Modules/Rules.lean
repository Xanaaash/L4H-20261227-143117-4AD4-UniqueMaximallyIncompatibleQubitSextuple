import Replay
namespace SixAxes.Replay
open Finset

def Valid (v : List ℤ) : Prop :=
  (∀ e, |lift v e| ≤ 1000000) ∧ (∑ e, lift v e) = 0 ∧
  ∀ i j, ∑ e, lift v e * zz e i * zz e j = 0
instance (v : List ℤ) : Decidable (Valid v) := by unfold Valid; infer_instance

theorem P {x y : ℕ} {v : List ℤ} (hy : Safe (mask y)) (hv : Valid v)
    (h : ∀ e, x.testBit (code e) →
      0 ≤ lift v e ∧ (lift v e = 0 → y.testBit (code e))) : Safe (mask x) :=
  separator x y v hv.1 hv.2.1 hv.2.2 h hy

def move (p : I → I) (t : S) (e : S) : S :=
  fun i => if t i then !(e (p i)) else e (p i)

theorem T {x y : ℕ} (hy : Safe (mask y)) (p r : I → I) (t : S)
    (hp : ∀ i, p (r i) = i ∧ r (p i) = i)
    (h : ∀ e, x.testBit (code e) → y.testBit (code (move p t e))) : Safe (mask x) := by
  let per : I ≃ I := ⟨p,r,fun i => (hp i).2,fun i => (hp i).1⟩
  let tr : S ≃ S := {
    toFun := move p t
    invFun := fun e i => if t (r i) then !(e (r i)) else e (r i)
    left_inv := by
      intro e
      funext i
      simp only [move,(hp i).1]
      cases t (r i) <;> simp
    right_inv := by
      intro e
      funext i
      simp only [move,(hp i).2]
      cases t i <;> simp }
  refine transport tr per (fun i => if t i then -1 else 1) ?_ ?_ ?_ ?_ hy
  · intro i; cases t i <;> norm_num
  · intro e i
    change zz (move p t e) i = _ * zz e (p i)
    unfold zz move
    cases t i <;> cases e (p i) <;> norm_num
  · intro e
    change move p t (neg e) = neg (move p t e)
    funext i
    cases ht : t i <;> simp [neg,move,ht]
  · intro e he
    exact mem_filter.mpr ⟨mem_univ _,h e (mem_filter.mp he).2⟩

lemma code_pair : ∀ e f, code e = code f → e = f ∨ e = neg f := by
  decide +kernel

def Batch (xs : List ℕ) := ∀ x ∈ xs, Safe (mask x)
lemma doneB : Batch [] := by simp [Batch]
lemma addB {x : ℕ} {xs : List ℕ} (hx : Safe (mask x)) (hs : Batch xs) :
    Batch (x :: xs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl|h
  · exact hx
  exact hs _ h

def Root (b : I → ℤ) := (∀ i, |b i| ≤ 2) ∧ 3 ≤ ∑ i, b i^2 ∧
  (∀ e, 0 ≤ atom b e) ∧ ∃ e, 0 < atom b e
instance (b : I → ℤ) : Decidable (Root b) := by unfold Root; infer_instance

theorem branch {x : ℕ} {xs : List ℕ} {b : I → ℤ} (hb : Root b) (hs : Batch xs)
    (h : ∀ e, 0 < atom b e → (x ^^^ 2 ^ code e) ∈ xs) : Safe (mask x) := by
  apply split_atom b hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
  intro e he U sub ne sym
  refine hs _ (h e he) _ ?_ ne sym
  intro f hf
  obtain ⟨hn,hm⟩ := mem_erase.mp (sub hf)
  obtain ⟨hne,hm'⟩ := mem_erase.mp hm
  have hc : code e ≠ code f := by
    intro eq
    exact (code_pair f e eq.symm).elim hne hn
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  simp [Nat.testBit_xor,Nat.testBit_two_pow_of_ne hc,(mem_filter.mp hm').2]

lemma full (h : Safe (mask 4294967295)) : Cover := by
  have he : ∀ e : S, (4294967295 : ℕ).testBit (code e) = true := by decide +kernel
  have heq : mask 4294967295 = univ := by ext e; simp [mask, he]
  exact top_cover (heq ▸ h)

end SixAxes.Replay

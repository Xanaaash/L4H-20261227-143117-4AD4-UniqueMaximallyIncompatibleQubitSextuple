import Dual

-- An antipodal class has sign 5 fixed to +1, with a set bit for each
-- negative coordinate. Lift separator weights evenly to the two signs.
namespace SixAxes.Replay
open Finset

def code (e : S) : ℕ :=
  (if e 0 = e 5 then 0 else 1) + (if e 1 = e 5 then 0 else 2) +
  (if e 2 = e 5 then 0 else 4) + (if e 3 = e 5 then 0 else 8) +
  (if e 4 = e 5 then 0 else 16)

def mask (m : ℕ) : Finset S := univ.filter fun e => m.testBit (code e)
def lift (v : List ℤ) (e : S) := v[code e]?.getD 0

theorem separator (x y : ℕ) (v : List ℤ)
    (hb : ∀ e, |lift v e| ≤ 1000000)
    (h0 : (∑ e, lift v e) = 0)
    (h2 : ∀ i j, ∑ e, lift v e * zz e i * zz e j = 0)
    (h : ∀ e, x.testBit (code e) →
      0 ≤ lift v e ∧ (lift v e = 0 → y.testBit (code e)))
    (hy : Safe (mask y)) : Safe (mask x) := by
  apply prune (lift v) hb h0 h2 _ _ hy
  · exact fun e he => (h e (mem_filter.mp he).2).1
  · exact fun e he he' => mem_filter.mpr ⟨mem_univ _,(h e (mem_filter.mp he).2).2 he'⟩

lemma zero : Safe (mask 0) := by
  simpa [mask] using empty_safe

theorem leaf_769646582 : Safe (mask 769646582) := by
  apply separator _ 0 [-11,14,2,-19,2,5,1,6,2,5,1,6,1,-18,2,1,2,5,1,6,1,-18,2,1,1,-18,2,1,2,25,-11,-2] _ _ _ _ zero
  all_goals decide +kernel

theorem leaf_394172414 : Safe (mask 394172414) := by
  apply separator _ 0 [-14,2,2,2,2,2,2,2,2,10,10,-14,10,-14,-14,10,-18,10,10,6,10,6,6,-30,2,6,6,-22,6,-22,-22,46] _ _ _ _ zero
  all_goals decide +kernel

theorem leaf_394174462 : Safe (mask 394174462) := by
  apply separator _ 0 [-11,1,1,1,5,1,1,1,5,1,1,1,9,-11,-11,5,-11,9,9,1,1,5,5,-19,1,5,5,-19,1,-11,-11,29] _ _ _ _ zero
  all_goals decide +kernel

theorem leaf_1038082038 : Safe (mask 1038082038) := by
  apply separator _ 0 [-11,14,2,-19,2,5,1,6,2,5,1,6,1,-18,2,1,2,5,1,6,1,-18,2,1,1,-18,2,1,2,25,-11,-2] _ _ _ _ zero
  all_goals decide +kernel

theorem leaf_1807597022 : Safe (mask 1807597022) := by
  apply separator _ 0 [-7,9,1,1,5,-11,1,1,5,-11,1,1,5,5,-11,5,5,-11,1,1,5,5,-11,5,5,5,-11,5,-23,9,29,-19] _ _ _ _ zero
  all_goals decide +kernel

theorem leaf_1807597054 : Safe (mask 1807597054) := by
  apply separator _ 0 [-11,2,2,1,2,1,1,2,10,-11,5,2,5,2,-14,1,10,-11,5,2,5,2,-14,1,1,10,-22,5,-22,5,37,-14] _ _ _ _ zero
  all_goals decide +kernel

theorem leaf_2548690814 : Safe (mask 2548690814) := by
  apply separator _ 0 [-18,2,2,6,18,6,6,-22,2,2,2,2,-14,2,2,2,10,-6,-6,10,-14,2,2,2,6,2,2,-18,10,-10,-10,18] _ _ _ _ zero
  all_goals decide +kernel

theorem leaf_2548821886 : Safe (mask 2548821886) := by
  apply separator _ 0 [-20,2,2,4,26,4,4,-22,2,4,4,2,-20,2,2,4,2,4,4,2,-20,2,2,4,4,2,2,-20,26,-20,-20,26] _ _ _ _ zero
  all_goals decide +kernel

theorem leaf_2548689790 : Safe (mask 2548689790) := by
  apply separator _ 0 [-14,1,13,6,13,6,2,-27,1,2,-10,1,-10,1,5,10,9,-10,-14,9,-14,9,5,6,6,5,9,-14,9,-14,-10,9] _ _ _ _ zero
  all_goals decide +kernel

theorem leaf_2548689278 : Safe (mask 2548689278) := by
  apply separator _ 0 [-9,6,6,3,6,3,3,-18,2,-5,-5,2,-5,2,2,7,6,-9,-9,6,-9,6,6,3,7,2,2,-5,2,-5,-5,2] _ _ _ _ zero
  all_goals decide +kernel

theorem leaf_2549084030 : Safe (mask 2549084030) := by
  apply separator _ 0 [-15,1,1,5,21,5,5,-23,1,1,1,5,-15,1,1,5,5,1,1,1,-23,5,5,5,5,1,1,-15,21,-15,-15,17] _ _ _ _ zero
  all_goals decide +kernel

theorem leaf_2683828094 : Safe (mask 2683828094) := by
  apply separator _ 0 [-20,2,2,28,2,4,4,-22,2,4,4,-22,4,2,2,4,2,4,4,-22,4,2,2,4,4,2,2,4,2,-20,-20,26] _ _ _ _ zero
  all_goals decide +kernel

theorem terminals : ∀ m ∈ ([769646582,394172414,394174462,1038082038,1807597022,1807597054,2548690814,2548821886,2548689790,2548689278,2549084030,2683828094] : List ℕ), Safe (mask m) := by
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact leaf_769646582
  · exact leaf_394172414
  · exact leaf_394174462
  · exact leaf_1038082038
  · exact leaf_1807597022
  · exact leaf_1807597054
  · exact leaf_2548690814
  · exact leaf_2548821886
  · exact leaf_2548689790
  · exact leaf_2548689278
  · exact leaf_2549084030
  · exact leaf_2683828094

end SixAxes.Replay

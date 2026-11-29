import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64952

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [5, 6]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [2, 12]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [1, 18]⟩,
    ⟨.and, [8, 19]⟩,
    ⟨.or, [17, 20]⟩,
    ⟨.or, [14, 21]⟩], 22⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332935 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_64952

theorem PEqualNP.Outside.L_meta_64952 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332935 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_64952.circuit, PEqualNP.Outside.L_meta_64952.gates_ok, PEqualNP.Outside.L_meta_64952.reads_ok, by decide,
    PEqualNP.Outside.L_meta_64952.rep_ok⟩

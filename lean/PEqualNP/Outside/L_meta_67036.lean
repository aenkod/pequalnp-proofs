import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67036

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [11, 18]⟩,
    ⟨.and, [17, 19]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.or, [11, 21]⟩,
    ⟨.and, [3, 22]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [0, 24]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [8, 26]⟩,
    ⟨.and, [25, 27]⟩,
    ⟨.or, [23, 28]⟩,
    ⟨.or, [20, 29]⟩,
    ⟨.or, [16, 30]⟩], 31⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34022446439 (6 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_67036

theorem PEqualNP.Outside.L_meta_67036 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34022446439 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_67036.circuit, PEqualNP.Outside.L_meta_67036.gates_ok, PEqualNP.Outside.L_meta_67036.reads_ok, by decide,
    PEqualNP.Outside.L_meta_67036.rep_ok⟩

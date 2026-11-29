import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65678

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [3, 6]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [9, 17]⟩,
    ⟨.or, [1, 18]⟩,
    ⟨.and, [12, 19]⟩,
    ⟨.or, [16, 20]⟩], 21⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20362436 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_65678

theorem PEqualNP.Outside.L_meta_65678 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20362436 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_65678.circuit, PEqualNP.Outside.L_meta_65678.gates_ok, PEqualNP.Outside.L_meta_65678.reads_ok, by decide,
    PEqualNP.Outside.L_meta_65678.rep_ok⟩

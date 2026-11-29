import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72973

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.or, [5, 14]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [7, 17]⟩,
    ⟨.or, [8, 18]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.and, [19, 20]⟩,
    ⟨.or, [16, 21]⟩], 22⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21646863 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_72973

theorem PEqualNP.Outside.L_meta_72973 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21646863 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_72973.circuit, PEqualNP.Outside.L_meta_72973.gates_ok, PEqualNP.Outside.L_meta_72973.reads_ok, by decide,
    PEqualNP.Outside.L_meta_72973.rep_ok⟩

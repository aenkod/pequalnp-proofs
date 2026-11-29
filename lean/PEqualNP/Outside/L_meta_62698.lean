import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62698

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.or, [5, 15]⟩,
    ⟨.and, [16, 17]⟩,
    ⟨.or, [14, 18]⟩], 19⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673926 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_62698

theorem PEqualNP.Outside.L_meta_62698 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673926 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_62698.circuit, PEqualNP.Outside.L_meta_62698.gates_ok, PEqualNP.Outside.L_meta_62698.reads_ok, by decide,
    PEqualNP.Outside.L_meta_62698.rep_ok⟩

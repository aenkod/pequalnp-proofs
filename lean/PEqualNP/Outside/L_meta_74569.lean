import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74569

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [5, 6]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.or, [2, 15]⟩,
    ⟨.or, [3, 16]⟩,
    ⟨.and, [14, 17]⟩,
    ⟨.or, [13, 18]⟩,
    ⟨.or, [10, 19]⟩], 20⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33148391 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_74569

theorem PEqualNP.Outside.L_meta_74569 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33148391 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_74569.circuit, PEqualNP.Outside.L_meta_74569.gates_ok, PEqualNP.Outside.L_meta_74569.reads_ok, by decide,
    PEqualNP.Outside.L_meta_74569.rep_ok⟩

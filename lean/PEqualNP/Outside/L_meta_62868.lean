import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62868

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [4, 13]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.or, [2, 16]⟩,
    ⟨.and, [15, 17]⟩,
    ⟨.or, [14, 18]⟩,
    ⟨.or, [12, 19]⟩], 20⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10787936 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_62868

theorem PEqualNP.Outside.L_meta_62868 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10787936 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_62868.circuit, PEqualNP.Outside.L_meta_62868.gates_ok, PEqualNP.Outside.L_meta_62868.reads_ok, by decide,
    PEqualNP.Outside.L_meta_62868.rep_ok⟩

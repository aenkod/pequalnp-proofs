import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72935

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [5, 6]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [3, 19]⟩,
    ⟨.and, [18, 20]⟩,
    ⟨.or, [17, 21]⟩,
    ⟨.or, [14, 22]⟩], 23⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21612015 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_72935

theorem PEqualNP.Outside.L_meta_72935 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21612015 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_72935.circuit, PEqualNP.Outside.L_meta_72935.gates_ok, PEqualNP.Outside.L_meta_72935.reads_ok, by decide,
    PEqualNP.Outside.L_meta_72935.rep_ok⟩

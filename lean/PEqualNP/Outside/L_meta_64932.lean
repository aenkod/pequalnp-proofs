import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64932

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.and, [4, 16]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.or, [17, 18]⟩,
    ⟨.or, [15, 19]⟩,
    ⟨.or, [14, 20]⟩], 21⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332865 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_64932

theorem PEqualNP.Outside.L_meta_64932 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332865 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_64932.circuit, PEqualNP.Outside.L_meta_64932.gates_ok, PEqualNP.Outside.L_meta_64932.reads_ok, by decide,
    PEqualNP.Outside.L_meta_64932.rep_ok⟩

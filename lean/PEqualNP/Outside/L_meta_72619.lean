import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72619

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [6, 8]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [9, 15]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [18, 19]⟩,
    ⟨.or, [5, 20]⟩,
    ⟨.or, [17, 21]⟩], 22⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495845 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_72619

theorem PEqualNP.Outside.L_meta_72619 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495845 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_72619.circuit, PEqualNP.Outside.L_meta_72619.gates_ok, PEqualNP.Outside.L_meta_72619.reads_ok, by decide,
    PEqualNP.Outside.L_meta_72619.rep_ok⟩

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65314

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [4, 13]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [17, 18]⟩,
    ⟨.or, [16, 19]⟩,
    ⟨.or, [14, 20]⟩,
    ⟨.or, [12, 21]⟩], 22⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447269 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_65314

theorem PEqualNP.Outside.L_meta_65314 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447269 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_65314.circuit, PEqualNP.Outside.L_meta_65314.gates_ok, PEqualNP.Outside.L_meta_65314.reads_ok, by decide,
    PEqualNP.Outside.L_meta_65314.rep_ok⟩

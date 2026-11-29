import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63866

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [1, 16]⟩,
    ⟨.and, [10, 17]⟩,
    ⟨.or, [15, 18]⟩,
    ⟨.or, [14, 19]⟩], 20⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17078369 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_63866

theorem PEqualNP.Outside.L_meta_63866 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17078369 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_63866.circuit, PEqualNP.Outside.L_meta_63866.gates_ok, PEqualNP.Outside.L_meta_63866.reads_ok, by decide,
    PEqualNP.Outside.L_meta_63866.rep_ok⟩

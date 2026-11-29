import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63958

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [17, 18]⟩,
    ⟨.or, [14, 19]⟩,
    ⟨.or, [13, 20]⟩], 21⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17144997 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_63958

theorem PEqualNP.Outside.L_meta_63958 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17144997 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_63958.circuit, PEqualNP.Outside.L_meta_63958.gates_ok, PEqualNP.Outside.L_meta_63958.reads_ok, by decide,
    PEqualNP.Outside.L_meta_63958.rep_ok⟩

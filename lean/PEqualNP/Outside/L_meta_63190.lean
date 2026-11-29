import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63190

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [5, 6]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.and, [7, 14]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [8, 16]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.or, [4, 18]⟩,
    ⟨.and, [17, 19]⟩,
    ⟨.or, [15, 20]⟩,
    ⟨.or, [12, 21]⟩], 22⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950689 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_63190

theorem PEqualNP.Outside.L_meta_63190 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950689 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_63190.circuit, PEqualNP.Outside.L_meta_63190.gates_ok, PEqualNP.Outside.L_meta_63190.reads_ok, by decide,
    PEqualNP.Outside.L_meta_63190.rep_ok⟩

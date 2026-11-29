import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65078

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.and, [0, 14]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [16, 17]⟩,
    ⟨.or, [15, 18]⟩,
    ⟨.or, [13, 19]⟩], 20⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18397639 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_65078

theorem PEqualNP.Outside.L_meta_65078 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18397639 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_65078.circuit, PEqualNP.Outside.L_meta_65078.gates_ok, PEqualNP.Outside.L_meta_65078.reads_ok, by decide,
    PEqualNP.Outside.L_meta_65078.rep_ok⟩

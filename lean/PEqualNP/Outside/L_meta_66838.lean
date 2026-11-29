import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66838

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [8, 11]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [4, 14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [17, 18]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [20, 21]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [3, 23]⟩,
    ⟨.and, [9, 24]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [1, 26]⟩,
    ⟨.or, [25, 27]⟩,
    ⟨.or, [22, 28]⟩,
    ⟨.or, [19, 29]⟩,
    ⟨.or, [16, 30]⟩], 31⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59826689106 (6 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_66838

theorem PEqualNP.Outside.L_meta_66838 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59826689106 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_66838.circuit, PEqualNP.Outside.L_meta_66838.gates_ok, PEqualNP.Outside.L_meta_66838.reads_ok, by decide,
    PEqualNP.Outside.L_meta_66838.rep_ok⟩

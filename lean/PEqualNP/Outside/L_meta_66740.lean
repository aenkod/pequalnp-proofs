import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66740

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [8, 9]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.or, [0, 14]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [4, 17]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.and, [19, 20]⟩,
    ⟨.or, [11, 1]⟩,
    ⟨.or, [10, 0]⟩,
    ⟨.and, [22, 23]⟩,
    ⟨.or, [21, 24]⟩,
    ⟨.or, [18, 25]⟩,
    ⟨.or, [16, 26]⟩], 27⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15488574508 (6 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_66740

theorem PEqualNP.Outside.L_meta_66740 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15488574508 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_66740.circuit, PEqualNP.Outside.L_meta_66740.gates_ok, PEqualNP.Outside.L_meta_66740.reads_ok, by decide,
    PEqualNP.Outside.L_meta_66740.rep_ok⟩

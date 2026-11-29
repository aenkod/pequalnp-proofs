import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79980

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [8, 10]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.or, [3, 14]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [9, 16]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.or, [7, 18]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [19, 20]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.or, [7, 23]⟩,
    ⟨.and, [22, 24]⟩,
    ⟨.or, [21, 25]⟩,
    ⟨.or, [17, 26]⟩], 27⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30568003418 (6 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_79980

theorem PEqualNP.Outside.L_meta_79980 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30568003418 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_79980.circuit, PEqualNP.Outside.L_meta_79980.gates_ok, PEqualNP.Outside.L_meta_79980.reads_ok, by decide,
    PEqualNP.Outside.L_meta_79980.rep_ok⟩

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80040

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [17, 18]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.or, [1, 14]⟩,
    ⟨.or, [2, 21]⟩,
    ⟨.or, [9, 22]⟩,
    ⟨.or, [0, 23]⟩,
    ⟨.and, [20, 24]⟩,
    ⟨.or, [19, 25]⟩,
    ⟨.or, [16, 26]⟩], 27⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7720470487 (6 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_80040

theorem PEqualNP.Outside.L_meta_80040 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7720470487 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_80040.circuit, PEqualNP.Outside.L_meta_80040.gates_ok, PEqualNP.Outside.L_meta_80040.reads_ok, by decide,
    PEqualNP.Outside.L_meta_80040.rep_ok⟩

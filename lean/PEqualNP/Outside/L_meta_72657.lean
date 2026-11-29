import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72657

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [5, 9]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.or, [4, 14]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [5, 17]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [1, 19]⟩,
    ⟨.or, [0, 20]⟩,
    ⟨.and, [18, 21]⟩,
    ⟨.or, [16, 22]⟩], 23⟩

theorem gates_ok : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20530657 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_72657

theorem PEqualNP.Outside.L_meta_72657 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20530657 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_72657.circuit, PEqualNP.Outside.L_meta_72657.gates_ok, PEqualNP.Outside.L_meta_72657.reads_ok, by decide,
    PEqualNP.Outside.L_meta_72657.rep_ok⟩

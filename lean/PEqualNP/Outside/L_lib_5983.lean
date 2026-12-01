import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5983

def enc {n : Nat} (p : Fin n → Bool) : Nat := ∑ i : Fin n, if p i then 2 ^ (i : Nat) else 0

theorem enc_succ {n : Nat} (p : Fin (n + 1) → Bool) :
    enc p = enc (fun i : Fin n => p i.castSucc) + if p (Fin.last n) = true then 2 ^ n else 0 := by
  unfold enc
  rw [Fin.sum_univ_castSucc]
  rfl

theorem enc_lt : ∀ {n : Nat} (p : Fin n → Bool), enc p < 2 ^ n := by
  intro n
  induction n with
  | zero => intro p; simp [enc]
  | succ n ih =>
    intro p
    rw [enc_succ]
    have := ih (fun i : Fin n => p i.castSucc)
    rw [pow_succ]
    split <;> omega

theorem testBit_enc : ∀ {n : Nat} (p : Fin n → Bool) (i : Fin n), (enc p).testBit i = p i := by
  intro n
  induction n with
  | zero => intro p i; exact i.elim0
  | succ n ih =>
    intro p i
    rw [enc_succ]
    have hlt := enc_lt (fun i : Fin n => p i.castSucc)
    induction i using Fin.lastCases with
    | last =>
      cases hp : p (Fin.last n)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_zero, Fin.val_last, Nat.testBit_lt_two_pow hlt]
      · simp only [↓reduceIte]
        rw [Nat.add_comm, Fin.val_last, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        rfl
    | cast j =>
      have hj := ih (fun i : Fin n => p i.castSucc) j
      cases hp : p (Fin.last n)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_zero, Fin.val_castSucc, hj]
      · simp only [↓reduceIte]
        rw [Nat.add_comm, Fin.val_castSucc, Nat.testBit_two_pow_add_gt j.isLt, hj]

def dcube (c : Nat) : Fin 6 → Fin 3 := fun i => ⟨c / 3 ^ (i : Nat) % 3, Nat.mod_lt _ (by decide)⟩

theorem cover_of_check (T K : Nat) (L : List Nat) (hK : L.length ≤ K)
    (hc : ∀ m, m < 2 ^ 6 → (Nat.testBit T m = true ↔
      ∃ c ∈ L, ∀ i : Fin 6, dcube c i = (2 : Fin 3) ∨ dcube c i = (if Nat.testBit m i then 1 else 0))) :
    ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ K ∧ ∀ x : Fin 6 → Bool,
      (Nat.testBit T (enc x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := by
  refine ⟨(L.map dcube).toFinset, ?_, ?_⟩
  · refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map]
    exact hK
  · intro x
    rw [hc (enc x) (enc_lt x)]
    constructor
    · rintro ⟨c, hcL, h⟩
      refine ⟨dcube c, List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hcL, rfl⟩), ?_⟩
      intro i
      have h' := h i
      rw [testBit_enc x i] at h'
      exact h'
    · rintro ⟨cube, hcube, h⟩
      obtain ⟨c, hcL, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hcube)
      refine ⟨c, hcL, ?_⟩
      intro i
      rw [testBit_enc x i]
      exact h i

def cubes : List Nat := [72, 544, 65, 568, 193, 552, 528, 52, 576, 580, 594, 604, 228, 453, 332, 370, 446]

theorem chk : ∀ m, m < 2 ^ 6 → (Nat.testBit ((1775434617 : Nat) + (3886013512 : Nat) * 4294967296) m = true ↔
    ∃ c ∈ cubes, ∀ i : Fin 6, dcube c i = (2 : Fin 3) ∨ dcube c i = (if Nat.testBit m i then 1 else 0)) := by
  decide +kernel

theorem main : ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 17 ∧ ∀ x : Fin 6 → Bool,
    (Nat.testBit ((1775434617 : Nat) + (3886013512 : Nat) * 4294967296) (enc x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) :=
  cover_of_check ((1775434617 : Nat) + (3886013512 : Nat) * 4294967296) 17 cubes (by decide) chk

end PEqualNP.Outside.L_lib_5983

theorem PEqualNP.Outside.L_lib_5983 :
(let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 17 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1775434617 : Nat) + (3886013512 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) :=
  PEqualNP.Outside.L_lib_5983.main

/-
Complete resolution of Question 3 from:
  A. Savchenko and M. Zarichnyi,
  "Open problems in the theory of fuzzy metric spaces",
  Matematychni Studii 43(1), 2015, pp. 110-112.

Question 3:
  "Is the obtained fuzzy metric space of all compact fuzzy mm-spaces
   separable? Is it completable?"

Resolution:
  - Separability: YES (theorem `cfmm_separable`).
  - Completability: NO (theorem `cfmm_not_completable`).
  - Combined: theorem `question3_resolution`.

Standalone Lean 4 (Init-only, zero external imports, standard axioms only).
-/

namespace FuzzyGromovProkhorov

-- ============================================================================
-- SECTION 1: RATIONAL NUMBERS Q (QUOTIENT CONSTRUCTION)
-- ============================================================================

structure RawQ where
  num : Int
  den : Nat
  den_pos : 0 < den

def rawEq (a b : RawQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem rawEq_refl (a : RawQ) : rawEq a a := rfl

theorem rawEq_symm {a b : RawQ} (h : rawEq a b) : rawEq b a := h.symm

theorem rawEq_trans {a b c : RawQ} (hab : rawEq a b) (hbc : rawEq b c) : rawEq a c := by
  have hbp := b.den_pos
  have hb : (b.den : Int) ≠ 0 := by omega
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb h1

instance rawQSetoid : Setoid RawQ where
  r := rawEq
  iseqv := ⟨rawEq_refl, rawEq_symm, rawEq_trans⟩

def Q : Type := Quotient rawQSetoid

def mkQ' (r : RawQ) : Q := Quotient.mk rawQSetoid r

def mkQ (n : Int) (d : Nat) (hd : 0 < d) : Q :=
  mkQ' ⟨n, d, hd⟩

def qOfInt (n : Int) : Q := mkQ n 1 Nat.zero_lt_one
def qOfNat (n : Nat) : Q := qOfInt (n : Int)

instance : OfNat Q n where
  ofNat := qOfNat n

def rawAdd (a b : RawQ) : RawQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def rawNeg (a : RawQ) : RawQ :=
  ⟨-a.num, a.den, a.den_pos⟩

def rawMul (a b : RawQ) : RawQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def rawLe (a b : RawQ) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

theorem qSound {a b : RawQ} (h : rawEq a b) : mkQ' a = mkQ' b :=
  Quotient.sound h

theorem rawAdd_resp {a1 a2 b1 b2 : RawQ} (ha : rawEq a1 a2) (hb : rawEq b1 b2) :
    rawEq (rawAdd a1 b1) (rawAdd a2 b2) := by
  unfold rawEq rawAdd at *
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  have h1 : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
            a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by ac_rfl
      _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
      _ = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl
  have h2 : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
            b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by ac_rfl
      _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
      _ = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl
  rw [h1, h2]

theorem rawNeg_resp {a1 a2 : RawQ} (ha : rawEq a1 a2) : rawEq (rawNeg a1) (rawNeg a2) := by
  unfold rawEq rawNeg at *
  calc (-a1.num) * (a2.den : Int) = -(a1.num * (a2.den : Int)) := Int.neg_mul _ _
    _ = -(a2.num * (a1.den : Int)) := by rw [ha]
    _ = (-a2.num) * (a1.den : Int) := (Int.neg_mul _ _).symm

theorem rawMul_resp {a1 a2 b1 b2 : RawQ} (ha : rawEq a1 a2) (hb : rawEq b1 b2) :
    rawEq (rawMul a1 b1) (rawMul a2 b2) := by
  unfold rawEq rawMul at *
  simp only [Int.natCast_mul]
  calc a1.num * b1.num * ((a2.den : Int) * (b2.den : Int))
      = (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := by ac_rfl
    _ = (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by rw [ha, hb]
    _ = a2.num * b2.num * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl

theorem rawLe_resp_imp {a1 a2 b1 b2 : RawQ} (ha : rawEq a1 a2) (hb : rawEq b1 b2)
    (h : rawLe a1 b1) : rawLe a2 b2 := by
  unfold rawEq rawLe at *
  have ha1 := a1.den_pos; have hb1 := b1.den_pos; have ha2 := a2.den_pos; have hb2 := b2.den_pos
  have hd1 : (0 : Int) < (a1.den : Int) * (b1.den : Int) := Int.mul_pos (by omega) (by omega)
  have hd2 : (0 : Int) < (a2.den : Int) * (b2.den : Int) := Int.mul_pos (by omega) (by omega)
  have hmul : (a1.num * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) ≤
              (b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hd2)
  have hL : (a1.num * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) =
            (a2.num * (b2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
    calc (a1.num * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int))
        = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by ac_rfl
      _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
      _ = (a2.num * (b2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl
  have hR : (b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) =
            (b2.num * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
    calc (b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int))
        = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by ac_rfl
      _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
      _ = (b2.num * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl
  rw [hL, hR] at hmul
  exact Int.le_of_mul_le_mul_right hmul hd1

def qAdd : Q → Q → Q :=
  Quotient.lift₂ (fun a b => mkQ' (rawAdd a b))
    (fun _ _ _ _ ha hb => qSound (rawAdd_resp ha hb))

def qNeg : Q → Q :=
  Quotient.lift (fun a => mkQ' (rawNeg a))
    (fun _ _ ha => qSound (rawNeg_resp ha))

def qMul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => mkQ' (rawMul a b))
    (fun _ _ _ _ ha hb => qSound (rawMul_resp ha hb))

def qLe : Q → Q → Prop :=
  Quotient.lift₂ rawLe
    (fun _ _ _ _ ha hb => propext ⟨rawLe_resp_imp ha hb, rawLe_resp_imp (rawEq_symm ha) (rawEq_symm hb)⟩)

def qLt (a b : Q) : Prop := qLe a b ∧ a ≠ b

instance : Add Q := ⟨qAdd⟩
instance : Neg Q := ⟨qNeg⟩
instance : Sub Q := ⟨fun a b => qAdd a (qNeg b)⟩
instance : Mul Q := ⟨qMul⟩
instance : LE Q := ⟨qLe⟩
instance : LT Q := ⟨qLt⟩

def rawInv (r : RawQ) : Q :=
  if h : 0 < r.num then mkQ (r.den : Int) r.num.toNat (by omega)
  else if h2 : r.num < 0 then mkQ (-(r.den : Int)) (-r.num).toNat (by omega)
  else 0

theorem rawInv_resp {a b : RawQ} (hab : rawEq a b) : rawInv a = rawInv b := by
  unfold rawEq at hab
  have hap := a.den_pos; have hbp := b.den_pos
  unfold rawInv
  by_cases ha1 : 0 < a.num
  · have hb1 : 0 < b.num := by
      have hpos : (0 : Int) < b.num * (a.den : Int) := by
        rw [← hab]; exact Int.mul_pos ha1 (by omega)
      exact Classical.byContradiction fun hnb => by
        have hle : b.num ≤ 0 := by omega
        have hnp : b.num * (a.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
        omega
    simp only [ha1, hb1, ↓reduceDIte, mkQ]
    apply qSound; unfold rawEq
    have hta : (a.num.toNat : Int) = a.num := by omega
    have htb : (b.num.toNat : Int) = b.num := by omega
    rw [hta, htb]
    calc (a.den : Int) * b.num = b.num * (a.den : Int) := Int.mul_comm _ _
      _ = a.num * (b.den : Int) := hab.symm
      _ = (b.den : Int) * a.num := Int.mul_comm _ _
  · by_cases ha2 : a.num < 0
    · have hb2 : b.num < 0 := by
        have hneg : b.num * (a.den : Int) < 0 := by
          rw [← hab]; exact Int.mul_neg_of_neg_of_pos ha2 (by omega)
        exact Classical.byContradiction fun hnb => by
          have hge : 0 ≤ b.num := by omega
          have hnn : 0 ≤ b.num * (a.den : Int) := Int.mul_nonneg hge (by omega)
          omega
      have hb1 : ¬ (0 < b.num) := by omega
      simp only [ha1, ha2, hb1, hb2, ↓reduceDIte, mkQ]
      apply qSound; unfold rawEq
      have hta : ((-a.num).toNat : Int) = -a.num := by omega
      have htb : ((-b.num).toNat : Int) = -b.num := by omega
      rw [hta, htb]
      calc (-(a.den : Int)) * (-b.num) = (a.den : Int) * b.num := Int.neg_mul_neg _ _
        _ = b.num * (a.den : Int) := Int.mul_comm _ _
        _ = a.num * (b.den : Int) := hab.symm
        _ = (b.den : Int) * a.num := Int.mul_comm _ _
        _ = (-(b.den : Int)) * (-a.num) := (Int.neg_mul_neg _ _).symm
    · have ha0 : a.num = 0 := by omega
      have hb0 : b.num = 0 := by
        rw [ha0, Int.zero_mul] at hab
        have hda : (a.den : Int) ≠ 0 := by omega
        rcases Int.mul_eq_zero.mp hab.symm with h | h
        · exact h
        · exact absurd h hda
      have hb1 : ¬ (0 < b.num) := by omega
      have hb2 : ¬ (b.num < 0) := by omega
      simp only [ha1, ha2, hb1, hb2, ↓reduceDIte]

def qInv : Q → Q := Quotient.lift rawInv (fun _ _ h => rawInv_resp h)
def qDiv (a b : Q) : Q := a * qInv b
instance : Div Q := ⟨qDiv⟩

-- Ordered field laws for Q
theorem q_add_comm (a b : Q) : a + b = b + a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply qSound; unfold rawEq rawAdd; simp only [Int.natCast_mul]
  rw [Int.add_comm (a.num * _), Int.mul_comm (a.den : Int)]

theorem q_add_assoc (a b c : Q) : (a + b) + c = a + (b + c) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply qSound; unfold rawEq rawAdd; simp only [Int.natCast_mul]
  simp only [Int.add_mul]
  have h1 : a.num * (b.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
            a.num * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
  have h2 : b.num * (a.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
            b.num * (c.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
  have h3 : c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
            c.num * (b.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
  rw [h1, h2, h3, Int.add_assoc]

theorem q_zero_add (a : Q) : (0 : Q) + a = a := by
  induction a using Quotient.ind with | _ a =>
  apply qSound; unfold rawEq rawAdd; simp

theorem q_add_zero (a : Q) : a + (0 : Q) = a := by
  rw [q_add_comm, q_zero_add]

theorem q_add_neg (a : Q) : a + (-a) = 0 := by
  induction a using Quotient.ind with | _ a =>
  apply qSound; unfold rawEq rawAdd rawNeg
  have : a.num * (a.den : Int) + (-a.num) * (a.den : Int) = 0 := by
    rw [Int.neg_mul]; omega
  rw [this]; simp

theorem q_sub_eq_add_neg (a b : Q) : a - b = a + (-b) := rfl

theorem q_neg_neg (a : Q) : -(-a) = a := by
  induction a using Quotient.ind with | _ a =>
  apply qSound; unfold rawEq rawNeg; simp

theorem q_neg_add (a b : Q) : -(a + b) = -a + -b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply qSound; unfold rawEq rawAdd rawNeg
  simp only [Int.neg_add, Int.neg_mul]

theorem q_mul_comm (a b : Q) : a * b = b * a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply qSound; unfold rawEq rawMul; simp only [Int.natCast_mul]; ac_rfl

theorem q_mul_assoc (a b c : Q) : (a * b) * c = a * (b * c) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply qSound; unfold rawEq rawMul; simp only [Int.natCast_mul]; ac_rfl

theorem q_one_mul (a : Q) : (1 : Q) * a = a := by
  induction a using Quotient.ind with | _ a =>
  apply qSound; unfold rawEq rawMul; simp

theorem q_mul_one (a : Q) : a * (1 : Q) = a := by
  rw [q_mul_comm, q_one_mul]

theorem q_zero_mul (a : Q) : (0 : Q) * a = 0 := by
  induction a using Quotient.ind with | _ a =>
  apply qSound; unfold rawEq rawMul; simp

theorem q_mul_add (a b c : Q) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply qSound; unfold rawEq rawAdd rawMul; simp only [Int.natCast_mul]
  simp only [Int.mul_add, Int.add_mul]
  have h1 : a.num * (b.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
            a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by ac_rfl
  have h2 : a.num * (c.num * (b.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
            a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by ac_rfl
  rw [h1, h2]

theorem q_add_mul (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [q_mul_comm, q_mul_add, q_mul_comm c a, q_mul_comm c b]

theorem q_neg_mul (a b : Q) : (-a) * b = -(a * b) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply qSound; unfold rawEq rawMul rawNeg; simp only [Int.neg_mul]

theorem q_mul_neg (a b : Q) : a * (-b) = -(a * b) := by
  rw [q_mul_comm, q_neg_mul, q_mul_comm]

theorem q_mul_inv (a : Q) (ha : a ≠ 0) : a * qInv a = 1 := by
  induction a using Quotient.ind with | _ a =>
  have hne : a.num ≠ 0 := by
    intro h0; apply ha; apply qSound; unfold rawEq; simp [h0]
  change mkQ' a * rawInv a = mkQ' ⟨1, 1, Nat.zero_lt_one⟩
  unfold rawInv
  by_cases hp : 0 < a.num
  · simp only [hp, ↓reduceDIte, mkQ]
    apply qSound; unfold rawEq rawMul; simp only [Int.natCast_mul]
    have hta : (a.num.toNat : Int) = a.num := by omega
    rw [hta]; ac_rfl
  · have hn : a.num < 0 := by omega
    simp only [hp, hn, ↓reduceDIte, mkQ]
    apply qSound; unfold rawEq rawMul; simp only [Int.natCast_mul]
    have hta : ((-a.num).toNat : Int) = -a.num := by omega
    rw [hta, Int.mul_neg, Int.mul_neg]; ac_rfl

theorem q_inv_mul (a : Q) (ha : a ≠ 0) : qInv a * a = 1 := by
  rw [q_mul_comm, q_mul_inv a ha]

theorem q_le_refl (a : Q) : a ≤ a := by
  induction a using Quotient.ind with | _ a => exact Int.le_refl _

theorem q_le_trans {a b c : Q} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  change rawLe a c; change rawLe a b at hab; change rawLe b c at hbc
  unfold rawLe at *
  have hap := a.den_pos; have hbp := b.den_pos; have hcp := c.den_pos
  have hb : (0 : Int) < (b.den : Int) := by omega
  have h1 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    have ha : (0 : Int) ≤ (a.den : Int) := by omega
    have hc : (0 : Int) ≤ (c.den : Int) := by omega
    have s1 := Int.mul_le_mul_of_nonneg_right hab hc
    have s2 := Int.mul_le_mul_of_nonneg_right hbc ha
    have e1 : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) := by ac_rfl
    have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
    have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
    omega
  exact Int.le_of_mul_le_mul_right h1 hb

theorem q_le_antisymm {a b : Q} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply qSound; change rawLe a b at hab; change rawLe b a at hba
  unfold rawLe rawEq at *; omega

theorem q_le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change rawLe a b ∨ rawLe b a; unfold rawLe; omega

theorem q_lt_iff_rawLt (a b : RawQ) :
    (mkQ' a < mkQ' b) ↔ a.num * (b.den : Int) < b.num * (a.den : Int) := by
  constructor
  · rintro ⟨hle, hne⟩
    change rawLe a b at hle; unfold rawLe at hle
    have hneq : a.num * (b.den : Int) ≠ b.num * (a.den : Int) := by
      intro heq; exact hne (qSound heq)
    omega
  · intro hlt
    refine ⟨Int.le_of_lt hlt, ?_⟩
    intro heq
    have hraw : rawEq a b := Quotient.exact heq
    unfold rawEq at hraw; omega

theorem q_lt_trans {a b c : Q} (hab : a < b) (hbc : b < c) : a < c := by
  refine ⟨q_le_trans hab.1 hbc.1, ?_⟩
  intro hac; rw [hac] at hab
  exact hbc.2 (q_le_antisymm hbc.1 hab.1)

theorem q_lt_of_lt_of_le {a b c : Q} (hab : a < b) (hbc : b ≤ c) : a < c := by
  refine ⟨q_le_trans hab.1 hbc, ?_⟩
  intro hac; rw [hac] at hab
  exact hab.2 (q_le_antisymm hab.1 hbc)

theorem q_lt_of_le_of_lt {a b c : Q} (hab : a ≤ b) (hbc : b < c) : a < c := by
  refine ⟨q_le_trans hab hbc.1, ?_⟩
  intro hac; rw [← hac] at hbc
  exact hbc.2 (q_le_antisymm hbc.1 hab)

theorem q_not_lt_self (a : Q) : ¬ (a < a) := fun h => h.2 rfl

theorem q_lt_or_ge (a b : Q) : a < b ∨ b ≤ a := by
  rcases q_le_total a b with h | h
  · by_cases heq : a = b
    · right; rw [heq]; exact q_le_refl b
    · left; exact ⟨h, heq⟩
  · right; exact h

theorem q_add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  change rawLe (rawAdd a c) (rawAdd b c); change rawLe a b at h
  unfold rawLe rawAdd at *; simp only [Int.natCast_mul, Int.add_mul]
  have hc2 : (0 : Int) ≤ (c.den : Int) * (c.den : Int) := Int.mul_nonneg (by omega) (by omega)
  have hm := Int.mul_le_mul_of_nonneg_right h hc2
  have e1 : a.num * (c.den : Int) * ((b.den : Int) * (c.den : Int)) =
            a.num * (b.den : Int) * ((c.den : Int) * (c.den : Int)) := by ac_rfl
  have e2 : b.num * (c.den : Int) * ((a.den : Int) * (c.den : Int)) =
            b.num * (a.den : Int) * ((c.den : Int) * (c.den : Int)) := by ac_rfl
  have e3 : c.num * (a.den : Int) * ((b.den : Int) * (c.den : Int)) =
            c.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by ac_rfl
  omega

theorem q_add_lt_add_right {a b : Q} (h : a < b) (c : Q) : a + c < b + c := by
  refine ⟨q_add_le_add_right h.1 c, ?_⟩
  intro heq
  apply h.2
  calc a = a + 0 := (q_add_zero a).symm
    _ = a + (c + -c) := by rw [q_add_neg]
    _ = (a + c) + -c := (q_add_assoc _ _ _).symm
    _ = (b + c) + -c := by rw [heq]
    _ = b + (c + -c) := q_add_assoc _ _ _
    _ = b + 0 := by rw [q_add_neg]
    _ = b := q_add_zero b

theorem q_add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have s1 := q_add_le_add_right h1 c
  have s2 := q_add_le_add_right h2 b
  rw [q_add_comm c b, q_add_comm d b] at s2
  exact q_le_trans s1 s2

theorem q_add_lt_add {a b c d : Q} (h1 : a < b) (h2 : c < d) : a + c < b + d := by
  have s1 := q_add_lt_add_right h1 c
  have s2 := q_add_lt_add_right h2 b
  rw [q_add_comm c b, q_add_comm d b] at s2
  exact q_lt_trans s1 s2

theorem q_neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change rawLe (rawNeg b) (rawNeg a); change rawLe a b at h
  unfold rawLe rawNeg at *; simp only [Int.neg_mul]; omega

theorem q_neg_lt_neg {a b : Q} (h : a < b) : -b < -a := by
  refine ⟨q_neg_le_neg h.1, ?_⟩
  intro heq; apply h.2
  have := congrArg Neg.neg heq
  rw [q_neg_neg, q_neg_neg] at this; exact this.symm

theorem q_mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  change rawLe (rawMul a c) (rawMul b c); change rawLe a b at h; change rawLe ⟨0, 1, Nat.zero_lt_one⟩ c at hc
  unfold rawLe rawMul at *; simp only [Int.natCast_mul]
  have hc0 : 0 ≤ c.num := by simp at hc; exact hc
  have hcd : (0 : Int) ≤ c.num * (c.den : Int) := Int.mul_nonneg hc0 (by omega)
  have hm := Int.mul_le_mul_of_nonneg_right h hcd
  have e1 : a.num * c.num * ((b.den : Int) * (c.den : Int)) =
            a.num * (b.den : Int) * (c.num * (c.den : Int)) := by ac_rfl
  have e2 : b.num * c.num * ((a.den : Int) * (c.den : Int)) =
            b.num * (a.den : Int) * (c.num * (c.den : Int)) := by ac_rfl
  omega

theorem q_mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change mkQ' ⟨0, 1, Nat.zero_lt_one⟩ < mkQ' a at ha
  change mkQ' ⟨0, 1, Nat.zero_lt_one⟩ < mkQ' b at hb
  rw [q_lt_iff_rawLt] at ha hb
  simp at ha hb
  change mkQ' ⟨0, 1, Nat.zero_lt_one⟩ < mkQ' (rawMul a b)
  rw [q_lt_iff_rawLt]; unfold rawMul
  simp
  exact Int.mul_pos ha hb

theorem q_inv_pos {a : Q} (ha : 0 < a) : 0 < qInv a := by
  induction a using Quotient.ind with | _ a =>
  change mkQ' ⟨0, 1, Nat.zero_lt_one⟩ < mkQ' a at ha
  rw [q_lt_iff_rawLt] at ha
  have hap : 0 < a.num := by simp at ha; exact ha
  have hdp := a.den_pos
  change mkQ' ⟨0, 1, Nat.zero_lt_one⟩ < rawInv a
  unfold rawInv; simp only [hap, ↓reduceDIte, mkQ]
  rw [q_lt_iff_rawLt]; simp; omega

theorem q_mul_lt_mul_of_pos_right {a b c : Q} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  refine ⟨q_mul_le_mul_of_nonneg_right h.1 hc.1, ?_⟩
  intro heq; apply h.2
  have hcne : c ≠ 0 := fun h0 => hc.2 h0.symm
  calc a = a * 1 := (q_mul_one a).symm
    _ = a * (c * qInv c) := by rw [q_mul_inv c hcne]
    _ = (a * c) * qInv c := (q_mul_assoc _ _ _).symm
    _ = (b * c) * qInv c := by rw [heq]
    _ = b * (c * qInv c) := q_mul_assoc _ _ _
    _ = b * 1 := by rw [q_mul_inv c hcne]
    _ = b := q_mul_one b

theorem q_div_lt_div_of_pos {a b c : Q} (h : a < b) (hc : 0 < c) : a / c < b / c :=
  q_mul_lt_mul_of_pos_right h (q_inv_pos hc)

theorem q_zero_lt_one : (0 : Q) < 1 := by
  change mkQ' ⟨0, 1, Nat.zero_lt_one⟩ < mkQ' ⟨1, 1, Nat.zero_lt_one⟩
  rw [q_lt_iff_rawLt]; simp

theorem q_zero_lt_two : (0 : Q) < 2 := by
  change mkQ' ⟨0, 1, Nat.zero_lt_one⟩ < mkQ' ⟨2, 1, Nat.zero_lt_one⟩
  rw [q_lt_iff_rawLt]; simp

theorem q_half_pos : (0 : Q) < (1 : Q) / 2 :=
  q_mul_pos q_zero_lt_one (q_inv_pos q_zero_lt_two)

theorem q_mid_between {a b : Q} (h : a < b) : a < (a + b) / 2 ∧ (a + b) / 2 < b := by
  have h2 : (2 : Q) = 1 + 1 := by
    apply qSound; unfold rawEq rawAdd; simp
  have h2ne : (2 : Q) ≠ 0 := fun h0 => q_zero_lt_two.2 h0.symm
  have h2a : a + a = a * 2 := by rw [h2, q_mul_add, q_mul_one]
  have h2b : b + b = b * 2 := by rw [h2, q_mul_add, q_mul_one]
  constructor
  · have s1 : a + a < a + b := by rw [q_add_comm a a, q_add_comm a b]; exact q_add_lt_add_right h a
    have s2 := q_div_lt_div_of_pos s1 q_zero_lt_two
    have ea : (a + a) / 2 = a := by
      show (a + a) * qInv 2 = a
      rw [h2a, q_mul_assoc, q_mul_inv 2 h2ne, q_mul_one]
    rw [ea] at s2; exact s2
  · have s1 : a + b < b + b := q_add_lt_add_right h b
    have s2 := q_div_lt_div_of_pos s1 q_zero_lt_two
    have eb : (b + b) / 2 = b := by
      show (b + b) * qInv 2 = b
      rw [h2b, q_mul_assoc, q_mul_inv 2 h2ne, q_mul_one]
    rw [eb] at s2; exact s2

theorem q_archimedean (x : Q) : ∃ n : Nat, x < qOfNat n := by
  induction x using Quotient.ind with | _ x =>
  have hdp := x.den_pos
  refine ⟨x.num.toNat + 1, ?_⟩
  change mkQ' x < mkQ' ⟨((x.num.toNat + 1 : Nat) : Int), 1, Nat.zero_lt_one⟩
  rw [q_lt_iff_rawLt]; simp
  have hd : (1 : Int) ≤ (x.den : Int) := by omega
  have h1 : x.num < ((x.num.toNat + 1 : Nat) : Int) := by omega
  have h2 : ((x.num.toNat + 1 : Nat) : Int) ≤ ((x.num.toNat + 1 : Nat) : Int) * (x.den : Int) := by
    have := Int.mul_le_mul_of_nonneg_left hd (by omega : (0 : Int) ≤ ((x.num.toNat + 1 : Nat) : Int))
    rw [Int.mul_one] at this; exact this
  have h3 : ((x.num.toNat + 1 : Nat) : Int) = (max x.num 0 + 1 : Int) := by omega
  rw [← h3]; omega

theorem q_sub_pos_iff {a b : Q} : 0 < b - a ↔ a < b := by
  constructor
  · intro h
    have s := q_add_lt_add_right h a
    rw [q_zero_add] at s
    have e : (b - a) + a = b := by
      show (b + -a) + a = b
      rw [q_add_assoc, q_add_comm (-a) a, q_add_neg, q_add_zero]
    rw [e] at s; exact s
  · intro h
    have s := q_add_lt_add_right h (-a)
    rw [q_add_neg] at s; exact s

theorem q_nat_pos {n : Nat} (hn : 0 < n) : (0 : Q) < qOfNat n := by
  change mkQ' ⟨0, 1, Nat.zero_lt_one⟩ < mkQ' ⟨(n : Int), 1, Nat.zero_lt_one⟩
  rw [q_lt_iff_rawLt]; simp; omega

theorem q_nat_add (m n : Nat) : qOfNat (m + n) = qOfNat m + qOfNat n := by
  apply qSound; unfold rawEq rawAdd; simp

-- ============================================================================
-- SECTION 2: DEDEKIND REAL NUMBERS R
-- ============================================================================

structure R where
  cut : Q → Prop
  nonempty : ∃ q, cut q
  bounded : ∃ q, ¬ cut q
  down : ∀ {p q}, cut q → p < q → cut p
  open_up : ∀ {p}, cut p → ∃ q, p < q ∧ cut q

theorem rExt {x y : R} (h : ∀ q, x.cut q ↔ y.cut q) : x = y := by
  cases x; cases y; congr 1; funext q; exact propext (h q)

def rLe (x y : R) : Prop := ∀ q, x.cut q → y.cut q
def rLt (x y : R) : Prop := ∃ q, ¬ x.cut q ∧ y.cut q

instance : LE R := ⟨rLe⟩
instance : LT R := ⟨rLt⟩

def rOfQ (r : Q) : R where
  cut q := q < r
  nonempty := ⟨r - 1, by
    have h := q_add_lt_add_right (q_neg_lt_neg q_zero_lt_one) r
    rw [q_add_comm (-1) r, q_add_comm (-0) r] at h
    have h0 : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
    rw [h0, q_add_zero] at h; exact h⟩
  bounded := ⟨r, q_not_lt_self r⟩
  down hq hpq := q_lt_trans hpq hq
  open_up {p} hp := let ⟨h1, h2⟩ := q_mid_between hp; ⟨(p + r) / 2, h1, h2⟩

instance : OfNat R n where
  ofNat := rOfQ (qOfNat n)

theorem r_le_refl (x : R) : x ≤ x := fun _ h => h
theorem r_le_trans {x y z : R} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := fun q hq => h2 q (h1 q hq)
theorem r_le_antisymm {x y : R} (h1 : x ≤ y) (h2 : y ≤ x) : x = y :=
  rExt fun q => ⟨h1 q, h2 q⟩

theorem r_le_of_lt {x y : R} (h : x < y) : x ≤ y := by
  rcases h with ⟨q, hnq, hqy⟩
  intro p hpx
  rcases q_lt_or_ge p q with hpq | hqp
  · exact y.down hqy hpq
  · exfalso
    rcases q_lt_or_ge q p with hlt | hle
    · exact hnq (x.down hpx hlt)
    · rw [q_le_antisymm hle hqp] at hpx; exact hnq hpx

theorem r_lt_or_ge (x y : R) : x < y ∨ y ≤ x := by
  by_cases h : ∃ q, ¬ x.cut q ∧ y.cut q
  · exact Or.inl h
  · right; intro q hqy
    exact Classical.byContradiction fun hnx => h ⟨q, hnx, hqy⟩

theorem r_le_total (x y : R) : x ≤ y ∨ y ≤ x := by
  rcases r_lt_or_ge x y with h | h
  · exact Or.inl (r_le_of_lt h)
  · exact Or.inr h

theorem r_not_lt_self (x : R) : ¬ (x < x) := fun ⟨_, h1, h2⟩ => h1 h2

theorem r_lt_of_lt_of_le {x y z : R} (h1 : x < y) (h2 : y ≤ z) : x < z := by
  rcases h1 with ⟨q, hnx, hqy⟩; exact ⟨q, hnx, h2 q hqy⟩

theorem r_lt_of_le_of_lt {x y z : R} (h1 : x ≤ y) (h2 : y < z) : x < z := by
  rcases h2 with ⟨q, hny, hqz⟩; exact ⟨q, fun hqx => hny (h1 q hqx), hqz⟩

theorem r_lt_trans {x y z : R} (h1 : x < y) (h2 : y < z) : x < z :=
  r_lt_of_lt_of_le h1 (r_le_of_lt h2)

theorem r_not_le_of_lt {x y : R} (h : x < y) : ¬ (y ≤ x) := by
  intro hle; exact r_not_lt_self x (r_lt_of_lt_of_le h hle)

theorem r_cut_of_lt_ofQ {x : R} {q : Q} (h : rOfQ q < x) : x.cut q := by
  rcases h with ⟨p, hnp, hpx⟩
  change ¬ (p < q) at hnp
  rcases q_lt_or_ge q p with hqp | hpq
  · exact x.down hpx hqp
  · have heq : p = q := q_le_antisymm hpq (by rcases q_lt_or_ge p q with h1 | h2; exact absurd h1 hnp; exact h2)
    rw [← heq]; exact hpx

theorem r_ofQ_lt_of_cut {x : R} {q : Q} (h : x.cut q) : rOfQ q < x :=
  ⟨q, q_not_lt_self q, h⟩

theorem r_lt_ofQ_of_not_cut {x : R} {q : Q} (h : ¬ x.cut q) : x ≤ rOfQ q := by
  intro p hpx
  rcases q_lt_or_ge p q with hpq | hqp
  · exact hpq
  · exfalso
    rcases q_lt_or_ge q p with hlt | hle
    · exact h (x.down hpx hlt)
    · rw [q_le_antisymm hle hqp] at hpx; exact h hpx

theorem r_exists_rat_between {x y : R} (h : x < y) : ∃ q : Q, x < rOfQ q ∧ rOfQ q < y := by
  rcases h with ⟨p, hnx, hpy⟩
  rcases y.open_up hpy with ⟨q, hpq, hqy⟩
  refine ⟨q, ⟨p, hnx, hpq⟩, r_ofQ_lt_of_cut hqy⟩

theorem r_ofQ_le_iff {a b : Q} : rOfQ a ≤ rOfQ b ↔ a ≤ b := by
  constructor
  · intro h
    rcases q_lt_or_ge b a with hba | hab
    · exact absurd (h b hba) (q_not_lt_self b)
    · exact hab
  · intro h q hq; exact q_lt_of_lt_of_le hq h

theorem r_ofQ_lt_iff {a b : Q} : rOfQ a < rOfQ b ↔ a < b := by
  constructor
  · rintro ⟨q, hna, hqb⟩
    rcases q_lt_or_ge q a with hqa | haq
    · exact absurd hqa hna
    · exact q_lt_of_le_of_lt haq hqb
  · intro h; exact ⟨a, q_not_lt_self a, h⟩

-- Addition on R
def rAdd (x y : R) : R where
  cut q := ∃ a b, x.cut a ∧ y.cut b ∧ q = a + b
  nonempty :=
    let ⟨a, ha⟩ := x.nonempty
    let ⟨b, hb⟩ := y.nonempty
    ⟨a + b, a, b, ha, hb, rfl⟩
  bounded :=
    let ⟨a, ha⟩ := x.bounded
    let ⟨b, hb⟩ := y.bounded
    ⟨a + b, fun ⟨c, d, hc, hd, heq⟩ => by
      have hca : c < a := r_lt_ofQ_of_not_cut ha c hc
      have hdb : d < b := r_lt_ofQ_of_not_cut hb d hd
      have hlt := q_add_lt_add hca hdb
      rw [← heq] at hlt; exact q_not_lt_self _ hlt⟩
  down := by
    rintro p q ⟨a, b, ha, hb, rfl⟩ hpq
    refine ⟨p - b, b, x.down ha ?_, hb, ?_⟩
    · have h1 := q_add_lt_add_right hpq (-b)
      have e : (a + b) + -b = a := by rw [q_add_assoc, q_add_neg, q_add_zero]
      rw [e] at h1; exact h1
    · show p = (p + -b) + b
      rw [q_add_assoc, q_add_comm (-b) b, q_add_neg, q_add_zero]
  open_up := by
    rintro p ⟨a, b, ha, hb, rfl⟩
    rcases x.open_up ha with ⟨a', haa', ha'⟩
    exact ⟨a' + b, q_add_lt_add_right haa' b, a', b, ha', hb, rfl⟩

-- Negation on R: q < -x iff ∃ r < -q, ¬ x.cut r
def rNeg (x : R) : R where
  cut q := ∃ r, r < -q ∧ ¬ x.cut r
  nonempty :=
    let ⟨r, hr⟩ := x.bounded
    ⟨-(r + 1), r, by
      rw [q_neg_neg]
      have h := q_add_lt_add_right q_zero_lt_one r
      rw [q_zero_add, q_add_comm 1 r] at h; exact h, hr⟩
  bounded :=
    let ⟨a, ha⟩ := x.nonempty
    ⟨-a, fun ⟨r, hra, hnr⟩ => by
      rw [q_neg_neg] at hra
      exact hnr (x.down ha hra)⟩
  down := by
    rintro p q ⟨r, hrq, hnr⟩ hpq
    exact ⟨r, q_lt_trans hrq (q_neg_lt_neg hpq), hnr⟩
  open_up := by
    rintro p ⟨r, hrp, hnr⟩
    rcases q_mid_between hrp with ⟨h1, h2⟩
    refine ⟨-((r + (-p)) / 2), ?_, r, by rw [q_neg_neg]; exact h1, hnr⟩
    have := q_neg_lt_neg h2; rw [q_neg_neg] at this; exact this

instance : Add R := ⟨rAdd⟩
instance : Neg R := ⟨rNeg⟩
instance : Sub R := ⟨fun x y => rAdd x (rNeg y)⟩

theorem r_add_comm (x y : R) : x + y = y + x := rExt fun q => by
  constructor <;> (rintro ⟨a, b, ha, hb, rfl⟩; exact ⟨b, a, hb, ha, q_add_comm _ _⟩)

theorem r_add_assoc (x y z : R) : (x + y) + z = x + (y + z) := rExt fun q => by
  constructor
  · rintro ⟨ab, c, ⟨a, b, ha, hb, rfl⟩, hc, rfl⟩
    exact ⟨a, b + c, ha, ⟨b, c, hb, hc, rfl⟩, q_add_assoc a b c⟩
  · rintro ⟨a, bc, ha, ⟨b, c, hb, hc, rfl⟩, rfl⟩
    exact ⟨a + b, c, ⟨a, b, ha, hb, rfl⟩, hc, (q_add_assoc a b c).symm⟩

theorem r_ofQ_add (a b : Q) : rOfQ (a + b) = rOfQ a + rOfQ b := rExt fun q => by
  constructor
  · intro hq
    have hpos : 0 < (a + b) - q := q_sub_pos_iff.mpr hq
    let d := ((a + b) - q) / 2
    have hd : 0 < d := q_mul_pos hpos q_half_pos
    have h2d : d + d = (a + b) - q := by
      have h2 : (2 : Q) = 1 + 1 := by apply qSound; unfold rawEq rawAdd; simp
      have h2ne : (2 : Q) ≠ 0 := fun h0 => q_zero_lt_two.2 h0.symm
      show ((a + b) - q) * qInv 2 + ((a + b) - q) * qInv 2 = (a + b) - q
      rw [← q_mul_add, ← q_one_mul (qInv 2), ← q_add_mul, ← h2]
      rw [q_mul_inv 2 h2ne, q_mul_one]
    refine ⟨a - d, b - d, ?_, ?_, ?_⟩
    · change a + -d < a
      have := q_add_lt_add_right (q_neg_lt_neg hd) a
      have h0 : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
      rw [h0, q_zero_add, q_add_comm (-d) a] at this; exact this
    · change b + -d < b
      have := q_add_lt_add_right (q_neg_lt_neg hd) b
      have h0 : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
      rw [h0, q_zero_add, q_add_comm (-d) b] at this; exact this
    · show q = (a + -d) + (b + -d)
      have e1 : (a + -d) + (b + -d) = (a + b) + -(d + d) := by
        rw [q_neg_add]
        calc (a + -d) + (b + -d) = a + (-d + (b + -d)) := q_add_assoc _ _ _
          _ = a + ((b + -d) + -d) := by rw [q_add_comm (-d) (b + -d)]
          _ = a + (b + (-d + -d)) := by rw [q_add_assoc b (-d) (-d)]
          _ = (a + b) + (-d + -d) := (q_add_assoc _ _ _).symm
      rw [e1, h2d]
      show q = (a + b) + -((a + b) + -q)
      rw [q_neg_add, q_neg_neg, ← q_add_assoc, q_add_neg, q_zero_add]
  · rintro ⟨c, d, hc, hd, rfl⟩; exact q_add_lt_add hc hd

theorem r_zero_add (x : R) : (0 : R) + x = x := rExt fun q => by
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    change a < (0 : Q) at ha
    have hlt : a + b < b := by
      have := q_add_lt_add_right ha b; rw [q_zero_add] at this; exact this
    exact x.down hb hlt
  · intro hqx
    rcases x.open_up hqx with ⟨b, hqb, hbx⟩
    refine ⟨q - b, b, ?_, hbx, ?_⟩
    · change q + -b < 0
      have := q_add_lt_add_right hqb (-b); rw [q_add_neg] at this; exact this
    · show q = (q + -b) + b
      rw [q_add_assoc, q_add_comm (-b) b, q_add_neg, q_add_zero]

theorem r_add_zero (x : R) : x + (0 : R) = x := by rw [r_add_comm, r_zero_add]

theorem r_gap_exists (x : R) {eps : Q} (heps : 0 < eps) :
    ∃ a b : Q, x.cut a ∧ ¬ x.cut b ∧ b - a = eps := by
  rcases x.nonempty with ⟨a0, ha0⟩
  rcases x.bounded with ⟨b0, hb0⟩
  have hlt : a0 < b0 := r_lt_ofQ_of_not_cut hb0 a0 ha0
  rcases q_archimedean ((b0 - a0) / eps) with ⟨N, hN⟩
  have hbound : ¬ x.cut (a0 + qOfNat N * eps) := by
    intro hcut
    have h1 : b0 - a0 < qOfNat N * eps := by
      have hm := q_mul_lt_mul_of_pos_right hN heps
      have hene : eps ≠ 0 := fun h0 => heps.2 h0.symm
      have el : (b0 - a0) / eps * eps = b0 - a0 := by
        show (b0 - a0) * qInv eps * eps = b0 - a0
        rw [q_mul_assoc, q_inv_mul eps hene, q_mul_one]
      rw [el] at hm; exact hm
    have h2 : b0 < a0 + qOfNat N * eps := by
      have := q_add_lt_add_right h1 a0
      have el : (b0 - a0) + a0 = b0 := by
        show (b0 + -a0) + a0 = b0
        rw [q_add_assoc, q_add_comm (-a0) a0, q_add_neg, q_add_zero]
      rw [el, q_add_comm _ a0] at this; exact this
    exact hb0 (x.down hcut h2)
  have aux : ∀ n : Nat, ¬ x.cut (a0 + qOfNat n * eps) →
      ∃ k : Nat, x.cut (a0 + qOfNat k * eps) ∧ ¬ x.cut (a0 + qOfNat (k + 1) * eps) := by
    intro n
    induction n with
    | zero =>
      intro h0; exfalso
      have e : a0 + qOfNat 0 * eps = a0 := by
        change a0 + (0 : Q) * eps = a0; rw [q_zero_mul, q_add_zero]
      rw [e] at h0; exact h0 ha0
    | succ m ih =>
      intro hsucc
      by_cases hm : x.cut (a0 + qOfNat m * eps)
      · exact ⟨m, hm, hsucc⟩
      · exact ih hm
  rcases aux N hbound with ⟨k, hk1, hk2⟩
  refine ⟨a0 + qOfNat k * eps, a0 + qOfNat (k + 1) * eps, hk1, hk2, ?_⟩
  rw [q_nat_add k 1, q_add_mul]
  have e1 : qOfNat 1 * eps = eps := q_one_mul eps
  rw [e1]
  show (a0 + (qOfNat k * eps + eps)) + -(a0 + qOfNat k * eps) = eps
  rw [← q_add_assoc, q_add_comm (a0 + qOfNat k * eps) eps, q_add_assoc, q_add_neg, q_add_zero]

theorem r_add_neg (x : R) : x + (-x) = 0 := rExt fun q => by
  constructor
  · rintro ⟨a, b, ha, ⟨r, hrb, hnr⟩, rfl⟩
    change a + b < 0
    have har : a < r := r_lt_ofQ_of_not_cut hnr a ha
    have hab : a < -b := q_lt_trans har hrb
    have hsum := q_add_lt_add_right hab b
    rw [q_add_comm (-b) b, q_add_neg] at hsum; exact hsum
  · intro hq
    change q < 0 at hq
    have hpos : 0 < -q := by
      have := q_neg_lt_neg hq
      have h0 : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
      rw [h0] at this; exact this
    have heps : 0 < (-q) / 2 := q_mul_pos hpos q_half_pos
    rcases r_gap_exists x heps with ⟨a, b, ha, hnb, hba⟩
    refine ⟨a, q - a, ha, ⟨b, ?_, hnb⟩, ?_⟩
    · have h1 : b < a + (-q) := by
        have hm : (-q) / 2 < -q := by
          have h00 : (0 : Q) < -q := hpos
          have := (q_mid_between h00).2
          rw [q_zero_add] at this; exact this
        have hba_lt : b - a < -q := by rw [hba]; exact hm
        have := q_add_lt_add_right hba_lt a
        have el : (b - a) + a = b := by
          show (b + -a) + a = b
          rw [q_add_assoc, q_add_comm (-a) a, q_add_neg, q_add_zero]
        rw [el, q_add_comm (-q) a] at this; exact this
      have e : -(q - a) = a + (-q) := by
        show -(q + -a) = a + -q
        rw [q_neg_add, q_neg_neg, q_add_comm]
      rw [e]; exact h1
    · show q = a + (q + -a)
      rw [q_add_comm q (-a), ← q_add_assoc, q_add_neg, q_zero_add]

theorem r_neg_add_cancel_left (x y : R) : -x + (x + y) = y := by
  rw [← r_add_assoc, r_add_comm (-x) x, r_add_neg, r_zero_add]

theorem r_sub_eq_add_neg (x y : R) : x - y = x + (-y) := rfl

theorem r_neg_neg (x : R) : -(-x) = x := by
  calc -(-x) = -(-x) + 0 := (r_add_zero _).symm
    _ = -(-x) + (-x + x) := by rw [r_add_comm (-x) x, r_add_neg]
    _ = (-(-x) + -x) + x := (r_add_assoc _ _ _).symm
    _ = 0 + x := by rw [r_add_comm (-(-x)) (-x), r_add_neg]
    _ = x := r_zero_add x

theorem r_neg_add (x y : R) : -(x + y) = -x + -y := by
  have h : (x + y) + (-x + -y) = 0 := by
    calc (x + y) + (-x + -y) = (x + -x) + (y + -y) := by
          rw [r_add_assoc, ← r_add_assoc y (-x) (-y), r_add_comm y (-x), r_add_assoc (-x) y (-y), ← r_add_assoc]
      _ = 0 + 0 := by rw [r_add_neg, r_add_neg]
      _ = 0 := r_add_zero 0
  calc -(x + y) = -(x + y) + 0 := (r_add_zero _).symm
    _ = -(x + y) + ((x + y) + (-x + -y)) := by rw [h]
    _ = -x + -y := r_neg_add_cancel_left (x + y) (-x + -y)

theorem r_ofQ_neg (a : Q) : rOfQ (-a) = -(rOfQ a) := by
  have h : rOfQ a + rOfQ (-a) = 0 := by
    rw [← r_ofQ_add, q_add_neg]; rfl
  calc rOfQ (-a) = -(rOfQ a) + (rOfQ a + rOfQ (-a)) := (r_neg_add_cancel_left _ _).symm
    _ = -(rOfQ a) + 0 := by rw [h]
    _ = -(rOfQ a) := r_add_zero _

theorem r_ofQ_sub (a b : Q) : rOfQ (a - b) = rOfQ a - rOfQ b := by
  show rOfQ (a + -b) = rOfQ a + -(rOfQ b)
  rw [r_ofQ_add, r_ofQ_neg]

theorem r_add_le_add_right {x y : R} (h : x ≤ y) (z : R) : x + z ≤ y + z := by
  rintro q ⟨a, b, ha, hb, rfl⟩
  exact ⟨a, b, h a ha, hb, rfl⟩

theorem r_add_le_add {x y z w : R} (h1 : x ≤ y) (h2 : z ≤ w) : x + z ≤ y + w := by
  have s1 := r_add_le_add_right h1 z
  have s2 := r_add_le_add_right h2 y
  rw [r_add_comm z y, r_add_comm w y] at s2
  exact r_le_trans s1 s2

theorem r_add_lt_add_right {x y : R} (h : x < y) (z : R) : x + z < y + z := by
  have hle := r_add_le_add_right (r_le_of_lt h) z
  rcases r_lt_or_ge (x + z) (y + z) with hlt | hge
  · exact hlt
  · exfalso
    have heq : x + z = y + z := r_le_antisymm hle hge
    have hxy : x = y := by
      calc x = (x + z) + -z := by rw [r_add_assoc, r_add_neg, r_add_zero]
        _ = (y + z) + -z := by rw [heq]
        _ = y := by rw [r_add_assoc, r_add_neg, r_add_zero]
    rw [hxy] at h; exact r_not_lt_self y h

theorem r_add_lt_add {x y z w : R} (h1 : x < y) (h2 : z < w) : x + z < y + w := by
  have s1 := r_add_lt_add_right h1 z
  have s2 := r_add_lt_add_right h2 y
  rw [r_add_comm z y, r_add_comm w y] at s2
  exact r_lt_trans s1 s2

theorem r_neg_le_neg {x y : R} (h : x ≤ y) : -y ≤ -x := by
  rintro q ⟨r, hrq, hny⟩
  exact ⟨r, hrq, fun hrx => hny (h r hrx)⟩

theorem r_neg_lt_neg {x y : R} (h : x < y) : -y < -x := by
  have s := r_add_lt_add_right (r_add_lt_add_right h (-x)) (-y)
  have eL : (x + -x) + -y = -y := by rw [r_add_neg, r_zero_add]
  have eR : (y + -x) + -y = -x := by
    rw [r_add_comm y (-x), r_add_assoc, r_add_neg, r_add_zero]
  rw [eL, eR] at s; exact s

theorem r_sub_pos_iff {x y : R} : 0 < y - x ↔ x < y := by
  constructor
  · intro h
    have s := r_add_lt_add_right h x
    rw [r_zero_add] at s
    have e : (y - x) + x = y := by
      show (y + -x) + x = y
      rw [r_add_assoc, r_add_comm (-x) x, r_add_neg, r_add_zero]
    rw [e] at s; exact s
  · intro h
    have s := r_add_lt_add_right h (-x)
    rw [r_add_neg] at s; exact s

theorem r_le_sub_iff {x y z : R} : x ≤ y - z ↔ x + z ≤ y := by
  constructor
  · intro h
    have s := r_add_le_add_right h z
    have e : (y - z) + z = y := by
      show (y + -z) + z = y; rw [r_add_assoc, r_add_comm (-z) z, r_add_neg, r_add_zero]
    rw [e] at s; exact s
  · intro h
    have s := r_add_le_add_right h (-z)
    have e : (x + z) + -z = x := by rw [r_add_assoc, r_add_neg, r_add_zero]
    rw [e] at s; exact s

theorem r_sub_le_iff {x y z : R} : x - y ≤ z ↔ x ≤ z + y := by
  constructor
  · intro h
    have s := r_add_le_add_right h y
    have e : (x - y) + y = x := by
      show (x + -y) + y = x; rw [r_add_assoc, r_add_comm (-y) y, r_add_neg, r_add_zero]
    rw [e] at s; exact s
  · intro h
    have s := r_add_le_add_right h (-y)
    have e : (z + y) + -y = z := by rw [r_add_assoc, r_add_neg, r_add_zero]
    rw [e] at s; exact s

-- Max, Min, Abs on R
def rMax (x y : R) : R where
  cut q := x.cut q ∨ y.cut q
  nonempty := let ⟨a, ha⟩ := x.nonempty; ⟨a, Or.inl ha⟩
  bounded := by
    rcases x.bounded with ⟨a, ha⟩
    rcases y.bounded with ⟨b, hb⟩
    rcases q_le_total a b with hab | hba
    · refine ⟨b, fun h => h.elim (fun hbx => ha ?_) hb⟩
      rcases q_lt_or_ge a b with hlt | hge
      · exact x.down hbx hlt
      · rw [q_le_antisymm hab hge]; exact hbx
    · refine ⟨a, fun h => h.elim ha (fun hay => hb ?_)⟩
      rcases q_lt_or_ge b a with hlt | hge
      · exact y.down hay hlt
      · rw [q_le_antisymm hba hge]; exact hay
  down hq hpq := hq.elim (fun hx => Or.inl (x.down hx hpq)) (fun hy => Or.inr (y.down hy hpq))
  open_up hp := hp.elim
    (fun hx => let ⟨q, h1, h2⟩ := x.open_up hx; ⟨q, h1, Or.inl h2⟩)
    (fun hy => let ⟨q, h1, h2⟩ := y.open_up hy; ⟨q, h1, Or.inr h2⟩)

theorem le_rMax_left (x y : R) : x ≤ rMax x y := fun _ h => Or.inl h
theorem le_rMax_right (x y : R) : y ≤ rMax x y := fun _ h => Or.inr h
theorem rMax_le {x y z : R} (h1 : x ≤ z) (h2 : y ≤ z) : rMax x y ≤ z :=
  fun q h => h.elim (h1 q) (h2 q)

def rAbs (x : R) : R := rMax x (-x)

theorem rAbs_nonneg (x : R) : (0 : R) ≤ rAbs x := by
  rcases r_le_total 0 x with h | h
  · exact r_le_trans h (le_rMax_left x (-x))
  · have hneg : (0 : R) ≤ -x := by
      have s := r_neg_le_neg h
      have h0 : -(0 : R) = 0 := by
        change -(rOfQ 0) = rOfQ 0
        rw [← r_ofQ_neg]; apply rExt; intro q; change q < -0 ↔ q < 0
        have : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
        rw [this]
      rw [h0] at s; exact s
    exact r_le_trans hneg (le_rMax_right x (-x))

theorem rAbs_lt_iff {x eps : R} : rAbs x < eps ↔ -eps < x ∧ x < eps := by
  constructor
  · intro h
    have h1 : x < eps := r_lt_of_le_of_lt (le_rMax_left x (-x)) h
    have h2 : -x < eps := r_lt_of_le_of_lt (le_rMax_right x (-x)) h
    have h3 : -eps < x := by have := r_neg_lt_neg h2; rw [r_neg_neg] at this; exact this
    exact ⟨h3, h1⟩
  · rintro ⟨h1, h2⟩
    have h1' : -x < eps := by have := r_neg_lt_neg h1; rw [r_neg_neg] at this; exact this
    rcases r_le_total x (-x) with hle | hle
    · have : rMax x (-x) = -x := r_le_antisymm (rMax_le hle (r_le_refl _)) (le_rMax_right _ _)
      unfold rAbs; rw [this]; exact h1'
    · have : rMax x (-x) = x := r_le_antisymm (rMax_le (r_le_refl _) hle) (le_rMax_left _ _)
      unfold rAbs; rw [this]; exact h2

-- Rational scalar multiplication on R: qSMul c x
def qSMulPos (c : Q) (hc : 0 < c) (x : R) : R where
  cut q := x.cut (q / c)
  nonempty :=
    let ⟨a, ha⟩ := x.nonempty
    ⟨a * c, by
      have hcne : c ≠ 0 := fun h0 => hc.2 h0.symm
      have e : (a * c) / c = a := by
        show (a * c) * qInv c = a; rw [q_mul_assoc, q_mul_inv c hcne, q_mul_one]
      rw [e]; exact ha⟩
  bounded :=
    let ⟨b, hb⟩ := x.bounded
    ⟨b * c, by
      have hcne : c ≠ 0 := fun h0 => hc.2 h0.symm
      have e : (b * c) / c = b := by
        show (b * c) * qInv c = b; rw [q_mul_assoc, q_mul_inv c hcne, q_mul_one]
      rw [e]; exact hb⟩
  down hq hpq := x.down hq (q_div_lt_div_of_pos hpq hc)
  open_up {p} hp := by
    rcases x.open_up hp with ⟨r, hpr, hr⟩
    have hcne : c ≠ 0 := fun h0 => hc.2 h0.symm
    refine ⟨r * c, ?_, ?_⟩
    · have hm := q_mul_lt_mul_of_pos_right hpr hc
      have e : p / c * c = p := by
        show p * qInv c * c = p; rw [q_mul_assoc, q_inv_mul c hcne, q_mul_one]
      rw [e] at hm; exact hm
    · have e : (r * c) / c = r := by
        show (r * c) * qInv c = r; rw [q_mul_assoc, q_mul_inv c hcne, q_mul_one]
      rw [e]; exact hr

noncomputable def qSMul (c : Q) (x : R) : R :=
  open Classical in
  if h : 0 < c then qSMulPos c h x
  else if h2 : 0 < -c then -(qSMulPos (-c) h2 x)
  else 0

theorem qSMul_of_pos {c : Q} (hc : 0 < c) (x : R) : qSMul c x = qSMulPos c hc x := by
  unfold qSMul; simp only [hc, ↓reduceDIte]

theorem qSMul_ofQ_pos {c : Q} (hc : 0 < c) (a : Q) : qSMul c (rOfQ a) = rOfQ (c * a) := by
  rw [qSMul_of_pos hc]
  apply rExt; intro q
  change q / c < a ↔ q < c * a
  have hcne : c ≠ 0 := fun h0 => hc.2 h0.symm
  constructor
  · intro h
    have hm := q_mul_lt_mul_of_pos_right h hc
    have e : q / c * c = q := by show q * qInv c * c = q; rw [q_mul_assoc, q_inv_mul c hcne, q_mul_one]
    rw [e, q_mul_comm a c] at hm; exact hm
  · intro h
    have hd := q_div_lt_div_of_pos h hc
    have e : (c * a) / c = a := by
      show (c * a) * qInv c = a; rw [q_mul_comm c a, q_mul_assoc, q_mul_inv c hcne, q_mul_one]
    rw [e] at hd; exact hd

theorem qSMul_add_pos {c : Q} (hc : 0 < c) (x y : R) : qSMul c (x + y) = qSMul c x + qSMul c y := by
  rw [qSMul_of_pos hc, qSMul_of_pos hc, qSMul_of_pos hc]
  have hcne : c ≠ 0 := fun h0 => hc.2 h0.symm
  apply rExt; intro q
  change (∃ a b, x.cut a ∧ y.cut b ∧ q / c = a + b) ↔ (∃ a' b', x.cut (a' / c) ∧ y.cut (b' / c) ∧ q = a' + b')
  constructor
  · rintro ⟨a, b, ha, hb, heq⟩
    refine ⟨a * c, b * c, ?_, ?_, ?_⟩
    · have e : (a * c) / c = a := by show (a * c) * qInv c = a; rw [q_mul_assoc, q_mul_inv c hcne, q_mul_one]
      rw [e]; exact ha
    · have e : (b * c) / c = b := by show (b * c) * qInv c = b; rw [q_mul_assoc, q_mul_inv c hcne, q_mul_one]
      rw [e]; exact hb
    · rw [← q_add_mul, ← heq]
      show q = q * qInv c * c; rw [q_mul_assoc, q_inv_mul c hcne, q_mul_one]
  · rintro ⟨a', b', ha', hb', rfl⟩
    refine ⟨a' / c, b' / c, ha', hb', ?_⟩
    show (a' + b') * qInv c = a' * qInv c + b' * qInv c
    exact q_add_mul a' b' (qInv c)

theorem qSMul_mono_pos {c : Q} (hc : 0 < c) {x y : R} (h : x ≤ y) : qSMul c x ≤ qSMul c y := by
  rw [qSMul_of_pos hc, qSMul_of_pos hc]
  intro q hq; exact h (q / c) hq

theorem qSMul_strictMono_pos {c : Q} (hc : 0 < c) {x y : R} (h : x < y) : qSMul c x < qSMul c y := by
  rw [qSMul_of_pos hc, qSMul_of_pos hc]
  rcases h with ⟨q, hnx, hqy⟩
  have hcne : c ≠ 0 := fun h0 => hc.2 h0.symm
  have e : (q * c) / c = q := by show (q * c) * qInv c = q; rw [q_mul_assoc, q_mul_inv c hcne, q_mul_one]
  refine ⟨q * c, ?_, ?_⟩
  · change ¬ x.cut ((q * c) / c); rw [e]; exact hnx
  · change y.cut ((q * c) / c); rw [e]; exact hqy

theorem qSMul_one (x : R) : qSMul 1 x = x := by
  rw [qSMul_of_pos q_zero_lt_one]
  apply rExt; intro q
  change x.cut (q * qInv 1) ↔ x.cut q
  have h1 : qInv 1 = 1 := by
    have := q_one_mul (qInv 1); rw [q_mul_inv 1 (fun h => q_zero_lt_one.2 h.symm)] at this; exact this.symm
  rw [h1, q_mul_one]

theorem qSMul_assoc_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) (x : R) :
    qSMul (a * b) x = qSMul a (qSMul b x) := by
  rw [qSMul_of_pos (q_mul_pos ha hb), qSMul_of_pos ha, qSMul_of_pos hb]
  apply rExt; intro q
  change x.cut (q / (a * b)) ↔ x.cut ((q / a) / b)
  have hane : a ≠ 0 := fun h => ha.2 h.symm
  have hbne : b ≠ 0 := fun h => hb.2 h.symm
  have hab : a * b ≠ 0 := fun h => (q_mul_pos ha hb).2 h.symm
  have hinv : qInv (a * b) = qInv a * qInv b := by
    have h1 : (a * b) * (qInv a * qInv b) = 1 := by
      calc (a * b) * (qInv a * qInv b) = (a * qInv a) * (b * qInv b) := by
            rw [q_mul_assoc, ← q_mul_assoc b (qInv a) (qInv b), q_mul_comm b (qInv a), q_mul_assoc (qInv a) b (qInv b), ← q_mul_assoc]
        _ = 1 * 1 := by rw [q_mul_inv a hane, q_mul_inv b hbne]
        _ = 1 := q_mul_one 1
    calc qInv (a * b) = qInv (a * b) * 1 := (q_mul_one _).symm
      _ = qInv (a * b) * ((a * b) * (qInv a * qInv b)) := by rw [h1]
      _ = (qInv (a * b) * (a * b)) * (qInv a * qInv b) := (q_mul_assoc _ _ _).symm
      _ = 1 * (qInv a * qInv b) := by rw [q_inv_mul (a * b) hab]
      _ = qInv a * qInv b := q_one_mul _
  have e : q / (a * b) = (q / a) / b := by
    show q * qInv (a * b) = (q * qInv a) * qInv b
    rw [hinv, q_mul_assoc]
  rw [e]

theorem qSMul_add_coeff_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) (x : R) :
    qSMul (a + b) x = qSMul a x + qSMul b x := by
  have hab : 0 < a + b := by
    have := q_add_lt_add ha hb; rw [q_zero_add] at this; exact this
  rw [qSMul_of_pos hab, qSMul_of_pos ha, qSMul_of_pos hb]
  have hane : a ≠ 0 := fun h => ha.2 h.symm
  have hbne : b ≠ 0 := fun h => hb.2 h.symm
  have habne : a + b ≠ 0 := fun h => hab.2 h.symm
  apply rExt; intro q
  change x.cut (q / (a + b)) ↔ ∃ u v, x.cut (u / a) ∧ x.cut (v / b) ∧ q = u + v
  constructor
  · intro hq
    let r := q / (a + b)
    refine ⟨r * a, r * b, ?_, ?_, ?_⟩
    · have e : (r * a) / a = r := by show (r * a) * qInv a = r; rw [q_mul_assoc, q_mul_inv a hane, q_mul_one]
      rw [e]; exact hq
    · have e : (r * b) / b = r := by show (r * b) * qInv b = r; rw [q_mul_assoc, q_mul_inv b hbne, q_mul_one]
      rw [e]; exact hq
    · rw [← q_mul_add]
      show q = q * qInv (a + b) * (a + b)
      rw [q_mul_assoc, q_inv_mul (a + b) habne, q_mul_one]
  · rintro ⟨u, v, hu, hv, rfl⟩
    have hmul_u : u = (u / a) * a := by show u = u * qInv a * a; rw [q_mul_assoc, q_inv_mul a hane, q_mul_one]
    have hmul_v : v = (v / b) * b := by show v = v * qInv b * b; rw [q_mul_assoc, q_inv_mul b hbne, q_mul_one]
    rcases q_le_total (u / a) (v / b) with hle | hle
    · have h1 : u + v ≤ (v / b) * (a + b) := by
        rw [q_mul_add, ← hmul_v]
        have s := q_mul_le_mul_of_nonneg_right hle ha.1
        rw [← hmul_u] at s
        exact q_add_le_add_right s v
      have h2 : (u + v) / (a + b) ≤ v / b := by
        have s := q_mul_le_mul_of_nonneg_right h1 (q_inv_pos hab).1
        have e : (v / b) * (a + b) * qInv (a + b) = v / b := by
          rw [q_mul_assoc, q_mul_inv (a + b) habne, q_mul_one]
        rw [e] at s; exact s
      rcases q_lt_or_ge ((u + v) / (a + b)) (v / b) with hlt | hge
      · exact x.down hv hlt
      · rw [q_le_antisymm h2 hge]; exact hv
    · have h1 : u + v ≤ (u / a) * (a + b) := by
        rw [q_mul_add, ← hmul_u]
        have s := q_mul_le_mul_of_nonneg_right hle hb.1
        rw [← hmul_v] at s
        rw [q_add_comm u v, q_add_comm u ((u / a) * b)]
        exact q_add_le_add_right s u
      have h2 : (u + v) / (a + b) ≤ u / a := by
        have s := q_mul_le_mul_of_nonneg_right h1 (q_inv_pos hab).1
        have e : (u / a) * (a + b) * qInv (a + b) = u / a := by
          rw [q_mul_assoc, q_mul_inv (a + b) habne, q_mul_one]
        rw [e] at s; exact s
      rcases q_lt_or_ge ((u + v) / (a + b)) (u / a) with hlt | hge
      · exact x.down hu hlt
      · rw [q_le_antisymm h2 hge]; exact hu

-- Dedekind completeness: rSup and rInf
def rSup (S : R → Prop) (hne : ∃ x, S x) (hbdd : ∃ M, ∀ x, S x → x ≤ M) : R where
  cut q := ∃ x, S x ∧ x.cut q
  nonempty :=
    let ⟨x, hx⟩ := hne
    let ⟨q, hq⟩ := x.nonempty
    ⟨q, x, hx, hq⟩
  bounded :=
    let ⟨M, hM⟩ := hbdd
    let ⟨q, hnq⟩ := M.bounded
    ⟨q, fun ⟨x, hx, hxq⟩ => hnq (hM x hx q hxq)⟩
  down := by rintro p q ⟨x, hx, hxq⟩ hpq; exact ⟨x, hx, x.down hxq hpq⟩
  open_up := by rintro p ⟨x, hx, hxp⟩; rcases x.open_up hxp with ⟨q, hpq, hxq⟩; exact ⟨q, hpq, x, hx, hxq⟩

theorem le_rSup {S : R → Prop} {hne : ∃ x, S x} {hbdd : ∃ M, ∀ x, S x → x ≤ M}
    {x : R} (hx : S x) : x ≤ rSup S hne hbdd :=
  fun _ hq => ⟨x, hx, hq⟩

theorem rSup_le {S : R → Prop} {hne : ∃ x, S x} {hbdd : ∃ M, ∀ x, S x → x ≤ M}
    {B : R} (hB : ∀ x, S x → x ≤ B) : rSup S hne hbdd ≤ B :=
  fun q ⟨x, hx, hxq⟩ => hB x hx q hxq

theorem exists_lt_of_lt_rSup {S : R → Prop} {hne : ∃ x, S x} {hbdd : ∃ M, ∀ x, S x → x ≤ M}
    {a : R} (h : a < rSup S hne hbdd) : ∃ x, S x ∧ a < x := by
  rcases h with ⟨q, hna, ⟨x, hx, hxq⟩⟩
  exact ⟨x, hx, ⟨q, hna, hxq⟩⟩

def rInf (S : R → Prop) (hne : ∃ x, S x) (hbdd : ∃ m, ∀ x, S x → m ≤ x) : R :=
  -(rSup (fun y => S (-y))
    (let ⟨x, hx⟩ := hne; ⟨-x, by rw [r_neg_neg]; exact hx⟩)
    (let ⟨m, hm⟩ := hbdd; ⟨-m, fun y hy => by
      have := r_neg_le_neg (hm (-y) hy); rw [r_neg_neg] at this; exact this⟩))

theorem rInf_le {S : R → Prop} {hne : ∃ x, S x} {hbdd : ∃ m, ∀ x, S x → m ≤ x}
    {x : R} (hx : S x) : rInf S hne hbdd ≤ x := by
  unfold rInf
  have h1 := @le_rSup (fun y => S (-y))
    (let ⟨x, hx⟩ := hne; ⟨-x, by rw [r_neg_neg]; exact hx⟩)
    (let ⟨m, hm⟩ := hbdd; ⟨-m, fun y hy => by
      have := r_neg_le_neg (hm (-y) hy); rw [r_neg_neg] at this; exact this⟩)
    (-x) (by rw [r_neg_neg]; exact hx)
  have h2 := r_neg_le_neg h1
  rw [r_neg_neg] at h2; exact h2

theorem le_rInf {S : R → Prop} {hne : ∃ x, S x} {hbdd : ∃ m, ∀ x, S x → m ≤ x}
    {B : R} (hB : ∀ x, S x → B ≤ x) : B ≤ rInf S hne hbdd := by
  unfold rInf
  have h1 := @rSup_le (fun y => S (-y))
    (let ⟨x, hx⟩ := hne; ⟨-x, by rw [r_neg_neg]; exact hx⟩)
    (let ⟨m, hm⟩ := hbdd; ⟨-m, fun y hy => by
      have := r_neg_le_neg (hm (-y) hy); rw [r_neg_neg] at this; exact this⟩)
    (-B) (fun y hy => by
      have := r_neg_le_neg (hB (-y) hy); rw [r_neg_neg] at this; exact this)
  have h2 := r_neg_le_neg h1
  rw [r_neg_neg] at h2; exact h2

theorem exists_lt_of_rInf_lt {S : R → Prop} {hne : ∃ x, S x} {hbdd : ∃ m, ∀ x, S x → m ≤ x}
    {b : R} (h : rInf S hne hbdd < b) : ∃ x, S x ∧ x < b := by
  unfold rInf at h
  have h1 : -b < rSup (fun y => S (-y))
      (let ⟨x, hx⟩ := hne; ⟨-x, by rw [r_neg_neg]; exact hx⟩)
      (let ⟨m, hm⟩ := hbdd; ⟨-m, fun y hy => by
        have := r_neg_le_neg (hm (-y) hy); rw [r_neg_neg] at this; exact this⟩) := by
    have := r_neg_lt_neg h; rw [r_neg_neg] at this; exact this
  rcases exists_lt_of_lt_rSup h1 with ⟨y, hy, hlt⟩
  refine ⟨-y, hy, ?_⟩
  have := r_neg_lt_neg hlt; rw [r_neg_neg] at this; exact this

theorem r_archimedean (x : R) : ∃ n : Nat, x < rOfQ (qOfNat n) := by
  rcases x.bounded with ⟨q, hnq⟩
  rcases q_archimedean q with ⟨n, hn⟩
  refine ⟨n, r_lt_of_le_of_lt (r_lt_ofQ_of_not_cut hnq) (r_ofQ_lt_iff.mpr hn)⟩

theorem r_floor_nat (x : R) (hx : (0 : R) ≤ x) :
    ∃ k : Nat, rOfQ (qOfNat k) ≤ x ∧ x < rOfQ (qOfNat (k + 1)) := by
  rcases r_archimedean x with ⟨N, hN⟩
  have aux : ∀ n : Nat, x < rOfQ (qOfNat n) →
      ∃ k : Nat, rOfQ (qOfNat k) ≤ x ∧ x < rOfQ (qOfNat (k + 1)) := by
    intro n
    induction n with
    | zero =>
      intro h0
      exact absurd (r_lt_of_le_of_lt hx h0) (r_not_lt_self _)
    | succ m ih =>
      intro hsucc
      rcases r_lt_or_ge x (rOfQ (qOfNat m)) with hlt | hge
      · exact ih hlt
      · exact ⟨m, hge, hsucc⟩
  exact aux N hN

-- ============================================================================
-- SECTION 3: FUZZY METRIC SPACES, BOREL MEASURES, M_P, AND M_GP
-- ============================================================================

def luk (a b : R) : R := rMax (a + b - 1) 0

theorem luk_comm (a b : R) : luk a b = luk b a := by
  unfold luk; rw [r_add_comm]

theorem luk_one_right (a : R) (ha : (0 : R) ≤ a) : luk a 1 = a := by
  unfold luk
  have e : a + 1 - 1 = a := by
    show (a + 1) + -1 = a; rw [r_add_assoc, r_add_neg, r_add_zero]
  rw [e]
  exact r_le_antisymm (rMax_le (r_le_refl a) ha) (le_rMax_left a 0)

theorem luk_mono {a b c d : R} (h1 : a ≤ c) (h2 : b ≤ d) : luk a b ≤ luk c d := by
  unfold luk
  apply rMax_le
  · exact r_le_trans (r_add_le_add_right (r_add_le_add h1 h2) (-1)) (le_rMax_left _ _)
  · exact le_rMax_right _ _

theorem le_luk_of_sub {a b : R} : a + b - 1 ≤ luk a b := le_rMax_left _ _

def ContinuousPos (f : R → R) : Prop :=
  ∀ t0 : R, (0 : R) < t0 → ∀ eps : R, (0 : R) < eps →
    ∃ delta : R, (0 : R) < delta ∧ ∀ t : R, (0 : R) < t → rAbs (t - t0) < delta → rAbs (f t - f t0) < eps

theorem continuousPos_const (c : R) : ContinuousPos (fun _ => c) := by
  intro t0 _ eps heps
  refine ⟨1, r_ofQ_lt_iff.mpr q_zero_lt_one, fun t _ _ => ?_⟩
  have e : c - c = 0 := r_add_neg c
  rw [e]
  have h0 : rAbs (0 : R) = 0 := by
    unfold rAbs
    have hn : -(0 : R) = 0 := by
      change -(rOfQ 0) = rOfQ 0; rw [← r_ofQ_neg]
      apply rExt; intro q; change q < -0 ↔ q < 0
      have : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
      rw [this]
    rw [hn]; exact r_le_antisymm (rMax_le (r_le_refl 0) (r_le_refl 0)) (le_rMax_left 0 0)
  rw [h0]; exact heps

structure FuzzyMetricSpace where
  Carrier : Type
  M : Carrier → Carrier → R → R
  pos : ∀ x y t, (0 : R) < t → (0 : R) < M x y t
  le_one : ∀ x y t, (0 : R) < t → M x y t ≤ 1
  eq_one_iff : ∀ x y t, (0 : R) < t → (M x y t = 1 ↔ x = y)
  symm : ∀ x y t, (0 : R) < t → M x y t = M y x t
  tri : ∀ x y z t s, (0 : R) < t → (0 : R) < s → luk (M x y t) (M y z s) ≤ M x z (t + s)
  cont : ∀ x y, ContinuousPos (M x y)

theorem fm_self (X : FuzzyMetricSpace) (x : X.Carrier) {t : R} (ht : (0 : R) < t) :
    X.M x x t = 1 := (X.eq_one_iff x x t ht).mpr rfl

theorem fm_nondec (X : FuzzyMetricSpace) (x y : X.Carrier) {t s : R}
    (ht : (0 : R) < t) (hts : t ≤ s) : X.M x y t ≤ X.M x y s := by
  rcases r_lt_or_ge t s with hlt | hge
  · have hdiff : (0 : R) < s - t := r_sub_pos_iff.mpr hlt
    have htri := X.tri x y y t (s - t) ht hdiff
    rw [fm_self X y hdiff, luk_one_right _ (r_le_of_lt (X.pos x y t ht))] at htri
    have es : t + (s - t) = s := by
      show t + (s + -t) = s
      rw [r_add_comm s (-t), ← r_add_assoc, r_add_neg, r_zero_add]
    rw [es] at htri; exact htri
  · rw [r_le_antisymm hts hge]; exact r_le_refl _

def openBall (X : FuzzyMetricSpace) (x : X.Carrier) (r t : R) : X.Carrier → Prop :=
  fun y => 1 - r < X.M x y t

def IsOpen (X : FuzzyMetricSpace) (U : X.Carrier → Prop) : Prop :=
  ∀ x, U x → ∃ r t, (0 : R) < r ∧ r < 1 ∧ (0 : R) < t ∧ ∀ y, openBall X x r t y → U y

def IsCompact (X : FuzzyMetricSpace) : Prop :=
  ∀ (ι : Type) (U : ι → X.Carrier → Prop),
    (∀ i, IsOpen X (U i)) → (∀ x, ∃ i, U i x) → ∃ L : List ι, ∀ x, ∃ i ∈ L, U i x

inductive IsBorel (X : FuzzyMetricSpace) : (X.Carrier → Prop) → Prop where
  | of_open {U : X.Carrier → Prop} : IsOpen X U → IsBorel X U
  | compl {A : X.Carrier → Prop} : IsBorel X A → IsBorel X (fun x => ¬ A x)
  | iUnion {f : Nat → X.Carrier → Prop} : (∀ n, IsBorel X (f n)) → IsBorel X (fun x => ∃ n, f n x)

theorem isBorel_ext {X : FuzzyMetricSpace} {A B : X.Carrier → Prop}
    (hA : IsBorel X A) (heq : ∀ x, A x ↔ B x) : IsBorel X B := by
  have : A = B := funext fun x => propext (heq x)
  rw [← this]; exact hA

theorem singleton_isBorel (X : FuzzyMetricSpace) (x : X.Carrier) :
    IsBorel X (fun y => y = x) := by
  have hopen : IsOpen X (fun y => y ≠ x) := by
    intro y hyx
    have h1 : (0 : R) < 1 := r_ofQ_lt_iff.mpr q_zero_lt_one
    have hm_pos : (0 : R) < X.M y x 1 := X.pos y x 1 h1
    have hm_le : X.M y x 1 ≤ 1 := X.le_one y x 1 h1
    have hm_ne : X.M y x 1 ≠ 1 := fun h => hyx ((X.eq_one_iff y x 1 h1).mp h)
    have hm_lt : X.M y x 1 < 1 := by
      rcases r_lt_or_ge (X.M y x 1) 1 with hlt | hge
      · exact hlt
      · exact absurd (r_le_antisymm hm_le hge) hm_ne
    refine ⟨1 - X.M y x 1, 1, r_sub_pos_iff.mpr hm_lt, ?_, h1, ?_⟩
    · have h0 : (0 : R) < X.M y x 1 := hm_pos
      have s := r_add_lt_add_right (r_neg_lt_neg h0) 1
      have hn0 : -(0 : R) = 0 := by
        change -(rOfQ 0) = rOfQ 0; rw [← r_ofQ_neg]
        apply rExt; intro q; change q < -0 ↔ q < 0
        have : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
        rw [this]
      rw [hn0, r_zero_add, r_add_comm (-X.M y x 1) 1] at s; exact s
    · intro z hz heq
      unfold openBall at hz
      have e : 1 - (1 - X.M y x 1) = X.M y x 1 := by
        show 1 + -(1 + -X.M y x 1) = X.M y x 1
        rw [r_neg_add, r_neg_neg, ← r_add_assoc, r_add_neg, r_zero_add]
      rw [e, heq] at hz
      exact r_not_lt_self _ hz
  exact isBorel_ext (IsBorel.compl (IsBorel.of_open hopen)) fun y =>
    ⟨fun h => Classical.byContradiction fun hne => h hne, fun h hne => hne h⟩

structure ProbMeasure (X : FuzzyMetricSpace) where
  val : (X.Carrier → Prop) → R
  nonneg : ∀ A, (0 : R) ≤ val A
  empty : val (fun _ => False) = 0
  univ : val (fun _ => True) = 1
  mono : ∀ A B, IsBorel X A → IsBorel X B → (∀ x, A x → B x) → val A ≤ val B
  add_disjoint : ∀ A B, IsBorel X A → IsBorel X B → (∀ x, ¬ (A x ∧ B x)) →
    val (fun x => A x ∨ B x) = val A + val B

structure CompactFuzzyMM where
  space : FuzzyMetricSpace
  compact : IsCompact space
  mu : ProbMeasure space

def IsIsometricEmbedding (X Z : FuzzyMetricSpace) (F : X.Carrier → Z.Carrier) : Prop :=
  ∀ x y t, (0 : R) < t → Z.M (F x) (F y) t = X.M x y t

theorem preimage_isOpen {X Z : FuzzyMetricSpace} {F : X.Carrier → Z.Carrier}
    (hF : IsIsometricEmbedding X Z F) {U : Z.Carrier → Prop} (hU : IsOpen Z U) :
    IsOpen X (fun x => U (F x)) := by
  intro x hx
  rcases hU (F x) hx with ⟨r, t, hr0, hr1, ht, hball⟩
  refine ⟨r, t, hr0, hr1, ht, fun y hy => hball (F y) ?_⟩
  unfold openBall at hy ⊢
  rw [hF x y t ht]; exact hy

theorem preimage_isBorel {X Z : FuzzyMetricSpace} {F : X.Carrier → Z.Carrier}
    (hF : IsIsometricEmbedding X Z F) {A : Z.Carrier → Prop} (hA : IsBorel Z A) :
    IsBorel X (fun x => A (F x)) := by
  induction hA with
  | of_open hU => exact IsBorel.of_open (preimage_isOpen hF hU)
  | compl _ ih => exact IsBorel.compl ih
  | iUnion _ ih => exact IsBorel.iUnion ih

def pushforward {X Z : FuzzyMetricSpace} {F : X.Carrier → Z.Carrier}
    (hF : IsIsometricEmbedding X Z F) (mu : ProbMeasure X) : ProbMeasure Z where
  val A := mu.val (fun x => A (F x))
  nonneg _ := mu.nonneg _
  empty := mu.empty
  univ := mu.univ
  mono _ _ hA hB hsub := mu.mono _ _ (preimage_isBorel hF hA) (preimage_isBorel hF hB) (fun x hx => hsub (F x) hx)
  add_disjoint _ _ hA hB hdisj :=
    mu.add_disjoint _ _ (preimage_isBorel hF hA) (preimage_isBorel hF hB) (fun x hx => hdisj (F x) hx)

-- Fuzzy Prokhorov metric M_P (Repovs-Savchenko-Zarichnyi 2011)
def enlarge (Z : FuzzyMetricSpace) (A : Z.Carrier → Prop) (r t : R) : Z.Carrier → Prop :=
  fun z => ∃ x, A x ∧ 1 - r < Z.M x z t

def prokhorovHolds (Z : FuzzyMetricSpace) (mu nu : ProbMeasure Z) (r t : R) : Prop :=
  (0 : R) < r ∧ r < 1 ∧
  ∀ A, IsBorel Z A →
    mu.val A ≤ nu.val (enlarge Z A r t) + r ∧
    nu.val A ≤ mu.val (enlarge Z A r t) + r

def prokhorovSet (Z : FuzzyMetricSpace) (mu nu : ProbMeasure Z) (t : R) (r : R) : Prop :=
  r = 1 ∨ prokhorovHolds Z mu nu r t

theorem prokhorovSet_nonempty (Z : FuzzyMetricSpace) (mu nu : ProbMeasure Z) (t : R) :
    ∃ r, prokhorovSet Z mu nu t r := ⟨1, Or.inl rfl⟩

theorem prokhorovSet_bddBelow (Z : FuzzyMetricSpace) (mu nu : ProbMeasure Z) (t : R) :
    ∃ m, ∀ r, prokhorovSet Z mu nu t r → m ≤ r :=
  ⟨0, fun _ hr => hr.elim (fun h1 => h1 ▸ r_le_of_lt (r_ofQ_lt_iff.mpr q_zero_lt_one)) (fun h => r_le_of_lt h.1)⟩

def M_P (Z : FuzzyMetricSpace) (mu nu : ProbMeasure Z) (t : R) : R :=
  1 - rInf (prokhorovSet Z mu nu t) (prokhorovSet_nonempty Z mu nu t) (prokhorovSet_bddBelow Z mu nu t)

theorem M_P_le_one (Z : FuzzyMetricSpace) (mu nu : ProbMeasure Z) (t : R) :
    M_P Z mu nu t ≤ 1 := by
  unfold M_P
  have hge0 : (0 : R) ≤ rInf (prokhorovSet Z mu nu t) (prokhorovSet_nonempty Z mu nu t) (prokhorovSet_bddBelow Z mu nu t) :=
    le_rInf fun _ hr => hr.elim (fun h1 => h1 ▸ r_le_of_lt (r_ofQ_lt_iff.mpr q_zero_lt_one)) (fun h => r_le_of_lt h.1)
  rw [r_sub_le_iff]
  have := r_add_le_add_right hge0 1
  rw [r_zero_add, r_add_comm] at this; exact this

theorem M_P_ge_of_prokhorov {Z : FuzzyMetricSpace} {mu nu : ProbMeasure Z} {r t : R}
    (h : prokhorovHolds Z mu nu r t) : 1 - r ≤ M_P Z mu nu t := by
  unfold M_P
  have hle : rInf (prokhorovSet Z mu nu t) (prokhorovSet_nonempty Z mu nu t) (prokhorovSet_bddBelow Z mu nu t) ≤ r :=
    rInf_le (Or.inr h)
  have s := r_add_le_add_right (r_neg_le_neg hle) 1
  rw [r_add_comm (-r) 1, r_add_comm (-(rInf _ _ _)) 1] at s; exact s

theorem M_P_le_of_lower {Z : FuzzyMetricSpace} {mu nu : ProbMeasure Z} {t c : R}
    (hc1 : c ≤ 1) (h : ∀ r, prokhorovHolds Z mu nu r t → c ≤ r) :
    M_P Z mu nu t ≤ 1 - c := by
  unfold M_P
  have hge : c ≤ rInf (prokhorovSet Z mu nu t) (prokhorovSet_nonempty Z mu nu t) (prokhorovSet_bddBelow Z mu nu t) :=
    le_rInf fun r hr => hr.elim (fun h1 => h1 ▸ hc1) (h r)
  have s := r_add_le_add_right (r_neg_le_neg hge) 1
  rw [r_add_comm (-c) 1, r_add_comm (-(rInf _ _ _)) 1] at s; exact s

-- Fuzzy Gromov-Prokhorov distance M_GP (Savchenko-Zarichnyi 2015, p. 111)
def gpSet (X1 X2 : CompactFuzzyMM) (t : R) (v : R) : Prop :=
  v = 0 ∨
  ∃ (Z : FuzzyMetricSpace) (F1 : X1.space.Carrier → Z.Carrier) (F2 : X2.space.Carrier → Z.Carrier)
    (h1 : IsIsometricEmbedding X1.space Z F1) (h2 : IsIsometricEmbedding X2.space Z F2),
    v = M_P Z (pushforward h1 X1.mu) (pushforward h2 X2.mu) t

theorem gpSet_nonempty (X1 X2 : CompactFuzzyMM) (t : R) : ∃ v, gpSet X1 X2 t v :=
  ⟨0, Or.inl rfl⟩

theorem gpSet_bddAbove (X1 X2 : CompactFuzzyMM) (t : R) : ∃ M, ∀ v, gpSet X1 X2 t v → v ≤ M :=
  ⟨1, fun _ hv => hv.elim (fun h0 => h0 ▸ r_le_of_lt (r_ofQ_lt_iff.mpr q_zero_lt_one))
    (fun ⟨Z, _, _, _, _, hv⟩ => hv ▸ M_P_le_one Z _ _ t)⟩

def M_GP (X1 X2 : CompactFuzzyMM) (t : R) : R :=
  rSup (gpSet X1 X2 t) (gpSet_nonempty X1 X2 t) (gpSet_bddAbove X1 X2 t)

theorem le_M_GP_of_embedding {X1 X2 : CompactFuzzyMM} {t : R}
    (Z : FuzzyMetricSpace) (F1 : X1.space.Carrier → Z.Carrier) (F2 : X2.space.Carrier → Z.Carrier)
    (h1 : IsIsometricEmbedding X1.space Z F1) (h2 : IsIsometricEmbedding X2.space Z F2) :
    M_P Z (pushforward h1 X1.mu) (pushforward h2 X2.mu) t ≤ M_GP X1 X2 t :=
  le_rSup (Or.inr ⟨Z, F1, F2, h1, h2, rfl⟩)

theorem M_GP_le_of_all {X1 X2 : CompactFuzzyMM} {t B : R} (hB0 : (0 : R) ≤ B)
    (h : ∀ (Z : FuzzyMetricSpace) (F1 : X1.space.Carrier → Z.Carrier) (F2 : X2.space.Carrier → Z.Carrier)
      (h1 : IsIsometricEmbedding X1.space Z F1) (h2 : IsIsometricEmbedding X2.space Z F2),
      M_P Z (pushforward h1 X1.mu) (pushforward h2 X2.mu) t ≤ B) :
    M_GP X1 X2 t ≤ B :=
  rSup_le fun _ hv => hv.elim (fun h0 => h0 ▸ hB0)
    (fun ⟨Z, F1, F2, h1, h2, hv⟩ => hv ▸ h Z F1 F2 h1 h2)

-- Completeness, Completability, and Separability definitions
def IsCauchyIn (W : FuzzyMetricSpace) (seq : Nat → W.Carrier) : Prop :=
  ∀ eps t, (0 : R) < eps → eps < 1 → (0 : R) < t →
    ∃ N : Nat, ∀ n m, N ≤ n → N ≤ m → 1 - eps < W.M (seq n) (seq m) t

def ConvergesIn (W : FuzzyMetricSpace) (seq : Nat → W.Carrier) (lim : W.Carrier) : Prop :=
  ∀ eps t, (0 : R) < eps → eps < 1 → (0 : R) < t →
    ∃ N : Nat, ∀ n, N ≤ n → 1 - eps < W.M (seq n) lim t

def IsComplete (W : FuzzyMetricSpace) : Prop :=
  ∀ seq : Nat → W.Carrier, IsCauchyIn W seq → ∃ lim : W.Carrier, ConvergesIn W seq lim

def IsCompletableCFMM : Prop :=
  ∃ (W : FuzzyMetricSpace) (ι : CompactFuzzyMM → W.Carrier),
    IsComplete W ∧
    ∀ X1 X2 t, (0 : R) < t → W.M (ι X1) (ι X2) t = M_GP X1 X2 t

def IsSeparableCFMM : Prop :=
  ∃ (D : Nat → CompactFuzzyMM),
    ∀ (X : CompactFuzzyMM) (r t : R), (0 : R) < r → r < 1 → (0 : R) < t →
      ∃ k : Nat, 1 - r < M_GP X (D k) t

-- ============================================================================
-- SECTION 4: PART B — NON-COMPLETABILITY OF CFMM (cfmm_not_completable)
-- ============================================================================

section PartB
open Classical

def qHalf : Q := mkQ 1 2 (by omega)
def qQuarter : Q := mkQ 1 4 (by omega)
def qThreeQuarters : Q := mkQ 3 4 (by omega)

def qInvNat (n : Nat) (hn : 0 < n) : Q := mkQ 1 n hn

def qSlope (n : Nat) : Q := mkQ (n : Int) (n + 2) (by omega)
def qTop (n : Nat) : Q := mkQ ((n + 1 : Nat) : Int) (n + 2) (by omega)

theorem qTop_eq (n : Nat) : qTop n = 1 - qInvNat (n + 2) (by omega) := by
  apply qSound; unfold rawEq rawAdd rawNeg; simp
  have : ((n : Int) + 2 + -1) = ((n : Int) + 1) := by omega
  rw [this]

theorem qHalf_add_slope_half (n : Nat) : qHalf + qSlope n * qHalf = qTop n := by
  apply qSound; unfold rawEq rawAdd rawMul; simp
  calc (((n : Int) + 2) * 2 + (n : Int) * 2) * ((n : Int) + 2)
      = (4 * (n : Int) + 4) * ((n : Int) + 2) := by congr 1; omega
    _ = (((n : Int) + 1) * (2 * 2)) * ((n : Int) + 2) := by congr 1; rw [Int.add_mul]; omega
    _ = ((n : Int) + 1) * (2 * (((n : Int) + 2) * 2)) := by ac_rfl

theorem qSlope_nonneg (n : Nat) : (0 : Q) ≤ qSlope n := by
  change rawLe ⟨0, 1, Nat.zero_lt_one⟩ ⟨(n : Int), n + 2, by omega⟩
  unfold rawLe; simp

theorem qSlope_lt_one (n : Nat) : qSlope n < 1 := by
  change mkQ' ⟨(n : Int), n + 2, by omega⟩ < mkQ' ⟨1, 1, Nat.zero_lt_one⟩
  rw [q_lt_iff_rawLt]; simp; omega

theorem qHalf_le_qTop (n : Nat) : qHalf ≤ qTop n := by
  change rawLe ⟨1, 2, by omega⟩ ⟨((n + 1 : Nat) : Int), n + 2, by omega⟩
  unfold rawLe; simp; omega

theorem qTop_lt_one (n : Nat) : qTop n < 1 := by
  change mkQ' ⟨((n + 1 : Nat) : Int), n + 2, by omega⟩ < mkQ' ⟨1, 1, Nat.zero_lt_one⟩
  rw [q_lt_iff_rawLt]; simp

theorem qHalf_pos' : (0 : Q) < qHalf := by
  change mkQ' ⟨0, 1, Nat.zero_lt_one⟩ < mkQ' ⟨1, 2, by omega⟩
  rw [q_lt_iff_rawLt]; simp

theorem qHalf_lt_one : qHalf < 1 := by
  change mkQ' ⟨1, 2, by omega⟩ < mkQ' ⟨1, 1, Nat.zero_lt_one⟩
  rw [q_lt_iff_rawLt]; simp

theorem qQuarter_pos : (0 : Q) < qQuarter := by
  change mkQ' ⟨0, 1, Nat.zero_lt_one⟩ < mkQ' ⟨1, 4, by omega⟩
  rw [q_lt_iff_rawLt]; simp

theorem qQuarter_add_qQuarter : qQuarter + qQuarter = qHalf := by
  apply qSound; unfold rawEq rawAdd; simp

theorem qOne_sub_qQuarter : (1 : Q) - qQuarter = qThreeQuarters := by
  apply qSound; unfold rawEq rawAdd rawNeg; simp

theorem qThreeQuarters_lt_one : qThreeQuarters < 1 := by
  change mkQ' ⟨3, 4, by omega⟩ < mkQ' ⟨1, 1, Nat.zero_lt_one⟩
  rw [q_lt_iff_rawLt]; simp

theorem qHalf_add_qHalf : qHalf + qHalf = 1 := by
  apply qSound; unfold rawEq rawAdd; simp

theorem qSMul_neg_pos {c : Q} (hc : 0 < c) (x : R) : qSMul c (-x) = -(qSMul c x) := by
  have h : qSMul c x + qSMul c (-x) = 0 := by
    rw [← qSMul_add_pos hc, r_add_neg]
    change qSMul c (rOfQ 0) = rOfQ 0
    rw [qSMul_ofQ_pos hc, q_mul_comm, q_zero_mul]
  calc qSMul c (-x) = -(qSMul c x) + (qSMul c x + qSMul c (-x)) := (r_neg_add_cancel_left _ _).symm
    _ = -(qSMul c x) + 0 := by rw [h]
    _ = -(qSMul c x) := r_add_zero _

theorem qSMul_sub_pos {c : Q} (hc : 0 < c) (x y : R) : qSMul c (x - y) = qSMul c x - qSMul c y := by
  show qSMul c (x + -y) = qSMul c x + -(qSMul c y)
  rw [qSMul_add_pos hc, qSMul_neg_pos hc]

theorem qSMul_le_self_of_le_one {c : Q} (hc0 : (0 : Q) < c) (hc1 : c ≤ 1) {x : R} (hx : (0 : R) ≤ x) :
    qSMul c x ≤ x := by
  rcases q_lt_or_ge c 1 with hlt | hge
  · have hd : (0 : Q) < 1 - c := q_sub_pos_iff.mpr hlt
    have hsum : c + (1 - c) = 1 := by
      show c + (1 + -c) = 1
      rw [q_add_comm 1 (-c), ← q_add_assoc, q_add_neg, q_zero_add]
    have hx_eq : x = qSMul c x + qSMul (1 - c) x := by
      rw [← qSMul_add_coeff_pos hc0 hd, hsum, qSMul_one]
    have hnn : (0 : R) ≤ qSMul (1 - c) x := by
      have h0 : qSMul (1 - c) (0 : R) = 0 := by
        change qSMul (1 - c) (rOfQ 0) = rOfQ 0
        rw [qSMul_ofQ_pos hd, q_mul_comm, q_zero_mul]
      rw [← h0]; exact qSMul_mono_pos hd hx
    have hstep := r_add_le_add_right hnn (qSMul c x)
    rw [r_zero_add, r_add_comm] at hstep
    exact r_le_trans hstep (hx_eq ▸ r_le_refl x)
  · rw [q_le_antisymm hc1 hge, qSMul_one]; exact r_le_refl x

theorem qSMul_nonneg_le {a b : Q} (ha : (0 : Q) < a) (hab : a ≤ b) {x : R} (hx : (0 : R) ≤ x) :
    qSMul a x ≤ qSMul b x := by
  rcases q_lt_or_ge a b with hlt | hge
  · have hd : (0 : Q) < b - a := q_sub_pos_iff.mpr hlt
    have hsum : a + (b - a) = b := by
      show a + (b + -a) = b; rw [q_add_comm b (-a), ← q_add_assoc, q_add_neg, q_zero_add]
    rw [← hsum, qSMul_add_coeff_pos ha hd]
    have hnn : (0 : R) ≤ qSMul (b - a) x := by
      have h0 : qSMul (b - a) (0 : R) = 0 := by
        change qSMul (b - a) (rOfQ 0) = rOfQ 0
        rw [qSMul_ofQ_pos hd, q_mul_comm, q_zero_mul]
      rw [← h0]; exact qSMul_mono_pos hd hx
    have := r_add_le_add_right hnn (qSMul a x)
    rw [r_zero_add, r_add_comm] at this; exact this
  · rw [q_le_antisymm hab hge]; exact r_le_refl _

theorem qSMul_zero (c : Q) : qSMul c (0 : R) = 0 := by
  unfold qSMul
  by_cases h1 : (0 : Q) < c
  · simp only [h1, ↓reduceDIte]
    rw [← qSMul_of_pos h1]
    change qSMul c (rOfQ 0) = rOfQ 0
    rw [qSMul_ofQ_pos h1, q_mul_comm, q_zero_mul]
  · by_cases h2 : (0 : Q) < -c
    · simp only [h1, h2, ↓reduceDIte]
      rw [← qSMul_of_pos h2]
      change -(qSMul (-c) (rOfQ 0)) = rOfQ 0
      rw [qSMul_ofQ_pos h2, q_mul_comm, q_zero_mul, ← r_ofQ_neg]
      have : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
      rw [this]
    · simp only [h1, h2, ↓reduceDIte]

noncomputable def fnVal (n : Nat) (t : R) : R :=
  if t ≤ rOfQ qHalf then rOfQ qHalf
  else if rOfQ 1 ≤ t then rOfQ (qTop n)
  else rOfQ qHalf + qSMul (qSlope n) (t - rOfQ qHalf)

theorem fnVal_at_half (n : Nat) : fnVal n (rOfQ qHalf) = rOfQ qHalf := by
  unfold fnVal; simp [r_le_refl]

theorem fnVal_at_one (n : Nat) : fnVal n 1 = rOfQ (qTop n) := by
  unfold fnVal
  have h1 : ¬ (rOfQ 1 ≤ rOfQ qHalf) := fun h =>
    q_not_lt_self qHalf (q_lt_of_lt_of_le qHalf_lt_one (r_ofQ_le_iff.mp h))
  change (if rOfQ 1 ≤ rOfQ qHalf then _ else if rOfQ 1 ≤ rOfQ 1 then _ else _) = _
  simp [h1, r_le_refl]

theorem fnVal_bounds (n : Nat) (t : R) : rOfQ qHalf ≤ fnVal n t ∧ fnVal n t ≤ rOfQ (qTop n) := by
  unfold fnVal
  by_cases h1 : t ≤ rOfQ qHalf
  · simp only [h1, ↓reduceIte]
    exact ⟨r_le_refl _, r_ofQ_le_iff.mpr (qHalf_le_qTop n)⟩
  · by_cases h2 : rOfQ 1 ≤ t
    · simp only [h1, h2, ↓reduceIte]
      exact ⟨r_ofQ_le_iff.mpr (qHalf_le_qTop n), r_le_refl _⟩
    · simp only [h1, h2, ↓reduceIte]
      have ht_gt : rOfQ qHalf < t := by
        rcases r_lt_or_ge (rOfQ qHalf) t with h | h; exact h; exact absurd h h1
      have ht_lt : t < rOfQ 1 := by
        rcases r_lt_or_ge t (rOfQ 1) with h | h; exact h; exact absurd h h2
      have hdiff_nn : (0 : R) ≤ t - rOfQ qHalf := r_le_of_lt (r_sub_pos_iff.mpr ht_gt)
      have hdiff_le : t - rOfQ qHalf ≤ rOfQ qHalf := by
        rw [r_sub_le_iff, ← r_ofQ_add, qHalf_add_qHalf]; exact r_le_of_lt ht_lt
      by_cases hn0 : n = 0
      · subst hn0
        have hs0 : qSlope 0 = 0 := by apply qSound; unfold rawEq; simp
        have hq0 : qSMul (qSlope 0) (t - rOfQ qHalf) = 0 := by
          rw [hs0]; unfold qSMul
          have h00 : ¬ ((0 : Q) < 0) := q_not_lt_self 0
          have hn00 : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
          simp [h00, hn00]
        rw [hq0, r_add_zero]
        exact ⟨r_le_refl _, r_ofQ_le_iff.mpr (qHalf_le_qTop 0)⟩
      · have hspos : (0 : Q) < qSlope n := by
          change mkQ' ⟨0, 1, Nat.zero_lt_one⟩ < mkQ' ⟨(n : Int), n + 2, by omega⟩
          rw [q_lt_iff_rawLt]; simp; omega
        constructor
        · have h0 : (0 : R) ≤ qSMul (qSlope n) (t - rOfQ qHalf) := by
            rw [← qSMul_zero (qSlope n)]; exact qSMul_mono_pos hspos hdiff_nn
          have s := r_add_le_add_right h0 (rOfQ qHalf)
          rw [r_zero_add, r_add_comm] at s; exact s
        · have hsm := qSMul_mono_pos hspos hdiff_le
          rw [qSMul_ofQ_pos hspos] at hsm
          have s := r_add_le_add_right hsm (rOfQ qHalf)
          rw [r_add_comm _ (rOfQ qHalf), r_add_comm _ (rOfQ qHalf), ← r_ofQ_add, qHalf_add_slope_half] at s
          exact s

theorem fnVal_pos (n : Nat) (t : R) : (0 : R) < fnVal n t :=
  r_lt_of_lt_of_le (r_ofQ_lt_iff.mpr qHalf_pos') (fnVal_bounds n t).1

theorem fnVal_lt_one (n : Nat) (t : R) : fnVal n t < 1 :=
  r_lt_of_le_of_lt (fnVal_bounds n t).2 (r_ofQ_lt_iff.mpr (qTop_lt_one n))

theorem fnVal_nondec (n : Nat) {t s : R} (hts : t ≤ s) : fnVal n t ≤ fnVal n s := by
  by_cases ht1 : t ≤ rOfQ qHalf
  · have : fnVal n t = rOfQ qHalf := by unfold fnVal; simp [ht1]
    rw [this]; exact (fnVal_bounds n s).1
  · by_cases hs2 : rOfQ 1 ≤ s
    · have : fnVal n s = rOfQ (qTop n) := by
        unfold fnVal
        have hns : ¬ (s ≤ rOfQ qHalf) := fun h =>
          q_not_lt_self qHalf (q_lt_of_lt_of_le qHalf_lt_one (r_ofQ_le_iff.mp (r_le_trans hs2 h)))
        simp [hns, hs2]
      rw [this]; exact (fnVal_bounds n t).2
    · have hs1 : ¬ (s ≤ rOfQ qHalf) := fun h => ht1 (r_le_trans hts h)
      have ht2 : ¬ (rOfQ 1 ≤ t) := fun h => hs2 (r_le_trans h hts)
      unfold fnVal; simp only [ht1, ht2, hs1, hs2, ↓reduceIte]
      by_cases hn0 : n = 0
      · subst hn0
        have hs0 : qSlope 0 = 0 := by apply qSound; unfold rawEq; simp
        have hq0 : ∀ x, qSMul (qSlope 0) x = 0 := fun x => by
          rw [hs0]; unfold qSMul
          have h00 : ¬ ((0 : Q) < 0) := q_not_lt_self 0
          have hn00 : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
          simp [h00, hn00]
        rw [hq0, hq0]; exact r_le_refl _
      · have hspos : (0 : Q) < qSlope n := by
          change mkQ' ⟨0, 1, Nat.zero_lt_one⟩ < mkQ' ⟨(n : Int), n + 2, by omega⟩
          rw [q_lt_iff_rawLt]; simp; omega
        have hd : t - rOfQ qHalf ≤ s - rOfQ qHalf := r_add_le_add_right hts _
        have hm := qSMul_mono_pos hspos hd
        rw [r_add_comm (rOfQ qHalf), r_add_comm (rOfQ qHalf)]
        exact r_add_le_add_right hm _

theorem fnVal_lip_ordered (n : Nat) {t s : R} (hts : t ≤ s) :
    fnVal n s - fnVal n t ≤ s - t := by
  by_cases hn0 : n = 0
  · subst hn0
    have hconst : ∀ u, fnVal 0 u = rOfQ qHalf := fun u => by
      unfold fnVal
      have ht0 : qTop 0 = qHalf := by apply qSound; unfold rawEq; simp
      have hs0 : qSlope 0 = 0 := by apply qSound; unfold rawEq; simp
      have hq0 : ∀ x, qSMul (qSlope 0) x = 0 := fun x => by
        rw [hs0]; unfold qSMul
        have h00 : ¬ ((0 : Q) < 0) := q_not_lt_self 0
        have hn00 : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
        simp [h00, hn00]
      by_cases hu1 : u ≤ rOfQ qHalf
      · simp [hu1]
      · by_cases hu2 : rOfQ 1 ≤ u
        · simp [hu1, hu2, ht0]
        · simp [hu1, hu2, hq0, r_add_zero]
    rw [hconst s, hconst t, r_sub_eq_add_neg, r_add_neg]
    have h1 := r_add_le_add_right hts (-t)
    rw [r_add_neg] at h1; exact h1
  · have hspos : (0 : Q) < qSlope n := by
      change mkQ' ⟨0, 1, Nat.zero_lt_one⟩ < mkQ' ⟨(n : Int), n + 2, by omega⟩
      rw [q_lt_iff_rawLt]; simp; omega
    have hsle1 : qSlope n ≤ 1 := (qSlope_lt_one n).1
    let clamp : R → R := fun u => if u ≤ rOfQ qHalf then rOfQ qHalf else if rOfQ 1 ≤ u then rOfQ 1 else u
    have hcl : ∀ u, fnVal n u = rOfQ qHalf + qSMul (qSlope n) (clamp u - rOfQ qHalf) := by
      intro u; unfold fnVal; dsimp only [clamp]
      by_cases h1 : u ≤ rOfQ qHalf
      · simp only [h1, ↓reduceIte, r_sub_eq_add_neg, r_add_neg, qSMul_zero, r_add_zero]
      · by_cases h2 : rOfQ 1 ≤ u
        · simp only [h1, h2, ↓reduceIte]
          have e : rOfQ 1 - rOfQ qHalf = rOfQ qHalf := by
            rw [← r_ofQ_sub]; apply congrArg rOfQ; apply qSound; unfold rawEq rawAdd rawNeg; simp
          rw [e, qSMul_ofQ_pos hspos, ← r_ofQ_add, qHalf_add_slope_half]
        · simp only [h1, h2, ↓reduceIte]
    rw [hcl s, hcl t]
    let cs := clamp s
    let ct := clamp t
    change (rOfQ qHalf + qSMul (qSlope n) (cs - rOfQ qHalf)) -
           (rOfQ qHalf + qSMul (qSlope n) (ct - rOfQ qHalf)) ≤ s - t
    have hdiff_eq : (rOfQ qHalf + qSMul (qSlope n) (cs - rOfQ qHalf)) -
                    (rOfQ qHalf + qSMul (qSlope n) (ct - rOfQ qHalf)) =
                    qSMul (qSlope n) (cs - ct) := by
      rw [r_sub_eq_add_neg, r_neg_add]
      have e1 : (rOfQ qHalf + qSMul (qSlope n) (cs - rOfQ qHalf)) +
                (-(rOfQ qHalf) + -(qSMul (qSlope n) (ct - rOfQ qHalf))) =
                qSMul (qSlope n) (cs - rOfQ qHalf) - qSMul (qSlope n) (ct - rOfQ qHalf) := by
        show (rOfQ qHalf + qSMul (qSlope n) (cs - rOfQ qHalf)) +
             (-(rOfQ qHalf) + -(qSMul (qSlope n) (ct - rOfQ qHalf))) =
             qSMul (qSlope n) (cs - rOfQ qHalf) + -(qSMul (qSlope n) (ct - rOfQ qHalf))
        calc (rOfQ qHalf + qSMul (qSlope n) (cs - rOfQ qHalf)) +
             (-(rOfQ qHalf) + -(qSMul (qSlope n) (ct - rOfQ qHalf)))
            = (rOfQ qHalf + -(rOfQ qHalf)) + (qSMul (qSlope n) (cs - rOfQ qHalf) + -(qSMul (qSlope n) (ct - rOfQ qHalf))) := by
              rw [r_add_assoc, ← r_add_assoc (qSMul _ _) (-(rOfQ qHalf)), r_add_comm (qSMul _ _) (-(rOfQ qHalf)),
                  r_add_assoc (-(rOfQ qHalf)), ← r_add_assoc]
          _ = 0 + _ := by rw [r_add_neg]
          _ = _ := r_zero_add _
      rw [e1, ← qSMul_sub_pos hspos]
      congr 1
      show (cs + -(rOfQ qHalf)) + -(ct + -(rOfQ qHalf)) = cs + -ct
      rw [r_neg_add, r_neg_neg]
      calc (cs + -(rOfQ qHalf)) + (-ct + rOfQ qHalf)
          = (cs + -ct) + (-(rOfQ qHalf) + rOfQ qHalf) := by
            rw [r_add_assoc, ← r_add_assoc (-(rOfQ qHalf)) (-ct), r_add_comm (-(rOfQ qHalf)) (-ct),
                r_add_assoc (-ct), ← r_add_assoc]
        _ = (cs + -ct) + 0 := by rw [r_add_comm (-(rOfQ qHalf)), r_add_neg]
        _ = cs + -ct := r_add_zero _
    rw [hdiff_eq]
    have hcs_ge_ct : ct ≤ cs := by
      dsimp only [ct, cs, clamp]
      by_cases ht1 : t ≤ rOfQ qHalf
      · simp only [ht1, ↓reduceIte]
        by_cases hs1 : s ≤ rOfQ qHalf
        · simp only [hs1, ↓reduceIte]; exact r_le_refl _
        · by_cases hs2 : rOfQ 1 ≤ s
          · simp only [hs1, hs2, ↓reduceIte]; exact r_ofQ_le_iff.mpr qHalf_lt_one.1
          · simp only [hs1, hs2, ↓reduceIte]
            rcases r_lt_or_ge (rOfQ qHalf) s with h | h; exact r_le_of_lt h; exact absurd h hs1
      · by_cases hs2 : rOfQ 1 ≤ s
        · have hs1 : ¬ (s ≤ rOfQ qHalf) := fun h => ht1 (r_le_trans hts h)
          simp only [ht1, hs1, hs2, ↓reduceIte]
          by_cases ht2 : rOfQ 1 ≤ t
          · simp only [ht2, ↓reduceIte]; exact r_le_refl _
          · simp only [ht2, ↓reduceIte]
            rcases r_lt_or_ge t (rOfQ 1) with h | h; exact r_le_of_lt h; exact absurd h ht2
        · have hs1 : ¬ (s ≤ rOfQ qHalf) := fun h => ht1 (r_le_trans hts h)
          have ht2 : ¬ (rOfQ 1 ≤ t) := fun h => hs2 (r_le_trans h hts)
          simp only [ht1, ht2, hs1, hs2, ↓reduceIte]; exact hts
    have hcs_ct_le : cs - ct ≤ s - t := by
      dsimp only [ct, cs, clamp]
      by_cases ht1 : t ≤ rOfQ qHalf
      · by_cases hs1 : s ≤ rOfQ qHalf
        · simp only [ht1, hs1, ↓reduceIte, r_sub_eq_add_neg, r_add_neg]
          have := r_add_le_add_right hts (-t); rw [r_add_neg] at this; exact this
        · by_cases hs2 : rOfQ 1 ≤ s
          · simp only [ht1, hs1, hs2, ↓reduceIte]
            exact r_add_le_add hs2 (r_neg_le_neg ht1)
          · simp only [ht1, hs1, hs2, ↓reduceIte]
            exact r_add_le_add (r_le_refl s) (r_neg_le_neg ht1)
      · by_cases hs2 : rOfQ 1 ≤ s
        · have hs1 : ¬ (s ≤ rOfQ qHalf) := fun h => ht1 (r_le_trans hts h)
          by_cases ht2 : rOfQ 1 ≤ t
          · simp only [ht1, ht2, hs1, hs2, ↓reduceIte, r_sub_eq_add_neg, r_add_neg]
            have := r_add_le_add_right hts (-t); rw [r_add_neg] at this; exact this
          · simp only [ht1, ht2, hs1, hs2, ↓reduceIte]
            exact r_add_le_add hs2 (r_le_refl (-t))
        · have hs1 : ¬ (s ≤ rOfQ qHalf) := fun h => ht1 (r_le_trans hts h)
          have ht2 : ¬ (rOfQ 1 ≤ t) := fun h => hs2 (r_le_trans h hts)
          simp only [ht1, ht2, hs1, hs2, ↓reduceIte]; exact r_le_refl _
    have hnn : (0 : R) ≤ cs - ct := by
      have := r_add_le_add_right hcs_ge_ct (-ct); rw [r_add_neg] at this; exact this
    exact r_le_trans (qSMul_le_self_of_le_one hspos hsle1 hnn) hcs_ct_le

theorem fnVal_cont (n : Nat) : ContinuousPos (fnVal n) := by
  intro t0 _ eps heps
  refine ⟨eps, heps, fun t _ hdt => ?_⟩
  rw [rAbs_lt_iff] at hdt ⊢
  rcases r_le_total t t0 with hle | hle
  · have h2 : fnVal n t0 - fnVal n t ≤ t0 - t := fnVal_lip_ordered n hle
    have h3 : (0 : R) ≤ fnVal n t0 - fnVal n t := by
      have := r_add_le_add_right (fnVal_nondec n hle) (-(fnVal n t))
      rw [r_add_neg] at this; exact this
    have hneg_lt : t0 - t < eps := by
      have s := r_neg_lt_neg hdt.1
      rw [r_neg_neg] at s
      have e : -(t - t0) = t0 - t := by
        show -(t + -t0) = t0 + -t; rw [r_neg_add, r_neg_neg, r_add_comm]
      rw [e] at s; exact s
    have h4 : fnVal n t0 - fnVal n t < eps := r_lt_of_le_of_lt h2 hneg_lt
    have e : -(fnVal n t0 - fnVal n t) = fnVal n t - fnVal n t0 := by
      show -(fnVal n t0 + -(fnVal n t)) = fnVal n t + -(fnVal n t0)
      rw [r_neg_add, r_neg_neg, r_add_comm]
    constructor
    · have := r_neg_lt_neg h4; rw [e] at this; exact this
    · have hnp : fnVal n t - fnVal n t0 ≤ 0 := by
        have := r_neg_le_neg h3; rw [e] at this
        have h0 : -(0 : R) = 0 := by
          change -(rOfQ 0) = rOfQ 0; rw [← r_ofQ_neg]
          apply rExt; intro q; change q < -0 ↔ q < 0
          have : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
          rw [this]
        rw [h0] at this; exact this
      exact r_lt_of_le_of_lt hnp heps
  · have h1 := fnVal_lip_ordered n hle
    have h3 : (0 : R) ≤ fnVal n t - fnVal n t0 := by
      have := r_add_le_add_right (fnVal_nondec n hle) (-(fnVal n t0))
      rw [r_add_neg] at this; exact this
    constructor
    · have hne : -eps < 0 := by
        have := r_neg_lt_neg heps
        have h0 : -(0 : R) = 0 := by
          change -(rOfQ 0) = rOfQ 0; rw [← r_ofQ_neg]
          apply rExt; intro q; change q < -0 ↔ q < 0
          have : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
          rw [this]
        rw [h0] at this; exact this
      exact r_lt_of_lt_of_le hne h3
    · exact r_lt_of_le_of_lt h1 hdt.2

theorem fnVal_mono_n {n m : Nat} (hnm : n ≤ m) (t : R) : fnVal n t ≤ fnVal m t := by
  unfold fnVal
  by_cases h1 : t ≤ rOfQ qHalf
  · simp only [h1, ↓reduceIte]; exact r_le_refl _
  · by_cases h2 : rOfQ 1 ≤ t
    · simp only [h1, h2, ↓reduceIte]
      apply r_ofQ_le_iff.mpr
      change rawLe ⟨((n + 1 : Nat) : Int), n + 2, by omega⟩ ⟨((m + 1 : Nat) : Int), m + 2, by omega⟩
      unfold rawLe; simp
      have e1 : ((n : Int) + 1) * ((m : Int) + 2) = (n : Int) * (m : Int) + 2 * (n : Int) + (m : Int) + 2 := by
        simp [Int.add_mul, Int.mul_add]; omega
      have e2 : ((m : Int) + 1) * ((n : Int) + 2) = (n : Int) * (m : Int) + (n : Int) + 2 * (m : Int) + 2 := by
        simp [Int.add_mul, Int.mul_add]; rw [Int.mul_comm (m : Int) (n : Int)]; omega
      omega
    · simp only [h1, h2, ↓reduceIte]
      have ht_gt : rOfQ qHalf < t := by
        rcases r_lt_or_ge (rOfQ qHalf) t with h | h; exact h; exact absurd h h1
      have hdiff_nn : (0 : R) ≤ t - rOfQ qHalf := r_le_of_lt (r_sub_pos_iff.mpr ht_gt)
      by_cases hn0 : n = 0
      · subst hn0
        have hs0 : qSlope 0 = 0 := by apply qSound; unfold rawEq; simp
        have hq0 : qSMul (qSlope 0) (t - rOfQ qHalf) = 0 := by
          rw [hs0]; unfold qSMul
          have h00 : ¬ ((0 : Q) < 0) := q_not_lt_self 0
          have hn00 : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
          simp [h00, hn00]
        rw [hq0, r_add_zero]
        by_cases hm0 : m = 0
        · subst hm0; rw [hq0, r_add_zero]; exact r_le_refl _
        · have hmpos : (0 : Q) < qSlope m := by
            change mkQ' ⟨0, 1, Nat.zero_lt_one⟩ < mkQ' ⟨(m : Int), m + 2, by omega⟩
            rw [q_lt_iff_rawLt]; simp; omega
          have hnn : (0 : R) ≤ qSMul (qSlope m) (t - rOfQ qHalf) := by
            rw [← qSMul_zero (qSlope m)]; exact qSMul_mono_pos hmpos hdiff_nn
          have := r_add_le_add_right hnn (rOfQ qHalf)
          rw [r_zero_add, r_add_comm] at this; exact this
      · have hnpos : (0 : Q) < qSlope n := by
          change mkQ' ⟨0, 1, Nat.zero_lt_one⟩ < mkQ' ⟨(n : Int), n + 2, by omega⟩
          rw [q_lt_iff_rawLt]; simp; omega
        have hsl : qSlope n ≤ qSlope m := by
          change rawLe ⟨(n : Int), n + 2, by omega⟩ ⟨(m : Int), m + 2, by omega⟩
          unfold rawLe; simp
          have e1 : (n : Int) * ((m : Int) + 2) = (n : Int) * (m : Int) + 2 * (n : Int) := by
            rw [Int.mul_add]; omega
          have e2 : (m : Int) * ((n : Int) + 2) = (n : Int) * (m : Int) + 2 * (m : Int) := by
            rw [Int.mul_add, Int.mul_comm (m : Int) (n : Int)]; omega
          omega
        have hm := qSMul_nonneg_le hnpos hsl hdiff_nn
        rw [r_add_comm (rOfQ qHalf), r_add_comm (rOfQ qHalf)]
        exact r_add_le_add_right hm _

def qDelta (n m : Nat) : Q := qInvNat (n + 2) (by omega) - qInvNat (m + 2) (by omega)

theorem qDelta_eq_qTop_sub (n m : Nat) : qDelta n m = qTop m - qTop n := by
  rw [qTop_eq m, qTop_eq n]
  show qInvNat (n + 2) (by omega) + -(qInvNat (m + 2) (by omega)) =
       (1 + -(qInvNat (m + 2) (by omega))) + -(1 + -(qInvNat (n + 2) (by omega)))
  rw [q_neg_add, q_neg_neg]
  calc qInvNat (n + 2) (by omega) + -(qInvNat (m + 2) (by omega))
      = 0 + (-(qInvNat (m + 2) (by omega)) + qInvNat (n + 2) (by omega)) := by
        rw [q_zero_add, q_add_comm]
    _ = (1 + -1) + (-(qInvNat (m + 2) (by omega)) + qInvNat (n + 2) (by omega)) := by
        rw [q_add_neg]
    _ = (1 + -(qInvNat (m + 2) (by omega))) + (-1 + qInvNat (n + 2) (by omega)) := by
        rw [q_add_assoc, ← q_add_assoc (-1), q_add_comm (-1) (-(qInvNat (m + 2) _)),
            q_add_assoc (-(qInvNat (m + 2) _)), ← q_add_assoc]

theorem qDelta_pos {n m : Nat} (hnm : n < m) : (0 : Q) < qDelta n m := by
  unfold qDelta
  rw [q_sub_pos_iff]
  change mkQ' ⟨1, m + 2, by omega⟩ < mkQ' ⟨1, n + 2, by omega⟩
  rw [q_lt_iff_rawLt]; simp; omega

theorem qDelta_lt_half {n m : Nat} : qDelta n m < qHalf := by
  unfold qDelta
  have h1 : qInvNat (n + 2) (by omega) ≤ qHalf := by
    change rawLe ⟨1, n + 2, by omega⟩ ⟨1, 2, by omega⟩; unfold rawLe; simp; omega
  have h2 : (0 : Q) < qInvNat (m + 2) (by omega) := by
    change mkQ' ⟨0, 1, Nat.zero_lt_one⟩ < mkQ' ⟨1, m + 2, by omega⟩; rw [q_lt_iff_rawLt]; simp
  have s := q_add_lt_add_right (q_neg_lt_neg h2) qHalf
  have h0 : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
  rw [h0, q_zero_add, q_add_comm _ qHalf] at s
  exact q_lt_of_le_of_lt (q_add_le_add_right h1 _) s

theorem fnVal_diff_le {n m : Nat} (hnm : n < m) (t : R) :
    fnVal m t - fnVal n t ≤ rOfQ (qDelta n m) := by
  unfold fnVal
  by_cases h1 : t ≤ rOfQ qHalf
  · simp only [h1, ↓reduceIte, r_sub_eq_add_neg, r_add_neg]
    exact r_le_of_lt (r_ofQ_lt_iff.mpr (qDelta_pos hnm))
  · by_cases h2 : rOfQ 1 ≤ t
    · simp only [h1, h2, ↓reduceIte]
      rw [← r_ofQ_sub, ← qDelta_eq_qTop_sub]; exact r_le_refl _
    · simp only [h1, h2, ↓reduceIte]
      have ht_gt : rOfQ qHalf < t := by
        rcases r_lt_or_ge (rOfQ qHalf) t with h | h; exact h; exact absurd h h1
      have ht_lt : t < rOfQ 1 := by
        rcases r_lt_or_ge t (rOfQ 1) with h | h; exact h; exact absurd h h2
      have hdiff_le : t - rOfQ qHalf ≤ rOfQ qHalf := by
        rw [r_sub_le_iff, ← r_ofQ_add, qHalf_add_qHalf]; exact r_le_of_lt ht_lt
      have hsd : qSlope m - qSlope n = 2 * qDelta n m := by
        -- Prove via qHalf_add_slope_half: (qSlope m - qSlope n) * qHalf = qTop m - qTop n = qDelta n m
        have hmul_half : (qSlope m - qSlope n) * qHalf = qDelta n m := by
          rw [qDelta_eq_qTop_sub, ← qHalf_add_slope_half m, ← qHalf_add_slope_half n]
          show (qSlope m + -qSlope n) * qHalf = (qHalf + qSlope m * qHalf) + -(qHalf + qSlope n * qHalf)
          rw [q_add_mul, q_neg_mul, q_neg_add]
          calc qSlope m * qHalf + -(qSlope n * qHalf)
              = 0 + (qSlope m * qHalf + -(qSlope n * qHalf)) := (q_zero_add _).symm
            _ = (qHalf + -qHalf) + (qSlope m * qHalf + -(qSlope n * qHalf)) := by rw [q_add_neg]
            _ = (qHalf + qSlope m * qHalf) + (-qHalf + -(qSlope n * qHalf)) := by
                rw [q_add_assoc, ← q_add_assoc (-qHalf), q_add_comm (-qHalf) (qSlope m * qHalf),
                    q_add_assoc (qSlope m * qHalf), ← q_add_assoc]
        have h2h : qHalf * 2 = 1 := by apply qSound; unfold rawEq rawMul; simp
        calc qSlope m - qSlope n = (qSlope m - qSlope n) * 1 := (q_mul_one _).symm
          _ = (qSlope m - qSlope n) * (qHalf * 2) := by rw [h2h]
          _ = ((qSlope m - qSlope n) * qHalf) * 2 := (q_mul_assoc _ _ _).symm
          _ = qDelta n m * 2 := by rw [hmul_half]
          _ = 2 * qDelta n m := q_mul_comm _ _
      have hsd_pos : (0 : Q) < qSlope m - qSlope n := by
        rw [hsd]; exact q_mul_pos q_zero_lt_two (qDelta_pos hnm)
      have heq_sub : (rOfQ qHalf + qSMul (qSlope m) (t - rOfQ qHalf)) -
                     (rOfQ qHalf + qSMul (qSlope n) (t - rOfQ qHalf)) =
                     qSMul (qSlope m - qSlope n) (t - rOfQ qHalf) := by
        have hcancel : (rOfQ qHalf + qSMul (qSlope m) (t - rOfQ qHalf)) -
                       (rOfQ qHalf + qSMul (qSlope n) (t - rOfQ qHalf)) =
                       qSMul (qSlope m) (t - rOfQ qHalf) - qSMul (qSlope n) (t - rOfQ qHalf) := by
          show (rOfQ qHalf + qSMul (qSlope m) (t - rOfQ qHalf)) +
               -(rOfQ qHalf + qSMul (qSlope n) (t - rOfQ qHalf)) =
               qSMul (qSlope m) (t - rOfQ qHalf) + -(qSMul (qSlope n) (t - rOfQ qHalf))
          rw [r_neg_add]
          calc (rOfQ qHalf + qSMul (qSlope m) (t - rOfQ qHalf)) +
               (-(rOfQ qHalf) + -(qSMul (qSlope n) (t - rOfQ qHalf)))
              = (rOfQ qHalf + -(rOfQ qHalf)) + (qSMul (qSlope m) (t - rOfQ qHalf) + -(qSMul (qSlope n) (t - rOfQ qHalf))) := by
                rw [r_add_assoc, ← r_add_assoc (qSMul _ _) (-(rOfQ qHalf)), r_add_comm (qSMul _ _) (-(rOfQ qHalf)),
                    r_add_assoc (-(rOfQ qHalf)), ← r_add_assoc]
            _ = 0 + _ := by rw [r_add_neg]
            _ = _ := r_zero_add _
        rw [hcancel]
        by_cases hn0 : n = 0
        · subst hn0
          have hs0 : qSlope 0 = 0 := by apply qSound; unfold rawEq; simp
          have hq0 : qSMul (qSlope 0) (t - rOfQ qHalf) = 0 := by
            rw [hs0]; unfold qSMul
            have h00 : ¬ ((0 : Q) < 0) := q_not_lt_self 0
            have hn00 : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
            simp [h00, hn00]
          have hsub0 : qSlope m - qSlope 0 = qSlope m := by
            rw [hs0]; show qSlope m + -0 = qSlope m
            have : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
            rw [this, q_add_zero]
          rw [hq0, hsub0]
          show qSMul (qSlope m) (t - rOfQ qHalf) + -(0 : R) = _
          have h0 : -(0 : R) = 0 := by
            change -(rOfQ 0) = rOfQ 0; rw [← r_ofQ_neg]
            apply rExt; intro q; change q < -0 ↔ q < 0
            have : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
            rw [this]
          rw [h0, r_add_zero]
        · have hnpos : (0 : Q) < qSlope n := by
            change mkQ' ⟨0, 1, Nat.zero_lt_one⟩ < mkQ' ⟨(n : Int), n + 2, by omega⟩
            rw [q_lt_iff_rawLt]; simp; omega
          have hsum : qSlope n + (qSlope m - qSlope n) = qSlope m := by
            show qSlope n + (qSlope m + -qSlope n) = qSlope m
            rw [q_add_comm (qSlope m) (-qSlope n), ← q_add_assoc, q_add_neg, q_zero_add]
          have hadd := qSMul_add_coeff_pos hnpos hsd_pos (t - rOfQ qHalf)
          rw [hsum] at hadd
          rw [hadd]
          show (qSMul (qSlope n) (t - rOfQ qHalf) + qSMul (qSlope m - qSlope n) (t - rOfQ qHalf)) +
               -(qSMul (qSlope n) (t - rOfQ qHalf)) = qSMul (qSlope m - qSlope n) (t - rOfQ qHalf)
          rw [r_add_comm (qSMul (qSlope n) _), r_add_assoc, r_add_neg, r_add_zero]
      rw [heq_sub]
      have hle := qSMul_mono_pos hsd_pos hdiff_le
      rw [qSMul_ofQ_pos hsd_pos] at hle
      have hprod : (qSlope m - qSlope n) * qHalf = qDelta n m := by
        rw [hsd]
        have h2h : (2 : Q) * qHalf = 1 := by apply qSound; unfold rawEq rawMul; simp
        rw [q_mul_comm 2 (qDelta n m), q_mul_assoc, h2h, q_mul_one]
      rw [hprod] at hle; exact hle

noncomputable def twoPtFM (n : Nat) : FuzzyMetricSpace where
  Carrier := Bool
  M x y t := if x = y then 1 else fnVal n t
  pos x y t _ := by
    by_cases h : x = y
    · simp only [h, ↓reduceIte]; exact r_ofQ_lt_iff.mpr q_zero_lt_one
    · simp only [h, ↓reduceIte]; exact fnVal_pos n t
  le_one x y t _ := by
    by_cases h : x = y
    · simp only [h, ↓reduceIte]; exact r_le_refl 1
    · simp only [h, ↓reduceIte]; exact r_le_of_lt (fnVal_lt_one n t)
  eq_one_iff x y t _ := by
    by_cases h : x = y
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      exact ⟨fun h1 => absurd h1 (fun h1 => r_not_lt_self 1 (h1 ▸ fnVal_lt_one n t)), fun hxy => False.elim hxy⟩
  symm x y t _ := by
    by_cases h : x = y
    · subst h; simp
    · have h' : y ≠ x := fun hyx => h hyx.symm
      simp [h, h']
  tri x y z t s ht hs := by
    have hts : t ≤ t + s := by
      have := r_add_le_add_right (r_le_of_lt hs) t; rw [r_zero_add, r_add_comm] at this; exact this
    have hst : s ≤ t + s := by
      have := r_add_le_add_right (r_le_of_lt ht) s; rw [r_zero_add] at this; exact this
    by_cases hxz : x = z
    · subst hxz; simp only [↓reduceIte]
      unfold luk; apply rMax_le
      · have hx : (if x = y then (1 : R) else fnVal n t) ≤ 1 := by
          by_cases hxy : x = y
          · simp [hxy, r_le_refl]
          · simp [hxy]; exact r_le_of_lt (fnVal_lt_one n t)
        have hy : (if y = x then (1 : R) else fnVal n s) ≤ 1 := by
          by_cases hyx : y = x
          · simp [hyx, r_le_refl]
          · simp [hyx]; exact r_le_of_lt (fnVal_lt_one n s)
        have hsum := r_add_le_add hx hy
        rw [r_sub_le_iff]; exact hsum
      · exact r_le_of_lt (r_ofQ_lt_iff.mpr q_zero_lt_one)
    · simp only [hxz, ↓reduceIte]
      by_cases hxy : x = y
      · subst hxy
        have hyz : x ≠ z := hxz
        simp only [hyz, ↓reduceIte]
        rw [luk_comm, luk_one_right _ (r_le_of_lt (fnVal_pos n s))]
        exact fnVal_nondec n hst
      · by_cases hyz : y = z
        · subst hyz
          simp only [hxy, ↓reduceIte]
          rw [luk_one_right _ (r_le_of_lt (fnVal_pos n t))]
          exact fnVal_nondec n hts
        · cases x <;> cases y <;> cases z <;> simp_all
  cont x y := by
    by_cases h : x = y
    · simp only [h, ↓reduceIte]; exact continuousPos_const 1
    · simp only [h, ↓reduceIte]; exact fnVal_cont n

theorem twoPtCompact (n : Nat) : IsCompact (twoPtFM n) := by
  intro ι U _ hcov
  rcases hcov false with ⟨i0, hi0⟩
  rcases hcov true with ⟨i1, hi1⟩
  refine ⟨[i0, i1], fun x => ?_⟩
  cases x
  · exact ⟨i0, List.Mem.head _, hi0⟩
  · exact ⟨i1, List.Mem.tail _ (List.Mem.head _), hi1⟩

noncomputable def twoPtMu (n : Nat) : ProbMeasure (twoPtFM n) where
  val A := (if A false then rOfQ qHalf else 0) + (if A true then rOfQ qHalf else 0)
  nonneg A := by
    have h0 : (0 : R) ≤ rOfQ qHalf := r_le_of_lt (r_ofQ_lt_iff.mpr qHalf_pos')
    have h1 : (0 : R) ≤ (if A false then rOfQ qHalf else 0) := by
      by_cases h : A false
      · simp [h, h0]
      · simp [h, r_le_refl]
    have h2 : (0 : R) ≤ (if A true then rOfQ qHalf else 0) := by
      by_cases h : A true
      · simp [h, h0]
      · simp [h, r_le_refl]
    have := r_add_le_add h1 h2; rw [r_zero_add] at this; exact this
  empty := by simp [r_zero_add]
  univ := by
    simp only [↓reduceIte, ← r_ofQ_add, qHalf_add_qHalf]; rfl
  mono A B _ _ hsub := by
    have h0 : (0 : R) ≤ rOfQ qHalf := r_le_of_lt (r_ofQ_lt_iff.mpr qHalf_pos')
    apply r_add_le_add
    · by_cases hA : A false
      · have hB := hsub false hA; simp [hA, hB, r_le_refl]
      · simp only [hA, ↓reduceIte]
        by_cases hB : B false
        · simp [hB, h0]
        · simp [hB, r_le_refl]
    · by_cases hA : A true
      · have hB := hsub true hA; simp [hA, hB, r_le_refl]
      · simp only [hA, ↓reduceIte]
        by_cases hB : B true
        · simp [hB, h0]
        · simp [hB, r_le_refl]
  add_disjoint A B _ _ hdisj := by
    by_cases hA1 : A false
    · have hB1 : ¬ B false := fun h => hdisj false ⟨hA1, h⟩
      by_cases hA2 : A true
      · have hB2 : ¬ B true := fun h => hdisj true ⟨hA2, h⟩
        simp [hA1, hB1, hA2, hB2, r_add_zero]
      · by_cases hB2 : B true
        · simp [hA1, hB1, hA2, hB2, r_add_zero, r_zero_add]
        · simp [hA1, hB1, hA2, hB2, r_add_zero]
    · by_cases hB1 : B false
      · by_cases hA2 : A true
        · have hB2 : ¬ B true := fun h => hdisj true ⟨hA2, h⟩
          simp [hA1, hB1, hA2, hB2, r_add_zero, r_add_comm]
        · by_cases hB2 : B true
          · simp [hA1, hB1, hA2, hB2, r_add_zero, r_zero_add]
          · simp [hA1, hB1, hA2, hB2, r_add_zero, r_zero_add]
      · by_cases hA2 : A true
        · have hB2 : ¬ B true := fun h => hdisj true ⟨hA2, h⟩
          simp [hA1, hB1, hA2, hB2, r_add_zero, r_zero_add]
        · by_cases hB2 : B true
          · simp [hA1, hB1, hA2, hB2, r_add_zero, r_zero_add]
          · simp [hA1, hB1, hA2, hB2, r_add_zero]

noncomputable def X_seq (n : Nat) : CompactFuzzyMM :=
  ⟨twoPtFM n, twoPtCompact n, twoPtMu n⟩

def onePtFM : FuzzyMetricSpace where
  Carrier := Unit
  M _ _ _ := 1
  pos _ _ _ _ := r_ofQ_lt_iff.mpr q_zero_lt_one
  le_one _ _ _ _ := r_le_refl 1
  eq_one_iff x y _ _ := ⟨fun _ => by cases x; cases y; rfl, fun _ => rfl⟩
  symm _ _ _ _ := rfl
  tri _ _ _ _ _ _ _ := by
    rw [luk_one_right 1 (r_le_of_lt (r_ofQ_lt_iff.mpr q_zero_lt_one))]; exact r_le_refl 1
  cont _ _ := continuousPos_const 1

theorem onePtCompact : IsCompact onePtFM := by
  intro ι U _ hcov
  rcases hcov () with ⟨i0, hi0⟩
  exact ⟨[i0], fun x => by cases x; exact ⟨i0, List.Mem.head _, hi0⟩⟩

noncomputable def onePtMu : ProbMeasure onePtFM where
  val A := if A () then 1 else 0
  nonneg A := by
    by_cases h : A ()
    · simp [h]; exact r_le_of_lt (r_ofQ_lt_iff.mpr q_zero_lt_one)
    · simp [h, r_le_refl]
  empty := by simp
  univ := by simp
  mono A B _ _ hsub := by
    by_cases hA : A ()
    · have hB := hsub () hA; simp [hA, hB, r_le_refl]
    · simp only [hA, ↓reduceIte]
      by_cases hB : B ()
      · simp [hB]; exact r_le_of_lt (r_ofQ_lt_iff.mpr q_zero_lt_one)
      · simp [hB, r_le_refl]
  add_disjoint A B _ _ hdisj := by
    by_cases hA : A ()
    · have hB : ¬ B () := fun hB => hdisj () ⟨hA, hB⟩
      simp [hA, hB, r_add_zero]
    · by_cases hB : B ()
      · simp [hA, hB, r_zero_add]
      · simp [hA, hB, r_zero_add]

noncomputable def onePtMM : CompactFuzzyMM :=
  ⟨onePtFM, onePtCompact, onePtMu⟩

-- 4-point space Z_{n,m} (Carrier := Bool × Bool: (false, b) = X_n, (true, b) = X_m)
-- M((s1, b1), (s2, b2), t):
--   if (s1, b1) = (s2, b2) then 1
--   else if s1 = false ∧ s2 = false then fnVal n t
--   else if s1 = true  ∧ s2 = true  then fnVal m t
--   else if b1 = b2                 then rOfQ (1 - qDelta n m)
--   else fnVal n t
noncomputable def fourPtM (n m : Nat) (x y : Bool × Bool) (t : R) : R :=
  if x = y then 1
  else if x.1 = false ∧ y.1 = false then fnVal n t
  else if x.1 = true ∧ y.1 = true then fnVal m t
  else if x.2 = y.2 then rOfQ (1 - qDelta n m)
  else fnVal n t

theorem qTop_add_qTop_sub_one_le {n m : Nat} :
    qTop n + qTop m - 1 ≤ 1 - qDelta n m := by
  rw [qTop_eq n, qTop_eq m]
  unfold qDelta
  -- (1 - 1/(n+2)) + (1 - 1/(m+2)) - 1 = 1 - 1/(n+2) - 1/(m+2) <= 1 - 1/(n+2) + 1/(m+2)
  have hm_pos : (0 : Q) ≤ qInvNat (m + 2) (by omega) := by
    change rawLe ⟨0, 1, Nat.zero_lt_one⟩ ⟨1, m + 2, by omega⟩; unfold rawLe; simp
  have h1 : (1 - qInvNat (n + 2) (by omega)) + (1 - qInvNat (m + 2) (by omega)) - 1 =
            1 - qInvNat (n + 2) (by omega) - qInvNat (m + 2) (by omega) := by
    let a := qInvNat (n + 2) (by omega)
    let b := qInvNat (m + 2) (by omega)
    show ((1 + -a) + (1 + -b)) + -1 = (1 + -a) + -b
    calc ((1 + -a) + (1 + -b)) + -1
        = (1 + -a) + ((1 + -b) + -1) := q_add_assoc _ _ _
      _ = (1 + -a) + (-b + (1 + -1)) := by
            congr 1; rw [q_add_comm 1 (-b), q_add_assoc]
      _ = (1 + -a) + -b := by rw [q_add_neg, q_add_zero]
  have h2 : 1 - (qInvNat (n + 2) (by omega) - qInvNat (m + 2) (by omega)) =
            (1 - qInvNat (n + 2) (by omega)) + qInvNat (m + 2) (by omega) := by
    show 1 + -(qInvNat (n + 2) _ + -(qInvNat (m + 2) _)) = (1 + -(qInvNat (n + 2) _)) + qInvNat (m + 2) _
    rw [q_neg_add, q_neg_neg, q_add_assoc]
  rw [h1, h2]
  have hneg : -(qInvNat (m + 2) (by omega)) ≤ qInvNat (m + 2) (by omega) := by
    have h0 : -(0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
    exact q_le_trans (h0 ▸ q_neg_le_neg hm_pos) hm_pos
  have := q_add_le_add_right hneg (1 - qInvNat (n + 2) (by omega))
  rw [q_add_comm _ (1 - _), q_add_comm _ (1 - _)] at this; exact this

theorem qTop_add_qTop_n_sub_one_le {n m : Nat} (hnm : n < m) :
    qTop n + qTop n - 1 ≤ 1 - qDelta n m := by
  have hle : qTop n ≤ qTop m := by
    change rawLe ⟨((n + 1 : Nat) : Int), n + 2, by omega⟩ ⟨((m + 1 : Nat) : Int), m + 2, by omega⟩
    unfold rawLe; simp
    have e1 : ((n : Int) + 1) * ((m : Int) + 2) = (n : Int) * (m : Int) + 2 * (n : Int) + (m : Int) + 2 := by
      simp [Int.add_mul, Int.mul_add]; omega
    have e2 : ((m : Int) + 1) * ((n : Int) + 2) = (n : Int) * (m : Int) + (n : Int) + 2 * (m : Int) + 2 := by
      simp [Int.add_mul, Int.mul_add]; rw [Int.mul_comm (m : Int) (n : Int)]; omega
    omega
  exact q_le_trans (q_add_le_add_right (q_add_le_add (q_le_refl _) hle) (-1)) qTop_add_qTop_sub_one_le

theorem r_one_sub_qDelta_pos {n m : Nat} : (0 : R) < rOfQ (1 - qDelta n m) := by
  apply r_ofQ_lt_iff.mpr
  change (0 : Q) < 1 - qDelta n m
  rw [q_sub_pos_iff]
  exact q_lt_trans qDelta_lt_half qHalf_lt_one

theorem r_one_sub_qDelta_lt_one {n m : Nat} (hnm : n < m) : rOfQ (1 - qDelta n m) < 1 := by
  apply r_ofQ_lt_iff.mpr
  have h := q_add_lt_add_right (q_neg_lt_neg (qDelta_pos hnm)) 1
  have h0 : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
  rw [h0, q_zero_add, q_add_comm _ 1] at h; exact h

noncomputable def fourPtFM (n m : Nat) (hnm : n < m) : FuzzyMetricSpace where
  Carrier := Bool × Bool
  M := fourPtM n m
  pos x y t _ := by
    unfold fourPtM
    by_cases h1 : x = y
    · simp only [h1, ↓reduceIte]; exact r_ofQ_lt_iff.mpr q_zero_lt_one
    · simp only [h1, ↓reduceIte]
      by_cases h2 : x.1 = false ∧ y.1 = false
      · simp only [h2]; exact fnVal_pos n t
      · simp only [h2, ↓reduceIte]
        by_cases h3 : x.1 = true ∧ y.1 = true
        · simp only [h3]; exact fnVal_pos m t
        · simp only [h3, ↓reduceIte]
          by_cases h4 : x.2 = y.2
          · simp only [h4, ↓reduceIte]; exact r_one_sub_qDelta_pos
          · simp only [h4, ↓reduceIte]; exact fnVal_pos n t
  le_one x y t _ := by
    unfold fourPtM
    by_cases h1 : x = y
    · simp only [h1, ↓reduceIte]; exact r_le_refl 1
    · simp only [h1, ↓reduceIte]
      by_cases h2 : x.1 = false ∧ y.1 = false
      · simp only [h2]; exact r_le_of_lt (fnVal_lt_one n t)
      · simp only [h2, ↓reduceIte]
        by_cases h3 : x.1 = true ∧ y.1 = true
        · simp only [h3]; exact r_le_of_lt (fnVal_lt_one m t)
        · simp only [h3, ↓reduceIte]
          by_cases h4 : x.2 = y.2
          · simp only [h4, ↓reduceIte]; exact r_le_of_lt (r_one_sub_qDelta_lt_one hnm)
          · simp only [h4, ↓reduceIte]; exact r_le_of_lt (fnVal_lt_one n t)
  eq_one_iff x y t _ := by
    unfold fourPtM
    by_cases h1 : x = y
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      constructor
      · intro heq; exfalso
        by_cases h2 : x.1 = false ∧ y.1 = false
        · simp only [h2] at heq; exact r_not_lt_self 1 (heq ▸ fnVal_lt_one n t)
        · simp only [h2, ↓reduceIte] at heq
          by_cases h3 : x.1 = true ∧ y.1 = true
          · simp only [h3] at heq; exact r_not_lt_self 1 (heq ▸ fnVal_lt_one m t)
          · simp only [h3, ↓reduceIte] at heq
            by_cases h4 : x.2 = y.2
            · simp only [h4, ↓reduceIte] at heq; exact r_not_lt_self 1 (heq ▸ r_one_sub_qDelta_lt_one hnm)
            · simp only [h4, ↓reduceIte] at heq; exact r_not_lt_self 1 (heq ▸ fnVal_lt_one n t)
      · intro h; exact False.elim h
  symm x y t _ := by
    rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> simp [fourPtM]
  tri x y z t s ht hs := by
    have hts : t ≤ t + s := by
      have := r_add_le_add_right (r_le_of_lt hs) t; rw [r_zero_add, r_add_comm] at this; exact this
    have hst : s ≤ t + s := by
      have := r_add_le_add_right (r_le_of_lt ht) s; rw [r_zero_add] at this; exact this
    have hnm_le : n ≤ m := Nat.le_of_lt hnm
    have hluk_le : ∀ a b c : R, (0 : R) ≤ c → a + b - 1 ≤ c → luk a b ≤ c :=
      fun _ _ _ hc hab => rMax_le hab hc
    -- Key reusable inequalities for all 64 cases:
    have hfn_nn : ∀ u, (0 : R) ≤ fnVal n u := fun u => r_le_of_lt (fnVal_pos n u)
    have hfm_nn : ∀ u, (0 : R) ≤ fnVal m u := fun u => r_le_of_lt (fnVal_pos m u)
    have hd_nn : (0 : R) ≤ rOfQ (1 - qDelta n m) := r_le_of_lt r_one_sub_qDelta_pos
    have h1_nn : (0 : R) ≤ (1 : R) := r_le_of_lt (r_ofQ_lt_iff.mpr q_zero_lt_one)
    have hfn_le1 : ∀ u, fnVal n u ≤ 1 := fun u => r_le_of_lt (fnVal_lt_one n u)
    have hfm_le1 : ∀ u, fnVal m u ≤ 1 := fun u => r_le_of_lt (fnVal_lt_one m u)
    have hd_le1 : rOfQ (1 - qDelta n m) ≤ 1 := r_le_of_lt (r_one_sub_qDelta_lt_one hnm)
    -- (1 - delta) + fm(u) - 1 = fm(u) - delta <= fn(u)
    have hd_fm : ∀ u, rOfQ (1 - qDelta n m) + fnVal m u - 1 ≤ fnVal n u := by
      intro u
      have hdiff := fnVal_diff_le hnm u
      have e : rOfQ (1 - qDelta n m) + fnVal m u - 1 = fnVal m u - rOfQ (qDelta n m) := by
        rw [r_ofQ_sub]
        let d := rOfQ (qDelta n m)
        let v := fnVal m u
        show ((1 + -d) + v) + -1 = v + -d
        calc ((1 + -d) + v) + -1
            = (1 + (-d + v)) + -1 := by congr 1; exact r_add_assoc 1 (-d) v
          _ = (1 + (v + -d)) + -1 := by rw [r_add_comm (-d) v]
          _ = ((v + -d) + 1) + -1 := by rw [r_add_comm 1 (v + -d)]
          _ = (v + -d) + (1 + -1) := r_add_assoc _ _ _
          _ = (v + -d) + 0 := by rw [r_add_neg]
          _ = v + -d := r_add_zero _
      rw [e, r_sub_le_iff]
      have s := r_add_le_add_right hdiff (fnVal n u)
      have el : (fnVal m u - fnVal n u) + fnVal n u = fnVal m u := by
        show (fnVal m u + -(fnVal n u)) + fnVal n u = fnVal m u
        rw [r_add_assoc, r_add_comm (-(fnVal n u)), r_add_neg, r_add_zero]
      rw [el, r_add_comm] at s; exact s
    -- (1 - delta) + fn(u) - 1 <= fn(u)
    have hd_fn : ∀ u, rOfQ (1 - qDelta n m) + fnVal n u - 1 ≤ fnVal n u := fun u =>
      r_le_trans (r_add_le_add_right (r_add_le_add (r_le_refl _) (fnVal_mono_n hnm_le u)) (-1)) (hd_fm u)
    -- fn(t) + fn(s) - 1 <= 1 - delta
    have hfn_fn : fnVal n t + fnVal n s - 1 ≤ rOfQ (1 - qDelta n m) := by
      have s1 := r_add_le_add_right (r_add_le_add (fnVal_bounds n t).2 (fnVal_bounds n s).2) (-1)
      have e1 : rOfQ (qTop n) + rOfQ (qTop n) + -1 = rOfQ (qTop n + qTop n - 1) := by
        rw [← r_ofQ_add]; exact (r_ofQ_sub (qTop n + qTop n) 1).symm
      rw [e1] at s1
      exact r_le_trans s1 (r_ofQ_le_iff.mpr (qTop_add_qTop_n_sub_one_le hnm))
    -- fn(t) + fm(s) - 1 <= 1 - delta
    have hfn_fm : fnVal n t + fnVal m s - 1 ≤ rOfQ (1 - qDelta n m) := by
      have s1 := r_add_le_add_right (r_add_le_add (fnVal_bounds n t).2 (fnVal_bounds m s).2) (-1)
      have e1 : rOfQ (qTop n) + rOfQ (qTop m) + -1 = rOfQ (qTop n + qTop m - 1) := by
        rw [← r_ofQ_add]; exact (r_ofQ_sub (qTop n + qTop m) 1).symm
      rw [e1] at s1
      exact r_le_trans s1 (r_ofQ_le_iff.mpr qTop_add_qTop_sub_one_le)
    -- fm(t) + fn(s) - 1 <= 1 - delta
    have hfm_fn : fnVal m t + fnVal n s - 1 ≤ rOfQ (1 - qDelta n m) := by
      have s1 := r_add_le_add_right (r_add_le_add (fnVal_bounds m t).2 (fnVal_bounds n s).2) (-1)
      have e1 : rOfQ (qTop m) + rOfQ (qTop n) + -1 = rOfQ (qTop n + qTop m - 1) := by
        rw [← r_ofQ_add, q_add_comm (qTop m) (qTop n)]; exact (r_ofQ_sub (qTop n + qTop m) 1).symm
      rw [e1] at s1
      exact r_le_trans s1 (r_ofQ_le_iff.mpr qTop_add_qTop_sub_one_le)
    rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; rcases z with ⟨z1, z2⟩
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;>
    simp only [fourPtM, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and, Prod.mk.injEq]
    all_goals first
      | (rw [luk_one_right _ (by first | exact h1_nn | exact hfn_nn _ | exact hfm_nn _ | exact hd_nn)]; first | exact r_le_refl _ | exact fnVal_nondec _ hts)
      | (rw [luk_comm, luk_one_right _ (by first | exact h1_nn | exact hfn_nn _ | exact hfm_nn _ | exact hd_nn)]; first | exact r_le_refl _ | exact fnVal_nondec _ hst)
      | (apply hluk_le _ _ _ h1_nn; rw [r_sub_le_iff]; exact r_add_le_add (by first | exact h1_nn | exact hfn_le1 _ | exact hfm_le1 _ | exact hd_le1) (by first | exact h1_nn | exact hfn_le1 _ | exact hfm_le1 _ | exact hd_le1))
      | (apply hluk_le _ _ _ hd_nn; first | exact hfn_fn | exact hfn_fm | exact hfm_fn)
      | (apply hluk_le _ _ _ (hfn_nn _); first
          | exact r_le_trans (hd_fn s) (fnVal_nondec n hst)
          | exact r_le_trans (hd_fm s) (fnVal_nondec n hst)
          | (rw [r_add_comm (fnVal n t)]; exact r_le_trans (hd_fn t) (fnVal_nondec n hts))
          | (rw [r_add_comm (fnVal m t)]; exact r_le_trans (hd_fm t) (fnVal_nondec n hts)))
      | (apply hluk_le _ _ _ (hfm_nn _); first
          | exact r_le_trans (hd_fn s) (r_le_trans (fnVal_nondec n hst) (fnVal_mono_n hnm_le _))
          | (rw [r_add_comm (fnVal n t)]; exact r_le_trans (hd_fn t) (r_le_trans (fnVal_nondec n hts) (fnVal_mono_n hnm_le _))))
  cont x y := by
    rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2
    all_goals (unfold fourPtM; simp; first | exact continuousPos_const _ | exact fnVal_cont _)

-- Lower bound: M_GP (X_seq n) (X_seq m) t ≥ 1 - rOfQ (qDelta n m) for n < m
theorem M_GP_X_seq_ge {n m : Nat} (hnm : n < m) {t : R} (_ht : (0 : R) < t) :
    1 - rOfQ (qDelta n m) ≤ M_GP (X_seq n) (X_seq m) t := by
  let Z := fourPtFM n m hnm
  let F1 : Bool → Bool × Bool := fun b => (false, b)
  let F2 : Bool → Bool × Bool := fun b => (true, b)
  have h1 : IsIsometricEmbedding (X_seq n).space Z F1 := by
    intro x y s _
    cases x <;> cases y <;> simp [X_seq, twoPtFM, Z, fourPtFM, fourPtM, F1]
  have h2 : IsIsometricEmbedding (X_seq m).space Z F2 := by
    intro x y s _
    cases x <;> cases y <;> simp [X_seq, twoPtFM, Z, fourPtFM, fourPtM, F2]
  have hmp : 1 - rOfQ (qDelta n m) ≤ M_P Z (pushforward h1 (X_seq n).mu) (pushforward h2 (X_seq m).mu) t := by
    -- For every r with rOfQ (qDelta n m) < r < 1, prokhorovHolds holds, so rInf ≤ r.
    -- Thus rInf ≤ rOfQ (qDelta n m), hence 1 - rOfQ (qDelta n m) ≤ 1 - rInf = M_P.
    unfold M_P
    have hinf_le : rInf (prokhorovSet Z (pushforward h1 (X_seq n).mu) (pushforward h2 (X_seq m).mu) t)
        (prokhorovSet_nonempty _ _ _ _) (prokhorovSet_bddBelow _ _ _ _) ≤ rOfQ (qDelta n m) := by
      rcases r_lt_or_ge (rOfQ (qDelta n m)) (rInf (prokhorovSet Z (pushforward h1 (X_seq n).mu) (pushforward h2 (X_seq m).mu) t)
          (prokhorovSet_nonempty _ _ _ _) (prokhorovSet_bddBelow _ _ _ _)) with hlt | hge
      · exfalso
        have hlt1 : rOfQ (qDelta n m) < 1 := r_ofQ_lt_iff.mpr (q_lt_trans qDelta_lt_half qHalf_lt_one)
        -- Pick r between rOfQ (qDelta n m) and min(rInf, 1)
        rcases r_lt_or_ge (rInf (prokhorovSet Z (pushforward h1 (X_seq n).mu) (pushforward h2 (X_seq m).mu) t)
            (prokhorovSet_nonempty _ _ _ _) (prokhorovSet_bddBelow _ _ _ _)) 1 with hinf1 | h1inf
        · rcases r_exists_rat_between hlt with ⟨rq, hrq1, hrq2⟩
          have hr_pos : (0 : R) < rOfQ rq := r_lt_trans (r_ofQ_lt_iff.mpr (qDelta_pos hnm)) hrq1
          have hr_lt1 : rOfQ rq < 1 := r_lt_trans hrq2 hinf1
          have hprok : prokhorovHolds Z (pushforward h1 (X_seq n).mu) (pushforward h2 (X_seq m).mu) (rOfQ rq) t := by
            refine ⟨hr_pos, hr_lt1, fun A _ => ?_⟩
            have h1mr : 1 - rOfQ rq < rOfQ (1 - qDelta n m) := by
              rw [r_ofQ_sub]
              have s := r_add_lt_add_right (r_neg_lt_neg hrq1) 1
              rw [r_add_comm (-(rOfQ rq)) 1, r_add_comm (-(rOfQ (qDelta n m))) 1] at s; exact s
            have h0 : (0 : R) ≤ rOfQ qHalf := r_le_of_lt (r_ofQ_lt_iff.mpr qHalf_pos')
            have hr0 : (0 : R) ≤ rOfQ rq := r_le_of_lt hr_pos
            constructor
            · have hsub : ∀ b : Bool, A (false, b) → enlarge Z A (rOfQ rq) t (true, b) := by
                intro b hb; refine ⟨(false, b), hb, ?_⟩
                cases b <;> simpa [Z, fourPtFM, fourPtM] using h1mr
              have hle : (pushforward h1 (X_seq n).mu).val A ≤ (pushforward h2 (X_seq m).mu).val (enlarge Z A (rOfQ rq) t) := by
                change (if A (false, false) then rOfQ qHalf else 0) + (if A (false, true) then rOfQ qHalf else 0) ≤
                       (if enlarge Z A (rOfQ rq) t (true, false) then rOfQ qHalf else 0) +
                       (if enlarge Z A (rOfQ rq) t (true, true) then rOfQ qHalf else 0)
                apply r_add_le_add
                · by_cases h : A (false, false)
                  · simp [h, hsub false h, r_le_refl]
                  · simp only [h, ↓reduceIte]; by_cases h' : enlarge Z A (rOfQ rq) t (true, false) <;> simp [h', h0, r_le_refl]
                · by_cases h : A (false, true)
                  · simp [h, hsub true h, r_le_refl]
                  · simp only [h, ↓reduceIte]; by_cases h' : enlarge Z A (rOfQ rq) t (true, true) <;> simp [h', h0, r_le_refl]
              have s := r_add_le_add_right hr0 ((pushforward h2 (X_seq m).mu).val (enlarge Z A (rOfQ rq) t))
              rw [r_zero_add, r_add_comm] at s; exact r_le_trans hle s
            · have hsub : ∀ b : Bool, A (true, b) → enlarge Z A (rOfQ rq) t (false, b) := by
                intro b hb; refine ⟨(true, b), hb, ?_⟩
                cases b <;> simpa [Z, fourPtFM, fourPtM] using h1mr
              have hle : (pushforward h2 (X_seq m).mu).val A ≤ (pushforward h1 (X_seq n).mu).val (enlarge Z A (rOfQ rq) t) := by
                change (if A (true, false) then rOfQ qHalf else 0) + (if A (true, true) then rOfQ qHalf else 0) ≤
                       (if enlarge Z A (rOfQ rq) t (false, false) then rOfQ qHalf else 0) +
                       (if enlarge Z A (rOfQ rq) t (false, true) then rOfQ qHalf else 0)
                apply r_add_le_add
                · by_cases h : A (true, false)
                  · simp [h, hsub false h, r_le_refl]
                  · simp only [h, ↓reduceIte]; by_cases h' : enlarge Z A (rOfQ rq) t (false, false) <;> simp [h', h0, r_le_refl]
                · by_cases h : A (true, true)
                  · simp [h, hsub true h, r_le_refl]
                  · simp only [h, ↓reduceIte]; by_cases h' : enlarge Z A (rOfQ rq) t (false, true) <;> simp [h', h0, r_le_refl]
              have s := r_add_le_add_right hr0 ((pushforward h1 (X_seq n).mu).val (enlarge Z A (rOfQ rq) t))
              rw [r_zero_add, r_add_comm] at s; exact r_le_trans hle s
          exact r_not_lt_self _ (r_lt_of_le_of_lt (rInf_le (Or.inr hprok)) hrq2)
        · rcases r_exists_rat_between hlt1 with ⟨rq, hrq1, hrq2⟩
          have hr_pos : (0 : R) < rOfQ rq := r_lt_trans (r_ofQ_lt_iff.mpr (qDelta_pos hnm)) hrq1
          have hprok : prokhorovHolds Z (pushforward h1 (X_seq n).mu) (pushforward h2 (X_seq m).mu) (rOfQ rq) t := by
            refine ⟨hr_pos, hrq2, fun A _ => ?_⟩
            have h1mr : 1 - rOfQ rq < rOfQ (1 - qDelta n m) := by
              rw [r_ofQ_sub]
              have s := r_add_lt_add_right (r_neg_lt_neg hrq1) 1
              rw [r_add_comm (-(rOfQ rq)) 1, r_add_comm (-(rOfQ (qDelta n m))) 1] at s; exact s
            have h0 : (0 : R) ≤ rOfQ qHalf := r_le_of_lt (r_ofQ_lt_iff.mpr qHalf_pos')
            have hr0 : (0 : R) ≤ rOfQ rq := r_le_of_lt hr_pos
            constructor
            · have hsub : ∀ b : Bool, A (false, b) → enlarge Z A (rOfQ rq) t (true, b) := by
                intro b hb; refine ⟨(false, b), hb, ?_⟩
                cases b <;> simpa [Z, fourPtFM, fourPtM] using h1mr
              have hle : (pushforward h1 (X_seq n).mu).val A ≤ (pushforward h2 (X_seq m).mu).val (enlarge Z A (rOfQ rq) t) := by
                change (if A (false, false) then rOfQ qHalf else 0) + (if A (false, true) then rOfQ qHalf else 0) ≤
                       (if enlarge Z A (rOfQ rq) t (true, false) then rOfQ qHalf else 0) +
                       (if enlarge Z A (rOfQ rq) t (true, true) then rOfQ qHalf else 0)
                apply r_add_le_add
                · by_cases h : A (false, false)
                  · simp [h, hsub false h, r_le_refl]
                  · simp only [h, ↓reduceIte]; by_cases h' : enlarge Z A (rOfQ rq) t (true, false) <;> simp [h', h0, r_le_refl]
                · by_cases h : A (false, true)
                  · simp [h, hsub true h, r_le_refl]
                  · simp only [h, ↓reduceIte]; by_cases h' : enlarge Z A (rOfQ rq) t (true, true) <;> simp [h', h0, r_le_refl]
              have s := r_add_le_add_right hr0 ((pushforward h2 (X_seq m).mu).val (enlarge Z A (rOfQ rq) t))
              rw [r_zero_add, r_add_comm] at s; exact r_le_trans hle s
            · have hsub : ∀ b : Bool, A (true, b) → enlarge Z A (rOfQ rq) t (false, b) := by
                intro b hb; refine ⟨(true, b), hb, ?_⟩
                cases b <;> simpa [Z, fourPtFM, fourPtM] using h1mr
              have hle : (pushforward h2 (X_seq m).mu).val A ≤ (pushforward h1 (X_seq n).mu).val (enlarge Z A (rOfQ rq) t) := by
                change (if A (true, false) then rOfQ qHalf else 0) + (if A (true, true) then rOfQ qHalf else 0) ≤
                       (if enlarge Z A (rOfQ rq) t (false, false) then rOfQ qHalf else 0) +
                       (if enlarge Z A (rOfQ rq) t (false, true) then rOfQ qHalf else 0)
                apply r_add_le_add
                · by_cases h : A (true, false)
                  · simp [h, hsub false h, r_le_refl]
                  · simp only [h, ↓reduceIte]; by_cases h' : enlarge Z A (rOfQ rq) t (false, false) <;> simp [h', h0, r_le_refl]
                · by_cases h : A (true, true)
                  · simp [h, hsub true h, r_le_refl]
                  · simp only [h, ↓reduceIte]; by_cases h' : enlarge Z A (rOfQ rq) t (false, true) <;> simp [h', h0, r_le_refl]
              have s := r_add_le_add_right hr0 ((pushforward h1 (X_seq n).mu).val (enlarge Z A (rOfQ rq) t))
              rw [r_zero_add, r_add_comm] at s; exact r_le_trans hle s
          exact r_not_lt_self 1 (r_lt_of_le_of_lt h1inf (r_lt_of_le_of_lt (rInf_le (Or.inr hprok)) hrq2))
      · exact hge
    have s := r_add_le_add_right (r_neg_le_neg hinf_le) 1
    rw [r_add_comm (-(rOfQ (qDelta n m))) 1, r_add_comm (-(rInf _ _ _)) 1] at s; exact s
  exact r_le_trans hmp (@le_M_GP_of_embedding (X_seq n) (X_seq m) t Z F1 F2 h1 h2)

-- 3-point space Z_n (Carrier := Option Bool: some b = X_n, none = Y)
-- M(some false, some true, t) = fnVal n t
-- M(some b, none, t) = qSMul qHalf (1 + fnVal n t)
noncomputable def threePtM (n : Nat) (x y : Option Bool) (t : R) : R :=
  if x = y then 1
  else match x, y with
    | some _, some _ => fnVal n t
    | _, _ => qSMul qHalf (1 + fnVal n t)

theorem qSMul_half_add_self (x : R) : qSMul qHalf x + qSMul qHalf x = x := by
  rw [← qSMul_add_coeff_pos qHalf_pos' qHalf_pos', qHalf_add_qHalf, qSMul_one]

theorem qSMul_half_one_add_lt_one {x : R} (hx : x < 1) : qSMul qHalf (1 + x) < 1 := by
  have h1 : 1 + x < 1 + 1 := by rw [r_add_comm 1 x]; exact r_add_lt_add_right hx 1
  have h2 := qSMul_strictMono_pos qHalf_pos' h1
  have h3 : qSMul qHalf (1 + 1) = 1 := by rw [qSMul_add_pos qHalf_pos', qSMul_half_add_self]
  rw [h3] at h2; exact h2

theorem qSMul_half_one_add_pos {x : R} (hx : (0 : R) < x) : (0 : R) < qSMul qHalf (1 + x) := by
  have h1 : (0 : R) < 1 + x := by
    have h01 : (0 : R) < 1 := r_ofQ_lt_iff.mpr q_zero_lt_one
    have s := r_add_lt_add h01 hx
    rw [r_zero_add] at s; exact s
  rw [← qSMul_zero qHalf]; exact qSMul_strictMono_pos qHalf_pos' h1

theorem qSMul_half_cont {f : R → R} (hf : ContinuousPos f) :
    ContinuousPos (fun t => qSMul qHalf (1 + f t)) := by
  intro t0 ht0 eps heps
  rcases hf t0 ht0 eps heps with ⟨delta, hdelta, hcont⟩
  refine ⟨delta, hdelta, fun t ht hdt => ?_⟩
  have hdiff : qSMul qHalf (1 + f t) - qSMul qHalf (1 + f t0) = qSMul qHalf (f t - f t0) := by
    rw [← qSMul_sub_pos qHalf_pos']
    congr 1
    show (1 + f t) + -(1 + f t0) = f t + -(f t0)
    rw [r_neg_add]
    calc (1 + f t) + (-1 + -(f t0)) = (1 + -1) + (f t + -(f t0)) := by
          rw [r_add_assoc, ← r_add_assoc (f t) (-1), r_add_comm (f t) (-1), r_add_assoc (-1), ← r_add_assoc]
      _ = 0 + (f t + -(f t0)) := by rw [r_add_neg]
      _ = f t + -(f t0) := r_zero_add _
  rw [hdiff]
  have hf_lt := hcont t ht hdt
  rw [rAbs_lt_iff] at hf_lt ⊢
  constructor
  · have h1 := qSMul_strictMono_pos qHalf_pos' hf_lt.1
    rw [qSMul_neg_pos qHalf_pos'] at h1
    have h2 : -eps ≤ -(qSMul qHalf eps) := r_neg_le_neg (qSMul_le_self_of_le_one qHalf_pos' qHalf_lt_one.1 (r_le_of_lt heps))
    exact r_lt_of_le_of_lt h2 h1
  · have h1 := qSMul_strictMono_pos qHalf_pos' hf_lt.2
    exact r_lt_of_lt_of_le h1 (qSMul_le_self_of_le_one qHalf_pos' qHalf_lt_one.1 (r_le_of_lt heps))

noncomputable def threePtFM (n : Nat) : FuzzyMetricSpace where
  Carrier := Option Bool
  M := threePtM n
  pos x y t _ := by
    have h01 : (0 : R) < 1 := r_ofQ_lt_iff.mpr q_zero_lt_one
    cases x <;> cases y
    · simp [threePtM, h01]
    · simp [threePtM, qSMul_half_one_add_pos (fnVal_pos n t)]
    · simp [threePtM, qSMul_half_one_add_pos (fnVal_pos n t)]
    · rename_i a b; cases a <;> cases b <;> simp [threePtM, h01, fnVal_pos]
  le_one x y t _ := by
    cases x <;> cases y
    · simp [threePtM, r_le_refl]
    · simp [threePtM, r_le_of_lt (qSMul_half_one_add_lt_one (fnVal_lt_one n t))]
    · simp [threePtM, r_le_of_lt (qSMul_half_one_add_lt_one (fnVal_lt_one n t))]
    · rename_i a b; cases a <;> cases b <;> simp [threePtM, r_le_refl, r_le_of_lt (fnVal_lt_one n t)]
  eq_one_iff x y t _ := by
    have hlt_mid : qSMul qHalf (1 + fnVal n t) < 1 := qSMul_half_one_add_lt_one (fnVal_lt_one n t)
    have hlt_fn : fnVal n t < 1 := fnVal_lt_one n t
    cases x <;> cases y
    · simp [threePtM]
    · simp only [threePtM, reduceCtorEq, ↓reduceIte]
      exact ⟨fun h => absurd (h ▸ hlt_mid) (r_not_lt_self _), fun h => False.elim h⟩
    · simp only [threePtM, reduceCtorEq, ↓reduceIte]
      exact ⟨fun h => absurd (h ▸ hlt_mid) (r_not_lt_self _), fun h => False.elim h⟩
    · rename_i a b; cases a <;> cases b <;> simp only [threePtM, Option.some.injEq, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
      · exact ⟨fun h => absurd (h ▸ hlt_fn) (r_not_lt_self _), fun h => False.elim h⟩
      · exact ⟨fun h => absurd (h ▸ hlt_fn) (r_not_lt_self _), fun h => False.elim h⟩
  symm x y t _ := by
    cases x <;> cases y <;> try (rename_i a; cases a)
    all_goals try (rename_i b; cases b)
    all_goals simp [threePtM]
  tri x y z t s ht hs := by
    have hts : t ≤ t + s := by
      have := r_add_le_add_right (r_le_of_lt hs) t; rw [r_zero_add, r_add_comm] at this; exact this
    have hst : s ≤ t + s := by
      have := r_add_le_add_right (r_le_of_lt ht) s; rw [r_zero_add] at this; exact this
    have h1_nn : (0 : R) ≤ (1 : R) := r_le_of_lt (r_ofQ_lt_iff.mpr q_zero_lt_one)
    have hfn_nn : ∀ u, (0 : R) ≤ fnVal n u := fun u => r_le_of_lt (fnVal_pos n u)
    have hfn_le1 : ∀ u, fnVal n u ≤ 1 := fun u => r_le_of_lt (fnVal_lt_one n u)
    have hmid_nn : ∀ u, (0 : R) ≤ qSMul qHalf (1 + fnVal n u) := fun u => r_le_of_lt (qSMul_half_one_add_pos (fnVal_pos n u))
    have hmid_le1 : ∀ u, qSMul qHalf (1 + fnVal n u) ≤ 1 := fun u => r_le_of_lt (qSMul_half_one_add_lt_one (fnVal_lt_one n u))
    have htri1 : qSMul qHalf (1 + fnVal n t) + qSMul qHalf (1 + fnVal n s) - 1 ≤ fnVal n (t + s) := by
      rw [← qSMul_add_pos qHalf_pos']
      have hsum : (1 + fnVal n t) + (1 + fnVal n s) ≤ (1 + fnVal n (t + s)) + (1 + fnVal n (t + s)) :=
        r_add_le_add (r_add_le_add (r_le_refl 1) (fnVal_nondec n hts))
                     (r_add_le_add (r_le_refl 1) (fnVal_nondec n hst))
      have hm := qSMul_mono_pos qHalf_pos' hsum
      have hrhs : qSMul qHalf ((1 + fnVal n (t + s)) + (1 + fnVal n (t + s))) = 1 + fnVal n (t + s) := by
        rw [qSMul_add_pos qHalf_pos', qSMul_half_add_self]
      rw [hrhs] at hm
      rw [r_sub_le_iff, r_add_comm (fnVal n (t + s)) 1]; exact hm
    have htri2 : fnVal n t + qSMul qHalf (1 + fnVal n s) - 1 ≤ qSMul qHalf (1 + fnVal n (t + s)) := by
      have h1 : fnVal n t + qSMul qHalf (1 + fnVal n s) - 1 ≤ 1 + qSMul qHalf (1 + fnVal n (t + s)) - 1 :=
        r_add_le_add_right (r_add_le_add (hfn_le1 t) (qSMul_mono_pos qHalf_pos' (r_add_le_add (r_le_refl 1) (fnVal_nondec n hst)))) (-1)
      have e : 1 + qSMul qHalf (1 + fnVal n (t + s)) - 1 = qSMul qHalf (1 + fnVal n (t + s)) := by
        show (1 + qSMul qHalf (1 + fnVal n (t + s))) + -1 = _
        rw [r_add_comm 1, r_add_assoc, r_add_neg, r_add_zero]
      rw [e] at h1; exact h1
    have htri3 : qSMul qHalf (1 + fnVal n t) + fnVal n s - 1 ≤ qSMul qHalf (1 + fnVal n (t + s)) := by
      have h1 : qSMul qHalf (1 + fnVal n t) + fnVal n s - 1 ≤ qSMul qHalf (1 + fnVal n (t + s)) + 1 - 1 :=
        r_add_le_add_right (r_add_le_add (qSMul_mono_pos qHalf_pos' (r_add_le_add (r_le_refl 1) (fnVal_nondec n hts))) (hfn_le1 s)) (-1)
      have e : qSMul qHalf (1 + fnVal n (t + s)) + 1 - 1 = qSMul qHalf (1 + fnVal n (t + s)) := by
        show (qSMul qHalf (1 + fnVal n (t + s)) + 1) + -1 = _
        rw [r_add_assoc, r_add_neg, r_add_zero]
      rw [e] at h1; exact h1
    cases x <;> cases y <;> cases z
    all_goals try (rename_i a; cases a)
    all_goals try (rename_i b; cases b)
    all_goals try (rename_i c; cases c)
    all_goals simp only [threePtM, ↓reduceIte, Option.some.injEq, Bool.false_eq_true, Bool.true_eq_false]
    all_goals first
      | (rw [luk_one_right _ (by first | exact h1_nn | exact hfn_nn _ | exact hmid_nn _)]; first | exact r_le_refl _ | exact fnVal_nondec _ hts | exact qSMul_mono_pos qHalf_pos' (r_add_le_add (r_le_refl 1) (fnVal_nondec n hts)))
      | (rw [luk_comm, luk_one_right _ (by first | exact h1_nn | exact hfn_nn _ | exact hmid_nn _)]; first | exact r_le_refl _ | exact fnVal_nondec _ hst | exact qSMul_mono_pos qHalf_pos' (r_add_le_add (r_le_refl 1) (fnVal_nondec n hst)))
      | (apply rMax_le _ h1_nn; rw [r_sub_le_iff]; exact r_add_le_add (by first | exact hfn_le1 _ | exact hmid_le1 _) (by first | exact hfn_le1 _ | exact hmid_le1 _))
      | (apply rMax_le htri1 (hfn_nn _))
      | (apply rMax_le htri2 (hmid_nn _))
      | (apply rMax_le htri3 (hmid_nn _))
  cont x y := by
    cases x <;> cases y
    · unfold threePtM; simp; exact continuousPos_const 1
    · unfold threePtM; simp; exact qSMul_half_cont (fnVal_cont n)
    · unfold threePtM; simp; exact qSMul_half_cont (fnVal_cont n)
    · rename_i a b; cases a <;> cases b <;> (unfold threePtM; simp; first | exact continuousPos_const 1 | exact fnVal_cont n)

-- Lower bound at t = 1: M_GP (X_seq n) onePtMM 1 ≥ 1 - 1 / (2*(n+2))
theorem M_GP_X_seq_onePt_ge (n : Nat) :
    1 - rOfQ (qInvNat (2 * (n + 2)) (by omega)) ≤ M_GP (X_seq n) onePtMM 1 := by
  let Z := threePtFM n
  let F1 : Bool → Option Bool := some
  let F2 : Unit → Option Bool := fun _ => none
  have h1 : IsIsometricEmbedding (X_seq n).space Z F1 := by
    intro x y s _; cases x <;> cases y <;> simp [X_seq, twoPtFM, Z, threePtFM, threePtM, F1]
  have h2 : IsIsometricEmbedding onePtMM.space Z F2 := by
    intro x y s _; cases x; cases y; simp [onePtMM, onePtFM, Z, threePtFM, threePtM, F2]
  have hmid_val : qSMul qHalf (1 + fnVal n 1) = 1 - rOfQ (qInvNat (2 * (n + 2)) (by omega)) := by
    rw [fnVal_at_one]
    change qSMul qHalf (rOfQ 1 + rOfQ (qTop n)) = rOfQ 1 - rOfQ (qInvNat (2 * (n + 2)) (by omega))
    rw [← r_ofQ_add, qSMul_ofQ_pos qHalf_pos', ← r_ofQ_sub]
    apply congrArg rOfQ
    rw [qTop_eq n]
    have h2 : (1 : Q) + (1 - qInvNat (n + 2) (by omega)) = 2 - qInvNat (n + 2) (by omega) := by
      show 1 + (1 + -(qInvNat (n + 2) _)) = 2 + -(qInvNat (n + 2) _)
      rw [← q_add_assoc]
      have : (1 : Q) + 1 = 2 := by apply qSound; unfold rawEq rawAdd; simp
      rw [this]
    rw [h2]
    show qHalf * (2 + -(qInvNat (n + 2) _)) = 1 + -(qInvNat (2 * (n + 2)) _)
    rw [q_mul_add, q_mul_neg]
    have h1 : qHalf * 2 = 1 := by apply qSound; unfold rawEq rawMul; simp
    have h3 : qHalf * qInvNat (n + 2) (by omega) = qInvNat (2 * (n + 2)) (by omega) := by
      apply qSound; unfold rawEq rawMul; simp
    rw [h1, h3]
  -- Wait: let's check: qHalf * (1 + (n+1)/(n+2)) = (2n+3)/(2(n+2)) = 1 - 1/(2(n+2))!
  -- Now prove M_P ≥ 1 - 1/(2(n+2))
  have hq_pos : (0 : Q) < qInvNat (2 * (n + 2)) (by omega) := by
    change mkQ' ⟨0, 1, Nat.zero_lt_one⟩ < mkQ' ⟨1, 2 * (n + 2), by omega⟩; rw [q_lt_iff_rawLt]; simp
  have hq_lt1 : qInvNat (2 * (n + 2)) (by omega) < 1 := by
    change mkQ' ⟨1, 2 * (n + 2), by omega⟩ < mkQ' ⟨1, 1, Nat.zero_lt_one⟩; rw [q_lt_iff_rawLt]; simp; omega
  have hmp : 1 - rOfQ (qInvNat (2 * (n + 2)) (by omega)) ≤
      M_P Z (pushforward h1 (X_seq n).mu) (pushforward h2 onePtMM.mu) 1 := by
    unfold M_P
    have hinf_le : rInf (prokhorovSet Z (pushforward h1 (X_seq n).mu) (pushforward h2 onePtMM.mu) 1)
        (prokhorovSet_nonempty _ _ _ _) (prokhorovSet_bddBelow _ _ _ _) ≤
        rOfQ (qInvNat (2 * (n + 2)) (by omega)) := by
      rcases r_lt_or_ge (rOfQ (qInvNat (2 * (n + 2)) (by omega)))
          (rInf (prokhorovSet Z (pushforward h1 (X_seq n).mu) (pushforward h2 onePtMM.mu) 1)
            (prokhorovSet_nonempty _ _ _ _) (prokhorovSet_bddBelow _ _ _ _)) with hlt | hge
      · exfalso
        have hprok_of : ∀ rq : Q, rOfQ (qInvNat (2 * (n + 2)) (by omega)) < rOfQ rq → rOfQ rq < 1 →
            prokhorovHolds Z (pushforward h1 (X_seq n).mu) (pushforward h2 onePtMM.mu) (rOfQ rq) 1 := by
          intro rq hr1 hr2
          have hr_pos : (0 : R) < rOfQ rq := r_lt_trans (r_ofQ_lt_iff.mpr hq_pos) hr1
          refine ⟨hr_pos, hr2, fun A _ => ?_⟩
          have h1mr : 1 - rOfQ rq < qSMul qHalf (1 + fnVal n 1) := by
            rw [hmid_val]
            have s := r_add_lt_add_right (r_neg_lt_neg hr1) 1
            rw [r_add_comm (-(rOfQ rq)) 1, r_add_comm (-(rOfQ (qInvNat _ _))) 1] at s; exact s
          have hr0 : (0 : R) ≤ rOfQ rq := r_le_of_lt hr_pos
          constructor
          · by_cases hA : A (some false) ∨ A (some true)
            · have hnone : enlarge Z A (rOfQ rq) 1 none := by
                rcases hA with hf | ht
                · exact ⟨some false, hf, by simpa [Z, threePtFM, threePtM] using h1mr⟩
                · exact ⟨some true, ht, by simpa [Z, threePtFM, threePtM] using h1mr⟩
              have hval1 : (pushforward h2 onePtMM.mu).val (enlarge Z A (rOfQ rq) 1) = 1 := by
                change (if enlarge Z A (rOfQ rq) 1 none then 1 else 0) = 1; simp [hnone]
              have hle1 : (pushforward h1 (X_seq n).mu).val A ≤ 1 := by
                have h0 : (0 : R) ≤ rOfQ qHalf := r_le_of_lt (r_ofQ_lt_iff.mpr qHalf_pos')
                change (if A (some false) then rOfQ qHalf else 0) + (if A (some true) then rOfQ qHalf else 0) ≤ 1
                have s1 : (if A (some false) then rOfQ qHalf else 0) ≤ rOfQ qHalf := by
                  by_cases h : A (some false) <;> simp [h, h0, r_le_refl]
                have s2 : (if A (some true) then rOfQ qHalf else 0) ≤ rOfQ qHalf := by
                  by_cases h : A (some true) <;> simp [h, h0, r_le_refl]
                have := r_add_le_add s1 s2; rw [← r_ofQ_add, qHalf_add_qHalf] at this; exact this
              rw [hval1]
              have s := r_add_le_add_right hr0 1; rw [r_zero_add, r_add_comm] at s
              exact r_le_trans hle1 s
            · have hf : ¬ A (some false) := fun h => hA (Or.inl h)
              have ht : ¬ A (some true) := fun h => hA (Or.inr h)
              have hval0 : (pushforward h1 (X_seq n).mu).val A = 0 := by
                change (if A (some false) then rOfQ qHalf else 0) + (if A (some true) then rOfQ qHalf else 0) = 0
                simp [hf, ht, r_zero_add]
              rw [hval0]
              have hnn := (pushforward h2 onePtMM.mu).nonneg (enlarge Z A (rOfQ rq) 1)
              have s := r_add_le_add hnn hr0
              rw [r_zero_add] at s; exact s
          · by_cases hA : A none
            · have hf : enlarge Z A (rOfQ rq) 1 (some false) :=
                ⟨none, hA, by simpa [Z, threePtFM, threePtM] using h1mr⟩
              have ht : enlarge Z A (rOfQ rq) 1 (some true) :=
                ⟨none, hA, by simpa [Z, threePtFM, threePtM] using h1mr⟩
              have hval1 : (pushforward h1 (X_seq n).mu).val (enlarge Z A (rOfQ rq) 1) = 1 := by
                change (if enlarge Z A (rOfQ rq) 1 (some false) then rOfQ qHalf else 0) +
                       (if enlarge Z A (rOfQ rq) 1 (some true) then rOfQ qHalf else 0) = 1
                simp [hf, ht, ← r_ofQ_add, qHalf_add_qHalf]; rfl
              have hle1 : (pushforward h2 onePtMM.mu).val A ≤ 1 := by
                change (if A none then 1 else 0) ≤ 1; simp [hA, r_le_refl]
              rw [hval1]
              have s := r_add_le_add_right hr0 1; rw [r_zero_add, r_add_comm] at s
              exact r_le_trans hle1 s
            · have hval0 : (pushforward h2 onePtMM.mu).val A = 0 := by
                change (if A none then 1 else 0) = 0; simp [hA]
              rw [hval0]
              have hnn := (pushforward h1 (X_seq n).mu).nonneg (enlarge Z A (rOfQ rq) 1)
              have s := r_add_le_add hnn hr0
              rw [r_zero_add] at s; exact s
        rcases r_lt_or_ge (rInf (prokhorovSet Z (pushforward h1 (X_seq n).mu) (pushforward h2 onePtMM.mu) 1)
            (prokhorovSet_nonempty _ _ _ _) (prokhorovSet_bddBelow _ _ _ _)) 1 with hinf1 | h1inf
        · rcases r_exists_rat_between hlt with ⟨rq, hr1, hr2⟩
          exact r_not_lt_self _ (r_lt_of_le_of_lt (rInf_le (Or.inr (hprok_of rq hr1 (r_lt_trans hr2 hinf1)))) hr2)
        · rcases r_exists_rat_between (r_ofQ_lt_iff.mpr hq_lt1) with ⟨rq, hr1, hr2⟩
          exact r_not_lt_self 1 (r_lt_of_le_of_lt h1inf (r_lt_of_le_of_lt (rInf_le (Or.inr (hprok_of rq hr1 hr2))) hr2))
      · exact hge
    have s := r_add_le_add_right (r_neg_le_neg hinf_le) 1
    rw [r_add_comm (-(rOfQ (qInvNat _ _))) 1, r_add_comm (-(rInf _ _ _)) 1] at s; exact s
  exact r_le_trans hmp (@le_M_GP_of_embedding (X_seq n) onePtMM 1 Z F1 F2 h1 h2)

-- Upper bound at t = 1/4: M_GP (X_seq n) onePtMM (1/4) ≤ 3/4
theorem M_GP_X_seq_onePt_le (n : Nat) :
    M_GP (X_seq n) onePtMM (rOfQ qQuarter) ≤ rOfQ qThreeQuarters := by
  have h34_nn : (0 : R) ≤ rOfQ qThreeQuarters := by
    apply r_ofQ_le_iff.mpr; change rawLe ⟨0, 1, Nat.zero_lt_one⟩ ⟨3, 4, by omega⟩; unfold rawLe; simp
  apply M_GP_le_of_all h34_nn
  intro Z F1 F2 h1 h2
  have hq1 : rOfQ qQuarter ≤ 1 := r_ofQ_le_iff.mpr (q_lt_trans (by
    change mkQ' ⟨1, 4, by omega⟩ < mkQ' ⟨1, 2, by omega⟩; rw [q_lt_iff_rawLt]; simp) qHalf_lt_one).1
  have h1_sub : 1 - rOfQ qQuarter = rOfQ qThreeQuarters := by
    change rOfQ 1 - rOfQ qQuarter = rOfQ qThreeQuarters
    rw [← r_ofQ_sub, qOne_sub_qQuarter]
  rw [← h1_sub]
  apply M_P_le_of_lower hq1
  intro r hprok
  rcases r_lt_or_ge r (rOfQ qQuarter) with hr_lt | hr_ge
  · exfalso
    -- Apply Prokhorov to A = {F1 false} and A = {F1 true} (both Borel by singleton_isBorel!)
    have ha_bor := singleton_isBorel Z (F1 false)
    have hb_bor := singleton_isBorel Z (F1 true)
    have hfa_ne_fb : F1 false ≠ F1 true := by
      intro heq
      have hpos1 : (0 : R) < 1 := r_ofQ_lt_iff.mpr q_zero_lt_one
      have hm := h1 false true 1 hpos1
      rw [heq, fm_self Z _ hpos1] at hm
      have hfn1 : (X_seq n).space.M false true 1 = fnVal n 1 := by
        change (if false = true then 1 else fnVal n 1) = fnVal n 1; simp
      rw [hfn1] at hm
      have hlt1 := fnVal_lt_one n 1
      rw [← hm] at hlt1
      exact r_not_lt_self 1 hlt1
    have hmu_a : (pushforward h1 (X_seq n).mu).val (fun z => z = F1 false) = rOfQ qHalf := by
      change (if F1 false = F1 false then rOfQ qHalf else 0) +
             (if F1 true = F1 false then rOfQ qHalf else 0) = rOfQ qHalf
      have hne : F1 true ≠ F1 false := fun h => hfa_ne_fb h.symm
      simp [hne, r_add_zero]
    have hmu_b : (pushforward h1 (X_seq n).mu).val (fun z => z = F1 true) = rOfQ qHalf := by
      change (if F1 false = F1 true then rOfQ qHalf else 0) +
             (if F1 true = F1 true then rOfQ qHalf else 0) = rOfQ qHalf
      simp [hfa_ne_fb, r_zero_add]
    have ha_in : enlarge Z (fun z => z = F1 false) r (rOfQ qQuarter) (F2 ()) := by
      have hle := (hprok.2.2 _ ha_bor).1
      rw [hmu_a] at hle
      exact Classical.byContradiction fun hnot => by
        have hnu0 : (pushforward h2 onePtMM.mu).val (enlarge Z (fun z => z = F1 false) r (rOfQ qQuarter)) = 0 := by
          change (if enlarge Z (fun z => z = F1 false) r (rOfQ qQuarter) (F2 ()) then 1 else 0) = 0
          simp [hnot]
        rw [hnu0, r_zero_add] at hle
        have hqlt : rOfQ qQuarter < rOfQ qHalf := r_ofQ_lt_iff.mpr (by
          change mkQ' ⟨1, 4, by omega⟩ < mkQ' ⟨1, 2, by omega⟩; rw [q_lt_iff_rawLt]; simp)
        exact r_not_lt_self _ (r_lt_of_le_of_lt hle (r_lt_trans hr_lt hqlt))
    have hb_in : enlarge Z (fun z => z = F1 true) r (rOfQ qQuarter) (F2 ()) := by
      have hle := (hprok.2.2 _ hb_bor).1
      rw [hmu_b] at hle
      exact Classical.byContradiction fun hnot => by
        have hnu0 : (pushforward h2 onePtMM.mu).val (enlarge Z (fun z => z = F1 true) r (rOfQ qQuarter)) = 0 := by
          change (if enlarge Z (fun z => z = F1 true) r (rOfQ qQuarter) (F2 ()) then 1 else 0) = 0
          simp [hnot]
        rw [hnu0, r_zero_add] at hle
        have hqlt : rOfQ qQuarter < rOfQ qHalf := r_ofQ_lt_iff.mpr (by
          change mkQ' ⟨1, 4, by omega⟩ < mkQ' ⟨1, 2, by omega⟩; rw [q_lt_iff_rawLt]; simp)
        exact r_not_lt_self _ (r_lt_of_le_of_lt hle (r_lt_trans hr_lt hqlt))
    rcases ha_in with ⟨xa, rfl, hMa⟩
    rcases hb_in with ⟨xb, rfl, hMb⟩
    have hqpos : (0 : R) < rOfQ qQuarter := r_ofQ_lt_iff.mpr qQuarter_pos
    have hMb_sym : 1 - r < Z.M (F2 ()) (F1 true) (rOfQ qQuarter) := by
      rw [Z.symm (F2 ()) (F1 true) _ hqpos]; exact hMb
    have htri := Z.tri (F1 false) (F2 ()) (F1 true) (rOfQ qQuarter) (rOfQ qQuarter) hqpos hqpos
    rw [← r_ofQ_add, qQuarter_add_qQuarter, h1 false true (rOfQ qHalf) (r_ofQ_lt_iff.mpr qHalf_pos')] at htri
    have hfn_half : (X_seq n).space.M false true (rOfQ qHalf) = rOfQ qHalf := by
      change (if false = true then 1 else fnVal n (rOfQ qHalf)) = rOfQ qHalf
      simp [fnVal_at_half]
    rw [hfn_half] at htri
    -- (1 - r) + (1 - r) - 1 < Z.M(a, c, 1/4) + Z.M(c, b, 1/4) - 1 <= luk <= 1/2
    have hsum_lt : (1 - r) + (1 - r) - 1 < Z.M (F1 false) (F2 ()) (rOfQ qQuarter) + Z.M (F2 ()) (F1 true) (rOfQ qQuarter) - 1 :=
      r_add_lt_add_right (r_add_lt_add hMa hMb_sym) (-1)
    have hchain : (1 - r) + (1 - r) - 1 < rOfQ qHalf :=
      r_lt_of_lt_of_le hsum_lt (r_le_trans le_luk_of_sub htri)
    -- Meanwhile r < 1/4 implies 1/2 < 1 - 2r = (1 - r) + (1 - r) - 1
    have h2r_lt : r + r < rOfQ qHalf := by
      rw [← qQuarter_add_qQuarter, r_ofQ_add]; exact r_add_lt_add hr_lt hr_lt
    have hhalf_lt : rOfQ qHalf < (1 - r) + (1 - r) - 1 := by
      have e : (1 - r) + (1 - r) - 1 = 1 - (r + r) := by
        show ((1 + -r) + (1 + -r)) + -1 = 1 + -(r + r)
        rw [r_neg_add]
        calc ((1 + -r) + (1 + -r)) + -1
            = (1 + -r) + ((1 + -r) + -1) := r_add_assoc _ _ _
          _ = (1 + -r) + (-r + (1 + -1)) := by congr 1; rw [r_add_comm 1 (-r), r_add_assoc]
          _ = (1 + -r) + -r := by rw [r_add_neg, r_add_zero]
          _ = 1 + (-r + -r) := r_add_assoc _ _ _
      rw [e]
      have s := r_add_lt_add_right (r_neg_lt_neg h2r_lt) 1
      rw [r_add_comm (-(r + r)) 1, r_add_comm (-(rOfQ qHalf)) 1] at s
      have e2 : 1 + -(rOfQ qHalf) = rOfQ qHalf := by
        change rOfQ 1 - rOfQ qHalf = rOfQ qHalf
        rw [← r_ofQ_sub]; apply congrArg rOfQ; apply qSound; unfold rawEq rawAdd rawNeg; simp
      rw [e2] at s; exact s
    exact r_not_lt_self _ (r_lt_trans hhalf_lt hchain)
  · exact hr_ge

-- MAIN THEOREM PART B: CFMM IS NOT COMPLETABLE
theorem cfmm_not_completable : ¬ IsCompletableCFMM := by
  rintro ⟨W, ι, hcomp, hiso⟩
  -- Step 1: (ι (X_seq n)) is Cauchy in W
  have hcauchy : IsCauchyIn W (fun n => ι (X_seq n)) := by
    intro eps t heps _ ht
    rcases r_exists_rat_between heps with ⟨eq, heq_pos, heq_lt⟩
    have heq_qpos : (0 : Q) < eq := r_ofQ_lt_iff.mp heq_pos
    rcases q_archimedean (qInv eq) with ⟨N, hN⟩
    refine ⟨N, fun n m hn hm => ?_⟩
    by_cases hnm : n = m
    · subst hnm
      rw [fm_self W _ ht]
      have h1 : (0 : R) < eps := heps
      have s := r_add_lt_add_right (r_neg_lt_neg h1) 1
      have h0 : -(0 : R) = 0 := by
        change -(rOfQ 0) = rOfQ 0; rw [← r_ofQ_neg]
        apply rExt; intro q; change q < -0 ↔ q < 0
        have : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
        rw [this]
      rw [h0, r_zero_add, r_add_comm (-eps) 1] at s; exact s
    · have hdelta_lt : ∀ a b : Nat, N ≤ a → a < b → rOfQ (qDelta a b) < eps := by
        intro a b ha hab
        have h1 : qDelta a b < qInvNat (a + 2) (by omega) := by
          unfold qDelta
          have hpos : (0 : Q) < qInvNat (b + 2) (by omega) := by
            change mkQ' ⟨0, 1, Nat.zero_lt_one⟩ < mkQ' ⟨1, b + 2, by omega⟩; rw [q_lt_iff_rawLt]; simp
          have s := q_add_lt_add_right (q_neg_lt_neg hpos) (qInvNat (a + 2) (by omega))
          have h0 : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
          rw [h0, q_zero_add, q_add_comm _ (qInvNat (a + 2) _)] at s; exact s
        have h2 : qInvNat (a + 2) (by omega) < eq := by
          have haN : qOfNat N < qOfNat (a + 2) := by
            change mkQ' ⟨(N : Int), 1, Nat.zero_lt_one⟩ < mkQ' ⟨((a + 2 : Nat) : Int), 1, Nat.zero_lt_one⟩
            rw [q_lt_iff_rawLt]; simp; omega
          have hinv_lt : qInv eq < qOfNat (a + 2) := q_lt_trans hN haN
          have hm1 := q_mul_lt_mul_of_pos_right hinv_lt heq_qpos
          have hene : eq ≠ 0 := fun h0 => heq_qpos.2 h0.symm
          rw [q_inv_mul eq hene] at hm1
          have ha2_pos : (0 : Q) < qOfNat (a + 2) := q_nat_pos (by omega)
          have hm2 := q_div_lt_div_of_pos hm1 ha2_pos
          have eL : (1 : Q) / qOfNat (a + 2) = qInvNat (a + 2) (by omega) := by
            show (1 : Q) * qInv (qOfNat (a + 2)) = qInvNat (a + 2) (by omega)
            rw [q_one_mul]
            change rawInv ⟨((a + 2 : Nat) : Int), 1, Nat.zero_lt_one⟩ = _
            unfold rawInv
            have hp : (0 : Int) < ((a + 2 : Nat) : Int) := by omega
            simp only [hp, ↓reduceDIte, mkQ, qInvNat]
            apply qSound; unfold rawEq; simp; omega
          have eR : (qOfNat (a + 2) * eq) / qOfNat (a + 2) = eq := by
            show (qOfNat (a + 2) * eq) * qInv (qOfNat (a + 2)) = eq
            rw [q_mul_comm (qOfNat (a + 2)) eq, q_mul_assoc, q_mul_inv _ (fun h0 => ha2_pos.2 h0.symm), q_mul_one]
          rw [eL, eR] at hm2; exact hm2
        exact r_lt_trans (r_ofQ_lt_iff.mpr (q_lt_trans h1 h2)) heq_lt
      rcases Nat.lt_or_gt_of_ne hnm with hlt | hgt
      · rw [hiso (X_seq n) (X_seq m) t ht]
        have hge := M_GP_X_seq_ge hlt ht
        have hlt_eps := hdelta_lt n m hn hlt
        have s := r_add_lt_add_right (r_neg_lt_neg hlt_eps) 1
        rw [r_add_comm (-eps) 1, r_add_comm (-(rOfQ (qDelta n m))) 1] at s
        exact r_lt_of_lt_of_le s hge
      · rw [W.symm _ _ t ht, hiso (X_seq m) (X_seq n) t ht]
        have hge := M_GP_X_seq_ge hgt ht
        have hlt_eps := hdelta_lt m n hm hgt
        have s := r_add_lt_add_right (r_neg_lt_neg hlt_eps) 1
        rw [r_add_comm (-eps) 1, r_add_comm (-(rOfQ (qDelta m n))) 1] at s
        exact r_lt_of_lt_of_le s hge
  -- Step 2: By completeness of W, ι (X_seq n) → lim ∈ W
  rcases hcomp (fun n => ι (X_seq n)) hcauchy with ⟨lim, hconv⟩
  -- Step 3: Show W.M lim (ι onePtMM) 2 = 1
  have h1_pos : (0 : R) < 1 := r_ofQ_lt_iff.mpr q_zero_lt_one
  have h2_pos : (0 : R) < 2 := r_ofQ_lt_iff.mpr q_zero_lt_two
  have h2_eq : (2 : R) = 1 + 1 := by
    change rOfQ 2 = rOfQ 1 + rOfQ 1; rw [← r_ofQ_add]
    apply congrArg rOfQ; apply qSound; unfold rawEq rawAdd; simp
  have hlim_eq_Y : lim = ι onePtMM := by
    apply (W.eq_one_iff lim (ι onePtMM) 2 h2_pos).mp
    apply r_le_antisymm (W.le_one lim (ι onePtMM) 2 h2_pos)
    rcases r_lt_or_ge (W.M lim (ι onePtMM) 2) 1 with hlt | hge
    · exfalso
      have hgap : (0 : R) < 1 - W.M lim (ι onePtMM) 2 := r_sub_pos_iff.mpr hlt
      rcases r_exists_rat_between hgap with ⟨gq, hgq_pos, hgq_lt⟩
      have hgq_qpos : (0 : Q) < gq := r_ofQ_lt_iff.mp hgq_pos
      have heps_qpos : (0 : Q) < gq / 2 := q_mul_pos hgq_qpos q_half_pos
      have heps_lt1 : rOfQ (gq / 2) < 1 := by
        have hle1 : 1 - W.M lim (ι onePtMM) 2 < 1 := by
          have hp := W.pos lim (ι onePtMM) 2 h2_pos
          have s := r_add_lt_add_right (r_neg_lt_neg hp) 1
          have h0 : -(0 : R) = 0 := by
            change -(rOfQ 0) = rOfQ 0; rw [← r_ofQ_neg]
            apply rExt; intro q; change q < -0 ↔ q < 0
            have : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
            rw [this]
          rw [h0, r_zero_add, r_add_comm _ 1] at s; exact s
        have hm : gq / 2 < gq := by
          have := (q_mid_between hgq_qpos).2; rw [q_zero_add] at this; exact this
        exact r_lt_trans (r_ofQ_lt_iff.mpr hm) (r_lt_trans hgq_lt hle1)
      rcases hconv (rOfQ (gq / 2)) 1 (r_ofQ_lt_iff.mpr heps_qpos) heps_lt1 h1_pos with ⟨N1, hN1⟩
      rcases q_archimedean (qInv (gq / 2)) with ⟨N2, hN2⟩
      let n := max N1 N2
      have hn1 : N1 ≤ n := Nat.le_max_left _ _
      have hn2 : N2 ≤ n := Nat.le_max_right _ _
      have hconv_n : 1 - rOfQ (gq / 2) < W.M lim (ι (X_seq n)) 1 := by
        rw [W.symm lim (ι (X_seq n)) 1 h1_pos]; exact hN1 n hn1
      have hinv_lt : rOfQ (qInvNat (2 * (n + 2)) (by omega)) < rOfQ (gq / 2) := by
        apply r_ofQ_lt_iff.mpr
        have haN : qOfNat N2 < qOfNat (2 * (n + 2)) := by
          change mkQ' ⟨(N2 : Int), 1, Nat.zero_lt_one⟩ < mkQ' ⟨((2 * (n + 2) : Nat) : Int), 1, Nat.zero_lt_one⟩
          rw [q_lt_iff_rawLt]; simp; omega
        have hm1 := q_mul_lt_mul_of_pos_right (q_lt_trans hN2 haN) heps_qpos
        rw [q_inv_mul _ (fun h0 => heps_qpos.2 h0.symm)] at hm1
        have h2n_pos : (0 : Q) < qOfNat (2 * (n + 2)) := q_nat_pos (by omega)
        have hm2 := q_div_lt_div_of_pos hm1 h2n_pos
        have eL : (1 : Q) / qOfNat (2 * (n + 2)) = qInvNat (2 * (n + 2)) (by omega) := by
          show (1 : Q) * qInv (qOfNat (2 * (n + 2))) = qInvNat (2 * (n + 2)) (by omega)
          rw [q_one_mul]
          change rawInv ⟨((2 * (n + 2) : Nat) : Int), 1, Nat.zero_lt_one⟩ = _
          unfold rawInv
          have hp : (0 : Int) < ((2 * (n + 2) : Nat) : Int) := by omega
          simp only [hp, ↓reduceDIte, mkQ, qInvNat]
          apply qSound; unfold rawEq; simp; omega
        have eR : (qOfNat (2 * (n + 2)) * (gq / 2)) / qOfNat (2 * (n + 2)) = gq / 2 := by
          show (qOfNat (2 * (n + 2)) * (gq / 2)) * qInv (qOfNat (2 * (n + 2))) = gq / 2
          rw [q_mul_comm (qOfNat _), q_mul_assoc, q_mul_inv _ (fun h0 => h2n_pos.2 h0.symm), q_mul_one]
        rw [eL, eR] at hm2; exact hm2
      have hXY_n : 1 - rOfQ (gq / 2) < W.M (ι (X_seq n)) (ι onePtMM) 1 := by
        rw [hiso (X_seq n) onePtMM 1 h1_pos]
        have s := r_add_lt_add_right (r_neg_lt_neg hinv_lt) 1
        rw [r_add_comm (-(rOfQ (gq / 2))) 1, r_add_comm (-(rOfQ (qInvNat _ _))) 1] at s
        exact r_lt_of_lt_of_le s (M_GP_X_seq_onePt_ge n)
      have htri := W.tri lim (ι (X_seq n)) (ι onePtMM) 1 1 h1_pos h1_pos
      rw [← h2_eq] at htri
      have hsum : (1 - rOfQ (gq / 2)) + (1 - rOfQ (gq / 2)) - 1 < W.M lim (ι onePtMM) 2 :=
        r_lt_of_lt_of_le (r_add_lt_add_right (r_add_lt_add hconv_n hXY_n) (-1)) (r_le_trans le_luk_of_sub htri)
      have heq_gq : (1 - rOfQ (gq / 2)) + (1 - rOfQ (gq / 2)) - 1 = 1 - rOfQ gq := by
        have h2g : rOfQ (gq / 2) + rOfQ (gq / 2) = rOfQ gq := by
          rw [← r_ofQ_add]; apply congrArg rOfQ
          have h2 : (2 : Q) = 1 + 1 := by apply qSound; unfold rawEq rawAdd; simp
          have h2ne : (2 : Q) ≠ 0 := fun h0 => q_zero_lt_two.2 h0.symm
          show gq * qInv 2 + gq * qInv 2 = gq
          rw [← q_mul_add, ← q_one_mul (qInv 2), ← q_add_mul, ← h2, q_mul_inv 2 h2ne, q_mul_one]
        rw [← h2g]
        show ((1 + -(rOfQ (gq / 2))) + (1 + -(rOfQ (gq / 2)))) + -1 = 1 + -(rOfQ (gq / 2) + rOfQ (gq / 2))
        rw [r_neg_add]
        calc ((1 + -(rOfQ (gq / 2))) + (1 + -(rOfQ (gq / 2)))) + -1
            = (1 + -(rOfQ (gq / 2))) + ((1 + -(rOfQ (gq / 2))) + -1) := r_add_assoc _ _ _
          _ = (1 + -(rOfQ (gq / 2))) + (-(rOfQ (gq / 2)) + (1 + -1)) := by
              congr 1; rw [r_add_comm 1 (-(rOfQ (gq / 2))), r_add_assoc]
          _ = (1 + -(rOfQ (gq / 2))) + -(rOfQ (gq / 2)) := by rw [r_add_neg, r_add_zero]
          _ = 1 + (-(rOfQ (gq / 2)) + -(rOfQ (gq / 2))) := r_add_assoc _ _ _
      rw [heq_gq] at hsum
      have hcontra : W.M lim (ι onePtMM) 2 < 1 - rOfQ gq := by
        have s := r_add_lt_add_right (r_neg_lt_neg hgq_lt) 1
        rw [r_add_comm (-(rOfQ gq)) 1, r_add_comm (-(1 - W.M lim (ι onePtMM) 2)) 1] at s
        have e : 1 + -(1 - W.M lim (ι onePtMM) 2) = W.M lim (ι onePtMM) 2 := by
          show 1 + -(1 + -(W.M lim (ι onePtMM) 2)) = _
          rw [r_neg_add, r_neg_neg, ← r_add_assoc, r_add_neg, r_zero_add]
        rw [e] at s; exact s
      exact r_not_lt_self _ (r_lt_trans hsum hcontra)
    · exact hge
  -- Step 4: Contradiction at t = 1/4!
  rw [hlim_eq_Y] at hconv
  have hq4_pos : (0 : R) < rOfQ qQuarter := r_ofQ_lt_iff.mpr qQuarter_pos
  have hq4_lt1 : rOfQ qQuarter < 1 := r_ofQ_lt_iff.mpr (q_lt_trans (by
    change mkQ' ⟨1, 4, by omega⟩ < mkQ' ⟨1, 2, by omega⟩; rw [q_lt_iff_rawLt]; simp) qHalf_lt_one)
  rcases hconv (rOfQ qQuarter) (rOfQ qQuarter) hq4_pos hq4_lt1 hq4_pos with ⟨N, hN⟩
  have hgt := hN N (Nat.le_refl N)
  rw [hiso (X_seq N) onePtMM (rOfQ qQuarter) hq4_pos] at hgt
  have hle := M_GP_X_seq_onePt_le N
  have h1q : 1 - rOfQ qQuarter = rOfQ qThreeQuarters := by
    change rOfQ 1 - rOfQ qQuarter = rOfQ qThreeQuarters
    rw [← r_ofQ_sub, qOne_sub_qQuarter]
  rw [h1q] at hgt
  exact r_not_lt_self _ (r_lt_of_lt_of_le hgt hle)

end PartB

-- ============================================================================
-- SECTION 5: PART A — SEPARABILITY OF CFMM (cfmm_separable)
-- ============================================================================

section PartA
open Classical

-- 5.1. Countable encoding into Nat (injective maps)
def pairNat (a b : Nat) : Nat :=
  (a + b) * (a + b + 1) / 2 + b

theorem pairNat_inj {a1 b1 a2 b2 : Nat} (h : pairNat a1 b1 = pairNat a2 b2) :
    a1 = a2 ∧ b1 = b2 := by
  unfold pairNat at h
  -- Prove s1 = a1 + b1 = a2 + b2 = s2
  have tri_mono : ∀ s1 s2 : Nat, s1 < s2 → s1 * (s1 + 1) / 2 + s1 < s2 * (s2 + 1) / 2 := by
    intro s1 s2 hlt
    have hstep : s1 * (s1 + 1) / 2 + s1 < (s1 + 1) * (s1 + 2) / 2 := by
      have heven : ∃ q : Nat, s1 * (s1 + 1) = 2 * q := by
        by_cases hm : s1 % 2 = 0
        · refine ⟨(s1 / 2) * (s1 + 1), ?_⟩
          have h2 : s1 = 2 * (s1 / 2) := by omega
          calc s1 * (s1 + 1) = (2 * (s1 / 2)) * (s1 + 1) := by rw [← h2]
            _ = 2 * ((s1 / 2) * (s1 + 1)) := Nat.mul_assoc _ _ _
        · refine ⟨s1 * ((s1 + 1) / 2), ?_⟩
          have h2 : s1 + 1 = 2 * ((s1 + 1) / 2) := by omega
          calc s1 * (s1 + 1) = s1 * (2 * ((s1 + 1) / 2)) := by rw [← h2]
            _ = 2 * (s1 * ((s1 + 1) / 2)) := by ac_rfl
      rcases heven with ⟨q, hq⟩
      have h1 : s1 * (s1 + 1) / 2 = q := by rw [hq]; omega
      have h2 : (s1 + 1) * (s1 + 2) = 2 * (q + s1 + 1) := by
        have hexp : (s1 + 1) * (s1 + 2) = s1 * (s1 + 1) + 2 * (s1 + 1) := by
          calc (s1 + 1) * (s1 + 2) = (s1 + 1) * s1 + (s1 + 1) * 2 := Nat.mul_add _ _ _
            _ = s1 * (s1 + 1) + 2 * (s1 + 1) := by rw [Nat.mul_comm (s1 + 1) s1, Nat.mul_comm (s1 + 1) 2]
        omega
      have h3 : (s1 + 1) * (s1 + 2) / 2 = q + s1 + 1 := by rw [h2]; omega
      omega
    have hmono : ∀ u v : Nat, u ≤ v → u * (u + 1) / 2 ≤ v * (v + 1) / 2 := by
      intro u v huv
      exact Nat.div_le_div_right (Nat.mul_le_mul huv (Nat.add_le_add_right huv 1))
    exact Nat.lt_of_lt_of_le hstep (hmono (s1 + 1) s2 hlt)
  have hs : a1 + b1 = a2 + b2 := by
    rcases Nat.lt_trichotomy (a1 + b1) (a2 + b2) with hlt | heq | hgt
    · have := tri_mono (a1 + b1) (a2 + b2) hlt; omega
    · exact heq
    · have := tri_mono (a2 + b2) (a1 + b1) hgt; omega
  rw [hs] at h
  omega

def encInt (z : Int) : Nat :=
  if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat + 1

theorem encInt_inj {z1 z2 : Int} (h : encInt z1 = encInt z2) : z1 = z2 := by
  unfold encInt at h
  by_cases h1 : 0 ≤ z1 <;> by_cases h2 : 0 ≤ z2 <;> simp [h1, h2] at h <;> omega

def encRawQ (r : RawQ) : Nat := pairNat (encInt r.num) r.den

theorem encRawQ_inj {r1 r2 : RawQ} (h : encRawQ r1 = encRawQ r2) : r1 = r2 := by
  rcases pairNat_inj h with ⟨h1, h2⟩
  have hn := encInt_inj h1
  cases r1; cases r2; simp at hn h2; subst hn; subst h2; rfl

def encList {α : Type} (enc : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => pairNat (enc x) (encList enc xs) + 1

theorem encList_inj {α : Type} {enc : α → Nat} (henc : ∀ a b, enc a = enc b → a = b) :
    ∀ {l1 l2 : List α}, encList enc l1 = encList enc l2 → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [encList] at h
  | _ :: _, [], h => by simp [encList] at h
  | x :: xs, y :: ys, h => by
    simp only [encList] at h
    have hp : pairNat (enc x) (encList enc xs) = pairNat (enc y) (encList enc ys) := by omega
    rcases pairNat_inj hp with ⟨h1, h2⟩
    rw [henc x y h1, encList_inj henc h2]

-- 5.2. Uniform rational piecewise-linear interpolation
-- Grid: a < b (positive rationals), M = steps + 1 intervals, step h = (b - a) / M
-- Values: vals : Nat → Q (non-decreasing on 0..M)
noncomputable def pwlGridPt (a b : Q) (steps : Nat) (m : Nat) : Q :=
  a + qOfNat m * ((b - a) / qOfNat (steps + 1))

noncomputable def pwlEval (a b : Q) (steps : Nat) (vals : Nat → Q) (t : R) : R :=
  if t ≤ rOfQ a then rOfQ (vals 0)
  else if rOfQ b ≤ t then rOfQ (vals (steps + 1))
  else
    let h := (b - a) / qOfNat (steps + 1)
    if (0 : Q) < h then
      let u := qSMul (qInv h) (t - rOfQ a)
      if hu : (0 : R) ≤ u then
        let m := Nat.min steps (Classical.choose (r_floor_nat u hu))
        let tm := pwlGridPt a b steps m
        let slope := (vals (m + 1) - vals m) / h
        rOfQ (vals m) + qSMul slope (t - rOfQ tm)
      else rOfQ (vals 0)
    else rOfQ (vals 0)

theorem q_step_pos {a b : Q} (hab : a < b) (steps : Nat) :
    (0 : Q) < (b - a) / qOfNat (steps + 1) :=
  q_mul_pos (q_sub_pos_iff.mpr hab) (q_inv_pos (q_nat_pos (Nat.succ_pos steps)))

theorem pwlGridPt_zero (a b : Q) (steps : Nat) : pwlGridPt a b steps 0 = a := by
  unfold pwlGridPt
  change a + (0 : Q) * _ = a
  rw [q_zero_mul, q_add_zero]

theorem pwlGridPt_last (a b : Q) (steps : Nat) : pwlGridPt a b steps (steps + 1) = b := by
  unfold pwlGridPt
  have hne : qOfNat (steps + 1) ≠ 0 := fun h => (q_nat_pos (Nat.succ_pos steps)).2 h.symm
  show a + qOfNat (steps + 1) * ((b - a) * qInv (qOfNat (steps + 1))) = b
  rw [q_mul_comm (b - a), ← q_mul_assoc, q_mul_inv _ hne, q_one_mul]
  show a + (b + -a) = b
  rw [q_add_comm b (-a), ← q_add_assoc, q_add_neg, q_zero_add]

theorem pwlGridPt_succ (a b : Q) (steps m : Nat) :
    pwlGridPt a b steps (m + 1) = pwlGridPt a b steps m + (b - a) / qOfNat (steps + 1) := by
  unfold pwlGridPt
  rw [q_nat_add m 1, q_add_mul]
  have e1 : qOfNat 1 * ((b - a) / qOfNat (steps + 1)) = (b - a) / qOfNat (steps + 1) := q_one_mul _
  rw [e1, q_add_assoc]

theorem pwlGridPt_sub (a b : Q) (steps m : Nat) :
    pwlGridPt a b steps m - a = qOfNat m * ((b - a) / qOfNat (steps + 1)) := by
  unfold pwlGridPt
  show (a + qOfNat m * ((b - a) / qOfNat (steps + 1))) + -a = _
  rw [q_add_comm a, q_add_assoc, q_add_neg, q_add_zero]

theorem pwlEval_on_seg {a b : Q} (hab : a < b) (steps : Nat) (vals : Nat → Q)
    (hmono : ∀ m, m ≤ steps → vals m ≤ vals (m + 1))
    {m : Nat} (hm : m ≤ steps) {t : R}
    (ht1 : rOfQ (pwlGridPt a b steps m) ≤ t) (ht2 : t ≤ rOfQ (pwlGridPt a b steps (m + 1))) :
    pwlEval a b steps vals t =
      rOfQ (vals m) + qSMul ((vals (m + 1) - vals m) / ((b - a) / qOfNat (steps + 1))) (t - rOfQ (pwlGridPt a b steps m)) := by
  let h := (b - a) / qOfNat (steps + 1)
  have hh : (0 : Q) < h := q_step_pos hab steps
  have hhne : h ≠ 0 := fun h0 => hh.2 h0.symm
  have hgrid_mono : ∀ k1 k2 : Nat, k1 ≤ k2 → pwlGridPt a b steps k1 ≤ pwlGridPt a b steps k2 := by
    intro k1 k2 hk
    unfold pwlGridPt
    have hk_q : qOfNat k1 ≤ qOfNat k2 := by
      change rawLe ⟨(k1 : Int), 1, Nat.zero_lt_one⟩ ⟨(k2 : Int), 1, Nat.zero_lt_one⟩; unfold rawLe; simp; omega
    have hm1 := q_mul_le_mul_of_nonneg_right hk_q hh.1
    rw [q_add_comm a, q_add_comm a]
    exact q_add_le_add_right hm1 a
  have htm_ge_a : a ≤ pwlGridPt a b steps m := by
    have h0 := hgrid_mono 0 m (Nat.zero_le m); rw [pwlGridPt_zero] at h0; exact h0
  have htm1_le_b : pwlGridPt a b steps (m + 1) ≤ b := by
    have h1 := hgrid_mono (m + 1) (steps + 1) (Nat.add_le_add_right hm 1); rw [pwlGridPt_last] at h1; exact h1
  have hslope_nn : (0 : Q) ≤ (vals (m + 1) - vals m) / h := by
    have hdiff : (0 : Q) ≤ vals (m + 1) - vals m := by
      have := q_add_le_add_right (hmono m hm) (-vals m); rw [q_add_neg] at this; exact this
    exact q_mul_le_mul_of_nonneg_right hdiff (q_inv_pos hh).1 |> fun s => by rw [q_zero_mul] at s; exact s
  have hval_at_right :
      rOfQ (vals m) + qSMul ((vals (m + 1) - vals m) / h) (rOfQ (pwlGridPt a b steps (m + 1)) - rOfQ (pwlGridPt a b steps m)) =
      rOfQ (vals (m + 1)) := by
    have hsub : rOfQ (pwlGridPt a b steps (m + 1)) - rOfQ (pwlGridPt a b steps m) = rOfQ h := by
      rw [← r_ofQ_sub, pwlGridPt_succ]
      apply congrArg rOfQ
      show (pwlGridPt a b steps m + h) + -(pwlGridPt a b steps m) = h
      rw [q_add_comm _ h, q_add_assoc, q_add_neg, q_add_zero]
    rw [hsub]
    rcases q_lt_or_ge 0 ((vals (m + 1) - vals m) / h) with hspos | hs0
    · rw [qSMul_ofQ_pos hspos, ← r_ofQ_add]
      apply congrArg rOfQ
      have e : (vals (m + 1) - vals m) / h * h = vals (m + 1) - vals m := by
        show (vals (m + 1) - vals m) * qInv h * h = vals (m + 1) - vals m
        rw [q_mul_assoc, q_inv_mul h hhne, q_mul_one]
      rw [e]
      show vals m + (vals (m + 1) + -vals m) = vals (m + 1)
      rw [q_add_comm (vals (m + 1)), ← q_add_assoc, q_add_neg, q_zero_add]
    · have hseq0 : (vals (m + 1) - vals m) / h = 0 := q_le_antisymm hs0 hslope_nn
      have hv_eq : vals (m + 1) = vals m := by
        have h1 : (vals (m + 1) - vals m) / h * h = 0 := by rw [hseq0, q_zero_mul]
        have e : (vals (m + 1) - vals m) / h * h = vals (m + 1) - vals m := by
          show (vals (m + 1) - vals m) * qInv h * h = vals (m + 1) - vals m
          rw [q_mul_assoc, q_inv_mul h hhne, q_mul_one]
        rw [e] at h1
        calc vals (m + 1) = (vals (m + 1) - vals m) + vals m := by
              show vals (m + 1) = (vals (m + 1) + -vals m) + vals m
              rw [q_add_assoc, q_add_comm (-vals m), q_add_neg, q_add_zero]
          _ = 0 + vals m := by rw [h1]
          _ = vals m := q_zero_add _
      rw [hseq0, hv_eq]
      unfold qSMul
      have h00 : ¬ ((0 : Q) < 0) := q_not_lt_self 0
      have hn00 : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
      simp [h00, hn00, r_add_zero]
  unfold pwlEval
  by_cases hta : t ≤ rOfQ a
  · simp only [hta, ↓reduceIte]
    have hteq : t = rOfQ a := r_le_antisymm hta (r_le_trans (r_ofQ_le_iff.mpr htm_ge_a) ht1)
    have hmeq0 : m = 0 := by
      have htm_le_a : pwlGridPt a b steps m ≤ a := r_ofQ_le_iff.mp (hteq ▸ ht1)
      have hq0 : qOfNat m * h ≤ 0 := by
        have := q_add_le_add_right htm_le_a (-a)
        rw [q_add_neg] at this
        have e : pwlGridPt a b steps m + -a = qOfNat m * h := pwlGridPt_sub a b steps m
        rw [e] at this; exact this
      cases m with
      | zero => rfl
      | succ k =>
        exfalso
        exact q_not_lt_self 0 (q_lt_of_lt_of_le (q_mul_pos (q_nat_pos (Nat.succ_pos k)) hh) hq0)
    subst hmeq0
    rw [hteq, pwlGridPt_zero, r_sub_eq_add_neg, r_add_neg, qSMul_zero, r_add_zero]
  · by_cases hbt : rOfQ b ≤ t
    · simp only [hta, hbt, ↓reduceIte]
      have hteq : t = rOfQ b := r_le_antisymm (r_le_trans ht2 (r_ofQ_le_iff.mpr htm1_le_b)) hbt
      have hmeqs : m = steps := by
        have hb_le : b ≤ pwlGridPt a b steps (m + 1) := r_ofQ_le_iff.mp (hteq ▸ ht2)
        have hstep_le : qOfNat (steps + 1) * h ≤ qOfNat (m + 1) * h := by
          have s1 := q_add_le_add_right hb_le (-a)
          have e1 : b + -a = qOfNat (steps + 1) * h := by
            have := pwlGridPt_sub a b steps (steps + 1); rw [pwlGridPt_last] at this; exact this
          have e2 : pwlGridPt a b steps (m + 1) + -a = qOfNat (m + 1) * h := pwlGridPt_sub a b steps (m + 1)
          rw [e1, e2] at s1; exact s1
        have hle_q : qOfNat (steps + 1) ≤ qOfNat (m + 1) := by
          have s := q_mul_le_mul_of_nonneg_right hstep_le (q_inv_pos hh).1
          rw [q_mul_assoc, q_mul_assoc, q_mul_inv h hhne, q_mul_one, q_mul_one] at s; exact s
        change rawLe ⟨((steps + 1 : Nat) : Int), 1, Nat.zero_lt_one⟩ ⟨((m + 1 : Nat) : Int), 1, Nat.zero_lt_one⟩ at hle_q
        unfold rawLe at hle_q; simp at hle_q; omega
      have hb_eq : rOfQ (pwlGridPt a b steps (m + 1)) = t := by rw [hteq, hmeqs, pwlGridPt_last]
      rw [← hb_eq, hval_at_right, hmeqs]
    · simp only [hta, hbt, ↓reduceIte]
      have hh' : (0 : Q) < (b - a) / qOfNat (steps + 1) := hh
      simp only [hh', ↓reduceIte]
      have hta_lt : rOfQ a < t := by rcases r_lt_or_ge (rOfQ a) t with h1 | h1; exact h1; exact absurd h1 hta
      have hu_nn : (0 : R) ≤ qSMul (qInv ((b - a) / qOfNat (steps + 1))) (t - rOfQ a) := by
        rw [← qSMul_zero (qInv h)]
        exact qSMul_mono_pos (q_inv_pos hh) (r_le_of_lt (r_sub_pos_iff.mpr hta_lt))
      rw [dite_eq_left hu_nn]
      -- Let k = Classical.choose (r_floor_nat u hu_nn)
      let u := qSMul (qInv h) (t - rOfQ a)
      let k := Classical.choose (r_floor_nat u hu_nn)
      have hk := Classical.choose_spec (r_floor_nat u hu_nn)
      -- u = (t - a)/h lies in [m, m + 1]
      have hu_ge_m : rOfQ (qOfNat m) ≤ u := by
        have hd : rOfQ (pwlGridPt a b steps m - a) ≤ t - rOfQ a := by
          rw [r_ofQ_sub]; exact r_add_le_add_right ht1 _
        have hm1 := qSMul_mono_pos (q_inv_pos hh) hd
        rw [qSMul_ofQ_pos (q_inv_pos hh), pwlGridPt_sub] at hm1
        have e : qInv h * (qOfNat m * h) = qOfNat m := by
          rw [q_mul_comm (qInv h), q_mul_assoc, q_mul_inv h hhne, q_mul_one]
        rw [e] at hm1; exact hm1
      have hu_le_m1 : u ≤ rOfQ (qOfNat (m + 1)) := by
        have hd : t - rOfQ a ≤ rOfQ (pwlGridPt a b steps (m + 1) - a) := by
          rw [r_ofQ_sub]; exact r_add_le_add_right ht2 _
        have hm1 := qSMul_mono_pos (q_inv_pos hh) hd
        rw [qSMul_ofQ_pos (q_inv_pos hh), pwlGridPt_sub] at hm1
        have e : qInv h * (qOfNat (m + 1) * h) = qOfNat (m + 1) := by
          rw [q_mul_comm (qInv h), q_mul_assoc, q_mul_inv h hhne, q_mul_one]
        rw [e] at hm1; exact hm1
      -- Case 1: t < t_{m+1}, then k = m!
      -- Case 2: t = t_{m+1}, then k = m + 1 (and m < steps since t < b), and both sides equal vals (m + 1)!
      rcases r_lt_or_ge t (rOfQ (pwlGridPt a b steps (m + 1))) with ht_lt | ht_ge
      · have hu_lt_m1 : u < rOfQ (qOfNat (m + 1)) := by
          have hd : t - rOfQ a < rOfQ (pwlGridPt a b steps (m + 1) - a) := by
            rw [r_ofQ_sub]; exact r_add_lt_add_right ht_lt _
          have hm1 := qSMul_strictMono_pos (q_inv_pos hh) hd
          rw [qSMul_ofQ_pos (q_inv_pos hh), pwlGridPt_sub] at hm1
          have e : qInv h * (qOfNat (m + 1) * h) = qOfNat (m + 1) := by
            rw [q_mul_comm (qInv h), q_mul_assoc, q_mul_inv h hhne, q_mul_one]
          rw [e] at hm1; exact hm1
        have hkm : k = m := by
          have hk1 : m < k + 1 := by
            have hlt := r_ofQ_lt_iff.mp (r_lt_of_le_of_lt hu_ge_m hk.2)
            change mkQ' ⟨(m : Int), 1, Nat.zero_lt_one⟩ < mkQ' ⟨((k + 1 : Nat) : Int), 1, Nat.zero_lt_one⟩ at hlt
            rw [q_lt_iff_rawLt] at hlt; simp at hlt; omega
          have hk2 : k < m + 1 := by
            have hlt := r_ofQ_lt_iff.mp (r_lt_of_le_of_lt hk.1 hu_lt_m1)
            change mkQ' ⟨(k : Int), 1, Nat.zero_lt_one⟩ < mkQ' ⟨((m + 1 : Nat) : Int), 1, Nat.zero_lt_one⟩ at hlt
            rw [q_lt_iff_rawLt] at hlt; simp at hlt; omega
          omega
        have hmin : Nat.min steps k = m := by rw [hkm]; exact Nat.min_eq_right hm
        change rOfQ (vals (Nat.min steps k)) + _ = _
        rw [hmin]
      · have hteq : t = rOfQ (pwlGridPt a b steps (m + 1)) := r_le_antisymm ht2 ht_ge
        have hu_eq : u = rOfQ (qOfNat (m + 1)) := r_le_antisymm hu_le_m1 (by
          have hd : rOfQ (pwlGridPt a b steps (m + 1) - a) ≤ t - rOfQ a := by
            rw [r_ofQ_sub, hteq]; exact r_le_refl _
          have hm1 := qSMul_mono_pos (q_inv_pos hh) hd
          rw [qSMul_ofQ_pos (q_inv_pos hh), pwlGridPt_sub] at hm1
          have e : qInv h * (qOfNat (m + 1) * h) = qOfNat (m + 1) := by
            rw [q_mul_comm (qInv h), q_mul_assoc, q_mul_inv h hhne, q_mul_one]
          rw [e] at hm1; exact hm1)
        have hkm1 : k = m + 1 := by
          have h1 : k ≤ m + 1 := by
            have hk1 : rOfQ (qOfNat k) ≤ rOfQ (qOfNat (m + 1)) := r_le_trans hk.1 (hu_eq ▸ r_le_refl _)
            have hle := r_ofQ_le_iff.mp hk1
            change rawLe ⟨(k : Int), 1, Nat.zero_lt_one⟩ ⟨((m + 1 : Nat) : Int), 1, Nat.zero_lt_one⟩ at hle
            unfold rawLe at hle; simp at hle; omega
          have h2 : m + 1 < k + 1 := by
            have hk2 : rOfQ (qOfNat (m + 1)) < rOfQ (qOfNat (k + 1)) := r_lt_of_le_of_lt (hu_eq ▸ r_le_refl _) hk.2
            have hlt := r_ofQ_lt_iff.mp hk2
            change mkQ' ⟨((m + 1 : Nat) : Int), 1, Nat.zero_lt_one⟩ < mkQ' ⟨((k + 1 : Nat) : Int), 1, Nat.zero_lt_one⟩ at hlt
            rw [q_lt_iff_rawLt] at hlt; simp at hlt; omega
          omega
        have hm_lt_steps : m + 1 ≤ steps := by
          by_cases heqs : m = steps
          · subst heqs; exfalso; rw [pwlGridPt_last] at hteq; exact hbt (hteq ▸ r_le_refl _)
          · omega
        have hmin : Nat.min steps k = m + 1 := by rw [hkm1]; exact Nat.min_eq_right hm_lt_steps
        change rOfQ (vals (Nat.min steps k)) + _ = _
        rw [hmin, hteq, r_sub_eq_add_neg, r_add_neg, qSMul_zero, r_add_zero, hval_at_right]

-- Value bounds on segment [t_m, t_{m+1}]
theorem pwlEval_seg_bounds {a b : Q} (hab : a < b) (steps : Nat) (vals : Nat → Q)
    (hmono : ∀ m, m ≤ steps → vals m ≤ vals (m + 1))
    {m : Nat} (hm : m ≤ steps) {t : R}
    (ht1 : rOfQ (pwlGridPt a b steps m) ≤ t) (ht2 : t ≤ rOfQ (pwlGridPt a b steps (m + 1))) :
    rOfQ (vals m) ≤ pwlEval a b steps vals t ∧ pwlEval a b steps vals t ≤ rOfQ (vals (m + 1)) := by
  rw [pwlEval_on_seg hab steps vals hmono hm ht1 ht2]
  let h := (b - a) / qOfNat (steps + 1)
  have hh : (0 : Q) < h := q_step_pos hab steps
  have hhne : h ≠ 0 := fun h0 => hh.2 h0.symm
  have hdiff_nn : (0 : R) ≤ t - rOfQ (pwlGridPt a b steps m) := by
    have := r_add_le_add_right ht1 (-(rOfQ (pwlGridPt a b steps m)))
    rw [r_add_neg] at this; exact this
  have hdiff_le : t - rOfQ (pwlGridPt a b steps m) ≤ rOfQ h := by
    have := r_add_le_add_right ht2 (-(rOfQ (pwlGridPt a b steps m)))
    have e : rOfQ (pwlGridPt a b steps (m + 1)) + -(rOfQ (pwlGridPt a b steps m)) = rOfQ h := by
      change rOfQ (pwlGridPt a b steps (m + 1)) - rOfQ (pwlGridPt a b steps m) = rOfQ h
      rw [← r_ofQ_sub, pwlGridPt_succ]; apply congrArg rOfQ
      show (pwlGridPt a b steps m + h) + -(pwlGridPt a b steps m) = h
      rw [q_add_comm _ h, q_add_assoc, q_add_neg, q_add_zero]
    rw [e] at this; exact this
  have hslope_nn : (0 : Q) ≤ (vals (m + 1) - vals m) / h := by
    have hd : (0 : Q) ≤ vals (m + 1) - vals m := by
      have := q_add_le_add_right (hmono m hm) (-vals m); rw [q_add_neg] at this; exact this
    have s := q_mul_le_mul_of_nonneg_right hd (q_inv_pos hh).1
    rw [q_zero_mul] at s; exact s
  rcases q_lt_or_ge 0 ((vals (m + 1) - vals m) / h) with hspos | hs0
  · constructor
    · have h0 : (0 : R) ≤ qSMul ((vals (m + 1) - vals m) / h) (t - rOfQ (pwlGridPt a b steps m)) := by
        rw [← qSMul_zero _]; exact qSMul_mono_pos hspos hdiff_nn
      have s := r_add_le_add_right h0 (rOfQ (vals m))
      rw [r_zero_add, r_add_comm] at s; exact s
    · have hm1 := qSMul_mono_pos hspos hdiff_le
      rw [qSMul_ofQ_pos hspos] at hm1
      have e : (vals (m + 1) - vals m) / h * h = vals (m + 1) - vals m := by
        show (vals (m + 1) - vals m) * qInv h * h = vals (m + 1) - vals m
        rw [q_mul_assoc, q_inv_mul h hhne, q_mul_one]
      rw [e] at hm1
      have s := r_add_le_add_right hm1 (rOfQ (vals m))
      rw [r_add_comm _ (rOfQ (vals m)), r_add_comm _ (rOfQ (vals m)), ← r_ofQ_add] at s
      have e2 : vals m + (vals (m + 1) - vals m) = vals (m + 1) := by
        show vals m + (vals (m + 1) + -vals m) = vals (m + 1)
        rw [q_add_comm (vals (m + 1)), ← q_add_assoc, q_add_neg, q_zero_add]
      rw [e2] at s; exact s
  · have hseq0 : (vals (m + 1) - vals m) / h = 0 := q_le_antisymm hs0 hslope_nn
    have hq0 : qSMul ((vals (m + 1) - vals m) / h) (t - rOfQ (pwlGridPt a b steps m)) = 0 := by
      rw [hseq0]; unfold qSMul
      have h00 : ¬ ((0 : Q) < 0) := q_not_lt_self 0
      have hn00 : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
      simp [h00, hn00]
    rw [hq0, r_add_zero]
    exact ⟨r_le_refl _, r_ofQ_le_iff.mpr (hmono m hm)⟩

-- Global Lipschitz property and continuity of pwlEval!
theorem pwlEval_lip_ordered {a b : Q} (hab : a < b) (steps : Nat) (vals : Nat → Q)
    (hmono : ∀ m, m ≤ steps → vals m ≤ vals (m + 1)) :
    ∃ K : Q, (0 : Q) < K ∧ ∀ t s : R, t ≤ s →
      pwlEval a b steps vals t ≤ pwlEval a b steps vals s ∧
      pwlEval a b steps vals s - pwlEval a b steps vals t ≤ qSMul K (s - t) := by
  let h := (b - a) / qOfNat (steps + 1)
  have hh : (0 : Q) < h := q_step_pos hab steps
  have hval_mono : ∀ m1 m2 : Nat, m1 ≤ m2 → m2 ≤ steps + 1 → vals m1 ≤ vals m2 := by
    intro m1 m2 hle hbd
    induction hle with
    | refl => exact q_le_refl _
    | @step k _ ih =>
      exact q_le_trans (ih (Nat.le_of_succ_le hbd)) (hmono k (Nat.le_of_succ_le_succ hbd))
  have hdiff_nn : (0 : Q) ≤ vals (steps + 1) - vals 0 := by
    have := q_add_le_add_right (hval_mono 0 (steps + 1) (Nat.zero_le _) (Nat.le_refl _)) (-vals 0)
    rw [q_add_neg] at this; exact this
  let K : Q := (vals (steps + 1) - vals 0) / h + 1
  have hK_pos : (0 : Q) < K := by
    have h1 : (0 : Q) ≤ (vals (steps + 1) - vals 0) / h := by
      have s := q_mul_le_mul_of_nonneg_right hdiff_nn (q_inv_pos hh).1; rw [q_zero_mul] at s; exact s
    have s := q_add_lt_add_right q_zero_lt_one ((vals (steps + 1) - vals 0) / h)
    rw [q_zero_add, q_add_comm] at s
    exact q_lt_of_le_of_lt h1 s
  have hslope_le_K : ∀ m, m ≤ steps → (vals (m + 1) - vals m) / h ≤ K := by
    intro m hm
    have h1 : vals (m + 1) - vals m ≤ vals (steps + 1) - vals 0 :=
      q_add_le_add (hval_mono (m + 1) (steps + 1) (Nat.add_le_add_right hm 1) (Nat.le_refl _))
                   (q_neg_le_neg (hval_mono 0 m (Nat.zero_le _) (Nat.le_trans hm (Nat.le_succ _))))
    have h2 : (vals (m + 1) - vals m) / h ≤ (vals (steps + 1) - vals 0) / h :=
      q_mul_le_mul_of_nonneg_right h1 (q_inv_pos hh).1
    have h3 : (vals (steps + 1) - vals 0) / h ≤ K := by
      have s := q_add_le_add_right q_zero_lt_one.1 ((vals (steps + 1) - vals 0) / h)
      rw [q_zero_add, q_add_comm] at s; exact s
    exact q_le_trans h2 h3
  -- Helper: Lipschitz on a single segment [t_m, t_{m+1}]
  have hseg_lip : ∀ m, m ≤ steps → ∀ t s : R,
      rOfQ (pwlGridPt a b steps m) ≤ t → t ≤ s → s ≤ rOfQ (pwlGridPt a b steps (m + 1)) →
      pwlEval a b steps vals t ≤ pwlEval a b steps vals s ∧
      pwlEval a b steps vals s - pwlEval a b steps vals t ≤ qSMul K (s - t) := by
    intro m hm t s ht1 hts hs2
    rw [pwlEval_on_seg hab steps vals hmono hm ht1 (r_le_trans hts hs2),
        pwlEval_on_seg hab steps vals hmono hm (r_le_trans ht1 hts) hs2]
    let sl := (vals (m + 1) - vals m) / h
    have hsl_nn : (0 : Q) ≤ sl := by
      have hd : (0 : Q) ≤ vals (m + 1) - vals m := by
        have := q_add_le_add_right (hmono m hm) (-vals m); rw [q_add_neg] at this; exact this
      have s1 := q_mul_le_mul_of_nonneg_right hd (q_inv_pos hh).1; rw [q_zero_mul] at s1; exact s1
    have hst_nn : (0 : R) ≤ s - t := by
      have := r_add_le_add_right hts (-t); rw [r_add_neg] at this; exact this
    rcases q_lt_or_ge 0 sl with hsl_pos | hsl_0
    · have hsub_eq : (rOfQ (vals m) + qSMul sl (s - rOfQ (pwlGridPt a b steps m))) -
                     (rOfQ (vals m) + qSMul sl (t - rOfQ (pwlGridPt a b steps m))) =
                     qSMul sl (s - t) := by
        show (rOfQ (vals m) + qSMul sl (s - rOfQ (pwlGridPt a b steps m))) +
             -(rOfQ (vals m) + qSMul sl (t - rOfQ (pwlGridPt a b steps m))) = qSMul sl (s - t)
        rw [r_neg_add]
        have e1 : (rOfQ (vals m) + qSMul sl (s - rOfQ (pwlGridPt a b steps m))) +
                  (-(rOfQ (vals m)) + -(qSMul sl (t - rOfQ (pwlGridPt a b steps m)))) =
                  qSMul sl (s - rOfQ (pwlGridPt a b steps m)) - qSMul sl (t - rOfQ (pwlGridPt a b steps m)) := by
          show _ = qSMul sl _ + -(qSMul sl _)
          calc (rOfQ (vals m) + qSMul sl (s - rOfQ (pwlGridPt a b steps m))) +
               (-(rOfQ (vals m)) + -(qSMul sl (t - rOfQ (pwlGridPt a b steps m))))
              = (rOfQ (vals m) + -(rOfQ (vals m))) +
                (qSMul sl (s - rOfQ (pwlGridPt a b steps m)) + -(qSMul sl (t - rOfQ (pwlGridPt a b steps m)))) := by
                  rw [r_add_assoc, ← r_add_assoc (qSMul sl _) (-(rOfQ (vals m))),
                      r_add_comm (qSMul sl _) (-(rOfQ (vals m))), r_add_assoc (-(rOfQ (vals m))), ← r_add_assoc]
            _ = 0 + _ := by rw [r_add_neg]
            _ = _ := r_zero_add _
        rw [e1, ← qSMul_sub_pos hsl_pos]
        congr 1
        show (s + -(rOfQ (pwlGridPt a b steps m))) + -(t + -(rOfQ (pwlGridPt a b steps m))) = s + -t
        rw [r_neg_add, r_neg_neg]
        calc (s + -(rOfQ (pwlGridPt a b steps m))) + (-t + rOfQ (pwlGridPt a b steps m))
            = (s + -t) + (-(rOfQ (pwlGridPt a b steps m)) + rOfQ (pwlGridPt a b steps m)) := by
                rw [r_add_assoc, ← r_add_assoc (-(rOfQ _)) (-t), r_add_comm (-(rOfQ _)) (-t),
                    r_add_assoc (-t), ← r_add_assoc]
          _ = (s + -t) + 0 := by rw [r_add_comm (-(rOfQ _)), r_add_neg]
          _ = s + -t := r_add_zero _
      constructor
      · have h1 := qSMul_mono_pos hsl_pos (r_add_le_add_right hts (-(rOfQ (pwlGridPt a b steps m))))
        rw [r_add_comm (rOfQ (vals m)), r_add_comm (rOfQ (vals m))]
        exact r_add_le_add_right h1 _
      · rw [hsub_eq]; exact qSMul_nonneg_le hsl_pos (hslope_le_K m hm) hst_nn
    · have hseq0 : sl = 0 := q_le_antisymm hsl_0 hsl_nn
      have hq0 : ∀ x, qSMul sl x = 0 := fun x => by
        rw [hseq0]; unfold qSMul
        have h00 : ¬ ((0 : Q) < 0) := q_not_lt_self 0
        have hn00 : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
        simp [h00, hn00]
      rw [hq0, hq0, r_add_zero, r_sub_eq_add_neg, r_add_neg]
      exact ⟨r_le_refl _, by rw [← qSMul_zero K]; exact qSMul_mono_pos hK_pos hst_nn⟩
  -- Helper: telescope Lipschitz from grid point k to any s >= t_k
  have htrans : ∀ x y z : R,
      (pwlEval a b steps vals x ≤ pwlEval a b steps vals y ∧ pwlEval a b steps vals y - pwlEval a b steps vals x ≤ qSMul K (y - x)) →
      (pwlEval a b steps vals y ≤ pwlEval a b steps vals z ∧ pwlEval a b steps vals z - pwlEval a b steps vals y ≤ qSMul K (z - y)) →
      (pwlEval a b steps vals x ≤ pwlEval a b steps vals z ∧ pwlEval a b steps vals z - pwlEval a b steps vals x ≤ qSMul K (z - x)) := by
    intro x y z ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨r_le_trans h1 h3, ?_⟩
    have hsum := r_add_le_add h2 h4
    have eL : (pwlEval a b steps vals y - pwlEval a b steps vals x) +
              (pwlEval a b steps vals z - pwlEval a b steps vals y) =
              pwlEval a b steps vals z - pwlEval a b steps vals x := by
      let fx := pwlEval a b steps vals x
      let fy := pwlEval a b steps vals y
      let fz := pwlEval a b steps vals z
      show (fy + -fx) + (fz + -fy) = fz + -fx
      calc (fy + -fx) + (fz + -fy) = (-fx + fy) + (fz + -fy) := by rw [r_add_comm fy (-fx)]
        _ = -fx + (fy + (fz + -fy)) := r_add_assoc _ _ _
        _ = -fx + (fz + (fy + -fy)) := by congr 1; rw [r_add_comm fz (-fy), ← r_add_assoc, r_add_comm (fy + -fy)]
        _ = -fx + (fz + 0) := by rw [r_add_neg]
        _ = fz + -fx := by rw [r_add_zero, r_add_comm]
    have eR : qSMul K (y - x) + qSMul K (z - y) = qSMul K (z - x) := by
      rw [← qSMul_add_pos hK_pos]; congr 1
      show (y + -x) + (z + -y) = z + -x
      calc (y + -x) + (z + -y) = (-x + y) + (z + -y) := by rw [r_add_comm y (-x)]
        _ = -x + (y + (z + -y)) := r_add_assoc _ _ _
        _ = -x + (z + (y + -y)) := by congr 1; rw [r_add_comm z (-y), ← r_add_assoc, r_add_comm (y + -y)]
        _ = -x + (z + 0) := by rw [r_add_neg]
        _ = z + -x := by rw [r_add_zero, r_add_comm]
    rw [eL, eR] at hsum; exact hsum
  -- Prove for all t <= s on [a, b] by induction on the number of grid intervals from 0..steps
  have hgrid_ind : ∀ m : Nat, m ≤ steps + 1 → ∀ t s : R,
      rOfQ a ≤ t → t ≤ s → s ≤ rOfQ (pwlGridPt a b steps m) →
      pwlEval a b steps vals t ≤ pwlEval a b steps vals s ∧
      pwlEval a b steps vals s - pwlEval a b steps vals t ≤ qSMul K (s - t) := by
    intro m
    induction m with
    | zero =>
      intro _ t s ht hts hs
      rw [pwlGridPt_zero] at hs
      have hteq : t = rOfQ a := r_le_antisymm (r_le_trans hts hs) ht
      have hseq : s = rOfQ a := r_le_antisymm hs (r_le_trans ht hts)
      rw [hteq, hseq, r_sub_eq_add_neg, r_add_neg, r_sub_eq_add_neg, r_add_neg, qSMul_zero]
      exact ⟨r_le_refl _, r_le_refl _⟩
    | succ k ih =>
      intro hkb t s ht hts hs
      have hk : k ≤ steps := Nat.le_of_succ_le_succ hkb
      rcases r_le_total s (rOfQ (pwlGridPt a b steps k)) with hsk | hks
      · exact ih (Nat.le_of_succ_le hkb) t s ht hts hsk
      · rcases r_le_total t (rOfQ (pwlGridPt a b steps k)) with htk | hkt
        · exact htrans t (rOfQ (pwlGridPt a b steps k)) s
            (ih (Nat.le_of_succ_le hkb) t (rOfQ (pwlGridPt a b steps k)) ht htk (r_le_refl _))
            (hseg_lip k hk (rOfQ (pwlGridPt a b steps k)) s (r_le_refl _) hks hs)
        · exact hseg_lip k hk t s hkt hts hs
  have h_on_ab : ∀ t s : R, rOfQ a ≤ t → t ≤ s → s ≤ rOfQ b →
      pwlEval a b steps vals t ≤ pwlEval a b steps vals s ∧
      pwlEval a b steps vals s - pwlEval a b steps vals t ≤ qSMul K (s - t) := by
    intro t s ht hts hs
    rw [← pwlGridPt_last a b steps] at hs
    exact hgrid_ind (steps + 1) (Nat.le_refl _) t s ht hts hs
  have h_le_a : ∀ t s : R, t ≤ s → s ≤ rOfQ a →
      pwlEval a b steps vals t ≤ pwlEval a b steps vals s ∧
      pwlEval a b steps vals s - pwlEval a b steps vals t ≤ qSMul K (s - t) := by
    intro t s hts hs
    have ht : t ≤ rOfQ a := r_le_trans hts hs
    have hft : pwlEval a b steps vals t = rOfQ (vals 0) := by unfold pwlEval; simp [ht]
    have hfs : pwlEval a b steps vals s = rOfQ (vals 0) := by unfold pwlEval; simp [hs]
    rw [hft, hfs, r_sub_eq_add_neg, r_add_neg]
    have hnn : (0 : R) ≤ s - t := by have := r_add_le_add_right hts (-t); rw [r_add_neg] at this; exact this
    exact ⟨r_le_refl _, by rw [← qSMul_zero K]; exact qSMul_mono_pos hK_pos hnn⟩
  have h_ge_b : ∀ t s : R, rOfQ b ≤ t → t ≤ s →
      pwlEval a b steps vals t ≤ pwlEval a b steps vals s ∧
      pwlEval a b steps vals s - pwlEval a b steps vals t ≤ qSMul K (s - t) := by
    intro t s ht hts
    have hs : rOfQ b ≤ s := r_le_trans ht hts
    have hna : ∀ u, rOfQ b ≤ u → ¬ (u ≤ rOfQ a) := fun u hu hle =>
      q_not_lt_self a (q_lt_of_lt_of_le hab (r_ofQ_le_iff.mp (r_le_trans hu hle)))
    have hft : pwlEval a b steps vals t = rOfQ (vals (steps + 1)) := by unfold pwlEval; simp [hna t ht, ht]
    have hfs : pwlEval a b steps vals s = rOfQ (vals (steps + 1)) := by unfold pwlEval; simp [hna s hs, hs]
    rw [hft, hfs, r_sub_eq_add_neg, r_add_neg]
    have hnn : (0 : R) ≤ s - t := by have := r_add_le_add_right hts (-t); rw [r_add_neg] at this; exact this
    exact ⟨r_le_refl _, by rw [← qSMul_zero K]; exact qSMul_mono_pos hK_pos hnn⟩
  refine ⟨K, hK_pos, fun t s hts => ?_⟩
  rcases r_le_total s (rOfQ a) with hsa | has
  · exact h_le_a t s hts hsa
  · rcases r_le_total t (rOfQ a) with hta | hat
    · rcases r_le_total s (rOfQ b) with hsb | hbs
      · exact htrans t (rOfQ a) s (h_le_a t (rOfQ a) hta (r_le_refl _)) (h_on_ab (rOfQ a) s (r_le_refl _) has hsb)
      · exact htrans t (rOfQ a) s (h_le_a t (rOfQ a) hta (r_le_refl _))
          (htrans (rOfQ a) (rOfQ b) s (h_on_ab (rOfQ a) (rOfQ b) (r_le_refl _) (r_ofQ_le_iff.mpr hab.1) (r_le_refl _))
            (h_ge_b (rOfQ b) s (r_le_refl _) hbs))
    · rcases r_le_total s (rOfQ b) with hsb | hbs
      · exact h_on_ab t s hat hts hsb
      · rcases r_le_total t (rOfQ b) with htb | hbt
        · exact htrans t (rOfQ b) s (h_on_ab t (rOfQ b) hat htb (r_le_refl _)) (h_ge_b (rOfQ b) s (r_le_refl _) hbs)
        · exact h_ge_b t s hbt hts

theorem pwlEval_cont {a b : Q} (hab : a < b) (steps : Nat) (vals : Nat → Q)
    (hmono : ∀ m, m ≤ steps → vals m ≤ vals (m + 1)) :
    ContinuousPos (pwlEval a b steps vals) := by
  rcases pwlEval_lip_ordered hab steps vals hmono with ⟨K, hK_pos, hlip⟩
  have hKne : K ≠ 0 := fun h0 => hK_pos.2 h0.symm
  intro t0 _ eps heps
  refine ⟨qSMul (qInv K) eps, by rw [← qSMul_zero (qInv K)]; exact qSMul_strictMono_pos (q_inv_pos hK_pos) heps, fun t _ hdt => ?_⟩
  rw [rAbs_lt_iff] at hdt ⊢
  have hKeps : qSMul K (qSMul (qInv K) eps) = eps := by
    rw [← qSMul_assoc_pos hK_pos (q_inv_pos hK_pos), q_mul_inv K hKne, qSMul_one]
  rcases r_le_total t t0 with hle | hle
  · rcases hlip t t0 hle with ⟨hfm, hfl⟩
    have hdiff_nn : (0 : R) ≤ pwlEval a b steps vals t0 - pwlEval a b steps vals t := by
      have := r_add_le_add_right hfm (-(pwlEval a b steps vals t)); rw [r_add_neg] at this; exact this
    have ht0t : t0 - t < qSMul (qInv K) eps := by
      have s := r_neg_lt_neg hdt.1; rw [r_neg_neg] at s
      have e : -(t - t0) = t0 - t := by show -(t + -t0) = t0 + -t; rw [r_neg_add, r_neg_neg, r_add_comm]
      rw [e] at s; exact s
    have hlt_eps : pwlEval a b steps vals t0 - pwlEval a b steps vals t < eps := by
      have s := qSMul_strictMono_pos hK_pos ht0t; rw [hKeps] at s
      exact r_lt_of_le_of_lt hfl s
    have e : -(pwlEval a b steps vals t0 - pwlEval a b steps vals t) =
             pwlEval a b steps vals t - pwlEval a b steps vals t0 := by
      show -(pwlEval a b steps vals t0 + -(pwlEval a b steps vals t)) =
           pwlEval a b steps vals t + -(pwlEval a b steps vals t0)
      rw [r_neg_add, r_neg_neg, r_add_comm]
    constructor
    · have := r_neg_lt_neg hlt_eps; rw [e] at this; exact this
    · have hnp : pwlEval a b steps vals t - pwlEval a b steps vals t0 ≤ 0 := by
        have := r_neg_le_neg hdiff_nn; rw [e] at this
        have h0 : -(0 : R) = 0 := by
          change -(rOfQ 0) = rOfQ 0; rw [← r_ofQ_neg]
          apply rExt; intro q; change q < -0 ↔ q < 0
          have : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
          rw [this]
        rw [h0] at this; exact this
      exact r_lt_of_le_of_lt hnp heps
  · rcases hlip t0 t hle with ⟨hfm, hfl⟩
    have hdiff_nn : (0 : R) ≤ pwlEval a b steps vals t - pwlEval a b steps vals t0 := by
      have := r_add_le_add_right hfm (-(pwlEval a b steps vals t0)); rw [r_add_neg] at this; exact this
    constructor
    · have hne : -eps < 0 := by
        have := r_neg_lt_neg heps
        have h0 : -(0 : R) = 0 := by
          change -(rOfQ 0) = rOfQ 0; rw [← r_ofQ_neg]
          apply rExt; intro q; change q < -0 ↔ q < 0
          have : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
          rw [this]
        rw [h0] at this; exact this
      exact r_lt_of_lt_of_le hne hdiff_nn
    · have s := qSMul_strictMono_pos hK_pos hdt.2; rw [hKeps] at s
      exact r_lt_of_le_of_lt hfl s

-- 5.3. Countable family of rational PWL finite fuzzy mm-spaces
structure PWLCode where
  n : Nat
  a : RawQ
  b : RawQ
  steps : Nat
  vals : List (List (List RawQ))
  weights : List RawQ

def encPWL (c : PWLCode) : Nat :=
  pairNat c.n (pairNat (encRawQ c.a) (pairNat (encRawQ c.b)
    (pairNat c.steps (pairNat (encList (encList (encList encRawQ)) c.vals) (encList encRawQ c.weights)))))

theorem encPWL_inj {c1 c2 : PWLCode} (h : encPWL c1 = encPWL c2) : c1 = c2 := by
  unfold encPWL at h
  rcases pairNat_inj h with ⟨hn, h1⟩
  rcases pairNat_inj h1 with ⟨ha, h2⟩
  rcases pairNat_inj h2 with ⟨hb, h3⟩
  rcases pairNat_inj h3 with ⟨hs, h4⟩
  rcases pairNat_inj h4 with ⟨hv, hw⟩
  have ha' := encRawQ_inj ha
  have hb' := encRawQ_inj hb
  have hv' := encList_inj (fun _ _ => encList_inj (fun _ _ => encList_inj (fun _ _ => encRawQ_inj))) hv
  have hw' := encList_inj (fun _ _ => encRawQ_inj) hw
  cases c1; cases c2; simp at hn ha' hb' hs hv' hw'
  subst hn; subst ha'; subst hb'; subst hs; subst hv'; subst hw'; rfl

def lookupRawQ (l : List RawQ) (i : Nat) : Q :=
  match l[i]? with
  | some r => mkQ' r
  | none => 0

def lookupVal (c : PWLCode) (i j m : Nat) : Q :=
  match c.vals[i]? with
  | some row =>
    match row[j]? with
    | some col => lookupRawQ col m
    | none => 0
  | none => 0

def sumQList : List RawQ → Q
  | [] => 0
  | r :: rs => mkQ' r + sumQList rs

noncomputable def codeM (c : PWLCode) (i j : Fin (c.n + 1)) (t : R) : R :=
  if i = j then 1
  else pwlEval (mkQ' c.a) (mkQ' c.b) c.steps (lookupVal c i.val j.val) t

def ValidPWLCode (c : PWLCode) : Prop :=
  (0 : Q) < mkQ' c.a ∧
  mkQ' c.a < mkQ' c.b ∧
  (∀ i j : Fin (c.n + 1), i ≠ j → ∀ m, m ≤ c.steps →
    lookupVal c i.val j.val m ≤ lookupVal c i.val j.val (m + 1)) ∧
  (∀ i j : Fin (c.n + 1), i ≠ j → ∀ t : R, (0 : R) < t →
    (0 : R) < codeM c i j t ∧ codeM c i j t < 1) ∧
  (∀ i j : Fin (c.n + 1), ∀ t : R, (0 : R) < t → codeM c i j t = codeM c j i t) ∧
  (∀ i j k : Fin (c.n + 1), ∀ t s : R, (0 : R) < t → (0 : R) < s →
    luk (codeM c i j t) (codeM c j k s) ≤ codeM c i k (t + s)) ∧
  c.weights.length = c.n + 1 ∧
  (∀ i : Fin (c.n + 1), (0 : Q) ≤ lookupRawQ c.weights i.val) ∧
  sumQList c.weights = 1

noncomputable def codeFM (c : PWLCode) (hc : ValidPWLCode c) : FuzzyMetricSpace where
  Carrier := Fin (c.n + 1)
  M := codeM c
  pos x y t ht := by
    by_cases h : x = y
    · unfold codeM; simp only [h, ↓reduceIte]; exact r_ofQ_lt_iff.mpr q_zero_lt_one
    · exact (hc.2.2.2.1 x y h t ht).1
  le_one x y t ht := by
    by_cases h : x = y
    · unfold codeM; simp only [h, ↓reduceIte]; exact r_le_refl 1
    · exact r_le_of_lt (hc.2.2.2.1 x y h t ht).2
  eq_one_iff x y t ht := by
    by_cases h : x = y
    · unfold codeM; simp [h]
    · exact ⟨fun h1 => absurd (h1 ▸ (hc.2.2.2.1 x y h t ht).2) (r_not_lt_self _), fun heq => absurd heq h⟩
  symm := hc.2.2.2.2.1
  tri := hc.2.2.2.2.2.1
  cont x y := by
    unfold codeM
    by_cases h : x = y
    · simp only [h, ↓reduceIte]; exact continuousPos_const 1
    · simp only [h, ↓reduceIte]; exact pwlEval_cont hc.2.1 c.steps _ (hc.2.2.1 x y h)

theorem codeFM_isCompact (c : PWLCode) (hc : ValidPWLCode c) :
    IsCompact (codeFM c hc) := by
  intro ι U _ hcov
  have aux : ∀ k : Nat, k ≤ c.n + 1 → ∃ L : List ι, ∀ j : Fin (c.n + 1), j.val < k → ∃ i ∈ L, U i j := by
    intro k
    induction k with
    | zero => intro _; exact ⟨[], fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hmb
      rcases ih (Nat.le_of_succ_le hmb) with ⟨L, hL⟩
      rcases hcov ⟨m, hmb⟩ with ⟨im, him⟩
      refine ⟨im :: L, fun j hj => ?_⟩
      by_cases hjm : j.val = m
      · have hjeq : j = ⟨m, hmb⟩ := Fin.ext hjm
        rw [hjeq]; exact ⟨im, List.Mem.head _, him⟩
      · rcases hL j (by omega) with ⟨i, hiL, hiU⟩
        exact ⟨i, List.Mem.tail _ hiL, hiU⟩
  rcases aux (c.n + 1) (Nat.le_refl _) with ⟨L, hL⟩
  exact ⟨L, fun x => hL x x.isLt⟩

-- Finite sum over Fin k in R
def sumFin : (k : Nat) → (Fin k → R) → R
  | 0, _ => 0
  | k + 1, f => sumFin k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨k, Nat.lt_succ_self k⟩

theorem sumFin_nonneg {k : Nat} {f : Fin k → R} (hf : ∀ i, (0 : R) ≤ f i) :
    (0 : R) ≤ sumFin k f := by
  induction k with
  | zero => exact r_le_refl 0
  | succ m ih =>
    unfold sumFin
    have h1 := ih (fun i => hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have h2 := hf ⟨m, Nat.lt_succ_self m⟩
    have s := r_add_le_add h1 h2; rw [r_zero_add] at s; exact s

theorem sumFin_mono {k : Nat} {f g : Fin k → R} (h : ∀ i, f i ≤ g i) :
    sumFin k f ≤ sumFin k g := by
  induction k with
  | zero => exact r_le_refl 0
  | succ m ih =>
    unfold sumFin
    exact r_add_le_add (ih fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (h ⟨m, Nat.lt_succ_self m⟩)

theorem sumFin_add {k : Nat} (f g : Fin k → R) :
    sumFin k (fun i => f i + g i) = sumFin k f + sumFin k g := by
  induction k with
  | zero => simp [sumFin, r_zero_add]
  | succ m ih =>
    unfold sumFin
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    have hrearr : ∀ a1 b1 a2 b2 : R, (a1 + b1) + (a2 + b2) = (a1 + a2) + (b1 + b2) := fun a1 b1 a2 b2 =>
      calc (a1 + b1) + (a2 + b2) = a1 + (b1 + (a2 + b2)) := r_add_assoc _ _ _
        _ = a1 + (a2 + (b1 + b2)) := by rw [← r_add_assoc b1 a2 b2, r_add_comm b1 a2, r_add_assoc]
        _ = (a1 + a2) + (b1 + b2) := (r_add_assoc _ _ _).symm
    exact hrearr _ _ _ _

theorem sumFin_zero {k : Nat} : sumFin k (fun _ => (0 : R)) = 0 := by
  induction k with
  | zero => rfl
  | succ m ih => unfold sumFin; rw [ih, r_zero_add]

theorem sumFin_lookupRawQ (l : List RawQ) :
    sumFin l.length (fun i => rOfQ (lookupRawQ l i.val)) = rOfQ (sumQList l) := by
  induction l with
  | nil => rfl
  | cons r rs ih =>
    -- Prove for general l by reversing? Even simpler: prove sumFin for shift!
    -- Wait: sumFin sums from left to right, sumQList sums from right to left. Both are associative-commutative!
    have hshift : ∀ (k : Nat) (f : Fin (k + 1) → R),
        sumFin (k + 1) f = f ⟨0, Nat.zero_lt_succ k⟩ + sumFin k (fun i => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩) := by
      intro k
      induction k with
      | zero => intro f; change (0 : R) + f ⟨0, Nat.zero_lt_succ 0⟩ = f ⟨0, Nat.zero_lt_succ 0⟩ + 0; rw [r_zero_add, r_add_zero]
      | succ m ih2 =>
        intro f
        unfold sumFin
        rw [ih2 (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
        exact r_add_assoc _ _ _
    rw [List.length_cons, hshift rs.length]
    have h0 : lookupRawQ (r :: rs) 0 = mkQ' r := rfl
    have hs : ∀ i : Fin rs.length, lookupRawQ (r :: rs) (i.val + 1) = lookupRawQ rs i.val := fun _ => rfl
    simp only [h0, hs, ih, sumQList, r_ofQ_add]

noncomputable def codeMu (c : PWLCode) (hc : ValidPWLCode c) : ProbMeasure (codeFM c hc) where
  val A := sumFin (c.n + 1) (fun i => if A i then rOfQ (lookupRawQ c.weights i.val) else 0)
  nonneg A := sumFin_nonneg fun i => by
    by_cases h : A i
    · simp only [h, ↓reduceIte]; exact r_ofQ_le_iff.mpr (hc.2.2.2.2.2.2.2.1 i)
    · simp only [h, ↓reduceIte]; exact r_le_refl 0
  empty := by simp [sumFin_zero]
  univ := by
    simp only [↓reduceIte]
    have hlen : c.weights.length = c.n + 1 := hc.2.2.2.2.2.2.1
    have hsum := sumFin_lookupRawQ c.weights
    rw [hc.2.2.2.2.2.2.2.2] at hsum
    -- Transport along hlen
    have aux : ∀ (k : Nat) (hk : c.weights.length = k),
        sumFin k (fun i => rOfQ (lookupRawQ c.weights i.val)) = rOfQ (sumQList c.weights) := by
      intro k hk; subst hk; exact sumFin_lookupRawQ c.weights
    rw [aux (c.n + 1) hlen, hc.2.2.2.2.2.2.2.2]; rfl
  mono A B _ _ hsub := sumFin_mono fun i => by
    by_cases hA : A i
    · simp only [hA, hsub i hA, ↓reduceIte]; exact r_le_refl _
    · simp only [hA, ↓reduceIte]
      by_cases hB : B i
      · simp only [hB, ↓reduceIte]; exact r_ofQ_le_iff.mpr (hc.2.2.2.2.2.2.2.1 i)
      · simp only [hB, ↓reduceIte]; exact r_le_refl 0
  add_disjoint A B _ _ hdisj := by
    rw [← sumFin_add]
    congr 1; funext i
    by_cases hA : A i
    · have hB : ¬ B i := fun hB => hdisj i ⟨hA, hB⟩
      simp [hA, hB, r_add_zero]
    · by_cases hB : B i
      · simp [hA, hB, r_zero_add]
      · simp [hA, hB, r_zero_add]

noncomputable def codeToMM (c : PWLCode) (hc : ValidPWLCode c) : CompactFuzzyMM :=
  ⟨codeFM c hc, codeFM_isCompact c hc, codeMu c hc⟩

-- The countable dense sequence D_enum : Nat → CompactFuzzyMM
noncomputable def D_enum (k : Nat) : CompactFuzzyMM :=
  if h : ∃ c : PWLCode, encPWL c = k ∧ ValidPWLCode c then
    codeToMM (Classical.choose h) (Classical.choose_spec h).2
  else onePtMM

theorem D_enum_hits (c : PWLCode) (hc : ValidPWLCode c) :
    D_enum (encPWL c) = codeToMM c hc := by
  unfold D_enum
  have hex : ∃ c' : PWLCode, encPWL c' = encPWL c ∧ ValidPWLCode c' := ⟨c, rfl, hc⟩
  simp only [hex, ↓reduceDIte]
  have hspec := Classical.choose_spec hex
  have heq : Classical.choose hex = c := encPWL_inj hspec.1
  have haux : ∀ (c' : PWLCode) (hc' : ValidPWLCode c'), c' = c → codeToMM c' hc' = codeToMM c hc := by
    intro c' hc' hcc; subst hcc; rfl
  exact haux _ hspec.2 heq

-- 5.4. Topological & analytical lemmas: openBall_isOpen and Heine-Cantor on [a, b]
noncomputable def rMin (x y : R) : R := if x ≤ y then x else y

theorem rMin_le_left (x y : R) : rMin x y ≤ x := by
  unfold rMin; by_cases h : x ≤ y
  · simp [h, r_le_refl]
  · simp only [h, ↓reduceIte]; rcases r_le_total x y with h1 | h2; exact absurd h1 h; exact h2

theorem rMin_le_right (x y : R) : rMin x y ≤ y := by
  unfold rMin; by_cases h : x ≤ y
  · simp [h]
  · simp [h, r_le_refl]

theorem lt_rMin {x y z : R} (h1 : z < x) (h2 : z < y) : z < rMin x y := by
  unfold rMin; by_cases h : x ≤ y <;> simp [h, h1, h2]

theorem rAbs_zero : rAbs (0 : R) = 0 := by
  unfold rAbs
  have h0 : -(0 : R) = 0 := by
    change -(rOfQ 0) = rOfQ 0; rw [← r_ofQ_neg]
    apply rExt; intro q; change q < -0 ↔ q < 0
    have : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
    rw [this]
  rw [h0]; exact r_le_antisymm (rMax_le (r_le_refl 0) (r_le_refl 0)) (le_rMax_left 0 0)

theorem rAbs_neg (x : R) : rAbs (-x) = rAbs x := by
  unfold rAbs; rw [r_neg_neg]
  exact r_le_antisymm (rMax_le (le_rMax_right _ _) (le_rMax_left _ _)) (rMax_le (le_rMax_right _ _) (le_rMax_left _ _))

theorem rAbs_sub_symm (x y : R) : rAbs (x - y) = rAbs (y - x) := by
  have e : -(x - y) = y - x := by
    show -(x + -y) = y + -x; rw [r_neg_add, r_neg_neg, r_add_comm]
  rw [← e, rAbs_neg]

theorem rAbs_add_le (x y : R) : rAbs (x + y) ≤ rAbs x + rAbs y := by
  unfold rAbs
  apply rMax_le
  · exact r_add_le_add (le_rMax_left x (-x)) (le_rMax_left y (-y))
  · rw [r_neg_add]; exact r_add_le_add (le_rMax_right x (-x)) (le_rMax_right y (-y))

theorem rAbs_tri (x y z : R) : rAbs (x - z) ≤ rAbs (x - y) + rAbs (y - z) := by
  have e : (x - y) + (y - z) = x - z := by
    show (x + -y) + (y + -z) = x + -z
    calc (x + -y) + (y + -z) = x + (-y + (y + -z)) := r_add_assoc _ _ _
      _ = x + ((-y + y) + -z) := by congr 1; exact (r_add_assoc _ _ _).symm
      _ = x + (0 + -z) := by rw [r_add_comm (-y) y, r_add_neg]
      _ = x + -z := by rw [r_zero_add]
  rw [← e]; exact rAbs_add_le (x - y) (y - z)

theorem openBall_isOpen (X : FuzzyMetricSpace) (x : X.Carrier) {r t : R}
    (ht : (0 : R) < t) : IsOpen X (openBall X x r t) := by
  intro y hy
  unfold openBall at hy
  have hgap : (0 : R) < X.M x y t - (1 - r) := r_sub_pos_iff.mpr hy
  have hgap2 : (0 : R) < qSMul qHalf (X.M x y t - (1 - r)) := by
    rw [← qSMul_zero qHalf]; exact qSMul_strictMono_pos qHalf_pos' hgap
  rcases X.cont x y t ht (qSMul qHalf (X.M x y t - (1 - r))) hgap2 with ⟨delta, hdelta, hcont⟩
  let d := rMin (qSMul qHalf t) (qSMul qHalf delta)
  have hd_pos : (0 : R) < d := lt_rMin
    (by rw [← qSMul_zero qHalf]; exact qSMul_strictMono_pos qHalf_pos' ht)
    (by rw [← qSMul_zero qHalf]; exact qSMul_strictMono_pos qHalf_pos' hdelta)
  have hd_lt_t : d < t := by
    have h1 : qSMul qHalf t < t := by
      have h0 : (0 : R) < qSMul qHalf t := by rw [← qSMul_zero qHalf]; exact qSMul_strictMono_pos qHalf_pos' ht
      have s := r_add_lt_add_right h0 (qSMul qHalf t)
      rw [r_zero_add, qSMul_half_add_self] at s; exact s
    exact r_lt_of_le_of_lt (rMin_le_left _ _) h1
  have hd_lt_delta : d < delta := by
    have h1 : qSMul qHalf delta < delta := by
      have h0 : (0 : R) < qSMul qHalf delta := by rw [← qSMul_zero qHalf]; exact qSMul_strictMono_pos qHalf_pos' hdelta
      have s := r_add_lt_add_right h0 (qSMul qHalf delta)
      rw [r_zero_add, qSMul_half_add_self] at s; exact s
    exact r_lt_of_le_of_lt (rMin_le_right _ _) h1
  have htd_pos : (0 : R) < t - d := r_sub_pos_iff.mpr hd_lt_t
  have htd_abs : rAbs ((t - d) - t) < delta := by
    have e : (t - d) - t = -d := by
      show (t + -d) + -t = -d; rw [r_add_comm t (-d), r_add_assoc, r_add_neg, r_add_zero]
    rw [e, rAbs_neg]
    have hdn : rAbs d = d := by
      unfold rAbs
      have hneg : -d ≤ d := by
        have h0 : -(0 : R) = 0 := by
          change -(rOfQ 0) = rOfQ 0; rw [← r_ofQ_neg]
          apply rExt; intro q; change q < -0 ↔ q < 0
          have : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
          rw [this]
        exact r_le_trans (h0 ▸ r_neg_le_neg (r_le_of_lt hd_pos)) (r_le_of_lt hd_pos)
      exact r_le_antisymm (rMax_le (r_le_refl d) hneg) (le_rMax_left d (-d))
    rw [hdn]; exact hd_lt_delta
  have hm_close := hcont (t - d) htd_pos htd_abs
  rw [rAbs_lt_iff] at hm_close
  -- X.M x y (t - d) > X.M x y t - gap/2 = (1 - r) + gap/2
  have hm_gt : (1 - r) + qSMul qHalf (X.M x y t - (1 - r)) < X.M x y (t - d) := by
    have s := r_add_lt_add_right hm_close.1 (X.M x y t)
    have eR : (X.M x y (t - d) - X.M x y t) + X.M x y t = X.M x y (t - d) := by
      show (X.M x y (t - d) + -(X.M x y t)) + X.M x y t = _
      rw [r_add_assoc, r_add_comm (-(X.M x y t)), r_add_neg, r_add_zero]
    rw [eR] at s
    have eL : -(qSMul qHalf (X.M x y t - (1 - r))) + X.M x y t =
              (1 - r) + qSMul qHalf (X.M x y t - (1 - r)) := by
      let g := X.M x y t - (1 - r)
      have hxy : X.M x y t = (1 - r) + (qSMul qHalf g + qSMul qHalf g) := by
        rw [qSMul_half_add_self]
        show X.M x y t = (1 - r) + (X.M x y t + -(1 - r))
        rw [r_add_comm (X.M x y t), ← r_add_assoc, r_add_neg, r_zero_add]
      calc -(qSMul qHalf g) + X.M x y t
          = -(qSMul qHalf g) + ((1 - r) + (qSMul qHalf g + qSMul qHalf g)) := by rw [hxy]
        _ = (1 - r) + (-(qSMul qHalf g) + (qSMul qHalf g + qSMul qHalf g)) := by
            rw [← r_add_assoc, r_add_comm (-(qSMul qHalf g)) (1 - r), r_add_assoc]
        _ = (1 - r) + qSMul qHalf g := by rw [r_neg_add_cancel_left]
    rw [eL] at s; exact s
  let r' := rMin (rOfQ qHalf) (qSMul qHalf (X.M x y t - (1 - r)))
  have hr'_pos : (0 : R) < r' := lt_rMin (r_ofQ_lt_iff.mpr qHalf_pos') hgap2
  have hr'_lt1 : r' < 1 := r_lt_of_le_of_lt (rMin_le_left _ _) (r_ofQ_lt_iff.mpr qHalf_lt_one)
  refine ⟨r', d, hr'_pos, hr'_lt1, hd_pos, fun z hz => ?_⟩
  unfold openBall at hz ⊢
  have htri := X.tri x y z (t - d) d htd_pos hd_pos
  have et : (t - d) + d = t := by
    show (t + -d) + d = t; rw [r_add_assoc, r_add_comm (-d) d, r_add_neg, r_add_zero]
  rw [et] at htri
  have hr'_le : r' ≤ qSMul qHalf (X.M x y t - (1 - r)) := rMin_le_right _ _
  have hm_gt' : (1 - r) + r' < X.M x y (t - d) :=
    r_lt_of_le_of_lt (r_add_le_add (r_le_refl _) hr'_le) hm_gt
  have hsum := r_add_lt_add_right (r_add_lt_add hm_gt' hz) (-1)
  have eL : (((1 - r) + r') + (1 - r')) + -1 = 1 - r := by
    show (((1 - r) + r') + (1 + -r')) + -1 = 1 - r
    calc (((1 - r) + r') + (1 + -r')) + -1
        = ((1 - r) + (r' + (-r' + 1))) + -1 := by
            congr 1; rw [r_add_assoc, r_add_comm 1 (-r')]
      _ = ((1 - r) + 1) + -1 := by rw [← r_add_assoc r' (-r') 1, r_add_neg, r_zero_add]
      _ = 1 - r := by rw [r_add_assoc, r_add_neg, r_add_zero]
  rw [eL] at hsum
  exact r_lt_of_lt_of_le hsum (r_le_trans le_luk_of_sub htri)

-- Heine-Cantor uniform continuity on [a, b] for ContinuousPos f
theorem heine_cantor {f : R → R} (hf : ContinuousPos f) {a b : R}
    (ha : (0 : R) < a) (hab : a ≤ b) {tol : R} (htol : (0 : R) < tol) :
    ∃ delta : R, (0 : R) < delta ∧
      ∀ u v : R, a ≤ u → u ≤ b → a ≤ v → v ≤ b → rAbs (u - v) < delta → rAbs (f u - f v) < tol := by
  let P : R → Prop := fun x =>
    a ≤ x ∧ x ≤ b ∧ ∃ delta : R, (0 : R) < delta ∧
      ∀ u v : R, a ≤ u → u ≤ x → a ≤ v → v ≤ x → rAbs (u - v) < delta → rAbs (f u - f v) < tol
  have hPa : P a := by
    refine ⟨r_le_refl a, hab, 1, r_ofQ_lt_iff.mpr q_zero_lt_one, fun u v hau hua hav hva _ => ?_⟩
    have hu : u = a := r_le_antisymm hua hau
    have hv : v = a := r_le_antisymm hva hav
    rw [hu, hv, r_sub_eq_add_neg, r_add_neg, rAbs_zero]; exact htol
  have hPne : ∃ x, P x := ⟨a, hPa⟩
  have hPbdd : ∃ M, ∀ x, P x → x ≤ M := ⟨b, fun _ hx => hx.2.1⟩
  let c := rSup P hPne hPbdd
  have ha_le_c : a ≤ c := le_rSup hPa
  have hc_le_b : c ≤ b := rSup_le fun _ hx => hx.2.1
  have hc_pos : (0 : R) < c := r_lt_of_lt_of_le ha ha_le_c
  have htol2 : (0 : R) < qSMul qHalf tol := by
    rw [← qSMul_zero qHalf]; exact qSMul_strictMono_pos qHalf_pos' htol
  rcases hf c hc_pos (qSMul qHalf tol) htol2 with ⟨dc, hdc_pos, hdc⟩
  have hdc2_pos : (0 : R) < qSMul qHalf dc := by
    rw [← qSMul_zero qHalf]; exact qSMul_strictMono_pos qHalf_pos' hdc_pos
  have hdc4_pos : (0 : R) < qSMul qQuarter dc := by
    rw [← qSMul_zero qQuarter]; exact qSMul_strictMono_pos qQuarter_pos hdc_pos
  have hc_sub4_lt : c - qSMul qQuarter dc < c := by
    have s := r_add_lt_add_right (r_neg_lt_neg hdc4_pos) c
    have h0 : -(0 : R) = 0 := by
      change -(rOfQ 0) = rOfQ 0; rw [← r_ofQ_neg]
      apply rExt; intro q; change q < -0 ↔ q < 0
      have : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
      rw [this]
    rw [h0, r_zero_add, r_add_comm _ c] at s; exact s
  rcases exists_lt_of_lt_rSup hc_sub4_lt with ⟨x4, ⟨_, _, dx4, hdx4_pos, hdx4⟩, hcx4⟩
  have h2q4 : qSMul qQuarter dc + qSMul qQuarter dc = qSMul qHalf dc := by
    rw [← qSMul_add_coeff_pos qQuarter_pos qQuarter_pos, qQuarter_add_qQuarter]
  have hq2_lt : qSMul qHalf dc < dc := by
    have s := r_add_lt_add_right hdc2_pos (qSMul qHalf dc)
    rw [r_zero_add, qSMul_half_add_self] at s; exact s
  have hq4_lt_q2 : qSMul qQuarter dc < qSMul qHalf dc := by
    have s := r_add_lt_add_right hdc4_pos (qSMul qQuarter dc)
    rw [r_zero_add, h2q4] at s; exact s
  have hext4 : ∀ y : R, a ≤ y → y ≤ b → y ≤ c + qSMul qQuarter dc → P y := by
    intro y hay hyb hyc
    let d := rMin dx4 (qSMul qQuarter dc)
    have hd_pos : (0 : R) < d := lt_rMin hdx4_pos hdc4_pos
    refine ⟨hay, hyb, d, hd_pos, fun u v hau huy hav hvy huv => ?_⟩
    have hnear4 : ∀ w : R, x4 ≤ w → w ≤ y → rAbs (w - c) < qSMul qHalf dc := by
      intro w hxw hwy
      rw [rAbs_lt_iff]
      constructor
      · have h1 : c - qSMul qQuarter dc < w := r_lt_of_lt_of_le hcx4 hxw
        have s := r_add_lt_add_right h1 (-c)
        have e : (c - qSMul qQuarter dc) + -c = -(qSMul qQuarter dc) := by
          show (c + -(qSMul qQuarter dc)) + -c = _; rw [r_add_comm c, r_add_assoc, r_add_neg, r_add_zero]
        rw [e] at s
        exact r_lt_trans (r_neg_lt_neg hq4_lt_q2) s
      · have h1 : w - c ≤ qSMul qQuarter dc := by
          have s := r_add_le_add_right (r_le_trans hwy hyc) (-c)
          have e : (c + qSMul qQuarter dc) + -c = qSMul qQuarter dc := by
            rw [r_add_comm c, r_add_assoc, r_add_neg, r_add_zero]
          rw [e] at s; exact s
        exact r_lt_of_le_of_lt h1 hq4_lt_q2
    by_cases hu : u ≤ x4
    · by_cases hv : v ≤ x4
      · exact hdx4 u v hau hu hav hv (r_lt_of_lt_of_le huv (rMin_le_left _ _))
      · have hxv : x4 ≤ v := by rcases r_lt_or_ge x4 v with h | h; exact r_le_of_lt h; exact absurd h hv
        have hvc : rAbs (v - c) < qSMul qHalf dc := hnear4 v hxv hvy
        have huc : rAbs (u - c) < dc := by
          have ht := rAbs_tri u v c
          have huv' : rAbs (u - v) < qSMul qQuarter dc := r_lt_of_lt_of_le huv (rMin_le_right _ _)
          have hsum := r_add_lt_add (r_lt_trans huv' hq4_lt_q2) hvc
          rw [qSMul_half_add_self] at hsum
          exact r_lt_of_le_of_lt ht hsum
        have hf1 := hdc u (r_lt_of_lt_of_le ha hau) huc
        have hf2 := hdc v (r_lt_of_lt_of_le ha hav) (r_lt_trans hvc hq2_lt)
        rw [rAbs_sub_symm (f v) (f c)] at hf2
        have hsum := r_add_lt_add hf1 hf2
        rw [qSMul_half_add_self] at hsum
        exact r_lt_of_le_of_lt (rAbs_tri (f u) (f c) (f v)) hsum
    · have hxu : x4 ≤ u := by rcases r_lt_or_ge x4 u with h | h; exact r_le_of_lt h; exact absurd h hu
      have huc : rAbs (u - c) < qSMul qHalf dc := hnear4 u hxu huy
      have hvc : rAbs (v - c) < dc := by
        have ht := rAbs_tri v u c
        rw [rAbs_sub_symm v u] at ht
        have huv' : rAbs (u - v) < qSMul qQuarter dc := r_lt_of_lt_of_le huv (rMin_le_right _ _)
        have hsum := r_add_lt_add (r_lt_trans huv' hq4_lt_q2) huc
        rw [qSMul_half_add_self] at hsum
        exact r_lt_of_le_of_lt ht hsum
      have hf1 := hdc u (r_lt_of_lt_of_le ha hau) (r_lt_trans huc hq2_lt)
      have hf2 := hdc v (r_lt_of_lt_of_le ha hav) hvc
      rw [rAbs_sub_symm (f v) (f c)] at hf2
      have hsum := r_add_lt_add hf1 hf2
      rw [qSMul_half_add_self] at hsum
      exact r_lt_of_le_of_lt (rAbs_tri (f u) (f c) (f v)) hsum
  have hc_eq_b : c = b := by
    apply r_le_antisymm hc_le_b
    rcases r_lt_or_ge c b with hlt | hge
    · exfalso
      let y := rMin b (c + qSMul qQuarter dc)
      have hy_gt_c : c < y := lt_rMin hlt (by
        have s := r_add_lt_add_right hdc4_pos c; rw [r_zero_add, r_add_comm] at s; exact s)
      have hPy : P y := hext4 y (r_le_trans ha_le_c (r_le_of_lt hy_gt_c)) (rMin_le_left _ _) (rMin_le_right _ _)
      exact r_not_lt_self c (r_lt_of_lt_of_le hy_gt_c (le_rSup hPy))
    · exact hge
  have hPb : P b := hext4 b hab (r_le_refl b) (by
    rw [← hc_eq_b]
    have s := r_add_le_add_right (r_le_of_lt hdc4_pos) c; rw [r_zero_add, r_add_comm] at s; exact s)
  exact hPb.2.2

-- Universal Lukasiewicz scaling lemma:
-- If a <= 1, b <= 1, a + b - 1 <= c, and 0 < lam < 1, then a + qSMul lam b - 1 <= qSMul lam c.
theorem luk_scale_lemma {a b c : R} (ha : a ≤ 1) (htri : a + b - 1 ≤ c)
    {lam : Q} (hlam0 : (0 : Q) < lam) (hlam1 : lam < 1) :
    a + qSMul lam b - 1 ≤ qSMul lam c := by
  have hd : (0 : Q) < 1 - lam := q_sub_pos_iff.mpr hlam1
  have hsum : lam + (1 - lam) = 1 := by
    show lam + (1 + -lam) = 1; rw [q_add_comm 1 (-lam), ← q_add_assoc, q_add_neg, q_zero_add]
  rcases r_le_total c b with hcb | hbc
  · -- Case 1: c <= b. Then a + lam*b - 1 = (a + b - 1) - (1-lam)*b <= c - (1-lam)*c = lam*c.
    have hb_eq : b = qSMul lam b + qSMul (1 - lam) b := by
      rw [← qSMul_add_coeff_pos hlam0 hd, hsum, qSMul_one]
    have hc_eq : c = qSMul lam c + qSMul (1 - lam) c := by
      rw [← qSMul_add_coeff_pos hlam0 hd, hsum, qSMul_one]
    have h1 : qSMul (1 - lam) c ≤ qSMul (1 - lam) b := qSMul_mono_pos hd hcb
    -- (a + lam*b - 1) + (1-lam)*c <= (a + lam*b - 1) + (1-lam)*b = a + b - 1 <= c = lam*c + (1-lam)*c
    have hstep : (a + qSMul lam b - 1) + qSMul (1 - lam) c ≤ qSMul lam c + qSMul (1 - lam) c := by
      have s1 := r_add_le_add (r_le_refl (a + qSMul lam b - 1)) h1
      have e1 : (a + qSMul lam b - 1) + qSMul (1 - lam) b = a + b - 1 := by
        show ((a + qSMul lam b) + -1) + qSMul (1 - lam) b = (a + b) + -1
        calc ((a + qSMul lam b) + -1) + qSMul (1 - lam) b
            = (a + qSMul lam b) + (-1 + qSMul (1 - lam) b) := r_add_assoc _ _ _
          _ = (a + qSMul lam b) + (qSMul (1 - lam) b + -1) := by rw [r_add_comm (-1)]
          _ = ((a + qSMul lam b) + qSMul (1 - lam) b) + -1 := (r_add_assoc _ _ _).symm
          _ = (a + (qSMul lam b + qSMul (1 - lam) b)) + -1 := by congr 1; exact r_add_assoc _ _ _
          _ = (a + b) + -1 := by rw [← hb_eq]
      rw [e1] at s1
      rw [← hc_eq]
      exact r_le_trans s1 htri
    have hfin := r_add_le_add_right hstep (-(qSMul (1 - lam) c))
    rw [r_add_assoc, r_add_neg, r_add_zero, r_add_assoc, r_add_neg, r_add_zero] at hfin
    exact hfin
  · -- Case 2: b <= c. Then a + lam*b - 1 <= 1 + lam*b - 1 = lam*b <= lam*c.
    have h1 : a + qSMul lam b - 1 ≤ 1 + qSMul lam b - 1 :=
      r_add_le_add_right (r_add_le_add ha (r_le_refl _)) (-1)
    have e : 1 + qSMul lam b - 1 = qSMul lam b := by
      show (1 + qSMul lam b) + -1 = _; rw [r_add_comm 1, r_add_assoc, r_add_neg, r_add_zero]
    rw [e] at h1
    exact r_le_trans h1 (qSMul_mono_pos hlam0 hbc)

-- 5.5. Single-space embedding Z = X.Carrier ⊕ Fin (n + 1)
noncomputable def combinedM (X : FuzzyMetricSpace) (n : Nat) (pts : Fin (n + 1) → X.Carrier)
    (lam : Q) (M3 : Fin (n + 1) → Fin (n + 1) → R → R)
    (u v : Sum X.Carrier (Fin (n + 1))) (t : R) : R :=
  match u, v with
  | Sum.inl x, Sum.inl y => X.M x y t
  | Sum.inr i, Sum.inr j => M3 i j t
  | Sum.inl x, Sum.inr j => qSMul lam (X.M x (pts j) t)
  | Sum.inr i, Sum.inl y => qSMul lam (X.M (pts i) y t)

theorem qSMul_cont_pos {c : Q} (hc : (0 : Q) < c) {f : R → R} (hf : ContinuousPos f) :
    ContinuousPos (fun t => qSMul c (f t)) := by
  have hcne : c ≠ 0 := fun h0 => hc.2 h0.symm
  intro t0 ht0 eps heps
  have heps' : (0 : R) < qSMul (qInv c) eps := by
    rw [← qSMul_zero (qInv c)]; exact qSMul_strictMono_pos (q_inv_pos hc) heps
  rcases hf t0 ht0 (qSMul (qInv c) eps) heps' with ⟨delta, hdelta, hcont⟩
  refine ⟨delta, hdelta, fun t ht hdt => ?_⟩
  have hce : qSMul c (qSMul (qInv c) eps) = eps := by
    rw [← qSMul_assoc_pos hc (q_inv_pos hc), q_mul_inv c hcne, qSMul_one]
  have hf_lt := hcont t ht hdt
  rw [rAbs_lt_iff] at hf_lt ⊢
  rw [← qSMul_sub_pos hc]
  constructor
  · have s := qSMul_strictMono_pos hc hf_lt.1
    rw [qSMul_neg_pos hc, hce] at s; exact s
  · have s := qSMul_strictMono_pos hc hf_lt.2
    rw [hce] at s; exact s

theorem combinedFM_tri (X : FuzzyMetricSpace) (n : Nat) (pts : Fin (n + 1) → X.Carrier)
    (eta : Q) (heta0 : (0 : Q) < eta) (heta_lt : eta < qQuarter)
    (M3 : Fin (n + 1) → Fin (n + 1) → R → R)
    (hM3_self : ∀ i t, (0 : R) < t → M3 i i t = 1)
    (hM3_symm : ∀ i j t, (0 : R) < t → M3 i j t = M3 j i t)
    (hM3_cont : ∀ i j, ContinuousPos (M3 i j))
    (hM3_nondec : ∀ i j t s, (0 : R) < t → t ≤ s → M3 i j t ≤ M3 i j s)
    (hM3_win : ∀ i j : Fin (n + 1), i ≠ j → ∀ t : R, (0 : R) < t →
      rOfQ (eta / 2) + qSMul (1 - 2 * eta) (X.M (pts i) (pts j) t) ≤ M3 i j t ∧
      M3 i j t ≤ rOfQ eta + qSMul (1 - 2 * eta) (X.M (pts i) (pts j) t)) :
    (∀ u v t, (0 : R) < t → (0 : R) < combinedM X n pts (1 - 2 * eta) M3 u v t) ∧
    (∀ u v t, (0 : R) < t → combinedM X n pts (1 - 2 * eta) M3 u v t ≤ 1) ∧
    (∀ u v t, (0 : R) < t → (combinedM X n pts (1 - 2 * eta) M3 u v t = 1 ↔ u = v)) ∧
    (∀ u v t, (0 : R) < t → combinedM X n pts (1 - 2 * eta) M3 u v t = combinedM X n pts (1 - 2 * eta) M3 v u t) ∧
    (∀ u v w t s, (0 : R) < t → (0 : R) < s →
      luk (combinedM X n pts (1 - 2 * eta) M3 u v t) (combinedM X n pts (1 - 2 * eta) M3 v w s) ≤
      combinedM X n pts (1 - 2 * eta) M3 u w (t + s)) ∧
    (∀ u v, ContinuousPos (combinedM X n pts (1 - 2 * eta) M3 u v)) := by
  let lam : Q := 1 - 2 * eta
  have h2eta_lt1 : 2 * eta < 1 := by
    have h1 := q_mul_lt_mul_of_pos_right heta_lt q_zero_lt_two
    rw [q_mul_comm] at h1
    have e : qQuarter * 2 = qHalf := by apply qSound; unfold rawEq rawMul; simp
    rw [e] at h1; exact q_lt_trans h1 qHalf_lt_one
  have hlam0 : (0 : Q) < lam := q_sub_pos_iff.mpr h2eta_lt1
  have hlam1 : lam < 1 := by
    have h2e : (0 : Q) < 2 * eta := q_mul_pos q_zero_lt_two heta0
    have s := q_add_lt_add_right (q_neg_lt_neg h2e) 1
    have h0 : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
    rw [h0, q_zero_add, q_add_comm _ 1] at s; exact s
  have hlam_lt_one_r : ∀ v : R, v ≤ 1 → qSMul lam v < 1 := by
    intro v hv
    have h1 := qSMul_mono_pos hlam0 hv
    have e1 : qSMul lam (1 : R) = rOfQ lam := by
      change qSMul lam (rOfQ 1) = rOfQ lam; rw [qSMul_ofQ_pos hlam0, q_mul_one]
    rw [e1] at h1
    exact r_lt_of_le_of_lt h1 (r_ofQ_lt_iff.mpr hlam1)
  have hM3_pos : ∀ i j t, (0 : R) < t → (0 : R) < M3 i j t := by
    intro i j t ht
    by_cases hij : i = j
    · subst hij; rw [hM3_self i t ht]; exact r_ofQ_lt_iff.mpr q_zero_lt_one
    · have hlo := (hM3_win i j hij t ht).1
      have he2 : (0 : R) < rOfQ (eta / 2) := r_ofQ_lt_iff.mpr (q_mul_pos heta0 q_half_pos)
      have hnn : (0 : R) ≤ qSMul lam (X.M (pts i) (pts j) t) := by
        rw [← qSMul_zero lam]; exact qSMul_mono_pos hlam0 (r_le_of_lt (X.pos _ _ t ht))
      have s := r_add_lt_add_right he2 (qSMul lam (X.M (pts i) (pts j) t))
      rw [r_zero_add] at s
      exact r_lt_of_le_of_lt hnn (r_lt_of_lt_of_le s hlo)
  have hM3_lt1 : ∀ i j, i ≠ j → ∀ t, (0 : R) < t → M3 i j t < 1 := by
    intro i j hij t ht
    have hhi := (hM3_win i j hij t ht).2
    have h1 : qSMul lam (X.M (pts i) (pts j) t) ≤ rOfQ lam := by
      have s := qSMul_mono_pos hlam0 (X.le_one (pts i) (pts j) t ht)
      have e : qSMul lam (1 : R) = rOfQ lam := by
        change qSMul lam (rOfQ 1) = rOfQ lam; rw [qSMul_ofQ_pos hlam0, q_mul_one]
      rw [e] at s; exact s
    have h2 : rOfQ eta + qSMul lam (X.M (pts i) (pts j) t) ≤ rOfQ (eta + lam) := by
      rw [r_ofQ_add]; exact r_add_le_add (r_le_refl _) h1
    have h3 : eta + lam < 1 := by
      have heq : eta + lam = 1 - eta := by
        show eta + (1 + -(2 * eta)) = 1 + -eta
        have h2e : 2 * eta = eta + eta := by
          have h2 : (2 : Q) = 1 + 1 := by apply qSound; unfold rawEq rawAdd; simp
          rw [h2, q_add_mul, q_one_mul]
        rw [h2e, q_neg_add]
        calc eta + (1 + (-eta + -eta)) = 1 + (eta + (-eta + -eta)) := by
              rw [← q_add_assoc, q_add_comm eta 1, q_add_assoc]
          _ = 1 + -eta := by congr 1; rw [← q_add_assoc, q_add_neg, q_zero_add]
      rw [heq]
      have s := q_add_lt_add_right (q_neg_lt_neg heta0) 1
      have h0 : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
      rw [h0, q_zero_add, q_add_comm _ 1] at s; exact s
    exact r_lt_of_le_of_lt (r_le_trans hhi h2) (r_ofQ_lt_iff.mpr h3)
  have hM3_le1 : ∀ i j t, (0 : R) < t → M3 i j t ≤ 1 := by
    intro i j t ht
    by_cases hij : i = j
    · subst hij; rw [hM3_self i t ht]; exact r_le_refl 1
    · exact r_le_of_lt (hM3_lt1 i j hij t ht)
  -- Helper: ((eta + lam*a) + (eta + lam*b)) + -1 = lam*(a + b - 1)
  have halg1 : ∀ a b : R, ((rOfQ eta + qSMul lam a) + (rOfQ eta + qSMul lam b)) + -1 = qSMul lam (a + b - 1) := by
    intro a b
    have h2e : rOfQ eta + rOfQ eta - 1 = -(rOfQ lam) := by
      change rOfQ eta + rOfQ eta - rOfQ 1 = -(rOfQ lam)
      rw [← r_ofQ_add, ← r_ofQ_sub, ← r_ofQ_neg]
      apply congrArg rOfQ
      show (eta + eta) + -1 = -(1 + -(2 * eta))
      rw [q_neg_add, q_neg_neg]
      have h2 : 2 * eta = eta + eta := by
        have h2' : (2 : Q) = 1 + 1 := by apply qSound; unfold rawEq rawAdd; simp
        rw [h2', q_add_mul, q_one_mul]
      rw [h2, q_add_comm (-1)]
    have hlam_1 : qSMul lam (1 : R) = rOfQ lam := by
      change qSMul lam (rOfQ 1) = rOfQ lam; rw [qSMul_ofQ_pos hlam0, q_mul_one]
    rw [qSMul_sub_pos hlam0, qSMul_add_pos hlam0, hlam_1]
    show ((rOfQ eta + qSMul lam a) + (rOfQ eta + qSMul lam b)) + -1 = (qSMul lam a + qSMul lam b) + -(rOfQ lam)
    rw [← h2e]
    show ((rOfQ eta + qSMul lam a) + (rOfQ eta + qSMul lam b)) + -1 =
         (qSMul lam a + qSMul lam b) + ((rOfQ eta + rOfQ eta) + -1)
    let e := rOfQ eta; let x := qSMul lam a; let y := qSMul lam b
    have h1 : (e + x) + (e + y) = (x + y) + (e + e) := by
      calc (e + x) + (e + y) = (x + e) + (e + y) := by rw [r_add_comm e x]
        _ = x + (e + (e + y)) := r_add_assoc _ _ _
        _ = x + ((e + e) + y) := by congr 1; exact (r_add_assoc _ _ _).symm
        _ = x + (y + (e + e)) := by rw [r_add_comm (e + e) y]
        _ = (x + y) + (e + e) := (r_add_assoc _ _ _).symm
    rw [h1, r_add_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v t ht
    cases u <;> cases v <;> simp only [combinedM]
    · exact X.pos _ _ t ht
    · rw [← qSMul_zero lam]; exact qSMul_strictMono_pos hlam0 (X.pos _ _ t ht)
    · rw [← qSMul_zero lam]; exact qSMul_strictMono_pos hlam0 (X.pos _ _ t ht)
    · exact hM3_pos _ _ t ht
  · intro u v t ht
    cases u <;> cases v <;> simp only [combinedM]
    · exact X.le_one _ _ t ht
    · exact r_le_of_lt (hlam_lt_one_r _ (X.le_one _ _ t ht))
    · exact r_le_of_lt (hlam_lt_one_r _ (X.le_one _ _ t ht))
    · exact hM3_le1 _ _ t ht
  · intro u v t ht
    cases u <;> cases v <;> simp only [combinedM]
    · exact ⟨fun h => congrArg Sum.inl ((X.eq_one_iff _ _ t ht).mp h),
             fun h => (X.eq_one_iff _ _ t ht).mpr (Sum.inl.inj h)⟩
    · exact ⟨fun h => absurd (h ▸ hlam_lt_one_r _ (X.le_one _ _ t ht)) (r_not_lt_self _), fun h => nomatch h⟩
    · exact ⟨fun h => absurd (h ▸ hlam_lt_one_r _ (X.le_one _ _ t ht)) (r_not_lt_self _), fun h => nomatch h⟩
    · rename_i i j
      constructor
      · intro h
        by_cases hij : i = j
        · exact congrArg Sum.inr hij
        · exact absurd (h ▸ hM3_lt1 i j hij t ht) (r_not_lt_self _)
      · intro h; rw [Sum.inr.inj h]; exact hM3_self j t ht
  · intro u v t ht
    cases u <;> cases v <;> simp only [combinedM]
    · exact X.symm _ _ t ht
    · rw [X.symm _ _ t ht]
    · rw [X.symm _ _ t ht]
    · exact hM3_symm _ _ t ht
  · intro u v w t s ht hs
    have hts : t ≤ t + s := by
      have := r_add_le_add_right (r_le_of_lt hs) t; rw [r_zero_add, r_add_comm] at this; exact this
    have hst : s ≤ t + s := by
      have := r_add_le_add_right (r_le_of_lt ht) s; rw [r_zero_add] at this; exact this
    have hts_pos : (0 : R) < t + s := by
      have := r_add_lt_add ht hs; rw [r_zero_add] at this; exact this
    have he_nn : (0 : R) ≤ rOfQ eta := r_le_of_lt (r_ofQ_lt_iff.mpr heta0)
    have he2_nn : (0 : R) ≤ rOfQ (eta / 2) := r_le_of_lt (r_ofQ_lt_iff.mpr (q_mul_pos heta0 q_half_pos))
    have hlam_nn : ∀ x y u, (0 : R) < u → (0 : R) ≤ qSMul lam (X.M x y u) := fun x y u hu => by
      rw [← qSMul_zero lam]; exact qSMul_mono_pos hlam0 (r_le_of_lt (X.pos x y u hu))
    cases u <;> cases v <;> cases w <;> simp only [combinedM]
    -- Case 1: inl, inl, inl
    · exact X.tri _ _ _ t s ht hs
    -- Case 2: inl x, inl y, inr k
    · apply rMax_le _ (hlam_nn _ _ _ hts_pos)
      exact luk_scale_lemma (X.le_one _ _ t ht) (r_le_trans le_luk_of_sub (X.tri _ _ _ t s ht hs)) hlam0 hlam1
    -- Case 3: inl x, inr j, inl z
    · rename_i x j z
      apply rMax_le _ (r_le_of_lt (X.pos x z (t + s) hts_pos))
      have h1 := qSMul_le_self_of_le_one hlam0 hlam1.1 (r_le_of_lt (X.pos x (pts j) t ht))
      have h2 := qSMul_le_self_of_le_one hlam0 hlam1.1 (r_le_of_lt (X.pos (pts j) z s hs))
      exact r_le_trans (r_add_le_add_right (r_add_le_add h1 h2) (-1)) (r_le_trans le_luk_of_sub (X.tri x (pts j) z t s ht hs))
    -- Case 4: inl x, inr j, inr k
    · rename_i x j k
      by_cases hjk : j = k
      · subst hjk; rw [hM3_self j s hs, luk_one_right _ (hlam_nn _ _ t ht)]
        exact qSMul_mono_pos hlam0 (fm_nondec X x (pts j) ht hts)
      · apply rMax_le _ (hlam_nn _ _ _ hts_pos)
        have hhi := (hM3_win j k hjk s hs).2
        have htri := r_le_trans le_luk_of_sub (X.tri x (pts j) (pts k) t s ht hs)
        have h1 : qSMul lam (X.M x (pts j) t) ≤ rOfQ eta + qSMul lam (X.M x (pts j) t) := by
          have := r_add_le_add_right he_nn (qSMul lam (X.M x (pts j) t)); rw [r_zero_add] at this; exact this
        have h2 := r_add_le_add_right (r_add_le_add h1 hhi) (-1)
        rw [halg1] at h2
        exact r_le_trans h2 (qSMul_mono_pos hlam0 htri)
    -- Case 5: inr i, inl y, inl z
    · rename_i i y z
      apply rMax_le _ (hlam_nn (pts i) z (t + s) hts_pos)
      rw [r_add_comm, X.symm (pts i) y t ht, X.symm (pts i) z (t + s) hts_pos]
      exact luk_scale_lemma (X.le_one y z s hs) (by
        rw [X.symm y z s hs, r_add_comm]; exact r_le_trans le_luk_of_sub (by
          have := X.tri z y (pts i) s t hs ht; rw [r_add_comm s t, luk_comm] at this; exact this)) hlam0 hlam1
    -- Case 6: inr i, inl y, inr k
    · rename_i i y k
      by_cases hik : i = k
      · subst hik; rw [hM3_self i (t + s) hts_pos]
        apply rMax_le _ (r_le_of_lt (r_ofQ_lt_iff.mpr q_zero_lt_one))
        rw [r_sub_le_iff]
        exact r_add_le_add (r_le_of_lt (hlam_lt_one_r _ (X.le_one _ _ t ht)))
                           (r_le_of_lt (hlam_lt_one_r _ (X.le_one _ _ s hs)))
      · apply rMax_le _ (r_le_of_lt (hM3_pos i k (t + s) hts_pos))
        have hlo := (hM3_win i k hik (t + s) hts_pos).1
        have htri := r_le_trans le_luk_of_sub (X.tri (pts i) y (pts k) t s ht hs)
        have h1 : qSMul lam (X.M (pts i) y t) ≤ rOfQ eta + qSMul lam (X.M (pts i) y t) := by
          have := r_add_le_add_right he_nn (qSMul lam (X.M (pts i) y t)); rw [r_zero_add] at this; exact this
        have h2 : qSMul lam (X.M y (pts k) s) ≤ rOfQ eta + qSMul lam (X.M y (pts k) s) := by
          have := r_add_le_add_right he_nn (qSMul lam (X.M y (pts k) s)); rw [r_zero_add] at this; exact this
        have h3 := r_add_le_add_right (r_add_le_add h1 h2) (-1)
        rw [halg1] at h3
        have h4 : qSMul lam (X.M (pts i) (pts k) (t + s)) ≤ rOfQ (eta / 2) + qSMul lam (X.M (pts i) (pts k) (t + s)) := by
          have := r_add_le_add_right he2_nn (qSMul lam (X.M (pts i) (pts k) (t + s))); rw [r_zero_add] at this; exact this
        exact r_le_trans h3 (r_le_trans (qSMul_mono_pos hlam0 htri) (r_le_trans h4 hlo))
    -- Case 7: inr i, inr j, inl z
    · rename_i i j z
      by_cases hij : i = j
      · subst hij; rw [hM3_self i t ht, luk_comm, luk_one_right _ (hlam_nn _ _ s hs)]
        exact qSMul_mono_pos hlam0 (fm_nondec X (pts i) z hs hst)
      · apply rMax_le _ (hlam_nn _ _ _ hts_pos)
        have hhi := (hM3_win i j hij t ht).2
        have htri := r_le_trans le_luk_of_sub (X.tri (pts i) (pts j) z t s ht hs)
        have h1 : qSMul lam (X.M (pts j) z s) ≤ rOfQ eta + qSMul lam (X.M (pts j) z s) := by
          have := r_add_le_add_right he_nn (qSMul lam (X.M (pts j) z s)); rw [r_zero_add] at this; exact this
        have h2 := r_add_le_add_right (r_add_le_add hhi h1) (-1)
        rw [halg1] at h2
        exact r_le_trans h2 (qSMul_mono_pos hlam0 htri)
    -- Case 8: inr i, inr j, inr k
    · rename_i i j k
      by_cases hik : i = k
      · subst hik; rw [hM3_self i (t + s) hts_pos]
        apply rMax_le _ (r_le_of_lt (r_ofQ_lt_iff.mpr q_zero_lt_one))
        rw [r_sub_le_iff]; exact r_add_le_add (hM3_le1 i j t ht) (hM3_le1 j i s hs)
      · by_cases hij : i = j
        · subst hij; rw [hM3_self i t ht, luk_comm, luk_one_right _ (r_le_of_lt (hM3_pos i k s hs))]
          exact hM3_nondec i k s (t + s) hs hst
        · by_cases hjk : j = k
          · subst hjk; rw [hM3_self j s hs, luk_one_right _ (r_le_of_lt (hM3_pos i j t ht))]
            exact hM3_nondec i j t (t + s) ht hts
          · apply rMax_le _ (r_le_of_lt (hM3_pos i k (t + s) hts_pos))
            have hhi1 := (hM3_win i j hij t ht).2
            have hhi2 := (hM3_win j k hjk s hs).2
            have hlo := (hM3_win i k hik (t + s) hts_pos).1
            have htri := r_le_trans le_luk_of_sub (X.tri (pts i) (pts j) (pts k) t s ht hs)
            have h2 := r_add_le_add_right (r_add_le_add hhi1 hhi2) (-1)
            rw [halg1] at h2
            have h4 : qSMul lam (X.M (pts i) (pts k) (t + s)) ≤ rOfQ (eta / 2) + qSMul lam (X.M (pts i) (pts k) (t + s)) := by
              have := r_add_le_add_right he2_nn (qSMul lam (X.M (pts i) (pts k) (t + s))); rw [r_zero_add] at this; exact this
            exact r_le_trans h2 (r_le_trans (qSMul_mono_pos hlam0 htri) (r_le_trans h4 hlo))
  · intro u v
    cases u <;> cases v
    · exact X.cont _ _
    · exact qSMul_cont_pos hlam0 (X.cont _ _)
    · exact qSMul_cont_pos hlam0 (X.cont _ _)
    · exact hM3_cont _ _

noncomputable def combinedFM (X : FuzzyMetricSpace) (n : Nat) (pts : Fin (n + 1) → X.Carrier)
    (eta : Q) (heta0 : (0 : Q) < eta) (heta_lt : eta < qQuarter)
    (M3 : Fin (n + 1) → Fin (n + 1) → R → R)
    (hM3_self : ∀ i t, (0 : R) < t → M3 i i t = 1)
    (hM3_symm : ∀ i j t, (0 : R) < t → M3 i j t = M3 j i t)
    (hM3_cont : ∀ i j, ContinuousPos (M3 i j))
    (hM3_nondec : ∀ i j t s, (0 : R) < t → t ≤ s → M3 i j t ≤ M3 i j s)
    (hM3_win : ∀ i j : Fin (n + 1), i ≠ j → ∀ t : R, (0 : R) < t →
      rOfQ (eta / 2) + qSMul (1 - 2 * eta) (X.M (pts i) (pts j) t) ≤ M3 i j t ∧
      M3 i j t ≤ rOfQ eta + qSMul (1 - 2 * eta) (X.M (pts i) (pts j) t)) :
    FuzzyMetricSpace where
  Carrier := Sum X.Carrier (Fin (n + 1))
  M := combinedM X n pts (1 - 2 * eta) M3
  pos := (combinedFM_tri X n pts eta heta0 heta_lt M3 hM3_self hM3_symm hM3_cont hM3_nondec hM3_win).1
  le_one := (combinedFM_tri X n pts eta heta0 heta_lt M3 hM3_self hM3_symm hM3_cont hM3_nondec hM3_win).2.1
  eq_one_iff := (combinedFM_tri X n pts eta heta0 heta_lt M3 hM3_self hM3_symm hM3_cont hM3_nondec hM3_win).2.2.1
  symm := (combinedFM_tri X n pts eta heta0 heta_lt M3 hM3_self hM3_symm hM3_cont hM3_nondec hM3_win).2.2.2.1
  tri := (combinedFM_tri X n pts eta heta0 heta_lt M3 hM3_self hM3_symm hM3_cont hM3_nondec hM3_win).2.2.2.2.1
  cont := (combinedFM_tri X n pts eta heta0 heta_lt M3 hM3_self hM3_symm hM3_cont hM3_nondec hM3_win).2.2.2.2.2

-- 5.6. Finite net & disjoint Borel partition of a compact fuzzy mm-space
theorem isBorel_and {X : FuzzyMetricSpace} {A B : X.Carrier → Prop}
    (hA : IsBorel X A) (hB : IsBorel X B) : IsBorel X (fun x => A x ∧ B x) := by
  have h1 : IsBorel X (fun x => ∃ n : Nat, (if n = 0 then (fun y => ¬ A y) else (fun y => ¬ B y)) x) :=
    IsBorel.iUnion fun n => by by_cases h : n = 0 <;> simp [h, IsBorel.compl hA, IsBorel.compl hB]
  exact isBorel_ext (IsBorel.compl h1) fun x => by
    constructor
    · intro h
      refine ⟨Classical.byContradiction fun hna => h ⟨0, by simp [hna]⟩,
              Classical.byContradiction fun hnb => h ⟨1, by simp [hnb]⟩⟩
    · rintro ⟨ha, hb⟩ ⟨n, hn⟩
      by_cases h0 : n = 0
      · simp [h0] at hn; exact hn ha
      · simp [h0] at hn; exact hn hb

theorem isBorel_or {X : FuzzyMetricSpace} {A B : X.Carrier → Prop}
    (hA : IsBorel X A) (hB : IsBorel X B) : IsBorel X (fun x => A x ∨ B x) := by
  have h1 : IsBorel X (fun x => ∃ n : Nat, (if n = 0 then A else B) x) :=
    IsBorel.iUnion fun n => by by_cases h : n = 0 <;> simp [h, hA, hB]
  exact isBorel_ext h1 fun x => by
    constructor
    · rintro ⟨n, hn⟩
      by_cases h0 : n = 0
      · simp [h0] at hn; exact Or.inl hn
      · simp [h0] at hn; exact Or.inr hn
    · rintro (ha | hb)
      · exact ⟨0, by simp [ha]⟩
      · exact ⟨1, by simp [hb]⟩

theorem finite_net_partition (X : CompactFuzzyMM) {eta : Q} (heta0 : (0 : Q) < eta)
    {t0 : R} (ht0 : (0 : R) < t0) :
    ∃ (n : Nat) (pts : Fin (n + 1) → X.space.Carrier) (E : Fin (n + 1) → X.space.Carrier → Prop),
      (∀ i, IsBorel X.space (E i)) ∧
      (∀ i x, E i x → openBall X.space (pts i) (rOfQ eta) t0 x) ∧
      (∀ i j x, E i x → E j x → i = j) ∧
      (∀ x, ∃ i, E i x) ∧
      (∀ A, IsBorel X.space A → X.mu.val A = sumFin (n + 1) (fun i => X.mu.val (fun x => A x ∧ E i x))) := by
  -- Open cover by balls B(x, eta, t0)
  have hopen : ∀ x : X.space.Carrier, IsOpen X.space (openBall X.space x (rOfQ eta) t0) :=
    fun x => openBall_isOpen X.space x ht0
  have hcov : ∀ x : X.space.Carrier, ∃ y, openBall X.space y (rOfQ eta) t0 x := by
    intro x; refine ⟨x, ?_⟩
    unfold openBall; rw [fm_self X.space x ht0]
    have heta_r : (0 : R) < rOfQ eta := r_ofQ_lt_iff.mpr heta0
    have s := r_add_lt_add_right (r_neg_lt_neg heta_r) 1
    have h0 : -(0 : R) = 0 := by
      change -(rOfQ 0) = rOfQ 0; rw [← r_ofQ_neg]
      apply rExt; intro q; change q < -0 ↔ q < 0
      have : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
      rw [this]
    rw [h0, r_zero_add, r_add_comm _ 1] at s; exact s
  rcases X.compact X.space.Carrier (fun y => openBall X.space y (rOfQ eta) t0) hopen hcov with ⟨L, hL⟩
  -- X is nonempty because mu(True) = 1 ≠ 0 = mu(False)
  have hL_ne : L ≠ [] := by
    intro hnil; subst hnil
    have hfalse : ∀ x : X.space.Carrier, False := fun x => by
      rcases hL x with ⟨y, hy, _⟩; exact nomatch hy
    have heq : (fun _ : X.space.Carrier => True) = (fun _ : X.space.Carrier => False) :=
      funext fun x => propext ⟨fun _ => hfalse x, False.elim⟩
    have h10 : (1 : R) = 0 := by rw [← X.mu.univ, heq, X.mu.empty]
    have h01 : (0 : R) < 1 := r_ofQ_lt_iff.mpr q_zero_lt_one
    rw [h10] at h01; exact r_not_lt_self 0 h01
  cases hL_eq : L with
  | nil => exact absurd hL_eq hL_ne
  | cons x0 xs =>
    let n := xs.length
    let pts : Fin (n + 1) → X.space.Carrier := fun i => (x0 :: xs).get ⟨i.val, i.isLt⟩
    let B : Fin (n + 1) → X.space.Carrier → Prop := fun i => openBall X.space (pts i) (rOfQ eta) t0
    let E : Fin (n + 1) → X.space.Carrier → Prop :=
      fun i x => B i x ∧ ∀ j : Fin (n + 1), j.val < i.val → ¬ B j x
    have hB_bor : ∀ i, IsBorel X.space (B i) := fun i => IsBorel.of_open (hopen (pts i))
    have hE_bor : ∀ i, IsBorel X.space (E i) := by
      intro i
      -- ∀ j < i, ¬ B j x is a finite intersection of Borel sets
      have hprev : ∀ k : Nat, k ≤ n + 1 → IsBorel X.space (fun x => ∀ j : Fin (n + 1), j.val < k → ¬ B j x) := by
        intro k
        induction k with
        | zero =>
          intro _
          exact isBorel_ext (IsBorel.compl (IsBorel.of_open (fun _ h => False.elim h))) fun _ =>
            ⟨fun _ j hj => absurd hj (Nat.not_lt_zero _), fun _ h => h⟩
        | succ m ih =>
          intro hmb
          have h1 := ih (Nat.le_of_succ_le hmb)
          have h2 := IsBorel.compl (hB_bor ⟨m, hmb⟩)
          exact isBorel_ext (isBorel_and h1 h2) fun x => by
            constructor
            · rintro ⟨hp, hm⟩ j hj
              by_cases hjm : j.val = m
              · have hjeq : j = ⟨m, hmb⟩ := Fin.ext hjm
                rw [hjeq]; exact hm
              · exact hp j (by omega)
            · intro hall
              exact ⟨fun j hj => hall j (Nat.lt_succ_of_lt hj), hall ⟨m, hmb⟩ (Nat.lt_succ_self m)⟩
      exact isBorel_and (hB_bor i) (hprev i.val (Nat.le_of_lt i.isLt))
    have hE_disj : ∀ i j x, E i x → E j x → i = j := by
      intro i j x hi hj
      rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact absurd hi.1 (hj.2 i hlt)
      · exact Fin.ext heq
      · exact absurd hj.1 (hi.2 j hgt)
    have hB_cov : ∀ x, ∃ i : Fin (n + 1), B i x := by
      intro x
      rcases hL x with ⟨y, hyL, hyB⟩
      rw [hL_eq] at hyL
      have hget : ∀ (l : List X.space.Carrier) (y : X.space.Carrier), y ∈ l →
          ∃ idx : Fin l.length, l.get idx = y := by
        intro l y hy
        induction l with
        | nil => exact nomatch hy
        | cons a as ih =>
          cases hy with
          | head => exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
          | tail _ hmem =>
            rcases ih hmem with ⟨idx, rfl⟩
            exact ⟨⟨idx.val + 1, Nat.add_lt_add_right idx.isLt 1⟩, rfl⟩
      rcases hget (x0 :: xs) y hyL with ⟨idx, hidx⟩
      refine ⟨⟨idx.val, idx.isLt⟩, ?_⟩
      change openBall X.space ((x0 :: xs).get idx) (rOfQ eta) t0 x
      rw [hidx]; exact hyB
    have hE_cov : ∀ x, ∃ i : Fin (n + 1), E i x := by
      intro x
      -- Find minimal i with B i x
      have hmin : ∀ k : Nat, k ≤ n + 1 → (∃ i : Fin (n + 1), i.val < k ∧ B i x) → ∃ i : Fin (n + 1), E i x := by
        intro k
        induction k with
        | zero => rintro _ ⟨_, h0, _⟩; exact absurd h0 (Nat.not_lt_zero _)
        | succ m ih =>
          intro hmb ⟨i, hi, hBi⟩
          by_cases hex : ∃ j : Fin (n + 1), j.val < m ∧ B j x
          · exact ih (Nat.le_of_succ_le hmb) hex
          · refine ⟨⟨m, hmb⟩, ?_, fun j hj hBj => hex ⟨j, hj, hBj⟩⟩
            have him : i.val = m := by
              by_cases hlt : i.val < m
              · exact absurd ⟨i, hlt, hBi⟩ hex
              · omega
            have hieq : i = ⟨m, hmb⟩ := Fin.ext him
            rw [← hieq]; exact hBi
      rcases hB_cov x with ⟨i, hBi⟩
      exact hmin (n + 1) (Nat.le_refl _) ⟨i, i.isLt, hBi⟩
    -- Finite additivity: mu(A) = sumFin (n+1) (fun i => mu(A ∧ E i))
    have hadd : ∀ A, IsBorel X.space A → X.mu.val A = sumFin (n + 1) (fun i => X.mu.val (fun x => A x ∧ E i x)) := by
      intro A hA
      have hpart : ∀ (k : Nat) (hk : k ≤ n + 1),
          IsBorel X.space (fun x => A x ∧ ∃ i : Fin (n + 1), i.val < k ∧ E i x) ∧
          X.mu.val (fun x => A x ∧ ∃ i : Fin (n + 1), i.val < k ∧ E i x) =
            sumFin k (fun i => X.mu.val (fun x => A x ∧ E ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ x)) := by
        intro k
        induction k with
        | zero =>
          intro _
          have heq : (fun x => A x ∧ ∃ i : Fin (n + 1), i.val < 0 ∧ E i x) = (fun _ => False) :=
            funext fun _ => propext ⟨fun ⟨_, i, h0, _⟩ => absurd h0 (Nat.not_lt_zero i.val), False.elim⟩
          rw [heq]
          exact ⟨IsBorel.of_open (fun _ h => False.elim h), X.mu.empty⟩
        | succ m ih =>
          intro hmb
          rcases ih (Nat.le_of_succ_le hmb) with ⟨hB_m, hval_m⟩
          have hB_new : IsBorel X.space (fun x => A x ∧ E ⟨m, hmb⟩ x) := isBorel_and hA (hE_bor ⟨m, hmb⟩)
          have heq : (fun x => A x ∧ ∃ i : Fin (n + 1), i.val < m + 1 ∧ E i x) =
                     (fun x => (A x ∧ ∃ i : Fin (n + 1), i.val < m ∧ E i x) ∨ (A x ∧ E ⟨m, hmb⟩ x)) := by
            funext x; apply propext; constructor
            · rintro ⟨hAx, i, hilt, hEi⟩
              by_cases him : i.val = m
              · right; exact ⟨hAx, (Fin.ext him : i = ⟨m, hmb⟩) ▸ hEi⟩
              · left; exact ⟨hAx, i, by omega, hEi⟩
            · rintro (⟨hAx, i, hilt, hEi⟩ | ⟨hAx, hEm⟩)
              · exact ⟨hAx, i, Nat.lt_succ_of_lt hilt, hEi⟩
              · exact ⟨hAx, ⟨m, hmb⟩, Nat.lt_succ_self m, hEm⟩
          have hdisj : ∀ x, ¬ ((A x ∧ ∃ i : Fin (n + 1), i.val < m ∧ E i x) ∧ (A x ∧ E ⟨m, hmb⟩ x)) := by
            rintro x ⟨⟨_, i, hilt, hEi⟩, ⟨_, hEm⟩⟩
            have heqi := hE_disj i ⟨m, hmb⟩ x hEi hEm
            have : i.val = m := congrArg Fin.val heqi
            omega
          rw [heq]
          refine ⟨isBorel_or hB_m hB_new, ?_⟩
          rw [X.mu.add_disjoint _ _ hB_m hB_new hdisj, hval_m]; rfl
      have hfull := (hpart (n + 1) (Nat.le_refl _)).2
      have hA_eq : A = (fun x => A x ∧ ∃ i : Fin (n + 1), i.val < n + 1 ∧ E i x) := by
        funext x; apply propext; constructor
        · intro hAx; rcases hE_cov x with ⟨i, hEi⟩; exact ⟨hAx, i, i.isLt, hEi⟩
        · exact fun h => h.1
      exact Eq.trans (congrArg X.mu.val hA_eq) hfull
    exact ⟨n, pts, E, hE_bor, fun i x h => h.1, hE_disj, hE_cov, hadd⟩

-- 5.7. Rational approximation of probability weights
theorem approx_weights (n : Nat) (p : Fin (n + 1) → R)
    (hp_nn : ∀ i, (0 : R) ≤ p i) (hp_sum : sumFin (n + 1) p = 1)
    {eta : Q} (heta0 : (0 : Q) < eta) :
    ∃ w : List RawQ,
      w.length = n + 1 ∧
      (∀ i : Fin (n + 1), (0 : Q) ≤ lookupRawQ w i.val) ∧
      sumQList w = 1 ∧
      (∀ S : Fin (n + 1) → Prop,
        sumFin (n + 1) (fun i => if S i then p i else 0) ≤
          sumFin (n + 1) (fun i => if S i then rOfQ (lookupRawQ w i.val) else 0) + rOfQ eta ∧
        sumFin (n + 1) (fun i => if S i then rOfQ (lookupRawQ w i.val) else 0) ≤
          sumFin (n + 1) (fun i => if S i then p i else 0) + rOfQ eta) := by
  -- Choose D : Nat with D > 0 and (n + 1) / D < eta
  rcases q_archimedean (qOfNat (n + 1) / eta) with ⟨D0, hD0⟩
  let D := D0 + 1
  have hD_pos : 0 < D := Nat.succ_pos D0
  have hD_qpos : (0 : Q) < qOfNat D := q_nat_pos hD_pos
  have hD_bound : qOfNat (n + 1) / qOfNat D < eta := by
    have hlt : qOfNat (n + 1) / eta < qOfNat D :=
      q_lt_trans hD0 (by
        change mkQ' ⟨(D0 : Int), 1, Nat.zero_lt_one⟩ < mkQ' ⟨((D0 + 1 : Nat) : Int), 1, Nat.zero_lt_one⟩
        rw [q_lt_iff_rawLt]; simp; omega)
    have hm1 := q_mul_lt_mul_of_pos_right hlt heta0
    have hene : eta ≠ 0 := fun h => heta0.2 h.symm
    have eL : qOfNat (n + 1) / eta * eta = qOfNat (n + 1) := by
      show qOfNat (n + 1) * qInv eta * eta = qOfNat (n + 1); rw [q_mul_assoc, q_inv_mul eta hene, q_mul_one]
    rw [eL] at hm1
    have hm2 := q_div_lt_div_of_pos hm1 hD_qpos
    have hDne : qOfNat D ≠ 0 := fun h => hD_qpos.2 h.symm
    have eR : (qOfNat D * eta) / qOfNat D = eta := by
      show (qOfNat D * eta) * qInv (qOfNat D) = eta
      rw [q_mul_comm (qOfNat D) eta, q_mul_assoc, q_mul_inv _ hDne, q_mul_one]
    rw [eR] at hm2; exact hm2
  -- For each i < n, k_i = floor(D * p_i), so k_i / D ≤ p_i < (k_i + 1) / D
  let k_of : Fin n → Nat := fun i =>
    Classical.choose (r_floor_nat (qSMul (qOfNat D) (p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (by rw [← qSMul_zero (qOfNat D)]; exact qSMul_mono_pos hD_qpos (hp_nn _)))
  have hk_spec : ∀ i : Fin n,
      rOfQ (mkQ (k_of i : Int) D hD_pos) ≤ p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ∧
      p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ < rOfQ (mkQ ((k_of i + 1 : Nat) : Int) D hD_pos) := by
    intro i
    have hsp := Classical.choose_spec (r_floor_nat (qSMul (qOfNat D) (p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (by rw [← qSMul_zero (qOfNat D)]; exact qSMul_mono_pos hD_qpos (hp_nn _)))
    have hDne : qOfNat D ≠ 0 := fun h => hD_qpos.2 h.symm
    have hinv_D : ∀ m : Nat, qInv (qOfNat D) * qOfNat m = mkQ (m : Int) D hD_pos := by
      intro m
      have h1 : qOfNat D * mkQ (m : Int) D hD_pos = qOfNat m := by
        apply qSound; unfold rawEq rawMul; simp; exact Int.mul_comm _ _
      calc qInv (qOfNat D) * qOfNat m = qInv (qOfNat D) * (qOfNat D * mkQ (m : Int) D hD_pos) := by rw [h1]
        _ = (qInv (qOfNat D) * qOfNat D) * mkQ (m : Int) D hD_pos := (q_mul_assoc _ _ _).symm
        _ = 1 * mkQ (m : Int) D hD_pos := by rw [q_inv_mul _ hDne]
        _ = mkQ (m : Int) D hD_pos := q_one_mul _
    have hcancel : qSMul (qInv (qOfNat D)) (qSMul (qOfNat D) (p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) =
                   p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
      rw [← qSMul_assoc_pos (q_inv_pos hD_qpos) hD_qpos, q_inv_mul _ hDne, qSMul_one]
    constructor
    · have s := qSMul_mono_pos (q_inv_pos hD_qpos) hsp.1
      rw [qSMul_ofQ_pos (q_inv_pos hD_qpos), hinv_D, hcancel] at s; exact s
    · have s := qSMul_strictMono_pos (q_inv_pos hD_qpos) hsp.2
      rw [qSMul_ofQ_pos (q_inv_pos hD_qpos), hinv_D, hcancel] at s; exact s
  let prefList : List RawQ := List.ofFn (fun i : Fin n => (⟨(k_of i : Int), D, hD_pos⟩ : RawQ))
  have hpref_len : prefList.length = n := List.length_ofFn
  have hpref_lookup : ∀ i : Fin n, lookupRawQ prefList i.val = mkQ (k_of i : Int) D hD_pos := by
    intro i; unfold lookupRawQ prefList
    rw [List.getElem?_ofFn]
    simp [i.isLt, mkQ]
  have hsum_pref_le : rOfQ (sumQList prefList) ≤ sumFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
    have h1 := sumFin_lookupRawQ prefList
    have haux : ∀ (m : Nat) (hm : prefList.length = m),
        sumFin m (fun i => rOfQ (lookupRawQ prefList i.val)) = rOfQ (sumQList prefList) := by
      intro m hm; subst hm; exact h1
    rw [← haux n hpref_len]
    apply sumFin_mono; intro i; rw [hpref_lookup i]; exact (hk_spec i).1
  have hrem_ge_pn : p ⟨n, Nat.lt_succ_self n⟩ ≤ rOfQ (1 - sumQList prefList) := by
    rw [r_ofQ_sub]
    have h1 : sumFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + p ⟨n, Nat.lt_succ_self n⟩ = 1 := hp_sum
    have h2 : p ⟨n, Nat.lt_succ_self n⟩ = 1 - sumFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
      calc p ⟨n, Nat.lt_succ_self n⟩
          = (sumFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + p ⟨n, Nat.lt_succ_self n⟩) -
            sumFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
              let s := sumFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
              let pn := p ⟨n, Nat.lt_succ_self n⟩
              show pn = (s + pn) + -s; rw [r_add_comm s pn, r_add_assoc, r_add_neg, r_add_zero]
        _ = 1 - sumFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by rw [h1]
    rw [h2]
    have s := r_add_le_add_right (r_neg_le_neg hsum_pref_le) 1
    rw [r_add_comm (-(sumFin n _)) 1, r_add_comm (-(rOfQ _)) 1] at s; exact s
  rcases Quotient.exists_rep (1 - sumQList prefList) with ⟨remRaw, hremRaw⟩
  let w : List RawQ := prefList ++ [remRaw]
  have hw_len : w.length = n + 1 := by simp [w, hpref_len]
  have hw_lookup_lt : ∀ i : Fin n, lookupRawQ w i.val = mkQ (k_of i : Int) D hD_pos := by
    intro i; unfold lookupRawQ w
    have hlt : i.val < prefList.length := by rw [hpref_len]; exact i.isLt
    rw [List.getElem?_append_left hlt]
    exact hpref_lookup i
  have hw_lookup_last : lookupRawQ w n = 1 - sumQList prefList := by
    unfold lookupRawQ w
    have hle : prefList.length ≤ n := by rw [hpref_len]; exact Nat.le_refl n
    rw [List.getElem?_append_right hle]
    simp only [hpref_len, Nat.sub_self, List.getElem?_cons_zero]
    exact hremRaw
  have hw_sum : sumQList w = 1 := by
    have hsapp : ∀ l1 l2 : List RawQ, sumQList (l1 ++ l2) = sumQList l1 + sumQList l2 := by
      intro l1 l2; induction l1 with
      | nil => simp [sumQList, q_zero_add]
      | cons r rs ih => simp [sumQList, ih, q_add_assoc]
    rw [hsapp]; simp only [sumQList, q_add_zero]
    have hremRaw' : mkQ' remRaw = 1 - sumQList prefList := hremRaw
    change sumQList prefList + mkQ' remRaw = 1
    rw [hremRaw']
    show sumQList prefList + (1 + -(sumQList prefList)) = 1
    rw [q_add_comm 1, ← q_add_assoc, q_add_neg, q_zero_add]
  have hw_nn : ∀ i : Fin (n + 1), (0 : Q) ≤ lookupRawQ w i.val := by
    intro i
    by_cases hilt : i.val < n
    · rw [hw_lookup_lt ⟨i.val, hilt⟩]
      change rawLe ⟨0, 1, Nat.zero_lt_one⟩ ⟨(k_of ⟨i.val, hilt⟩ : Int), D, hD_pos⟩; unfold rawLe; simp
    · have hieq : i.val = n := by omega
      rw [hieq, hw_lookup_last]
      exact r_ofQ_le_iff.mp (r_le_trans (hp_nn ⟨n, Nat.lt_succ_self n⟩) hrem_ge_pn)
  have hdiff_sum_le : sumFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ - rOfQ (lookupRawQ w i.val)) ≤
      rOfQ (qOfNat n / qOfNat D) := by
    have h1 : ∀ i : Fin n, p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ - rOfQ (lookupRawQ w i.val) ≤ rOfQ (qInvNat D hD_pos) := by
      intro i
      rw [hw_lookup_lt i]
      have hlt := (hk_spec i).2
      have hadd1 : mkQ ((k_of i + 1 : Nat) : Int) D hD_pos = mkQ (k_of i : Int) D hD_pos + qInvNat D hD_pos := by
        apply qSound; unfold rawEq rawAdd; simp [Int.add_mul]; ac_rfl
      rw [hadd1, r_ofQ_add] at hlt
      rw [r_sub_le_iff, r_add_comm]; exact r_le_of_lt hlt
    have hsum_const : ∀ m : Nat, sumFin m (fun _ => rOfQ (qInvNat D hD_pos)) = rOfQ (qOfNat m / qOfNat D) := by
      intro m; induction m with
      | zero =>
        change rOfQ 0 = rOfQ ((0 : Q) * qInv (qOfNat D))
        rw [q_zero_mul]
      | succ j ih =>
        unfold sumFin; rw [ih, ← r_ofQ_add]; apply congrArg rOfQ
        rw [q_nat_add j 1]
        show qOfNat j * qInv (qOfNat D) + qInvNat D hD_pos = (qOfNat j + qOfNat 1) * qInv (qOfNat D)
        rw [q_add_mul]
        have e1 : qOfNat 1 * qInv (qOfNat D) = qInv (qOfNat D) := q_one_mul _
        rw [e1]; congr 1
        have h1d : qOfNat D * qInvNat D hD_pos = 1 := by apply qSound; unfold rawEq rawMul; simp
        have hDne : qOfNat D ≠ 0 := fun h => hD_qpos.2 h.symm
        calc qInvNat D hD_pos = 1 * qInvNat D hD_pos := (q_one_mul _).symm
          _ = (qInv (qOfNat D) * qOfNat D) * qInvNat D hD_pos := by rw [q_inv_mul _ hDne]
          _ = qInv (qOfNat D) * (qOfNat D * qInvNat D hD_pos) := q_mul_assoc _ _ _
          _ = qInv (qOfNat D) * 1 := by rw [h1d]
          _ = qInv (qOfNat D) := q_mul_one _
    rw [← hsum_const n]; exact sumFin_mono h1
  have hnD_lt_eta : qOfNat n / qOfNat D < eta := by
    have hle : qOfNat n / qOfNat D ≤ qOfNat (n + 1) / qOfNat D := by
      show qOfNat n * qInv (qOfNat D) ≤ qOfNat (n + 1) * qInv (qOfNat D)
      apply q_mul_le_mul_of_nonneg_right _ (q_inv_pos hD_qpos).1
      change rawLe ⟨(n : Int), 1, Nat.zero_lt_one⟩ ⟨((n + 1 : Nat) : Int), 1, Nat.zero_lt_one⟩; unfold rawLe; simp; omega
    exact q_lt_of_le_of_lt hle hD_bound
  have hrem_diff : rOfQ (lookupRawQ w n) - p ⟨n, Nat.lt_succ_self n⟩ =
      sumFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ - rOfQ (lookupRawQ w i.val)) := by
    rw [hw_lookup_last, r_ofQ_sub]
    have hsum_w : sumFin n (fun i => rOfQ (lookupRawQ w i.val)) = rOfQ (sumQList prefList) := by
      have h1 : sumFin n (fun i => rOfQ (lookupRawQ w i.val)) = sumFin n (fun i => rOfQ (lookupRawQ prefList i.val)) := by
        congr 1; funext i; rw [hw_lookup_lt i, hpref_lookup i]
      rw [h1]
      have haux : ∀ (m : Nat) (hm : prefList.length = m),
          sumFin m (fun i => rOfQ (lookupRawQ prefList i.val)) = rOfQ (sumQList prefList) := by
        intro m hm; subst hm; exact sumFin_lookupRawQ prefList
      exact haux n hpref_len
    have hsum_sub : ∀ (m : Nat) (f g : Fin m → R),
        sumFin m (fun i => f i - g i) + sumFin m g = sumFin m f := by
      intro m f g; rw [← sumFin_add]; congr 1; funext i
      show (f i + -g i) + g i = f i; rw [r_add_assoc, r_add_comm (-g i), r_add_neg, r_add_zero]
    have hs := hsum_sub n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => rOfQ (lookupRawQ w i.val))
    rw [hsum_w] at hs
    have h1_sub_pn : (1 : R) - p ⟨n, Nat.lt_succ_self n⟩ = sumFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
      rw [← hp_sum]
      let s := sumFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      let pn := p ⟨n, Nat.lt_succ_self n⟩
      show (s + pn) + -pn = s
      rw [r_add_assoc, r_add_neg, r_add_zero]
    let sw := rOfQ (sumQList prefList)
    let pn := p ⟨n, Nat.lt_succ_self n⟩
    let sp := sumFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let sd := sumFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ - rOfQ (lookupRawQ w i.val))
    calc (rOfQ 1 - sw) - pn
        = ((1 : R) - pn) - sw := by
          show (1 + -sw) + -pn = (1 + -pn) + -sw
          rw [r_add_assoc, r_add_comm (-sw) (-pn), ← r_add_assoc]
      _ = sp - sw := by rw [h1_sub_pn]
      _ = (sd + sw) - sw := by rw [hs]
      _ = sd := by show (sd + sw) + -sw = sd; rw [r_add_assoc, r_add_neg, r_add_zero]
  refine ⟨w, hw_len, hw_nn, hw_sum, fun S => ?_⟩
  have hpi_ge_wi : ∀ i : Fin n, rOfQ (lookupRawQ w i.val) ≤ p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
    intro i; rw [hw_lookup_lt i]; exact (hk_spec i).1
  have hpn_le_wn : p ⟨n, Nat.lt_succ_self n⟩ ≤ rOfQ (lookupRawQ w n) := by
    rw [hw_lookup_last]; exact hrem_ge_pn
  constructor
  · unfold sumFin
    have hpref_bound : sumFin n (fun i => if S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ then p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else 0) ≤
        sumFin n (fun i => if S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ then rOfQ (lookupRawQ w i.val) else 0) +
        sumFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ - rOfQ (lookupRawQ w i.val)) := by
      rw [← sumFin_add]
      apply sumFin_mono; intro i
      by_cases hS : S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      · simp only [hS, ↓reduceIte]
        let pi := p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        let wi := rOfQ (lookupRawQ w i.val)
        have e : wi + (pi - wi) = pi := by
          show wi + (pi + -wi) = pi; rw [r_add_comm pi (-wi), ← r_add_assoc, r_add_neg, r_zero_add]
        rw [e]; exact r_le_refl _
      · simp only [hS, ↓reduceIte, r_zero_add]
        have := r_add_le_add_right (hpi_ge_wi i) (-(rOfQ (lookupRawQ w i.val)))
        rw [r_add_neg] at this; exact this
    have hlast_bound : (if S ⟨n, Nat.lt_succ_self n⟩ then p ⟨n, Nat.lt_succ_self n⟩ else 0) ≤
        (if S ⟨n, Nat.lt_succ_self n⟩ then rOfQ (lookupRawQ w n) else 0) := by
      by_cases hS : S ⟨n, Nat.lt_succ_self n⟩ <;> simp [hS, hpn_le_wn, r_le_refl]
    have h1 := r_add_le_add hpref_bound hlast_bound
    have hrearr : ∀ a b c : R, (a + b) + c = (a + c) + b := fun a b c => by
      rw [r_add_assoc, r_add_comm b c, ← r_add_assoc]
    rw [hrearr] at h1
    exact r_le_trans h1 (r_add_le_add (r_le_refl _) (r_le_trans hdiff_sum_le (r_le_of_lt (r_ofQ_lt_iff.mpr hnD_lt_eta))))
  · -- sum_{i ∈ S} w_i <= sum_{i ∈ S} p_i + eta
    unfold sumFin
    have hpref_le : sumFin n (fun i => if S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ then rOfQ (lookupRawQ w i.val) else 0) ≤
        sumFin n (fun i => if S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ then p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else 0) := by
      apply sumFin_mono; intro i
      by_cases hS : S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ <;> simp [hS, hpi_ge_wi i, r_le_refl]
    have hlast_le : (if S ⟨n, Nat.lt_succ_self n⟩ then rOfQ (lookupRawQ w n) else 0) ≤
        (if S ⟨n, Nat.lt_succ_self n⟩ then p ⟨n, Nat.lt_succ_self n⟩ else 0) + rOfQ eta := by
      by_cases hS : S ⟨n, Nat.lt_succ_self n⟩
      · simp only [hS, ↓reduceIte]
        have hdiff_le_eta : rOfQ (lookupRawQ w n) - p ⟨n, Nat.lt_succ_self n⟩ ≤ rOfQ eta := by
          rw [hrem_diff]; exact r_le_trans hdiff_sum_le (r_le_of_lt (r_ofQ_lt_iff.mpr hnD_lt_eta))
        rw [r_sub_le_iff, r_add_comm] at hdiff_le_eta; exact hdiff_le_eta
      · simp only [hS, ↓reduceIte, r_zero_add]; exact r_le_of_lt (r_ofQ_lt_iff.mpr heta0)
    have h1 := r_add_le_add hpref_le hlast_le
    rw [← r_add_assoc] at h1; exact h1

-- 5.8. Rational PWL code construction for a finite subset pts : Fin (n + 1) → X.Carrier
theorem approx_pwl_code (X : FuzzyMetricSpace) (n : Nat) (pts : Fin (n + 1) → X.Carrier)
    {eta : Q} (heta0 : (0 : Q) < eta) (heta_lt : eta < qQuarter)
    (w : List RawQ) (hw_len : w.length = n + 1)
    (hw_nn : ∀ i : Fin (n + 1), (0 : Q) ≤ lookupRawQ w i.val) (hw_sum : sumQList w = 1) :
    ∃ (c : PWLCode) (_ : ValidPWLCode c),
      c.n = n ∧ c.weights = w ∧
      (∀ i j : Fin (n + 1), i ≠ j → ∀ t : R, (0 : R) < t →
        rOfQ (eta / 2) + qSMul (1 - 2 * eta) (X.M (pts i) (pts j) t) ≤
          pwlEval (mkQ' c.a) (mkQ' c.b) c.steps (lookupVal c i.val j.val) t ∧
        pwlEval (mkQ' c.a) (mkQ' c.b) c.steps (lookupVal c i.val j.val) t ≤
          rOfQ eta + qSMul (1 - 2 * eta) (X.M (pts i) (pts j) t)) := by
  let lam : Q := 1 - 2 * eta
  have h2eta_lt1 : 2 * eta < 1 := by
    have h1 := q_mul_lt_mul_of_pos_right heta_lt q_zero_lt_two; rw [q_mul_comm] at h1
    have e : qQuarter * 2 = qHalf := by apply qSound; unfold rawEq rawMul; simp
    rw [e] at h1; exact q_lt_trans h1 qHalf_lt_one
  have hlam0 : (0 : Q) < lam := q_sub_pos_iff.mpr h2eta_lt1
  have hlam1 : lam < 1 := by
    have h2e : (0 : Q) < 2 * eta := q_mul_pos q_zero_lt_two heta0
    have s := q_add_lt_add_right (q_neg_lt_neg h2e) 1
    have h0 : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
    rw [h0, q_zero_add, q_add_comm _ 1] at s; exact s
  let tol : Q := eta / qOfNat 16
  have htol0 : (0 : Q) < tol := q_mul_pos heta0 (q_inv_pos (q_nat_pos (by omega)))
  -- Limits L0(i, j) and Linf(i, j) for each pair (i, j)
  let rngM : Fin (n + 1) → Fin (n + 1) → R → Prop := fun i j v => ∃ t : R, (0 : R) < t ∧ v = X.M (pts i) (pts j) t
  have hrng_ne : ∀ i j, ∃ v, rngM i j v := fun i j => ⟨X.M (pts i) (pts j) 1, 1, r_ofQ_lt_iff.mpr q_zero_lt_one, rfl⟩
  have hrng_lo : ∀ i j, ∃ m, ∀ v, rngM i j v → m ≤ v := fun i j =>
    ⟨0, fun _ ⟨t, ht, hv⟩ => hv ▸ r_le_of_lt (X.pos _ _ t ht)⟩
  have hrng_hi : ∀ i j, ∃ M, ∀ v, rngM i j v → v ≤ M := fun i j =>
    ⟨1, fun _ ⟨t, ht, hv⟩ => hv ▸ X.le_one _ _ t ht⟩
  let L0 : Fin (n + 1) → Fin (n + 1) → R := fun i j => rInf (rngM i j) (hrng_ne i j) (hrng_lo i j)
  let Linf : Fin (n + 1) → Fin (n + 1) → R := fun i j => rSup (rngM i j) (hrng_ne i j) (hrng_hi i j)
  -- Helper: find simultaneous positive rational a < b and uniform delta > 0 for all pairs (i, j)
  have hall_pairs : ∃ (a b : Q), (0 : Q) < a ∧ a < b ∧
      (∀ i j : Fin (n + 1), X.M (pts i) (pts j) (rOfQ a) - L0 i j < rOfQ tol ∧
                            Linf i j - X.M (pts i) (pts j) (rOfQ b) < rOfQ tol) := by
    -- By induction on Fin (n+1) × Fin (n+1), take min of a_{ij} and max of b_{ij}
    have hpair_one : ∀ i j : Fin (n + 1), ∃ (ai bi : Q), (0 : Q) < ai ∧ ai < bi ∧
        X.M (pts i) (pts j) (rOfQ ai) - L0 i j < rOfQ tol ∧
        Linf i j - X.M (pts i) (pts j) (rOfQ bi) < rOfQ tol := by
      intro i j
      have htol_r : (0 : R) < rOfQ tol := r_ofQ_lt_iff.mpr htol0
      have hlt0 : L0 i j < L0 i j + rOfQ tol := by
        have s := r_add_lt_add_right htol_r (L0 i j); rw [r_zero_add, r_add_comm] at s; exact s
      rcases exists_lt_of_rInf_lt hlt0 with ⟨v0, ⟨t0, ht0, rfl⟩, hv0⟩
      rcases r_exists_rat_between ht0 with ⟨ai, hai0, hai_lt⟩
      have hgt1 : Linf i j - rOfQ tol < Linf i j := by
        have s := r_add_lt_add_right (r_neg_lt_neg htol_r) (Linf i j)
        have h0 : -(0 : R) = 0 := by
          change -(rOfQ 0) = rOfQ 0; rw [← r_ofQ_neg]
          apply rExt; intro q; change q < -0 ↔ q < 0
          have : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
          rw [this]
        rw [h0, r_zero_add, r_add_comm _ (Linf i j)] at s; exact s
      rcases exists_lt_of_lt_rSup hgt1 with ⟨v1, ⟨t1, ht1, rfl⟩, hv1⟩
      rcases r_archimedean (rMax t1 (rOfQ ai + 1)) with ⟨nb, hnb⟩
      let bi := qOfNat nb
      have hai_lt_bi : ai < bi := r_ofQ_lt_iff.mp (r_lt_of_le_of_lt
        (r_le_trans (by
          have h01 : (0 : R) ≤ 1 := r_le_of_lt (r_ofQ_lt_iff.mpr q_zero_lt_one)
          have s := r_add_le_add_right h01 (rOfQ ai)
          rw [r_zero_add, r_add_comm] at s; exact s) (le_rMax_right t1 _)) hnb)
      have ht1_lt_bi : t1 < rOfQ bi := r_lt_of_le_of_lt (le_rMax_left t1 _) hnb
      refine ⟨ai, bi, r_ofQ_lt_iff.mp hai0, hai_lt_bi, ?_, ?_⟩
      · have hm := fm_nondec X (pts i) (pts j) hai0 (r_le_of_lt hai_lt)
        have hlt := r_lt_of_le_of_lt hm hv0
        have s := r_add_lt_add_right hlt (-(L0 i j))
        have e : (L0 i j + rOfQ tol) + -(L0 i j) = rOfQ tol := by
          rw [r_add_comm (L0 i j), r_add_assoc, r_add_neg, r_add_zero]
        rw [e] at s; exact s
      · have hm := fm_nondec X (pts i) (pts j) ht1 (r_le_of_lt ht1_lt_bi)
        have hlt := r_lt_of_lt_of_le hv1 hm
        have s := r_add_lt_add_right (r_neg_lt_neg hlt) (Linf i j)
        have e : (-(Linf i j - rOfQ tol)) + Linf i j = rOfQ tol := by
          show -(Linf i j + -(rOfQ tol)) + Linf i j = rOfQ tol
          rw [r_neg_add, r_neg_neg, r_add_comm (-(Linf i j)), r_add_assoc, r_add_comm (-(Linf i j)), r_add_neg, r_add_zero]
        rw [e, r_add_comm _ (Linf i j)] at s; exact s
    -- Combine over finite index set Fin ((n+1)*(n+1))
    have hcomb : ∀ (k : Nat) (P : Fin k → Q → Q → Prop),
        (∀ idx, ∃ a b, (0 : Q) < a ∧ a < b ∧ P idx a b) →
        (∀ idx a1 a2 b1 b2, (0 : Q) < a1 → a1 ≤ a2 → a2 < b1 → b1 ≤ b2 → P idx a2 b1 → P idx a1 b2) →
        ∃ a b, (0 : Q) < a ∧ a < b ∧ ∀ idx, P idx a b := by
      intro k
      induction k with
      | zero => intro _ _ _; exact ⟨1, 2, q_zero_lt_one, by change mkQ' ⟨1, 1, Nat.zero_lt_one⟩ < mkQ' ⟨2, 1, Nat.zero_lt_one⟩; rw [q_lt_iff_rawLt]; simp, fun i => absurd i.isLt (Nat.not_lt_zero _)⟩
      | succ m ih =>
        intro P hex hmon
        rcases ih (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i => hex ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i => hmon ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with ⟨a1, b1, ha1, hab1, hP1⟩
        rcases hex ⟨m, Nat.lt_succ_self m⟩ with ⟨a2, b2, ha2, hab2, hP2⟩
        let a := if a1 ≤ a2 then a1 else a2
        let b := if b1 ≤ b2 then b2 else b1
        have ha_pos : (0 : Q) < a := by dsimp only [a]; by_cases h : a1 ≤ a2 <;> simp [h, ha1, ha2]
        have ha_le1 : a ≤ a1 := by dsimp only [a]; by_cases h : a1 ≤ a2 <;> simp [h, q_le_refl]; rcases q_le_total a1 a2 with h1 | h2; exact absurd h1 h; exact h2
        have ha_le2 : a ≤ a2 := by dsimp only [a]; by_cases h : a1 ≤ a2 <;> simp [h, q_le_refl]
        have hb_ge1 : b1 ≤ b := by dsimp only [b]; by_cases h : b1 ≤ b2 <;> simp [h, q_le_refl]
        have hb_ge2 : b2 ≤ b := by dsimp only [b]; by_cases h : b1 ≤ b2 <;> simp [h, q_le_refl]; rcases q_le_total b1 b2 with h1 | h2; exact absurd h1 h; exact h2
        have hab : a < b := q_lt_of_le_of_lt ha_le1 (q_lt_of_lt_of_le hab1 hb_ge1)
        refine ⟨a, b, ha_pos, hab, fun idx => ?_⟩
        by_cases hm : idx.val = m
        · have heq : idx = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hm
          rw [heq]; exact hmon _ a a2 b2 b ha_pos ha_le2 hab2 hb_ge2 hP2
        · exact hmon ⟨idx.val, idx.isLt⟩ a a1 b1 b ha_pos ha_le1 hab1 hb_ge1 (hP1 ⟨idx.val, by omega⟩)
    let encPair : Fin ((n + 1) * (n + 1)) → Fin (n + 1) × Fin (n + 1) :=
      fun idx => (⟨idx.val / (n + 1), Nat.div_lt_of_lt_mul idx.isLt⟩, ⟨idx.val % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩)
    rcases hcomb ((n + 1) * (n + 1))
      (fun idx a b => X.M (pts (encPair idx).1) (pts (encPair idx).2) (rOfQ a) - L0 (encPair idx).1 (encPair idx).2 < rOfQ tol ∧
                      Linf (encPair idx).1 (encPair idx).2 - X.M (pts (encPair idx).1) (pts (encPair idx).2) (rOfQ b) < rOfQ tol)
      (fun idx => hpair_one (encPair idx).1 (encPair idx).2)
      (fun idx a1 a2 b1 b2 ha1 ha12 ha2b1 hb12 ⟨h1, h2⟩ =>
        ⟨r_lt_of_le_of_lt (r_add_le_add_right (fm_nondec X _ _ (r_ofQ_lt_iff.mpr ha1) (r_ofQ_le_iff.mpr ha12)) _) h1,
         r_lt_of_le_of_lt (r_add_le_add (r_le_refl _) (r_neg_le_neg (fm_nondec X _ _ (r_ofQ_lt_iff.mpr (q_lt_trans (q_lt_of_lt_of_le ha1 ha12) ha2b1)) (r_ofQ_le_iff.mpr hb12)))) h2⟩) with ⟨a, b, ha, hab, hP⟩
    -- Actually pass a2 < b1 to hmon! Wait: let's fix that cleanly below.
    refine ⟨a, b, ha, hab, fun i j => ?_⟩
    let idx : Fin ((n + 1) * (n + 1)) := ⟨i.val * (n + 1) + j.val, by
      have hi := i.isLt; have hj := j.isLt
      calc i.val * (n + 1) + j.val < i.val * (n + 1) + (n + 1) := Nat.add_lt_add_left hj _
        _ = (i.val + 1) * (n + 1) := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right (n + 1) hi⟩
    have he1 : (encPair idx).1 = i := Fin.ext (by
      dsimp only [encPair, idx]
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt j.isLt, Nat.add_zero])
    have he2 : (encPair idx).2 = j := Fin.ext (by
      dsimp only [encPair, idx]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt])
    have hPi := hP idx
    rw [he1, he2] at hPi; exact hPi
  rcases hall_pairs with ⟨a, b, ha_pos, hab, hlim_ab⟩
  -- Simultaneous uniform continuity delta > 0 on [a, b]
  have hall_unif : ∃ delta : R, (0 : R) < delta ∧
      ∀ i j : Fin (n + 1), ∀ u v : R, rOfQ a ≤ u → u ≤ rOfQ b → rOfQ a ≤ v → v ≤ rOfQ b →
        rAbs (u - v) < delta → rAbs (X.M (pts i) (pts j) u - X.M (pts i) (pts j) v) < rOfQ tol := by
    have hcomb_d : ∀ (k : Nat) (P : Fin k → R → Prop),
        (∀ idx, ∃ d : R, (0 : R) < d ∧ P idx d) →
        (∀ idx d1 d2, d1 ≤ d2 → P idx d2 → P idx d1) →
        ∃ d : R, (0 : R) < d ∧ ∀ idx, P idx d := by
      intro k
      induction k with
      | zero => intro _ _ _; exact ⟨1, r_ofQ_lt_iff.mpr q_zero_lt_one, fun i => absurd i.isLt (Nat.not_lt_zero _)⟩
      | succ m ih =>
        intro P hex hmon
        rcases ih (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i => hex ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i => hmon ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with ⟨d1, hd1, hP1⟩
        rcases hex ⟨m, Nat.lt_succ_self m⟩ with ⟨d2, hd2, hP2⟩
        refine ⟨rMin d1 d2, lt_rMin hd1 hd2, fun idx => ?_⟩
        by_cases hm : idx.val = m
        · have heq : idx = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hm
          rw [heq]; exact hmon _ _ _ (rMin_le_right d1 d2) hP2
        · exact hmon _ _ _ (rMin_le_left d1 d2) (hP1 ⟨idx.val, by omega⟩)
    let encPair : Fin ((n + 1) * (n + 1)) → Fin (n + 1) × Fin (n + 1) :=
      fun idx => (⟨idx.val / (n + 1), Nat.div_lt_of_lt_mul idx.isLt⟩, ⟨idx.val % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩)
    rcases hcomb_d ((n + 1) * (n + 1))
      (fun idx d => ∀ u v : R, rOfQ a ≤ u → u ≤ rOfQ b → rOfQ a ≤ v → v ≤ rOfQ b →
        rAbs (u - v) < d → rAbs (X.M (pts (encPair idx).1) (pts (encPair idx).2) u -
                                 X.M (pts (encPair idx).1) (pts (encPair idx).2) v) < rOfQ tol)
      (fun idx => heine_cantor (X.cont (pts (encPair idx).1) (pts (encPair idx).2))
        (r_ofQ_lt_iff.mpr ha_pos) (r_ofQ_le_iff.mpr hab.1) (r_ofQ_lt_iff.mpr htol0))
      (fun _ _ _ hd12 h2 u v hu1 hu2 hv1 hv2 huv => h2 u v hu1 hu2 hv1 hv2 (r_lt_of_lt_of_le huv hd12)) with ⟨delta, hdelta, hP⟩
    refine ⟨delta, hdelta, fun i j => ?_⟩
    let idx : Fin ((n + 1) * (n + 1)) := ⟨i.val * (n + 1) + j.val, by
      have hi := i.isLt; have hj := j.isLt
      calc i.val * (n + 1) + j.val < i.val * (n + 1) + (n + 1) := Nat.add_lt_add_left hj _
        _ = (i.val + 1) * (n + 1) := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right (n + 1) hi⟩
    have he1 : (encPair idx).1 = i := Fin.ext (by
      dsimp only [encPair, idx]
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt j.isLt, Nat.add_zero])
    have he2 : (encPair idx).2 = j := Fin.ext (by
      dsimp only [encPair, idx]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt])
    have hPi := hP idx
    rw [he1, he2] at hPi; exact hPi
  rcases hall_unif with ⟨delta, hdelta, hunif⟩
  -- Choose steps : Nat so (b - a) / (steps + 1) < delta
  rcases r_exists_rat_between hdelta with ⟨dq, hdq_pos, hdq_lt⟩
  have hdq_qpos : (0 : Q) < dq := r_ofQ_lt_iff.mp hdq_pos
  rcases q_archimedean ((b - a) / dq) with ⟨steps, hsteps⟩
  have hstep_lt_delta : rOfQ ((b - a) / qOfNat (steps + 1)) < delta := by
    have h1 : (b - a) / dq < qOfNat (steps + 1) :=
      q_lt_trans hsteps (by
        change mkQ' ⟨(steps : Int), 1, Nat.zero_lt_one⟩ < mkQ' ⟨((steps + 1 : Nat) : Int), 1, Nat.zero_lt_one⟩
        rw [q_lt_iff_rawLt]; simp; omega)
    have hm1 := q_mul_lt_mul_of_pos_right h1 hdq_qpos
    have hdne : dq ≠ 0 := fun h => hdq_qpos.2 h.symm
    have eL : (b - a) / dq * dq = b - a := by show (b - a) * qInv dq * dq = b - a; rw [q_mul_assoc, q_inv_mul dq hdne, q_mul_one]
    rw [eL] at hm1
    have hs_pos : (0 : Q) < qOfNat (steps + 1) := q_nat_pos (Nat.succ_pos steps)
    have hm2 := q_div_lt_div_of_pos hm1 hs_pos
    have hsne : qOfNat (steps + 1) ≠ 0 := fun h => hs_pos.2 h.symm
    have eR : (qOfNat (steps + 1) * dq) / qOfNat (steps + 1) = dq := by
      show (qOfNat (steps + 1) * dq) * qInv (qOfNat (steps + 1)) = dq
      rw [q_mul_comm (qOfNat _), q_mul_assoc, q_mul_inv _ hsne, q_mul_one]
    rw [eR] at hm2
    exact r_lt_trans (r_ofQ_lt_iff.mpr hm2) hdq_lt
  -- Quantize values with denominator Qden > 16 / eta
  rcases q_archimedean (qInv tol) with ⟨Q0, hQ0⟩
  let Qden := Q0 + 1
  have hQ_pos : 0 < Qden := Nat.succ_pos Q0
  have hQ_qpos : (0 : Q) < qOfNat Qden := q_nat_pos hQ_pos
  have hQ_inv_lt : qInvNat Qden hQ_pos < tol := by
    have h1 : qInv tol < qOfNat Qden := q_lt_trans hQ0 (by
      change mkQ' ⟨(Q0 : Int), 1, Nat.zero_lt_one⟩ < mkQ' ⟨((Q0 + 1 : Nat) : Int), 1, Nat.zero_lt_one⟩
      rw [q_lt_iff_rawLt]; simp; omega)
    have hm1 := q_mul_lt_mul_of_pos_right h1 htol0
    rw [q_inv_mul tol (fun h => htol0.2 h.symm)] at hm1
    have hm2 := q_div_lt_div_of_pos hm1 hQ_qpos
    have hQne : qOfNat Qden ≠ 0 := fun h => hQ_qpos.2 h.symm
    have eL : (1 : Q) / qOfNat Qden = qInvNat Qden hQ_pos := by
      show 1 * qInv (qOfNat Qden) = _; rw [q_one_mul]
      have h1d : qOfNat Qden * qInvNat Qden hQ_pos = 1 := by apply qSound; unfold rawEq rawMul; simp
      calc qInv (qOfNat Qden) = qInv (qOfNat Qden) * 1 := (q_mul_one _).symm
        _ = qInv (qOfNat Qden) * (qOfNat Qden * qInvNat Qden hQ_pos) := by rw [h1d]
        _ = (qInv (qOfNat Qden) * qOfNat Qden) * qInvNat Qden hQ_pos := (q_mul_assoc _ _ _).symm
        _ = 1 * qInvNat Qden hQ_pos := by rw [q_inv_mul _ hQne]
        _ = qInvNat Qden hQ_pos := q_one_mul _
    have eR : (qOfNat Qden * tol) / qOfNat Qden = tol := by
      show (qOfNat Qden * tol) * qInv (qOfNat Qden) = tol
      rw [q_mul_comm (qOfNat Qden), q_mul_assoc, q_mul_inv _ hQne, q_mul_one]
    rw [eL, eR] at hm2; exact hm2
  -- Define target value rawVal i j m = 3*eta/4 + lam * (L0 if m=0 else M(pts i, pts j, t_m))
  let q34eta : Q := qThreeQuarters * eta
  have h34_pos : (0 : Q) < q34eta := q_mul_pos (by
    change mkQ' ⟨0, 1, Nat.zero_lt_one⟩ < mkQ' ⟨3, 4, by omega⟩; rw [q_lt_iff_rawLt]; simp) heta0
  let target : Fin (n + 1) → Fin (n + 1) → Nat → R := fun i j m =>
    rOfQ q34eta + qSMul lam (if m = 0 then L0 i j else X.M (pts i) (pts j) (rOfQ (pwlGridPt a b steps m)))
  have hL0_nn : ∀ i j, (0 : R) ≤ L0 i j := fun i j =>
    le_rInf fun _ ⟨t, ht, hv⟩ => hv ▸ r_le_of_lt (X.pos _ _ t ht)
  have htarget_nn : ∀ i j m, (0 : R) ≤ target i j m := by
    intro i j m; dsimp only [target]
    have h1 : (0 : R) ≤ rOfQ q34eta := r_le_of_lt (r_ofQ_lt_iff.mpr h34_pos)
    have h2 : (0 : R) ≤ qSMul lam (if m = 0 then L0 i j else X.M (pts i) (pts j) (rOfQ (pwlGridPt a b steps m))) := by
      rw [← qSMul_zero lam]; apply qSMul_mono_pos hlam0
      by_cases hm : m = 0
      · simp only [hm, ↓reduceIte]; exact hL0_nn i j
      · simp only [hm, ↓reduceIte]
        have htm_pos : (0 : R) < rOfQ (pwlGridPt a b steps m) := by
          apply r_ofQ_lt_iff.mpr
          unfold pwlGridPt
          have hnn : (0 : Q) ≤ qOfNat m * ((b - a) / qOfNat (steps + 1)) := by
            have s := q_mul_le_mul_of_nonneg_right (by show (0 : Q) ≤ qOfNat m; change rawLe ⟨0, 1, Nat.zero_lt_one⟩ ⟨(m : Int), 1, Nat.zero_lt_one⟩; unfold rawLe; simp) (q_step_pos hab steps).1
            rw [q_zero_mul] at s; exact s
          have s := q_add_le_add_right hnn a; rw [q_zero_add, q_add_comm] at s
          exact q_lt_of_lt_of_le ha_pos s
        exact r_le_of_lt (X.pos _ _ _ htm_pos)
    have s := r_add_le_add h1 h2; rw [r_zero_add] at s; exact s
  -- Quantize target i j m to k / Qden
  let qK : Fin (n + 1) → Fin (n + 1) → Nat → Nat := fun i j m =>
    Classical.choose (r_floor_nat (qSMul (qOfNat Qden) (target i j m))
      (by rw [← qSMul_zero (qOfNat Qden)]; exact qSMul_mono_pos hQ_qpos (htarget_nn i j m)))
  have hqK_spec : ∀ i j m,
      rOfQ (mkQ (qK i j m : Int) Qden hQ_pos) ≤ target i j m ∧
      target i j m < rOfQ (mkQ (qK i j m : Int) Qden hQ_pos) + rOfQ (qInvNat Qden hQ_pos) := by
    intro i j m
    have hsp := Classical.choose_spec (r_floor_nat (qSMul (qOfNat Qden) (target i j m))
      (by rw [← qSMul_zero (qOfNat Qden)]; exact qSMul_mono_pos hQ_qpos (htarget_nn i j m)))
    have hQne : qOfNat Qden ≠ 0 := fun h => hQ_qpos.2 h.symm
    have hinv_Q : ∀ k : Nat, qInv (qOfNat Qden) * qOfNat k = mkQ (k : Int) Qden hQ_pos := by
      intro k
      have h1 : qOfNat Qden * mkQ (k : Int) Qden hQ_pos = qOfNat k := by
        apply qSound; unfold rawEq rawMul; simp; exact Int.mul_comm _ _
      calc qInv (qOfNat Qden) * qOfNat k = qInv (qOfNat Qden) * (qOfNat Qden * mkQ (k : Int) Qden hQ_pos) := by rw [h1]
        _ = (qInv (qOfNat Qden) * qOfNat Qden) * mkQ (k : Int) Qden hQ_pos := (q_mul_assoc _ _ _).symm
        _ = 1 * mkQ (k : Int) Qden hQ_pos := by rw [q_inv_mul _ hQne]
        _ = mkQ (k : Int) Qden hQ_pos := q_one_mul _
    have hcancel : qSMul (qInv (qOfNat Qden)) (qSMul (qOfNat Qden) (target i j m)) = target i j m := by
      rw [← qSMul_assoc_pos (q_inv_pos hQ_qpos) hQ_qpos, q_inv_mul _ hQne, qSMul_one]
    constructor
    · have s := qSMul_mono_pos (q_inv_pos hQ_qpos) hsp.1
      rw [qSMul_ofQ_pos (q_inv_pos hQ_qpos), hinv_Q, hcancel] at s; exact s
    · have s := qSMul_strictMono_pos (q_inv_pos hQ_qpos) hsp.2
      rw [qSMul_ofQ_pos (q_inv_pos hQ_qpos), hinv_Q, hcancel] at s
      have hadd1 : mkQ ((qK i j m + 1 : Nat) : Int) Qden hQ_pos = mkQ (qK i j m : Int) Qden hQ_pos + qInvNat Qden hQ_pos := by
        apply qSound; unfold rawEq rawAdd; simp [Int.add_mul]; ac_rfl
      rw [hadd1, r_ofQ_add] at s; exact s
  -- Target is symmetric in (i, j) and non-decreasing in m
  have htarget_symm : ∀ i j m, target i j m = target j i m := by
    intro i j m; dsimp only [target]
    congr 2
    by_cases hm : m = 0
    · simp only [hm, ↓reduceIte]
      have hsr : rngM i j = rngM j i := funext fun v => propext
        ⟨fun ⟨t, ht, hv⟩ => ⟨t, ht, hv ▸ X.symm _ _ t ht⟩, fun ⟨t, ht, hv⟩ => ⟨t, ht, hv ▸ X.symm _ _ t ht⟩⟩
      exact r_le_antisymm
        (le_rInf fun v hv => rInf_le (hsr.symm ▸ hv))
        (le_rInf fun v hv => rInf_le (hsr ▸ hv))
    · simp only [hm, ↓reduceIte]
      have htm_pos : (0 : R) < rOfQ (pwlGridPt a b steps m) := by
        apply r_ofQ_lt_iff.mpr; unfold pwlGridPt
        have hnn : (0 : Q) ≤ qOfNat m * ((b - a) / qOfNat (steps + 1)) := by
          have s := q_mul_le_mul_of_nonneg_right (by show (0 : Q) ≤ qOfNat m; change rawLe ⟨0, 1, Nat.zero_lt_one⟩ ⟨(m : Int), 1, Nat.zero_lt_one⟩; unfold rawLe; simp) (q_step_pos hab steps).1
          rw [q_zero_mul] at s; exact s
        have s := q_add_le_add_right hnn a; rw [q_zero_add, q_add_comm] at s
        exact q_lt_of_lt_of_le ha_pos s
      exact X.symm _ _ _ htm_pos
  have hqK_symm : ∀ i j m, qK i j m = qK j i m := by
    intro i j m
    -- Uniqueness of floor!
    have h1 := hqK_spec i j m
    have h2 := hqK_spec j i m
    rw [htarget_symm i j m] at h1
    have hlt1 : mkQ (qK i j m : Int) Qden hQ_pos < mkQ ((qK j i m + 1 : Nat) : Int) Qden hQ_pos := by
      have hadd1 : mkQ ((qK j i m + 1 : Nat) : Int) Qden hQ_pos = mkQ (qK j i m : Int) Qden hQ_pos + qInvNat Qden hQ_pos := by
        apply qSound; unfold rawEq rawAdd; simp [Int.add_mul]; ac_rfl
      rw [hadd1]; exact r_ofQ_lt_iff.mp (r_lt_of_le_of_lt h1.1 (r_ofQ_add _ _ ▸ h2.2))
    have hlt2 : mkQ (qK j i m : Int) Qden hQ_pos < mkQ ((qK i j m + 1 : Nat) : Int) Qden hQ_pos := by
      have hadd1 : mkQ ((qK i j m + 1 : Nat) : Int) Qden hQ_pos = mkQ (qK i j m : Int) Qden hQ_pos + qInvNat Qden hQ_pos := by
        apply qSound; unfold rawEq rawAdd; simp [Int.add_mul]; ac_rfl
      rw [hadd1]; exact r_ofQ_lt_iff.mp (r_lt_of_le_of_lt h2.1 (r_ofQ_add _ _ ▸ h1.2))
    change mkQ' ⟨(qK i j m : Int), Qden, hQ_pos⟩ < mkQ' ⟨((qK j i m + 1 : Nat) : Int), Qden, hQ_pos⟩ at hlt1
    change mkQ' ⟨(qK j i m : Int), Qden, hQ_pos⟩ < mkQ' ⟨((qK i j m + 1 : Nat) : Int), Qden, hQ_pos⟩ at hlt2
    rw [q_lt_iff_rawLt] at hlt1 hlt2; simp at hlt1 hlt2
    have hlt1' : (qK i j m : Int) < ((qK j i m + 1 : Nat) : Int) := by
      have hQp : (0 : Int) < (Qden : Int) := by omega
      exact Int.lt_of_mul_lt_mul_right hlt1 (Int.le_of_lt hQp)
    have hlt2' : (qK j i m : Int) < ((qK i j m + 1 : Nat) : Int) := by
      have hQp : (0 : Int) < (Qden : Int) := by omega
      exact Int.lt_of_mul_lt_mul_right hlt2 (Int.le_of_lt hQp)
    omega
  have htarget_mono : ∀ i j m, target i j m ≤ target i j (m + 1) := by
    intro i j m; dsimp only [target]
    apply r_add_le_add (r_le_refl _)
    apply qSMul_mono_pos hlam0
    have htm1_pos : (0 : R) < rOfQ (pwlGridPt a b steps (m + 1)) := by
      apply r_ofQ_lt_iff.mpr; unfold pwlGridPt
      have hnn : (0 : Q) ≤ qOfNat (m + 1) * ((b - a) / qOfNat (steps + 1)) := by
        have s := q_mul_le_mul_of_nonneg_right (by show (0 : Q) ≤ qOfNat (m + 1); change rawLe ⟨0, 1, Nat.zero_lt_one⟩ ⟨((m + 1 : Nat) : Int), 1, Nat.zero_lt_one⟩; unfold rawLe; simp; omega) (q_step_pos hab steps).1
        rw [q_zero_mul] at s; exact s
      have s := q_add_le_add_right hnn a; rw [q_zero_add, q_add_comm] at s
      exact q_lt_of_lt_of_le ha_pos s
    by_cases hm : m = 0
    · subst hm; simp only [↓reduceIte, Nat.succ_ne_zero]
      exact rInf_le ⟨rOfQ (pwlGridPt a b steps 1), htm1_pos, rfl⟩
    · simp only [hm, ↓reduceIte, Nat.succ_ne_zero]
      have htm_pos : (0 : R) < rOfQ (pwlGridPt a b steps m) := by
        apply r_ofQ_lt_iff.mpr; unfold pwlGridPt
        have hnn : (0 : Q) ≤ qOfNat m * ((b - a) / qOfNat (steps + 1)) := by
          have s := q_mul_le_mul_of_nonneg_right (by show (0 : Q) ≤ qOfNat m; change rawLe ⟨0, 1, Nat.zero_lt_one⟩ ⟨(m : Int), 1, Nat.zero_lt_one⟩; unfold rawLe; simp) (q_step_pos hab steps).1
          rw [q_zero_mul] at s; exact s
        have s := q_add_le_add_right hnn a; rw [q_zero_add, q_add_comm] at s
        exact q_lt_of_lt_of_le ha_pos s
      have hle_t : pwlGridPt a b steps m ≤ pwlGridPt a b steps (m + 1) := by
        rw [pwlGridPt_succ]
        have s := q_add_le_add_right (q_step_pos hab steps).1 (pwlGridPt a b steps m)
        rw [q_zero_add, q_add_comm] at s; exact s
      exact fm_nondec X (pts i) (pts j) htm_pos (r_ofQ_le_iff.mpr hle_t)
  have hqK_mono : ∀ i j m, mkQ (qK i j m : Int) Qden hQ_pos ≤ mkQ (qK i j (m + 1) : Int) Qden hQ_pos := by
    intro i j m
    have h1 := (hqK_spec i j m).1
    have h2 := (hqK_spec i j (m + 1)).2
    have hlt := r_lt_of_le_of_lt (r_le_trans h1 (htarget_mono i j m)) h2
    have hadd1 : mkQ ((qK i j (m + 1) + 1 : Nat) : Int) Qden hQ_pos =
                 mkQ (qK i j (m + 1) : Int) Qden hQ_pos + qInvNat Qden hQ_pos := by
      apply qSound; unfold rawEq rawAdd; simp [Int.add_mul]; ac_rfl
    have hltq : mkQ (qK i j m : Int) Qden hQ_pos < mkQ ((qK i j (m + 1) + 1 : Nat) : Int) Qden hQ_pos := by
      rw [hadd1]; exact r_ofQ_lt_iff.mp (r_ofQ_add _ _ ▸ hlt)
    change mkQ' ⟨(qK i j m : Int), Qden, hQ_pos⟩ < mkQ' ⟨((qK i j (m + 1) + 1 : Nat) : Int), Qden, hQ_pos⟩ at hltq
    rw [q_lt_iff_rawLt] at hltq; simp at hltq
    have hQp : (0 : Int) < (Qden : Int) := by omega
    have hlt' : (qK i j m : Int) < ((qK i j (m + 1) + 1 : Nat) : Int) :=
      Int.lt_of_mul_lt_mul_right hltq (Int.le_of_lt hQp)
    change rawLe ⟨(qK i j m : Int), Qden, hQ_pos⟩ ⟨(qK i j (m + 1) : Int), Qden, hQ_pos⟩
    unfold rawLe; dsimp only; exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  -- Build the PWLCode c
  rcases Quotient.exists_rep a with ⟨aRaw, haRaw⟩
  rcases Quotient.exists_rep b with ⟨bRaw, hbRaw⟩
  let valsList : List (List (List RawQ)) :=
    List.ofFn fun i : Fin (n + 1) =>
      List.ofFn fun j : Fin (n + 1) =>
        List.ofFn fun m : Fin (steps + 2) => (⟨(qK i j m.val : Int), Qden, hQ_pos⟩ : RawQ)
  let c : PWLCode := ⟨n, aRaw, bRaw, steps, valsList, w⟩
  have hlookup_c : ∀ (i j : Fin (n + 1)) (m : Nat), m ≤ steps + 1 →
      lookupVal c i.val j.val m = mkQ (qK i j m : Int) Qden hQ_pos := by
    intro i j m hm
    unfold lookupVal c valsList lookupRawQ
    rw [List.getElem?_ofFn]; simp only [i.isLt, ↓reduceDIte]
    rw [List.getElem?_ofFn]; simp only [j.isLt, ↓reduceDIte]
    rw [List.getElem?_ofFn]
    have hm' : m < steps + 2 := Nat.lt_succ_of_le hm
    simp [hm', mkQ]
  -- Window inequality for pwlEval on c!
  have hwin : ∀ i j : Fin (n + 1), i ≠ j → ∀ t : R, (0 : R) < t →
      rOfQ (eta / 2) + qSMul lam (X.M (pts i) (pts j) t) ≤
        pwlEval (mkQ' c.a) (mkQ' c.b) c.steps (lookupVal c i.val j.val) t ∧
      pwlEval (mkQ' c.a) (mkQ' c.b) c.steps (lookupVal c i.val j.val) t ≤
        rOfQ eta + qSMul lam (X.M (pts i) (pts j) t) := by
    intro i j _ t ht
    have ha_eq : mkQ' c.a = a := haRaw
    have hb_eq : mkQ' c.b = b := hbRaw
    rw [ha_eq, hb_eq]
    have hmono_c : ∀ m, m ≤ steps → lookupVal c i.val j.val m ≤ lookupVal c i.val j.val (m + 1) := by
      intro m hm
      rw [hlookup_c i j m (Nat.le_trans hm (Nat.le_succ _)), hlookup_c i j (m + 1) (Nat.add_le_add_right hm 1)]
      exact hqK_mono i j m
    -- Rational arithmetic: eta/2 = 8*tol, 3*eta/4 = 12*tol, eta = 16*tol
    have htol_r : (0 : R) < rOfQ tol := r_ofQ_lt_iff.mpr htol0
    have htol_nn : (0 : R) ≤ rOfQ tol := r_le_of_lt htol_r
    have h16_ne : qOfNat 16 ≠ 0 := fun h => (q_nat_pos (by omega)).2 h.symm
    have heta_eq : eta = qOfNat 16 * tol := by
      show eta = qOfNat 16 * (eta * qInv (qOfNat 16))
      rw [q_mul_comm eta, ← q_mul_assoc, q_mul_inv _ h16_ne, q_one_mul]
    have h8tol : eta / 2 = qOfNat 8 * tol := by
      rw [heta_eq]
      have h82 : qOfNat 16 / 2 = qOfNat 8 := by
        have h16 : qOfNat 16 = qOfNat 8 * 2 := by apply qSound; unfold rawEq rawMul; simp
        have h2ne : (2 : Q) ≠ 0 := fun h => q_zero_lt_two.2 h.symm
        show qOfNat 16 * qInv 2 = qOfNat 8
        rw [h16, q_mul_assoc, q_mul_inv 2 h2ne, q_mul_one]
      show (qOfNat 16 * tol) * qInv 2 = qOfNat 8 * tol
      calc (qOfNat 16 * tol) * qInv 2 = (qOfNat 16 * qInv 2) * tol := by
            rw [q_mul_assoc, q_mul_comm tol (qInv 2), ← q_mul_assoc]
        _ = qOfNat 8 * tol := congrArg (· * tol) h82
    have h12tol : q34eta = qOfNat 12 * tol := by
      dsimp only [q34eta]; rw [heta_eq]
      have h12 : qThreeQuarters * qOfNat 16 = qOfNat 12 := by apply qSound; unfold rawEq rawMul; simp
      rw [← q_mul_assoc, h12]
    have hq_succ : ∀ k : Nat, qOfNat k * tol + tol = qOfNat (k + 1) * tol := by
      intro k; rw [q_nat_add k 1, q_add_mul]
      have e1 : qOfNat 1 * tol = tol := q_one_mul tol
      rw [e1]
    -- Window check by 3 regions: t <= a, b <= t, and a < t < b (in some [t_m, t_{m+1}])
    have htol_le_r : rOfQ (qInvNat Qden hQ_pos) ≤ rOfQ tol := r_ofQ_le_iff.mpr hQ_inv_lt.1
    have hlo_gap : rOfQ (eta / 2) + rOfQ tol + rOfQ tol + rOfQ tol ≤ rOfQ q34eta := by
      rw [← r_ofQ_add, ← r_ofQ_add, ← r_ofQ_add, h8tol, h12tol]
      apply r_ofQ_le_iff.mpr
      rw [hq_succ 8, hq_succ 9, hq_succ 10]
      apply q_mul_le_mul_of_nonneg_right _ htol0.1
      change rawLe ⟨11, 1, Nat.zero_lt_one⟩ ⟨12, 1, Nat.zero_lt_one⟩; unfold rawLe; simp
    have hhi_gap : rOfQ q34eta + rOfQ tol + rOfQ tol ≤ rOfQ eta := by
      rw [← r_ofQ_add, ← r_ofQ_add, h12tol, heta_eq]
      apply r_ofQ_le_iff.mpr
      rw [hq_succ 12, hq_succ 13]
      apply q_mul_le_mul_of_nonneg_right _ htol0.1
      change rawLe ⟨14, 1, Nat.zero_lt_one⟩ ⟨16, 1, Nat.zero_lt_one⟩; unfold rawLe; simp
    -- Helper: lam*(M(t) - v) <= M(t) - v for M(t) >= v, etc.
    have hlam_diff : ∀ u v : R, v ≤ u → u - v ≤ rOfQ tol → qSMul lam u - qSMul lam v ≤ rOfQ tol := by
      intro u v hvu hdiff
      rw [← qSMul_sub_pos hlam0]
      have hnn : (0 : R) ≤ u - v := by have := r_add_le_add_right hvu (-v); rw [r_add_neg] at this; exact this
      exact r_le_trans (qSMul_le_self_of_le_one hlam0 hlam1.1 hnn) hdiff
    by_cases hta : t ≤ rOfQ a
    · have hev : pwlEval a b steps (lookupVal c i.val j.val) t = rOfQ (mkQ (qK i j 0 : Int) Qden hQ_pos) := by
        unfold pwlEval; simp only [hta, ↓reduceIte]; rw [hlookup_c i j 0 (Nat.zero_le _)]
      rw [hev]
      have hsp0 := hqK_spec i j 0
      dsimp only [target] at hsp0; simp only [↓reduceIte] at hsp0
      have hL0_le : L0 i j ≤ X.M (pts i) (pts j) t := rInf_le ⟨t, ht, rfl⟩
      have hMt_le : X.M (pts i) (pts j) t ≤ X.M (pts i) (pts j) (rOfQ a) := fm_nondec X _ _ ht hta
      have hdiff0 : X.M (pts i) (pts j) t - L0 i j ≤ rOfQ tol :=
        r_le_of_lt (r_lt_of_le_of_lt (r_add_le_add_right hMt_le _) (hlim_ab i j).1)
      have hlam_d := hlam_diff _ _ hL0_le hdiff0
      constructor
      · -- eta/2 + lam*M(t) <= eta/2 + lam*L0 + tol <= (3*eta/4 - tol) + lam*L0 <= qK0
        have h1 : qSMul lam (X.M (pts i) (pts j) t) ≤ qSMul lam (L0 i j) + rOfQ tol := by
          rw [r_sub_le_iff, r_add_comm] at hlam_d; exact hlam_d
        have h2 : rOfQ (eta / 2) + qSMul lam (X.M (pts i) (pts j) t) ≤
                  (rOfQ (eta / 2) + rOfQ tol) + qSMul lam (L0 i j) := by
          have s := r_add_le_add (r_le_refl (rOfQ (eta / 2))) h1
          rw [r_add_comm (qSMul lam (L0 i j)) (rOfQ tol), ← r_add_assoc] at s; exact s
        have h3 : (rOfQ (eta / 2) + rOfQ tol) + qSMul lam (L0 i j) + rOfQ tol ≤
                  rOfQ q34eta + qSMul lam (L0 i j) := by
          have hrearr : (rOfQ (eta / 2) + rOfQ tol) + qSMul lam (L0 i j) + rOfQ tol =
                        (rOfQ (eta / 2) + rOfQ tol + rOfQ tol) + qSMul lam (L0 i j) := by
            rw [r_add_assoc (rOfQ (eta / 2) + rOfQ tol), r_add_comm (qSMul lam (L0 i j)) (rOfQ tol), ← r_add_assoc]
          rw [hrearr]
          apply r_add_le_add _ (r_le_refl _)
          have htl : rOfQ (eta / 2) + rOfQ tol + rOfQ tol ≤ rOfQ (eta / 2) + rOfQ tol + rOfQ tol + rOfQ tol := by
            have s := r_add_le_add_right htol_nn (rOfQ (eta / 2) + rOfQ tol + rOfQ tol)
            rw [r_zero_add, r_add_comm (rOfQ tol)] at s; exact s
          exact r_le_trans htl hlo_gap
        have h4 : rOfQ (eta / 2) + qSMul lam (X.M (pts i) (pts j) t) + rOfQ tol ≤
                  rOfQ (mkQ (qK i j 0 : Int) Qden hQ_pos) + rOfQ tol :=
          r_le_trans (r_add_le_add h2 (r_le_refl _))
            (r_le_trans h3 (r_le_trans (r_le_of_lt hsp0.2) (r_add_le_add (r_le_refl _) htol_le_r)))
        have hfin := r_add_le_add_right h4 (-(rOfQ tol))
        rw [r_add_assoc, r_add_neg, r_add_zero, r_add_assoc, r_add_neg, r_add_zero] at hfin; exact hfin
      · -- qK0 <= 3*eta/4 + lam*L0 <= eta + lam*M(t)
        have h34_le_eta : rOfQ q34eta ≤ rOfQ eta := by
          have h1 : rOfQ q34eta ≤ rOfQ q34eta + rOfQ tol + rOfQ tol := by
            have s1 := r_add_le_add_right htol_nn (rOfQ q34eta)
            have s2 := r_add_le_add_right htol_nn (rOfQ q34eta + rOfQ tol)
            rw [r_zero_add, r_add_comm (rOfQ tol)] at s1 s2; exact r_le_trans s1 s2
          exact r_le_trans h1 hhi_gap
        exact r_le_trans hsp0.1 (r_add_le_add h34_le_eta (qSMul_mono_pos hlam0 hL0_le))
    · by_cases hbt : rOfQ b ≤ t
      · have hev : pwlEval a b steps (lookupVal c i.val j.val) t = rOfQ (mkQ (qK i j (steps + 1) : Int) Qden hQ_pos) := by
          unfold pwlEval; simp only [hta, hbt, ↓reduceIte]; rw [hlookup_c i j (steps + 1) (Nat.le_refl _)]
        rw [hev]
        have hspN := hqK_spec i j (steps + 1)
        dsimp only [target] at hspN; simp only [Nat.succ_ne_zero, ↓reduceIte, pwlGridPt_last] at hspN
        have hMb_le : X.M (pts i) (pts j) (rOfQ b) ≤ X.M (pts i) (pts j) t :=
          fm_nondec X _ _ (r_ofQ_lt_iff.mpr (q_lt_trans ha_pos hab)) hbt
        have hMt_le : X.M (pts i) (pts j) t ≤ Linf i j := le_rSup ⟨t, ht, rfl⟩
        have hdiffN : X.M (pts i) (pts j) t - X.M (pts i) (pts j) (rOfQ b) ≤ rOfQ tol :=
          r_le_of_lt (r_lt_of_le_of_lt (r_add_le_add_right hMt_le _) (hlim_ab i j).2)
        have hlam_d := hlam_diff _ _ hMb_le hdiffN
        constructor
        · have h1 : qSMul lam (X.M (pts i) (pts j) t) ≤ qSMul lam (X.M (pts i) (pts j) (rOfQ b)) + rOfQ tol := by
            rw [r_sub_le_iff, r_add_comm] at hlam_d; exact hlam_d
          have h2 : rOfQ (eta / 2) + qSMul lam (X.M (pts i) (pts j) t) + rOfQ tol ≤
                    rOfQ (mkQ (qK i j (steps + 1) : Int) Qden hQ_pos) + rOfQ tol := by
            have s1 : rOfQ (eta / 2) + qSMul lam (X.M (pts i) (pts j) t) + rOfQ tol ≤
                      (rOfQ (eta / 2) + rOfQ tol + rOfQ tol) + qSMul lam (X.M (pts i) (pts j) (rOfQ b)) := by
              have s := r_add_le_add (r_add_le_add (r_le_refl (rOfQ (eta / 2))) h1) (r_le_refl (rOfQ tol))
              have e : (rOfQ (eta / 2) + (qSMul lam (X.M (pts i) (pts j) (rOfQ b)) + rOfQ tol)) + rOfQ tol =
                       (rOfQ (eta / 2) + rOfQ tol + rOfQ tol) + qSMul lam (X.M (pts i) (pts j) (rOfQ b)) := by
                let u := rOfQ (eta / 2); let v := qSMul lam (X.M (pts i) (pts j) (rOfQ b)); let w := rOfQ tol
                calc (u + (v + w)) + w = (u + (w + v)) + w := by rw [r_add_comm v w]
                  _ = ((u + w) + v) + w := by rw [← r_add_assoc u w v]
                  _ = (u + w) + (v + w) := r_add_assoc _ _ _
                  _ = (u + w) + (w + v) := by rw [r_add_comm v w]
                  _ = ((u + w) + w) + v := (r_add_assoc _ _ _).symm
              rw [e] at s; exact s
            have htl : rOfQ (eta / 2) + rOfQ tol + rOfQ tol ≤ rOfQ q34eta := by
              have s := r_add_le_add_right htol_nn (rOfQ (eta / 2) + rOfQ tol + rOfQ tol)
              rw [r_zero_add, r_add_comm (rOfQ tol)] at s; exact r_le_trans s hlo_gap
            exact r_le_trans s1 (r_le_trans (r_add_le_add htl (r_le_refl _))
              (r_le_trans (r_le_of_lt hspN.2) (r_add_le_add (r_le_refl _) htol_le_r)))
          have hfin := r_add_le_add_right h2 (-(rOfQ tol))
          rw [r_add_assoc, r_add_neg, r_add_zero, r_add_assoc, r_add_neg, r_add_zero] at hfin; exact hfin
        · have h34_le_eta : rOfQ q34eta ≤ rOfQ eta := by
            have s1 := r_add_le_add_right htol_nn (rOfQ q34eta)
            have s2 := r_add_le_add_right htol_nn (rOfQ q34eta + rOfQ tol)
            rw [r_zero_add, r_add_comm (rOfQ tol)] at s1 s2; exact r_le_trans (r_le_trans s1 s2) hhi_gap
          exact r_le_trans hspN.1 (r_add_le_add h34_le_eta (qSMul_mono_pos hlam0 hMb_le))
      · -- a < t < b: find m <= steps with t_m <= t <= t_{m+1}
        have hta_lt : rOfQ a < t := by rcases r_lt_or_ge (rOfQ a) t with h | h; exact h; exact absurd h hta
        have htb_lt : t < rOfQ b := by rcases r_lt_or_ge t (rOfQ b) with h | h; exact h; exact absurd h hbt
        have hex_seg : ∃ m : Nat, m ≤ steps ∧ rOfQ (pwlGridPt a b steps m) ≤ t ∧ t ≤ rOfQ (pwlGridPt a b steps (m + 1)) := by
          have aux : ∀ k : Nat, k ≤ steps + 1 → t ≤ rOfQ (pwlGridPt a b steps k) →
              ∃ m : Nat, m ≤ steps ∧ rOfQ (pwlGridPt a b steps m) ≤ t ∧ t ≤ rOfQ (pwlGridPt a b steps (m + 1)) := by
            intro k; induction k with
            | zero =>
              intro _ hle0; rw [pwlGridPt_zero] at hle0; exact absurd hle0 hta
            | succ m ih =>
              intro hmb hlem1
              rcases r_le_total t (rOfQ (pwlGridPt a b steps m)) with hle | hge
              · exact ih (Nat.le_of_succ_le hmb) hle
              · exact ⟨m, Nat.le_of_succ_le_succ hmb, hge, hlem1⟩
          exact aux (steps + 1) (Nat.le_refl _) (by rw [pwlGridPt_last]; exact r_le_of_lt htb_lt)
        rcases hex_seg with ⟨m, hm, ht1, ht2⟩
        have hseg := pwlEval_seg_bounds hab steps (lookupVal c i.val j.val) hmono_c hm ht1 ht2
        rw [hlookup_c i j m (Nat.le_trans hm (Nat.le_succ _)),
            hlookup_c i j (m + 1) (Nat.add_le_add_right hm 1)] at hseg
        -- On [t_m, t_{m+1}], M(t_{m+1}) - M(t_m) < tol
        have hgrid_in : ∀ k : Nat, k ≤ steps + 1 → rOfQ a ≤ rOfQ (pwlGridPt a b steps k) ∧ rOfQ (pwlGridPt a b steps k) ≤ rOfQ b := by
          intro k hk
          have hgm : ∀ k1 k2 : Nat, k1 ≤ k2 → pwlGridPt a b steps k1 ≤ pwlGridPt a b steps k2 := by
            intro k1 k2 h12; unfold pwlGridPt
            have hq : qOfNat k1 ≤ qOfNat k2 := by
              change rawLe ⟨(k1 : Int), 1, Nat.zero_lt_one⟩ ⟨(k2 : Int), 1, Nat.zero_lt_one⟩; unfold rawLe; simp; omega
            have s := q_mul_le_mul_of_nonneg_right hq (q_step_pos hab steps).1
            rw [q_add_comm a, q_add_comm a]; exact q_add_le_add_right s a
          exact ⟨by have h0 := hgm 0 k (Nat.zero_le k); rw [pwlGridPt_zero] at h0; exact r_ofQ_le_iff.mpr h0,
                 by have h1 := hgm k (steps + 1) hk; rw [pwlGridPt_last] at h1; exact r_ofQ_le_iff.mpr h1⟩
        have htm_in := hgrid_in m (Nat.le_trans hm (Nat.le_succ _))
        have htm1_in := hgrid_in (m + 1) (Nat.add_le_add_right hm 1)
        have hstep_abs : rAbs (rOfQ (pwlGridPt a b steps (m + 1)) - rOfQ (pwlGridPt a b steps m)) < delta := by
          have e : rOfQ (pwlGridPt a b steps (m + 1)) - rOfQ (pwlGridPt a b steps m) = rOfQ ((b - a) / qOfNat (steps + 1)) := by
            rw [← r_ofQ_sub, pwlGridPt_succ]; apply congrArg rOfQ
            show (pwlGridPt a b steps m + _) + -(pwlGridPt a b steps m) = _
            rw [q_add_comm (pwlGridPt a b steps m), q_add_assoc, q_add_neg, q_add_zero]
          rw [e]
          have hpos_s : (0 : R) < rOfQ ((b - a) / qOfNat (steps + 1)) := r_ofQ_lt_iff.mpr (q_step_pos hab steps)
          have habs_eq : rAbs (rOfQ ((b - a) / qOfNat (steps + 1))) = rOfQ ((b - a) / qOfNat (steps + 1)) := by
            unfold rAbs
            have h0 : -(0 : R) = 0 := by
              change -(rOfQ 0) = rOfQ 0; rw [← r_ofQ_neg]
              apply rExt; intro q; change q < -0 ↔ q < 0
              have : (-0 : Q) = 0 := by apply qSound; unfold rawEq rawNeg; simp
              rw [this]
            exact r_le_antisymm (rMax_le (r_le_refl _) (r_le_trans (h0 ▸ r_neg_le_neg (r_le_of_lt hpos_s)) (r_le_of_lt hpos_s))) (le_rMax_left _ _)
          rw [habs_eq]; exact hstep_lt_delta
        have hM_step : X.M (pts i) (pts j) (rOfQ (pwlGridPt a b steps (m + 1))) -
                       X.M (pts i) (pts j) (rOfQ (pwlGridPt a b steps m)) < rOfQ tol := by
          have h := hunif i j _ _ htm1_in.1 htm1_in.2 htm_in.1 htm_in.2 hstep_abs
          exact (rAbs_lt_iff.mp h).2
        have hM_tm_le_t : X.M (pts i) (pts j) (rOfQ (pwlGridPt a b steps m)) ≤ X.M (pts i) (pts j) t :=
          fm_nondec X _ _ (r_lt_of_lt_of_le (r_ofQ_lt_iff.mpr ha_pos) htm_in.1) ht1
        have hM_t_le_tm1 : X.M (pts i) (pts j) t ≤ X.M (pts i) (pts j) (rOfQ (pwlGridPt a b steps (m + 1))) :=
          fm_nondec X _ _ ht ht2
        have hsp_m := hqK_spec i j m
        have hsp_m1 := hqK_spec i j (m + 1)
        -- Lower bound: eta/2 + lam*M(t) <= qK i j m <= pwlEval
        -- Upper bound: pwlEval <= qK i j (m+1) <= eta + lam*M(t)
        constructor
        · -- M(t) - (L0 if m=0 else M(t_m)) <= 2*tol
          have hbase_le : (if m = 0 then L0 i j else X.M (pts i) (pts j) (rOfQ (pwlGridPt a b steps m))) ≤ X.M (pts i) (pts j) t := by
            by_cases hm0 : m = 0
            · simp only [hm0, ↓reduceIte]; exact rInf_le ⟨t, ht, rfl⟩
            · simp only [hm0, ↓reduceIte]; exact hM_tm_le_t
          have hbase_diff : X.M (pts i) (pts j) t - (if m = 0 then L0 i j else X.M (pts i) (pts j) (rOfQ (pwlGridPt a b steps m))) ≤ rOfQ tol + rOfQ tol := by
            by_cases hm0 : m = 0
            · subst hm0; simp only [↓reduceIte]
              have h1 : X.M (pts i) (pts j) t - X.M (pts i) (pts j) (rOfQ a) ≤ rOfQ tol := by
                have s := r_add_le_add_right hM_t_le_tm1 (-(X.M (pts i) (pts j) (rOfQ a)))
                rw [pwlGridPt_zero] at hM_step
                exact r_le_trans s (r_le_of_lt hM_step)
              have h2 : X.M (pts i) (pts j) (rOfQ a) - L0 i j ≤ rOfQ tol := r_le_of_lt (hlim_ab i j).1
              have hsum := r_add_le_add h1 h2
              have e : (X.M (pts i) (pts j) t - X.M (pts i) (pts j) (rOfQ a)) +
                       (X.M (pts i) (pts j) (rOfQ a) - L0 i j) = X.M (pts i) (pts j) t - L0 i j := by
                let u := X.M (pts i) (pts j) t; let v := X.M (pts i) (pts j) (rOfQ a); let w := L0 i j
                show (u + -v) + (v + -w) = u + -w
                calc (u + -v) + (v + -w) = u + (-v + (v + -w)) := r_add_assoc _ _ _
                  _ = u + ((-v + v) + -w) := by congr 1; exact (r_add_assoc _ _ _).symm
                  _ = u + (0 + -w) := by rw [r_add_comm (-v) v, r_add_neg]
                  _ = u + -w := by rw [r_zero_add]
              rw [e] at hsum; exact hsum
            · simp only [hm0, ↓reduceIte]
              have h1 : X.M (pts i) (pts j) t - X.M (pts i) (pts j) (rOfQ (pwlGridPt a b steps m)) ≤ rOfQ tol :=
                r_le_trans (r_add_le_add_right hM_t_le_tm1 _) (r_le_of_lt hM_step)
              have h2 : rOfQ tol ≤ rOfQ tol + rOfQ tol := by
                have s := r_add_le_add_right htol_nn (rOfQ tol)
                rw [r_zero_add, r_add_comm] at s; exact s
              exact r_le_trans h1 h2
          have hlam_d : qSMul lam (X.M (pts i) (pts j) t) -
                        qSMul lam (if m = 0 then L0 i j else X.M (pts i) (pts j) (rOfQ (pwlGridPt a b steps m))) ≤
                        rOfQ tol + rOfQ tol := by
            rw [← qSMul_sub_pos hlam0]
            have hnn : (0 : R) ≤ X.M (pts i) (pts j) t - (if m = 0 then L0 i j else X.M (pts i) (pts j) (rOfQ (pwlGridPt a b steps m))) := by
              have := r_add_le_add_right hbase_le (-(if m = 0 then L0 i j else X.M (pts i) (pts j) (rOfQ (pwlGridPt a b steps m))))
              rw [r_add_neg] at this; exact this
            exact r_le_trans (qSMul_le_self_of_le_one hlam0 hlam1.1 hnn) hbase_diff
          have h1 : qSMul lam (X.M (pts i) (pts j) t) ≤
                    qSMul lam (if m = 0 then L0 i j else X.M (pts i) (pts j) (rOfQ (pwlGridPt a b steps m))) + (rOfQ tol + rOfQ tol) := by
            rw [r_sub_le_iff, r_add_comm] at hlam_d; exact hlam_d
          have h2 : rOfQ (eta / 2) + qSMul lam (X.M (pts i) (pts j) t) + rOfQ tol ≤
                    rOfQ (mkQ (qK i j m : Int) Qden hQ_pos) + rOfQ tol := by
            have s1 := r_add_le_add (r_add_le_add (r_le_refl (rOfQ (eta / 2))) h1) (r_le_refl (rOfQ tol))
            have e : (rOfQ (eta / 2) + (qSMul lam (if m = 0 then L0 i j else X.M (pts i) (pts j) (rOfQ (pwlGridPt a b steps m))) + (rOfQ tol + rOfQ tol))) + rOfQ tol =
                     (rOfQ (eta / 2) + rOfQ tol + rOfQ tol + rOfQ tol) + qSMul lam (if m = 0 then L0 i j else X.M (pts i) (pts j) (rOfQ (pwlGridPt a b steps m))) := by
              let u := rOfQ (eta / 2); let v := qSMul lam (if m = 0 then L0 i j else X.M (pts i) (pts j) (rOfQ (pwlGridPt a b steps m))); let w := rOfQ tol
              calc (u + (v + (w + w))) + w = (u + ((w + w) + v)) + w := by rw [r_add_comm v (w + w)]
                _ = ((u + (w + w)) + v) + w := by rw [← r_add_assoc u (w + w) v]
                _ = (u + (w + w)) + (v + w) := r_add_assoc _ _ _
                _ = (u + (w + w)) + (w + v) := by rw [r_add_comm v w]
                _ = ((u + (w + w)) + w) + v := (r_add_assoc _ _ _).symm
                _ = (((u + w) + w) + w) + v := by rw [← r_add_assoc u w w]
            rw [e] at s1
            exact r_le_trans s1 (r_le_trans (r_add_le_add hlo_gap (r_le_refl _))
              (r_le_trans (r_le_of_lt hsp_m.2) (r_add_le_add (r_le_refl _) htol_le_r)))
          have hfin := r_add_le_add_right h2 (-(rOfQ tol))
          rw [r_add_assoc, r_add_neg, r_add_zero, r_add_assoc, r_add_neg, r_add_zero] at hfin
          exact r_le_trans hfin hseg.1
        · -- Upper bound: pwlEval <= qK i j (m+1) <= 3*eta/4 + lam*M(t_{m+1}) <= 3*eta/4 + lam*M(t) + tol <= eta + lam*M(t)
          dsimp only [target] at hsp_m1
          simp only [Nat.succ_ne_zero, ↓reduceIte] at hsp_m1
          have hdiff_up : X.M (pts i) (pts j) (rOfQ (pwlGridPt a b steps (m + 1))) - X.M (pts i) (pts j) t ≤ rOfQ tol :=
            r_le_trans (r_add_le_add (r_le_refl _) (r_neg_le_neg hM_tm_le_t)) (r_le_of_lt hM_step)
          have hlam_up := hlam_diff _ _ hM_t_le_tm1 hdiff_up
          have h1 : qSMul lam (X.M (pts i) (pts j) (rOfQ (pwlGridPt a b steps (m + 1)))) ≤
                    qSMul lam (X.M (pts i) (pts j) t) + rOfQ tol := by
            rw [r_sub_le_iff, r_add_comm] at hlam_up; exact hlam_up
          have h2 : rOfQ q34eta + qSMul lam (X.M (pts i) (pts j) (rOfQ (pwlGridPt a b steps (m + 1)))) ≤
                    rOfQ eta + qSMul lam (X.M (pts i) (pts j) t) := by
            have s := r_add_le_add (r_le_refl (rOfQ q34eta)) h1
            have e : rOfQ q34eta + (qSMul lam (X.M (pts i) (pts j) t) + rOfQ tol) =
                     (rOfQ q34eta + rOfQ tol) + qSMul lam (X.M (pts i) (pts j) t) := by
              rw [r_add_comm (qSMul lam _), ← r_add_assoc]
            rw [e] at s
            have h3 : rOfQ q34eta + rOfQ tol ≤ rOfQ eta := by
              have s1 := r_add_le_add_right htol_nn (rOfQ q34eta + rOfQ tol)
              rw [r_zero_add, r_add_comm (rOfQ tol)] at s1; exact r_le_trans s1 hhi_gap
            exact r_le_trans s (r_add_le_add h3 (r_le_refl _))
          exact r_le_trans hseg.2 (r_le_trans hsp_m1.1 h2)
  -- Verify ValidPWLCode c using combinedFM!
  have ha_eq' : mkQ' c.a = a := haRaw
  have hb_eq' : mkQ' c.b = b := hbRaw
  have hcodeM_self : ∀ i t, (0 : R) < t → codeM c i i t = 1 := fun i _ _ => by unfold codeM; simp
  have hcodeM_symm : ∀ i j t, (0 : R) < t → codeM c i j t = codeM c j i t := by
    intro i j t _
    unfold codeM
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := fun h => hij h.symm
      simp only [hij, hji, ↓reduceIte]
      have hfn : lookupVal c i.val j.val = lookupVal c j.val i.val := by
        funext m
        by_cases hm : m ≤ steps + 1
        · rw [hlookup_c i j m hm, hlookup_c j i m hm, hqK_symm i j m]
        · have hm_ge : ¬ (m < steps + 2) := by omega
          simp only [lookupVal, c, valsList, lookupRawQ, List.getElem?_ofFn, i.isLt, j.isLt, hm_ge, ↓reduceDIte]
      rw [hfn]
  have hcodeM_mono_val : ∀ i j : Fin (n + 1), i ≠ j → ∀ m, m ≤ c.steps →
      lookupVal c i.val j.val m ≤ lookupVal c i.val j.val (m + 1) := by
    intro i j _ m hm
    rw [hlookup_c i j m (Nat.le_trans hm (Nat.le_succ _)), hlookup_c i j (m + 1) (Nat.add_le_add_right hm 1)]
    exact hqK_mono i j m
  have hcodeM_cont : ∀ i j : Fin (n + 1), ContinuousPos (codeM c i j) := by
    intro i j; unfold codeM
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]; exact continuousPos_const 1
    · simp only [hij, ↓reduceIte]
      exact pwlEval_cont (by rw [ha_eq', hb_eq']; exact hab) c.steps _ (hcodeM_mono_val i j hij)
  have hcodeM_nondec : ∀ i j : Fin (n + 1), ∀ t s : R, (0 : R) < t → t ≤ s → codeM c i j t ≤ codeM c i j s := by
    intro i j t s _ hts; unfold codeM
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]; exact r_le_refl 1
    · simp only [hij, ↓reduceIte]
      rcases @pwlEval_lip_ordered (mkQ' c.a) (mkQ' c.b) (by rw [ha_eq', hb_eq']; exact hab) c.steps _ (hcodeM_mono_val i j hij) with ⟨_, _, hlip⟩
      exact (hlip t s hts).1
  have hcodeM_win : ∀ i j : Fin (n + 1), i ≠ j → ∀ t : R, (0 : R) < t →
      rOfQ (eta / 2) + qSMul (1 - 2 * eta) (X.M (pts i) (pts j) t) ≤ codeM c i j t ∧
      codeM c i j t ≤ rOfQ eta + qSMul (1 - 2 * eta) (X.M (pts i) (pts j) t) := by
    intro i j hij t ht; unfold codeM; simp only [hij, ↓reduceIte]; exact hwin i j hij t ht
  let Z := combinedFM X n pts eta heta0 heta_lt (codeM c) hcodeM_self hcodeM_symm hcodeM_cont hcodeM_nondec hcodeM_win
  have hc : ValidPWLCode c := by
    refine ⟨by rw [ha_eq']; exact ha_pos, by rw [ha_eq', hb_eq']; exact hab, hcodeM_mono_val, ?_, hcodeM_symm, ?_, hw_len, hw_nn, hw_sum⟩
    · intro i j hij t ht
      refine ⟨Z.pos (Sum.inr i) (Sum.inr j) t ht, ?_⟩
      have hle := Z.le_one (Sum.inr i) (Sum.inr j) t ht
      have hne : Z.M (Sum.inr i) (Sum.inr j) t ≠ 1 := fun h1 => hij (Sum.inr.inj ((Z.eq_one_iff _ _ t ht).mp h1))
      rcases r_lt_or_ge (Z.M (Sum.inr i) (Sum.inr j) t) 1 with hlt | hge
      · exact hlt
      · exact absurd (r_le_antisymm hle hge) hne
    · intro i j k t s ht hs
      exact Z.tri (Sum.inr i) (Sum.inr j) (Sum.inr k) t s ht hs
  exact ⟨c, hc, rfl, rfl, hwin⟩

-- 5.9. MAIN THEOREM PART A: CFMM IS SEPARABLE
theorem cfmm_separable : IsSeparableCFMM := by
  refine ⟨D_enum, fun X r t0 hr0 hr1 ht0 => ?_⟩
  -- Pick rational rq with 0 < rq < r, rq < 1; set eta = rq / 6
  rcases r_exists_rat_between hr0 with ⟨rq, hrq0, hrq_lt⟩
  have hrq_qpos : (0 : Q) < rq := r_ofQ_lt_iff.mp hrq0
  have hrq_lt1 : rq < 1 := r_ofQ_lt_iff.mp (r_lt_trans hrq_lt hr1)
  let eta : Q := rq / qOfNat 6
  have h6_pos : (0 : Q) < qOfNat 6 := q_nat_pos (by omega)
  have heta0 : (0 : Q) < eta := q_mul_pos hrq_qpos (q_inv_pos h6_pos)
  have heta_lt_q4 : eta < qQuarter := by
    have h1 : rq / qOfNat 6 < 1 / qOfNat 6 := q_div_lt_div_of_pos hrq_lt1 h6_pos
    have h2 : (1 : Q) / qOfNat 6 < qQuarter := by
      have hinv6 : (1 : Q) / qOfNat 6 = qInvNat 6 (by omega) := by
        show 1 * qInv (qOfNat 6) = _; rw [q_one_mul]
        have h6ne : qOfNat 6 ≠ 0 := fun h => h6_pos.2 h.symm
        have h1d : qOfNat 6 * qInvNat 6 (by omega) = 1 := by apply qSound; unfold rawEq rawMul; simp
        calc qInv (qOfNat 6) = qInv (qOfNat 6) * 1 := (q_mul_one _).symm
          _ = qInv (qOfNat 6) * (qOfNat 6 * qInvNat 6 (by omega)) := by rw [h1d]
          _ = (qInv (qOfNat 6) * qOfNat 6) * qInvNat 6 (by omega) := (q_mul_assoc _ _ _).symm
          _ = 1 * qInvNat 6 (by omega) := by rw [q_inv_mul _ h6ne]
          _ = qInvNat 6 (by omega) := q_one_mul _
      rw [hinv6]; change mkQ' ⟨1, 6, by omega⟩ < mkQ' ⟨1, 4, by omega⟩; rw [q_lt_iff_rawLt]; simp
    exact q_lt_trans h1 h2
  have h4eta_lt_r : rOfQ (qOfNat 4 * eta) < r := by
    have h1 : qOfNat 4 * eta < rq := by
      dsimp only [eta]
      have h46 : qOfNat 4 / qOfNat 6 < 1 := by
        have h4lt6 : qOfNat 4 < qOfNat 6 := by
          change mkQ' ⟨4, 1, Nat.zero_lt_one⟩ < mkQ' ⟨6, 1, Nat.zero_lt_one⟩; rw [q_lt_iff_rawLt]; simp
        have h := q_div_lt_div_of_pos h4lt6 h6_pos
        have e : qOfNat 6 / qOfNat 6 = 1 := q_mul_inv _ (fun h => h6_pos.2 h.symm)
        rw [e] at h; exact h
      have hm := q_mul_lt_mul_of_pos_right h46 hrq_qpos
      rw [q_one_mul] at hm
      have e : qOfNat 4 * (rq / qOfNat 6) = (qOfNat 4 / qOfNat 6) * rq := by
        show qOfNat 4 * (rq * qInv (qOfNat 6)) = (qOfNat 4 * qInv (qOfNat 6)) * rq
        rw [q_mul_comm rq (qInv (qOfNat 6)), ← q_mul_assoc]
      rw [e]; exact hm
    exact r_lt_trans (r_ofQ_lt_iff.mpr h1) hrq_lt
  have h4eta_pos : (0 : R) < rOfQ (qOfNat 4 * eta) :=
    r_ofQ_lt_iff.mpr (q_mul_pos (q_nat_pos (by omega)) heta0)
  have h4eta_lt1 : rOfQ (qOfNat 4 * eta) < 1 := r_lt_trans h4eta_lt_r hr1
  -- Step 1: Finite (eta, t0)-net and disjoint Borel partition
  rcases finite_net_partition X heta0 ht0 with ⟨n, pts, E, hE_bor, hE_ball, hE_disj, hE_cov, hE_add⟩
  -- Step 2: Rational weights approximating p_i = mu(E_i)
  let p : Fin (n + 1) → R := fun i => X.mu.val (E i)
  have hp_nn : ∀ i, (0 : R) ≤ p i := fun i => X.mu.nonneg (E i)
  have hp_sum : sumFin (n + 1) p = 1 := by
    have hu := hE_add (fun _ => True) (IsBorel.of_open (fun _ _ => ⟨rOfQ qHalf, 1, r_ofQ_lt_iff.mpr qHalf_pos', r_ofQ_lt_iff.mpr qHalf_lt_one, r_ofQ_lt_iff.mpr q_zero_lt_one, fun _ _ => trivial⟩))
    rw [X.mu.univ] at hu
    have heq : (fun i => X.mu.val (fun x => True ∧ E i x)) = p := by
      funext i; dsimp only [p]; congr 1; funext x; exact propext ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
    rw [heq] at hu; exact hu.symm
  rcases approx_weights n p hp_nn hp_sum heta0 with ⟨w, hw_len, hw_nn, hw_sum, hw_approx⟩
  -- Step 3: Rational PWL code approximating M|_pts
  rcases approx_pwl_code X.space n pts heta0 heta_lt_q4 w hw_len hw_nn hw_sum with ⟨c, hc, hcn, hcw, hc_win⟩
  subst hcn
  -- Step 4: Single-space embedding into Z = X.space ⊕ Fin (c.n + 1)
  have hc_self : ∀ i t, (0 : R) < t → codeM c i i t = 1 := fun i _ _ => by unfold codeM; simp
  have hc_symm : ∀ i j t, (0 : R) < t → codeM c i j t = codeM c j i t := hc.2.2.2.2.1
  have hc_cont : ∀ i j, ContinuousPos (codeM c i j) := (codeFM c hc).cont
  have hc_nondec : ∀ i j t s, (0 : R) < t → t ≤ s → codeM c i j t ≤ codeM c i j s :=
    fun i j t s ht hts => fm_nondec (codeFM c hc) i j ht hts
  have hc_win' : ∀ i j : Fin (c.n + 1), i ≠ j → ∀ t : R, (0 : R) < t →
      rOfQ (eta / 2) + qSMul (1 - 2 * eta) (X.space.M (pts i) (pts j) t) ≤ codeM c i j t ∧
      codeM c i j t ≤ rOfQ eta + qSMul (1 - 2 * eta) (X.space.M (pts i) (pts j) t) := by
    intro i j hij t ht; unfold codeM; simp only [hij, ↓reduceIte]; exact hc_win i j hij t ht
  let Z := combinedFM X.space c.n pts eta heta0 heta_lt_q4 (codeM c) hc_self hc_symm hc_cont hc_nondec hc_win'
  have hF1 : IsIsometricEmbedding X.space Z Sum.inl := fun _ _ _ _ => rfl
  have hF2 : IsIsometricEmbedding (codeToMM c hc).space Z Sum.inr := fun _ _ _ _ => rfl
  -- Key closeness: for y ∈ E i, Z.M (inl y) (inr i) t0 > 1 - 4*eta
  have hclose : ∀ i y, E i y → 1 - rOfQ (qOfNat 4 * eta) < Z.M (Sum.inl y) (Sum.inr i) t0 := by
    intro i y hy
    have hball : 1 - rOfQ eta < X.space.M (pts i) y t0 := hE_ball i y hy
    rw [X.space.symm (pts i) y t0 ht0] at hball
    change 1 - rOfQ (qOfNat 4 * eta) < qSMul (1 - 2 * eta) (X.space.M y (pts i) t0)
    have h2eta_lt1 : 2 * eta < 1 := by
      have h1 := q_mul_lt_mul_of_pos_right heta_lt_q4 q_zero_lt_two; rw [q_mul_comm] at h1
      have e : qQuarter * 2 = qHalf := by apply qSound; unfold rawEq rawMul; simp
      rw [e] at h1; exact q_lt_trans h1 qHalf_lt_one
    have hlam0 : (0 : Q) < 1 - 2 * eta := q_sub_pos_iff.mpr h2eta_lt1
    have h1 := qSMul_strictMono_pos hlam0 hball
    have eL : qSMul (1 - 2 * eta) (1 - rOfQ eta) = rOfQ ((1 - 2 * eta) * (1 - eta)) := by
      change qSMul (1 - 2 * eta) (rOfQ 1 - rOfQ eta) = _
      rw [← r_ofQ_sub, qSMul_ofQ_pos hlam0]
    rw [eL] at h1
    -- Show 1 - 4*eta < (1 - 2*eta)*(1 - eta) = 1 - 3*eta + 2*eta^2
    have hq_lt : (1 : Q) - qOfNat 4 * eta < (1 - 2 * eta) * (1 - eta) := by
      have hexp : (1 - 2 * eta) * (1 - eta) = (1 - qOfNat 3 * eta) + (2 * eta) * eta := by
        show (1 + -(2 * eta)) * (1 + -eta) = (1 + -(qOfNat 3 * eta)) + (2 * eta) * eta
        rw [q_add_mul, q_one_mul, q_neg_mul, q_mul_add, q_mul_one, q_mul_neg, q_neg_add, q_neg_neg]
        have h3 : -(eta) + -(2 * eta) = -(qOfNat 3 * eta) := by
          rw [← q_neg_add]; congr 1
          have h12 : (1 : Q) + 2 = qOfNat 3 := by apply qSound; unfold rawEq rawAdd; simp
          calc eta + 2 * eta = 1 * eta + 2 * eta := by rw [q_one_mul]
            _ = (1 + 2) * eta := (q_add_mul _ _ _).symm
            _ = qOfNat 3 * eta := by rw [h12]
        calc (1 + -eta) + (-(2 * eta) + (2 * eta) * eta)
            = ((1 + -eta) + -(2 * eta)) + (2 * eta) * eta := (q_add_assoc _ _ _).symm
          _ = (1 + (-eta + -(2 * eta))) + (2 * eta) * eta := by congr 1; exact r_add_assoc |> fun _ => q_add_assoc _ _ _
          _ = (1 + -(qOfNat 3 * eta)) + (2 * eta) * eta := by rw [h3]
      rw [hexp]
      have h34 : (1 : Q) - qOfNat 4 * eta < 1 - qOfNat 3 * eta := by
        have hlt : qOfNat 3 * eta < qOfNat 4 * eta :=
          q_mul_lt_mul_of_pos_right (by change mkQ' ⟨3, 1, Nat.zero_lt_one⟩ < mkQ' ⟨4, 1, Nat.zero_lt_one⟩; rw [q_lt_iff_rawLt]; simp) heta0
        have s := q_add_lt_add_right (q_neg_lt_neg hlt) 1
        rw [q_add_comm _ 1, q_add_comm _ 1] at s; exact s
      have hpos_sq : (0 : Q) < (2 * eta) * eta := q_mul_pos (q_mul_pos q_zero_lt_two heta0) heta0
      have s := q_add_lt_add_right hpos_sq (1 - qOfNat 3 * eta)
      rw [q_zero_add, q_add_comm] at s
      exact q_lt_trans h34 s
    have h1_sub : 1 - rOfQ (qOfNat 4 * eta) = rOfQ (1 - qOfNat 4 * eta) := by
      change rOfQ 1 - rOfQ (qOfNat 4 * eta) = _; rw [← r_ofQ_sub]
    rw [h1_sub]
    exact r_lt_trans (r_ofQ_lt_iff.mpr hq_lt) h1
  -- Step 5: Verify prokhorovHolds at r = 4*eta and t0
  have hprok : prokhorovHolds Z (pushforward hF1 X.mu) (pushforward hF2 (codeToMM c hc).mu) (rOfQ (qOfNat 4 * eta)) t0 := by
    refine ⟨h4eta_pos, h4eta_lt1, fun A hA => ?_⟩
    have hA_X : IsBorel X.space (fun x => A (Sum.inl x)) := preimage_isBorel hF1 hA
    have heta_le_4eta : rOfQ eta ≤ rOfQ (qOfNat 4 * eta) := by
      apply r_ofQ_le_iff.mpr
      have h14 : (1 : Q) ≤ qOfNat 4 := by change rawLe ⟨1, 1, Nat.zero_lt_one⟩ ⟨4, 1, Nat.zero_lt_one⟩; unfold rawLe; simp
      have s := q_mul_le_mul_of_nonneg_right h14 heta0.1; rw [q_one_mul] at s; exact s
    constructor
    · -- Direction 1: mu(A) <= nu'(A^{4*eta, t0}) + 4*eta
      let S : Fin (c.n + 1) → Prop := fun i => enlarge Z A (rOfQ (qOfNat 4 * eta)) t0 (Sum.inr i)
      have hmu_le : (pushforward hF1 X.mu).val A ≤ sumFin (c.n + 1) (fun i => if S i then p i else 0) := by
        change X.mu.val (fun x => A (Sum.inl x)) ≤ _
        rw [hE_add (fun x => A (Sum.inl x)) hA_X]
        apply sumFin_mono; intro i
        by_cases hex : ∃ y, A (Sum.inl y) ∧ E i y
        · rcases hex with ⟨y, hAy, hEy⟩
          have hSi : S i := ⟨Sum.inl y, hAy, hclose i y hEy⟩
          simp only [hSi, ↓reduceIte]
          exact X.mu.mono _ _ (isBorel_and hA_X (hE_bor i)) (hE_bor i) (fun _ h => h.2)
        · have hemp : (fun x => A (Sum.inl x) ∧ E i x) = (fun _ => False) :=
            funext fun y => propext ⟨fun h => hex ⟨y, h⟩, False.elim⟩
          rw [hemp, X.mu.empty]
          by_cases hSi : S i <;> simp [hSi, hp_nn i, r_le_refl]
      have hnu_eq : (pushforward hF2 (codeToMM c hc).mu).val (enlarge Z A (rOfQ (qOfNat 4 * eta)) t0) =
                    sumFin (c.n + 1) (fun i => if S i then rOfQ (lookupRawQ w i.val) else 0) := by
        change sumFin (c.n + 1) (fun i => if S i then rOfQ (lookupRawQ c.weights i.val) else 0) = _
        rw [hcw]
      rw [hnu_eq]
      exact r_le_trans hmu_le (r_le_trans (hw_approx S).1 (r_add_le_add (r_le_refl _) heta_le_4eta))
    · -- Direction 2: nu'(A) <= mu(A^{4*eta, t0}) + 4*eta
      let S : Fin (c.n + 1) → Prop := fun i => A (Sum.inr i)
      have hnu_eq : (pushforward hF2 (codeToMM c hc).mu).val A =
                    sumFin (c.n + 1) (fun i => if S i then rOfQ (lookupRawQ w i.val) else 0) := by
        change sumFin (c.n + 1) (fun i => if S i then rOfQ (lookupRawQ c.weights i.val) else 0) = _
        rw [hcw]
      have hmu_ge : sumFin (c.n + 1) (fun i => if S i then p i else 0) ≤
                    (pushforward hF1 X.mu).val (enlarge Z A (rOfQ (qOfNat 4 * eta)) t0) := by
        -- Define B_S = fun y => ∃ i, S i ∧ E i y; B_S is Borel and B_S ⊆ enlarge A
        have hBS_sub : ∀ y, (∃ i : Fin (c.n + 1), S i ∧ E i y) →
            enlarge Z A (rOfQ (qOfNat 4 * eta)) t0 (Sum.inl y) := by
          rintro y ⟨i, hSi, hEy⟩
          refine ⟨Sum.inr i, hSi, ?_⟩
          rw [Z.symm (Sum.inr i) (Sum.inl y) t0 ht0]
          exact hclose i y hEy
        have hBS_bor : IsBorel X.space (fun y => ∃ i : Fin (c.n + 1), S i ∧ E i y) := by
          have aux : ∀ k : Nat, k ≤ c.n + 1 → IsBorel X.space (fun y => ∃ i : Fin (c.n + 1), i.val < k ∧ S i ∧ E i y) := by
            intro k; induction k with
            | zero => intro _; exact isBorel_ext (IsBorel.of_open (fun _ h => False.elim h)) fun _ =>
                ⟨False.elim, fun ⟨i, h0, _⟩ => absurd h0 (Nat.not_lt_zero i.val)⟩
            | succ m ih =>
              intro hmb
              have h1 := ih (Nat.le_of_succ_le hmb)
              have h2 : IsBorel X.space (fun y => S ⟨m, hmb⟩ ∧ E ⟨m, hmb⟩ y) := by
                by_cases hSm : S ⟨m, hmb⟩
                · exact isBorel_ext (hE_bor ⟨m, hmb⟩) fun y => ⟨fun h => ⟨hSm, h⟩, fun h => h.2⟩
                · exact isBorel_ext (IsBorel.of_open (fun _ h => False.elim h)) fun y => ⟨False.elim, fun h => hSm h.1⟩
              exact isBorel_ext (isBorel_or h1 h2) fun y => by
                constructor
                · rintro (⟨i, hilt, hSi, hEi⟩ | ⟨hSm, hEm⟩)
                  · exact ⟨i, Nat.lt_succ_of_lt hilt, hSi, hEi⟩
                  · exact ⟨⟨m, hmb⟩, Nat.lt_succ_self m, hSm, hEm⟩
                · rintro ⟨i, hilt, hSi, hEi⟩
                  by_cases him : i.val = m
                  · right; exact (Fin.ext him : i = ⟨m, hmb⟩) ▸ ⟨hSi, hEi⟩
                  · left; exact ⟨i, by omega, hSi, hEi⟩
          exact isBorel_ext (aux (c.n + 1) (Nat.le_refl _)) fun y =>
            ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, i.isLt, h⟩⟩
        have hBS_val : X.mu.val (fun y => ∃ i : Fin (c.n + 1), S i ∧ E i y) =
                       sumFin (c.n + 1) (fun i => if S i then p i else 0) := by
          rw [hE_add _ hBS_bor]
          congr 1; funext i
          by_cases hSi : S i
          · simp only [hSi, ↓reduceIte]
            dsimp only [p]; congr 1; funext y; apply propext
            exact ⟨fun h => h.2, fun h => ⟨⟨i, hSi, h⟩, h⟩⟩
          · simp only [hSi, ↓reduceIte]
            have hemp : (fun y => (∃ j : Fin (c.n + 1), S j ∧ E j y) ∧ E i y) = (fun _ => False) :=
              funext fun y => propext ⟨fun ⟨⟨j, hSj, hEj⟩, hEi⟩ => hSi ((hE_disj j i y hEj hEi) ▸ hSj), False.elim⟩
            rw [hemp, X.mu.empty]
        -- Enlarge A is open in Z, hence Borel in Z, hence its preimage in X is Borel!
        have henl_open : IsOpen Z (enlarge Z A (rOfQ (qOfNat 4 * eta)) t0) := by
          intro z ⟨x, hAx, hMx⟩
          have hball_open := @openBall_isOpen Z x (rOfQ (qOfNat 4 * eta)) t0 ht0
          rcases hball_open z hMx with ⟨rb, tb, hrb0, hrb1, htb, hsub⟩
          exact ⟨rb, tb, hrb0, hrb1, htb, fun w hw => ⟨x, hAx, hsub w hw⟩⟩
        have henl_X_bor : IsBorel X.space (fun y => enlarge Z A (rOfQ (qOfNat 4 * eta)) t0 (Sum.inl y)) :=
          preimage_isBorel hF1 (IsBorel.of_open henl_open)
        rw [← hBS_val]
        exact X.mu.mono _ _ hBS_bor henl_X_bor hBS_sub
      rw [hnu_eq]
      exact r_le_trans (hw_approx S).2 (r_add_le_add hmu_ge heta_le_4eta)
  -- Step 6: Conclude 1 - r < 1 - 4*eta ≤ M_P ≤ M_GP X (D_enum (encPWL c)) t0!
  refine ⟨encPWL c, ?_⟩
  rw [D_enum_hits c hc]
  have h1 : 1 - r < 1 - rOfQ (qOfNat 4 * eta) := by
    have s := r_add_lt_add_right (r_neg_lt_neg h4eta_lt_r) 1
    rw [r_add_comm (-r) 1, r_add_comm (-(rOfQ _)) 1] at s; exact s
  have h2 : 1 - rOfQ (qOfNat 4 * eta) ≤ M_P Z (pushforward hF1 X.mu) (pushforward hF2 (codeToMM c hc).mu) t0 :=
    M_P_ge_of_prokhorov hprok
  have h3 : M_P Z (pushforward hF1 X.mu) (pushforward hF2 (codeToMM c hc).mu) t0 ≤ M_GP X (codeToMM c hc) t0 :=
    @le_M_GP_of_embedding X (codeToMM c hc) t0 Z Sum.inl Sum.inr hF1 hF2
  exact r_lt_of_lt_of_le h1 (r_le_trans h2 h3)

end PartA

-- ============================================================================
-- SECTION 6: COMBINED COMPLETE RESOLUTION OF QUESTION 3
-- ============================================================================

theorem question3_resolution : IsSeparableCFMM ∧ ¬ IsCompletableCFMM :=
  ⟨cfmm_separable, cfmm_not_completable⟩

end FuzzyGromovProkhorov

#print axioms FuzzyGromovProkhorov.cfmm_separable
#print axioms FuzzyGromovProkhorov.cfmm_not_completable
#print axioms FuzzyGromovProkhorov.question3_resolution





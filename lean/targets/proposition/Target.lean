import Mathlib

def hardin229696Within : Finset (Fin 3 × Fin 3) := ∅

-- Entries are row indices in the current column and the next column, respectively.
def hardin229696Between : Finset (Fin 3 × Fin 3) :=
  {(0, 0), (1, 1), (2, 2), (1, 0), (2, 1)}

def hardin229696BondDefects {q k : ℕ} (E : Finset (Fin k × Fin k))
    (r t : Fin k → Fin q) : ℕ :=
  (E.filter fun e => r e.1 = t e.2).card

def hardin229696TailDefects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    (Fin k → Fin q) → List (Fin k → Fin q) → ℕ
  | _, [] => 0
  | r, t :: ts =>
    hardin229696BondDefects V r t + hardin229696BondDefects H t t +
      hardin229696TailDefects H V t ts

def hardin229696Defects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    List (Fin k → Fin q) → ℕ
  | [] => 0
  | r :: rs => hardin229696BondDefects H r r + hardin229696TailDefects H V r rs

def hardin229696Canonical {C : Type*} [LT C] {k : ℕ} (A : C → Fin k) : Prop :=
  ∀ p b, b < A p → ∃ q, q < p ∧ A q = b

-- finProdFinEquiv ranks cell (i, j) by i * n + j.
def hardin229696Count (n : ℕ) : ℕ :=
  letI : DecidablePred (fun A : Fin 3 × Fin n → Fin 3 =>
    @hardin229696Canonical (Fin 3 × Fin n)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A) :=
    fun _ => by
      unfold hardin229696Canonical
      infer_instance
  (Finset.univ.filter fun A : Fin 3 × Fin n → Fin 3 =>
    hardin229696Defects hardin229696Within hardin229696Between (List.ofFn fun j i => A (i, j)) = 2 ∧
    (@hardin229696Canonical (Fin 3 × Fin n)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A)).card

def wishpool_target_prop : Prop :=
  ∀ t : ℕ,
    (hardin229696Count (t + 11) : ℤ) =
      15 * hardin229696Count (t + 10) - 81 * hardin229696Count (t + 9) +
        185 * hardin229696Count (t + 8) - 162 * hardin229696Count (t + 7) +
        60 * hardin229696Count (t + 6) - 8 * hardin229696Count (t + 5)

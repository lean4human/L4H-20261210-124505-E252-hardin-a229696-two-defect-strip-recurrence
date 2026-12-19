-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.StripDefectsTwo.HardinA229696Strip

open D5.S3.Combinatorics.TraceAvoidingArrays
open D5.S3.StatisticalMechanics.Potts.StripDefects
open D5.S3.StatisticalMechanics.Potts.StripDefectsTwo

private theorem hardin229696_defects_eq (H V : Finset (Fin 3 × Fin 3))
    (columns : List (Fin 3 → Fin 3)) :
    hardin229696Defects H V columns = DefectTransfer.defects H V columns := by
  have bond_eq (E : Finset (Fin 3 × Fin 3)) (r s : Fin 3 → Fin 3) :
      hardin229696BondDefects E r s = DefectTransfer.bondDefects E r s := by
    unfold hardin229696BondDefects DefectTransfer.bondDefects
    apply congrArg Finset.card
    ext e
    simp only [Finset.mem_filter]
  have tail_eq (rs : List (Fin 3 → Fin 3)) (r : Fin 3 → Fin 3) :
      hardin229696TailDefects H V r rs = DefectTransfer.tailDefects H V r rs := by
    induction rs generalizing r with
    | nil => simp only [hardin229696TailDefects, DefectTransfer.tailDefects]
    | cons s ss ih =>
      simp only [hardin229696TailDefects, DefectTransfer.tailDefects, bond_eq, ih]
  cases columns with
  | nil => simp only [hardin229696Defects, DefectTransfer.defects]
  | cons r rs => simp only [hardin229696Defects, DefectTransfer.defects, bond_eq, tail_eq]

private theorem hardin229696_count_eq (n : ℕ) :
    hardin229696Count n = HardinA229696Strip.a n := by
  have within_eq : hardin229696Within = HardinA229588Strip.horizontal := by
    unfold hardin229696Within HardinA229588Strip.horizontal
    rfl
  have between_eq : hardin229696Between = HardinA229588Strip.between := by
    unfold hardin229696Between HardinA229588Strip.between
    rfl
  unfold hardin229696Count HardinA229696Strip.a
  -- The two filters carry different decidability instances. `congr` reduces the
  -- equality to the two predicates and closes the instance goal by subsingletons.
  congr 2
  simp only [hardin229696_defects_eq, within_eq, between_eq,
    hardin229696Canonical, HardinA233177Canonical.Canonical]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro t
  simpa only [hardin229696_count_eq] using HardinA229696Strip.result t

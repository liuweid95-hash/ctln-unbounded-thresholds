import CTLN.Quotient

/-!
# Certified Exact CTLN Witness `W2_n8_plastic_q132`

- Quotient classes: `m = 6`
- Total neurons: `n = 8`
- Inhibition ratio: `q = 33/25` (`1.3200`)
- Legal parameters: `ε = 1/1000`, `δ = 11/8325`
- Lyapunov matrix `P` rounded to `4` significant digits with exact rational `LDLᵀ`
  certificates for both `P` and `Q = P * M_quot + M_quotᵀ * P`.
- Nondegeneracy in Lean 4: Full global `IsNondegenerate` (all 2^8 - 1 subsets) + `FullSupportNondegenerate`.
-/

namespace CTLN.Witness.W2_n8_plastic_q132

open CTLN Matrix

abbrev m : ℕ := 6
abbrev n : ℕ := 8

def ε : ℚ := mkRat 1 1000
def δ : ℚ := mkRat 11 8325
def q : ℚ := mkRat 33 25

def w : Fin 6 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 3

def N₀ : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of fun i j =>
  match i.val, j.val with
  | 0, 1 => 1
  | 0, 2 => 1
  | 1, 3 => 1
  | 1, 4 => 1
  | 2, 1 => 1
  | 2, 4 => 1
  | 3, 2 => 1
  | 4, 0 => 1
  | 4, 1 => 1
  | 4, 3 => 1
  | 5, 2 => 1
  | _, _ => 0

def yStar : Fin 6 → ℚ
  | ⟨0, _⟩ => mkRat 4129181328690000 37701056907009587
  | ⟨1, _⟩ => mkRat 2111631504750 5385865272429941
  | ⟨2, _⟩ => mkRat 9645275819333250 37701056907009587
  | ⟨3, _⟩ => mkRat 320268750410250 2900081300539199
  | ⟨4, _⟩ => mkRat 559154019600000 2900081300539199
  | ⟨5, _⟩ => mkRat 320268750410250 2900081300539199

private def PLower : ℕ → ℕ → ℚ
  | 0, 0 => mkRat 56843 1000
  | 1, 0 => mkRat 67387 10000
  | 1, 1 => mkRat 26311 1000
  | 2, 0 => mkRat (-5439) 100
  | 2, 1 => mkRat (-33871) 1000
  | 2, 2 => mkRat 3524 25
  | 3, 0 => mkRat 49523 1000
  | 3, 1 => mkRat (-4141) 250
  | 3, 2 => mkRat (-26221) 500
  | 3, 3 => mkRat 97297 1000
  | 4, 0 => mkRat (-30799) 1000
  | 4, 1 => mkRat 2676 125
  | 4, 2 => mkRat (-42351) 1000
  | 4, 3 => mkRat (-9161) 250
  | 4, 4 => mkRat 16339 200
  | 5, 0 => mkRat (-137) 5
  | 5, 1 => mkRat (-35349) 10000
  | 5, 2 => mkRat 10651 250
  | 5, 3 => mkRat (-10161) 250
  | 5, 4 => mkRat 35793 5000
  | 5, 5 => mkRat 23311 1000
  | _, _ => 0

def P : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of fun i j =>
  if j.val ≤ i.val then PLower i.val j.val else PLower j.val i.val

def LP : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of fun i j =>
  match i.val, j.val with
  | 1, 0 => mkRat 67387 568430
  | 2, 0 => mkRat (-54390) 56843
  | 2, 1 => mkRat (-155881136000) 145018609531
  | 3, 0 => mkRat 49523 56843
  | 3, 1 => mkRat (-127526809210) 145018609531
  | 3, 2 => mkRat (-352534260428701) 718324689592005
  | 4, 0 => mkRat (-30799) 56843
  | 4, 1 => mkRat 142444016530 145018609531
  | 4, 2 => mkRat (-6509110541365151) 8619896275104060
  | 4, 3 => mkRat (-7041532906112285441) 14442568918044990333
  | 5, 0 => mkRat (-27400) 56843
  | 5, 1 => mkRat (-95846710) 8530506443
  | 5, 2 => mkRat 582913137327581 2154974068776015
  | 5, 3 => mkRat (-6560988227823734011) 14442568918044990333
  | 5, 4 => mkRat 81482295348813294971536 496841148104649451603995
  | a, b => if a == b then 1 else 0

def dP : Fin 6 → ℚ
  | ⟨0, _⟩ => mkRat 56843 1000
  | ⟨1, _⟩ => mkRat 145018609531 5684300000
  | ⟨2, _⟩ => mkRat 430994813755203 7250930476550
  | ⟨3, _⟩ => mkRat 4814189639348330111 239441563197335000
  | ⟨4, _⟩ => mkRat 33122743206976630106933 19256758557393320444000
  | ⟨5, _⟩ => mkRat 11592540053290511973104989741 7452617221569741774059925000

def LQ : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of fun i j =>
  match i.val, j.val with
  | 1, 0 => mkRat 3329562347 3333549278
  | 2, 0 => mkRat 175419051 175449962
  | 2, 1 => mkRat 11111551722027977 22176935348445443
  | 3, 0 => mkRat 1662985540 1666774639
  | 3, 1 => mkRat 11048960614225948 22176935348445443
  | 3, 2 => mkRat 18462599018365580638379 55301095106346958816513
  | 4, 0 => mkRat 97916208 98045567
  | 4, 1 => mkRat 11075539923399760 22176935348445443
  | 4, 2 => mkRat 18465297037293735268611 55301095106346958816513
  | 4, 3 => mkRat 30579970682469300121749106590 122819834657039874333197625439
  | 5, 0 => mkRat 4995958392 1666774639
  | 5, 1 => mkRat 33257346545478450 22176935348445443
  | 5, 2 => mkRat 55223233523896777017153 55301095106346958816513
  | 5, 3 => mkRat 92514382548619097112383920536 122819834657039874333197625439
  | 5, 4 => mkRat 153194027033708573717958058972298173 255609336378072750597517699305520291
  | a, b => if a == b then 1 else 0

def dQ : Fin 6 → ℚ
  | ⟨0, _⟩ => mkRat 1666774639 1665000000
  | ⟨1, _⟩ => mkRat 22176935348445443 11100719095740000000
  | ⟨2, _⟩ => mkRat 55301095106346958816513 36924597355161662595000000
  | ⟨3, _⟩ => mkRat 122819834657039874333197625439 92076323352067686429494145000000
  | ⟨4, _⟩ => mkRat 255609336378072750597517699305520291 204495024703971390764774046355935000000
  | ⟨5, _⟩ => mkRat 510045569177296309110612627698684500969079 106397386267372782436216742335922821128750000

theorem blowupSize_eq : blowupSize w = n := by decide

theorem weights_pos : ∀ c : Fin m, 0 < w c := by decide

theorem inhibitionRatio_eq : inhibitionRatio ε δ = q := by
  norm_num [inhibitionRatio, ε, δ, q, mkRat]

theorem legal_params : LegalParams ε δ := by
  norm_num [LegalParams, ε, δ, mkRat]

theorem nonEdge_N₀ : IsNonEdgeMatrix N₀ :=
  isNonEdgeMatrix_of_checkNonEdge (by decide)

theorem quotient_positive : FullSupportPositive (quotientMatrix N₀ w ε δ) := by
  rw [quotientMatrix_eq_fast]
  exact fullSupportPositive_of_check (y := yStar) (by decide +kernel)

theorem quotient_positiveStable : PositiveStable (quotientMatrix N₀ w ε δ) := by
  rw [quotientMatrix_eq_fast]
  exact positiveStable_of_checkLyapunovCert _ P LP LQ dP dQ (by decide +kernel)

/-- Full global CTLN nondegeneracy across all `2^8 - 1` nonempty subsets
verified via the exact count-tuple reduction (`blowup_isNondegenerate_of_check`). -/
theorem global_nondegenerate :
    IsNondegenerate (ctlnMatrix (blowupNonEdge N₀ (blowupClass w)) ε δ) :=
  blowup_isNondegenerate_of_check N₀ (blowupClass w) w ε δ
    (ne_of_gt legal_params.1) (blowupClass_card w) (by decide +kernel)

/-- Certified full `8`-neuron non-clique CTLN blow-up witness `W2_n8_plastic_q132` at `q = 33/25`. -/
theorem certified_blowup :
    let N_full := blowupNonEdge N₀ (blowupClass w)
    let M_full := ctlnMatrix N_full ε δ
    blowupSize w = n ∧
    inhibitionRatio ε δ = q ∧
    IsNonEdgeMatrix N_full ∧
    LegalParams ε δ ∧
    FullSupportPositive M_full ∧
    PositiveStable M_full ∧
    FullSupportNondegenerate M_full ∧
    IsNondegenerate M_full := by
  have h := blowup_witness_of_quotient N₀ w ε δ weights_pos nonEdge_N₀ legal_params
    quotient_positive quotient_positiveStable
  rcases h with ⟨hN, hleg, hpos, hstab, _⟩
  have hfs := fullSupportNondegenerate_of_pos_stable hpos hstab
  exact ⟨blowupSize_eq, inhibitionRatio_eq, hN, hleg, hpos, hstab, hfs, global_nondegenerate⟩

/-- Headline existential theorem on literal `Fin 8` for witness `W2_n8_plastic_q132` (`q = 33/25`). -/
theorem exists_counterexample :
    ∃ N : Matrix (Fin n) (Fin n) ℚ,
      IsNonEdgeMatrix N ∧
      LegalParams ε δ ∧
      inhibitionRatio ε δ = q ∧
      FullSupportPositive (ctlnMatrix N ε δ) ∧
      PositiveStable (ctlnMatrix N ε δ) ∧
      FullSupportNondegenerate (ctlnMatrix N ε δ) ∧
      IsNondegenerate (ctlnMatrix N ε δ) := by
  have h := certified_blowup
  rcases h with ⟨hsize, hq, hN, hleg, hpos, hstab, hfs, hnd⟩
  have hcast : ∀ (k : ℕ) (hk : blowupSize w = k),
      ∃ N : Matrix (Fin k) (Fin k) ℚ,
        IsNonEdgeMatrix N ∧
        LegalParams ε δ ∧
        inhibitionRatio ε δ = q ∧
        FullSupportPositive (ctlnMatrix N ε δ) ∧
        PositiveStable (ctlnMatrix N ε δ) ∧
        FullSupportNondegenerate (ctlnMatrix N ε δ) ∧
        IsNondegenerate (ctlnMatrix N ε δ) := by
    intro k hk
    subst hk
    exact ⟨blowupNonEdge N₀ (blowupClass w), hN, hleg, hq, hpos, hstab, hfs, hnd⟩
  exact hcast n hsize

end CTLN.Witness.W2_n8_plastic_q132

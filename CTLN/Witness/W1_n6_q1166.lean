import CTLN.Quotient

/-!
# Certified Exact CTLN Witness `W1_n6_q1166`

- Quotient classes: `m = 6`
- Total neurons: `n = 6`
- Inhibition ratio: `q = 583/500` (`1.1660`)
- Legal parameters: `ε = 1/10000`, `δ = 53/454500`
- Lyapunov matrix `P` rounded to `6` significant digits with exact rational `LDLᵀ`
  certificates for both `P` and `Q = P * M_quot + M_quotᵀ * P`.
- Nondegeneracy in Lean 4: Full global `IsNondegenerate` (all 2^6 - 1 subsets) + `FullSupportNondegenerate`.
-/

namespace CTLN.Witness.W1_n6_q1166

open CTLN Matrix

abbrev m : ℕ := 6
abbrev n : ℕ := 6

def ε : ℚ := mkRat 1 10000
def δ : ℚ := mkRat 53 454500
def q : ℚ := mkRat 583 500

def w : Fin 6 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 1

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
  | ⟨0, _⟩ => mkRat 7040003698586700000 67200335773043664251
  | ⟨1, _⟩ => mkRat 10784483275635000 402397220197866253
  | ⟨2, _⟩ => mkRat 21599725817313045000 67200335773043664251
  | ⟨3, _⟩ => mkRat 10941198576633045000 67200335773043664251
  | ⟨4, _⟩ => mkRat 14878147652802000000 67200335773043664251
  | ⟨5, _⟩ => mkRat 10941198576633045000 67200335773043664251

private def PLower : ℕ → ℕ → ℚ
  | 0, 0 => mkRat 310157 200
  | 1, 0 => mkRat (-3141199) 5000
  | 1, 1 => mkRat 1019143 1000
  | 2, 0 => mkRat (-1597901) 1000
  | 2, 1 => mkRat (-1184897) 1000
  | 2, 2 => mkRat 7335361 1000
  | 3, 0 => mkRat 2347857 1000
  | 3, 1 => mkRat (-20467) 20
  | 3, 2 => mkRat (-2941139) 1000
  | 3, 3 => mkRat 4001783 1000
  | 4, 0 => mkRat (-248469) 200
  | 4, 1 => mkRat 454009 250
  | 4, 2 => mkRat (-330259) 125
  | 4, 3 => mkRat (-327957) 200
  | 4, 4 => mkRat 18764 5
  | 5, 0 => mkRat (-4295431) 10000
  | 5, 1 => mkRat 1705281 1000000
  | 5, 2 => mkRat 515587 500
  | 5, 3 => mkRat (-7446897) 10000
  | 5, 4 => mkRat (-886619) 20000
  | 5, 5 => mkRat 232707 1250
  | _, _ => 0

def P : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of fun i j =>
  if j.val ≤ i.val then PLower i.val j.val else PLower j.val i.val

def LP : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of fun i j =>
  match i.val, j.val with
  | 1, 0 => mkRat (-3141199) 7753925
  | 2, 0 => mkRat (-1597901) 1550785
  | 2, 1 => mkRat (-3946368748340) 1646925598543
  | 3, 0 => mkRat 2347857 1550785
  | 3, 1 => mkRat (-2799465441035) 29644660773774
  | 3, 2 => mkRat (-190761654476586657) 356430686038037548
  | 4, 0 => mkRat (-248469) 310157
  | 4, 1 => mkRat 50894770348225 29644660773774
  | 4, 2 => mkRat (-426306318084526277) 712861372076075096
  | 4, 3 => mkRat (-162128688327530677204811) 219439576646043130028884
  | 5, 0 => mkRat (-4295431) 15507850
  | 5, 1 => mkRat (-53442309407959) 237157286190192
  | 5, 2 => mkRat 904250735329791172 6683075363213204025
  | 5, 3 => mkRat (-5327871712887768517504673) 21943957664604313002888400
  | 5, 4 => mkRat 1056393763886537036516769253 12004129707291994765740863460
  | a, b => if a == b then 1 else 0

def dP : Fin 6 → ℚ
  | ⟨0, _⟩ => mkRat 310157 200
  | ⟨1, _⟩ => mkRat 14822330386887 19384812500
  | ⟨2, _⟩ => mkRat 267323014528528161 205865699817875
  | ⟨3, _⟩ => mkRat 54859894161510782507221 801969043585584483000
  | ⟨4, _⟩ => mkRat 1800619456093799214861129519 877758306584172520115536000
  | ⟨5, _⟩ => mkRat 6472824669652216081313718177639653 12004129707291994765740863460000000

def LQ : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of fun i j =>
  match i.val, j.val with
  | 1, 0 => mkRat 3026649630157 3024005301400
  | 2, 0 => mkRat 744001271 743607861
  | 2, 1 => mkRat 2732988328211752930600 5480009973685377464853
  | 3, 0 => mkRat 45379799126 45360079521
  | 3, 1 => mkRat 2737301943746339243000 5480009973685377464853
  | 3, 2 => mkRat 6242235984738438552370615956 18705322650099953827712054785
  | 4, 0 => mkRat 60495863163 60480106028
  | 4, 1 => mkRat 2738021448615909160750 5480009973685377464853
  | 4, 2 => mkRat 429066844847397771560748563 1290022251731031298462900330
  | 4, 3 => mkRat 42528377780640069039407756645881849 169847367282428730573960050809399669
  | 5, 0 => mkRat 9077368137671 9072015904200
  | 5, 1 => mkRat 2728922621811234395653 5480009973685377464853
  | 5, 2 => mkRat 2491745890289075835572221252833 7482129060039981531084821914000
  | 5, 3 => mkRat 17001959469172113597497633575528486847 67938946912971492229584020323759867600
  | 5, 4 => mkRat 616948932594490168833952268487856665036377 3086308833881079305450237413135577317388280
  | a, b => if a == b then 1 else 0

def dQ : Fin 6 → ℚ
  | ⟨0, _⟩ => mkRat 15120026507 15150000000
  | ⟨1, _⟩ => mkRat 1826669991228459154951 9162736063242000000000000
  | ⟨2, _⟩ => mkRat 3741064530019990765542410957 24906645330400040577756885000000
  | ⟨3, _⟩ => mkRat 169847367282428730573960050809399669 1275235371670564352204269334967375000000
  | ⟨4, _⟩ => mkRat 8573080094114109181806215036487714770523 68618336382101207151879860526997466276000000
  | ⟨5, _⟩ => mkRat 6730631455481081995266945392290135747236802330009891 56109094599958021773085316170804795630118930400000000000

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

/-- Full global CTLN nondegeneracy across all `2^6 - 1` nonempty subsets
verified via the exact count-tuple reduction (`blowup_isNondegenerate_of_check`). -/
theorem global_nondegenerate :
    IsNondegenerate (ctlnMatrix (blowupNonEdge N₀ (blowupClass w)) ε δ) :=
  blowup_isNondegenerate_of_check N₀ (blowupClass w) w ε δ
    (ne_of_gt legal_params.1) (blowupClass_card w) (by decide +kernel)

/-- Certified full `6`-neuron non-clique CTLN blow-up witness `W1_n6_q1166` at `q = 583/500`. -/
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

/-- Headline existential theorem on literal `Fin 6` for witness `W1_n6_q1166` (`q = 583/500`). -/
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

end CTLN.Witness.W1_n6_q1166

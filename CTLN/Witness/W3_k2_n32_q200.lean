import CTLN.Quotient

/-!
# Certified Exact CTLN Witness `W3_k2_n32_q200`

- Quotient classes: `m = 7`
- Total neurons: `n = 32`
- Inhibition ratio: `q = 2` (`2.0000`)
- Legal parameters: `ε = 1/10000`, `δ = 2/9999`
- Lyapunov matrix `P` rounded to `3` significant digits with exact rational `LDLᵀ`
  certificates for both `P` and `Q = P * M_quot + M_quotᵀ * P`.
- Nondegeneracy in Lean 4: `FullSupportNondegenerate` (plus exact-rational count-tuple / cluster-subset checks in `scripts/check_nondegeneracy.py`).
-/

namespace CTLN.Witness.W3_k2_n32_q200

open CTLN Matrix

abbrev m : ℕ := 7
abbrev n : ℕ := 32

def ε : ℚ := mkRat 1 10000
def δ : ℚ := mkRat 2 9999
def q : ℚ := 2

def w : Fin 7 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 1
  | ⟨6, _⟩ => 25

def N₀ : Matrix (Fin 7) (Fin 7) ℚ := Matrix.of fun i j =>
  match i.val, j.val with
  | 0, 3 => 1
  | 1, 0 => 1
  | 1, 2 => 1
  | 1, 4 => 1
  | 2, 3 => 1
  | 3, 1 => 1
  | 4, 0 => 1
  | 4, 5 => 1
  | 5, 0 => 1
  | 5, 1 => 1
  | 6, 1 => 1
  | _, _ => 0

def yStar : Fin 7 → ℚ
  | ⟨0, _⟩ => mkRat 6997500339978000699990000 4020682876897462507588790107
  | ⟨1, _⟩ => mkRat 96979501619934001299990000 4020682876897462507588790107
  | ⟨2, _⟩ => mkRat 6997500339978000699990000 4020682876897462507588790107
  | ⟨3, _⟩ => mkRat 141966003159848003799960000 4020682876897462507588790107
  | ⟨4, _⟩ => mkRat 48989500859962000899990000 4020682876897462507588790107
  | ⟨5, _⟩ => mkRat 120972102499882002899970000 4020682876897462507588790107
  | ⟨6, _⟩ => mkRat 141966003159848003799960000 4020682876897462507588790107

private def PLower : ℕ → ℕ → ℚ
  | 0, 0 => mkRat 109 10
  | 1, 0 => mkRat (-9449) 1000
  | 1, 1 => mkRat 2231 100
  | 2, 0 => mkRat (-457) 250
  | 2, 1 => mkRat (-2369) 1000
  | 2, 2 => mkRat 2039 250
  | 3, 0 => mkRat 501 500
  | 3, 1 => mkRat (-367) 100
  | 3, 2 => mkRat (-566) 125
  | 3, 3 => mkRat 9449 1000
  | 4, 0 => mkRat (-651) 200
  | 4, 1 => mkRat (-929) 200
  | 4, 2 => mkRat 1517 100
  | 4, 3 => mkRat (-3973) 500
  | 4, 4 => mkRat 621 20
  | 5, 0 => mkRat 8577 1000
  | 5, 1 => mkRat (-356) 25
  | 5, 2 => mkRat (-261) 100
  | 5, 3 => mkRat 3343 5000
  | 5, 4 => mkRat (-787) 125
  | 5, 5 => mkRat 821 50
  | 6, 0 => mkRat (-109) 20
  | 6, 1 => mkRat 314 25
  | 6, 2 => mkRat (-1149) 100
  | 6, 3 => mkRat 1381 250
  | 6, 4 => mkRat (-577) 25
  | 6, 5 => mkRat (-2023) 1000
  | 6, 6 => mkRat 1823 50
  | _, _ => 0

def P : Matrix (Fin 7) (Fin 7) ℚ := Matrix.of fun i j =>
  if j.val ≤ i.val then PLower i.val j.val else PLower j.val i.val

def LP : Matrix (Fin 7) (Fin 7) ℚ := Matrix.of fun i j =>
  match i.val, j.val with
  | 1, 0 => mkRat (-9449) 10900
  | 2, 0 => mkRat (-457) 2725
  | 2, 1 => mkRat (-43094872) 153895399
  | 3, 0 => mkRat 501 5450
  | 3, 1 => mkRat (-30535102) 153895399
  | 3, 2 => mkRat (-36813115) 48247428
  | 4, 0 => mkRat (-651) 2180
  | 4, 1 => mkRat (-81386995) 153895399
  | 4, 2 => mkRat 1928807762335 1037609186568
  | 4, 3 => mkRat 20971478107 235246007782
  | 5, 0 => mkRat 8577 10900
  | 5, 1 => mkRat (-74171927) 153895399
  | 5, 2 => mkRat (-473551513373) 1037609186568
  | 5, 3 => mkRat (-921011425321) 1176230038910
  | 5, 4 => mkRat (-10734072090937839647) 23546418415401422295
  | 6, 0 => mkRat (-1) 2
  | 6, 1 => mkRat 85406950 153895399
  | 6, 2 => mkRat (-196406082455) 129701148321
  | 6, 3 => mkRat (-5078173244) 117623003891
  | 6, 4 => mkRat (-880251385580387792) 1569761227693428153
  | 6, 5 => mkRat 3952654520468096666175 11122818403175257219037
  | a, b => if a == b then 1 else 0

def dP : Fin 7 → ℚ
  | ⟨0, _⟩ => mkRat 109 10
  | ⟨1, _⟩ => mkRat 153895399 10900000
  | ⟨2, _⟩ => mkRat 129701148321 19236924875
  | ⟨3, _⟩ => mkRat 117623003891 24123714000
  | ⟨4, _⟩ => mkRat 14127851049240853377 5059200643359692000
  | ⟨5, _⟩ => mkRat 11122818403175257219037 7848806138467140765000
  | ⟨6, _⟩ => mkRat 28607144172106001993217763 2224563680635051443807400

def LQ : Matrix (Fin 7) (Fin 7) ℚ := Matrix.of fun i j =>
  match i.val, j.val with
  | 1, 0 => mkRat 49708886169 49675243724
  | 2, 0 => mkRat 12470717989 12418810931
  | 2, 1 => mkRat 243707255158367984 501329451168915227
  | 3, 0 => mkRat 24900961717 24837621862
  | 3, 1 => mkRat 250292886069990860 501329451168915227
  | 3, 2 => mkRat 10313260431280823562532391 33648131772968379817561060
  | 4, 0 => mkRat 199131397291 99350487448
  | 4, 1 => mkRat 990793123745828237 1002658902337830454
  | 4, 2 => mkRat 2127110827613768050331543 3364813177296837981756106
  | 4, 3 => mkRat 159268074222242122437889221765360 319190579284111979821809042417851
  | 5, 0 => mkRat 496452646053 496752437240
  | 5, 1 => mkRat 2531340881023745903 5013294511689152270
  | 5, 2 => mkRat 13194691778198978114542789 33648131772968379817561060
  | 5, 3 => mkRat 612781897046402387911594179425333 2234334054988783858752663296924957
  | 5, 4 => mkRat 3147834997931512517756211992821896078997 19046726087162781420398587058379981710541
  | 6, 0 => mkRat 2491616238369 99350487448
  | 6, 1 => mkRat 12309032972220284419 1002658902337830454
  | 6, 2 => mkRat 47917868597446042371585241 6729626354593675963512212
  | 6, 3 => mkRat 13329811690595817223855377406805185 2234334054988783858752663296924957
  | 6, 4 => mkRat 25780568344361426079575653200244431474995 6348908695720927140132862352793327236847
  | 6, 5 => mkRat 173260142600778644450011131145800645205468198780215 37083535949246491167990432704207497521250829930516
  | a, b => if a == b then 1 else 0

def dQ : Fin 7 → ℚ
  | ⟨0, _⟩ => mkRat 12418810931 12498750000
  | ⟨1, _⟩ => mkRat 501329451168915227 2483513809981380000000
  | ⟨2, _⟩ => mkRat 1682406588648418990878053 12531982955594958386932500000
  | ⟨3, _⟩ => mkRat 203121277726253078068423936084087 1529307589081412862708150177000000000
  | ⟨4, _⟩ => mkRat 2116302898573642380044287450931109078949 7092414671692968191640596922524649220000000
  | ⟨5, _⟩ => mkRat 9270883987311622791997608176051874380312707482629 83321093688674034997372393998574378741618513312500000
  | ⟨6, _⟩ => mkRat 54619247301998513306702073509700814700898220041358949389 5932772415304250643019781385749932283439792775603671744000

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

/-- Certified full `32`-neuron non-clique CTLN blow-up witness `W3_k2_n32_q200` at `q = 2`. -/
theorem certified_blowup :
    let N_full := blowupNonEdge N₀ (blowupClass w)
    let M_full := ctlnMatrix N_full ε δ
    blowupSize w = n ∧
    inhibitionRatio ε δ = q ∧
    IsNonEdgeMatrix N_full ∧
    LegalParams ε δ ∧
    FullSupportPositive M_full ∧
    PositiveStable M_full ∧
    FullSupportNondegenerate M_full := by
  have h := blowup_witness_of_quotient N₀ w ε δ weights_pos nonEdge_N₀ legal_params
    quotient_positive quotient_positiveStable
  rcases h with ⟨hN, hleg, hpos, hstab, _⟩
  have hfs := fullSupportNondegenerate_of_pos_stable hpos hstab
  exact ⟨blowupSize_eq, inhibitionRatio_eq, hN, hleg, hpos, hstab, hfs⟩

/-- Headline existential theorem on literal `Fin 32` for witness `W3_k2_n32_q200` (`q = 2`). -/
theorem exists_counterexample :
    ∃ N : Matrix (Fin n) (Fin n) ℚ,
      IsNonEdgeMatrix N ∧
      LegalParams ε δ ∧
      inhibitionRatio ε δ = q ∧
      FullSupportPositive (ctlnMatrix N ε δ) ∧
      PositiveStable (ctlnMatrix N ε δ) ∧
      FullSupportNondegenerate (ctlnMatrix N ε δ) := by
  have h := certified_blowup
  rcases h with ⟨hsize, hq, hN, hleg, hpos, hstab, hfs⟩
  have hcast : ∀ (k : ℕ) (hk : blowupSize w = k),
      ∃ N : Matrix (Fin k) (Fin k) ℚ,
        IsNonEdgeMatrix N ∧
        LegalParams ε δ ∧
        inhibitionRatio ε δ = q ∧
        FullSupportPositive (ctlnMatrix N ε δ) ∧
        PositiveStable (ctlnMatrix N ε δ) ∧
        FullSupportNondegenerate (ctlnMatrix N ε δ) := by
    intro k hk
    subst hk
    exact ⟨blowupNonEdge N₀ (blowupClass w), hN, hleg, hq, hpos, hstab, hfs⟩
  exact hcast n hsize

end CTLN.Witness.W3_k2_n32_q200

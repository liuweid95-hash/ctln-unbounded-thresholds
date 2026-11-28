import CTLN.Quotient

/-!
# Certified Exact CTLN Witness `W4_k2_n107_q260`

- Quotient classes: `m = 7`
- Total neurons: `n = 107`
- Inhibition ratio: `q = 13/5` (`2.6000`)
- Legal parameters: `ε = 1/10000`, `δ = 13/49995`
- Lyapunov matrix `P` rounded to `4` significant digits with exact rational `LDLᵀ`
  certificates for both `P` and `Q = P * M_quot + M_quotᵀ * P`.
- Nondegeneracy in Lean 4: `FullSupportNondegenerate` (plus exact-rational count-tuple / cluster-subset checks in `scripts/check_nondegeneracy.py`).
-/

namespace CTLN.Witness.W4_k2_n107_q260

open CTLN Matrix

abbrev m : ℕ := 7
abbrev n : ℕ := 107

def ε : ℚ := mkRat 1 10000
def δ : ℚ := mkRat 13 49995
def q : ℚ := mkRat 13 5

def w : Fin 7 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 1
  | ⟨6, _⟩ => 100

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
  | ⟨0, _⟩ => mkRat 10356432458772840759990000 30171265618536256878303818407
  | ⟨1, _⟩ => mkRat 213619174323747841539990000 30171265618536256878303818407
  | ⟨2, _⟩ => mkRat 10356432458772840759990000 30171265618536256878303818407
  | ⟨3, _⟩ => mkRat 291789334166358804339960000 30171265618536256878303818407
  | ⟨4, _⟩ => mkRat 107309337211868921019990000 30171265618536256878303818407
  | ⟨5, _⟩ => mkRat 254503484373043123319970000 30171265618536256878303818407
  | ⟨6, _⟩ => mkRat 291789334166358804339960000 30171265618536256878303818407

private def PLower : ℕ → ℕ → ℚ
  | 0, 0 => mkRat 5101 50
  | 1, 0 => mkRat 10297 5000
  | 1, 1 => mkRat 11021 500
  | 2, 0 => mkRat (-10741) 250
  | 2, 1 => mkRat (-61297) 10000
  | 2, 2 => mkRat 11451 500
  | 3, 0 => mkRat (-3847) 250
  | 3, 1 => mkRat 1981 100
  | 3, 2 => mkRat 44879 100000
  | 3, 3 => mkRat 2697 50
  | 4, 0 => mkRat (-85329) 1000
  | 4, 1 => mkRat (-607) 50
  | 4, 2 => mkRat 22293 500
  | 4, 3 => mkRat 20079 10000
  | 4, 4 => mkRat 89737 1000
  | 5, 0 => mkRat 6858 125
  | 5, 1 => mkRat (-17661) 500
  | 5, 2 => mkRat (-4191) 250
  | 5, 3 => mkRat (-36313) 500
  | 5, 4 => mkRat (-8637) 250
  | 5, 5 => mkRat 12437 100
  | 6, 0 => mkRat (-14759) 1000
  | 6, 1 => mkRat 10179 1000
  | 6, 2 => mkRat (-15781) 10000
  | 6, 3 => mkRat 12307 1000
  | 6, 4 => mkRat (-8287) 2500
  | 6, 5 => mkRat (-9737) 500
  | 6, 6 => mkRat 13329 200
  | _, _ => 0

def P : Matrix (Fin 7) (Fin 7) ℚ := Matrix.of fun i j =>
  if j.val ≤ i.val then PLower i.val j.val else PLower j.val i.val

def LP : Matrix (Fin 7) (Fin 7) ℚ := Matrix.of fun i j =>
  match i.val, j.val with
  | 1, 0 => mkRat 10297 510100
  | 2, 0 => mkRat (-10741) 25505
  | 2, 1 => mkRat (-13421798310) 56112092791
  | 3, 0 => mkRat (-3847) 25505
  | 3, 1 => mkRat 51317656180 56112092791
  | 3, 2 => mkRat (-6839107143078111) 19918034447761300
  | 4, 0 => mkRat (-85329) 102020
  | 4, 1 => mkRat (-26569906435) 56112092791
  | 4, 2 => mkRat 691222395373413 398360688955226
  | 4, 3 => mkRat 1553095676440845435650 65329236679470724090169
  | 5, 0 => mkRat 13716 25505
  | 5, 1 => mkRat (-92913434040) 56112092791
  | 5, 2 => mkRat (-133139953246632) 199180344477613
  | 5, 3 => mkRat (-63436118002374560907200) 65329236679470724090169
  | 5, 4 => mkRat (-67659876753466156840964162) 178313551080385851123779433
  | 6, 0 => mkRat (-14759) 102020
  | 6, 1 => mkRat 26721406615 56112092791
  | 6, 2 => mkRat (-1483480919704858) 995901722388065
  | 6, 3 => mkRat (-2622082876251231650360) 65329236679470724090169
  | 6, 4 => mkRat (-162459632499823001385319037) 297189251800643085206299055
  | 6, 5 => mkRat 192781589302162676534812473381 730545081874295531712912113635
  | a, b => if a == b then 1 else 0

def dP : Fin 7 → ℚ
  | ⟨0, _⟩ => mkRat 5101 50
  | ⟨1, _⟩ => mkRat 56112092791 2550500000
  | ⟨2, _⟩ => mkRat 199180344477613 56112092791000
  | ⟨3, _⟩ => mkRat 65329236679470724090169 1991803444776130000000
  | ⟨4, _⟩ => mkRat 178313551080385851123779433 65329236679470724090169000
  | ⟨5, _⟩ => mkRat 146109016374859106342582422727 89156775540192925561889716500
  | ⟨6, _⟩ => mkRat 18505328674428499144215687289910917 365272540937147765856456056817500

def LQ : Matrix (Fin 7) (Fin 7) ℚ := Matrix.of fun i j =>
  match i.val, j.val with
  | 1, 0 => mkRat 1002058355863 1006549145780
  | 2, 0 => mkRat 10041475658069 10065491457800
  | 2, 1 => mkRat 908418614974415122653 1824207994970415745510
  | 3, 0 => mkRat 10027812613119 10065491457800
  | 3, 1 => mkRat 835538459303417898123 1824207994970415745510
  | 3, 2 => mkRat 297326540271118606626411828763 909888272860826387770740330302
  | 4, 0 => mkRat 2005414682961 1006549145780
  | 4, 1 => mkRat 169072461631432229377 182420799497041574551
  | 4, 2 => mkRat 903618592517352507584713530500 1364832409291239581656110495453
  | 4, 3 => mkRat 5514753457037162451031395398384403578740 11795992993915994511084645128179352888987
  | 5, 0 => mkRat 250768225261 251637286445
  | 5, 1 => mkRat 86114798059656793088 182420799497041574551
  | 5, 2 => mkRat 456736231760957996419453846570 1364832409291239581656110495453
  | 5, 3 => mkRat 2837804747900173976924742603456217595020 11795992993915994511084645128179352888987
  | 5, 4 => mkRat 863851806581013524197670011292915131553359701521 5216901634986500282509322111960783149132415363230
  | 6, 0 => mkRat 100317541076729 1006549145780
  | 6, 1 => mkRat 8662120095852932787853 182420799497041574551
  | 6, 2 => mkRat 45198399527546240444137489671965 1364832409291239581656110495453
  | 6, 3 => mkRat 282941534246575521074204517971334723252830 11795992993915994511084645128179352888987
  | 6, 4 => mkRat 8628297282570819804329119404011170869375840003307 521690163498650028250932211196078314913241536323
  | 6, 5 => mkRat 1438252584829977846095749273517008514153481725113950320560 101085607784357481276557220515316916605307825629090663833
  | a, b => if a == b then 1 else 0

def dQ : Fin 7 → ℚ
  | ⟨0, _⟩ => mkRat 50327457289 49995000000
  | ⟨1, _⟩ => mkRat 182420799497041574551 1006448490865422000000000
  | ⟨2, _⟩ => mkRat 454944136430413193885370165151 3040042623618197839892415000000000
  | ⟨3, _⟩ => mkRat 11795992993915994511084645128179352888987 90979728403354030513196325626896980000000000
  | ⟨4, _⟩ => mkRat 521690163498650028250932211196078314913241536323 1769222009192490436745030499549980243054715195000000
  | ⟨5, _⟩ => mkRat 101085607784357481276557220515316916605307825629090663833 869396657470500272080178529958264511802917020282279500000000
  | ⟨6, _⟩ => mkRat 23986874686210348912153834682986803767954077280875970130286713433 157930467536842258638171194989477163927573898197699616822838593750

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

/-- Certified full `107`-neuron non-clique CTLN blow-up witness `W4_k2_n107_q260` at `q = 13/5`. -/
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

/-- Headline existential theorem on literal `Fin 107` for witness `W4_k2_n107_q260` (`q = 13/5`). -/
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

end CTLN.Witness.W4_k2_n107_q260

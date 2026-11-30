import BBFM.Binary.AllUnimodal
import BBFM.Binary.SourceCentralLCFinite

/-! Public results and the open target for the binary numerator. -/

open Polynomial

namespace BBFM

/-- Revised BBFM Conjecture 6: the actual binary numerator is unimodal for
every n >= 2, including the zero coefficient tail. -/
theorem revisedConjecture6 (n : ℕ) (hn : 2 ≤ n) :
    BinaryResearch.CoeffUnimodal (numB n) :=
  BinaryResearch.binary_numerator_unimodal n hn

/-- Two coefficient positions of revised Conjecture 7, for every n >= 6.
This is a partial result, with the two positions explicit. -/
theorem binaryLogConcavityBesideCenter (n : ℕ) (hn : 6 ≤ n) :
    (numB n).coeff (BinaryResearch.center n - 2) *
        (numB n).coeff (BinaryResearch.center n) ≤
      ((numB n).coeff (BinaryResearch.center n - 1)) ^ 2 ∧
    (numB n).coeff (BinaryResearch.center n) *
        (numB n).coeff (BinaryResearch.center n + 2) ≤
      ((numB n).coeff (BinaryResearch.center n + 1)) ^ 2 :=
  BinaryResearch.source_adjacent_to_center_logconcavity_all n hn

/-- OPEN: full binary log-concavity for n >= 6, revised BBFM Conjecture 7. -/
def RevisedConjecture7 : Prop := BinaryResearch.CorrectedBinaryLogConcavity

end BBFM

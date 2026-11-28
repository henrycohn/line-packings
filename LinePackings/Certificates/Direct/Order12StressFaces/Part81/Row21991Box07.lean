module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21991 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21991_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21991Pattern row21991Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box21991_7_start : Option (Grid 12) := box21991_7_startRows.map Grid.ofRows
private theorem box21991_7_start_eq : (some (angleStart row21991Pattern row21991Cuts (206743370393976, 207112806300908))) = box21991_7_start := by decide +kernel

private def box21991_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_7_start.bind (run row21991Orientation.signs 18 0x805150212130321073857185b3752130321097baa5b785b7a587a2877385215394603210))).map Grid.toRows)
private def box21991_7_gram0_run0 : Option (Grid 12) := box21991_7_gram0_run0Rows.map Grid.ofRows
private theorem box21991_7_gram0_run0_eq : (box21991_7_start.bind (run row21991Orientation.signs 18 0x805150212130321073857185b3752130321097baa5b785b7a587a2877385215394603210)) = box21991_7_gram0_run0 := by decide +kernel

private theorem box21991_7_gram0_run : box21991_7_start.bind (run row21991Orientation.signs 18 0x805150212130321073857185b3752130321097baa5b785b7a587a2877385215394603210) = box21991_7_gram0_run0 :=
  box21991_7_gram0_run0_eq

private def box21991_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_7_gram0_run0 0 0 0 7 (131293896856176) false).map Grid.toRows)
private def box21991_7_gram0_left : Option (Grid 12) := box21991_7_gram0_leftRows.map Grid.ofRows
private theorem box21991_7_gram0_left_eq : splitChild? row21991Orientation.signs box21991_7_gram0_run0 0 0 0 7 (131293896856176) false = box21991_7_gram0_left := by decide +kernel

private def box21991_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_7_gram0_run0 0 0 0 7 (131293896856176) true).map Grid.toRows)
private def box21991_7_gram0_right : Option (Grid 12) := box21991_7_gram0_rightRows.map Grid.ofRows
private theorem box21991_7_gram0_right_eq : splitChild? row21991Orientation.signs box21991_7_gram0_run0 0 0 0 7 (131293896856176) true = box21991_7_gram0_right := by decide +kernel

private def box21991_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_7_gram0_left.bind (run row21991Orientation.signs 25 0xb1877130703282713210b1752153a07271303210807270322130321082a7a273215321303210215321303210215321303210))).map Grid.toRows)
private def box21991_7_gram1_run0 : Option (Grid 12) := box21991_7_gram1_run0Rows.map Grid.ofRows
private theorem box21991_7_gram1_run0_eq : (box21991_7_gram0_left.bind (run row21991Orientation.signs 25 0xb1877130703282713210b1752153a07271303210807270322130321082a7a273215321303210215321303210215321303210)) = box21991_7_gram1_run0 := by decide +kernel

private theorem box21991_7_gram1_run : box21991_7_gram0_left.bind (run row21991Orientation.signs 25 0xb1877130703282713210b1752153a07271303210807270322130321082a7a273215321303210215321303210215321303210) = box21991_7_gram1_run0 :=
  box21991_7_gram1_run0_eq

private def box21991_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_7_gram1_run0 0 0 0 8 (150160051830390) false).map Grid.toRows)
private def box21991_7_gram1_left : Option (Grid 12) := box21991_7_gram1_leftRows.map Grid.ofRows
private theorem box21991_7_gram1_left_eq : splitChild? row21991Orientation.signs box21991_7_gram1_run0 0 0 0 8 (150160051830390) false = box21991_7_gram1_left := by decide +kernel

private def box21991_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_7_gram1_run0 0 0 0 8 (150160051830390) true).map Grid.toRows)
private def box21991_7_gram1_right : Option (Grid 12) := box21991_7_gram1_rightRows.map Grid.ofRows
private theorem box21991_7_gram1_right_eq : splitChild? row21991Orientation.signs box21991_7_gram1_run0 0 0 0 8 (150160051830390) true = box21991_7_gram1_right := by decide +kernel

private def box21991_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_7_gram1_left.bind (run row21991Orientation.signs 32 0xa094a064a693908363a263727351804176b094a0b6909460a9409840a640813071307320321040b7b4a7b097a0877385b0757094a0849083a27321535081805197b094a0a6907490218094609840813073205310321097b8a087b4a5b075a0849083548150818271b05180515021218098408130))).map Grid.toRows)
private def box21991_7_gram2_run0 : Option (Grid 12) := box21991_7_gram2_run0Rows.map Grid.ofRows
private theorem box21991_7_gram2_run0_eq : (box21991_7_gram1_left.bind (run row21991Orientation.signs 32 0xa094a064a693908363a263727351804176b094a0b6909460a9409840a640813071307320321040b7b4a7b097a0877385b0757094a0849083a27321535081805197b094a0a6907490218094609840813073205310321097b8a087b4a5b075a0849083548150818271b05180515021218098408130)) = box21991_7_gram2_run0 := by decide +kernel

private def box21991_7_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_7_gram2_run0.bind (run row21991Orientation.signs 26 0xa094a064a693908363a263727351804176b094a0b6909460a9409840a640813071307320321040b7b4a7b097a0877385b0757094))).map Grid.toRows)
private def box21991_7_gram2_run32 : Option (Grid 12) := box21991_7_gram2_run32Rows.map Grid.ofRows
private theorem box21991_7_gram2_run32_eq : (box21991_7_gram2_run0.bind (run row21991Orientation.signs 26 0xa094a064a693908363a263727351804176b094a0b6909460a9409840a640813071307320321040b7b4a7b097a0877385b0757094)) = box21991_7_gram2_run32 := by decide +kernel

private theorem box21991_7_gram2_run : box21991_7_gram1_left.bind (run row21991Orientation.signs 58 0xa094a064a693908363a263727351804176b094a0b6909460a9409840a640813071307320321040b7b4a7b097a0877385b0757094a0849083a27321535081805197b094a0a6907490218094609840813073205310321097b8a087b4a5b075a0849083548150818271b05180515021218098408130) = box21991_7_gram2_run32 :=
  run_from_eq row21991Orientation.signs 32 26 0xa094a064a693908363a263727351804176b094a0b6909460a9409840a640813071307320321040b7b4a7b097a0877385b0757094a0849083a27321535081805197b094a0a6907490218094609840813073205310321097b8a087b4a5b075a0849083548150818271b05180515021218098408130 box21991_7_gram2_run0_eq (box21991_7_gram2_run32_eq)

def box21991_7_gram2 : Tree 12 := .close 58 0xa094a064a693908363a263727351804176b094a0b6909460a9409840a640813071307320321040b7b4a7b097a0877385b0757094a0849083a27321535081805197b094a0a6907490218094609840813073205310321097b8a087b4a5b075a0849083548150818271b05180515021218098408130
private theorem box21991_7_gram2_checked : box21991_7_gram2.checkToFrom row21991Orientation.signs (fun _ => false) box21991_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box21991_7_gram2_run (by decide +kernel)

private def box21991_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_7_gram1_right.bind (run row21991Orientation.signs 27 0x312032a992a6a29621a492a3a13292a042a0a640a1b7a287b187a1874296b17592a3a07294a0a6908270713082a7a287a08470838270))).map Grid.toRows)
private def box21991_7_gram3_run0 : Option (Grid 12) := box21991_7_gram3_run0Rows.map Grid.ofRows
private theorem box21991_7_gram3_run0_eq : (box21991_7_gram1_right.bind (run row21991Orientation.signs 27 0x312032a992a6a29621a492a3a13292a042a0a640a1b7a287b187a1874296b17592a3a07294a0a6908270713082a7a287a08470838270)) = box21991_7_gram3_run0 := by decide +kernel

private theorem box21991_7_gram3_run : box21991_7_gram1_right.bind (run row21991Orientation.signs 27 0x312032a992a6a29621a492a3a13292a042a0a640a1b7a287b187a1874296b17592a3a07294a0a6908270713082a7a287a08470838270) = box21991_7_gram3_run0 :=
  box21991_7_gram3_run0_eq

def box21991_7_gram3 : Tree 12 := .close 27 0x312032a992a6a29621a492a3a13292a042a0a640a1b7a287b187a1874296b17592a3a07294a0a6908270713082a7a287a08470838270
private theorem box21991_7_gram3_checked : box21991_7_gram3.checkToFrom row21991Orientation.signs (fun _ => false) box21991_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box21991_7_gram3_run (by decide +kernel)

def box21991_7_gram1 : Tree 12 := .split 25 0xb1877130703282713210b1752153a07271303210807270322130321082a7a273215321303210215321303210215321303210 0 8 (150160051830390) box21991_7_gram2 box21991_7_gram3
private theorem box21991_7_gram1_checked : box21991_7_gram1.checkToFrom row21991Orientation.signs (fun _ => false) box21991_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box21991_7_gram1_run box21991_7_gram1_left_eq box21991_7_gram1_right_eq box21991_7_gram2_checked box21991_7_gram3_checked

private theorem box21991_7_gram4_run : box21991_7_gram0_right.bind (run row21991Orientation.signs 0 0x0) = box21991_7_gram0_right :=
  run_from_zero row21991Orientation.signs 0 box21991_7_gram0_right

private def box21991_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_7_gram0_right 0 0 0 8 (151461766752655) false).map Grid.toRows)
private def box21991_7_gram4_left : Option (Grid 12) := box21991_7_gram4_leftRows.map Grid.ofRows
private theorem box21991_7_gram4_left_eq : splitChild? row21991Orientation.signs box21991_7_gram0_right 0 0 0 8 (151461766752655) false = box21991_7_gram4_left := by decide +kernel

private def box21991_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_7_gram0_right 0 0 0 8 (151461766752655) true).map Grid.toRows)
private def box21991_7_gram4_right : Option (Grid 12) := box21991_7_gram4_rightRows.map Grid.ofRows
private theorem box21991_7_gram4_right_eq : splitChild? row21991Orientation.signs box21991_7_gram0_right 0 0 0 8 (151461766752655) true = box21991_7_gram4_right := by decide +kernel

private def box21991_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_7_gram4_left.bind (run row21991Orientation.signs 32 0x9083825321535081805194a021809460984081305310321097b8a087908382532153548150818051218098408130805194a09460813053103210908382532153508180519840813053103210a087805194a021809460813090838253215350818051984081305310805194a0946081303210a0878051813090832153805198408130508180519460813090835081805198408130))).map Grid.toRows)
private def box21991_7_gram5_run0 : Option (Grid 12) := box21991_7_gram5_run0Rows.map Grid.ofRows
private theorem box21991_7_gram5_run0_eq : (box21991_7_gram4_left.bind (run row21991Orientation.signs 32 0x9083825321535081805194a021809460984081305310321097b8a087908382532153548150818051218098408130805194a09460813053103210908382532153508180519840813053103210a087805194a021809460813090838253215350818051984081305310805194a0946081303210a0878051813090832153805198408130508180519460813090835081805198408130)) = box21991_7_gram5_run0 := by decide +kernel

private def box21991_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_7_gram5_run0.bind (run row21991Orientation.signs 32 0x9083825321535081805194a021809460984081305310321097b8a087908382532153548150818051218098408130805194a09460813053103210908382532153508180519840813053103210a087805194a02180))).map Grid.toRows)
private def box21991_7_gram5_run32 : Option (Grid 12) := box21991_7_gram5_run32Rows.map Grid.ofRows
private theorem box21991_7_gram5_run32_eq : (box21991_7_gram5_run0.bind (run row21991Orientation.signs 32 0x9083825321535081805194a021809460984081305310321097b8a087908382532153548150818051218098408130805194a09460813053103210908382532153508180519840813053103210a087805194a02180)) = box21991_7_gram5_run32 := by decide +kernel

private def box21991_7_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_7_gram5_run32.bind (run row21991Orientation.signs 10 0x9083825321535081805194a02180946098408130))).map Grid.toRows)
private def box21991_7_gram5_run64 : Option (Grid 12) := box21991_7_gram5_run64Rows.map Grid.ofRows
private theorem box21991_7_gram5_run64_eq : (box21991_7_gram5_run32.bind (run row21991Orientation.signs 10 0x9083825321535081805194a02180946098408130)) = box21991_7_gram5_run64 := by decide +kernel

private theorem box21991_7_gram5_run : box21991_7_gram4_left.bind (run row21991Orientation.signs 74 0x9083825321535081805194a021809460984081305310321097b8a087908382532153548150818051218098408130805194a09460813053103210908382532153508180519840813053103210a087805194a021809460813090838253215350818051984081305310805194a0946081303210a0878051813090832153805198408130508180519460813090835081805198408130) = box21991_7_gram5_run64 :=
  run_from_eq row21991Orientation.signs 32 42 0x9083825321535081805194a021809460984081305310321097b8a087908382532153548150818051218098408130805194a09460813053103210908382532153508180519840813053103210a087805194a021809460813090838253215350818051984081305310805194a0946081303210a0878051813090832153805198408130508180519460813090835081805198408130 box21991_7_gram5_run0_eq (run_from_eq row21991Orientation.signs 32 10 0x9083825321535081805194a021809460984081305310321097b8a087908382532153548150818051218098408130805194a09460813053103210908382532153508180519840813053103210a087805194a02180 box21991_7_gram5_run32_eq (box21991_7_gram5_run64_eq))

private def box21991_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_7_gram5_run64 0 0 0 7 (169203351578542) false).map Grid.toRows)
private def box21991_7_gram5_left : Option (Grid 12) := box21991_7_gram5_leftRows.map Grid.ofRows
private theorem box21991_7_gram5_left_eq : splitChild? row21991Orientation.signs box21991_7_gram5_run64 0 0 0 7 (169203351578542) false = box21991_7_gram5_left := by decide +kernel

private def box21991_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_7_gram5_run64 0 0 0 7 (169203351578542) true).map Grid.toRows)
private def box21991_7_gram5_right : Option (Grid 12) := box21991_7_gram5_rightRows.map Grid.ofRows
private theorem box21991_7_gram5_right_eq : splitChild? row21991Orientation.signs box21991_7_gram5_run64 0 0 0 7 (169203351578542) true = box21991_7_gram5_right := by decide +kernel

private def box21991_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_7_gram5_left.bind (run row21991Orientation.signs 6 0xa087a094a0646072a6907690))).map Grid.toRows)
private def box21991_7_gram6_run0 : Option (Grid 12) := box21991_7_gram6_run0Rows.map Grid.ofRows
private theorem box21991_7_gram6_run0_eq : (box21991_7_gram5_left.bind (run row21991Orientation.signs 6 0xa087a094a0646072a6907690)) = box21991_7_gram6_run0 := by decide +kernel

private theorem box21991_7_gram6_run : box21991_7_gram5_left.bind (run row21991Orientation.signs 6 0xa087a094a0646072a6907690) = box21991_7_gram6_run0 :=
  box21991_7_gram6_run0_eq

def box21991_7_gram6 : Tree 12 := .close 6 0xa087a094a0646072a6907690
private theorem box21991_7_gram6_checked : box21991_7_gram6.checkToFrom row21991Orientation.signs (fun _ => false) box21991_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box21991_7_gram6_run (by decide +kernel)

private def box21991_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_7_gram5_right.bind (run row21991Orientation.signs 32 0x914091309420941040a9a08792a6429690a4a694a094a264926492a39083a273914380414231403194a0a690738021809460a940a64081304310321040a973b8a087b37590838253215343814351805194a07380218094609840813053103210))).map Grid.toRows)
private def box21991_7_gram7_run0 : Option (Grid 12) := box21991_7_gram7_run0Rows.map Grid.ofRows
private theorem box21991_7_gram7_run0_eq : (box21991_7_gram5_right.bind (run row21991Orientation.signs 32 0x914091309420941040a9a08792a6429690a4a694a094a264926492a39083a273914380414231403194a0a690738021809460a940a64081304310321040a973b8a087b37590838253215343814351805194a07380218094609840813053103210)) = box21991_7_gram7_run0 := by decide +kernel

private def box21991_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_7_gram7_run0.bind (run row21991Orientation.signs 16 0x914091309420941040a9a08792a6429690a4a694a094a264926492a39083a273))).map Grid.toRows)
private def box21991_7_gram7_run32 : Option (Grid 12) := box21991_7_gram7_run32Rows.map Grid.ofRows
private theorem box21991_7_gram7_run32_eq : (box21991_7_gram7_run0.bind (run row21991Orientation.signs 16 0x914091309420941040a9a08792a6429690a4a694a094a264926492a39083a273)) = box21991_7_gram7_run32 := by decide +kernel

private theorem box21991_7_gram7_run : box21991_7_gram5_right.bind (run row21991Orientation.signs 48 0x914091309420941040a9a08792a6429690a4a694a094a264926492a39083a273914380414231403194a0a690738021809460a940a64081304310321040a973b8a087b37590838253215343814351805194a07380218094609840813053103210) = box21991_7_gram7_run32 :=
  run_from_eq row21991Orientation.signs 32 16 0x914091309420941040a9a08792a6429690a4a694a094a264926492a39083a273914380414231403194a0a690738021809460a940a64081304310321040a973b8a087b37590838253215343814351805194a07380218094609840813053103210 box21991_7_gram7_run0_eq (box21991_7_gram7_run32_eq)

def box21991_7_gram7 : Tree 12 := .close 48 0x914091309420941040a9a08792a6429690a4a694a094a264926492a39083a273914380414231403194a0a690738021809460a940a64081304310321040a973b8a087b37590838253215343814351805194a07380218094609840813053103210
private theorem box21991_7_gram7_checked : box21991_7_gram7.checkToFrom row21991Orientation.signs (fun _ => false) box21991_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box21991_7_gram7_run (by decide +kernel)

def box21991_7_gram5 : Tree 12 := .split 74 0x9083825321535081805194a021809460984081305310321097b8a087908382532153548150818051218098408130805194a09460813053103210908382532153508180519840813053103210a087805194a021809460813090838253215350818051984081305310805194a0946081303210a0878051813090832153805198408130508180519460813090835081805198408130 0 7 (169203351578542) box21991_7_gram6 box21991_7_gram7
private theorem box21991_7_gram5_checked : box21991_7_gram5.checkToFrom row21991Orientation.signs (fun _ => false) box21991_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box21991_7_gram5_run box21991_7_gram5_left_eq box21991_7_gram5_right_eq box21991_7_gram6_checked box21991_7_gram7_checked

private def box21991_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_7_gram4_right.bind (run row21991Orientation.signs 1 0xb083))).map Grid.toRows)
private def box21991_7_gram8_run0 : Option (Grid 12) := box21991_7_gram8_run0Rows.map Grid.ofRows
private theorem box21991_7_gram8_run0_eq : (box21991_7_gram4_right.bind (run row21991Orientation.signs 1 0xb083)) = box21991_7_gram8_run0 := by decide +kernel

private theorem box21991_7_gram8_run : box21991_7_gram4_right.bind (run row21991Orientation.signs 1 0xb083) = box21991_7_gram8_run0 :=
  box21991_7_gram8_run0_eq

private def box21991_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_7_gram8_run0 0 0 0 7 (169203351578542) false).map Grid.toRows)
private def box21991_7_gram8_left : Option (Grid 12) := box21991_7_gram8_leftRows.map Grid.ofRows
private theorem box21991_7_gram8_left_eq : splitChild? row21991Orientation.signs box21991_7_gram8_run0 0 0 0 7 (169203351578542) false = box21991_7_gram8_left := by decide +kernel

private def box21991_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_7_gram8_run0 0 0 0 7 (169203351578542) true).map Grid.toRows)
private def box21991_7_gram8_right : Option (Grid 12) := box21991_7_gram8_rightRows.map Grid.ofRows
private theorem box21991_7_gram8_right_eq : splitChild? row21991Orientation.signs box21991_7_gram8_run0 0 0 0 7 (169203351578542) true = box21991_7_gram8_right := by decide +kernel

private def box21991_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_7_gram8_left.bind (run row21991Orientation.signs 14 0x409690a494a09460a064607276b0b690a690b6a990a3a690b087a087))).map Grid.toRows)
private def box21991_7_gram9_run0 : Option (Grid 12) := box21991_7_gram9_run0Rows.map Grid.ofRows
private theorem box21991_7_gram9_run0_eq : (box21991_7_gram8_left.bind (run row21991Orientation.signs 14 0x409690a494a09460a064607276b0b690a690b6a990a3a690b087a087)) = box21991_7_gram9_run0 := by decide +kernel

private theorem box21991_7_gram9_run : box21991_7_gram8_left.bind (run row21991Orientation.signs 14 0x409690a494a09460a064607276b0b690a690b6a990a3a690b087a087) = box21991_7_gram9_run0 :=
  box21991_7_gram9_run0_eq

def box21991_7_gram9 : Tree 12 := .close 14 0x409690a494a09460a064607276b0b690a690b6a990a3a690b087a087
private theorem box21991_7_gram9_checked : box21991_7_gram9.checkToFrom row21991Orientation.signs (fun _ => false) box21991_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box21991_7_gram9_run (by decide +kernel)

private theorem box21991_7_gram10_run : box21991_7_gram8_right.bind (run row21991Orientation.signs 0 0x0) = box21991_7_gram8_right :=
  run_from_zero row21991Orientation.signs 0 box21991_7_gram8_right

private def box21991_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_7_gram8_right 0 0 0 8 (179287286526781) false).map Grid.toRows)
private def box21991_7_gram10_left : Option (Grid 12) := box21991_7_gram10_leftRows.map Grid.ofRows
private theorem box21991_7_gram10_left_eq : splitChild? row21991Orientation.signs box21991_7_gram8_right 0 0 0 8 (179287286526781) false = box21991_7_gram10_left := by decide +kernel

private def box21991_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_7_gram8_right 0 0 0 8 (179287286526781) true).map Grid.toRows)
private def box21991_7_gram10_right : Option (Grid 12) := box21991_7_gram10_rightRows.map Grid.ofRows
private theorem box21991_7_gram10_right_eq : splitChild? row21991Orientation.signs box21991_7_gram8_right 0 0 0 8 (179287286526781) true = box21991_7_gram10_right := by decide +kernel

private def box21991_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_7_gram10_left.bind (run row21991Orientation.signs 11 0x76a4a690a09494a09460a08774859083548198408130))).map Grid.toRows)
private def box21991_7_gram11_run0 : Option (Grid 12) := box21991_7_gram11_run0Rows.map Grid.ofRows
private theorem box21991_7_gram11_run0_eq : (box21991_7_gram10_left.bind (run row21991Orientation.signs 11 0x76a4a690a09494a09460a08774859083548198408130)) = box21991_7_gram11_run0 := by decide +kernel

private theorem box21991_7_gram11_run : box21991_7_gram10_left.bind (run row21991Orientation.signs 11 0x76a4a690a09494a09460a08774859083548198408130) = box21991_7_gram11_run0 :=
  box21991_7_gram11_run0_eq

private def box21991_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_7_gram11_run0 0 0 0 7 (188158078939725) false).map Grid.toRows)
private def box21991_7_gram11_left : Option (Grid 12) := box21991_7_gram11_leftRows.map Grid.ofRows
private theorem box21991_7_gram11_left_eq : splitChild? row21991Orientation.signs box21991_7_gram11_run0 0 0 0 7 (188158078939725) false = box21991_7_gram11_left := by decide +kernel

private def box21991_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_7_gram11_run0 0 0 0 7 (188158078939725) true).map Grid.toRows)
private def box21991_7_gram11_right : Option (Grid 12) := box21991_7_gram11_rightRows.map Grid.ofRows
private theorem box21991_7_gram11_right_eq : splitChild? row21991Orientation.signs box21991_7_gram11_run0 0 0 0 7 (188158078939725) true = box21991_7_gram11_right := by decide +kernel

private def box21991_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_7_gram11_left.bind (run row21991Orientation.signs 4 0xa960a640a0876072))).map Grid.toRows)
private def box21991_7_gram12_run0 : Option (Grid 12) := box21991_7_gram12_run0Rows.map Grid.ofRows
private theorem box21991_7_gram12_run0_eq : (box21991_7_gram11_left.bind (run row21991Orientation.signs 4 0xa960a640a0876072)) = box21991_7_gram12_run0 := by decide +kernel

private theorem box21991_7_gram12_run : box21991_7_gram11_left.bind (run row21991Orientation.signs 4 0xa960a640a0876072) = box21991_7_gram12_run0 :=
  box21991_7_gram12_run0_eq

def box21991_7_gram12 : Tree 12 := .close 4 0xa960a640a0876072
private theorem box21991_7_gram12_checked : box21991_7_gram12.checkToFrom row21991Orientation.signs (fun _ => false) box21991_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box21991_7_gram12_run (by decide +kernel)

private def box21991_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_7_gram11_right.bind (run row21991Orientation.signs 32 0x432132a021304310321043a921a64296409661a4a16492a390a3a27361b094a043a032a0b690a690a940a640a13040a9a3b873b8b387b087a087b375b175a27371307320))).map Grid.toRows)
private def box21991_7_gram13_run0 : Option (Grid 12) := box21991_7_gram13_run0Rows.map Grid.ofRows
private theorem box21991_7_gram13_run0_eq : (box21991_7_gram11_right.bind (run row21991Orientation.signs 32 0x432132a021304310321043a921a64296409661a4a16492a390a3a27361b094a043a032a0b690a690a940a640a13040a9a3b873b8b387b087a087b375b175a27371307320)) = box21991_7_gram13_run0 := by decide +kernel

private def box21991_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_7_gram13_run0.bind (run row21991Orientation.signs 2 0x432132a0))).map Grid.toRows)
private def box21991_7_gram13_run32 : Option (Grid 12) := box21991_7_gram13_run32Rows.map Grid.ofRows
private theorem box21991_7_gram13_run32_eq : (box21991_7_gram13_run0.bind (run row21991Orientation.signs 2 0x432132a0)) = box21991_7_gram13_run32 := by decide +kernel

private theorem box21991_7_gram13_run : box21991_7_gram11_right.bind (run row21991Orientation.signs 34 0x432132a021304310321043a921a64296409661a4a16492a390a3a27361b094a043a032a0b690a690a940a640a13040a9a3b873b8b387b087a087b375b175a27371307320) = box21991_7_gram13_run32 :=
  run_from_eq row21991Orientation.signs 32 2 0x432132a021304310321043a921a64296409661a4a16492a390a3a27361b094a043a032a0b690a690a940a640a13040a9a3b873b8b387b087a087b375b175a27371307320 box21991_7_gram13_run0_eq (box21991_7_gram13_run32_eq)

def box21991_7_gram13 : Tree 12 := .close 34 0x432132a021304310321043a921a64296409661a4a16492a390a3a27361b094a043a032a0b690a690a940a640a13040a9a3b873b8b387b087a087b375b175a27371307320
private theorem box21991_7_gram13_checked : box21991_7_gram13.checkToFrom row21991Orientation.signs (fun _ => false) box21991_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box21991_7_gram13_run (by decide +kernel)

def box21991_7_gram11 : Tree 12 := .split 11 0x76a4a690a09494a09460a08774859083548198408130 0 7 (188158078939725) box21991_7_gram12 box21991_7_gram13
private theorem box21991_7_gram11_checked : box21991_7_gram11.checkToFrom row21991Orientation.signs (fun _ => false) box21991_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box21991_7_gram11_run box21991_7_gram11_left_eq box21991_7_gram11_right_eq box21991_7_gram12_checked box21991_7_gram13_checked

private def box21991_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_7_gram10_right.bind (run row21991Orientation.signs 16 0xa287429692a382a7a28794a032a0b69082a7a28790a382a7a287b087a0878230))).map Grid.toRows)
private def box21991_7_gram14_run0 : Option (Grid 12) := box21991_7_gram14_run0Rows.map Grid.ofRows
private theorem box21991_7_gram14_run0_eq : (box21991_7_gram10_right.bind (run row21991Orientation.signs 16 0xa287429692a382a7a28794a032a0b69082a7a28790a382a7a287b087a0878230)) = box21991_7_gram14_run0 := by decide +kernel

private theorem box21991_7_gram14_run : box21991_7_gram10_right.bind (run row21991Orientation.signs 16 0xa287429692a382a7a28794a032a0b69082a7a28790a382a7a287b087a0878230) = box21991_7_gram14_run0 :=
  box21991_7_gram14_run0_eq

private def box21991_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_7_gram14_run0 0 0 0 7 (188158078939725) false).map Grid.toRows)
private def box21991_7_gram14_left : Option (Grid 12) := box21991_7_gram14_leftRows.map Grid.ofRows
private theorem box21991_7_gram14_left_eq : splitChild? row21991Orientation.signs box21991_7_gram14_run0 0 0 0 7 (188158078939725) false = box21991_7_gram14_left := by decide +kernel

private def box21991_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_7_gram14_run0 0 0 0 7 (188158078939725) true).map Grid.toRows)
private def box21991_7_gram14_right : Option (Grid 12) := box21991_7_gram14_rightRows.map Grid.ofRows
private theorem box21991_7_gram14_right_eq : splitChild? row21991Orientation.signs box21991_7_gram14_run0 0 0 0 7 (188158078939725) true = box21991_7_gram14_right := by decide +kernel

private def box21991_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_7_gram14_left.bind (run row21991Orientation.signs 19 0xb74074bab0a940a9b0a7a094a96490a374b0b4a094a0a690b4909460a640b087a087607276b0))).map Grid.toRows)
private def box21991_7_gram15_run0 : Option (Grid 12) := box21991_7_gram15_run0Rows.map Grid.ofRows
private theorem box21991_7_gram15_run0_eq : (box21991_7_gram14_left.bind (run row21991Orientation.signs 19 0xb74074bab0a940a9b0a7a094a96490a374b0b4a094a0a690b4909460a640b087a087607276b0)) = box21991_7_gram15_run0 := by decide +kernel

private theorem box21991_7_gram15_run : box21991_7_gram14_left.bind (run row21991Orientation.signs 19 0xb74074bab0a940a9b0a7a094a96490a374b0b4a094a0a690b4909460a640b087a087607276b0) = box21991_7_gram15_run0 :=
  box21991_7_gram15_run0_eq

def box21991_7_gram15 : Tree 12 := .close 19 0xb74074bab0a940a9b0a7a094a96490a374b0b4a094a0a690b4909460a640b087a087607276b0
private theorem box21991_7_gram15_checked : box21991_7_gram15.checkToFrom row21991Orientation.signs (fun _ => false) box21991_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box21991_7_gram15_run (by decide +kernel)

private def box21991_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_7_gram14_right.bind (run row21991Orientation.signs 32 0xa621a690a640a13021303210a287219661a460a4a06492a390a3914343a26172a132428182714031432176b0b690a690946071302130a3b873b8b3874296b37592a390a3215343a2753294a032a0a3b873b8b387b087a087b37573807320))).map Grid.toRows)
private def box21991_7_gram16_run0 : Option (Grid 12) := box21991_7_gram16_run0Rows.map Grid.ofRows
private theorem box21991_7_gram16_run0_eq : (box21991_7_gram14_right.bind (run row21991Orientation.signs 32 0xa621a690a640a13021303210a287219661a460a4a06492a390a3914343a26172a132428182714031432176b0b690a690946071302130a3b873b8b3874296b37592a390a3215343a2753294a032a0a3b873b8b387b087a087b37573807320)) = box21991_7_gram16_run0 := by decide +kernel

private def box21991_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_7_gram16_run0.bind (run row21991Orientation.signs 15 0xa621a690a640a13021303210a287219661a460a4a06492a390a3914343a2))).map Grid.toRows)
private def box21991_7_gram16_run32 : Option (Grid 12) := box21991_7_gram16_run32Rows.map Grid.ofRows
private theorem box21991_7_gram16_run32_eq : (box21991_7_gram16_run0.bind (run row21991Orientation.signs 15 0xa621a690a640a13021303210a287219661a460a4a06492a390a3914343a2)) = box21991_7_gram16_run32 := by decide +kernel

private theorem box21991_7_gram16_run : box21991_7_gram14_right.bind (run row21991Orientation.signs 47 0xa621a690a640a13021303210a287219661a460a4a06492a390a3914343a26172a132428182714031432176b0b690a690946071302130a3b873b8b3874296b37592a390a3215343a2753294a032a0a3b873b8b387b087a087b37573807320) = box21991_7_gram16_run32 :=
  run_from_eq row21991Orientation.signs 32 15 0xa621a690a640a13021303210a287219661a460a4a06492a390a3914343a26172a132428182714031432176b0b690a690946071302130a3b873b8b3874296b37592a390a3215343a2753294a032a0a3b873b8b387b087a087b37573807320 box21991_7_gram16_run0_eq (box21991_7_gram16_run32_eq)

def box21991_7_gram16 : Tree 12 := .close 47 0xa621a690a640a13021303210a287219661a460a4a06492a390a3914343a26172a132428182714031432176b0b690a690946071302130a3b873b8b3874296b37592a390a3215343a2753294a032a0a3b873b8b387b087a087b37573807320
private theorem box21991_7_gram16_checked : box21991_7_gram16.checkToFrom row21991Orientation.signs (fun _ => false) box21991_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box21991_7_gram16_run (by decide +kernel)

def box21991_7_gram14 : Tree 12 := .split 16 0xa287429692a382a7a28794a032a0b69082a7a28790a382a7a287b087a0878230 0 7 (188158078939725) box21991_7_gram15 box21991_7_gram16
private theorem box21991_7_gram14_checked : box21991_7_gram14.checkToFrom row21991Orientation.signs (fun _ => false) box21991_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box21991_7_gram14_run box21991_7_gram14_left_eq box21991_7_gram14_right_eq box21991_7_gram15_checked box21991_7_gram16_checked

def box21991_7_gram10 : Tree 12 := .split 0 0x0 0 8 (179287286526781) box21991_7_gram11 box21991_7_gram14
private theorem box21991_7_gram10_checked : box21991_7_gram10.checkToFrom row21991Orientation.signs (fun _ => false) box21991_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box21991_7_gram10_run box21991_7_gram10_left_eq box21991_7_gram10_right_eq box21991_7_gram11_checked box21991_7_gram14_checked

def box21991_7_gram8 : Tree 12 := .split 1 0xb083 0 7 (169203351578542) box21991_7_gram9 box21991_7_gram10
private theorem box21991_7_gram8_checked : box21991_7_gram8.checkToFrom row21991Orientation.signs (fun _ => false) box21991_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box21991_7_gram8_run box21991_7_gram8_left_eq box21991_7_gram8_right_eq box21991_7_gram9_checked box21991_7_gram10_checked

def box21991_7_gram4 : Tree 12 := .split 0 0x0 0 8 (151461766752655) box21991_7_gram5 box21991_7_gram8
private theorem box21991_7_gram4_checked : box21991_7_gram4.checkToFrom row21991Orientation.signs (fun _ => false) box21991_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box21991_7_gram4_run box21991_7_gram4_left_eq box21991_7_gram4_right_eq box21991_7_gram5_checked box21991_7_gram8_checked

def box21991_7_gram0 : Tree 12 := .split 18 0x805150212130321073857185b3752130321097baa5b785b7a587a2877385215394603210 0 7 (131293896856176) box21991_7_gram1 box21991_7_gram4
private theorem box21991_7_gram0_checked : box21991_7_gram0.checkToFrom row21991Orientation.signs (fun _ => false) box21991_7_start = true :=
  Tree.checkToFrom_split_eq box21991_7_gram0_run box21991_7_gram0_left_eq box21991_7_gram0_right_eq box21991_7_gram1_checked box21991_7_gram4_checked

def box21991_7 : CoherenceTree 12 := .box box21991_7_gram0

theorem box21991_7_checked : box21991_7.withAngles row21991Pattern row21991Orientation.signs row21991Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21991Pattern) (s := row21991Orientation.signs) (cuts := row21991Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box21991_7_gram0)
    box21991_7_start_eq box21991_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

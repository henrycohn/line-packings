module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box03.Bounds

/-! # Gram checks for row 23068 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23068_3_gram3_run : box23068_3_gram1_right.bind (run row23068Orientation.signs 0 0x0) = box23068_3_gram1_right :=
  run_from_zero row23068Orientation.signs 0 box23068_3_gram1_right

private def box23068_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram1_right 0 0 1 11 (48244287918297) false).map Grid.toRows)
private def box23068_3_gram3_left : Option (Grid 12) := box23068_3_gram3_leftRows.map Grid.ofRows
private theorem box23068_3_gram3_left_eq : splitChild? row23068Orientation.signs box23068_3_gram1_right 0 0 1 11 (48244287918297) false = box23068_3_gram3_left := by decide +kernel

private def box23068_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram1_right 0 0 1 11 (48244287918297) true).map Grid.toRows)
private def box23068_3_gram3_right : Option (Grid 12) := box23068_3_gram3_rightRows.map Grid.ofRows
private theorem box23068_3_gram3_right_eq : splitChild? row23068Orientation.signs box23068_3_gram1_right 0 0 1 11 (48244287918297) true = box23068_3_gram3_right := by decide +kernel

private def box23068_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram3_left.bind (run row23068Orientation.signs 5 0xb96054b1b941b460b051))).map Grid.toRows)
private def box23068_3_gram4_run0 : Option (Grid 12) := box23068_3_gram4_run0Rows.map Grid.ofRows
private theorem box23068_3_gram4_run0_eq : (box23068_3_gram3_left.bind (run row23068Orientation.signs 5 0xb96054b1b941b460b051)) = box23068_3_gram4_run0 := by decide +kernel

private theorem box23068_3_gram4_run : box23068_3_gram3_left.bind (run row23068Orientation.signs 5 0xb96054b1b941b460b051) = box23068_3_gram4_run0 :=
  box23068_3_gram4_run0_eq

private def box23068_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram4_run0 0 0 0 5 (183703308092497) false).map Grid.toRows)
private def box23068_3_gram4_left : Option (Grid 12) := box23068_3_gram4_leftRows.map Grid.ofRows
private theorem box23068_3_gram4_left_eq : splitChild? row23068Orientation.signs box23068_3_gram4_run0 0 0 0 5 (183703308092497) false = box23068_3_gram4_left := by decide +kernel

private def box23068_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram4_run0 0 0 0 5 (183703308092497) true).map Grid.toRows)
private def box23068_3_gram4_right : Option (Grid 12) := box23068_3_gram4_rightRows.map Grid.ofRows
private theorem box23068_3_gram4_right_eq : splitChild? row23068Orientation.signs box23068_3_gram4_run0 0 0 0 5 (183703308092497) true = box23068_3_gram4_right := by decide +kernel

private def box23068_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram4_left.bind (run row23068Orientation.signs 32 0x6193215363526152b052b25191b0657084302130321070942153b460746076402130321021537032213032102130321021532130321064904390213032104251b051405121505310))).map Grid.toRows)
private def box23068_3_gram5_run0 : Option (Grid 12) := box23068_3_gram5_run0Rows.map Grid.ofRows
private theorem box23068_3_gram5_run0_eq : (box23068_3_gram4_left.bind (run row23068Orientation.signs 32 0x6193215363526152b052b25191b0657084302130321070942153b460746076402130321021537032213032102130321021532130321064904390213032104251b051405121505310)) = box23068_3_gram5_run0 := by decide +kernel

private def box23068_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram5_run0.bind (run row23068Orientation.signs 4 0x6193215363526152))).map Grid.toRows)
private def box23068_3_gram5_run32 : Option (Grid 12) := box23068_3_gram5_run32Rows.map Grid.ofRows
private theorem box23068_3_gram5_run32_eq : (box23068_3_gram5_run0.bind (run row23068Orientation.signs 4 0x6193215363526152)) = box23068_3_gram5_run32 := by decide +kernel

private theorem box23068_3_gram5_run : box23068_3_gram4_left.bind (run row23068Orientation.signs 36 0x6193215363526152b052b25191b0657084302130321070942153b460746076402130321021537032213032102130321021532130321064904390213032104251b051405121505310) = box23068_3_gram5_run32 :=
  run_from_eq row23068Orientation.signs 32 4 0x6193215363526152b052b25191b0657084302130321070942153b460746076402130321021537032213032102130321021532130321064904390213032104251b051405121505310 box23068_3_gram5_run0_eq (box23068_3_gram5_run32_eq)

private def box23068_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram5_run32 0 0 1 11 (32536276537469) false).map Grid.toRows)
private def box23068_3_gram5_left : Option (Grid 12) := box23068_3_gram5_leftRows.map Grid.ofRows
private theorem box23068_3_gram5_left_eq : splitChild? row23068Orientation.signs box23068_3_gram5_run32 0 0 1 11 (32536276537469) false = box23068_3_gram5_left := by decide +kernel

private def box23068_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram5_run32 0 0 1 11 (32536276537469) true).map Grid.toRows)
private def box23068_3_gram5_right : Option (Grid 12) := box23068_3_gram5_rightRows.map Grid.ofRows
private theorem box23068_3_gram5_right_eq : splitChild? row23068Orientation.signs box23068_3_gram5_run32 0 0 1 11 (32536276537469) true = box23068_3_gram5_right := by decide +kernel

private def box23068_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram5_left.bind (run row23068Orientation.signs 32 0x21a8a1b7a297b7968296a1947194a9b198b186b1ba81b98198b6a19461936352a9b186b165b1ba81b751ba41923191b061b0b960b460a184b052713284b182b1b451b251b051))).map Grid.toRows)
private def box23068_3_gram6_run0 : Option (Grid 12) := box23068_3_gram6_run0Rows.map Grid.ofRows
private theorem box23068_3_gram6_run0_eq : (box23068_3_gram5_left.bind (run row23068Orientation.signs 32 0x21a8a1b7a297b7968296a1947194a9b198b186b1ba81b98198b6a19461936352a9b186b165b1ba81b751ba41923191b061b0b960b460a184b052713284b182b1b451b251b051)) = box23068_3_gram6_run0 := by decide +kernel

private def box23068_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram6_run0.bind (run row23068Orientation.signs 3 0x21a8a1b7a297))).map Grid.toRows)
private def box23068_3_gram6_run32 : Option (Grid 12) := box23068_3_gram6_run32Rows.map Grid.ofRows
private theorem box23068_3_gram6_run32_eq : (box23068_3_gram6_run0.bind (run row23068Orientation.signs 3 0x21a8a1b7a297)) = box23068_3_gram6_run32 := by decide +kernel

private theorem box23068_3_gram6_run : box23068_3_gram5_left.bind (run row23068Orientation.signs 35 0x21a8a1b7a297b7968296a1947194a9b198b186b1ba81b98198b6a19461936352a9b186b165b1ba81b751ba41923191b061b0b960b460a184b052713284b182b1b451b251b051) = box23068_3_gram6_run32 :=
  run_from_eq row23068Orientation.signs 32 3 0x21a8a1b7a297b7968296a1947194a9b198b186b1ba81b98198b6a19461936352a9b186b165b1ba81b751ba41923191b061b0b960b460a184b052713284b182b1b451b251b051 box23068_3_gram6_run0_eq (box23068_3_gram6_run32_eq)

def box23068_3_gram6 : Tree 12 := .close 35 0x21a8a1b7a297b7968296a1947194a9b198b186b1ba81b98198b6a19461936352a9b186b165b1ba81b751ba41923191b061b0b960b460a184b052713284b182b1b451b251b051
private theorem box23068_3_gram6_checked : box23068_3_gram6.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box23068_3_gram6_run (by decide +kernel)

private def box23068_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram5_right.bind (run row23068Orientation.signs 32 0xa3b887a3a273a132ba41a3b8a273a132ba41a3b8a273a132ba41a3b8a273a132ba71a3b8a184a273a132ba718461a3b87194a1846193a2737432a13286b1ba7184616340a3b84297b7967194a1846193a273743286b1ba718461432176406340a3b84297b79671947094a1846193743286b1ba718461432176406340429792b6b79671947094619363427432b9814321429792b69853b98195414350a184985354b18461b7519541923191b061b0b960b460746076408430b31098b6b3527132703286b185b154b180b1b251b051423161b021303210))).map Grid.toRows)
private def box23068_3_gram7_run0 : Option (Grid 12) := box23068_3_gram7_run0Rows.map Grid.ofRows
private theorem box23068_3_gram7_run0_eq : (box23068_3_gram5_right.bind (run row23068Orientation.signs 32 0xa3b887a3a273a132ba41a3b8a273a132ba41a3b8a273a132ba41a3b8a273a132ba71a3b8a184a273a132ba718461a3b87194a1846193a2737432a13286b1ba7184616340a3b84297b7967194a1846193a273743286b1ba718461432176406340a3b84297b79671947094a1846193743286b1ba718461432176406340429792b6b79671947094619363427432b9814321429792b69853b98195414350a184985354b18461b7519541923191b061b0b960b460746076408430b31098b6b3527132703286b185b154b180b1b251b051423161b021303210)) = box23068_3_gram7_run0 := by decide +kernel

private def box23068_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram7_run0.bind (run row23068Orientation.signs 32 0xa3b887a3a273a132ba41a3b8a273a132ba41a3b8a273a132ba41a3b8a273a132ba71a3b8a184a273a132ba718461a3b87194a1846193a2737432a13286b1ba7184616340a3b84297b7967194a1846193a273743286b1ba718461432176406340a3b84297b79671947094a1846193743286b1ba718461432176406340429792b6b79671947094619363427432b9814321429792b69853))).map Grid.toRows)
private def box23068_3_gram7_run32 : Option (Grid 12) := box23068_3_gram7_run32Rows.map Grid.ofRows
private theorem box23068_3_gram7_run32_eq : (box23068_3_gram7_run0.bind (run row23068Orientation.signs 32 0xa3b887a3a273a132ba41a3b8a273a132ba41a3b8a273a132ba41a3b8a273a132ba71a3b8a184a273a132ba718461a3b87194a1846193a2737432a13286b1ba7184616340a3b84297b7967194a1846193a273743286b1ba718461432176406340a3b84297b79671947094a1846193743286b1ba718461432176406340429792b6b79671947094619363427432b9814321429792b69853)) = box23068_3_gram7_run32 := by decide +kernel

private def box23068_3_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram7_run32.bind (run row23068Orientation.signs 32 0xa3b887a3a273a132ba41a3b8a273a132ba41a3b8a273a132ba41a3b8a273a132ba71a3b8a184a273a132ba718461a3b87194a1846193a2737432a13286b1ba7184616340a3b84297b7967194a1846193a273743286b1))).map Grid.toRows)
private def box23068_3_gram7_run64 : Option (Grid 12) := box23068_3_gram7_run64Rows.map Grid.ofRows
private theorem box23068_3_gram7_run64_eq : (box23068_3_gram7_run32.bind (run row23068Orientation.signs 32 0xa3b887a3a273a132ba41a3b8a273a132ba41a3b8a273a132ba41a3b8a273a132ba71a3b8a184a273a132ba718461a3b87194a1846193a2737432a13286b1ba7184616340a3b84297b7967194a1846193a273743286b1)) = box23068_3_gram7_run64 := by decide +kernel

private def box23068_3_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram7_run64.bind (run row23068Orientation.signs 11 0xa3b887a3a273a132ba41a3b8a273a132ba41a3b8a273))).map Grid.toRows)
private def box23068_3_gram7_run96 : Option (Grid 12) := box23068_3_gram7_run96Rows.map Grid.ofRows
private theorem box23068_3_gram7_run96_eq : (box23068_3_gram7_run64.bind (run row23068Orientation.signs 11 0xa3b887a3a273a132ba41a3b8a273a132ba41a3b8a273)) = box23068_3_gram7_run96 := by decide +kernel

private theorem box23068_3_gram7_run : box23068_3_gram5_right.bind (run row23068Orientation.signs 107 0xa3b887a3a273a132ba41a3b8a273a132ba41a3b8a273a132ba41a3b8a273a132ba71a3b8a184a273a132ba718461a3b87194a1846193a2737432a13286b1ba7184616340a3b84297b7967194a1846193a273743286b1ba718461432176406340a3b84297b79671947094a1846193743286b1ba718461432176406340429792b6b79671947094619363427432b9814321429792b69853b98195414350a184985354b18461b7519541923191b061b0b960b460746076408430b31098b6b3527132703286b185b154b180b1b251b051423161b021303210) = box23068_3_gram7_run96 :=
  run_from_eq row23068Orientation.signs 32 75 0xa3b887a3a273a132ba41a3b8a273a132ba41a3b8a273a132ba41a3b8a273a132ba71a3b8a184a273a132ba718461a3b87194a1846193a2737432a13286b1ba7184616340a3b84297b7967194a1846193a273743286b1ba718461432176406340a3b84297b79671947094a1846193743286b1ba718461432176406340429792b6b79671947094619363427432b9814321429792b69853b98195414350a184985354b18461b7519541923191b061b0b960b460746076408430b31098b6b3527132703286b185b154b180b1b251b051423161b021303210 box23068_3_gram7_run0_eq (run_from_eq row23068Orientation.signs 32 43 0xa3b887a3a273a132ba41a3b8a273a132ba41a3b8a273a132ba41a3b8a273a132ba71a3b8a184a273a132ba718461a3b87194a1846193a2737432a13286b1ba7184616340a3b84297b7967194a1846193a273743286b1ba718461432176406340a3b84297b79671947094a1846193743286b1ba718461432176406340429792b6b79671947094619363427432b9814321429792b69853 box23068_3_gram7_run32_eq (run_from_eq row23068Orientation.signs 32 11 0xa3b887a3a273a132ba41a3b8a273a132ba41a3b8a273a132ba41a3b8a273a132ba71a3b8a184a273a132ba718461a3b87194a1846193a2737432a13286b1ba7184616340a3b84297b7967194a1846193a273743286b1 box23068_3_gram7_run64_eq (box23068_3_gram7_run96_eq)))

private def box23068_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram7_run96 0 0 0 5 (172922148755623) false).map Grid.toRows)
private def box23068_3_gram7_left : Option (Grid 12) := box23068_3_gram7_leftRows.map Grid.ofRows
private theorem box23068_3_gram7_left_eq : splitChild? row23068Orientation.signs box23068_3_gram7_run96 0 0 0 5 (172922148755623) false = box23068_3_gram7_left := by decide +kernel

private def box23068_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram7_run96 0 0 0 5 (172922148755623) true).map Grid.toRows)
private def box23068_3_gram7_right : Option (Grid 12) := box23068_3_gram7_rightRows.map Grid.ofRows
private theorem box23068_3_gram7_right_eq : splitChild? row23068Orientation.signs box23068_3_gram7_run96 0 0 0 5 (172922148755623) true = box23068_3_gram7_right := by decide +kernel

private def box23068_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram7_left.bind (run row23068Orientation.signs 27 0xa14343a2a342a142a13242314321439021303210a3b8429792b6b375a273b35275327432b781b2514051ba4192314321325021505310))).map Grid.toRows)
private def box23068_3_gram8_run0 : Option (Grid 12) := box23068_3_gram8_run0Rows.map Grid.ofRows
private theorem box23068_3_gram8_run0_eq : (box23068_3_gram7_left.bind (run row23068Orientation.signs 27 0xa14343a2a342a142a13242314321439021303210a3b8429792b6b375a273b35275327432b781b2514051ba4192314321325021505310)) = box23068_3_gram8_run0 := by decide +kernel

private theorem box23068_3_gram8_run : box23068_3_gram7_left.bind (run row23068Orientation.signs 27 0xa14343a2a342a142a13242314321439021303210a3b8429792b6b375a273b35275327432b781b2514051ba4192314321325021505310) = box23068_3_gram8_run0 :=
  box23068_3_gram8_run0_eq

def box23068_3_gram8 : Tree 12 := .close 27 0xa14343a2a342a142a13242314321439021303210a3b8429792b6b375a273b35275327432b781b2514051ba4192314321325021505310
private theorem box23068_3_gram8_checked : box23068_3_gram8.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box23068_3_gram8_run (by decide +kernel)

private def box23068_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram7_right.bind (run row23068Orientation.signs 12 0xba81ba41b490b960a1b881a4a142a132b051ba4142312150))).map Grid.toRows)
private def box23068_3_gram9_run0 : Option (Grid 12) := box23068_3_gram9_run0Rows.map Grid.ofRows
private theorem box23068_3_gram9_run0_eq : (box23068_3_gram7_right.bind (run row23068Orientation.signs 12 0xba81ba41b490b960a1b881a4a142a132b051ba4142312150)) = box23068_3_gram9_run0 := by decide +kernel

private theorem box23068_3_gram9_run : box23068_3_gram7_right.bind (run row23068Orientation.signs 12 0xba81ba41b490b960a1b881a4a142a132b051ba4142312150) = box23068_3_gram9_run0 :=
  box23068_3_gram9_run0_eq

def box23068_3_gram9 : Tree 12 := .close 12 0xba81ba41b490b960a1b881a4a142a132b051ba4142312150
private theorem box23068_3_gram9_checked : box23068_3_gram9.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box23068_3_gram9_run (by decide +kernel)

def box23068_3_gram7 : Tree 12 := .split 107 0xa3b887a3a273a132ba41a3b8a273a132ba41a3b8a273a132ba41a3b8a273a132ba71a3b8a184a273a132ba718461a3b87194a1846193a2737432a13286b1ba7184616340a3b84297b7967194a1846193a273743286b1ba718461432176406340a3b84297b79671947094a1846193743286b1ba718461432176406340429792b6b79671947094619363427432b9814321429792b69853b98195414350a184985354b18461b7519541923191b061b0b960b460746076408430b31098b6b3527132703286b185b154b180b1b251b051423161b021303210 0 5 (172922148755623) box23068_3_gram8 box23068_3_gram9
private theorem box23068_3_gram7_checked : box23068_3_gram7.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box23068_3_gram7_run box23068_3_gram7_left_eq box23068_3_gram7_right_eq box23068_3_gram8_checked box23068_3_gram9_checked

def box23068_3_gram5 : Tree 12 := .split 36 0x6193215363526152b052b25191b0657084302130321070942153b460746076402130321021537032213032102130321021532130321064904390213032104251b051405121505310 1 11 (32536276537469) box23068_3_gram6 box23068_3_gram7
private theorem box23068_3_gram5_checked : box23068_3_gram5.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box23068_3_gram5_run box23068_3_gram5_left_eq box23068_3_gram5_right_eq box23068_3_gram6_checked box23068_3_gram7_checked

private def box23068_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram4_right.bind (run row23068Orientation.signs 19 0xb095954191b0b095954191b0b960b05254b1b251b46032102153b052b251b051215095305310))).map Grid.toRows)
private def box23068_3_gram10_run0 : Option (Grid 12) := box23068_3_gram10_run0Rows.map Grid.ofRows
private theorem box23068_3_gram10_run0_eq : (box23068_3_gram4_right.bind (run row23068Orientation.signs 19 0xb095954191b0b095954191b0b960b05254b1b251b46032102153b052b251b051215095305310)) = box23068_3_gram10_run0 := by decide +kernel

private theorem box23068_3_gram10_run : box23068_3_gram4_right.bind (run row23068Orientation.signs 19 0xb095954191b0b095954191b0b960b05254b1b251b46032102153b052b251b051215095305310) = box23068_3_gram10_run0 :=
  box23068_3_gram10_run0_eq

private def box23068_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram10_run0 0 0 1 11 (32536276537469) false).map Grid.toRows)
private def box23068_3_gram10_left : Option (Grid 12) := box23068_3_gram10_leftRows.map Grid.ofRows
private theorem box23068_3_gram10_left_eq : splitChild? row23068Orientation.signs box23068_3_gram10_run0 0 0 1 11 (32536276537469) false = box23068_3_gram10_left := by decide +kernel

private def box23068_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram10_run0 0 0 1 11 (32536276537469) true).map Grid.toRows)
private def box23068_3_gram10_right : Option (Grid 12) := box23068_3_gram10_rightRows.map Grid.ofRows
private theorem box23068_3_gram10_right_eq : splitChild? row23068Orientation.signs box23068_3_gram10_run0 0 0 1 11 (32536276537469) true = box23068_3_gram10_right := by decide +kernel

private def box23068_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram10_left.bind (run row23068Orientation.signs 10 0xb98398b1b960b310b09595b1b051953191b0b960))).map Grid.toRows)
private def box23068_3_gram11_run0 : Option (Grid 12) := box23068_3_gram11_run0Rows.map Grid.ofRows
private theorem box23068_3_gram11_run0_eq : (box23068_3_gram10_left.bind (run row23068Orientation.signs 10 0xb98398b1b960b310b09595b1b051953191b0b960)) = box23068_3_gram11_run0 := by decide +kernel

private theorem box23068_3_gram11_run : box23068_3_gram10_left.bind (run row23068Orientation.signs 10 0xb98398b1b960b310b09595b1b051953191b0b960) = box23068_3_gram11_run0 :=
  box23068_3_gram11_run0_eq

def box23068_3_gram11 : Tree 12 := .close 10 0xb98398b1b960b310b09595b1b051953191b0b960
private theorem box23068_3_gram11_checked : box23068_3_gram11.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box23068_3_gram11_run (by decide +kernel)

private def box23068_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram10_right.bind (run row23068Orientation.signs 32 0x81a7a187879587a4a1947194a953745375327132a58184514351543185b9a9b874a884a787957395a19487a38493a983a5737453753298b1ba81b9814351ba41a541a3b8a184985395b184b154b14391b351ba41953191b0b960b4608430b310a18485b184b180b1b451b051))).map Grid.toRows)
private def box23068_3_gram12_run0 : Option (Grid 12) := box23068_3_gram12_run0Rows.map Grid.ofRows
private theorem box23068_3_gram12_run0_eq : (box23068_3_gram10_right.bind (run row23068Orientation.signs 32 0x81a7a187879587a4a1947194a953745375327132a58184514351543185b9a9b874a884a787957395a19487a38493a983a5737453753298b1ba81b9814351ba41a541a3b8a184985395b184b154b14391b351ba41953191b0b960b4608430b310a18485b184b180b1b451b051)) = box23068_3_gram12_run0 := by decide +kernel

private def box23068_3_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram12_run0.bind (run row23068Orientation.signs 22 0x81a7a187879587a4a1947194a953745375327132a58184514351543185b9a9b874a884a787957395a19487a3))).map Grid.toRows)
private def box23068_3_gram12_run32 : Option (Grid 12) := box23068_3_gram12_run32Rows.map Grid.ofRows
private theorem box23068_3_gram12_run32_eq : (box23068_3_gram12_run0.bind (run row23068Orientation.signs 22 0x81a7a187879587a4a1947194a953745375327132a58184514351543185b9a9b874a884a787957395a19487a3)) = box23068_3_gram12_run32 := by decide +kernel

private theorem box23068_3_gram12_run : box23068_3_gram10_right.bind (run row23068Orientation.signs 54 0x81a7a187879587a4a1947194a953745375327132a58184514351543185b9a9b874a884a787957395a19487a38493a983a5737453753298b1ba81b9814351ba41a541a3b8a184985395b184b154b14391b351ba41953191b0b960b4608430b310a18485b184b180b1b451b051) = box23068_3_gram12_run32 :=
  run_from_eq row23068Orientation.signs 32 22 0x81a7a187879587a4a1947194a953745375327132a58184514351543185b9a9b874a884a787957395a19487a38493a983a5737453753298b1ba81b9814351ba41a541a3b8a184985395b184b154b14391b351ba41953191b0b960b4608430b310a18485b184b180b1b451b051 box23068_3_gram12_run0_eq (box23068_3_gram12_run32_eq)

def box23068_3_gram12 : Tree 12 := .close 54 0x81a7a187879587a4a1947194a953745375327132a58184514351543185b9a9b874a884a787957395a19487a38493a983a5737453753298b1ba81b9814351ba41a541a3b8a184985395b184b154b14391b351ba41953191b0b960b4608430b310a18485b184b180b1b451b051
private theorem box23068_3_gram12_checked : box23068_3_gram12.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box23068_3_gram12_run (by decide +kernel)

def box23068_3_gram10 : Tree 12 := .split 19 0xb095954191b0b095954191b0b960b05254b1b251b46032102153b052b251b051215095305310 1 11 (32536276537469) box23068_3_gram11 box23068_3_gram12
private theorem box23068_3_gram10_checked : box23068_3_gram10.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box23068_3_gram10_run box23068_3_gram10_left_eq box23068_3_gram10_right_eq box23068_3_gram11_checked box23068_3_gram12_checked

def box23068_3_gram4 : Tree 12 := .split 5 0xb96054b1b941b460b051 0 5 (183703308092497) box23068_3_gram5 box23068_3_gram10
private theorem box23068_3_gram4_checked : box23068_3_gram4.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box23068_3_gram4_run box23068_3_gram4_left_eq box23068_3_gram4_right_eq box23068_3_gram5_checked box23068_3_gram10_checked

private def box23068_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram3_right.bind (run row23068Orientation.signs 2 0x85b14210))).map Grid.toRows)
private def box23068_3_gram13_run0 : Option (Grid 12) := box23068_3_gram13_run0Rows.map Grid.ofRows
private theorem box23068_3_gram13_run0_eq : (box23068_3_gram3_right.bind (run row23068Orientation.signs 2 0x85b14210)) = box23068_3_gram13_run0 := by decide +kernel

private theorem box23068_3_gram13_run : box23068_3_gram3_right.bind (run row23068Orientation.signs 2 0x85b14210) = box23068_3_gram13_run0 :=
  box23068_3_gram13_run0_eq

private def box23068_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram13_run0 0 0 0 5 (183703308092497) false).map Grid.toRows)
private def box23068_3_gram13_left : Option (Grid 12) := box23068_3_gram13_leftRows.map Grid.ofRows
private theorem box23068_3_gram13_left_eq : splitChild? row23068Orientation.signs box23068_3_gram13_run0 0 0 0 5 (183703308092497) false = box23068_3_gram13_left := by decide +kernel

private def box23068_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram13_run0 0 0 0 5 (183703308092497) true).map Grid.toRows)
private def box23068_3_gram13_right : Option (Grid 12) := box23068_3_gram13_rightRows.map Grid.ofRows
private theorem box23068_3_gram13_right_eq : splitChild? row23068Orientation.signs box23068_3_gram13_run0 0 0 0 5 (183703308092497) true = box23068_3_gram13_right := by decide +kernel

private def box23068_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram13_left.bind (run row23068Orientation.signs 22 0x746021303210215376327132703221303210215363522130321065b0b460823021303210b051805121505310))).map Grid.toRows)
private def box23068_3_gram14_run0 : Option (Grid 12) := box23068_3_gram14_run0Rows.map Grid.ofRows
private theorem box23068_3_gram14_run0_eq : (box23068_3_gram13_left.bind (run row23068Orientation.signs 22 0x746021303210215376327132703221303210215363522130321065b0b460823021303210b051805121505310)) = box23068_3_gram14_run0 := by decide +kernel

private theorem box23068_3_gram14_run : box23068_3_gram13_left.bind (run row23068Orientation.signs 22 0x746021303210215376327132703221303210215363522130321065b0b460823021303210b051805121505310) = box23068_3_gram14_run0 :=
  box23068_3_gram14_run0_eq

private def box23068_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram14_run0 0 0 1 11 (63952299299125) false).map Grid.toRows)
private def box23068_3_gram14_left : Option (Grid 12) := box23068_3_gram14_leftRows.map Grid.ofRows
private theorem box23068_3_gram14_left_eq : splitChild? row23068Orientation.signs box23068_3_gram14_run0 0 0 1 11 (63952299299125) false = box23068_3_gram14_left := by decide +kernel

private def box23068_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram14_run0 0 0 1 11 (63952299299125) true).map Grid.toRows)
private def box23068_3_gram14_right : Option (Grid 12) := box23068_3_gram14_rightRows.map Grid.ofRows
private theorem box23068_3_gram14_right_eq : splitChild? row23068Orientation.signs box23068_3_gram14_run0 0 0 1 11 (63952299299125) true = box23068_3_gram14_right := by decide +kernel

private def box23068_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram14_left.bind (run row23068Orientation.signs 32 0x70212170213032102187718581a471a4a18487a37532a13287b1b781b75170517321a3b884a771a4a18487a3a273a13287b1ba71b371b7517451a3b884a771a4a18487a3a273a13284b1b781ba71b751b460a3b87194a18487a3a27384b1b781ba71b7516490b460746076408430a3b87194a18484b1b781ba71b7514051b46074607640843071947094a184b762605284b154b1b781405165b0b49064904390b960b46074607640843071947094605254b1b351405165b091b0b490b960b31087538253805375327132703285b154b1b751b251b05121303210))).map Grid.toRows)
private def box23068_3_gram15_run0 : Option (Grid 12) := box23068_3_gram15_run0Rows.map Grid.ofRows
private theorem box23068_3_gram15_run0_eq : (box23068_3_gram14_left.bind (run row23068Orientation.signs 32 0x70212170213032102187718581a471a4a18487a37532a13287b1b781b75170517321a3b884a771a4a18487a3a273a13287b1ba71b371b7517451a3b884a771a4a18487a3a273a13284b1b781ba71b751b460a3b87194a18487a3a27384b1b781ba71b7516490b460746076408430a3b87194a18484b1b781ba71b7514051b46074607640843071947094a184b762605284b154b1b781405165b0b49064904390b960b46074607640843071947094605254b1b351405165b091b0b490b960b31087538253805375327132703285b154b1b751b251b05121303210)) = box23068_3_gram15_run0 := by decide +kernel

private def box23068_3_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram15_run0.bind (run row23068Orientation.signs 32 0x70212170213032102187718581a471a4a18487a37532a13287b1b781b75170517321a3b884a771a4a18487a3a273a13287b1ba71b371b7517451a3b884a771a4a18487a3a273a13284b1b781ba71b751b460a3b87194a18487a3a27384b1b781ba71b7516490b460746076408430a3b87194a18484b1b781ba71b7514051b46074607640843071947094a184b762605284b154b1b781405165b0))).map Grid.toRows)
private def box23068_3_gram15_run32 : Option (Grid 12) := box23068_3_gram15_run32Rows.map Grid.ofRows
private theorem box23068_3_gram15_run32_eq : (box23068_3_gram15_run0.bind (run row23068Orientation.signs 32 0x70212170213032102187718581a471a4a18487a37532a13287b1b781b75170517321a3b884a771a4a18487a3a273a13287b1ba71b371b7517451a3b884a771a4a18487a3a273a13284b1b781ba71b751b460a3b87194a18487a3a27384b1b781ba71b7516490b460746076408430a3b87194a18484b1b781ba71b7514051b46074607640843071947094a184b762605284b154b1b781405165b0)) = box23068_3_gram15_run32 := by decide +kernel

private def box23068_3_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram15_run32.bind (run row23068Orientation.signs 32 0x70212170213032102187718581a471a4a18487a37532a13287b1b781b75170517321a3b884a771a4a18487a3a273a13287b1ba71b371b7517451a3b884a771a4a18487a3a273a13284b1b781ba71b751b460a3b87194a18487a3))).map Grid.toRows)
private def box23068_3_gram15_run64 : Option (Grid 12) := box23068_3_gram15_run64Rows.map Grid.ofRows
private theorem box23068_3_gram15_run64_eq : (box23068_3_gram15_run32.bind (run row23068Orientation.signs 32 0x70212170213032102187718581a471a4a18487a37532a13287b1b781b75170517321a3b884a771a4a18487a3a273a13287b1ba71b371b7517451a3b884a771a4a18487a3a273a13284b1b781ba71b751b460a3b87194a18487a3)) = box23068_3_gram15_run64 := by decide +kernel

private def box23068_3_gram15_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram15_run64.bind (run row23068Orientation.signs 13 0x70212170213032102187718581a471a4a18487a37532a13287b1))).map Grid.toRows)
private def box23068_3_gram15_run96 : Option (Grid 12) := box23068_3_gram15_run96Rows.map Grid.ofRows
private theorem box23068_3_gram15_run96_eq : (box23068_3_gram15_run64.bind (run row23068Orientation.signs 13 0x70212170213032102187718581a471a4a18487a37532a13287b1)) = box23068_3_gram15_run96 := by decide +kernel

private theorem box23068_3_gram15_run : box23068_3_gram14_left.bind (run row23068Orientation.signs 109 0x70212170213032102187718581a471a4a18487a37532a13287b1b781b75170517321a3b884a771a4a18487a3a273a13287b1ba71b371b7517451a3b884a771a4a18487a3a273a13284b1b781ba71b751b460a3b87194a18487a3a27384b1b781ba71b7516490b460746076408430a3b87194a18484b1b781ba71b7514051b46074607640843071947094a184b762605284b154b1b781405165b0b49064904390b960b46074607640843071947094605254b1b351405165b091b0b490b960b31087538253805375327132703285b154b1b751b251b05121303210) = box23068_3_gram15_run96 :=
  run_from_eq row23068Orientation.signs 32 77 0x70212170213032102187718581a471a4a18487a37532a13287b1b781b75170517321a3b884a771a4a18487a3a273a13287b1ba71b371b7517451a3b884a771a4a18487a3a273a13284b1b781ba71b751b460a3b87194a18487a3a27384b1b781ba71b7516490b460746076408430a3b87194a18484b1b781ba71b7514051b46074607640843071947094a184b762605284b154b1b781405165b0b49064904390b960b46074607640843071947094605254b1b351405165b091b0b490b960b31087538253805375327132703285b154b1b751b251b05121303210 box23068_3_gram15_run0_eq (run_from_eq row23068Orientation.signs 32 45 0x70212170213032102187718581a471a4a18487a37532a13287b1b781b75170517321a3b884a771a4a18487a3a273a13287b1ba71b371b7517451a3b884a771a4a18487a3a273a13284b1b781ba71b751b460a3b87194a18487a3a27384b1b781ba71b7516490b460746076408430a3b87194a18484b1b781ba71b7514051b46074607640843071947094a184b762605284b154b1b781405165b0 box23068_3_gram15_run32_eq (run_from_eq row23068Orientation.signs 32 13 0x70212170213032102187718581a471a4a18487a37532a13287b1b781b75170517321a3b884a771a4a18487a3a273a13287b1ba71b371b7517451a3b884a771a4a18487a3a273a13284b1b781ba71b751b460a3b87194a18487a3 box23068_3_gram15_run64_eq (box23068_3_gram15_run96_eq)))

def box23068_3_gram15 : Tree 12 := .close 109 0x70212170213032102187718581a471a4a18487a37532a13287b1b781b75170517321a3b884a771a4a18487a3a273a13287b1ba71b371b7517451a3b884a771a4a18487a3a273a13284b1b781ba71b751b460a3b87194a18487a3a27384b1b781ba71b7516490b460746076408430a3b87194a18484b1b781ba71b7514051b46074607640843071947094a184b762605284b154b1b781405165b0b49064904390b960b46074607640843071947094605254b1b351405165b091b0b490b960b31087538253805375327132703285b154b1b751b251b05121303210
private theorem box23068_3_gram15_checked : box23068_3_gram15.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box23068_3_gram15_run (by decide +kernel)

private def box23068_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram14_right.bind (run row23068Orientation.signs 32 0x817581a471a4a18487a3a1737532713284b17321b460a3b884a771a4a18487a3a13287b184b174b1b781ba71b371b7516490b460a3b884a771a4a18487a3a2736052a132b781ba71b751745140516510a3b8b7a884a77194a18487a3a2736052a13284b154b1ba71b75161b06490b460746076406510a3b8b7a884a771947094a18487a3a2736052ba718461b751405164907460764084306510a3b8b7a871947094a184605254b1ba718461b7514051b4906490b960b46074607640651061b571947094a184605286b184b154b1b781b35165b091b061b0b490b960b4608430b31061b58753805375327132703285b1ba81b0513210))).map Grid.toRows)
private def box23068_3_gram16_run0 : Option (Grid 12) := box23068_3_gram16_run0Rows.map Grid.ofRows
private theorem box23068_3_gram16_run0_eq : (box23068_3_gram14_right.bind (run row23068Orientation.signs 32 0x817581a471a4a18487a3a1737532713284b17321b460a3b884a771a4a18487a3a13287b184b174b1b781ba71b371b7516490b460a3b884a771a4a18487a3a2736052a132b781ba71b751745140516510a3b8b7a884a77194a18487a3a2736052a13284b154b1ba71b75161b06490b460746076406510a3b8b7a884a771947094a18487a3a2736052ba718461b751405164907460764084306510a3b8b7a871947094a184605254b1ba718461b7514051b4906490b960b46074607640651061b571947094a184605286b184b154b1b781b35165b091b061b0b490b960b4608430b31061b58753805375327132703285b1ba81b0513210)) = box23068_3_gram16_run0 := by decide +kernel

private def box23068_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram16_run0.bind (run row23068Orientation.signs 32 0x817581a471a4a18487a3a1737532713284b17321b460a3b884a771a4a18487a3a13287b184b174b1b781ba71b371b7516490b460a3b884a771a4a18487a3a2736052a132b781ba71b751745140516510a3b8b7a884a77194a18487a3a2736052a13284b154b1ba71b75161b06490b460746076406510a3b8b7a884a771947094a18487a3a2736052ba718461b751405164907460764084306510a3b8b7a871947094a184605254b1ba718461b7514051b4906490b960))).map Grid.toRows)
private def box23068_3_gram16_run32 : Option (Grid 12) := box23068_3_gram16_run32Rows.map Grid.ofRows
private theorem box23068_3_gram16_run32_eq : (box23068_3_gram16_run0.bind (run row23068Orientation.signs 32 0x817581a471a4a18487a3a1737532713284b17321b460a3b884a771a4a18487a3a13287b184b174b1b781ba71b371b7516490b460a3b884a771a4a18487a3a2736052a132b781ba71b751745140516510a3b8b7a884a77194a18487a3a2736052a13284b154b1ba71b75161b06490b460746076406510a3b8b7a884a771947094a18487a3a2736052ba718461b751405164907460764084306510a3b8b7a871947094a184605254b1ba718461b7514051b4906490b960)) = box23068_3_gram16_run32 := by decide +kernel

private def box23068_3_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram16_run32.bind (run row23068Orientation.signs 32 0x817581a471a4a18487a3a1737532713284b17321b460a3b884a771a4a18487a3a13287b184b174b1b781ba71b371b7516490b460a3b884a771a4a18487a3a2736052a132b781ba71b751745140516510a3b8b7a884a77194a18487a3a2736052a13284b154b1ba71b75161b06490b460746076406510))).map Grid.toRows)
private def box23068_3_gram16_run64 : Option (Grid 12) := box23068_3_gram16_run64Rows.map Grid.ofRows
private theorem box23068_3_gram16_run64_eq : (box23068_3_gram16_run32.bind (run row23068Orientation.signs 32 0x817581a471a4a18487a3a1737532713284b17321b460a3b884a771a4a18487a3a13287b184b174b1b781ba71b371b7516490b460a3b884a771a4a18487a3a2736052a132b781ba71b751745140516510a3b8b7a884a77194a18487a3a2736052a13284b154b1ba71b75161b06490b460746076406510)) = box23068_3_gram16_run64 := by decide +kernel

private def box23068_3_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram16_run64.bind (run row23068Orientation.signs 27 0x817581a471a4a18487a3a1737532713284b17321b460a3b884a771a4a18487a3a13287b184b174b1b781ba71b371b7516490b460a3b8))).map Grid.toRows)
private def box23068_3_gram16_run96 : Option (Grid 12) := box23068_3_gram16_run96Rows.map Grid.ofRows
private theorem box23068_3_gram16_run96_eq : (box23068_3_gram16_run64.bind (run row23068Orientation.signs 27 0x817581a471a4a18487a3a1737532713284b17321b460a3b884a771a4a18487a3a13287b184b174b1b781ba71b371b7516490b460a3b8)) = box23068_3_gram16_run96 := by decide +kernel

private theorem box23068_3_gram16_run : box23068_3_gram14_right.bind (run row23068Orientation.signs 123 0x817581a471a4a18487a3a1737532713284b17321b460a3b884a771a4a18487a3a13287b184b174b1b781ba71b371b7516490b460a3b884a771a4a18487a3a2736052a132b781ba71b751745140516510a3b8b7a884a77194a18487a3a2736052a13284b154b1ba71b75161b06490b460746076406510a3b8b7a884a771947094a18487a3a2736052ba718461b751405164907460764084306510a3b8b7a871947094a184605254b1ba718461b7514051b4906490b960b46074607640651061b571947094a184605286b184b154b1b781b35165b091b061b0b490b960b4608430b31061b58753805375327132703285b1ba81b0513210) = box23068_3_gram16_run96 :=
  run_from_eq row23068Orientation.signs 32 91 0x817581a471a4a18487a3a1737532713284b17321b460a3b884a771a4a18487a3a13287b184b174b1b781ba71b371b7516490b460a3b884a771a4a18487a3a2736052a132b781ba71b751745140516510a3b8b7a884a77194a18487a3a2736052a13284b154b1ba71b75161b06490b460746076406510a3b8b7a884a771947094a18487a3a2736052ba718461b751405164907460764084306510a3b8b7a871947094a184605254b1ba718461b7514051b4906490b960b46074607640651061b571947094a184605286b184b154b1b781b35165b091b061b0b490b960b4608430b31061b58753805375327132703285b1ba81b0513210 box23068_3_gram16_run0_eq (run_from_eq row23068Orientation.signs 32 59 0x817581a471a4a18487a3a1737532713284b17321b460a3b884a771a4a18487a3a13287b184b174b1b781ba71b371b7516490b460a3b884a771a4a18487a3a2736052a132b781ba71b751745140516510a3b8b7a884a77194a18487a3a2736052a13284b154b1ba71b75161b06490b460746076406510a3b8b7a884a771947094a18487a3a2736052ba718461b751405164907460764084306510a3b8b7a871947094a184605254b1ba718461b7514051b4906490b960 box23068_3_gram16_run32_eq (run_from_eq row23068Orientation.signs 32 27 0x817581a471a4a18487a3a1737532713284b17321b460a3b884a771a4a18487a3a13287b184b174b1b781ba71b371b7516490b460a3b884a771a4a18487a3a2736052a132b781ba71b751745140516510a3b8b7a884a77194a18487a3a2736052a13284b154b1ba71b75161b06490b460746076406510 box23068_3_gram16_run64_eq (box23068_3_gram16_run96_eq)))

def box23068_3_gram16 : Tree 12 := .close 123 0x817581a471a4a18487a3a1737532713284b17321b460a3b884a771a4a18487a3a13287b184b174b1b781ba71b371b7516490b460a3b884a771a4a18487a3a2736052a132b781ba71b751745140516510a3b8b7a884a77194a18487a3a2736052a13284b154b1ba71b75161b06490b460746076406510a3b8b7a884a771947094a18487a3a2736052ba718461b751405164907460764084306510a3b8b7a871947094a184605254b1ba718461b7514051b4906490b960b46074607640651061b571947094a184605286b184b154b1b781b35165b091b061b0b490b960b4608430b31061b58753805375327132703285b1ba81b0513210
private theorem box23068_3_gram16_checked : box23068_3_gram16.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box23068_3_gram16_run (by decide +kernel)

def box23068_3_gram14 : Tree 12 := .split 22 0x746021303210215376327132703221303210215363522130321065b0b460823021303210b051805121505310 1 11 (63952299299125) box23068_3_gram15 box23068_3_gram16
private theorem box23068_3_gram14_checked : box23068_3_gram14.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box23068_3_gram14_run box23068_3_gram14_left_eq box23068_3_gram14_right_eq box23068_3_gram15_checked box23068_3_gram16_checked

private def box23068_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram13_right.bind (run row23068Orientation.signs 5 0x70323210b05121505310))).map Grid.toRows)
private def box23068_3_gram17_run0 : Option (Grid 12) := box23068_3_gram17_run0Rows.map Grid.ofRows
private theorem box23068_3_gram17_run0_eq : (box23068_3_gram13_right.bind (run row23068Orientation.signs 5 0x70323210b05121505310)) = box23068_3_gram17_run0 := by decide +kernel

private theorem box23068_3_gram17_run : box23068_3_gram13_right.bind (run row23068Orientation.signs 5 0x70323210b05121505310) = box23068_3_gram17_run0 :=
  box23068_3_gram17_run0_eq

private def box23068_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram17_run0 0 0 1 11 (63952299299125) false).map Grid.toRows)
private def box23068_3_gram17_left : Option (Grid 12) := box23068_3_gram17_leftRows.map Grid.ofRows
private theorem box23068_3_gram17_left_eq : splitChild? row23068Orientation.signs box23068_3_gram17_run0 0 0 1 11 (63952299299125) false = box23068_3_gram17_left := by decide +kernel

private def box23068_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram17_run0 0 0 1 11 (63952299299125) true).map Grid.toRows)
private def box23068_3_gram17_right : Option (Grid 12) := box23068_3_gram17_rightRows.map Grid.ofRows
private theorem box23068_3_gram17_right_eq : splitChild? row23068Orientation.signs box23068_3_gram17_run0 0 0 1 11 (63952299299125) true = box23068_3_gram17_right := by decide +kernel

private def box23068_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram17_left.bind (run row23068Orientation.signs 18 0x4297b796a18454b14391ba41923191b0b960b46074608430b310a18485b180b1b0517690))).map Grid.toRows)
private def box23068_3_gram18_run0 : Option (Grid 12) := box23068_3_gram18_run0Rows.map Grid.ofRows
private theorem box23068_3_gram18_run0_eq : (box23068_3_gram17_left.bind (run row23068Orientation.signs 18 0x4297b796a18454b14391ba41923191b0b960b46074608430b310a18485b180b1b0517690)) = box23068_3_gram18_run0 := by decide +kernel

private theorem box23068_3_gram18_run : box23068_3_gram17_left.bind (run row23068Orientation.signs 18 0x4297b796a18454b14391ba41923191b0b960b46074608430b310a18485b180b1b0517690) = box23068_3_gram18_run0 :=
  box23068_3_gram18_run0_eq

private def box23068_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram18_run0 0 0 0 5 (194484467429371) false).map Grid.toRows)
private def box23068_3_gram18_left : Option (Grid 12) := box23068_3_gram18_leftRows.map Grid.ofRows
private theorem box23068_3_gram18_left_eq : splitChild? row23068Orientation.signs box23068_3_gram18_run0 0 0 0 5 (194484467429371) false = box23068_3_gram18_left := by decide +kernel

private def box23068_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram18_run0 0 0 0 5 (194484467429371) true).map Grid.toRows)
private def box23068_3_gram18_right : Option (Grid 12) := box23068_3_gram18_rightRows.map Grid.ofRows
private theorem box23068_3_gram18_right_eq : splitChild? row23068Orientation.signs box23068_3_gram18_run0 0 0 0 5 (194484467429371) true = box23068_3_gram18_right := by decide +kernel

private def box23068_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram18_left.bind (run row23068Orientation.signs 32 0xa432a2713271423143214390a3b8a1b87194a273427374327132ba71b75140515431732143213210a3b871944273753274327132b35143514231325021505310))).map Grid.toRows)
private def box23068_3_gram19_run0 : Option (Grid 12) := box23068_3_gram19_run0Rows.map Grid.ofRows
private theorem box23068_3_gram19_run0_eq : (box23068_3_gram18_left.bind (run row23068Orientation.signs 32 0xa432a2713271423143214390a3b8a1b87194a273427374327132ba71b75140515431732143213210a3b871944273753274327132b35143514231325021505310)) = box23068_3_gram19_run0 := by decide +kernel

private theorem box23068_3_gram19_run : box23068_3_gram18_left.bind (run row23068Orientation.signs 32 0xa432a2713271423143214390a3b8a1b87194a273427374327132ba71b75140515431732143213210a3b871944273753274327132b35143514231325021505310) = box23068_3_gram19_run0 :=
  box23068_3_gram19_run0_eq

def box23068_3_gram19 : Tree 12 := .close 32 0xa432a2713271423143214390a3b8a1b87194a273427374327132ba71b75140515431732143213210a3b871944273753274327132b35143514231325021505310
private theorem box23068_3_gram19_checked : box23068_3_gram19.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box23068_3_gram19_run (by decide +kernel)

private def box23068_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram18_right.bind (run row23068Orientation.signs 32 0xa187879587a47194a174745371539543753298b184b154713271b451543173214321b490b960719498b342732153753274327132b3514351b051953142313250215095305310))).map Grid.toRows)
private def box23068_3_gram20_run0 : Option (Grid 12) := box23068_3_gram20_run0Rows.map Grid.ofRows
private theorem box23068_3_gram20_run0_eq : (box23068_3_gram18_right.bind (run row23068Orientation.signs 32 0xa187879587a47194a174745371539543753298b184b154713271b451543173214321b490b960719498b342732153753274327132b3514351b051953142313250215095305310)) = box23068_3_gram20_run0 := by decide +kernel

private def box23068_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram20_run0.bind (run row23068Orientation.signs 3 0xa187879587a4))).map Grid.toRows)
private def box23068_3_gram20_run32 : Option (Grid 12) := box23068_3_gram20_run32Rows.map Grid.ofRows
private theorem box23068_3_gram20_run32_eq : (box23068_3_gram20_run0.bind (run row23068Orientation.signs 3 0xa187879587a4)) = box23068_3_gram20_run32 := by decide +kernel

private theorem box23068_3_gram20_run : box23068_3_gram18_right.bind (run row23068Orientation.signs 35 0xa187879587a47194a174745371539543753298b184b154713271b451543173214321b490b960719498b342732153753274327132b3514351b051953142313250215095305310) = box23068_3_gram20_run32 :=
  run_from_eq row23068Orientation.signs 32 3 0xa187879587a47194a174745371539543753298b184b154713271b451543173214321b490b960719498b342732153753274327132b3514351b051953142313250215095305310 box23068_3_gram20_run0_eq (box23068_3_gram20_run32_eq)

def box23068_3_gram20 : Tree 12 := .close 35 0xa187879587a47194a174745371539543753298b184b154713271b451543173214321b490b960719498b342732153753274327132b3514351b051953142313250215095305310
private theorem box23068_3_gram20_checked : box23068_3_gram20.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box23068_3_gram20_run (by decide +kernel)

def box23068_3_gram18 : Tree 12 := .split 18 0x4297b796a18454b14391ba41923191b0b960b46074608430b310a18485b180b1b0517690 0 5 (194484467429371) box23068_3_gram19 box23068_3_gram20
private theorem box23068_3_gram18_checked : box23068_3_gram18.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram17_left = true :=
  Tree.checkToFrom_split_eq box23068_3_gram18_run box23068_3_gram18_left_eq box23068_3_gram18_right_eq box23068_3_gram19_checked box23068_3_gram20_checked

private def box23068_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram17_right.bind (run row23068Orientation.signs 16 0x71947460763263b9b796a18484b154b191b0b490b960b460ba81b351b051b310))).map Grid.toRows)
private def box23068_3_gram21_run0 : Option (Grid 12) := box23068_3_gram21_run0Rows.map Grid.ofRows
private theorem box23068_3_gram21_run0_eq : (box23068_3_gram17_right.bind (run row23068Orientation.signs 16 0x71947460763263b9b796a18484b154b191b0b490b960b460ba81b351b051b310)) = box23068_3_gram21_run0 := by decide +kernel

private theorem box23068_3_gram21_run : box23068_3_gram17_right.bind (run row23068Orientation.signs 16 0x71947460763263b9b796a18484b154b191b0b490b960b460ba81b351b051b310) = box23068_3_gram21_run0 :=
  box23068_3_gram21_run0_eq

private def box23068_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram21_run0 0 0 0 5 (194484467429371) false).map Grid.toRows)
private def box23068_3_gram21_left : Option (Grid 12) := box23068_3_gram21_leftRows.map Grid.ofRows
private theorem box23068_3_gram21_left_eq : splitChild? row23068Orientation.signs box23068_3_gram21_run0 0 0 0 5 (194484467429371) false = box23068_3_gram21_left := by decide +kernel

private def box23068_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram21_run0 0 0 0 5 (194484467429371) true).map Grid.toRows)
private def box23068_3_gram21_right : Option (Grid 12) := box23068_3_gram21_rightRows.map Grid.ofRows
private theorem box23068_3_gram21_right_eq : splitChild? row23068Orientation.signs box23068_3_gram21_run0 0 0 0 5 (194484467429371) true = box23068_3_gram21_right := by decide +kernel

private def box23068_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram21_left.bind (run row23068Orientation.signs 26 0xa273a24373214321a3b8719442737432ba714371b751432143b0b4903210429775327132b351b051405192314231325021505310))).map Grid.toRows)
private def box23068_3_gram22_run0 : Option (Grid 12) := box23068_3_gram22_run0Rows.map Grid.ofRows
private theorem box23068_3_gram22_run0_eq : (box23068_3_gram21_left.bind (run row23068Orientation.signs 26 0xa273a24373214321a3b8719442737432ba714371b751432143b0b4903210429775327132b351b051405192314231325021505310)) = box23068_3_gram22_run0 := by decide +kernel

private theorem box23068_3_gram22_run : box23068_3_gram21_left.bind (run row23068Orientation.signs 26 0xa273a24373214321a3b8719442737432ba714371b751432143b0b4903210429775327132b351b051405192314231325021505310) = box23068_3_gram22_run0 :=
  box23068_3_gram22_run0_eq

def box23068_3_gram22 : Tree 12 := .close 26 0xa273a24373214321a3b8719442737432ba714371b751432143b0b4903210429775327132b351b051405192314231325021505310
private theorem box23068_3_gram22_checked : box23068_3_gram22.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box23068_3_gram22_run (by decide +kernel)

private def box23068_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram21_right.bind (run row23068Orientation.signs 32 0xa432a3714371a2713271745142317321a3b87194a1745473a273427374537532713254b1ba714371b75154317321432143b0b490b9603210a3b84297b753215375327132b351b0519231325021505310))).map Grid.toRows)
private def box23068_3_gram23_run0 : Option (Grid 12) := box23068_3_gram23_run0Rows.map Grid.ofRows
private theorem box23068_3_gram23_run0_eq : (box23068_3_gram21_right.bind (run row23068Orientation.signs 32 0xa432a3714371a2713271745142317321a3b87194a1745473a273427374537532713254b1ba714371b75154317321432143b0b490b9603210a3b84297b753215375327132b351b0519231325021505310)) = box23068_3_gram23_run0 := by decide +kernel

private def box23068_3_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram23_run0.bind (run row23068Orientation.signs 8 0xa432a3714371a2713271745142317321))).map Grid.toRows)
private def box23068_3_gram23_run32 : Option (Grid 12) := box23068_3_gram23_run32Rows.map Grid.ofRows
private theorem box23068_3_gram23_run32_eq : (box23068_3_gram23_run0.bind (run row23068Orientation.signs 8 0xa432a3714371a2713271745142317321)) = box23068_3_gram23_run32 := by decide +kernel

private theorem box23068_3_gram23_run : box23068_3_gram21_right.bind (run row23068Orientation.signs 40 0xa432a3714371a2713271745142317321a3b87194a1745473a273427374537532713254b1ba714371b75154317321432143b0b490b9603210a3b84297b753215375327132b351b0519231325021505310) = box23068_3_gram23_run32 :=
  run_from_eq row23068Orientation.signs 32 8 0xa432a3714371a2713271745142317321a3b87194a1745473a273427374537532713254b1ba714371b75154317321432143b0b490b9603210a3b84297b753215375327132b351b0519231325021505310 box23068_3_gram23_run0_eq (box23068_3_gram23_run32_eq)

def box23068_3_gram23 : Tree 12 := .close 40 0xa432a3714371a2713271745142317321a3b87194a1745473a273427374537532713254b1ba714371b75154317321432143b0b490b9603210a3b84297b753215375327132b351b0519231325021505310
private theorem box23068_3_gram23_checked : box23068_3_gram23.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box23068_3_gram23_run (by decide +kernel)

def box23068_3_gram21 : Tree 12 := .split 16 0x71947460763263b9b796a18484b154b191b0b490b960b460ba81b351b051b310 0 5 (194484467429371) box23068_3_gram22 box23068_3_gram23
private theorem box23068_3_gram21_checked : box23068_3_gram21.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box23068_3_gram21_run box23068_3_gram21_left_eq box23068_3_gram21_right_eq box23068_3_gram22_checked box23068_3_gram23_checked

def box23068_3_gram17 : Tree 12 := .split 5 0x70323210b05121505310 1 11 (63952299299125) box23068_3_gram18 box23068_3_gram21
private theorem box23068_3_gram17_checked : box23068_3_gram17.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box23068_3_gram17_run box23068_3_gram17_left_eq box23068_3_gram17_right_eq box23068_3_gram18_checked box23068_3_gram21_checked

def box23068_3_gram13 : Tree 12 := .split 2 0x85b14210 0 5 (183703308092497) box23068_3_gram14 box23068_3_gram17
private theorem box23068_3_gram13_checked : box23068_3_gram13.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box23068_3_gram13_run box23068_3_gram13_left_eq box23068_3_gram13_right_eq box23068_3_gram14_checked box23068_3_gram17_checked

def box23068_3_gram3 : Tree 12 := .split 0 0x0 1 11 (48244287918297) box23068_3_gram4 box23068_3_gram13
theorem box23068_3_gram3_checked : box23068_3_gram3.checkToFrom row23068Orientation.signs (fun _ => false) box23068_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box23068_3_gram3_run box23068_3_gram3_left_eq box23068_3_gram3_right_eq box23068_3_gram4_checked box23068_3_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

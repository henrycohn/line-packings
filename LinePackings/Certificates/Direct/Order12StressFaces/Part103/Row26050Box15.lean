module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26050 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26050_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26050Pattern row26050Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box26050_15_start : Option (Grid 12) := box26050_15_startRows.map Grid.ofRows
private theorem box26050_15_start_eq : (some (angleStart row26050Pattern row26050Cuts (209329421742506, 209698857649439))) = box26050_15_start := by decide +kernel

private def box26050_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_15_start.bind (run row26050Orientation.signs 15 0x32712130321032712130321054a38493a093a853b4713271439021303210))).map Grid.toRows)
private def box26050_15_gram0_run0 : Option (Grid 12) := box26050_15_gram0_run0Rows.map Grid.ofRows
private theorem box26050_15_gram0_run0_eq : (box26050_15_start.bind (run row26050Orientation.signs 15 0x32712130321032712130321054a38493a093a853b4713271439021303210)) = box26050_15_gram0_run0 := by decide +kernel

private theorem box26050_15_gram0_run : box26050_15_start.bind (run row26050Orientation.signs 15 0x32712130321032712130321054a38493a093a853b4713271439021303210) = box26050_15_gram0_run0 :=
  box26050_15_gram0_run0_eq

private def box26050_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_15_gram0_run0 0 0 3 6 (-119787614801521) false).map Grid.toRows)
private def box26050_15_gram0_left : Option (Grid 12) := box26050_15_gram0_leftRows.map Grid.ofRows
private theorem box26050_15_gram0_left_eq : splitChild? row26050Orientation.signs box26050_15_gram0_run0 0 0 3 6 (-119787614801521) false = box26050_15_gram0_left := by decide +kernel

private def box26050_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_15_gram0_run0 0 0 3 6 (-119787614801521) true).map Grid.toRows)
private def box26050_15_gram0_right : Option (Grid 12) := box26050_15_gram0_rightRows.map Grid.ofRows
private theorem box26050_15_gram0_right_eq : splitChild? row26050Orientation.signs box26050_15_gram0_run0 0 0 3 6 (-119787614801521) true = box26050_15_gram0_right := by decide +kernel

private def box26050_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_15_gram0_left.bind (run row26050Orientation.signs 8 0x71966193978376836173872121303210))).map Grid.toRows)
private def box26050_15_gram1_run0 : Option (Grid 12) := box26050_15_gram1_run0Rows.map Grid.ofRows
private theorem box26050_15_gram1_run0_eq : (box26050_15_gram0_left.bind (run row26050Orientation.signs 8 0x71966193978376836173872121303210)) = box26050_15_gram1_run0 := by decide +kernel

private theorem box26050_15_gram1_run : box26050_15_gram0_left.bind (run row26050Orientation.signs 8 0x71966193978376836173872121303210) = box26050_15_gram1_run0 :=
  box26050_15_gram1_run0_eq

def box26050_15_gram1 : Tree 12 := .close 8 0x71966193978376836173872121303210
private theorem box26050_15_gram1_checked : box26050_15_gram1.checkToFrom row26050Orientation.signs (fun _ => false) box26050_15_gram0_left = true :=
  Tree.checkToFrom_close_eq box26050_15_gram1_run (by decide +kernel)

private def box26050_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_15_gram0_right.bind (run row26050Orientation.signs 29 0xb9838073ba53b3823271872121303210b097b387a1947093b9839173b382b08282713271872121303210b9a7a974978332718721743021303210))).map Grid.toRows)
private def box26050_15_gram2_run0 : Option (Grid 12) := box26050_15_gram2_run0Rows.map Grid.ofRows
private theorem box26050_15_gram2_run0_eq : (box26050_15_gram0_right.bind (run row26050Orientation.signs 29 0xb9838073ba53b3823271872121303210b097b387a1947093b9839173b382b08282713271872121303210b9a7a974978332718721743021303210)) = box26050_15_gram2_run0 := by decide +kernel

private theorem box26050_15_gram2_run : box26050_15_gram0_right.bind (run row26050Orientation.signs 29 0xb9838073ba53b3823271872121303210b097b387a1947093b9839173b382b08282713271872121303210b9a7a974978332718721743021303210) = box26050_15_gram2_run0 :=
  box26050_15_gram2_run0_eq

private def box26050_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_15_gram2_run0 0 0 0 6 (79023263492762) false).map Grid.toRows)
private def box26050_15_gram2_left : Option (Grid 12) := box26050_15_gram2_leftRows.map Grid.ofRows
private theorem box26050_15_gram2_left_eq : splitChild? row26050Orientation.signs box26050_15_gram2_run0 0 0 0 6 (79023263492762) false = box26050_15_gram2_left := by decide +kernel

private def box26050_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_15_gram2_run0 0 0 0 6 (79023263492762) true).map Grid.toRows)
private def box26050_15_gram2_right : Option (Grid 12) := box26050_15_gram2_rightRows.map Grid.ofRows
private theorem box26050_15_gram2_right_eq : splitChild? row26050Orientation.signs box26050_15_gram2_run0 0 0 0 6 (79023263492762) true = box26050_15_gram2_right := by decide +kernel

private def box26050_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_15_gram2_left.bind (run row26050Orientation.signs 5 0x90878796809376909860))).map Grid.toRows)
private def box26050_15_gram3_run0 : Option (Grid 12) := box26050_15_gram3_run0Rows.map Grid.ofRows
private theorem box26050_15_gram3_run0_eq : (box26050_15_gram2_left.bind (run row26050Orientation.signs 5 0x90878796809376909860)) = box26050_15_gram3_run0 := by decide +kernel

private theorem box26050_15_gram3_run : box26050_15_gram2_left.bind (run row26050Orientation.signs 5 0x90878796809376909860) = box26050_15_gram3_run0 :=
  box26050_15_gram3_run0_eq

def box26050_15_gram3 : Tree 12 := .close 5 0x90878796809376909860
private theorem box26050_15_gram3_checked : box26050_15_gram3.checkToFrom row26050Orientation.signs (fun _ => false) box26050_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box26050_15_gram3_run (by decide +kernel)

private theorem box26050_15_gram4_run : box26050_15_gram2_right.bind (run row26050Orientation.signs 0 0x0) = box26050_15_gram2_right :=
  run_from_zero row26050Orientation.signs 0 box26050_15_gram2_right

private def box26050_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_15_gram2_right 0 0 3 6 (-74831993377562) false).map Grid.toRows)
private def box26050_15_gram4_left : Option (Grid 12) := box26050_15_gram4_leftRows.map Grid.ofRows
private theorem box26050_15_gram4_left_eq : splitChild? row26050Orientation.signs box26050_15_gram2_right 0 0 3 6 (-74831993377562) false = box26050_15_gram4_left := by decide +kernel

private def box26050_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_15_gram2_right 0 0 3 6 (-74831993377562) true).map Grid.toRows)
private def box26050_15_gram4_right : Option (Grid 12) := box26050_15_gram4_rightRows.map Grid.ofRows
private theorem box26050_15_gram4_right_eq : splitChild? row26050Orientation.signs box26050_15_gram2_right 0 0 3 6 (-74831993377562) true = box26050_15_gram4_right := by decide +kernel

private def box26050_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_15_gram4_left.bind (run row26050Orientation.signs 11 0xa081a8b7b097b4a5ba53b490b980b376619361739863))).map Grid.toRows)
private def box26050_15_gram5_run0 : Option (Grid 12) := box26050_15_gram5_run0Rows.map Grid.ofRows
private theorem box26050_15_gram5_run0_eq : (box26050_15_gram4_left.bind (run row26050Orientation.signs 11 0xa081a8b7b097b4a5ba53b490b980b376619361739863)) = box26050_15_gram5_run0 := by decide +kernel

private theorem box26050_15_gram5_run : box26050_15_gram4_left.bind (run row26050Orientation.signs 11 0xa081a8b7b097b4a5ba53b490b980b376619361739863) = box26050_15_gram5_run0 :=
  box26050_15_gram5_run0_eq

private def box26050_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_15_gram5_run0 0 0 0 6 (103596709262342) false).map Grid.toRows)
private def box26050_15_gram5_left : Option (Grid 12) := box26050_15_gram5_leftRows.map Grid.ofRows
private theorem box26050_15_gram5_left_eq : splitChild? row26050Orientation.signs box26050_15_gram5_run0 0 0 0 6 (103596709262342) false = box26050_15_gram5_left := by decide +kernel

private def box26050_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_15_gram5_run0 0 0 0 6 (103596709262342) true).map Grid.toRows)
private def box26050_15_gram5_right : Option (Grid 12) := box26050_15_gram5_rightRows.map Grid.ofRows
private theorem box26050_15_gram5_right_eq : splitChild? row26050Orientation.signs box26050_15_gram5_run0 0 0 0 6 (103596709262342) true = box26050_15_gram5_right := by decide +kernel

private theorem box26050_15_gram6_run : box26050_15_gram5_left.bind (run row26050Orientation.signs 0 0x0) = box26050_15_gram5_left :=
  run_from_zero row26050Orientation.signs 0 box26050_15_gram5_left

private def box26050_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_15_gram5_left 0 0 3 6 (-97309804089542) false).map Grid.toRows)
private def box26050_15_gram6_left : Option (Grid 12) := box26050_15_gram6_leftRows.map Grid.ofRows
private theorem box26050_15_gram6_left_eq : splitChild? row26050Orientation.signs box26050_15_gram5_left 0 0 3 6 (-97309804089542) false = box26050_15_gram6_left := by decide +kernel

private def box26050_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_15_gram5_left 0 0 3 6 (-97309804089542) true).map Grid.toRows)
private def box26050_15_gram6_right : Option (Grid 12) := box26050_15_gram6_rightRows.map Grid.ofRows
private theorem box26050_15_gram6_right_eq : splitChild? row26050Orientation.signs box26050_15_gram5_left 0 0 3 6 (-97309804089542) true = box26050_15_gram6_right := by decide +kernel

private def box26050_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_15_gram6_left.bind (run row26050Orientation.signs 18 0x91a4a983a172a281a871a821826021609186a19481936193a98361738073986387639163))).map Grid.toRows)
private def box26050_15_gram7_run0 : Option (Grid 12) := box26050_15_gram7_run0Rows.map Grid.ofRows
private theorem box26050_15_gram7_run0_eq : (box26050_15_gram6_left.bind (run row26050Orientation.signs 18 0x91a4a983a172a281a871a821826021609186a19481936193a98361738073986387639163)) = box26050_15_gram7_run0 := by decide +kernel

private theorem box26050_15_gram7_run : box26050_15_gram6_left.bind (run row26050Orientation.signs 18 0x91a4a983a172a281a871a821826021609186a19481936193a98361738073986387639163) = box26050_15_gram7_run0 :=
  box26050_15_gram7_run0_eq

def box26050_15_gram7 : Tree 12 := .close 18 0x91a4a983a172a281a871a821826021609186a19481936193a98361738073986387639163
private theorem box26050_15_gram7_checked : box26050_15_gram7.checkToFrom row26050Orientation.signs (fun _ => false) box26050_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box26050_15_gram7_run (by decide +kernel)

private def box26050_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_15_gram6_right.bind (run row26050Orientation.signs 32 0xb09595a450a4b084a08495a3a983408184b0a8908490b980b480b940a940b097b4a5a072ba3254a1a281a194a08481937093a983978340818490b980218098608260b940a8b7b3878073986387639163))).map Grid.toRows)
private def box26050_15_gram8_run0 : Option (Grid 12) := box26050_15_gram8_run0Rows.map Grid.ofRows
private theorem box26050_15_gram8_run0_eq : (box26050_15_gram6_right.bind (run row26050Orientation.signs 32 0xb09595a450a4b084a08495a3a983408184b0a8908490b980b480b940a940b097b4a5a072ba3254a1a281a194a08481937093a983978340818490b980218098608260b940a8b7b3878073986387639163)) = box26050_15_gram8_run0 := by decide +kernel

private def box26050_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_15_gram8_run0.bind (run row26050Orientation.signs 8 0xb09595a450a4b084a08495a3a9834081))).map Grid.toRows)
private def box26050_15_gram8_run32 : Option (Grid 12) := box26050_15_gram8_run32Rows.map Grid.ofRows
private theorem box26050_15_gram8_run32_eq : (box26050_15_gram8_run0.bind (run row26050Orientation.signs 8 0xb09595a450a4b084a08495a3a9834081)) = box26050_15_gram8_run32 := by decide +kernel

private theorem box26050_15_gram8_run : box26050_15_gram6_right.bind (run row26050Orientation.signs 40 0xb09595a450a4b084a08495a3a983408184b0a8908490b980b480b940a940b097b4a5a072ba3254a1a281a194a08481937093a983978340818490b980218098608260b940a8b7b3878073986387639163) = box26050_15_gram8_run32 :=
  run_from_eq row26050Orientation.signs 32 8 0xb09595a450a4b084a08495a3a983408184b0a8908490b980b480b940a940b097b4a5a072ba3254a1a281a194a08481937093a983978340818490b980218098608260b940a8b7b3878073986387639163 box26050_15_gram8_run0_eq (box26050_15_gram8_run32_eq)

def box26050_15_gram8 : Tree 12 := .close 40 0xb09595a450a4b084a08495a3a983408184b0a8908490b980b480b940a940b097b4a5a072ba3254a1a281a194a08481937093a983978340818490b980218098608260b940a8b7b3878073986387639163
private theorem box26050_15_gram8_checked : box26050_15_gram8.checkToFrom row26050Orientation.signs (fun _ => false) box26050_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box26050_15_gram8_run (by decide +kernel)

def box26050_15_gram6 : Tree 12 := .split 0 0x0 3 6 (-97309804089542) box26050_15_gram7 box26050_15_gram8
private theorem box26050_15_gram6_checked : box26050_15_gram6.checkToFrom row26050Orientation.signs (fun _ => false) box26050_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box26050_15_gram6_run box26050_15_gram6_left_eq box26050_15_gram6_right_eq box26050_15_gram7_checked box26050_15_gram8_checked

private def box26050_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_15_gram5_right.bind (run row26050Orientation.signs 32 0xb09595a450a4b084a08495a3a983408184b08490b980b480b940a940a8409840b097b4a5a084a853a07254a1a2814081854184b0b940a8b7b4a5a194a9839173ba5354a1408184b0a8908490b097b376b4a5a194a08454a3a98397839173b082a0724081872184b0a89084904390b980b680a28021808260b940a8b7b097a0849783b0826082a0724081872184b0b98021808260b940a8b7a297b097a9749783b0826082872184907490b980928021808260b9409830b0977063608280627062b980b940))).map Grid.toRows)
private def box26050_15_gram9_run0 : Option (Grid 12) := box26050_15_gram9_run0Rows.map Grid.ofRows
private theorem box26050_15_gram9_run0_eq : (box26050_15_gram5_right.bind (run row26050Orientation.signs 32 0xb09595a450a4b084a08495a3a983408184b08490b980b480b940a940a8409840b097b4a5a084a853a07254a1a2814081854184b0b940a8b7b4a5a194a9839173ba5354a1408184b0a8908490b097b376b4a5a194a08454a3a98397839173b082a0724081872184b0a89084904390b980b680a28021808260b940a8b7b097a0849783b0826082a0724081872184b0b98021808260b940a8b7a297b097a9749783b0826082872184907490b980928021808260b9409830b0977063608280627062b980b940)) = box26050_15_gram9_run0 := by decide +kernel

private def box26050_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_15_gram9_run0.bind (run row26050Orientation.signs 32 0xb09595a450a4b084a08495a3a983408184b08490b980b480b940a940a8409840b097b4a5a084a853a07254a1a2814081854184b0b940a8b7b4a5a194a9839173ba5354a1408184b0a8908490b097b376b4a5a194a08454a3a98397839173b082a0724081872184b0a89084904390b980b680a28021808260b940a8b7b097a0849783b082))).map Grid.toRows)
private def box26050_15_gram9_run32 : Option (Grid 12) := box26050_15_gram9_run32Rows.map Grid.ofRows
private theorem box26050_15_gram9_run32_eq : (box26050_15_gram9_run0.bind (run row26050Orientation.signs 32 0xb09595a450a4b084a08495a3a983408184b08490b980b480b940a940a8409840b097b4a5a084a853a07254a1a2814081854184b0b940a8b7b4a5a194a9839173ba5354a1408184b0a8908490b097b376b4a5a194a08454a3a98397839173b082a0724081872184b0a89084904390b980b680a28021808260b940a8b7b097a0849783b082)) = box26050_15_gram9_run32 := by decide +kernel

private def box26050_15_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_15_gram9_run32.bind (run row26050Orientation.signs 32 0xb09595a450a4b084a08495a3a983408184b08490b980b480b940a940a8409840b097b4a5a084a853a07254a1a2814081854184b0b940a8b7b4a5a194a9839173ba5354a1))).map Grid.toRows)
private def box26050_15_gram9_run64 : Option (Grid 12) := box26050_15_gram9_run64Rows.map Grid.ofRows
private theorem box26050_15_gram9_run64_eq : (box26050_15_gram9_run32.bind (run row26050Orientation.signs 32 0xb09595a450a4b084a08495a3a983408184b08490b980b480b940a940a8409840b097b4a5a084a853a07254a1a2814081854184b0b940a8b7b4a5a194a9839173ba5354a1)) = box26050_15_gram9_run64 := by decide +kernel

private def box26050_15_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_15_gram9_run64.bind (run row26050Orientation.signs 2 0xb09595a4))).map Grid.toRows)
private def box26050_15_gram9_run96 : Option (Grid 12) := box26050_15_gram9_run96Rows.map Grid.ofRows
private theorem box26050_15_gram9_run96_eq : (box26050_15_gram9_run64.bind (run row26050Orientation.signs 2 0xb09595a4)) = box26050_15_gram9_run96 := by decide +kernel

private theorem box26050_15_gram9_run : box26050_15_gram5_right.bind (run row26050Orientation.signs 98 0xb09595a450a4b084a08495a3a983408184b08490b980b480b940a940a8409840b097b4a5a084a853a07254a1a2814081854184b0b940a8b7b4a5a194a9839173ba5354a1408184b0a8908490b097b376b4a5a194a08454a3a98397839173b082a0724081872184b0a89084904390b980b680a28021808260b940a8b7b097a0849783b0826082a0724081872184b0b98021808260b940a8b7a297b097a9749783b0826082872184907490b980928021808260b9409830b0977063608280627062b980b940) = box26050_15_gram9_run96 :=
  run_from_eq row26050Orientation.signs 32 66 0xb09595a450a4b084a08495a3a983408184b08490b980b480b940a940a8409840b097b4a5a084a853a07254a1a2814081854184b0b940a8b7b4a5a194a9839173ba5354a1408184b0a8908490b097b376b4a5a194a08454a3a98397839173b082a0724081872184b0a89084904390b980b680a28021808260b940a8b7b097a0849783b0826082a0724081872184b0b98021808260b940a8b7a297b097a9749783b0826082872184907490b980928021808260b9409830b0977063608280627062b980b940 box26050_15_gram9_run0_eq (run_from_eq row26050Orientation.signs 32 34 0xb09595a450a4b084a08495a3a983408184b08490b980b480b940a940a8409840b097b4a5a084a853a07254a1a2814081854184b0b940a8b7b4a5a194a9839173ba5354a1408184b0a8908490b097b376b4a5a194a08454a3a98397839173b082a0724081872184b0a89084904390b980b680a28021808260b940a8b7b097a0849783b082 box26050_15_gram9_run32_eq (run_from_eq row26050Orientation.signs 32 2 0xb09595a450a4b084a08495a3a983408184b08490b980b480b940a940a8409840b097b4a5a084a853a07254a1a2814081854184b0b940a8b7b4a5a194a9839173ba5354a1 box26050_15_gram9_run64_eq (box26050_15_gram9_run96_eq)))

def box26050_15_gram9 : Tree 12 := .close 98 0xb09595a450a4b084a08495a3a983408184b08490b980b480b940a940a8409840b097b4a5a084a853a07254a1a2814081854184b0b940a8b7b4a5a194a9839173ba5354a1408184b0a8908490b097b376b4a5a194a08454a3a98397839173b082a0724081872184b0a89084904390b980b680a28021808260b940a8b7b097a0849783b0826082a0724081872184b0b98021808260b940a8b7a297b097a9749783b0826082872184907490b980928021808260b9409830b0977063608280627062b980b940
private theorem box26050_15_gram9_checked : box26050_15_gram9.checkToFrom row26050Orientation.signs (fun _ => false) box26050_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box26050_15_gram9_run (by decide +kernel)

def box26050_15_gram5 : Tree 12 := .split 11 0xa081a8b7b097b4a5ba53b490b980b376619361739863 0 6 (103596709262342) box26050_15_gram6 box26050_15_gram9
private theorem box26050_15_gram5_checked : box26050_15_gram5.checkToFrom row26050Orientation.signs (fun _ => false) box26050_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box26050_15_gram5_run box26050_15_gram5_left_eq box26050_15_gram5_right_eq box26050_15_gram6_checked box26050_15_gram9_checked

private def box26050_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_15_gram4_right.bind (run row26050Orientation.signs 32 0x106361a260a2a081a871a671a271a6317621a28021806398609882969276a184a084817361738073986387637163a07276218490928021806398a8b7a697a29782969276978376836173807398638763408184909280639861839863))).map Grid.toRows)
private def box26050_15_gram10_run0 : Option (Grid 12) := box26050_15_gram10_run0Rows.map Grid.ofRows
private theorem box26050_15_gram10_run0_eq : (box26050_15_gram4_right.bind (run row26050Orientation.signs 32 0x106361a260a2a081a871a671a271a6317621a28021806398609882969276a184a084817361738073986387637163a07276218490928021806398a8b7a697a29782969276978376836173807398638763408184909280639861839863)) = box26050_15_gram10_run0 := by decide +kernel

private def box26050_15_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_15_gram10_run0.bind (run row26050Orientation.signs 14 0x106361a260a2a081a871a671a271a6317621a2802180639860988296))).map Grid.toRows)
private def box26050_15_gram10_run32 : Option (Grid 12) := box26050_15_gram10_run32Rows.map Grid.ofRows
private theorem box26050_15_gram10_run32_eq : (box26050_15_gram10_run0.bind (run row26050Orientation.signs 14 0x106361a260a2a081a871a671a271a6317621a2802180639860988296)) = box26050_15_gram10_run32 := by decide +kernel

private theorem box26050_15_gram10_run : box26050_15_gram4_right.bind (run row26050Orientation.signs 46 0x106361a260a2a081a871a671a271a6317621a28021806398609882969276a184a084817361738073986387637163a07276218490928021806398a8b7a697a29782969276978376836173807398638763408184909280639861839863) = box26050_15_gram10_run32 :=
  run_from_eq row26050Orientation.signs 32 14 0x106361a260a2a081a871a671a271a6317621a28021806398609882969276a184a084817361738073986387637163a07276218490928021806398a8b7a697a29782969276978376836173807398638763408184909280639861839863 box26050_15_gram10_run0_eq (box26050_15_gram10_run32_eq)

def box26050_15_gram10 : Tree 12 := .close 46 0x106361a260a2a081a871a671a271a6317621a28021806398609882969276a184a084817361738073986387637163a07276218490928021806398a8b7a697a29782969276978376836173807398638763408184909280639861839863
private theorem box26050_15_gram10_checked : box26050_15_gram10.checkToFrom row26050Orientation.signs (fun _ => false) box26050_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box26050_15_gram10_run (by decide +kernel)

def box26050_15_gram4 : Tree 12 := .split 0 0x0 3 6 (-74831993377562) box26050_15_gram5 box26050_15_gram10
private theorem box26050_15_gram4_checked : box26050_15_gram4.checkToFrom row26050Orientation.signs (fun _ => false) box26050_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box26050_15_gram4_run box26050_15_gram4_left_eq box26050_15_gram4_right_eq box26050_15_gram5_checked box26050_15_gram10_checked

def box26050_15_gram2 : Tree 12 := .split 29 0xb9838073ba53b3823271872121303210b097b387a1947093b9839173b382b08282713271872121303210b9a7a974978332718721743021303210 0 6 (79023263492762) box26050_15_gram3 box26050_15_gram4
private theorem box26050_15_gram2_checked : box26050_15_gram2.checkToFrom row26050Orientation.signs (fun _ => false) box26050_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box26050_15_gram2_run box26050_15_gram2_left_eq box26050_15_gram2_right_eq box26050_15_gram3_checked box26050_15_gram4_checked

def box26050_15_gram0 : Tree 12 := .split 15 0x32712130321032712130321054a38493a093a853b4713271439021303210 3 6 (-119787614801521) box26050_15_gram1 box26050_15_gram2
private theorem box26050_15_gram0_checked : box26050_15_gram0.checkToFrom row26050Orientation.signs (fun _ => false) box26050_15_start = true :=
  Tree.checkToFrom_split_eq box26050_15_gram0_run box26050_15_gram0_left_eq box26050_15_gram0_right_eq box26050_15_gram1_checked box26050_15_gram2_checked

def box26050_15 : CoherenceTree 12 := .box box26050_15_gram0

theorem box26050_15_checked : box26050_15.withAngles row26050Pattern row26050Orientation.signs row26050Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26050Pattern) (s := row26050Orientation.signs) (cuts := row26050Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box26050_15_gram0)
    box26050_15_start_eq box26050_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

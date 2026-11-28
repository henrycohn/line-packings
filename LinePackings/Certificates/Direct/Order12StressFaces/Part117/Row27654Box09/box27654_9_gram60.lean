module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box09.Bounds

/-! # Gram checks for row 27654 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27654_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram0_right.bind (run row27654Orientation.signs 2 0xa4515470))).map Grid.toRows)
private def box27654_9_gram60_run0 : Option (Grid 12) := box27654_9_gram60_run0Rows.map Grid.ofRows
private theorem box27654_9_gram60_run0_eq : (box27654_9_gram0_right.bind (run row27654Orientation.signs 2 0xa4515470)) = box27654_9_gram60_run0 := by decide +kernel

private theorem box27654_9_gram60_run : box27654_9_gram0_right.bind (run row27654Orientation.signs 2 0xa4515470) = box27654_9_gram60_run0 :=
  box27654_9_gram60_run0_eq

private def box27654_9_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram60_run0 0 0 1 7 (-88028562040343) false).map Grid.toRows)
private def box27654_9_gram60_left : Option (Grid 12) := box27654_9_gram60_leftRows.map Grid.ofRows
private theorem box27654_9_gram60_left_eq : splitChild? row27654Orientation.signs box27654_9_gram60_run0 0 0 1 7 (-88028562040343) false = box27654_9_gram60_left := by decide +kernel

private def box27654_9_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram60_run0 0 0 1 7 (-88028562040343) true).map Grid.toRows)
private def box27654_9_gram60_right : Option (Grid 12) := box27654_9_gram60_rightRows.map Grid.ofRows
private theorem box27654_9_gram60_right_eq : splitChild? row27654Orientation.signs box27654_9_gram60_run0 0 0 1 7 (-88028562040343) true = box27654_9_gram60_right := by decide +kernel

private def box27654_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram60_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_9_gram61_run0 : Option (Grid 12) := box27654_9_gram61_run0Rows.map Grid.ofRows
private theorem box27654_9_gram61_run0_eq : (box27654_9_gram60_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_9_gram61_run0 := by decide +kernel

private theorem box27654_9_gram61_run : box27654_9_gram60_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_9_gram61_run0 :=
  box27654_9_gram61_run0_eq

def box27654_9_gram61 : Tree 12 := .close 1 0x7210
private theorem box27654_9_gram61_checked : box27654_9_gram61.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram60_left = true :=
  Tree.checkToFrom_close_eq box27654_9_gram61_run (by decide +kernel)

private def box27654_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram60_right.bind (run row27654Orientation.signs 1 0xb174))).map Grid.toRows)
private def box27654_9_gram62_run0 : Option (Grid 12) := box27654_9_gram62_run0Rows.map Grid.ofRows
private theorem box27654_9_gram62_run0_eq : (box27654_9_gram60_right.bind (run row27654Orientation.signs 1 0xb174)) = box27654_9_gram62_run0 := by decide +kernel

private theorem box27654_9_gram62_run : box27654_9_gram60_right.bind (run row27654Orientation.signs 1 0xb174) = box27654_9_gram62_run0 :=
  box27654_9_gram62_run0_eq

private def box27654_9_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram62_run0 0 0 0 7 (159972535426084) false).map Grid.toRows)
private def box27654_9_gram62_left : Option (Grid 12) := box27654_9_gram62_leftRows.map Grid.ofRows
private theorem box27654_9_gram62_left_eq : splitChild? row27654Orientation.signs box27654_9_gram62_run0 0 0 0 7 (159972535426084) false = box27654_9_gram62_left := by decide +kernel

private def box27654_9_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram62_run0 0 0 0 7 (159972535426084) true).map Grid.toRows)
private def box27654_9_gram62_right : Option (Grid 12) := box27654_9_gram62_rightRows.map Grid.ofRows
private theorem box27654_9_gram62_right_eq : splitChild? row27654Orientation.signs box27654_9_gram62_run0 0 0 0 7 (159972535426084) true = box27654_9_gram62_right := by decide +kernel

private theorem box27654_9_gram63_run : box27654_9_gram62_left.bind (run row27654Orientation.signs 0 0x0) = box27654_9_gram62_left :=
  run_from_zero row27654Orientation.signs 0 box27654_9_gram62_left

private def box27654_9_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram62_left 0 0 1 7 (-55672984451129) false).map Grid.toRows)
private def box27654_9_gram63_left : Option (Grid 12) := box27654_9_gram63_leftRows.map Grid.ofRows
private theorem box27654_9_gram63_left_eq : splitChild? row27654Orientation.signs box27654_9_gram62_left 0 0 1 7 (-55672984451129) false = box27654_9_gram63_left := by decide +kernel

private def box27654_9_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram62_left 0 0 1 7 (-55672984451129) true).map Grid.toRows)
private def box27654_9_gram63_right : Option (Grid 12) := box27654_9_gram63_rightRows.map Grid.ofRows
private theorem box27654_9_gram63_right_eq : splitChild? row27654Orientation.signs box27654_9_gram62_left 0 0 1 7 (-55672984451129) true = box27654_9_gram63_right := by decide +kernel

private theorem box27654_9_gram64_run : box27654_9_gram63_left.bind (run row27654Orientation.signs 0 0x0) = box27654_9_gram63_left :=
  run_from_zero row27654Orientation.signs 0 box27654_9_gram63_left

private def box27654_9_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram63_left 0 0 0 7 (138200331351879) false).map Grid.toRows)
private def box27654_9_gram64_left : Option (Grid 12) := box27654_9_gram64_leftRows.map Grid.ofRows
private theorem box27654_9_gram64_left_eq : splitChild? row27654Orientation.signs box27654_9_gram63_left 0 0 0 7 (138200331351879) false = box27654_9_gram64_left := by decide +kernel

private def box27654_9_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram63_left 0 0 0 7 (138200331351879) true).map Grid.toRows)
private def box27654_9_gram64_right : Option (Grid 12) := box27654_9_gram64_rightRows.map Grid.ofRows
private theorem box27654_9_gram64_right_eq : splitChild? row27654Orientation.signs box27654_9_gram63_left 0 0 0 7 (138200331351879) true = box27654_9_gram64_right := by decide +kernel

private theorem box27654_9_gram65_run : box27654_9_gram64_left.bind (run row27654Orientation.signs 0 0x0) = box27654_9_gram64_left :=
  run_from_zero row27654Orientation.signs 0 box27654_9_gram64_left

private def box27654_9_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram64_left 0 0 1 7 (-71850773245736) false).map Grid.toRows)
private def box27654_9_gram65_left : Option (Grid 12) := box27654_9_gram65_leftRows.map Grid.ofRows
private theorem box27654_9_gram65_left_eq : splitChild? row27654Orientation.signs box27654_9_gram64_left 0 0 1 7 (-71850773245736) false = box27654_9_gram65_left := by decide +kernel

private def box27654_9_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram64_left 0 0 1 7 (-71850773245736) true).map Grid.toRows)
private def box27654_9_gram65_right : Option (Grid 12) := box27654_9_gram65_rightRows.map Grid.ofRows
private theorem box27654_9_gram65_right_eq : splitChild? row27654Orientation.signs box27654_9_gram64_left 0 0 1 7 (-71850773245736) true = box27654_9_gram65_right := by decide +kernel

private def box27654_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram65_left.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_9_gram66_run0 : Option (Grid 12) := box27654_9_gram66_run0Rows.map Grid.ofRows
private theorem box27654_9_gram66_run0_eq : (box27654_9_gram65_left.bind (run row27654Orientation.signs 1 0x5471)) = box27654_9_gram66_run0 := by decide +kernel

private theorem box27654_9_gram66_run : box27654_9_gram65_left.bind (run row27654Orientation.signs 1 0x5471) = box27654_9_gram66_run0 :=
  box27654_9_gram66_run0_eq

private def box27654_9_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram66_run0 0 0 0 7 (127314229314777) false).map Grid.toRows)
private def box27654_9_gram66_left : Option (Grid 12) := box27654_9_gram66_leftRows.map Grid.ofRows
private theorem box27654_9_gram66_left_eq : splitChild? row27654Orientation.signs box27654_9_gram66_run0 0 0 0 7 (127314229314777) false = box27654_9_gram66_left := by decide +kernel

private def box27654_9_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram66_run0 0 0 0 7 (127314229314777) true).map Grid.toRows)
private def box27654_9_gram66_right : Option (Grid 12) := box27654_9_gram66_rightRows.map Grid.ofRows
private theorem box27654_9_gram66_right_eq : splitChild? row27654Orientation.signs box27654_9_gram66_run0 0 0 0 7 (127314229314777) true = box27654_9_gram66_right := by decide +kernel

private def box27654_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram66_left.bind (run row27654Orientation.signs 2 0x32707310))).map Grid.toRows)
private def box27654_9_gram67_run0 : Option (Grid 12) := box27654_9_gram67_run0Rows.map Grid.ofRows
private theorem box27654_9_gram67_run0_eq : (box27654_9_gram66_left.bind (run row27654Orientation.signs 2 0x32707310)) = box27654_9_gram67_run0 := by decide +kernel

private theorem box27654_9_gram67_run : box27654_9_gram66_left.bind (run row27654Orientation.signs 2 0x32707310) = box27654_9_gram67_run0 :=
  box27654_9_gram67_run0_eq

private def box27654_9_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram67_run0 0 0 1 7 (-79939667643040) false).map Grid.toRows)
private def box27654_9_gram67_left : Option (Grid 12) := box27654_9_gram67_leftRows.map Grid.ofRows
private theorem box27654_9_gram67_left_eq : splitChild? row27654Orientation.signs box27654_9_gram67_run0 0 0 1 7 (-79939667643040) false = box27654_9_gram67_left := by decide +kernel

private def box27654_9_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram67_run0 0 0 1 7 (-79939667643040) true).map Grid.toRows)
private def box27654_9_gram67_right : Option (Grid 12) := box27654_9_gram67_rightRows.map Grid.ofRows
private theorem box27654_9_gram67_right_eq : splitChild? row27654Orientation.signs box27654_9_gram67_run0 0 0 1 7 (-79939667643040) true = box27654_9_gram67_right := by decide +kernel

private def box27654_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram67_left.bind (run row27654Orientation.signs 21 0xa451a490a170a095a175a7b4a0b49053a451a490a470a1709540a09590535341435095405471b0715071))).map Grid.toRows)
private def box27654_9_gram68_run0 : Option (Grid 12) := box27654_9_gram68_run0Rows.map Grid.ofRows
private theorem box27654_9_gram68_run0_eq : (box27654_9_gram67_left.bind (run row27654Orientation.signs 21 0xa451a490a170a095a175a7b4a0b49053a451a490a470a1709540a09590535341435095405471b0715071)) = box27654_9_gram68_run0 := by decide +kernel

private theorem box27654_9_gram68_run : box27654_9_gram67_left.bind (run row27654Orientation.signs 21 0xa451a490a170a095a175a7b4a0b49053a451a490a470a1709540a09590535341435095405471b0715071) = box27654_9_gram68_run0 :=
  box27654_9_gram68_run0_eq

def box27654_9_gram68 : Tree 12 := .close 21 0xa451a490a170a095a175a7b4a0b49053a451a490a470a1709540a09590535341435095405471b0715071
private theorem box27654_9_gram68_checked : box27654_9_gram68.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram67_left = true :=
  Tree.checkToFrom_close_eq box27654_9_gram68_run (by decide +kernel)

private def box27654_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram67_right.bind (run row27654Orientation.signs 21 0x954090539540905395409053a052954090539540a2959253905395409053734143509540b17454715071))).map Grid.toRows)
private def box27654_9_gram69_run0 : Option (Grid 12) := box27654_9_gram69_run0Rows.map Grid.ofRows
private theorem box27654_9_gram69_run0_eq : (box27654_9_gram67_right.bind (run row27654Orientation.signs 21 0x954090539540905395409053a052954090539540a2959253905395409053734143509540b17454715071)) = box27654_9_gram69_run0 := by decide +kernel

private theorem box27654_9_gram69_run : box27654_9_gram67_right.bind (run row27654Orientation.signs 21 0x954090539540905395409053a052954090539540a2959253905395409053734143509540b17454715071) = box27654_9_gram69_run0 :=
  box27654_9_gram69_run0_eq

private def box27654_9_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram69_run0 0 0 0 7 (121871178296226) false).map Grid.toRows)
private def box27654_9_gram69_left : Option (Grid 12) := box27654_9_gram69_leftRows.map Grid.ofRows
private theorem box27654_9_gram69_left_eq : splitChild? row27654Orientation.signs box27654_9_gram69_run0 0 0 0 7 (121871178296226) false = box27654_9_gram69_left := by decide +kernel

private def box27654_9_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram69_run0 0 0 0 7 (121871178296226) true).map Grid.toRows)
private def box27654_9_gram69_right : Option (Grid 12) := box27654_9_gram69_rightRows.map Grid.ofRows
private theorem box27654_9_gram69_right_eq : splitChild? row27654Orientation.signs box27654_9_gram69_run0 0 0 0 7 (121871178296226) true = box27654_9_gram69_right := by decide +kernel

private def box27654_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram69_left.bind (run row27654Orientation.signs 12 0xb352b170b072a052b287a295925380728721327021707310))).map Grid.toRows)
private def box27654_9_gram70_run0 : Option (Grid 12) := box27654_9_gram70_run0Rows.map Grid.ofRows
private theorem box27654_9_gram70_run0_eq : (box27654_9_gram69_left.bind (run row27654Orientation.signs 12 0xb352b170b072a052b287a295925380728721327021707310)) = box27654_9_gram70_run0 := by decide +kernel

private theorem box27654_9_gram70_run : box27654_9_gram69_left.bind (run row27654Orientation.signs 12 0xb352b170b072a052b287a295925380728721327021707310) = box27654_9_gram70_run0 :=
  box27654_9_gram70_run0_eq

private def box27654_9_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram70_run0 0 0 1 7 (-75895220444388) false).map Grid.toRows)
private def box27654_9_gram70_left : Option (Grid 12) := box27654_9_gram70_leftRows.map Grid.ofRows
private theorem box27654_9_gram70_left_eq : splitChild? row27654Orientation.signs box27654_9_gram70_run0 0 0 1 7 (-75895220444388) false = box27654_9_gram70_left := by decide +kernel

private def box27654_9_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram70_run0 0 0 1 7 (-75895220444388) true).map Grid.toRows)
private def box27654_9_gram70_right : Option (Grid 12) := box27654_9_gram70_rightRows.map Grid.ofRows
private theorem box27654_9_gram70_right_eq : splitChild? row27654Orientation.signs box27654_9_gram70_run0 0 0 1 7 (-75895220444388) true = box27654_9_gram70_right := by decide +kernel

private def box27654_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram70_left.bind (run row27654Orientation.signs 32 0xb094b983b382984184b0b270b310b0a984b791a5a095b1758493b98390539852b352853287b15341b2703270b170a150b5409540b0a5a095905354714371b071507173417310))).map Grid.toRows)
private def box27654_9_gram71_run0 : Option (Grid 12) := box27654_9_gram71_run0Rows.map Grid.ofRows
private theorem box27654_9_gram71_run0_eq : (box27654_9_gram70_left.bind (run row27654Orientation.signs 32 0xb094b983b382984184b0b270b310b0a984b791a5a095b1758493b98390539852b352853287b15341b2703270b170a150b5409540b0a5a095905354714371b071507173417310)) = box27654_9_gram71_run0 := by decide +kernel

private def box27654_9_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram71_run0.bind (run row27654Orientation.signs 3 0xb094b983b382))).map Grid.toRows)
private def box27654_9_gram71_run32 : Option (Grid 12) := box27654_9_gram71_run32Rows.map Grid.ofRows
private theorem box27654_9_gram71_run32_eq : (box27654_9_gram71_run0.bind (run row27654Orientation.signs 3 0xb094b983b382)) = box27654_9_gram71_run32 := by decide +kernel

private theorem box27654_9_gram71_run : box27654_9_gram70_left.bind (run row27654Orientation.signs 35 0xb094b983b382984184b0b270b310b0a984b791a5a095b1758493b98390539852b352853287b15341b2703270b170a150b5409540b0a5a095905354714371b071507173417310) = box27654_9_gram71_run32 :=
  run_from_eq row27654Orientation.signs 32 3 0xb094b983b382984184b0b270b310b0a984b791a5a095b1758493b98390539852b352853287b15341b2703270b170a150b5409540b0a5a095905354714371b071507173417310 box27654_9_gram71_run0_eq (box27654_9_gram71_run32_eq)

def box27654_9_gram71 : Tree 12 := .close 35 0xb094b983b382984184b0b270b310b0a984b791a5a095b1758493b98390539852b352853287b15341b2703270b170a150b5409540b0a5a095905354714371b071507173417310
private theorem box27654_9_gram71_checked : box27654_9_gram71.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram70_left = true :=
  Tree.checkToFrom_close_eq box27654_9_gram71_run (by decide +kernel)

private def box27654_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram70_right.bind (run row27654Orientation.signs 32 0xa0b7b0a7a795a095a7b497a4b084849397839053b07280728052a7b187b1b2818571847143715071a751a45198419741734184b0a490b1704350a1509540b0a984b750b791a5a095b175a175a7b4a0b4b0a4b98390539852853287b1a451b321a490b2703270b170a150b5409540b0a9a0958493b9839253905398528532b0717341b3213270435092509540b287a475b174905354715071734187212170))).map Grid.toRows)
private def box27654_9_gram72_run0 : Option (Grid 12) := box27654_9_gram72_run0Rows.map Grid.ofRows
private theorem box27654_9_gram72_run0_eq : (box27654_9_gram70_right.bind (run row27654Orientation.signs 32 0xa0b7b0a7a795a095a7b497a4b084849397839053b07280728052a7b187b1b2818571847143715071a751a45198419741734184b0a490b1704350a1509540b0a984b750b791a5a095b175a175a7b4a0b4b0a4b98390539852853287b1a451b321a490b2703270b170a150b5409540b0a9a0958493b9839253905398528532b0717341b3213270435092509540b287a475b174905354715071734187212170)) = box27654_9_gram72_run0 := by decide +kernel

private def box27654_9_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram72_run0.bind (run row27654Orientation.signs 32 0xa0b7b0a7a795a095a7b497a4b084849397839053b07280728052a7b187b1b2818571847143715071a751a45198419741734184b0a490b1704350a1509540b0a984b750b791a5a095b175a175a7b4a0b4b0a4b98390539852853287b1a451))).map Grid.toRows)
private def box27654_9_gram72_run32 : Option (Grid 12) := box27654_9_gram72_run32Rows.map Grid.ofRows
private theorem box27654_9_gram72_run32_eq : (box27654_9_gram72_run0.bind (run row27654Orientation.signs 32 0xa0b7b0a7a795a095a7b497a4b084849397839053b07280728052a7b187b1b2818571847143715071a751a45198419741734184b0a490b1704350a1509540b0a984b750b791a5a095b175a175a7b4a0b4b0a4b98390539852853287b1a451)) = box27654_9_gram72_run32 := by decide +kernel

private def box27654_9_gram72_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram72_run32.bind (run row27654Orientation.signs 15 0xa0b7b0a7a795a095a7b497a4b084849397839053b07280728052a7b187b1))).map Grid.toRows)
private def box27654_9_gram72_run64 : Option (Grid 12) := box27654_9_gram72_run64Rows.map Grid.ofRows
private theorem box27654_9_gram72_run64_eq : (box27654_9_gram72_run32.bind (run row27654Orientation.signs 15 0xa0b7b0a7a795a095a7b497a4b084849397839053b07280728052a7b187b1)) = box27654_9_gram72_run64 := by decide +kernel

private theorem box27654_9_gram72_run : box27654_9_gram70_right.bind (run row27654Orientation.signs 79 0xa0b7b0a7a795a095a7b497a4b084849397839053b07280728052a7b187b1b2818571847143715071a751a45198419741734184b0a490b1704350a1509540b0a984b750b791a5a095b175a175a7b4a0b4b0a4b98390539852853287b1a451b321a490b2703270b170a150b5409540b0a9a0958493b9839253905398528532b0717341b3213270435092509540b287a475b174905354715071734187212170) = box27654_9_gram72_run64 :=
  run_from_eq row27654Orientation.signs 32 47 0xa0b7b0a7a795a095a7b497a4b084849397839053b07280728052a7b187b1b2818571847143715071a751a45198419741734184b0a490b1704350a1509540b0a984b750b791a5a095b175a175a7b4a0b4b0a4b98390539852853287b1a451b321a490b2703270b170a150b5409540b0a9a0958493b9839253905398528532b0717341b3213270435092509540b287a475b174905354715071734187212170 box27654_9_gram72_run0_eq (run_from_eq row27654Orientation.signs 32 15 0xa0b7b0a7a795a095a7b497a4b084849397839053b07280728052a7b187b1b2818571847143715071a751a45198419741734184b0a490b1704350a1509540b0a984b750b791a5a095b175a175a7b4a0b4b0a4b98390539852853287b1a451 box27654_9_gram72_run32_eq (box27654_9_gram72_run64_eq))

def box27654_9_gram72 : Tree 12 := .close 79 0xa0b7b0a7a795a095a7b497a4b084849397839053b07280728052a7b187b1b2818571847143715071a751a45198419741734184b0a490b1704350a1509540b0a984b750b791a5a095b175a175a7b4a0b4b0a4b98390539852853287b1a451b321a490b2703270b170a150b5409540b0a9a0958493b9839253905398528532b0717341b3213270435092509540b287a475b174905354715071734187212170
private theorem box27654_9_gram72_checked : box27654_9_gram72.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram70_right = true :=
  Tree.checkToFrom_close_eq box27654_9_gram72_run (by decide +kernel)

def box27654_9_gram70 : Tree 12 := .split 12 0xb352b170b072a052b287a295925380728721327021707310 1 7 (-75895220444388) box27654_9_gram71 box27654_9_gram72
private theorem box27654_9_gram70_checked : box27654_9_gram70.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram69_left = true :=
  Tree.checkToFrom_split_eq box27654_9_gram70_run box27654_9_gram70_left_eq box27654_9_gram70_right_eq box27654_9_gram71_checked box27654_9_gram72_checked

private def box27654_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram69_right.bind (run row27654Orientation.signs 32 0xb0a4b094a094b983b382a45198b0b270a150b940b310b0a9a095b175a175a7b4a0b4b9839053a451b321b9a0a490b270b170a450a150b5409540b0a5a0959053985285328032b07150713270217073207310))).map Grid.toRows)
private def box27654_9_gram73_run0 : Option (Grid 12) := box27654_9_gram73_run0Rows.map Grid.ofRows
private theorem box27654_9_gram73_run0_eq : (box27654_9_gram69_right.bind (run row27654Orientation.signs 32 0xb0a4b094a094b983b382a45198b0b270a150b940b310b0a9a095b175a175a7b4a0b4b9839053a451b321b9a0a490b270b170a450a150b5409540b0a5a0959053985285328032b07150713270217073207310)) = box27654_9_gram73_run0 := by decide +kernel

private def box27654_9_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram73_run0.bind (run row27654Orientation.signs 9 0xb0a4b094a094b983b382a45198b0b270a150))).map Grid.toRows)
private def box27654_9_gram73_run32 : Option (Grid 12) := box27654_9_gram73_run32Rows.map Grid.ofRows
private theorem box27654_9_gram73_run32_eq : (box27654_9_gram73_run0.bind (run row27654Orientation.signs 9 0xb0a4b094a094b983b382a45198b0b270a150)) = box27654_9_gram73_run32 := by decide +kernel

private theorem box27654_9_gram73_run : box27654_9_gram69_right.bind (run row27654Orientation.signs 41 0xb0a4b094a094b983b382a45198b0b270a150b940b310b0a9a095b175a175a7b4a0b4b9839053a451b321b9a0a490b270b170a450a150b5409540b0a5a0959053985285328032b07150713270217073207310) = box27654_9_gram73_run32 :=
  run_from_eq row27654Orientation.signs 32 9 0xb0a4b094a094b983b382a45198b0b270a150b940b310b0a9a095b175a175a7b4a0b4b9839053a451b321b9a0a490b270b170a450a150b5409540b0a5a0959053985285328032b07150713270217073207310 box27654_9_gram73_run0_eq (box27654_9_gram73_run32_eq)

def box27654_9_gram73 : Tree 12 := .close 41 0xb0a4b094a094b983b382a45198b0b270a150b940b310b0a9a095b175a175a7b4a0b4b9839053a451b321b9a0a490b270b170a450a150b5409540b0a5a0959053985285328032b07150713270217073207310
private theorem box27654_9_gram73_checked : box27654_9_gram73.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram69_right = true :=
  Tree.checkToFrom_close_eq box27654_9_gram73_run (by decide +kernel)

def box27654_9_gram69 : Tree 12 := .split 21 0x954090539540905395409053a052954090539540a2959253905395409053734143509540b17454715071 0 7 (121871178296226) box27654_9_gram70 box27654_9_gram73
private theorem box27654_9_gram69_checked : box27654_9_gram69.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram67_right = true :=
  Tree.checkToFrom_split_eq box27654_9_gram69_run box27654_9_gram69_left_eq box27654_9_gram69_right_eq box27654_9_gram70_checked box27654_9_gram73_checked

def box27654_9_gram67 : Tree 12 := .split 2 0x32707310 1 7 (-79939667643040) box27654_9_gram68 box27654_9_gram69
private theorem box27654_9_gram67_checked : box27654_9_gram67.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram66_left = true :=
  Tree.checkToFrom_split_eq box27654_9_gram67_run box27654_9_gram67_left_eq box27654_9_gram67_right_eq box27654_9_gram68_checked box27654_9_gram69_checked

private def box27654_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram66_right.bind (run row27654Orientation.signs 32 0xb983b382b2703250b9409840b310b0a940a950b7a095a475b175a7b4a0b4b0a48493b9839053b3829852b352a751a451b54184b0b9a0a490a470b270b170a1709540b0a5a095a0b4925390538532843280324371a45143503250b540954042b7b287b074a152507121707310))).map Grid.toRows)
private def box27654_9_gram74_run0 : Option (Grid 12) := box27654_9_gram74_run0Rows.map Grid.ofRows
private theorem box27654_9_gram74_run0_eq : (box27654_9_gram66_right.bind (run row27654Orientation.signs 32 0xb983b382b2703250b9409840b310b0a940a950b7a095a475b175a7b4a0b4b0a48493b9839053b3829852b352a751a451b54184b0b9a0a490a470b270b170a1709540b0a5a095a0b4925390538532843280324371a45143503250b540954042b7b287b074a152507121707310)) = box27654_9_gram74_run0 := by decide +kernel

private def box27654_9_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram74_run0.bind (run row27654Orientation.signs 22 0xb983b382b2703250b9409840b310b0a940a950b7a095a475b175a7b4a0b4b0a48493b9839053b3829852b352))).map Grid.toRows)
private def box27654_9_gram74_run32 : Option (Grid 12) := box27654_9_gram74_run32Rows.map Grid.ofRows
private theorem box27654_9_gram74_run32_eq : (box27654_9_gram74_run0.bind (run row27654Orientation.signs 22 0xb983b382b2703250b9409840b310b0a940a950b7a095a475b175a7b4a0b4b0a48493b9839053b3829852b352)) = box27654_9_gram74_run32 := by decide +kernel

private theorem box27654_9_gram74_run : box27654_9_gram66_right.bind (run row27654Orientation.signs 54 0xb983b382b2703250b9409840b310b0a940a950b7a095a475b175a7b4a0b4b0a48493b9839053b3829852b352a751a451b54184b0b9a0a490a470b270b170a1709540b0a5a095a0b4925390538532843280324371a45143503250b540954042b7b287b074a152507121707310) = box27654_9_gram74_run32 :=
  run_from_eq row27654Orientation.signs 32 22 0xb983b382b2703250b9409840b310b0a940a950b7a095a475b175a7b4a0b4b0a48493b9839053b3829852b352a751a451b54184b0b9a0a490a470b270b170a1709540b0a5a095a0b4925390538532843280324371a45143503250b540954042b7b287b074a152507121707310 box27654_9_gram74_run0_eq (box27654_9_gram74_run32_eq)

def box27654_9_gram74 : Tree 12 := .close 54 0xb983b382b2703250b9409840b310b0a940a950b7a095a475b175a7b4a0b4b0a48493b9839053b3829852b352a751a451b54184b0b9a0a490a470b270b170a1709540b0a5a095a0b4925390538532843280324371a45143503250b540954042b7b287b074a152507121707310
private theorem box27654_9_gram74_checked : box27654_9_gram74.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram66_right = true :=
  Tree.checkToFrom_close_eq box27654_9_gram74_run (by decide +kernel)

def box27654_9_gram66 : Tree 12 := .split 1 0x5471 0 7 (127314229314777) box27654_9_gram67 box27654_9_gram74
private theorem box27654_9_gram66_checked : box27654_9_gram66.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram65_left = true :=
  Tree.checkToFrom_split_eq box27654_9_gram66_run box27654_9_gram66_left_eq box27654_9_gram66_right_eq box27654_9_gram67_checked box27654_9_gram74_checked

private def box27654_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram65_right.bind (run row27654Orientation.signs 7 0x7154a47554715071b17471545471))).map Grid.toRows)
private def box27654_9_gram75_run0 : Option (Grid 12) := box27654_9_gram75_run0Rows.map Grid.ofRows
private theorem box27654_9_gram75_run0_eq : (box27654_9_gram65_right.bind (run row27654Orientation.signs 7 0x7154a47554715071b17471545471)) = box27654_9_gram75_run0 := by decide +kernel

private theorem box27654_9_gram75_run : box27654_9_gram65_right.bind (run row27654Orientation.signs 7 0x7154a47554715071b17471545471) = box27654_9_gram75_run0 :=
  box27654_9_gram75_run0_eq

private def box27654_9_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram75_run0 0 0 0 7 (127314229314777) false).map Grid.toRows)
private def box27654_9_gram75_left : Option (Grid 12) := box27654_9_gram75_leftRows.map Grid.ofRows
private theorem box27654_9_gram75_left_eq : splitChild? row27654Orientation.signs box27654_9_gram75_run0 0 0 0 7 (127314229314777) false = box27654_9_gram75_left := by decide +kernel

private def box27654_9_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram75_run0 0 0 0 7 (127314229314777) true).map Grid.toRows)
private def box27654_9_gram75_right : Option (Grid 12) := box27654_9_gram75_rightRows.map Grid.ofRows
private theorem box27654_9_gram75_right_eq : splitChild? row27654Orientation.signs box27654_9_gram75_run0 0 0 0 7 (127314229314777) true = box27654_9_gram75_right := by decide +kernel

private def box27654_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram75_left.bind (run row27654Orientation.signs 5 0x71545471715480725471))).map Grid.toRows)
private def box27654_9_gram76_run0 : Option (Grid 12) := box27654_9_gram76_run0Rows.map Grid.ofRows
private theorem box27654_9_gram76_run0_eq : (box27654_9_gram75_left.bind (run row27654Orientation.signs 5 0x71545471715480725471)) = box27654_9_gram76_run0 := by decide +kernel

private theorem box27654_9_gram76_run : box27654_9_gram75_left.bind (run row27654Orientation.signs 5 0x71545471715480725471) = box27654_9_gram76_run0 :=
  box27654_9_gram76_run0_eq

private def box27654_9_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram76_run0 0 0 1 7 (-64598974162784) false).map Grid.toRows)
private def box27654_9_gram76_left : Option (Grid 12) := box27654_9_gram76_leftRows.map Grid.ofRows
private theorem box27654_9_gram76_left_eq : splitChild? row27654Orientation.signs box27654_9_gram76_run0 0 0 1 7 (-64598974162784) false = box27654_9_gram76_left := by decide +kernel

private def box27654_9_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram76_run0 0 0 1 7 (-64598974162784) true).map Grid.toRows)
private def box27654_9_gram76_right : Option (Grid 12) := box27654_9_gram76_rightRows.map Grid.ofRows
private theorem box27654_9_gram76_right_eq : splitChild? row27654Orientation.signs box27654_9_gram76_run0 0 0 1 7 (-64598974162784) true = box27654_9_gram76_right := by decide +kernel

private def box27654_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram76_left.bind (run row27654Orientation.signs 15 0x95409053a0529540a2959253905395409053325095405471507132707310))).map Grid.toRows)
private def box27654_9_gram77_run0 : Option (Grid 12) := box27654_9_gram77_run0Rows.map Grid.ofRows
private theorem box27654_9_gram77_run0_eq : (box27654_9_gram76_left.bind (run row27654Orientation.signs 15 0x95409053a0529540a2959253905395409053325095405471507132707310)) = box27654_9_gram77_run0 := by decide +kernel

private theorem box27654_9_gram77_run : box27654_9_gram76_left.bind (run row27654Orientation.signs 15 0x95409053a0529540a2959253905395409053325095405471507132707310) = box27654_9_gram77_run0 :=
  box27654_9_gram77_run0_eq

private def box27654_9_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram77_run0 0 0 0 7 (121871178296226) false).map Grid.toRows)
private def box27654_9_gram77_left : Option (Grid 12) := box27654_9_gram77_leftRows.map Grid.ofRows
private theorem box27654_9_gram77_left_eq : splitChild? row27654Orientation.signs box27654_9_gram77_run0 0 0 0 7 (121871178296226) false = box27654_9_gram77_left := by decide +kernel

private def box27654_9_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram77_run0 0 0 0 7 (121871178296226) true).map Grid.toRows)
private def box27654_9_gram77_right : Option (Grid 12) := box27654_9_gram77_rightRows.map Grid.ofRows
private theorem box27654_9_gram77_right_eq : splitChild? row27654Orientation.signs box27654_9_gram77_run0 0 0 0 7 (121871178296226) true = box27654_9_gram77_right := by decide +kernel

private theorem box27654_9_gram78_run : box27654_9_gram77_left.bind (run row27654Orientation.signs 0 0x0) = box27654_9_gram77_left :=
  run_from_zero row27654Orientation.signs 0 box27654_9_gram77_left

private def box27654_9_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram77_left 0 0 1 7 (-68224873704260) false).map Grid.toRows)
private def box27654_9_gram78_left : Option (Grid 12) := box27654_9_gram78_leftRows.map Grid.ofRows
private theorem box27654_9_gram78_left_eq : splitChild? row27654Orientation.signs box27654_9_gram77_left 0 0 1 7 (-68224873704260) false = box27654_9_gram78_left := by decide +kernel

private def box27654_9_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram77_left 0 0 1 7 (-68224873704260) true).map Grid.toRows)
private def box27654_9_gram78_right : Option (Grid 12) := box27654_9_gram78_rightRows.map Grid.ofRows
private theorem box27654_9_gram78_right_eq : splitChild? row27654Orientation.signs box27654_9_gram77_left 0 0 1 7 (-68224873704260) true = box27654_9_gram78_right := by decide +kernel

private def box27654_9_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram78_left.bind (run row27654Orientation.signs 32 0xb09898a7b0a7b9a5a795a095a975a8758075a7b497a48593b983a87185715071a751a451974198b0a490a150b94097409540b0a950b791a5a095a175a7b4a0b4b0a4b9839053985287b1a451b32187b0b9a0a490b270b170a150b5409540b0a5a09592539053b5a285323250954090535471b07150712170))).map Grid.toRows)
private def box27654_9_gram79_run0 : Option (Grid 12) := box27654_9_gram79_run0Rows.map Grid.ofRows
private theorem box27654_9_gram79_run0_eq : (box27654_9_gram78_left.bind (run row27654Orientation.signs 32 0xb09898a7b0a7b9a5a795a095a975a8758075a7b497a48593b983a87185715071a751a451974198b0a490a150b94097409540b0a950b791a5a095a175a7b4a0b4b0a4b9839053985287b1a451b32187b0b9a0a490b270b170a150b5409540b0a5a09592539053b5a285323250954090535471b07150712170)) = box27654_9_gram79_run0 := by decide +kernel

private def box27654_9_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram79_run0.bind (run row27654Orientation.signs 28 0xb09898a7b0a7b9a5a795a095a975a8758075a7b497a48593b983a87185715071a751a451974198b0a490a150b94097409540b0a950b791a5))).map Grid.toRows)
private def box27654_9_gram79_run32 : Option (Grid 12) := box27654_9_gram79_run32Rows.map Grid.ofRows
private theorem box27654_9_gram79_run32_eq : (box27654_9_gram79_run0.bind (run row27654Orientation.signs 28 0xb09898a7b0a7b9a5a795a095a975a8758075a7b497a48593b983a87185715071a751a451974198b0a490a150b94097409540b0a950b791a5)) = box27654_9_gram79_run32 := by decide +kernel

private theorem box27654_9_gram79_run : box27654_9_gram78_left.bind (run row27654Orientation.signs 60 0xb09898a7b0a7b9a5a795a095a975a8758075a7b497a48593b983a87185715071a751a451974198b0a490a150b94097409540b0a950b791a5a095a175a7b4a0b4b0a4b9839053985287b1a451b32187b0b9a0a490b270b170a150b5409540b0a5a09592539053b5a285323250954090535471b07150712170) = box27654_9_gram79_run32 :=
  run_from_eq row27654Orientation.signs 32 28 0xb09898a7b0a7b9a5a795a095a975a8758075a7b497a48593b983a87185715071a751a451974198b0a490a150b94097409540b0a950b791a5a095a175a7b4a0b4b0a4b9839053985287b1a451b32187b0b9a0a490b270b170a150b5409540b0a5a09592539053b5a285323250954090535471b07150712170 box27654_9_gram79_run0_eq (box27654_9_gram79_run32_eq)

def box27654_9_gram79 : Tree 12 := .close 60 0xb09898a7b0a7b9a5a795a095a975a8758075a7b497a48593b983a87185715071a751a451974198b0a490a150b94097409540b0a950b791a5a095a175a7b4a0b4b0a4b9839053985287b1a451b32187b0b9a0a490b270b170a150b5409540b0a5a09592539053b5a285323250954090535471b07150712170
private theorem box27654_9_gram79_checked : box27654_9_gram79.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram78_left = true :=
  Tree.checkToFrom_close_eq box27654_9_gram79_run (by decide +kernel)

private def box27654_9_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram78_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_9_gram80_run0 : Option (Grid 12) := box27654_9_gram80_run0Rows.map Grid.ofRows
private theorem box27654_9_gram80_run0_eq : (box27654_9_gram78_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_9_gram80_run0 := by decide +kernel

private theorem box27654_9_gram80_run : box27654_9_gram78_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_9_gram80_run0 :=
  box27654_9_gram80_run0_eq

def box27654_9_gram80 : Tree 12 := .close 1 0x5471
private theorem box27654_9_gram80_checked : box27654_9_gram80.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram78_right = true :=
  Tree.checkToFrom_close_eq box27654_9_gram80_run (by decide +kernel)

def box27654_9_gram78 : Tree 12 := .split 0 0x0 1 7 (-68224873704260) box27654_9_gram79 box27654_9_gram80
private theorem box27654_9_gram78_checked : box27654_9_gram78.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram77_left = true :=
  Tree.checkToFrom_split_eq box27654_9_gram78_run box27654_9_gram78_left_eq box27654_9_gram78_right_eq box27654_9_gram79_checked box27654_9_gram80_checked

private def box27654_9_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram77_right.bind (run row27654Orientation.signs 32 0x90a5a0b490b4b0a4b094b983b382a45198b0a490b2703250a150b9409540b930b310b0a950b7b0a5a095a175a7b4a0b4b98390539852a451b321a490b270b1709250a150b5409540b0a5a09590538532b07150713270217073207310))).map Grid.toRows)
private def box27654_9_gram81_run0 : Option (Grid 12) := box27654_9_gram81_run0Rows.map Grid.ofRows
private theorem box27654_9_gram81_run0_eq : (box27654_9_gram77_right.bind (run row27654Orientation.signs 32 0x90a5a0b490b4b0a4b094b983b382a45198b0a490b2703250a150b9409540b930b310b0a950b7b0a5a095a175a7b4a0b4b98390539852a451b321a490b270b1709250a150b5409540b0a5a09590538532b07150713270217073207310)) = box27654_9_gram81_run0 := by decide +kernel

private def box27654_9_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram81_run0.bind (run row27654Orientation.signs 14 0x90a5a0b490b4b0a4b094b983b382a45198b0a490b2703250a150b940))).map Grid.toRows)
private def box27654_9_gram81_run32 : Option (Grid 12) := box27654_9_gram81_run32Rows.map Grid.ofRows
private theorem box27654_9_gram81_run32_eq : (box27654_9_gram81_run0.bind (run row27654Orientation.signs 14 0x90a5a0b490b4b0a4b094b983b382a45198b0a490b2703250a150b940)) = box27654_9_gram81_run32 := by decide +kernel

private theorem box27654_9_gram81_run : box27654_9_gram77_right.bind (run row27654Orientation.signs 46 0x90a5a0b490b4b0a4b094b983b382a45198b0a490b2703250a150b9409540b930b310b0a950b7b0a5a095a175a7b4a0b4b98390539852a451b321a490b270b1709250a150b5409540b0a5a09590538532b07150713270217073207310) = box27654_9_gram81_run32 :=
  run_from_eq row27654Orientation.signs 32 14 0x90a5a0b490b4b0a4b094b983b382a45198b0a490b2703250a150b9409540b930b310b0a950b7b0a5a095a175a7b4a0b4b98390539852a451b321a490b270b1709250a150b5409540b0a5a09590538532b07150713270217073207310 box27654_9_gram81_run0_eq (box27654_9_gram81_run32_eq)

def box27654_9_gram81 : Tree 12 := .close 46 0x90a5a0b490b4b0a4b094b983b382a45198b0a490b2703250a150b9409540b930b310b0a950b7b0a5a095a175a7b4a0b4b98390539852a451b321a490b270b1709250a150b5409540b0a5a09590538532b07150713270217073207310
private theorem box27654_9_gram81_checked : box27654_9_gram81.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram77_right = true :=
  Tree.checkToFrom_close_eq box27654_9_gram81_run (by decide +kernel)

def box27654_9_gram77 : Tree 12 := .split 15 0x95409053a0529540a2959253905395409053325095405471507132707310 0 7 (121871178296226) box27654_9_gram78 box27654_9_gram81
private theorem box27654_9_gram77_checked : box27654_9_gram77.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram76_left = true :=
  Tree.checkToFrom_split_eq box27654_9_gram77_run box27654_9_gram77_left_eq box27654_9_gram77_right_eq box27654_9_gram78_checked box27654_9_gram81_checked

private def box27654_9_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram76_right.bind (run row27654Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27654_9_gram82_run0 : Option (Grid 12) := box27654_9_gram82_run0Rows.map Grid.ofRows
private theorem box27654_9_gram82_run0_eq : (box27654_9_gram76_right.bind (run row27654Orientation.signs 1 0x7541)) = box27654_9_gram82_run0 := by decide +kernel

private theorem box27654_9_gram82_run : box27654_9_gram76_right.bind (run row27654Orientation.signs 1 0x7541) = box27654_9_gram82_run0 :=
  box27654_9_gram82_run0_eq

def box27654_9_gram82 : Tree 12 := .close 1 0x7541
private theorem box27654_9_gram82_checked : box27654_9_gram82.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram76_right = true :=
  Tree.checkToFrom_close_eq box27654_9_gram82_run (by decide +kernel)

def box27654_9_gram76 : Tree 12 := .split 5 0x71545471715480725471 1 7 (-64598974162784) box27654_9_gram77 box27654_9_gram82
private theorem box27654_9_gram76_checked : box27654_9_gram76.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram75_left = true :=
  Tree.checkToFrom_split_eq box27654_9_gram76_run box27654_9_gram76_left_eq box27654_9_gram76_right_eq box27654_9_gram77_checked box27654_9_gram82_checked

private def box27654_9_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram75_right.bind (run row27654Orientation.signs 32 0xb097b9a597a590a5a7b4a0b4b0a4b094b9839053b382a45198b0a490b2703250a150b940a7409540b31095bab0a950a9a095a475a175a7b4a0b4b98390539852b35285328032b281a451b9a0a790a490b270b1703250a1509740b5409540b0a5a09592539053b5a2a0529540a29592539053507132509540a0b4b07471549053547150713270217095407320))).map Grid.toRows)
private def box27654_9_gram83_run0 : Option (Grid 12) := box27654_9_gram83_run0Rows.map Grid.ofRows
private theorem box27654_9_gram83_run0_eq : (box27654_9_gram75_right.bind (run row27654Orientation.signs 32 0xb097b9a597a590a5a7b4a0b4b0a4b094b9839053b382a45198b0a490b2703250a150b940a7409540b31095bab0a950a9a095a475a175a7b4a0b4b98390539852b35285328032b281a451b9a0a790a490b270b1703250a1509740b5409540b0a5a09592539053b5a2a0529540a29592539053507132509540a0b4b07471549053547150713270217095407320)) = box27654_9_gram83_run0 := by decide +kernel

private def box27654_9_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram83_run0.bind (run row27654Orientation.signs 32 0xb097b9a597a590a5a7b4a0b4b0a4b094b9839053b382a45198b0a490b2703250a150b940a7409540b31095bab0a950a9a095a475a175a7b4a0b4b98390539852b35285328032b281a451b9a0))).map Grid.toRows)
private def box27654_9_gram83_run32 : Option (Grid 12) := box27654_9_gram83_run32Rows.map Grid.ofRows
private theorem box27654_9_gram83_run32_eq : (box27654_9_gram83_run0.bind (run row27654Orientation.signs 32 0xb097b9a597a590a5a7b4a0b4b0a4b094b9839053b382a45198b0a490b2703250a150b940a7409540b31095bab0a950a9a095a475a175a7b4a0b4b98390539852b35285328032b281a451b9a0)) = box27654_9_gram83_run32 := by decide +kernel

private def box27654_9_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram83_run32.bind (run row27654Orientation.signs 6 0xb097b9a597a590a5a7b4a0b4))).map Grid.toRows)
private def box27654_9_gram83_run64 : Option (Grid 12) := box27654_9_gram83_run64Rows.map Grid.ofRows
private theorem box27654_9_gram83_run64_eq : (box27654_9_gram83_run32.bind (run row27654Orientation.signs 6 0xb097b9a597a590a5a7b4a0b4)) = box27654_9_gram83_run64 := by decide +kernel

private theorem box27654_9_gram83_run : box27654_9_gram75_right.bind (run row27654Orientation.signs 70 0xb097b9a597a590a5a7b4a0b4b0a4b094b9839053b382a45198b0a490b2703250a150b940a7409540b31095bab0a950a9a095a475a175a7b4a0b4b98390539852b35285328032b281a451b9a0a790a490b270b1703250a1509740b5409540b0a5a09592539053b5a2a0529540a29592539053507132509540a0b4b07471549053547150713270217095407320) = box27654_9_gram83_run64 :=
  run_from_eq row27654Orientation.signs 32 38 0xb097b9a597a590a5a7b4a0b4b0a4b094b9839053b382a45198b0a490b2703250a150b940a7409540b31095bab0a950a9a095a475a175a7b4a0b4b98390539852b35285328032b281a451b9a0a790a490b270b1703250a1509740b5409540b0a5a09592539053b5a2a0529540a29592539053507132509540a0b4b07471549053547150713270217095407320 box27654_9_gram83_run0_eq (run_from_eq row27654Orientation.signs 32 6 0xb097b9a597a590a5a7b4a0b4b0a4b094b9839053b382a45198b0a490b2703250a150b940a7409540b31095bab0a950a9a095a475a175a7b4a0b4b98390539852b35285328032b281a451b9a0 box27654_9_gram83_run32_eq (box27654_9_gram83_run64_eq))

def box27654_9_gram83 : Tree 12 := .close 70 0xb097b9a597a590a5a7b4a0b4b0a4b094b9839053b382a45198b0a490b2703250a150b940a7409540b31095bab0a950a9a095a475a175a7b4a0b4b98390539852b35285328032b281a451b9a0a790a490b270b1703250a1509740b5409540b0a5a09592539053b5a2a0529540a29592539053507132509540a0b4b07471549053547150713270217095407320
private theorem box27654_9_gram83_checked : box27654_9_gram83.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram75_right = true :=
  Tree.checkToFrom_close_eq box27654_9_gram83_run (by decide +kernel)

def box27654_9_gram75 : Tree 12 := .split 7 0x7154a47554715071b17471545471 0 7 (127314229314777) box27654_9_gram76 box27654_9_gram83
private theorem box27654_9_gram75_checked : box27654_9_gram75.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram65_right = true :=
  Tree.checkToFrom_split_eq box27654_9_gram75_run box27654_9_gram75_left_eq box27654_9_gram75_right_eq box27654_9_gram76_checked box27654_9_gram83_checked

def box27654_9_gram65 : Tree 12 := .split 0 0x0 1 7 (-71850773245736) box27654_9_gram66 box27654_9_gram75
private theorem box27654_9_gram65_checked : box27654_9_gram65.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram64_left = true :=
  Tree.checkToFrom_split_eq box27654_9_gram65_run box27654_9_gram65_left_eq box27654_9_gram65_right_eq box27654_9_gram66_checked box27654_9_gram75_checked

private def box27654_9_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram64_right.bind (run row27654Orientation.signs 9 0x954097409053b5409540a0b4b07450715470))).map Grid.toRows)
private def box27654_9_gram84_run0 : Option (Grid 12) := box27654_9_gram84_run0Rows.map Grid.ofRows
private theorem box27654_9_gram84_run0_eq : (box27654_9_gram64_right.bind (run row27654Orientation.signs 9 0x954097409053b5409540a0b4b07450715470)) = box27654_9_gram84_run0 := by decide +kernel

private theorem box27654_9_gram84_run : box27654_9_gram64_right.bind (run row27654Orientation.signs 9 0x954097409053b5409540a0b4b07450715470) = box27654_9_gram84_run0 :=
  box27654_9_gram84_run0_eq

private def box27654_9_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram84_run0 0 0 1 7 (-71850773245736) false).map Grid.toRows)
private def box27654_9_gram84_left : Option (Grid 12) := box27654_9_gram84_leftRows.map Grid.ofRows
private theorem box27654_9_gram84_left_eq : splitChild? row27654Orientation.signs box27654_9_gram84_run0 0 0 1 7 (-71850773245736) false = box27654_9_gram84_left := by decide +kernel

private def box27654_9_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram84_run0 0 0 1 7 (-71850773245736) true).map Grid.toRows)
private def box27654_9_gram84_right : Option (Grid 12) := box27654_9_gram84_rightRows.map Grid.ofRows
private theorem box27654_9_gram84_right_eq : splitChild? row27654Orientation.signs box27654_9_gram84_run0 0 0 1 7 (-71850773245736) true = box27654_9_gram84_right := by decide +kernel

private def box27654_9_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram84_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_9_gram85_run0 : Option (Grid 12) := box27654_9_gram85_run0Rows.map Grid.ofRows
private theorem box27654_9_gram85_run0_eq : (box27654_9_gram84_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_9_gram85_run0 := by decide +kernel

private theorem box27654_9_gram85_run : box27654_9_gram84_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_9_gram85_run0 :=
  box27654_9_gram85_run0_eq

def box27654_9_gram85 : Tree 12 := .close 1 0x7210
private theorem box27654_9_gram85_checked : box27654_9_gram85.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram84_left = true :=
  Tree.checkToFrom_close_eq box27654_9_gram85_run (by decide +kernel)

private def box27654_9_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram84_right.bind (run row27654Orientation.signs 19 0x74a5a795a475a7b4a751a451a4909750a450a150954040b7b0a5a09595747154905354715071))).map Grid.toRows)
private def box27654_9_gram86_run0 : Option (Grid 12) := box27654_9_gram86_run0Rows.map Grid.ofRows
private theorem box27654_9_gram86_run0_eq : (box27654_9_gram84_right.bind (run row27654Orientation.signs 19 0x74a5a795a475a7b4a751a451a4909750a450a150954040b7b0a5a09595747154905354715071)) = box27654_9_gram86_run0 := by decide +kernel

private theorem box27654_9_gram86_run : box27654_9_gram84_right.bind (run row27654Orientation.signs 19 0x74a5a795a475a7b4a751a451a4909750a450a150954040b7b0a5a09595747154905354715071) = box27654_9_gram86_run0 :=
  box27654_9_gram86_run0_eq

def box27654_9_gram86 : Tree 12 := .close 19 0x74a5a795a475a7b4a751a451a4909750a450a150954040b7b0a5a09595747154905354715071
private theorem box27654_9_gram86_checked : box27654_9_gram86.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram84_right = true :=
  Tree.checkToFrom_close_eq box27654_9_gram86_run (by decide +kernel)

def box27654_9_gram84 : Tree 12 := .split 9 0x954097409053b5409540a0b4b07450715470 1 7 (-71850773245736) box27654_9_gram85 box27654_9_gram86
private theorem box27654_9_gram84_checked : box27654_9_gram84.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram64_right = true :=
  Tree.checkToFrom_split_eq box27654_9_gram84_run box27654_9_gram84_left_eq box27654_9_gram84_right_eq box27654_9_gram85_checked box27654_9_gram86_checked

def box27654_9_gram64 : Tree 12 := .split 0 0x0 0 7 (138200331351879) box27654_9_gram65 box27654_9_gram84
private theorem box27654_9_gram64_checked : box27654_9_gram64.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram63_left = true :=
  Tree.checkToFrom_split_eq box27654_9_gram64_run box27654_9_gram64_left_eq box27654_9_gram64_right_eq box27654_9_gram65_checked box27654_9_gram84_checked

private def box27654_9_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram63_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_9_gram87_run0 : Option (Grid 12) := box27654_9_gram87_run0Rows.map Grid.ofRows
private theorem box27654_9_gram87_run0_eq : (box27654_9_gram63_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_9_gram87_run0 := by decide +kernel

private theorem box27654_9_gram87_run : box27654_9_gram63_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_9_gram87_run0 :=
  box27654_9_gram87_run0_eq

def box27654_9_gram87 : Tree 12 := .close 1 0x5471
private theorem box27654_9_gram87_checked : box27654_9_gram87.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram63_right = true :=
  Tree.checkToFrom_close_eq box27654_9_gram87_run (by decide +kernel)

def box27654_9_gram63 : Tree 12 := .split 0 0x0 1 7 (-55672984451129) box27654_9_gram64 box27654_9_gram87
private theorem box27654_9_gram63_checked : box27654_9_gram63.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram62_left = true :=
  Tree.checkToFrom_split_eq box27654_9_gram63_run box27654_9_gram63_left_eq box27654_9_gram63_right_eq box27654_9_gram64_checked box27654_9_gram87_checked

private def box27654_9_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram62_right.bind (run row27654Orientation.signs 1 0x5470))).map Grid.toRows)
private def box27654_9_gram88_run0 : Option (Grid 12) := box27654_9_gram88_run0Rows.map Grid.ofRows
private theorem box27654_9_gram88_run0_eq : (box27654_9_gram62_right.bind (run row27654Orientation.signs 1 0x5470)) = box27654_9_gram88_run0 := by decide +kernel

private theorem box27654_9_gram88_run : box27654_9_gram62_right.bind (run row27654Orientation.signs 1 0x5470) = box27654_9_gram88_run0 :=
  box27654_9_gram88_run0_eq

def box27654_9_gram88 : Tree 12 := .close 1 0x5470
private theorem box27654_9_gram88_checked : box27654_9_gram88.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram62_right = true :=
  Tree.checkToFrom_close_eq box27654_9_gram88_run (by decide +kernel)

def box27654_9_gram62 : Tree 12 := .split 1 0xb174 0 7 (159972535426084) box27654_9_gram63 box27654_9_gram88
private theorem box27654_9_gram62_checked : box27654_9_gram62.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram60_right = true :=
  Tree.checkToFrom_split_eq box27654_9_gram62_run box27654_9_gram62_left_eq box27654_9_gram62_right_eq box27654_9_gram63_checked box27654_9_gram88_checked

def box27654_9_gram60 : Tree 12 := .split 2 0xa4515470 1 7 (-88028562040343) box27654_9_gram61 box27654_9_gram62
theorem box27654_9_gram60_checked : box27654_9_gram60.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27654_9_gram60_run box27654_9_gram60_left_eq box27654_9_gram60_right_eq box27654_9_gram61_checked box27654_9_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

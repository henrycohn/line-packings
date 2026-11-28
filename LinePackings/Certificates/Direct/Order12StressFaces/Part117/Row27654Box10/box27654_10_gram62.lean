module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box10.Bounds

/-! # Gram checks for row 27654 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27654_10_gram62_run : box27654_10_gram0_right.bind (run row27654Orientation.signs 0 0x0) = box27654_10_gram0_right :=
  run_from_zero row27654Orientation.signs 0 box27654_10_gram0_right

private def box27654_10_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram0_right 0 0 1 7 (-87733014012904) false).map Grid.toRows)
private def box27654_10_gram62_left : Option (Grid 12) := box27654_10_gram62_leftRows.map Grid.ofRows
private theorem box27654_10_gram62_left_eq : splitChild? row27654Orientation.signs box27654_10_gram0_right 0 0 1 7 (-87733014012904) false = box27654_10_gram62_left := by decide +kernel

private def box27654_10_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram0_right 0 0 1 7 (-87733014012904) true).map Grid.toRows)
private def box27654_10_gram62_right : Option (Grid 12) := box27654_10_gram62_rightRows.map Grid.ofRows
private theorem box27654_10_gram62_right_eq : splitChild? row27654Orientation.signs box27654_10_gram0_right 0 0 1 7 (-87733014012904) true = box27654_10_gram62_right := by decide +kernel

private def box27654_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram62_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_10_gram63_run0 : Option (Grid 12) := box27654_10_gram63_run0Rows.map Grid.ofRows
private theorem box27654_10_gram63_run0_eq : (box27654_10_gram62_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_10_gram63_run0 := by decide +kernel

private theorem box27654_10_gram63_run : box27654_10_gram62_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_10_gram63_run0 :=
  box27654_10_gram63_run0_eq

def box27654_10_gram63 : Tree 12 := .close 1 0x7210
private theorem box27654_10_gram63_checked : box27654_10_gram63.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram62_left = true :=
  Tree.checkToFrom_close_eq box27654_10_gram63_run (by decide +kernel)

private def box27654_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram62_right.bind (run row27654Orientation.signs 2 0xb1745471))).map Grid.toRows)
private def box27654_10_gram64_run0 : Option (Grid 12) := box27654_10_gram64_run0Rows.map Grid.ofRows
private theorem box27654_10_gram64_run0_eq : (box27654_10_gram62_right.bind (run row27654Orientation.signs 2 0xb1745471)) = box27654_10_gram64_run0 := by decide +kernel

private theorem box27654_10_gram64_run : box27654_10_gram62_right.bind (run row27654Orientation.signs 2 0xb1745471) = box27654_10_gram64_run0 :=
  box27654_10_gram64_run0_eq

private def box27654_10_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram64_run0 0 0 0 7 (159872813671207) false).map Grid.toRows)
private def box27654_10_gram64_left : Option (Grid 12) := box27654_10_gram64_leftRows.map Grid.ofRows
private theorem box27654_10_gram64_left_eq : splitChild? row27654Orientation.signs box27654_10_gram64_run0 0 0 0 7 (159872813671207) false = box27654_10_gram64_left := by decide +kernel

private def box27654_10_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram64_run0 0 0 0 7 (159872813671207) true).map Grid.toRows)
private def box27654_10_gram64_right : Option (Grid 12) := box27654_10_gram64_rightRows.map Grid.ofRows
private theorem box27654_10_gram64_right_eq : splitChild? row27654Orientation.signs box27654_10_gram64_run0 0 0 0 7 (159872813671207) true = box27654_10_gram64_right := by decide +kernel

private theorem box27654_10_gram65_run : box27654_10_gram64_left.bind (run row27654Orientation.signs 0 0x0) = box27654_10_gram64_left :=
  run_from_zero row27654Orientation.signs 0 box27654_10_gram64_left

private def box27654_10_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram64_left 0 0 1 7 (-56069366438577) false).map Grid.toRows)
private def box27654_10_gram65_left : Option (Grid 12) := box27654_10_gram65_leftRows.map Grid.ofRows
private theorem box27654_10_gram65_left_eq : splitChild? row27654Orientation.signs box27654_10_gram64_left 0 0 1 7 (-56069366438577) false = box27654_10_gram65_left := by decide +kernel

private def box27654_10_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram64_left 0 0 1 7 (-56069366438577) true).map Grid.toRows)
private def box27654_10_gram65_right : Option (Grid 12) := box27654_10_gram65_rightRows.map Grid.ofRows
private theorem box27654_10_gram65_right_eq : splitChild? row27654Orientation.signs box27654_10_gram64_left 0 0 1 7 (-56069366438577) true = box27654_10_gram65_right := by decide +kernel

private theorem box27654_10_gram66_run : box27654_10_gram65_left.bind (run row27654Orientation.signs 0 0x0) = box27654_10_gram65_left :=
  run_from_zero row27654Orientation.signs 0 box27654_10_gram65_left

private def box27654_10_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram65_left 0 0 0 7 (138488627615713) false).map Grid.toRows)
private def box27654_10_gram66_left : Option (Grid 12) := box27654_10_gram66_leftRows.map Grid.ofRows
private theorem box27654_10_gram66_left_eq : splitChild? row27654Orientation.signs box27654_10_gram65_left 0 0 0 7 (138488627615713) false = box27654_10_gram66_left := by decide +kernel

private def box27654_10_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram65_left 0 0 0 7 (138488627615713) true).map Grid.toRows)
private def box27654_10_gram66_right : Option (Grid 12) := box27654_10_gram66_rightRows.map Grid.ofRows
private theorem box27654_10_gram66_right_eq : splitChild? row27654Orientation.signs box27654_10_gram65_left 0 0 0 7 (138488627615713) true = box27654_10_gram66_right := by decide +kernel

private def box27654_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram66_left.bind (run row27654Orientation.signs 2 0x32707310))).map Grid.toRows)
private def box27654_10_gram67_run0 : Option (Grid 12) := box27654_10_gram67_run0Rows.map Grid.ofRows
private theorem box27654_10_gram67_run0_eq : (box27654_10_gram66_left.bind (run row27654Orientation.signs 2 0x32707310)) = box27654_10_gram67_run0 := by decide +kernel

private theorem box27654_10_gram67_run : box27654_10_gram66_left.bind (run row27654Orientation.signs 2 0x32707310) = box27654_10_gram67_run0 :=
  box27654_10_gram67_run0_eq

private def box27654_10_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram67_run0 0 0 1 7 (-71901190225741) false).map Grid.toRows)
private def box27654_10_gram67_left : Option (Grid 12) := box27654_10_gram67_leftRows.map Grid.ofRows
private theorem box27654_10_gram67_left_eq : splitChild? row27654Orientation.signs box27654_10_gram67_run0 0 0 1 7 (-71901190225741) false = box27654_10_gram67_left := by decide +kernel

private def box27654_10_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram67_run0 0 0 1 7 (-71901190225741) true).map Grid.toRows)
private def box27654_10_gram67_right : Option (Grid 12) := box27654_10_gram67_rightRows.map Grid.ofRows
private theorem box27654_10_gram67_right_eq : splitChild? row27654Orientation.signs box27654_10_gram67_run0 0 0 1 7 (-71901190225741) true = box27654_10_gram67_right := by decide +kernel

private def box27654_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram67_left.bind (run row27654Orientation.signs 3 0x954054715071))).map Grid.toRows)
private def box27654_10_gram68_run0 : Option (Grid 12) := box27654_10_gram68_run0Rows.map Grid.ofRows
private theorem box27654_10_gram68_run0_eq : (box27654_10_gram67_left.bind (run row27654Orientation.signs 3 0x954054715071)) = box27654_10_gram68_run0 := by decide +kernel

private theorem box27654_10_gram68_run : box27654_10_gram67_left.bind (run row27654Orientation.signs 3 0x954054715071) = box27654_10_gram68_run0 :=
  box27654_10_gram68_run0_eq

private def box27654_10_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram68_run0 0 0 0 7 (127796534587966) false).map Grid.toRows)
private def box27654_10_gram68_left : Option (Grid 12) := box27654_10_gram68_leftRows.map Grid.ofRows
private theorem box27654_10_gram68_left_eq : splitChild? row27654Orientation.signs box27654_10_gram68_run0 0 0 0 7 (127796534587966) false = box27654_10_gram68_left := by decide +kernel

private def box27654_10_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram68_run0 0 0 0 7 (127796534587966) true).map Grid.toRows)
private def box27654_10_gram68_right : Option (Grid 12) := box27654_10_gram68_rightRows.map Grid.ofRows
private theorem box27654_10_gram68_right_eq : splitChild? row27654Orientation.signs box27654_10_gram68_run0 0 0 0 7 (127796534587966) true = box27654_10_gram68_right := by decide +kernel

private def box27654_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram68_left.bind (run row27654Orientation.signs 1 0xb287))).map Grid.toRows)
private def box27654_10_gram69_run0 : Option (Grid 12) := box27654_10_gram69_run0Rows.map Grid.ofRows
private theorem box27654_10_gram69_run0_eq : (box27654_10_gram68_left.bind (run row27654Orientation.signs 1 0xb287)) = box27654_10_gram69_run0 := by decide +kernel

private theorem box27654_10_gram69_run : box27654_10_gram68_left.bind (run row27654Orientation.signs 1 0xb287) = box27654_10_gram69_run0 :=
  box27654_10_gram69_run0_eq

private def box27654_10_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram69_run0 0 0 1 7 (-79817102119323) false).map Grid.toRows)
private def box27654_10_gram69_left : Option (Grid 12) := box27654_10_gram69_leftRows.map Grid.ofRows
private theorem box27654_10_gram69_left_eq : splitChild? row27654Orientation.signs box27654_10_gram69_run0 0 0 1 7 (-79817102119323) false = box27654_10_gram69_left := by decide +kernel

private def box27654_10_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram69_run0 0 0 1 7 (-79817102119323) true).map Grid.toRows)
private def box27654_10_gram69_right : Option (Grid 12) := box27654_10_gram69_rightRows.map Grid.ofRows
private theorem box27654_10_gram69_right_eq : splitChild? row27654Orientation.signs box27654_10_gram69_run0 0 0 1 7 (-79817102119323) true = box27654_10_gram69_right := by decide +kernel

private def box27654_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram69_left.bind (run row27654Orientation.signs 25 0xa451a490a17040a9a095a475a175a7b4a0b49053a751a451a490a470a1709540a095905353414350954090535471b0715071))).map Grid.toRows)
private def box27654_10_gram70_run0 : Option (Grid 12) := box27654_10_gram70_run0Rows.map Grid.ofRows
private theorem box27654_10_gram70_run0_eq : (box27654_10_gram69_left.bind (run row27654Orientation.signs 25 0xa451a490a17040a9a095a475a175a7b4a0b49053a751a451a490a470a1709540a095905353414350954090535471b0715071)) = box27654_10_gram70_run0 := by decide +kernel

private theorem box27654_10_gram70_run : box27654_10_gram69_left.bind (run row27654Orientation.signs 25 0xa451a490a17040a9a095a475a175a7b4a0b49053a751a451a490a470a1709540a095905353414350954090535471b0715071) = box27654_10_gram70_run0 :=
  box27654_10_gram70_run0_eq

def box27654_10_gram70 : Tree 12 := .close 25 0xa451a490a17040a9a095a475a175a7b4a0b49053a751a451a490a470a1709540a095905353414350954090535471b0715071
private theorem box27654_10_gram70_checked : box27654_10_gram70.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram69_left = true :=
  Tree.checkToFrom_close_eq box27654_10_gram70_run (by decide +kernel)

private def box27654_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram69_right.bind (run row27654Orientation.signs 10 0x9540925390539540905343509540b17454715071))).map Grid.toRows)
private def box27654_10_gram71_run0 : Option (Grid 12) := box27654_10_gram71_run0Rows.map Grid.ofRows
private theorem box27654_10_gram71_run0_eq : (box27654_10_gram69_right.bind (run row27654Orientation.signs 10 0x9540925390539540905343509540b17454715071)) = box27654_10_gram71_run0 := by decide +kernel

private theorem box27654_10_gram71_run : box27654_10_gram69_right.bind (run row27654Orientation.signs 10 0x9540925390539540905343509540b17454715071) = box27654_10_gram71_run0 :=
  box27654_10_gram71_run0_eq

private def box27654_10_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram71_run0 0 0 0 7 (122450488074093) false).map Grid.toRows)
private def box27654_10_gram71_left : Option (Grid 12) := box27654_10_gram71_leftRows.map Grid.ofRows
private theorem box27654_10_gram71_left_eq : splitChild? row27654Orientation.signs box27654_10_gram71_run0 0 0 0 7 (122450488074093) false = box27654_10_gram71_left := by decide +kernel

private def box27654_10_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram71_run0 0 0 0 7 (122450488074093) true).map Grid.toRows)
private def box27654_10_gram71_right : Option (Grid 12) := box27654_10_gram71_rightRows.map Grid.ofRows
private theorem box27654_10_gram71_right_eq : splitChild? row27654Orientation.signs box27654_10_gram71_run0 0 0 0 7 (122450488074093) true = box27654_10_gram71_right := by decide +kernel

private def box27654_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram71_left.bind (run row27654Orientation.signs 6 0xa052a2959253807232707310))).map Grid.toRows)
private def box27654_10_gram72_run0 : Option (Grid 12) := box27654_10_gram72_run0Rows.map Grid.ofRows
private theorem box27654_10_gram72_run0_eq : (box27654_10_gram71_left.bind (run row27654Orientation.signs 6 0xa052a2959253807232707310)) = box27654_10_gram72_run0 := by decide +kernel

private theorem box27654_10_gram72_run : box27654_10_gram71_left.bind (run row27654Orientation.signs 6 0xa052a2959253807232707310) = box27654_10_gram72_run0 :=
  box27654_10_gram72_run0_eq

private def box27654_10_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram72_run0 0 0 1 7 (-75859146172532) false).map Grid.toRows)
private def box27654_10_gram72_left : Option (Grid 12) := box27654_10_gram72_leftRows.map Grid.ofRows
private theorem box27654_10_gram72_left_eq : splitChild? row27654Orientation.signs box27654_10_gram72_run0 0 0 1 7 (-75859146172532) false = box27654_10_gram72_left := by decide +kernel

private def box27654_10_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram72_run0 0 0 1 7 (-75859146172532) true).map Grid.toRows)
private def box27654_10_gram72_right : Option (Grid 12) := box27654_10_gram72_rightRows.map Grid.ofRows
private theorem box27654_10_gram72_right_eq : splitChild? row27654Orientation.signs box27654_10_gram72_run0 0 0 1 7 (-75859146172532) true = box27654_10_gram72_right := by decide +kernel

private def box27654_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram72_left.bind (run row27654Orientation.signs 32 0xb094b9839053b38298b095a0b27032707350b9409540b930b310b0a950b7b0a5a095b175a0b4b983905398528532b571a4515341b321b2703270b1709250a150b5409540b0a5a09592539053b5a254714371b07150717341327021707310))).map Grid.toRows)
private def box27654_10_gram73_run0 : Option (Grid 12) := box27654_10_gram73_run0Rows.map Grid.ofRows
private theorem box27654_10_gram73_run0_eq : (box27654_10_gram72_left.bind (run row27654Orientation.signs 32 0xb094b9839053b38298b095a0b27032707350b9409540b930b310b0a950b7b0a5a095b175a0b4b983905398528532b571a4515341b321b2703270b1709250a150b5409540b0a5a09592539053b5a254714371b07150717341327021707310)) = box27654_10_gram73_run0 := by decide +kernel

private def box27654_10_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram73_run0.bind (run row27654Orientation.signs 15 0xb094b9839053b38298b095a0b27032707350b9409540b930b310b0a950b7))).map Grid.toRows)
private def box27654_10_gram73_run32 : Option (Grid 12) := box27654_10_gram73_run32Rows.map Grid.ofRows
private theorem box27654_10_gram73_run32_eq : (box27654_10_gram73_run0.bind (run row27654Orientation.signs 15 0xb094b9839053b38298b095a0b27032707350b9409540b930b310b0a950b7)) = box27654_10_gram73_run32 := by decide +kernel

private theorem box27654_10_gram73_run : box27654_10_gram72_left.bind (run row27654Orientation.signs 47 0xb094b9839053b38298b095a0b27032707350b9409540b930b310b0a950b7b0a5a095b175a0b4b983905398528532b571a4515341b321b2703270b1709250a150b5409540b0a5a09592539053b5a254714371b07150717341327021707310) = box27654_10_gram73_run32 :=
  run_from_eq row27654Orientation.signs 32 15 0xb094b9839053b38298b095a0b27032707350b9409540b930b310b0a950b7b0a5a095b175a0b4b983905398528532b571a4515341b321b2703270b1709250a150b5409540b0a5a09592539053b5a254714371b07150717341327021707310 box27654_10_gram73_run0_eq (box27654_10_gram73_run32_eq)

def box27654_10_gram73 : Tree 12 := .close 47 0xb094b9839053b38298b095a0b27032707350b9409540b930b310b0a950b7b0a5a095b175a0b4b983905398528532b571a4515341b321b2703270b1709250a150b5409540b0a5a09592539053b5a254714371b07150717341327021707310
private theorem box27654_10_gram73_checked : box27654_10_gram73.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram72_left = true :=
  Tree.checkToFrom_close_eq box27654_10_gram73_run (by decide +kernel)

private def box27654_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram72_right.bind (run row27654Orientation.signs 32 0x985385b282b1b2819841534184b021b095a0b590b270b1709540b930b3104310b0a950a940a950b791a5a095a475a7b4a0b4b0a4b9839053b3829852b571857184714371b071a751a451a490b270b170435092503250a1509540b310b0a950b7b0a5a095b175a175a7b4a0b4b9839253905398528532843287b1b281b071a451b321a490b2703270b170a150b5409540b0a5a095a475b17490535471b0715071734187212170))).map Grid.toRows)
private def box27654_10_gram74_run0 : Option (Grid 12) := box27654_10_gram74_run0Rows.map Grid.ofRows
private theorem box27654_10_gram74_run0_eq : (box27654_10_gram72_right.bind (run row27654Orientation.signs 32 0x985385b282b1b2819841534184b021b095a0b590b270b1709540b930b3104310b0a950a940a950b791a5a095a475a7b4a0b4b0a4b9839053b3829852b571857184714371b071a751a451a490b270b170435092503250a1509540b310b0a950b7b0a5a095b175a175a7b4a0b4b9839253905398528532843287b1b281b071a451b321a490b2703270b170a150b5409540b0a5a095a475b17490535471b0715071734187212170)) = box27654_10_gram74_run0 := by decide +kernel

private def box27654_10_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram74_run0.bind (run row27654Orientation.signs 32 0x985385b282b1b2819841534184b021b095a0b590b270b1709540b930b3104310b0a950a940a950b791a5a095a475a7b4a0b4b0a4b9839053b3829852b571857184714371b071a751a451a490b270b170435092503250a1509540b310b0a950b7b0a5a095b175))).map Grid.toRows)
private def box27654_10_gram74_run32 : Option (Grid 12) := box27654_10_gram74_run32Rows.map Grid.ofRows
private theorem box27654_10_gram74_run32_eq : (box27654_10_gram74_run0.bind (run row27654Orientation.signs 32 0x985385b282b1b2819841534184b021b095a0b590b270b1709540b930b3104310b0a950a940a950b791a5a095a475a7b4a0b4b0a4b9839053b3829852b571857184714371b071a751a451a490b270b170435092503250a1509540b310b0a950b7b0a5a095b175)) = box27654_10_gram74_run32 := by decide +kernel

private def box27654_10_gram74_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram74_run32.bind (run row27654Orientation.signs 19 0x985385b282b1b2819841534184b021b095a0b590b270b1709540b930b3104310b0a950a940a9))).map Grid.toRows)
private def box27654_10_gram74_run64 : Option (Grid 12) := box27654_10_gram74_run64Rows.map Grid.ofRows
private theorem box27654_10_gram74_run64_eq : (box27654_10_gram74_run32.bind (run row27654Orientation.signs 19 0x985385b282b1b2819841534184b021b095a0b590b270b1709540b930b3104310b0a950a940a9)) = box27654_10_gram74_run64 := by decide +kernel

private theorem box27654_10_gram74_run : box27654_10_gram72_right.bind (run row27654Orientation.signs 83 0x985385b282b1b2819841534184b021b095a0b590b270b1709540b930b3104310b0a950a940a950b791a5a095a475a7b4a0b4b0a4b9839053b3829852b571857184714371b071a751a451a490b270b170435092503250a1509540b310b0a950b7b0a5a095b175a175a7b4a0b4b9839253905398528532843287b1b281b071a451b321a490b2703270b170a150b5409540b0a5a095a475b17490535471b0715071734187212170) = box27654_10_gram74_run64 :=
  run_from_eq row27654Orientation.signs 32 51 0x985385b282b1b2819841534184b021b095a0b590b270b1709540b930b3104310b0a950a940a950b791a5a095a475a7b4a0b4b0a4b9839053b3829852b571857184714371b071a751a451a490b270b170435092503250a1509540b310b0a950b7b0a5a095b175a175a7b4a0b4b9839253905398528532843287b1b281b071a451b321a490b2703270b170a150b5409540b0a5a095a475b17490535471b0715071734187212170 box27654_10_gram74_run0_eq (run_from_eq row27654Orientation.signs 32 19 0x985385b282b1b2819841534184b021b095a0b590b270b1709540b930b3104310b0a950a940a950b791a5a095a475a7b4a0b4b0a4b9839053b3829852b571857184714371b071a751a451a490b270b170435092503250a1509540b310b0a950b7b0a5a095b175 box27654_10_gram74_run32_eq (box27654_10_gram74_run64_eq))

def box27654_10_gram74 : Tree 12 := .close 83 0x985385b282b1b2819841534184b021b095a0b590b270b1709540b930b3104310b0a950a940a950b791a5a095a475a7b4a0b4b0a4b9839053b3829852b571857184714371b071a751a451a490b270b170435092503250a1509540b310b0a950b7b0a5a095b175a175a7b4a0b4b9839253905398528532843287b1b281b071a451b321a490b2703270b170a150b5409540b0a5a095a475b17490535471b0715071734187212170
private theorem box27654_10_gram74_checked : box27654_10_gram74.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram72_right = true :=
  Tree.checkToFrom_close_eq box27654_10_gram74_run (by decide +kernel)

def box27654_10_gram72 : Tree 12 := .split 6 0xa052a2959253807232707310 1 7 (-75859146172532) box27654_10_gram73 box27654_10_gram74
private theorem box27654_10_gram72_checked : box27654_10_gram72.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram71_left = true :=
  Tree.checkToFrom_split_eq box27654_10_gram72_run box27654_10_gram72_left_eq box27654_10_gram72_right_eq box27654_10_gram73_checked box27654_10_gram74_checked

private def box27654_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram71_right.bind (run row27654Orientation.signs 32 0xb094b983b38298b0b270b940b930b310b0a9a095b175b9839053b38280729852b321b270b170b5409540b0a9a095b9839253905398528532b0715071b3213270b170217073207310))).map Grid.toRows)
private def box27654_10_gram75_run0 : Option (Grid 12) := box27654_10_gram75_run0Rows.map Grid.ofRows
private theorem box27654_10_gram75_run0_eq : (box27654_10_gram71_right.bind (run row27654Orientation.signs 32 0xb094b983b38298b0b270b940b930b310b0a9a095b175b9839053b38280729852b321b270b170b5409540b0a9a095b9839253905398528532b0715071b3213270b170217073207310)) = box27654_10_gram75_run0 := by decide +kernel

private def box27654_10_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram75_run0.bind (run row27654Orientation.signs 4 0xb094b983b38298b0))).map Grid.toRows)
private def box27654_10_gram75_run32 : Option (Grid 12) := box27654_10_gram75_run32Rows.map Grid.ofRows
private theorem box27654_10_gram75_run32_eq : (box27654_10_gram75_run0.bind (run row27654Orientation.signs 4 0xb094b983b38298b0)) = box27654_10_gram75_run32 := by decide +kernel

private theorem box27654_10_gram75_run : box27654_10_gram71_right.bind (run row27654Orientation.signs 36 0xb094b983b38298b0b270b940b930b310b0a9a095b175b9839053b38280729852b321b270b170b5409540b0a9a095b9839253905398528532b0715071b3213270b170217073207310) = box27654_10_gram75_run32 :=
  run_from_eq row27654Orientation.signs 32 4 0xb094b983b38298b0b270b940b930b310b0a9a095b175b9839053b38280729852b321b270b170b5409540b0a9a095b9839253905398528532b0715071b3213270b170217073207310 box27654_10_gram75_run0_eq (box27654_10_gram75_run32_eq)

def box27654_10_gram75 : Tree 12 := .close 36 0xb094b983b38298b0b270b940b930b310b0a9a095b175b9839053b38280729852b321b270b170b5409540b0a9a095b9839253905398528532b0715071b3213270b170217073207310
private theorem box27654_10_gram75_checked : box27654_10_gram75.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram71_right = true :=
  Tree.checkToFrom_close_eq box27654_10_gram75_run (by decide +kernel)

def box27654_10_gram71 : Tree 12 := .split 10 0x9540925390539540905343509540b17454715071 0 7 (122450488074093) box27654_10_gram72 box27654_10_gram75
private theorem box27654_10_gram71_checked : box27654_10_gram71.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram69_right = true :=
  Tree.checkToFrom_split_eq box27654_10_gram71_run box27654_10_gram71_left_eq box27654_10_gram71_right_eq box27654_10_gram72_checked box27654_10_gram75_checked

def box27654_10_gram69 : Tree 12 := .split 1 0xb287 1 7 (-79817102119323) box27654_10_gram70 box27654_10_gram71
private theorem box27654_10_gram69_checked : box27654_10_gram69.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram68_left = true :=
  Tree.checkToFrom_split_eq box27654_10_gram69_run box27654_10_gram69_left_eq box27654_10_gram69_right_eq box27654_10_gram70_checked box27654_10_gram71_checked

private def box27654_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram68_right.bind (run row27654Orientation.signs 24 0xa451a490a17040a9a475a175a7b4a0b4a751a451a490a470a170a095a0b49053a4519540b0749053a152507140712170))).map Grid.toRows)
private def box27654_10_gram76_run0 : Option (Grid 12) := box27654_10_gram76_run0Rows.map Grid.ofRows
private theorem box27654_10_gram76_run0_eq : (box27654_10_gram68_right.bind (run row27654Orientation.signs 24 0xa451a490a17040a9a475a175a7b4a0b4a751a451a490a470a170a095a0b49053a4519540b0749053a152507140712170)) = box27654_10_gram76_run0 := by decide +kernel

private theorem box27654_10_gram76_run : box27654_10_gram68_right.bind (run row27654Orientation.signs 24 0xa451a490a17040a9a475a175a7b4a0b4a751a451a490a470a170a095a0b49053a4519540b0749053a152507140712170) = box27654_10_gram76_run0 :=
  box27654_10_gram76_run0_eq

def box27654_10_gram76 : Tree 12 := .close 24 0xa451a490a17040a9a475a175a7b4a0b4a751a451a490a470a170a095a0b49053a4519540b0749053a152507140712170
private theorem box27654_10_gram76_checked : box27654_10_gram76.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram68_right = true :=
  Tree.checkToFrom_close_eq box27654_10_gram76_run (by decide +kernel)

def box27654_10_gram68 : Tree 12 := .split 3 0x954054715071 0 7 (127796534587966) box27654_10_gram69 box27654_10_gram76
private theorem box27654_10_gram68_checked : box27654_10_gram68.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram67_left = true :=
  Tree.checkToFrom_split_eq box27654_10_gram68_run box27654_10_gram68_left_eq box27654_10_gram68_right_eq box27654_10_gram69_checked box27654_10_gram76_checked

private def box27654_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram67_right.bind (run row27654Orientation.signs 29 0x5071a295715492539053325054715071954071549053547150719540a4757154905354715071954071549053547150719540b174715454715071))).map Grid.toRows)
private def box27654_10_gram77_run0 : Option (Grid 12) := box27654_10_gram77_run0Rows.map Grid.ofRows
private theorem box27654_10_gram77_run0_eq : (box27654_10_gram67_right.bind (run row27654Orientation.signs 29 0x5071a295715492539053325054715071954071549053547150719540a4757154905354715071954071549053547150719540b174715454715071)) = box27654_10_gram77_run0 := by decide +kernel

private theorem box27654_10_gram77_run : box27654_10_gram67_right.bind (run row27654Orientation.signs 29 0x5071a295715492539053325054715071954071549053547150719540a4757154905354715071954071549053547150719540b174715454715071) = box27654_10_gram77_run0 :=
  box27654_10_gram77_run0_eq

private def box27654_10_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram77_run0 0 0 0 7 (127796534587966) false).map Grid.toRows)
private def box27654_10_gram77_left : Option (Grid 12) := box27654_10_gram77_leftRows.map Grid.ofRows
private theorem box27654_10_gram77_left_eq : splitChild? row27654Orientation.signs box27654_10_gram77_run0 0 0 0 7 (127796534587966) false = box27654_10_gram77_left := by decide +kernel

private def box27654_10_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram77_run0 0 0 0 7 (127796534587966) true).map Grid.toRows)
private def box27654_10_gram77_right : Option (Grid 12) := box27654_10_gram77_rightRows.map Grid.ofRows
private theorem box27654_10_gram77_right_eq : splitChild? row27654Orientation.signs box27654_10_gram77_run0 0 0 0 7 (127796534587966) true = box27654_10_gram77_right := by decide +kernel

private def box27654_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram77_left.bind (run row27654Orientation.signs 1 0x8072))).map Grid.toRows)
private def box27654_10_gram78_run0 : Option (Grid 12) := box27654_10_gram78_run0Rows.map Grid.ofRows
private theorem box27654_10_gram78_run0_eq : (box27654_10_gram77_left.bind (run row27654Orientation.signs 1 0x8072)) = box27654_10_gram78_run0 := by decide +kernel

private theorem box27654_10_gram78_run : box27654_10_gram77_left.bind (run row27654Orientation.signs 1 0x8072) = box27654_10_gram78_run0 :=
  box27654_10_gram78_run0_eq

private def box27654_10_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram78_run0 0 0 0 7 (122450488074093) false).map Grid.toRows)
private def box27654_10_gram78_left : Option (Grid 12) := box27654_10_gram78_leftRows.map Grid.ofRows
private theorem box27654_10_gram78_left_eq : splitChild? row27654Orientation.signs box27654_10_gram78_run0 0 0 0 7 (122450488074093) false = box27654_10_gram78_left := by decide +kernel

private def box27654_10_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram78_run0 0 0 0 7 (122450488074093) true).map Grid.toRows)
private def box27654_10_gram78_right : Option (Grid 12) := box27654_10_gram78_rightRows.map Grid.ofRows
private theorem box27654_10_gram78_right_eq : splitChild? row27654Orientation.signs box27654_10_gram78_run0 0 0 0 7 (122450488074093) true = box27654_10_gram78_right := by decide +kernel

private theorem box27654_10_gram79_run : box27654_10_gram78_left.bind (run row27654Orientation.signs 0 0x0) = box27654_10_gram78_left :=
  run_from_zero row27654Orientation.signs 0 box27654_10_gram78_left

private def box27654_10_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram78_left 0 0 1 7 (-66943806137913) false).map Grid.toRows)
private def box27654_10_gram79_left : Option (Grid 12) := box27654_10_gram79_leftRows.map Grid.ofRows
private theorem box27654_10_gram79_left_eq : splitChild? row27654Orientation.signs box27654_10_gram78_left 0 0 1 7 (-66943806137913) false = box27654_10_gram79_left := by decide +kernel

private def box27654_10_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram78_left 0 0 1 7 (-66943806137913) true).map Grid.toRows)
private def box27654_10_gram79_right : Option (Grid 12) := box27654_10_gram79_rightRows.map Grid.ofRows
private theorem box27654_10_gram79_right_eq : splitChild? row27654Orientation.signs box27654_10_gram78_left 0 0 1 7 (-66943806137913) true = box27654_10_gram79_right := by decide +kernel

private def box27654_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram79_left.bind (run row27654Orientation.signs 32 0x80b4b0a4a0948094849390538053805284715071a4514051a4904350a150954085ba84ba50b7a095a175a7b4a0b4b0a4985287b1a871b571a751a451a490b170a150b540954085b784b750b7a095a175a7b4a0b4b0a4859387b1a451a490b170a150b5409540b0a5a0959053b5a29852a0529540a295925390539540905385325471b071507187212170))).map Grid.toRows)
private def box27654_10_gram80_run0 : Option (Grid 12) := box27654_10_gram80_run0Rows.map Grid.ofRows
private theorem box27654_10_gram80_run0_eq : (box27654_10_gram79_left.bind (run row27654Orientation.signs 32 0x80b4b0a4a0948094849390538053805284715071a4514051a4904350a150954085ba84ba50b7a095a175a7b4a0b4b0a4985287b1a871b571a751a451a490b170a150b540954085b784b750b7a095a175a7b4a0b4b0a4859387b1a451a490b170a150b5409540b0a5a0959053b5a29852a0529540a295925390539540905385325471b071507187212170)) = box27654_10_gram80_run0 := by decide +kernel

private def box27654_10_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram80_run0.bind (run row27654Orientation.signs 32 0x80b4b0a4a0948094849390538053805284715071a4514051a4904350a150954085ba84ba50b7a095a175a7b4a0b4b0a4985287b1a871b571a751a451a490b170a150b540954085b784b7))).map Grid.toRows)
private def box27654_10_gram80_run32 : Option (Grid 12) := box27654_10_gram80_run32Rows.map Grid.ofRows
private theorem box27654_10_gram80_run32_eq : (box27654_10_gram80_run0.bind (run row27654Orientation.signs 32 0x80b4b0a4a0948094849390538053805284715071a4514051a4904350a150954085ba84ba50b7a095a175a7b4a0b4b0a4985287b1a871b571a751a451a490b170a150b540954085b784b7)) = box27654_10_gram80_run32 := by decide +kernel

private def box27654_10_gram80_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram80_run32.bind (run row27654Orientation.signs 5 0x80b4b0a4a09480948493))).map Grid.toRows)
private def box27654_10_gram80_run64 : Option (Grid 12) := box27654_10_gram80_run64Rows.map Grid.ofRows
private theorem box27654_10_gram80_run64_eq : (box27654_10_gram80_run32.bind (run row27654Orientation.signs 5 0x80b4b0a4a09480948493)) = box27654_10_gram80_run64 := by decide +kernel

private theorem box27654_10_gram80_run : box27654_10_gram79_left.bind (run row27654Orientation.signs 69 0x80b4b0a4a0948094849390538053805284715071a4514051a4904350a150954085ba84ba50b7a095a175a7b4a0b4b0a4985287b1a871b571a751a451a490b170a150b540954085b784b750b7a095a175a7b4a0b4b0a4859387b1a451a490b170a150b5409540b0a5a0959053b5a29852a0529540a295925390539540905385325471b071507187212170) = box27654_10_gram80_run64 :=
  run_from_eq row27654Orientation.signs 32 37 0x80b4b0a4a0948094849390538053805284715071a4514051a4904350a150954085ba84ba50b7a095a175a7b4a0b4b0a4985287b1a871b571a751a451a490b170a150b540954085b784b750b7a095a175a7b4a0b4b0a4859387b1a451a490b170a150b5409540b0a5a0959053b5a29852a0529540a295925390539540905385325471b071507187212170 box27654_10_gram80_run0_eq (run_from_eq row27654Orientation.signs 32 5 0x80b4b0a4a0948094849390538053805284715071a4514051a4904350a150954085ba84ba50b7a095a175a7b4a0b4b0a4985287b1a871b571a751a451a490b170a150b540954085b784b7 box27654_10_gram80_run32_eq (box27654_10_gram80_run64_eq))

def box27654_10_gram80 : Tree 12 := .close 69 0x80b4b0a4a0948094849390538053805284715071a4514051a4904350a150954085ba84ba50b7a095a175a7b4a0b4b0a4985287b1a871b571a751a451a490b170a150b540954085b784b750b7a095a175a7b4a0b4b0a4859387b1a451a490b170a150b5409540b0a5a0959053b5a29852a0529540a295925390539540905385325471b071507187212170
private theorem box27654_10_gram80_checked : box27654_10_gram80.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram79_left = true :=
  Tree.checkToFrom_close_eq box27654_10_gram80_run (by decide +kernel)

private def box27654_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram79_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_10_gram81_run0 : Option (Grid 12) := box27654_10_gram81_run0Rows.map Grid.ofRows
private theorem box27654_10_gram81_run0_eq : (box27654_10_gram79_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_10_gram81_run0 := by decide +kernel

private theorem box27654_10_gram81_run : box27654_10_gram79_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_10_gram81_run0 :=
  box27654_10_gram81_run0_eq

def box27654_10_gram81 : Tree 12 := .close 1 0x5471
private theorem box27654_10_gram81_checked : box27654_10_gram81.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram79_right = true :=
  Tree.checkToFrom_close_eq box27654_10_gram81_run (by decide +kernel)

def box27654_10_gram79 : Tree 12 := .split 0 0x0 1 7 (-66943806137913) box27654_10_gram80 box27654_10_gram81
private theorem box27654_10_gram79_checked : box27654_10_gram79.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram78_left = true :=
  Tree.checkToFrom_split_eq box27654_10_gram79_run box27654_10_gram79_left_eq box27654_10_gram79_right_eq box27654_10_gram80_checked box27654_10_gram81_checked

private def box27654_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram78_right.bind (run row27654Orientation.signs 32 0x954095ba50a940a990b850b7b9a5a475a7b4a0b4b0a4b983b382a751a45198b0a490b270a150b940b5409540b310b0a950b7a095a175a7b4a0b4b0a4b98390539852a451b321b9a0a490b270b170a150b5409540b0a5a09592539053b5a2a052a2959540b0749053853250713270217073207310))).map Grid.toRows)
private def box27654_10_gram82_run0 : Option (Grid 12) := box27654_10_gram82_run0Rows.map Grid.ofRows
private theorem box27654_10_gram82_run0_eq : (box27654_10_gram78_right.bind (run row27654Orientation.signs 32 0x954095ba50a940a990b850b7b9a5a475a7b4a0b4b0a4b983b382a751a45198b0a490b270a150b940b5409540b310b0a950b7a095a175a7b4a0b4b0a4b98390539852a451b321b9a0a490b270b170a150b5409540b0a5a09592539053b5a2a052a2959540b0749053853250713270217073207310)) = box27654_10_gram82_run0 := by decide +kernel

private def box27654_10_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram82_run0.bind (run row27654Orientation.signs 26 0x954095ba50a940a990b850b7b9a5a475a7b4a0b4b0a4b983b382a751a45198b0a490b270a150b940b5409540b310b0a950b7a095))).map Grid.toRows)
private def box27654_10_gram82_run32 : Option (Grid 12) := box27654_10_gram82_run32Rows.map Grid.ofRows
private theorem box27654_10_gram82_run32_eq : (box27654_10_gram82_run0.bind (run row27654Orientation.signs 26 0x954095ba50a940a990b850b7b9a5a475a7b4a0b4b0a4b983b382a751a45198b0a490b270a150b940b5409540b310b0a950b7a095)) = box27654_10_gram82_run32 := by decide +kernel

private theorem box27654_10_gram82_run : box27654_10_gram78_right.bind (run row27654Orientation.signs 58 0x954095ba50a940a990b850b7b9a5a475a7b4a0b4b0a4b983b382a751a45198b0a490b270a150b940b5409540b310b0a950b7a095a175a7b4a0b4b0a4b98390539852a451b321b9a0a490b270b170a150b5409540b0a5a09592539053b5a2a052a2959540b0749053853250713270217073207310) = box27654_10_gram82_run32 :=
  run_from_eq row27654Orientation.signs 32 26 0x954095ba50a940a990b850b7b9a5a475a7b4a0b4b0a4b983b382a751a45198b0a490b270a150b940b5409540b310b0a950b7a095a175a7b4a0b4b0a4b98390539852a451b321b9a0a490b270b170a150b5409540b0a5a09592539053b5a2a052a2959540b0749053853250713270217073207310 box27654_10_gram82_run0_eq (box27654_10_gram82_run32_eq)

def box27654_10_gram82 : Tree 12 := .close 58 0x954095ba50a940a990b850b7b9a5a475a7b4a0b4b0a4b983b382a751a45198b0a490b270a150b940b5409540b310b0a950b7a095a175a7b4a0b4b0a4b98390539852a451b321b9a0a490b270b170a150b5409540b0a5a09592539053b5a2a052a2959540b0749053853250713270217073207310
private theorem box27654_10_gram82_checked : box27654_10_gram82.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram78_right = true :=
  Tree.checkToFrom_close_eq box27654_10_gram82_run (by decide +kernel)

def box27654_10_gram78 : Tree 12 := .split 1 0x8072 0 7 (122450488074093) box27654_10_gram79 box27654_10_gram82
private theorem box27654_10_gram78_checked : box27654_10_gram78.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram77_left = true :=
  Tree.checkToFrom_split_eq box27654_10_gram78_run box27654_10_gram78_left_eq box27654_10_gram78_right_eq box27654_10_gram79_checked box27654_10_gram82_checked

private def box27654_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram77_right.bind (run row27654Orientation.signs 32 0xb983b382b27098503250b940b310b0a950a940a985b7a095a475a7b4a0b4b983905398528532803287b1a751a451b32187b0b9a0a490b270b170217092503250a1509540b0a5a095a0b4b0749053b5a2a052803250719540))).map Grid.toRows)
private def box27654_10_gram83_run0 : Option (Grid 12) := box27654_10_gram83_run0Rows.map Grid.ofRows
private theorem box27654_10_gram83_run0_eq : (box27654_10_gram77_right.bind (run row27654Orientation.signs 32 0xb983b382b27098503250b940b310b0a950a940a985b7a095a475a7b4a0b4b983905398528532803287b1a751a451b32187b0b9a0a490b270b170217092503250a1509540b0a5a095a0b4b0749053b5a2a052803250719540)) = box27654_10_gram83_run0 := by decide +kernel

private def box27654_10_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram83_run0.bind (run row27654Orientation.signs 12 0xb983b382b27098503250b940b310b0a950a940a985b7a095))).map Grid.toRows)
private def box27654_10_gram83_run32 : Option (Grid 12) := box27654_10_gram83_run32Rows.map Grid.ofRows
private theorem box27654_10_gram83_run32_eq : (box27654_10_gram83_run0.bind (run row27654Orientation.signs 12 0xb983b382b27098503250b940b310b0a950a940a985b7a095)) = box27654_10_gram83_run32 := by decide +kernel

private theorem box27654_10_gram83_run : box27654_10_gram77_right.bind (run row27654Orientation.signs 44 0xb983b382b27098503250b940b310b0a950a940a985b7a095a475a7b4a0b4b983905398528532803287b1a751a451b32187b0b9a0a490b270b170217092503250a1509540b0a5a095a0b4b0749053b5a2a052803250719540) = box27654_10_gram83_run32 :=
  run_from_eq row27654Orientation.signs 32 12 0xb983b382b27098503250b940b310b0a950a940a985b7a095a475a7b4a0b4b983905398528532803287b1a751a451b32187b0b9a0a490b270b170217092503250a1509540b0a5a095a0b4b0749053b5a2a052803250719540 box27654_10_gram83_run0_eq (box27654_10_gram83_run32_eq)

def box27654_10_gram83 : Tree 12 := .close 44 0xb983b382b27098503250b940b310b0a950a940a985b7a095a475a7b4a0b4b983905398528532803287b1a751a451b32187b0b9a0a490b270b170217092503250a1509540b0a5a095a0b4b0749053b5a2a052803250719540
private theorem box27654_10_gram83_checked : box27654_10_gram83.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram77_right = true :=
  Tree.checkToFrom_close_eq box27654_10_gram83_run (by decide +kernel)

def box27654_10_gram77 : Tree 12 := .split 29 0x5071a295715492539053325054715071954071549053547150719540a4757154905354715071954071549053547150719540b174715454715071 0 7 (127796534587966) box27654_10_gram78 box27654_10_gram83
private theorem box27654_10_gram77_checked : box27654_10_gram77.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram67_right = true :=
  Tree.checkToFrom_split_eq box27654_10_gram77_run box27654_10_gram77_left_eq box27654_10_gram77_right_eq box27654_10_gram78_checked box27654_10_gram83_checked

def box27654_10_gram67 : Tree 12 := .split 2 0x32707310 1 7 (-71901190225741) box27654_10_gram68 box27654_10_gram77
private theorem box27654_10_gram67_checked : box27654_10_gram67.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram66_left = true :=
  Tree.checkToFrom_split_eq box27654_10_gram67_run box27654_10_gram67_left_eq box27654_10_gram67_right_eq box27654_10_gram68_checked box27654_10_gram77_checked

private def box27654_10_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram66_right.bind (run row27654Orientation.signs 3 0x954050715470))).map Grid.toRows)
private def box27654_10_gram84_run0 : Option (Grid 12) := box27654_10_gram84_run0Rows.map Grid.ofRows
private theorem box27654_10_gram84_run0_eq : (box27654_10_gram66_right.bind (run row27654Orientation.signs 3 0x954050715470)) = box27654_10_gram84_run0 := by decide +kernel

private theorem box27654_10_gram84_run : box27654_10_gram66_right.bind (run row27654Orientation.signs 3 0x954050715470) = box27654_10_gram84_run0 :=
  box27654_10_gram84_run0_eq

private def box27654_10_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram84_run0 0 0 1 7 (-71901190225741) false).map Grid.toRows)
private def box27654_10_gram84_left : Option (Grid 12) := box27654_10_gram84_leftRows.map Grid.ofRows
private theorem box27654_10_gram84_left_eq : splitChild? row27654Orientation.signs box27654_10_gram84_run0 0 0 1 7 (-71901190225741) false = box27654_10_gram84_left := by decide +kernel

private def box27654_10_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram84_run0 0 0 1 7 (-71901190225741) true).map Grid.toRows)
private def box27654_10_gram84_right : Option (Grid 12) := box27654_10_gram84_rightRows.map Grid.ofRows
private theorem box27654_10_gram84_right_eq : splitChild? row27654Orientation.signs box27654_10_gram84_run0 0 0 1 7 (-71901190225741) true = box27654_10_gram84_right := by decide +kernel

private def box27654_10_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram84_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_10_gram85_run0 : Option (Grid 12) := box27654_10_gram85_run0Rows.map Grid.ofRows
private theorem box27654_10_gram85_run0_eq : (box27654_10_gram84_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_10_gram85_run0 := by decide +kernel

private theorem box27654_10_gram85_run : box27654_10_gram84_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_10_gram85_run0 :=
  box27654_10_gram85_run0_eq

def box27654_10_gram85 : Tree 12 := .close 1 0x7210
private theorem box27654_10_gram85_checked : box27654_10_gram85.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram84_left = true :=
  Tree.checkToFrom_close_eq box27654_10_gram85_run (by decide +kernel)

private def box27654_10_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram84_right.bind (run row27654Orientation.signs 6 0x10baa095b074905350714071))).map Grid.toRows)
private def box27654_10_gram86_run0 : Option (Grid 12) := box27654_10_gram86_run0Rows.map Grid.ofRows
private theorem box27654_10_gram86_run0_eq : (box27654_10_gram84_right.bind (run row27654Orientation.signs 6 0x10baa095b074905350714071)) = box27654_10_gram86_run0 := by decide +kernel

private theorem box27654_10_gram86_run : box27654_10_gram84_right.bind (run row27654Orientation.signs 6 0x10baa095b074905350714071) = box27654_10_gram86_run0 :=
  box27654_10_gram86_run0_eq

def box27654_10_gram86 : Tree 12 := .close 6 0x10baa095b074905350714071
private theorem box27654_10_gram86_checked : box27654_10_gram86.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram84_right = true :=
  Tree.checkToFrom_close_eq box27654_10_gram86_run (by decide +kernel)

def box27654_10_gram84 : Tree 12 := .split 3 0x954050715470 1 7 (-71901190225741) box27654_10_gram85 box27654_10_gram86
private theorem box27654_10_gram84_checked : box27654_10_gram84.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram66_right = true :=
  Tree.checkToFrom_split_eq box27654_10_gram84_run box27654_10_gram84_left_eq box27654_10_gram84_right_eq box27654_10_gram85_checked box27654_10_gram86_checked

def box27654_10_gram66 : Tree 12 := .split 0 0x0 0 7 (138488627615713) box27654_10_gram67 box27654_10_gram84
private theorem box27654_10_gram66_checked : box27654_10_gram66.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram65_left = true :=
  Tree.checkToFrom_split_eq box27654_10_gram66_run box27654_10_gram66_left_eq box27654_10_gram66_right_eq box27654_10_gram67_checked box27654_10_gram84_checked

private def box27654_10_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram65_right.bind (run row27654Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27654_10_gram87_run0 : Option (Grid 12) := box27654_10_gram87_run0Rows.map Grid.ofRows
private theorem box27654_10_gram87_run0_eq : (box27654_10_gram65_right.bind (run row27654Orientation.signs 1 0x7541)) = box27654_10_gram87_run0 := by decide +kernel

private theorem box27654_10_gram87_run : box27654_10_gram65_right.bind (run row27654Orientation.signs 1 0x7541) = box27654_10_gram87_run0 :=
  box27654_10_gram87_run0_eq

def box27654_10_gram87 : Tree 12 := .close 1 0x7541
private theorem box27654_10_gram87_checked : box27654_10_gram87.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram65_right = true :=
  Tree.checkToFrom_close_eq box27654_10_gram87_run (by decide +kernel)

def box27654_10_gram65 : Tree 12 := .split 0 0x0 1 7 (-56069366438577) box27654_10_gram66 box27654_10_gram87
private theorem box27654_10_gram65_checked : box27654_10_gram65.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram64_left = true :=
  Tree.checkToFrom_split_eq box27654_10_gram65_run box27654_10_gram65_left_eq box27654_10_gram65_right_eq box27654_10_gram66_checked box27654_10_gram87_checked

private def box27654_10_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram64_right.bind (run row27654Orientation.signs 1 0x5470))).map Grid.toRows)
private def box27654_10_gram88_run0 : Option (Grid 12) := box27654_10_gram88_run0Rows.map Grid.ofRows
private theorem box27654_10_gram88_run0_eq : (box27654_10_gram64_right.bind (run row27654Orientation.signs 1 0x5470)) = box27654_10_gram88_run0 := by decide +kernel

private theorem box27654_10_gram88_run : box27654_10_gram64_right.bind (run row27654Orientation.signs 1 0x5470) = box27654_10_gram88_run0 :=
  box27654_10_gram88_run0_eq

def box27654_10_gram88 : Tree 12 := .close 1 0x5470
private theorem box27654_10_gram88_checked : box27654_10_gram88.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram64_right = true :=
  Tree.checkToFrom_close_eq box27654_10_gram88_run (by decide +kernel)

def box27654_10_gram64 : Tree 12 := .split 2 0xb1745471 0 7 (159872813671207) box27654_10_gram65 box27654_10_gram88
private theorem box27654_10_gram64_checked : box27654_10_gram64.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram62_right = true :=
  Tree.checkToFrom_split_eq box27654_10_gram64_run box27654_10_gram64_left_eq box27654_10_gram64_right_eq box27654_10_gram65_checked box27654_10_gram88_checked

def box27654_10_gram62 : Tree 12 := .split 0 0x0 1 7 (-87733014012904) box27654_10_gram63 box27654_10_gram64
theorem box27654_10_gram62_checked : box27654_10_gram62.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27654_10_gram62_run box27654_10_gram62_left_eq box27654_10_gram62_right_eq box27654_10_gram63_checked box27654_10_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

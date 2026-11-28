module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30654 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30654_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30654Pattern row30654Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box30654_12_start : Option (Grid 12) := box30654_12_startRows.map Grid.ofRows
private theorem box30654_12_start_eq : (some (angleStart row30654Pattern row30654Cuts (208221114021707, 208590549928640))) = box30654_12_start := by decide +kernel

private def box30654_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_start.bind (run row30654Orientation.signs 2 0x53b842a7))).map Grid.toRows)
private def box30654_12_gram0_run0 : Option (Grid 12) := box30654_12_gram0_run0Rows.map Grid.ofRows
private theorem box30654_12_gram0_run0_eq : (box30654_12_start.bind (run row30654Orientation.signs 2 0x53b842a7)) = box30654_12_gram0_run0 := by decide +kernel

private theorem box30654_12_gram0_run : box30654_12_start.bind (run row30654Orientation.signs 2 0x53b842a7) = box30654_12_gram0_run0 :=
  box30654_12_gram0_run0_eq

private def box30654_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram0_run0 0 0 6 7 (115134239152676) false).map Grid.toRows)
private def box30654_12_gram0_left : Option (Grid 12) := box30654_12_gram0_leftRows.map Grid.ofRows
private theorem box30654_12_gram0_left_eq : splitChild? row30654Orientation.signs box30654_12_gram0_run0 0 0 6 7 (115134239152676) false = box30654_12_gram0_left := by decide +kernel

private def box30654_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram0_run0 0 0 6 7 (115134239152676) true).map Grid.toRows)
private def box30654_12_gram0_right : Option (Grid 12) := box30654_12_gram0_rightRows.map Grid.ofRows
private theorem box30654_12_gram0_right_eq : splitChild? row30654Orientation.signs box30654_12_gram0_run0 0 0 6 7 (115134239152676) true = box30654_12_gram0_right := by decide +kernel

private def box30654_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram0_left.bind (run row30654Orientation.signs 1 0x6472))).map Grid.toRows)
private def box30654_12_gram1_run0 : Option (Grid 12) := box30654_12_gram1_run0Rows.map Grid.ofRows
private theorem box30654_12_gram1_run0_eq : (box30654_12_gram0_left.bind (run row30654Orientation.signs 1 0x6472)) = box30654_12_gram1_run0 := by decide +kernel

private theorem box30654_12_gram1_run : box30654_12_gram0_left.bind (run row30654Orientation.signs 1 0x6472) = box30654_12_gram1_run0 :=
  box30654_12_gram1_run0_eq

private def box30654_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram1_run0 0 0 6 8 (-115134239152676) false).map Grid.toRows)
private def box30654_12_gram1_left : Option (Grid 12) := box30654_12_gram1_leftRows.map Grid.ofRows
private theorem box30654_12_gram1_left_eq : splitChild? row30654Orientation.signs box30654_12_gram1_run0 0 0 6 8 (-115134239152676) false = box30654_12_gram1_left := by decide +kernel

private def box30654_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram1_run0 0 0 6 8 (-115134239152676) true).map Grid.toRows)
private def box30654_12_gram1_right : Option (Grid 12) := box30654_12_gram1_rightRows.map Grid.ofRows
private theorem box30654_12_gram1_right_eq : splitChild? row30654Orientation.signs box30654_12_gram1_run0 0 0 6 8 (-115134239152676) true = box30654_12_gram1_right := by decide +kernel

private def box30654_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram1_left.bind (run row30654Orientation.signs 4 0xa384847263b882a6))).map Grid.toRows)
private def box30654_12_gram2_run0 : Option (Grid 12) := box30654_12_gram2_run0Rows.map Grid.ofRows
private theorem box30654_12_gram2_run0_eq : (box30654_12_gram1_left.bind (run row30654Orientation.signs 4 0xa384847263b882a6)) = box30654_12_gram2_run0 := by decide +kernel

private theorem box30654_12_gram2_run : box30654_12_gram1_left.bind (run row30654Orientation.signs 4 0xa384847263b882a6) = box30654_12_gram2_run0 :=
  box30654_12_gram2_run0_eq

private def box30654_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram2_run0 0 0 6 7 (70861200318567) false).map Grid.toRows)
private def box30654_12_gram2_left : Option (Grid 12) := box30654_12_gram2_leftRows.map Grid.ofRows
private theorem box30654_12_gram2_left_eq : splitChild? row30654Orientation.signs box30654_12_gram2_run0 0 0 6 7 (70861200318567) false = box30654_12_gram2_left := by decide +kernel

private def box30654_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram2_run0 0 0 6 7 (70861200318567) true).map Grid.toRows)
private def box30654_12_gram2_right : Option (Grid 12) := box30654_12_gram2_rightRows.map Grid.ofRows
private theorem box30654_12_gram2_right_eq : splitChild? row30654Orientation.signs box30654_12_gram2_run0 0 0 6 7 (70861200318567) true = box30654_12_gram2_right := by decide +kernel

private def box30654_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram2_left.bind (run row30654Orientation.signs 4 0xb762b27676b2b276))).map Grid.toRows)
private def box30654_12_gram3_run0 : Option (Grid 12) := box30654_12_gram3_run0Rows.map Grid.ofRows
private theorem box30654_12_gram3_run0_eq : (box30654_12_gram2_left.bind (run row30654Orientation.signs 4 0xb762b27676b2b276)) = box30654_12_gram3_run0 := by decide +kernel

private theorem box30654_12_gram3_run : box30654_12_gram2_left.bind (run row30654Orientation.signs 4 0xb762b27676b2b276) = box30654_12_gram3_run0 :=
  box30654_12_gram3_run0_eq

def box30654_12_gram3 : Tree 12 := .close 4 0xb762b27676b2b276
private theorem box30654_12_gram3_checked : box30654_12_gram3.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box30654_12_gram3_run (by decide +kernel)

private def box30654_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram2_right.bind (run row30654Orientation.signs 32 0xa863865363b853b863a853a8a3b6ba86a586b386ba8586b3b86363a8a586b38686b3b56363a8a36586b363a8a365a384847664b7b46263a886a764a7a576b276))).map Grid.toRows)
private def box30654_12_gram4_run0 : Option (Grid 12) := box30654_12_gram4_run0Rows.map Grid.ofRows
private theorem box30654_12_gram4_run0_eq : (box30654_12_gram2_right.bind (run row30654Orientation.signs 32 0xa863865363b853b863a853a8a3b6ba86a586b386ba8586b3b86363a8a586b38686b3b56363a8a36586b363a8a365a384847664b7b46263a886a764a7a576b276)) = box30654_12_gram4_run0 := by decide +kernel

private theorem box30654_12_gram4_run : box30654_12_gram2_right.bind (run row30654Orientation.signs 32 0xa863865363b853b863a853a8a3b6ba86a586b386ba8586b3b86363a8a586b38686b3b56363a8a36586b363a8a365a384847664b7b46263a886a764a7a576b276) = box30654_12_gram4_run0 :=
  box30654_12_gram4_run0_eq

def box30654_12_gram4 : Tree 12 := .close 32 0xa863865363b853b863a853a8a3b6ba86a586b386ba8586b3b86363a8a586b38686b3b56363a8a36586b363a8a365a384847664b7b46263a886a764a7a576b276
private theorem box30654_12_gram4_checked : box30654_12_gram4.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box30654_12_gram4_run (by decide +kernel)

def box30654_12_gram2 : Tree 12 := .split 4 0xa384847263b882a6 6 7 (70861200318567) box30654_12_gram3 box30654_12_gram4
private theorem box30654_12_gram2_checked : box30654_12_gram2.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box30654_12_gram2_run box30654_12_gram2_left_eq box30654_12_gram2_right_eq box30654_12_gram3_checked box30654_12_gram4_checked

private def box30654_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram1_right.bind (run row30654Orientation.signs 1 0x6385))).map Grid.toRows)
private def box30654_12_gram5_run0 : Option (Grid 12) := box30654_12_gram5_run0Rows.map Grid.ofRows
private theorem box30654_12_gram5_run0_eq : (box30654_12_gram1_right.bind (run row30654Orientation.signs 1 0x6385)) = box30654_12_gram5_run0 := by decide +kernel

private theorem box30654_12_gram5_run : box30654_12_gram1_right.bind (run row30654Orientation.signs 1 0x6385) = box30654_12_gram5_run0 :=
  box30654_12_gram5_run0_eq

private def box30654_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram5_run0 0 0 6 7 (70861200318567) false).map Grid.toRows)
private def box30654_12_gram5_left : Option (Grid 12) := box30654_12_gram5_leftRows.map Grid.ofRows
private theorem box30654_12_gram5_left_eq : splitChild? row30654Orientation.signs box30654_12_gram5_run0 0 0 6 7 (70861200318567) false = box30654_12_gram5_left := by decide +kernel

private def box30654_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram5_run0 0 0 6 7 (70861200318567) true).map Grid.toRows)
private def box30654_12_gram5_right : Option (Grid 12) := box30654_12_gram5_rightRows.map Grid.ofRows
private theorem box30654_12_gram5_right_eq : splitChild? row30654Orientation.signs box30654_12_gram5_run0 0 0 6 7 (70861200318567) true = box30654_12_gram5_right := by decide +kernel

private def box30654_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram5_left.bind (run row30654Orientation.signs 4 0xb762b27676b2b276))).map Grid.toRows)
private def box30654_12_gram6_run0 : Option (Grid 12) := box30654_12_gram6_run0Rows.map Grid.ofRows
private theorem box30654_12_gram6_run0_eq : (box30654_12_gram5_left.bind (run row30654Orientation.signs 4 0xb762b27676b2b276)) = box30654_12_gram6_run0 := by decide +kernel

private theorem box30654_12_gram6_run : box30654_12_gram5_left.bind (run row30654Orientation.signs 4 0xb762b27676b2b276) = box30654_12_gram6_run0 :=
  box30654_12_gram6_run0_eq

def box30654_12_gram6 : Tree 12 := .close 4 0xb762b27676b2b276
private theorem box30654_12_gram6_checked : box30654_12_gram6.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box30654_12_gram6_run (by decide +kernel)

private def box30654_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram5_right.bind (run row30654Orientation.signs 3 0xb46264a7b276))).map Grid.toRows)
private def box30654_12_gram7_run0 : Option (Grid 12) := box30654_12_gram7_run0Rows.map Grid.ofRows
private theorem box30654_12_gram7_run0_eq : (box30654_12_gram5_right.bind (run row30654Orientation.signs 3 0xb46264a7b276)) = box30654_12_gram7_run0 := by decide +kernel

private theorem box30654_12_gram7_run : box30654_12_gram5_right.bind (run row30654Orientation.signs 3 0xb46264a7b276) = box30654_12_gram7_run0 :=
  box30654_12_gram7_run0_eq

private def box30654_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram7_run0 0 0 6 8 (-70861200318567) false).map Grid.toRows)
private def box30654_12_gram7_left : Option (Grid 12) := box30654_12_gram7_leftRows.map Grid.ofRows
private theorem box30654_12_gram7_left_eq : splitChild? row30654Orientation.signs box30654_12_gram7_run0 0 0 6 8 (-70861200318567) false = box30654_12_gram7_left := by decide +kernel

private def box30654_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram7_run0 0 0 6 8 (-70861200318567) true).map Grid.toRows)
private def box30654_12_gram7_right : Option (Grid 12) := box30654_12_gram7_rightRows.map Grid.ofRows
private theorem box30654_12_gram7_right_eq : splitChild? row30654Orientation.signs box30654_12_gram7_run0 0 0 6 8 (-70861200318567) true = box30654_12_gram7_right := by decide +kernel

private def box30654_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram7_left.bind (run row30654Orientation.signs 3 0xa36563b8a586))).map Grid.toRows)
private def box30654_12_gram8_run0 : Option (Grid 12) := box30654_12_gram8_run0Rows.map Grid.ofRows
private theorem box30654_12_gram8_run0_eq : (box30654_12_gram7_left.bind (run row30654Orientation.signs 3 0xa36563b8a586)) = box30654_12_gram8_run0 := by decide +kernel

private theorem box30654_12_gram8_run : box30654_12_gram7_left.bind (run row30654Orientation.signs 3 0xa36563b8a586) = box30654_12_gram8_run0 :=
  box30654_12_gram8_run0_eq

private def box30654_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram8_run0 0 0 6 7 (92997719735621) false).map Grid.toRows)
private def box30654_12_gram8_left : Option (Grid 12) := box30654_12_gram8_leftRows.map Grid.ofRows
private theorem box30654_12_gram8_left_eq : splitChild? row30654Orientation.signs box30654_12_gram8_run0 0 0 6 7 (92997719735621) false = box30654_12_gram8_left := by decide +kernel

private def box30654_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram8_run0 0 0 6 7 (92997719735621) true).map Grid.toRows)
private def box30654_12_gram8_right : Option (Grid 12) := box30654_12_gram8_rightRows.map Grid.ofRows
private theorem box30654_12_gram8_right_eq : splitChild? row30654Orientation.signs box30654_12_gram8_run0 0 0 6 7 (92997719735621) true = box30654_12_gram8_right := by decide +kernel

private def box30654_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram8_left.bind (run row30654Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30654_12_gram9_run0 : Option (Grid 12) := box30654_12_gram9_run0Rows.map Grid.ofRows
private theorem box30654_12_gram9_run0_eq : (box30654_12_gram8_left.bind (run row30654Orientation.signs 1 0xb276)) = box30654_12_gram9_run0 := by decide +kernel

private theorem box30654_12_gram9_run : box30654_12_gram8_left.bind (run row30654Orientation.signs 1 0xb276) = box30654_12_gram9_run0 :=
  box30654_12_gram9_run0_eq

private def box30654_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram9_run0 0 0 6 8 (-92997719735622) false).map Grid.toRows)
private def box30654_12_gram9_left : Option (Grid 12) := box30654_12_gram9_leftRows.map Grid.ofRows
private theorem box30654_12_gram9_left_eq : splitChild? row30654Orientation.signs box30654_12_gram9_run0 0 0 6 8 (-92997719735622) false = box30654_12_gram9_left := by decide +kernel

private def box30654_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram9_run0 0 0 6 8 (-92997719735622) true).map Grid.toRows)
private def box30654_12_gram9_right : Option (Grid 12) := box30654_12_gram9_rightRows.map Grid.ofRows
private theorem box30654_12_gram9_right_eq : splitChild? row30654Orientation.signs box30654_12_gram9_run0 0 0 6 8 (-92997719735622) true = box30654_12_gram9_right := by decide +kernel

private def box30654_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram9_left.bind (run row30654Orientation.signs 10 0xba5353b863a853a8ba85a365b86363b863a8a586))).map Grid.toRows)
private def box30654_12_gram10_run0 : Option (Grid 12) := box30654_12_gram10_run0Rows.map Grid.ofRows
private theorem box30654_12_gram10_run0_eq : (box30654_12_gram9_left.bind (run row30654Orientation.signs 10 0xba5353b863a853a8ba85a365b86363b863a8a586)) = box30654_12_gram10_run0 := by decide +kernel

private theorem box30654_12_gram10_run : box30654_12_gram9_left.bind (run row30654Orientation.signs 10 0xba5353b863a853a8ba85a365b86363b863a8a586) = box30654_12_gram10_run0 :=
  box30654_12_gram10_run0_eq

private def box30654_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram10_run0 0 0 6 7 (81929460027094) false).map Grid.toRows)
private def box30654_12_gram10_left : Option (Grid 12) := box30654_12_gram10_leftRows.map Grid.ofRows
private theorem box30654_12_gram10_left_eq : splitChild? row30654Orientation.signs box30654_12_gram10_run0 0 0 6 7 (81929460027094) false = box30654_12_gram10_left := by decide +kernel

private def box30654_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram10_run0 0 0 6 7 (81929460027094) true).map Grid.toRows)
private def box30654_12_gram10_right : Option (Grid 12) := box30654_12_gram10_rightRows.map Grid.ofRows
private theorem box30654_12_gram10_right_eq : splitChild? row30654Orientation.signs box30654_12_gram10_run0 0 0 6 7 (81929460027094) true = box30654_12_gram10_right := by decide +kernel

private def box30654_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram10_left.bind (run row30654Orientation.signs 13 0xb0626072703273b632b663b8b8638053a4b9b3a964b7ba76b276))).map Grid.toRows)
private def box30654_12_gram11_run0 : Option (Grid 12) := box30654_12_gram11_run0Rows.map Grid.ofRows
private theorem box30654_12_gram11_run0_eq : (box30654_12_gram10_left.bind (run row30654Orientation.signs 13 0xb0626072703273b632b663b8b8638053a4b9b3a964b7ba76b276)) = box30654_12_gram11_run0 := by decide +kernel

private theorem box30654_12_gram11_run : box30654_12_gram10_left.bind (run row30654Orientation.signs 13 0xb0626072703273b632b663b8b8638053a4b9b3a964b7ba76b276) = box30654_12_gram11_run0 :=
  box30654_12_gram11_run0_eq

private def box30654_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram11_run0 0 0 6 8 (-104065979444149) false).map Grid.toRows)
private def box30654_12_gram11_left : Option (Grid 12) := box30654_12_gram11_leftRows.map Grid.ofRows
private theorem box30654_12_gram11_left_eq : splitChild? row30654Orientation.signs box30654_12_gram11_run0 0 0 6 8 (-104065979444149) false = box30654_12_gram11_left := by decide +kernel

private def box30654_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram11_run0 0 0 6 8 (-104065979444149) true).map Grid.toRows)
private def box30654_12_gram11_right : Option (Grid 12) := box30654_12_gram11_rightRows.map Grid.ofRows
private theorem box30654_12_gram11_right_eq : splitChild? row30654Orientation.signs box30654_12_gram11_run0 0 0 6 8 (-104065979444149) true = box30654_12_gram11_right := by decide +kernel

private def box30654_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram11_left.bind (run row30654Orientation.signs 32 0xa421a13021303120a3b632b6ba86a175317571a421a47563a043a0724051a4b9a3b673b6a2b6b38673864376ba85a175a165715450b3b8637563b08263b863a853a882b6b5a675a654a6ba86a786a586b38673868276b863))).map Grid.toRows)
private def box30654_12_gram12_run0 : Option (Grid 12) := box30654_12_gram12_run0Rows.map Grid.ofRows
private theorem box30654_12_gram12_run0_eq : (box30654_12_gram11_left.bind (run row30654Orientation.signs 32 0xa421a13021303120a3b632b6ba86a175317571a421a47563a043a0724051a4b9a3b673b6a2b6b38673864376ba85a175a165715450b3b8637563b08263b863a853a882b6b5a675a654a6ba86a786a586b38673868276b863)) = box30654_12_gram12_run0 := by decide +kernel

private def box30654_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram12_run0.bind (run row30654Orientation.signs 12 0xa421a13021303120a3b632b6ba86a175317571a421a47563))).map Grid.toRows)
private def box30654_12_gram12_run32 : Option (Grid 12) := box30654_12_gram12_run32Rows.map Grid.ofRows
private theorem box30654_12_gram12_run32_eq : (box30654_12_gram12_run0.bind (run row30654Orientation.signs 12 0xa421a13021303120a3b632b6ba86a175317571a421a47563)) = box30654_12_gram12_run32 := by decide +kernel

private theorem box30654_12_gram12_run : box30654_12_gram11_left.bind (run row30654Orientation.signs 44 0xa421a13021303120a3b632b6ba86a175317571a421a47563a043a0724051a4b9a3b673b6a2b6b38673864376ba85a175a165715450b3b8637563b08263b863a853a882b6b5a675a654a6ba86a786a586b38673868276b863) = box30654_12_gram12_run32 :=
  run_from_eq row30654Orientation.signs 32 12 0xa421a13021303120a3b632b6ba86a175317571a421a47563a043a0724051a4b9a3b673b6a2b6b38673864376ba85a175a165715450b3b8637563b08263b863a853a882b6b5a675a654a6ba86a786a586b38673868276b863 box30654_12_gram12_run0_eq (box30654_12_gram12_run32_eq)

def box30654_12_gram12 : Tree 12 := .close 44 0xa421a13021303120a3b632b6ba86a175317571a421a47563a043a0724051a4b9a3b673b6a2b6b38673864376ba85a175a165715450b3b8637563b08263b863a853a882b6b5a675a654a6ba86a786a586b38673868276b863
private theorem box30654_12_gram12_checked : box30654_12_gram12.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box30654_12_gram12_run (by decide +kernel)

private def box30654_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram11_right.bind (run row30654Orientation.signs 24 0xa043a0424051437650b3a093b082a3867386827680b3b082a4b9b3a963a853a8a2b682b6b5a654a6ba86a586b8768276))).map Grid.toRows)
private def box30654_12_gram13_run0 : Option (Grid 12) := box30654_12_gram13_run0Rows.map Grid.ofRows
private theorem box30654_12_gram13_run0_eq : (box30654_12_gram11_right.bind (run row30654Orientation.signs 24 0xa043a0424051437650b3a093b082a3867386827680b3b082a4b9b3a963a853a8a2b682b6b5a654a6ba86a586b8768276)) = box30654_12_gram13_run0 := by decide +kernel

private theorem box30654_12_gram13_run : box30654_12_gram11_right.bind (run row30654Orientation.signs 24 0xa043a0424051437650b3a093b082a3867386827680b3b082a4b9b3a963a853a8a2b682b6b5a654a6ba86a586b8768276) = box30654_12_gram13_run0 :=
  box30654_12_gram13_run0_eq

def box30654_12_gram13 : Tree 12 := .close 24 0xa043a0424051437650b3a093b082a3867386827680b3b082a4b9b3a963a853a8a2b682b6b5a654a6ba86a586b8768276
private theorem box30654_12_gram13_checked : box30654_12_gram13.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box30654_12_gram13_run (by decide +kernel)

def box30654_12_gram11 : Tree 12 := .split 13 0xb0626072703273b632b663b8b8638053a4b9b3a964b7ba76b276 6 8 (-104065979444149) box30654_12_gram12 box30654_12_gram13
private theorem box30654_12_gram11_checked : box30654_12_gram11.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box30654_12_gram11_run box30654_12_gram11_left_eq box30654_12_gram11_right_eq box30654_12_gram12_checked box30654_12_gram13_checked

private def box30654_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram10_right.bind (run row30654Orientation.signs 7 0xa4b964a7ba76b476a76464b7b276))).map Grid.toRows)
private def box30654_12_gram14_run0 : Option (Grid 12) := box30654_12_gram14_run0Rows.map Grid.ofRows
private theorem box30654_12_gram14_run0_eq : (box30654_12_gram10_right.bind (run row30654Orientation.signs 7 0xa4b964a7ba76b476a76464b7b276)) = box30654_12_gram14_run0 := by decide +kernel

private theorem box30654_12_gram14_run : box30654_12_gram10_right.bind (run row30654Orientation.signs 7 0xa4b964a7ba76b476a76464b7b276) = box30654_12_gram14_run0 :=
  box30654_12_gram14_run0_eq

private def box30654_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram14_run0 0 0 6 8 (-104065979444149) false).map Grid.toRows)
private def box30654_12_gram14_left : Option (Grid 12) := box30654_12_gram14_leftRows.map Grid.ofRows
private theorem box30654_12_gram14_left_eq : splitChild? row30654Orientation.signs box30654_12_gram14_run0 0 0 6 8 (-104065979444149) false = box30654_12_gram14_left := by decide +kernel

private def box30654_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram14_run0 0 0 6 8 (-104065979444149) true).map Grid.toRows)
private def box30654_12_gram14_right : Option (Grid 12) := box30654_12_gram14_rightRows.map Grid.ofRows
private theorem box30654_12_gram14_right_eq : splitChild? row30654Orientation.signs box30654_12_gram14_run0 0 0 6 8 (-104065979444149) true = box30654_12_gram14_right := by decide +kernel

private def box30654_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram14_left.bind (run row30654Orientation.signs 30 0xa4212130a2b632b6ba86b38631b5a175a165b184b17481547154b863b4638463b3a975b863b863a853a84387b5a654a6ba86a586758673868476b863))).map Grid.toRows)
private def box30654_12_gram15_run0 : Option (Grid 12) := box30654_12_gram15_run0Rows.map Grid.ofRows
private theorem box30654_12_gram15_run0_eq : (box30654_12_gram14_left.bind (run row30654Orientation.signs 30 0xa4212130a2b632b6ba86b38631b5a175a165b184b17481547154b863b4638463b3a975b863b863a853a84387b5a654a6ba86a586758673868476b863)) = box30654_12_gram15_run0 := by decide +kernel

private theorem box30654_12_gram15_run : box30654_12_gram14_left.bind (run row30654Orientation.signs 30 0xa4212130a2b632b6ba86b38631b5a175a165b184b17481547154b863b4638463b3a975b863b863a853a84387b5a654a6ba86a586758673868476b863) = box30654_12_gram15_run0 :=
  box30654_12_gram15_run0_eq

def box30654_12_gram15 : Tree 12 := .close 30 0xa4212130a2b632b6ba86b38631b5a175a165b184b17481547154b863b4638463b3a975b863b863a853a84387b5a654a6ba86a586758673868476b863
private theorem box30654_12_gram15_checked : box30654_12_gram15.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box30654_12_gram15_run (by decide +kernel)

private def box30654_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram14_right.bind (run row30654Orientation.signs 24 0x5431312032b654a6437621a47386a175a1657154a4b9b3a963b863a853a864a7a2b675a654a6ba86a786a5867586b876))).map Grid.toRows)
private def box30654_12_gram16_run0 : Option (Grid 12) := box30654_12_gram16_run0Rows.map Grid.ofRows
private theorem box30654_12_gram16_run0_eq : (box30654_12_gram14_right.bind (run row30654Orientation.signs 24 0x5431312032b654a6437621a47386a175a1657154a4b9b3a963b863a853a864a7a2b675a654a6ba86a786a5867586b876)) = box30654_12_gram16_run0 := by decide +kernel

private theorem box30654_12_gram16_run : box30654_12_gram14_right.bind (run row30654Orientation.signs 24 0x5431312032b654a6437621a47386a175a1657154a4b9b3a963b863a853a864a7a2b675a654a6ba86a786a5867586b876) = box30654_12_gram16_run0 :=
  box30654_12_gram16_run0_eq

def box30654_12_gram16 : Tree 12 := .close 24 0x5431312032b654a6437621a47386a175a1657154a4b9b3a963b863a853a864a7a2b675a654a6ba86a786a5867586b876
private theorem box30654_12_gram16_checked : box30654_12_gram16.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box30654_12_gram16_run (by decide +kernel)

def box30654_12_gram14 : Tree 12 := .split 7 0xa4b964a7ba76b476a76464b7b276 6 8 (-104065979444149) box30654_12_gram15 box30654_12_gram16
private theorem box30654_12_gram14_checked : box30654_12_gram14.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box30654_12_gram14_run box30654_12_gram14_left_eq box30654_12_gram14_right_eq box30654_12_gram15_checked box30654_12_gram16_checked

def box30654_12_gram10 : Tree 12 := .split 10 0xba5353b863a853a8ba85a365b86363b863a8a586 6 7 (81929460027094) box30654_12_gram11 box30654_12_gram14
private theorem box30654_12_gram10_checked : box30654_12_gram10.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box30654_12_gram10_run box30654_12_gram10_left_eq box30654_12_gram10_right_eq box30654_12_gram11_checked box30654_12_gram14_checked

private def box30654_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram9_right.bind (run row30654Orientation.signs 2 0xa365a586))).map Grid.toRows)
private def box30654_12_gram17_run0 : Option (Grid 12) := box30654_12_gram17_run0Rows.map Grid.ofRows
private theorem box30654_12_gram17_run0_eq : (box30654_12_gram9_right.bind (run row30654Orientation.signs 2 0xa365a586)) = box30654_12_gram17_run0 := by decide +kernel

private theorem box30654_12_gram17_run : box30654_12_gram9_right.bind (run row30654Orientation.signs 2 0xa365a586) = box30654_12_gram17_run0 :=
  box30654_12_gram17_run0_eq

private def box30654_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram17_run0 0 0 6 8 (-81929460027095) false).map Grid.toRows)
private def box30654_12_gram17_left : Option (Grid 12) := box30654_12_gram17_leftRows.map Grid.ofRows
private theorem box30654_12_gram17_left_eq : splitChild? row30654Orientation.signs box30654_12_gram17_run0 0 0 6 8 (-81929460027095) false = box30654_12_gram17_left := by decide +kernel

private def box30654_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram17_run0 0 0 6 8 (-81929460027095) true).map Grid.toRows)
private def box30654_12_gram17_right : Option (Grid 12) := box30654_12_gram17_rightRows.map Grid.ofRows
private theorem box30654_12_gram17_right_eq : splitChild? row30654Orientation.signs box30654_12_gram17_run0 0 0 6 8 (-81929460027095) true = box30654_12_gram17_right := by decide +kernel

private def box30654_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram17_left.bind (run row30654Orientation.signs 12 0xb3a9ba868053ba7263b863a853a882b675a6a786a586b876))).map Grid.toRows)
private def box30654_12_gram18_run0 : Option (Grid 12) := box30654_12_gram18_run0Rows.map Grid.ofRows
private theorem box30654_12_gram18_run0_eq : (box30654_12_gram17_left.bind (run row30654Orientation.signs 12 0xb3a9ba868053ba7263b863a853a882b675a6a786a586b876)) = box30654_12_gram18_run0 := by decide +kernel

private theorem box30654_12_gram18_run : box30654_12_gram17_left.bind (run row30654Orientation.signs 12 0xb3a9ba868053ba7263b863a853a882b675a6a786a586b876) = box30654_12_gram18_run0 :=
  box30654_12_gram18_run0_eq

private def box30654_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram18_run0 0 0 6 7 (81929460027094) false).map Grid.toRows)
private def box30654_12_gram18_left : Option (Grid 12) := box30654_12_gram18_leftRows.map Grid.ofRows
private theorem box30654_12_gram18_left_eq : splitChild? row30654Orientation.signs box30654_12_gram18_run0 0 0 6 7 (81929460027094) false = box30654_12_gram18_left := by decide +kernel

private def box30654_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram18_run0 0 0 6 7 (81929460027094) true).map Grid.toRows)
private def box30654_12_gram18_right : Option (Grid 12) := box30654_12_gram18_rightRows.map Grid.ofRows
private theorem box30654_12_gram18_right_eq : splitChild? row30654Orientation.signs box30654_12_gram18_run0 0 0 6 7 (81929460027094) true = box30654_12_gram18_right := by decide +kernel

private def box30654_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram18_left.bind (run row30654Orientation.signs 29 0xa420a0838042405180b350b3b08254a6a38680b3b082b0727032a4b9b3a964b764a742a7a2b632b6b5a6ba86a7867386b8768476b27682766472))).map Grid.toRows)
private def box30654_12_gram19_run0 : Option (Grid 12) := box30654_12_gram19_run0Rows.map Grid.ofRows
private theorem box30654_12_gram19_run0_eq : (box30654_12_gram18_left.bind (run row30654Orientation.signs 29 0xa420a0838042405180b350b3b08254a6a38680b3b082b0727032a4b9b3a964b764a742a7a2b632b6b5a6ba86a7867386b8768476b27682766472)) = box30654_12_gram19_run0 := by decide +kernel

private theorem box30654_12_gram19_run : box30654_12_gram18_left.bind (run row30654Orientation.signs 29 0xa420a0838042405180b350b3b08254a6a38680b3b082b0727032a4b9b3a964b764a742a7a2b632b6b5a6ba86a7867386b8768476b27682766472) = box30654_12_gram19_run0 :=
  box30654_12_gram19_run0_eq

def box30654_12_gram19 : Tree 12 := .close 29 0xa420a0838042405180b350b3b08254a6a38680b3b082b0727032a4b9b3a964b764a742a7a2b632b6b5a6ba86a7867386b8768476b27682766472
private theorem box30654_12_gram19_checked : box30654_12_gram19.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box30654_12_gram19_run (by decide +kernel)

private def box30654_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram18_right.bind (run row30654Orientation.signs 32 0x804240515041543140313120317571a421a480b350b3b082a175a174715480b3b082b072703232b654a6847643768053a4b9b3a963b853b864b742b764a742a7a2b6b5a6ba86a78675867386b876b2768276))).map Grid.toRows)
private def box30654_12_gram20_run0 : Option (Grid 12) := box30654_12_gram20_run0Rows.map Grid.ofRows
private theorem box30654_12_gram20_run0_eq : (box30654_12_gram18_right.bind (run row30654Orientation.signs 32 0x804240515041543140313120317571a421a480b350b3b082a175a174715480b3b082b072703232b654a6847643768053a4b9b3a963b853b864b742b764a742a7a2b6b5a6ba86a78675867386b876b2768276)) = box30654_12_gram20_run0 := by decide +kernel

private def box30654_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram20_run0.bind (run row30654Orientation.signs 9 0x804240515041543140313120317571a421a4))).map Grid.toRows)
private def box30654_12_gram20_run32 : Option (Grid 12) := box30654_12_gram20_run32Rows.map Grid.ofRows
private theorem box30654_12_gram20_run32_eq : (box30654_12_gram20_run0.bind (run row30654Orientation.signs 9 0x804240515041543140313120317571a421a4)) = box30654_12_gram20_run32 := by decide +kernel

private theorem box30654_12_gram20_run : box30654_12_gram18_right.bind (run row30654Orientation.signs 41 0x804240515041543140313120317571a421a480b350b3b082a175a174715480b3b082b072703232b654a6847643768053a4b9b3a963b853b864b742b764a742a7a2b6b5a6ba86a78675867386b876b2768276) = box30654_12_gram20_run32 :=
  run_from_eq row30654Orientation.signs 32 9 0x804240515041543140313120317571a421a480b350b3b082a175a174715480b3b082b072703232b654a6847643768053a4b9b3a963b853b864b742b764a742a7a2b6b5a6ba86a78675867386b876b2768276 box30654_12_gram20_run0_eq (box30654_12_gram20_run32_eq)

def box30654_12_gram20 : Tree 12 := .close 41 0x804240515041543140313120317571a421a480b350b3b082a175a174715480b3b082b072703232b654a6847643768053a4b9b3a963b853b864b742b764a742a7a2b6b5a6ba86a78675867386b876b2768276
private theorem box30654_12_gram20_checked : box30654_12_gram20.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box30654_12_gram20_run (by decide +kernel)

def box30654_12_gram18 : Tree 12 := .split 12 0xb3a9ba868053ba7263b863a853a882b675a6a786a586b876 6 7 (81929460027094) box30654_12_gram19 box30654_12_gram20
private theorem box30654_12_gram18_checked : box30654_12_gram18.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box30654_12_gram18_run box30654_12_gram18_left_eq box30654_12_gram18_right_eq box30654_12_gram19_checked box30654_12_gram20_checked

private def box30654_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram17_right.bind (run row30654Orientation.signs 11 0xb4a6ba868053ba7253b863a882b675a6a786a586b876))).map Grid.toRows)
private def box30654_12_gram21_run0 : Option (Grid 12) := box30654_12_gram21_run0Rows.map Grid.ofRows
private theorem box30654_12_gram21_run0_eq : (box30654_12_gram17_right.bind (run row30654Orientation.signs 11 0xb4a6ba868053ba7253b863a882b675a6a786a586b876)) = box30654_12_gram21_run0 := by decide +kernel

private theorem box30654_12_gram21_run : box30654_12_gram17_right.bind (run row30654Orientation.signs 11 0xb4a6ba868053ba7253b863a882b675a6a786a586b876) = box30654_12_gram21_run0 :=
  box30654_12_gram21_run0_eq

private def box30654_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram21_run0 0 0 6 7 (81929460027094) false).map Grid.toRows)
private def box30654_12_gram21_left : Option (Grid 12) := box30654_12_gram21_leftRows.map Grid.ofRows
private theorem box30654_12_gram21_left_eq : splitChild? row30654Orientation.signs box30654_12_gram21_run0 0 0 6 7 (81929460027094) false = box30654_12_gram21_left := by decide +kernel

private def box30654_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram21_run0 0 0 6 7 (81929460027094) true).map Grid.toRows)
private def box30654_12_gram21_right : Option (Grid 12) := box30654_12_gram21_rightRows.map Grid.ofRows
private theorem box30654_12_gram21_right_eq : splitChild? row30654Orientation.signs box30654_12_gram21_run0 0 0 6 7 (81929460027094) true = box30654_12_gram21_right := by decide +kernel

private def box30654_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram21_left.bind (run row30654Orientation.signs 32 0xb053b062604240515041608770a460a480b350b340a2b062b052a04240515041a0b5a06550b3a07370a240a26072b062b0525041a073607370a240a2a073708280b3a083b08280b3b082b062607254a6a38673867082a4b9b3a963b864b764a75287a2b6b5a6ba86a7867586b876b2768276))).map Grid.toRows)
private def box30654_12_gram22_run0 : Option (Grid 12) := box30654_12_gram22_run0Rows.map Grid.ofRows
private theorem box30654_12_gram22_run0_eq : (box30654_12_gram21_left.bind (run row30654Orientation.signs 32 0xb053b062604240515041608770a460a480b350b340a2b062b052a04240515041a0b5a06550b3a07370a240a26072b062b0525041a073607370a240a2a073708280b3a083b08280b3b082b062607254a6a38673867082a4b9b3a963b864b764a75287a2b6b5a6ba86a7867586b876b2768276)) = box30654_12_gram22_run0 := by decide +kernel

private def box30654_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram22_run0.bind (run row30654Orientation.signs 25 0xb053b062604240515041608770a460a480b350b340a2b062b052a04240515041a0b5a06550b3a07370a240a26072b062b052))).map Grid.toRows)
private def box30654_12_gram22_run32 : Option (Grid 12) := box30654_12_gram22_run32Rows.map Grid.ofRows
private theorem box30654_12_gram22_run32_eq : (box30654_12_gram22_run0.bind (run row30654Orientation.signs 25 0xb053b062604240515041608770a460a480b350b340a2b062b052a04240515041a0b5a06550b3a07370a240a26072b062b052)) = box30654_12_gram22_run32 := by decide +kernel

private theorem box30654_12_gram22_run : box30654_12_gram21_left.bind (run row30654Orientation.signs 57 0xb053b062604240515041608770a460a480b350b340a2b062b052a04240515041a0b5a06550b3a07370a240a26072b062b0525041a073607370a240a2a073708280b3a083b08280b3b082b062607254a6a38673867082a4b9b3a963b864b764a75287a2b6b5a6ba86a7867586b876b2768276) = box30654_12_gram22_run32 :=
  run_from_eq row30654Orientation.signs 32 25 0xb053b062604240515041608770a460a480b350b340a2b062b052a04240515041a0b5a06550b3a07370a240a26072b062b0525041a073607370a240a2a073708280b3a083b08280b3b082b062607254a6a38673867082a4b9b3a963b864b764a75287a2b6b5a6ba86a7867586b876b2768276 box30654_12_gram22_run0_eq (box30654_12_gram22_run32_eq)

def box30654_12_gram22 : Tree 12 := .close 57 0xb053b062604240515041608770a460a480b350b340a2b062b052a04240515041a0b5a06550b3a07370a240a26072b062b0525041a073607370a240a2a073708280b3a083b08280b3b082b062607254a6a38673867082a4b9b3a963b864b764a75287a2b6b5a6ba86a7867586b876b2768276
private theorem box30654_12_gram22_checked : box30654_12_gram22.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box30654_12_gram22_run (by decide +kernel)

private def box30654_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram21_right.bind (run row30654Orientation.signs 32 0x321021b731b571b4b174b1537153b152523121303120321031b521a4b184b163a14361433120a1758175317571a421a4a175b174a174715432b654a6a38673864386b4768476a4b9b3a963b864b742b764a7a2b6b5a6ba86a78675865286b876b2768276))).map Grid.toRows)
private def box30654_12_gram23_run0 : Option (Grid 12) := box30654_12_gram23_run0Rows.map Grid.ofRows
private theorem box30654_12_gram23_run0_eq : (box30654_12_gram21_right.bind (run row30654Orientation.signs 32 0x321021b731b571b4b174b1537153b152523121303120321031b521a4b184b163a14361433120a1758175317571a421a4a175b174a174715432b654a6a38673864386b4768476a4b9b3a963b864b742b764a7a2b6b5a6ba86a78675865286b876b2768276)) = box30654_12_gram23_run0 := by decide +kernel

private def box30654_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram23_run0.bind (run row30654Orientation.signs 18 0x321021b731b571b4b174b1537153b152523121303120321031b521a4b184b163a1436143))).map Grid.toRows)
private def box30654_12_gram23_run32 : Option (Grid 12) := box30654_12_gram23_run32Rows.map Grid.ofRows
private theorem box30654_12_gram23_run32_eq : (box30654_12_gram23_run0.bind (run row30654Orientation.signs 18 0x321021b731b571b4b174b1537153b152523121303120321031b521a4b184b163a1436143)) = box30654_12_gram23_run32 := by decide +kernel

private theorem box30654_12_gram23_run : box30654_12_gram21_right.bind (run row30654Orientation.signs 50 0x321021b731b571b4b174b1537153b152523121303120321031b521a4b184b163a14361433120a1758175317571a421a4a175b174a174715432b654a6a38673864386b4768476a4b9b3a963b864b742b764a7a2b6b5a6ba86a78675865286b876b2768276) = box30654_12_gram23_run32 :=
  run_from_eq row30654Orientation.signs 32 18 0x321021b731b571b4b174b1537153b152523121303120321031b521a4b184b163a14361433120a1758175317571a421a4a175b174a174715432b654a6a38673864386b4768476a4b9b3a963b864b742b764a7a2b6b5a6ba86a78675865286b876b2768276 box30654_12_gram23_run0_eq (box30654_12_gram23_run32_eq)

def box30654_12_gram23 : Tree 12 := .close 50 0x321021b731b571b4b174b1537153b152523121303120321031b521a4b184b163a14361433120a1758175317571a421a4a175b174a174715432b654a6a38673864386b4768476a4b9b3a963b864b742b764a7a2b6b5a6ba86a78675865286b876b2768276
private theorem box30654_12_gram23_checked : box30654_12_gram23.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box30654_12_gram23_run (by decide +kernel)

def box30654_12_gram21 : Tree 12 := .split 11 0xb4a6ba868053ba7253b863a882b675a6a786a586b876 6 7 (81929460027094) box30654_12_gram22 box30654_12_gram23
private theorem box30654_12_gram21_checked : box30654_12_gram21.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box30654_12_gram21_run box30654_12_gram21_left_eq box30654_12_gram21_right_eq box30654_12_gram22_checked box30654_12_gram23_checked

def box30654_12_gram17 : Tree 12 := .split 2 0xa365a586 6 8 (-81929460027095) box30654_12_gram18 box30654_12_gram21
private theorem box30654_12_gram17_checked : box30654_12_gram17.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box30654_12_gram17_run box30654_12_gram17_left_eq box30654_12_gram17_right_eq box30654_12_gram18_checked box30654_12_gram21_checked

def box30654_12_gram9 : Tree 12 := .split 1 0xb276 6 8 (-92997719735622) box30654_12_gram10 box30654_12_gram17
private theorem box30654_12_gram9_checked : box30654_12_gram9.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box30654_12_gram9_run box30654_12_gram9_left_eq box30654_12_gram9_right_eq box30654_12_gram10_checked box30654_12_gram17_checked

private def box30654_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram8_right.bind (run row30654Orientation.signs 14 0xba76ba4242b796a742a7ba74a7649764b46264b742b796a764a7b276))).map Grid.toRows)
private def box30654_12_gram24_run0 : Option (Grid 12) := box30654_12_gram24_run0Rows.map Grid.ofRows
private theorem box30654_12_gram24_run0_eq : (box30654_12_gram8_right.bind (run row30654Orientation.signs 14 0xba76ba4242b796a742a7ba74a7649764b46264b742b796a764a7b276)) = box30654_12_gram24_run0 := by decide +kernel

private theorem box30654_12_gram24_run : box30654_12_gram8_right.bind (run row30654Orientation.signs 14 0xba76ba4242b796a742a7ba74a7649764b46264b742b796a764a7b276) = box30654_12_gram24_run0 :=
  box30654_12_gram24_run0_eq

private def box30654_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram24_run0 0 0 6 8 (-92997719735622) false).map Grid.toRows)
private def box30654_12_gram24_left : Option (Grid 12) := box30654_12_gram24_leftRows.map Grid.ofRows
private theorem box30654_12_gram24_left_eq : splitChild? row30654Orientation.signs box30654_12_gram24_run0 0 0 6 8 (-92997719735622) false = box30654_12_gram24_left := by decide +kernel

private def box30654_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram24_run0 0 0 6 8 (-92997719735622) true).map Grid.toRows)
private def box30654_12_gram24_right : Option (Grid 12) := box30654_12_gram24_rightRows.map Grid.ofRows
private theorem box30654_12_gram24_right_eq : splitChild? row30654Orientation.signs box30654_12_gram24_run0 0 0 6 8 (-92997719735622) true = box30654_12_gram24_right := by decide +kernel

private def box30654_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram24_left.bind (run row30654Orientation.signs 14 0x8073703232b67364b3a963b873864386a365b86363a853a8a5868476))).map Grid.toRows)
private def box30654_12_gram25_run0 : Option (Grid 12) := box30654_12_gram25_run0Rows.map Grid.ofRows
private theorem box30654_12_gram25_run0_eq : (box30654_12_gram24_left.bind (run row30654Orientation.signs 14 0x8073703232b67364b3a963b873864386a365b86363a853a8a5868476)) = box30654_12_gram25_run0 := by decide +kernel

private theorem box30654_12_gram25_run : box30654_12_gram24_left.bind (run row30654Orientation.signs 14 0x8073703232b67364b3a963b873864386a365b86363a853a8a5868476) = box30654_12_gram25_run0 :=
  box30654_12_gram25_run0_eq

private def box30654_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram25_run0 0 0 6 7 (104065979444148) false).map Grid.toRows)
private def box30654_12_gram25_left : Option (Grid 12) := box30654_12_gram25_leftRows.map Grid.ofRows
private theorem box30654_12_gram25_left_eq : splitChild? row30654Orientation.signs box30654_12_gram25_run0 0 0 6 7 (104065979444148) false = box30654_12_gram25_left := by decide +kernel

private def box30654_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram25_run0 0 0 6 7 (104065979444148) true).map Grid.toRows)
private def box30654_12_gram25_right : Option (Grid 12) := box30654_12_gram25_rightRows.map Grid.ofRows
private theorem box30654_12_gram25_right_eq : splitChild? row30654Orientation.signs box30654_12_gram25_run0 0 0 6 7 (104065979444148) true = box30654_12_gram25_right := by decide +kernel

private def box30654_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram25_left.bind (run row30654Orientation.signs 20 0x60436042405164a7438754a68476a76450b3b082b072a4b9b3a964b742b7b5a67386ba76b2768276))).map Grid.toRows)
private def box30654_12_gram26_run0 : Option (Grid 12) := box30654_12_gram26_run0Rows.map Grid.ofRows
private theorem box30654_12_gram26_run0_eq : (box30654_12_gram25_left.bind (run row30654Orientation.signs 20 0x60436042405164a7438754a68476a76450b3b082b072a4b9b3a964b742b7b5a67386ba76b2768276)) = box30654_12_gram26_run0 := by decide +kernel

private theorem box30654_12_gram26_run : box30654_12_gram25_left.bind (run row30654Orientation.signs 20 0x60436042405164a7438754a68476a76450b3b082b072a4b9b3a964b742b7b5a67386ba76b2768276) = box30654_12_gram26_run0 :=
  box30654_12_gram26_run0_eq

def box30654_12_gram26 : Tree 12 := .close 20 0x60436042405164a7438754a68476a76450b3b082b072a4b9b3a964b742b7b5a67386ba76b2768276
private theorem box30654_12_gram26_checked : box30654_12_gram26.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box30654_12_gram26_run (by decide +kernel)

private def box30654_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram25_right.bind (run row30654Orientation.signs 15 0x3097738663a4a3949764a4b964b796a764a743877386ba768476a7649764))).map Grid.toRows)
private def box30654_12_gram27_run0 : Option (Grid 12) := box30654_12_gram27_run0Rows.map Grid.ofRows
private theorem box30654_12_gram27_run0_eq : (box30654_12_gram25_right.bind (run row30654Orientation.signs 15 0x3097738663a4a3949764a4b964b796a764a743877386ba768476a7649764)) = box30654_12_gram27_run0 := by decide +kernel

private theorem box30654_12_gram27_run : box30654_12_gram25_right.bind (run row30654Orientation.signs 15 0x3097738663a4a3949764a4b964b796a764a743877386ba768476a7649764) = box30654_12_gram27_run0 :=
  box30654_12_gram27_run0_eq

def box30654_12_gram27 : Tree 12 := .close 15 0x3097738663a4a3949764a4b964b796a764a743877386ba768476a7649764
private theorem box30654_12_gram27_checked : box30654_12_gram27.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box30654_12_gram27_run (by decide +kernel)

def box30654_12_gram25 : Tree 12 := .split 14 0x8073703232b67364b3a963b873864386a365b86363a853a8a5868476 6 7 (104065979444148) box30654_12_gram26 box30654_12_gram27
private theorem box30654_12_gram25_checked : box30654_12_gram25.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box30654_12_gram25_run box30654_12_gram25_left_eq box30654_12_gram25_right_eq box30654_12_gram26_checked box30654_12_gram27_checked

private def box30654_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram24_right.bind (run row30654Orientation.signs 1 0xa586))).map Grid.toRows)
private def box30654_12_gram28_run0 : Option (Grid 12) := box30654_12_gram28_run0Rows.map Grid.ofRows
private theorem box30654_12_gram28_run0_eq : (box30654_12_gram24_right.bind (run row30654Orientation.signs 1 0xa586)) = box30654_12_gram28_run0 := by decide +kernel

private theorem box30654_12_gram28_run : box30654_12_gram24_right.bind (run row30654Orientation.signs 1 0xa586) = box30654_12_gram28_run0 :=
  box30654_12_gram28_run0_eq

private def box30654_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram28_run0 0 0 6 7 (104065979444148) false).map Grid.toRows)
private def box30654_12_gram28_left : Option (Grid 12) := box30654_12_gram28_leftRows.map Grid.ofRows
private theorem box30654_12_gram28_left_eq : splitChild? row30654Orientation.signs box30654_12_gram28_run0 0 0 6 7 (104065979444148) false = box30654_12_gram28_left := by decide +kernel

private def box30654_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram28_run0 0 0 6 7 (104065979444148) true).map Grid.toRows)
private def box30654_12_gram28_right : Option (Grid 12) := box30654_12_gram28_rightRows.map Grid.ofRows
private theorem box30654_12_gram28_right_eq : splitChild? row30654Orientation.signs box30654_12_gram28_run0 0 0 6 7 (104065979444148) true = box30654_12_gram28_right := by decide +kernel

private def box30654_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram28_left.bind (run row30654Orientation.signs 8 0xa4b9b3a964b742b7a2b6ba76b2767364))).map Grid.toRows)
private def box30654_12_gram29_run0 : Option (Grid 12) := box30654_12_gram29_run0Rows.map Grid.ofRows
private theorem box30654_12_gram29_run0_eq : (box30654_12_gram28_left.bind (run row30654Orientation.signs 8 0xa4b9b3a964b742b7a2b6ba76b2767364)) = box30654_12_gram29_run0 := by decide +kernel

private theorem box30654_12_gram29_run : box30654_12_gram28_left.bind (run row30654Orientation.signs 8 0xa4b9b3a964b742b7a2b6ba76b2767364) = box30654_12_gram29_run0 :=
  box30654_12_gram29_run0_eq

private def box30654_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram29_run0 0 0 6 8 (-81929460027095) false).map Grid.toRows)
private def box30654_12_gram29_left : Option (Grid 12) := box30654_12_gram29_leftRows.map Grid.ofRows
private theorem box30654_12_gram29_left_eq : splitChild? row30654Orientation.signs box30654_12_gram29_run0 0 0 6 8 (-81929460027095) false = box30654_12_gram29_left := by decide +kernel

private def box30654_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram29_run0 0 0 6 8 (-81929460027095) true).map Grid.toRows)
private def box30654_12_gram29_right : Option (Grid 12) := box30654_12_gram29_rightRows.map Grid.ofRows
private theorem box30654_12_gram29_right_eq : splitChild? row30654Orientation.signs box30654_12_gram29_run0 0 0 6 8 (-81929460027095) true = box30654_12_gram29_right := by decide +kernel

private def box30654_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram29_left.bind (run row30654Orientation.signs 16 0x5431312032b621a44386a175a165715463b863a853a875a654a6a58675868476))).map Grid.toRows)
private def box30654_12_gram30_run0 : Option (Grid 12) := box30654_12_gram30_run0Rows.map Grid.ofRows
private theorem box30654_12_gram30_run0_eq : (box30654_12_gram29_left.bind (run row30654Orientation.signs 16 0x5431312032b621a44386a175a165715463b863a853a875a654a6a58675868476)) = box30654_12_gram30_run0 := by decide +kernel

private theorem box30654_12_gram30_run : box30654_12_gram29_left.bind (run row30654Orientation.signs 16 0x5431312032b621a44386a175a165715463b863a853a875a654a6a58675868476) = box30654_12_gram30_run0 :=
  box30654_12_gram30_run0_eq

def box30654_12_gram30 : Tree 12 := .close 16 0x5431312032b621a44386a175a165715463b863a853a875a654a6a58675868476
private theorem box30654_12_gram30_checked : box30654_12_gram30.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box30654_12_gram30_run (by decide +kernel)

private def box30654_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram29_right.bind (run row30654Orientation.signs 27 0x543131203210317571a421a432b654a67586738643868476a175a1657154a4b9b3a963b863a864a775a654a6ba86a786a5867586b876))).map Grid.toRows)
private def box30654_12_gram31_run0 : Option (Grid 12) := box30654_12_gram31_run0Rows.map Grid.ofRows
private theorem box30654_12_gram31_run0_eq : (box30654_12_gram29_right.bind (run row30654Orientation.signs 27 0x543131203210317571a421a432b654a67586738643868476a175a1657154a4b9b3a963b863a864a775a654a6ba86a786a5867586b876)) = box30654_12_gram31_run0 := by decide +kernel

private theorem box30654_12_gram31_run : box30654_12_gram29_right.bind (run row30654Orientation.signs 27 0x543131203210317571a421a432b654a67586738643868476a175a1657154a4b9b3a963b863a864a775a654a6ba86a786a5867586b876) = box30654_12_gram31_run0 :=
  box30654_12_gram31_run0_eq

def box30654_12_gram31 : Tree 12 := .close 27 0x543131203210317571a421a432b654a67586738643868476a175a1657154a4b9b3a963b863a864a775a654a6ba86a786a5867586b876
private theorem box30654_12_gram31_checked : box30654_12_gram31.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box30654_12_gram31_run (by decide +kernel)

def box30654_12_gram29 : Tree 12 := .split 8 0xa4b9b3a964b742b7a2b6ba76b2767364 6 8 (-81929460027095) box30654_12_gram30 box30654_12_gram31
private theorem box30654_12_gram29_checked : box30654_12_gram29.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box30654_12_gram29_run box30654_12_gram29_left_eq box30654_12_gram29_right_eq box30654_12_gram30_checked box30654_12_gram31_checked

private def box30654_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram28_right.bind (run row30654Orientation.signs 32 0x216561a4a14252412130312032a992b792a721a797b631b5a175a165b19491749764715497a2b3a975a896b792b796a797b6a3b6a2b652b6b5a675a6b4a654a6ba76a476a7649764a4b996b764b742b796a764a797b6b276a7649764))).map Grid.toRows)
private def box30654_12_gram32_run0 : Option (Grid 12) := box30654_12_gram32_run0Rows.map Grid.ofRows
private theorem box30654_12_gram32_run0_eq : (box30654_12_gram28_right.bind (run row30654Orientation.signs 32 0x216561a4a14252412130312032a992b792a721a797b631b5a175a165b19491749764715497a2b3a975a896b792b796a797b6a3b6a2b652b6b5a675a6b4a654a6ba76a476a7649764a4b996b764b742b796a764a797b6b276a7649764)) = box30654_12_gram32_run0 := by decide +kernel

private def box30654_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram32_run0.bind (run row30654Orientation.signs 14 0x216561a4a14252412130312032a992b792a721a797b631b5a175a165))).map Grid.toRows)
private def box30654_12_gram32_run32 : Option (Grid 12) := box30654_12_gram32_run32Rows.map Grid.ofRows
private theorem box30654_12_gram32_run32_eq : (box30654_12_gram32_run0.bind (run row30654Orientation.signs 14 0x216561a4a14252412130312032a992b792a721a797b631b5a175a165)) = box30654_12_gram32_run32 := by decide +kernel

private theorem box30654_12_gram32_run : box30654_12_gram28_right.bind (run row30654Orientation.signs 46 0x216561a4a14252412130312032a992b792a721a797b631b5a175a165b19491749764715497a2b3a975a896b792b796a797b6a3b6a2b652b6b5a675a6b4a654a6ba76a476a7649764a4b996b764b742b796a764a797b6b276a7649764) = box30654_12_gram32_run32 :=
  run_from_eq row30654Orientation.signs 32 14 0x216561a4a14252412130312032a992b792a721a797b631b5a175a165b19491749764715497a2b3a975a896b792b796a797b6a3b6a2b652b6b5a675a6b4a654a6ba76a476a7649764a4b996b764b742b796a764a797b6b276a7649764 box30654_12_gram32_run0_eq (box30654_12_gram32_run32_eq)

def box30654_12_gram32 : Tree 12 := .close 46 0x216561a4a14252412130312032a992b792a721a797b631b5a175a165b19491749764715497a2b3a975a896b792b796a797b6a3b6a2b652b6b5a675a6b4a654a6ba76a476a7649764a4b996b764b742b796a764a797b6b276a7649764
private theorem box30654_12_gram32_checked : box30654_12_gram32.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box30654_12_gram32_run (by decide +kernel)

def box30654_12_gram28 : Tree 12 := .split 1 0xa586 6 7 (104065979444148) box30654_12_gram29 box30654_12_gram32
private theorem box30654_12_gram28_checked : box30654_12_gram28.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box30654_12_gram28_run box30654_12_gram28_left_eq box30654_12_gram28_right_eq box30654_12_gram29_checked box30654_12_gram32_checked

def box30654_12_gram24 : Tree 12 := .split 14 0xba76ba4242b796a742a7ba74a7649764b46264b742b796a764a7b276 6 8 (-92997719735622) box30654_12_gram25 box30654_12_gram28
private theorem box30654_12_gram24_checked : box30654_12_gram24.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box30654_12_gram24_run box30654_12_gram24_left_eq box30654_12_gram24_right_eq box30654_12_gram25_checked box30654_12_gram28_checked

def box30654_12_gram8 : Tree 12 := .split 3 0xa36563b8a586 6 7 (92997719735621) box30654_12_gram9 box30654_12_gram24
private theorem box30654_12_gram8_checked : box30654_12_gram8.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box30654_12_gram8_run box30654_12_gram8_left_eq box30654_12_gram8_right_eq box30654_12_gram9_checked box30654_12_gram24_checked

private def box30654_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram7_right.bind (run row30654Orientation.signs 4 0xa865a58686a5a586))).map Grid.toRows)
private def box30654_12_gram33_run0 : Option (Grid 12) := box30654_12_gram33_run0Rows.map Grid.ofRows
private theorem box30654_12_gram33_run0_eq : (box30654_12_gram7_right.bind (run row30654Orientation.signs 4 0xa865a58686a5a586)) = box30654_12_gram33_run0 := by decide +kernel

private theorem box30654_12_gram33_run : box30654_12_gram7_right.bind (run row30654Orientation.signs 4 0xa865a58686a5a586) = box30654_12_gram33_run0 :=
  box30654_12_gram33_run0_eq

def box30654_12_gram33 : Tree 12 := .close 4 0xa865a58686a5a586
private theorem box30654_12_gram33_checked : box30654_12_gram33.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box30654_12_gram33_run (by decide +kernel)

def box30654_12_gram7 : Tree 12 := .split 3 0xb46264a7b276 6 8 (-70861200318567) box30654_12_gram8 box30654_12_gram33
private theorem box30654_12_gram7_checked : box30654_12_gram7.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box30654_12_gram7_run box30654_12_gram7_left_eq box30654_12_gram7_right_eq box30654_12_gram8_checked box30654_12_gram33_checked

def box30654_12_gram5 : Tree 12 := .split 1 0x6385 6 7 (70861200318567) box30654_12_gram6 box30654_12_gram7
private theorem box30654_12_gram5_checked : box30654_12_gram5.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box30654_12_gram5_run box30654_12_gram5_left_eq box30654_12_gram5_right_eq box30654_12_gram6_checked box30654_12_gram7_checked

def box30654_12_gram1 : Tree 12 := .split 1 0x6472 6 8 (-115134239152676) box30654_12_gram2 box30654_12_gram5
private theorem box30654_12_gram1_checked : box30654_12_gram1.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box30654_12_gram1_run box30654_12_gram1_left_eq box30654_12_gram1_right_eq box30654_12_gram2_checked box30654_12_gram5_checked

private def box30654_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram0_right.bind (run row30654Orientation.signs 6 0x7385638586b764a775b6a576))).map Grid.toRows)
private def box30654_12_gram34_run0 : Option (Grid 12) := box30654_12_gram34_run0Rows.map Grid.ofRows
private theorem box30654_12_gram34_run0_eq : (box30654_12_gram0_right.bind (run row30654Orientation.signs 6 0x7385638586b764a775b6a576)) = box30654_12_gram34_run0 := by decide +kernel

private theorem box30654_12_gram34_run : box30654_12_gram0_right.bind (run row30654Orientation.signs 6 0x7385638586b764a775b6a576) = box30654_12_gram34_run0 :=
  box30654_12_gram34_run0_eq

private def box30654_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram34_run0 0 0 6 8 (-82617212734042) false).map Grid.toRows)
private def box30654_12_gram34_left : Option (Grid 12) := box30654_12_gram34_leftRows.map Grid.ofRows
private theorem box30654_12_gram34_left_eq : splitChild? row30654Orientation.signs box30654_12_gram34_run0 0 0 6 8 (-82617212734042) false = box30654_12_gram34_left := by decide +kernel

private def box30654_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram34_run0 0 0 6 8 (-82617212734042) true).map Grid.toRows)
private def box30654_12_gram34_right : Option (Grid 12) := box30654_12_gram34_rightRows.map Grid.ofRows
private theorem box30654_12_gram34_right_eq : splitChild? row30654Orientation.signs box30654_12_gram34_run0 0 0 6 8 (-82617212734042) true = box30654_12_gram34_right := by decide +kernel

private def box30654_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram34_left.bind (run row30654Orientation.signs 25 0x42b742b6b27676a4b274b46264b742b764a742a7b476b27676a4a76464b776a464b7b46264b77683b47363a8a36563b8b286))).map Grid.toRows)
private def box30654_12_gram35_run0 : Option (Grid 12) := box30654_12_gram35_run0Rows.map Grid.ofRows
private theorem box30654_12_gram35_run0_eq : (box30654_12_gram34_left.bind (run row30654Orientation.signs 25 0x42b742b6b27676a4b274b46264b742b764a742a7b476b27676a4a76464b776a464b7b46264b77683b47363a8a36563b8b286)) = box30654_12_gram35_run0 := by decide +kernel

private theorem box30654_12_gram35_run : box30654_12_gram34_left.bind (run row30654Orientation.signs 25 0x42b742b6b27676a4b274b46264b742b764a742a7b476b27676a4a76464b776a464b7b46264b77683b47363a8a36563b8b286) = box30654_12_gram35_run0 :=
  box30654_12_gram35_run0_eq

def box30654_12_gram35 : Tree 12 := .close 25 0x42b742b6b27676a4b274b46264b742b764a742a7b476b27676a4a76464b776a464b7b46264b77683b47363a8a36563b8b286
private theorem box30654_12_gram35_checked : box30654_12_gram35.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box30654_12_gram35_run (by decide +kernel)

private def box30654_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram34_right.bind (run row30654Orientation.signs 3 0xb4a7ba85a586))).map Grid.toRows)
private def box30654_12_gram36_run0 : Option (Grid 12) := box30654_12_gram36_run0Rows.map Grid.ofRows
private theorem box30654_12_gram36_run0_eq : (box30654_12_gram34_right.bind (run row30654Orientation.signs 3 0xb4a7ba85a586)) = box30654_12_gram36_run0 := by decide +kernel

private theorem box30654_12_gram36_run : box30654_12_gram34_right.bind (run row30654Orientation.signs 3 0xb4a7ba85a586) = box30654_12_gram36_run0 :=
  box30654_12_gram36_run0_eq

private def box30654_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram36_run0 0 0 6 7 (159407277986785) false).map Grid.toRows)
private def box30654_12_gram36_left : Option (Grid 12) := box30654_12_gram36_leftRows.map Grid.ofRows
private theorem box30654_12_gram36_left_eq : splitChild? row30654Orientation.signs box30654_12_gram36_run0 0 0 6 7 (159407277986785) false = box30654_12_gram36_left := by decide +kernel

private def box30654_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_12_gram36_run0 0 0 6 7 (159407277986785) true).map Grid.toRows)
private def box30654_12_gram36_right : Option (Grid 12) := box30654_12_gram36_rightRows.map Grid.ofRows
private theorem box30654_12_gram36_right_eq : splitChild? row30654Orientation.signs box30654_12_gram36_run0 0 0 6 7 (159407277986785) true = box30654_12_gram36_right := by decide +kernel

private def box30654_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram36_left.bind (run row30654Orientation.signs 21 0xb764b462764264b742b764a776a4b274a764b46264b742b764a742a7b27676a4a76464b7b46264b7b276))).map Grid.toRows)
private def box30654_12_gram37_run0 : Option (Grid 12) := box30654_12_gram37_run0Rows.map Grid.ofRows
private theorem box30654_12_gram37_run0_eq : (box30654_12_gram36_left.bind (run row30654Orientation.signs 21 0xb764b462764264b742b764a776a4b274a764b46264b742b764a742a7b27676a4a76464b7b46264b7b276)) = box30654_12_gram37_run0 := by decide +kernel

private theorem box30654_12_gram37_run : box30654_12_gram36_left.bind (run row30654Orientation.signs 21 0xb764b462764264b742b764a776a4b274a764b46264b742b764a742a7b27676a4a76464b7b46264b7b276) = box30654_12_gram37_run0 :=
  box30654_12_gram37_run0_eq

def box30654_12_gram37 : Tree 12 := .close 21 0xb764b462764264b742b764a776a4b274a764b46264b742b764a742a7b27676a4a76464b7b46264b7b276
private theorem box30654_12_gram37_checked : box30654_12_gram37.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram36_left = true :=
  Tree.checkToFrom_close_eq box30654_12_gram37_run (by decide +kernel)

private def box30654_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_12_gram36_right.bind (run row30654Orientation.signs 1 0xa576))).map Grid.toRows)
private def box30654_12_gram38_run0 : Option (Grid 12) := box30654_12_gram38_run0Rows.map Grid.ofRows
private theorem box30654_12_gram38_run0_eq : (box30654_12_gram36_right.bind (run row30654Orientation.signs 1 0xa576)) = box30654_12_gram38_run0 := by decide +kernel

private theorem box30654_12_gram38_run : box30654_12_gram36_right.bind (run row30654Orientation.signs 1 0xa576) = box30654_12_gram38_run0 :=
  box30654_12_gram38_run0_eq

def box30654_12_gram38 : Tree 12 := .close 1 0xa576
private theorem box30654_12_gram38_checked : box30654_12_gram38.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box30654_12_gram38_run (by decide +kernel)

def box30654_12_gram36 : Tree 12 := .split 3 0xb4a7ba85a586 6 7 (159407277986785) box30654_12_gram37 box30654_12_gram38
private theorem box30654_12_gram36_checked : box30654_12_gram36.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram34_right = true :=
  Tree.checkToFrom_split_eq box30654_12_gram36_run box30654_12_gram36_left_eq box30654_12_gram36_right_eq box30654_12_gram37_checked box30654_12_gram38_checked

def box30654_12_gram34 : Tree 12 := .split 6 0x7385638586b764a775b6a576 6 8 (-82617212734042) box30654_12_gram35 box30654_12_gram36
private theorem box30654_12_gram34_checked : box30654_12_gram34.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box30654_12_gram34_run box30654_12_gram34_left_eq box30654_12_gram34_right_eq box30654_12_gram35_checked box30654_12_gram36_checked

def box30654_12_gram0 : Tree 12 := .split 2 0x53b842a7 6 7 (115134239152676) box30654_12_gram1 box30654_12_gram34
private theorem box30654_12_gram0_checked : box30654_12_gram0.checkToFrom row30654Orientation.signs (fun _ => false) box30654_12_start = true :=
  Tree.checkToFrom_split_eq box30654_12_gram0_run box30654_12_gram0_left_eq box30654_12_gram0_right_eq box30654_12_gram1_checked box30654_12_gram34_checked

def box30654_12 : CoherenceTree 12 := .box box30654_12_gram0

theorem box30654_12_checked : box30654_12.withAngles row30654Pattern row30654Orientation.signs row30654Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30654Pattern) (s := row30654Orientation.signs) (cuts := row30654Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box30654_12_gram0)
    box30654_12_start_eq box30654_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

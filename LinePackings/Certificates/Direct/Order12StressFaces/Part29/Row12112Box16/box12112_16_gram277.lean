module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

/-! # Gram checks for row 12112 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_16_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram276_left.bind (run row12112Orientation.signs 2 0xb2637263))).map Grid.toRows)
private def box12112_16_gram277_run0 : Option (Grid 12) := box12112_16_gram277_run0Rows.map Grid.ofRows
private theorem box12112_16_gram277_run0_eq : (box12112_16_gram276_left.bind (run row12112Orientation.signs 2 0xb2637263)) = box12112_16_gram277_run0 := by decide +kernel

private theorem box12112_16_gram277_run : box12112_16_gram276_left.bind (run row12112Orientation.signs 2 0xb2637263) = box12112_16_gram277_run0 :=
  box12112_16_gram277_run0_eq

private def box12112_16_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram277_run0 0 0 2 8 (-68405297885430) false).map Grid.toRows)
private def box12112_16_gram277_left : Option (Grid 12) := box12112_16_gram277_leftRows.map Grid.ofRows
private theorem box12112_16_gram277_left_eq : splitChild? row12112Orientation.signs box12112_16_gram277_run0 0 0 2 8 (-68405297885430) false = box12112_16_gram277_left := by decide +kernel

private def box12112_16_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram277_run0 0 0 2 8 (-68405297885430) true).map Grid.toRows)
private def box12112_16_gram277_right : Option (Grid 12) := box12112_16_gram277_rightRows.map Grid.ofRows
private theorem box12112_16_gram277_right_eq : splitChild? row12112Orientation.signs box12112_16_gram277_run0 0 0 2 8 (-68405297885430) true = box12112_16_gram277_right := by decide +kernel

private theorem box12112_16_gram278_run : box12112_16_gram277_left.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram277_left :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram277_left

private def box12112_16_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram277_left 0 0 2 3 (54670428252506) false).map Grid.toRows)
private def box12112_16_gram278_left : Option (Grid 12) := box12112_16_gram278_leftRows.map Grid.ofRows
private theorem box12112_16_gram278_left_eq : splitChild? row12112Orientation.signs box12112_16_gram277_left 0 0 2 3 (54670428252506) false = box12112_16_gram278_left := by decide +kernel

private def box12112_16_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram277_left 0 0 2 3 (54670428252506) true).map Grid.toRows)
private def box12112_16_gram278_right : Option (Grid 12) := box12112_16_gram278_rightRows.map Grid.ofRows
private theorem box12112_16_gram278_right_eq : splitChild? row12112Orientation.signs box12112_16_gram277_left 0 0 2 3 (54670428252506) true = box12112_16_gram278_right := by decide +kernel

private def box12112_16_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram278_left.bind (run row12112Orientation.signs 3 0x865265326032))).map Grid.toRows)
private def box12112_16_gram279_run0 : Option (Grid 12) := box12112_16_gram279_run0Rows.map Grid.ofRows
private theorem box12112_16_gram279_run0_eq : (box12112_16_gram278_left.bind (run row12112Orientation.signs 3 0x865265326032)) = box12112_16_gram279_run0 := by decide +kernel

private theorem box12112_16_gram279_run : box12112_16_gram278_left.bind (run row12112Orientation.signs 3 0x865265326032) = box12112_16_gram279_run0 :=
  box12112_16_gram279_run0_eq

private def box12112_16_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram279_run0 0 0 3 6 (-55696100988785) false).map Grid.toRows)
private def box12112_16_gram279_left : Option (Grid 12) := box12112_16_gram279_leftRows.map Grid.ofRows
private theorem box12112_16_gram279_left_eq : splitChild? row12112Orientation.signs box12112_16_gram279_run0 0 0 3 6 (-55696100988785) false = box12112_16_gram279_left := by decide +kernel

private def box12112_16_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram279_run0 0 0 3 6 (-55696100988785) true).map Grid.toRows)
private def box12112_16_gram279_right : Option (Grid 12) := box12112_16_gram279_rightRows.map Grid.ofRows
private theorem box12112_16_gram279_right_eq : splitChild? row12112Orientation.signs box12112_16_gram279_run0 0 0 3 6 (-55696100988785) true = box12112_16_gram279_right := by decide +kernel

private def box12112_16_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram279_left.bind (run row12112Orientation.signs 3 0x6130b2636032))).map Grid.toRows)
private def box12112_16_gram280_run0 : Option (Grid 12) := box12112_16_gram280_run0Rows.map Grid.ofRows
private theorem box12112_16_gram280_run0_eq : (box12112_16_gram279_left.bind (run row12112Orientation.signs 3 0x6130b2636032)) = box12112_16_gram280_run0 := by decide +kernel

private theorem box12112_16_gram280_run : box12112_16_gram279_left.bind (run row12112Orientation.signs 3 0x6130b2636032) = box12112_16_gram280_run0 :=
  box12112_16_gram280_run0_eq

private def box12112_16_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram280_run0 0 0 2 8 (-91492429629099) false).map Grid.toRows)
private def box12112_16_gram280_left : Option (Grid 12) := box12112_16_gram280_leftRows.map Grid.ofRows
private theorem box12112_16_gram280_left_eq : splitChild? row12112Orientation.signs box12112_16_gram280_run0 0 0 2 8 (-91492429629099) false = box12112_16_gram280_left := by decide +kernel

private def box12112_16_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram280_run0 0 0 2 8 (-91492429629099) true).map Grid.toRows)
private def box12112_16_gram280_right : Option (Grid 12) := box12112_16_gram280_rightRows.map Grid.ofRows
private theorem box12112_16_gram280_right_eq : splitChild? row12112Orientation.signs box12112_16_gram280_run0 0 0 2 8 (-91492429629099) true = box12112_16_gram280_right := by decide +kernel

private def box12112_16_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram280_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_16_gram281_run0 : Option (Grid 12) := box12112_16_gram281_run0Rows.map Grid.ofRows
private theorem box12112_16_gram281_run0_eq : (box12112_16_gram280_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_16_gram281_run0 := by decide +kernel

private theorem box12112_16_gram281_run : box12112_16_gram280_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_16_gram281_run0 :=
  box12112_16_gram281_run0_eq

private def box12112_16_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram281_run0 0 0 2 3 (38450731325299) false).map Grid.toRows)
private def box12112_16_gram281_left : Option (Grid 12) := box12112_16_gram281_leftRows.map Grid.ofRows
private theorem box12112_16_gram281_left_eq : splitChild? row12112Orientation.signs box12112_16_gram281_run0 0 0 2 3 (38450731325299) false = box12112_16_gram281_left := by decide +kernel

private def box12112_16_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram281_run0 0 0 2 3 (38450731325299) true).map Grid.toRows)
private def box12112_16_gram281_right : Option (Grid 12) := box12112_16_gram281_rightRows.map Grid.ofRows
private theorem box12112_16_gram281_right_eq : splitChild? row12112Orientation.signs box12112_16_gram281_run0 0 0 2 3 (38450731325299) true = box12112_16_gram281_right := by decide +kernel

private def box12112_16_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram281_left.bind (run row12112Orientation.signs 30 0x439664834382428184314321426364804310429684314231403164804310429640316480431040319362438192839362813292868163863261322130))).map Grid.toRows)
private def box12112_16_gram282_run0 : Option (Grid 12) := box12112_16_gram282_run0Rows.map Grid.ofRows
private theorem box12112_16_gram282_run0_eq : (box12112_16_gram281_left.bind (run row12112Orientation.signs 30 0x439664834382428184314321426364804310429684314231403164804310429640316480431040319362438192839362813292868163863261322130)) = box12112_16_gram282_run0 := by decide +kernel

private theorem box12112_16_gram282_run : box12112_16_gram281_left.bind (run row12112Orientation.signs 30 0x439664834382428184314321426364804310429684314231403164804310429640316480431040319362438192839362813292868163863261322130) = box12112_16_gram282_run0 :=
  box12112_16_gram282_run0_eq

def box12112_16_gram282 : Tree 12 := .close 30 0x439664834382428184314321426364804310429684314231403164804310429640316480431040319362438192839362813292868163863261322130
private theorem box12112_16_gram282_checked : box12112_16_gram282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram281_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram282_run (by decide +kernel)

private def box12112_16_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram281_right.bind (run row12112Orientation.signs 9 0x92837283b263936251626132513292712130))).map Grid.toRows)
private def box12112_16_gram283_run0 : Option (Grid 12) := box12112_16_gram283_run0Rows.map Grid.ofRows
private theorem box12112_16_gram283_run0_eq : (box12112_16_gram281_right.bind (run row12112Orientation.signs 9 0x92837283b263936251626132513292712130)) = box12112_16_gram283_run0 := by decide +kernel

private theorem box12112_16_gram283_run : box12112_16_gram281_right.bind (run row12112Orientation.signs 9 0x92837283b263936251626132513292712130) = box12112_16_gram283_run0 :=
  box12112_16_gram283_run0_eq

private def box12112_16_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram283_run0 0 0 3 6 (-67633564140432) false).map Grid.toRows)
private def box12112_16_gram283_left : Option (Grid 12) := box12112_16_gram283_leftRows.map Grid.ofRows
private theorem box12112_16_gram283_left_eq : splitChild? row12112Orientation.signs box12112_16_gram283_run0 0 0 3 6 (-67633564140432) false = box12112_16_gram283_left := by decide +kernel

private def box12112_16_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram283_run0 0 0 3 6 (-67633564140432) true).map Grid.toRows)
private def box12112_16_gram283_right : Option (Grid 12) := box12112_16_gram283_rightRows.map Grid.ofRows
private theorem box12112_16_gram283_right_eq : splitChild? row12112Orientation.signs box12112_16_gram283_run0 0 0 3 6 (-67633564140432) true = box12112_16_gram283_right := by decide +kernel

private def box12112_16_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram283_left.bind (run row12112Orientation.signs 6 0x829692869276768392638632))).map Grid.toRows)
private def box12112_16_gram284_run0 : Option (Grid 12) := box12112_16_gram284_run0Rows.map Grid.ofRows
private theorem box12112_16_gram284_run0_eq : (box12112_16_gram283_left.bind (run row12112Orientation.signs 6 0x829692869276768392638632)) = box12112_16_gram284_run0 := by decide +kernel

private theorem box12112_16_gram284_run : box12112_16_gram283_left.bind (run row12112Orientation.signs 6 0x829692869276768392638632) = box12112_16_gram284_run0 :=
  box12112_16_gram284_run0_eq

def box12112_16_gram284 : Tree 12 := .close 6 0x829692869276768392638632
private theorem box12112_16_gram284_checked : box12112_16_gram284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram283_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram284_run (by decide +kernel)

private def box12112_16_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram283_right.bind (run row12112Orientation.signs 4 0x9362653261326032))).map Grid.toRows)
private def box12112_16_gram285_run0 : Option (Grid 12) := box12112_16_gram285_run0Rows.map Grid.ofRows
private theorem box12112_16_gram285_run0_eq : (box12112_16_gram283_right.bind (run row12112Orientation.signs 4 0x9362653261326032)) = box12112_16_gram285_run0 := by decide +kernel

private theorem box12112_16_gram285_run : box12112_16_gram283_right.bind (run row12112Orientation.signs 4 0x9362653261326032) = box12112_16_gram285_run0 :=
  box12112_16_gram285_run0_eq

private def box12112_16_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram285_run0 0 0 2 8 (-103035995500933) false).map Grid.toRows)
private def box12112_16_gram285_left : Option (Grid 12) := box12112_16_gram285_leftRows.map Grid.ofRows
private theorem box12112_16_gram285_left_eq : splitChild? row12112Orientation.signs box12112_16_gram285_run0 0 0 2 8 (-103035995500933) false = box12112_16_gram285_left := by decide +kernel

private def box12112_16_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram285_run0 0 0 2 8 (-103035995500933) true).map Grid.toRows)
private def box12112_16_gram285_right : Option (Grid 12) := box12112_16_gram285_rightRows.map Grid.ofRows
private theorem box12112_16_gram285_right_eq : splitChild? row12112Orientation.signs box12112_16_gram285_run0 0 0 2 8 (-103035995500933) true = box12112_16_gram285_right := by decide +kernel

private def box12112_16_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram285_left.bind (run row12112Orientation.signs 6 0x829692859563958253828632))).map Grid.toRows)
private def box12112_16_gram286_run0 : Option (Grid 12) := box12112_16_gram286_run0Rows.map Grid.ofRows
private theorem box12112_16_gram286_run0_eq : (box12112_16_gram285_left.bind (run row12112Orientation.signs 6 0x829692859563958253828632)) = box12112_16_gram286_run0 := by decide +kernel

private theorem box12112_16_gram286_run : box12112_16_gram285_left.bind (run row12112Orientation.signs 6 0x829692859563958253828632) = box12112_16_gram286_run0 :=
  box12112_16_gram286_run0_eq

def box12112_16_gram286 : Tree 12 := .close 6 0x829692859563958253828632
private theorem box12112_16_gram286_checked : box12112_16_gram286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram285_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram286_run (by decide +kernel)

private def box12112_16_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram285_right.bind (run row12112Orientation.signs 32 0x6184869284926482846284528632813242316480431082969276928576b39582b37243814251405154969286b2764285768372839563658253825182508286328132))).map Grid.toRows)
private def box12112_16_gram287_run0 : Option (Grid 12) := box12112_16_gram287_run0Rows.map Grid.ofRows
private theorem box12112_16_gram287_run0_eq : (box12112_16_gram285_right.bind (run row12112Orientation.signs 32 0x6184869284926482846284528632813242316480431082969276928576b39582b37243814251405154969286b2764285768372839563658253825182508286328132)) = box12112_16_gram287_run0 := by decide +kernel

private def box12112_16_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram287_run0.bind (run row12112Orientation.signs 1 0x6184))).map Grid.toRows)
private def box12112_16_gram287_run32 : Option (Grid 12) := box12112_16_gram287_run32Rows.map Grid.ofRows
private theorem box12112_16_gram287_run32_eq : (box12112_16_gram287_run0.bind (run row12112Orientation.signs 1 0x6184)) = box12112_16_gram287_run32 := by decide +kernel

private theorem box12112_16_gram287_run : box12112_16_gram285_right.bind (run row12112Orientation.signs 33 0x6184869284926482846284528632813242316480431082969276928576b39582b37243814251405154969286b2764285768372839563658253825182508286328132) = box12112_16_gram287_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x6184869284926482846284528632813242316480431082969276928576b39582b37243814251405154969286b2764285768372839563658253825182508286328132 box12112_16_gram287_run0_eq (box12112_16_gram287_run32_eq)

def box12112_16_gram287 : Tree 12 := .close 33 0x6184869284926482846284528632813242316480431082969276928576b39582b37243814251405154969286b2764285768372839563658253825182508286328132
private theorem box12112_16_gram287_checked : box12112_16_gram287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram285_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram287_run (by decide +kernel)

def box12112_16_gram285 : Tree 12 := .split 4 0x9362653261326032 2 8 (-103035995500933) box12112_16_gram286 box12112_16_gram287
private theorem box12112_16_gram285_checked : box12112_16_gram285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram283_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram285_run box12112_16_gram285_left_eq box12112_16_gram285_right_eq box12112_16_gram286_checked box12112_16_gram287_checked

def box12112_16_gram283 : Tree 12 := .split 9 0x92837283b263936251626132513292712130 3 6 (-67633564140432) box12112_16_gram284 box12112_16_gram285
private theorem box12112_16_gram283_checked : box12112_16_gram283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram281_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram283_run box12112_16_gram283_left_eq box12112_16_gram283_right_eq box12112_16_gram284_checked box12112_16_gram285_checked

def box12112_16_gram281 : Tree 12 := .split 1 0x7283 2 3 (38450731325299) box12112_16_gram282 box12112_16_gram283
private theorem box12112_16_gram281_checked : box12112_16_gram281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram280_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram281_run box12112_16_gram281_left_eq box12112_16_gram281_right_eq box12112_16_gram282_checked box12112_16_gram283_checked

private def box12112_16_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram280_right.bind (run row12112Orientation.signs 3 0x863242858652))).map Grid.toRows)
private def box12112_16_gram288_run0 : Option (Grid 12) := box12112_16_gram288_run0Rows.map Grid.ofRows
private theorem box12112_16_gram288_run0_eq : (box12112_16_gram280_right.bind (run row12112Orientation.signs 3 0x863242858652)) = box12112_16_gram288_run0 := by decide +kernel

private theorem box12112_16_gram288_run : box12112_16_gram280_right.bind (run row12112Orientation.signs 3 0x863242858652) = box12112_16_gram288_run0 :=
  box12112_16_gram288_run0_eq

private def box12112_16_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram288_run0 0 0 2 3 (38450731325299) false).map Grid.toRows)
private def box12112_16_gram288_left : Option (Grid 12) := box12112_16_gram288_leftRows.map Grid.ofRows
private theorem box12112_16_gram288_left_eq : splitChild? row12112Orientation.signs box12112_16_gram288_run0 0 0 2 3 (38450731325299) false = box12112_16_gram288_left := by decide +kernel

private def box12112_16_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram288_run0 0 0 2 3 (38450731325299) true).map Grid.toRows)
private def box12112_16_gram288_right : Option (Grid 12) := box12112_16_gram288_rightRows.map Grid.ofRows
private theorem box12112_16_gram288_right_eq : splitChild? row12112Orientation.signs box12112_16_gram288_run0 0 0 2 3 (38450731325299) true = box12112_16_gram288_right := by decide +kernel

private def box12112_16_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram288_left.bind (run row12112Orientation.signs 17 0xb273b263b36263b7b3877683b873b273b372b832863263b7b376b276768372838632))).map Grid.toRows)
private def box12112_16_gram289_run0 : Option (Grid 12) := box12112_16_gram289_run0Rows.map Grid.ofRows
private theorem box12112_16_gram289_run0_eq : (box12112_16_gram288_left.bind (run row12112Orientation.signs 17 0xb273b263b36263b7b3877683b873b273b372b832863263b7b376b276768372838632)) = box12112_16_gram289_run0 := by decide +kernel

private theorem box12112_16_gram289_run : box12112_16_gram288_left.bind (run row12112Orientation.signs 17 0xb273b263b36263b7b3877683b873b273b372b832863263b7b376b276768372838632) = box12112_16_gram289_run0 :=
  box12112_16_gram289_run0_eq

def box12112_16_gram289 : Tree 12 := .close 17 0xb273b263b36263b7b3877683b873b273b372b832863263b7b376b276768372838632
private theorem box12112_16_gram289_checked : box12112_16_gram289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram288_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram289_run (by decide +kernel)

private def box12112_16_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram288_right.bind (run row12112Orientation.signs 10 0x8642428184314321431042104031438181322130))).map Grid.toRows)
private def box12112_16_gram290_run0 : Option (Grid 12) := box12112_16_gram290_run0Rows.map Grid.ofRows
private theorem box12112_16_gram290_run0_eq : (box12112_16_gram288_right.bind (run row12112Orientation.signs 10 0x8642428184314321431042104031438181322130)) = box12112_16_gram290_run0 := by decide +kernel

private theorem box12112_16_gram290_run : box12112_16_gram288_right.bind (run row12112Orientation.signs 10 0x8642428184314321431042104031438181322130) = box12112_16_gram290_run0 :=
  box12112_16_gram290_run0_eq

def box12112_16_gram290 : Tree 12 := .close 10 0x8642428184314321431042104031438181322130
private theorem box12112_16_gram290_checked : box12112_16_gram290.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram288_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram290_run (by decide +kernel)

def box12112_16_gram288 : Tree 12 := .split 3 0x863242858652 2 3 (38450731325299) box12112_16_gram289 box12112_16_gram290
private theorem box12112_16_gram288_checked : box12112_16_gram288.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram280_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram288_run box12112_16_gram288_left_eq box12112_16_gram288_right_eq box12112_16_gram289_checked box12112_16_gram290_checked

def box12112_16_gram280 : Tree 12 := .split 3 0x6130b2636032 2 8 (-91492429629099) box12112_16_gram281 box12112_16_gram288
private theorem box12112_16_gram280_checked : box12112_16_gram280.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram279_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram280_run box12112_16_gram280_left_eq box12112_16_gram280_right_eq box12112_16_gram281_checked box12112_16_gram288_checked

private def box12112_16_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram279_right.bind (run row12112Orientation.signs 3 0x865265326130))).map Grid.toRows)
private def box12112_16_gram291_run0 : Option (Grid 12) := box12112_16_gram291_run0Rows.map Grid.ofRows
private theorem box12112_16_gram291_run0_eq : (box12112_16_gram279_right.bind (run row12112Orientation.signs 3 0x865265326130)) = box12112_16_gram291_run0 := by decide +kernel

private theorem box12112_16_gram291_run : box12112_16_gram279_right.bind (run row12112Orientation.signs 3 0x865265326130) = box12112_16_gram291_run0 :=
  box12112_16_gram291_run0_eq

private def box12112_16_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram291_run0 0 0 2 8 (-91492429629099) false).map Grid.toRows)
private def box12112_16_gram291_left : Option (Grid 12) := box12112_16_gram291_leftRows.map Grid.ofRows
private theorem box12112_16_gram291_left_eq : splitChild? row12112Orientation.signs box12112_16_gram291_run0 0 0 2 8 (-91492429629099) false = box12112_16_gram291_left := by decide +kernel

private def box12112_16_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram291_run0 0 0 2 8 (-91492429629099) true).map Grid.toRows)
private def box12112_16_gram291_right : Option (Grid 12) := box12112_16_gram291_rightRows.map Grid.ofRows
private theorem box12112_16_gram291_right_eq : splitChild? row12112Orientation.signs box12112_16_gram291_run0 0 0 2 8 (-91492429629099) true = box12112_16_gram291_right := by decide +kernel

private def box12112_16_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram291_left.bind (run row12112Orientation.signs 3 0x768372838632))).map Grid.toRows)
private def box12112_16_gram292_run0 : Option (Grid 12) := box12112_16_gram292_run0Rows.map Grid.ofRows
private theorem box12112_16_gram292_run0_eq : (box12112_16_gram291_left.bind (run row12112Orientation.signs 3 0x768372838632)) = box12112_16_gram292_run0 := by decide +kernel

private theorem box12112_16_gram292_run : box12112_16_gram291_left.bind (run row12112Orientation.signs 3 0x768372838632) = box12112_16_gram292_run0 :=
  box12112_16_gram292_run0_eq

private def box12112_16_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram292_run0 0 0 2 3 (38450731325299) false).map Grid.toRows)
private def box12112_16_gram292_left : Option (Grid 12) := box12112_16_gram292_leftRows.map Grid.ofRows
private theorem box12112_16_gram292_left_eq : splitChild? row12112Orientation.signs box12112_16_gram292_run0 0 0 2 3 (38450731325299) false = box12112_16_gram292_left := by decide +kernel

private def box12112_16_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram292_run0 0 0 2 3 (38450731325299) true).map Grid.toRows)
private def box12112_16_gram292_right : Option (Grid 12) := box12112_16_gram292_rightRows.map Grid.ofRows
private theorem box12112_16_gram292_right_eq : splitChild? row12112Orientation.signs box12112_16_gram292_run0 0 0 2 3 (38450731325299) true = box12112_16_gram292_right := by decide +kernel

private def box12112_16_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram292_left.bind (run row12112Orientation.signs 26 0x9286927686b376b39283b87372639362b387928676b3b873b832b387b873b263b832b387b873b863b263b372b276768372838632))).map Grid.toRows)
private def box12112_16_gram293_run0 : Option (Grid 12) := box12112_16_gram293_run0Rows.map Grid.ofRows
private theorem box12112_16_gram293_run0_eq : (box12112_16_gram292_left.bind (run row12112Orientation.signs 26 0x9286927686b376b39283b87372639362b387928676b3b873b832b387b873b263b832b387b873b863b263b372b276768372838632)) = box12112_16_gram293_run0 := by decide +kernel

private theorem box12112_16_gram293_run : box12112_16_gram292_left.bind (run row12112Orientation.signs 26 0x9286927686b376b39283b87372639362b387928676b3b873b832b387b873b263b832b387b873b863b263b372b276768372838632) = box12112_16_gram293_run0 :=
  box12112_16_gram293_run0_eq

def box12112_16_gram293 : Tree 12 := .close 26 0x9286927686b376b39283b87372639362b387928676b3b873b832b387b873b263b832b387b873b863b263b372b276768372838632
private theorem box12112_16_gram293_checked : box12112_16_gram293.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram292_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram293_run (by decide +kernel)

private def box12112_16_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram292_right.bind (run row12112Orientation.signs 32 0xb387b832b387b873b263b387b873b832b263b387b873b832b263b372b263b372b263b372b263b372b263b372b263b372b276928372839362b1625162613292712130))).map Grid.toRows)
private def box12112_16_gram294_run0 : Option (Grid 12) := box12112_16_gram294_run0Rows.map Grid.ofRows
private theorem box12112_16_gram294_run0_eq : (box12112_16_gram292_right.bind (run row12112Orientation.signs 32 0xb387b832b387b873b263b387b873b832b263b387b873b832b263b372b263b372b263b372b263b372b263b372b263b372b276928372839362b1625162613292712130)) = box12112_16_gram294_run0 := by decide +kernel

private def box12112_16_gram294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram294_run0.bind (run row12112Orientation.signs 1 0xb387))).map Grid.toRows)
private def box12112_16_gram294_run32 : Option (Grid 12) := box12112_16_gram294_run32Rows.map Grid.ofRows
private theorem box12112_16_gram294_run32_eq : (box12112_16_gram294_run0.bind (run row12112Orientation.signs 1 0xb387)) = box12112_16_gram294_run32 := by decide +kernel

private theorem box12112_16_gram294_run : box12112_16_gram292_right.bind (run row12112Orientation.signs 33 0xb387b832b387b873b263b387b873b832b263b387b873b832b263b372b263b372b263b372b263b372b263b372b263b372b276928372839362b1625162613292712130) = box12112_16_gram294_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb387b832b387b873b263b387b873b832b263b387b873b832b263b372b263b372b263b372b263b372b263b372b263b372b276928372839362b1625162613292712130 box12112_16_gram294_run0_eq (box12112_16_gram294_run32_eq)

private def box12112_16_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram294_run32 0 0 3 6 (-43758637837139) false).map Grid.toRows)
private def box12112_16_gram294_left : Option (Grid 12) := box12112_16_gram294_leftRows.map Grid.ofRows
private theorem box12112_16_gram294_left_eq : splitChild? row12112Orientation.signs box12112_16_gram294_run32 0 0 3 6 (-43758637837139) false = box12112_16_gram294_left := by decide +kernel

private def box12112_16_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram294_run32 0 0 3 6 (-43758637837139) true).map Grid.toRows)
private def box12112_16_gram294_right : Option (Grid 12) := box12112_16_gram294_rightRows.map Grid.ofRows
private theorem box12112_16_gram294_right_eq : splitChild? row12112Orientation.signs box12112_16_gram294_run32 0 0 3 6 (-43758637837139) true = box12112_16_gram294_right := by decide +kernel

private def box12112_16_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram294_left.bind (run row12112Orientation.signs 32 0x82969286927676b3867372637632b3877296928676b3b87386737263b832b38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3877683b8738673b863b263b38776b3b873b8639263))).map Grid.toRows)
private def box12112_16_gram295_run0 : Option (Grid 12) := box12112_16_gram295_run0Rows.map Grid.ofRows
private theorem box12112_16_gram295_run0_eq : (box12112_16_gram294_left.bind (run row12112Orientation.signs 32 0x82969286927676b3867372637632b3877296928676b3b87386737263b832b38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3877683b8738673b863b263b38776b3b873b8639263)) = box12112_16_gram295_run0 := by decide +kernel

private def box12112_16_gram295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram295_run0.bind (run row12112Orientation.signs 19 0x82969286927676b3867372637632b3877296928676b3b87386737263b832b38776b3b873b263))).map Grid.toRows)
private def box12112_16_gram295_run32 : Option (Grid 12) := box12112_16_gram295_run32Rows.map Grid.ofRows
private theorem box12112_16_gram295_run32_eq : (box12112_16_gram295_run0.bind (run row12112Orientation.signs 19 0x82969286927676b3867372637632b3877296928676b3b87386737263b832b38776b3b873b263)) = box12112_16_gram295_run32 := by decide +kernel

private theorem box12112_16_gram295_run : box12112_16_gram294_left.bind (run row12112Orientation.signs 51 0x82969286927676b3867372637632b3877296928676b3b87386737263b832b38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3877683b8738673b863b263b38776b3b873b8639263) = box12112_16_gram295_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0x82969286927676b3867372637632b3877296928676b3b87386737263b832b38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3877683b8738673b863b263b38776b3b873b8639263 box12112_16_gram295_run0_eq (box12112_16_gram295_run32_eq)

def box12112_16_gram295 : Tree 12 := .close 51 0x82969286927676b3867372637632b3877296928676b3b87386737263b832b38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3877683b8738673b863b263b38776b3b873b8639263
private theorem box12112_16_gram295_checked : box12112_16_gram295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram294_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram295_run (by decide +kernel)

private def box12112_16_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram294_right.bind (run row12112Orientation.signs 32 0xb1a5a1949172a152b532b13271325132a2b8b38753869286a8b5b8738673b563b2637263b8326532b387538676b3b8738673b863b263b38776b3b873b863b387b86386326532))).map Grid.toRows)
private def box12112_16_gram296_run0 : Option (Grid 12) := box12112_16_gram296_run0Rows.map Grid.ofRows
private theorem box12112_16_gram296_run0_eq : (box12112_16_gram294_right.bind (run row12112Orientation.signs 32 0xb1a5a1949172a152b532b13271325132a2b8b38753869286a8b5b8738673b563b2637263b8326532b387538676b3b8738673b863b263b38776b3b873b863b387b86386326532)) = box12112_16_gram296_run0 := by decide +kernel

private def box12112_16_gram296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram296_run0.bind (run row12112Orientation.signs 3 0xb1a5a1949172))).map Grid.toRows)
private def box12112_16_gram296_run32 : Option (Grid 12) := box12112_16_gram296_run32Rows.map Grid.ofRows
private theorem box12112_16_gram296_run32_eq : (box12112_16_gram296_run0.bind (run row12112Orientation.signs 3 0xb1a5a1949172)) = box12112_16_gram296_run32 := by decide +kernel

private theorem box12112_16_gram296_run : box12112_16_gram294_right.bind (run row12112Orientation.signs 35 0xb1a5a1949172a152b532b13271325132a2b8b38753869286a8b5b8738673b563b2637263b8326532b387538676b3b8738673b863b263b38776b3b873b863b387b86386326532) = box12112_16_gram296_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb1a5a1949172a152b532b13271325132a2b8b38753869286a8b5b8738673b563b2637263b8326532b387538676b3b8738673b863b263b38776b3b873b863b387b86386326532 box12112_16_gram296_run0_eq (box12112_16_gram296_run32_eq)

def box12112_16_gram296 : Tree 12 := .close 35 0xb1a5a1949172a152b532b13271325132a2b8b38753869286a8b5b8738673b563b2637263b8326532b387538676b3b8738673b863b263b38776b3b873b863b387b86386326532
private theorem box12112_16_gram296_checked : box12112_16_gram296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram294_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram296_run (by decide +kernel)

def box12112_16_gram294 : Tree 12 := .split 33 0xb387b832b387b873b263b387b873b832b263b387b873b832b263b372b263b372b263b372b263b372b263b372b263b372b276928372839362b1625162613292712130 3 6 (-43758637837139) box12112_16_gram295 box12112_16_gram296
private theorem box12112_16_gram294_checked : box12112_16_gram294.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram292_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram294_run box12112_16_gram294_left_eq box12112_16_gram294_right_eq box12112_16_gram295_checked box12112_16_gram296_checked

def box12112_16_gram292 : Tree 12 := .split 3 0x768372838632 2 3 (38450731325299) box12112_16_gram293 box12112_16_gram294
private theorem box12112_16_gram292_checked : box12112_16_gram292.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram291_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram292_run box12112_16_gram292_left_eq box12112_16_gram292_right_eq box12112_16_gram293_checked box12112_16_gram294_checked

private def box12112_16_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram291_right.bind (run row12112Orientation.signs 12 0x63b77683863263b77683863263b77683863263b776838632))).map Grid.toRows)
private def box12112_16_gram297_run0 : Option (Grid 12) := box12112_16_gram297_run0Rows.map Grid.ofRows
private theorem box12112_16_gram297_run0_eq : (box12112_16_gram291_right.bind (run row12112Orientation.signs 12 0x63b77683863263b77683863263b77683863263b776838632)) = box12112_16_gram297_run0 := by decide +kernel

private theorem box12112_16_gram297_run : box12112_16_gram291_right.bind (run row12112Orientation.signs 12 0x63b77683863263b77683863263b77683863263b776838632) = box12112_16_gram297_run0 :=
  box12112_16_gram297_run0_eq

def box12112_16_gram297 : Tree 12 := .close 12 0x63b77683863263b77683863263b77683863263b776838632
private theorem box12112_16_gram297_checked : box12112_16_gram297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram291_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram297_run (by decide +kernel)

def box12112_16_gram291 : Tree 12 := .split 3 0x865265326130 2 8 (-91492429629099) box12112_16_gram292 box12112_16_gram297
private theorem box12112_16_gram291_checked : box12112_16_gram291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram279_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram291_run box12112_16_gram291_left_eq box12112_16_gram291_right_eq box12112_16_gram292_checked box12112_16_gram297_checked

def box12112_16_gram279 : Tree 12 := .split 3 0x865265326032 3 6 (-55696100988785) box12112_16_gram280 box12112_16_gram291
private theorem box12112_16_gram279_checked : box12112_16_gram279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram278_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram279_run box12112_16_gram279_left_eq box12112_16_gram279_right_eq box12112_16_gram280_checked box12112_16_gram291_checked

private theorem box12112_16_gram298_run : box12112_16_gram278_right.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram278_right :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram278_right

private def box12112_16_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram278_right 0 0 3 6 (-55696100988785) false).map Grid.toRows)
private def box12112_16_gram298_left : Option (Grid 12) := box12112_16_gram298_leftRows.map Grid.ofRows
private theorem box12112_16_gram298_left_eq : splitChild? row12112Orientation.signs box12112_16_gram278_right 0 0 3 6 (-55696100988785) false = box12112_16_gram298_left := by decide +kernel

private def box12112_16_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram278_right 0 0 3 6 (-55696100988785) true).map Grid.toRows)
private def box12112_16_gram298_right : Option (Grid 12) := box12112_16_gram298_rightRows.map Grid.ofRows
private theorem box12112_16_gram298_right_eq : splitChild? row12112Orientation.signs box12112_16_gram278_right 0 0 3 6 (-55696100988785) true = box12112_16_gram298_right := by decide +kernel

private def box12112_16_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram298_left.bind (run row12112Orientation.signs 4 0x6130867372636032))).map Grid.toRows)
private def box12112_16_gram299_run0 : Option (Grid 12) := box12112_16_gram299_run0Rows.map Grid.ofRows
private theorem box12112_16_gram299_run0_eq : (box12112_16_gram298_left.bind (run row12112Orientation.signs 4 0x6130867372636032)) = box12112_16_gram299_run0 := by decide +kernel

private theorem box12112_16_gram299_run : box12112_16_gram298_left.bind (run row12112Orientation.signs 4 0x6130867372636032) = box12112_16_gram299_run0 :=
  box12112_16_gram299_run0_eq

private def box12112_16_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram299_run0 0 0 2 8 (-91492429629099) false).map Grid.toRows)
private def box12112_16_gram299_left : Option (Grid 12) := box12112_16_gram299_leftRows.map Grid.ofRows
private theorem box12112_16_gram299_left_eq : splitChild? row12112Orientation.signs box12112_16_gram299_run0 0 0 2 8 (-91492429629099) false = box12112_16_gram299_left := by decide +kernel

private def box12112_16_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram299_run0 0 0 2 8 (-91492429629099) true).map Grid.toRows)
private def box12112_16_gram299_right : Option (Grid 12) := box12112_16_gram299_rightRows.map Grid.ofRows
private theorem box12112_16_gram299_right_eq : splitChild? row12112Orientation.signs box12112_16_gram299_run0 0 0 2 8 (-91492429629099) true = box12112_16_gram299_right := by decide +kernel

private def box12112_16_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram299_left.bind (run row12112Orientation.signs 2 0x72838632))).map Grid.toRows)
private def box12112_16_gram300_run0 : Option (Grid 12) := box12112_16_gram300_run0Rows.map Grid.ofRows
private theorem box12112_16_gram300_run0_eq : (box12112_16_gram299_left.bind (run row12112Orientation.signs 2 0x72838632)) = box12112_16_gram300_run0 := by decide +kernel

private theorem box12112_16_gram300_run : box12112_16_gram299_left.bind (run row12112Orientation.signs 2 0x72838632) = box12112_16_gram300_run0 :=
  box12112_16_gram300_run0_eq

private def box12112_16_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram300_run0 0 0 2 3 (70890125179713) false).map Grid.toRows)
private def box12112_16_gram300_left : Option (Grid 12) := box12112_16_gram300_leftRows.map Grid.ofRows
private theorem box12112_16_gram300_left_eq : splitChild? row12112Orientation.signs box12112_16_gram300_run0 0 0 2 3 (70890125179713) false = box12112_16_gram300_left := by decide +kernel

private def box12112_16_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram300_run0 0 0 2 3 (70890125179713) true).map Grid.toRows)
private def box12112_16_gram300_right : Option (Grid 12) := box12112_16_gram300_rightRows.map Grid.ofRows
private theorem box12112_16_gram300_right_eq : splitChild? row12112Orientation.signs box12112_16_gram300_run0 0 0 2 3 (70890125179713) true = box12112_16_gram300_right := by decide +kernel

private def box12112_16_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram300_left.bind (run row12112Orientation.signs 7 0x9562927165327132728353822130))).map Grid.toRows)
private def box12112_16_gram301_run0 : Option (Grid 12) := box12112_16_gram301_run0Rows.map Grid.ofRows
private theorem box12112_16_gram301_run0_eq : (box12112_16_gram300_left.bind (run row12112Orientation.signs 7 0x9562927165327132728353822130)) = box12112_16_gram301_run0 := by decide +kernel

private theorem box12112_16_gram301_run : box12112_16_gram300_left.bind (run row12112Orientation.signs 7 0x9562927165327132728353822130) = box12112_16_gram301_run0 :=
  box12112_16_gram301_run0_eq

private def box12112_16_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram301_run0 0 0 3 6 (-67633564140432) false).map Grid.toRows)
private def box12112_16_gram301_left : Option (Grid 12) := box12112_16_gram301_leftRows.map Grid.ofRows
private theorem box12112_16_gram301_left_eq : splitChild? row12112Orientation.signs box12112_16_gram301_run0 0 0 3 6 (-67633564140432) false = box12112_16_gram301_left := by decide +kernel

private def box12112_16_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram301_run0 0 0 3 6 (-67633564140432) true).map Grid.toRows)
private def box12112_16_gram301_right : Option (Grid 12) := box12112_16_gram301_rightRows.map Grid.ofRows
private theorem box12112_16_gram301_right_eq : splitChild? row12112Orientation.signs box12112_16_gram301_run0 0 0 3 6 (-67633564140432) true = box12112_16_gram301_right := by decide +kernel

private def box12112_16_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram301_left.bind (run row12112Orientation.signs 4 0x8296926393628632))).map Grid.toRows)
private def box12112_16_gram302_run0 : Option (Grid 12) := box12112_16_gram302_run0Rows.map Grid.ofRows
private theorem box12112_16_gram302_run0_eq : (box12112_16_gram301_left.bind (run row12112Orientation.signs 4 0x8296926393628632)) = box12112_16_gram302_run0 := by decide +kernel

private theorem box12112_16_gram302_run : box12112_16_gram301_left.bind (run row12112Orientation.signs 4 0x8296926393628632) = box12112_16_gram302_run0 :=
  box12112_16_gram302_run0_eq

def box12112_16_gram302 : Tree 12 := .close 4 0x8296926393628632
private theorem box12112_16_gram302_checked : box12112_16_gram302.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram301_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram302_run (by decide +kernel)

private def box12112_16_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram301_right.bind (run row12112Orientation.signs 12 0x928592659582658295628632659882969285956393626532))).map Grid.toRows)
private def box12112_16_gram303_run0 : Option (Grid 12) := box12112_16_gram303_run0Rows.map Grid.ofRows
private theorem box12112_16_gram303_run0_eq : (box12112_16_gram301_right.bind (run row12112Orientation.signs 12 0x928592659582658295628632659882969285956393626532)) = box12112_16_gram303_run0 := by decide +kernel

private theorem box12112_16_gram303_run : box12112_16_gram301_right.bind (run row12112Orientation.signs 12 0x928592659582658295628632659882969285956393626532) = box12112_16_gram303_run0 :=
  box12112_16_gram303_run0_eq

def box12112_16_gram303 : Tree 12 := .close 12 0x928592659582658295628632659882969285956393626532
private theorem box12112_16_gram303_checked : box12112_16_gram303.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram301_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram303_run (by decide +kernel)

def box12112_16_gram301 : Tree 12 := .split 7 0x9562927165327132728353822130 3 6 (-67633564140432) box12112_16_gram302 box12112_16_gram303
private theorem box12112_16_gram301_checked : box12112_16_gram301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram300_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram301_run box12112_16_gram301_left_eq box12112_16_gram301_right_eq box12112_16_gram302_checked box12112_16_gram303_checked

private def box12112_16_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram300_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130))).map Grid.toRows)
private def box12112_16_gram304_run0 : Option (Grid 12) := box12112_16_gram304_run0Rows.map Grid.ofRows
private theorem box12112_16_gram304_run0_eq : (box12112_16_gram300_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130)) = box12112_16_gram304_run0 := by decide +kernel

private theorem box12112_16_gram304_run : box12112_16_gram300_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130) = box12112_16_gram304_run0 :=
  box12112_16_gram304_run0_eq

def box12112_16_gram304 : Tree 12 := .close 7 0x8296928595628632653292712130
private theorem box12112_16_gram304_checked : box12112_16_gram304.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram300_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram304_run (by decide +kernel)

def box12112_16_gram300 : Tree 12 := .split 2 0x72838632 2 3 (70890125179713) box12112_16_gram301 box12112_16_gram304
private theorem box12112_16_gram300_checked : box12112_16_gram300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram299_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram300_run box12112_16_gram300_left_eq box12112_16_gram300_right_eq box12112_16_gram301_checked box12112_16_gram304_checked

private theorem box12112_16_gram305_run : box12112_16_gram299_right.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram299_right :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram299_right

private def box12112_16_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram299_right 0 0 2 3 (70890125179713) false).map Grid.toRows)
private def box12112_16_gram305_left : Option (Grid 12) := box12112_16_gram305_leftRows.map Grid.ofRows
private theorem box12112_16_gram305_left_eq : splitChild? row12112Orientation.signs box12112_16_gram299_right 0 0 2 3 (70890125179713) false = box12112_16_gram305_left := by decide +kernel

private def box12112_16_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram299_right 0 0 2 3 (70890125179713) true).map Grid.toRows)
private def box12112_16_gram305_right : Option (Grid 12) := box12112_16_gram305_rightRows.map Grid.ofRows
private theorem box12112_16_gram305_right_eq : splitChild? row12112Orientation.signs box12112_16_gram299_right 0 0 2 3 (70890125179713) true = box12112_16_gram305_right := by decide +kernel

private def box12112_16_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram305_left.bind (run row12112Orientation.signs 21 0x619464838453436143106194403164804310918240319286863243818652653281326132803260322130))).map Grid.toRows)
private def box12112_16_gram306_run0 : Option (Grid 12) := box12112_16_gram306_run0Rows.map Grid.ofRows
private theorem box12112_16_gram306_run0_eq : (box12112_16_gram305_left.bind (run row12112Orientation.signs 21 0x619464838453436143106194403164804310918240319286863243818652653281326132803260322130)) = box12112_16_gram306_run0 := by decide +kernel

private theorem box12112_16_gram306_run : box12112_16_gram305_left.bind (run row12112Orientation.signs 21 0x619464838453436143106194403164804310918240319286863243818652653281326132803260322130) = box12112_16_gram306_run0 :=
  box12112_16_gram306_run0_eq

def box12112_16_gram306 : Tree 12 := .close 21 0x619464838453436143106194403164804310918240319286863243818652653281326132803260322130
private theorem box12112_16_gram306_checked : box12112_16_gram306.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram305_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram306_run (by decide +kernel)

private def box12112_16_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram305_right.bind (run row12112Orientation.signs 13 0x9021956292717132703292867283538291828632653281322130))).map Grid.toRows)
private def box12112_16_gram307_run0 : Option (Grid 12) := box12112_16_gram307_run0Rows.map Grid.ofRows
private theorem box12112_16_gram307_run0_eq : (box12112_16_gram305_right.bind (run row12112Orientation.signs 13 0x9021956292717132703292867283538291828632653281322130)) = box12112_16_gram307_run0 := by decide +kernel

private theorem box12112_16_gram307_run : box12112_16_gram305_right.bind (run row12112Orientation.signs 13 0x9021956292717132703292867283538291828632653281322130) = box12112_16_gram307_run0 :=
  box12112_16_gram307_run0_eq

private def box12112_16_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram307_run0 0 0 3 6 (-67633564140432) false).map Grid.toRows)
private def box12112_16_gram307_left : Option (Grid 12) := box12112_16_gram307_leftRows.map Grid.ofRows
private theorem box12112_16_gram307_left_eq : splitChild? row12112Orientation.signs box12112_16_gram307_run0 0 0 3 6 (-67633564140432) false = box12112_16_gram307_left := by decide +kernel

private def box12112_16_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram307_run0 0 0 3 6 (-67633564140432) true).map Grid.toRows)
private def box12112_16_gram307_right : Option (Grid 12) := box12112_16_gram307_rightRows.map Grid.ofRows
private theorem box12112_16_gram307_right_eq : splitChild? row12112Orientation.signs box12112_16_gram307_run0 0 0 3 6 (-67633564140432) true = box12112_16_gram307_right := by decide +kernel

private def box12112_16_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram307_left.bind (run row12112Orientation.signs 5 0x82969285956386326532))).map Grid.toRows)
private def box12112_16_gram308_run0 : Option (Grid 12) := box12112_16_gram308_run0Rows.map Grid.ofRows
private theorem box12112_16_gram308_run0_eq : (box12112_16_gram307_left.bind (run row12112Orientation.signs 5 0x82969285956386326532)) = box12112_16_gram308_run0 := by decide +kernel

private theorem box12112_16_gram308_run : box12112_16_gram307_left.bind (run row12112Orientation.signs 5 0x82969285956386326532) = box12112_16_gram308_run0 :=
  box12112_16_gram308_run0_eq

def box12112_16_gram308 : Tree 12 := .close 5 0x82969285956386326532
private theorem box12112_16_gram308_checked : box12112_16_gram308.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram307_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram308_run (by decide +kernel)

private def box12112_16_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram307_right.bind (run row12112Orientation.signs 32 0x96859563869295826582538293628652869065988296928692859563806386929582908293629062803290716598928695639263918293628632659892869285867395639362763265326032))).map Grid.toRows)
private def box12112_16_gram309_run0 : Option (Grid 12) := box12112_16_gram309_run0Rows.map Grid.ofRows
private theorem box12112_16_gram309_run0_eq : (box12112_16_gram307_right.bind (run row12112Orientation.signs 32 0x96859563869295826582538293628652869065988296928692859563806386929582908293629062803290716598928695639263918293628632659892869285867395639362763265326032)) = box12112_16_gram309_run0 := by decide +kernel

private def box12112_16_gram309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram309_run0.bind (run row12112Orientation.signs 6 0x968595638692958265825382))).map Grid.toRows)
private def box12112_16_gram309_run32 : Option (Grid 12) := box12112_16_gram309_run32Rows.map Grid.ofRows
private theorem box12112_16_gram309_run32_eq : (box12112_16_gram309_run0.bind (run row12112Orientation.signs 6 0x968595638692958265825382)) = box12112_16_gram309_run32 := by decide +kernel

private theorem box12112_16_gram309_run : box12112_16_gram307_right.bind (run row12112Orientation.signs 38 0x96859563869295826582538293628652869065988296928692859563806386929582908293629062803290716598928695639263918293628632659892869285867395639362763265326032) = box12112_16_gram309_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x96859563869295826582538293628652869065988296928692859563806386929582908293629062803290716598928695639263918293628632659892869285867395639362763265326032 box12112_16_gram309_run0_eq (box12112_16_gram309_run32_eq)

def box12112_16_gram309 : Tree 12 := .close 38 0x96859563869295826582538293628652869065988296928692859563806386929582908293629062803290716598928695639263918293628632659892869285867395639362763265326032
private theorem box12112_16_gram309_checked : box12112_16_gram309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram307_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram309_run (by decide +kernel)

def box12112_16_gram307 : Tree 12 := .split 13 0x9021956292717132703292867283538291828632653281322130 3 6 (-67633564140432) box12112_16_gram308 box12112_16_gram309
private theorem box12112_16_gram307_checked : box12112_16_gram307.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram305_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram307_run box12112_16_gram307_left_eq box12112_16_gram307_right_eq box12112_16_gram308_checked box12112_16_gram309_checked

def box12112_16_gram305 : Tree 12 := .split 0 0x0 2 3 (70890125179713) box12112_16_gram306 box12112_16_gram307
private theorem box12112_16_gram305_checked : box12112_16_gram305.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram299_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram305_run box12112_16_gram305_left_eq box12112_16_gram305_right_eq box12112_16_gram306_checked box12112_16_gram307_checked

def box12112_16_gram299 : Tree 12 := .split 4 0x6130867372636032 2 8 (-91492429629099) box12112_16_gram300 box12112_16_gram305
private theorem box12112_16_gram299_checked : box12112_16_gram299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram298_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram299_run box12112_16_gram299_left_eq box12112_16_gram299_right_eq box12112_16_gram300_checked box12112_16_gram305_checked

private def box12112_16_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram298_right.bind (run row12112Orientation.signs 6 0x613051207263506365326032))).map Grid.toRows)
private def box12112_16_gram310_run0 : Option (Grid 12) := box12112_16_gram310_run0Rows.map Grid.ofRows
private theorem box12112_16_gram310_run0_eq : (box12112_16_gram298_right.bind (run row12112Orientation.signs 6 0x613051207263506365326032)) = box12112_16_gram310_run0 := by decide +kernel

private theorem box12112_16_gram310_run : box12112_16_gram298_right.bind (run row12112Orientation.signs 6 0x613051207263506365326032) = box12112_16_gram310_run0 :=
  box12112_16_gram310_run0_eq

private def box12112_16_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram310_run0 0 0 2 8 (-91492429629099) false).map Grid.toRows)
private def box12112_16_gram310_left : Option (Grid 12) := box12112_16_gram310_leftRows.map Grid.ofRows
private theorem box12112_16_gram310_left_eq : splitChild? row12112Orientation.signs box12112_16_gram310_run0 0 0 2 8 (-91492429629099) false = box12112_16_gram310_left := by decide +kernel

private def box12112_16_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram310_run0 0 0 2 8 (-91492429629099) true).map Grid.toRows)
private def box12112_16_gram310_right : Option (Grid 12) := box12112_16_gram310_rightRows.map Grid.ofRows
private theorem box12112_16_gram310_right_eq : splitChild? row12112Orientation.signs box12112_16_gram310_run0 0 0 2 8 (-91492429629099) true = box12112_16_gram310_right := by decide +kernel

private theorem box12112_16_gram311_run : box12112_16_gram310_left.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram310_left :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram310_left

private def box12112_16_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram310_left 0 0 2 3 (70890125179713) false).map Grid.toRows)
private def box12112_16_gram311_left : Option (Grid 12) := box12112_16_gram311_leftRows.map Grid.ofRows
private theorem box12112_16_gram311_left_eq : splitChild? row12112Orientation.signs box12112_16_gram310_left 0 0 2 3 (70890125179713) false = box12112_16_gram311_left := by decide +kernel

private def box12112_16_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram310_left 0 0 2 3 (70890125179713) true).map Grid.toRows)
private def box12112_16_gram311_right : Option (Grid 12) := box12112_16_gram311_rightRows.map Grid.ofRows
private theorem box12112_16_gram311_right_eq : splitChild? row12112Orientation.signs box12112_16_gram310_left 0 0 2 3 (70890125179713) true = box12112_16_gram311_right := by decide +kernel

private def box12112_16_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram311_left.bind (run row12112Orientation.signs 8 0x92718673918281327283815251322130))).map Grid.toRows)
private def box12112_16_gram312_run0 : Option (Grid 12) := box12112_16_gram312_run0Rows.map Grid.ofRows
private theorem box12112_16_gram312_run0_eq : (box12112_16_gram311_left.bind (run row12112Orientation.signs 8 0x92718673918281327283815251322130)) = box12112_16_gram312_run0 := by decide +kernel

private theorem box12112_16_gram312_run : box12112_16_gram311_left.bind (run row12112Orientation.signs 8 0x92718673918281327283815251322130) = box12112_16_gram312_run0 :=
  box12112_16_gram312_run0_eq

private def box12112_16_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram312_run0 0 0 3 6 (-43758637837139) false).map Grid.toRows)
private def box12112_16_gram312_left : Option (Grid 12) := box12112_16_gram312_leftRows.map Grid.ofRows
private theorem box12112_16_gram312_left_eq : splitChild? row12112Orientation.signs box12112_16_gram312_run0 0 0 3 6 (-43758637837139) false = box12112_16_gram312_left := by decide +kernel

private def box12112_16_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram312_run0 0 0 3 6 (-43758637837139) true).map Grid.toRows)
private def box12112_16_gram312_right : Option (Grid 12) := box12112_16_gram312_rightRows.map Grid.ofRows
private theorem box12112_16_gram312_right_eq : splitChild? row12112Orientation.signs box12112_16_gram312_run0 0 0 3 6 (-43758637837139) true = box12112_16_gram312_right := by decide +kernel

private def box12112_16_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram312_left.bind (run row12112Orientation.signs 4 0x9562936265326132))).map Grid.toRows)
private def box12112_16_gram313_run0 : Option (Grid 12) := box12112_16_gram313_run0Rows.map Grid.ofRows
private theorem box12112_16_gram313_run0_eq : (box12112_16_gram312_left.bind (run row12112Orientation.signs 4 0x9562936265326132)) = box12112_16_gram313_run0 := by decide +kernel

private theorem box12112_16_gram313_run : box12112_16_gram312_left.bind (run row12112Orientation.signs 4 0x9562936265326132) = box12112_16_gram313_run0 :=
  box12112_16_gram313_run0_eq

private def box12112_16_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram313_run0 0 0 2 8 (-103035995500933) false).map Grid.toRows)
private def box12112_16_gram313_left : Option (Grid 12) := box12112_16_gram313_leftRows.map Grid.ofRows
private theorem box12112_16_gram313_left_eq : splitChild? row12112Orientation.signs box12112_16_gram313_run0 0 0 2 8 (-103035995500933) false = box12112_16_gram313_left := by decide +kernel

private def box12112_16_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram313_run0 0 0 2 8 (-103035995500933) true).map Grid.toRows)
private def box12112_16_gram313_right : Option (Grid 12) := box12112_16_gram313_rightRows.map Grid.ofRows
private theorem box12112_16_gram313_right_eq : splitChild? row12112Orientation.signs box12112_16_gram313_run0 0 0 2 8 (-103035995500933) true = box12112_16_gram313_right := by decide +kernel

private def box12112_16_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram313_left.bind (run row12112Orientation.signs 6 0x829692859563658253828632))).map Grid.toRows)
private def box12112_16_gram314_run0 : Option (Grid 12) := box12112_16_gram314_run0Rows.map Grid.ofRows
private theorem box12112_16_gram314_run0_eq : (box12112_16_gram313_left.bind (run row12112Orientation.signs 6 0x829692859563658253828632)) = box12112_16_gram314_run0 := by decide +kernel

private theorem box12112_16_gram314_run : box12112_16_gram313_left.bind (run row12112Orientation.signs 6 0x829692859563658253828632) = box12112_16_gram314_run0 :=
  box12112_16_gram314_run0_eq

def box12112_16_gram314 : Tree 12 := .close 6 0x829692859563658253828632
private theorem box12112_16_gram314_checked : box12112_16_gram314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram313_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram314_run (by decide +kernel)

private def box12112_16_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram313_right.bind (run row12112Orientation.signs 15 0x619464828491425154969563918293629286428565825382518286328132))).map Grid.toRows)
private def box12112_16_gram315_run0 : Option (Grid 12) := box12112_16_gram315_run0Rows.map Grid.ofRows
private theorem box12112_16_gram315_run0_eq : (box12112_16_gram313_right.bind (run row12112Orientation.signs 15 0x619464828491425154969563918293629286428565825382518286328132)) = box12112_16_gram315_run0 := by decide +kernel

private theorem box12112_16_gram315_run : box12112_16_gram313_right.bind (run row12112Orientation.signs 15 0x619464828491425154969563918293629286428565825382518286328132) = box12112_16_gram315_run0 :=
  box12112_16_gram315_run0_eq

def box12112_16_gram315 : Tree 12 := .close 15 0x619464828491425154969563918293629286428565825382518286328132
private theorem box12112_16_gram315_checked : box12112_16_gram315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram313_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram315_run (by decide +kernel)

def box12112_16_gram313 : Tree 12 := .split 4 0x9562936265326132 2 8 (-103035995500933) box12112_16_gram314 box12112_16_gram315
private theorem box12112_16_gram313_checked : box12112_16_gram313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram312_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram313_run box12112_16_gram313_left_eq box12112_16_gram313_right_eq box12112_16_gram314_checked box12112_16_gram315_checked

private def box12112_16_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram312_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37676838632b16586526532))).map Grid.toRows)
private def box12112_16_gram316_run0 : Option (Grid 12) := box12112_16_gram316_run0Rows.map Grid.ofRows
private theorem box12112_16_gram316_run0_eq : (box12112_16_gram312_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37676838632b16586526532)) = box12112_16_gram316_run0 := by decide +kernel

private theorem box12112_16_gram316_run : box12112_16_gram312_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37676838632b16586526532) = box12112_16_gram316_run0 :=
  box12112_16_gram316_run0_eq

private def box12112_16_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram316_run0 0 0 2 8 (-103035995500933) false).map Grid.toRows)
private def box12112_16_gram316_left : Option (Grid 12) := box12112_16_gram316_leftRows.map Grid.ofRows
private theorem box12112_16_gram316_left_eq : splitChild? row12112Orientation.signs box12112_16_gram316_run0 0 0 2 8 (-103035995500933) false = box12112_16_gram316_left := by decide +kernel

private def box12112_16_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram316_run0 0 0 2 8 (-103035995500933) true).map Grid.toRows)
private def box12112_16_gram316_right : Option (Grid 12) := box12112_16_gram316_rightRows.map Grid.ofRows
private theorem box12112_16_gram316_right_eq : splitChild? row12112Orientation.signs box12112_16_gram316_run0 0 0 2 8 (-103035995500933) true = box12112_16_gram316_right := by decide +kernel

private def box12112_16_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram316_left.bind (run row12112Orientation.signs 29 0x217371b272b1b271b1a5a194b563b263a982b372b1729271a251a821a194b2639182b3727132a2519286a1947283658253829182518286328132))).map Grid.toRows)
private def box12112_16_gram317_run0 : Option (Grid 12) := box12112_16_gram317_run0Rows.map Grid.ofRows
private theorem box12112_16_gram317_run0_eq : (box12112_16_gram316_left.bind (run row12112Orientation.signs 29 0x217371b272b1b271b1a5a194b563b263a982b372b1729271a251a821a194b2639182b3727132a2519286a1947283658253829182518286328132)) = box12112_16_gram317_run0 := by decide +kernel

private theorem box12112_16_gram317_run : box12112_16_gram316_left.bind (run row12112Orientation.signs 29 0x217371b272b1b271b1a5a194b563b263a982b372b1729271a251a821a194b2639182b3727132a2519286a1947283658253829182518286328132) = box12112_16_gram317_run0 :=
  box12112_16_gram317_run0_eq

def box12112_16_gram317 : Tree 12 := .close 29 0x217371b272b1b271b1a5a194b563b263a982b372b1729271a251a821a194b2639182b3727132a2519286a1947283658253829182518286328132
private theorem box12112_16_gram317_checked : box12112_16_gram317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram316_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram317_run (by decide +kernel)

private def box12112_16_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram316_right.bind (run row12112Orientation.signs 31 0x9286927686b376b3b873b372b271b321b1a5a194b563b26392639182b372b172936271329271928672837183b2636582538291825182b372863281327281))).map Grid.toRows)
private def box12112_16_gram318_run0 : Option (Grid 12) := box12112_16_gram318_run0Rows.map Grid.ofRows
private theorem box12112_16_gram318_run0_eq : (box12112_16_gram316_right.bind (run row12112Orientation.signs 31 0x9286927686b376b3b873b372b271b321b1a5a194b563b26392639182b372b172936271329271928672837183b2636582538291825182b372863281327281)) = box12112_16_gram318_run0 := by decide +kernel

private theorem box12112_16_gram318_run : box12112_16_gram316_right.bind (run row12112Orientation.signs 31 0x9286927686b376b3b873b372b271b321b1a5a194b563b26392639182b372b172936271329271928672837183b2636582538291825182b372863281327281) = box12112_16_gram318_run0 :=
  box12112_16_gram318_run0_eq

def box12112_16_gram318 : Tree 12 := .close 31 0x9286927686b376b3b873b372b271b321b1a5a194b563b26392639182b372b172936271329271928672837183b2636582538291825182b372863281327281
private theorem box12112_16_gram318_checked : box12112_16_gram318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram316_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram318_run (by decide +kernel)

def box12112_16_gram316 : Tree 12 := .split 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37676838632b16586526532 2 8 (-103035995500933) box12112_16_gram317 box12112_16_gram318
private theorem box12112_16_gram316_checked : box12112_16_gram316.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram312_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram316_run box12112_16_gram316_left_eq box12112_16_gram316_right_eq box12112_16_gram317_checked box12112_16_gram318_checked

def box12112_16_gram312 : Tree 12 := .split 8 0x92718673918281327283815251322130 3 6 (-43758637837139) box12112_16_gram313 box12112_16_gram316
private theorem box12112_16_gram312_checked : box12112_16_gram312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram311_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram312_run box12112_16_gram312_left_eq box12112_16_gram312_right_eq box12112_16_gram313_checked box12112_16_gram316_checked

private def box12112_16_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram311_right.bind (run row12112Orientation.signs 11 0x92719183817393627132927172837263863281322130))).map Grid.toRows)
private def box12112_16_gram319_run0 : Option (Grid 12) := box12112_16_gram319_run0Rows.map Grid.ofRows
private theorem box12112_16_gram319_run0_eq : (box12112_16_gram311_right.bind (run row12112Orientation.signs 11 0x92719183817393627132927172837263863281322130)) = box12112_16_gram319_run0 := by decide +kernel

private theorem box12112_16_gram319_run : box12112_16_gram311_right.bind (run row12112Orientation.signs 11 0x92719183817393627132927172837263863281322130) = box12112_16_gram319_run0 :=
  box12112_16_gram319_run0_eq

private def box12112_16_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram319_run0 0 0 3 6 (-43758637837139) false).map Grid.toRows)
private def box12112_16_gram319_left : Option (Grid 12) := box12112_16_gram319_leftRows.map Grid.ofRows
private theorem box12112_16_gram319_left_eq : splitChild? row12112Orientation.signs box12112_16_gram319_run0 0 0 3 6 (-43758637837139) false = box12112_16_gram319_left := by decide +kernel

private def box12112_16_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram319_run0 0 0 3 6 (-43758637837139) true).map Grid.toRows)
private def box12112_16_gram319_right : Option (Grid 12) := box12112_16_gram319_rightRows.map Grid.ofRows
private theorem box12112_16_gram319_right_eq : splitChild? row12112Orientation.signs box12112_16_gram319_run0 0 0 3 6 (-43758637837139) true = box12112_16_gram319_right := by decide +kernel

private def box12112_16_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram319_left.bind (run row12112Orientation.signs 9 0x829692869285867395639562936286326532))).map Grid.toRows)
private def box12112_16_gram320_run0 : Option (Grid 12) := box12112_16_gram320_run0Rows.map Grid.ofRows
private theorem box12112_16_gram320_run0_eq : (box12112_16_gram319_left.bind (run row12112Orientation.signs 9 0x829692869285867395639562936286326532)) = box12112_16_gram320_run0 := by decide +kernel

private theorem box12112_16_gram320_run : box12112_16_gram319_left.bind (run row12112Orientation.signs 9 0x829692869285867395639562936286326532) = box12112_16_gram320_run0 :=
  box12112_16_gram320_run0_eq

def box12112_16_gram320 : Tree 12 := .close 9 0x829692869285867395639562936286326532
private theorem box12112_16_gram320_checked : box12112_16_gram320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram319_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram320_run (by decide +kernel)

private theorem box12112_16_gram321_run : box12112_16_gram319_right.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram319_right :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram319_right

private def box12112_16_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram319_right 0 0 2 8 (-103035995500933) false).map Grid.toRows)
private def box12112_16_gram321_left : Option (Grid 12) := box12112_16_gram321_leftRows.map Grid.ofRows
private theorem box12112_16_gram321_left_eq : splitChild? row12112Orientation.signs box12112_16_gram319_right 0 0 2 8 (-103035995500933) false = box12112_16_gram321_left := by decide +kernel

private def box12112_16_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram319_right 0 0 2 8 (-103035995500933) true).map Grid.toRows)
private def box12112_16_gram321_right : Option (Grid 12) := box12112_16_gram321_rightRows.map Grid.ofRows
private theorem box12112_16_gram321_right_eq : splitChild? row12112Orientation.signs box12112_16_gram319_right 0 0 2 8 (-103035995500933) true = box12112_16_gram321_right := by decide +kernel

private def box12112_16_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram321_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_16_gram322_run0 : Option (Grid 12) := box12112_16_gram322_run0Rows.map Grid.ofRows
private theorem box12112_16_gram322_run0_eq : (box12112_16_gram321_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_16_gram322_run0 := by decide +kernel

private theorem box12112_16_gram322_run : box12112_16_gram321_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_16_gram322_run0 :=
  box12112_16_gram322_run0_eq

def box12112_16_gram322 : Tree 12 := .close 2 0x82968632
private theorem box12112_16_gram322_checked : box12112_16_gram322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram321_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram322_run (by decide +kernel)

private def box12112_16_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram321_right.bind (run row12112Orientation.signs 12 0x829692868632829692868673763292717283718391828132))).map Grid.toRows)
private def box12112_16_gram323_run0 : Option (Grid 12) := box12112_16_gram323_run0Rows.map Grid.ofRows
private theorem box12112_16_gram323_run0_eq : (box12112_16_gram321_right.bind (run row12112Orientation.signs 12 0x829692868632829692868673763292717283718391828132)) = box12112_16_gram323_run0 := by decide +kernel

private theorem box12112_16_gram323_run : box12112_16_gram321_right.bind (run row12112Orientation.signs 12 0x829692868632829692868673763292717283718391828132) = box12112_16_gram323_run0 :=
  box12112_16_gram323_run0_eq

def box12112_16_gram323 : Tree 12 := .close 12 0x829692868632829692868673763292717283718391828132
private theorem box12112_16_gram323_checked : box12112_16_gram323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram321_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram323_run (by decide +kernel)

def box12112_16_gram321 : Tree 12 := .split 0 0x0 2 8 (-103035995500933) box12112_16_gram322 box12112_16_gram323
private theorem box12112_16_gram321_checked : box12112_16_gram321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram319_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram321_run box12112_16_gram321_left_eq box12112_16_gram321_right_eq box12112_16_gram322_checked box12112_16_gram323_checked

def box12112_16_gram319 : Tree 12 := .split 11 0x92719183817393627132927172837263863281322130 3 6 (-43758637837139) box12112_16_gram320 box12112_16_gram321
private theorem box12112_16_gram319_checked : box12112_16_gram319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram311_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram319_run box12112_16_gram319_left_eq box12112_16_gram319_right_eq box12112_16_gram320_checked box12112_16_gram321_checked

def box12112_16_gram311 : Tree 12 := .split 0 0x0 2 3 (70890125179713) box12112_16_gram312 box12112_16_gram319
private theorem box12112_16_gram311_checked : box12112_16_gram311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram310_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram311_run box12112_16_gram311_left_eq box12112_16_gram311_right_eq box12112_16_gram312_checked box12112_16_gram319_checked

private theorem box12112_16_gram324_run : box12112_16_gram310_right.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram310_right :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram310_right

private def box12112_16_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram310_right 0 0 2 3 (70890125179713) false).map Grid.toRows)
private def box12112_16_gram324_left : Option (Grid 12) := box12112_16_gram324_leftRows.map Grid.ofRows
private theorem box12112_16_gram324_left_eq : splitChild? row12112Orientation.signs box12112_16_gram310_right 0 0 2 3 (70890125179713) false = box12112_16_gram324_left := by decide +kernel

private def box12112_16_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram310_right 0 0 2 3 (70890125179713) true).map Grid.toRows)
private def box12112_16_gram324_right : Option (Grid 12) := box12112_16_gram324_rightRows.map Grid.ofRows
private theorem box12112_16_gram324_right_eq : splitChild? row12112Orientation.signs box12112_16_gram310_right 0 0 2 3 (70890125179713) true = box12112_16_gram324_right := by decide +kernel

private def box12112_16_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram324_left.bind (run row12112Orientation.signs 21 0x619491848461648061944031648043104031807386327032438170817283918286526532813261322130))).map Grid.toRows)
private def box12112_16_gram325_run0 : Option (Grid 12) := box12112_16_gram325_run0Rows.map Grid.ofRows
private theorem box12112_16_gram325_run0_eq : (box12112_16_gram324_left.bind (run row12112Orientation.signs 21 0x619491848461648061944031648043104031807386327032438170817283918286526532813261322130)) = box12112_16_gram325_run0 := by decide +kernel

private theorem box12112_16_gram325_run : box12112_16_gram324_left.bind (run row12112Orientation.signs 21 0x619491848461648061944031648043104031807386327032438170817283918286526532813261322130) = box12112_16_gram325_run0 :=
  box12112_16_gram325_run0_eq

def box12112_16_gram325 : Tree 12 := .close 21 0x619491848461648061944031648043104031807386327032438170817283918286526532813261322130
private theorem box12112_16_gram325_checked : box12112_16_gram325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram324_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram325_run (by decide +kernel)

private def box12112_16_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram324_right.bind (run row12112Orientation.signs 4 0x8652421072832130))).map Grid.toRows)
private def box12112_16_gram326_run0 : Option (Grid 12) := box12112_16_gram326_run0Rows.map Grid.ofRows
private theorem box12112_16_gram326_run0_eq : (box12112_16_gram324_right.bind (run row12112Orientation.signs 4 0x8652421072832130)) = box12112_16_gram326_run0 := by decide +kernel

private theorem box12112_16_gram326_run : box12112_16_gram324_right.bind (run row12112Orientation.signs 4 0x8652421072832130) = box12112_16_gram326_run0 :=
  box12112_16_gram326_run0_eq

private def box12112_16_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram326_run0 0 0 3 6 (-43758637837139) false).map Grid.toRows)
private def box12112_16_gram326_left : Option (Grid 12) := box12112_16_gram326_leftRows.map Grid.ofRows
private theorem box12112_16_gram326_left_eq : splitChild? row12112Orientation.signs box12112_16_gram326_run0 0 0 3 6 (-43758637837139) false = box12112_16_gram326_left := by decide +kernel

private def box12112_16_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram326_run0 0 0 3 6 (-43758637837139) true).map Grid.toRows)
private def box12112_16_gram326_right : Option (Grid 12) := box12112_16_gram326_rightRows.map Grid.ofRows
private theorem box12112_16_gram326_right_eq : splitChild? row12112Orientation.signs box12112_16_gram326_run0 0 0 3 6 (-43758637837139) true = box12112_16_gram326_right := by decide +kernel

private def box12112_16_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram326_left.bind (run row12112Orientation.signs 4 0x9562936292716532))).map Grid.toRows)
private def box12112_16_gram327_run0 : Option (Grid 12) := box12112_16_gram327_run0Rows.map Grid.ofRows
private theorem box12112_16_gram327_run0_eq : (box12112_16_gram326_left.bind (run row12112Orientation.signs 4 0x9562936292716532)) = box12112_16_gram327_run0 := by decide +kernel

private theorem box12112_16_gram327_run : box12112_16_gram326_left.bind (run row12112Orientation.signs 4 0x9562936292716532) = box12112_16_gram327_run0 :=
  box12112_16_gram327_run0_eq

private def box12112_16_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram327_run0 0 0 2 8 (-79948863757265) false).map Grid.toRows)
private def box12112_16_gram327_left : Option (Grid 12) := box12112_16_gram327_leftRows.map Grid.ofRows
private theorem box12112_16_gram327_left_eq : splitChild? row12112Orientation.signs box12112_16_gram327_run0 0 0 2 8 (-79948863757265) false = box12112_16_gram327_left := by decide +kernel

private def box12112_16_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram327_run0 0 0 2 8 (-79948863757265) true).map Grid.toRows)
private def box12112_16_gram327_right : Option (Grid 12) := box12112_16_gram327_rightRows.map Grid.ofRows
private theorem box12112_16_gram327_right_eq : splitChild? row12112Orientation.signs box12112_16_gram327_run0 0 0 2 8 (-79948863757265) true = box12112_16_gram327_right := by decide +kernel

private def box12112_16_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram327_left.bind (run row12112Orientation.signs 12 0x829692859563936265989586928692859563658253828632))).map Grid.toRows)
private def box12112_16_gram328_run0 : Option (Grid 12) := box12112_16_gram328_run0Rows.map Grid.ofRows
private theorem box12112_16_gram328_run0_eq : (box12112_16_gram327_left.bind (run row12112Orientation.signs 12 0x829692859563936265989586928692859563658253828632)) = box12112_16_gram328_run0 := by decide +kernel

private theorem box12112_16_gram328_run : box12112_16_gram327_left.bind (run row12112Orientation.signs 12 0x829692859563936265989586928692859563658253828632) = box12112_16_gram328_run0 :=
  box12112_16_gram328_run0_eq

def box12112_16_gram328 : Tree 12 := .close 12 0x829692859563936265989586928692859563658253828632
private theorem box12112_16_gram328_checked : box12112_16_gram328.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram327_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram328_run (by decide +kernel)

private def box12112_16_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram327_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132))).map Grid.toRows)
private def box12112_16_gram329_run0 : Option (Grid 12) := box12112_16_gram329_run0Rows.map Grid.ofRows
private theorem box12112_16_gram329_run0_eq : (box12112_16_gram327_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132)) = box12112_16_gram329_run0 := by decide +kernel

private theorem box12112_16_gram329_run : box12112_16_gram327_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132) = box12112_16_gram329_run0 :=
  box12112_16_gram329_run0_eq

def box12112_16_gram329 : Tree 12 := .close 7 0x9184918284219286428586328132
private theorem box12112_16_gram329_checked : box12112_16_gram329.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram327_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram329_run (by decide +kernel)

def box12112_16_gram327 : Tree 12 := .split 4 0x9562936292716532 2 8 (-79948863757265) box12112_16_gram328 box12112_16_gram329
private theorem box12112_16_gram327_checked : box12112_16_gram327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram326_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram327_run box12112_16_gram327_left_eq box12112_16_gram327_right_eq box12112_16_gram328_checked box12112_16_gram329_checked

private def box12112_16_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram326_right.bind (run row12112Orientation.signs 2 0x61326032))).map Grid.toRows)
private def box12112_16_gram330_run0 : Option (Grid 12) := box12112_16_gram330_run0Rows.map Grid.ofRows
private theorem box12112_16_gram330_run0_eq : (box12112_16_gram326_right.bind (run row12112Orientation.signs 2 0x61326032)) = box12112_16_gram330_run0 := by decide +kernel

private theorem box12112_16_gram330_run : box12112_16_gram326_right.bind (run row12112Orientation.signs 2 0x61326032) = box12112_16_gram330_run0 :=
  box12112_16_gram330_run0_eq

private def box12112_16_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram330_run0 0 0 2 8 (-79948863757265) false).map Grid.toRows)
private def box12112_16_gram330_left : Option (Grid 12) := box12112_16_gram330_leftRows.map Grid.ofRows
private theorem box12112_16_gram330_left_eq : splitChild? row12112Orientation.signs box12112_16_gram330_run0 0 0 2 8 (-79948863757265) false = box12112_16_gram330_left := by decide +kernel

private def box12112_16_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram330_run0 0 0 2 8 (-79948863757265) true).map Grid.toRows)
private def box12112_16_gram330_right : Option (Grid 12) := box12112_16_gram330_rightRows.map Grid.ofRows
private theorem box12112_16_gram330_right_eq : splitChild? row12112Orientation.signs box12112_16_gram330_run0 0 0 2 8 (-79948863757265) true = box12112_16_gram330_right := by decide +kernel

private def box12112_16_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram330_left.bind (run row12112Orientation.signs 9 0x619464838491439191829362928686328132))).map Grid.toRows)
private def box12112_16_gram331_run0 : Option (Grid 12) := box12112_16_gram331_run0Rows.map Grid.ofRows
private theorem box12112_16_gram331_run0_eq : (box12112_16_gram330_left.bind (run row12112Orientation.signs 9 0x619464838491439191829362928686328132)) = box12112_16_gram331_run0 := by decide +kernel

private theorem box12112_16_gram331_run : box12112_16_gram330_left.bind (run row12112Orientation.signs 9 0x619464838491439191829362928686328132) = box12112_16_gram331_run0 :=
  box12112_16_gram331_run0_eq

def box12112_16_gram331 : Tree 12 := .close 9 0x619464838491439191829362928686328132
private theorem box12112_16_gram331_checked : box12112_16_gram331.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram330_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram331_run (by decide +kernel)

private def box12112_16_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram330_right.bind (run row12112Orientation.signs 9 0x619491849182842164804285806386328132))).map Grid.toRows)
private def box12112_16_gram332_run0 : Option (Grid 12) := box12112_16_gram332_run0Rows.map Grid.ofRows
private theorem box12112_16_gram332_run0_eq : (box12112_16_gram330_right.bind (run row12112Orientation.signs 9 0x619491849182842164804285806386328132)) = box12112_16_gram332_run0 := by decide +kernel

private theorem box12112_16_gram332_run : box12112_16_gram330_right.bind (run row12112Orientation.signs 9 0x619491849182842164804285806386328132) = box12112_16_gram332_run0 :=
  box12112_16_gram332_run0_eq

def box12112_16_gram332 : Tree 12 := .close 9 0x619491849182842164804285806386328132
private theorem box12112_16_gram332_checked : box12112_16_gram332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram330_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram332_run (by decide +kernel)

def box12112_16_gram330 : Tree 12 := .split 2 0x61326032 2 8 (-79948863757265) box12112_16_gram331 box12112_16_gram332
private theorem box12112_16_gram330_checked : box12112_16_gram330.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram326_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram330_run box12112_16_gram330_left_eq box12112_16_gram330_right_eq box12112_16_gram331_checked box12112_16_gram332_checked

def box12112_16_gram326 : Tree 12 := .split 4 0x8652421072832130 3 6 (-43758637837139) box12112_16_gram327 box12112_16_gram330
private theorem box12112_16_gram326_checked : box12112_16_gram326.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram324_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram326_run box12112_16_gram326_left_eq box12112_16_gram326_right_eq box12112_16_gram327_checked box12112_16_gram330_checked

def box12112_16_gram324 : Tree 12 := .split 0 0x0 2 3 (70890125179713) box12112_16_gram325 box12112_16_gram326
private theorem box12112_16_gram324_checked : box12112_16_gram324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram310_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram324_run box12112_16_gram324_left_eq box12112_16_gram324_right_eq box12112_16_gram325_checked box12112_16_gram326_checked

def box12112_16_gram310 : Tree 12 := .split 6 0x613051207263506365326032 2 8 (-91492429629099) box12112_16_gram311 box12112_16_gram324
private theorem box12112_16_gram310_checked : box12112_16_gram310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram298_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram310_run box12112_16_gram310_left_eq box12112_16_gram310_right_eq box12112_16_gram311_checked box12112_16_gram324_checked

def box12112_16_gram298 : Tree 12 := .split 0 0x0 3 6 (-55696100988785) box12112_16_gram299 box12112_16_gram310
private theorem box12112_16_gram298_checked : box12112_16_gram298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram278_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram298_run box12112_16_gram298_left_eq box12112_16_gram298_right_eq box12112_16_gram299_checked box12112_16_gram310_checked

def box12112_16_gram278 : Tree 12 := .split 0 0x0 2 3 (54670428252506) box12112_16_gram279 box12112_16_gram298
private theorem box12112_16_gram278_checked : box12112_16_gram278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram277_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram278_run box12112_16_gram278_left_eq box12112_16_gram278_right_eq box12112_16_gram279_checked box12112_16_gram298_checked

private def box12112_16_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram277_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_16_gram333_run0 : Option (Grid 12) := box12112_16_gram333_run0Rows.map Grid.ofRows
private theorem box12112_16_gram333_run0_eq : (box12112_16_gram277_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_16_gram333_run0 := by decide +kernel

private theorem box12112_16_gram333_run : box12112_16_gram277_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_16_gram333_run0 :=
  box12112_16_gram333_run0_eq

private def box12112_16_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram333_run0 0 0 2 3 (54670428252506) false).map Grid.toRows)
private def box12112_16_gram333_left : Option (Grid 12) := box12112_16_gram333_leftRows.map Grid.ofRows
private theorem box12112_16_gram333_left_eq : splitChild? row12112Orientation.signs box12112_16_gram333_run0 0 0 2 3 (54670428252506) false = box12112_16_gram333_left := by decide +kernel

private def box12112_16_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram333_run0 0 0 2 3 (54670428252506) true).map Grid.toRows)
private def box12112_16_gram333_right : Option (Grid 12) := box12112_16_gram333_rightRows.map Grid.ofRows
private theorem box12112_16_gram333_right_eq : splitChild? row12112Orientation.signs box12112_16_gram333_run0 0 0 2 3 (54670428252506) true = box12112_16_gram333_right := by decide +kernel

private def box12112_16_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram333_left.bind (run row12112Orientation.signs 3 0x863286526532))).map Grid.toRows)
private def box12112_16_gram334_run0 : Option (Grid 12) := box12112_16_gram334_run0Rows.map Grid.ofRows
private theorem box12112_16_gram334_run0_eq : (box12112_16_gram333_left.bind (run row12112Orientation.signs 3 0x863286526532)) = box12112_16_gram334_run0 := by decide +kernel

private theorem box12112_16_gram334_run : box12112_16_gram333_left.bind (run row12112Orientation.signs 3 0x863286526532) = box12112_16_gram334_run0 :=
  box12112_16_gram334_run0_eq

private def box12112_16_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram334_run0 0 0 2 8 (-45849389354294) false).map Grid.toRows)
private def box12112_16_gram334_left : Option (Grid 12) := box12112_16_gram334_leftRows.map Grid.ofRows
private theorem box12112_16_gram334_left_eq : splitChild? row12112Orientation.signs box12112_16_gram334_run0 0 0 2 8 (-45849389354294) false = box12112_16_gram334_left := by decide +kernel

private def box12112_16_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram334_run0 0 0 2 8 (-45849389354294) true).map Grid.toRows)
private def box12112_16_gram334_right : Option (Grid 12) := box12112_16_gram334_rightRows.map Grid.ofRows
private theorem box12112_16_gram334_right_eq : splitChild? row12112Orientation.signs box12112_16_gram334_run0 0 0 2 8 (-45849389354294) true = box12112_16_gram334_right := by decide +kernel

private theorem box12112_16_gram335_run : box12112_16_gram334_left.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram334_left :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram334_left

private def box12112_16_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram334_left 0 0 3 6 (-59080474382115) false).map Grid.toRows)
private def box12112_16_gram335_left : Option (Grid 12) := box12112_16_gram335_leftRows.map Grid.ofRows
private theorem box12112_16_gram335_left_eq : splitChild? row12112Orientation.signs box12112_16_gram334_left 0 0 3 6 (-59080474382115) false = box12112_16_gram335_left := by decide +kernel

private def box12112_16_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram334_left 0 0 3 6 (-59080474382115) true).map Grid.toRows)
private def box12112_16_gram335_right : Option (Grid 12) := box12112_16_gram335_rightRows.map Grid.ofRows
private theorem box12112_16_gram335_right_eq : splitChild? row12112Orientation.signs box12112_16_gram334_left 0 0 3 6 (-59080474382115) true = box12112_16_gram335_right := by decide +kernel

private def box12112_16_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram335_left.bind (run row12112Orientation.signs 4 0x63b7768363b77683))).map Grid.toRows)
private def box12112_16_gram336_run0 : Option (Grid 12) := box12112_16_gram336_run0Rows.map Grid.ofRows
private theorem box12112_16_gram336_run0_eq : (box12112_16_gram335_left.bind (run row12112Orientation.signs 4 0x63b7768363b77683)) = box12112_16_gram336_run0 := by decide +kernel

private theorem box12112_16_gram336_run : box12112_16_gram335_left.bind (run row12112Orientation.signs 4 0x63b7768363b77683) = box12112_16_gram336_run0 :=
  box12112_16_gram336_run0_eq

def box12112_16_gram336 : Tree 12 := .close 4 0x63b7768363b77683
private theorem box12112_16_gram336_checked : box12112_16_gram336.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram335_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram336_run (by decide +kernel)

private def box12112_16_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram335_right.bind (run row12112Orientation.signs 4 0x63b7768363828632))).map Grid.toRows)
private def box12112_16_gram337_run0 : Option (Grid 12) := box12112_16_gram337_run0Rows.map Grid.ofRows
private theorem box12112_16_gram337_run0_eq : (box12112_16_gram335_right.bind (run row12112Orientation.signs 4 0x63b7768363828632)) = box12112_16_gram337_run0 := by decide +kernel

private theorem box12112_16_gram337_run : box12112_16_gram335_right.bind (run row12112Orientation.signs 4 0x63b7768363828632) = box12112_16_gram337_run0 :=
  box12112_16_gram337_run0_eq

def box12112_16_gram337 : Tree 12 := .close 4 0x63b7768363828632
private theorem box12112_16_gram337_checked : box12112_16_gram337.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram335_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram337_run (by decide +kernel)

def box12112_16_gram335 : Tree 12 := .split 0 0x0 3 6 (-59080474382115) box12112_16_gram336 box12112_16_gram337
private theorem box12112_16_gram335_checked : box12112_16_gram335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram334_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram335_run box12112_16_gram335_left_eq box12112_16_gram335_right_eq box12112_16_gram336_checked box12112_16_gram337_checked

private def box12112_16_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram334_right.bind (run row12112Orientation.signs 4 0x63b7768363828632))).map Grid.toRows)
private def box12112_16_gram338_run0 : Option (Grid 12) := box12112_16_gram338_run0Rows.map Grid.ofRows
private theorem box12112_16_gram338_run0_eq : (box12112_16_gram334_right.bind (run row12112Orientation.signs 4 0x63b7768363828632)) = box12112_16_gram338_run0 := by decide +kernel

private theorem box12112_16_gram338_run : box12112_16_gram334_right.bind (run row12112Orientation.signs 4 0x63b7768363828632) = box12112_16_gram338_run0 :=
  box12112_16_gram338_run0_eq

def box12112_16_gram338 : Tree 12 := .close 4 0x63b7768363828632
private theorem box12112_16_gram338_checked : box12112_16_gram338.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram334_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram338_run (by decide +kernel)

def box12112_16_gram334 : Tree 12 := .split 3 0x863286526532 2 8 (-45849389354294) box12112_16_gram335 box12112_16_gram338
private theorem box12112_16_gram334_checked : box12112_16_gram334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram333_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram334_run box12112_16_gram334_left_eq box12112_16_gram334_right_eq box12112_16_gram335_checked box12112_16_gram338_checked

private def box12112_16_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram333_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130))).map Grid.toRows)
private def box12112_16_gram339_run0 : Option (Grid 12) := box12112_16_gram339_run0Rows.map Grid.ofRows
private theorem box12112_16_gram339_run0_eq : (box12112_16_gram333_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130)) = box12112_16_gram339_run0 := by decide +kernel

private theorem box12112_16_gram339_run : box12112_16_gram333_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130) = box12112_16_gram339_run0 :=
  box12112_16_gram339_run0_eq

def box12112_16_gram339 : Tree 12 := .close 9 0x403143214021428543818421421081322130
private theorem box12112_16_gram339_checked : box12112_16_gram339.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram333_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram339_run (by decide +kernel)

def box12112_16_gram333 : Tree 12 := .split 1 0x4285 2 3 (54670428252506) box12112_16_gram334 box12112_16_gram339
private theorem box12112_16_gram333_checked : box12112_16_gram333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram277_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram333_run box12112_16_gram333_left_eq box12112_16_gram333_right_eq box12112_16_gram334_checked box12112_16_gram339_checked

def box12112_16_gram277 : Tree 12 := .split 2 0xb2637263 2 8 (-68405297885430) box12112_16_gram278 box12112_16_gram333
theorem box12112_16_gram277_checked : box12112_16_gram277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram276_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram277_run box12112_16_gram277_left_eq box12112_16_gram277_right_eq box12112_16_gram278_checked box12112_16_gram333_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

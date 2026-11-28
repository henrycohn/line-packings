module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box15.Bounds

/-! # Gram checks for row 30129 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_15_gram188_run : box30129_15_gram0_right.bind (run row30129Orientation.signs 0 0x0) = box30129_15_gram0_right :=
  run_from_zero row30129Orientation.signs 0 box30129_15_gram0_right

private def box30129_15_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram0_right 0 0 4 5 (117282897398217) false).map Grid.toRows)
private def box30129_15_gram188_left : Option (Grid 12) := box30129_15_gram188_leftRows.map Grid.ofRows
private theorem box30129_15_gram188_left_eq : splitChild? row30129Orientation.signs box30129_15_gram0_right 0 0 4 5 (117282897398217) false = box30129_15_gram188_left := by decide +kernel

private def box30129_15_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram0_right 0 0 4 5 (117282897398217) true).map Grid.toRows)
private def box30129_15_gram188_right : Option (Grid 12) := box30129_15_gram188_rightRows.map Grid.ofRows
private theorem box30129_15_gram188_right_eq : splitChild? row30129Orientation.signs box30129_15_gram0_right 0 0 4 5 (117282897398217) true = box30129_15_gram188_right := by decide +kernel

private def box30129_15_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram188_left.bind (run row30129Orientation.signs 1 0x4295))).map Grid.toRows)
private def box30129_15_gram189_run0 : Option (Grid 12) := box30129_15_gram189_run0Rows.map Grid.ofRows
private theorem box30129_15_gram189_run0_eq : (box30129_15_gram188_left.bind (run row30129Orientation.signs 1 0x4295)) = box30129_15_gram189_run0 := by decide +kernel

private theorem box30129_15_gram189_run : box30129_15_gram188_left.bind (run row30129Orientation.signs 1 0x4295) = box30129_15_gram189_run0 :=
  box30129_15_gram189_run0_eq

private def box30129_15_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram189_run0 0 0 2 8 (-8002309846043) false).map Grid.toRows)
private def box30129_15_gram189_left : Option (Grid 12) := box30129_15_gram189_leftRows.map Grid.ofRows
private theorem box30129_15_gram189_left_eq : splitChild? row30129Orientation.signs box30129_15_gram189_run0 0 0 2 8 (-8002309846043) false = box30129_15_gram189_left := by decide +kernel

private def box30129_15_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram189_run0 0 0 2 8 (-8002309846043) true).map Grid.toRows)
private def box30129_15_gram189_right : Option (Grid 12) := box30129_15_gram189_rightRows.map Grid.ofRows
private theorem box30129_15_gram189_right_eq : splitChild? row30129Orientation.signs box30129_15_gram189_run0 0 0 2 8 (-8002309846043) true = box30129_15_gram189_right := by decide +kernel

private def box30129_15_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram189_left.bind (run row30129Orientation.signs 1 0x9852))).map Grid.toRows)
private def box30129_15_gram190_run0 : Option (Grid 12) := box30129_15_gram190_run0Rows.map Grid.ofRows
private theorem box30129_15_gram190_run0_eq : (box30129_15_gram189_left.bind (run row30129Orientation.signs 1 0x9852)) = box30129_15_gram190_run0 := by decide +kernel

private theorem box30129_15_gram190_run : box30129_15_gram189_left.bind (run row30129Orientation.signs 1 0x9852) = box30129_15_gram190_run0 :=
  box30129_15_gram190_run0_eq

private def box30129_15_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram190_run0 0 0 5 8 (-87716135059858) false).map Grid.toRows)
private def box30129_15_gram190_left : Option (Grid 12) := box30129_15_gram190_leftRows.map Grid.ofRows
private theorem box30129_15_gram190_left_eq : splitChild? row30129Orientation.signs box30129_15_gram190_run0 0 0 5 8 (-87716135059858) false = box30129_15_gram190_left := by decide +kernel

private def box30129_15_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram190_run0 0 0 5 8 (-87716135059858) true).map Grid.toRows)
private def box30129_15_gram190_right : Option (Grid 12) := box30129_15_gram190_rightRows.map Grid.ofRows
private theorem box30129_15_gram190_right_eq : splitChild? row30129Orientation.signs box30129_15_gram190_run0 0 0 5 8 (-87716135059858) true = box30129_15_gram190_right := by decide +kernel

private def box30129_15_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram190_left.bind (run row30129Orientation.signs 32 0x5241542142b882b5b2852194b2845492425185ba42b882b5b285b294219491545492ba82425185ba42b8b285a2855492ba8285ba42b8b49821a5ba85b285a2859852))).map Grid.toRows)
private def box30129_15_gram191_run0 : Option (Grid 12) := box30129_15_gram191_run0Rows.map Grid.ofRows
private theorem box30129_15_gram191_run0_eq : (box30129_15_gram190_left.bind (run row30129Orientation.signs 32 0x5241542142b882b5b2852194b2845492425185ba42b882b5b285b294219491545492ba82425185ba42b8b285a2855492ba8285ba42b8b49821a5ba85b285a2859852)) = box30129_15_gram191_run0 := by decide +kernel

private def box30129_15_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram191_run0.bind (run row30129Orientation.signs 1 0x5241))).map Grid.toRows)
private def box30129_15_gram191_run32 : Option (Grid 12) := box30129_15_gram191_run32Rows.map Grid.ofRows
private theorem box30129_15_gram191_run32_eq : (box30129_15_gram191_run0.bind (run row30129Orientation.signs 1 0x5241)) = box30129_15_gram191_run32 := by decide +kernel

private theorem box30129_15_gram191_run : box30129_15_gram190_left.bind (run row30129Orientation.signs 33 0x5241542142b882b5b2852194b2845492425185ba42b882b5b285b294219491545492ba82425185ba42b8b285a2855492ba8285ba42b8b49821a5ba85b285a2859852) = box30129_15_gram191_run32 :=
  run_from_eq row30129Orientation.signs 32 1 0x5241542142b882b5b2852194b2845492425185ba42b882b5b285b294219491545492ba82425185ba42b8b285a2855492ba8285ba42b8b49821a5ba85b285a2859852 box30129_15_gram191_run0_eq (box30129_15_gram191_run32_eq)

def box30129_15_gram191 : Tree 12 := .close 33 0x5241542142b882b5b2852194b2845492425185ba42b882b5b285b294219491545492ba82425185ba42b8b285a2855492ba8285ba42b8b49821a5ba85b285a2859852
private theorem box30129_15_gram191_checked : box30129_15_gram191.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram190_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram191_run (by decide +kernel)

private def box30129_15_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram190_right.bind (run row30129Orientation.signs 1 0xb285))).map Grid.toRows)
private def box30129_15_gram192_run0 : Option (Grid 12) := box30129_15_gram192_run0Rows.map Grid.ofRows
private theorem box30129_15_gram192_run0_eq : (box30129_15_gram190_right.bind (run row30129Orientation.signs 1 0xb285)) = box30129_15_gram192_run0 := by decide +kernel

private theorem box30129_15_gram192_run : box30129_15_gram190_right.bind (run row30129Orientation.signs 1 0xb285) = box30129_15_gram192_run0 :=
  box30129_15_gram192_run0_eq

private def box30129_15_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram192_run0 0 0 4 5 (75518390487554) false).map Grid.toRows)
private def box30129_15_gram192_left : Option (Grid 12) := box30129_15_gram192_leftRows.map Grid.ofRows
private theorem box30129_15_gram192_left_eq : splitChild? row30129Orientation.signs box30129_15_gram192_run0 0 0 4 5 (75518390487554) false = box30129_15_gram192_left := by decide +kernel

private def box30129_15_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram192_run0 0 0 4 5 (75518390487554) true).map Grid.toRows)
private def box30129_15_gram192_right : Option (Grid 12) := box30129_15_gram192_rightRows.map Grid.ofRows
private theorem box30129_15_gram192_right_eq : splitChild? row30129Orientation.signs box30129_15_gram192_run0 0 0 4 5 (75518390487554) true = box30129_15_gram192_right := by decide +kernel

private def box30129_15_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram192_left.bind (run row30129Orientation.signs 7 0xb498b4858594984242b8b4954295))).map Grid.toRows)
private def box30129_15_gram193_run0 : Option (Grid 12) := box30129_15_gram193_run0Rows.map Grid.ofRows
private theorem box30129_15_gram193_run0_eq : (box30129_15_gram192_left.bind (run row30129Orientation.signs 7 0xb498b4858594984242b8b4954295)) = box30129_15_gram193_run0 := by decide +kernel

private theorem box30129_15_gram193_run : box30129_15_gram192_left.bind (run row30129Orientation.signs 7 0xb498b4858594984242b8b4954295) = box30129_15_gram193_run0 :=
  box30129_15_gram193_run0_eq

def box30129_15_gram193 : Tree 12 := .close 7 0xb498b4858594984242b8b4954295
private theorem box30129_15_gram193_checked : box30129_15_gram193.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram192_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram193_run (by decide +kernel)

private def box30129_15_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram192_right.bind (run row30129Orientation.signs 10 0x4251219442b8b49898424251219442b8b4859154))).map Grid.toRows)
private def box30129_15_gram194_run0 : Option (Grid 12) := box30129_15_gram194_run0Rows.map Grid.ofRows
private theorem box30129_15_gram194_run0_eq : (box30129_15_gram192_right.bind (run row30129Orientation.signs 10 0x4251219442b8b49898424251219442b8b4859154)) = box30129_15_gram194_run0 := by decide +kernel

private theorem box30129_15_gram194_run : box30129_15_gram192_right.bind (run row30129Orientation.signs 10 0x4251219442b8b49898424251219442b8b4859154) = box30129_15_gram194_run0 :=
  box30129_15_gram194_run0_eq

private def box30129_15_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram194_run0 0 0 2 8 (-41618401146609) false).map Grid.toRows)
private def box30129_15_gram194_left : Option (Grid 12) := box30129_15_gram194_leftRows.map Grid.ofRows
private theorem box30129_15_gram194_left_eq : splitChild? row30129Orientation.signs box30129_15_gram194_run0 0 0 2 8 (-41618401146609) false = box30129_15_gram194_left := by decide +kernel

private def box30129_15_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram194_run0 0 0 2 8 (-41618401146609) true).map Grid.toRows)
private def box30129_15_gram194_right : Option (Grid 12) := box30129_15_gram194_rightRows.map Grid.ofRows
private theorem box30129_15_gram194_right_eq : splitChild? row30129Orientation.signs box30129_15_gram194_run0 0 0 2 8 (-41618401146609) true = box30129_15_gram194_right := by decide +kernel

private def box30129_15_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram194_left.bind (run row30129Orientation.signs 16 0xb842425154b842b8b498b29898b4b562984292b842b8b498b298b284984242b8))).map Grid.toRows)
private def box30129_15_gram195_run0 : Option (Grid 12) := box30129_15_gram195_run0Rows.map Grid.ofRows
private theorem box30129_15_gram195_run0_eq : (box30129_15_gram194_left.bind (run row30129Orientation.signs 16 0xb842425154b842b8b498b29898b4b562984292b842b8b498b298b284984242b8)) = box30129_15_gram195_run0 := by decide +kernel

private theorem box30129_15_gram195_run : box30129_15_gram194_left.bind (run row30129Orientation.signs 16 0xb842425154b842b8b498b29898b4b562984292b842b8b498b298b284984242b8) = box30129_15_gram195_run0 :=
  box30129_15_gram195_run0_eq

def box30129_15_gram195 : Tree 12 := .close 16 0xb842425154b842b8b498b29898b4b562984292b842b8b498b298b284984242b8
private theorem box30129_15_gram195_checked : box30129_15_gram195.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram194_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram195_run (by decide +kernel)

private def box30129_15_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram194_right.bind (run row30129Orientation.signs 4 0x42b882b5b285b284))).map Grid.toRows)
private def box30129_15_gram196_run0 : Option (Grid 12) := box30129_15_gram196_run0Rows.map Grid.ofRows
private theorem box30129_15_gram196_run0_eq : (box30129_15_gram194_right.bind (run row30129Orientation.signs 4 0x42b882b5b285b284)) = box30129_15_gram196_run0 := by decide +kernel

private theorem box30129_15_gram196_run : box30129_15_gram194_right.bind (run row30129Orientation.signs 4 0x42b882b5b285b284) = box30129_15_gram196_run0 :=
  box30129_15_gram196_run0_eq

def box30129_15_gram196 : Tree 12 := .close 4 0x42b882b5b285b284
private theorem box30129_15_gram196_checked : box30129_15_gram196.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram194_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram196_run (by decide +kernel)

def box30129_15_gram194 : Tree 12 := .split 10 0x4251219442b8b49898424251219442b8b4859154 2 8 (-41618401146609) box30129_15_gram195 box30129_15_gram196
private theorem box30129_15_gram194_checked : box30129_15_gram194.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram192_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram194_run box30129_15_gram194_left_eq box30129_15_gram194_right_eq box30129_15_gram195_checked box30129_15_gram196_checked

def box30129_15_gram192 : Tree 12 := .split 1 0xb285 4 5 (75518390487554) box30129_15_gram193 box30129_15_gram194
private theorem box30129_15_gram192_checked : box30129_15_gram192.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram190_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram192_run box30129_15_gram192_left_eq box30129_15_gram192_right_eq box30129_15_gram193_checked box30129_15_gram194_checked

def box30129_15_gram190 : Tree 12 := .split 1 0x9852 5 8 (-87716135059858) box30129_15_gram191 box30129_15_gram192
private theorem box30129_15_gram190_checked : box30129_15_gram190.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram189_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram190_run box30129_15_gram190_left_eq box30129_15_gram190_right_eq box30129_15_gram191_checked box30129_15_gram192_checked

private def box30129_15_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram189_right.bind (run row30129Orientation.signs 29 0x9284925498b254924251542142b882b521b5b285b1942194b28485b25492425142b8b498b2852194915485b25492984242b8b498b28585929852))).map Grid.toRows)
private def box30129_15_gram197_run0 : Option (Grid 12) := box30129_15_gram197_run0Rows.map Grid.ofRows
private theorem box30129_15_gram197_run0_eq : (box30129_15_gram189_right.bind (run row30129Orientation.signs 29 0x9284925498b254924251542142b882b521b5b285b1942194b28485b25492425142b8b498b2852194915485b25492984242b8b498b28585929852)) = box30129_15_gram197_run0 := by decide +kernel

private theorem box30129_15_gram197_run : box30129_15_gram189_right.bind (run row30129Orientation.signs 29 0x9284925498b254924251542142b882b521b5b285b1942194b28485b25492425142b8b498b2852194915485b25492984242b8b498b28585929852) = box30129_15_gram197_run0 :=
  box30129_15_gram197_run0_eq

def box30129_15_gram197 : Tree 12 := .close 29 0x9284925498b254924251542142b882b521b5b285b1942194b28485b25492425142b8b498b2852194915485b25492984242b8b498b28585929852
private theorem box30129_15_gram197_checked : box30129_15_gram197.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram189_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram197_run (by decide +kernel)

def box30129_15_gram189 : Tree 12 := .split 1 0x4295 2 8 (-8002309846043) box30129_15_gram190 box30129_15_gram197
private theorem box30129_15_gram189_checked : box30129_15_gram189.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram188_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram189_run box30129_15_gram189_left_eq box30129_15_gram189_right_eq box30129_15_gram190_checked box30129_15_gram197_checked

private def box30129_15_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram188_right.bind (run row30129Orientation.signs 3 0xb48581a4a451))).map Grid.toRows)
private def box30129_15_gram198_run0 : Option (Grid 12) := box30129_15_gram198_run0Rows.map Grid.ofRows
private theorem box30129_15_gram198_run0_eq : (box30129_15_gram188_right.bind (run row30129Orientation.signs 3 0xb48581a4a451)) = box30129_15_gram198_run0 := by decide +kernel

private theorem box30129_15_gram198_run : box30129_15_gram188_right.bind (run row30129Orientation.signs 3 0xb48581a4a451) = box30129_15_gram198_run0 :=
  box30129_15_gram198_run0_eq

private def box30129_15_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram198_run0 0 0 2 8 (-8002309846043) false).map Grid.toRows)
private def box30129_15_gram198_left : Option (Grid 12) := box30129_15_gram198_leftRows.map Grid.ofRows
private theorem box30129_15_gram198_left_eq : splitChild? row30129Orientation.signs box30129_15_gram198_run0 0 0 2 8 (-8002309846043) false = box30129_15_gram198_left := by decide +kernel

private def box30129_15_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram198_run0 0 0 2 8 (-8002309846043) true).map Grid.toRows)
private def box30129_15_gram198_right : Option (Grid 12) := box30129_15_gram198_rightRows.map Grid.ofRows
private theorem box30129_15_gram198_right_eq : splitChild? row30129Orientation.signs box30129_15_gram198_run0 0 0 2 8 (-8002309846043) true = box30129_15_gram198_right := by decide +kernel

private def box30129_15_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram198_left.bind (run row30129Orientation.signs 1 0x9852))).map Grid.toRows)
private def box30129_15_gram199_run0 : Option (Grid 12) := box30129_15_gram199_run0Rows.map Grid.ofRows
private theorem box30129_15_gram199_run0_eq : (box30129_15_gram198_left.bind (run row30129Orientation.signs 1 0x9852)) = box30129_15_gram199_run0 := by decide +kernel

private theorem box30129_15_gram199_run : box30129_15_gram198_left.bind (run row30129Orientation.signs 1 0x9852) = box30129_15_gram199_run0 :=
  box30129_15_gram199_run0_eq

private def box30129_15_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram199_run0 0 0 5 8 (-87716135059858) false).map Grid.toRows)
private def box30129_15_gram199_left : Option (Grid 12) := box30129_15_gram199_leftRows.map Grid.ofRows
private theorem box30129_15_gram199_left_eq : splitChild? row30129Orientation.signs box30129_15_gram199_run0 0 0 5 8 (-87716135059858) false = box30129_15_gram199_left := by decide +kernel

private def box30129_15_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram199_run0 0 0 5 8 (-87716135059858) true).map Grid.toRows)
private def box30129_15_gram199_right : Option (Grid 12) := box30129_15_gram199_rightRows.map Grid.ofRows
private theorem box30129_15_gram199_right_eq : splitChild? row30129Orientation.signs box30129_15_gram199_run0 0 0 5 8 (-87716135059858) true = box30129_15_gram199_right := by decide +kernel

private def box30129_15_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram199_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_15_gram200_run0 : Option (Grid 12) := box30129_15_gram200_run0Rows.map Grid.ofRows
private theorem box30129_15_gram200_run0_eq : (box30129_15_gram199_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_15_gram200_run0 := by decide +kernel

private theorem box30129_15_gram200_run : box30129_15_gram199_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_15_gram200_run0 :=
  box30129_15_gram200_run0_eq

def box30129_15_gram200 : Tree 12 := .close 1 0x8054
private theorem box30129_15_gram200_checked : box30129_15_gram200.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram199_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram200_run (by decide +kernel)

private def box30129_15_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram199_right.bind (run row30129Orientation.signs 2 0x42b8b285))).map Grid.toRows)
private def box30129_15_gram201_run0 : Option (Grid 12) := box30129_15_gram201_run0Rows.map Grid.ofRows
private theorem box30129_15_gram201_run0_eq : (box30129_15_gram199_right.bind (run row30129Orientation.signs 2 0x42b8b285)) = box30129_15_gram201_run0 := by decide +kernel

private theorem box30129_15_gram201_run : box30129_15_gram199_right.bind (run row30129Orientation.signs 2 0x42b8b285) = box30129_15_gram201_run0 :=
  box30129_15_gram201_run0_eq

private def box30129_15_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram201_run0 0 0 4 5 (159047404308879) false).map Grid.toRows)
private def box30129_15_gram201_left : Option (Grid 12) := box30129_15_gram201_leftRows.map Grid.ofRows
private theorem box30129_15_gram201_left_eq : splitChild? row30129Orientation.signs box30129_15_gram201_run0 0 0 4 5 (159047404308879) false = box30129_15_gram201_left := by decide +kernel

private def box30129_15_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram201_run0 0 0 4 5 (159047404308879) true).map Grid.toRows)
private def box30129_15_gram201_right : Option (Grid 12) := box30129_15_gram201_rightRows.map Grid.ofRows
private theorem box30129_15_gram201_right_eq : splitChild? row30129Orientation.signs box30129_15_gram201_run0 0 0 4 5 (159047404308879) true = box30129_15_gram201_right := by decide +kernel

private def box30129_15_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram201_left.bind (run row30129Orientation.signs 6 0x425121944251219491544251))).map Grid.toRows)
private def box30129_15_gram202_run0 : Option (Grid 12) := box30129_15_gram202_run0Rows.map Grid.ofRows
private theorem box30129_15_gram202_run0_eq : (box30129_15_gram201_left.bind (run row30129Orientation.signs 6 0x425121944251219491544251)) = box30129_15_gram202_run0 := by decide +kernel

private theorem box30129_15_gram202_run : box30129_15_gram201_left.bind (run row30129Orientation.signs 6 0x425121944251219491544251) = box30129_15_gram202_run0 :=
  box30129_15_gram202_run0_eq

private def box30129_15_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram202_run0 0 0 2 8 (-41618401146609) false).map Grid.toRows)
private def box30129_15_gram202_left : Option (Grid 12) := box30129_15_gram202_leftRows.map Grid.ofRows
private theorem box30129_15_gram202_left_eq : splitChild? row30129Orientation.signs box30129_15_gram202_run0 0 0 2 8 (-41618401146609) false = box30129_15_gram202_left := by decide +kernel

private def box30129_15_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram202_run0 0 0 2 8 (-41618401146609) true).map Grid.toRows)
private def box30129_15_gram202_right : Option (Grid 12) := box30129_15_gram202_rightRows.map Grid.ofRows
private theorem box30129_15_gram202_right_eq : splitChild? row30129Orientation.signs box30129_15_gram202_run0 0 0 2 8 (-41618401146609) true = box30129_15_gram202_right := by decide +kernel

private def box30129_15_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram202_left.bind (run row30129Orientation.signs 17 0xb9849842425182b992b842b8b498b2982194b2849842425142b8b4982194984242b8))).map Grid.toRows)
private def box30129_15_gram203_run0 : Option (Grid 12) := box30129_15_gram203_run0Rows.map Grid.ofRows
private theorem box30129_15_gram203_run0_eq : (box30129_15_gram202_left.bind (run row30129Orientation.signs 17 0xb9849842425182b992b842b8b498b2982194b2849842425142b8b4982194984242b8)) = box30129_15_gram203_run0 := by decide +kernel

private theorem box30129_15_gram203_run : box30129_15_gram202_left.bind (run row30129Orientation.signs 17 0xb9849842425182b992b842b8b498b2982194b2849842425142b8b4982194984242b8) = box30129_15_gram203_run0 :=
  box30129_15_gram203_run0_eq

def box30129_15_gram203 : Tree 12 := .close 17 0xb9849842425182b992b842b8b498b2982194b2849842425142b8b4982194984242b8
private theorem box30129_15_gram203_checked : box30129_15_gram203.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram202_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram203_run (by decide +kernel)

private def box30129_15_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram202_right.bind (run row30129Orientation.signs 6 0xb9849842425142b821989842))).map Grid.toRows)
private def box30129_15_gram204_run0 : Option (Grid 12) := box30129_15_gram204_run0Rows.map Grid.ofRows
private theorem box30129_15_gram204_run0_eq : (box30129_15_gram202_right.bind (run row30129Orientation.signs 6 0xb9849842425142b821989842)) = box30129_15_gram204_run0 := by decide +kernel

private theorem box30129_15_gram204_run : box30129_15_gram202_right.bind (run row30129Orientation.signs 6 0xb9849842425142b821989842) = box30129_15_gram204_run0 :=
  box30129_15_gram204_run0_eq

def box30129_15_gram204 : Tree 12 := .close 6 0xb9849842425142b821989842
private theorem box30129_15_gram204_checked : box30129_15_gram204.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram202_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram204_run (by decide +kernel)

def box30129_15_gram202 : Tree 12 := .split 6 0x425121944251219491544251 2 8 (-41618401146609) box30129_15_gram203 box30129_15_gram204
private theorem box30129_15_gram202_checked : box30129_15_gram202.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram201_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram202_run box30129_15_gram202_left_eq box30129_15_gram202_right_eq box30129_15_gram203_checked box30129_15_gram204_checked

private def box30129_15_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram201_right.bind (run row30129Orientation.signs 21 0x217472a5a254425121744251217472a5a2544251219891a5a2854285a97575a481a471a498549154a451))).map Grid.toRows)
private def box30129_15_gram205_run0 : Option (Grid 12) := box30129_15_gram205_run0Rows.map Grid.ofRows
private theorem box30129_15_gram205_run0_eq : (box30129_15_gram201_right.bind (run row30129Orientation.signs 21 0x217472a5a254425121744251217472a5a2544251219891a5a2854285a97575a481a471a498549154a451)) = box30129_15_gram205_run0 := by decide +kernel

private theorem box30129_15_gram205_run : box30129_15_gram201_right.bind (run row30129Orientation.signs 21 0x217472a5a254425121744251217472a5a2544251219891a5a2854285a97575a481a471a498549154a451) = box30129_15_gram205_run0 :=
  box30129_15_gram205_run0_eq

private def box30129_15_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram205_run0 0 0 2 8 (-41618401146609) false).map Grid.toRows)
private def box30129_15_gram205_left : Option (Grid 12) := box30129_15_gram205_leftRows.map Grid.ofRows
private theorem box30129_15_gram205_left_eq : splitChild? row30129Orientation.signs box30129_15_gram205_run0 0 0 2 8 (-41618401146609) false = box30129_15_gram205_left := by decide +kernel

private def box30129_15_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram205_run0 0 0 2 8 (-41618401146609) true).map Grid.toRows)
private def box30129_15_gram205_right : Option (Grid 12) := box30129_15_gram205_rightRows.map Grid.ofRows
private theorem box30129_15_gram205_right_eq : splitChild? row30129Orientation.signs box30129_15_gram205_run0 0 0 2 8 (-41618401146609) true = box30129_15_gram205_right := by decide +kernel

private theorem box30129_15_gram206_run : box30129_15_gram205_left.bind (run row30129Orientation.signs 0 0x0) = box30129_15_gram205_left :=
  run_from_zero row30129Orientation.signs 0 box30129_15_gram205_left

private def box30129_15_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram205_left 0 0 5 8 (-58325896544593) false).map Grid.toRows)
private def box30129_15_gram206_left : Option (Grid 12) := box30129_15_gram206_leftRows.map Grid.ofRows
private theorem box30129_15_gram206_left_eq : splitChild? row30129Orientation.signs box30129_15_gram205_left 0 0 5 8 (-58325896544593) false = box30129_15_gram206_left := by decide +kernel

private def box30129_15_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram205_left 0 0 5 8 (-58325896544593) true).map Grid.toRows)
private def box30129_15_gram206_right : Option (Grid 12) := box30129_15_gram206_rightRows.map Grid.ofRows
private theorem box30129_15_gram206_right_eq : splitChild? row30129Orientation.signs box30129_15_gram205_left 0 0 5 8 (-58325896544593) true = box30129_15_gram206_right := by decide +kernel

private def box30129_15_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram206_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_15_gram207_run0 : Option (Grid 12) := box30129_15_gram207_run0Rows.map Grid.ofRows
private theorem box30129_15_gram207_run0_eq : (box30129_15_gram206_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_15_gram207_run0 := by decide +kernel

private theorem box30129_15_gram207_run : box30129_15_gram206_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_15_gram207_run0 :=
  box30129_15_gram207_run0_eq

def box30129_15_gram207 : Tree 12 := .close 1 0x8054
private theorem box30129_15_gram207_checked : box30129_15_gram207.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram206_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram207_run (by decide +kernel)

private def box30129_15_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram206_right.bind (run row30129Orientation.signs 32 0x105250b1b5812150b18581a4b184b0628152b052605250b1b5818541b284b184b0628152b052605250b1b58142518541a485b2854285b1852185b284b1846582b0628152b052605250b1b581548142518541218581a4b284b18486b26582b0628152b052605250b1548142518541a485b2854285b185218581a4b284b18486b26582b0628152b052603250b1425185413210a485b2854285b1852185b18486b2b0628152b0526032b451854131203210b185b28481524251502131203210218581a4b184218481524251a485b2854285))).map Grid.toRows)
private def box30129_15_gram208_run0 : Option (Grid 12) := box30129_15_gram208_run0Rows.map Grid.ofRows
private theorem box30129_15_gram208_run0_eq : (box30129_15_gram206_right.bind (run row30129Orientation.signs 32 0x105250b1b5812150b18581a4b184b0628152b052605250b1b5818541b284b184b0628152b052605250b1b58142518541a485b2854285b1852185b284b1846582b0628152b052605250b1b581548142518541218581a4b284b18486b26582b0628152b052605250b1548142518541a485b2854285b185218581a4b284b18486b26582b0628152b052603250b1425185413210a485b2854285b1852185b18486b2b0628152b0526032b451854131203210b185b28481524251502131203210218581a4b184218481524251a485b2854285)) = box30129_15_gram208_run0 := by decide +kernel

private def box30129_15_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram208_run0.bind (run row30129Orientation.signs 32 0x105250b1b5812150b18581a4b184b0628152b052605250b1b5818541b284b184b0628152b052605250b1b58142518541a485b2854285b1852185b284b1846582b0628152b052605250b1b581548142518541218581a4b284b18486b26582b0628152b052605250b1548142518541a485b2854285b185218581a4b284b18486b26582b0628152b052603250b142518541))).map Grid.toRows)
private def box30129_15_gram208_run32 : Option (Grid 12) := box30129_15_gram208_run32Rows.map Grid.ofRows
private theorem box30129_15_gram208_run32_eq : (box30129_15_gram208_run0.bind (run row30129Orientation.signs 32 0x105250b1b5812150b18581a4b184b0628152b052605250b1b5818541b284b184b0628152b052605250b1b58142518541a485b2854285b1852185b284b1846582b0628152b052605250b1b581548142518541218581a4b284b18486b26582b0628152b052605250b1548142518541a485b2854285b185218581a4b284b18486b26582b0628152b052603250b142518541)) = box30129_15_gram208_run32 := by decide +kernel

private def box30129_15_gram208_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram208_run32.bind (run row30129Orientation.signs 32 0x105250b1b5812150b18581a4b184b0628152b052605250b1b5818541b284b184b0628152b052605250b1b58142518541a485b2854285b1852185b284b1846582b0628152b052605250b1b58154814251))).map Grid.toRows)
private def box30129_15_gram208_run64 : Option (Grid 12) := box30129_15_gram208_run64Rows.map Grid.ofRows
private theorem box30129_15_gram208_run64_eq : (box30129_15_gram208_run32.bind (run row30129Orientation.signs 32 0x105250b1b5812150b18581a4b184b0628152b052605250b1b5818541b284b184b0628152b052605250b1b58142518541a485b2854285b1852185b284b1846582b0628152b052605250b1b58154814251)) = box30129_15_gram208_run64 := by decide +kernel

private def box30129_15_gram208_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram208_run64.bind (run row30129Orientation.signs 8 0x105250b1b5812150b18581a4b184b062))).map Grid.toRows)
private def box30129_15_gram208_run96 : Option (Grid 12) := box30129_15_gram208_run96Rows.map Grid.ofRows
private theorem box30129_15_gram208_run96_eq : (box30129_15_gram208_run64.bind (run row30129Orientation.signs 8 0x105250b1b5812150b18581a4b184b062)) = box30129_15_gram208_run96 := by decide +kernel

private theorem box30129_15_gram208_run : box30129_15_gram206_right.bind (run row30129Orientation.signs 104 0x105250b1b5812150b18581a4b184b0628152b052605250b1b5818541b284b184b0628152b052605250b1b58142518541a485b2854285b1852185b284b1846582b0628152b052605250b1b581548142518541218581a4b284b18486b26582b0628152b052605250b1548142518541a485b2854285b185218581a4b284b18486b26582b0628152b052603250b1425185413210a485b2854285b1852185b18486b2b0628152b0526032b451854131203210b185b28481524251502131203210218581a4b184218481524251a485b2854285) = box30129_15_gram208_run96 :=
  run_from_eq row30129Orientation.signs 32 72 0x105250b1b5812150b18581a4b184b0628152b052605250b1b5818541b284b184b0628152b052605250b1b58142518541a485b2854285b1852185b284b1846582b0628152b052605250b1b581548142518541218581a4b284b18486b26582b0628152b052605250b1548142518541a485b2854285b185218581a4b284b18486b26582b0628152b052603250b1425185413210a485b2854285b1852185b18486b2b0628152b0526032b451854131203210b185b28481524251502131203210218581a4b184218481524251a485b2854285 box30129_15_gram208_run0_eq (run_from_eq row30129Orientation.signs 32 40 0x105250b1b5812150b18581a4b184b0628152b052605250b1b5818541b284b184b0628152b052605250b1b58142518541a485b2854285b1852185b284b1846582b0628152b052605250b1b581548142518541218581a4b284b18486b26582b0628152b052605250b1548142518541a485b2854285b185218581a4b284b18486b26582b0628152b052603250b142518541 box30129_15_gram208_run32_eq (run_from_eq row30129Orientation.signs 32 8 0x105250b1b5812150b18581a4b184b0628152b052605250b1b5818541b284b184b0628152b052605250b1b58142518541a485b2854285b1852185b284b1846582b0628152b052605250b1b58154814251 box30129_15_gram208_run64_eq (box30129_15_gram208_run96_eq)))

def box30129_15_gram208 : Tree 12 := .close 104 0x105250b1b5812150b18581a4b184b0628152b052605250b1b5818541b284b184b0628152b052605250b1b58142518541a485b2854285b1852185b284b1846582b0628152b052605250b1b581548142518541218581a4b284b18486b26582b0628152b052605250b1548142518541a485b2854285b185218581a4b284b18486b26582b0628152b052603250b1425185413210a485b2854285b1852185b18486b2b0628152b0526032b451854131203210b185b28481524251502131203210218581a4b184218481524251a485b2854285
private theorem box30129_15_gram208_checked : box30129_15_gram208.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram206_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram208_run (by decide +kernel)

def box30129_15_gram206 : Tree 12 := .split 0 0x0 5 8 (-58325896544593) box30129_15_gram207 box30129_15_gram208
private theorem box30129_15_gram206_checked : box30129_15_gram206.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram205_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram206_run box30129_15_gram206_left_eq box30129_15_gram206_right_eq box30129_15_gram207_checked box30129_15_gram208_checked

private def box30129_15_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram205_right.bind (run row30129Orientation.signs 16 0x2194918281529842854292814251924121984285819291828152984285424251))).map Grid.toRows)
private def box30129_15_gram209_run0 : Option (Grid 12) := box30129_15_gram209_run0Rows.map Grid.ofRows
private theorem box30129_15_gram209_run0_eq : (box30129_15_gram205_right.bind (run row30129Orientation.signs 16 0x2194918281529842854292814251924121984285819291828152984285424251)) = box30129_15_gram209_run0 := by decide +kernel

private theorem box30129_15_gram209_run : box30129_15_gram205_right.bind (run row30129Orientation.signs 16 0x2194918281529842854292814251924121984285819291828152984285424251) = box30129_15_gram209_run0 :=
  box30129_15_gram209_run0_eq

def box30129_15_gram209 : Tree 12 := .close 16 0x2194918281529842854292814251924121984285819291828152984285424251
private theorem box30129_15_gram209_checked : box30129_15_gram209.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram205_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram209_run (by decide +kernel)

def box30129_15_gram205 : Tree 12 := .split 21 0x217472a5a254425121744251217472a5a2544251219891a5a2854285a97575a481a471a498549154a451 2 8 (-41618401146609) box30129_15_gram206 box30129_15_gram209
private theorem box30129_15_gram205_checked : box30129_15_gram205.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram201_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram205_run box30129_15_gram205_left_eq box30129_15_gram205_right_eq box30129_15_gram206_checked box30129_15_gram209_checked

def box30129_15_gram201 : Tree 12 := .split 2 0x42b8b285 4 5 (159047404308879) box30129_15_gram202 box30129_15_gram205
private theorem box30129_15_gram201_checked : box30129_15_gram201.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram199_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram201_run box30129_15_gram201_left_eq box30129_15_gram201_right_eq box30129_15_gram202_checked box30129_15_gram205_checked

def box30129_15_gram199 : Tree 12 := .split 1 0x9852 5 8 (-87716135059858) box30129_15_gram200 box30129_15_gram201
private theorem box30129_15_gram199_checked : box30129_15_gram199.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram198_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram199_run box30129_15_gram199_left_eq box30129_15_gram199_right_eq box30129_15_gram200_checked box30129_15_gram201_checked

private def box30129_15_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram198_right.bind (run row30129Orientation.signs 25 0x4251542142b882b521b5b285b194b284b4825482b15285424251b4982194548291829842425142b82198b285859291829852))).map Grid.toRows)
private def box30129_15_gram210_run0 : Option (Grid 12) := box30129_15_gram210_run0Rows.map Grid.ofRows
private theorem box30129_15_gram210_run0_eq : (box30129_15_gram198_right.bind (run row30129Orientation.signs 25 0x4251542142b882b521b5b285b194b284b4825482b15285424251b4982194548291829842425142b82198b285859291829852)) = box30129_15_gram210_run0 := by decide +kernel

private theorem box30129_15_gram210_run : box30129_15_gram198_right.bind (run row30129Orientation.signs 25 0x4251542142b882b521b5b285b194b284b4825482b15285424251b4982194548291829842425142b82198b285859291829852) = box30129_15_gram210_run0 :=
  box30129_15_gram210_run0_eq

def box30129_15_gram210 : Tree 12 := .close 25 0x4251542142b882b521b5b285b194b284b4825482b15285424251b4982194548291829842425142b82198b285859291829852
private theorem box30129_15_gram210_checked : box30129_15_gram210.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram198_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram210_run (by decide +kernel)

def box30129_15_gram198 : Tree 12 := .split 3 0xb48581a4a451 2 8 (-8002309846043) box30129_15_gram199 box30129_15_gram210
private theorem box30129_15_gram198_checked : box30129_15_gram198.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram188_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram198_run box30129_15_gram198_left_eq box30129_15_gram198_right_eq box30129_15_gram199_checked box30129_15_gram210_checked

def box30129_15_gram188 : Tree 12 := .split 0 0x0 4 5 (117282897398217) box30129_15_gram189 box30129_15_gram198
theorem box30129_15_gram188_checked : box30129_15_gram188.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram188_run box30129_15_gram188_left_eq box30129_15_gram188_right_eq box30129_15_gram189_checked box30129_15_gram198_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

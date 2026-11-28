module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

/-! # Gram checks for row 12112 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_22_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram343_right.bind (run row12112Orientation.signs 13 0x4210321021303210213032102130321021303210213032102130))).map Grid.toRows)
private def box12112_22_gram527_run0 : Option (Grid 12) := box12112_22_gram527_run0Rows.map Grid.ofRows
private theorem box12112_22_gram527_run0_eq : (box12112_22_gram343_right.bind (run row12112Orientation.signs 13 0x4210321021303210213032102130321021303210213032102130)) = box12112_22_gram527_run0 := by decide +kernel

private theorem box12112_22_gram527_run : box12112_22_gram343_right.bind (run row12112Orientation.signs 13 0x4210321021303210213032102130321021303210213032102130) = box12112_22_gram527_run0 :=
  box12112_22_gram527_run0_eq

private def box12112_22_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram527_run0 0 0 3 6 (-28930048916524) false).map Grid.toRows)
private def box12112_22_gram527_left : Option (Grid 12) := box12112_22_gram527_leftRows.map Grid.ofRows
private theorem box12112_22_gram527_left_eq : splitChild? row12112Orientation.signs box12112_22_gram527_run0 0 0 3 6 (-28930048916524) false = box12112_22_gram527_left := by decide +kernel

private def box12112_22_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram527_run0 0 0 3 6 (-28930048916524) true).map Grid.toRows)
private def box12112_22_gram527_right : Option (Grid 12) := box12112_22_gram527_rightRows.map Grid.ofRows
private theorem box12112_22_gram527_right_eq : splitChild? row12112Orientation.signs box12112_22_gram527_run0 0 0 3 6 (-28930048916524) true = box12112_22_gram527_right := by decide +kernel

private theorem box12112_22_gram528_run : box12112_22_gram527_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram527_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram527_left

private def box12112_22_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram527_left 0 0 2 8 (-71131076820884) false).map Grid.toRows)
private def box12112_22_gram528_left : Option (Grid 12) := box12112_22_gram528_leftRows.map Grid.ofRows
private theorem box12112_22_gram528_left_eq : splitChild? row12112Orientation.signs box12112_22_gram527_left 0 0 2 8 (-71131076820884) false = box12112_22_gram528_left := by decide +kernel

private def box12112_22_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram527_left 0 0 2 8 (-71131076820884) true).map Grid.toRows)
private def box12112_22_gram528_right : Option (Grid 12) := box12112_22_gram528_rightRows.map Grid.ofRows
private theorem box12112_22_gram528_right_eq : splitChild? row12112Orientation.signs box12112_22_gram527_left 0 0 2 8 (-71131076820884) true = box12112_22_gram528_right := by decide +kernel

private def box12112_22_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram528_left.bind (run row12112Orientation.signs 3 0x927172838632))).map Grid.toRows)
private def box12112_22_gram529_run0 : Option (Grid 12) := box12112_22_gram529_run0Rows.map Grid.ofRows
private theorem box12112_22_gram529_run0_eq : (box12112_22_gram528_left.bind (run row12112Orientation.signs 3 0x927172838632)) = box12112_22_gram529_run0 := by decide +kernel

private theorem box12112_22_gram529_run : box12112_22_gram528_left.bind (run row12112Orientation.signs 3 0x927172838632) = box12112_22_gram529_run0 :=
  box12112_22_gram529_run0_eq

private def box12112_22_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram529_run0 0 0 3 6 (-52606496447788) false).map Grid.toRows)
private def box12112_22_gram529_left : Option (Grid 12) := box12112_22_gram529_leftRows.map Grid.ofRows
private theorem box12112_22_gram529_left_eq : splitChild? row12112Orientation.signs box12112_22_gram529_run0 0 0 3 6 (-52606496447788) false = box12112_22_gram529_left := by decide +kernel

private def box12112_22_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram529_run0 0 0 3 6 (-52606496447788) true).map Grid.toRows)
private def box12112_22_gram529_right : Option (Grid 12) := box12112_22_gram529_rightRows.map Grid.ofRows
private theorem box12112_22_gram529_right_eq : splitChild? row12112Orientation.signs box12112_22_gram529_run0 0 0 3 6 (-52606496447788) true = box12112_22_gram529_right := by decide +kernel

private def box12112_22_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram529_left.bind (run row12112Orientation.signs 5 0x82969285956286326532))).map Grid.toRows)
private def box12112_22_gram530_run0 : Option (Grid 12) := box12112_22_gram530_run0Rows.map Grid.ofRows
private theorem box12112_22_gram530_run0_eq : (box12112_22_gram529_left.bind (run row12112Orientation.signs 5 0x82969285956286326532)) = box12112_22_gram530_run0 := by decide +kernel

private theorem box12112_22_gram530_run : box12112_22_gram529_left.bind (run row12112Orientation.signs 5 0x82969285956286326532) = box12112_22_gram530_run0 :=
  box12112_22_gram530_run0_eq

def box12112_22_gram530 : Tree 12 := .close 5 0x82969285956286326532
private theorem box12112_22_gram530_checked : box12112_22_gram530.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram529_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram530_run (by decide +kernel)

private def box12112_22_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram529_right.bind (run row12112Orientation.signs 3 0x867372636532))).map Grid.toRows)
private def box12112_22_gram531_run0 : Option (Grid 12) := box12112_22_gram531_run0Rows.map Grid.ofRows
private theorem box12112_22_gram531_run0_eq : (box12112_22_gram529_right.bind (run row12112Orientation.signs 3 0x867372636532)) = box12112_22_gram531_run0 := by decide +kernel

private theorem box12112_22_gram531_run : box12112_22_gram529_right.bind (run row12112Orientation.signs 3 0x867372636532) = box12112_22_gram531_run0 :=
  box12112_22_gram531_run0_eq

private def box12112_22_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram531_run0 0 0 2 8 (-93948630028777) false).map Grid.toRows)
private def box12112_22_gram531_left : Option (Grid 12) := box12112_22_gram531_leftRows.map Grid.ofRows
private theorem box12112_22_gram531_left_eq : splitChild? row12112Orientation.signs box12112_22_gram531_run0 0 0 2 8 (-93948630028777) false = box12112_22_gram531_left := by decide +kernel

private def box12112_22_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram531_run0 0 0 2 8 (-93948630028777) true).map Grid.toRows)
private def box12112_22_gram531_right : Option (Grid 12) := box12112_22_gram531_rightRows.map Grid.ofRows
private theorem box12112_22_gram531_right_eq : splitChild? row12112Orientation.signs box12112_22_gram531_run0 0 0 2 8 (-93948630028777) true = box12112_22_gram531_right := by decide +kernel

private def box12112_22_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram531_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_22_gram532_run0 : Option (Grid 12) := box12112_22_gram532_run0Rows.map Grid.ofRows
private theorem box12112_22_gram532_run0_eq : (box12112_22_gram531_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_22_gram532_run0 := by decide +kernel

private theorem box12112_22_gram532_run : box12112_22_gram531_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_22_gram532_run0 :=
  box12112_22_gram532_run0_eq

def box12112_22_gram532 : Tree 12 := .close 2 0x82968632
private theorem box12112_22_gram532_checked : box12112_22_gram532.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram531_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram532_run (by decide +kernel)

private def box12112_22_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram531_right.bind (run row12112Orientation.signs 19 0x9286928595829562865265988296863282969562927171839182813281739172713292867283))).map Grid.toRows)
private def box12112_22_gram533_run0 : Option (Grid 12) := box12112_22_gram533_run0Rows.map Grid.ofRows
private theorem box12112_22_gram533_run0_eq : (box12112_22_gram531_right.bind (run row12112Orientation.signs 19 0x9286928595829562865265988296863282969562927171839182813281739172713292867283)) = box12112_22_gram533_run0 := by decide +kernel

private theorem box12112_22_gram533_run : box12112_22_gram531_right.bind (run row12112Orientation.signs 19 0x9286928595829562865265988296863282969562927171839182813281739172713292867283) = box12112_22_gram533_run0 :=
  box12112_22_gram533_run0_eq

def box12112_22_gram533 : Tree 12 := .close 19 0x9286928595829562865265988296863282969562927171839182813281739172713292867283
private theorem box12112_22_gram533_checked : box12112_22_gram533.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram531_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram533_run (by decide +kernel)

def box12112_22_gram531 : Tree 12 := .split 3 0x867372636532 2 8 (-93948630028777) box12112_22_gram532 box12112_22_gram533
private theorem box12112_22_gram531_checked : box12112_22_gram531.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram529_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram531_run box12112_22_gram531_left_eq box12112_22_gram531_right_eq box12112_22_gram532_checked box12112_22_gram533_checked

def box12112_22_gram529 : Tree 12 := .split 3 0x927172838632 3 6 (-52606496447788) box12112_22_gram530 box12112_22_gram531
private theorem box12112_22_gram529_checked : box12112_22_gram529.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram528_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram529_run box12112_22_gram529_left_eq box12112_22_gram529_right_eq box12112_22_gram530_checked box12112_22_gram531_checked

private def box12112_22_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram528_right.bind (run row12112Orientation.signs 7 0x4320438542855482842142858132))).map Grid.toRows)
private def box12112_22_gram534_run0 : Option (Grid 12) := box12112_22_gram534_run0Rows.map Grid.ofRows
private theorem box12112_22_gram534_run0_eq : (box12112_22_gram528_right.bind (run row12112Orientation.signs 7 0x4320438542855482842142858132)) = box12112_22_gram534_run0 := by decide +kernel

private theorem box12112_22_gram534_run : box12112_22_gram528_right.bind (run row12112Orientation.signs 7 0x4320438542855482842142858132) = box12112_22_gram534_run0 :=
  box12112_22_gram534_run0_eq

def box12112_22_gram534 : Tree 12 := .close 7 0x4320438542855482842142858132
private theorem box12112_22_gram534_checked : box12112_22_gram534.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram528_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram534_run (by decide +kernel)

def box12112_22_gram528 : Tree 12 := .split 0 0x0 2 8 (-71131076820884) box12112_22_gram529 box12112_22_gram534
private theorem box12112_22_gram528_checked : box12112_22_gram528.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram527_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram528_run box12112_22_gram528_left_eq box12112_22_gram528_right_eq box12112_22_gram529_checked box12112_22_gram534_checked

private def box12112_22_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram527_right.bind (run row12112Orientation.signs 5 0x51325120506365326032))).map Grid.toRows)
private def box12112_22_gram535_run0 : Option (Grid 12) := box12112_22_gram535_run0Rows.map Grid.ofRows
private theorem box12112_22_gram535_run0_eq : (box12112_22_gram527_right.bind (run row12112Orientation.signs 5 0x51325120506365326032)) = box12112_22_gram535_run0 := by decide +kernel

private theorem box12112_22_gram535_run : box12112_22_gram527_right.bind (run row12112Orientation.signs 5 0x51325120506365326032) = box12112_22_gram535_run0 :=
  box12112_22_gram535_run0_eq

private def box12112_22_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram535_run0 0 0 2 8 (-71131076820884) false).map Grid.toRows)
private def box12112_22_gram535_left : Option (Grid 12) := box12112_22_gram535_leftRows.map Grid.ofRows
private theorem box12112_22_gram535_left_eq : splitChild? row12112Orientation.signs box12112_22_gram535_run0 0 0 2 8 (-71131076820884) false = box12112_22_gram535_left := by decide +kernel

private def box12112_22_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram535_run0 0 0 2 8 (-71131076820884) true).map Grid.toRows)
private def box12112_22_gram535_right : Option (Grid 12) := box12112_22_gram535_rightRows.map Grid.ofRows
private theorem box12112_22_gram535_right_eq : splitChild? row12112Orientation.signs box12112_22_gram535_run0 0 0 2 8 (-71131076820884) true = box12112_22_gram535_right := by decide +kernel

private def box12112_22_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram535_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_22_gram536_run0 : Option (Grid 12) := box12112_22_gram536_run0Rows.map Grid.ofRows
private theorem box12112_22_gram536_run0_eq : (box12112_22_gram535_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_22_gram536_run0 := by decide +kernel

private theorem box12112_22_gram536_run : box12112_22_gram535_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_22_gram536_run0 :=
  box12112_22_gram536_run0_eq

private def box12112_22_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram536_run0 0 0 3 6 (-5253601385261) false).map Grid.toRows)
private def box12112_22_gram536_left : Option (Grid 12) := box12112_22_gram536_leftRows.map Grid.ofRows
private theorem box12112_22_gram536_left_eq : splitChild? row12112Orientation.signs box12112_22_gram536_run0 0 0 3 6 (-5253601385261) false = box12112_22_gram536_left := by decide +kernel

private def box12112_22_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram536_run0 0 0 3 6 (-5253601385261) true).map Grid.toRows)
private def box12112_22_gram536_right : Option (Grid 12) := box12112_22_gram536_rightRows.map Grid.ofRows
private theorem box12112_22_gram536_right_eq : splitChild? row12112Orientation.signs box12112_22_gram536_run0 0 0 3 6 (-5253601385261) true = box12112_22_gram536_right := by decide +kernel

private def box12112_22_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram536_left.bind (run row12112Orientation.signs 5 0x93629271867372636532))).map Grid.toRows)
private def box12112_22_gram537_run0 : Option (Grid 12) := box12112_22_gram537_run0Rows.map Grid.ofRows
private theorem box12112_22_gram537_run0_eq : (box12112_22_gram536_left.bind (run row12112Orientation.signs 5 0x93629271867372636532)) = box12112_22_gram537_run0 := by decide +kernel

private theorem box12112_22_gram537_run : box12112_22_gram536_left.bind (run row12112Orientation.signs 5 0x93629271867372636532) = box12112_22_gram537_run0 :=
  box12112_22_gram537_run0_eq

private def box12112_22_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram537_run0 0 0 2 8 (-93948630028777) false).map Grid.toRows)
private def box12112_22_gram537_left : Option (Grid 12) := box12112_22_gram537_leftRows.map Grid.ofRows
private theorem box12112_22_gram537_left_eq : splitChild? row12112Orientation.signs box12112_22_gram537_run0 0 0 2 8 (-93948630028777) false = box12112_22_gram537_left := by decide +kernel

private def box12112_22_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram537_run0 0 0 2 8 (-93948630028777) true).map Grid.toRows)
private def box12112_22_gram537_right : Option (Grid 12) := box12112_22_gram537_rightRows.map Grid.ofRows
private theorem box12112_22_gram537_right_eq : splitChild? row12112Orientation.signs box12112_22_gram537_run0 0 0 2 8 (-93948630028777) true = box12112_22_gram537_right := by decide +kernel

private def box12112_22_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram537_left.bind (run row12112Orientation.signs 9 0x829692859562927192867283918386328132))).map Grid.toRows)
private def box12112_22_gram538_run0 : Option (Grid 12) := box12112_22_gram538_run0Rows.map Grid.ofRows
private theorem box12112_22_gram538_run0_eq : (box12112_22_gram537_left.bind (run row12112Orientation.signs 9 0x829692859562927192867283918386328132)) = box12112_22_gram538_run0 := by decide +kernel

private theorem box12112_22_gram538_run : box12112_22_gram537_left.bind (run row12112Orientation.signs 9 0x829692859562927192867283918386328132) = box12112_22_gram538_run0 :=
  box12112_22_gram538_run0_eq

def box12112_22_gram538 : Tree 12 := .close 9 0x829692859562927192867283918386328132
private theorem box12112_22_gram538_checked : box12112_22_gram538.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram537_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram538_run (by decide +kernel)

private def box12112_22_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram537_right.bind (run row12112Orientation.signs 7 0x8132817371327032728391838132))).map Grid.toRows)
private def box12112_22_gram539_run0 : Option (Grid 12) := box12112_22_gram539_run0Rows.map Grid.ofRows
private theorem box12112_22_gram539_run0_eq : (box12112_22_gram537_right.bind (run row12112Orientation.signs 7 0x8132817371327032728391838132)) = box12112_22_gram539_run0 := by decide +kernel

private theorem box12112_22_gram539_run : box12112_22_gram537_right.bind (run row12112Orientation.signs 7 0x8132817371327032728391838132) = box12112_22_gram539_run0 :=
  box12112_22_gram539_run0_eq

private def box12112_22_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram539_run0 0 0 3 6 (-17091825150893) false).map Grid.toRows)
private def box12112_22_gram539_left : Option (Grid 12) := box12112_22_gram539_leftRows.map Grid.ofRows
private theorem box12112_22_gram539_left_eq : splitChild? row12112Orientation.signs box12112_22_gram539_run0 0 0 3 6 (-17091825150893) false = box12112_22_gram539_left := by decide +kernel

private def box12112_22_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram539_run0 0 0 3 6 (-17091825150893) true).map Grid.toRows)
private def box12112_22_gram539_right : Option (Grid 12) := box12112_22_gram539_rightRows.map Grid.ofRows
private theorem box12112_22_gram539_right_eq : splitChild? row12112Orientation.signs box12112_22_gram539_run0 0 0 3 6 (-17091825150893) true = box12112_22_gram539_right := by decide +kernel

private def box12112_22_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram539_left.bind (run row12112Orientation.signs 6 0x956292719182867376326532))).map Grid.toRows)
private def box12112_22_gram540_run0 : Option (Grid 12) := box12112_22_gram540_run0Rows.map Grid.ofRows
private theorem box12112_22_gram540_run0_eq : (box12112_22_gram539_left.bind (run row12112Orientation.signs 6 0x956292719182867376326532)) = box12112_22_gram540_run0 := by decide +kernel

private theorem box12112_22_gram540_run : box12112_22_gram539_left.bind (run row12112Orientation.signs 6 0x956292719182867376326532) = box12112_22_gram540_run0 :=
  box12112_22_gram540_run0_eq

private def box12112_22_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram540_run0 0 0 2 8 (-82539853424831) false).map Grid.toRows)
private def box12112_22_gram540_left : Option (Grid 12) := box12112_22_gram540_leftRows.map Grid.ofRows
private theorem box12112_22_gram540_left_eq : splitChild? row12112Orientation.signs box12112_22_gram540_run0 0 0 2 8 (-82539853424831) false = box12112_22_gram540_left := by decide +kernel

private def box12112_22_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram540_run0 0 0 2 8 (-82539853424831) true).map Grid.toRows)
private def box12112_22_gram540_right : Option (Grid 12) := box12112_22_gram540_rightRows.map Grid.ofRows
private theorem box12112_22_gram540_right_eq : splitChild? row12112Orientation.signs box12112_22_gram540_run0 0 0 2 8 (-82539853424831) true = box12112_22_gram540_right := by decide +kernel

private def box12112_22_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram540_left.bind (run row12112Orientation.signs 11 0x92869285869295829562927192867283718386328132))).map Grid.toRows)
private def box12112_22_gram541_run0 : Option (Grid 12) := box12112_22_gram541_run0Rows.map Grid.ofRows
private theorem box12112_22_gram541_run0_eq : (box12112_22_gram540_left.bind (run row12112Orientation.signs 11 0x92869285869295829562927192867283718386328132)) = box12112_22_gram541_run0 := by decide +kernel

private theorem box12112_22_gram541_run : box12112_22_gram540_left.bind (run row12112Orientation.signs 11 0x92869285869295829562927192867283718386328132) = box12112_22_gram541_run0 :=
  box12112_22_gram541_run0_eq

def box12112_22_gram541 : Tree 12 := .close 11 0x92869285869295829562927192867283718386328132
private theorem box12112_22_gram541_checked : box12112_22_gram541.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram540_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram541_run (by decide +kernel)

private def box12112_22_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram540_right.bind (run row12112Orientation.signs 24 0x864284326432849142818431432186904310918290829062907142519021402154969286428580636582518286328132))).map Grid.toRows)
private def box12112_22_gram542_run0 : Option (Grid 12) := box12112_22_gram542_run0Rows.map Grid.ofRows
private theorem box12112_22_gram542_run0_eq : (box12112_22_gram540_right.bind (run row12112Orientation.signs 24 0x864284326432849142818431432186904310918290829062907142519021402154969286428580636582518286328132)) = box12112_22_gram542_run0 := by decide +kernel

private theorem box12112_22_gram542_run : box12112_22_gram540_right.bind (run row12112Orientation.signs 24 0x864284326432849142818431432186904310918290829062907142519021402154969286428580636582518286328132) = box12112_22_gram542_run0 :=
  box12112_22_gram542_run0_eq

def box12112_22_gram542 : Tree 12 := .close 24 0x864284326432849142818431432186904310918290829062907142519021402154969286428580636582518286328132
private theorem box12112_22_gram542_checked : box12112_22_gram542.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram540_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram542_run (by decide +kernel)

def box12112_22_gram540 : Tree 12 := .split 6 0x956292719182867376326532 2 8 (-82539853424831) box12112_22_gram541 box12112_22_gram542
private theorem box12112_22_gram540_checked : box12112_22_gram540.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram539_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram540_run box12112_22_gram540_left_eq box12112_22_gram540_right_eq box12112_22_gram541_checked box12112_22_gram542_checked

private def box12112_22_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram539_right.bind (run row12112Orientation.signs 4 0x6130867376326032))).map Grid.toRows)
private def box12112_22_gram543_run0 : Option (Grid 12) := box12112_22_gram543_run0Rows.map Grid.ofRows
private theorem box12112_22_gram543_run0_eq : (box12112_22_gram539_right.bind (run row12112Orientation.signs 4 0x6130867376326032)) = box12112_22_gram543_run0 := by decide +kernel

private theorem box12112_22_gram543_run : box12112_22_gram539_right.bind (run row12112Orientation.signs 4 0x6130867376326032) = box12112_22_gram543_run0 :=
  box12112_22_gram543_run0_eq

private def box12112_22_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram543_run0 0 0 2 8 (-82539853424831) false).map Grid.toRows)
private def box12112_22_gram543_left : Option (Grid 12) := box12112_22_gram543_leftRows.map Grid.ofRows
private theorem box12112_22_gram543_left_eq : splitChild? row12112Orientation.signs box12112_22_gram543_run0 0 0 2 8 (-82539853424831) false = box12112_22_gram543_left := by decide +kernel

private def box12112_22_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram543_run0 0 0 2 8 (-82539853424831) true).map Grid.toRows)
private def box12112_22_gram543_right : Option (Grid 12) := box12112_22_gram543_rightRows.map Grid.ofRows
private theorem box12112_22_gram543_right_eq : splitChild? row12112Orientation.signs box12112_22_gram543_run0 0 0 2 8 (-82539853424831) true = box12112_22_gram543_right := by decide +kernel

private def box12112_22_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram543_left.bind (run row12112Orientation.signs 15 0x619464838491439186909182908290629271907190219286863281328032))).map Grid.toRows)
private def box12112_22_gram544_run0 : Option (Grid 12) := box12112_22_gram544_run0Rows.map Grid.ofRows
private theorem box12112_22_gram544_run0_eq : (box12112_22_gram543_left.bind (run row12112Orientation.signs 15 0x619464838491439186909182908290629271907190219286863281328032)) = box12112_22_gram544_run0 := by decide +kernel

private theorem box12112_22_gram544_run : box12112_22_gram543_left.bind (run row12112Orientation.signs 15 0x619464838491439186909182908290629271907190219286863281328032) = box12112_22_gram544_run0 :=
  box12112_22_gram544_run0_eq

def box12112_22_gram544 : Tree 12 := .close 15 0x619464838491439186909182908290629271907190219286863281328032
private theorem box12112_22_gram544_checked : box12112_22_gram544.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram543_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram544_run (by decide +kernel)

private def box12112_22_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram543_right.bind (run row12112Orientation.signs 18 0x436264324281425184314321431054969571752140214285728371836582518286328132))).map Grid.toRows)
private def box12112_22_gram545_run0 : Option (Grid 12) := box12112_22_gram545_run0Rows.map Grid.ofRows
private theorem box12112_22_gram545_run0_eq : (box12112_22_gram543_right.bind (run row12112Orientation.signs 18 0x436264324281425184314321431054969571752140214285728371836582518286328132)) = box12112_22_gram545_run0 := by decide +kernel

private theorem box12112_22_gram545_run : box12112_22_gram543_right.bind (run row12112Orientation.signs 18 0x436264324281425184314321431054969571752140214285728371836582518286328132) = box12112_22_gram545_run0 :=
  box12112_22_gram545_run0_eq

def box12112_22_gram545 : Tree 12 := .close 18 0x436264324281425184314321431054969571752140214285728371836582518286328132
private theorem box12112_22_gram545_checked : box12112_22_gram545.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram543_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram545_run (by decide +kernel)

def box12112_22_gram543 : Tree 12 := .split 4 0x6130867376326032 2 8 (-82539853424831) box12112_22_gram544 box12112_22_gram545
private theorem box12112_22_gram543_checked : box12112_22_gram543.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram539_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram543_run box12112_22_gram543_left_eq box12112_22_gram543_right_eq box12112_22_gram544_checked box12112_22_gram545_checked

def box12112_22_gram539 : Tree 12 := .split 7 0x8132817371327032728391838132 3 6 (-17091825150893) box12112_22_gram540 box12112_22_gram543
private theorem box12112_22_gram539_checked : box12112_22_gram539.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram537_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram539_run box12112_22_gram539_left_eq box12112_22_gram539_right_eq box12112_22_gram540_checked box12112_22_gram543_checked

def box12112_22_gram537 : Tree 12 := .split 5 0x93629271867372636532 2 8 (-93948630028777) box12112_22_gram538 box12112_22_gram539
private theorem box12112_22_gram537_checked : box12112_22_gram537.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram536_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram537_run box12112_22_gram537_left_eq box12112_22_gram537_right_eq box12112_22_gram538_checked box12112_22_gram539_checked

private theorem box12112_22_gram546_run : box12112_22_gram536_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram536_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram536_right

private def box12112_22_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram536_right 0 0 2 8 (-93948630028777) false).map Grid.toRows)
private def box12112_22_gram546_left : Option (Grid 12) := box12112_22_gram546_leftRows.map Grid.ofRows
private theorem box12112_22_gram546_left_eq : splitChild? row12112Orientation.signs box12112_22_gram536_right 0 0 2 8 (-93948630028777) false = box12112_22_gram546_left := by decide +kernel

private def box12112_22_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram536_right 0 0 2 8 (-93948630028777) true).map Grid.toRows)
private def box12112_22_gram546_right : Option (Grid 12) := box12112_22_gram546_rightRows.map Grid.ofRows
private theorem box12112_22_gram546_right_eq : splitChild? row12112Orientation.signs box12112_22_gram536_right 0 0 2 8 (-93948630028777) true = box12112_22_gram546_right := by decide +kernel

private def box12112_22_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram546_left.bind (run row12112Orientation.signs 10 0x9271903172859183936292717521728386328132))).map Grid.toRows)
private def box12112_22_gram547_run0 : Option (Grid 12) := box12112_22_gram547_run0Rows.map Grid.ofRows
private theorem box12112_22_gram547_run0_eq : (box12112_22_gram546_left.bind (run row12112Orientation.signs 10 0x9271903172859183936292717521728386328132)) = box12112_22_gram547_run0 := by decide +kernel

private theorem box12112_22_gram547_run : box12112_22_gram546_left.bind (run row12112Orientation.signs 10 0x9271903172859183936292717521728386328132) = box12112_22_gram547_run0 :=
  box12112_22_gram547_run0_eq

private def box12112_22_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram547_run0 0 0 3 6 (6584622380371) false).map Grid.toRows)
private def box12112_22_gram547_left : Option (Grid 12) := box12112_22_gram547_leftRows.map Grid.ofRows
private theorem box12112_22_gram547_left_eq : splitChild? row12112Orientation.signs box12112_22_gram547_run0 0 0 3 6 (6584622380371) false = box12112_22_gram547_left := by decide +kernel

private def box12112_22_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram547_run0 0 0 3 6 (6584622380371) true).map Grid.toRows)
private def box12112_22_gram547_right : Option (Grid 12) := box12112_22_gram547_rightRows.map Grid.ofRows
private theorem box12112_22_gram547_right_eq : splitChild? row12112Orientation.signs box12112_22_gram547_run0 0 0 3 6 (6584622380371) true = box12112_22_gram547_right := by decide +kernel

private def box12112_22_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram547_left.bind (run row12112Orientation.signs 14 0x82969286863292718296928672838632927182969183867393628632))).map Grid.toRows)
private def box12112_22_gram548_run0 : Option (Grid 12) := box12112_22_gram548_run0Rows.map Grid.ofRows
private theorem box12112_22_gram548_run0_eq : (box12112_22_gram547_left.bind (run row12112Orientation.signs 14 0x82969286863292718296928672838632927182969183867393628632)) = box12112_22_gram548_run0 := by decide +kernel

private theorem box12112_22_gram548_run : box12112_22_gram547_left.bind (run row12112Orientation.signs 14 0x82969286863292718296928672838632927182969183867393628632) = box12112_22_gram548_run0 :=
  box12112_22_gram548_run0_eq

def box12112_22_gram548 : Tree 12 := .close 14 0x82969286863292718296928672838632927182969183867393628632
private theorem box12112_22_gram548_checked : box12112_22_gram548.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram547_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram548_run (by decide +kernel)

private def box12112_22_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram547_right.bind (run row12112Orientation.signs 10 0x8690907170637683867390639362613260326130))).map Grid.toRows)
private def box12112_22_gram549_run0 : Option (Grid 12) := box12112_22_gram549_run0Rows.map Grid.ofRows
private theorem box12112_22_gram549_run0_eq : (box12112_22_gram547_right.bind (run row12112Orientation.signs 10 0x8690907170637683867390639362613260326130)) = box12112_22_gram549_run0 := by decide +kernel

private theorem box12112_22_gram549_run : box12112_22_gram547_right.bind (run row12112Orientation.signs 10 0x8690907170637683867390639362613260326130) = box12112_22_gram549_run0 :=
  box12112_22_gram549_run0_eq

private def box12112_22_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram549_run0 0 0 2 8 (-105357406632723) false).map Grid.toRows)
private def box12112_22_gram549_left : Option (Grid 12) := box12112_22_gram549_leftRows.map Grid.ofRows
private theorem box12112_22_gram549_left_eq : splitChild? row12112Orientation.signs box12112_22_gram549_run0 0 0 2 8 (-105357406632723) false = box12112_22_gram549_left := by decide +kernel

private def box12112_22_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram549_run0 0 0 2 8 (-105357406632723) true).map Grid.toRows)
private def box12112_22_gram549_right : Option (Grid 12) := box12112_22_gram549_rightRows.map Grid.ofRows
private theorem box12112_22_gram549_right_eq : splitChild? row12112Orientation.signs box12112_22_gram549_run0 0 0 2 8 (-105357406632723) true = box12112_22_gram549_right := by decide +kernel

private def box12112_22_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram549_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_22_gram550_run0 : Option (Grid 12) := box12112_22_gram550_run0Rows.map Grid.ofRows
private theorem box12112_22_gram550_run0_eq : (box12112_22_gram549_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_22_gram550_run0 := by decide +kernel

private theorem box12112_22_gram550_run : box12112_22_gram549_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_22_gram550_run0 :=
  box12112_22_gram550_run0_eq

def box12112_22_gram550 : Tree 12 := .close 2 0x82968632
private theorem box12112_22_gram550_checked : box12112_22_gram550.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram549_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram550_run (by decide +kernel)

private def box12112_22_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram549_right.bind (run row12112Orientation.signs 32 0x6184648384638163846143218690849080969086816380634253908284914391907140318690906591838063958265829382508295629362439192718690928690318690918390639382936292719071928691838132))).map Grid.toRows)
private def box12112_22_gram551_run0 : Option (Grid 12) := box12112_22_gram551_run0Rows.map Grid.ofRows
private theorem box12112_22_gram551_run0_eq : (box12112_22_gram549_right.bind (run row12112Orientation.signs 32 0x6184648384638163846143218690849080969086816380634253908284914391907140318690906591838063958265829382508295629362439192718690928690318690918390639382936292719071928691838132)) = box12112_22_gram551_run0 := by decide +kernel

private def box12112_22_gram551_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram551_run0.bind (run row12112Orientation.signs 11 0x61846483846381638461432186908490809690868163))).map Grid.toRows)
private def box12112_22_gram551_run32 : Option (Grid 12) := box12112_22_gram551_run32Rows.map Grid.ofRows
private theorem box12112_22_gram551_run32_eq : (box12112_22_gram551_run0.bind (run row12112Orientation.signs 11 0x61846483846381638461432186908490809690868163)) = box12112_22_gram551_run32 := by decide +kernel

private theorem box12112_22_gram551_run : box12112_22_gram549_right.bind (run row12112Orientation.signs 43 0x6184648384638163846143218690849080969086816380634253908284914391907140318690906591838063958265829382508295629362439192718690928690318690918390639382936292719071928691838132) = box12112_22_gram551_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x6184648384638163846143218690849080969086816380634253908284914391907140318690906591838063958265829382508295629362439192718690928690318690918390639382936292719071928691838132 box12112_22_gram551_run0_eq (box12112_22_gram551_run32_eq)

def box12112_22_gram551 : Tree 12 := .close 43 0x6184648384638163846143218690849080969086816380634253908284914391907140318690906591838063958265829382508295629362439192718690928690318690918390639382936292719071928691838132
private theorem box12112_22_gram551_checked : box12112_22_gram551.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram549_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram551_run (by decide +kernel)

def box12112_22_gram549 : Tree 12 := .split 10 0x8690907170637683867390639362613260326130 2 8 (-105357406632723) box12112_22_gram550 box12112_22_gram551
private theorem box12112_22_gram549_checked : box12112_22_gram549.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram547_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram549_run box12112_22_gram549_left_eq box12112_22_gram549_right_eq box12112_22_gram550_checked box12112_22_gram551_checked

def box12112_22_gram547 : Tree 12 := .split 10 0x9271903172859183936292717521728386328132 3 6 (6584622380371) box12112_22_gram548 box12112_22_gram549
private theorem box12112_22_gram547_checked : box12112_22_gram547.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram546_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram547_run box12112_22_gram547_left_eq box12112_22_gram547_right_eq box12112_22_gram548_checked box12112_22_gram549_checked

private def box12112_22_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram546_right.bind (run row12112Orientation.signs 3 0x927142858132))).map Grid.toRows)
private def box12112_22_gram552_run0 : Option (Grid 12) := box12112_22_gram552_run0Rows.map Grid.ofRows
private theorem box12112_22_gram552_run0_eq : (box12112_22_gram546_right.bind (run row12112Orientation.signs 3 0x927142858132)) = box12112_22_gram552_run0 := by decide +kernel

private theorem box12112_22_gram552_run : box12112_22_gram546_right.bind (run row12112Orientation.signs 3 0x927142858132) = box12112_22_gram552_run0 :=
  box12112_22_gram552_run0_eq

private def box12112_22_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram552_run0 0 0 3 6 (6584622380371) false).map Grid.toRows)
private def box12112_22_gram552_left : Option (Grid 12) := box12112_22_gram552_leftRows.map Grid.ofRows
private theorem box12112_22_gram552_left_eq : splitChild? row12112Orientation.signs box12112_22_gram552_run0 0 0 3 6 (6584622380371) false = box12112_22_gram552_left := by decide +kernel

private def box12112_22_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram552_run0 0 0 3 6 (6584622380371) true).map Grid.toRows)
private def box12112_22_gram552_right : Option (Grid 12) := box12112_22_gram552_rightRows.map Grid.ofRows
private theorem box12112_22_gram552_right_eq : splitChild? row12112Orientation.signs box12112_22_gram552_run0 0 0 3 6 (6584622380371) true = box12112_22_gram552_right := by decide +kernel

private def box12112_22_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram552_left.bind (run row12112Orientation.signs 15 0x907190219063706393629271768391838673726393628632613260326130))).map Grid.toRows)
private def box12112_22_gram553_run0 : Option (Grid 12) := box12112_22_gram553_run0Rows.map Grid.ofRows
private theorem box12112_22_gram553_run0_eq : (box12112_22_gram552_left.bind (run row12112Orientation.signs 15 0x907190219063706393629271768391838673726393628632613260326130)) = box12112_22_gram553_run0 := by decide +kernel

private theorem box12112_22_gram553_run : box12112_22_gram552_left.bind (run row12112Orientation.signs 15 0x907190219063706393629271768391838673726393628632613260326130) = box12112_22_gram553_run0 :=
  box12112_22_gram553_run0_eq

private def box12112_22_gram553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram553_run0 0 0 2 8 (-82539853424831) false).map Grid.toRows)
private def box12112_22_gram553_left : Option (Grid 12) := box12112_22_gram553_leftRows.map Grid.ofRows
private theorem box12112_22_gram553_left_eq : splitChild? row12112Orientation.signs box12112_22_gram553_run0 0 0 2 8 (-82539853424831) false = box12112_22_gram553_left := by decide +kernel

private def box12112_22_gram553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram553_run0 0 0 2 8 (-82539853424831) true).map Grid.toRows)
private def box12112_22_gram553_right : Option (Grid 12) := box12112_22_gram553_rightRows.map Grid.ofRows
private theorem box12112_22_gram553_right_eq : splitChild? row12112Orientation.signs box12112_22_gram553_run0 0 0 2 8 (-82539853424831) true = box12112_22_gram553_right := by decide +kernel

private def box12112_22_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram553_left.bind (run row12112Orientation.signs 32 0x864186908490908661948063849140318690648080639182908290528491439192719071869092869063806395829382918250829362869092869063806393628690928680639071869090639362703292719071728371837263706391828132928676838163863286908032))).map Grid.toRows)
private def box12112_22_gram554_run0 : Option (Grid 12) := box12112_22_gram554_run0Rows.map Grid.ofRows
private theorem box12112_22_gram554_run0_eq : (box12112_22_gram553_left.bind (run row12112Orientation.signs 32 0x864186908490908661948063849140318690648080639182908290528491439192719071869092869063806395829382918250829362869092869063806393628690928680639071869090639362703292719071728371837263706391828132928676838163863286908032)) = box12112_22_gram554_run0 := by decide +kernel

private def box12112_22_gram554_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram554_run0.bind (run row12112Orientation.signs 22 0x8641869084909086619480638491403186906480806391829082905284914391927190718690928690638063))).map Grid.toRows)
private def box12112_22_gram554_run32 : Option (Grid 12) := box12112_22_gram554_run32Rows.map Grid.ofRows
private theorem box12112_22_gram554_run32_eq : (box12112_22_gram554_run0.bind (run row12112Orientation.signs 22 0x8641869084909086619480638491403186906480806391829082905284914391927190718690928690638063)) = box12112_22_gram554_run32 := by decide +kernel

private theorem box12112_22_gram554_run : box12112_22_gram553_left.bind (run row12112Orientation.signs 54 0x864186908490908661948063849140318690648080639182908290528491439192719071869092869063806395829382918250829362869092869063806393628690928680639071869090639362703292719071728371837263706391828132928676838163863286908032) = box12112_22_gram554_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0x864186908490908661948063849140318690648080639182908290528491439192719071869092869063806395829382918250829362869092869063806393628690928680639071869090639362703292719071728371837263706391828132928676838163863286908032 box12112_22_gram554_run0_eq (box12112_22_gram554_run32_eq)

def box12112_22_gram554 : Tree 12 := .close 54 0x864186908490908661948063849140318690648080639182908290528491439192719071869092869063806395829382918250829362869092869063806393628690928680639071869090639362703292719071728371837263706391828132928676838163863286908032
private theorem box12112_22_gram554_checked : box12112_22_gram554.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram553_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram554_run (by decide +kernel)

private def box12112_22_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram553_right.bind (run row12112Orientation.signs 18 0x436264324281425184314321431054966532957175214021428572837183538251828132))).map Grid.toRows)
private def box12112_22_gram555_run0 : Option (Grid 12) := box12112_22_gram555_run0Rows.map Grid.ofRows
private theorem box12112_22_gram555_run0_eq : (box12112_22_gram553_right.bind (run row12112Orientation.signs 18 0x436264324281425184314321431054966532957175214021428572837183538251828132)) = box12112_22_gram555_run0 := by decide +kernel

private theorem box12112_22_gram555_run : box12112_22_gram553_right.bind (run row12112Orientation.signs 18 0x436264324281425184314321431054966532957175214021428572837183538251828132) = box12112_22_gram555_run0 :=
  box12112_22_gram555_run0_eq

def box12112_22_gram555 : Tree 12 := .close 18 0x436264324281425184314321431054966532957175214021428572837183538251828132
private theorem box12112_22_gram555_checked : box12112_22_gram555.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram553_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram555_run (by decide +kernel)

def box12112_22_gram553 : Tree 12 := .split 15 0x907190219063706393629271768391838673726393628632613260326130 2 8 (-82539853424831) box12112_22_gram554 box12112_22_gram555
private theorem box12112_22_gram553_checked : box12112_22_gram553.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram552_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram553_run box12112_22_gram553_left_eq box12112_22_gram553_right_eq box12112_22_gram554_checked box12112_22_gram555_checked

private def box12112_22_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram552_right.bind (run row12112Orientation.signs 10 0x70639362b1629021768372638652653260326130))).map Grid.toRows)
private def box12112_22_gram556_run0 : Option (Grid 12) := box12112_22_gram556_run0Rows.map Grid.ofRows
private theorem box12112_22_gram556_run0_eq : (box12112_22_gram552_right.bind (run row12112Orientation.signs 10 0x70639362b1629021768372638652653260326130)) = box12112_22_gram556_run0 := by decide +kernel

private theorem box12112_22_gram556_run : box12112_22_gram552_right.bind (run row12112Orientation.signs 10 0x70639362b1629021768372638652653260326130) = box12112_22_gram556_run0 :=
  box12112_22_gram556_run0_eq

private def box12112_22_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram556_run0 0 0 2 8 (-82539853424831) false).map Grid.toRows)
private def box12112_22_gram556_left : Option (Grid 12) := box12112_22_gram556_leftRows.map Grid.ofRows
private theorem box12112_22_gram556_left_eq : splitChild? row12112Orientation.signs box12112_22_gram556_run0 0 0 2 8 (-82539853424831) false = box12112_22_gram556_left := by decide +kernel

private def box12112_22_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram556_run0 0 0 2 8 (-82539853424831) true).map Grid.toRows)
private def box12112_22_gram556_right : Option (Grid 12) := box12112_22_gram556_rightRows.map Grid.ofRows
private theorem box12112_22_gram556_right_eq : splitChild? row12112Orientation.signs box12112_22_gram556_run0 0 0 2 8 (-82539853424831) true = box12112_22_gram556_right := by decide +kernel

private def box12112_22_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram556_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b2639286b3767683728386328690728090637063936292719071768372839183863281328032))).map Grid.toRows)
private def box12112_22_gram557_run0 : Option (Grid 12) := box12112_22_gram557_run0Rows.map Grid.ofRows
private theorem box12112_22_gram557_run0_eq : (box12112_22_gram556_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b2639286b3767683728386328690728090637063936292719071768372839183863281328032)) = box12112_22_gram557_run0 := by decide +kernel

private theorem box12112_22_gram557_run : box12112_22_gram556_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b2639286b3767683728386328690728090637063936292719071768372839183863281328032) = box12112_22_gram557_run0 :=
  box12112_22_gram557_run0_eq

private def box12112_22_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram557_run0 0 0 2 3 (96129557997519) false).map Grid.toRows)
private def box12112_22_gram557_left : Option (Grid 12) := box12112_22_gram557_leftRows.map Grid.ofRows
private theorem box12112_22_gram557_left_eq : splitChild? row12112Orientation.signs box12112_22_gram557_run0 0 0 2 3 (96129557997519) false = box12112_22_gram557_left := by decide +kernel

private def box12112_22_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram557_run0 0 0 2 3 (96129557997519) true).map Grid.toRows)
private def box12112_22_gram557_right : Option (Grid 12) := box12112_22_gram557_rightRows.map Grid.ofRows
private theorem box12112_22_gram557_right_eq : splitChild? row12112Orientation.signs box12112_22_gram557_run0 0 0 2 3 (96129557997519) true = box12112_22_gram557_right := by decide +kernel

private def box12112_22_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram557_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a194728391837183b563b263658253825182b372936286326532813251322130))).map Grid.toRows)
private def box12112_22_gram558_run0 : Option (Grid 12) := box12112_22_gram558_run0Rows.map Grid.ofRows
private theorem box12112_22_gram558_run0_eq : (box12112_22_gram557_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a194728391837183b563b263658253825182b372936286326532813251322130)) = box12112_22_gram558_run0 := by decide +kernel

private theorem box12112_22_gram558_run : box12112_22_gram557_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a194728391837183b563b263658253825182b372936286326532813251322130) = box12112_22_gram558_run0 :=
  box12112_22_gram558_run0_eq

def box12112_22_gram558 : Tree 12 := .close 18 0x21b7b1a5a194728391837183b563b263658253825182b372936286326532813251322130
private theorem box12112_22_gram558_checked : box12112_22_gram558.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram557_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram558_run (by decide +kernel)

private def box12112_22_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram557_right.bind (run row12112Orientation.signs 9 0x619464838453538243214310321040212130))).map Grid.toRows)
private def box12112_22_gram559_run0 : Option (Grid 12) := box12112_22_gram559_run0Rows.map Grid.ofRows
private theorem box12112_22_gram559_run0_eq : (box12112_22_gram557_right.bind (run row12112Orientation.signs 9 0x619464838453538243214310321040212130)) = box12112_22_gram559_run0 := by decide +kernel

private theorem box12112_22_gram559_run : box12112_22_gram557_right.bind (run row12112Orientation.signs 9 0x619464838453538243214310321040212130) = box12112_22_gram559_run0 :=
  box12112_22_gram559_run0_eq

def box12112_22_gram559 : Tree 12 := .close 9 0x619464838453538243214310321040212130
private theorem box12112_22_gram559_checked : box12112_22_gram559.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram557_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram559_run (by decide +kernel)

def box12112_22_gram557 : Tree 12 := .split 23 0xb263b372b263b372b2639286b3767683728386328690728090637063936292719071768372839183863281328032 2 3 (96129557997519) box12112_22_gram558 box12112_22_gram559
private theorem box12112_22_gram557_checked : box12112_22_gram557.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram556_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram557_run box12112_22_gram557_left_eq box12112_22_gram557_right_eq box12112_22_gram558_checked box12112_22_gram559_checked

private def box12112_22_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram556_right.bind (run row12112Orientation.signs 18 0x436264324281425184314321431054966532957175214021428572837183538251828132))).map Grid.toRows)
private def box12112_22_gram560_run0 : Option (Grid 12) := box12112_22_gram560_run0Rows.map Grid.ofRows
private theorem box12112_22_gram560_run0_eq : (box12112_22_gram556_right.bind (run row12112Orientation.signs 18 0x436264324281425184314321431054966532957175214021428572837183538251828132)) = box12112_22_gram560_run0 := by decide +kernel

private theorem box12112_22_gram560_run : box12112_22_gram556_right.bind (run row12112Orientation.signs 18 0x436264324281425184314321431054966532957175214021428572837183538251828132) = box12112_22_gram560_run0 :=
  box12112_22_gram560_run0_eq

def box12112_22_gram560 : Tree 12 := .close 18 0x436264324281425184314321431054966532957175214021428572837183538251828132
private theorem box12112_22_gram560_checked : box12112_22_gram560.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram556_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram560_run (by decide +kernel)

def box12112_22_gram556 : Tree 12 := .split 10 0x70639362b1629021768372638652653260326130 2 8 (-82539853424831) box12112_22_gram557 box12112_22_gram560
private theorem box12112_22_gram556_checked : box12112_22_gram556.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram552_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram556_run box12112_22_gram556_left_eq box12112_22_gram556_right_eq box12112_22_gram557_checked box12112_22_gram560_checked

def box12112_22_gram552 : Tree 12 := .split 3 0x927142858132 3 6 (6584622380371) box12112_22_gram553 box12112_22_gram556
private theorem box12112_22_gram552_checked : box12112_22_gram552.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram546_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram552_run box12112_22_gram552_left_eq box12112_22_gram552_right_eq box12112_22_gram553_checked box12112_22_gram556_checked

def box12112_22_gram546 : Tree 12 := .split 0 0x0 2 8 (-93948630028777) box12112_22_gram547 box12112_22_gram552
private theorem box12112_22_gram546_checked : box12112_22_gram546.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram536_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram546_run box12112_22_gram546_left_eq box12112_22_gram546_right_eq box12112_22_gram547_checked box12112_22_gram552_checked

def box12112_22_gram536 : Tree 12 := .split 1 0x7283 3 6 (-5253601385261) box12112_22_gram537 box12112_22_gram546
private theorem box12112_22_gram536_checked : box12112_22_gram536.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram535_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram536_run box12112_22_gram536_left_eq box12112_22_gram536_right_eq box12112_22_gram537_checked box12112_22_gram546_checked

private def box12112_22_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram535_right.bind (run row12112Orientation.signs 7 0x4320438542855482842142858132))).map Grid.toRows)
private def box12112_22_gram561_run0 : Option (Grid 12) := box12112_22_gram561_run0Rows.map Grid.ofRows
private theorem box12112_22_gram561_run0_eq : (box12112_22_gram535_right.bind (run row12112Orientation.signs 7 0x4320438542855482842142858132)) = box12112_22_gram561_run0 := by decide +kernel

private theorem box12112_22_gram561_run : box12112_22_gram535_right.bind (run row12112Orientation.signs 7 0x4320438542855482842142858132) = box12112_22_gram561_run0 :=
  box12112_22_gram561_run0_eq

def box12112_22_gram561 : Tree 12 := .close 7 0x4320438542855482842142858132
private theorem box12112_22_gram561_checked : box12112_22_gram561.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram535_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram561_run (by decide +kernel)

def box12112_22_gram535 : Tree 12 := .split 5 0x51325120506365326032 2 8 (-71131076820884) box12112_22_gram536 box12112_22_gram561
private theorem box12112_22_gram535_checked : box12112_22_gram535.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram527_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram535_run box12112_22_gram535_left_eq box12112_22_gram535_right_eq box12112_22_gram536_checked box12112_22_gram561_checked

def box12112_22_gram527 : Tree 12 := .split 13 0x4210321021303210213032102130321021303210213032102130 3 6 (-28930048916524) box12112_22_gram528 box12112_22_gram535
theorem box12112_22_gram527_checked : box12112_22_gram527.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram343_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram527_run box12112_22_gram527_left_eq box12112_22_gram527_right_eq box12112_22_gram528_checked box12112_22_gram535_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

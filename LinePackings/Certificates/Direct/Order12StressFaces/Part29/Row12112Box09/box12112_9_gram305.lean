module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.Bounds

/-! # Gram checks for row 12112 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_9_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram217_right.bind (run row12112Orientation.signs 12 0x321021304210321021303210213032102130321072302130))).map Grid.toRows)
private def box12112_9_gram305_run0 : Option (Grid 12) := box12112_9_gram305_run0Rows.map Grid.ofRows
private theorem box12112_9_gram305_run0_eq : (box12112_9_gram217_right.bind (run row12112Orientation.signs 12 0x321021304210321021303210213032102130321072302130)) = box12112_9_gram305_run0 := by decide +kernel

private theorem box12112_9_gram305_run : box12112_9_gram217_right.bind (run row12112Orientation.signs 12 0x321021304210321021303210213032102130321072302130) = box12112_9_gram305_run0 :=
  box12112_9_gram305_run0_eq

private def box12112_9_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram305_run0 0 0 3 6 (-35025206382660) false).map Grid.toRows)
private def box12112_9_gram305_left : Option (Grid 12) := box12112_9_gram305_leftRows.map Grid.ofRows
private theorem box12112_9_gram305_left_eq : splitChild? row12112Orientation.signs box12112_9_gram305_run0 0 0 3 6 (-35025206382660) false = box12112_9_gram305_left := by decide +kernel

private def box12112_9_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram305_run0 0 0 3 6 (-35025206382660) true).map Grid.toRows)
private def box12112_9_gram305_right : Option (Grid 12) := box12112_9_gram305_rightRows.map Grid.ofRows
private theorem box12112_9_gram305_right_eq : splitChild? row12112Orientation.signs box12112_9_gram305_run0 0 0 3 6 (-35025206382660) true = box12112_9_gram305_right := by decide +kernel

private theorem box12112_9_gram306_run : box12112_9_gram305_left.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram305_left :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram305_left

private def box12112_9_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram305_left 0 0 2 8 (-65241769148658) false).map Grid.toRows)
private def box12112_9_gram306_left : Option (Grid 12) := box12112_9_gram306_leftRows.map Grid.ofRows
private theorem box12112_9_gram306_left_eq : splitChild? row12112Orientation.signs box12112_9_gram305_left 0 0 2 8 (-65241769148658) false = box12112_9_gram306_left := by decide +kernel

private def box12112_9_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram305_left 0 0 2 8 (-65241769148658) true).map Grid.toRows)
private def box12112_9_gram306_right : Option (Grid 12) := box12112_9_gram306_rightRows.map Grid.ofRows
private theorem box12112_9_gram306_right_eq : splitChild? row12112Orientation.signs box12112_9_gram305_left 0 0 2 8 (-65241769148658) true = box12112_9_gram306_right := by decide +kernel

private def box12112_9_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram306_left.bind (run row12112Orientation.signs 3 0x927172838632))).map Grid.toRows)
private def box12112_9_gram307_run0 : Option (Grid 12) := box12112_9_gram307_run0Rows.map Grid.ofRows
private theorem box12112_9_gram307_run0_eq : (box12112_9_gram306_left.bind (run row12112Orientation.signs 3 0x927172838632)) = box12112_9_gram307_run0 := by decide +kernel

private theorem box12112_9_gram307_run : box12112_9_gram306_left.bind (run row12112Orientation.signs 3 0x927172838632) = box12112_9_gram307_run0 :=
  box12112_9_gram307_run0_eq

private def box12112_9_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram307_run0 0 0 3 6 (-59071501802111) false).map Grid.toRows)
private def box12112_9_gram307_left : Option (Grid 12) := box12112_9_gram307_leftRows.map Grid.ofRows
private theorem box12112_9_gram307_left_eq : splitChild? row12112Orientation.signs box12112_9_gram307_run0 0 0 3 6 (-59071501802111) false = box12112_9_gram307_left := by decide +kernel

private def box12112_9_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram307_run0 0 0 3 6 (-59071501802111) true).map Grid.toRows)
private def box12112_9_gram307_right : Option (Grid 12) := box12112_9_gram307_rightRows.map Grid.ofRows
private theorem box12112_9_gram307_right_eq : splitChild? row12112Orientation.signs box12112_9_gram307_run0 0 0 3 6 (-59071501802111) true = box12112_9_gram307_right := by decide +kernel

private def box12112_9_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram307_left.bind (run row12112Orientation.signs 7 0x8296928692858673956286326532))).map Grid.toRows)
private def box12112_9_gram308_run0 : Option (Grid 12) := box12112_9_gram308_run0Rows.map Grid.ofRows
private theorem box12112_9_gram308_run0_eq : (box12112_9_gram307_left.bind (run row12112Orientation.signs 7 0x8296928692858673956286326532)) = box12112_9_gram308_run0 := by decide +kernel

private theorem box12112_9_gram308_run : box12112_9_gram307_left.bind (run row12112Orientation.signs 7 0x8296928692858673956286326532) = box12112_9_gram308_run0 :=
  box12112_9_gram308_run0_eq

def box12112_9_gram308 : Tree 12 := .close 7 0x8296928692858673956286326532
private theorem box12112_9_gram308_checked : box12112_9_gram308.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram307_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram308_run (by decide +kernel)

private def box12112_9_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram307_right.bind (run row12112Orientation.signs 2 0x92717263))).map Grid.toRows)
private def box12112_9_gram309_run0 : Option (Grid 12) := box12112_9_gram309_run0Rows.map Grid.ofRows
private theorem box12112_9_gram309_run0_eq : (box12112_9_gram307_right.bind (run row12112Orientation.signs 2 0x92717263)) = box12112_9_gram309_run0 := by decide +kernel

private theorem box12112_9_gram309_run : box12112_9_gram307_right.bind (run row12112Orientation.signs 2 0x92717263) = box12112_9_gram309_run0 :=
  box12112_9_gram309_run0_eq

private def box12112_9_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram309_run0 0 0 2 8 (-88640651402745) false).map Grid.toRows)
private def box12112_9_gram309_left : Option (Grid 12) := box12112_9_gram309_leftRows.map Grid.ofRows
private theorem box12112_9_gram309_left_eq : splitChild? row12112Orientation.signs box12112_9_gram309_run0 0 0 2 8 (-88640651402745) false = box12112_9_gram309_left := by decide +kernel

private def box12112_9_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram309_run0 0 0 2 8 (-88640651402745) true).map Grid.toRows)
private def box12112_9_gram309_right : Option (Grid 12) := box12112_9_gram309_rightRows.map Grid.ofRows
private theorem box12112_9_gram309_right_eq : splitChild? row12112Orientation.signs box12112_9_gram309_run0 0 0 2 8 (-88640651402745) true = box12112_9_gram309_right := by decide +kernel

private def box12112_9_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram309_left.bind (run row12112Orientation.signs 3 0x829692868632))).map Grid.toRows)
private def box12112_9_gram310_run0 : Option (Grid 12) := box12112_9_gram310_run0Rows.map Grid.ofRows
private theorem box12112_9_gram310_run0_eq : (box12112_9_gram309_left.bind (run row12112Orientation.signs 3 0x829692868632)) = box12112_9_gram310_run0 := by decide +kernel

private theorem box12112_9_gram310_run : box12112_9_gram309_left.bind (run row12112Orientation.signs 3 0x829692868632) = box12112_9_gram310_run0 :=
  box12112_9_gram310_run0_eq

def box12112_9_gram310 : Tree 12 := .close 3 0x829692868632
private theorem box12112_9_gram310_checked : box12112_9_gram310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram309_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram310_run (by decide +kernel)

private def box12112_9_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram309_right.bind (run row12112Orientation.signs 12 0x927190719182928686737632703290217283718381328032))).map Grid.toRows)
private def box12112_9_gram311_run0 : Option (Grid 12) := box12112_9_gram311_run0Rows.map Grid.ofRows
private theorem box12112_9_gram311_run0_eq : (box12112_9_gram309_right.bind (run row12112Orientation.signs 12 0x927190719182928686737632703290217283718381328032)) = box12112_9_gram311_run0 := by decide +kernel

private theorem box12112_9_gram311_run : box12112_9_gram309_right.bind (run row12112Orientation.signs 12 0x927190719182928686737632703290217283718381328032) = box12112_9_gram311_run0 :=
  box12112_9_gram311_run0_eq

private def box12112_9_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram311_run0 0 0 3 6 (-47048354092386) false).map Grid.toRows)
private def box12112_9_gram311_left : Option (Grid 12) := box12112_9_gram311_leftRows.map Grid.ofRows
private theorem box12112_9_gram311_left_eq : splitChild? row12112Orientation.signs box12112_9_gram311_run0 0 0 3 6 (-47048354092386) false = box12112_9_gram311_left := by decide +kernel

private def box12112_9_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram311_run0 0 0 3 6 (-47048354092386) true).map Grid.toRows)
private def box12112_9_gram311_right : Option (Grid 12) := box12112_9_gram311_rightRows.map Grid.ofRows
private theorem box12112_9_gram311_right_eq : splitChild? row12112Orientation.signs box12112_9_gram311_run0 0 0 3 6 (-47048354092386) true = box12112_9_gram311_right := by decide +kernel

private def box12112_9_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram311_left.bind (run row12112Orientation.signs 3 0x829692868632))).map Grid.toRows)
private def box12112_9_gram312_run0 : Option (Grid 12) := box12112_9_gram312_run0Rows.map Grid.ofRows
private theorem box12112_9_gram312_run0_eq : (box12112_9_gram311_left.bind (run row12112Orientation.signs 3 0x829692868632)) = box12112_9_gram312_run0 := by decide +kernel

private theorem box12112_9_gram312_run : box12112_9_gram311_left.bind (run row12112Orientation.signs 3 0x829692868632) = box12112_9_gram312_run0 :=
  box12112_9_gram312_run0_eq

def box12112_9_gram312 : Tree 12 := .close 3 0x829692868632
private theorem box12112_9_gram312_checked : box12112_9_gram312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram311_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram312_run (by decide +kernel)

private def box12112_9_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram311_right.bind (run row12112Orientation.signs 23 0x64838491439143818461869064806198806391829082936290628690928680639062869061309286867390626032))).map Grid.toRows)
private def box12112_9_gram313_run0 : Option (Grid 12) := box12112_9_gram313_run0Rows.map Grid.ofRows
private theorem box12112_9_gram313_run0_eq : (box12112_9_gram311_right.bind (run row12112Orientation.signs 23 0x64838491439143818461869064806198806391829082936290628690928680639062869061309286867390626032)) = box12112_9_gram313_run0 := by decide +kernel

private theorem box12112_9_gram313_run : box12112_9_gram311_right.bind (run row12112Orientation.signs 23 0x64838491439143818461869064806198806391829082936290628690928680639062869061309286867390626032) = box12112_9_gram313_run0 :=
  box12112_9_gram313_run0_eq

def box12112_9_gram313 : Tree 12 := .close 23 0x64838491439143818461869064806198806391829082936290628690928680639062869061309286867390626032
private theorem box12112_9_gram313_checked : box12112_9_gram313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram311_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram313_run (by decide +kernel)

def box12112_9_gram311 : Tree 12 := .split 12 0x927190719182928686737632703290217283718381328032 3 6 (-47048354092386) box12112_9_gram312 box12112_9_gram313
private theorem box12112_9_gram311_checked : box12112_9_gram311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram309_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram311_run box12112_9_gram311_left_eq box12112_9_gram311_right_eq box12112_9_gram312_checked box12112_9_gram313_checked

def box12112_9_gram309 : Tree 12 := .split 2 0x92717263 2 8 (-88640651402745) box12112_9_gram310 box12112_9_gram311
private theorem box12112_9_gram309_checked : box12112_9_gram309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram307_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram309_run box12112_9_gram309_left_eq box12112_9_gram309_right_eq box12112_9_gram310_checked box12112_9_gram311_checked

def box12112_9_gram307 : Tree 12 := .split 3 0x927172838632 3 6 (-59071501802111) box12112_9_gram308 box12112_9_gram309
private theorem box12112_9_gram307_checked : box12112_9_gram307.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram306_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram307_run box12112_9_gram307_left_eq box12112_9_gram307_right_eq box12112_9_gram308_checked box12112_9_gram309_checked

private def box12112_9_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram306_right.bind (run row12112Orientation.signs 6 0x432142854381842142858132))).map Grid.toRows)
private def box12112_9_gram314_run0 : Option (Grid 12) := box12112_9_gram314_run0Rows.map Grid.ofRows
private theorem box12112_9_gram314_run0_eq : (box12112_9_gram306_right.bind (run row12112Orientation.signs 6 0x432142854381842142858132)) = box12112_9_gram314_run0 := by decide +kernel

private theorem box12112_9_gram314_run : box12112_9_gram306_right.bind (run row12112Orientation.signs 6 0x432142854381842142858132) = box12112_9_gram314_run0 :=
  box12112_9_gram314_run0_eq

def box12112_9_gram314 : Tree 12 := .close 6 0x432142854381842142858132
private theorem box12112_9_gram314_checked : box12112_9_gram314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram306_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram314_run (by decide +kernel)

def box12112_9_gram306 : Tree 12 := .split 0 0x0 2 8 (-65241769148658) box12112_9_gram307 box12112_9_gram314
private theorem box12112_9_gram306_checked : box12112_9_gram306.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram305_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram306_run box12112_9_gram306_left_eq box12112_9_gram306_right_eq box12112_9_gram307_checked box12112_9_gram314_checked

private def box12112_9_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram305_right.bind (run row12112Orientation.signs 5 0x51325120506365326032))).map Grid.toRows)
private def box12112_9_gram315_run0 : Option (Grid 12) := box12112_9_gram315_run0Rows.map Grid.ofRows
private theorem box12112_9_gram315_run0_eq : (box12112_9_gram305_right.bind (run row12112Orientation.signs 5 0x51325120506365326032)) = box12112_9_gram315_run0 := by decide +kernel

private theorem box12112_9_gram315_run : box12112_9_gram305_right.bind (run row12112Orientation.signs 5 0x51325120506365326032) = box12112_9_gram315_run0 :=
  box12112_9_gram315_run0_eq

private def box12112_9_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram315_run0 0 0 2 8 (-65241769148658) false).map Grid.toRows)
private def box12112_9_gram315_left : Option (Grid 12) := box12112_9_gram315_leftRows.map Grid.ofRows
private theorem box12112_9_gram315_left_eq : splitChild? row12112Orientation.signs box12112_9_gram315_run0 0 0 2 8 (-65241769148658) false = box12112_9_gram315_left := by decide +kernel

private def box12112_9_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram315_run0 0 0 2 8 (-65241769148658) true).map Grid.toRows)
private def box12112_9_gram315_right : Option (Grid 12) := box12112_9_gram315_rightRows.map Grid.ofRows
private theorem box12112_9_gram315_right_eq : splitChild? row12112Orientation.signs box12112_9_gram315_run0 0 0 2 8 (-65241769148658) true = box12112_9_gram315_right := by decide +kernel

private def box12112_9_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram315_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_9_gram316_run0 : Option (Grid 12) := box12112_9_gram316_run0Rows.map Grid.ofRows
private theorem box12112_9_gram316_run0_eq : (box12112_9_gram315_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_9_gram316_run0 := by decide +kernel

private theorem box12112_9_gram316_run : box12112_9_gram315_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_9_gram316_run0 :=
  box12112_9_gram316_run0_eq

private def box12112_9_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram316_run0 0 0 3 6 (-10978910963209) false).map Grid.toRows)
private def box12112_9_gram316_left : Option (Grid 12) := box12112_9_gram316_leftRows.map Grid.ofRows
private theorem box12112_9_gram316_left_eq : splitChild? row12112Orientation.signs box12112_9_gram316_run0 0 0 3 6 (-10978910963209) false = box12112_9_gram316_left := by decide +kernel

private def box12112_9_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram316_run0 0 0 3 6 (-10978910963209) true).map Grid.toRows)
private def box12112_9_gram316_right : Option (Grid 12) := box12112_9_gram316_rightRows.map Grid.ofRows
private theorem box12112_9_gram316_right_eq : splitChild? row12112Orientation.signs box12112_9_gram316_run0 0 0 3 6 (-10978910963209) true = box12112_9_gram316_right := by decide +kernel

private def box12112_9_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram316_left.bind (run row12112Orientation.signs 3 0x936265326130))).map Grid.toRows)
private def box12112_9_gram317_run0 : Option (Grid 12) := box12112_9_gram317_run0Rows.map Grid.ofRows
private theorem box12112_9_gram317_run0_eq : (box12112_9_gram316_left.bind (run row12112Orientation.signs 3 0x936265326130)) = box12112_9_gram317_run0 := by decide +kernel

private theorem box12112_9_gram317_run : box12112_9_gram316_left.bind (run row12112Orientation.signs 3 0x936265326130) = box12112_9_gram317_run0 :=
  box12112_9_gram317_run0_eq

private def box12112_9_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram317_run0 0 0 2 8 (-88640651402745) false).map Grid.toRows)
private def box12112_9_gram317_left : Option (Grid 12) := box12112_9_gram317_leftRows.map Grid.ofRows
private theorem box12112_9_gram317_left_eq : splitChild? row12112Orientation.signs box12112_9_gram317_run0 0 0 2 8 (-88640651402745) false = box12112_9_gram317_left := by decide +kernel

private def box12112_9_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram317_run0 0 0 2 8 (-88640651402745) true).map Grid.toRows)
private def box12112_9_gram317_right : Option (Grid 12) := box12112_9_gram317_rightRows.map Grid.ofRows
private theorem box12112_9_gram317_right_eq : splitChild? row12112Orientation.signs box12112_9_gram317_run0 0 0 2 8 (-88640651402745) true = box12112_9_gram317_right := by decide +kernel

private def box12112_9_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram317_left.bind (run row12112Orientation.signs 15 0x928692859562865265988296958286328296956292717283918386328132))).map Grid.toRows)
private def box12112_9_gram318_run0 : Option (Grid 12) := box12112_9_gram318_run0Rows.map Grid.ofRows
private theorem box12112_9_gram318_run0_eq : (box12112_9_gram317_left.bind (run row12112Orientation.signs 15 0x928692859562865265988296958286328296956292717283918386328132)) = box12112_9_gram318_run0 := by decide +kernel

private theorem box12112_9_gram318_run : box12112_9_gram317_left.bind (run row12112Orientation.signs 15 0x928692859562865265988296958286328296956292717283918386328132) = box12112_9_gram318_run0 :=
  box12112_9_gram318_run0_eq

def box12112_9_gram318 : Tree 12 := .close 15 0x928692859562865265988296958286328296956292717283918386328132
private theorem box12112_9_gram318_checked : box12112_9_gram318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram317_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram318_run (by decide +kernel)

private def box12112_9_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram317_right.bind (run row12112Orientation.signs 11 0x907186737632703292719021b1657283718391828132))).map Grid.toRows)
private def box12112_9_gram319_run0 : Option (Grid 12) := box12112_9_gram319_run0Rows.map Grid.ofRows
private theorem box12112_9_gram319_run0_eq : (box12112_9_gram317_right.bind (run row12112Orientation.signs 11 0x907186737632703292719021b1657283718391828132)) = box12112_9_gram319_run0 := by decide +kernel

private theorem box12112_9_gram319_run : box12112_9_gram317_right.bind (run row12112Orientation.signs 11 0x907186737632703292719021b1657283718391828132) = box12112_9_gram319_run0 :=
  box12112_9_gram319_run0_eq

private def box12112_9_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram319_run0 0 0 3 6 (-23002058672935) false).map Grid.toRows)
private def box12112_9_gram319_left : Option (Grid 12) := box12112_9_gram319_leftRows.map Grid.ofRows
private theorem box12112_9_gram319_left_eq : splitChild? row12112Orientation.signs box12112_9_gram319_run0 0 0 3 6 (-23002058672935) false = box12112_9_gram319_left := by decide +kernel

private def box12112_9_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram319_run0 0 0 3 6 (-23002058672935) true).map Grid.toRows)
private def box12112_9_gram319_right : Option (Grid 12) := box12112_9_gram319_rightRows.map Grid.ofRows
private theorem box12112_9_gram319_right_eq : splitChild? row12112Orientation.signs box12112_9_gram319_run0 0 0 3 6 (-23002058672935) true = box12112_9_gram319_right := by decide +kernel

private def box12112_9_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram319_left.bind (run row12112Orientation.signs 23 0x91848163916286328132613284613261862163216194918264809286806386909063936261309286806386326032))).map Grid.toRows)
private def box12112_9_gram320_run0 : Option (Grid 12) := box12112_9_gram320_run0Rows.map Grid.ofRows
private theorem box12112_9_gram320_run0_eq : (box12112_9_gram319_left.bind (run row12112Orientation.signs 23 0x91848163916286328132613284613261862163216194918264809286806386909063936261309286806386326032)) = box12112_9_gram320_run0 := by decide +kernel

private theorem box12112_9_gram320_run : box12112_9_gram319_left.bind (run row12112Orientation.signs 23 0x91848163916286328132613284613261862163216194918264809286806386909063936261309286806386326032) = box12112_9_gram320_run0 :=
  box12112_9_gram320_run0_eq

def box12112_9_gram320 : Tree 12 := .close 23 0x91848163916286328132613284613261862163216194918264809286806386909063936261309286806386326032
private theorem box12112_9_gram320_checked : box12112_9_gram320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram319_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram320_run (by decide +kernel)

private def box12112_9_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram319_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b3726194b26364806130b3767683806386326032))).map Grid.toRows)
private def box12112_9_gram321_run0 : Option (Grid 12) := box12112_9_gram321_run0Rows.map Grid.ofRows
private theorem box12112_9_gram321_run0_eq : (box12112_9_gram319_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b3726194b26364806130b3767683806386326032)) = box12112_9_gram321_run0 := by decide +kernel

private theorem box12112_9_gram321_run : box12112_9_gram319_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b3726194b26364806130b3767683806386326032) = box12112_9_gram321_run0 :=
  box12112_9_gram321_run0_eq

private def box12112_9_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram321_run0 0 0 2 8 (-76941210275702) false).map Grid.toRows)
private def box12112_9_gram321_left : Option (Grid 12) := box12112_9_gram321_leftRows.map Grid.ofRows
private theorem box12112_9_gram321_left_eq : splitChild? row12112Orientation.signs box12112_9_gram321_run0 0 0 2 8 (-76941210275702) false = box12112_9_gram321_left := by decide +kernel

private def box12112_9_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram321_run0 0 0 2 8 (-76941210275702) true).map Grid.toRows)
private def box12112_9_gram321_right : Option (Grid 12) := box12112_9_gram321_rightRows.map Grid.ofRows
private theorem box12112_9_gram321_right_eq : splitChild? row12112Orientation.signs box12112_9_gram321_run0 0 0 2 8 (-76941210275702) true = box12112_9_gram321_right := by decide +kernel

private def box12112_9_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram321_left.bind (run row12112Orientation.signs 22 0xb1a5a194b563a9829182b372b172a8529271a2519286a19472837183b2636582538291825182b37286328132))).map Grid.toRows)
private def box12112_9_gram322_run0 : Option (Grid 12) := box12112_9_gram322_run0Rows.map Grid.ofRows
private theorem box12112_9_gram322_run0_eq : (box12112_9_gram321_left.bind (run row12112Orientation.signs 22 0xb1a5a194b563a9829182b372b172a8529271a2519286a19472837183b2636582538291825182b37286328132)) = box12112_9_gram322_run0 := by decide +kernel

private theorem box12112_9_gram322_run : box12112_9_gram321_left.bind (run row12112Orientation.signs 22 0xb1a5a194b563a9829182b372b172a8529271a2519286a19472837183b2636582538291825182b37286328132) = box12112_9_gram322_run0 :=
  box12112_9_gram322_run0_eq

def box12112_9_gram322 : Tree 12 := .close 22 0xb1a5a194b563a9829182b372b172a8529271a2519286a19472837183b2636582538291825182b37286328132
private theorem box12112_9_gram322_checked : box12112_9_gram322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram321_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram322_run (by decide +kernel)

private def box12112_9_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram321_right.bind (run row12112Orientation.signs 5 0x91849182846192868132))).map Grid.toRows)
private def box12112_9_gram323_run0 : Option (Grid 12) := box12112_9_gram323_run0Rows.map Grid.ofRows
private theorem box12112_9_gram323_run0_eq : (box12112_9_gram321_right.bind (run row12112Orientation.signs 5 0x91849182846192868132)) = box12112_9_gram323_run0 := by decide +kernel

private theorem box12112_9_gram323_run : box12112_9_gram321_right.bind (run row12112Orientation.signs 5 0x91849182846192868132) = box12112_9_gram323_run0 :=
  box12112_9_gram323_run0_eq

def box12112_9_gram323 : Tree 12 := .close 5 0x91849182846192868132
private theorem box12112_9_gram323_checked : box12112_9_gram323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram321_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram323_run (by decide +kernel)

def box12112_9_gram321 : Tree 12 := .split 17 0xb263b372b263b372b263b372b263b3726194b26364806130b3767683806386326032 2 8 (-76941210275702) box12112_9_gram322 box12112_9_gram323
private theorem box12112_9_gram321_checked : box12112_9_gram321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram319_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram321_run box12112_9_gram321_left_eq box12112_9_gram321_right_eq box12112_9_gram322_checked box12112_9_gram323_checked

def box12112_9_gram319 : Tree 12 := .split 11 0x907186737632703292719021b1657283718391828132 3 6 (-23002058672935) box12112_9_gram320 box12112_9_gram321
private theorem box12112_9_gram319_checked : box12112_9_gram319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram317_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram319_run box12112_9_gram319_left_eq box12112_9_gram319_right_eq box12112_9_gram320_checked box12112_9_gram321_checked

def box12112_9_gram317 : Tree 12 := .split 3 0x936265326130 2 8 (-88640651402745) box12112_9_gram318 box12112_9_gram319
private theorem box12112_9_gram317_checked : box12112_9_gram317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram316_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram317_run box12112_9_gram317_left_eq box12112_9_gram317_right_eq box12112_9_gram318_checked box12112_9_gram319_checked

private def box12112_9_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram316_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12112_9_gram324_run0 : Option (Grid 12) := box12112_9_gram324_run0Rows.map Grid.ofRows
private theorem box12112_9_gram324_run0_eq : (box12112_9_gram316_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_9_gram324_run0 := by decide +kernel

private theorem box12112_9_gram324_run : box12112_9_gram316_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_9_gram324_run0 :=
  box12112_9_gram324_run0_eq

private def box12112_9_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram324_run0 0 0 2 8 (-88640651402745) false).map Grid.toRows)
private def box12112_9_gram324_left : Option (Grid 12) := box12112_9_gram324_leftRows.map Grid.ofRows
private theorem box12112_9_gram324_left_eq : splitChild? row12112Orientation.signs box12112_9_gram324_run0 0 0 2 8 (-88640651402745) false = box12112_9_gram324_left := by decide +kernel

private def box12112_9_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram324_run0 0 0 2 8 (-88640651402745) true).map Grid.toRows)
private def box12112_9_gram324_right : Option (Grid 12) := box12112_9_gram324_rightRows.map Grid.ofRows
private theorem box12112_9_gram324_right_eq : splitChild? row12112Orientation.signs box12112_9_gram324_run0 0 0 2 8 (-88640651402745) true = box12112_9_gram324_right := by decide +kernel

private def box12112_9_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram324_left.bind (run row12112Orientation.signs 4 0x9021728386328132))).map Grid.toRows)
private def box12112_9_gram325_run0 : Option (Grid 12) := box12112_9_gram325_run0Rows.map Grid.ofRows
private theorem box12112_9_gram325_run0_eq : (box12112_9_gram324_left.bind (run row12112Orientation.signs 4 0x9021728386328132)) = box12112_9_gram325_run0 := by decide +kernel

private theorem box12112_9_gram325_run : box12112_9_gram324_left.bind (run row12112Orientation.signs 4 0x9021728386328132) = box12112_9_gram325_run0 :=
  box12112_9_gram325_run0_eq

private def box12112_9_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram325_run0 0 0 3 6 (1044236746517) false).map Grid.toRows)
private def box12112_9_gram325_left : Option (Grid 12) := box12112_9_gram325_leftRows.map Grid.ofRows
private theorem box12112_9_gram325_left_eq : splitChild? row12112Orientation.signs box12112_9_gram325_run0 0 0 3 6 (1044236746517) false = box12112_9_gram325_left := by decide +kernel

private def box12112_9_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram325_run0 0 0 3 6 (1044236746517) true).map Grid.toRows)
private def box12112_9_gram325_right : Option (Grid 12) := box12112_9_gram325_rightRows.map Grid.ofRows
private theorem box12112_9_gram325_right_eq : splitChild? row12112Orientation.signs box12112_9_gram325_run0 0 0 3 6 (1044236746517) true = box12112_9_gram325_right := by decide +kernel

private def box12112_9_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram325_left.bind (run row12112Orientation.signs 32 0x8463845354614321869064806130512061986098509842969586538692869086918381638063658290829562936243919271907186906480928691837183816390638063936286908130928680639071869070639271907176839183867390637063936286327632653261326032))).map Grid.toRows)
private def box12112_9_gram326_run0 : Option (Grid 12) := box12112_9_gram326_run0Rows.map Grid.ofRows
private theorem box12112_9_gram326_run0_eq : (box12112_9_gram325_left.bind (run row12112Orientation.signs 32 0x8463845354614321869064806130512061986098509842969586538692869086918381638063658290829562936243919271907186906480928691837183816390638063936286908130928680639071869070639271907176839183867390637063936286327632653261326032)) = box12112_9_gram326_run0 := by decide +kernel

private def box12112_9_gram326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram326_run0.bind (run row12112Orientation.signs 23 0x84638453546143218690648061305120619860985098429695865386928690869183816380636582908295629362))).map Grid.toRows)
private def box12112_9_gram326_run32 : Option (Grid 12) := box12112_9_gram326_run32Rows.map Grid.ofRows
private theorem box12112_9_gram326_run32_eq : (box12112_9_gram326_run0.bind (run row12112Orientation.signs 23 0x84638453546143218690648061305120619860985098429695865386928690869183816380636582908295629362)) = box12112_9_gram326_run32 := by decide +kernel

private theorem box12112_9_gram326_run : box12112_9_gram325_left.bind (run row12112Orientation.signs 55 0x8463845354614321869064806130512061986098509842969586538692869086918381638063658290829562936243919271907186906480928691837183816390638063936286908130928680639071869070639271907176839183867390637063936286327632653261326032) = box12112_9_gram326_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0x8463845354614321869064806130512061986098509842969586538692869086918381638063658290829562936243919271907186906480928691837183816390638063936286908130928680639071869070639271907176839183867390637063936286327632653261326032 box12112_9_gram326_run0_eq (box12112_9_gram326_run32_eq)

def box12112_9_gram326 : Tree 12 := .close 55 0x8463845354614321869064806130512061986098509842969586538692869086918381638063658290829562936243919271907186906480928691837183816390638063936286908130928680639071869070639271907176839183867390637063936286327632653261326032
private theorem box12112_9_gram326_checked : box12112_9_gram326.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram325_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram326_run (by decide +kernel)

private def box12112_9_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram325_right.bind (run row12112Orientation.signs 32 0xb263726390638063b37293627683b2637263b37292719071869076839183b263726390638063b3729362713270329271907186907683b26372638063b372869076839183b263726390638063b372907186907683b2638063b372936271328690b26372637683806386908130b3767683806386909271907190637063768391839362b162865265326032))).map Grid.toRows)
private def box12112_9_gram327_run0 : Option (Grid 12) := box12112_9_gram327_run0Rows.map Grid.ofRows
private theorem box12112_9_gram327_run0_eq : (box12112_9_gram325_right.bind (run row12112Orientation.signs 32 0xb263726390638063b37293627683b2637263b37292719071869076839183b263726390638063b3729362713270329271907186907683b26372638063b372869076839183b263726390638063b372907186907683b2638063b372936271328690b26372637683806386908130b3767683806386909271907190637063768391839362b162865265326032)) = box12112_9_gram327_run0 := by decide +kernel

private def box12112_9_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram327_run0.bind (run row12112Orientation.signs 32 0xb263726390638063b37293627683b2637263b37292719071869076839183b263726390638063b3729362713270329271907186907683b26372638063b372869076839183b26372639063))).map Grid.toRows)
private def box12112_9_gram327_run32 : Option (Grid 12) := box12112_9_gram327_run32Rows.map Grid.ofRows
private theorem box12112_9_gram327_run32_eq : (box12112_9_gram327_run0.bind (run row12112Orientation.signs 32 0xb263726390638063b37293627683b2637263b37292719071869076839183b263726390638063b3729362713270329271907186907683b26372638063b372869076839183b26372639063)) = box12112_9_gram327_run32 := by decide +kernel

private def box12112_9_gram327_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram327_run32.bind (run row12112Orientation.signs 5 0xb263726390638063b372))).map Grid.toRows)
private def box12112_9_gram327_run64 : Option (Grid 12) := box12112_9_gram327_run64Rows.map Grid.ofRows
private theorem box12112_9_gram327_run64_eq : (box12112_9_gram327_run32.bind (run row12112Orientation.signs 5 0xb263726390638063b372)) = box12112_9_gram327_run64 := by decide +kernel

private theorem box12112_9_gram327_run : box12112_9_gram325_right.bind (run row12112Orientation.signs 69 0xb263726390638063b37293627683b2637263b37292719071869076839183b263726390638063b3729362713270329271907186907683b26372638063b372869076839183b263726390638063b372907186907683b2638063b372936271328690b26372637683806386908130b3767683806386909271907190637063768391839362b162865265326032) = box12112_9_gram327_run64 :=
  run_from_eq row12112Orientation.signs 32 37 0xb263726390638063b37293627683b2637263b37292719071869076839183b263726390638063b3729362713270329271907186907683b26372638063b372869076839183b263726390638063b372907186907683b2638063b372936271328690b26372637683806386908130b3767683806386909271907190637063768391839362b162865265326032 box12112_9_gram327_run0_eq (run_from_eq row12112Orientation.signs 32 5 0xb263726390638063b37293627683b2637263b37292719071869076839183b263726390638063b3729362713270329271907186907683b26372638063b372869076839183b26372639063 box12112_9_gram327_run32_eq (box12112_9_gram327_run64_eq))

private def box12112_9_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram327_run64 0 0 2 8 (-100340092529788) false).map Grid.toRows)
private def box12112_9_gram327_left : Option (Grid 12) := box12112_9_gram327_leftRows.map Grid.ofRows
private theorem box12112_9_gram327_left_eq : splitChild? row12112Orientation.signs box12112_9_gram327_run64 0 0 2 8 (-100340092529788) false = box12112_9_gram327_left := by decide +kernel

private def box12112_9_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram327_run64 0 0 2 8 (-100340092529788) true).map Grid.toRows)
private def box12112_9_gram327_right : Option (Grid 12) := box12112_9_gram327_rightRows.map Grid.ofRows
private theorem box12112_9_gram327_right_eq : splitChild? row12112Orientation.signs box12112_9_gram327_run64 0 0 2 8 (-100340092529788) true = box12112_9_gram327_right := by decide +kernel

private def box12112_9_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram327_left.bind (run row12112Orientation.signs 12 0x819281729152713272919271958692867283958265828632))).map Grid.toRows)
private def box12112_9_gram328_run0 : Option (Grid 12) := box12112_9_gram328_run0Rows.map Grid.ofRows
private theorem box12112_9_gram328_run0_eq : (box12112_9_gram327_left.bind (run row12112Orientation.signs 12 0x819281729152713272919271958692867283958265828632)) = box12112_9_gram328_run0 := by decide +kernel

private theorem box12112_9_gram328_run : box12112_9_gram327_left.bind (run row12112Orientation.signs 12 0x819281729152713272919271958692867283958265828632) = box12112_9_gram328_run0 :=
  box12112_9_gram328_run0_eq

def box12112_9_gram328 : Tree 12 := .close 12 0x819281729152713272919271958692867283958265828632
private theorem box12112_9_gram328_checked : box12112_9_gram328.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram327_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram328_run (by decide +kernel)

private def box12112_9_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram327_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b2636582538291825182b37281328690))).map Grid.toRows)
private def box12112_9_gram329_run0 : Option (Grid 12) := box12112_9_gram329_run0Rows.map Grid.ofRows
private theorem box12112_9_gram329_run0_eq : (box12112_9_gram327_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b2636582538291825182b37281328690)) = box12112_9_gram329_run0 := by decide +kernel

private theorem box12112_9_gram329_run : box12112_9_gram327_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b2636582538291825182b37281328690) = box12112_9_gram329_run0 :=
  box12112_9_gram329_run0_eq

def box12112_9_gram329 : Tree 12 := .close 14 0x21b7b1a5a19472837183b563b2636582538291825182b37281328690
private theorem box12112_9_gram329_checked : box12112_9_gram329.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram327_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram329_run (by decide +kernel)

def box12112_9_gram327 : Tree 12 := .split 69 0xb263726390638063b37293627683b2637263b37292719071869076839183b263726390638063b3729362713270329271907186907683b26372638063b372869076839183b263726390638063b372907186907683b2638063b372936271328690b26372637683806386908130b3767683806386909271907190637063768391839362b162865265326032 2 8 (-100340092529788) box12112_9_gram328 box12112_9_gram329
private theorem box12112_9_gram327_checked : box12112_9_gram327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram325_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram327_run box12112_9_gram327_left_eq box12112_9_gram327_right_eq box12112_9_gram328_checked box12112_9_gram329_checked

def box12112_9_gram325 : Tree 12 := .split 4 0x9021728386328132 3 6 (1044236746517) box12112_9_gram326 box12112_9_gram327
private theorem box12112_9_gram325_checked : box12112_9_gram325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram324_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram325_run box12112_9_gram325_left_eq box12112_9_gram325_right_eq box12112_9_gram326_checked box12112_9_gram327_checked

private def box12112_9_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram324_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b37286328673b26376329021728391828132))).map Grid.toRows)
private def box12112_9_gram330_run0 : Option (Grid 12) := box12112_9_gram330_run0Rows.map Grid.ofRows
private theorem box12112_9_gram330_run0_eq : (box12112_9_gram324_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b37286328673b26376329021728391828132)) = box12112_9_gram330_run0 := by decide +kernel

private theorem box12112_9_gram330_run : box12112_9_gram324_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b37286328673b26376329021728391828132) = box12112_9_gram330_run0 :=
  box12112_9_gram330_run0_eq

private def box12112_9_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram330_run0 0 0 3 6 (1044236746517) false).map Grid.toRows)
private def box12112_9_gram330_left : Option (Grid 12) := box12112_9_gram330_leftRows.map Grid.ofRows
private theorem box12112_9_gram330_left_eq : splitChild? row12112Orientation.signs box12112_9_gram330_run0 0 0 3 6 (1044236746517) false = box12112_9_gram330_left := by decide +kernel

private def box12112_9_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram330_run0 0 0 3 6 (1044236746517) true).map Grid.toRows)
private def box12112_9_gram330_right : Option (Grid 12) := box12112_9_gram330_rightRows.map Grid.ofRows
private theorem box12112_9_gram330_right_eq : splitChild? row12112Orientation.signs box12112_9_gram330_run0 0 0 3 6 (1044236746517) true = box12112_9_gram330_right := by decide +kernel

private def box12112_9_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram330_left.bind (run row12112Orientation.signs 29 0x6194918484618690906380639362927190719286619486737063713276b3b387b873b863b387b873b8636480b387b873b8638063b37261326032))).map Grid.toRows)
private def box12112_9_gram331_run0 : Option (Grid 12) := box12112_9_gram331_run0Rows.map Grid.ofRows
private theorem box12112_9_gram331_run0_eq : (box12112_9_gram330_left.bind (run row12112Orientation.signs 29 0x6194918484618690906380639362927190719286619486737063713276b3b387b873b863b387b873b8636480b387b873b8638063b37261326032)) = box12112_9_gram331_run0 := by decide +kernel

private theorem box12112_9_gram331_run : box12112_9_gram330_left.bind (run row12112Orientation.signs 29 0x6194918484618690906380639362927190719286619486737063713276b3b387b873b863b387b873b8636480b387b873b8638063b37261326032) = box12112_9_gram331_run0 :=
  box12112_9_gram331_run0_eq

def box12112_9_gram331 : Tree 12 := .close 29 0x6194918484618690906380639362927190719286619486737063713276b3b387b873b863b387b873b8636480b387b873b8638063b37261326032
private theorem box12112_9_gram331_checked : box12112_9_gram331.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram330_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram331_run (by decide +kernel)

private def box12112_9_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram330_right.bind (run row12112Orientation.signs 17 0x619491848461867376b3b3876194b873b8636480b387b873b8638063863261326032))).map Grid.toRows)
private def box12112_9_gram332_run0 : Option (Grid 12) := box12112_9_gram332_run0Rows.map Grid.ofRows
private theorem box12112_9_gram332_run0_eq : (box12112_9_gram330_right.bind (run row12112Orientation.signs 17 0x619491848461867376b3b3876194b873b8636480b387b873b8638063863261326032)) = box12112_9_gram332_run0 := by decide +kernel

private theorem box12112_9_gram332_run : box12112_9_gram330_right.bind (run row12112Orientation.signs 17 0x619491848461867376b3b3876194b873b8636480b387b873b8638063863261326032) = box12112_9_gram332_run0 :=
  box12112_9_gram332_run0_eq

def box12112_9_gram332 : Tree 12 := .close 17 0x619491848461867376b3b3876194b873b8636480b387b873b8638063863261326032
private theorem box12112_9_gram332_checked : box12112_9_gram332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram330_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram332_run (by decide +kernel)

def box12112_9_gram330 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b37286328673b26376329021728391828132 3 6 (1044236746517) box12112_9_gram331 box12112_9_gram332
private theorem box12112_9_gram330_checked : box12112_9_gram330.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram324_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram330_run box12112_9_gram330_left_eq box12112_9_gram330_right_eq box12112_9_gram331_checked box12112_9_gram332_checked

def box12112_9_gram324 : Tree 12 := .split 1 0x6130 2 8 (-88640651402745) box12112_9_gram325 box12112_9_gram330
private theorem box12112_9_gram324_checked : box12112_9_gram324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram316_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram324_run box12112_9_gram324_left_eq box12112_9_gram324_right_eq box12112_9_gram325_checked box12112_9_gram330_checked

def box12112_9_gram316 : Tree 12 := .split 2 0x92717283 3 6 (-10978910963209) box12112_9_gram317 box12112_9_gram324
private theorem box12112_9_gram316_checked : box12112_9_gram316.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram315_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram316_run box12112_9_gram316_left_eq box12112_9_gram316_right_eq box12112_9_gram317_checked box12112_9_gram324_checked

private def box12112_9_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram315_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132))).map Grid.toRows)
private def box12112_9_gram333_run0 : Option (Grid 12) := box12112_9_gram333_run0Rows.map Grid.ofRows
private theorem box12112_9_gram333_run0_eq : (box12112_9_gram315_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132)) = box12112_9_gram333_run0 := by decide +kernel

private theorem box12112_9_gram333_run : box12112_9_gram315_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132) = box12112_9_gram333_run0 :=
  box12112_9_gram333_run0_eq

def box12112_9_gram333 : Tree 12 := .close 9 0x432043984285936292718421428572838132
private theorem box12112_9_gram333_checked : box12112_9_gram333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram315_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram333_run (by decide +kernel)

def box12112_9_gram315 : Tree 12 := .split 5 0x51325120506365326032 2 8 (-65241769148658) box12112_9_gram316 box12112_9_gram333
private theorem box12112_9_gram315_checked : box12112_9_gram315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram305_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram315_run box12112_9_gram315_left_eq box12112_9_gram315_right_eq box12112_9_gram316_checked box12112_9_gram333_checked

def box12112_9_gram305 : Tree 12 := .split 12 0x321021304210321021303210213032102130321072302130 3 6 (-35025206382660) box12112_9_gram306 box12112_9_gram315
theorem box12112_9_gram305_checked : box12112_9_gram305.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram217_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram305_run box12112_9_gram305_left_eq box12112_9_gram305_right_eq box12112_9_gram306_checked box12112_9_gram315_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

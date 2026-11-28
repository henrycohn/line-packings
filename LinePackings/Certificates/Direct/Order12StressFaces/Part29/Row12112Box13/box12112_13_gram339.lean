module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds

/-! # Gram checks for row 12112 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_13_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram243_right.bind (run row12112Orientation.signs 13 0x3210213042103210213032102130321021303210213032102130))).map Grid.toRows)
private def box12112_13_gram339_run0 : Option (Grid 12) := box12112_13_gram339_run0Rows.map Grid.ofRows
private theorem box12112_13_gram339_run0_eq : (box12112_13_gram243_right.bind (run row12112Orientation.signs 13 0x3210213042103210213032102130321021303210213032102130)) = box12112_13_gram339_run0 := by decide +kernel

private theorem box12112_13_gram339_run : box12112_13_gram243_right.bind (run row12112Orientation.signs 13 0x3210213042103210213032102130321021303210213032102130) = box12112_13_gram339_run0 :=
  box12112_13_gram339_run0_eq

private def box12112_13_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram339_run0 0 0 3 6 (-33173771190608) false).map Grid.toRows)
private def box12112_13_gram339_left : Option (Grid 12) := box12112_13_gram339_leftRows.map Grid.ofRows
private theorem box12112_13_gram339_left_eq : splitChild? row12112Orientation.signs box12112_13_gram339_run0 0 0 3 6 (-33173771190608) false = box12112_13_gram339_left := by decide +kernel

private def box12112_13_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram339_run0 0 0 3 6 (-33173771190608) true).map Grid.toRows)
private def box12112_13_gram339_right : Option (Grid 12) := box12112_13_gram339_rightRows.map Grid.ofRows
private theorem box12112_13_gram339_right_eq : splitChild? row12112Orientation.signs box12112_13_gram339_run0 0 0 3 6 (-33173771190608) true = box12112_13_gram339_right := by decide +kernel

private theorem box12112_13_gram340_run : box12112_13_gram339_left.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram339_left :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram339_left

private def box12112_13_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram339_left 0 0 2 8 (-67047317874558) false).map Grid.toRows)
private def box12112_13_gram340_left : Option (Grid 12) := box12112_13_gram340_leftRows.map Grid.ofRows
private theorem box12112_13_gram340_left_eq : splitChild? row12112Orientation.signs box12112_13_gram339_left 0 0 2 8 (-67047317874558) false = box12112_13_gram340_left := by decide +kernel

private def box12112_13_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram339_left 0 0 2 8 (-67047317874558) true).map Grid.toRows)
private def box12112_13_gram340_right : Option (Grid 12) := box12112_13_gram340_rightRows.map Grid.ofRows
private theorem box12112_13_gram340_right_eq : splitChild? row12112Orientation.signs box12112_13_gram339_left 0 0 2 8 (-67047317874558) true = box12112_13_gram340_right := by decide +kernel

private def box12112_13_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram340_left.bind (run row12112Orientation.signs 3 0x927172838632))).map Grid.toRows)
private def box12112_13_gram341_run0 : Option (Grid 12) := box12112_13_gram341_run0Rows.map Grid.ofRows
private theorem box12112_13_gram341_run0_eq : (box12112_13_gram340_left.bind (run row12112Orientation.signs 3 0x927172838632)) = box12112_13_gram341_run0 := by decide +kernel

private theorem box12112_13_gram341_run : box12112_13_gram340_left.bind (run row12112Orientation.signs 3 0x927172838632) = box12112_13_gram341_run0 :=
  box12112_13_gram341_run0_eq

private def box12112_13_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram341_run0 0 0 3 6 (-57108667639994) false).map Grid.toRows)
private def box12112_13_gram341_left : Option (Grid 12) := box12112_13_gram341_leftRows.map Grid.ofRows
private theorem box12112_13_gram341_left_eq : splitChild? row12112Orientation.signs box12112_13_gram341_run0 0 0 3 6 (-57108667639994) false = box12112_13_gram341_left := by decide +kernel

private def box12112_13_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram341_run0 0 0 3 6 (-57108667639994) true).map Grid.toRows)
private def box12112_13_gram341_right : Option (Grid 12) := box12112_13_gram341_rightRows.map Grid.ofRows
private theorem box12112_13_gram341_right_eq : splitChild? row12112Orientation.signs box12112_13_gram341_run0 0 0 3 6 (-57108667639994) true = box12112_13_gram341_right := by decide +kernel

private def box12112_13_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram341_left.bind (run row12112Orientation.signs 7 0x8296928692858673956286326532))).map Grid.toRows)
private def box12112_13_gram342_run0 : Option (Grid 12) := box12112_13_gram342_run0Rows.map Grid.ofRows
private theorem box12112_13_gram342_run0_eq : (box12112_13_gram341_left.bind (run row12112Orientation.signs 7 0x8296928692858673956286326532)) = box12112_13_gram342_run0 := by decide +kernel

private theorem box12112_13_gram342_run : box12112_13_gram341_left.bind (run row12112Orientation.signs 7 0x8296928692858673956286326532) = box12112_13_gram342_run0 :=
  box12112_13_gram342_run0_eq

def box12112_13_gram342 : Tree 12 := .close 7 0x8296928692858673956286326532
private theorem box12112_13_gram342_checked : box12112_13_gram342.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram341_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram342_run (by decide +kernel)

private def box12112_13_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram341_right.bind (run row12112Orientation.signs 2 0x92717263))).map Grid.toRows)
private def box12112_13_gram343_run0 : Option (Grid 12) := box12112_13_gram343_run0Rows.map Grid.ofRows
private theorem box12112_13_gram343_run0_eq : (box12112_13_gram341_right.bind (run row12112Orientation.signs 2 0x92717263)) = box12112_13_gram343_run0 := by decide +kernel

private theorem box12112_13_gram343_run : box12112_13_gram341_right.bind (run row12112Orientation.signs 2 0x92717263) = box12112_13_gram343_run0 :=
  box12112_13_gram343_run0_eq

private def box12112_13_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram343_run0 0 0 2 8 (-90268420643306) false).map Grid.toRows)
private def box12112_13_gram343_left : Option (Grid 12) := box12112_13_gram343_leftRows.map Grid.ofRows
private theorem box12112_13_gram343_left_eq : splitChild? row12112Orientation.signs box12112_13_gram343_run0 0 0 2 8 (-90268420643306) false = box12112_13_gram343_left := by decide +kernel

private def box12112_13_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram343_run0 0 0 2 8 (-90268420643306) true).map Grid.toRows)
private def box12112_13_gram343_right : Option (Grid 12) := box12112_13_gram343_rightRows.map Grid.ofRows
private theorem box12112_13_gram343_right_eq : splitChild? row12112Orientation.signs box12112_13_gram343_run0 0 0 2 8 (-90268420643306) true = box12112_13_gram343_right := by decide +kernel

private def box12112_13_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram343_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_13_gram344_run0 : Option (Grid 12) := box12112_13_gram344_run0Rows.map Grid.ofRows
private theorem box12112_13_gram344_run0_eq : (box12112_13_gram343_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_13_gram344_run0 := by decide +kernel

private theorem box12112_13_gram344_run : box12112_13_gram343_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_13_gram344_run0 :=
  box12112_13_gram344_run0_eq

def box12112_13_gram344 : Tree 12 := .close 2 0x82968632
private theorem box12112_13_gram344_checked : box12112_13_gram344.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram343_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram344_run (by decide +kernel)

private def box12112_13_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram343_right.bind (run row12112Orientation.signs 12 0x927190719286867391827632703290217283718381328032))).map Grid.toRows)
private def box12112_13_gram345_run0 : Option (Grid 12) := box12112_13_gram345_run0Rows.map Grid.ofRows
private theorem box12112_13_gram345_run0_eq : (box12112_13_gram343_right.bind (run row12112Orientation.signs 12 0x927190719286867391827632703290217283718381328032)) = box12112_13_gram345_run0 := by decide +kernel

private theorem box12112_13_gram345_run : box12112_13_gram343_right.bind (run row12112Orientation.signs 12 0x927190719286867391827632703290217283718381328032) = box12112_13_gram345_run0 :=
  box12112_13_gram345_run0_eq

private def box12112_13_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram345_run0 0 0 3 6 (-45141219415301) false).map Grid.toRows)
private def box12112_13_gram345_left : Option (Grid 12) := box12112_13_gram345_leftRows.map Grid.ofRows
private theorem box12112_13_gram345_left_eq : splitChild? row12112Orientation.signs box12112_13_gram345_run0 0 0 3 6 (-45141219415301) false = box12112_13_gram345_left := by decide +kernel

private def box12112_13_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram345_run0 0 0 3 6 (-45141219415301) true).map Grid.toRows)
private def box12112_13_gram345_right : Option (Grid 12) := box12112_13_gram345_rightRows.map Grid.ofRows
private theorem box12112_13_gram345_right_eq : splitChild? row12112Orientation.signs box12112_13_gram345_run0 0 0 3 6 (-45141219415301) true = box12112_13_gram345_right := by decide +kernel

private def box12112_13_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram345_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_13_gram346_run0 : Option (Grid 12) := box12112_13_gram346_run0Rows.map Grid.ofRows
private theorem box12112_13_gram346_run0_eq : (box12112_13_gram345_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_13_gram346_run0 := by decide +kernel

private theorem box12112_13_gram346_run : box12112_13_gram345_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_13_gram346_run0 :=
  box12112_13_gram346_run0_eq

def box12112_13_gram346 : Tree 12 := .close 2 0x82968632
private theorem box12112_13_gram346_checked : box12112_13_gram346.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram345_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram346_run (by decide +kernel)

private def box12112_13_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram345_right.bind (run row12112Orientation.signs 18 0x619464838491439186909086918290829362906286909286806386906130867390626032))).map Grid.toRows)
private def box12112_13_gram347_run0 : Option (Grid 12) := box12112_13_gram347_run0Rows.map Grid.ofRows
private theorem box12112_13_gram347_run0_eq : (box12112_13_gram345_right.bind (run row12112Orientation.signs 18 0x619464838491439186909086918290829362906286909286806386906130867390626032)) = box12112_13_gram347_run0 := by decide +kernel

private theorem box12112_13_gram347_run : box12112_13_gram345_right.bind (run row12112Orientation.signs 18 0x619464838491439186909086918290829362906286909286806386906130867390626032) = box12112_13_gram347_run0 :=
  box12112_13_gram347_run0_eq

def box12112_13_gram347 : Tree 12 := .close 18 0x619464838491439186909086918290829362906286909286806386906130867390626032
private theorem box12112_13_gram347_checked : box12112_13_gram347.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram345_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram347_run (by decide +kernel)

def box12112_13_gram345 : Tree 12 := .split 12 0x927190719286867391827632703290217283718381328032 3 6 (-45141219415301) box12112_13_gram346 box12112_13_gram347
private theorem box12112_13_gram345_checked : box12112_13_gram345.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram343_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram345_run box12112_13_gram345_left_eq box12112_13_gram345_right_eq box12112_13_gram346_checked box12112_13_gram347_checked

def box12112_13_gram343 : Tree 12 := .split 2 0x92717263 2 8 (-90268420643306) box12112_13_gram344 box12112_13_gram345
private theorem box12112_13_gram343_checked : box12112_13_gram343.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram341_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram343_run box12112_13_gram343_left_eq box12112_13_gram343_right_eq box12112_13_gram344_checked box12112_13_gram345_checked

def box12112_13_gram341 : Tree 12 := .split 3 0x927172838632 3 6 (-57108667639994) box12112_13_gram342 box12112_13_gram343
private theorem box12112_13_gram341_checked : box12112_13_gram341.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram340_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram341_run box12112_13_gram341_left_eq box12112_13_gram341_right_eq box12112_13_gram342_checked box12112_13_gram343_checked

private def box12112_13_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram340_right.bind (run row12112Orientation.signs 6 0x432142854381842142858132))).map Grid.toRows)
private def box12112_13_gram348_run0 : Option (Grid 12) := box12112_13_gram348_run0Rows.map Grid.ofRows
private theorem box12112_13_gram348_run0_eq : (box12112_13_gram340_right.bind (run row12112Orientation.signs 6 0x432142854381842142858132)) = box12112_13_gram348_run0 := by decide +kernel

private theorem box12112_13_gram348_run : box12112_13_gram340_right.bind (run row12112Orientation.signs 6 0x432142854381842142858132) = box12112_13_gram348_run0 :=
  box12112_13_gram348_run0_eq

def box12112_13_gram348 : Tree 12 := .close 6 0x432142854381842142858132
private theorem box12112_13_gram348_checked : box12112_13_gram348.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram340_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram348_run (by decide +kernel)

def box12112_13_gram340 : Tree 12 := .split 0 0x0 2 8 (-67047317874558) box12112_13_gram341 box12112_13_gram348
private theorem box12112_13_gram340_checked : box12112_13_gram340.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram339_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram340_run box12112_13_gram340_left_eq box12112_13_gram340_right_eq box12112_13_gram341_checked box12112_13_gram348_checked

private def box12112_13_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram339_right.bind (run row12112Orientation.signs 5 0x51325120506365326032))).map Grid.toRows)
private def box12112_13_gram349_run0 : Option (Grid 12) := box12112_13_gram349_run0Rows.map Grid.ofRows
private theorem box12112_13_gram349_run0_eq : (box12112_13_gram339_right.bind (run row12112Orientation.signs 5 0x51325120506365326032)) = box12112_13_gram349_run0 := by decide +kernel

private theorem box12112_13_gram349_run : box12112_13_gram339_right.bind (run row12112Orientation.signs 5 0x51325120506365326032) = box12112_13_gram349_run0 :=
  box12112_13_gram349_run0_eq

private def box12112_13_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram349_run0 0 0 2 8 (-67047317874558) false).map Grid.toRows)
private def box12112_13_gram349_left : Option (Grid 12) := box12112_13_gram349_leftRows.map Grid.ofRows
private theorem box12112_13_gram349_left_eq : splitChild? row12112Orientation.signs box12112_13_gram349_run0 0 0 2 8 (-67047317874558) false = box12112_13_gram349_left := by decide +kernel

private def box12112_13_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram349_run0 0 0 2 8 (-67047317874558) true).map Grid.toRows)
private def box12112_13_gram349_right : Option (Grid 12) := box12112_13_gram349_rightRows.map Grid.ofRows
private theorem box12112_13_gram349_right_eq : splitChild? row12112Orientation.signs box12112_13_gram349_run0 0 0 2 8 (-67047317874558) true = box12112_13_gram349_right := by decide +kernel

private def box12112_13_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram349_left.bind (run row12112Orientation.signs 3 0x927172838132))).map Grid.toRows)
private def box12112_13_gram350_run0 : Option (Grid 12) := box12112_13_gram350_run0Rows.map Grid.ofRows
private theorem box12112_13_gram350_run0_eq : (box12112_13_gram349_left.bind (run row12112Orientation.signs 3 0x927172838132)) = box12112_13_gram350_run0 := by decide +kernel

private theorem box12112_13_gram350_run : box12112_13_gram349_left.bind (run row12112Orientation.signs 3 0x927172838132) = box12112_13_gram350_run0 :=
  box12112_13_gram350_run0_eq

private def box12112_13_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram350_run0 0 0 3 6 (-9238874741223) false).map Grid.toRows)
private def box12112_13_gram350_left : Option (Grid 12) := box12112_13_gram350_leftRows.map Grid.ofRows
private theorem box12112_13_gram350_left_eq : splitChild? row12112Orientation.signs box12112_13_gram350_run0 0 0 3 6 (-9238874741223) false = box12112_13_gram350_left := by decide +kernel

private def box12112_13_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram350_run0 0 0 3 6 (-9238874741223) true).map Grid.toRows)
private def box12112_13_gram350_right : Option (Grid 12) := box12112_13_gram350_rightRows.map Grid.ofRows
private theorem box12112_13_gram350_right_eq : splitChild? row12112Orientation.signs box12112_13_gram350_run0 0 0 3 6 (-9238874741223) true = box12112_13_gram350_right := by decide +kernel

private def box12112_13_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram350_left.bind (run row12112Orientation.signs 6 0x918372639362906260326130))).map Grid.toRows)
private def box12112_13_gram351_run0 : Option (Grid 12) := box12112_13_gram351_run0Rows.map Grid.ofRows
private theorem box12112_13_gram351_run0_eq : (box12112_13_gram350_left.bind (run row12112Orientation.signs 6 0x918372639362906260326130)) = box12112_13_gram351_run0 := by decide +kernel

private theorem box12112_13_gram351_run : box12112_13_gram350_left.bind (run row12112Orientation.signs 6 0x918372639362906260326130) = box12112_13_gram351_run0 :=
  box12112_13_gram351_run0_eq

private def box12112_13_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram351_run0 0 0 2 8 (-90268420643306) false).map Grid.toRows)
private def box12112_13_gram351_left : Option (Grid 12) := box12112_13_gram351_leftRows.map Grid.ofRows
private theorem box12112_13_gram351_left_eq : splitChild? row12112Orientation.signs box12112_13_gram351_run0 0 0 2 8 (-90268420643306) false = box12112_13_gram351_left := by decide +kernel

private def box12112_13_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram351_run0 0 0 2 8 (-90268420643306) true).map Grid.toRows)
private def box12112_13_gram351_right : Option (Grid 12) := box12112_13_gram351_rightRows.map Grid.ofRows
private theorem box12112_13_gram351_right_eq : splitChild? row12112Orientation.signs box12112_13_gram351_run0 0 0 2 8 (-90268420643306) true = box12112_13_gram351_right := by decide +kernel

private def box12112_13_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram351_left.bind (run row12112Orientation.signs 6 0x829686328296927172838632))).map Grid.toRows)
private def box12112_13_gram352_run0 : Option (Grid 12) := box12112_13_gram352_run0Rows.map Grid.ofRows
private theorem box12112_13_gram352_run0_eq : (box12112_13_gram351_left.bind (run row12112Orientation.signs 6 0x829686328296927172838632)) = box12112_13_gram352_run0 := by decide +kernel

private theorem box12112_13_gram352_run : box12112_13_gram351_left.bind (run row12112Orientation.signs 6 0x829686328296927172838632) = box12112_13_gram352_run0 :=
  box12112_13_gram352_run0_eq

def box12112_13_gram352 : Tree 12 := .close 6 0x829686328296927172838632
private theorem box12112_13_gram352_checked : box12112_13_gram352.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram351_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram352_run (by decide +kernel)

private def box12112_13_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram351_right.bind (run row12112Orientation.signs 13 0x86909071b1658673763270329271902172837183918281328032))).map Grid.toRows)
private def box12112_13_gram353_run0 : Option (Grid 12) := box12112_13_gram353_run0Rows.map Grid.ofRows
private theorem box12112_13_gram353_run0_eq : (box12112_13_gram351_right.bind (run row12112Orientation.signs 13 0x86909071b1658673763270329271902172837183918281328032)) = box12112_13_gram353_run0 := by decide +kernel

private theorem box12112_13_gram353_run : box12112_13_gram351_right.bind (run row12112Orientation.signs 13 0x86909071b1658673763270329271902172837183918281328032) = box12112_13_gram353_run0 :=
  box12112_13_gram353_run0_eq

private def box12112_13_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram353_run0 0 0 3 6 (-21206322965916) false).map Grid.toRows)
private def box12112_13_gram353_left : Option (Grid 12) := box12112_13_gram353_leftRows.map Grid.ofRows
private theorem box12112_13_gram353_left_eq : splitChild? row12112Orientation.signs box12112_13_gram353_run0 0 0 3 6 (-21206322965916) false = box12112_13_gram353_left := by decide +kernel

private def box12112_13_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram353_run0 0 0 3 6 (-21206322965916) true).map Grid.toRows)
private def box12112_13_gram353_right : Option (Grid 12) := box12112_13_gram353_rightRows.map Grid.ofRows
private theorem box12112_13_gram353_right_eq : splitChild? row12112Orientation.signs box12112_13_gram353_run0 0 0 3 6 (-21206322965916) true = box12112_13_gram353_right := by decide +kernel

private def box12112_13_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram353_left.bind (run row12112Orientation.signs 26 0x63106194648080638491869091829062928686909063806393628690928680639271907186909063918293629286806386326032))).map Grid.toRows)
private def box12112_13_gram354_run0 : Option (Grid 12) := box12112_13_gram354_run0Rows.map Grid.ofRows
private theorem box12112_13_gram354_run0_eq : (box12112_13_gram353_left.bind (run row12112Orientation.signs 26 0x63106194648080638491869091829062928686909063806393628690928680639271907186909063918293629286806386326032)) = box12112_13_gram354_run0 := by decide +kernel

private theorem box12112_13_gram354_run : box12112_13_gram353_left.bind (run row12112Orientation.signs 26 0x63106194648080638491869091829062928686909063806393628690928680639271907186909063918293629286806386326032) = box12112_13_gram354_run0 :=
  box12112_13_gram354_run0_eq

def box12112_13_gram354 : Tree 12 := .close 26 0x63106194648080638491869091829062928686909063806393628690928680639271907186909063918293629286806386326032
private theorem box12112_13_gram354_checked : box12112_13_gram354.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram353_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram354_run (by decide +kernel)

private def box12112_13_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram353_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b37676838632653261326032))).map Grid.toRows)
private def box12112_13_gram355_run0 : Option (Grid 12) := box12112_13_gram355_run0Rows.map Grid.ofRows
private theorem box12112_13_gram355_run0_eq : (box12112_13_gram353_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b37676838632653261326032)) = box12112_13_gram355_run0 := by decide +kernel

private theorem box12112_13_gram355_run : box12112_13_gram353_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b37676838632653261326032) = box12112_13_gram355_run0 :=
  box12112_13_gram355_run0_eq

private def box12112_13_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram355_run0 0 0 2 8 (-78657869258932) false).map Grid.toRows)
private def box12112_13_gram355_left : Option (Grid 12) := box12112_13_gram355_leftRows.map Grid.ofRows
private theorem box12112_13_gram355_left_eq : splitChild? row12112Orientation.signs box12112_13_gram355_run0 0 0 2 8 (-78657869258932) false = box12112_13_gram355_left := by decide +kernel

private def box12112_13_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram355_run0 0 0 2 8 (-78657869258932) true).map Grid.toRows)
private def box12112_13_gram355_right : Option (Grid 12) := box12112_13_gram355_rightRows.map Grid.ofRows
private theorem box12112_13_gram355_right_eq : splitChild? row12112Orientation.signs box12112_13_gram355_run0 0 0 2 8 (-78657869258932) true = box12112_13_gram355_right := by decide +kernel

private def box12112_13_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram355_left.bind (run row12112Orientation.signs 19 0x8491846186906480619890868063869291829082907292719071928672837183918286328132))).map Grid.toRows)
private def box12112_13_gram356_run0 : Option (Grid 12) := box12112_13_gram356_run0Rows.map Grid.ofRows
private theorem box12112_13_gram356_run0_eq : (box12112_13_gram355_left.bind (run row12112Orientation.signs 19 0x8491846186906480619890868063869291829082907292719071928672837183918286328132)) = box12112_13_gram356_run0 := by decide +kernel

private theorem box12112_13_gram356_run : box12112_13_gram355_left.bind (run row12112Orientation.signs 19 0x8491846186906480619890868063869291829082907292719071928672837183918286328132) = box12112_13_gram356_run0 :=
  box12112_13_gram356_run0_eq

def box12112_13_gram356 : Tree 12 := .close 19 0x8491846186906480619890868063869291829082907292719071928672837183918286328132
private theorem box12112_13_gram356_checked : box12112_13_gram356.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram355_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram356_run (by decide +kernel)

private def box12112_13_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram355_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b2639182b372928672837183b263658253825182b37286328132))).map Grid.toRows)
private def box12112_13_gram357_run0 : Option (Grid 12) := box12112_13_gram357_run0Rows.map Grid.ofRows
private theorem box12112_13_gram357_run0_eq : (box12112_13_gram355_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b2639182b372928672837183b263658253825182b37286328132)) = box12112_13_gram357_run0 := by decide +kernel

private theorem box12112_13_gram357_run : box12112_13_gram355_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b2639182b372928672837183b263658253825182b37286328132) = box12112_13_gram357_run0 :=
  box12112_13_gram357_run0_eq

def box12112_13_gram357 : Tree 12 := .close 17 0x21b7b1a5a194b563b2639182b372928672837183b263658253825182b37286328132
private theorem box12112_13_gram357_checked : box12112_13_gram357.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram355_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram357_run (by decide +kernel)

def box12112_13_gram355 : Tree 12 := .split 15 0xb263b372b263b372b263b372b263b372b263b37676838632653261326032 2 8 (-78657869258932) box12112_13_gram356 box12112_13_gram357
private theorem box12112_13_gram355_checked : box12112_13_gram355.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram353_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram355_run box12112_13_gram355_left_eq box12112_13_gram355_right_eq box12112_13_gram356_checked box12112_13_gram357_checked

def box12112_13_gram353 : Tree 12 := .split 13 0x86909071b1658673763270329271902172837183918281328032 3 6 (-21206322965916) box12112_13_gram354 box12112_13_gram355
private theorem box12112_13_gram353_checked : box12112_13_gram353.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram351_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram353_run box12112_13_gram353_left_eq box12112_13_gram353_right_eq box12112_13_gram354_checked box12112_13_gram355_checked

def box12112_13_gram351 : Tree 12 := .split 6 0x918372639362906260326130 2 8 (-90268420643306) box12112_13_gram352 box12112_13_gram353
private theorem box12112_13_gram351_checked : box12112_13_gram351.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram350_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram351_run box12112_13_gram351_left_eq box12112_13_gram351_right_eq box12112_13_gram352_checked box12112_13_gram353_checked

private def box12112_13_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram350_right.bind (run row12112Orientation.signs 2 0xb1626130))).map Grid.toRows)
private def box12112_13_gram358_run0 : Option (Grid 12) := box12112_13_gram358_run0Rows.map Grid.ofRows
private theorem box12112_13_gram358_run0_eq : (box12112_13_gram350_right.bind (run row12112Orientation.signs 2 0xb1626130)) = box12112_13_gram358_run0 := by decide +kernel

private theorem box12112_13_gram358_run : box12112_13_gram350_right.bind (run row12112Orientation.signs 2 0xb1626130) = box12112_13_gram358_run0 :=
  box12112_13_gram358_run0_eq

private def box12112_13_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram358_run0 0 0 2 8 (-90268420643306) false).map Grid.toRows)
private def box12112_13_gram358_left : Option (Grid 12) := box12112_13_gram358_leftRows.map Grid.ofRows
private theorem box12112_13_gram358_left_eq : splitChild? row12112Orientation.signs box12112_13_gram358_run0 0 0 2 8 (-90268420643306) false = box12112_13_gram358_left := by decide +kernel

private def box12112_13_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram358_run0 0 0 2 8 (-90268420643306) true).map Grid.toRows)
private def box12112_13_gram358_right : Option (Grid 12) := box12112_13_gram358_rightRows.map Grid.ofRows
private theorem box12112_13_gram358_right_eq : splitChild? row12112Orientation.signs box12112_13_gram358_run0 0 0 2 8 (-90268420643306) true = box12112_13_gram358_right := by decide +kernel

private def box12112_13_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram358_left.bind (run row12112Orientation.signs 5 0x90219271728386328132))).map Grid.toRows)
private def box12112_13_gram359_run0 : Option (Grid 12) := box12112_13_gram359_run0Rows.map Grid.ofRows
private theorem box12112_13_gram359_run0_eq : (box12112_13_gram358_left.bind (run row12112Orientation.signs 5 0x90219271728386328132)) = box12112_13_gram359_run0 := by decide +kernel

private theorem box12112_13_gram359_run : box12112_13_gram358_left.bind (run row12112Orientation.signs 5 0x90219271728386328132) = box12112_13_gram359_run0 :=
  box12112_13_gram359_run0_eq

private def box12112_13_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram359_run0 0 0 3 6 (2728573483470) false).map Grid.toRows)
private def box12112_13_gram359_left : Option (Grid 12) := box12112_13_gram359_leftRows.map Grid.ofRows
private theorem box12112_13_gram359_left_eq : splitChild? row12112Orientation.signs box12112_13_gram359_run0 0 0 3 6 (2728573483470) false = box12112_13_gram359_left := by decide +kernel

private def box12112_13_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram359_run0 0 0 3 6 (2728573483470) true).map Grid.toRows)
private def box12112_13_gram359_right : Option (Grid 12) := box12112_13_gram359_rightRows.map Grid.ofRows
private theorem box12112_13_gram359_right_eq : splitChild? row12112Orientation.signs box12112_13_gram359_run0 0 0 3 6 (2728573483470) true = box12112_13_gram359_right := by decide +kernel

private def box12112_13_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram359_left.bind (run row12112Orientation.signs 32 0x864186908490648081306130619860988096908691838163908293628491907190318690928691838163906380637063936286909286806386909271907176839183867372639063706393628632763261326032))).map Grid.toRows)
private def box12112_13_gram360_run0 : Option (Grid 12) := box12112_13_gram360_run0Rows.map Grid.ofRows
private theorem box12112_13_gram360_run0_eq : (box12112_13_gram359_left.bind (run row12112Orientation.signs 32 0x864186908490648081306130619860988096908691838163908293628491907190318690928691838163906380637063936286909286806386909271907176839183867372639063706393628632763261326032)) = box12112_13_gram360_run0 := by decide +kernel

private def box12112_13_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram360_run0.bind (run row12112Orientation.signs 10 0x8641869084906480813061306198609880969086))).map Grid.toRows)
private def box12112_13_gram360_run32 : Option (Grid 12) := box12112_13_gram360_run32Rows.map Grid.ofRows
private theorem box12112_13_gram360_run32_eq : (box12112_13_gram360_run0.bind (run row12112Orientation.signs 10 0x8641869084906480813061306198609880969086)) = box12112_13_gram360_run32 := by decide +kernel

private theorem box12112_13_gram360_run : box12112_13_gram359_left.bind (run row12112Orientation.signs 42 0x864186908490648081306130619860988096908691838163908293628491907190318690928691838163906380637063936286909286806386909271907176839183867372639063706393628632763261326032) = box12112_13_gram360_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x864186908490648081306130619860988096908691838163908293628491907190318690928691838163906380637063936286909286806386909271907176839183867372639063706393628632763261326032 box12112_13_gram360_run0_eq (box12112_13_gram360_run32_eq)

def box12112_13_gram360 : Tree 12 := .close 42 0x864186908490648081306130619860988096908691838163908293628491907190318690928691838163906380637063936286909286806386909271907176839183867372639063706393628632763261326032
private theorem box12112_13_gram360_checked : box12112_13_gram360.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram359_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram360_run (by decide +kernel)

private def box12112_13_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram359_right.bind (run row12112Orientation.signs 32 0xb263726390638063b37293629271907186907683b263b372713290718690b263726390638063b3729362713292717683b26372638690768380638690b3767683806386908063869090719063706376839183867393626032))).map Grid.toRows)
private def box12112_13_gram361_run0 : Option (Grid 12) := box12112_13_gram361_run0Rows.map Grid.ofRows
private theorem box12112_13_gram361_run0_eq : (box12112_13_gram359_right.bind (run row12112Orientation.signs 32 0xb263726390638063b37293629271907186907683b263b372713290718690b263726390638063b3729362713292717683b26372638690768380638690b3767683806386908063869090719063706376839183867393626032)) = box12112_13_gram361_run0 := by decide +kernel

private def box12112_13_gram361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram361_run0.bind (run row12112Orientation.signs 12 0xb263726390638063b37293629271907186907683b263b372))).map Grid.toRows)
private def box12112_13_gram361_run32 : Option (Grid 12) := box12112_13_gram361_run32Rows.map Grid.ofRows
private theorem box12112_13_gram361_run32_eq : (box12112_13_gram361_run0.bind (run row12112Orientation.signs 12 0xb263726390638063b37293629271907186907683b263b372)) = box12112_13_gram361_run32 := by decide +kernel

private theorem box12112_13_gram361_run : box12112_13_gram359_right.bind (run row12112Orientation.signs 44 0xb263726390638063b37293629271907186907683b263b372713290718690b263726390638063b3729362713292717683b26372638690768380638690b3767683806386908063869090719063706376839183867393626032) = box12112_13_gram361_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb263726390638063b37293629271907186907683b263b372713290718690b263726390638063b3729362713292717683b26372638690768380638690b3767683806386908063869090719063706376839183867393626032 box12112_13_gram361_run0_eq (box12112_13_gram361_run32_eq)

private def box12112_13_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram361_run32 0 0 2 8 (-101878972027680) false).map Grid.toRows)
private def box12112_13_gram361_left : Option (Grid 12) := box12112_13_gram361_leftRows.map Grid.ofRows
private theorem box12112_13_gram361_left_eq : splitChild? row12112Orientation.signs box12112_13_gram361_run32 0 0 2 8 (-101878972027680) false = box12112_13_gram361_left := by decide +kernel

private def box12112_13_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram361_run32 0 0 2 8 (-101878972027680) true).map Grid.toRows)
private def box12112_13_gram361_right : Option (Grid 12) := box12112_13_gram361_rightRows.map Grid.ofRows
private theorem box12112_13_gram361_right_eq : splitChild? row12112Orientation.signs box12112_13_gram361_run32 0 0 2 8 (-101878972027680) true = box12112_13_gram361_right := by decide +kernel

private def box12112_13_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram361_left.bind (run row12112Orientation.signs 7 0x9862863292718296928672838632))).map Grid.toRows)
private def box12112_13_gram362_run0 : Option (Grid 12) := box12112_13_gram362_run0Rows.map Grid.ofRows
private theorem box12112_13_gram362_run0_eq : (box12112_13_gram361_left.bind (run row12112Orientation.signs 7 0x9862863292718296928672838632)) = box12112_13_gram362_run0 := by decide +kernel

private theorem box12112_13_gram362_run : box12112_13_gram361_left.bind (run row12112Orientation.signs 7 0x9862863292718296928672838632) = box12112_13_gram362_run0 :=
  box12112_13_gram362_run0_eq

def box12112_13_gram362 : Tree 12 := .close 7 0x9862863292718296928672838632
private theorem box12112_13_gram362_checked : box12112_13_gram362.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram361_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram362_run (by decide +kernel)

private def box12112_13_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram361_right.bind (run row12112Orientation.signs 32 0x21b7b1a5a194b563b263a9826582b372a2b19271a251a821b3218690b1a59065a1949183b563b2638063a9829582658293825082b372b1729562936292719071a2518690928691837183b2639063806393825182b372936281329271907186909286a19491838173b26390638063b37293627132703290718690928672839183b263906380639382b372813271328690))).map Grid.toRows)
private def box12112_13_gram363_run0 : Option (Grid 12) := box12112_13_gram363_run0Rows.map Grid.ofRows
private theorem box12112_13_gram363_run0_eq : (box12112_13_gram361_right.bind (run row12112Orientation.signs 32 0x21b7b1a5a194b563b263a9826582b372a2b19271a251a821b3218690b1a59065a1949183b563b2638063a9829582658293825082b372b1729562936292719071a2518690928691837183b2639063806393825182b372936281329271907186909286a19491838173b26390638063b37293627132703290718690928672839183b263906380639382b372813271328690)) = box12112_13_gram363_run0 := by decide +kernel

private def box12112_13_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram363_run0.bind (run row12112Orientation.signs 32 0x21b7b1a5a194b563b263a9826582b372a2b19271a251a821b3218690b1a59065a1949183b563b2638063a9829582658293825082b372b1729562936292719071a2518690928691837183b26390638063))).map Grid.toRows)
private def box12112_13_gram363_run32 : Option (Grid 12) := box12112_13_gram363_run32Rows.map Grid.ofRows
private theorem box12112_13_gram363_run32_eq : (box12112_13_gram363_run0.bind (run row12112Orientation.signs 32 0x21b7b1a5a194b563b263a9826582b372a2b19271a251a821b3218690b1a59065a1949183b563b2638063a9829582658293825082b372b1729562936292719071a2518690928691837183b26390638063)) = box12112_13_gram363_run32 := by decide +kernel

private def box12112_13_gram363_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram363_run32.bind (run row12112Orientation.signs 8 0x21b7b1a5a194b563b263a9826582b372))).map Grid.toRows)
private def box12112_13_gram363_run64 : Option (Grid 12) := box12112_13_gram363_run64Rows.map Grid.ofRows
private theorem box12112_13_gram363_run64_eq : (box12112_13_gram363_run32.bind (run row12112Orientation.signs 8 0x21b7b1a5a194b563b263a9826582b372)) = box12112_13_gram363_run64 := by decide +kernel

private theorem box12112_13_gram363_run : box12112_13_gram361_right.bind (run row12112Orientation.signs 72 0x21b7b1a5a194b563b263a9826582b372a2b19271a251a821b3218690b1a59065a1949183b563b2638063a9829582658293825082b372b1729562936292719071a2518690928691837183b2639063806393825182b372936281329271907186909286a19491838173b26390638063b37293627132703290718690928672839183b263906380639382b372813271328690) = box12112_13_gram363_run64 :=
  run_from_eq row12112Orientation.signs 32 40 0x21b7b1a5a194b563b263a9826582b372a2b19271a251a821b3218690b1a59065a1949183b563b2638063a9829582658293825082b372b1729562936292719071a2518690928691837183b2639063806393825182b372936281329271907186909286a19491838173b26390638063b37293627132703290718690928672839183b263906380639382b372813271328690 box12112_13_gram363_run0_eq (run_from_eq row12112Orientation.signs 32 8 0x21b7b1a5a194b563b263a9826582b372a2b19271a251a821b3218690b1a59065a1949183b563b2638063a9829582658293825082b372b1729562936292719071a2518690928691837183b26390638063 box12112_13_gram363_run32_eq (box12112_13_gram363_run64_eq))

def box12112_13_gram363 : Tree 12 := .close 72 0x21b7b1a5a194b563b263a9826582b372a2b19271a251a821b3218690b1a59065a1949183b563b2638063a9829582658293825082b372b1729562936292719071a2518690928691837183b2639063806393825182b372936281329271907186909286a19491838173b26390638063b37293627132703290718690928672839183b263906380639382b372813271328690
private theorem box12112_13_gram363_checked : box12112_13_gram363.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram361_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram363_run (by decide +kernel)

def box12112_13_gram361 : Tree 12 := .split 44 0xb263726390638063b37293629271907186907683b263b372713290718690b263726390638063b3729362713292717683b26372638690768380638690b3767683806386908063869090719063706376839183867393626032 2 8 (-101878972027680) box12112_13_gram362 box12112_13_gram363
private theorem box12112_13_gram361_checked : box12112_13_gram361.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram359_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram361_run box12112_13_gram361_left_eq box12112_13_gram361_right_eq box12112_13_gram362_checked box12112_13_gram363_checked

def box12112_13_gram359 : Tree 12 := .split 5 0x90219271728386328132 3 6 (2728573483470) box12112_13_gram360 box12112_13_gram361
private theorem box12112_13_gram359_checked : box12112_13_gram359.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram358_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram359_run box12112_13_gram359_left_eq box12112_13_gram359_right_eq box12112_13_gram360_checked box12112_13_gram361_checked

private def box12112_13_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram358_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b2767683863286737632728372818132))).map Grid.toRows)
private def box12112_13_gram364_run0 : Option (Grid 12) := box12112_13_gram364_run0Rows.map Grid.ofRows
private theorem box12112_13_gram364_run0_eq : (box12112_13_gram358_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b2767683863286737632728372818132)) = box12112_13_gram364_run0 := by decide +kernel

private theorem box12112_13_gram364_run : box12112_13_gram358_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b2767683863286737632728372818132) = box12112_13_gram364_run0 :=
  box12112_13_gram364_run0_eq

private def box12112_13_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram364_run0 0 0 3 6 (2728573483470) false).map Grid.toRows)
private def box12112_13_gram364_left : Option (Grid 12) := box12112_13_gram364_leftRows.map Grid.ofRows
private theorem box12112_13_gram364_left_eq : splitChild? row12112Orientation.signs box12112_13_gram364_run0 0 0 3 6 (2728573483470) false = box12112_13_gram364_left := by decide +kernel

private def box12112_13_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram364_run0 0 0 3 6 (2728573483470) true).map Grid.toRows)
private def box12112_13_gram364_right : Option (Grid 12) := box12112_13_gram364_rightRows.map Grid.ofRows
private theorem box12112_13_gram364_right_eq : splitChild? row12112Orientation.signs box12112_13_gram364_run0 0 0 3 6 (2728573483470) true = box12112_13_gram364_right := by decide +kernel

private def box12112_13_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram364_left.bind (run row12112Orientation.signs 5 0xb873b263b372b263b372))).map Grid.toRows)
private def box12112_13_gram365_run0 : Option (Grid 12) := box12112_13_gram365_run0Rows.map Grid.ofRows
private theorem box12112_13_gram365_run0_eq : (box12112_13_gram364_left.bind (run row12112Orientation.signs 5 0xb873b263b372b263b372)) = box12112_13_gram365_run0 := by decide +kernel

private theorem box12112_13_gram365_run : box12112_13_gram364_left.bind (run row12112Orientation.signs 5 0xb873b263b372b263b372) = box12112_13_gram365_run0 :=
  box12112_13_gram365_run0_eq

private def box12112_13_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram365_run0 0 0 2 8 (-78657869258932) false).map Grid.toRows)
private def box12112_13_gram365_left : Option (Grid 12) := box12112_13_gram365_leftRows.map Grid.ofRows
private theorem box12112_13_gram365_left_eq : splitChild? row12112Orientation.signs box12112_13_gram365_run0 0 0 2 8 (-78657869258932) false = box12112_13_gram365_left := by decide +kernel

private def box12112_13_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram365_run0 0 0 2 8 (-78657869258932) true).map Grid.toRows)
private def box12112_13_gram365_right : Option (Grid 12) := box12112_13_gram365_rightRows.map Grid.ofRows
private theorem box12112_13_gram365_right_eq : splitChild? row12112Orientation.signs box12112_13_gram365_run0 0 0 2 8 (-78657869258932) true = box12112_13_gram365_right := by decide +kernel

private def box12112_13_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram365_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563b2639182b37292867283718365825382518286328132))).map Grid.toRows)
private def box12112_13_gram366_run0 : Option (Grid 12) := box12112_13_gram366_run0Rows.map Grid.ofRows
private theorem box12112_13_gram366_run0_eq : (box12112_13_gram365_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563b2639182b37292867283718365825382518286328132)) = box12112_13_gram366_run0 := by decide +kernel

private theorem box12112_13_gram366_run : box12112_13_gram365_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563b2639182b37292867283718365825382518286328132) = box12112_13_gram366_run0 :=
  box12112_13_gram366_run0_eq

def box12112_13_gram366 : Tree 12 := .close 15 0x21b7b1a5a194b563b2639182b37292867283718365825382518286328132
private theorem box12112_13_gram366_checked : box12112_13_gram366.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram365_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram366_run (by decide +kernel)

private def box12112_13_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram365_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a194b563b2639182b38792867183b8636582518286328132))).map Grid.toRows)
private def box12112_13_gram367_run0 : Option (Grid 12) := box12112_13_gram367_run0Rows.map Grid.ofRows
private theorem box12112_13_gram367_run0_eq : (box12112_13_gram365_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a194b563b2639182b38792867183b8636582518286328132)) = box12112_13_gram367_run0 := by decide +kernel

private theorem box12112_13_gram367_run : box12112_13_gram365_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a194b563b2639182b38792867183b8636582518286328132) = box12112_13_gram367_run0 :=
  box12112_13_gram367_run0_eq

def box12112_13_gram367 : Tree 12 := .close 14 0x21b7b1a5a194b563b2639182b38792867183b8636582518286328132
private theorem box12112_13_gram367_checked : box12112_13_gram367.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram365_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram367_run (by decide +kernel)

def box12112_13_gram365 : Tree 12 := .split 5 0xb873b263b372b263b372 2 8 (-78657869258932) box12112_13_gram366 box12112_13_gram367
private theorem box12112_13_gram365_checked : box12112_13_gram365.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram364_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram365_run box12112_13_gram365_left_eq box12112_13_gram365_right_eq box12112_13_gram366_checked box12112_13_gram367_checked

private def box12112_13_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram364_right.bind (run row12112Orientation.signs 32 0xb387b873b863b387a3b676b3b873b863b2637263b387b873b863b38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37286326132))).map Grid.toRows)
private def box12112_13_gram368_run0 : Option (Grid 12) := box12112_13_gram368_run0Rows.map Grid.ofRows
private theorem box12112_13_gram368_run0_eq : (box12112_13_gram364_right.bind (run row12112Orientation.signs 32 0xb387b873b863b387a3b676b3b873b863b2637263b387b873b863b38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37286326132)) = box12112_13_gram368_run0 := by decide +kernel

private def box12112_13_gram368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram368_run0.bind (run row12112Orientation.signs 6 0xb387b873b863b387a3b676b3))).map Grid.toRows)
private def box12112_13_gram368_run32 : Option (Grid 12) := box12112_13_gram368_run32Rows.map Grid.ofRows
private theorem box12112_13_gram368_run32_eq : (box12112_13_gram368_run0.bind (run row12112Orientation.signs 6 0xb387b873b863b387a3b676b3)) = box12112_13_gram368_run32 := by decide +kernel

private theorem box12112_13_gram368_run : box12112_13_gram364_right.bind (run row12112Orientation.signs 38 0xb387b873b863b387a3b676b3b873b863b2637263b387b873b863b38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37286326132) = box12112_13_gram368_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb387b873b863b387a3b676b3b873b863b2637263b387b873b863b38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37286326132 box12112_13_gram368_run0_eq (box12112_13_gram368_run32_eq)

private def box12112_13_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram368_run32 0 0 2 8 (-78657869258932) false).map Grid.toRows)
private def box12112_13_gram368_left : Option (Grid 12) := box12112_13_gram368_leftRows.map Grid.ofRows
private theorem box12112_13_gram368_left_eq : splitChild? row12112Orientation.signs box12112_13_gram368_run32 0 0 2 8 (-78657869258932) false = box12112_13_gram368_left := by decide +kernel

private def box12112_13_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram368_run32 0 0 2 8 (-78657869258932) true).map Grid.toRows)
private def box12112_13_gram368_right : Option (Grid 12) := box12112_13_gram368_rightRows.map Grid.ofRows
private theorem box12112_13_gram368_right_eq : splitChild? row12112Orientation.signs box12112_13_gram368_run32 0 0 2 8 (-78657869258932) true = box12112_13_gram368_right := by decide +kernel

private def box12112_13_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram368_left.bind (run row12112Orientation.signs 10 0x21b7b1a5a1947183b56365825382918251828132))).map Grid.toRows)
private def box12112_13_gram369_run0 : Option (Grid 12) := box12112_13_gram369_run0Rows.map Grid.ofRows
private theorem box12112_13_gram369_run0_eq : (box12112_13_gram368_left.bind (run row12112Orientation.signs 10 0x21b7b1a5a1947183b56365825382918251828132)) = box12112_13_gram369_run0 := by decide +kernel

private theorem box12112_13_gram369_run : box12112_13_gram368_left.bind (run row12112Orientation.signs 10 0x21b7b1a5a1947183b56365825382918251828132) = box12112_13_gram369_run0 :=
  box12112_13_gram369_run0_eq

def box12112_13_gram369 : Tree 12 := .close 10 0x21b7b1a5a1947183b56365825382918251828132
private theorem box12112_13_gram369_checked : box12112_13_gram369.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram368_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram369_run (by decide +kernel)

private def box12112_13_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram368_right.bind (run row12112Orientation.signs 29 0x8152814242b1b27184614251648051ba5496a186a8b5b1a54285a19472837183b56372638063a653958265825382918251828632b13281329271))).map Grid.toRows)
private def box12112_13_gram370_run0 : Option (Grid 12) := box12112_13_gram370_run0Rows.map Grid.ofRows
private theorem box12112_13_gram370_run0_eq : (box12112_13_gram368_right.bind (run row12112Orientation.signs 29 0x8152814242b1b27184614251648051ba5496a186a8b5b1a54285a19472837183b56372638063a653958265825382918251828632b13281329271)) = box12112_13_gram370_run0 := by decide +kernel

private theorem box12112_13_gram370_run : box12112_13_gram368_right.bind (run row12112Orientation.signs 29 0x8152814242b1b27184614251648051ba5496a186a8b5b1a54285a19472837183b56372638063a653958265825382918251828632b13281329271) = box12112_13_gram370_run0 :=
  box12112_13_gram370_run0_eq

def box12112_13_gram370 : Tree 12 := .close 29 0x8152814242b1b27184614251648051ba5496a186a8b5b1a54285a19472837183b56372638063a653958265825382918251828632b13281329271
private theorem box12112_13_gram370_checked : box12112_13_gram370.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram368_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram370_run (by decide +kernel)

def box12112_13_gram368 : Tree 12 := .split 38 0xb387b873b863b387a3b676b3b873b863b2637263b387b873b863b38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37286326132 2 8 (-78657869258932) box12112_13_gram369 box12112_13_gram370
private theorem box12112_13_gram368_checked : box12112_13_gram368.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram364_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram368_run box12112_13_gram368_left_eq box12112_13_gram368_right_eq box12112_13_gram369_checked box12112_13_gram370_checked

def box12112_13_gram364 : Tree 12 := .split 12 0xb263b372b263b372b2767683863286737632728372818132 3 6 (2728573483470) box12112_13_gram365 box12112_13_gram368
private theorem box12112_13_gram364_checked : box12112_13_gram364.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram358_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram364_run box12112_13_gram364_left_eq box12112_13_gram364_right_eq box12112_13_gram365_checked box12112_13_gram368_checked

def box12112_13_gram358 : Tree 12 := .split 2 0xb1626130 2 8 (-90268420643306) box12112_13_gram359 box12112_13_gram364
private theorem box12112_13_gram358_checked : box12112_13_gram358.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram350_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram358_run box12112_13_gram358_left_eq box12112_13_gram358_right_eq box12112_13_gram359_checked box12112_13_gram364_checked

def box12112_13_gram350 : Tree 12 := .split 3 0x927172838132 3 6 (-9238874741223) box12112_13_gram351 box12112_13_gram358
private theorem box12112_13_gram350_checked : box12112_13_gram350.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram349_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram350_run box12112_13_gram350_left_eq box12112_13_gram350_right_eq box12112_13_gram351_checked box12112_13_gram358_checked

private def box12112_13_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram349_right.bind (run row12112Orientation.signs 11 0x43204398428593629271842192864285728386528132))).map Grid.toRows)
private def box12112_13_gram371_run0 : Option (Grid 12) := box12112_13_gram371_run0Rows.map Grid.ofRows
private theorem box12112_13_gram371_run0_eq : (box12112_13_gram349_right.bind (run row12112Orientation.signs 11 0x43204398428593629271842192864285728386528132)) = box12112_13_gram371_run0 := by decide +kernel

private theorem box12112_13_gram371_run : box12112_13_gram349_right.bind (run row12112Orientation.signs 11 0x43204398428593629271842192864285728386528132) = box12112_13_gram371_run0 :=
  box12112_13_gram371_run0_eq

def box12112_13_gram371 : Tree 12 := .close 11 0x43204398428593629271842192864285728386528132
private theorem box12112_13_gram371_checked : box12112_13_gram371.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram349_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram371_run (by decide +kernel)

def box12112_13_gram349 : Tree 12 := .split 5 0x51325120506365326032 2 8 (-67047317874558) box12112_13_gram350 box12112_13_gram371
private theorem box12112_13_gram349_checked : box12112_13_gram349.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram339_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram349_run box12112_13_gram349_left_eq box12112_13_gram349_right_eq box12112_13_gram350_checked box12112_13_gram371_checked

def box12112_13_gram339 : Tree 12 := .split 13 0x3210213042103210213032102130321021303210213032102130 3 6 (-33173771190608) box12112_13_gram340 box12112_13_gram349
theorem box12112_13_gram339_checked : box12112_13_gram339.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram243_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram339_run box12112_13_gram339_left_eq box12112_13_gram339_right_eq box12112_13_gram340_checked box12112_13_gram349_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

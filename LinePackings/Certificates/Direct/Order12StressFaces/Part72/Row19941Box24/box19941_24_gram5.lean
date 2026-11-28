module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

/-! # Gram checks for row 19941 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_24_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram4_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_24_gram5_run0 : Option (Grid 12) := box19941_24_gram5_run0Rows.map Grid.ofRows
private theorem box19941_24_gram5_run0_eq : (box19941_24_gram4_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_24_gram5_run0 := by decide +kernel

private theorem box19941_24_gram5_run : box19941_24_gram4_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_24_gram5_run0 :=
  box19941_24_gram5_run0_eq

private def box19941_24_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram5_run0 0 0 4 11 (72042579107136) false).map Grid.toRows)
private def box19941_24_gram5_left : Option (Grid 12) := box19941_24_gram5_leftRows.map Grid.ofRows
private theorem box19941_24_gram5_left_eq : splitChild? row19941Orientation.signs box19941_24_gram5_run0 0 0 4 11 (72042579107136) false = box19941_24_gram5_left := by decide +kernel

private def box19941_24_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram5_run0 0 0 4 11 (72042579107136) true).map Grid.toRows)
private def box19941_24_gram5_right : Option (Grid 12) := box19941_24_gram5_rightRows.map Grid.ofRows
private theorem box19941_24_gram5_right_eq : splitChild? row19941Orientation.signs box19941_24_gram5_run0 0 0 4 11 (72042579107136) true = box19941_24_gram5_right := by decide +kernel

private def box19941_24_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram5_left.bind (run row19941Orientation.signs 5 0x43b1b341215353b143b1))).map Grid.toRows)
private def box19941_24_gram6_run0 : Option (Grid 12) := box19941_24_gram6_run0Rows.map Grid.ofRows
private theorem box19941_24_gram6_run0_eq : (box19941_24_gram5_left.bind (run row19941Orientation.signs 5 0x43b1b341215353b143b1)) = box19941_24_gram6_run0 := by decide +kernel

private theorem box19941_24_gram6_run : box19941_24_gram5_left.bind (run row19941Orientation.signs 5 0x43b1b341215353b143b1) = box19941_24_gram6_run0 :=
  box19941_24_gram6_run0_eq

private def box19941_24_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram6_run0 0 0 4 11 (49315370295797) false).map Grid.toRows)
private def box19941_24_gram6_left : Option (Grid 12) := box19941_24_gram6_leftRows.map Grid.ofRows
private theorem box19941_24_gram6_left_eq : splitChild? row19941Orientation.signs box19941_24_gram6_run0 0 0 4 11 (49315370295797) false = box19941_24_gram6_left := by decide +kernel

private def box19941_24_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram6_run0 0 0 4 11 (49315370295797) true).map Grid.toRows)
private def box19941_24_gram6_right : Option (Grid 12) := box19941_24_gram6_rightRows.map Grid.ofRows
private theorem box19941_24_gram6_right_eq : splitChild? row19941Orientation.signs box19941_24_gram6_run0 0 0 4 11 (49315370295797) true = box19941_24_gram6_right := by decide +kernel

private def box19941_24_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram6_left.bind (run row19941Orientation.signs 32 0x53625321213032106375215353626532753121306320321021535362605265325021213063203210215353b121303210b183817321532130321087b381b32153b34121303210))).map Grid.toRows)
private def box19941_24_gram7_run0 : Option (Grid 12) := box19941_24_gram7_run0Rows.map Grid.ofRows
private theorem box19941_24_gram7_run0_eq : (box19941_24_gram6_left.bind (run row19941Orientation.signs 32 0x53625321213032106375215353626532753121306320321021535362605265325021213063203210215353b121303210b183817321532130321087b381b32153b34121303210)) = box19941_24_gram7_run0 := by decide +kernel

private def box19941_24_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram7_run0.bind (run row19941Orientation.signs 3 0x536253212130))).map Grid.toRows)
private def box19941_24_gram7_run32 : Option (Grid 12) := box19941_24_gram7_run32Rows.map Grid.ofRows
private theorem box19941_24_gram7_run32_eq : (box19941_24_gram7_run0.bind (run row19941Orientation.signs 3 0x536253212130)) = box19941_24_gram7_run32 := by decide +kernel

private theorem box19941_24_gram7_run : box19941_24_gram6_left.bind (run row19941Orientation.signs 35 0x53625321213032106375215353626532753121306320321021535362605265325021213063203210215353b121303210b183817321532130321087b381b32153b34121303210) = box19941_24_gram7_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x53625321213032106375215353626532753121306320321021535362605265325021213063203210215353b121303210b183817321532130321087b381b32153b34121303210 box19941_24_gram7_run0_eq (box19941_24_gram7_run32_eq)

def box19941_24_gram7 : Tree 12 := .close 35 0x53625321213032106375215353626532753121306320321021535362605265325021213063203210215353b121303210b183817321532130321087b381b32153b34121303210
private theorem box19941_24_gram7_checked : box19941_24_gram7.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram6_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram7_run (by decide +kernel)

private def box19941_24_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram6_right.bind (run row19941Orientation.signs 19 0x71b42153605253b150212130321074bab183817321532130321087b381b32153b34121303210))).map Grid.toRows)
private def box19941_24_gram8_run0 : Option (Grid 12) := box19941_24_gram8_run0Rows.map Grid.ofRows
private theorem box19941_24_gram8_run0_eq : (box19941_24_gram6_right.bind (run row19941Orientation.signs 19 0x71b42153605253b150212130321074bab183817321532130321087b381b32153b34121303210)) = box19941_24_gram8_run0 := by decide +kernel

private theorem box19941_24_gram8_run : box19941_24_gram6_right.bind (run row19941Orientation.signs 19 0x71b42153605253b150212130321074bab183817321532130321087b381b32153b34121303210) = box19941_24_gram8_run0 :=
  box19941_24_gram8_run0_eq

private def box19941_24_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram8_run0 0 0 1 11 (48397163330319) false).map Grid.toRows)
private def box19941_24_gram8_left : Option (Grid 12) := box19941_24_gram8_leftRows.map Grid.ofRows
private theorem box19941_24_gram8_left_eq : splitChild? row19941Orientation.signs box19941_24_gram8_run0 0 0 1 11 (48397163330319) false = box19941_24_gram8_left := by decide +kernel

private def box19941_24_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram8_run0 0 0 1 11 (48397163330319) true).map Grid.toRows)
private def box19941_24_gram8_right : Option (Grid 12) := box19941_24_gram8_rightRows.map Grid.ofRows
private theorem box19941_24_gram8_right_eq : splitChild? row19941Orientation.signs box19941_24_gram8_run0 0 0 1 11 (48397163330319) true = box19941_24_gram8_right := by decide +kernel

private def box19941_24_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram8_left.bind (run row19941Orientation.signs 13 0x215353622130321063752153653275b153b1b731213063203210))).map Grid.toRows)
private def box19941_24_gram9_run0 : Option (Grid 12) := box19941_24_gram9_run0Rows.map Grid.ofRows
private theorem box19941_24_gram9_run0_eq : (box19941_24_gram8_left.bind (run row19941Orientation.signs 13 0x215353622130321063752153653275b153b1b731213063203210)) = box19941_24_gram9_run0 := by decide +kernel

private theorem box19941_24_gram9_run : box19941_24_gram8_left.bind (run row19941Orientation.signs 13 0x215353622130321063752153653275b153b1b731213063203210) = box19941_24_gram9_run0 :=
  box19941_24_gram9_run0_eq

def box19941_24_gram9 : Tree 12 := .close 13 0x215353622130321063752153653275b153b1b731213063203210
private theorem box19941_24_gram9_checked : box19941_24_gram9.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram8_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram9_run (by decide +kernel)

private def box19941_24_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram8_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_24_gram10_run0 : Option (Grid 12) := box19941_24_gram10_run0Rows.map Grid.ofRows
private theorem box19941_24_gram10_run0_eq : (box19941_24_gram8_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_24_gram10_run0 := by decide +kernel

private theorem box19941_24_gram10_run : box19941_24_gram8_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_24_gram10_run0 :=
  box19941_24_gram10_run0_eq

def box19941_24_gram10 : Tree 12 := .close 1 0xb031
private theorem box19941_24_gram10_checked : box19941_24_gram10.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram8_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram10_run (by decide +kernel)

def box19941_24_gram8 : Tree 12 := .split 19 0x71b42153605253b150212130321074bab183817321532130321087b381b32153b34121303210 1 11 (48397163330319) box19941_24_gram9 box19941_24_gram10
private theorem box19941_24_gram8_checked : box19941_24_gram8.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram6_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram8_run box19941_24_gram8_left_eq box19941_24_gram8_right_eq box19941_24_gram9_checked box19941_24_gram10_checked

def box19941_24_gram6 : Tree 12 := .split 5 0x43b1b341215353b143b1 4 11 (49315370295797) box19941_24_gram7 box19941_24_gram8
private theorem box19941_24_gram6_checked : box19941_24_gram6.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram5_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram6_run box19941_24_gram6_left_eq box19941_24_gram6_right_eq box19941_24_gram7_checked box19941_24_gram8_checked

private def box19941_24_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram5_right.bind (run row19941Orientation.signs 9 0xb1a7a1b471b4b174b47174ba71baa1b474b1))).map Grid.toRows)
private def box19941_24_gram11_run0 : Option (Grid 12) := box19941_24_gram11_run0Rows.map Grid.ofRows
private theorem box19941_24_gram11_run0_eq : (box19941_24_gram5_right.bind (run row19941Orientation.signs 9 0xb1a7a1b471b4b174b47174ba71baa1b474b1)) = box19941_24_gram11_run0 := by decide +kernel

private theorem box19941_24_gram11_run : box19941_24_gram5_right.bind (run row19941Orientation.signs 9 0xb1a7a1b471b4b174b47174ba71baa1b474b1) = box19941_24_gram11_run0 :=
  box19941_24_gram11_run0_eq

def box19941_24_gram11 : Tree 12 := .close 9 0xb1a7a1b471b4b174b47174ba71baa1b474b1
private theorem box19941_24_gram11_checked : box19941_24_gram11.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram5_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram11_run (by decide +kernel)

def box19941_24_gram5 : Tree 12 := .split 1 0xb731 4 11 (72042579107136) box19941_24_gram6 box19941_24_gram11
theorem box19941_24_gram5_checked : box19941_24_gram5.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram4_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram5_run box19941_24_gram5_left_eq box19941_24_gram5_right_eq box19941_24_gram6_checked box19941_24_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29694Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29694Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29694 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29694_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29694Pattern row29694Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box29694_6_start : Option (Grid 12) := box29694_6_startRows.map Grid.ofRows
private theorem box29694_6_start_eq : (some (angleStart row29694Pattern row29694Cuts (208221114021707, 208590549928640))) = box29694_6_start := by decide +kernel

private def box29694_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_6_start.bind (run row29694Orientation.signs 8 0x2130321061b5b1958194213050a7a153))).map Grid.toRows)
private def box29694_6_gram0_run0 : Option (Grid 12) := box29694_6_gram0_run0Rows.map Grid.ofRows
private theorem box29694_6_gram0_run0_eq : (box29694_6_start.bind (run row29694Orientation.signs 8 0x2130321061b5b1958194213050a7a153)) = box29694_6_gram0_run0 := by decide +kernel

private theorem box29694_6_gram0_run : box29694_6_start.bind (run row29694Orientation.signs 8 0x2130321061b5b1958194213050a7a153) = box29694_6_gram0_run0 :=
  box29694_6_gram0_run0_eq

private def box29694_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_6_gram0_run0 0 0 1 2 (90789704607014) false).map Grid.toRows)
private def box29694_6_gram0_left : Option (Grid 12) := box29694_6_gram0_leftRows.map Grid.ofRows
private theorem box29694_6_gram0_left_eq : splitChild? row29694Orientation.signs box29694_6_gram0_run0 0 0 1 2 (90789704607014) false = box29694_6_gram0_left := by decide +kernel

private def box29694_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_6_gram0_run0 0 0 1 2 (90789704607014) true).map Grid.toRows)
private def box29694_6_gram0_right : Option (Grid 12) := box29694_6_gram0_rightRows.map Grid.ofRows
private theorem box29694_6_gram0_right_eq : splitChild? row29694Orientation.signs box29694_6_gram0_run0 0 0 1 2 (90789704607014) true = box29694_6_gram0_right := by decide +kernel

private theorem box29694_6_gram1_run : box29694_6_gram0_left.bind (run row29694Orientation.signs 0 0x0) = box29694_6_gram0_left :=
  run_from_zero row29694Orientation.signs 0 box29694_6_gram0_left

private def box29694_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_6_gram0_left 0 0 1 6 (88601224663173) false).map Grid.toRows)
private def box29694_6_gram1_left : Option (Grid 12) := box29694_6_gram1_leftRows.map Grid.ofRows
private theorem box29694_6_gram1_left_eq : splitChild? row29694Orientation.signs box29694_6_gram0_left 0 0 1 6 (88601224663173) false = box29694_6_gram1_left := by decide +kernel

private def box29694_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_6_gram0_left 0 0 1 6 (88601224663173) true).map Grid.toRows)
private def box29694_6_gram1_right : Option (Grid 12) := box29694_6_gram1_rightRows.map Grid.ofRows
private theorem box29694_6_gram1_right_eq : splitChild? row29694Orientation.signs box29694_6_gram0_left 0 0 1 6 (88601224663173) true = box29694_6_gram1_right := by decide +kernel

private def box29694_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_6_gram1_left.bind (run row29694Orientation.signs 2 0x81646351))).map Grid.toRows)
private def box29694_6_gram2_run0 : Option (Grid 12) := box29694_6_gram2_run0Rows.map Grid.ofRows
private theorem box29694_6_gram2_run0_eq : (box29694_6_gram1_left.bind (run row29694Orientation.signs 2 0x81646351)) = box29694_6_gram2_run0 := by decide +kernel

private theorem box29694_6_gram2_run : box29694_6_gram1_left.bind (run row29694Orientation.signs 2 0x81646351) = box29694_6_gram2_run0 :=
  box29694_6_gram2_run0_eq

private def box29694_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_6_gram2_run0 0 0 1 2 (58688933045736) false).map Grid.toRows)
private def box29694_6_gram2_left : Option (Grid 12) := box29694_6_gram2_leftRows.map Grid.ofRows
private theorem box29694_6_gram2_left_eq : splitChild? row29694Orientation.signs box29694_6_gram2_run0 0 0 1 2 (58688933045736) false = box29694_6_gram2_left := by decide +kernel

private def box29694_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_6_gram2_run0 0 0 1 2 (58688933045736) true).map Grid.toRows)
private def box29694_6_gram2_right : Option (Grid 12) := box29694_6_gram2_rightRows.map Grid.ofRows
private theorem box29694_6_gram2_right_eq : splitChild? row29694Orientation.signs box29694_6_gram2_run0 0 0 1 2 (58688933045736) true = box29694_6_gram2_right := by decide +kernel

private def box29694_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_6_gram2_left.bind (run row29694Orientation.signs 1 0x3210))).map Grid.toRows)
private def box29694_6_gram3_run0 : Option (Grid 12) := box29694_6_gram3_run0Rows.map Grid.ofRows
private theorem box29694_6_gram3_run0_eq : (box29694_6_gram2_left.bind (run row29694Orientation.signs 1 0x3210)) = box29694_6_gram3_run0 := by decide +kernel

private theorem box29694_6_gram3_run : box29694_6_gram2_left.bind (run row29694Orientation.signs 1 0x3210) = box29694_6_gram3_run0 :=
  box29694_6_gram3_run0_eq

private def box29694_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_6_gram3_run0 0 0 1 6 (57594693073815) false).map Grid.toRows)
private def box29694_6_gram3_left : Option (Grid 12) := box29694_6_gram3_leftRows.map Grid.ofRows
private theorem box29694_6_gram3_left_eq : splitChild? row29694Orientation.signs box29694_6_gram3_run0 0 0 1 6 (57594693073815) false = box29694_6_gram3_left := by decide +kernel

private def box29694_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_6_gram3_run0 0 0 1 6 (57594693073815) true).map Grid.toRows)
private def box29694_6_gram3_right : Option (Grid 12) := box29694_6_gram3_rightRows.map Grid.ofRows
private theorem box29694_6_gram3_right_eq : splitChild? row29694Orientation.signs box29694_6_gram3_run0 0 0 1 6 (57594693073815) true = box29694_6_gram3_right := by decide +kernel

private def box29694_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_6_gram3_left.bind (run row29694Orientation.signs 32 0x321032ba2198b3658174916387628691968163818621b321639781749763876363a7839697a37341a921439663a797417341439681969486a621962173a5a1b2839292816321731032a5b165816471629461926152616351))).map Grid.toRows)
private def box29694_6_gram4_run0 : Option (Grid 12) := box29694_6_gram4_run0Rows.map Grid.ofRows
private theorem box29694_6_gram4_run0_eq : (box29694_6_gram3_left.bind (run row29694Orientation.signs 32 0x321032ba2198b3658174916387628691968163818621b321639781749763876363a7839697a37341a921439663a797417341439681969486a621962173a5a1b2839292816321731032a5b165816471629461926152616351)) = box29694_6_gram4_run0 := by decide +kernel

private def box29694_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_6_gram4_run0.bind (run row29694Orientation.signs 12 0x321032ba2198b3658174916387628691968163818621b321))).map Grid.toRows)
private def box29694_6_gram4_run32 : Option (Grid 12) := box29694_6_gram4_run32Rows.map Grid.ofRows
private theorem box29694_6_gram4_run32_eq : (box29694_6_gram4_run0.bind (run row29694Orientation.signs 12 0x321032ba2198b3658174916387628691968163818621b321)) = box29694_6_gram4_run32 := by decide +kernel

private theorem box29694_6_gram4_run : box29694_6_gram3_left.bind (run row29694Orientation.signs 44 0x321032ba2198b3658174916387628691968163818621b321639781749763876363a7839697a37341a921439663a797417341439681969486a621962173a5a1b2839292816321731032a5b165816471629461926152616351) = box29694_6_gram4_run32 :=
  run_from_eq row29694Orientation.signs 32 12 0x321032ba2198b3658174916387628691968163818621b321639781749763876363a7839697a37341a921439663a797417341439681969486a621962173a5a1b2839292816321731032a5b165816471629461926152616351 box29694_6_gram4_run0_eq (box29694_6_gram4_run32_eq)

def box29694_6_gram4 : Tree 12 := .close 44 0x321032ba2198b3658174916387628691968163818621b321639781749763876363a7839697a37341a921439663a797417341439681969486a621962173a5a1b2839292816321731032a5b165816471629461926152616351
private theorem box29694_6_gram4_checked : box29694_6_gram4.checkToFrom row29694Orientation.signs (fun _ => false) box29694_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box29694_6_gram4_run (by decide +kernel)

private def box29694_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_6_gram3_right.bind (run row29694Orientation.signs 32 0xa872a83287323281a831a231a821872183212130321032baa8b983b973a58174a9b38763a1b2b3a27162b261b821b32163215321213032ba839673a5736296b1b261b321632132a5b16583615261))).map Grid.toRows)
private def box29694_6_gram5_run0 : Option (Grid 12) := box29694_6_gram5_run0Rows.map Grid.ofRows
private theorem box29694_6_gram5_run0_eq : (box29694_6_gram3_right.bind (run row29694Orientation.signs 32 0xa872a83287323281a831a231a821872183212130321032baa8b983b973a58174a9b38763a1b2b3a27162b261b821b32163215321213032ba839673a5736296b1b261b321632132a5b16583615261)) = box29694_6_gram5_run0 := by decide +kernel

private def box29694_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_6_gram5_run0.bind (run row29694Orientation.signs 7 0xa872a83287323281a831a231a821))).map Grid.toRows)
private def box29694_6_gram5_run32 : Option (Grid 12) := box29694_6_gram5_run32Rows.map Grid.ofRows
private theorem box29694_6_gram5_run32_eq : (box29694_6_gram5_run0.bind (run row29694Orientation.signs 7 0xa872a83287323281a831a231a821)) = box29694_6_gram5_run32 := by decide +kernel

private theorem box29694_6_gram5_run : box29694_6_gram3_right.bind (run row29694Orientation.signs 39 0xa872a83287323281a831a231a821872183212130321032baa8b983b973a58174a9b38763a1b2b3a27162b261b821b32163215321213032ba839673a5736296b1b261b321632132a5b16583615261) = box29694_6_gram5_run32 :=
  run_from_eq row29694Orientation.signs 32 7 0xa872a83287323281a831a231a821872183212130321032baa8b983b973a58174a9b38763a1b2b3a27162b261b821b32163215321213032ba839673a5736296b1b261b321632132a5b16583615261 box29694_6_gram5_run0_eq (box29694_6_gram5_run32_eq)

def box29694_6_gram5 : Tree 12 := .close 39 0xa872a83287323281a831a231a821872183212130321032baa8b983b973a58174a9b38763a1b2b3a27162b261b821b32163215321213032ba839673a5736296b1b261b321632132a5b16583615261
private theorem box29694_6_gram5_checked : box29694_6_gram5.checkToFrom row29694Orientation.signs (fun _ => false) box29694_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box29694_6_gram5_run (by decide +kernel)

def box29694_6_gram3 : Tree 12 := .split 1 0x3210 1 6 (57594693073815) box29694_6_gram4 box29694_6_gram5
private theorem box29694_6_gram3_checked : box29694_6_gram3.checkToFrom row29694Orientation.signs (fun _ => false) box29694_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box29694_6_gram3_run box29694_6_gram3_left_eq box29694_6_gram3_right_eq box29694_6_gram4_checked box29694_6_gram5_checked

private def box29694_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_6_gram2_right.bind (run row29694Orientation.signs 7 0x216552a3a25353a2a53252103210))).map Grid.toRows)
private def box29694_6_gram6_run0 : Option (Grid 12) := box29694_6_gram6_run0Rows.map Grid.ofRows
private theorem box29694_6_gram6_run0_eq : (box29694_6_gram2_right.bind (run row29694Orientation.signs 7 0x216552a3a25353a2a53252103210)) = box29694_6_gram6_run0 := by decide +kernel

private theorem box29694_6_gram6_run : box29694_6_gram2_right.bind (run row29694Orientation.signs 7 0x216552a3a25353a2a53252103210) = box29694_6_gram6_run0 :=
  box29694_6_gram6_run0_eq

def box29694_6_gram6 : Tree 12 := .close 7 0x216552a3a25353a2a53252103210
private theorem box29694_6_gram6_checked : box29694_6_gram6.checkToFrom row29694Orientation.signs (fun _ => false) box29694_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box29694_6_gram6_run (by decide +kernel)

def box29694_6_gram2 : Tree 12 := .split 2 0x81646351 1 2 (58688933045736) box29694_6_gram3 box29694_6_gram6
private theorem box29694_6_gram2_checked : box29694_6_gram2.checkToFrom row29694Orientation.signs (fun _ => false) box29694_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box29694_6_gram2_run box29694_6_gram2_left_eq box29694_6_gram2_right_eq box29694_6_gram3_checked box29694_6_gram6_checked

private def box29694_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_6_gram1_right.bind (run row29694Orientation.signs 26 0x312032bab276a275a5b2b752b2615261b32121b0b7a03210b165b0a2b261b061b05160512130321061b532a5b165526161b5b165))).map Grid.toRows)
private def box29694_6_gram7_run0 : Option (Grid 12) := box29694_6_gram7_run0Rows.map Grid.ofRows
private theorem box29694_6_gram7_run0_eq : (box29694_6_gram1_right.bind (run row29694Orientation.signs 26 0x312032bab276a275a5b2b752b2615261b32121b0b7a03210b165b0a2b261b061b05160512130321061b532a5b165526161b5b165)) = box29694_6_gram7_run0 := by decide +kernel

private theorem box29694_6_gram7_run : box29694_6_gram1_right.bind (run row29694Orientation.signs 26 0x312032bab276a275a5b2b752b2615261b32121b0b7a03210b165b0a2b261b061b05160512130321061b532a5b165526161b5b165) = box29694_6_gram7_run0 :=
  box29694_6_gram7_run0_eq

def box29694_6_gram7 : Tree 12 := .close 26 0x312032bab276a275a5b2b752b2615261b32121b0b7a03210b165b0a2b261b061b05160512130321061b532a5b165526161b5b165
private theorem box29694_6_gram7_checked : box29694_6_gram7.checkToFrom row29694Orientation.signs (fun _ => false) box29694_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box29694_6_gram7_run (by decide +kernel)

def box29694_6_gram1 : Tree 12 := .split 0 0x0 1 6 (88601224663173) box29694_6_gram2 box29694_6_gram7
private theorem box29694_6_gram1_checked : box29694_6_gram1.checkToFrom row29694Orientation.signs (fun _ => false) box29694_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box29694_6_gram1_run box29694_6_gram1_left_eq box29694_6_gram1_right_eq box29694_6_gram2_checked box29694_6_gram7_checked

private def box29694_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_6_gram0_right.bind (run row29694Orientation.signs 6 0xa532a2312130a12052103210))).map Grid.toRows)
private def box29694_6_gram8_run0 : Option (Grid 12) := box29694_6_gram8_run0Rows.map Grid.ofRows
private theorem box29694_6_gram8_run0_eq : (box29694_6_gram0_right.bind (run row29694Orientation.signs 6 0xa532a2312130a12052103210)) = box29694_6_gram8_run0 := by decide +kernel

private theorem box29694_6_gram8_run : box29694_6_gram0_right.bind (run row29694Orientation.signs 6 0xa532a2312130a12052103210) = box29694_6_gram8_run0 :=
  box29694_6_gram8_run0_eq

def box29694_6_gram8 : Tree 12 := .close 6 0xa532a2312130a12052103210
private theorem box29694_6_gram8_checked : box29694_6_gram8.checkToFrom row29694Orientation.signs (fun _ => false) box29694_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box29694_6_gram8_run (by decide +kernel)

def box29694_6_gram0 : Tree 12 := .split 8 0x2130321061b5b1958194213050a7a153 1 2 (90789704607014) box29694_6_gram1 box29694_6_gram8
private theorem box29694_6_gram0_checked : box29694_6_gram0.checkToFrom row29694Orientation.signs (fun _ => false) box29694_6_start = true :=
  Tree.checkToFrom_split_eq box29694_6_gram0_run box29694_6_gram0_left_eq box29694_6_gram0_right_eq box29694_6_gram1_checked box29694_6_gram8_checked

def box29694_6 : CoherenceTree 12 := .box box29694_6_gram0

theorem box29694_6_checked : box29694_6.withAngles row29694Pattern row29694Orientation.signs row29694Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29694Pattern) (s := row29694Orientation.signs) (cuts := row29694Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box29694_6_gram0)
    box29694_6_start_eq box29694_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

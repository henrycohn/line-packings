module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18788 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18788_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18788Pattern row18788Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box18788_1_start : Option (Grid 12) := box18788_1_startRows.map Grid.ofRows
private theorem box18788_1_start_eq : (some (angleStart row18788Pattern row18788Cuts (204157319045446, 204526754952379))) = box18788_1_start := by decide +kernel

private def box18788_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_1_start.bind (run row18788Orientation.signs 9 0x615265322130321021532130321061532153))).map Grid.toRows)
private def box18788_1_gram0_run0 : Option (Grid 12) := box18788_1_gram0_run0Rows.map Grid.ofRows
private theorem box18788_1_gram0_run0_eq : (box18788_1_start.bind (run row18788Orientation.signs 9 0x615265322130321021532130321061532153)) = box18788_1_gram0_run0 := by decide +kernel

private theorem box18788_1_gram0_run : box18788_1_start.bind (run row18788Orientation.signs 9 0x615265322130321021532130321061532153) = box18788_1_gram0_run0 :=
  box18788_1_gram0_run0_eq

private def box18788_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_1_gram0_run0 0 0 4 5 (112005162850217) false).map Grid.toRows)
private def box18788_1_gram0_left : Option (Grid 12) := box18788_1_gram0_leftRows.map Grid.ofRows
private theorem box18788_1_gram0_left_eq : splitChild? row18788Orientation.signs box18788_1_gram0_run0 0 0 4 5 (112005162850217) false = box18788_1_gram0_left := by decide +kernel

private def box18788_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_1_gram0_run0 0 0 4 5 (112005162850217) true).map Grid.toRows)
private def box18788_1_gram0_right : Option (Grid 12) := box18788_1_gram0_rightRows.map Grid.ofRows
private theorem box18788_1_gram0_right_eq : splitChild? row18788Orientation.signs box18788_1_gram0_run0 0 0 4 5 (112005162850217) true = box18788_1_gram0_right := by decide +kernel

private def box18788_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_1_gram0_left.bind (run row18788Orientation.signs 29 0x42866431984043658265618485638163653261329051932150212130321021536032213032109853215393412130321081949154645321534351))).map Grid.toRows)
private def box18788_1_gram1_run0 : Option (Grid 12) := box18788_1_gram1_run0Rows.map Grid.ofRows
private theorem box18788_1_gram1_run0_eq : (box18788_1_gram0_left.bind (run row18788Orientation.signs 29 0x42866431984043658265618485638163653261329051932150212130321021536032213032109853215393412130321081949154645321534351)) = box18788_1_gram1_run0 := by decide +kernel

private theorem box18788_1_gram1_run : box18788_1_gram0_left.bind (run row18788Orientation.signs 29 0x42866431984043658265618485638163653261329051932150212130321021536032213032109853215393412130321081949154645321534351) = box18788_1_gram1_run0 :=
  box18788_1_gram1_run0_eq

private def box18788_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_1_gram1_run0 0 0 3 4 (154963284771869) false).map Grid.toRows)
private def box18788_1_gram1_left : Option (Grid 12) := box18788_1_gram1_leftRows.map Grid.ofRows
private theorem box18788_1_gram1_left_eq : splitChild? row18788Orientation.signs box18788_1_gram1_run0 0 0 3 4 (154963284771869) false = box18788_1_gram1_left := by decide +kernel

private def box18788_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_1_gram1_run0 0 0 3 4 (154963284771869) true).map Grid.toRows)
private def box18788_1_gram1_right : Option (Grid 12) := box18788_1_gram1_rightRows.map Grid.ofRows
private theorem box18788_1_gram1_right_eq : splitChild? row18788Orientation.signs box18788_1_gram1_run0 0 0 3 4 (154963284771869) true = box18788_1_gram1_right := by decide +kernel

private def box18788_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_1_gram1_left.bind (run row18788Orientation.signs 23 0x43214260213032104365608453646354546342632163653264316320428643656184608463548143643154314031))).map Grid.toRows)
private def box18788_1_gram2_run0 : Option (Grid 12) := box18788_1_gram2_run0Rows.map Grid.ofRows
private theorem box18788_1_gram2_run0_eq : (box18788_1_gram1_left.bind (run row18788Orientation.signs 23 0x43214260213032104365608453646354546342632163653264316320428643656184608463548143643154314031)) = box18788_1_gram2_run0 := by decide +kernel

private theorem box18788_1_gram2_run : box18788_1_gram1_left.bind (run row18788Orientation.signs 23 0x43214260213032104365608453646354546342632163653264316320428643656184608463548143643154314031) = box18788_1_gram2_run0 :=
  box18788_1_gram2_run0_eq

def box18788_1_gram2 : Tree 12 := .close 23 0x43214260213032104365608453646354546342632163653264316320428643656184608463548143643154314031
private theorem box18788_1_gram2_checked : box18788_1_gram2.checkToFrom row18788Orientation.signs (fun _ => false) box18788_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box18788_1_gram2_run (by decide +kernel)

private def box18788_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_1_gram1_right.bind (run row18788Orientation.signs 14 0x32412130321042862163643182404286618482938143934242314031))).map Grid.toRows)
private def box18788_1_gram3_run0 : Option (Grid 12) := box18788_1_gram3_run0Rows.map Grid.ofRows
private theorem box18788_1_gram3_run0_eq : (box18788_1_gram1_right.bind (run row18788Orientation.signs 14 0x32412130321042862163643182404286618482938143934242314031)) = box18788_1_gram3_run0 := by decide +kernel

private theorem box18788_1_gram3_run : box18788_1_gram1_right.bind (run row18788Orientation.signs 14 0x32412130321042862163643182404286618482938143934242314031) = box18788_1_gram3_run0 :=
  box18788_1_gram3_run0_eq

def box18788_1_gram3 : Tree 12 := .close 14 0x32412130321042862163643182404286618482938143934242314031
private theorem box18788_1_gram3_checked : box18788_1_gram3.checkToFrom row18788Orientation.signs (fun _ => false) box18788_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box18788_1_gram3_run (by decide +kernel)

def box18788_1_gram1 : Tree 12 := .split 29 0x42866431984043658265618485638163653261329051932150212130321021536032213032109853215393412130321081949154645321534351 3 4 (154963284771869) box18788_1_gram2 box18788_1_gram3
private theorem box18788_1_gram1_checked : box18788_1_gram1.checkToFrom row18788Orientation.signs (fun _ => false) box18788_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box18788_1_gram1_run box18788_1_gram1_left_eq box18788_1_gram1_right_eq box18788_1_gram2_checked box18788_1_gram3_checked

private def box18788_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_1_gram0_right.bind (run row18788Orientation.signs 19 0x8163653261325021213032102153213032104253215360324231213032104385215342513210))).map Grid.toRows)
private def box18788_1_gram4_run0 : Option (Grid 12) := box18788_1_gram4_run0Rows.map Grid.ofRows
private theorem box18788_1_gram4_run0_eq : (box18788_1_gram0_right.bind (run row18788Orientation.signs 19 0x8163653261325021213032102153213032104253215360324231213032104385215342513210)) = box18788_1_gram4_run0 := by decide +kernel

private theorem box18788_1_gram4_run : box18788_1_gram0_right.bind (run row18788Orientation.signs 19 0x8163653261325021213032102153213032104253215360324231213032104385215342513210) = box18788_1_gram4_run0 :=
  box18788_1_gram4_run0_eq

private def box18788_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_1_gram4_run0 0 0 3 4 (130690635168983) false).map Grid.toRows)
private def box18788_1_gram4_left : Option (Grid 12) := box18788_1_gram4_leftRows.map Grid.ofRows
private theorem box18788_1_gram4_left_eq : splitChild? row18788Orientation.signs box18788_1_gram4_run0 0 0 3 4 (130690635168983) false = box18788_1_gram4_left := by decide +kernel

private def box18788_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_1_gram4_run0 0 0 3 4 (130690635168983) true).map Grid.toRows)
private def box18788_1_gram4_right : Option (Grid 12) := box18788_1_gram4_rightRows.map Grid.ofRows
private theorem box18788_1_gram4_right_eq : splitChild? row18788Orientation.signs box18788_1_gram4_run0 0 0 3 4 (130690635168983) true = box18788_1_gram4_right := by decide +kernel

private def box18788_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_1_gram4_left.bind (run row18788Orientation.signs 2 0x54838143))).map Grid.toRows)
private def box18788_1_gram5_run0 : Option (Grid 12) := box18788_1_gram5_run0Rows.map Grid.ofRows
private theorem box18788_1_gram5_run0_eq : (box18788_1_gram4_left.bind (run row18788Orientation.signs 2 0x54838143)) = box18788_1_gram5_run0 := by decide +kernel

private theorem box18788_1_gram5_run : box18788_1_gram4_left.bind (run row18788Orientation.signs 2 0x54838143) = box18788_1_gram5_run0 :=
  box18788_1_gram5_run0_eq

private def box18788_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_1_gram5_run0 0 0 4 5 (155664256874379) false).map Grid.toRows)
private def box18788_1_gram5_left : Option (Grid 12) := box18788_1_gram5_leftRows.map Grid.ofRows
private theorem box18788_1_gram5_left_eq : splitChild? row18788Orientation.signs box18788_1_gram5_run0 0 0 4 5 (155664256874379) false = box18788_1_gram5_left := by decide +kernel

private def box18788_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_1_gram5_run0 0 0 4 5 (155664256874379) true).map Grid.toRows)
private def box18788_1_gram5_right : Option (Grid 12) := box18788_1_gram5_rightRows.map Grid.ofRows
private theorem box18788_1_gram5_right_eq : splitChild? row18788Orientation.signs box18788_1_gram5_run0 0 0 4 5 (155664256874379) true = box18788_1_gram5_right := by decide +kernel

private def box18788_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_1_gram5_left.bind (run row18788Orientation.signs 28 0xa4214263216342a1a24163214321426021303210608442632163603240515021213063203210618460842163506264806184608464534051))).map Grid.toRows)
private def box18788_1_gram6_run0 : Option (Grid 12) := box18788_1_gram6_run0Rows.map Grid.ofRows
private theorem box18788_1_gram6_run0_eq : (box18788_1_gram5_left.bind (run row18788Orientation.signs 28 0xa4214263216342a1a24163214321426021303210608442632163603240515021213063203210618460842163506264806184608464534051)) = box18788_1_gram6_run0 := by decide +kernel

private theorem box18788_1_gram6_run : box18788_1_gram5_left.bind (run row18788Orientation.signs 28 0xa4214263216342a1a24163214321426021303210608442632163603240515021213063203210618460842163506264806184608464534051) = box18788_1_gram6_run0 :=
  box18788_1_gram6_run0_eq

def box18788_1_gram6 : Tree 12 := .close 28 0xa4214263216342a1a24163214321426021303210608442632163603240515021213063203210618460842163506264806184608464534051
private theorem box18788_1_gram6_checked : box18788_1_gram6.checkToFrom row18788Orientation.signs (fun _ => false) box18788_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box18788_1_gram6_run (by decide +kernel)

private def box18788_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_1_gram5_right.bind (run row18788Orientation.signs 9 0x5042423121303210438521a4a25442535341))).map Grid.toRows)
private def box18788_1_gram7_run0 : Option (Grid 12) := box18788_1_gram7_run0Rows.map Grid.ofRows
private theorem box18788_1_gram7_run0_eq : (box18788_1_gram5_right.bind (run row18788Orientation.signs 9 0x5042423121303210438521a4a25442535341)) = box18788_1_gram7_run0 := by decide +kernel

private theorem box18788_1_gram7_run : box18788_1_gram5_right.bind (run row18788Orientation.signs 9 0x5042423121303210438521a4a25442535341) = box18788_1_gram7_run0 :=
  box18788_1_gram7_run0_eq

def box18788_1_gram7 : Tree 12 := .close 9 0x5042423121303210438521a4a25442535341
private theorem box18788_1_gram7_checked : box18788_1_gram7.checkToFrom row18788Orientation.signs (fun _ => false) box18788_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box18788_1_gram7_run (by decide +kernel)

def box18788_1_gram5 : Tree 12 := .split 2 0x54838143 4 5 (155664256874379) box18788_1_gram6 box18788_1_gram7
private theorem box18788_1_gram5_checked : box18788_1_gram5.checkToFrom row18788Orientation.signs (fun _ => false) box18788_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box18788_1_gram5_run box18788_1_gram5_left_eq box18788_1_gram5_right_eq box18788_1_gram6_checked box18788_1_gram7_checked

private def box18788_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_1_gram4_right.bind (run row18788Orientation.signs 24 0x406260426032405142315031502164802130642043103210608442532153543240515341643161845432643142314031))).map Grid.toRows)
private def box18788_1_gram8_run0 : Option (Grid 12) := box18788_1_gram8_run0Rows.map Grid.ofRows
private theorem box18788_1_gram8_run0_eq : (box18788_1_gram4_right.bind (run row18788Orientation.signs 24 0x406260426032405142315031502164802130642043103210608442532153543240515341643161845432643142314031)) = box18788_1_gram8_run0 := by decide +kernel

private theorem box18788_1_gram8_run : box18788_1_gram4_right.bind (run row18788Orientation.signs 24 0x406260426032405142315031502164802130642043103210608442532153543240515341643161845432643142314031) = box18788_1_gram8_run0 :=
  box18788_1_gram8_run0_eq

def box18788_1_gram8 : Tree 12 := .close 24 0x406260426032405142315031502164802130642043103210608442532153543240515341643161845432643142314031
private theorem box18788_1_gram8_checked : box18788_1_gram8.checkToFrom row18788Orientation.signs (fun _ => false) box18788_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box18788_1_gram8_run (by decide +kernel)

def box18788_1_gram4 : Tree 12 := .split 19 0x8163653261325021213032102153213032104253215360324231213032104385215342513210 3 4 (130690635168983) box18788_1_gram5 box18788_1_gram8
private theorem box18788_1_gram4_checked : box18788_1_gram4.checkToFrom row18788Orientation.signs (fun _ => false) box18788_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box18788_1_gram4_run box18788_1_gram4_left_eq box18788_1_gram4_right_eq box18788_1_gram5_checked box18788_1_gram8_checked

def box18788_1_gram0 : Tree 12 := .split 9 0x615265322130321021532130321061532153 4 5 (112005162850217) box18788_1_gram1 box18788_1_gram4
private theorem box18788_1_gram0_checked : box18788_1_gram0.checkToFrom row18788Orientation.signs (fun _ => false) box18788_1_start = true :=
  Tree.checkToFrom_split_eq box18788_1_gram0_run box18788_1_gram0_left_eq box18788_1_gram0_right_eq box18788_1_gram1_checked box18788_1_gram4_checked

def box18788_1 : CoherenceTree 12 := .box box18788_1_gram0

theorem box18788_1_checked : box18788_1.withAngles row18788Pattern row18788Orientation.signs row18788Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18788Pattern) (s := row18788Orientation.signs) (cuts := row18788Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box18788_1_gram0)
    box18788_1_start_eq box18788_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

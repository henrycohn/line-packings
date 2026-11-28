module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18976 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18976_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18976Pattern row18976Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box18976_1_start : Option (Grid 12) := box18976_1_startRows.map Grid.ofRows
private theorem box18976_1_start_eq : (some (angleStart row18976Pattern row18976Cuts (204157319045446, 204526754952379))) = box18976_1_start := by decide +kernel

private def box18976_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_1_start.bind (run row18976Orientation.signs 13 0x2130321021536152653232102153213032106153215321303210))).map Grid.toRows)
private def box18976_1_gram0_run0 : Option (Grid 12) := box18976_1_gram0_run0Rows.map Grid.ofRows
private theorem box18976_1_gram0_run0_eq : (box18976_1_start.bind (run row18976Orientation.signs 13 0x2130321021536152653232102153213032106153215321303210)) = box18976_1_gram0_run0 := by decide +kernel

private theorem box18976_1_gram0_run : box18976_1_start.bind (run row18976Orientation.signs 13 0x2130321021536152653232102153213032106153215321303210) = box18976_1_gram0_run0 :=
  box18976_1_gram0_run0_eq

private def box18976_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_1_gram0_run0 0 0 4 5 (112005162850217) false).map Grid.toRows)
private def box18976_1_gram0_left : Option (Grid 12) := box18976_1_gram0_leftRows.map Grid.ofRows
private theorem box18976_1_gram0_left_eq : splitChild? row18976Orientation.signs box18976_1_gram0_run0 0 0 4 5 (112005162850217) false = box18976_1_gram0_left := by decide +kernel

private def box18976_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_1_gram0_run0 0 0 4 5 (112005162850217) true).map Grid.toRows)
private def box18976_1_gram0_right : Option (Grid 12) := box18976_1_gram0_rightRows.map Grid.ofRows
private theorem box18976_1_gram0_right_eq : splitChild? row18976Orientation.signs box18976_1_gram0_run0 0 0 4 5 (112005162850217) true = box18976_1_gram0_right := by decide +kernel

private def box18976_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_1_gram0_left.bind (run row18976Orientation.signs 19 0x8265856381636132213032102153603221303210436521536532213032106453215321303210))).map Grid.toRows)
private def box18976_1_gram1_run0 : Option (Grid 12) := box18976_1_gram1_run0Rows.map Grid.ofRows
private theorem box18976_1_gram1_run0_eq : (box18976_1_gram0_left.bind (run row18976Orientation.signs 19 0x8265856381636132213032102153603221303210436521536532213032106453215321303210)) = box18976_1_gram1_run0 := by decide +kernel

private theorem box18976_1_gram1_run : box18976_1_gram0_left.bind (run row18976Orientation.signs 19 0x8265856381636132213032102153603221303210436521536532213032106453215321303210) = box18976_1_gram1_run0 :=
  box18976_1_gram1_run0_eq

private def box18976_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_1_gram1_run0 0 0 3 4 (154449632669612) false).map Grid.toRows)
private def box18976_1_gram1_left : Option (Grid 12) := box18976_1_gram1_leftRows.map Grid.ofRows
private theorem box18976_1_gram1_left_eq : splitChild? row18976Orientation.signs box18976_1_gram1_run0 0 0 3 4 (154449632669612) false = box18976_1_gram1_left := by decide +kernel

private def box18976_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_1_gram1_run0 0 0 3 4 (154449632669612) true).map Grid.toRows)
private def box18976_1_gram1_right : Option (Grid 12) := box18976_1_gram1_rightRows.map Grid.ofRows
private theorem box18976_1_gram1_right_eq : splitChild? row18976Orientation.signs box18976_1_gram1_run0 0 0 3 4 (154449632669612) true = box18976_1_gram1_right := by decide +kernel

private def box18976_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_1_gram1_left.bind (run row18976Orientation.signs 18 0x432142602130321043656084426321636532643140314286436561846354546364538143))).map Grid.toRows)
private def box18976_1_gram2_run0 : Option (Grid 12) := box18976_1_gram2_run0Rows.map Grid.ofRows
private theorem box18976_1_gram2_run0_eq : (box18976_1_gram1_left.bind (run row18976Orientation.signs 18 0x432142602130321043656084426321636532643140314286436561846354546364538143)) = box18976_1_gram2_run0 := by decide +kernel

private theorem box18976_1_gram2_run : box18976_1_gram1_left.bind (run row18976Orientation.signs 18 0x432142602130321043656084426321636532643140314286436561846354546364538143) = box18976_1_gram2_run0 :=
  box18976_1_gram2_run0_eq

def box18976_1_gram2 : Tree 12 := .close 18 0x432142602130321043656084426321636532643140314286436561846354546364538143
private theorem box18976_1_gram2_checked : box18976_1_gram2.checkToFrom row18976Orientation.signs (fun _ => false) box18976_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box18976_1_gram2_run (by decide +kernel)

private def box18976_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_1_gram1_right.bind (run row18976Orientation.signs 12 0x418381636132326163212130612032102163603161848143))).map Grid.toRows)
private def box18976_1_gram3_run0 : Option (Grid 12) := box18976_1_gram3_run0Rows.map Grid.ofRows
private theorem box18976_1_gram3_run0_eq : (box18976_1_gram1_right.bind (run row18976Orientation.signs 12 0x418381636132326163212130612032102163603161848143)) = box18976_1_gram3_run0 := by decide +kernel

private theorem box18976_1_gram3_run : box18976_1_gram1_right.bind (run row18976Orientation.signs 12 0x418381636132326163212130612032102163603161848143) = box18976_1_gram3_run0 :=
  box18976_1_gram3_run0_eq

def box18976_1_gram3 : Tree 12 := .close 12 0x418381636132326163212130612032102163603161848143
private theorem box18976_1_gram3_checked : box18976_1_gram3.checkToFrom row18976Orientation.signs (fun _ => false) box18976_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box18976_1_gram3_run (by decide +kernel)

def box18976_1_gram1 : Tree 12 := .split 19 0x8265856381636132213032102153603221303210436521536532213032106453215321303210 3 4 (154449632669612) box18976_1_gram2 box18976_1_gram3
private theorem box18976_1_gram1_checked : box18976_1_gram1.checkToFrom row18976Orientation.signs (fun _ => false) box18976_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box18976_1_gram1_run box18976_1_gram1_left_eq box18976_1_gram1_right_eq box18976_1_gram2_checked box18976_1_gram3_checked

private def box18976_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_1_gram0_right.bind (run row18976Orientation.signs 17 0x60323210b25481632153a1526532613242b14231ba215021213032104385b2654251))).map Grid.toRows)
private def box18976_1_gram4_run0 : Option (Grid 12) := box18976_1_gram4_run0Rows.map Grid.ofRows
private theorem box18976_1_gram4_run0_eq : (box18976_1_gram0_right.bind (run row18976Orientation.signs 17 0x60323210b25481632153a1526532613242b14231ba215021213032104385b2654251)) = box18976_1_gram4_run0 := by decide +kernel

private theorem box18976_1_gram4_run : box18976_1_gram0_right.bind (run row18976Orientation.signs 17 0x60323210b25481632153a1526532613242b14231ba215021213032104385b2654251) = box18976_1_gram4_run0 :=
  box18976_1_gram4_run0_eq

private def box18976_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_1_gram4_run0 0 0 3 4 (130690635168983) false).map Grid.toRows)
private def box18976_1_gram4_left : Option (Grid 12) := box18976_1_gram4_leftRows.map Grid.ofRows
private theorem box18976_1_gram4_left_eq : splitChild? row18976Orientation.signs box18976_1_gram4_run0 0 0 3 4 (130690635168983) false = box18976_1_gram4_left := by decide +kernel

private def box18976_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_1_gram4_run0 0 0 3 4 (130690635168983) true).map Grid.toRows)
private def box18976_1_gram4_right : Option (Grid 12) := box18976_1_gram4_rightRows.map Grid.ofRows
private theorem box18976_1_gram4_right_eq : splitChild? row18976Orientation.signs box18976_1_gram4_run0 0 0 3 4 (130690635168983) true = box18976_1_gram4_right := by decide +kernel

private def box18976_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_1_gram4_left.bind (run row18976Orientation.signs 1 0x8143))).map Grid.toRows)
private def box18976_1_gram5_run0 : Option (Grid 12) := box18976_1_gram5_run0Rows.map Grid.ofRows
private theorem box18976_1_gram5_run0_eq : (box18976_1_gram4_left.bind (run row18976Orientation.signs 1 0x8143)) = box18976_1_gram5_run0 := by decide +kernel

private theorem box18976_1_gram5_run : box18976_1_gram4_left.bind (run row18976Orientation.signs 1 0x8143) = box18976_1_gram5_run0 :=
  box18976_1_gram5_run0_eq

private def box18976_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_1_gram5_run0 0 0 4 5 (155664256874379) false).map Grid.toRows)
private def box18976_1_gram5_left : Option (Grid 12) := box18976_1_gram5_leftRows.map Grid.ofRows
private theorem box18976_1_gram5_left_eq : splitChild? row18976Orientation.signs box18976_1_gram5_run0 0 0 4 5 (155664256874379) false = box18976_1_gram5_left := by decide +kernel

private def box18976_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_1_gram5_run0 0 0 4 5 (155664256874379) true).map Grid.toRows)
private def box18976_1_gram5_right : Option (Grid 12) := box18976_1_gram5_rightRows.map Grid.ofRows
private theorem box18976_1_gram5_right_eq : splitChild? row18976Orientation.signs box18976_1_gram5_run0 0 0 4 5 (155664256874379) true = box18976_1_gram5_right := by decide +kernel

private def box18976_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_1_gram5_left.bind (run row18976Orientation.signs 24 0x64a9a632a4326480426063203210a3b760842163b3424051ba21502164802130321021b4618460844263645342534051))).map Grid.toRows)
private def box18976_1_gram6_run0 : Option (Grid 12) := box18976_1_gram6_run0Rows.map Grid.ofRows
private theorem box18976_1_gram6_run0_eq : (box18976_1_gram5_left.bind (run row18976Orientation.signs 24 0x64a9a632a4326480426063203210a3b760842163b3424051ba21502164802130321021b4618460844263645342534051)) = box18976_1_gram6_run0 := by decide +kernel

private theorem box18976_1_gram6_run : box18976_1_gram5_left.bind (run row18976Orientation.signs 24 0x64a9a632a4326480426063203210a3b760842163b3424051ba21502164802130321021b4618460844263645342534051) = box18976_1_gram6_run0 :=
  box18976_1_gram6_run0_eq

def box18976_1_gram6 : Tree 12 := .close 24 0x64a9a632a4326480426063203210a3b760842163b3424051ba21502164802130321021b4618460844263645342534051
private theorem box18976_1_gram6_checked : box18976_1_gram6.checkToFrom row18976Orientation.signs (fun _ => false) box18976_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box18976_1_gram6_run (by decide +kernel)

private def box18976_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_1_gram5_right.bind (run row18976Orientation.signs 18 0x643232516341534142312130321064a942b5438521b46184b254548342536432a4514251))).map Grid.toRows)
private def box18976_1_gram7_run0 : Option (Grid 12) := box18976_1_gram7_run0Rows.map Grid.ofRows
private theorem box18976_1_gram7_run0_eq : (box18976_1_gram5_right.bind (run row18976Orientation.signs 18 0x643232516341534142312130321064a942b5438521b46184b254548342536432a4514251)) = box18976_1_gram7_run0 := by decide +kernel

private theorem box18976_1_gram7_run : box18976_1_gram5_right.bind (run row18976Orientation.signs 18 0x643232516341534142312130321064a942b5438521b46184b254548342536432a4514251) = box18976_1_gram7_run0 :=
  box18976_1_gram7_run0_eq

def box18976_1_gram7 : Tree 12 := .close 18 0x643232516341534142312130321064a942b5438521b46184b254548342536432a4514251
private theorem box18976_1_gram7_checked : box18976_1_gram7.checkToFrom row18976Orientation.signs (fun _ => false) box18976_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box18976_1_gram7_run (by decide +kernel)

def box18976_1_gram5 : Tree 12 := .split 1 0x8143 4 5 (155664256874379) box18976_1_gram6 box18976_1_gram7
private theorem box18976_1_gram5_checked : box18976_1_gram5.checkToFrom row18976Orientation.signs (fun _ => false) box18976_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box18976_1_gram5_run box18976_1_gram5_left_eq box18976_1_gram5_right_eq box18976_1_gram6_checked box18976_1_gram7_checked

private def box18976_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_1_gram4_right.bind (run row18976Orientation.signs 25 0x6042405142315031213064204310321064a9608442532153a6325432a451405153416431a3b761845432b341643142314031))).map Grid.toRows)
private def box18976_1_gram8_run0 : Option (Grid 12) := box18976_1_gram8_run0Rows.map Grid.ofRows
private theorem box18976_1_gram8_run0_eq : (box18976_1_gram4_right.bind (run row18976Orientation.signs 25 0x6042405142315031213064204310321064a9608442532153a6325432a451405153416431a3b761845432b341643142314031)) = box18976_1_gram8_run0 := by decide +kernel

private theorem box18976_1_gram8_run : box18976_1_gram4_right.bind (run row18976Orientation.signs 25 0x6042405142315031213064204310321064a9608442532153a6325432a451405153416431a3b761845432b341643142314031) = box18976_1_gram8_run0 :=
  box18976_1_gram8_run0_eq

def box18976_1_gram8 : Tree 12 := .close 25 0x6042405142315031213064204310321064a9608442532153a6325432a451405153416431a3b761845432b341643142314031
private theorem box18976_1_gram8_checked : box18976_1_gram8.checkToFrom row18976Orientation.signs (fun _ => false) box18976_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box18976_1_gram8_run (by decide +kernel)

def box18976_1_gram4 : Tree 12 := .split 17 0x60323210b25481632153a1526532613242b14231ba215021213032104385b2654251 3 4 (130690635168983) box18976_1_gram5 box18976_1_gram8
private theorem box18976_1_gram4_checked : box18976_1_gram4.checkToFrom row18976Orientation.signs (fun _ => false) box18976_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box18976_1_gram4_run box18976_1_gram4_left_eq box18976_1_gram4_right_eq box18976_1_gram5_checked box18976_1_gram8_checked

def box18976_1_gram0 : Tree 12 := .split 13 0x2130321021536152653232102153213032106153215321303210 4 5 (112005162850217) box18976_1_gram1 box18976_1_gram4
private theorem box18976_1_gram0_checked : box18976_1_gram0.checkToFrom row18976Orientation.signs (fun _ => false) box18976_1_start = true :=
  Tree.checkToFrom_split_eq box18976_1_gram0_run box18976_1_gram0_left_eq box18976_1_gram0_right_eq box18976_1_gram1_checked box18976_1_gram4_checked

def box18976_1 : CoherenceTree 12 := .box box18976_1_gram0

theorem box18976_1_checked : box18976_1.withAngles row18976Pattern row18976Orientation.signs row18976Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18976Pattern) (s := row18976Orientation.signs) (cuts := row18976Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box18976_1_gram0)
    box18976_1_start_eq box18976_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

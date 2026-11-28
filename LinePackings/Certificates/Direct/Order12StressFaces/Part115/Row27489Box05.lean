module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27489 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27489_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27489Pattern row27489Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box27489_5_start : Option (Grid 12) := box27489_5_startRows.map Grid.ofRows
private theorem box27489_5_start_eq : (some (angleStart row27489Pattern row27489Cuts (205635062673177, 206004498580110))) = box27489_5_start := by decide +kernel

private def box27489_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_5_start.bind (run row27489Orientation.signs 2 0x32102150))).map Grid.toRows)
private def box27489_5_gram0_run0 : Option (Grid 12) := box27489_5_gram0_run0Rows.map Grid.ofRows
private theorem box27489_5_gram0_run0_eq : (box27489_5_start.bind (run row27489Orientation.signs 2 0x32102150)) = box27489_5_gram0_run0 := by decide +kernel

private theorem box27489_5_gram0_run : box27489_5_start.bind (run row27489Orientation.signs 2 0x32102150) = box27489_5_gram0_run0 :=
  box27489_5_gram0_run0_eq

private def box27489_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_5_gram0_run0 0 0 1 7 (-114756288986715) false).map Grid.toRows)
private def box27489_5_gram0_left : Option (Grid 12) := box27489_5_gram0_leftRows.map Grid.ofRows
private theorem box27489_5_gram0_left_eq : splitChild? row27489Orientation.signs box27489_5_gram0_run0 0 0 1 7 (-114756288986715) false = box27489_5_gram0_left := by decide +kernel

private def box27489_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_5_gram0_run0 0 0 1 7 (-114756288986715) true).map Grid.toRows)
private def box27489_5_gram0_right : Option (Grid 12) := box27489_5_gram0_rightRows.map Grid.ofRows
private theorem box27489_5_gram0_right_eq : splitChild? row27489Orientation.signs box27489_5_gram0_run0 0 0 1 7 (-114756288986715) true = box27489_5_gram0_right := by decide +kernel

private def box27489_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_5_gram0_left.bind (run row27489Orientation.signs 4 0xa781827170417621))).map Grid.toRows)
private def box27489_5_gram1_run0 : Option (Grid 12) := box27489_5_gram1_run0Rows.map Grid.ofRows
private theorem box27489_5_gram1_run0_eq : (box27489_5_gram0_left.bind (run row27489Orientation.signs 4 0xa781827170417621)) = box27489_5_gram1_run0 := by decide +kernel

private theorem box27489_5_gram1_run : box27489_5_gram0_left.bind (run row27489Orientation.signs 4 0xa781827170417621) = box27489_5_gram1_run0 :=
  box27489_5_gram1_run0_eq

private def box27489_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_5_gram1_run0 0 0 0 7 (80008294994494) false).map Grid.toRows)
private def box27489_5_gram1_left : Option (Grid 12) := box27489_5_gram1_leftRows.map Grid.ofRows
private theorem box27489_5_gram1_left_eq : splitChild? row27489Orientation.signs box27489_5_gram1_run0 0 0 0 7 (80008294994494) false = box27489_5_gram1_left := by decide +kernel

private def box27489_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_5_gram1_run0 0 0 0 7 (80008294994494) true).map Grid.toRows)
private def box27489_5_gram1_right : Option (Grid 12) := box27489_5_gram1_rightRows.map Grid.ofRows
private theorem box27489_5_gram1_right_eq : splitChild? row27489Orientation.signs box27489_5_gram1_run0 0 0 0 7 (80008294994494) true = box27489_5_gram1_right := by decide +kernel

private def box27489_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_5_gram1_left.bind (run row27489Orientation.signs 8 0x50213210213032102130a17532707130))).map Grid.toRows)
private def box27489_5_gram2_run0 : Option (Grid 12) := box27489_5_gram2_run0Rows.map Grid.ofRows
private theorem box27489_5_gram2_run0_eq : (box27489_5_gram1_left.bind (run row27489Orientation.signs 8 0x50213210213032102130a17532707130)) = box27489_5_gram2_run0 := by decide +kernel

private theorem box27489_5_gram2_run : box27489_5_gram1_left.bind (run row27489Orientation.signs 8 0x50213210213032102130a17532707130) = box27489_5_gram2_run0 :=
  box27489_5_gram2_run0_eq

private def box27489_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_5_gram2_run0 0 0 1 7 (-146350322960607) false).map Grid.toRows)
private def box27489_5_gram2_left : Option (Grid 12) := box27489_5_gram2_leftRows.map Grid.ofRows
private theorem box27489_5_gram2_left_eq : splitChild? row27489Orientation.signs box27489_5_gram2_run0 0 0 1 7 (-146350322960607) false = box27489_5_gram2_left := by decide +kernel

private def box27489_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_5_gram2_run0 0 0 1 7 (-146350322960607) true).map Grid.toRows)
private def box27489_5_gram2_right : Option (Grid 12) := box27489_5_gram2_rightRows.map Grid.ofRows
private theorem box27489_5_gram2_right_eq : splitChild? row27489Orientation.signs box27489_5_gram2_run0 0 0 1 7 (-146350322960607) true = box27489_5_gram2_right := by decide +kernel

private def box27489_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_5_gram2_left.bind (run row27489Orientation.signs 32 0x40a9a097a9b6a9759764a0839573a681a751a451a051963176318621a32173216321954021303210a287a475a175957461749173217386726372a781547132718071a75176217310))).map Grid.toRows)
private def box27489_5_gram3_run0 : Option (Grid 12) := box27489_5_gram3_run0Rows.map Grid.ofRows
private theorem box27489_5_gram3_run0_eq : (box27489_5_gram2_left.bind (run row27489Orientation.signs 32 0x40a9a097a9b6a9759764a0839573a681a751a451a051963176318621a32173216321954021303210a287a475a175957461749173217386726372a781547132718071a75176217310)) = box27489_5_gram3_run0 := by decide +kernel

private def box27489_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_5_gram3_run0.bind (run row27489Orientation.signs 4 0x40a9a097a9b6a975))).map Grid.toRows)
private def box27489_5_gram3_run32 : Option (Grid 12) := box27489_5_gram3_run32Rows.map Grid.ofRows
private theorem box27489_5_gram3_run32_eq : (box27489_5_gram3_run0.bind (run row27489Orientation.signs 4 0x40a9a097a9b6a975)) = box27489_5_gram3_run32 := by decide +kernel

private theorem box27489_5_gram3_run : box27489_5_gram2_left.bind (run row27489Orientation.signs 36 0x40a9a097a9b6a9759764a0839573a681a751a451a051963176318621a32173216321954021303210a287a475a175957461749173217386726372a781547132718071a75176217310) = box27489_5_gram3_run32 :=
  run_from_eq row27489Orientation.signs 32 4 0x40a9a097a9b6a9759764a0839573a681a751a451a051963176318621a32173216321954021303210a287a475a175957461749173217386726372a781547132718071a75176217310 box27489_5_gram3_run0_eq (box27489_5_gram3_run32_eq)

def box27489_5_gram3 : Tree 12 := .close 36 0x40a9a097a9b6a9759764a0839573a681a751a451a051963176318621a32173216321954021303210a287a475a175957461749173217386726372a781547132718071a75176217310
private theorem box27489_5_gram3_checked : box27489_5_gram3.checkToFrom row27489Orientation.signs (fun _ => false) box27489_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box27489_5_gram3_run (by decide +kernel)

private def box27489_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_5_gram2_right.bind (run row27489Orientation.signs 3 0x954191745471))).map Grid.toRows)
private def box27489_5_gram4_run0 : Option (Grid 12) := box27489_5_gram4_run0Rows.map Grid.ofRows
private theorem box27489_5_gram4_run0_eq : (box27489_5_gram2_right.bind (run row27489Orientation.signs 3 0x954191745471)) = box27489_5_gram4_run0 := by decide +kernel

private theorem box27489_5_gram4_run : box27489_5_gram2_right.bind (run row27489Orientation.signs 3 0x954191745471) = box27489_5_gram4_run0 :=
  box27489_5_gram4_run0_eq

private def box27489_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_5_gram4_run0 0 0 0 7 (49495924616090) false).map Grid.toRows)
private def box27489_5_gram4_left : Option (Grid 12) := box27489_5_gram4_leftRows.map Grid.ofRows
private theorem box27489_5_gram4_left_eq : splitChild? row27489Orientation.signs box27489_5_gram4_run0 0 0 0 7 (49495924616090) false = box27489_5_gram4_left := by decide +kernel

private def box27489_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_5_gram4_run0 0 0 0 7 (49495924616090) true).map Grid.toRows)
private def box27489_5_gram4_right : Option (Grid 12) := box27489_5_gram4_rightRows.map Grid.ofRows
private theorem box27489_5_gram4_right_eq : splitChild? row27489Orientation.signs box27489_5_gram4_run0 0 0 0 7 (49495924616090) true = box27489_5_gram4_right := by decide +kernel

private def box27489_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_5_gram4_left.bind (run row27489Orientation.signs 32 0x76217690976021306120321096baa6b9a9b62196619460949264927390739162a95291324271a26142517051a921a6219670957091707350974021303210917560949264957392735273907350734271a26142519231a6217621532160215021967095705470213073203210a281a251602150212130927032709740))).map Grid.toRows)
private def box27489_5_gram5_run0 : Option (Grid 12) := box27489_5_gram5_run0Rows.map Grid.ofRows
private theorem box27489_5_gram5_run0_eq : (box27489_5_gram4_left.bind (run row27489Orientation.signs 32 0x76217690976021306120321096baa6b9a9b62196619460949264927390739162a95291324271a26142517051a921a6219670957091707350974021303210917560949264957392735273907350734271a26142519231a6217621532160215021967095705470213073203210a281a251602150212130927032709740)) = box27489_5_gram5_run0 := by decide +kernel

private def box27489_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_5_gram5_run0.bind (run row27489Orientation.signs 30 0x76217690976021306120321096baa6b9a9b62196619460949264927390739162a95291324271a26142517051a921a621967095709170735097402130))).map Grid.toRows)
private def box27489_5_gram5_run32 : Option (Grid 12) := box27489_5_gram5_run32Rows.map Grid.ofRows
private theorem box27489_5_gram5_run32_eq : (box27489_5_gram5_run0.bind (run row27489Orientation.signs 30 0x76217690976021306120321096baa6b9a9b62196619460949264927390739162a95291324271a26142517051a921a621967095709170735097402130)) = box27489_5_gram5_run32 := by decide +kernel

private theorem box27489_5_gram5_run : box27489_5_gram4_left.bind (run row27489Orientation.signs 62 0x76217690976021306120321096baa6b9a9b62196619460949264927390739162a95291324271a26142517051a921a6219670957091707350974021303210917560949264957392735273907350734271a26142519231a6217621532160215021967095705470213073203210a281a251602150212130927032709740) = box27489_5_gram5_run32 :=
  run_from_eq row27489Orientation.signs 32 30 0x76217690976021306120321096baa6b9a9b62196619460949264927390739162a95291324271a26142517051a921a6219670957091707350974021303210917560949264957392735273907350734271a26142519231a6217621532160215021967095705470213073203210a281a251602150212130927032709740 box27489_5_gram5_run0_eq (box27489_5_gram5_run32_eq)

def box27489_5_gram5 : Tree 12 := .close 62 0x76217690976021306120321096baa6b9a9b62196619460949264927390739162a95291324271a26142517051a921a6219670957091707350974021303210917560949264957392735273907350734271a26142519231a6217621532160215021967095705470213073203210a281a251602150212130927032709740
private theorem box27489_5_gram5_checked : box27489_5_gram5.checkToFrom row27489Orientation.signs (fun _ => false) box27489_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box27489_5_gram5_run (by decide +kernel)

private def box27489_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_5_gram4_right.bind (run row27489Orientation.signs 9 0x762032106094967021307620609496706072))).map Grid.toRows)
private def box27489_5_gram6_run0 : Option (Grid 12) := box27489_5_gram6_run0Rows.map Grid.ofRows
private theorem box27489_5_gram6_run0_eq : (box27489_5_gram4_right.bind (run row27489Orientation.signs 9 0x762032106094967021307620609496706072)) = box27489_5_gram6_run0 := by decide +kernel

private theorem box27489_5_gram6_run : box27489_5_gram4_right.bind (run row27489Orientation.signs 9 0x762032106094967021307620609496706072) = box27489_5_gram6_run0 :=
  box27489_5_gram6_run0_eq

private def box27489_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_5_gram6_run0 0 0 1 7 (-130553305973661) false).map Grid.toRows)
private def box27489_5_gram6_left : Option (Grid 12) := box27489_5_gram6_leftRows.map Grid.ofRows
private theorem box27489_5_gram6_left_eq : splitChild? row27489Orientation.signs box27489_5_gram6_run0 0 0 1 7 (-130553305973661) false = box27489_5_gram6_left := by decide +kernel

private def box27489_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_5_gram6_run0 0 0 1 7 (-130553305973661) true).map Grid.toRows)
private def box27489_5_gram6_right : Option (Grid 12) := box27489_5_gram6_rightRows.map Grid.ofRows
private theorem box27489_5_gram6_right_eq : splitChild? row27489Orientation.signs box27489_5_gram6_run0 0 0 1 7 (-130553305973661) true = box27489_5_gram6_right := by decide +kernel

private def box27489_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_5_gram6_left.bind (run row27489Orientation.signs 22 0x96baa6b9a9b6a9759764a681a971a751967095407620a17561749573507386726072a7815471827176217310))).map Grid.toRows)
private def box27489_5_gram7_run0 : Option (Grid 12) := box27489_5_gram7_run0Rows.map Grid.ofRows
private theorem box27489_5_gram7_run0_eq : (box27489_5_gram6_left.bind (run row27489Orientation.signs 22 0x96baa6b9a9b6a9759764a681a971a751967095407620a17561749573507386726072a7815471827176217310)) = box27489_5_gram7_run0 := by decide +kernel

private theorem box27489_5_gram7_run : box27489_5_gram6_left.bind (run row27489Orientation.signs 22 0x96baa6b9a9b6a9759764a681a971a751967095407620a17561749573507386726072a7815471827176217310) = box27489_5_gram7_run0 :=
  box27489_5_gram7_run0_eq

def box27489_5_gram7 : Tree 12 := .close 22 0x96baa6b9a9b6a9759764a681a971a751967095407620a17561749573507386726072a7815471827176217310
private theorem box27489_5_gram7_checked : box27489_5_gram7.checkToFrom row27489Orientation.signs (fun _ => false) box27489_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box27489_5_gram7_run (by decide +kernel)

private def box27489_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_5_gram6_right.bind (run row27489Orientation.signs 3 0x926442765471))).map Grid.toRows)
private def box27489_5_gram8_run0 : Option (Grid 12) := box27489_5_gram8_run0Rows.map Grid.ofRows
private theorem box27489_5_gram8_run0_eq : (box27489_5_gram6_right.bind (run row27489Orientation.signs 3 0x926442765471)) = box27489_5_gram8_run0 := by decide +kernel

private theorem box27489_5_gram8_run : box27489_5_gram6_right.bind (run row27489Orientation.signs 3 0x926442765471) = box27489_5_gram8_run0 :=
  box27489_5_gram8_run0_eq

private def box27489_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_5_gram8_run0 0 0 0 7 (64752109805292) false).map Grid.toRows)
private def box27489_5_gram8_left : Option (Grid 12) := box27489_5_gram8_leftRows.map Grid.ofRows
private theorem box27489_5_gram8_left_eq : splitChild? row27489Orientation.signs box27489_5_gram8_run0 0 0 0 7 (64752109805292) false = box27489_5_gram8_left := by decide +kernel

private def box27489_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_5_gram8_run0 0 0 0 7 (64752109805292) true).map Grid.toRows)
private def box27489_5_gram8_right : Option (Grid 12) := box27489_5_gram8_rightRows.map Grid.ofRows
private theorem box27489_5_gram8_right_eq : splitChild? row27489Orientation.signs box27489_5_gram8_run0 0 0 0 7 (64752109805292) true = box27489_5_gram8_right := by decide +kernel

private def box27489_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_5_gram8_left.bind (run row27489Orientation.signs 31 0x9073739290723210329797649264967092704270217021307620321097644271425192316021967076402130762091766094617440719670327076207310))).map Grid.toRows)
private def box27489_5_gram9_run0 : Option (Grid 12) := box27489_5_gram9_run0Rows.map Grid.ofRows
private theorem box27489_5_gram9_run0_eq : (box27489_5_gram8_left.bind (run row27489Orientation.signs 31 0x9073739290723210329797649264967092704270217021307620321097644271425192316021967076402130762091766094617440719670327076207310)) = box27489_5_gram9_run0 := by decide +kernel

private theorem box27489_5_gram9_run : box27489_5_gram8_left.bind (run row27489Orientation.signs 31 0x9073739290723210329797649264967092704270217021307620321097644271425192316021967076402130762091766094617440719670327076207310) = box27489_5_gram9_run0 :=
  box27489_5_gram9_run0_eq

def box27489_5_gram9 : Tree 12 := .close 31 0x9073739290723210329797649264967092704270217021307620321097644271425192316021967076402130762091766094617440719670327076207310
private theorem box27489_5_gram9_checked : box27489_5_gram9.checkToFrom row27489Orientation.signs (fun _ => false) box27489_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box27489_5_gram9_run (by decide +kernel)

private def box27489_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_5_gram8_right.bind (run row27489Orientation.signs 6 0x709697646072967076407620))).map Grid.toRows)
private def box27489_5_gram10_run0 : Option (Grid 12) := box27489_5_gram10_run0Rows.map Grid.ofRows
private theorem box27489_5_gram10_run0_eq : (box27489_5_gram8_right.bind (run row27489Orientation.signs 6 0x709697646072967076407620)) = box27489_5_gram10_run0 := by decide +kernel

private theorem box27489_5_gram10_run : box27489_5_gram8_right.bind (run row27489Orientation.signs 6 0x709697646072967076407620) = box27489_5_gram10_run0 :=
  box27489_5_gram10_run0_eq

def box27489_5_gram10 : Tree 12 := .close 6 0x709697646072967076407620
private theorem box27489_5_gram10_checked : box27489_5_gram10.checkToFrom row27489Orientation.signs (fun _ => false) box27489_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box27489_5_gram10_run (by decide +kernel)

def box27489_5_gram8 : Tree 12 := .split 3 0x926442765471 0 7 (64752109805292) box27489_5_gram9 box27489_5_gram10
private theorem box27489_5_gram8_checked : box27489_5_gram8.checkToFrom row27489Orientation.signs (fun _ => false) box27489_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box27489_5_gram8_run box27489_5_gram8_left_eq box27489_5_gram8_right_eq box27489_5_gram9_checked box27489_5_gram10_checked

def box27489_5_gram6 : Tree 12 := .split 9 0x762032106094967021307620609496706072 1 7 (-130553305973661) box27489_5_gram7 box27489_5_gram8
private theorem box27489_5_gram6_checked : box27489_5_gram6.checkToFrom row27489Orientation.signs (fun _ => false) box27489_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box27489_5_gram6_run box27489_5_gram6_left_eq box27489_5_gram6_right_eq box27489_5_gram7_checked box27489_5_gram8_checked

def box27489_5_gram4 : Tree 12 := .split 3 0x954191745471 0 7 (49495924616090) box27489_5_gram5 box27489_5_gram6
private theorem box27489_5_gram4_checked : box27489_5_gram4.checkToFrom row27489Orientation.signs (fun _ => false) box27489_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box27489_5_gram4_run box27489_5_gram4_left_eq box27489_5_gram4_right_eq box27489_5_gram5_checked box27489_5_gram6_checked

def box27489_5_gram2 : Tree 12 := .split 8 0x50213210213032102130a17532707130 1 7 (-146350322960607) box27489_5_gram3 box27489_5_gram4
private theorem box27489_5_gram2_checked : box27489_5_gram2.checkToFrom row27489Orientation.signs (fun _ => false) box27489_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box27489_5_gram2_run box27489_5_gram2_left_eq box27489_5_gram2_right_eq box27489_5_gram3_checked box27489_5_gram4_checked

private def box27489_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_5_gram1_right.bind (run row27489Orientation.signs 5 0x90646072769096706072))).map Grid.toRows)
private def box27489_5_gram11_run0 : Option (Grid 12) := box27489_5_gram11_run0Rows.map Grid.ofRows
private theorem box27489_5_gram11_run0_eq : (box27489_5_gram1_right.bind (run row27489Orientation.signs 5 0x90646072769096706072)) = box27489_5_gram11_run0 := by decide +kernel

private theorem box27489_5_gram11_run : box27489_5_gram1_right.bind (run row27489Orientation.signs 5 0x90646072769096706072) = box27489_5_gram11_run0 :=
  box27489_5_gram11_run0_eq

def box27489_5_gram11 : Tree 12 := .close 5 0x90646072769096706072
private theorem box27489_5_gram11_checked : box27489_5_gram11.checkToFrom row27489Orientation.signs (fun _ => false) box27489_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box27489_5_gram11_run (by decide +kernel)

def box27489_5_gram1 : Tree 12 := .split 4 0xa781827170417621 0 7 (80008294994494) box27489_5_gram2 box27489_5_gram11
private theorem box27489_5_gram1_checked : box27489_5_gram1.checkToFrom row27489Orientation.signs (fun _ => false) box27489_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27489_5_gram1_run box27489_5_gram1_left_eq box27489_5_gram1_right_eq box27489_5_gram2_checked box27489_5_gram11_checked

private def box27489_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_5_gram0_right.bind (run row27489Orientation.signs 3 0x609496719174))).map Grid.toRows)
private def box27489_5_gram12_run0 : Option (Grid 12) := box27489_5_gram12_run0Rows.map Grid.ofRows
private theorem box27489_5_gram12_run0_eq : (box27489_5_gram0_right.bind (run row27489Orientation.signs 3 0x609496719174)) = box27489_5_gram12_run0 := by decide +kernel

private theorem box27489_5_gram12_run : box27489_5_gram0_right.bind (run row27489Orientation.signs 3 0x609496719174) = box27489_5_gram12_run0 :=
  box27489_5_gram12_run0_eq

private def box27489_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_5_gram12_run0 0 0 0 7 (101286279303834) false).map Grid.toRows)
private def box27489_5_gram12_left : Option (Grid 12) := box27489_5_gram12_leftRows.map Grid.ofRows
private theorem box27489_5_gram12_left_eq : splitChild? row27489Orientation.signs box27489_5_gram12_run0 0 0 0 7 (101286279303834) false = box27489_5_gram12_left := by decide +kernel

private def box27489_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_5_gram12_run0 0 0 0 7 (101286279303834) true).map Grid.toRows)
private def box27489_5_gram12_right : Option (Grid 12) := box27489_5_gram12_rightRows.map Grid.ofRows
private theorem box27489_5_gram12_right_eq : splitChild? row27489Orientation.signs box27489_5_gram12_run0 0 0 0 7 (101286279303834) true = box27489_5_gram12_right := by decide +kernel

private theorem box27489_5_gram13_run : box27489_5_gram12_left.bind (run row27489Orientation.signs 0 0x0) = box27489_5_gram12_left :=
  run_from_zero row27489Orientation.signs 0 box27489_5_gram12_left

private def box27489_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_5_gram12_left 0 0 1 7 (-69132184190017) false).map Grid.toRows)
private def box27489_5_gram13_left : Option (Grid 12) := box27489_5_gram13_leftRows.map Grid.ofRows
private theorem box27489_5_gram13_left_eq : splitChild? row27489Orientation.signs box27489_5_gram12_left 0 0 1 7 (-69132184190017) false = box27489_5_gram13_left := by decide +kernel

private def box27489_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_5_gram12_left 0 0 1 7 (-69132184190017) true).map Grid.toRows)
private def box27489_5_gram13_right : Option (Grid 12) := box27489_5_gram13_rightRows.map Grid.ofRows
private theorem box27489_5_gram13_right_eq : splitChild? row27489Orientation.signs box27489_5_gram12_left 0 0 1 7 (-69132184190017) true = box27489_5_gram13_right := by decide +kernel

private def box27489_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_5_gram13_left.bind (run row27489Orientation.signs 2 0x60949671))).map Grid.toRows)
private def box27489_5_gram14_run0 : Option (Grid 12) := box27489_5_gram14_run0Rows.map Grid.ofRows
private theorem box27489_5_gram14_run0_eq : (box27489_5_gram13_left.bind (run row27489Orientation.signs 2 0x60949671)) = box27489_5_gram14_run0 := by decide +kernel

private theorem box27489_5_gram14_run : box27489_5_gram13_left.bind (run row27489Orientation.signs 2 0x60949671) = box27489_5_gram14_run0 :=
  box27489_5_gram14_run0_eq

private def box27489_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_5_gram14_run0 0 0 0 7 (60134916770760) false).map Grid.toRows)
private def box27489_5_gram14_left : Option (Grid 12) := box27489_5_gram14_leftRows.map Grid.ofRows
private theorem box27489_5_gram14_left_eq : splitChild? row27489Orientation.signs box27489_5_gram14_run0 0 0 0 7 (60134916770760) false = box27489_5_gram14_left := by decide +kernel

private def box27489_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_5_gram14_run0 0 0 0 7 (60134916770760) true).map Grid.toRows)
private def box27489_5_gram14_right : Option (Grid 12) := box27489_5_gram14_rightRows.map Grid.ofRows
private theorem box27489_5_gram14_right_eq : splitChild? row27489Orientation.signs box27489_5_gram14_run0 0 0 0 7 (60134916770760) true = box27489_5_gram14_right := by decide +kernel

private def box27489_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_5_gram14_left.bind (run row27489Orientation.signs 32 0x915295329132954192315210926491644271507142519670547071302130732032106174507370625471762153216021502171302130732032102130327091707310))).map Grid.toRows)
private def box27489_5_gram15_run0 : Option (Grid 12) := box27489_5_gram15_run0Rows.map Grid.ofRows
private theorem box27489_5_gram15_run0_eq : (box27489_5_gram14_left.bind (run row27489Orientation.signs 32 0x915295329132954192315210926491644271507142519670547071302130732032106174507370625471762153216021502171302130732032102130327091707310)) = box27489_5_gram15_run0 := by decide +kernel

private def box27489_5_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_5_gram15_run0.bind (run row27489Orientation.signs 1 0x9152))).map Grid.toRows)
private def box27489_5_gram15_run32 : Option (Grid 12) := box27489_5_gram15_run32Rows.map Grid.ofRows
private theorem box27489_5_gram15_run32_eq : (box27489_5_gram15_run0.bind (run row27489Orientation.signs 1 0x9152)) = box27489_5_gram15_run32 := by decide +kernel

private theorem box27489_5_gram15_run : box27489_5_gram14_left.bind (run row27489Orientation.signs 33 0x915295329132954192315210926491644271507142519670547071302130732032106174507370625471762153216021502171302130732032102130327091707310) = box27489_5_gram15_run32 :=
  run_from_eq row27489Orientation.signs 32 1 0x915295329132954192315210926491644271507142519670547071302130732032106174507370625471762153216021502171302130732032102130327091707310 box27489_5_gram15_run0_eq (box27489_5_gram15_run32_eq)

def box27489_5_gram15 : Tree 12 := .close 33 0x915295329132954192315210926491644271507142519670547071302130732032106174507370625471762153216021502171302130732032102130327091707310
private theorem box27489_5_gram15_checked : box27489_5_gram15.checkToFrom row27489Orientation.signs (fun _ => false) box27489_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box27489_5_gram15_run (by decide +kernel)

private def box27489_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_5_gram14_right.bind (run row27489Orientation.signs 24 0x709697646072706276909670762060727062764060949670764076206094967060727640762060949670762060727640))).map Grid.toRows)
private def box27489_5_gram16_run0 : Option (Grid 12) := box27489_5_gram16_run0Rows.map Grid.ofRows
private theorem box27489_5_gram16_run0_eq : (box27489_5_gram14_right.bind (run row27489Orientation.signs 24 0x709697646072706276909670762060727062764060949670764076206094967060727640762060949670762060727640)) = box27489_5_gram16_run0 := by decide +kernel

private theorem box27489_5_gram16_run : box27489_5_gram14_right.bind (run row27489Orientation.signs 24 0x709697646072706276909670762060727062764060949670764076206094967060727640762060949670762060727640) = box27489_5_gram16_run0 :=
  box27489_5_gram16_run0_eq

def box27489_5_gram16 : Tree 12 := .close 24 0x709697646072706276909670762060727062764060949670764076206094967060727640762060949670762060727640
private theorem box27489_5_gram16_checked : box27489_5_gram16.checkToFrom row27489Orientation.signs (fun _ => false) box27489_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box27489_5_gram16_run (by decide +kernel)

def box27489_5_gram14 : Tree 12 := .split 2 0x60949671 0 7 (60134916770760) box27489_5_gram15 box27489_5_gram16
private theorem box27489_5_gram14_checked : box27489_5_gram14.checkToFrom row27489Orientation.signs (fun _ => false) box27489_5_gram13_left = true :=
  Tree.checkToFrom_split_eq box27489_5_gram14_run box27489_5_gram14_left_eq box27489_5_gram14_right_eq box27489_5_gram15_checked box27489_5_gram16_checked

private def box27489_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_5_gram13_right.bind (run row27489Orientation.signs 10 0x3120327073107062602121606094967176419170))).map Grid.toRows)
private def box27489_5_gram17_run0 : Option (Grid 12) := box27489_5_gram17_run0Rows.map Grid.ofRows
private theorem box27489_5_gram17_run0_eq : (box27489_5_gram13_right.bind (run row27489Orientation.signs 10 0x3120327073107062602121606094967176419170)) = box27489_5_gram17_run0 := by decide +kernel

private theorem box27489_5_gram17_run : box27489_5_gram13_right.bind (run row27489Orientation.signs 10 0x3120327073107062602121606094967176419170) = box27489_5_gram17_run0 :=
  box27489_5_gram17_run0_eq

def box27489_5_gram17 : Tree 12 := .close 10 0x3120327073107062602121606094967176419170
private theorem box27489_5_gram17_checked : box27489_5_gram17.checkToFrom row27489Orientation.signs (fun _ => false) box27489_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box27489_5_gram17_run (by decide +kernel)

def box27489_5_gram13 : Tree 12 := .split 0 0x0 1 7 (-69132184190017) box27489_5_gram14 box27489_5_gram17
private theorem box27489_5_gram13_checked : box27489_5_gram13.checkToFrom row27489Orientation.signs (fun _ => false) box27489_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box27489_5_gram13_run box27489_5_gram13_left_eq box27489_5_gram13_right_eq box27489_5_gram14_checked box27489_5_gram17_checked

private def box27489_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_5_gram12_right.bind (run row27489Orientation.signs 5 0x97609640607270627640))).map Grid.toRows)
private def box27489_5_gram18_run0 : Option (Grid 12) := box27489_5_gram18_run0Rows.map Grid.ofRows
private theorem box27489_5_gram18_run0_eq : (box27489_5_gram12_right.bind (run row27489Orientation.signs 5 0x97609640607270627640)) = box27489_5_gram18_run0 := by decide +kernel

private theorem box27489_5_gram18_run : box27489_5_gram12_right.bind (run row27489Orientation.signs 5 0x97609640607270627640) = box27489_5_gram18_run0 :=
  box27489_5_gram18_run0_eq

def box27489_5_gram18 : Tree 12 := .close 5 0x97609640607270627640
private theorem box27489_5_gram18_checked : box27489_5_gram18.checkToFrom row27489Orientation.signs (fun _ => false) box27489_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box27489_5_gram18_run (by decide +kernel)

def box27489_5_gram12 : Tree 12 := .split 3 0x609496719174 0 7 (101286279303834) box27489_5_gram13 box27489_5_gram18
private theorem box27489_5_gram12_checked : box27489_5_gram12.checkToFrom row27489Orientation.signs (fun _ => false) box27489_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27489_5_gram12_run box27489_5_gram12_left_eq box27489_5_gram12_right_eq box27489_5_gram13_checked box27489_5_gram18_checked

def box27489_5_gram0 : Tree 12 := .split 2 0x32102150 1 7 (-114756288986715) box27489_5_gram1 box27489_5_gram12
private theorem box27489_5_gram0_checked : box27489_5_gram0.checkToFrom row27489Orientation.signs (fun _ => false) box27489_5_start = true :=
  Tree.checkToFrom_split_eq box27489_5_gram0_run box27489_5_gram0_left_eq box27489_5_gram0_right_eq box27489_5_gram1_checked box27489_5_gram12_checked

def box27489_5 : CoherenceTree 12 := .box box27489_5_gram0

theorem box27489_5_checked : box27489_5.withAngles row27489Pattern row27489Orientation.signs row27489Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27489Pattern) (s := row27489Orientation.signs) (cuts := row27489Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27489_5_gram0)
    box27489_5_start_eq box27489_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

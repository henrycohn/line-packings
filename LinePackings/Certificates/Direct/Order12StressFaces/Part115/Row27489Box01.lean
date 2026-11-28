module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27489 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27489_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27489Pattern row27489Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27489_1_start : Option (Grid 12) := box27489_1_startRows.map Grid.ofRows
private theorem box27489_1_start_eq : (some (angleStart row27489Pattern row27489Cuts (204157319045446, 204526754952379))) = box27489_1_start := by decide +kernel

private theorem box27489_1_gram0_run : box27489_1_start.bind (run row27489Orientation.signs 0 0x0) = box27489_1_start :=
  run_from_zero row27489Orientation.signs 0 box27489_1_start

private def box27489_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_1_start 0 0 1 7 (-112005162850217) false).map Grid.toRows)
private def box27489_1_gram0_left : Option (Grid 12) := box27489_1_gram0_leftRows.map Grid.ofRows
private theorem box27489_1_gram0_left_eq : splitChild? row27489Orientation.signs box27489_1_start 0 0 1 7 (-112005162850217) false = box27489_1_gram0_left := by decide +kernel

private def box27489_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_1_start 0 0 1 7 (-112005162850217) true).map Grid.toRows)
private def box27489_1_gram0_right : Option (Grid 12) := box27489_1_gram0_rightRows.map Grid.ofRows
private theorem box27489_1_gram0_right_eq : splitChild? row27489Orientation.signs box27489_1_start 0 0 1 7 (-112005162850217) true = box27489_1_gram0_right := by decide +kernel

private def box27489_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_1_gram0_left.bind (run row27489Orientation.signs 4 0xa781827170417621))).map Grid.toRows)
private def box27489_1_gram1_run0 : Option (Grid 12) := box27489_1_gram1_run0Rows.map Grid.ofRows
private theorem box27489_1_gram1_run0_eq : (box27489_1_gram0_left.bind (run row27489Orientation.signs 4 0xa781827170417621)) = box27489_1_gram1_run0 := by decide +kernel

private theorem box27489_1_gram1_run : box27489_1_gram0_left.bind (run row27489Orientation.signs 4 0xa781827170417621) = box27489_1_gram1_run0 :=
  box27489_1_gram1_run0_eq

private def box27489_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_1_gram1_run0 0 0 0 7 (80365004038790) false).map Grid.toRows)
private def box27489_1_gram1_left : Option (Grid 12) := box27489_1_gram1_leftRows.map Grid.ofRows
private theorem box27489_1_gram1_left_eq : splitChild? row27489Orientation.signs box27489_1_gram1_run0 0 0 0 7 (80365004038790) false = box27489_1_gram1_left := by decide +kernel

private def box27489_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_1_gram1_run0 0 0 0 7 (80365004038790) true).map Grid.toRows)
private def box27489_1_gram1_right : Option (Grid 12) := box27489_1_gram1_rightRows.map Grid.ofRows
private theorem box27489_1_gram1_right_eq : splitChild? row27489Orientation.signs box27489_1_gram1_run0 0 0 0 7 (80365004038790) true = box27489_1_gram1_right := by decide +kernel

private def box27489_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_1_gram1_left.bind (run row27489Orientation.signs 9 0x321021303210213032102130a17532707130))).map Grid.toRows)
private def box27489_1_gram2_run0 : Option (Grid 12) := box27489_1_gram2_run0Rows.map Grid.ofRows
private theorem box27489_1_gram2_run0_eq : (box27489_1_gram1_left.bind (run row27489Orientation.signs 9 0x321021303210213032102130a17532707130)) = box27489_1_gram2_run0 := by decide +kernel

private theorem box27489_1_gram2_run : box27489_1_gram1_left.bind (run row27489Orientation.signs 9 0x321021303210213032102130a17532707130) = box27489_1_gram2_run0 :=
  box27489_1_gram2_run0_eq

private def box27489_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_1_gram2_run0 0 0 1 7 (-148288878815409) false).map Grid.toRows)
private def box27489_1_gram2_left : Option (Grid 12) := box27489_1_gram2_leftRows.map Grid.ofRows
private theorem box27489_1_gram2_left_eq : splitChild? row27489Orientation.signs box27489_1_gram2_run0 0 0 1 7 (-148288878815409) false = box27489_1_gram2_left := by decide +kernel

private def box27489_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_1_gram2_run0 0 0 1 7 (-148288878815409) true).map Grid.toRows)
private def box27489_1_gram2_right : Option (Grid 12) := box27489_1_gram2_rightRows.map Grid.ofRows
private theorem box27489_1_gram2_right_eq : splitChild? row27489Orientation.signs box27489_1_gram2_run0 0 0 1 7 (-148288878815409) true = box27489_1_gram2_right := by decide +kernel

private def box27489_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_1_gram2_left.bind (run row27489Orientation.signs 32 0xa162a152a6b1a2b1a281b2612130321061ba5287a175b165b5a2b162a681a281a751854186218521652121303210a175617421738672a781547182713271a75176217310))).map Grid.toRows)
private def box27489_1_gram3_run0 : Option (Grid 12) := box27489_1_gram3_run0Rows.map Grid.ofRows
private theorem box27489_1_gram3_run0_eq : (box27489_1_gram2_left.bind (run row27489Orientation.signs 32 0xa162a152a6b1a2b1a281b2612130321061ba5287a175b165b5a2b162a681a281a751854186218521652121303210a175617421738672a781547182713271a75176217310)) = box27489_1_gram3_run0 := by decide +kernel

private def box27489_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_1_gram3_run0.bind (run row27489Orientation.signs 2 0xa162a152))).map Grid.toRows)
private def box27489_1_gram3_run32 : Option (Grid 12) := box27489_1_gram3_run32Rows.map Grid.ofRows
private theorem box27489_1_gram3_run32_eq : (box27489_1_gram3_run0.bind (run row27489Orientation.signs 2 0xa162a152)) = box27489_1_gram3_run32 := by decide +kernel

private theorem box27489_1_gram3_run : box27489_1_gram2_left.bind (run row27489Orientation.signs 34 0xa162a152a6b1a2b1a281b2612130321061ba5287a175b165b5a2b162a681a281a751854186218521652121303210a175617421738672a781547182713271a75176217310) = box27489_1_gram3_run32 :=
  run_from_eq row27489Orientation.signs 32 2 0xa162a152a6b1a2b1a281b2612130321061ba5287a175b165b5a2b162a681a281a751854186218521652121303210a175617421738672a781547182713271a75176217310 box27489_1_gram3_run0_eq (box27489_1_gram3_run32_eq)

def box27489_1_gram3 : Tree 12 := .close 34 0xa162a152a6b1a2b1a281b2612130321061ba5287a175b165b5a2b162a681a281a751854186218521652121303210a175617421738672a781547182713271a75176217310
private theorem box27489_1_gram3_checked : box27489_1_gram3.checkToFrom row27489Orientation.signs (fun _ => false) box27489_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box27489_1_gram3_run (by decide +kernel)

private def box27489_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_1_gram2_right.bind (run row27489Orientation.signs 3 0x954191745471))).map Grid.toRows)
private def box27489_1_gram4_run0 : Option (Grid 12) := box27489_1_gram4_run0Rows.map Grid.ofRows
private theorem box27489_1_gram4_run0_eq : (box27489_1_gram2_right.bind (run row27489Orientation.signs 3 0x954191745471)) = box27489_1_gram4_run0 := by decide +kernel

private theorem box27489_1_gram4_run : box27489_1_gram2_right.bind (run row27489Orientation.signs 3 0x954191745471) = box27489_1_gram4_run0 :=
  box27489_1_gram4_run0_eq

private def box27489_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_1_gram4_run0 0 0 0 7 (47522869134215) false).map Grid.toRows)
private def box27489_1_gram4_left : Option (Grid 12) := box27489_1_gram4_leftRows.map Grid.ofRows
private theorem box27489_1_gram4_left_eq : splitChild? row27489Orientation.signs box27489_1_gram4_run0 0 0 0 7 (47522869134215) false = box27489_1_gram4_left := by decide +kernel

private def box27489_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_1_gram4_run0 0 0 0 7 (47522869134215) true).map Grid.toRows)
private def box27489_1_gram4_right : Option (Grid 12) := box27489_1_gram4_rightRows.map Grid.ofRows
private theorem box27489_1_gram4_right_eq : splitChild? row27489Orientation.signs box27489_1_gram4_run0 0 0 0 7 (47522869134215) true = box27489_1_gram4_right := by decide +kernel

private def box27489_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_1_gram4_left.bind (run row27489Orientation.signs 32 0xa192a1529132a2613210a6b9a9b692649273527342714251a921a62153219670547021307320612032109175609492649073a281428142517621602150219670957054702130732032105073a2519231602150212130504192703270917097407320))).map Grid.toRows)
private def box27489_1_gram5_run0 : Option (Grid 12) := box27489_1_gram5_run0Rows.map Grid.ofRows
private theorem box27489_1_gram5_run0_eq : (box27489_1_gram4_left.bind (run row27489Orientation.signs 32 0xa192a1529132a2613210a6b9a9b692649273527342714251a921a62153219670547021307320612032109175609492649073a281428142517621602150219670957054702130732032105073a2519231602150212130504192703270917097407320)) = box27489_1_gram5_run0 := by decide +kernel

private def box27489_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_1_gram5_run0.bind (run row27489Orientation.signs 17 0xa192a1529132a2613210a6b9a9b692649273527342714251a921a621532196705470))).map Grid.toRows)
private def box27489_1_gram5_run32 : Option (Grid 12) := box27489_1_gram5_run32Rows.map Grid.ofRows
private theorem box27489_1_gram5_run32_eq : (box27489_1_gram5_run0.bind (run row27489Orientation.signs 17 0xa192a1529132a2613210a6b9a9b692649273527342714251a921a621532196705470)) = box27489_1_gram5_run32 := by decide +kernel

private theorem box27489_1_gram5_run : box27489_1_gram4_left.bind (run row27489Orientation.signs 49 0xa192a1529132a2613210a6b9a9b692649273527342714251a921a62153219670547021307320612032109175609492649073a281428142517621602150219670957054702130732032105073a2519231602150212130504192703270917097407320) = box27489_1_gram5_run32 :=
  run_from_eq row27489Orientation.signs 32 17 0xa192a1529132a2613210a6b9a9b692649273527342714251a921a62153219670547021307320612032109175609492649073a281428142517621602150219670957054702130732032105073a2519231602150212130504192703270917097407320 box27489_1_gram5_run0_eq (box27489_1_gram5_run32_eq)

def box27489_1_gram5 : Tree 12 := .close 49 0xa192a1529132a2613210a6b9a9b692649273527342714251a921a62153219670547021307320612032109175609492649073a281428142517621602150219670957054702130732032105073a2519231602150212130504192703270917097407320
private theorem box27489_1_gram5_checked : box27489_1_gram5.checkToFrom row27489Orientation.signs (fun _ => false) box27489_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box27489_1_gram5_run (by decide +kernel)

private def box27489_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_1_gram4_right.bind (run row27489Orientation.signs 23 0x32102130321042769764926450219670213076203210427660727640213076206094967076206094967060723270))).map Grid.toRows)
private def box27489_1_gram6_run0 : Option (Grid 12) := box27489_1_gram6_run0Rows.map Grid.ofRows
private theorem box27489_1_gram6_run0_eq : (box27489_1_gram4_right.bind (run row27489Orientation.signs 23 0x32102130321042769764926450219670213076203210427660727640213076206094967076206094967060723270)) = box27489_1_gram6_run0 := by decide +kernel

private theorem box27489_1_gram6_run : box27489_1_gram4_right.bind (run row27489Orientation.signs 23 0x32102130321042769764926450219670213076203210427660727640213076206094967076206094967060723270) = box27489_1_gram6_run0 :=
  box27489_1_gram6_run0_eq

private def box27489_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_1_gram6_run0 0 0 1 7 (-130147020832813) false).map Grid.toRows)
private def box27489_1_gram6_left : Option (Grid 12) := box27489_1_gram6_leftRows.map Grid.ofRows
private theorem box27489_1_gram6_left_eq : splitChild? row27489Orientation.signs box27489_1_gram6_run0 0 0 1 7 (-130147020832813) false = box27489_1_gram6_left := by decide +kernel

private def box27489_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_1_gram6_run0 0 0 1 7 (-130147020832813) true).map Grid.toRows)
private def box27489_1_gram6_right : Option (Grid 12) := box27489_1_gram6_rightRows.map Grid.ofRows
private theorem box27489_1_gram6_right_eq : splitChild? row27489Orientation.signs box27489_1_gram6_run0 0 0 1 7 (-130147020832813) true = box27489_1_gram6_right := by decide +kernel

private def box27489_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_1_gram6_left.bind (run row27489Orientation.signs 32 0xa95292a1a281a2619261967091709760954021307620321096baa6b9a9b69176609461749073a681a281a9713261a7514051504150219670637091702130762063979176a17563946094617497649573907386726072a781547182713271762143707310))).map Grid.toRows)
private def box27489_1_gram7_run0 : Option (Grid 12) := box27489_1_gram7_run0Rows.map Grid.ofRows
private theorem box27489_1_gram7_run0_eq : (box27489_1_gram6_left.bind (run row27489Orientation.signs 32 0xa95292a1a281a2619261967091709760954021307620321096baa6b9a9b69176609461749073a681a281a9713261a7514051504150219670637091702130762063979176a17563946094617497649573907386726072a781547182713271762143707310)) = box27489_1_gram7_run0 := by decide +kernel

private def box27489_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_1_gram7_run0.bind (run row27489Orientation.signs 18 0xa95292a1a281a2619261967091709760954021307620321096baa6b9a9b6917660946174))).map Grid.toRows)
private def box27489_1_gram7_run32 : Option (Grid 12) := box27489_1_gram7_run32Rows.map Grid.ofRows
private theorem box27489_1_gram7_run32_eq : (box27489_1_gram7_run0.bind (run row27489Orientation.signs 18 0xa95292a1a281a2619261967091709760954021307620321096baa6b9a9b6917660946174)) = box27489_1_gram7_run32 := by decide +kernel

private theorem box27489_1_gram7_run : box27489_1_gram6_left.bind (run row27489Orientation.signs 50 0xa95292a1a281a2619261967091709760954021307620321096baa6b9a9b69176609461749073a681a281a9713261a7514051504150219670637091702130762063979176a17563946094617497649573907386726072a781547182713271762143707310) = box27489_1_gram7_run32 :=
  run_from_eq row27489Orientation.signs 32 18 0xa95292a1a281a2619261967091709760954021307620321096baa6b9a9b69176609461749073a681a281a9713261a7514051504150219670637091702130762063979176a17563946094617497649573907386726072a781547182713271762143707310 box27489_1_gram7_run0_eq (box27489_1_gram7_run32_eq)

def box27489_1_gram7 : Tree 12 := .close 50 0xa95292a1a281a2619261967091709760954021307620321096baa6b9a9b69176609461749073a681a281a9713261a7514051504150219670637091702130762063979176a17563946094617497649573907386726072a781547182713271762143707310
private theorem box27489_1_gram7_checked : box27489_1_gram7.checkToFrom row27489Orientation.signs (fun _ => false) box27489_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box27489_1_gram7_run (by decide +kernel)

private def box27489_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_1_gram6_right.bind (run row27489Orientation.signs 6 0x435092644251923191765471))).map Grid.toRows)
private def box27489_1_gram8_run0 : Option (Grid 12) := box27489_1_gram8_run0Rows.map Grid.ofRows
private theorem box27489_1_gram8_run0_eq : (box27489_1_gram6_right.bind (run row27489Orientation.signs 6 0x435092644251923191765471)) = box27489_1_gram8_run0 := by decide +kernel

private theorem box27489_1_gram8_run : box27489_1_gram6_right.bind (run row27489Orientation.signs 6 0x435092644251923191765471) = box27489_1_gram8_run0 :=
  box27489_1_gram8_run0_eq

private def box27489_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_1_gram8_run0 0 0 0 7 (63943936586502) false).map Grid.toRows)
private def box27489_1_gram8_left : Option (Grid 12) := box27489_1_gram8_leftRows.map Grid.ofRows
private theorem box27489_1_gram8_left_eq : splitChild? row27489Orientation.signs box27489_1_gram8_run0 0 0 0 7 (63943936586502) false = box27489_1_gram8_left := by decide +kernel

private def box27489_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_1_gram8_run0 0 0 0 7 (63943936586502) true).map Grid.toRows)
private def box27489_1_gram8_right : Option (Grid 12) := box27489_1_gram8_rightRows.map Grid.ofRows
private theorem box27489_1_gram8_right_eq : splitChild? row27489Orientation.signs box27489_1_gram8_run0 0 0 0 7 (63943936586502) true = box27489_1_gram8_right := by decide +kernel

private def box27489_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_1_gram8_left.bind (run row27489Orientation.signs 27 0x632132909230612032106397609290723261637092702170213076206120639763946094617497649264407196704270327076207310))).map Grid.toRows)
private def box27489_1_gram9_run0 : Option (Grid 12) := box27489_1_gram9_run0Rows.map Grid.ofRows
private theorem box27489_1_gram9_run0_eq : (box27489_1_gram8_left.bind (run row27489Orientation.signs 27 0x632132909230612032106397609290723261637092702170213076206120639763946094617497649264407196704270327076207310)) = box27489_1_gram9_run0 := by decide +kernel

private theorem box27489_1_gram9_run : box27489_1_gram8_left.bind (run row27489Orientation.signs 27 0x632132909230612032106397609290723261637092702170213076206120639763946094617497649264407196704270327076207310) = box27489_1_gram9_run0 :=
  box27489_1_gram9_run0_eq

def box27489_1_gram9 : Tree 12 := .close 27 0x632132909230612032106397609290723261637092702170213076206120639763946094617497649264407196704270327076207310
private theorem box27489_1_gram9_checked : box27489_1_gram9.checkToFrom row27489Orientation.signs (fun _ => false) box27489_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box27489_1_gram9_run (by decide +kernel)

private def box27489_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_1_gram8_right.bind (run row27489Orientation.signs 6 0x967496729762927076407620))).map Grid.toRows)
private def box27489_1_gram10_run0 : Option (Grid 12) := box27489_1_gram10_run0Rows.map Grid.ofRows
private theorem box27489_1_gram10_run0_eq : (box27489_1_gram8_right.bind (run row27489Orientation.signs 6 0x967496729762927076407620)) = box27489_1_gram10_run0 := by decide +kernel

private theorem box27489_1_gram10_run : box27489_1_gram8_right.bind (run row27489Orientation.signs 6 0x967496729762927076407620) = box27489_1_gram10_run0 :=
  box27489_1_gram10_run0_eq

def box27489_1_gram10 : Tree 12 := .close 6 0x967496729762927076407620
private theorem box27489_1_gram10_checked : box27489_1_gram10.checkToFrom row27489Orientation.signs (fun _ => false) box27489_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box27489_1_gram10_run (by decide +kernel)

def box27489_1_gram8 : Tree 12 := .split 6 0x435092644251923191765471 0 7 (63943936586502) box27489_1_gram9 box27489_1_gram10
private theorem box27489_1_gram8_checked : box27489_1_gram8.checkToFrom row27489Orientation.signs (fun _ => false) box27489_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box27489_1_gram8_run box27489_1_gram8_left_eq box27489_1_gram8_right_eq box27489_1_gram9_checked box27489_1_gram10_checked

def box27489_1_gram6 : Tree 12 := .split 23 0x32102130321042769764926450219670213076203210427660727640213076206094967076206094967060723270 1 7 (-130147020832813) box27489_1_gram7 box27489_1_gram8
private theorem box27489_1_gram6_checked : box27489_1_gram6.checkToFrom row27489Orientation.signs (fun _ => false) box27489_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box27489_1_gram6_run box27489_1_gram6_left_eq box27489_1_gram6_right_eq box27489_1_gram7_checked box27489_1_gram8_checked

def box27489_1_gram4 : Tree 12 := .split 3 0x954191745471 0 7 (47522869134215) box27489_1_gram5 box27489_1_gram6
private theorem box27489_1_gram4_checked : box27489_1_gram4.checkToFrom row27489Orientation.signs (fun _ => false) box27489_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box27489_1_gram4_run box27489_1_gram4_left_eq box27489_1_gram4_right_eq box27489_1_gram5_checked box27489_1_gram6_checked

def box27489_1_gram2 : Tree 12 := .split 9 0x321021303210213032102130a17532707130 1 7 (-148288878815409) box27489_1_gram3 box27489_1_gram4
private theorem box27489_1_gram2_checked : box27489_1_gram2.checkToFrom row27489Orientation.signs (fun _ => false) box27489_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27489_1_gram2_run box27489_1_gram2_left_eq box27489_1_gram2_right_eq box27489_1_gram3_checked box27489_1_gram4_checked

private def box27489_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_1_gram1_right.bind (run row27489Orientation.signs 7 0x7690967076407620609496706072))).map Grid.toRows)
private def box27489_1_gram11_run0 : Option (Grid 12) := box27489_1_gram11_run0Rows.map Grid.ofRows
private theorem box27489_1_gram11_run0_eq : (box27489_1_gram1_right.bind (run row27489Orientation.signs 7 0x7690967076407620609496706072)) = box27489_1_gram11_run0 := by decide +kernel

private theorem box27489_1_gram11_run : box27489_1_gram1_right.bind (run row27489Orientation.signs 7 0x7690967076407620609496706072) = box27489_1_gram11_run0 :=
  box27489_1_gram11_run0_eq

def box27489_1_gram11 : Tree 12 := .close 7 0x7690967076407620609496706072
private theorem box27489_1_gram11_checked : box27489_1_gram11.checkToFrom row27489Orientation.signs (fun _ => false) box27489_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box27489_1_gram11_run (by decide +kernel)

def box27489_1_gram1 : Tree 12 := .split 4 0xa781827170417621 0 7 (80365004038790) box27489_1_gram2 box27489_1_gram11
private theorem box27489_1_gram1_checked : box27489_1_gram1.checkToFrom row27489Orientation.signs (fun _ => false) box27489_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27489_1_gram1_run box27489_1_gram1_left_eq box27489_1_gram1_right_eq box27489_1_gram2_checked box27489_1_gram11_checked

private def box27489_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_1_gram0_right.bind (run row27489Orientation.signs 5 0x32106094967121609174))).map Grid.toRows)
private def box27489_1_gram12_run0 : Option (Grid 12) := box27489_1_gram12_run0Rows.map Grid.ofRows
private theorem box27489_1_gram12_run0_eq : (box27489_1_gram0_right.bind (run row27489Orientation.signs 5 0x32106094967121609174)) = box27489_1_gram12_run0 := by decide +kernel

private theorem box27489_1_gram12_run : box27489_1_gram0_right.bind (run row27489Orientation.signs 5 0x32106094967121609174) = box27489_1_gram12_run0 :=
  box27489_1_gram12_run0_eq

private def box27489_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_1_gram12_run0 0 0 0 7 (85921274927300) false).map Grid.toRows)
private def box27489_1_gram12_left : Option (Grid 12) := box27489_1_gram12_leftRows.map Grid.ofRows
private theorem box27489_1_gram12_left_eq : splitChild? row27489Orientation.signs box27489_1_gram12_run0 0 0 0 7 (85921274927300) false = box27489_1_gram12_left := by decide +kernel

private def box27489_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_1_gram12_run0 0 0 0 7 (85921274927300) true).map Grid.toRows)
private def box27489_1_gram12_right : Option (Grid 12) := box27489_1_gram12_rightRows.map Grid.ofRows
private theorem box27489_1_gram12_right_eq : splitChild? row27489Orientation.signs box27489_1_gram12_run0 0 0 0 7 (85921274927300) true = box27489_1_gram12_right := by decide +kernel

private theorem box27489_1_gram13_run : box27489_1_gram12_left.bind (run row27489Orientation.signs 0 0x0) = box27489_1_gram12_left :=
  run_from_zero row27489Orientation.signs 0 box27489_1_gram12_left

private def box27489_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_1_gram12_left 0 0 1 7 (-65744366799136) false).map Grid.toRows)
private def box27489_1_gram13_left : Option (Grid 12) := box27489_1_gram13_leftRows.map Grid.ofRows
private theorem box27489_1_gram13_left_eq : splitChild? row27489Orientation.signs box27489_1_gram12_left 0 0 1 7 (-65744366799136) false = box27489_1_gram13_left := by decide +kernel

private def box27489_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_1_gram12_left 0 0 1 7 (-65744366799136) true).map Grid.toRows)
private def box27489_1_gram13_right : Option (Grid 12) := box27489_1_gram13_rightRows.map Grid.ofRows
private theorem box27489_1_gram13_right_eq : splitChild? row27489Orientation.signs box27489_1_gram12_left 0 0 1 7 (-65744366799136) true = box27489_1_gram13_right := by decide +kernel

private def box27489_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_1_gram13_left.bind (run row27489Orientation.signs 4 0x6094967154717641))).map Grid.toRows)
private def box27489_1_gram14_run0 : Option (Grid 12) := box27489_1_gram14_run0Rows.map Grid.ofRows
private theorem box27489_1_gram14_run0_eq : (box27489_1_gram13_left.bind (run row27489Orientation.signs 4 0x6094967154717641)) = box27489_1_gram14_run0 := by decide +kernel

private theorem box27489_1_gram14_run : box27489_1_gram13_left.bind (run row27489Orientation.signs 4 0x6094967154717641) = box27489_1_gram14_run0 :=
  box27489_1_gram14_run0_eq

private def box27489_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_1_gram14_run0 0 0 0 7 (50301004578470) false).map Grid.toRows)
private def box27489_1_gram14_left : Option (Grid 12) := box27489_1_gram14_leftRows.map Grid.ofRows
private theorem box27489_1_gram14_left_eq : splitChild? row27489Orientation.signs box27489_1_gram14_run0 0 0 0 7 (50301004578470) false = box27489_1_gram14_left := by decide +kernel

private def box27489_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_1_gram14_run0 0 0 0 7 (50301004578470) true).map Grid.toRows)
private def box27489_1_gram14_right : Option (Grid 12) := box27489_1_gram14_rightRows.map Grid.ofRows
private theorem box27489_1_gram14_right_eq : splitChild? row27489Orientation.signs box27489_1_gram14_run0 0 0 0 7 (50301004578470) true = box27489_1_gram14_right := by decide +kernel

private def box27489_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_1_gram14_left.bind (run row27489Orientation.signs 14 0x51707130732032105071705150212130509795413270917097407310))).map Grid.toRows)
private def box27489_1_gram15_run0 : Option (Grid 12) := box27489_1_gram15_run0Rows.map Grid.ofRows
private theorem box27489_1_gram15_run0_eq : (box27489_1_gram14_left.bind (run row27489Orientation.signs 14 0x51707130732032105071705150212130509795413270917097407310)) = box27489_1_gram15_run0 := by decide +kernel

private theorem box27489_1_gram15_run : box27489_1_gram14_left.bind (run row27489Orientation.signs 14 0x51707130732032105071705150212130509795413270917097407310) = box27489_1_gram15_run0 :=
  box27489_1_gram15_run0_eq

def box27489_1_gram15 : Tree 12 := .close 14 0x51707130732032105071705150212130509795413270917097407310
private theorem box27489_1_gram15_checked : box27489_1_gram15.checkToFrom row27489Orientation.signs (fun _ => false) box27489_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box27489_1_gram15_run (by decide +kernel)

private def box27489_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_1_gram14_right.bind (run row27489Orientation.signs 32 0x2130321092702130509732959764954196703210976492649164925396702160321042769176617497649264954196702130762042769176617460729670764076203210609496702130762060946072967132707620))).map Grid.toRows)
private def box27489_1_gram16_run0 : Option (Grid 12) := box27489_1_gram16_run0Rows.map Grid.ofRows
private theorem box27489_1_gram16_run0_eq : (box27489_1_gram14_right.bind (run row27489Orientation.signs 32 0x2130321092702130509732959764954196703210976492649164925396702160321042769176617497649264954196702130762042769176617460729670764076203210609496702130762060946072967132707620)) = box27489_1_gram16_run0 := by decide +kernel

private def box27489_1_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_1_gram16_run0.bind (run row27489Orientation.signs 11 0x21303210927021305097329597649541967032109764))).map Grid.toRows)
private def box27489_1_gram16_run32 : Option (Grid 12) := box27489_1_gram16_run32Rows.map Grid.ofRows
private theorem box27489_1_gram16_run32_eq : (box27489_1_gram16_run0.bind (run row27489Orientation.signs 11 0x21303210927021305097329597649541967032109764)) = box27489_1_gram16_run32 := by decide +kernel

private theorem box27489_1_gram16_run : box27489_1_gram14_right.bind (run row27489Orientation.signs 43 0x2130321092702130509732959764954196703210976492649164925396702160321042769176617497649264954196702130762042769176617460729670764076203210609496702130762060946072967132707620) = box27489_1_gram16_run32 :=
  run_from_eq row27489Orientation.signs 32 11 0x2130321092702130509732959764954196703210976492649164925396702160321042769176617497649264954196702130762042769176617460729670764076203210609496702130762060946072967132707620 box27489_1_gram16_run0_eq (box27489_1_gram16_run32_eq)

private def box27489_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_1_gram16_run32 0 0 1 7 (-88874764824677) false).map Grid.toRows)
private def box27489_1_gram16_left : Option (Grid 12) := box27489_1_gram16_leftRows.map Grid.ofRows
private theorem box27489_1_gram16_left_eq : splitChild? row27489Orientation.signs box27489_1_gram16_run32 0 0 1 7 (-88874764824677) false = box27489_1_gram16_left := by decide +kernel

private def box27489_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_1_gram16_run32 0 0 1 7 (-88874764824677) true).map Grid.toRows)
private def box27489_1_gram16_right : Option (Grid 12) := box27489_1_gram16_rightRows.map Grid.ofRows
private theorem box27489_1_gram16_right_eq : splitChild? row27489Orientation.signs box27489_1_gram16_run32 0 0 1 7 (-88874764824677) true = box27489_1_gram16_right := by decide +kernel

private def box27489_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_1_gram16_left.bind (run row27489Orientation.signs 32 0x974097307320731032107096907660949764607270624051762176909670213076203210509790763295976492647062427153216021967076409540213076206120321052973295609492644271405153216021502195402130321052975097329595415021954021303210329595715471502121303210))).map Grid.toRows)
private def box27489_1_gram17_run0 : Option (Grid 12) := box27489_1_gram17_run0Rows.map Grid.ofRows
private theorem box27489_1_gram17_run0_eq : (box27489_1_gram16_left.bind (run row27489Orientation.signs 32 0x974097307320731032107096907660949764607270624051762176909670213076203210509790763295976492647062427153216021967076409540213076206120321052973295609492644271405153216021502195402130321052975097329595415021954021303210329595715471502121303210)) = box27489_1_gram17_run0 := by decide +kernel

private def box27489_1_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_1_gram17_run0.bind (run row27489Orientation.signs 28 0x9740973073207310321070969076609497646072706240517621769096702130762032105097907632959764926470624271532160219670))).map Grid.toRows)
private def box27489_1_gram17_run32 : Option (Grid 12) := box27489_1_gram17_run32Rows.map Grid.ofRows
private theorem box27489_1_gram17_run32_eq : (box27489_1_gram17_run0.bind (run row27489Orientation.signs 28 0x9740973073207310321070969076609497646072706240517621769096702130762032105097907632959764926470624271532160219670)) = box27489_1_gram17_run32 := by decide +kernel

private theorem box27489_1_gram17_run : box27489_1_gram16_left.bind (run row27489Orientation.signs 60 0x974097307320731032107096907660949764607270624051762176909670213076203210509790763295976492647062427153216021967076409540213076206120321052973295609492644271405153216021502195402130321052975097329595415021954021303210329595715471502121303210) = box27489_1_gram17_run32 :=
  run_from_eq row27489Orientation.signs 32 28 0x974097307320731032107096907660949764607270624051762176909670213076203210509790763295976492647062427153216021967076409540213076206120321052973295609492644271405153216021502195402130321052975097329595415021954021303210329595715471502121303210 box27489_1_gram17_run0_eq (box27489_1_gram17_run32_eq)

def box27489_1_gram17 : Tree 12 := .close 60 0x974097307320731032107096907660949764607270624051762176909670213076203210509790763295976492647062427153216021967076409540213076206120321052973295609492644271405153216021502195402130321052975097329595415021954021303210329595715471502121303210
private theorem box27489_1_gram17_checked : box27489_1_gram17.checkToFrom row27489Orientation.signs (fun _ => false) box27489_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box27489_1_gram17_run (by decide +kernel)

private def box27489_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_1_gram16_right.bind (run row27489Orientation.signs 6 0x732073107096607270627641))).map Grid.toRows)
private def box27489_1_gram18_run0 : Option (Grid 12) := box27489_1_gram18_run0Rows.map Grid.ofRows
private theorem box27489_1_gram18_run0_eq : (box27489_1_gram16_right.bind (run row27489Orientation.signs 6 0x732073107096607270627641)) = box27489_1_gram18_run0 := by decide +kernel

private theorem box27489_1_gram18_run : box27489_1_gram16_right.bind (run row27489Orientation.signs 6 0x732073107096607270627641) = box27489_1_gram18_run0 :=
  box27489_1_gram18_run0_eq

def box27489_1_gram18 : Tree 12 := .close 6 0x732073107096607270627641
private theorem box27489_1_gram18_checked : box27489_1_gram18.checkToFrom row27489Orientation.signs (fun _ => false) box27489_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box27489_1_gram18_run (by decide +kernel)

def box27489_1_gram16 : Tree 12 := .split 43 0x2130321092702130509732959764954196703210976492649164925396702160321042769176617497649264954196702130762042769176617460729670764076203210609496702130762060946072967132707620 1 7 (-88874764824677) box27489_1_gram17 box27489_1_gram18
private theorem box27489_1_gram16_checked : box27489_1_gram16.checkToFrom row27489Orientation.signs (fun _ => false) box27489_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box27489_1_gram16_run box27489_1_gram16_left_eq box27489_1_gram16_right_eq box27489_1_gram17_checked box27489_1_gram18_checked

def box27489_1_gram14 : Tree 12 := .split 4 0x6094967154717641 0 7 (50301004578470) box27489_1_gram15 box27489_1_gram16
private theorem box27489_1_gram14_checked : box27489_1_gram14.checkToFrom row27489Orientation.signs (fun _ => false) box27489_1_gram13_left = true :=
  Tree.checkToFrom_split_eq box27489_1_gram14_run box27489_1_gram14_left_eq box27489_1_gram14_right_eq box27489_1_gram15_checked box27489_1_gram16_checked

private def box27489_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_1_gram13_right.bind (run row27489Orientation.signs 5 0x76212130764132707310))).map Grid.toRows)
private def box27489_1_gram19_run0 : Option (Grid 12) := box27489_1_gram19_run0Rows.map Grid.ofRows
private theorem box27489_1_gram19_run0_eq : (box27489_1_gram13_right.bind (run row27489Orientation.signs 5 0x76212130764132707310)) = box27489_1_gram19_run0 := by decide +kernel

private theorem box27489_1_gram19_run : box27489_1_gram13_right.bind (run row27489Orientation.signs 5 0x76212130764132707310) = box27489_1_gram19_run0 :=
  box27489_1_gram19_run0_eq

def box27489_1_gram19 : Tree 12 := .close 5 0x76212130764132707310
private theorem box27489_1_gram19_checked : box27489_1_gram19.checkToFrom row27489Orientation.signs (fun _ => false) box27489_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box27489_1_gram19_run (by decide +kernel)

def box27489_1_gram13 : Tree 12 := .split 0 0x0 1 7 (-65744366799136) box27489_1_gram14 box27489_1_gram19
private theorem box27489_1_gram13_checked : box27489_1_gram13.checkToFrom row27489Orientation.signs (fun _ => false) box27489_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box27489_1_gram13_run box27489_1_gram13_left_eq box27489_1_gram13_right_eq box27489_1_gram14_checked box27489_1_gram19_checked

private def box27489_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_1_gram12_right.bind (run row27489Orientation.signs 6 0x706276909670607270627640))).map Grid.toRows)
private def box27489_1_gram20_run0 : Option (Grid 12) := box27489_1_gram20_run0Rows.map Grid.ofRows
private theorem box27489_1_gram20_run0_eq : (box27489_1_gram12_right.bind (run row27489Orientation.signs 6 0x706276909670607270627640)) = box27489_1_gram20_run0 := by decide +kernel

private theorem box27489_1_gram20_run : box27489_1_gram12_right.bind (run row27489Orientation.signs 6 0x706276909670607270627640) = box27489_1_gram20_run0 :=
  box27489_1_gram20_run0_eq

def box27489_1_gram20 : Tree 12 := .close 6 0x706276909670607270627640
private theorem box27489_1_gram20_checked : box27489_1_gram20.checkToFrom row27489Orientation.signs (fun _ => false) box27489_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box27489_1_gram20_run (by decide +kernel)

def box27489_1_gram12 : Tree 12 := .split 5 0x32106094967121609174 0 7 (85921274927300) box27489_1_gram13 box27489_1_gram20
private theorem box27489_1_gram12_checked : box27489_1_gram12.checkToFrom row27489Orientation.signs (fun _ => false) box27489_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27489_1_gram12_run box27489_1_gram12_left_eq box27489_1_gram12_right_eq box27489_1_gram13_checked box27489_1_gram20_checked

def box27489_1_gram0 : Tree 12 := .split 0 0x0 1 7 (-112005162850217) box27489_1_gram1 box27489_1_gram12
private theorem box27489_1_gram0_checked : box27489_1_gram0.checkToFrom row27489Orientation.signs (fun _ => false) box27489_1_start = true :=
  Tree.checkToFrom_split_eq box27489_1_gram0_run box27489_1_gram0_left_eq box27489_1_gram0_right_eq box27489_1_gram1_checked box27489_1_gram12_checked

def box27489_1 : CoherenceTree 12 := .box box27489_1_gram0

theorem box27489_1_checked : box27489_1.withAngles row27489Pattern row27489Orientation.signs row27489Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27489Pattern) (s := row27489Orientation.signs) (cuts := row27489Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27489_1_gram0)
    box27489_1_start_eq box27489_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

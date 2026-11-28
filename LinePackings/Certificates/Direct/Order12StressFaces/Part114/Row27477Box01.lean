module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27477 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27477_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27477Pattern row27477Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27477_1_start : Option (Grid 12) := box27477_1_startRows.map Grid.ofRows
private theorem box27477_1_start_eq : (some (angleStart row27477Pattern row27477Cuts (204157319045446, 204526754952379))) = box27477_1_start := by decide +kernel

private theorem box27477_1_gram0_run : box27477_1_start.bind (run row27477Orientation.signs 0 0x0) = box27477_1_start :=
  run_from_zero row27477Orientation.signs 0 box27477_1_start

private def box27477_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_1_start 0 0 1 7 (-112005162850217) false).map Grid.toRows)
private def box27477_1_gram0_left : Option (Grid 12) := box27477_1_gram0_leftRows.map Grid.ofRows
private theorem box27477_1_gram0_left_eq : splitChild? row27477Orientation.signs box27477_1_start 0 0 1 7 (-112005162850217) false = box27477_1_gram0_left := by decide +kernel

private def box27477_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_1_start 0 0 1 7 (-112005162850217) true).map Grid.toRows)
private def box27477_1_gram0_right : Option (Grid 12) := box27477_1_gram0_rightRows.map Grid.ofRows
private theorem box27477_1_gram0_right_eq : splitChild? row27477Orientation.signs box27477_1_start 0 0 1 7 (-112005162850217) true = box27477_1_gram0_right := by decide +kernel

private def box27477_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_1_gram0_left.bind (run row27477Orientation.signs 2 0x70417621))).map Grid.toRows)
private def box27477_1_gram1_run0 : Option (Grid 12) := box27477_1_gram1_run0Rows.map Grid.ofRows
private theorem box27477_1_gram1_run0_eq : (box27477_1_gram0_left.bind (run row27477Orientation.signs 2 0x70417621)) = box27477_1_gram1_run0 := by decide +kernel

private theorem box27477_1_gram1_run : box27477_1_gram0_left.bind (run row27477Orientation.signs 2 0x70417621) = box27477_1_gram1_run0 :=
  box27477_1_gram1_run0_eq

private def box27477_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_1_gram1_run0 0 0 0 7 (80365004038790) false).map Grid.toRows)
private def box27477_1_gram1_left : Option (Grid 12) := box27477_1_gram1_leftRows.map Grid.ofRows
private theorem box27477_1_gram1_left_eq : splitChild? row27477Orientation.signs box27477_1_gram1_run0 0 0 0 7 (80365004038790) false = box27477_1_gram1_left := by decide +kernel

private def box27477_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_1_gram1_run0 0 0 0 7 (80365004038790) true).map Grid.toRows)
private def box27477_1_gram1_right : Option (Grid 12) := box27477_1_gram1_rightRows.map Grid.ofRows
private theorem box27477_1_gram1_right_eq : splitChild? row27477Orientation.signs box27477_1_gram1_run0 0 0 0 7 (80365004038790) true = box27477_1_gram1_right := by decide +kernel

private def box27477_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_1_gram1_left.bind (run row27477Orientation.signs 8 0x32106021502121303210213032707130))).map Grid.toRows)
private def box27477_1_gram2_run0 : Option (Grid 12) := box27477_1_gram2_run0Rows.map Grid.ofRows
private theorem box27477_1_gram2_run0_eq : (box27477_1_gram1_left.bind (run row27477Orientation.signs 8 0x32106021502121303210213032707130)) = box27477_1_gram2_run0 := by decide +kernel

private theorem box27477_1_gram2_run : box27477_1_gram1_left.bind (run row27477Orientation.signs 8 0x32106021502121303210213032707130) = box27477_1_gram2_run0 :=
  box27477_1_gram2_run0_eq

private def box27477_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_1_gram2_run0 0 0 1 7 (-148288878815409) false).map Grid.toRows)
private def box27477_1_gram2_left : Option (Grid 12) := box27477_1_gram2_leftRows.map Grid.ofRows
private theorem box27477_1_gram2_left_eq : splitChild? row27477Orientation.signs box27477_1_gram2_run0 0 0 1 7 (-148288878815409) false = box27477_1_gram2_left := by decide +kernel

private def box27477_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_1_gram2_run0 0 0 1 7 (-148288878815409) true).map Grid.toRows)
private def box27477_1_gram2_right : Option (Grid 12) := box27477_1_gram2_rightRows.map Grid.ofRows
private theorem box27477_1_gram2_right_eq : splitChild? row27477Orientation.signs box27477_1_gram2_run0 0 0 1 7 (-148288878815409) true = box27477_1_gram2_right := by decide +kernel

private def box27477_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_1_gram2_left.bind (run row27477Orientation.signs 32 0x619391629132963192316321213032106394617492649173765342814251963173216321532196704350213032106174917321737653637254718271327176217310))).map Grid.toRows)
private def box27477_1_gram3_run0 : Option (Grid 12) := box27477_1_gram3_run0Rows.map Grid.ofRows
private theorem box27477_1_gram3_run0_eq : (box27477_1_gram2_left.bind (run row27477Orientation.signs 32 0x619391629132963192316321213032106394617492649173765342814251963173216321532196704350213032106174917321737653637254718271327176217310)) = box27477_1_gram3_run0 := by decide +kernel

private def box27477_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_1_gram3_run0.bind (run row27477Orientation.signs 1 0x6193))).map Grid.toRows)
private def box27477_1_gram3_run32 : Option (Grid 12) := box27477_1_gram3_run32Rows.map Grid.ofRows
private theorem box27477_1_gram3_run32_eq : (box27477_1_gram3_run0.bind (run row27477Orientation.signs 1 0x6193)) = box27477_1_gram3_run32 := by decide +kernel

private theorem box27477_1_gram3_run : box27477_1_gram2_left.bind (run row27477Orientation.signs 33 0x619391629132963192316321213032106394617492649173765342814251963173216321532196704350213032106174917321737653637254718271327176217310) = box27477_1_gram3_run32 :=
  run_from_eq row27477Orientation.signs 32 1 0x619391629132963192316321213032106394617492649173765342814251963173216321532196704350213032106174917321737653637254718271327176217310 box27477_1_gram3_run0_eq (box27477_1_gram3_run32_eq)

def box27477_1_gram3 : Tree 12 := .close 33 0x619391629132963192316321213032106394617492649173765342814251963173216321532196704350213032106174917321737653637254718271327176217310
private theorem box27477_1_gram3_checked : box27477_1_gram3.checkToFrom row27477Orientation.signs (fun _ => false) box27477_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box27477_1_gram3_run (by decide +kernel)

private def box27477_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_1_gram2_right.bind (run row27477Orientation.signs 3 0x957491745471))).map Grid.toRows)
private def box27477_1_gram4_run0 : Option (Grid 12) := box27477_1_gram4_run0Rows.map Grid.ofRows
private theorem box27477_1_gram4_run0_eq : (box27477_1_gram2_right.bind (run row27477Orientation.signs 3 0x957491745471)) = box27477_1_gram4_run0 := by decide +kernel

private theorem box27477_1_gram4_run : box27477_1_gram2_right.bind (run row27477Orientation.signs 3 0x957491745471) = box27477_1_gram4_run0 :=
  box27477_1_gram4_run0_eq

private def box27477_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_1_gram4_run0 0 0 0 7 (47522869134215) false).map Grid.toRows)
private def box27477_1_gram4_left : Option (Grid 12) := box27477_1_gram4_leftRows.map Grid.ofRows
private theorem box27477_1_gram4_left_eq : splitChild? row27477Orientation.signs box27477_1_gram4_run0 0 0 0 7 (47522869134215) false = box27477_1_gram4_left := by decide +kernel

private def box27477_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_1_gram4_run0 0 0 0 7 (47522869134215) true).map Grid.toRows)
private def box27477_1_gram4_right : Option (Grid 12) := box27477_1_gram4_rightRows.map Grid.ofRows
private theorem box27477_1_gram4_right_eq : splitChild? row27477Orientation.signs box27477_1_gram4_run0 0 0 0 7 (47522869134215) true = box27477_1_gram4_right := by decide +kernel

private def box27477_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_1_gram4_left.bind (run row27477Orientation.signs 32 0x916361926372916291327690967063946094926492739073427142517621602196705470437097407130213073203210602121303210923150212130927032709170))).map Grid.toRows)
private def box27477_1_gram5_run0 : Option (Grid 12) := box27477_1_gram5_run0Rows.map Grid.ofRows
private theorem box27477_1_gram5_run0_eq : (box27477_1_gram4_left.bind (run row27477Orientation.signs 32 0x916361926372916291327690967063946094926492739073427142517621602196705470437097407130213073203210602121303210923150212130927032709170)) = box27477_1_gram5_run0 := by decide +kernel

private def box27477_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_1_gram5_run0.bind (run row27477Orientation.signs 1 0x9163))).map Grid.toRows)
private def box27477_1_gram5_run32 : Option (Grid 12) := box27477_1_gram5_run32Rows.map Grid.ofRows
private theorem box27477_1_gram5_run32_eq : (box27477_1_gram5_run0.bind (run row27477Orientation.signs 1 0x9163)) = box27477_1_gram5_run32 := by decide +kernel

private theorem box27477_1_gram5_run : box27477_1_gram4_left.bind (run row27477Orientation.signs 33 0x916361926372916291327690967063946094926492739073427142517621602196705470437097407130213073203210602121303210923150212130927032709170) = box27477_1_gram5_run32 :=
  run_from_eq row27477Orientation.signs 32 1 0x916361926372916291327690967063946094926492739073427142517621602196705470437097407130213073203210602121303210923150212130927032709170 box27477_1_gram5_run0_eq (box27477_1_gram5_run32_eq)

def box27477_1_gram5 : Tree 12 := .close 33 0x916361926372916291327690967063946094926492739073427142517621602196705470437097407130213073203210602121303210923150212130927032709170
private theorem box27477_1_gram5_checked : box27477_1_gram5.checkToFrom row27477Orientation.signs (fun _ => false) box27477_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box27477_1_gram5_run (by decide +kernel)

private def box27477_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_1_gram4_right.bind (run row27477Orientation.signs 20 0x32104276976496709240213076203210427660727640213076206094967076206094967060723270))).map Grid.toRows)
private def box27477_1_gram6_run0 : Option (Grid 12) := box27477_1_gram6_run0Rows.map Grid.ofRows
private theorem box27477_1_gram6_run0_eq : (box27477_1_gram4_right.bind (run row27477Orientation.signs 20 0x32104276976496709240213076203210427660727640213076206094967076206094967060723270)) = box27477_1_gram6_run0 := by decide +kernel

private theorem box27477_1_gram6_run : box27477_1_gram4_right.bind (run row27477Orientation.signs 20 0x32104276976496709240213076203210427660727640213076206094967076206094967060723270) = box27477_1_gram6_run0 :=
  box27477_1_gram6_run0_eq

private def box27477_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_1_gram6_run0 0 0 1 7 (-130147020832813) false).map Grid.toRows)
private def box27477_1_gram6_left : Option (Grid 12) := box27477_1_gram6_leftRows.map Grid.ofRows
private theorem box27477_1_gram6_left_eq : splitChild? row27477Orientation.signs box27477_1_gram6_run0 0 0 1 7 (-130147020832813) false = box27477_1_gram6_left := by decide +kernel

private def box27477_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_1_gram6_run0 0 0 1 7 (-130147020832813) true).map Grid.toRows)
private def box27477_1_gram6_right : Option (Grid 12) := box27477_1_gram6_rightRows.map Grid.ofRows
private theorem box27477_1_gram6_right_eq : splitChild? row27477Orientation.signs box27477_1_gram6_run0 0 0 1 7 (-130147020832813) true = box27477_1_gram6_right := by decide +kernel

private def box27477_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_1_gram6_left.bind (run row27477Orientation.signs 32 0x1093907391639072913232616321927021303210639791756174976492647062326192317690967095402130762032106397427660949764907332614251967063702130762063979176639460946174976490735073607254713271762143707310))).map Grid.toRows)
private def box27477_1_gram7_run0 : Option (Grid 12) := box27477_1_gram7_run0Rows.map Grid.ofRows
private theorem box27477_1_gram7_run0_eq : (box27477_1_gram6_left.bind (run row27477Orientation.signs 32 0x1093907391639072913232616321927021303210639791756174976492647062326192317690967095402130762032106397427660949764907332614251967063702130762063979176639460946174976490735073607254713271762143707310)) = box27477_1_gram7_run0 := by decide +kernel

private def box27477_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_1_gram7_run0.bind (run row27477Orientation.signs 17 0x10939073916390729132326163219270213032106397917561749764926470623261))).map Grid.toRows)
private def box27477_1_gram7_run32 : Option (Grid 12) := box27477_1_gram7_run32Rows.map Grid.ofRows
private theorem box27477_1_gram7_run32_eq : (box27477_1_gram7_run0.bind (run row27477Orientation.signs 17 0x10939073916390729132326163219270213032106397917561749764926470623261)) = box27477_1_gram7_run32 := by decide +kernel

private theorem box27477_1_gram7_run : box27477_1_gram6_left.bind (run row27477Orientation.signs 49 0x1093907391639072913232616321927021303210639791756174976492647062326192317690967095402130762032106397427660949764907332614251967063702130762063979176639460946174976490735073607254713271762143707310) = box27477_1_gram7_run32 :=
  run_from_eq row27477Orientation.signs 32 17 0x1093907391639072913232616321927021303210639791756174976492647062326192317690967095402130762032106397427660949764907332614251967063702130762063979176639460946174976490735073607254713271762143707310 box27477_1_gram7_run0_eq (box27477_1_gram7_run32_eq)

def box27477_1_gram7 : Tree 12 := .close 49 0x1093907391639072913232616321927021303210639791756174976492647062326192317690967095402130762032106397427660949764907332614251967063702130762063979176639460946174976490735073607254713271762143707310
private theorem box27477_1_gram7_checked : box27477_1_gram7.checkToFrom row27477Orientation.signs (fun _ => false) box27477_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box27477_1_gram7_run (by decide +kernel)

private def box27477_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_1_gram6_right.bind (run row27477Orientation.signs 7 0x4350926442519231917661745471))).map Grid.toRows)
private def box27477_1_gram8_run0 : Option (Grid 12) := box27477_1_gram8_run0Rows.map Grid.ofRows
private theorem box27477_1_gram8_run0_eq : (box27477_1_gram6_right.bind (run row27477Orientation.signs 7 0x4350926442519231917661745471)) = box27477_1_gram8_run0 := by decide +kernel

private theorem box27477_1_gram8_run : box27477_1_gram6_right.bind (run row27477Orientation.signs 7 0x4350926442519231917661745471) = box27477_1_gram8_run0 :=
  box27477_1_gram8_run0_eq

private def box27477_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_1_gram8_run0 0 0 0 7 (63943936586502) false).map Grid.toRows)
private def box27477_1_gram8_left : Option (Grid 12) := box27477_1_gram8_leftRows.map Grid.ofRows
private theorem box27477_1_gram8_left_eq : splitChild? row27477Orientation.signs box27477_1_gram8_run0 0 0 0 7 (63943936586502) false = box27477_1_gram8_left := by decide +kernel

private def box27477_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_1_gram8_run0 0 0 0 7 (63943936586502) true).map Grid.toRows)
private def box27477_1_gram8_right : Option (Grid 12) := box27477_1_gram8_rightRows.map Grid.ofRows
private theorem box27477_1_gram8_right_eq : splitChild? row27477Orientation.signs box27477_1_gram8_run0 0 0 0 7 (63943936586502) true = box27477_1_gram8_right := by decide +kernel

private def box27477_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_1_gram8_left.bind (run row27477Orientation.signs 27 0x632132909230612032106397609290723261637092702170213076206120639763946094617497649264407196704270327076207310))).map Grid.toRows)
private def box27477_1_gram9_run0 : Option (Grid 12) := box27477_1_gram9_run0Rows.map Grid.ofRows
private theorem box27477_1_gram9_run0_eq : (box27477_1_gram8_left.bind (run row27477Orientation.signs 27 0x632132909230612032106397609290723261637092702170213076206120639763946094617497649264407196704270327076207310)) = box27477_1_gram9_run0 := by decide +kernel

private theorem box27477_1_gram9_run : box27477_1_gram8_left.bind (run row27477Orientation.signs 27 0x632132909230612032106397609290723261637092702170213076206120639763946094617497649264407196704270327076207310) = box27477_1_gram9_run0 :=
  box27477_1_gram9_run0_eq

def box27477_1_gram9 : Tree 12 := .close 27 0x632132909230612032106397609290723261637092702170213076206120639763946094617497649264407196704270327076207310
private theorem box27477_1_gram9_checked : box27477_1_gram9.checkToFrom row27477Orientation.signs (fun _ => false) box27477_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box27477_1_gram9_run (by decide +kernel)

private def box27477_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_1_gram8_right.bind (run row27477Orientation.signs 6 0x967496729762927076407620))).map Grid.toRows)
private def box27477_1_gram10_run0 : Option (Grid 12) := box27477_1_gram10_run0Rows.map Grid.ofRows
private theorem box27477_1_gram10_run0_eq : (box27477_1_gram8_right.bind (run row27477Orientation.signs 6 0x967496729762927076407620)) = box27477_1_gram10_run0 := by decide +kernel

private theorem box27477_1_gram10_run : box27477_1_gram8_right.bind (run row27477Orientation.signs 6 0x967496729762927076407620) = box27477_1_gram10_run0 :=
  box27477_1_gram10_run0_eq

def box27477_1_gram10 : Tree 12 := .close 6 0x967496729762927076407620
private theorem box27477_1_gram10_checked : box27477_1_gram10.checkToFrom row27477Orientation.signs (fun _ => false) box27477_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box27477_1_gram10_run (by decide +kernel)

def box27477_1_gram8 : Tree 12 := .split 7 0x4350926442519231917661745471 0 7 (63943936586502) box27477_1_gram9 box27477_1_gram10
private theorem box27477_1_gram8_checked : box27477_1_gram8.checkToFrom row27477Orientation.signs (fun _ => false) box27477_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box27477_1_gram8_run box27477_1_gram8_left_eq box27477_1_gram8_right_eq box27477_1_gram9_checked box27477_1_gram10_checked

def box27477_1_gram6 : Tree 12 := .split 20 0x32104276976496709240213076203210427660727640213076206094967076206094967060723270 1 7 (-130147020832813) box27477_1_gram7 box27477_1_gram8
private theorem box27477_1_gram6_checked : box27477_1_gram6.checkToFrom row27477Orientation.signs (fun _ => false) box27477_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box27477_1_gram6_run box27477_1_gram6_left_eq box27477_1_gram6_right_eq box27477_1_gram7_checked box27477_1_gram8_checked

def box27477_1_gram4 : Tree 12 := .split 3 0x957491745471 0 7 (47522869134215) box27477_1_gram5 box27477_1_gram6
private theorem box27477_1_gram4_checked : box27477_1_gram4.checkToFrom row27477Orientation.signs (fun _ => false) box27477_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box27477_1_gram4_run box27477_1_gram4_left_eq box27477_1_gram4_right_eq box27477_1_gram5_checked box27477_1_gram6_checked

def box27477_1_gram2 : Tree 12 := .split 8 0x32106021502121303210213032707130 1 7 (-148288878815409) box27477_1_gram3 box27477_1_gram4
private theorem box27477_1_gram2_checked : box27477_1_gram2.checkToFrom row27477Orientation.signs (fun _ => false) box27477_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27477_1_gram2_run box27477_1_gram2_left_eq box27477_1_gram2_right_eq box27477_1_gram3_checked box27477_1_gram4_checked

private def box27477_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_1_gram1_right.bind (run row27477Orientation.signs 7 0x7690967076407620609496706072))).map Grid.toRows)
private def box27477_1_gram11_run0 : Option (Grid 12) := box27477_1_gram11_run0Rows.map Grid.ofRows
private theorem box27477_1_gram11_run0_eq : (box27477_1_gram1_right.bind (run row27477Orientation.signs 7 0x7690967076407620609496706072)) = box27477_1_gram11_run0 := by decide +kernel

private theorem box27477_1_gram11_run : box27477_1_gram1_right.bind (run row27477Orientation.signs 7 0x7690967076407620609496706072) = box27477_1_gram11_run0 :=
  box27477_1_gram11_run0_eq

def box27477_1_gram11 : Tree 12 := .close 7 0x7690967076407620609496706072
private theorem box27477_1_gram11_checked : box27477_1_gram11.checkToFrom row27477Orientation.signs (fun _ => false) box27477_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box27477_1_gram11_run (by decide +kernel)

def box27477_1_gram1 : Tree 12 := .split 2 0x70417621 0 7 (80365004038790) box27477_1_gram2 box27477_1_gram11
private theorem box27477_1_gram1_checked : box27477_1_gram1.checkToFrom row27477Orientation.signs (fun _ => false) box27477_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27477_1_gram1_run box27477_1_gram1_left_eq box27477_1_gram1_right_eq box27477_1_gram2_checked box27477_1_gram11_checked

private def box27477_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_1_gram0_right.bind (run row27477Orientation.signs 6 0x321060949174967176517641))).map Grid.toRows)
private def box27477_1_gram12_run0 : Option (Grid 12) := box27477_1_gram12_run0Rows.map Grid.ofRows
private theorem box27477_1_gram12_run0_eq : (box27477_1_gram0_right.bind (run row27477Orientation.signs 6 0x321060949174967176517641)) = box27477_1_gram12_run0 := by decide +kernel

private theorem box27477_1_gram12_run : box27477_1_gram0_right.bind (run row27477Orientation.signs 6 0x321060949174967176517641) = box27477_1_gram12_run0 :=
  box27477_1_gram12_run0_eq

private def box27477_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_1_gram12_run0 0 0 0 7 (73448905347928) false).map Grid.toRows)
private def box27477_1_gram12_left : Option (Grid 12) := box27477_1_gram12_leftRows.map Grid.ofRows
private theorem box27477_1_gram12_left_eq : splitChild? row27477Orientation.signs box27477_1_gram12_run0 0 0 0 7 (73448905347928) false = box27477_1_gram12_left := by decide +kernel

private def box27477_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_1_gram12_run0 0 0 0 7 (73448905347928) true).map Grid.toRows)
private def box27477_1_gram12_right : Option (Grid 12) := box27477_1_gram12_rightRows.map Grid.ofRows
private theorem box27477_1_gram12_right_eq : splitChild? row27477Orientation.signs box27477_1_gram12_run0 0 0 0 7 (73448905347928) true = box27477_1_gram12_right := by decide +kernel

private def box27477_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_1_gram12_left.bind (run row27477Orientation.signs 19 0x7130732032106094967021303210609476216021967021303210602121303210213032707310))).map Grid.toRows)
private def box27477_1_gram13_run0 : Option (Grid 12) := box27477_1_gram13_run0Rows.map Grid.ofRows
private theorem box27477_1_gram13_run0_eq : (box27477_1_gram12_left.bind (run row27477Orientation.signs 19 0x7130732032106094967021303210609476216021967021303210602121303210213032707310)) = box27477_1_gram13_run0 := by decide +kernel

private theorem box27477_1_gram13_run : box27477_1_gram12_left.bind (run row27477Orientation.signs 19 0x7130732032106094967021303210609476216021967021303210602121303210213032707310) = box27477_1_gram13_run0 :=
  box27477_1_gram13_run0_eq

private def box27477_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_1_gram13_run0 0 0 1 7 (-73055639118569) false).map Grid.toRows)
private def box27477_1_gram13_left : Option (Grid 12) := box27477_1_gram13_leftRows.map Grid.ofRows
private theorem box27477_1_gram13_left_eq : splitChild? row27477Orientation.signs box27477_1_gram13_run0 0 0 1 7 (-73055639118569) false = box27477_1_gram13_left := by decide +kernel

private def box27477_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_1_gram13_run0 0 0 1 7 (-73055639118569) true).map Grid.toRows)
private def box27477_1_gram13_right : Option (Grid 12) := box27477_1_gram13_rightRows.map Grid.ofRows
private theorem box27477_1_gram13_right_eq : splitChild? row27477Orientation.signs box27477_1_gram13_run0 0 0 1 7 (-73055639118569) true = box27477_1_gram13_right := by decide +kernel

private def box27477_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_1_gram13_left.bind (run row27477Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27477_1_gram14_run0 : Option (Grid 12) := box27477_1_gram14_run0Rows.map Grid.ofRows
private theorem box27477_1_gram14_run0_eq : (box27477_1_gram13_left.bind (run row27477Orientation.signs 1 0x5471)) = box27477_1_gram14_run0 := by decide +kernel

private theorem box27477_1_gram14_run : box27477_1_gram13_left.bind (run row27477Orientation.signs 1 0x5471) = box27477_1_gram14_run0 :=
  box27477_1_gram14_run0_eq

private def box27477_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_1_gram14_run0 0 0 0 7 (44064819788784) false).map Grid.toRows)
private def box27477_1_gram14_left : Option (Grid 12) := box27477_1_gram14_leftRows.map Grid.ofRows
private theorem box27477_1_gram14_left_eq : splitChild? row27477Orientation.signs box27477_1_gram14_run0 0 0 0 7 (44064819788784) false = box27477_1_gram14_left := by decide +kernel

private def box27477_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_1_gram14_run0 0 0 0 7 (44064819788784) true).map Grid.toRows)
private def box27477_1_gram14_right : Option (Grid 12) := box27477_1_gram14_rightRows.map Grid.ofRows
private theorem box27477_1_gram14_right_eq : splitChild? row27477Orientation.signs box27477_1_gram14_run0 0 0 0 7 (44064819788784) true = box27477_1_gram14_right := by decide +kernel

private def box27477_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_1_gram14_left.bind (run row27477Orientation.signs 4 0x7031713073207310))).map Grid.toRows)
private def box27477_1_gram15_run0 : Option (Grid 12) := box27477_1_gram15_run0Rows.map Grid.ofRows
private theorem box27477_1_gram15_run0_eq : (box27477_1_gram14_left.bind (run row27477Orientation.signs 4 0x7031713073207310)) = box27477_1_gram15_run0 := by decide +kernel

private theorem box27477_1_gram15_run : box27477_1_gram14_left.bind (run row27477Orientation.signs 4 0x7031713073207310) = box27477_1_gram15_run0 :=
  box27477_1_gram15_run0_eq

def box27477_1_gram15 : Tree 12 := .close 4 0x7031713073207310
private theorem box27477_1_gram15_checked : box27477_1_gram15.checkToFrom row27477Orientation.signs (fun _ => false) box27477_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box27477_1_gram15_run (by decide +kernel)

private def box27477_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_1_gram14_right.bind (run row27477Orientation.signs 32 0x76937692967263729762736232619231769096702130321063979076609497649163632160217690967021307320321063979076639460946174976491644361762163216021769096702130732032109176907661749764926476216021967021303210617442517621602121306174637243703270764076207310))).map Grid.toRows)
private def box27477_1_gram16_run0 : Option (Grid 12) := box27477_1_gram16_run0Rows.map Grid.ofRows
private theorem box27477_1_gram16_run0_eq : (box27477_1_gram14_right.bind (run row27477Orientation.signs 32 0x76937692967263729762736232619231769096702130321063979076609497649163632160217690967021307320321063979076639460946174976491644361762163216021769096702130732032109176907661749764926476216021967021303210617442517621602121306174637243703270764076207310)) = box27477_1_gram16_run0 := by decide +kernel

private def box27477_1_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_1_gram16_run0.bind (run row27477Orientation.signs 30 0x769376929672637297627362326192317690967021303210639790766094976491636321602176909670213073203210639790766394609461749764))).map Grid.toRows)
private def box27477_1_gram16_run32 : Option (Grid 12) := box27477_1_gram16_run32Rows.map Grid.ofRows
private theorem box27477_1_gram16_run32_eq : (box27477_1_gram16_run0.bind (run row27477Orientation.signs 30 0x769376929672637297627362326192317690967021303210639790766094976491636321602176909670213073203210639790766394609461749764)) = box27477_1_gram16_run32 := by decide +kernel

private theorem box27477_1_gram16_run : box27477_1_gram14_right.bind (run row27477Orientation.signs 62 0x76937692967263729762736232619231769096702130321063979076609497649163632160217690967021307320321063979076639460946174976491644361762163216021769096702130732032109176907661749764926476216021967021303210617442517621602121306174637243703270764076207310) = box27477_1_gram16_run32 :=
  run_from_eq row27477Orientation.signs 32 30 0x76937692967263729762736232619231769096702130321063979076609497649163632160217690967021307320321063979076639460946174976491644361762163216021769096702130732032109176907661749764926476216021967021303210617442517621602121306174637243703270764076207310 box27477_1_gram16_run0_eq (box27477_1_gram16_run32_eq)

def box27477_1_gram16 : Tree 12 := .close 62 0x76937692967263729762736232619231769096702130321063979076609497649163632160217690967021307320321063979076639460946174976491644361762163216021769096702130732032109176907661749764926476216021967021303210617442517621602121306174637243703270764076207310
private theorem box27477_1_gram16_checked : box27477_1_gram16.checkToFrom row27477Orientation.signs (fun _ => false) box27477_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box27477_1_gram16_run (by decide +kernel)

def box27477_1_gram14 : Tree 12 := .split 1 0x5471 0 7 (44064819788784) box27477_1_gram15 box27477_1_gram16
private theorem box27477_1_gram14_checked : box27477_1_gram14.checkToFrom row27477Orientation.signs (fun _ => false) box27477_1_gram13_left = true :=
  Tree.checkToFrom_split_eq box27477_1_gram14_run box27477_1_gram14_left_eq box27477_1_gram14_right_eq box27477_1_gram15_checked box27477_1_gram16_checked

private def box27477_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_1_gram13_right.bind (run row27477Orientation.signs 11 0x32102176716521656574617476545471764132707310))).map Grid.toRows)
private def box27477_1_gram17_run0 : Option (Grid 12) := box27477_1_gram17_run0Rows.map Grid.ofRows
private theorem box27477_1_gram17_run0_eq : (box27477_1_gram13_right.bind (run row27477Orientation.signs 11 0x32102176716521656574617476545471764132707310)) = box27477_1_gram17_run0 := by decide +kernel

private theorem box27477_1_gram17_run : box27477_1_gram13_right.bind (run row27477Orientation.signs 11 0x32102176716521656574617476545471764132707310) = box27477_1_gram17_run0 :=
  box27477_1_gram17_run0_eq

def box27477_1_gram17 : Tree 12 := .close 11 0x32102176716521656574617476545471764132707310
private theorem box27477_1_gram17_checked : box27477_1_gram17.checkToFrom row27477Orientation.signs (fun _ => false) box27477_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box27477_1_gram17_run (by decide +kernel)

def box27477_1_gram13 : Tree 12 := .split 19 0x7130732032106094967021303210609476216021967021303210602121303210213032707310 1 7 (-73055639118569) box27477_1_gram14 box27477_1_gram17
private theorem box27477_1_gram13_checked : box27477_1_gram13.checkToFrom row27477Orientation.signs (fun _ => false) box27477_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box27477_1_gram13_run box27477_1_gram13_left_eq box27477_1_gram13_right_eq box27477_1_gram14_checked box27477_1_gram17_checked

private def box27477_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_1_gram12_right.bind (run row27477Orientation.signs 7 0x9760762060946072706296717640))).map Grid.toRows)
private def box27477_1_gram18_run0 : Option (Grid 12) := box27477_1_gram18_run0Rows.map Grid.ofRows
private theorem box27477_1_gram18_run0_eq : (box27477_1_gram12_right.bind (run row27477Orientation.signs 7 0x9760762060946072706296717640)) = box27477_1_gram18_run0 := by decide +kernel

private theorem box27477_1_gram18_run : box27477_1_gram12_right.bind (run row27477Orientation.signs 7 0x9760762060946072706296717640) = box27477_1_gram18_run0 :=
  box27477_1_gram18_run0_eq

def box27477_1_gram18 : Tree 12 := .close 7 0x9760762060946072706296717640
private theorem box27477_1_gram18_checked : box27477_1_gram18.checkToFrom row27477Orientation.signs (fun _ => false) box27477_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box27477_1_gram18_run (by decide +kernel)

def box27477_1_gram12 : Tree 12 := .split 6 0x321060949174967176517641 0 7 (73448905347928) box27477_1_gram13 box27477_1_gram18
private theorem box27477_1_gram12_checked : box27477_1_gram12.checkToFrom row27477Orientation.signs (fun _ => false) box27477_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27477_1_gram12_run box27477_1_gram12_left_eq box27477_1_gram12_right_eq box27477_1_gram13_checked box27477_1_gram18_checked

def box27477_1_gram0 : Tree 12 := .split 0 0x0 1 7 (-112005162850217) box27477_1_gram1 box27477_1_gram12
private theorem box27477_1_gram0_checked : box27477_1_gram0.checkToFrom row27477Orientation.signs (fun _ => false) box27477_1_start = true :=
  Tree.checkToFrom_split_eq box27477_1_gram0_run box27477_1_gram0_left_eq box27477_1_gram0_right_eq box27477_1_gram1_checked box27477_1_gram12_checked

def box27477_1 : CoherenceTree 12 := .box box27477_1_gram0

theorem box27477_1_checked : box27477_1.withAngles row27477Pattern row27477Orientation.signs row27477Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27477Pattern) (s := row27477Orientation.signs) (cuts := row27477Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27477_1_gram0)
    box27477_1_start_eq box27477_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

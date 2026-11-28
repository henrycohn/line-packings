module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27489 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27489_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27489Pattern row27489Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27489_2_start : Option (Grid 12) := box27489_2_startRows.map Grid.ofRows
private theorem box27489_2_start_eq : (some (angleStart row27489Pattern row27489Cuts (204526754952379, 204896190859312))) = box27489_2_start := by decide +kernel

private theorem box27489_2_gram0_run : box27489_2_start.bind (run row27489Orientation.signs 0 0x0) = box27489_2_start :=
  run_from_zero row27489Orientation.signs 0 box27489_2_start

private def box27489_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_2_start 0 0 1 7 (-112690954108126) false).map Grid.toRows)
private def box27489_2_gram0_left : Option (Grid 12) := box27489_2_gram0_leftRows.map Grid.ofRows
private theorem box27489_2_gram0_left_eq : splitChild? row27489Orientation.signs box27489_2_start 0 0 1 7 (-112690954108126) false = box27489_2_gram0_left := by decide +kernel

private def box27489_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_2_start 0 0 1 7 (-112690954108126) true).map Grid.toRows)
private def box27489_2_gram0_right : Option (Grid 12) := box27489_2_gram0_rightRows.map Grid.ofRows
private theorem box27489_2_gram0_right_eq : splitChild? row27489Orientation.signs box27489_2_start 0 0 1 7 (-112690954108126) true = box27489_2_gram0_right := by decide +kernel

private def box27489_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_2_gram0_left.bind (run row27489Orientation.signs 4 0xa781827170417621))).map Grid.toRows)
private def box27489_2_gram1_run0 : Option (Grid 12) := box27489_2_gram1_run0Rows.map Grid.ofRows
private theorem box27489_2_gram1_run0_eq : (box27489_2_gram0_left.bind (run row27489Orientation.signs 4 0xa781827170417621)) = box27489_2_gram1_run0 := by decide +kernel

private theorem box27489_2_gram1_run : box27489_2_gram0_left.bind (run row27489Orientation.signs 4 0xa781827170417621) = box27489_2_gram1_run0 :=
  box27489_2_gram1_run0_eq

private def box27489_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_2_gram1_run0 0 0 0 7 (80279733086211) false).map Grid.toRows)
private def box27489_2_gram1_left : Option (Grid 12) := box27489_2_gram1_leftRows.map Grid.ofRows
private theorem box27489_2_gram1_left_eq : splitChild? row27489Orientation.signs box27489_2_gram1_run0 0 0 0 7 (80279733086211) false = box27489_2_gram1_left := by decide +kernel

private def box27489_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_2_gram1_run0 0 0 0 7 (80279733086211) true).map Grid.toRows)
private def box27489_2_gram1_right : Option (Grid 12) := box27489_2_gram1_rightRows.map Grid.ofRows
private theorem box27489_2_gram1_right_eq : splitChild? row27489Orientation.signs box27489_2_gram1_run0 0 0 0 7 (80279733086211) true = box27489_2_gram1_right := by decide +kernel

private def box27489_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_2_gram1_left.bind (run row27489Orientation.signs 8 0x32102130321021303210a17532707130))).map Grid.toRows)
private def box27489_2_gram2_run0 : Option (Grid 12) := box27489_2_gram2_run0Rows.map Grid.ofRows
private theorem box27489_2_gram2_run0_eq : (box27489_2_gram1_left.bind (run row27489Orientation.signs 8 0x32102130321021303210a17532707130)) = box27489_2_gram2_run0 := by decide +kernel

private theorem box27489_2_gram2_run : box27489_2_gram1_left.bind (run row27489Orientation.signs 8 0x32102130321021303210a17532707130) = box27489_2_gram2_run0 :=
  box27489_2_gram2_run0_eq

private def box27489_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_2_gram2_run0 0 0 1 7 (-147811183203274) false).map Grid.toRows)
private def box27489_2_gram2_left : Option (Grid 12) := box27489_2_gram2_leftRows.map Grid.ofRows
private theorem box27489_2_gram2_left_eq : splitChild? row27489Orientation.signs box27489_2_gram2_run0 0 0 1 7 (-147811183203274) false = box27489_2_gram2_left := by decide +kernel

private def box27489_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_2_gram2_run0 0 0 1 7 (-147811183203274) true).map Grid.toRows)
private def box27489_2_gram2_right : Option (Grid 12) := box27489_2_gram2_rightRows.map Grid.ofRows
private theorem box27489_2_gram2_right_eq : splitChild? row27489Orientation.signs box27489_2_gram2_run0 0 0 1 7 (-147811183203274) true = box27489_2_gram2_right := by decide +kernel

private def box27489_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_2_gram2_left.bind (run row27489Orientation.signs 18 0x61baa175b165b162a681a7518621652121303210a17561742173a7818271327176217310))).map Grid.toRows)
private def box27489_2_gram3_run0 : Option (Grid 12) := box27489_2_gram3_run0Rows.map Grid.ofRows
private theorem box27489_2_gram3_run0_eq : (box27489_2_gram2_left.bind (run row27489Orientation.signs 18 0x61baa175b165b162a681a7518621652121303210a17561742173a7818271327176217310)) = box27489_2_gram3_run0 := by decide +kernel

private theorem box27489_2_gram3_run : box27489_2_gram2_left.bind (run row27489Orientation.signs 18 0x61baa175b165b162a681a7518621652121303210a17561742173a7818271327176217310) = box27489_2_gram3_run0 :=
  box27489_2_gram3_run0_eq

def box27489_2_gram3 : Tree 12 := .close 18 0x61baa175b165b162a681a7518621652121303210a17561742173a7818271327176217310
private theorem box27489_2_gram3_checked : box27489_2_gram3.checkToFrom row27489Orientation.signs (fun _ => false) box27489_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box27489_2_gram3_run (by decide +kernel)

private def box27489_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_2_gram2_right.bind (run row27489Orientation.signs 3 0x954191745471))).map Grid.toRows)
private def box27489_2_gram4_run0 : Option (Grid 12) := box27489_2_gram4_run0Rows.map Grid.ofRows
private theorem box27489_2_gram4_run0_eq : (box27489_2_gram2_right.bind (run row27489Orientation.signs 3 0x954191745471)) = box27489_2_gram4_run0 := by decide +kernel

private theorem box27489_2_gram4_run : box27489_2_gram2_right.bind (run row27489Orientation.signs 3 0x954191745471) = box27489_2_gram4_run0 :=
  box27489_2_gram4_run0_eq

private def box27489_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_2_gram4_run0 0 0 0 7 (48016631505048) false).map Grid.toRows)
private def box27489_2_gram4_left : Option (Grid 12) := box27489_2_gram4_leftRows.map Grid.ofRows
private theorem box27489_2_gram4_left_eq : splitChild? row27489Orientation.signs box27489_2_gram4_run0 0 0 0 7 (48016631505048) false = box27489_2_gram4_left := by decide +kernel

private def box27489_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_2_gram4_run0 0 0 0 7 (48016631505048) true).map Grid.toRows)
private def box27489_2_gram4_right : Option (Grid 12) := box27489_2_gram4_rightRows.map Grid.ofRows
private theorem box27489_2_gram4_right_eq : splitChild? row27489Orientation.signs box27489_2_gram4_run0 0 0 0 7 (48016631505048) true = box27489_2_gram4_right := by decide +kernel

private def box27489_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_2_gram4_left.bind (run row27489Orientation.signs 32 0x962096baa6b9a9b66094926492739073a952a2814271a26142517051a921a6216021502196709570735097402130612032106094926495739273527390735073a28142814251963192317621632153216021502196705470213073203210a251602150212130637292703270917097407320))).map Grid.toRows)
private def box27489_2_gram5_run0 : Option (Grid 12) := box27489_2_gram5_run0Rows.map Grid.ofRows
private theorem box27489_2_gram5_run0_eq : (box27489_2_gram4_left.bind (run row27489Orientation.signs 32 0x962096baa6b9a9b66094926492739073a952a2814271a26142517051a921a6216021502196709570735097402130612032106094926495739273527390735073a28142814251963192317621632153216021502196705470213073203210a251602150212130637292703270917097407320)) = box27489_2_gram5_run0 := by decide +kernel

private def box27489_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_2_gram5_run0.bind (run row27489Orientation.signs 25 0x962096baa6b9a9b66094926492739073a952a2814271a26142517051a921a621602150219670957073509740213061203210))).map Grid.toRows)
private def box27489_2_gram5_run32 : Option (Grid 12) := box27489_2_gram5_run32Rows.map Grid.ofRows
private theorem box27489_2_gram5_run32_eq : (box27489_2_gram5_run0.bind (run row27489Orientation.signs 25 0x962096baa6b9a9b66094926492739073a952a2814271a26142517051a921a621602150219670957073509740213061203210)) = box27489_2_gram5_run32 := by decide +kernel

private theorem box27489_2_gram5_run : box27489_2_gram4_left.bind (run row27489Orientation.signs 57 0x962096baa6b9a9b66094926492739073a952a2814271a26142517051a921a6216021502196709570735097402130612032106094926495739273527390735073a28142814251963192317621632153216021502196705470213073203210a251602150212130637292703270917097407320) = box27489_2_gram5_run32 :=
  run_from_eq row27489Orientation.signs 32 25 0x962096baa6b9a9b66094926492739073a952a2814271a26142517051a921a6216021502196709570735097402130612032106094926495739273527390735073a28142814251963192317621632153216021502196705470213073203210a251602150212130637292703270917097407320 box27489_2_gram5_run0_eq (box27489_2_gram5_run32_eq)

def box27489_2_gram5 : Tree 12 := .close 57 0x962096baa6b9a9b66094926492739073a952a2814271a26142517051a921a6216021502196709570735097402130612032106094926495739273527390735073a28142814251963192317621632153216021502196705470213073203210a251602150212130637292703270917097407320
private theorem box27489_2_gram5_checked : box27489_2_gram5.checkToFrom row27489Orientation.signs (fun _ => false) box27489_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box27489_2_gram5_run (by decide +kernel)

private def box27489_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_2_gram4_right.bind (run row27489Orientation.signs 21 0x976492644251967032104276213076203210607276406094867296702130762060945021967060723270))).map Grid.toRows)
private def box27489_2_gram6_run0 : Option (Grid 12) := box27489_2_gram6_run0Rows.map Grid.ofRows
private theorem box27489_2_gram6_run0_eq : (box27489_2_gram4_right.bind (run row27489Orientation.signs 21 0x976492644251967032104276213076203210607276406094867296702130762060945021967060723270)) = box27489_2_gram6_run0 := by decide +kernel

private theorem box27489_2_gram6_run : box27489_2_gram4_right.bind (run row27489Orientation.signs 21 0x976492644251967032104276213076203210607276406094867296702130762060945021967060723270) = box27489_2_gram6_run0 :=
  box27489_2_gram6_run0_eq

private def box27489_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_2_gram6_run0 0 0 1 7 (-130251068655700) false).map Grid.toRows)
private def box27489_2_gram6_left : Option (Grid 12) := box27489_2_gram6_leftRows.map Grid.ofRows
private theorem box27489_2_gram6_left_eq : splitChild? row27489Orientation.signs box27489_2_gram6_run0 0 0 1 7 (-130251068655700) false = box27489_2_gram6_left := by decide +kernel

private def box27489_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_2_gram6_run0 0 0 1 7 (-130251068655700) true).map Grid.toRows)
private def box27489_2_gram6_right : Option (Grid 12) := box27489_2_gram6_rightRows.map Grid.ofRows
private theorem box27489_2_gram6_right_eq : splitChild? row27489Orientation.signs box27489_2_gram6_run0 0 0 1 7 (-130251068655700) true = box27489_2_gram6_right := by decide +kernel

private def box27489_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_2_gram6_left.bind (run row27489Orientation.signs 32 0x96baa6b9a9b6a952a681a281a971a261a751923196709170954021307620a2879176a175609461749764957390738672a781a681867154718271327176217310))).map Grid.toRows)
private def box27489_2_gram7_run0 : Option (Grid 12) := box27489_2_gram7_run0Rows.map Grid.ofRows
private theorem box27489_2_gram7_run0_eq : (box27489_2_gram6_left.bind (run row27489Orientation.signs 32 0x96baa6b9a9b6a952a681a281a971a261a751923196709170954021307620a2879176a175609461749764957390738672a781a681867154718271327176217310)) = box27489_2_gram7_run0 := by decide +kernel

private theorem box27489_2_gram7_run : box27489_2_gram6_left.bind (run row27489Orientation.signs 32 0x96baa6b9a9b6a952a681a281a971a261a751923196709170954021307620a2879176a175609461749764957390738672a781a681867154718271327176217310) = box27489_2_gram7_run0 :=
  box27489_2_gram7_run0_eq

def box27489_2_gram7 : Tree 12 := .close 32 0x96baa6b9a9b6a952a681a281a971a261a751923196709170954021307620a2879176a175609461749764957390738672a781a681867154718271327176217310
private theorem box27489_2_gram7_checked : box27489_2_gram7.checkToFrom row27489Orientation.signs (fun _ => false) box27489_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box27489_2_gram7_run (by decide +kernel)

private def box27489_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_2_gram6_right.bind (run row27489Orientation.signs 3 0x923191765471))).map Grid.toRows)
private def box27489_2_gram8_run0 : Option (Grid 12) := box27489_2_gram8_run0Rows.map Grid.ofRows
private theorem box27489_2_gram8_run0_eq : (box27489_2_gram6_right.bind (run row27489Orientation.signs 3 0x923191765471)) = box27489_2_gram8_run0 := by decide +kernel

private theorem box27489_2_gram8_run : box27489_2_gram6_right.bind (run row27489Orientation.signs 3 0x923191765471) = box27489_2_gram8_run0 :=
  box27489_2_gram8_run0_eq

private def box27489_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_2_gram8_run0 0 0 0 7 (64148182295629) false).map Grid.toRows)
private def box27489_2_gram8_left : Option (Grid 12) := box27489_2_gram8_leftRows.map Grid.ofRows
private theorem box27489_2_gram8_left_eq : splitChild? row27489Orientation.signs box27489_2_gram8_run0 0 0 0 7 (64148182295629) false = box27489_2_gram8_left := by decide +kernel

private def box27489_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_2_gram8_run0 0 0 0 7 (64148182295629) true).map Grid.toRows)
private def box27489_2_gram8_right : Option (Grid 12) := box27489_2_gram8_rightRows.map Grid.ofRows
private theorem box27489_2_gram8_right_eq : splitChild? row27489Orientation.signs box27489_2_gram8_run0 0 0 0 7 (64148182295629) true = box27489_2_gram8_right := by decide +kernel

private def box27489_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_2_gram8_left.bind (run row27489Orientation.signs 26 0x90737392907232619270217021309720321063976174976492644251967063704270764021307620612063976094407132707310))).map Grid.toRows)
private def box27489_2_gram9_run0 : Option (Grid 12) := box27489_2_gram9_run0Rows.map Grid.ofRows
private theorem box27489_2_gram9_run0_eq : (box27489_2_gram8_left.bind (run row27489Orientation.signs 26 0x90737392907232619270217021309720321063976174976492644251967063704270764021307620612063976094407132707310)) = box27489_2_gram9_run0 := by decide +kernel

private theorem box27489_2_gram9_run : box27489_2_gram8_left.bind (run row27489Orientation.signs 26 0x90737392907232619270217021309720321063976174976492644251967063704270764021307620612063976094407132707310) = box27489_2_gram9_run0 :=
  box27489_2_gram9_run0_eq

def box27489_2_gram9 : Tree 12 := .close 26 0x90737392907232619270217021309720321063976174976492644251967063704270764021307620612063976094407132707310
private theorem box27489_2_gram9_checked : box27489_2_gram9.checkToFrom row27489Orientation.signs (fun _ => false) box27489_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box27489_2_gram9_run (by decide +kernel)

private def box27489_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_2_gram8_right.bind (run row27489Orientation.signs 8 0x90767694607297629670927076407620))).map Grid.toRows)
private def box27489_2_gram10_run0 : Option (Grid 12) := box27489_2_gram10_run0Rows.map Grid.ofRows
private theorem box27489_2_gram10_run0_eq : (box27489_2_gram8_right.bind (run row27489Orientation.signs 8 0x90767694607297629670927076407620)) = box27489_2_gram10_run0 := by decide +kernel

private theorem box27489_2_gram10_run : box27489_2_gram8_right.bind (run row27489Orientation.signs 8 0x90767694607297629670927076407620) = box27489_2_gram10_run0 :=
  box27489_2_gram10_run0_eq

def box27489_2_gram10 : Tree 12 := .close 8 0x90767694607297629670927076407620
private theorem box27489_2_gram10_checked : box27489_2_gram10.checkToFrom row27489Orientation.signs (fun _ => false) box27489_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box27489_2_gram10_run (by decide +kernel)

def box27489_2_gram8 : Tree 12 := .split 3 0x923191765471 0 7 (64148182295629) box27489_2_gram9 box27489_2_gram10
private theorem box27489_2_gram8_checked : box27489_2_gram8.checkToFrom row27489Orientation.signs (fun _ => false) box27489_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box27489_2_gram8_run box27489_2_gram8_left_eq box27489_2_gram8_right_eq box27489_2_gram9_checked box27489_2_gram10_checked

def box27489_2_gram6 : Tree 12 := .split 21 0x976492644251967032104276213076203210607276406094867296702130762060945021967060723270 1 7 (-130251068655700) box27489_2_gram7 box27489_2_gram8
private theorem box27489_2_gram6_checked : box27489_2_gram6.checkToFrom row27489Orientation.signs (fun _ => false) box27489_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box27489_2_gram6_run box27489_2_gram6_left_eq box27489_2_gram6_right_eq box27489_2_gram7_checked box27489_2_gram8_checked

def box27489_2_gram4 : Tree 12 := .split 3 0x954191745471 0 7 (48016631505048) box27489_2_gram5 box27489_2_gram6
private theorem box27489_2_gram4_checked : box27489_2_gram4.checkToFrom row27489Orientation.signs (fun _ => false) box27489_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box27489_2_gram4_run box27489_2_gram4_left_eq box27489_2_gram4_right_eq box27489_2_gram5_checked box27489_2_gram6_checked

def box27489_2_gram2 : Tree 12 := .split 8 0x32102130321021303210a17532707130 1 7 (-147811183203274) box27489_2_gram3 box27489_2_gram4
private theorem box27489_2_gram2_checked : box27489_2_gram2.checkToFrom row27489Orientation.signs (fun _ => false) box27489_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27489_2_gram2_run box27489_2_gram2_left_eq box27489_2_gram2_right_eq box27489_2_gram3_checked box27489_2_gram4_checked

private def box27489_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_2_gram1_right.bind (run row27489Orientation.signs 8 0x90646072769096706072703171307310))).map Grid.toRows)
private def box27489_2_gram11_run0 : Option (Grid 12) := box27489_2_gram11_run0Rows.map Grid.ofRows
private theorem box27489_2_gram11_run0_eq : (box27489_2_gram1_right.bind (run row27489Orientation.signs 8 0x90646072769096706072703171307310)) = box27489_2_gram11_run0 := by decide +kernel

private theorem box27489_2_gram11_run : box27489_2_gram1_right.bind (run row27489Orientation.signs 8 0x90646072769096706072703171307310) = box27489_2_gram11_run0 :=
  box27489_2_gram11_run0_eq

def box27489_2_gram11 : Tree 12 := .close 8 0x90646072769096706072703171307310
private theorem box27489_2_gram11_checked : box27489_2_gram11.checkToFrom row27489Orientation.signs (fun _ => false) box27489_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box27489_2_gram11_run (by decide +kernel)

def box27489_2_gram1 : Tree 12 := .split 4 0xa781827170417621 0 7 (80279733086211) box27489_2_gram2 box27489_2_gram11
private theorem box27489_2_gram1_checked : box27489_2_gram1.checkToFrom row27489Orientation.signs (fun _ => false) box27489_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27489_2_gram1_run box27489_2_gram1_left_eq box27489_2_gram1_right_eq box27489_2_gram2_checked box27489_2_gram11_checked

private def box27489_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_2_gram0_right.bind (run row27489Orientation.signs 5 0x32102160609496719174))).map Grid.toRows)
private def box27489_2_gram12_run0 : Option (Grid 12) := box27489_2_gram12_run0Rows.map Grid.ofRows
private theorem box27489_2_gram12_run0_eq : (box27489_2_gram0_right.bind (run row27489Orientation.signs 5 0x32102160609496719174)) = box27489_2_gram12_run0 := by decide +kernel

private theorem box27489_2_gram12_run : box27489_2_gram0_right.bind (run row27489Orientation.signs 5 0x32102160609496719174) = box27489_2_gram12_run0 :=
  box27489_2_gram12_run0_eq

private def box27489_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_2_gram12_run0 0 0 0 7 (89589836678471) false).map Grid.toRows)
private def box27489_2_gram12_left : Option (Grid 12) := box27489_2_gram12_leftRows.map Grid.ofRows
private theorem box27489_2_gram12_left_eq : splitChild? row27489Orientation.signs box27489_2_gram12_run0 0 0 0 7 (89589836678471) false = box27489_2_gram12_left := by decide +kernel

private def box27489_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_2_gram12_run0 0 0 0 7 (89589836678471) true).map Grid.toRows)
private def box27489_2_gram12_right : Option (Grid 12) := box27489_2_gram12_rightRows.map Grid.ofRows
private theorem box27489_2_gram12_right_eq : splitChild? row27489Orientation.signs box27489_2_gram12_run0 0 0 0 7 (89589836678471) true = box27489_2_gram12_right := by decide +kernel

private theorem box27489_2_gram13_run : box27489_2_gram12_left.bind (run row27489Orientation.signs 0 0x0) = box27489_2_gram12_left :=
  run_from_zero row27489Orientation.signs 0 box27489_2_gram12_left

private def box27489_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_2_gram12_left 0 0 1 7 (-66588335732533) false).map Grid.toRows)
private def box27489_2_gram13_left : Option (Grid 12) := box27489_2_gram13_leftRows.map Grid.ofRows
private theorem box27489_2_gram13_left_eq : splitChild? row27489Orientation.signs box27489_2_gram12_left 0 0 1 7 (-66588335732533) false = box27489_2_gram13_left := by decide +kernel

private def box27489_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_2_gram12_left 0 0 1 7 (-66588335732533) true).map Grid.toRows)
private def box27489_2_gram13_right : Option (Grid 12) := box27489_2_gram13_rightRows.map Grid.ofRows
private theorem box27489_2_gram13_right_eq : splitChild? row27489Orientation.signs box27489_2_gram12_left 0 0 1 7 (-66588335732533) true = box27489_2_gram13_right := by decide +kernel

private def box27489_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_2_gram13_left.bind (run row27489Orientation.signs 7 0x3210602121606094967154717641))).map Grid.toRows)
private def box27489_2_gram14_run0 : Option (Grid 12) := box27489_2_gram14_run0Rows.map Grid.ofRows
private theorem box27489_2_gram14_run0_eq : (box27489_2_gram13_left.bind (run row27489Orientation.signs 7 0x3210602121606094967154717641)) = box27489_2_gram14_run0 := by decide +kernel

private theorem box27489_2_gram14_run : box27489_2_gram13_left.bind (run row27489Orientation.signs 7 0x3210602121606094967154717641) = box27489_2_gram14_run0 :=
  box27489_2_gram14_run0_eq

private def box27489_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_2_gram14_run0 0 0 0 7 (52671683301178) false).map Grid.toRows)
private def box27489_2_gram14_left : Option (Grid 12) := box27489_2_gram14_leftRows.map Grid.ofRows
private theorem box27489_2_gram14_left_eq : splitChild? row27489Orientation.signs box27489_2_gram14_run0 0 0 0 7 (52671683301178) false = box27489_2_gram14_left := by decide +kernel

private def box27489_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_2_gram14_run0 0 0 0 7 (52671683301178) true).map Grid.toRows)
private def box27489_2_gram14_right : Option (Grid 12) := box27489_2_gram14_rightRows.map Grid.ofRows
private theorem box27489_2_gram14_right_eq : splitChild? row27489Orientation.signs box27489_2_gram14_run0 0 0 0 7 (52671683301178) true = box27489_2_gram14_right := by decide +kernel

private def box27489_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_2_gram14_left.bind (run row27489Orientation.signs 17 0x70317321327071302130732073103210705150212130509795413270917097407310))).map Grid.toRows)
private def box27489_2_gram15_run0 : Option (Grid 12) := box27489_2_gram15_run0Rows.map Grid.ofRows
private theorem box27489_2_gram15_run0_eq : (box27489_2_gram14_left.bind (run row27489Orientation.signs 17 0x70317321327071302130732073103210705150212130509795413270917097407310)) = box27489_2_gram15_run0 := by decide +kernel

private theorem box27489_2_gram15_run : box27489_2_gram14_left.bind (run row27489Orientation.signs 17 0x70317321327071302130732073103210705150212130509795413270917097407310) = box27489_2_gram15_run0 :=
  box27489_2_gram15_run0_eq

def box27489_2_gram15 : Tree 12 := .close 17 0x70317321327071302130732073103210705150212130509795413270917097407310
private theorem box27489_2_gram15_checked : box27489_2_gram15.checkToFrom row27489Orientation.signs (fun _ => false) box27489_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box27489_2_gram15_run (by decide +kernel)

private def box27489_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_2_gram14_right.bind (run row27489Orientation.signs 32 0x2130509732959541927032109264916442766174976492539541967021607620321091766174976492646072706296702160764076204276609460729670764076206094967076206094607296717620))).map Grid.toRows)
private def box27489_2_gram16_run0 : Option (Grid 12) := box27489_2_gram16_run0Rows.map Grid.ofRows
private theorem box27489_2_gram16_run0_eq : (box27489_2_gram14_right.bind (run row27489Orientation.signs 32 0x2130509732959541927032109264916442766174976492539541967021607620321091766174976492646072706296702160764076204276609460729670764076206094967076206094607296717620)) = box27489_2_gram16_run0 := by decide +kernel

private def box27489_2_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_2_gram16_run0.bind (run row27489Orientation.signs 8 0x21305097329595419270321092649164))).map Grid.toRows)
private def box27489_2_gram16_run32 : Option (Grid 12) := box27489_2_gram16_run32Rows.map Grid.ofRows
private theorem box27489_2_gram16_run32_eq : (box27489_2_gram16_run0.bind (run row27489Orientation.signs 8 0x21305097329595419270321092649164)) = box27489_2_gram16_run32 := by decide +kernel

private theorem box27489_2_gram16_run : box27489_2_gram14_right.bind (run row27489Orientation.signs 40 0x2130509732959541927032109264916442766174976492539541967021607620321091766174976492646072706296702160764076204276609460729670764076206094967076206094607296717620) = box27489_2_gram16_run32 :=
  run_from_eq row27489Orientation.signs 32 8 0x2130509732959541927032109264916442766174976492539541967021607620321091766174976492646072706296702160764076204276609460729670764076206094967076206094607296717620 box27489_2_gram16_run0_eq (box27489_2_gram16_run32_eq)

private def box27489_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_2_gram16_run32 0 0 1 7 (-89639644920330) false).map Grid.toRows)
private def box27489_2_gram16_left : Option (Grid 12) := box27489_2_gram16_leftRows.map Grid.ofRows
private theorem box27489_2_gram16_left_eq : splitChild? row27489Orientation.signs box27489_2_gram16_run32 0 0 1 7 (-89639644920330) false = box27489_2_gram16_left := by decide +kernel

private def box27489_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_2_gram16_run32 0 0 1 7 (-89639644920330) true).map Grid.toRows)
private def box27489_2_gram16_right : Option (Grid 12) := box27489_2_gram16_rightRows.map Grid.ofRows
private theorem box27489_2_gram16_right_eq : splitChild? row27489Orientation.signs box27489_2_gram16_run32 0 0 1 7 (-89639644920330) true = box27489_2_gram16_right := by decide +kernel

private def box27489_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_2_gram16_left.bind (run row27489Orientation.signs 32 0x605465936592953292316321532121303210529732956174926442519541954021307620321052974296639532956094926491649253657142714051652153219540213032105297509732956174976492647062427153215021967076409540213076203210529732956094926442714051502195402130632032105297509732956394954143509540213032103295957154715021))).map Grid.toRows)
private def box27489_2_gram17_run0 : Option (Grid 12) := box27489_2_gram17_run0Rows.map Grid.ofRows
private theorem box27489_2_gram17_run0_eq : (box27489_2_gram16_left.bind (run row27489Orientation.signs 32 0x605465936592953292316321532121303210529732956174926442519541954021307620321052974296639532956094926491649253657142714051652153219540213032105297509732956174976492647062427153215021967076409540213076203210529732956094926442714051502195402130632032105297509732956394954143509540213032103295957154715021)) = box27489_2_gram17_run0 := by decide +kernel

private def box27489_2_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_2_gram17_run0.bind (run row27489Orientation.signs 32 0x6054659365929532923163215321213032105297329561749264425195419540213076203210529742966395329560949264916492536571427140516521532195402130321052975097329561749764926470624271))).map Grid.toRows)
private def box27489_2_gram17_run32 : Option (Grid 12) := box27489_2_gram17_run32Rows.map Grid.ofRows
private theorem box27489_2_gram17_run32_eq : (box27489_2_gram17_run0.bind (run row27489Orientation.signs 32 0x6054659365929532923163215321213032105297329561749264425195419540213076203210529742966395329560949264916492536571427140516521532195402130321052975097329561749764926470624271)) = box27489_2_gram17_run32 := by decide +kernel

private def box27489_2_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_2_gram17_run32.bind (run row27489Orientation.signs 11 0x60546593659295329231632153212130321052973295))).map Grid.toRows)
private def box27489_2_gram17_run64 : Option (Grid 12) := box27489_2_gram17_run64Rows.map Grid.ofRows
private theorem box27489_2_gram17_run64_eq : (box27489_2_gram17_run32.bind (run row27489Orientation.signs 11 0x60546593659295329231632153212130321052973295)) = box27489_2_gram17_run64 := by decide +kernel

private theorem box27489_2_gram17_run : box27489_2_gram16_left.bind (run row27489Orientation.signs 75 0x605465936592953292316321532121303210529732956174926442519541954021307620321052974296639532956094926491649253657142714051652153219540213032105297509732956174976492647062427153215021967076409540213076203210529732956094926442714051502195402130632032105297509732956394954143509540213032103295957154715021) = box27489_2_gram17_run64 :=
  run_from_eq row27489Orientation.signs 32 43 0x605465936592953292316321532121303210529732956174926442519541954021307620321052974296639532956094926491649253657142714051652153219540213032105297509732956174976492647062427153215021967076409540213076203210529732956094926442714051502195402130632032105297509732956394954143509540213032103295957154715021 box27489_2_gram17_run0_eq (run_from_eq row27489Orientation.signs 32 11 0x6054659365929532923163215321213032105297329561749264425195419540213076203210529742966395329560949264916492536571427140516521532195402130321052975097329561749764926470624271 box27489_2_gram17_run32_eq (box27489_2_gram17_run64_eq))

def box27489_2_gram17 : Tree 12 := .close 75 0x605465936592953292316321532121303210529732956174926442519541954021307620321052974296639532956094926491649253657142714051652153219540213032105297509732956174976492647062427153215021967076409540213076203210529732956094926442714051502195402130632032105297509732956394954143509540213032103295957154715021
private theorem box27489_2_gram17_checked : box27489_2_gram17.checkToFrom row27489Orientation.signs (fun _ => false) box27489_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box27489_2_gram17_run (by decide +kernel)

private def box27489_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_2_gram16_right.bind (run row27489Orientation.signs 10 0x7130732073103210709697646072764121303210))).map Grid.toRows)
private def box27489_2_gram18_run0 : Option (Grid 12) := box27489_2_gram18_run0Rows.map Grid.ofRows
private theorem box27489_2_gram18_run0_eq : (box27489_2_gram16_right.bind (run row27489Orientation.signs 10 0x7130732073103210709697646072764121303210)) = box27489_2_gram18_run0 := by decide +kernel

private theorem box27489_2_gram18_run : box27489_2_gram16_right.bind (run row27489Orientation.signs 10 0x7130732073103210709697646072764121303210) = box27489_2_gram18_run0 :=
  box27489_2_gram18_run0_eq

def box27489_2_gram18 : Tree 12 := .close 10 0x7130732073103210709697646072764121303210
private theorem box27489_2_gram18_checked : box27489_2_gram18.checkToFrom row27489Orientation.signs (fun _ => false) box27489_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box27489_2_gram18_run (by decide +kernel)

def box27489_2_gram16 : Tree 12 := .split 40 0x2130509732959541927032109264916442766174976492539541967021607620321091766174976492646072706296702160764076204276609460729670764076206094967076206094607296717620 1 7 (-89639644920330) box27489_2_gram17 box27489_2_gram18
private theorem box27489_2_gram16_checked : box27489_2_gram16.checkToFrom row27489Orientation.signs (fun _ => false) box27489_2_gram14_right = true :=
  Tree.checkToFrom_split_eq box27489_2_gram16_run box27489_2_gram16_left_eq box27489_2_gram16_right_eq box27489_2_gram17_checked box27489_2_gram18_checked

def box27489_2_gram14 : Tree 12 := .split 7 0x3210602121606094967154717641 0 7 (52671683301178) box27489_2_gram15 box27489_2_gram16
private theorem box27489_2_gram14_checked : box27489_2_gram14.checkToFrom row27489Orientation.signs (fun _ => false) box27489_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box27489_2_gram14_run box27489_2_gram14_left_eq box27489_2_gram14_right_eq box27489_2_gram15_checked box27489_2_gram16_checked

private def box27489_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_2_gram13_right.bind (run row27489Orientation.signs 5 0x71647621213032707310))).map Grid.toRows)
private def box27489_2_gram19_run0 : Option (Grid 12) := box27489_2_gram19_run0Rows.map Grid.ofRows
private theorem box27489_2_gram19_run0_eq : (box27489_2_gram13_right.bind (run row27489Orientation.signs 5 0x71647621213032707310)) = box27489_2_gram19_run0 := by decide +kernel

private theorem box27489_2_gram19_run : box27489_2_gram13_right.bind (run row27489Orientation.signs 5 0x71647621213032707310) = box27489_2_gram19_run0 :=
  box27489_2_gram19_run0_eq

def box27489_2_gram19 : Tree 12 := .close 5 0x71647621213032707310
private theorem box27489_2_gram19_checked : box27489_2_gram19.checkToFrom row27489Orientation.signs (fun _ => false) box27489_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box27489_2_gram19_run (by decide +kernel)

def box27489_2_gram13 : Tree 12 := .split 0 0x0 1 7 (-66588335732533) box27489_2_gram14 box27489_2_gram19
private theorem box27489_2_gram13_checked : box27489_2_gram13.checkToFrom row27489Orientation.signs (fun _ => false) box27489_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box27489_2_gram13_run box27489_2_gram13_left_eq box27489_2_gram13_right_eq box27489_2_gram14_checked box27489_2_gram19_checked

private def box27489_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_2_gram12_right.bind (run row27489Orientation.signs 7 0x7690967097607620607270627640))).map Grid.toRows)
private def box27489_2_gram20_run0 : Option (Grid 12) := box27489_2_gram20_run0Rows.map Grid.ofRows
private theorem box27489_2_gram20_run0_eq : (box27489_2_gram12_right.bind (run row27489Orientation.signs 7 0x7690967097607620607270627640)) = box27489_2_gram20_run0 := by decide +kernel

private theorem box27489_2_gram20_run : box27489_2_gram12_right.bind (run row27489Orientation.signs 7 0x7690967097607620607270627640) = box27489_2_gram20_run0 :=
  box27489_2_gram20_run0_eq

def box27489_2_gram20 : Tree 12 := .close 7 0x7690967097607620607270627640
private theorem box27489_2_gram20_checked : box27489_2_gram20.checkToFrom row27489Orientation.signs (fun _ => false) box27489_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box27489_2_gram20_run (by decide +kernel)

def box27489_2_gram12 : Tree 12 := .split 5 0x32102160609496719174 0 7 (89589836678471) box27489_2_gram13 box27489_2_gram20
private theorem box27489_2_gram12_checked : box27489_2_gram12.checkToFrom row27489Orientation.signs (fun _ => false) box27489_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27489_2_gram12_run box27489_2_gram12_left_eq box27489_2_gram12_right_eq box27489_2_gram13_checked box27489_2_gram20_checked

def box27489_2_gram0 : Tree 12 := .split 0 0x0 1 7 (-112690954108126) box27489_2_gram1 box27489_2_gram12
private theorem box27489_2_gram0_checked : box27489_2_gram0.checkToFrom row27489Orientation.signs (fun _ => false) box27489_2_start = true :=
  Tree.checkToFrom_split_eq box27489_2_gram0_run box27489_2_gram0_left_eq box27489_2_gram0_right_eq box27489_2_gram1_checked box27489_2_gram12_checked

def box27489_2 : CoherenceTree 12 := .box box27489_2_gram0

theorem box27489_2_checked : box27489_2.withAngles row27489Pattern row27489Orientation.signs row27489Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27489Pattern) (s := row27489Orientation.signs) (cuts := row27489Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27489_2_gram0)
    box27489_2_start_eq box27489_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

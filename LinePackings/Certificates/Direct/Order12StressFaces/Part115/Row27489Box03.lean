module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27489 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27489_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27489Pattern row27489Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27489_3_start : Option (Grid 12) := box27489_3_startRows.map Grid.ofRows
private theorem box27489_3_start_eq : (some (angleStart row27489Pattern row27489Cuts (204896190859312, 205265626766245))) = box27489_3_start := by decide +kernel

private def box27489_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_3_start.bind (run row27489Orientation.signs 2 0x32102150))).map Grid.toRows)
private def box27489_3_gram0_run0 : Option (Grid 12) := box27489_3_gram0_run0Rows.map Grid.ofRows
private theorem box27489_3_gram0_run0_eq : (box27489_3_start.bind (run row27489Orientation.signs 2 0x32102150)) = box27489_3_gram0_run0 := by decide +kernel

private theorem box27489_3_gram0_run : box27489_3_start.bind (run row27489Orientation.signs 2 0x32102150) = box27489_3_gram0_run0 :=
  box27489_3_gram0_run0_eq

private def box27489_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_3_gram0_run0 0 0 1 7 (-113378073571005) false).map Grid.toRows)
private def box27489_3_gram0_left : Option (Grid 12) := box27489_3_gram0_leftRows.map Grid.ofRows
private theorem box27489_3_gram0_left_eq : splitChild? row27489Orientation.signs box27489_3_gram0_run0 0 0 1 7 (-113378073571005) false = box27489_3_gram0_left := by decide +kernel

private def box27489_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_3_gram0_run0 0 0 1 7 (-113378073571005) true).map Grid.toRows)
private def box27489_3_gram0_right : Option (Grid 12) := box27489_3_gram0_rightRows.map Grid.ofRows
private theorem box27489_3_gram0_right_eq : splitChild? row27489Orientation.signs box27489_3_gram0_run0 0 0 1 7 (-113378073571005) true = box27489_3_gram0_right := by decide +kernel

private def box27489_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_3_gram0_left.bind (run row27489Orientation.signs 4 0xa781827170417621))).map Grid.toRows)
private def box27489_3_gram1_run0 : Option (Grid 12) := box27489_3_gram1_run0Rows.map Grid.ofRows
private theorem box27489_3_gram1_run0_eq : (box27489_3_gram0_left.bind (run row27489Orientation.signs 4 0xa781827170417621)) = box27489_3_gram1_run0 := by decide +kernel

private theorem box27489_3_gram1_run : box27489_3_gram0_left.bind (run row27489Orientation.signs 4 0xa781827170417621) = box27489_3_gram1_run0 :=
  box27489_3_gram1_run0_eq

private def box27489_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_3_gram1_run0 0 0 0 7 (80191860035637) false).map Grid.toRows)
private def box27489_3_gram1_left : Option (Grid 12) := box27489_3_gram1_leftRows.map Grid.ofRows
private theorem box27489_3_gram1_left_eq : splitChild? row27489Orientation.signs box27489_3_gram1_run0 0 0 0 7 (80191860035637) false = box27489_3_gram1_left := by decide +kernel

private def box27489_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_3_gram1_run0 0 0 0 7 (80191860035637) true).map Grid.toRows)
private def box27489_3_gram1_right : Option (Grid 12) := box27489_3_gram1_rightRows.map Grid.ofRows
private theorem box27489_3_gram1_right_eq : splitChild? row27489Orientation.signs box27489_3_gram1_run0 0 0 0 7 (80191860035637) true = box27489_3_gram1_right := by decide +kernel

private def box27489_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_3_gram1_left.bind (run row27489Orientation.signs 7 0x3210213032102130a17532707130))).map Grid.toRows)
private def box27489_3_gram2_run0 : Option (Grid 12) := box27489_3_gram2_run0Rows.map Grid.ofRows
private theorem box27489_3_gram2_run0_eq : (box27489_3_gram1_left.bind (run row27489Orientation.signs 7 0x3210213032102130a17532707130)) = box27489_3_gram2_run0 := by decide +kernel

private theorem box27489_3_gram2_run : box27489_3_gram1_left.bind (run row27489Orientation.signs 7 0x3210213032102130a17532707130) = box27489_3_gram2_run0 :=
  box27489_3_gram2_run0_eq

private def box27489_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_3_gram2_run0 0 0 1 7 (-147328866501935) false).map Grid.toRows)
private def box27489_3_gram2_left : Option (Grid 12) := box27489_3_gram2_leftRows.map Grid.ofRows
private theorem box27489_3_gram2_left_eq : splitChild? row27489Orientation.signs box27489_3_gram2_run0 0 0 1 7 (-147328866501935) false = box27489_3_gram2_left := by decide +kernel

private def box27489_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_3_gram2_run0 0 0 1 7 (-147328866501935) true).map Grid.toRows)
private def box27489_3_gram2_right : Option (Grid 12) := box27489_3_gram2_rightRows.map Grid.ofRows
private theorem box27489_3_gram2_right_eq : splitChild? row27489Orientation.signs box27489_3_gram2_run0 0 0 1 7 (-147328866501935) true = box27489_3_gram2_right := by decide +kernel

private def box27489_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_3_gram2_left.bind (run row27489Orientation.signs 19 0x61baa175b165b162a681a7518621652121303210a175617421738672a7813271a75176217310))).map Grid.toRows)
private def box27489_3_gram3_run0 : Option (Grid 12) := box27489_3_gram3_run0Rows.map Grid.ofRows
private theorem box27489_3_gram3_run0_eq : (box27489_3_gram2_left.bind (run row27489Orientation.signs 19 0x61baa175b165b162a681a7518621652121303210a175617421738672a7813271a75176217310)) = box27489_3_gram3_run0 := by decide +kernel

private theorem box27489_3_gram3_run : box27489_3_gram2_left.bind (run row27489Orientation.signs 19 0x61baa175b165b162a681a7518621652121303210a175617421738672a7813271a75176217310) = box27489_3_gram3_run0 :=
  box27489_3_gram3_run0_eq

def box27489_3_gram3 : Tree 12 := .close 19 0x61baa175b165b162a681a7518621652121303210a175617421738672a7813271a75176217310
private theorem box27489_3_gram3_checked : box27489_3_gram3.checkToFrom row27489Orientation.signs (fun _ => false) box27489_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box27489_3_gram3_run (by decide +kernel)

private def box27489_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_3_gram2_right.bind (run row27489Orientation.signs 3 0x954191745471))).map Grid.toRows)
private def box27489_3_gram4_run0 : Option (Grid 12) := box27489_3_gram4_run0Rows.map Grid.ofRows
private theorem box27489_3_gram4_run0_eq : (box27489_3_gram2_right.bind (run row27489Orientation.signs 3 0x954191745471)) = box27489_3_gram4_run0 := by decide +kernel

private theorem box27489_3_gram4_run : box27489_3_gram2_right.bind (run row27489Orientation.signs 3 0x954191745471) = box27489_3_gram4_run0 :=
  box27489_3_gram4_run0_eq

private def box27489_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_3_gram4_run0 0 0 0 7 (48510062596139) false).map Grid.toRows)
private def box27489_3_gram4_left : Option (Grid 12) := box27489_3_gram4_leftRows.map Grid.ofRows
private theorem box27489_3_gram4_left_eq : splitChild? row27489Orientation.signs box27489_3_gram4_run0 0 0 0 7 (48510062596139) false = box27489_3_gram4_left := by decide +kernel

private def box27489_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_3_gram4_run0 0 0 0 7 (48510062596139) true).map Grid.toRows)
private def box27489_3_gram4_right : Option (Grid 12) := box27489_3_gram4_rightRows.map Grid.ofRows
private theorem box27489_3_gram4_right_eq : splitChild? row27489Orientation.signs box27489_3_gram4_run0 0 0 0 7 (48510062596139) true = box27489_3_gram4_right := by decide +kernel

private def box27489_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_3_gram4_left.bind (run row27489Orientation.signs 32 0x926096baa6b9a9b66094926492739073a9524271a2617051a921a62196709570735097402130612032106094926495739273527390735073a281428142519231762153216021502196705470213073203210a2516021502121309270327091709740))).map Grid.toRows)
private def box27489_3_gram5_run0 : Option (Grid 12) := box27489_3_gram5_run0Rows.map Grid.ofRows
private theorem box27489_3_gram5_run0_eq : (box27489_3_gram4_left.bind (run row27489Orientation.signs 32 0x926096baa6b9a9b66094926492739073a9524271a2617051a921a62196709570735097402130612032106094926495739273527390735073a281428142519231762153216021502196705470213073203210a2516021502121309270327091709740)) = box27489_3_gram5_run0 := by decide +kernel

private def box27489_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_3_gram5_run0.bind (run row27489Orientation.signs 17 0x926096baa6b9a9b66094926492739073a9524271a2617051a921a621967095707350))).map Grid.toRows)
private def box27489_3_gram5_run32 : Option (Grid 12) := box27489_3_gram5_run32Rows.map Grid.ofRows
private theorem box27489_3_gram5_run32_eq : (box27489_3_gram5_run0.bind (run row27489Orientation.signs 17 0x926096baa6b9a9b66094926492739073a9524271a2617051a921a621967095707350)) = box27489_3_gram5_run32 := by decide +kernel

private theorem box27489_3_gram5_run : box27489_3_gram4_left.bind (run row27489Orientation.signs 49 0x926096baa6b9a9b66094926492739073a9524271a2617051a921a62196709570735097402130612032106094926495739273527390735073a281428142519231762153216021502196705470213073203210a2516021502121309270327091709740) = box27489_3_gram5_run32 :=
  run_from_eq row27489Orientation.signs 32 17 0x926096baa6b9a9b66094926492739073a9524271a2617051a921a62196709570735097402130612032106094926495739273527390735073a281428142519231762153216021502196705470213073203210a2516021502121309270327091709740 box27489_3_gram5_run0_eq (box27489_3_gram5_run32_eq)

def box27489_3_gram5 : Tree 12 := .close 49 0x926096baa6b9a9b66094926492739073a9524271a2617051a921a62196709570735097402130612032106094926495739273527390735073a281428142519231762153216021502196705470213073203210a2516021502121309270327091709740
private theorem box27489_3_gram5_checked : box27489_3_gram5.checkToFrom row27489Orientation.signs (fun _ => false) box27489_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box27489_3_gram5_run (by decide +kernel)

private def box27489_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_3_gram4_right.bind (run row27489Orientation.signs 19 0x9764926442515021967076203210427660727640762060949670762060949670213060723270))).map Grid.toRows)
private def box27489_3_gram6_run0 : Option (Grid 12) := box27489_3_gram6_run0Rows.map Grid.ofRows
private theorem box27489_3_gram6_run0_eq : (box27489_3_gram4_right.bind (run row27489Orientation.signs 19 0x9764926442515021967076203210427660727640762060949670762060949670213060723270)) = box27489_3_gram6_run0 := by decide +kernel

private theorem box27489_3_gram6_run : box27489_3_gram4_right.bind (run row27489Orientation.signs 19 0x9764926442515021967076203210427660727640762060949670762060949670213060723270) = box27489_3_gram6_run0 :=
  box27489_3_gram6_run0_eq

private def box27489_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_3_gram6_run0 0 0 1 7 (-130353470036470) false).map Grid.toRows)
private def box27489_3_gram6_left : Option (Grid 12) := box27489_3_gram6_leftRows.map Grid.ofRows
private theorem box27489_3_gram6_left_eq : splitChild? row27489Orientation.signs box27489_3_gram6_run0 0 0 1 7 (-130353470036470) false = box27489_3_gram6_left := by decide +kernel

private def box27489_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_3_gram6_run0 0 0 1 7 (-130353470036470) true).map Grid.toRows)
private def box27489_3_gram6_right : Option (Grid 12) := box27489_3_gram6_rightRows.map Grid.ofRows
private theorem box27489_3_gram6_right_eq : splitChild? row27489Orientation.signs box27489_3_gram6_run0 0 0 1 7 (-130353470036470) true = box27489_3_gram6_right := by decide +kernel

private def box27489_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_3_gram6_left.bind (run row27489Orientation.signs 29 0x96baa6b9a9b6a952a681a281a971a261a75192319670917095402130a287a1756174976495739173907386726072a78154718271327176217310))).map Grid.toRows)
private def box27489_3_gram7_run0 : Option (Grid 12) := box27489_3_gram7_run0Rows.map Grid.ofRows
private theorem box27489_3_gram7_run0_eq : (box27489_3_gram6_left.bind (run row27489Orientation.signs 29 0x96baa6b9a9b6a952a681a281a971a261a75192319670917095402130a287a1756174976495739173907386726072a78154718271327176217310)) = box27489_3_gram7_run0 := by decide +kernel

private theorem box27489_3_gram7_run : box27489_3_gram6_left.bind (run row27489Orientation.signs 29 0x96baa6b9a9b6a952a681a281a971a261a75192319670917095402130a287a1756174976495739173907386726072a78154718271327176217310) = box27489_3_gram7_run0 :=
  box27489_3_gram7_run0_eq

def box27489_3_gram7 : Tree 12 := .close 29 0x96baa6b9a9b6a952a681a281a971a261a75192319670917095402130a287a1756174976495739173907386726072a78154718271327176217310
private theorem box27489_3_gram7_checked : box27489_3_gram7.checkToFrom row27489Orientation.signs (fun _ => false) box27489_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box27489_3_gram7_run (by decide +kernel)

private def box27489_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_3_gram6_right.bind (run row27489Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27489_3_gram8_run0 : Option (Grid 12) := box27489_3_gram8_run0Rows.map Grid.ofRows
private theorem box27489_3_gram8_run0_eq : (box27489_3_gram6_right.bind (run row27489Orientation.signs 1 0x5471)) = box27489_3_gram8_run0 := by decide +kernel

private theorem box27489_3_gram8_run : box27489_3_gram6_right.bind (run row27489Orientation.signs 1 0x5471) = box27489_3_gram8_run0 :=
  box27489_3_gram8_run0_eq

private def box27489_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_3_gram8_run0 0 0 0 7 (64350961315888) false).map Grid.toRows)
private def box27489_3_gram8_left : Option (Grid 12) := box27489_3_gram8_leftRows.map Grid.ofRows
private theorem box27489_3_gram8_left_eq : splitChild? row27489Orientation.signs box27489_3_gram8_run0 0 0 0 7 (64350961315888) false = box27489_3_gram8_left := by decide +kernel

private def box27489_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_3_gram8_run0 0 0 0 7 (64350961315888) true).map Grid.toRows)
private def box27489_3_gram8_right : Option (Grid 12) := box27489_3_gram8_rightRows.map Grid.ofRows
private theorem box27489_3_gram8_right_eq : splitChild? row27489Orientation.signs box27489_3_gram8_run0 0 0 0 7 (64350961315888) true = box27489_3_gram8_right := by decide +kernel

private def box27489_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_3_gram8_left.bind (run row27489Orientation.signs 27 0x953053105093907295329541972053103210917692645071425192315021967042702130762042769176609461745074407132707620))).map Grid.toRows)
private def box27489_3_gram9_run0 : Option (Grid 12) := box27489_3_gram9_run0Rows.map Grid.ofRows
private theorem box27489_3_gram9_run0_eq : (box27489_3_gram8_left.bind (run row27489Orientation.signs 27 0x953053105093907295329541972053103210917692645071425192315021967042702130762042769176609461745074407132707620)) = box27489_3_gram9_run0 := by decide +kernel

private theorem box27489_3_gram9_run : box27489_3_gram8_left.bind (run row27489Orientation.signs 27 0x953053105093907295329541972053103210917692645071425192315021967042702130762042769176609461745074407132707620) = box27489_3_gram9_run0 :=
  box27489_3_gram9_run0_eq

def box27489_3_gram9 : Tree 12 := .close 27 0x953053105093907295329541972053103210917692645071425192315021967042702130762042769176609461745074407132707620
private theorem box27489_3_gram9_checked : box27489_3_gram9.checkToFrom row27489Orientation.signs (fun _ => false) box27489_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box27489_3_gram9_run (by decide +kernel)

private def box27489_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_3_gram8_right.bind (run row27489Orientation.signs 4 0x7096607276407620))).map Grid.toRows)
private def box27489_3_gram10_run0 : Option (Grid 12) := box27489_3_gram10_run0Rows.map Grid.ofRows
private theorem box27489_3_gram10_run0_eq : (box27489_3_gram8_right.bind (run row27489Orientation.signs 4 0x7096607276407620)) = box27489_3_gram10_run0 := by decide +kernel

private theorem box27489_3_gram10_run : box27489_3_gram8_right.bind (run row27489Orientation.signs 4 0x7096607276407620) = box27489_3_gram10_run0 :=
  box27489_3_gram10_run0_eq

def box27489_3_gram10 : Tree 12 := .close 4 0x7096607276407620
private theorem box27489_3_gram10_checked : box27489_3_gram10.checkToFrom row27489Orientation.signs (fun _ => false) box27489_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box27489_3_gram10_run (by decide +kernel)

def box27489_3_gram8 : Tree 12 := .split 1 0x5471 0 7 (64350961315888) box27489_3_gram9 box27489_3_gram10
private theorem box27489_3_gram8_checked : box27489_3_gram8.checkToFrom row27489Orientation.signs (fun _ => false) box27489_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box27489_3_gram8_run box27489_3_gram8_left_eq box27489_3_gram8_right_eq box27489_3_gram9_checked box27489_3_gram10_checked

def box27489_3_gram6 : Tree 12 := .split 19 0x9764926442515021967076203210427660727640762060949670762060949670213060723270 1 7 (-130353470036470) box27489_3_gram7 box27489_3_gram8
private theorem box27489_3_gram6_checked : box27489_3_gram6.checkToFrom row27489Orientation.signs (fun _ => false) box27489_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box27489_3_gram6_run box27489_3_gram6_left_eq box27489_3_gram6_right_eq box27489_3_gram7_checked box27489_3_gram8_checked

def box27489_3_gram4 : Tree 12 := .split 3 0x954191745471 0 7 (48510062596139) box27489_3_gram5 box27489_3_gram6
private theorem box27489_3_gram4_checked : box27489_3_gram4.checkToFrom row27489Orientation.signs (fun _ => false) box27489_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box27489_3_gram4_run box27489_3_gram4_left_eq box27489_3_gram4_right_eq box27489_3_gram5_checked box27489_3_gram6_checked

def box27489_3_gram2 : Tree 12 := .split 7 0x3210213032102130a17532707130 1 7 (-147328866501935) box27489_3_gram3 box27489_3_gram4
private theorem box27489_3_gram2_checked : box27489_3_gram2.checkToFrom row27489Orientation.signs (fun _ => false) box27489_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box27489_3_gram2_run box27489_3_gram2_left_eq box27489_3_gram2_right_eq box27489_3_gram3_checked box27489_3_gram4_checked

private def box27489_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_3_gram1_right.bind (run row27489Orientation.signs 5 0x90646072769096706072))).map Grid.toRows)
private def box27489_3_gram11_run0 : Option (Grid 12) := box27489_3_gram11_run0Rows.map Grid.ofRows
private theorem box27489_3_gram11_run0_eq : (box27489_3_gram1_right.bind (run row27489Orientation.signs 5 0x90646072769096706072)) = box27489_3_gram11_run0 := by decide +kernel

private theorem box27489_3_gram11_run : box27489_3_gram1_right.bind (run row27489Orientation.signs 5 0x90646072769096706072) = box27489_3_gram11_run0 :=
  box27489_3_gram11_run0_eq

def box27489_3_gram11 : Tree 12 := .close 5 0x90646072769096706072
private theorem box27489_3_gram11_checked : box27489_3_gram11.checkToFrom row27489Orientation.signs (fun _ => false) box27489_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box27489_3_gram11_run (by decide +kernel)

def box27489_3_gram1 : Tree 12 := .split 4 0xa781827170417621 0 7 (80191860035637) box27489_3_gram2 box27489_3_gram11
private theorem box27489_3_gram1_checked : box27489_3_gram1.checkToFrom row27489Orientation.signs (fun _ => false) box27489_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27489_3_gram1_run box27489_3_gram1_left_eq box27489_3_gram1_right_eq box27489_3_gram2_checked box27489_3_gram11_checked

private def box27489_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_3_gram0_right.bind (run row27489Orientation.signs 3 0x609496719174))).map Grid.toRows)
private def box27489_3_gram12_run0 : Option (Grid 12) := box27489_3_gram12_run0Rows.map Grid.ofRows
private theorem box27489_3_gram12_run0_eq : (box27489_3_gram0_right.bind (run row27489Orientation.signs 3 0x609496719174)) = box27489_3_gram12_run0 := by decide +kernel

private theorem box27489_3_gram12_run : box27489_3_gram0_right.bind (run row27489Orientation.signs 3 0x609496719174) = box27489_3_gram12_run0 :=
  box27489_3_gram12_run0_eq

private def box27489_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_3_gram12_run0 0 0 0 7 (93360724736226) false).map Grid.toRows)
private def box27489_3_gram12_left : Option (Grid 12) := box27489_3_gram12_leftRows.map Grid.ofRows
private theorem box27489_3_gram12_left_eq : splitChild? row27489Orientation.signs box27489_3_gram12_run0 0 0 0 7 (93360724736226) false = box27489_3_gram12_left := by decide +kernel

private def box27489_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_3_gram12_run0 0 0 0 7 (93360724736226) true).map Grid.toRows)
private def box27489_3_gram12_right : Option (Grid 12) := box27489_3_gram12_rightRows.map Grid.ofRows
private theorem box27489_3_gram12_right_eq : splitChild? row27489Orientation.signs box27489_3_gram12_run0 0 0 0 7 (93360724736226) true = box27489_3_gram12_right := by decide +kernel

private theorem box27489_3_gram13_run : box27489_3_gram12_left.bind (run row27489Orientation.signs 0 0x0) = box27489_3_gram12_left :=
  run_from_zero row27489Orientation.signs 0 box27489_3_gram12_left

private def box27489_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_3_gram12_left 0 0 1 7 (-67434296973385) false).map Grid.toRows)
private def box27489_3_gram13_left : Option (Grid 12) := box27489_3_gram13_leftRows.map Grid.ofRows
private theorem box27489_3_gram13_left_eq : splitChild? row27489Orientation.signs box27489_3_gram12_left 0 0 1 7 (-67434296973385) false = box27489_3_gram13_left := by decide +kernel

private def box27489_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_3_gram12_left 0 0 1 7 (-67434296973385) true).map Grid.toRows)
private def box27489_3_gram13_right : Option (Grid 12) := box27489_3_gram13_rightRows.map Grid.ofRows
private theorem box27489_3_gram13_right_eq : splitChild? row27489Orientation.signs box27489_3_gram12_left 0 0 1 7 (-67434296973385) true = box27489_3_gram13_right := by decide +kernel

private def box27489_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_3_gram13_left.bind (run row27489Orientation.signs 3 0x609496717641))).map Grid.toRows)
private def box27489_3_gram14_run0 : Option (Grid 12) := box27489_3_gram14_run0Rows.map Grid.ofRows
private theorem box27489_3_gram14_run0_eq : (box27489_3_gram13_left.bind (run row27489Orientation.signs 3 0x609496717641)) = box27489_3_gram14_run0 := by decide +kernel

private theorem box27489_3_gram14_run : box27489_3_gram13_left.bind (run row27489Orientation.signs 3 0x609496717641) = box27489_3_gram14_run0 :=
  box27489_3_gram14_run0_eq

private def box27489_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_3_gram14_run0 0 0 0 7 (55094494946434) false).map Grid.toRows)
private def box27489_3_gram14_left : Option (Grid 12) := box27489_3_gram14_leftRows.map Grid.ofRows
private theorem box27489_3_gram14_left_eq : splitChild? row27489Orientation.signs box27489_3_gram14_run0 0 0 0 7 (55094494946434) false = box27489_3_gram14_left := by decide +kernel

private def box27489_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_3_gram14_run0 0 0 0 7 (55094494946434) true).map Grid.toRows)
private def box27489_3_gram14_right : Option (Grid 12) := box27489_3_gram14_rightRows.map Grid.ofRows
private theorem box27489_3_gram14_right_eq : splitChild? row27489Orientation.signs box27489_3_gram14_run0 0 0 0 7 (55094494946434) true = box27489_3_gram14_right := by decide +kernel

private def box27489_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_3_gram14_left.bind (run row27489Orientation.signs 23 0x70967693907396317031762163216021917097407130213073206320731032106174706276216021213032707310))).map Grid.toRows)
private def box27489_3_gram15_run0 : Option (Grid 12) := box27489_3_gram15_run0Rows.map Grid.ofRows
private theorem box27489_3_gram15_run0_eq : (box27489_3_gram14_left.bind (run row27489Orientation.signs 23 0x70967693907396317031762163216021917097407130213073206320731032106174706276216021213032707310)) = box27489_3_gram15_run0 := by decide +kernel

private theorem box27489_3_gram15_run : box27489_3_gram14_left.bind (run row27489Orientation.signs 23 0x70967693907396317031762163216021917097407130213073206320731032106174706276216021213032707310) = box27489_3_gram15_run0 :=
  box27489_3_gram15_run0_eq

def box27489_3_gram15 : Tree 12 := .close 23 0x70967693907396317031762163216021917097407130213073206320731032106174706276216021213032707310
private theorem box27489_3_gram15_checked : box27489_3_gram15.checkToFrom row27489Orientation.signs (fun _ => false) box27489_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box27489_3_gram15_run (by decide +kernel)

private def box27489_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_3_gram14_right.bind (run row27489Orientation.signs 23 0x70966072706276906072769096707620976460727062967076407620609460729670764076206094967076206072))).map Grid.toRows)
private def box27489_3_gram16_run0 : Option (Grid 12) := box27489_3_gram16_run0Rows.map Grid.ofRows
private theorem box27489_3_gram16_run0_eq : (box27489_3_gram14_right.bind (run row27489Orientation.signs 23 0x70966072706276906072769096707620976460727062967076407620609460729670764076206094967076206072)) = box27489_3_gram16_run0 := by decide +kernel

private theorem box27489_3_gram16_run : box27489_3_gram14_right.bind (run row27489Orientation.signs 23 0x70966072706276906072769096707620976460727062967076407620609460729670764076206094967076206072) = box27489_3_gram16_run0 :=
  box27489_3_gram16_run0_eq

def box27489_3_gram16 : Tree 12 := .close 23 0x70966072706276906072769096707620976460727062967076407620609460729670764076206094967076206072
private theorem box27489_3_gram16_checked : box27489_3_gram16.checkToFrom row27489Orientation.signs (fun _ => false) box27489_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box27489_3_gram16_run (by decide +kernel)

def box27489_3_gram14 : Tree 12 := .split 3 0x609496717641 0 7 (55094494946434) box27489_3_gram15 box27489_3_gram16
private theorem box27489_3_gram14_checked : box27489_3_gram14.checkToFrom row27489Orientation.signs (fun _ => false) box27489_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box27489_3_gram14_run box27489_3_gram14_left_eq box27489_3_gram14_right_eq box27489_3_gram15_checked box27489_3_gram16_checked

private def box27489_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_3_gram13_right.bind (run row27489Orientation.signs 19 0x3210217632959265957465746174976492649671425176419541762121305471327091707310))).map Grid.toRows)
private def box27489_3_gram17_run0 : Option (Grid 12) := box27489_3_gram17_run0Rows.map Grid.ofRows
private theorem box27489_3_gram17_run0_eq : (box27489_3_gram13_right.bind (run row27489Orientation.signs 19 0x3210217632959265957465746174976492649671425176419541762121305471327091707310)) = box27489_3_gram17_run0 := by decide +kernel

private theorem box27489_3_gram17_run : box27489_3_gram13_right.bind (run row27489Orientation.signs 19 0x3210217632959265957465746174976492649671425176419541762121305471327091707310) = box27489_3_gram17_run0 :=
  box27489_3_gram17_run0_eq

def box27489_3_gram17 : Tree 12 := .close 19 0x3210217632959265957465746174976492649671425176419541762121305471327091707310
private theorem box27489_3_gram17_checked : box27489_3_gram17.checkToFrom row27489Orientation.signs (fun _ => false) box27489_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box27489_3_gram17_run (by decide +kernel)

def box27489_3_gram13 : Tree 12 := .split 0 0x0 1 7 (-67434296973385) box27489_3_gram14 box27489_3_gram17
private theorem box27489_3_gram13_checked : box27489_3_gram13.checkToFrom row27489Orientation.signs (fun _ => false) box27489_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box27489_3_gram13_run box27489_3_gram13_left_eq box27489_3_gram13_right_eq box27489_3_gram14_checked box27489_3_gram17_checked

private def box27489_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_3_gram12_right.bind (run row27489Orientation.signs 7 0x7690967097607620607270627640))).map Grid.toRows)
private def box27489_3_gram18_run0 : Option (Grid 12) := box27489_3_gram18_run0Rows.map Grid.ofRows
private theorem box27489_3_gram18_run0_eq : (box27489_3_gram12_right.bind (run row27489Orientation.signs 7 0x7690967097607620607270627640)) = box27489_3_gram18_run0 := by decide +kernel

private theorem box27489_3_gram18_run : box27489_3_gram12_right.bind (run row27489Orientation.signs 7 0x7690967097607620607270627640) = box27489_3_gram18_run0 :=
  box27489_3_gram18_run0_eq

def box27489_3_gram18 : Tree 12 := .close 7 0x7690967097607620607270627640
private theorem box27489_3_gram18_checked : box27489_3_gram18.checkToFrom row27489Orientation.signs (fun _ => false) box27489_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box27489_3_gram18_run (by decide +kernel)

def box27489_3_gram12 : Tree 12 := .split 3 0x609496719174 0 7 (93360724736226) box27489_3_gram13 box27489_3_gram18
private theorem box27489_3_gram12_checked : box27489_3_gram12.checkToFrom row27489Orientation.signs (fun _ => false) box27489_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27489_3_gram12_run box27489_3_gram12_left_eq box27489_3_gram12_right_eq box27489_3_gram13_checked box27489_3_gram18_checked

def box27489_3_gram0 : Tree 12 := .split 2 0x32102150 1 7 (-113378073571005) box27489_3_gram1 box27489_3_gram12
private theorem box27489_3_gram0_checked : box27489_3_gram0.checkToFrom row27489Orientation.signs (fun _ => false) box27489_3_start = true :=
  Tree.checkToFrom_split_eq box27489_3_gram0_run box27489_3_gram0_left_eq box27489_3_gram0_right_eq box27489_3_gram1_checked box27489_3_gram12_checked

def box27489_3 : CoherenceTree 12 := .box box27489_3_gram0

theorem box27489_3_checked : box27489_3.withAngles row27489Pattern row27489Orientation.signs row27489Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27489Pattern) (s := row27489Orientation.signs) (cuts := row27489Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27489_3_gram0)
    box27489_3_start_eq box27489_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

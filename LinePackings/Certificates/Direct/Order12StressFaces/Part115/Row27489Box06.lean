module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27489 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27489_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27489Pattern row27489Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27489_6_start : Option (Grid 12) := box27489_6_startRows.map Grid.ofRows
private theorem box27489_6_start_eq : (some (angleStart row27489Pattern row27489Cuts (206004498580110, 206373934487043))) = box27489_6_start := by decide +kernel

private def box27489_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_6_start.bind (run row27489Orientation.signs 2 0x32102150))).map Grid.toRows)
private def box27489_6_gram0_run0 : Option (Grid 12) := box27489_6_gram0_run0Rows.map Grid.ofRows
private theorem box27489_6_gram0_run0_eq : (box27489_6_start.bind (run row27489Orientation.signs 2 0x32102150)) = box27489_6_gram0_run0 := by decide +kernel

private theorem box27489_6_gram0_run : box27489_6_start.bind (run row27489Orientation.signs 2 0x32102150) = box27489_6_gram0_run0 :=
  box27489_6_gram0_run0_eq

private def box27489_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_6_gram0_run0 0 0 1 7 (-115447380884958) false).map Grid.toRows)
private def box27489_6_gram0_left : Option (Grid 12) := box27489_6_gram0_leftRows.map Grid.ofRows
private theorem box27489_6_gram0_left_eq : splitChild? row27489Orientation.signs box27489_6_gram0_run0 0 0 1 7 (-115447380884958) false = box27489_6_gram0_left := by decide +kernel

private def box27489_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_6_gram0_run0 0 0 1 7 (-115447380884958) true).map Grid.toRows)
private def box27489_6_gram0_right : Option (Grid 12) := box27489_6_gram0_rightRows.map Grid.ofRows
private theorem box27489_6_gram0_right_eq : splitChild? row27489Orientation.signs box27489_6_gram0_run0 0 0 1 7 (-115447380884958) true = box27489_6_gram0_right := by decide +kernel

private def box27489_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_6_gram0_left.bind (run row27489Orientation.signs 5 0xa287a781827170417621))).map Grid.toRows)
private def box27489_6_gram1_run0 : Option (Grid 12) := box27489_6_gram1_run0Rows.map Grid.ofRows
private theorem box27489_6_gram1_run0_eq : (box27489_6_gram0_left.bind (run row27489Orientation.signs 5 0xa287a781827170417621)) = box27489_6_gram1_run0 := by decide +kernel

private theorem box27489_6_gram1_run : box27489_6_gram0_left.bind (run row27489Orientation.signs 5 0xa287a781827170417621) = box27489_6_gram1_run0 :=
  box27489_6_gram1_run0_eq

private def box27489_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_6_gram1_run0 0 0 0 7 (79912596700472) false).map Grid.toRows)
private def box27489_6_gram1_left : Option (Grid 12) := box27489_6_gram1_leftRows.map Grid.ofRows
private theorem box27489_6_gram1_left_eq : splitChild? row27489Orientation.signs box27489_6_gram1_run0 0 0 0 7 (79912596700472) false = box27489_6_gram1_left := by decide +kernel

private def box27489_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_6_gram1_run0 0 0 0 7 (79912596700472) true).map Grid.toRows)
private def box27489_6_gram1_right : Option (Grid 12) := box27489_6_gram1_rightRows.map Grid.ofRows
private theorem box27489_6_gram1_right_eq : splitChild? row27489Orientation.signs box27489_6_gram1_run0 0 0 0 7 (79912596700472) true = box27489_6_gram1_right := by decide +kernel

private def box27489_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_6_gram1_left.bind (run row27489Orientation.signs 12 0x321021303210502121303210213032102130a17532707130))).map Grid.toRows)
private def box27489_6_gram2_run0 : Option (Grid 12) := box27489_6_gram2_run0Rows.map Grid.ofRows
private theorem box27489_6_gram2_run0_eq : (box27489_6_gram1_left.bind (run row27489Orientation.signs 12 0x321021303210502121303210213032102130a17532707130)) = box27489_6_gram2_run0 := by decide +kernel

private theorem box27489_6_gram2_run : box27489_6_gram1_left.bind (run row27489Orientation.signs 12 0x321021303210502121303210213032102130a17532707130) = box27489_6_gram2_run0 :=
  box27489_6_gram2_run0_eq

private def box27489_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_6_gram2_run0 0 0 1 7 (-145854072650592) false).map Grid.toRows)
private def box27489_6_gram2_left : Option (Grid 12) := box27489_6_gram2_leftRows.map Grid.ofRows
private theorem box27489_6_gram2_left_eq : splitChild? row27489Orientation.signs box27489_6_gram2_run0 0 0 1 7 (-145854072650592) false = box27489_6_gram2_left := by decide +kernel

private def box27489_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_6_gram2_run0 0 0 1 7 (-145854072650592) true).map Grid.toRows)
private def box27489_6_gram2_right : Option (Grid 12) := box27489_6_gram2_rightRows.map Grid.ofRows
private theorem box27489_6_gram2_right_eq : splitChild? row27489Orientation.signs box27489_6_gram2_run0 0 0 1 7 (-145854072650592) true = box27489_6_gram2_right := by decide +kernel

private def box27489_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_6_gram2_left.bind (run row27489Orientation.signs 32 0xa398a397a9b6a975a3759864976498739573a681a751963176318621732163215321954021303210a1759574617491732173867263725032a781547182713271a75176217310))).map Grid.toRows)
private def box27489_6_gram3_run0 : Option (Grid 12) := box27489_6_gram3_run0Rows.map Grid.ofRows
private theorem box27489_6_gram3_run0_eq : (box27489_6_gram2_left.bind (run row27489Orientation.signs 32 0xa398a397a9b6a975a3759864976498739573a681a751963176318621732163215321954021303210a1759574617491732173867263725032a781547182713271a75176217310)) = box27489_6_gram3_run0 := by decide +kernel

private def box27489_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_6_gram3_run0.bind (run row27489Orientation.signs 3 0xa398a397a9b6))).map Grid.toRows)
private def box27489_6_gram3_run32 : Option (Grid 12) := box27489_6_gram3_run32Rows.map Grid.ofRows
private theorem box27489_6_gram3_run32_eq : (box27489_6_gram3_run0.bind (run row27489Orientation.signs 3 0xa398a397a9b6)) = box27489_6_gram3_run32 := by decide +kernel

private theorem box27489_6_gram3_run : box27489_6_gram2_left.bind (run row27489Orientation.signs 35 0xa398a397a9b6a975a3759864976498739573a681a751963176318621732163215321954021303210a1759574617491732173867263725032a781547182713271a75176217310) = box27489_6_gram3_run32 :=
  run_from_eq row27489Orientation.signs 32 3 0xa398a397a9b6a975a3759864976498739573a681a751963176318621732163215321954021303210a1759574617491732173867263725032a781547182713271a75176217310 box27489_6_gram3_run0_eq (box27489_6_gram3_run32_eq)

def box27489_6_gram3 : Tree 12 := .close 35 0xa398a397a9b6a975a3759864976498739573a681a751963176318621732163215321954021303210a1759574617491732173867263725032a781547182713271a75176217310
private theorem box27489_6_gram3_checked : box27489_6_gram3.checkToFrom row27489Orientation.signs (fun _ => false) box27489_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box27489_6_gram3_run (by decide +kernel)

private def box27489_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_6_gram2_right.bind (run row27489Orientation.signs 3 0x954191745471))).map Grid.toRows)
private def box27489_6_gram4_run0 : Option (Grid 12) := box27489_6_gram4_run0Rows.map Grid.ofRows
private theorem box27489_6_gram4_run0_eq : (box27489_6_gram2_right.bind (run row27489Orientation.signs 3 0x954191745471)) = box27489_6_gram4_run0 := by decide +kernel

private theorem box27489_6_gram4_run : box27489_6_gram2_right.bind (run row27489Orientation.signs 3 0x954191745471) = box27489_6_gram4_run0 :=
  box27489_6_gram4_run0_eq

private def box27489_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_6_gram4_run0 0 0 0 7 (49988352393225) false).map Grid.toRows)
private def box27489_6_gram4_left : Option (Grid 12) := box27489_6_gram4_leftRows.map Grid.ofRows
private theorem box27489_6_gram4_left_eq : splitChild? row27489Orientation.signs box27489_6_gram4_run0 0 0 0 7 (49988352393225) false = box27489_6_gram4_left := by decide +kernel

private def box27489_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_6_gram4_run0 0 0 0 7 (49988352393225) true).map Grid.toRows)
private def box27489_6_gram4_right : Option (Grid 12) := box27489_6_gram4_rightRows.map Grid.ofRows
private theorem box27489_6_gram4_right_eq : splitChild? row27489Orientation.signs box27489_6_gram4_run0 0 0 0 7 (49988352393225) true = box27489_6_gram4_right := by decide +kernel

private def box27489_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_6_gram4_left.bind (run row27489Orientation.signs 32 0x916296529532913265216590321096baa6b9a9b661749264769395739273527390739653a95291524271a2614251a6216521632153216021957054707350974021303210639492649573927352739073507396539253a2814271a2614251a6216521632153215021967054704370213073203210a281602150212130957363729270327097407320))).map Grid.toRows)
private def box27489_6_gram5_run0 : Option (Grid 12) := box27489_6_gram5_run0Rows.map Grid.ofRows
private theorem box27489_6_gram5_run0_eq : (box27489_6_gram4_left.bind (run row27489Orientation.signs 32 0x916296529532913265216590321096baa6b9a9b661749264769395739273527390739653a95291524271a2614251a6216521632153216021957054707350974021303210639492649573927352739073507396539253a2814271a2614251a6216521632153215021967054704370213073203210a281602150212130957363729270327097407320)) = box27489_6_gram5_run0 := by decide +kernel

private def box27489_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_6_gram5_run0.bind (run row27489Orientation.signs 32 0x916296529532913265216590321096baa6b9a9b661749264769395739273527390739653a95291524271a2614251a621652163215321602195705470735097402130321063949264))).map Grid.toRows)
private def box27489_6_gram5_run32 : Option (Grid 12) := box27489_6_gram5_run32Rows.map Grid.ofRows
private theorem box27489_6_gram5_run32_eq : (box27489_6_gram5_run0.bind (run row27489Orientation.signs 32 0x916296529532913265216590321096baa6b9a9b661749264769395739273527390739653a95291524271a2614251a621652163215321602195705470735097402130321063949264)) = box27489_6_gram5_run32 := by decide +kernel

private def box27489_6_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_6_gram5_run32.bind (run row27489Orientation.signs 4 0x9162965295329132))).map Grid.toRows)
private def box27489_6_gram5_run64 : Option (Grid 12) := box27489_6_gram5_run64Rows.map Grid.ofRows
private theorem box27489_6_gram5_run64_eq : (box27489_6_gram5_run32.bind (run row27489Orientation.signs 4 0x9162965295329132)) = box27489_6_gram5_run64 := by decide +kernel

private theorem box27489_6_gram5_run : box27489_6_gram4_left.bind (run row27489Orientation.signs 68 0x916296529532913265216590321096baa6b9a9b661749264769395739273527390739653a95291524271a2614251a6216521632153216021957054707350974021303210639492649573927352739073507396539253a2814271a2614251a6216521632153215021967054704370213073203210a281602150212130957363729270327097407320) = box27489_6_gram5_run64 :=
  run_from_eq row27489Orientation.signs 32 36 0x916296529532913265216590321096baa6b9a9b661749264769395739273527390739653a95291524271a2614251a6216521632153216021957054707350974021303210639492649573927352739073507396539253a2814271a2614251a6216521632153215021967054704370213073203210a281602150212130957363729270327097407320 box27489_6_gram5_run0_eq (run_from_eq row27489Orientation.signs 32 4 0x916296529532913265216590321096baa6b9a9b661749264769395739273527390739653a95291524271a2614251a621652163215321602195705470735097402130321063949264 box27489_6_gram5_run32_eq (box27489_6_gram5_run64_eq))

def box27489_6_gram5 : Tree 12 := .close 68 0x916296529532913265216590321096baa6b9a9b661749264769395739273527390739653a95291524271a2614251a6216521632153216021957054707350974021303210639492649573927352739073507396539253a2814271a2614251a6216521632153215021967054704370213073203210a281602150212130957363729270327097407320
private theorem box27489_6_gram5_checked : box27489_6_gram5.checkToFrom row27489Orientation.signs (fun _ => false) box27489_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box27489_6_gram5_run (by decide +kernel)

private def box27489_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_6_gram4_right.bind (run row27489Orientation.signs 10 0x7620321060949670213076206094967060723270))).map Grid.toRows)
private def box27489_6_gram6_run0 : Option (Grid 12) := box27489_6_gram6_run0Rows.map Grid.ofRows
private theorem box27489_6_gram6_run0_eq : (box27489_6_gram4_right.bind (run row27489Orientation.signs 10 0x7620321060949670213076206094967060723270)) = box27489_6_gram6_run0 := by decide +kernel

private theorem box27489_6_gram6_run : box27489_6_gram4_right.bind (run row27489Orientation.signs 10 0x7620321060949670213076206094967060723270) = box27489_6_gram6_run0 :=
  box27489_6_gram6_run0_eq

private def box27489_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_6_gram6_run0 0 0 1 7 (-130650726767775) false).map Grid.toRows)
private def box27489_6_gram6_left : Option (Grid 12) := box27489_6_gram6_leftRows.map Grid.ofRows
private theorem box27489_6_gram6_left_eq : splitChild? row27489Orientation.signs box27489_6_gram6_run0 0 0 1 7 (-130650726767775) false = box27489_6_gram6_left := by decide +kernel

private def box27489_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_6_gram6_run0 0 0 1 7 (-130650726767775) true).map Grid.toRows)
private def box27489_6_gram6_right : Option (Grid 12) := box27489_6_gram6_rightRows.map Grid.ofRows
private theorem box27489_6_gram6_right_eq : splitChild? row27489Orientation.signs box27489_6_gram6_run0 0 0 1 7 (-130650726767775) true = box27489_6_gram6_right := by decide +kernel

private def box27489_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_6_gram6_left.bind (run row27489Orientation.signs 22 0x96baa6b9a9b6a9759764a681a751967095407620a175609495739073507386726072a7815471827176217310))).map Grid.toRows)
private def box27489_6_gram7_run0 : Option (Grid 12) := box27489_6_gram7_run0Rows.map Grid.ofRows
private theorem box27489_6_gram7_run0_eq : (box27489_6_gram6_left.bind (run row27489Orientation.signs 22 0x96baa6b9a9b6a9759764a681a751967095407620a175609495739073507386726072a7815471827176217310)) = box27489_6_gram7_run0 := by decide +kernel

private theorem box27489_6_gram7_run : box27489_6_gram6_left.bind (run row27489Orientation.signs 22 0x96baa6b9a9b6a9759764a681a751967095407620a175609495739073507386726072a7815471827176217310) = box27489_6_gram7_run0 :=
  box27489_6_gram7_run0_eq

def box27489_6_gram7 : Tree 12 := .close 22 0x96baa6b9a9b6a9759764a681a751967095407620a175609495739073507386726072a7815471827176217310
private theorem box27489_6_gram7_checked : box27489_6_gram7.checkToFrom row27489Orientation.signs (fun _ => false) box27489_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box27489_6_gram7_run (by decide +kernel)

private def box27489_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_6_gram6_right.bind (run row27489Orientation.signs 3 0x926442765471))).map Grid.toRows)
private def box27489_6_gram8_run0 : Option (Grid 12) := box27489_6_gram8_run0Rows.map Grid.ofRows
private theorem box27489_6_gram8_run0_eq : (box27489_6_gram6_right.bind (run row27489Orientation.signs 3 0x926442765471)) = box27489_6_gram8_run0 := by decide +kernel

private theorem box27489_6_gram8_run : box27489_6_gram6_right.bind (run row27489Orientation.signs 3 0x926442765471) = box27489_6_gram8_run0 :=
  box27489_6_gram8_run0_eq

private def box27489_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_6_gram8_run0 0 0 0 7 (64950474546848) false).map Grid.toRows)
private def box27489_6_gram8_left : Option (Grid 12) := box27489_6_gram8_leftRows.map Grid.ofRows
private theorem box27489_6_gram8_left_eq : splitChild? row27489Orientation.signs box27489_6_gram8_run0 0 0 0 7 (64950474546848) false = box27489_6_gram8_left := by decide +kernel

private def box27489_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_6_gram8_run0 0 0 0 7 (64950474546848) true).map Grid.toRows)
private def box27489_6_gram8_right : Option (Grid 12) := box27489_6_gram8_rightRows.map Grid.ofRows
private theorem box27489_6_gram8_right_eq : splitChild? row27489Orientation.signs box27489_6_gram8_run0 0 0 0 7 (64950474546848) true = box27489_6_gram8_right := by decide +kernel

private def box27489_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_6_gram8_left.bind (run row27489Orientation.signs 28 0x9073739290729270321032979764926496709270427021702130762032109764425192316021917076402130609497644071967032707310))).map Grid.toRows)
private def box27489_6_gram9_run0 : Option (Grid 12) := box27489_6_gram9_run0Rows.map Grid.ofRows
private theorem box27489_6_gram9_run0_eq : (box27489_6_gram8_left.bind (run row27489Orientation.signs 28 0x9073739290729270321032979764926496709270427021702130762032109764425192316021917076402130609497644071967032707310)) = box27489_6_gram9_run0 := by decide +kernel

private theorem box27489_6_gram9_run : box27489_6_gram8_left.bind (run row27489Orientation.signs 28 0x9073739290729270321032979764926496709270427021702130762032109764425192316021917076402130609497644071967032707310) = box27489_6_gram9_run0 :=
  box27489_6_gram9_run0_eq

def box27489_6_gram9 : Tree 12 := .close 28 0x9073739290729270321032979764926496709270427021702130762032109764425192316021917076402130609497644071967032707310
private theorem box27489_6_gram9_checked : box27489_6_gram9.checkToFrom row27489Orientation.signs (fun _ => false) box27489_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box27489_6_gram9_run (by decide +kernel)

private def box27489_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_6_gram8_right.bind (run row27489Orientation.signs 6 0x709697646072967076407620))).map Grid.toRows)
private def box27489_6_gram10_run0 : Option (Grid 12) := box27489_6_gram10_run0Rows.map Grid.ofRows
private theorem box27489_6_gram10_run0_eq : (box27489_6_gram8_right.bind (run row27489Orientation.signs 6 0x709697646072967076407620)) = box27489_6_gram10_run0 := by decide +kernel

private theorem box27489_6_gram10_run : box27489_6_gram8_right.bind (run row27489Orientation.signs 6 0x709697646072967076407620) = box27489_6_gram10_run0 :=
  box27489_6_gram10_run0_eq

def box27489_6_gram10 : Tree 12 := .close 6 0x709697646072967076407620
private theorem box27489_6_gram10_checked : box27489_6_gram10.checkToFrom row27489Orientation.signs (fun _ => false) box27489_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box27489_6_gram10_run (by decide +kernel)

def box27489_6_gram8 : Tree 12 := .split 3 0x926442765471 0 7 (64950474546848) box27489_6_gram9 box27489_6_gram10
private theorem box27489_6_gram8_checked : box27489_6_gram8.checkToFrom row27489Orientation.signs (fun _ => false) box27489_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box27489_6_gram8_run box27489_6_gram8_left_eq box27489_6_gram8_right_eq box27489_6_gram9_checked box27489_6_gram10_checked

def box27489_6_gram6 : Tree 12 := .split 10 0x7620321060949670213076206094967060723270 1 7 (-130650726767775) box27489_6_gram7 box27489_6_gram8
private theorem box27489_6_gram6_checked : box27489_6_gram6.checkToFrom row27489Orientation.signs (fun _ => false) box27489_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box27489_6_gram6_run box27489_6_gram6_left_eq box27489_6_gram6_right_eq box27489_6_gram7_checked box27489_6_gram8_checked

def box27489_6_gram4 : Tree 12 := .split 3 0x954191745471 0 7 (49988352393225) box27489_6_gram5 box27489_6_gram6
private theorem box27489_6_gram4_checked : box27489_6_gram4.checkToFrom row27489Orientation.signs (fun _ => false) box27489_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box27489_6_gram4_run box27489_6_gram4_left_eq box27489_6_gram4_right_eq box27489_6_gram5_checked box27489_6_gram6_checked

def box27489_6_gram2 : Tree 12 := .split 12 0x321021303210502121303210213032102130a17532707130 1 7 (-145854072650592) box27489_6_gram3 box27489_6_gram4
private theorem box27489_6_gram2_checked : box27489_6_gram2.checkToFrom row27489Orientation.signs (fun _ => false) box27489_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27489_6_gram2_run box27489_6_gram2_left_eq box27489_6_gram2_right_eq box27489_6_gram3_checked box27489_6_gram4_checked

private def box27489_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_6_gram1_right.bind (run row27489Orientation.signs 8 0x90646072769096706072703171307310))).map Grid.toRows)
private def box27489_6_gram11_run0 : Option (Grid 12) := box27489_6_gram11_run0Rows.map Grid.ofRows
private theorem box27489_6_gram11_run0_eq : (box27489_6_gram1_right.bind (run row27489Orientation.signs 8 0x90646072769096706072703171307310)) = box27489_6_gram11_run0 := by decide +kernel

private theorem box27489_6_gram11_run : box27489_6_gram1_right.bind (run row27489Orientation.signs 8 0x90646072769096706072703171307310) = box27489_6_gram11_run0 :=
  box27489_6_gram11_run0_eq

def box27489_6_gram11 : Tree 12 := .close 8 0x90646072769096706072703171307310
private theorem box27489_6_gram11_checked : box27489_6_gram11.checkToFrom row27489Orientation.signs (fun _ => false) box27489_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box27489_6_gram11_run (by decide +kernel)

def box27489_6_gram1 : Tree 12 := .split 5 0xa287a781827170417621 0 7 (79912596700472) box27489_6_gram2 box27489_6_gram11
private theorem box27489_6_gram1_checked : box27489_6_gram1.checkToFrom row27489Orientation.signs (fun _ => false) box27489_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27489_6_gram1_run box27489_6_gram1_left_eq box27489_6_gram1_right_eq box27489_6_gram2_checked box27489_6_gram11_checked

private def box27489_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_6_gram0_right.bind (run row27489Orientation.signs 3 0x609496719174))).map Grid.toRows)
private def box27489_6_gram12_run0 : Option (Grid 12) := box27489_6_gram12_run0Rows.map Grid.ofRows
private theorem box27489_6_gram12_run0_eq : (box27489_6_gram0_right.bind (run row27489Orientation.signs 3 0x609496719174)) = box27489_6_gram12_run0 := by decide +kernel

private theorem box27489_6_gram12_run : box27489_6_gram0_right.bind (run row27489Orientation.signs 3 0x609496719174) = box27489_6_gram12_run0 :=
  box27489_6_gram12_run0_eq

private def box27489_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_6_gram12_run0 0 0 0 7 (103617387801500) false).map Grid.toRows)
private def box27489_6_gram12_left : Option (Grid 12) := box27489_6_gram12_leftRows.map Grid.ofRows
private theorem box27489_6_gram12_left_eq : splitChild? row27489Orientation.signs box27489_6_gram12_run0 0 0 0 7 (103617387801500) false = box27489_6_gram12_left := by decide +kernel

private def box27489_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_6_gram12_run0 0 0 0 7 (103617387801500) true).map Grid.toRows)
private def box27489_6_gram12_right : Option (Grid 12) := box27489_6_gram12_rightRows.map Grid.ofRows
private theorem box27489_6_gram12_right_eq : splitChild? row27489Orientation.signs box27489_6_gram12_run0 0 0 0 7 (103617387801500) true = box27489_6_gram12_right := by decide +kernel

private theorem box27489_6_gram13_run : box27489_6_gram12_left.bind (run row27489Orientation.signs 0 0x0) = box27489_6_gram12_left :=
  run_from_zero row27489Orientation.signs 0 box27489_6_gram12_left

private def box27489_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_6_gram12_left 0 0 1 7 (-69984104083916) false).map Grid.toRows)
private def box27489_6_gram13_left : Option (Grid 12) := box27489_6_gram13_leftRows.map Grid.ofRows
private theorem box27489_6_gram13_left_eq : splitChild? row27489Orientation.signs box27489_6_gram12_left 0 0 1 7 (-69984104083916) false = box27489_6_gram13_left := by decide +kernel

private def box27489_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_6_gram12_left 0 0 1 7 (-69984104083916) true).map Grid.toRows)
private def box27489_6_gram13_right : Option (Grid 12) := box27489_6_gram13_rightRows.map Grid.ofRows
private theorem box27489_6_gram13_right_eq : splitChild? row27489Orientation.signs box27489_6_gram12_left 0 0 1 7 (-69984104083916) true = box27489_6_gram13_right := by decide +kernel

private def box27489_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_6_gram13_left.bind (run row27489Orientation.signs 2 0x60949671))).map Grid.toRows)
private def box27489_6_gram14_run0 : Option (Grid 12) := box27489_6_gram14_run0Rows.map Grid.ofRows
private theorem box27489_6_gram14_run0_eq : (box27489_6_gram13_left.bind (run row27489Orientation.signs 2 0x60949671)) = box27489_6_gram14_run0 := by decide +kernel

private theorem box27489_6_gram14_run : box27489_6_gram13_left.bind (run row27489Orientation.signs 2 0x60949671) = box27489_6_gram14_run0 :=
  box27489_6_gram14_run0_eq

private def box27489_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_6_gram14_run0 0 0 0 7 (61840747943739) false).map Grid.toRows)
private def box27489_6_gram14_left : Option (Grid 12) := box27489_6_gram14_leftRows.map Grid.ofRows
private theorem box27489_6_gram14_left_eq : splitChild? row27489Orientation.signs box27489_6_gram14_run0 0 0 0 7 (61840747943739) false = box27489_6_gram14_left := by decide +kernel

private def box27489_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_6_gram14_run0 0 0 0 7 (61840747943739) true).map Grid.toRows)
private def box27489_6_gram14_right : Option (Grid 12) := box27489_6_gram14_rightRows.map Grid.ofRows
private theorem box27489_6_gram14_right_eq : splitChild? row27489Orientation.signs box27489_6_gram14_run0 0 0 0 7 (61840747943739) true = box27489_6_gram14_right := by decide +kernel

private def box27489_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_6_gram14_left.bind (run row27489Orientation.signs 32 0x60546593659295329541923165216321957021306120531052103210639763946094617497649264916454714371427150714361425140519541762150219670547032709170713021307320731032106174507370625471762163215321602150213270713021307320731032106094617470627621602196702130632032106021213032707310))).map Grid.toRows)
private def box27489_6_gram15_run0 : Option (Grid 12) := box27489_6_gram15_run0Rows.map Grid.ofRows
private theorem box27489_6_gram15_run0_eq : (box27489_6_gram14_left.bind (run row27489Orientation.signs 32 0x60546593659295329541923165216321957021306120531052103210639763946094617497649264916454714371427150714361425140519541762150219670547032709170713021307320731032106174507370625471762163215321602150213270713021307320731032106094617470627621602196702130632032106021213032707310)) = box27489_6_gram15_run0 := by decide +kernel

private def box27489_6_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_6_gram15_run0.bind (run row27489Orientation.signs 32 0x605465936592953295419231652163219570213061205310521032106397639460946174976492649164547143714271507143614251405195417621502196705470327091707130))).map Grid.toRows)
private def box27489_6_gram15_run32 : Option (Grid 12) := box27489_6_gram15_run32Rows.map Grid.ofRows
private theorem box27489_6_gram15_run32_eq : (box27489_6_gram15_run0.bind (run row27489Orientation.signs 32 0x605465936592953295419231652163219570213061205310521032106397639460946174976492649164547143714271507143614251405195417621502196705470327091707130)) = box27489_6_gram15_run32 := by decide +kernel

private def box27489_6_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_6_gram15_run32.bind (run row27489Orientation.signs 4 0x6054659365929532))).map Grid.toRows)
private def box27489_6_gram15_run64 : Option (Grid 12) := box27489_6_gram15_run64Rows.map Grid.ofRows
private theorem box27489_6_gram15_run64_eq : (box27489_6_gram15_run32.bind (run row27489Orientation.signs 4 0x6054659365929532)) = box27489_6_gram15_run64 := by decide +kernel

private theorem box27489_6_gram15_run : box27489_6_gram14_left.bind (run row27489Orientation.signs 68 0x60546593659295329541923165216321957021306120531052103210639763946094617497649264916454714371427150714361425140519541762150219670547032709170713021307320731032106174507370625471762163215321602150213270713021307320731032106094617470627621602196702130632032106021213032707310) = box27489_6_gram15_run64 :=
  run_from_eq row27489Orientation.signs 32 36 0x60546593659295329541923165216321957021306120531052103210639763946094617497649264916454714371427150714361425140519541762150219670547032709170713021307320731032106174507370625471762163215321602150213270713021307320731032106094617470627621602196702130632032106021213032707310 box27489_6_gram15_run0_eq (run_from_eq row27489Orientation.signs 32 4 0x605465936592953295419231652163219570213061205310521032106397639460946174976492649164547143714271507143614251405195417621502196705470327091707130 box27489_6_gram15_run32_eq (box27489_6_gram15_run64_eq))

def box27489_6_gram15 : Tree 12 := .close 68 0x60546593659295329541923165216321957021306120531052103210639763946094617497649264916454714371427150714361425140519541762150219670547032709170713021307320731032106174507370625471762163215321602150213270713021307320731032106094617470627621602196702130632032106021213032707310
private theorem box27489_6_gram15_checked : box27489_6_gram15.checkToFrom row27489Orientation.signs (fun _ => false) box27489_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box27489_6_gram15_run (by decide +kernel)

private def box27489_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_6_gram14_right.bind (run row27489Orientation.signs 30 0x709697646072706276909670762060727062764060949670764076206094607296707640762060949670607276406094967076406094967060727640))).map Grid.toRows)
private def box27489_6_gram16_run0 : Option (Grid 12) := box27489_6_gram16_run0Rows.map Grid.ofRows
private theorem box27489_6_gram16_run0_eq : (box27489_6_gram14_right.bind (run row27489Orientation.signs 30 0x709697646072706276909670762060727062764060949670764076206094607296707640762060949670607276406094967076406094967060727640)) = box27489_6_gram16_run0 := by decide +kernel

private theorem box27489_6_gram16_run : box27489_6_gram14_right.bind (run row27489Orientation.signs 30 0x709697646072706276909670762060727062764060949670764076206094607296707640762060949670607276406094967076406094967060727640) = box27489_6_gram16_run0 :=
  box27489_6_gram16_run0_eq

def box27489_6_gram16 : Tree 12 := .close 30 0x709697646072706276909670762060727062764060949670764076206094607296707640762060949670607276406094967076406094967060727640
private theorem box27489_6_gram16_checked : box27489_6_gram16.checkToFrom row27489Orientation.signs (fun _ => false) box27489_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box27489_6_gram16_run (by decide +kernel)

def box27489_6_gram14 : Tree 12 := .split 2 0x60949671 0 7 (61840747943739) box27489_6_gram15 box27489_6_gram16
private theorem box27489_6_gram14_checked : box27489_6_gram14.checkToFrom row27489Orientation.signs (fun _ => false) box27489_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box27489_6_gram14_run box27489_6_gram14_left_eq box27489_6_gram14_right_eq box27489_6_gram15_checked box27489_6_gram16_checked

private def box27489_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_6_gram13_right.bind (run row27489Orientation.signs 25 0x6521213061205210321060946574547150717051405150213270215073105074715470629671547176416094715496715471))).map Grid.toRows)
private def box27489_6_gram17_run0 : Option (Grid 12) := box27489_6_gram17_run0Rows.map Grid.ofRows
private theorem box27489_6_gram17_run0_eq : (box27489_6_gram13_right.bind (run row27489Orientation.signs 25 0x6521213061205210321060946574547150717051405150213270215073105074715470629671547176416094715496715471)) = box27489_6_gram17_run0 := by decide +kernel

private theorem box27489_6_gram17_run : box27489_6_gram13_right.bind (run row27489Orientation.signs 25 0x6521213061205210321060946574547150717051405150213270215073105074715470629671547176416094715496715471) = box27489_6_gram17_run0 :=
  box27489_6_gram17_run0_eq

def box27489_6_gram17 : Tree 12 := .close 25 0x6521213061205210321060946574547150717051405150213270215073105074715470629671547176416094715496715471
private theorem box27489_6_gram17_checked : box27489_6_gram17.checkToFrom row27489Orientation.signs (fun _ => false) box27489_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box27489_6_gram17_run (by decide +kernel)

def box27489_6_gram13 : Tree 12 := .split 0 0x0 1 7 (-69984104083916) box27489_6_gram14 box27489_6_gram17
private theorem box27489_6_gram13_checked : box27489_6_gram13.checkToFrom row27489Orientation.signs (fun _ => false) box27489_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box27489_6_gram13_run box27489_6_gram13_left_eq box27489_6_gram13_right_eq box27489_6_gram14_checked box27489_6_gram17_checked

private def box27489_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_6_gram12_right.bind (run row27489Orientation.signs 5 0x97609640607270627640))).map Grid.toRows)
private def box27489_6_gram18_run0 : Option (Grid 12) := box27489_6_gram18_run0Rows.map Grid.ofRows
private theorem box27489_6_gram18_run0_eq : (box27489_6_gram12_right.bind (run row27489Orientation.signs 5 0x97609640607270627640)) = box27489_6_gram18_run0 := by decide +kernel

private theorem box27489_6_gram18_run : box27489_6_gram12_right.bind (run row27489Orientation.signs 5 0x97609640607270627640) = box27489_6_gram18_run0 :=
  box27489_6_gram18_run0_eq

def box27489_6_gram18 : Tree 12 := .close 5 0x97609640607270627640
private theorem box27489_6_gram18_checked : box27489_6_gram18.checkToFrom row27489Orientation.signs (fun _ => false) box27489_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box27489_6_gram18_run (by decide +kernel)

def box27489_6_gram12 : Tree 12 := .split 3 0x609496719174 0 7 (103617387801500) box27489_6_gram13 box27489_6_gram18
private theorem box27489_6_gram12_checked : box27489_6_gram12.checkToFrom row27489Orientation.signs (fun _ => false) box27489_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27489_6_gram12_run box27489_6_gram12_left_eq box27489_6_gram12_right_eq box27489_6_gram13_checked box27489_6_gram18_checked

def box27489_6_gram0 : Tree 12 := .split 2 0x32102150 1 7 (-115447380884958) box27489_6_gram1 box27489_6_gram12
private theorem box27489_6_gram0_checked : box27489_6_gram0.checkToFrom row27489Orientation.signs (fun _ => false) box27489_6_start = true :=
  Tree.checkToFrom_split_eq box27489_6_gram0_run box27489_6_gram0_left_eq box27489_6_gram0_right_eq box27489_6_gram1_checked box27489_6_gram12_checked

def box27489_6 : CoherenceTree 12 := .box box27489_6_gram0

theorem box27489_6_checked : box27489_6.withAngles row27489Pattern row27489Orientation.signs row27489Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27489Pattern) (s := row27489Orientation.signs) (cuts := row27489Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27489_6_gram0)
    box27489_6_start_eq box27489_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

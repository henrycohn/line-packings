module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27477 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27477_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27477Pattern row27477Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27477_4_start : Option (Grid 12) := box27477_4_startRows.map Grid.ofRows
private theorem box27477_4_start_eq : (some (angleStart row27477Pattern row27477Cuts (205265626766245, 205635062673177))) = box27477_4_start := by decide +kernel

private theorem box27477_4_gram0_run : box27477_4_start.bind (run row27477Orientation.signs 0 0x0) = box27477_4_start :=
  run_from_zero row27477Orientation.signs 0 box27477_4_start

private def box27477_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_4_start 0 0 1 7 (-114066519206826) false).map Grid.toRows)
private def box27477_4_gram0_left : Option (Grid 12) := box27477_4_gram0_leftRows.map Grid.ofRows
private theorem box27477_4_gram0_left_eq : splitChild? row27477Orientation.signs box27477_4_start 0 0 1 7 (-114066519206826) false = box27477_4_gram0_left := by decide +kernel

private def box27477_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_4_start 0 0 1 7 (-114066519206826) true).map Grid.toRows)
private def box27477_4_gram0_right : Option (Grid 12) := box27477_4_gram0_rightRows.map Grid.ofRows
private theorem box27477_4_gram0_right_eq : splitChild? row27477Orientation.signs box27477_4_start 0 0 1 7 (-114066519206826) true = box27477_4_gram0_right := by decide +kernel

private def box27477_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_4_gram0_left.bind (run row27477Orientation.signs 2 0x70417621))).map Grid.toRows)
private def box27477_4_gram1_run0 : Option (Grid 12) := box27477_4_gram1_run0Rows.map Grid.ofRows
private theorem box27477_4_gram1_run0_eq : (box27477_4_gram0_left.bind (run row27477Orientation.signs 2 0x70417621)) = box27477_4_gram1_run0 := by decide +kernel

private theorem box27477_4_gram1_run : box27477_4_gram0_left.bind (run row27477Orientation.signs 2 0x70417621) = box27477_4_gram1_run0 :=
  box27477_4_gram1_run0_eq

private def box27477_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_4_gram1_run0 0 0 0 7 (80101381723603) false).map Grid.toRows)
private def box27477_4_gram1_left : Option (Grid 12) := box27477_4_gram1_leftRows.map Grid.ofRows
private theorem box27477_4_gram1_left_eq : splitChild? row27477Orientation.signs box27477_4_gram1_run0 0 0 0 7 (80101381723603) false = box27477_4_gram1_left := by decide +kernel

private def box27477_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_4_gram1_run0 0 0 0 7 (80101381723603) true).map Grid.toRows)
private def box27477_4_gram1_right : Option (Grid 12) := box27477_4_gram1_rightRows.map Grid.ofRows
private theorem box27477_4_gram1_right_eq : splitChild? row27477Orientation.signs box27477_4_gram1_run0 0 0 0 7 (80101381723603) true = box27477_4_gram1_right := by decide +kernel

private def box27477_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_4_gram1_left.bind (run row27477Orientation.signs 6 0x321021303210213032707130))).map Grid.toRows)
private def box27477_4_gram2_run0 : Option (Grid 12) := box27477_4_gram2_run0Rows.map Grid.ofRows
private theorem box27477_4_gram2_run0_eq : (box27477_4_gram1_left.bind (run row27477Orientation.signs 6 0x321021303210213032707130)) = box27477_4_gram2_run0 := by decide +kernel

private theorem box27477_4_gram2_run : box27477_4_gram1_left.bind (run row27477Orientation.signs 6 0x321021303210213032707130) = box27477_4_gram2_run0 :=
  box27477_4_gram2_run0_eq

private def box27477_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_4_gram2_run0 0 0 1 7 (-146841916997060) false).map Grid.toRows)
private def box27477_4_gram2_left : Option (Grid 12) := box27477_4_gram2_leftRows.map Grid.ofRows
private theorem box27477_4_gram2_left_eq : splitChild? row27477Orientation.signs box27477_4_gram2_run0 0 0 1 7 (-146841916997060) false = box27477_4_gram2_left := by decide +kernel

private def box27477_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_4_gram2_run0 0 0 1 7 (-146841916997060) true).map Grid.toRows)
private def box27477_4_gram2_right : Option (Grid 12) := box27477_4_gram2_rightRows.map Grid.ofRows
private theorem box27477_4_gram2_right_eq : splitChild? row27477Orientation.signs box27477_4_gram2_run0 0 0 1 7 (-146841916997060) true = box27477_4_gram2_right := by decide +kernel

private def box27477_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_4_gram2_left.bind (run row27477Orientation.signs 25 0x9163916291329631923163212130321092644281425196312130321061749173217376536372635254718271327176217310))).map Grid.toRows)
private def box27477_4_gram3_run0 : Option (Grid 12) := box27477_4_gram3_run0Rows.map Grid.ofRows
private theorem box27477_4_gram3_run0_eq : (box27477_4_gram2_left.bind (run row27477Orientation.signs 25 0x9163916291329631923163212130321092644281425196312130321061749173217376536372635254718271327176217310)) = box27477_4_gram3_run0 := by decide +kernel

private theorem box27477_4_gram3_run : box27477_4_gram2_left.bind (run row27477Orientation.signs 25 0x9163916291329631923163212130321092644281425196312130321061749173217376536372635254718271327176217310) = box27477_4_gram3_run0 :=
  box27477_4_gram3_run0_eq

def box27477_4_gram3 : Tree 12 := .close 25 0x9163916291329631923163212130321092644281425196312130321061749173217376536372635254718271327176217310
private theorem box27477_4_gram3_checked : box27477_4_gram3.checkToFrom row27477Orientation.signs (fun _ => false) box27477_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box27477_4_gram3_run (by decide +kernel)

private def box27477_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_4_gram2_right.bind (run row27477Orientation.signs 3 0x954191745471))).map Grid.toRows)
private def box27477_4_gram4_run0 : Option (Grid 12) := box27477_4_gram4_run0Rows.map Grid.ofRows
private theorem box27477_4_gram4_run0_eq : (box27477_4_gram2_right.bind (run row27477Orientation.signs 3 0x954191745471)) = box27477_4_gram4_run0 := by decide +kernel

private theorem box27477_4_gram4_run : box27477_4_gram2_right.bind (run row27477Orientation.signs 3 0x954191745471) = box27477_4_gram4_run0 :=
  box27477_4_gram4_run0_eq

private def box27477_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_4_gram4_run0 0 0 0 7 (49003160825756) false).map Grid.toRows)
private def box27477_4_gram4_left : Option (Grid 12) := box27477_4_gram4_leftRows.map Grid.ofRows
private theorem box27477_4_gram4_left_eq : splitChild? row27477Orientation.signs box27477_4_gram4_run0 0 0 0 7 (49003160825756) false = box27477_4_gram4_left := by decide +kernel

private def box27477_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_4_gram4_run0 0 0 0 7 (49003160825756) true).map Grid.toRows)
private def box27477_4_gram4_right : Option (Grid 12) := box27477_4_gram4_rightRows.map Grid.ofRows
private theorem box27477_4_gram4_right_eq : splitChild? row27477Orientation.signs box27477_4_gram4_run0 0 0 0 7 (49003160825756) true = box27477_4_gram4_right := by decide +kernel

private def box27477_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_4_gram4_left.bind (run row27477Orientation.signs 32 0x3210219661949264927391629132967073509740213032109175609492649273907350734271425192317621602150219670957054702130732032106021502121309270327091709740))).map Grid.toRows)
private def box27477_4_gram5_run0 : Option (Grid 12) := box27477_4_gram5_run0Rows.map Grid.ofRows
private theorem box27477_4_gram5_run0_eq : (box27477_4_gram4_left.bind (run row27477Orientation.signs 32 0x3210219661949264927391629132967073509740213032109175609492649273907350734271425192317621602150219670957054702130732032106021502121309270327091709740)) = box27477_4_gram5_run0 := by decide +kernel

private def box27477_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_4_gram5_run0.bind (run row27477Orientation.signs 5 0x32102196619492649273))).map Grid.toRows)
private def box27477_4_gram5_run32 : Option (Grid 12) := box27477_4_gram5_run32Rows.map Grid.ofRows
private theorem box27477_4_gram5_run32_eq : (box27477_4_gram5_run0.bind (run row27477Orientation.signs 5 0x32102196619492649273)) = box27477_4_gram5_run32 := by decide +kernel

private theorem box27477_4_gram5_run : box27477_4_gram4_left.bind (run row27477Orientation.signs 37 0x3210219661949264927391629132967073509740213032109175609492649273907350734271425192317621602150219670957054702130732032106021502121309270327091709740) = box27477_4_gram5_run32 :=
  run_from_eq row27477Orientation.signs 32 5 0x3210219661949264927391629132967073509740213032109175609492649273907350734271425192317621602150219670957054702130732032106021502121309270327091709740 box27477_4_gram5_run0_eq (box27477_4_gram5_run32_eq)

def box27477_4_gram5 : Tree 12 := .close 37 0x3210219661949264927391629132967073509740213032109175609492649273907350734271425192317621602150219670957054702130732032106021502121309270327091709740
private theorem box27477_4_gram5_checked : box27477_4_gram5.checkToFrom row27477Orientation.signs (fun _ => false) box27477_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box27477_4_gram5_run (by decide +kernel)

private def box27477_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_4_gram4_right.bind (run row27477Orientation.signs 12 0x502196707620321060949670213076206094967060723270))).map Grid.toRows)
private def box27477_4_gram6_run0 : Option (Grid 12) := box27477_4_gram6_run0Rows.map Grid.ofRows
private theorem box27477_4_gram6_run0_eq : (box27477_4_gram4_right.bind (run row27477Orientation.signs 12 0x502196707620321060949670213076206094967060723270)) = box27477_4_gram6_run0 := by decide +kernel

private theorem box27477_4_gram6_run : box27477_4_gram4_right.bind (run row27477Orientation.signs 12 0x502196707620321060949670213076206094967060723270) = box27477_4_gram6_run0 :=
  box27477_4_gram6_run0_eq

private def box27477_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_4_gram6_run0 0 0 1 7 (-130454218101943) false).map Grid.toRows)
private def box27477_4_gram6_left : Option (Grid 12) := box27477_4_gram6_leftRows.map Grid.ofRows
private theorem box27477_4_gram6_left_eq : splitChild? row27477Orientation.signs box27477_4_gram6_run0 0 0 1 7 (-130454218101943) false = box27477_4_gram6_left := by decide +kernel

private def box27477_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_4_gram6_run0 0 0 1 7 (-130454218101943) true).map Grid.toRows)
private def box27477_4_gram6_right : Option (Grid 12) := box27477_4_gram6_rightRows.map Grid.ofRows
private theorem box27477_4_gram6_right_eq : splitChild? row27477Orientation.signs box27477_4_gram6_run0 0 0 1 7 (-130454218101943) true = box27477_4_gram6_right := by decide +kernel

private def box27477_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_4_gram6_left.bind (run row27477Orientation.signs 32 0x9760762070969076609490736072706240317690967043507620609497649073405150414031502196704350213076206094976490735073607254714371327176217310))).map Grid.toRows)
private def box27477_4_gram7_run0 : Option (Grid 12) := box27477_4_gram7_run0Rows.map Grid.ofRows
private theorem box27477_4_gram7_run0_eq : (box27477_4_gram6_left.bind (run row27477Orientation.signs 32 0x9760762070969076609490736072706240317690967043507620609497649073405150414031502196704350213076206094976490735073607254714371327176217310)) = box27477_4_gram7_run0 := by decide +kernel

private def box27477_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_4_gram7_run0.bind (run row27477Orientation.signs 2 0x97607620))).map Grid.toRows)
private def box27477_4_gram7_run32 : Option (Grid 12) := box27477_4_gram7_run32Rows.map Grid.ofRows
private theorem box27477_4_gram7_run32_eq : (box27477_4_gram7_run0.bind (run row27477Orientation.signs 2 0x97607620)) = box27477_4_gram7_run32 := by decide +kernel

private theorem box27477_4_gram7_run : box27477_4_gram6_left.bind (run row27477Orientation.signs 34 0x9760762070969076609490736072706240317690967043507620609497649073405150414031502196704350213076206094976490735073607254714371327176217310) = box27477_4_gram7_run32 :=
  run_from_eq row27477Orientation.signs 32 2 0x9760762070969076609490736072706240317690967043507620609497649073405150414031502196704350213076206094976490735073607254714371327176217310 box27477_4_gram7_run0_eq (box27477_4_gram7_run32_eq)

def box27477_4_gram7 : Tree 12 := .close 34 0x9760762070969076609490736072706240317690967043507620609497649073405150414031502196704350213076206094976490735073607254714371327176217310
private theorem box27477_4_gram7_checked : box27477_4_gram7.checkToFrom row27477Orientation.signs (fun _ => false) box27477_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box27477_4_gram7_run (by decide +kernel)

private def box27477_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_4_gram6_right.bind (run row27477Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27477_4_gram8_run0 : Option (Grid 12) := box27477_4_gram8_run0Rows.map Grid.ofRows
private theorem box27477_4_gram8_run0_eq : (box27477_4_gram6_right.bind (run row27477Orientation.signs 1 0x5471)) = box27477_4_gram8_run0 := by decide +kernel

private theorem box27477_4_gram8_run : box27477_4_gram6_right.bind (run row27477Orientation.signs 1 0x5471) = box27477_4_gram8_run0 :=
  box27477_4_gram8_run0_eq

private def box27477_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_4_gram8_run0 0 0 0 7 (64552271274679) false).map Grid.toRows)
private def box27477_4_gram8_left : Option (Grid 12) := box27477_4_gram8_leftRows.map Grid.ofRows
private theorem box27477_4_gram8_left_eq : splitChild? row27477Orientation.signs box27477_4_gram8_run0 0 0 0 7 (64552271274679) false = box27477_4_gram8_left := by decide +kernel

private def box27477_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_4_gram8_run0 0 0 0 7 (64552271274679) true).map Grid.toRows)
private def box27477_4_gram8_right : Option (Grid 12) := box27477_4_gram8_rightRows.map Grid.ofRows
private theorem box27477_4_gram8_right_eq : splitChild? row27477Orientation.signs box27477_4_gram8_run0 0 0 0 7 (64552271274679) true = box27477_4_gram8_right := by decide +kernel

private def box27477_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_4_gram8_left.bind (run row27477Orientation.signs 26 0x95305310509390729532954192705310321091769764926450714251502196704270764021307620427660945074407132707620))).map Grid.toRows)
private def box27477_4_gram9_run0 : Option (Grid 12) := box27477_4_gram9_run0Rows.map Grid.ofRows
private theorem box27477_4_gram9_run0_eq : (box27477_4_gram8_left.bind (run row27477Orientation.signs 26 0x95305310509390729532954192705310321091769764926450714251502196704270764021307620427660945074407132707620)) = box27477_4_gram9_run0 := by decide +kernel

private theorem box27477_4_gram9_run : box27477_4_gram8_left.bind (run row27477Orientation.signs 26 0x95305310509390729532954192705310321091769764926450714251502196704270764021307620427660945074407132707620) = box27477_4_gram9_run0 :=
  box27477_4_gram9_run0_eq

def box27477_4_gram9 : Tree 12 := .close 26 0x95305310509390729532954192705310321091769764926450714251502196704270764021307620427660945074407132707620
private theorem box27477_4_gram9_checked : box27477_4_gram9.checkToFrom row27477Orientation.signs (fun _ => false) box27477_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box27477_4_gram9_run (by decide +kernel)

private def box27477_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_4_gram8_right.bind (run row27477Orientation.signs 5 0x70966072967076407620))).map Grid.toRows)
private def box27477_4_gram10_run0 : Option (Grid 12) := box27477_4_gram10_run0Rows.map Grid.ofRows
private theorem box27477_4_gram10_run0_eq : (box27477_4_gram8_right.bind (run row27477Orientation.signs 5 0x70966072967076407620)) = box27477_4_gram10_run0 := by decide +kernel

private theorem box27477_4_gram10_run : box27477_4_gram8_right.bind (run row27477Orientation.signs 5 0x70966072967076407620) = box27477_4_gram10_run0 :=
  box27477_4_gram10_run0_eq

def box27477_4_gram10 : Tree 12 := .close 5 0x70966072967076407620
private theorem box27477_4_gram10_checked : box27477_4_gram10.checkToFrom row27477Orientation.signs (fun _ => false) box27477_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box27477_4_gram10_run (by decide +kernel)

def box27477_4_gram8 : Tree 12 := .split 1 0x5471 0 7 (64552271274679) box27477_4_gram9 box27477_4_gram10
private theorem box27477_4_gram8_checked : box27477_4_gram8.checkToFrom row27477Orientation.signs (fun _ => false) box27477_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box27477_4_gram8_run box27477_4_gram8_left_eq box27477_4_gram8_right_eq box27477_4_gram9_checked box27477_4_gram10_checked

def box27477_4_gram6 : Tree 12 := .split 12 0x502196707620321060949670213076206094967060723270 1 7 (-130454218101943) box27477_4_gram7 box27477_4_gram8
private theorem box27477_4_gram6_checked : box27477_4_gram6.checkToFrom row27477Orientation.signs (fun _ => false) box27477_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box27477_4_gram6_run box27477_4_gram6_left_eq box27477_4_gram6_right_eq box27477_4_gram7_checked box27477_4_gram8_checked

def box27477_4_gram4 : Tree 12 := .split 3 0x954191745471 0 7 (49003160825756) box27477_4_gram5 box27477_4_gram6
private theorem box27477_4_gram4_checked : box27477_4_gram4.checkToFrom row27477Orientation.signs (fun _ => false) box27477_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box27477_4_gram4_run box27477_4_gram4_left_eq box27477_4_gram4_right_eq box27477_4_gram5_checked box27477_4_gram6_checked

def box27477_4_gram2 : Tree 12 := .split 6 0x321021303210213032707130 1 7 (-146841916997060) box27477_4_gram3 box27477_4_gram4
private theorem box27477_4_gram2_checked : box27477_4_gram2.checkToFrom row27477Orientation.signs (fun _ => false) box27477_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box27477_4_gram2_run box27477_4_gram2_left_eq box27477_4_gram2_right_eq box27477_4_gram3_checked box27477_4_gram4_checked

private def box27477_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_4_gram1_right.bind (run row27477Orientation.signs 5 0x90646072769096706072))).map Grid.toRows)
private def box27477_4_gram11_run0 : Option (Grid 12) := box27477_4_gram11_run0Rows.map Grid.ofRows
private theorem box27477_4_gram11_run0_eq : (box27477_4_gram1_right.bind (run row27477Orientation.signs 5 0x90646072769096706072)) = box27477_4_gram11_run0 := by decide +kernel

private theorem box27477_4_gram11_run : box27477_4_gram1_right.bind (run row27477Orientation.signs 5 0x90646072769096706072) = box27477_4_gram11_run0 :=
  box27477_4_gram11_run0_eq

def box27477_4_gram11 : Tree 12 := .close 5 0x90646072769096706072
private theorem box27477_4_gram11_checked : box27477_4_gram11.checkToFrom row27477Orientation.signs (fun _ => false) box27477_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box27477_4_gram11_run (by decide +kernel)

def box27477_4_gram1 : Tree 12 := .split 2 0x70417621 0 7 (80101381723603) box27477_4_gram2 box27477_4_gram11
private theorem box27477_4_gram1_checked : box27477_4_gram1.checkToFrom row27477Orientation.signs (fun _ => false) box27477_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27477_4_gram1_run box27477_4_gram1_left_eq box27477_4_gram1_right_eq box27477_4_gram2_checked box27477_4_gram11_checked

private def box27477_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_4_gram0_right.bind (run row27477Orientation.signs 3 0x609496717651))).map Grid.toRows)
private def box27477_4_gram12_run0 : Option (Grid 12) := box27477_4_gram12_run0Rows.map Grid.ofRows
private theorem box27477_4_gram12_run0_eq : (box27477_4_gram0_right.bind (run row27477Orientation.signs 3 0x609496717651)) = box27477_4_gram12_run0 := by decide +kernel

private theorem box27477_4_gram12_run : box27477_4_gram0_right.bind (run row27477Orientation.signs 3 0x609496717651) = box27477_4_gram12_run0 :=
  box27477_4_gram12_run0_eq

private def box27477_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_4_gram12_run0 0 0 0 7 (80292803257679) false).map Grid.toRows)
private def box27477_4_gram12_left : Option (Grid 12) := box27477_4_gram12_leftRows.map Grid.ofRows
private theorem box27477_4_gram12_left_eq : splitChild? row27477Orientation.signs box27477_4_gram12_run0 0 0 0 7 (80292803257679) false = box27477_4_gram12_left := by decide +kernel

private def box27477_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_4_gram12_run0 0 0 0 7 (80292803257679) true).map Grid.toRows)
private def box27477_4_gram12_right : Option (Grid 12) := box27477_4_gram12_rightRows.map Grid.ofRows
private theorem box27477_4_gram12_right_eq : splitChild? row27477Orientation.signs box27477_4_gram12_run0 0 0 0 7 (80292803257679) true = box27477_4_gram12_right := by decide +kernel

private def box27477_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_4_gram12_left.bind (run row27477Orientation.signs 6 0x602121303210213032103270))).map Grid.toRows)
private def box27477_4_gram13_run0 : Option (Grid 12) := box27477_4_gram13_run0Rows.map Grid.ofRows
private theorem box27477_4_gram13_run0_eq : (box27477_4_gram12_left.bind (run row27477Orientation.signs 6 0x602121303210213032103270)) = box27477_4_gram13_run0 := by decide +kernel

private theorem box27477_4_gram13_run : box27477_4_gram12_left.bind (run row27477Orientation.signs 6 0x602121303210213032103270) = box27477_4_gram13_run0 :=
  box27477_4_gram13_run0_eq

private def box27477_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_4_gram13_run0 0 0 1 7 (-68282247473650) false).map Grid.toRows)
private def box27477_4_gram13_left : Option (Grid 12) := box27477_4_gram13_leftRows.map Grid.ofRows
private theorem box27477_4_gram13_left_eq : splitChild? row27477Orientation.signs box27477_4_gram13_run0 0 0 1 7 (-68282247473650) false = box27477_4_gram13_left := by decide +kernel

private def box27477_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_4_gram13_run0 0 0 1 7 (-68282247473650) true).map Grid.toRows)
private def box27477_4_gram13_right : Option (Grid 12) := box27477_4_gram13_rightRows.map Grid.ofRows
private theorem box27477_4_gram13_right_eq : splitChild? row27477Orientation.signs box27477_4_gram13_run0 0 0 1 7 (-68282247473650) true = box27477_4_gram13_right := by decide +kernel

private def box27477_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_4_gram13_left.bind (run row27477Orientation.signs 2 0x60949671))).map Grid.toRows)
private def box27477_4_gram14_run0 : Option (Grid 12) := box27477_4_gram14_run0Rows.map Grid.ofRows
private theorem box27477_4_gram14_run0_eq : (box27477_4_gram13_left.bind (run row27477Orientation.signs 2 0x60949671)) = box27477_4_gram14_run0 := by decide +kernel

private theorem box27477_4_gram14_run : box27477_4_gram13_left.bind (run row27477Orientation.signs 2 0x60949671) = box27477_4_gram14_run0 :=
  box27477_4_gram14_run0_eq

private def box27477_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_4_gram14_run0 0 0 0 7 (49098871592794) false).map Grid.toRows)
private def box27477_4_gram14_left : Option (Grid 12) := box27477_4_gram14_leftRows.map Grid.ofRows
private theorem box27477_4_gram14_left_eq : splitChild? row27477Orientation.signs box27477_4_gram14_run0 0 0 0 7 (49098871592794) false = box27477_4_gram14_left := by decide +kernel

private def box27477_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_4_gram14_run0 0 0 0 7 (49098871592794) true).map Grid.toRows)
private def box27477_4_gram14_right : Option (Grid 12) := box27477_4_gram14_rightRows.map Grid.ofRows
private theorem box27477_4_gram14_right_eq : splitChild? row27477Orientation.signs box27477_4_gram14_run0 0 0 0 7 (49098871592794) true = box27477_4_gram14_right := by decide +kernel

private def box27477_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_4_gram14_left.bind (run row27477Orientation.signs 3 0x312032707310))).map Grid.toRows)
private def box27477_4_gram15_run0 : Option (Grid 12) := box27477_4_gram15_run0Rows.map Grid.ofRows
private theorem box27477_4_gram15_run0_eq : (box27477_4_gram14_left.bind (run row27477Orientation.signs 3 0x312032707310)) = box27477_4_gram15_run0 := by decide +kernel

private theorem box27477_4_gram15_run : box27477_4_gram14_left.bind (run row27477Orientation.signs 3 0x312032707310) = box27477_4_gram15_run0 :=
  box27477_4_gram15_run0_eq

def box27477_4_gram15 : Tree 12 := .close 3 0x312032707310
private theorem box27477_4_gram15_checked : box27477_4_gram15.checkToFrom row27477Orientation.signs (fun _ => false) box27477_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box27477_4_gram15_run (by decide +kernel)

private def box27477_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_4_gram14_right.bind (run row27477Orientation.signs 12 0x213032102130321060727640609496703270764076207310))).map Grid.toRows)
private def box27477_4_gram16_run0 : Option (Grid 12) := box27477_4_gram16_run0Rows.map Grid.ofRows
private theorem box27477_4_gram16_run0_eq : (box27477_4_gram14_right.bind (run row27477Orientation.signs 12 0x213032102130321060727640609496703270764076207310)) = box27477_4_gram16_run0 := by decide +kernel

private theorem box27477_4_gram16_run : box27477_4_gram14_right.bind (run row27477Orientation.signs 12 0x213032102130321060727640609496703270764076207310) = box27477_4_gram16_run0 :=
  box27477_4_gram16_run0_eq

private def box27477_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_4_gram16_run0 0 0 1 7 (-91174383340238) false).map Grid.toRows)
private def box27477_4_gram16_left : Option (Grid 12) := box27477_4_gram16_leftRows.map Grid.ofRows
private theorem box27477_4_gram16_left_eq : splitChild? row27477Orientation.signs box27477_4_gram16_run0 0 0 1 7 (-91174383340238) false = box27477_4_gram16_left := by decide +kernel

private def box27477_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_4_gram16_run0 0 0 1 7 (-91174383340238) true).map Grid.toRows)
private def box27477_4_gram16_right : Option (Grid 12) := box27477_4_gram16_rightRows.map Grid.ofRows
private theorem box27477_4_gram16_right_eq : splitChild? row27477Orientation.signs box27477_4_gram16_run0 0 0 1 7 (-91174383340238) true = box27477_4_gram16_right := by decide +kernel

private theorem box27477_4_gram17_run : box27477_4_gram16_left.bind (run row27477Orientation.signs 0 0x0) = box27477_4_gram16_left :=
  run_from_zero row27477Orientation.signs 0 box27477_4_gram16_left

private def box27477_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_4_gram16_left 0 0 0 7 (64695837425236) false).map Grid.toRows)
private def box27477_4_gram17_left : Option (Grid 12) := box27477_4_gram17_leftRows.map Grid.ofRows
private theorem box27477_4_gram17_left_eq : splitChild? row27477Orientation.signs box27477_4_gram16_left 0 0 0 7 (64695837425236) false = box27477_4_gram17_left := by decide +kernel

private def box27477_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_4_gram16_left 0 0 0 7 (64695837425236) true).map Grid.toRows)
private def box27477_4_gram17_right : Option (Grid 12) := box27477_4_gram17_rightRows.map Grid.ofRows
private theorem box27477_4_gram17_right_eq : splitChild? row27477Orientation.signs box27477_4_gram16_left 0 0 0 7 (64695837425236) true = box27477_4_gram17_right := by decide +kernel

private def box27477_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_4_gram17_left.bind (run row27477Orientation.signs 23 0x91329231913021303210917690769264427176216021967042707640213061204276609461744071327076207310))).map Grid.toRows)
private def box27477_4_gram18_run0 : Option (Grid 12) := box27477_4_gram18_run0Rows.map Grid.ofRows
private theorem box27477_4_gram18_run0_eq : (box27477_4_gram17_left.bind (run row27477Orientation.signs 23 0x91329231913021303210917690769264427176216021967042707640213061204276609461744071327076207310)) = box27477_4_gram18_run0 := by decide +kernel

private theorem box27477_4_gram18_run : box27477_4_gram17_left.bind (run row27477Orientation.signs 23 0x91329231913021303210917690769264427176216021967042707640213061204276609461744071327076207310) = box27477_4_gram18_run0 :=
  box27477_4_gram18_run0_eq

def box27477_4_gram18 : Tree 12 := .close 23 0x91329231913021303210917690769264427176216021967042707640213061204276609461744071327076207310
private theorem box27477_4_gram18_checked : box27477_4_gram18.checkToFrom row27477Orientation.signs (fun _ => false) box27477_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box27477_4_gram18_run (by decide +kernel)

private def box27477_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_4_gram17_right.bind (run row27477Orientation.signs 7 0x7096609497646072967076407620))).map Grid.toRows)
private def box27477_4_gram19_run0 : Option (Grid 12) := box27477_4_gram19_run0Rows.map Grid.ofRows
private theorem box27477_4_gram19_run0_eq : (box27477_4_gram17_right.bind (run row27477Orientation.signs 7 0x7096609497646072967076407620)) = box27477_4_gram19_run0 := by decide +kernel

private theorem box27477_4_gram19_run : box27477_4_gram17_right.bind (run row27477Orientation.signs 7 0x7096609497646072967076407620) = box27477_4_gram19_run0 :=
  box27477_4_gram19_run0_eq

def box27477_4_gram19 : Tree 12 := .close 7 0x7096609497646072967076407620
private theorem box27477_4_gram19_checked : box27477_4_gram19.checkToFrom row27477Orientation.signs (fun _ => false) box27477_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box27477_4_gram19_run (by decide +kernel)

def box27477_4_gram17 : Tree 12 := .split 0 0x0 0 7 (64695837425236) box27477_4_gram18 box27477_4_gram19
private theorem box27477_4_gram17_checked : box27477_4_gram17.checkToFrom row27477Orientation.signs (fun _ => false) box27477_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box27477_4_gram17_run box27477_4_gram17_left_eq box27477_4_gram17_right_eq box27477_4_gram18_checked box27477_4_gram19_checked

private def box27477_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_4_gram16_right.bind (run row27477Orientation.signs 15 0x709697647641762160219670213032106174607276417621327021707310))).map Grid.toRows)
private def box27477_4_gram20_run0 : Option (Grid 12) := box27477_4_gram20_run0Rows.map Grid.ofRows
private theorem box27477_4_gram20_run0_eq : (box27477_4_gram16_right.bind (run row27477Orientation.signs 15 0x709697647641762160219670213032106174607276417621327021707310)) = box27477_4_gram20_run0 := by decide +kernel

private theorem box27477_4_gram20_run : box27477_4_gram16_right.bind (run row27477Orientation.signs 15 0x709697647641762160219670213032106174607276417621327021707310) = box27477_4_gram20_run0 :=
  box27477_4_gram20_run0_eq

def box27477_4_gram20 : Tree 12 := .close 15 0x709697647641762160219670213032106174607276417621327021707310
private theorem box27477_4_gram20_checked : box27477_4_gram20.checkToFrom row27477Orientation.signs (fun _ => false) box27477_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box27477_4_gram20_run (by decide +kernel)

def box27477_4_gram16 : Tree 12 := .split 12 0x213032102130321060727640609496703270764076207310 1 7 (-91174383340238) box27477_4_gram17 box27477_4_gram20
private theorem box27477_4_gram16_checked : box27477_4_gram16.checkToFrom row27477Orientation.signs (fun _ => false) box27477_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box27477_4_gram16_run box27477_4_gram16_left_eq box27477_4_gram16_right_eq box27477_4_gram17_checked box27477_4_gram20_checked

def box27477_4_gram14 : Tree 12 := .split 2 0x60949671 0 7 (49098871592794) box27477_4_gram15 box27477_4_gram16
private theorem box27477_4_gram14_checked : box27477_4_gram14.checkToFrom row27477Orientation.signs (fun _ => false) box27477_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box27477_4_gram14_run box27477_4_gram14_left_eq box27477_4_gram14_right_eq box27477_4_gram15_checked box27477_4_gram16_checked

private def box27477_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_4_gram13_right.bind (run row27477Orientation.signs 2 0x60545471))).map Grid.toRows)
private def box27477_4_gram21_run0 : Option (Grid 12) := box27477_4_gram21_run0Rows.map Grid.ofRows
private theorem box27477_4_gram21_run0_eq : (box27477_4_gram13_right.bind (run row27477Orientation.signs 2 0x60545471)) = box27477_4_gram21_run0 := by decide +kernel

private theorem box27477_4_gram21_run : box27477_4_gram13_right.bind (run row27477Orientation.signs 2 0x60545471) = box27477_4_gram21_run0 :=
  box27477_4_gram21_run0_eq

def box27477_4_gram21 : Tree 12 := .close 2 0x60545471
private theorem box27477_4_gram21_checked : box27477_4_gram21.checkToFrom row27477Orientation.signs (fun _ => false) box27477_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box27477_4_gram21_run (by decide +kernel)

def box27477_4_gram13 : Tree 12 := .split 6 0x602121303210213032103270 1 7 (-68282247473650) box27477_4_gram14 box27477_4_gram21
private theorem box27477_4_gram13_checked : box27477_4_gram13.checkToFrom row27477Orientation.signs (fun _ => false) box27477_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box27477_4_gram13_run box27477_4_gram13_left_eq box27477_4_gram13_right_eq box27477_4_gram14_checked box27477_4_gram21_checked

private def box27477_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_4_gram12_right.bind (run row27477Orientation.signs 5 0x97607620607270627640))).map Grid.toRows)
private def box27477_4_gram22_run0 : Option (Grid 12) := box27477_4_gram22_run0Rows.map Grid.ofRows
private theorem box27477_4_gram22_run0_eq : (box27477_4_gram12_right.bind (run row27477Orientation.signs 5 0x97607620607270627640)) = box27477_4_gram22_run0 := by decide +kernel

private theorem box27477_4_gram22_run : box27477_4_gram12_right.bind (run row27477Orientation.signs 5 0x97607620607270627640) = box27477_4_gram22_run0 :=
  box27477_4_gram22_run0_eq

def box27477_4_gram22 : Tree 12 := .close 5 0x97607620607270627640
private theorem box27477_4_gram22_checked : box27477_4_gram22.checkToFrom row27477Orientation.signs (fun _ => false) box27477_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box27477_4_gram22_run (by decide +kernel)

def box27477_4_gram12 : Tree 12 := .split 3 0x609496717651 0 7 (80292803257679) box27477_4_gram13 box27477_4_gram22
private theorem box27477_4_gram12_checked : box27477_4_gram12.checkToFrom row27477Orientation.signs (fun _ => false) box27477_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27477_4_gram12_run box27477_4_gram12_left_eq box27477_4_gram12_right_eq box27477_4_gram13_checked box27477_4_gram22_checked

def box27477_4_gram0 : Tree 12 := .split 0 0x0 1 7 (-114066519206826) box27477_4_gram1 box27477_4_gram12
private theorem box27477_4_gram0_checked : box27477_4_gram0.checkToFrom row27477Orientation.signs (fun _ => false) box27477_4_start = true :=
  Tree.checkToFrom_split_eq box27477_4_gram0_run box27477_4_gram0_left_eq box27477_4_gram0_right_eq box27477_4_gram1_checked box27477_4_gram12_checked

def box27477_4 : CoherenceTree 12 := .box box27477_4_gram0

theorem box27477_4_checked : box27477_4.withAngles row27477Pattern row27477Orientation.signs row27477Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27477Pattern) (s := row27477Orientation.signs) (cuts := row27477Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27477_4_gram0)
    box27477_4_start_eq box27477_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

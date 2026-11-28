module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27489 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27489_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27489Pattern row27489Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27489_4_start : Option (Grid 12) := box27489_4_startRows.map Grid.ofRows
private theorem box27489_4_start_eq : (some (angleStart row27489Pattern row27489Cuts (205265626766245, 205635062673177))) = box27489_4_start := by decide +kernel

private def box27489_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_4_start.bind (run row27489Orientation.signs 4 0x3210215050214390))).map Grid.toRows)
private def box27489_4_gram0_run0 : Option (Grid 12) := box27489_4_gram0_run0Rows.map Grid.ofRows
private theorem box27489_4_gram0_run0_eq : (box27489_4_start.bind (run row27489Orientation.signs 4 0x3210215050214390)) = box27489_4_gram0_run0 := by decide +kernel

private theorem box27489_4_gram0_run : box27489_4_start.bind (run row27489Orientation.signs 4 0x3210215050214390) = box27489_4_gram0_run0 :=
  box27489_4_gram0_run0_eq

private def box27489_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_4_gram0_run0 0 0 1 7 (-114066519206826) false).map Grid.toRows)
private def box27489_4_gram0_left : Option (Grid 12) := box27489_4_gram0_leftRows.map Grid.ofRows
private theorem box27489_4_gram0_left_eq : splitChild? row27489Orientation.signs box27489_4_gram0_run0 0 0 1 7 (-114066519206826) false = box27489_4_gram0_left := by decide +kernel

private def box27489_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_4_gram0_run0 0 0 1 7 (-114066519206826) true).map Grid.toRows)
private def box27489_4_gram0_right : Option (Grid 12) := box27489_4_gram0_rightRows.map Grid.ofRows
private theorem box27489_4_gram0_right_eq : splitChild? row27489Orientation.signs box27489_4_gram0_run0 0 0 1 7 (-114066519206826) true = box27489_4_gram0_right := by decide +kernel

private def box27489_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_4_gram0_left.bind (run row27489Orientation.signs 2 0x70417621))).map Grid.toRows)
private def box27489_4_gram1_run0 : Option (Grid 12) := box27489_4_gram1_run0Rows.map Grid.ofRows
private theorem box27489_4_gram1_run0_eq : (box27489_4_gram0_left.bind (run row27489Orientation.signs 2 0x70417621)) = box27489_4_gram1_run0 := by decide +kernel

private theorem box27489_4_gram1_run : box27489_4_gram0_left.bind (run row27489Orientation.signs 2 0x70417621) = box27489_4_gram1_run0 :=
  box27489_4_gram1_run0_eq

private def box27489_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_4_gram1_run0 0 0 0 7 (80101381723603) false).map Grid.toRows)
private def box27489_4_gram1_left : Option (Grid 12) := box27489_4_gram1_leftRows.map Grid.ofRows
private theorem box27489_4_gram1_left_eq : splitChild? row27489Orientation.signs box27489_4_gram1_run0 0 0 0 7 (80101381723603) false = box27489_4_gram1_left := by decide +kernel

private def box27489_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_4_gram1_run0 0 0 0 7 (80101381723603) true).map Grid.toRows)
private def box27489_4_gram1_right : Option (Grid 12) := box27489_4_gram1_rightRows.map Grid.ofRows
private theorem box27489_4_gram1_right_eq : splitChild? row27489Orientation.signs box27489_4_gram1_run0 0 0 0 7 (80101381723603) true = box27489_4_gram1_right := by decide +kernel

private def box27489_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_4_gram1_left.bind (run row27489Orientation.signs 9 0x321021303210502121303210213032707130))).map Grid.toRows)
private def box27489_4_gram2_run0 : Option (Grid 12) := box27489_4_gram2_run0Rows.map Grid.ofRows
private theorem box27489_4_gram2_run0_eq : (box27489_4_gram1_left.bind (run row27489Orientation.signs 9 0x321021303210502121303210213032707130)) = box27489_4_gram2_run0 := by decide +kernel

private theorem box27489_4_gram2_run : box27489_4_gram1_left.bind (run row27489Orientation.signs 9 0x321021303210502121303210213032707130) = box27489_4_gram2_run0 :=
  box27489_4_gram2_run0_eq

private def box27489_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_4_gram2_run0 0 0 1 7 (-146841916997060) false).map Grid.toRows)
private def box27489_4_gram2_left : Option (Grid 12) := box27489_4_gram2_leftRows.map Grid.ofRows
private theorem box27489_4_gram2_left_eq : splitChild? row27489Orientation.signs box27489_4_gram2_run0 0 0 1 7 (-146841916997060) false = box27489_4_gram2_left := by decide +kernel

private def box27489_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_4_gram2_run0 0 0 1 7 (-146841916997060) true).map Grid.toRows)
private def box27489_4_gram2_right : Option (Grid 12) := box27489_4_gram2_rightRows.map Grid.ofRows
private theorem box27489_4_gram2_right_eq : splitChild? row27489Orientation.signs box27489_4_gram2_run0 0 0 1 7 (-146841916997060) true = box27489_4_gram2_right := by decide +kernel

private def box27489_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_4_gram2_left.bind (run row27489Orientation.signs 32 0x40a9a097a9b6a9759764957390737653a681a751a451a05150419631703140318621652173216321532150214350954021303210a475a175957461749173217363725032a781547143718271327176217310))).map Grid.toRows)
private def box27489_4_gram3_run0 : Option (Grid 12) := box27489_4_gram3_run0Rows.map Grid.ofRows
private theorem box27489_4_gram3_run0_eq : (box27489_4_gram2_left.bind (run row27489Orientation.signs 32 0x40a9a097a9b6a9759764957390737653a681a751a451a05150419631703140318621652173216321532150214350954021303210a475a175957461749173217363725032a781547143718271327176217310)) = box27489_4_gram3_run0 := by decide +kernel

private def box27489_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_4_gram3_run0.bind (run row27489Orientation.signs 9 0x40a9a097a9b6a9759764957390737653a681))).map Grid.toRows)
private def box27489_4_gram3_run32 : Option (Grid 12) := box27489_4_gram3_run32Rows.map Grid.ofRows
private theorem box27489_4_gram3_run32_eq : (box27489_4_gram3_run0.bind (run row27489Orientation.signs 9 0x40a9a097a9b6a9759764957390737653a681)) = box27489_4_gram3_run32 := by decide +kernel

private theorem box27489_4_gram3_run : box27489_4_gram2_left.bind (run row27489Orientation.signs 41 0x40a9a097a9b6a9759764957390737653a681a751a451a05150419631703140318621652173216321532150214350954021303210a475a175957461749173217363725032a781547143718271327176217310) = box27489_4_gram3_run32 :=
  run_from_eq row27489Orientation.signs 32 9 0x40a9a097a9b6a9759764957390737653a681a751a451a05150419631703140318621652173216321532150214350954021303210a475a175957461749173217363725032a781547143718271327176217310 box27489_4_gram3_run0_eq (box27489_4_gram3_run32_eq)

def box27489_4_gram3 : Tree 12 := .close 41 0x40a9a097a9b6a9759764957390737653a681a751a451a05150419631703140318621652173216321532150214350954021303210a475a175957461749173217363725032a781547143718271327176217310
private theorem box27489_4_gram3_checked : box27489_4_gram3.checkToFrom row27489Orientation.signs (fun _ => false) box27489_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box27489_4_gram3_run (by decide +kernel)

private def box27489_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_4_gram2_right.bind (run row27489Orientation.signs 3 0x954191745471))).map Grid.toRows)
private def box27489_4_gram4_run0 : Option (Grid 12) := box27489_4_gram4_run0Rows.map Grid.ofRows
private theorem box27489_4_gram4_run0_eq : (box27489_4_gram2_right.bind (run row27489Orientation.signs 3 0x954191745471)) = box27489_4_gram4_run0 := by decide +kernel

private theorem box27489_4_gram4_run : box27489_4_gram2_right.bind (run row27489Orientation.signs 3 0x954191745471) = box27489_4_gram4_run0 :=
  box27489_4_gram4_run0_eq

private def box27489_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_4_gram4_run0 0 0 0 7 (49003160825756) false).map Grid.toRows)
private def box27489_4_gram4_left : Option (Grid 12) := box27489_4_gram4_leftRows.map Grid.ofRows
private theorem box27489_4_gram4_left_eq : splitChild? row27489Orientation.signs box27489_4_gram4_run0 0 0 0 7 (49003160825756) false = box27489_4_gram4_left := by decide +kernel

private def box27489_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_4_gram4_run0 0 0 0 7 (49003160825756) true).map Grid.toRows)
private def box27489_4_gram4_right : Option (Grid 12) := box27489_4_gram4_rightRows.map Grid.ofRows
private theorem box27489_4_gram4_right_eq : splitChild? row27489Orientation.signs box27489_4_gram4_run0 0 0 0 7 (49003160825756) true = box27489_4_gram4_right := by decide +kernel

private def box27489_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_4_gram4_left.bind (run row27489Orientation.signs 32 0x321021966194926492739162913296707320321091756094926492739073427142519231762160219670957054702130732032106021502121309270327091709740))).map Grid.toRows)
private def box27489_4_gram5_run0 : Option (Grid 12) := box27489_4_gram5_run0Rows.map Grid.ofRows
private theorem box27489_4_gram5_run0_eq : (box27489_4_gram4_left.bind (run row27489Orientation.signs 32 0x321021966194926492739162913296707320321091756094926492739073427142519231762160219670957054702130732032106021502121309270327091709740)) = box27489_4_gram5_run0 := by decide +kernel

private def box27489_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_4_gram5_run0.bind (run row27489Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27489_4_gram5_run32 : Option (Grid 12) := box27489_4_gram5_run32Rows.map Grid.ofRows
private theorem box27489_4_gram5_run32_eq : (box27489_4_gram5_run0.bind (run row27489Orientation.signs 1 0x3210)) = box27489_4_gram5_run32 := by decide +kernel

private theorem box27489_4_gram5_run : box27489_4_gram4_left.bind (run row27489Orientation.signs 33 0x321021966194926492739162913296707320321091756094926492739073427142519231762160219670957054702130732032106021502121309270327091709740) = box27489_4_gram5_run32 :=
  run_from_eq row27489Orientation.signs 32 1 0x321021966194926492739162913296707320321091756094926492739073427142519231762160219670957054702130732032106021502121309270327091709740 box27489_4_gram5_run0_eq (box27489_4_gram5_run32_eq)

def box27489_4_gram5 : Tree 12 := .close 33 0x321021966194926492739162913296707320321091756094926492739073427142519231762160219670957054702130732032106021502121309270327091709740
private theorem box27489_4_gram5_checked : box27489_4_gram5.checkToFrom row27489Orientation.signs (fun _ => false) box27489_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box27489_4_gram5_run (by decide +kernel)

private def box27489_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_4_gram4_right.bind (run row27489Orientation.signs 7 0x7620609496707620609496706072))).map Grid.toRows)
private def box27489_4_gram6_run0 : Option (Grid 12) := box27489_4_gram6_run0Rows.map Grid.ofRows
private theorem box27489_4_gram6_run0_eq : (box27489_4_gram4_right.bind (run row27489Orientation.signs 7 0x7620609496707620609496706072)) = box27489_4_gram6_run0 := by decide +kernel

private theorem box27489_4_gram6_run : box27489_4_gram4_right.bind (run row27489Orientation.signs 7 0x7620609496707620609496706072) = box27489_4_gram6_run0 :=
  box27489_4_gram6_run0_eq

private def box27489_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_4_gram6_run0 0 0 1 7 (-130454218101943) false).map Grid.toRows)
private def box27489_4_gram6_left : Option (Grid 12) := box27489_4_gram6_leftRows.map Grid.ofRows
private theorem box27489_4_gram6_left_eq : splitChild? row27489Orientation.signs box27489_4_gram6_run0 0 0 1 7 (-130454218101943) false = box27489_4_gram6_left := by decide +kernel

private def box27489_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_4_gram6_run0 0 0 1 7 (-130454218101943) true).map Grid.toRows)
private def box27489_4_gram6_right : Option (Grid 12) := box27489_4_gram6_rightRows.map Grid.ofRows
private theorem box27489_4_gram6_right_eq : splitChild? row27489Orientation.signs box27489_4_gram6_run0 0 0 1 7 (-130454218101943) true = box27489_4_gram6_right := by decide +kernel

private def box27489_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_4_gram6_left.bind (run row27489Orientation.signs 22 0x96baa6b9a9b6a9759764a681a971a75196709540a175617495739173907386726072a7815471827176217310))).map Grid.toRows)
private def box27489_4_gram7_run0 : Option (Grid 12) := box27489_4_gram7_run0Rows.map Grid.ofRows
private theorem box27489_4_gram7_run0_eq : (box27489_4_gram6_left.bind (run row27489Orientation.signs 22 0x96baa6b9a9b6a9759764a681a971a75196709540a175617495739173907386726072a7815471827176217310)) = box27489_4_gram7_run0 := by decide +kernel

private theorem box27489_4_gram7_run : box27489_4_gram6_left.bind (run row27489Orientation.signs 22 0x96baa6b9a9b6a9759764a681a971a75196709540a175617495739173907386726072a7815471827176217310) = box27489_4_gram7_run0 :=
  box27489_4_gram7_run0_eq

def box27489_4_gram7 : Tree 12 := .close 22 0x96baa6b9a9b6a9759764a681a971a75196709540a175617495739173907386726072a7815471827176217310
private theorem box27489_4_gram7_checked : box27489_4_gram7.checkToFrom row27489Orientation.signs (fun _ => false) box27489_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box27489_4_gram7_run (by decide +kernel)

private def box27489_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_4_gram6_right.bind (run row27489Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27489_4_gram8_run0 : Option (Grid 12) := box27489_4_gram8_run0Rows.map Grid.ofRows
private theorem box27489_4_gram8_run0_eq : (box27489_4_gram6_right.bind (run row27489Orientation.signs 1 0x5471)) = box27489_4_gram8_run0 := by decide +kernel

private theorem box27489_4_gram8_run : box27489_4_gram6_right.bind (run row27489Orientation.signs 1 0x5471) = box27489_4_gram8_run0 :=
  box27489_4_gram8_run0_eq

private def box27489_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_4_gram8_run0 0 0 0 7 (64552271274679) false).map Grid.toRows)
private def box27489_4_gram8_left : Option (Grid 12) := box27489_4_gram8_leftRows.map Grid.ofRows
private theorem box27489_4_gram8_left_eq : splitChild? row27489Orientation.signs box27489_4_gram8_run0 0 0 0 7 (64552271274679) false = box27489_4_gram8_left := by decide +kernel

private def box27489_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_4_gram8_run0 0 0 0 7 (64552271274679) true).map Grid.toRows)
private def box27489_4_gram8_right : Option (Grid 12) := box27489_4_gram8_rightRows.map Grid.ofRows
private theorem box27489_4_gram8_right_eq : splitChild? row27489Orientation.signs box27489_4_gram8_run0 0 0 0 7 (64552271274679) true = box27489_4_gram8_right := by decide +kernel

private def box27489_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_4_gram8_left.bind (run row27489Orientation.signs 27 0x953053105093907295329541927053103210917661749764926450714251502196704270764021307620427660945074407132707620))).map Grid.toRows)
private def box27489_4_gram9_run0 : Option (Grid 12) := box27489_4_gram9_run0Rows.map Grid.ofRows
private theorem box27489_4_gram9_run0_eq : (box27489_4_gram8_left.bind (run row27489Orientation.signs 27 0x953053105093907295329541927053103210917661749764926450714251502196704270764021307620427660945074407132707620)) = box27489_4_gram9_run0 := by decide +kernel

private theorem box27489_4_gram9_run : box27489_4_gram8_left.bind (run row27489Orientation.signs 27 0x953053105093907295329541927053103210917661749764926450714251502196704270764021307620427660945074407132707620) = box27489_4_gram9_run0 :=
  box27489_4_gram9_run0_eq

def box27489_4_gram9 : Tree 12 := .close 27 0x953053105093907295329541927053103210917661749764926450714251502196704270764021307620427660945074407132707620
private theorem box27489_4_gram9_checked : box27489_4_gram9.checkToFrom row27489Orientation.signs (fun _ => false) box27489_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box27489_4_gram9_run (by decide +kernel)

private def box27489_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_4_gram8_right.bind (run row27489Orientation.signs 5 0x70966072967076407620))).map Grid.toRows)
private def box27489_4_gram10_run0 : Option (Grid 12) := box27489_4_gram10_run0Rows.map Grid.ofRows
private theorem box27489_4_gram10_run0_eq : (box27489_4_gram8_right.bind (run row27489Orientation.signs 5 0x70966072967076407620)) = box27489_4_gram10_run0 := by decide +kernel

private theorem box27489_4_gram10_run : box27489_4_gram8_right.bind (run row27489Orientation.signs 5 0x70966072967076407620) = box27489_4_gram10_run0 :=
  box27489_4_gram10_run0_eq

def box27489_4_gram10 : Tree 12 := .close 5 0x70966072967076407620
private theorem box27489_4_gram10_checked : box27489_4_gram10.checkToFrom row27489Orientation.signs (fun _ => false) box27489_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box27489_4_gram10_run (by decide +kernel)

def box27489_4_gram8 : Tree 12 := .split 1 0x5471 0 7 (64552271274679) box27489_4_gram9 box27489_4_gram10
private theorem box27489_4_gram8_checked : box27489_4_gram8.checkToFrom row27489Orientation.signs (fun _ => false) box27489_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box27489_4_gram8_run box27489_4_gram8_left_eq box27489_4_gram8_right_eq box27489_4_gram9_checked box27489_4_gram10_checked

def box27489_4_gram6 : Tree 12 := .split 7 0x7620609496707620609496706072 1 7 (-130454218101943) box27489_4_gram7 box27489_4_gram8
private theorem box27489_4_gram6_checked : box27489_4_gram6.checkToFrom row27489Orientation.signs (fun _ => false) box27489_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box27489_4_gram6_run box27489_4_gram6_left_eq box27489_4_gram6_right_eq box27489_4_gram7_checked box27489_4_gram8_checked

def box27489_4_gram4 : Tree 12 := .split 3 0x954191745471 0 7 (49003160825756) box27489_4_gram5 box27489_4_gram6
private theorem box27489_4_gram4_checked : box27489_4_gram4.checkToFrom row27489Orientation.signs (fun _ => false) box27489_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box27489_4_gram4_run box27489_4_gram4_left_eq box27489_4_gram4_right_eq box27489_4_gram5_checked box27489_4_gram6_checked

def box27489_4_gram2 : Tree 12 := .split 9 0x321021303210502121303210213032707130 1 7 (-146841916997060) box27489_4_gram3 box27489_4_gram4
private theorem box27489_4_gram2_checked : box27489_4_gram2.checkToFrom row27489Orientation.signs (fun _ => false) box27489_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box27489_4_gram2_run box27489_4_gram2_left_eq box27489_4_gram2_right_eq box27489_4_gram3_checked box27489_4_gram4_checked

private def box27489_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_4_gram1_right.bind (run row27489Orientation.signs 5 0x90646072769096706072))).map Grid.toRows)
private def box27489_4_gram11_run0 : Option (Grid 12) := box27489_4_gram11_run0Rows.map Grid.ofRows
private theorem box27489_4_gram11_run0_eq : (box27489_4_gram1_right.bind (run row27489Orientation.signs 5 0x90646072769096706072)) = box27489_4_gram11_run0 := by decide +kernel

private theorem box27489_4_gram11_run : box27489_4_gram1_right.bind (run row27489Orientation.signs 5 0x90646072769096706072) = box27489_4_gram11_run0 :=
  box27489_4_gram11_run0_eq

def box27489_4_gram11 : Tree 12 := .close 5 0x90646072769096706072
private theorem box27489_4_gram11_checked : box27489_4_gram11.checkToFrom row27489Orientation.signs (fun _ => false) box27489_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box27489_4_gram11_run (by decide +kernel)

def box27489_4_gram1 : Tree 12 := .split 2 0x70417621 0 7 (80101381723603) box27489_4_gram2 box27489_4_gram11
private theorem box27489_4_gram1_checked : box27489_4_gram1.checkToFrom row27489Orientation.signs (fun _ => false) box27489_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27489_4_gram1_run box27489_4_gram1_left_eq box27489_4_gram1_right_eq box27489_4_gram2_checked box27489_4_gram11_checked

private def box27489_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_4_gram0_right.bind (run row27489Orientation.signs 3 0x609496719174))).map Grid.toRows)
private def box27489_4_gram12_run0 : Option (Grid 12) := box27489_4_gram12_run0Rows.map Grid.ofRows
private theorem box27489_4_gram12_run0_eq : (box27489_4_gram0_right.bind (run row27489Orientation.signs 3 0x609496719174)) = box27489_4_gram12_run0 := by decide +kernel

private theorem box27489_4_gram12_run : box27489_4_gram0_right.bind (run row27489Orientation.signs 3 0x609496719174) = box27489_4_gram12_run0 :=
  box27489_4_gram12_run0_eq

private def box27489_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_4_gram12_run0 0 0 0 7 (97246383375572) false).map Grid.toRows)
private def box27489_4_gram12_left : Option (Grid 12) := box27489_4_gram12_leftRows.map Grid.ofRows
private theorem box27489_4_gram12_left_eq : splitChild? row27489Orientation.signs box27489_4_gram12_run0 0 0 0 7 (97246383375572) false = box27489_4_gram12_left := by decide +kernel

private def box27489_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_4_gram12_run0 0 0 0 7 (97246383375572) true).map Grid.toRows)
private def box27489_4_gram12_right : Option (Grid 12) := box27489_4_gram12_rightRows.map Grid.ofRows
private theorem box27489_4_gram12_right_eq : splitChild? row27489Orientation.signs box27489_4_gram12_run0 0 0 0 7 (97246383375572) true = box27489_4_gram12_right := by decide +kernel

private theorem box27489_4_gram13_run : box27489_4_gram12_left.bind (run row27489Orientation.signs 0 0x0) = box27489_4_gram12_left :=
  run_from_zero row27489Orientation.signs 0 box27489_4_gram12_left

private def box27489_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_4_gram12_left 0 0 1 7 (-68282247473650) false).map Grid.toRows)
private def box27489_4_gram13_left : Option (Grid 12) := box27489_4_gram13_leftRows.map Grid.ofRows
private theorem box27489_4_gram13_left_eq : splitChild? row27489Orientation.signs box27489_4_gram12_left 0 0 1 7 (-68282247473650) false = box27489_4_gram13_left := by decide +kernel

private def box27489_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_4_gram12_left 0 0 1 7 (-68282247473650) true).map Grid.toRows)
private def box27489_4_gram13_right : Option (Grid 12) := box27489_4_gram13_rightRows.map Grid.ofRows
private theorem box27489_4_gram13_right_eq : splitChild? row27489Orientation.signs box27489_4_gram12_left 0 0 1 7 (-68282247473650) true = box27489_4_gram13_right := by decide +kernel

private def box27489_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_4_gram13_left.bind (run row27489Orientation.signs 4 0x6094967154717641))).map Grid.toRows)
private def box27489_4_gram14_run0 : Option (Grid 12) := box27489_4_gram14_run0Rows.map Grid.ofRows
private theorem box27489_4_gram14_run0_eq : (box27489_4_gram13_left.bind (run row27489Orientation.signs 4 0x6094967154717641)) = box27489_4_gram14_run0 := by decide +kernel

private theorem box27489_4_gram14_run : box27489_4_gram13_left.bind (run row27489Orientation.signs 4 0x6094967154717641) = box27489_4_gram14_run0 :=
  box27489_4_gram14_run0_eq

private def box27489_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_4_gram14_run0 0 0 0 7 (57575661651741) false).map Grid.toRows)
private def box27489_4_gram14_left : Option (Grid 12) := box27489_4_gram14_leftRows.map Grid.ofRows
private theorem box27489_4_gram14_left_eq : splitChild? row27489Orientation.signs box27489_4_gram14_run0 0 0 0 7 (57575661651741) false = box27489_4_gram14_left := by decide +kernel

private def box27489_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_4_gram14_run0 0 0 0 7 (57575661651741) true).map Grid.toRows)
private def box27489_4_gram14_right : Option (Grid 12) := box27489_4_gram14_rightRows.map Grid.ofRows
private theorem box27489_4_gram14_right_eq : splitChild? row27489Orientation.signs box27489_4_gram14_run0 0 0 0 7 (57575661651741) true = box27489_4_gram14_right := by decide +kernel

private def box27489_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_4_gram14_left.bind (run row27489Orientation.signs 32 0x96536592956295325271954192316521632153219130713021307320731032106397907663946174926470624271436142519631762163216021713021307320632032106174762121303270917097407310))).map Grid.toRows)
private def box27489_4_gram15_run0 : Option (Grid 12) := box27489_4_gram15_run0Rows.map Grid.ofRows
private theorem box27489_4_gram15_run0_eq : (box27489_4_gram14_left.bind (run row27489Orientation.signs 32 0x96536592956295325271954192316521632153219130713021307320731032106397907663946174926470624271436142519631762163216021713021307320632032106174762121303270917097407310)) = box27489_4_gram15_run0 := by decide +kernel

private def box27489_4_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_4_gram15_run0.bind (run row27489Orientation.signs 9 0x965365929562953252719541923165216321))).map Grid.toRows)
private def box27489_4_gram15_run32 : Option (Grid 12) := box27489_4_gram15_run32Rows.map Grid.ofRows
private theorem box27489_4_gram15_run32_eq : (box27489_4_gram15_run0.bind (run row27489Orientation.signs 9 0x965365929562953252719541923165216321)) = box27489_4_gram15_run32 := by decide +kernel

private theorem box27489_4_gram15_run : box27489_4_gram14_left.bind (run row27489Orientation.signs 41 0x96536592956295325271954192316521632153219130713021307320731032106397907663946174926470624271436142519631762163216021713021307320632032106174762121303270917097407310) = box27489_4_gram15_run32 :=
  run_from_eq row27489Orientation.signs 32 9 0x96536592956295325271954192316521632153219130713021307320731032106397907663946174926470624271436142519631762163216021713021307320632032106174762121303270917097407310 box27489_4_gram15_run0_eq (box27489_4_gram15_run32_eq)

def box27489_4_gram15 : Tree 12 := .close 41 0x96536592956295325271954192316521632153219130713021307320731032106397907663946174926470624271436142519631762163216021713021307320632032106174762121303270917097407310
private theorem box27489_4_gram15_checked : box27489_4_gram15.checkToFrom row27489Orientation.signs (fun _ => false) box27489_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box27489_4_gram15_run (by decide +kernel)

private def box27489_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_4_gram14_right.bind (run row27489Orientation.signs 24 0x709660727062769096707620976460727062967076407620609460729670764076206094967076206094967076206072))).map Grid.toRows)
private def box27489_4_gram16_run0 : Option (Grid 12) := box27489_4_gram16_run0Rows.map Grid.ofRows
private theorem box27489_4_gram16_run0_eq : (box27489_4_gram14_right.bind (run row27489Orientation.signs 24 0x709660727062769096707620976460727062967076407620609460729670764076206094967076206094967076206072)) = box27489_4_gram16_run0 := by decide +kernel

private theorem box27489_4_gram16_run : box27489_4_gram14_right.bind (run row27489Orientation.signs 24 0x709660727062769096707620976460727062967076407620609460729670764076206094967076206094967076206072) = box27489_4_gram16_run0 :=
  box27489_4_gram16_run0_eq

def box27489_4_gram16 : Tree 12 := .close 24 0x709660727062769096707620976460727062967076407620609460729670764076206094967076206094967076206072
private theorem box27489_4_gram16_checked : box27489_4_gram16.checkToFrom row27489Orientation.signs (fun _ => false) box27489_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box27489_4_gram16_run (by decide +kernel)

def box27489_4_gram14 : Tree 12 := .split 4 0x6094967154717641 0 7 (57575661651741) box27489_4_gram15 box27489_4_gram16
private theorem box27489_4_gram14_checked : box27489_4_gram14.checkToFrom row27489Orientation.signs (fun _ => false) box27489_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box27489_4_gram14_run box27489_4_gram14_left_eq box27489_4_gram14_right_eq box27489_4_gram15_checked box27489_4_gram16_checked

private def box27489_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_4_gram13_right.bind (run row27489Orientation.signs 27 0x762121303210329592656574926492839653635298715471827142517641954121306394657491747154637254714371764132707310))).map Grid.toRows)
private def box27489_4_gram17_run0 : Option (Grid 12) := box27489_4_gram17_run0Rows.map Grid.ofRows
private theorem box27489_4_gram17_run0_eq : (box27489_4_gram13_right.bind (run row27489Orientation.signs 27 0x762121303210329592656574926492839653635298715471827142517641954121306394657491747154637254714371764132707310)) = box27489_4_gram17_run0 := by decide +kernel

private theorem box27489_4_gram17_run : box27489_4_gram13_right.bind (run row27489Orientation.signs 27 0x762121303210329592656574926492839653635298715471827142517641954121306394657491747154637254714371764132707310) = box27489_4_gram17_run0 :=
  box27489_4_gram17_run0_eq

def box27489_4_gram17 : Tree 12 := .close 27 0x762121303210329592656574926492839653635298715471827142517641954121306394657491747154637254714371764132707310
private theorem box27489_4_gram17_checked : box27489_4_gram17.checkToFrom row27489Orientation.signs (fun _ => false) box27489_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box27489_4_gram17_run (by decide +kernel)

def box27489_4_gram13 : Tree 12 := .split 0 0x0 1 7 (-68282247473650) box27489_4_gram14 box27489_4_gram17
private theorem box27489_4_gram13_checked : box27489_4_gram13.checkToFrom row27489Orientation.signs (fun _ => false) box27489_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box27489_4_gram13_run box27489_4_gram13_left_eq box27489_4_gram13_right_eq box27489_4_gram14_checked box27489_4_gram17_checked

private def box27489_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_4_gram12_right.bind (run row27489Orientation.signs 7 0x7690967097607620607270627640))).map Grid.toRows)
private def box27489_4_gram18_run0 : Option (Grid 12) := box27489_4_gram18_run0Rows.map Grid.ofRows
private theorem box27489_4_gram18_run0_eq : (box27489_4_gram12_right.bind (run row27489Orientation.signs 7 0x7690967097607620607270627640)) = box27489_4_gram18_run0 := by decide +kernel

private theorem box27489_4_gram18_run : box27489_4_gram12_right.bind (run row27489Orientation.signs 7 0x7690967097607620607270627640) = box27489_4_gram18_run0 :=
  box27489_4_gram18_run0_eq

def box27489_4_gram18 : Tree 12 := .close 7 0x7690967097607620607270627640
private theorem box27489_4_gram18_checked : box27489_4_gram18.checkToFrom row27489Orientation.signs (fun _ => false) box27489_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box27489_4_gram18_run (by decide +kernel)

def box27489_4_gram12 : Tree 12 := .split 3 0x609496719174 0 7 (97246383375572) box27489_4_gram13 box27489_4_gram18
private theorem box27489_4_gram12_checked : box27489_4_gram12.checkToFrom row27489Orientation.signs (fun _ => false) box27489_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27489_4_gram12_run box27489_4_gram12_left_eq box27489_4_gram12_right_eq box27489_4_gram13_checked box27489_4_gram18_checked

def box27489_4_gram0 : Tree 12 := .split 4 0x3210215050214390 1 7 (-114066519206826) box27489_4_gram1 box27489_4_gram12
private theorem box27489_4_gram0_checked : box27489_4_gram0.checkToFrom row27489Orientation.signs (fun _ => false) box27489_4_start = true :=
  Tree.checkToFrom_split_eq box27489_4_gram0_run box27489_4_gram0_left_eq box27489_4_gram0_right_eq box27489_4_gram1_checked box27489_4_gram12_checked

def box27489_4 : CoherenceTree 12 := .box box27489_4_gram0

theorem box27489_4_checked : box27489_4.withAngles row27489Pattern row27489Orientation.signs row27489Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27489Pattern) (s := row27489Orientation.signs) (cuts := row27489Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27489_4_gram0)
    box27489_4_start_eq box27489_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

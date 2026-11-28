module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27938 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27938_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27938Pattern row27938Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27938_9_start : Option (Grid 12) := box27938_9_startRows.map Grid.ofRows
private theorem box27938_9_start_eq : (some (angleStart row27938Pattern row27938Cuts (207851678114774, 208221114021707))) = box27938_9_start := by decide +kernel

private def box27938_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_9_start.bind (run row27938Orientation.signs 12 0x213032107184964021303210946021602130321076426042))).map Grid.toRows)
private def box27938_9_gram0_run0 : Option (Grid 12) := box27938_9_gram0_run0Rows.map Grid.ofRows
private theorem box27938_9_gram0_run0_eq : (box27938_9_start.bind (run row27938Orientation.signs 12 0x213032107184964021303210946021602130321076426042)) = box27938_9_gram0_run0 := by decide +kernel

private theorem box27938_9_gram0_run : box27938_9_start.bind (run row27938Orientation.signs 12 0x213032107184964021303210946021602130321076426042) = box27938_9_gram0_run0 :=
  box27938_9_gram0_run0_eq

private def box27938_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_9_gram0_run0 0 0 0 7 (115052523533644) false).map Grid.toRows)
private def box27938_9_gram0_left : Option (Grid 12) := box27938_9_gram0_leftRows.map Grid.ofRows
private theorem box27938_9_gram0_left_eq : splitChild? row27938Orientation.signs box27938_9_gram0_run0 0 0 0 7 (115052523533644) false = box27938_9_gram0_left := by decide +kernel

private def box27938_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_9_gram0_run0 0 0 0 7 (115052523533644) true).map Grid.toRows)
private def box27938_9_gram0_right : Option (Grid 12) := box27938_9_gram0_rightRows.map Grid.ofRows
private theorem box27938_9_gram0_right_eq : splitChild? row27938Orientation.signs box27938_9_gram0_run0 0 0 0 7 (115052523533644) true = box27938_9_gram0_right := by decide +kernel

private def box27938_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_9_gram0_left.bind (run row27938Orientation.signs 3 0x631076906120))).map Grid.toRows)
private def box27938_9_gram1_run0 : Option (Grid 12) := box27938_9_gram1_run0Rows.map Grid.ofRows
private theorem box27938_9_gram1_run0_eq : (box27938_9_gram0_left.bind (run row27938Orientation.signs 3 0x631076906120)) = box27938_9_gram1_run0 := by decide +kernel

private theorem box27938_9_gram1_run : box27938_9_gram0_left.bind (run row27938Orientation.signs 3 0x631076906120) = box27938_9_gram1_run0 :=
  box27938_9_gram1_run0_eq

private def box27938_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_9_gram1_run0 0 0 1 7 (-85015911380143) false).map Grid.toRows)
private def box27938_9_gram1_left : Option (Grid 12) := box27938_9_gram1_leftRows.map Grid.ofRows
private theorem box27938_9_gram1_left_eq : splitChild? row27938Orientation.signs box27938_9_gram1_run0 0 0 1 7 (-85015911380143) false = box27938_9_gram1_left := by decide +kernel

private def box27938_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_9_gram1_run0 0 0 1 7 (-85015911380143) true).map Grid.toRows)
private def box27938_9_gram1_right : Option (Grid 12) := box27938_9_gram1_rightRows.map Grid.ofRows
private theorem box27938_9_gram1_right_eq : splitChild? row27938Orientation.signs box27938_9_gram1_run0 0 0 1 7 (-85015911380143) true = box27938_9_gram1_right := by decide +kernel

private def box27938_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_9_gram1_left.bind (run row27938Orientation.signs 8 0x7631631061a771a4a174617373617631))).map Grid.toRows)
private def box27938_9_gram2_run0 : Option (Grid 12) := box27938_9_gram2_run0Rows.map Grid.ofRows
private theorem box27938_9_gram2_run0_eq : (box27938_9_gram1_left.bind (run row27938Orientation.signs 8 0x7631631061a771a4a174617373617631)) = box27938_9_gram2_run0 := by decide +kernel

private theorem box27938_9_gram2_run : box27938_9_gram1_left.bind (run row27938Orientation.signs 8 0x7631631061a771a4a174617373617631) = box27938_9_gram2_run0 :=
  box27938_9_gram2_run0_eq

def box27938_9_gram2 : Tree 12 := .close 8 0x7631631061a771a4a174617373617631
private theorem box27938_9_gram2_checked : box27938_9_gram2.checkToFrom row27938Orientation.signs (fun _ => false) box27938_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box27938_9_gram2_run (by decide +kernel)

private theorem box27938_9_gram3_run : box27938_9_gram1_right.bind (run row27938Orientation.signs 0 0x0) = box27938_9_gram1_right :=
  run_from_zero row27938Orientation.signs 0 box27938_9_gram1_right

private def box27938_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_9_gram1_right 0 0 0 7 (70274246969371) false).map Grid.toRows)
private def box27938_9_gram3_left : Option (Grid 12) := box27938_9_gram3_leftRows.map Grid.ofRows
private theorem box27938_9_gram3_left_eq : splitChild? row27938Orientation.signs box27938_9_gram1_right 0 0 0 7 (70274246969371) false = box27938_9_gram3_left := by decide +kernel

private def box27938_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_9_gram1_right 0 0 0 7 (70274246969371) true).map Grid.toRows)
private def box27938_9_gram3_right : Option (Grid 12) := box27938_9_gram3_rightRows.map Grid.ofRows
private theorem box27938_9_gram3_right_eq : splitChild? row27938Orientation.signs box27938_9_gram1_right 0 0 0 7 (70274246969371) true = box27938_9_gram3_right := by decide +kernel

private def box27938_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_9_gram3_left.bind (run row27938Orientation.signs 3 0x713073207310))).map Grid.toRows)
private def box27938_9_gram4_run0 : Option (Grid 12) := box27938_9_gram4_run0Rows.map Grid.ofRows
private theorem box27938_9_gram4_run0_eq : (box27938_9_gram3_left.bind (run row27938Orientation.signs 3 0x713073207310)) = box27938_9_gram4_run0 := by decide +kernel

private theorem box27938_9_gram4_run : box27938_9_gram3_left.bind (run row27938Orientation.signs 3 0x713073207310) = box27938_9_gram4_run0 :=
  box27938_9_gram4_run0_eq

def box27938_9_gram4 : Tree 12 := .close 3 0x713073207310
private theorem box27938_9_gram4_checked : box27938_9_gram4.checkToFrom row27938Orientation.signs (fun _ => false) box27938_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box27938_9_gram4_run (by decide +kernel)

private theorem box27938_9_gram5_run : box27938_9_gram3_right.bind (run row27938Orientation.signs 0 0x0) = box27938_9_gram3_right :=
  run_from_zero row27938Orientation.signs 0 box27938_9_gram3_right

private def box27938_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_9_gram3_right 0 0 1 7 (-55255940892621) false).map Grid.toRows)
private def box27938_9_gram5_left : Option (Grid 12) := box27938_9_gram5_leftRows.map Grid.ofRows
private theorem box27938_9_gram5_left_eq : splitChild? row27938Orientation.signs box27938_9_gram3_right 0 0 1 7 (-55255940892621) false = box27938_9_gram5_left := by decide +kernel

private def box27938_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_9_gram3_right 0 0 1 7 (-55255940892621) true).map Grid.toRows)
private def box27938_9_gram5_right : Option (Grid 12) := box27938_9_gram5_rightRows.map Grid.ofRows
private theorem box27938_9_gram5_right_eq : splitChild? row27938Orientation.signs box27938_9_gram3_right 0 0 1 7 (-55255940892621) true = box27938_9_gram5_right := by decide +kernel

private def box27938_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_9_gram5_left.bind (run row27938Orientation.signs 6 0x763263717361763161a7a174))).map Grid.toRows)
private def box27938_9_gram6_run0 : Option (Grid 12) := box27938_9_gram6_run0Rows.map Grid.ofRows
private theorem box27938_9_gram6_run0_eq : (box27938_9_gram5_left.bind (run row27938Orientation.signs 6 0x763263717361763161a7a174)) = box27938_9_gram6_run0 := by decide +kernel

private theorem box27938_9_gram6_run : box27938_9_gram5_left.bind (run row27938Orientation.signs 6 0x763263717361763161a7a174) = box27938_9_gram6_run0 :=
  box27938_9_gram6_run0_eq

def box27938_9_gram6 : Tree 12 := .close 6 0x763263717361763161a7a174
private theorem box27938_9_gram6_checked : box27938_9_gram6.checkToFrom row27938Orientation.signs (fun _ => false) box27938_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box27938_9_gram6_run (by decide +kernel)

private def box27938_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_9_gram5_right.bind (run row27938Orientation.signs 7 0x4063437243626342637143717310))).map Grid.toRows)
private def box27938_9_gram7_run0 : Option (Grid 12) := box27938_9_gram7_run0Rows.map Grid.ofRows
private theorem box27938_9_gram7_run0_eq : (box27938_9_gram5_right.bind (run row27938Orientation.signs 7 0x4063437243626342637143717310)) = box27938_9_gram7_run0 := by decide +kernel

private theorem box27938_9_gram7_run : box27938_9_gram5_right.bind (run row27938Orientation.signs 7 0x4063437243626342637143717310) = box27938_9_gram7_run0 :=
  box27938_9_gram7_run0_eq

def box27938_9_gram7 : Tree 12 := .close 7 0x4063437243626342637143717310
private theorem box27938_9_gram7_checked : box27938_9_gram7.checkToFrom row27938Orientation.signs (fun _ => false) box27938_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box27938_9_gram7_run (by decide +kernel)

def box27938_9_gram5 : Tree 12 := .split 0 0x0 1 7 (-55255940892621) box27938_9_gram6 box27938_9_gram7
private theorem box27938_9_gram5_checked : box27938_9_gram5.checkToFrom row27938Orientation.signs (fun _ => false) box27938_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box27938_9_gram5_run box27938_9_gram5_left_eq box27938_9_gram5_right_eq box27938_9_gram6_checked box27938_9_gram7_checked

def box27938_9_gram3 : Tree 12 := .split 0 0x0 0 7 (70274246969371) box27938_9_gram4 box27938_9_gram5
private theorem box27938_9_gram3_checked : box27938_9_gram3.checkToFrom row27938Orientation.signs (fun _ => false) box27938_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27938_9_gram3_run box27938_9_gram3_left_eq box27938_9_gram3_right_eq box27938_9_gram4_checked box27938_9_gram5_checked

def box27938_9_gram1 : Tree 12 := .split 3 0x631076906120 1 7 (-85015911380143) box27938_9_gram2 box27938_9_gram3
private theorem box27938_9_gram1_checked : box27938_9_gram1.checkToFrom row27938Orientation.signs (fun _ => false) box27938_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27938_9_gram1_run box27938_9_gram1_left_eq box27938_9_gram1_right_eq box27938_9_gram2_checked box27938_9_gram3_checked

private def box27938_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_9_gram0_right.bind (run row27938Orientation.signs 3 0x631071306120))).map Grid.toRows)
private def box27938_9_gram8_run0 : Option (Grid 12) := box27938_9_gram8_run0Rows.map Grid.ofRows
private theorem box27938_9_gram8_run0_eq : (box27938_9_gram0_right.bind (run row27938Orientation.signs 3 0x631071306120)) = box27938_9_gram8_run0 := by decide +kernel

private theorem box27938_9_gram8_run : box27938_9_gram0_right.bind (run row27938Orientation.signs 3 0x631071306120) = box27938_9_gram8_run0 :=
  box27938_9_gram8_run0_eq

private def box27938_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_9_gram8_run0 0 0 1 7 (-76216315442003) false).map Grid.toRows)
private def box27938_9_gram8_left : Option (Grid 12) := box27938_9_gram8_leftRows.map Grid.ofRows
private theorem box27938_9_gram8_left_eq : splitChild? row27938Orientation.signs box27938_9_gram8_run0 0 0 1 7 (-76216315442003) false = box27938_9_gram8_left := by decide +kernel

private def box27938_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_9_gram8_run0 0 0 1 7 (-76216315442003) true).map Grid.toRows)
private def box27938_9_gram8_right : Option (Grid 12) := box27938_9_gram8_rightRows.map Grid.ofRows
private theorem box27938_9_gram8_right_eq : splitChild? row27938Orientation.signs box27938_9_gram8_run0 0 0 1 7 (-76216315442003) true = box27938_9_gram8_right := by decide +kernel

private def box27938_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_9_gram8_left.bind (run row27938Orientation.signs 10 0x60a990a6a072a281a0717031731071a4a1748271))).map Grid.toRows)
private def box27938_9_gram9_run0 : Option (Grid 12) := box27938_9_gram9_run0Rows.map Grid.ofRows
private theorem box27938_9_gram9_run0_eq : (box27938_9_gram8_left.bind (run row27938Orientation.signs 10 0x60a990a6a072a281a0717031731071a4a1748271)) = box27938_9_gram9_run0 := by decide +kernel

private theorem box27938_9_gram9_run : box27938_9_gram8_left.bind (run row27938Orientation.signs 10 0x60a990a6a072a281a0717031731071a4a1748271) = box27938_9_gram9_run0 :=
  box27938_9_gram9_run0_eq

def box27938_9_gram9 : Tree 12 := .close 10 0x60a990a6a072a281a0717031731071a4a1748271
private theorem box27938_9_gram9_checked : box27938_9_gram9.checkToFrom row27938Orientation.signs (fun _ => false) box27938_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box27938_9_gram9_run (by decide +kernel)

private def box27938_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_9_gram8_right.bind (run row27938Orientation.signs 1 0xa174))).map Grid.toRows)
private def box27938_9_gram10_run0 : Option (Grid 12) := box27938_9_gram10_run0Rows.map Grid.ofRows
private theorem box27938_9_gram10_run0_eq : (box27938_9_gram8_right.bind (run row27938Orientation.signs 1 0xa174)) = box27938_9_gram10_run0 := by decide +kernel

private theorem box27938_9_gram10_run : box27938_9_gram8_right.bind (run row27938Orientation.signs 1 0xa174) = box27938_9_gram10_run0 :=
  box27938_9_gram10_run0_eq

private def box27938_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_9_gram10_run0 0 0 0 7 (159830800097917) false).map Grid.toRows)
private def box27938_9_gram10_left : Option (Grid 12) := box27938_9_gram10_leftRows.map Grid.ofRows
private theorem box27938_9_gram10_left_eq : splitChild? row27938Orientation.signs box27938_9_gram10_run0 0 0 0 7 (159830800097917) false = box27938_9_gram10_left := by decide +kernel

private def box27938_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_9_gram10_run0 0 0 0 7 (159830800097917) true).map Grid.toRows)
private def box27938_9_gram10_right : Option (Grid 12) := box27938_9_gram10_rightRows.map Grid.ofRows
private theorem box27938_9_gram10_right_eq : splitChild? row27938Orientation.signs box27938_9_gram10_run0 0 0 0 7 (159830800097917) true = box27938_9_gram10_right := by decide +kernel

private theorem box27938_9_gram11_run : box27938_9_gram10_left.bind (run row27938Orientation.signs 0 0x0) = box27938_9_gram10_left :=
  run_from_zero row27938Orientation.signs 0 box27938_9_gram10_left

private def box27938_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_9_gram10_left 0 0 1 7 (-50856142923551) false).map Grid.toRows)
private def box27938_9_gram11_left : Option (Grid 12) := box27938_9_gram11_leftRows.map Grid.ofRows
private theorem box27938_9_gram11_left_eq : splitChild? row27938Orientation.signs box27938_9_gram10_left 0 0 1 7 (-50856142923551) false = box27938_9_gram11_left := by decide +kernel

private def box27938_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_9_gram10_left 0 0 1 7 (-50856142923551) true).map Grid.toRows)
private def box27938_9_gram11_right : Option (Grid 12) := box27938_9_gram11_rightRows.map Grid.ofRows
private theorem box27938_9_gram11_right_eq : splitChild? row27938Orientation.signs box27938_9_gram10_left 0 0 1 7 (-50856142923551) true = box27938_9_gram11_right := by decide +kernel

private def box27938_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_9_gram11_left.bind (run row27938Orientation.signs 12 0x103232a1a341a32143212130321021a7a284a17484714371))).map Grid.toRows)
private def box27938_9_gram12_run0 : Option (Grid 12) := box27938_9_gram12_run0Rows.map Grid.ofRows
private theorem box27938_9_gram12_run0_eq : (box27938_9_gram11_left.bind (run row27938Orientation.signs 12 0x103232a1a341a32143212130321021a7a284a17484714371)) = box27938_9_gram12_run0 := by decide +kernel

private theorem box27938_9_gram12_run : box27938_9_gram11_left.bind (run row27938Orientation.signs 12 0x103232a1a341a32143212130321021a7a284a17484714371) = box27938_9_gram12_run0 :=
  box27938_9_gram12_run0_eq

def box27938_9_gram12 : Tree 12 := .close 12 0x103232a1a341a32143212130321021a7a284a17484714371
private theorem box27938_9_gram12_checked : box27938_9_gram12.checkToFrom row27938Orientation.signs (fun _ => false) box27938_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box27938_9_gram12_run (by decide +kernel)

private def box27938_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_9_gram11_right.bind (run row27938Orientation.signs 1 0xa174))).map Grid.toRows)
private def box27938_9_gram13_run0 : Option (Grid 12) := box27938_9_gram13_run0Rows.map Grid.ofRows
private theorem box27938_9_gram13_run0_eq : (box27938_9_gram11_right.bind (run row27938Orientation.signs 1 0xa174)) = box27938_9_gram13_run0 := by decide +kernel

private theorem box27938_9_gram13_run : box27938_9_gram11_right.bind (run row27938Orientation.signs 1 0xa174) = box27938_9_gram13_run0 :=
  box27938_9_gram13_run0_eq

private def box27938_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_9_gram13_run0 0 0 0 7 (137441661815780) false).map Grid.toRows)
private def box27938_9_gram13_left : Option (Grid 12) := box27938_9_gram13_leftRows.map Grid.ofRows
private theorem box27938_9_gram13_left_eq : splitChild? row27938Orientation.signs box27938_9_gram13_run0 0 0 0 7 (137441661815780) false = box27938_9_gram13_left := by decide +kernel

private def box27938_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_9_gram13_run0 0 0 0 7 (137441661815780) true).map Grid.toRows)
private def box27938_9_gram13_right : Option (Grid 12) := box27938_9_gram13_rightRows.map Grid.ofRows
private theorem box27938_9_gram13_right_eq : splitChild? row27938Orientation.signs box27938_9_gram13_run0 0 0 0 7 (137441661815780) true = box27938_9_gram13_right := by decide +kernel

private def box27938_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_9_gram13_left.bind (run row27938Orientation.signs 6 0x406343726072637176907310))).map Grid.toRows)
private def box27938_9_gram14_run0 : Option (Grid 12) := box27938_9_gram14_run0Rows.map Grid.ofRows
private theorem box27938_9_gram14_run0_eq : (box27938_9_gram13_left.bind (run row27938Orientation.signs 6 0x406343726072637176907310)) = box27938_9_gram14_run0 := by decide +kernel

private theorem box27938_9_gram14_run : box27938_9_gram13_left.bind (run row27938Orientation.signs 6 0x406343726072637176907310) = box27938_9_gram14_run0 :=
  box27938_9_gram14_run0_eq

def box27938_9_gram14 : Tree 12 := .close 6 0x406343726072637176907310
private theorem box27938_9_gram14_checked : box27938_9_gram14.checkToFrom row27938Orientation.signs (fun _ => false) box27938_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box27938_9_gram14_run (by decide +kernel)

private def box27938_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_9_gram13_right.bind (run row27938Orientation.signs 8 0x94a0946060a9a072a2818271a0718270))).map Grid.toRows)
private def box27938_9_gram15_run0 : Option (Grid 12) := box27938_9_gram15_run0Rows.map Grid.ofRows
private theorem box27938_9_gram15_run0_eq : (box27938_9_gram13_right.bind (run row27938Orientation.signs 8 0x94a0946060a9a072a2818271a0718270)) = box27938_9_gram15_run0 := by decide +kernel

private theorem box27938_9_gram15_run : box27938_9_gram13_right.bind (run row27938Orientation.signs 8 0x94a0946060a9a072a2818271a0718270) = box27938_9_gram15_run0 :=
  box27938_9_gram15_run0_eq

def box27938_9_gram15 : Tree 12 := .close 8 0x94a0946060a9a072a2818271a0718270
private theorem box27938_9_gram15_checked : box27938_9_gram15.checkToFrom row27938Orientation.signs (fun _ => false) box27938_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box27938_9_gram15_run (by decide +kernel)

def box27938_9_gram13 : Tree 12 := .split 1 0xa174 0 7 (137441661815780) box27938_9_gram14 box27938_9_gram15
private theorem box27938_9_gram13_checked : box27938_9_gram13.checkToFrom row27938Orientation.signs (fun _ => false) box27938_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box27938_9_gram13_run box27938_9_gram13_left_eq box27938_9_gram13_right_eq box27938_9_gram14_checked box27938_9_gram15_checked

def box27938_9_gram11 : Tree 12 := .split 0 0x0 1 7 (-50856142923551) box27938_9_gram12 box27938_9_gram13
private theorem box27938_9_gram11_checked : box27938_9_gram11.checkToFrom row27938Orientation.signs (fun _ => false) box27938_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box27938_9_gram11_run box27938_9_gram11_left_eq box27938_9_gram11_right_eq box27938_9_gram12_checked box27938_9_gram13_checked

private def box27938_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_9_gram10_right.bind (run row27938Orientation.signs 2 0x82708071))).map Grid.toRows)
private def box27938_9_gram16_run0 : Option (Grid 12) := box27938_9_gram16_run0Rows.map Grid.ofRows
private theorem box27938_9_gram16_run0_eq : (box27938_9_gram10_right.bind (run row27938Orientation.signs 2 0x82708071)) = box27938_9_gram16_run0 := by decide +kernel

private theorem box27938_9_gram16_run : box27938_9_gram10_right.bind (run row27938Orientation.signs 2 0x82708071) = box27938_9_gram16_run0 :=
  box27938_9_gram16_run0_eq

private def box27938_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_9_gram16_run0 0 0 1 7 (-50856142923551) false).map Grid.toRows)
private def box27938_9_gram16_left : Option (Grid 12) := box27938_9_gram16_leftRows.map Grid.ofRows
private theorem box27938_9_gram16_left_eq : splitChild? row27938Orientation.signs box27938_9_gram16_run0 0 0 1 7 (-50856142923551) false = box27938_9_gram16_left := by decide +kernel

private def box27938_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_9_gram16_run0 0 0 1 7 (-50856142923551) true).map Grid.toRows)
private def box27938_9_gram16_right : Option (Grid 12) := box27938_9_gram16_rightRows.map Grid.ofRows
private theorem box27938_9_gram16_right_eq : splitChild? row27938Orientation.signs box27938_9_gram16_run0 0 0 1 7 (-50856142923551) true = box27938_9_gram16_right := by decide +kernel

private def box27938_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_9_gram16_left.bind (run row27938Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27938_9_gram17_run0 : Option (Grid 12) := box27938_9_gram17_run0Rows.map Grid.ofRows
private theorem box27938_9_gram17_run0_eq : (box27938_9_gram16_left.bind (run row27938Orientation.signs 1 0x7210)) = box27938_9_gram17_run0 := by decide +kernel

private theorem box27938_9_gram17_run : box27938_9_gram16_left.bind (run row27938Orientation.signs 1 0x7210) = box27938_9_gram17_run0 :=
  box27938_9_gram17_run0_eq

def box27938_9_gram17 : Tree 12 := .close 1 0x7210
private theorem box27938_9_gram17_checked : box27938_9_gram17.checkToFrom row27938Orientation.signs (fun _ => false) box27938_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box27938_9_gram17_run (by decide +kernel)

private def box27938_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_9_gram16_right.bind (run row27938Orientation.signs 20 0x90727042924092309720321021a792a6a2819460964092302130321021a7a1746042a28182714071))).map Grid.toRows)
private def box27938_9_gram18_run0 : Option (Grid 12) := box27938_9_gram18_run0Rows.map Grid.ofRows
private theorem box27938_9_gram18_run0_eq : (box27938_9_gram16_right.bind (run row27938Orientation.signs 20 0x90727042924092309720321021a792a6a2819460964092302130321021a7a1746042a28182714071)) = box27938_9_gram18_run0 := by decide +kernel

private theorem box27938_9_gram18_run : box27938_9_gram16_right.bind (run row27938Orientation.signs 20 0x90727042924092309720321021a792a6a2819460964092302130321021a7a1746042a28182714071) = box27938_9_gram18_run0 :=
  box27938_9_gram18_run0_eq

def box27938_9_gram18 : Tree 12 := .close 20 0x90727042924092309720321021a792a6a2819460964092302130321021a7a1746042a28182714071
private theorem box27938_9_gram18_checked : box27938_9_gram18.checkToFrom row27938Orientation.signs (fun _ => false) box27938_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box27938_9_gram18_run (by decide +kernel)

def box27938_9_gram16 : Tree 12 := .split 2 0x82708071 1 7 (-50856142923551) box27938_9_gram17 box27938_9_gram18
private theorem box27938_9_gram16_checked : box27938_9_gram16.checkToFrom row27938Orientation.signs (fun _ => false) box27938_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box27938_9_gram16_run box27938_9_gram16_left_eq box27938_9_gram16_right_eq box27938_9_gram17_checked box27938_9_gram18_checked

def box27938_9_gram10 : Tree 12 := .split 1 0xa174 0 7 (159830800097917) box27938_9_gram11 box27938_9_gram16
private theorem box27938_9_gram10_checked : box27938_9_gram10.checkToFrom row27938Orientation.signs (fun _ => false) box27938_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box27938_9_gram10_run box27938_9_gram10_left_eq box27938_9_gram10_right_eq box27938_9_gram11_checked box27938_9_gram16_checked

def box27938_9_gram8 : Tree 12 := .split 3 0x631071306120 1 7 (-76216315442003) box27938_9_gram9 box27938_9_gram10
private theorem box27938_9_gram8_checked : box27938_9_gram8.checkToFrom row27938Orientation.signs (fun _ => false) box27938_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27938_9_gram8_run box27938_9_gram8_left_eq box27938_9_gram8_right_eq box27938_9_gram9_checked box27938_9_gram10_checked

def box27938_9_gram0 : Tree 12 := .split 12 0x213032107184964021303210946021602130321076426042 0 7 (115052523533644) box27938_9_gram1 box27938_9_gram8
private theorem box27938_9_gram0_checked : box27938_9_gram0.checkToFrom row27938Orientation.signs (fun _ => false) box27938_9_start = true :=
  Tree.checkToFrom_split_eq box27938_9_gram0_run box27938_9_gram0_left_eq box27938_9_gram0_right_eq box27938_9_gram1_checked box27938_9_gram8_checked

def box27938_9 : CoherenceTree 12 := .box box27938_9_gram0

theorem box27938_9_checked : box27938_9.withAngles row27938Pattern row27938Orientation.signs row27938Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27938Pattern) (s := row27938Orientation.signs) (cuts := row27938Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27938_9_gram0)
    box27938_9_start_eq box27938_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27135 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27135_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27135Pattern row27135Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27135_0_start : Option (Grid 12) := box27135_0_startRows.map Grid.ofRows
private theorem box27135_0_start_eq : (some (angleStart row27135Pattern row27135Cuts (203787883138514, 204157319045446))) = box27135_0_start := by decide +kernel

private def box27135_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_0_start.bind (run row27135Orientation.signs 11 0x21303210213032102130321064a9a043904121303210))).map Grid.toRows)
private def box27135_0_gram0_run0 : Option (Grid 12) := box27135_0_gram0_run0Rows.map Grid.ofRows
private theorem box27135_0_gram0_run0_eq : (box27135_0_start.bind (run row27135Orientation.signs 11 0x21303210213032102130321064a9a043904121303210)) = box27135_0_gram0_run0 := by decide +kernel

private theorem box27135_0_gram0_run : box27135_0_start.bind (run row27135Orientation.signs 11 0x21303210213032102130321064a9a043904121303210) = box27135_0_gram0_run0 :=
  box27135_0_gram0_run0_eq

private def box27135_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_0_gram0_run0 0 0 0 9 (-78007164733235) false).map Grid.toRows)
private def box27135_0_gram0_left : Option (Grid 12) := box27135_0_gram0_leftRows.map Grid.ofRows
private theorem box27135_0_gram0_left_eq : splitChild? row27135Orientation.signs box27135_0_gram0_run0 0 0 0 9 (-78007164733235) false = box27135_0_gram0_left := by decide +kernel

private def box27135_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_0_gram0_run0 0 0 0 9 (-78007164733235) true).map Grid.toRows)
private def box27135_0_gram0_right : Option (Grid 12) := box27135_0_gram0_rightRows.map Grid.ofRows
private theorem box27135_0_gram0_right_eq : splitChild? row27135Orientation.signs box27135_0_gram0_run0 0 0 0 9 (-78007164733235) true = box27135_0_gram0_right := by decide +kernel

private theorem box27135_0_gram1_run : box27135_0_gram0_left.bind (run row27135Orientation.signs 0 0x0) = box27135_0_gram0_left :=
  run_from_zero row27135Orientation.signs 0 box27135_0_gram0_left

private def box27135_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_0_gram0_left 0 0 4 6 (-92857791537021) false).map Grid.toRows)
private def box27135_0_gram1_left : Option (Grid 12) := box27135_0_gram1_leftRows.map Grid.ofRows
private theorem box27135_0_gram1_left_eq : splitChild? row27135Orientation.signs box27135_0_gram0_left 0 0 4 6 (-92857791537021) false = box27135_0_gram1_left := by decide +kernel

private def box27135_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_0_gram0_left 0 0 4 6 (-92857791537021) true).map Grid.toRows)
private def box27135_0_gram1_right : Option (Grid 12) := box27135_0_gram1_rightRows.map Grid.ofRows
private theorem box27135_0_gram1_right_eq : splitChild? row27135Orientation.signs box27135_0_gram0_left 0 0 4 6 (-92857791537021) true = box27135_0_gram1_right := by decide +kernel

private def box27135_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_0_gram1_left.bind (run row27135Orientation.signs 11 0x642042a64296a694607464a992a676a4a69464a9a694))).map Grid.toRows)
private def box27135_0_gram2_run0 : Option (Grid 12) := box27135_0_gram2_run0Rows.map Grid.ofRows
private theorem box27135_0_gram2_run0_eq : (box27135_0_gram1_left.bind (run row27135Orientation.signs 11 0x642042a64296a694607464a992a676a4a69464a9a694)) = box27135_0_gram2_run0 := by decide +kernel

private theorem box27135_0_gram2_run : box27135_0_gram1_left.bind (run row27135Orientation.signs 11 0x642042a64296a694607464a992a676a4a69464a9a694) = box27135_0_gram2_run0 :=
  box27135_0_gram2_run0_eq

def box27135_0_gram2 : Tree 12 := .close 11 0x642042a64296a694607464a992a676a4a69464a9a694
private theorem box27135_0_gram2_checked : box27135_0_gram2.checkToFrom row27135Orientation.signs (fun _ => false) box27135_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box27135_0_gram2_run (by decide +kernel)

private theorem box27135_0_gram3_run : box27135_0_gram1_right.bind (run row27135Orientation.signs 0 0x0) = box27135_0_gram1_right :=
  run_from_zero row27135Orientation.signs 0 box27135_0_gram1_right

private def box27135_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_0_gram1_right 0 0 0 9 (-128117960019281) false).map Grid.toRows)
private def box27135_0_gram3_left : Option (Grid 12) := box27135_0_gram3_leftRows.map Grid.ofRows
private theorem box27135_0_gram3_left_eq : splitChild? row27135Orientation.signs box27135_0_gram1_right 0 0 0 9 (-128117960019281) false = box27135_0_gram3_left := by decide +kernel

private def box27135_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_0_gram1_right 0 0 0 9 (-128117960019281) true).map Grid.toRows)
private def box27135_0_gram3_right : Option (Grid 12) := box27135_0_gram3_rightRows.map Grid.ofRows
private theorem box27135_0_gram3_right_eq : splitChild? row27135Orientation.signs box27135_0_gram1_right 0 0 0 9 (-128117960019281) true = box27135_0_gram3_right := by decide +kernel

private def box27135_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_0_gram3_left.bind (run row27135Orientation.signs 1 0x6094))).map Grid.toRows)
private def box27135_0_gram4_run0 : Option (Grid 12) := box27135_0_gram4_run0Rows.map Grid.ofRows
private theorem box27135_0_gram4_run0_eq : (box27135_0_gram3_left.bind (run row27135Orientation.signs 1 0x6094)) = box27135_0_gram4_run0 := by decide +kernel

private theorem box27135_0_gram4_run : box27135_0_gram3_left.bind (run row27135Orientation.signs 1 0x6094) = box27135_0_gram4_run0 :=
  box27135_0_gram4_run0_eq

private def box27135_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_0_gram4_run0 0 0 4 6 (-53233834805466) false).map Grid.toRows)
private def box27135_0_gram4_left : Option (Grid 12) := box27135_0_gram4_leftRows.map Grid.ofRows
private theorem box27135_0_gram4_left_eq : splitChild? row27135Orientation.signs box27135_0_gram4_run0 0 0 4 6 (-53233834805466) false = box27135_0_gram4_left := by decide +kernel

private def box27135_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_0_gram4_run0 0 0 4 6 (-53233834805466) true).map Grid.toRows)
private def box27135_0_gram4_right : Option (Grid 12) := box27135_0_gram4_rightRows.map Grid.ofRows
private theorem box27135_0_gram4_right_eq : splitChild? row27135Orientation.signs box27135_0_gram4_run0 0 0 4 6 (-53233834805466) true = box27135_0_gram4_right := by decide +kernel

private def box27135_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_0_gram4_left.bind (run row27135Orientation.signs 12 0x6042423132a02190a34091404296a094906292a642a6a694))).map Grid.toRows)
private def box27135_0_gram5_run0 : Option (Grid 12) := box27135_0_gram5_run0Rows.map Grid.ofRows
private theorem box27135_0_gram5_run0_eq : (box27135_0_gram4_left.bind (run row27135Orientation.signs 12 0x6042423132a02190a34091404296a094906292a642a6a694)) = box27135_0_gram5_run0 := by decide +kernel

private theorem box27135_0_gram5_run : box27135_0_gram4_left.bind (run row27135Orientation.signs 12 0x6042423132a02190a34091404296a094906292a642a6a694) = box27135_0_gram5_run0 :=
  box27135_0_gram5_run0_eq

def box27135_0_gram5 : Tree 12 := .close 12 0x6042423132a02190a34091404296a094906292a642a6a694
private theorem box27135_0_gram5_checked : box27135_0_gram5.checkToFrom row27135Orientation.signs (fun _ => false) box27135_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box27135_0_gram5_run (by decide +kernel)

private def box27135_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_0_gram4_right.bind (run row27135Orientation.signs 32 0x95a3925390625391934091a495a3a1939253906253919340a140a09495a3925390625391934091a495a3a1939253906253919340a140a09495a392539062539195a3a06492535391631061a4a6946194609495a3a193539193405210))).map Grid.toRows)
private def box27135_0_gram6_run0 : Option (Grid 12) := box27135_0_gram6_run0Rows.map Grid.ofRows
private theorem box27135_0_gram6_run0_eq : (box27135_0_gram4_right.bind (run row27135Orientation.signs 32 0x95a3925390625391934091a495a3a1939253906253919340a140a09495a3925390625391934091a495a3a1939253906253919340a140a09495a392539062539195a3a06492535391631061a4a6946194609495a3a193539193405210)) = box27135_0_gram6_run0 := by decide +kernel

private def box27135_0_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_0_gram6_run0.bind (run row27135Orientation.signs 14 0x95a3925390625391934091a495a3a1939253906253919340a140a094))).map Grid.toRows)
private def box27135_0_gram6_run32 : Option (Grid 12) := box27135_0_gram6_run32Rows.map Grid.ofRows
private theorem box27135_0_gram6_run32_eq : (box27135_0_gram6_run0.bind (run row27135Orientation.signs 14 0x95a3925390625391934091a495a3a1939253906253919340a140a094)) = box27135_0_gram6_run32 := by decide +kernel

private theorem box27135_0_gram6_run : box27135_0_gram4_right.bind (run row27135Orientation.signs 46 0x95a3925390625391934091a495a3a1939253906253919340a140a09495a3925390625391934091a495a3a1939253906253919340a140a09495a392539062539195a3a06492535391631061a4a6946194609495a3a193539193405210) = box27135_0_gram6_run32 :=
  run_from_eq row27135Orientation.signs 32 14 0x95a3925390625391934091a495a3a1939253906253919340a140a09495a3925390625391934091a495a3a1939253906253919340a140a09495a392539062539195a3a06492535391631061a4a6946194609495a3a193539193405210 box27135_0_gram6_run0_eq (box27135_0_gram6_run32_eq)

private def box27135_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_0_gram6_run32 0 0 4 6 (-33421856439688) false).map Grid.toRows)
private def box27135_0_gram6_left : Option (Grid 12) := box27135_0_gram6_leftRows.map Grid.ofRows
private theorem box27135_0_gram6_left_eq : splitChild? row27135Orientation.signs box27135_0_gram6_run32 0 0 4 6 (-33421856439688) false = box27135_0_gram6_left := by decide +kernel

private def box27135_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_0_gram6_run32 0 0 4 6 (-33421856439688) true).map Grid.toRows)
private def box27135_0_gram6_right : Option (Grid 12) := box27135_0_gram6_rightRows.map Grid.ofRows
private theorem box27135_0_gram6_right_eq : splitChild? row27135Orientation.signs box27135_0_gram6_run32 0 0 4 6 (-33421856439688) true = box27135_0_gram6_right := by decide +kernel

private def box27135_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_0_gram6_left.bind (run row27135Orientation.signs 20 0x642042a642966094a263925390625261216093406340631052b692a665a461a4a6946394a1935491))).map Grid.toRows)
private def box27135_0_gram7_run0 : Option (Grid 12) := box27135_0_gram7_run0Rows.map Grid.ofRows
private theorem box27135_0_gram7_run0_eq : (box27135_0_gram6_left.bind (run row27135Orientation.signs 20 0x642042a642966094a263925390625261216093406340631052b692a665a461a4a6946394a1935491)) = box27135_0_gram7_run0 := by decide +kernel

private theorem box27135_0_gram7_run : box27135_0_gram6_left.bind (run row27135Orientation.signs 20 0x642042a642966094a263925390625261216093406340631052b692a665a461a4a6946394a1935491) = box27135_0_gram7_run0 :=
  box27135_0_gram7_run0_eq

def box27135_0_gram7 : Tree 12 := .close 20 0x642042a642966094a263925390625261216093406340631052b692a665a461a4a6946394a1935491
private theorem box27135_0_gram7_checked : box27135_0_gram7.checkToFrom row27135Orientation.signs (fun _ => false) box27135_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box27135_0_gram7_run (by decide +kernel)

private def box27135_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_0_gram6_right.bind (run row27135Orientation.signs 19 0x432142a042902190a260926021303296a6946394a0946094a064a69392539062539193406340))).map Grid.toRows)
private def box27135_0_gram8_run0 : Option (Grid 12) := box27135_0_gram8_run0Rows.map Grid.ofRows
private theorem box27135_0_gram8_run0_eq : (box27135_0_gram6_right.bind (run row27135Orientation.signs 19 0x432142a042902190a260926021303296a6946394a0946094a064a69392539062539193406340)) = box27135_0_gram8_run0 := by decide +kernel

private theorem box27135_0_gram8_run : box27135_0_gram6_right.bind (run row27135Orientation.signs 19 0x432142a042902190a260926021303296a6946394a0946094a064a69392539062539193406340) = box27135_0_gram8_run0 :=
  box27135_0_gram8_run0_eq

def box27135_0_gram8 : Tree 12 := .close 19 0x432142a042902190a260926021303296a6946394a0946094a064a69392539062539193406340
private theorem box27135_0_gram8_checked : box27135_0_gram8.checkToFrom row27135Orientation.signs (fun _ => false) box27135_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box27135_0_gram8_run (by decide +kernel)

def box27135_0_gram6 : Tree 12 := .split 46 0x95a3925390625391934091a495a3a1939253906253919340a140a09495a3925390625391934091a495a3a1939253906253919340a140a09495a392539062539195a3a06492535391631061a4a6946194609495a3a193539193405210 4 6 (-33421856439688) box27135_0_gram7 box27135_0_gram8
private theorem box27135_0_gram6_checked : box27135_0_gram6.checkToFrom row27135Orientation.signs (fun _ => false) box27135_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box27135_0_gram6_run box27135_0_gram6_left_eq box27135_0_gram6_right_eq box27135_0_gram7_checked box27135_0_gram8_checked

def box27135_0_gram4 : Tree 12 := .split 1 0x6094 4 6 (-53233834805466) box27135_0_gram5 box27135_0_gram6
private theorem box27135_0_gram4_checked : box27135_0_gram4.checkToFrom row27135Orientation.signs (fun _ => false) box27135_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box27135_0_gram4_run box27135_0_gram4_left_eq box27135_0_gram4_right_eq box27135_0_gram5_checked box27135_0_gram6_checked

private def box27135_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_0_gram3_right.bind (run row27135Orientation.signs 3 0x54a050a4a094))).map Grid.toRows)
private def box27135_0_gram9_run0 : Option (Grid 12) := box27135_0_gram9_run0Rows.map Grid.ofRows
private theorem box27135_0_gram9_run0_eq : (box27135_0_gram3_right.bind (run row27135Orientation.signs 3 0x54a050a4a094)) = box27135_0_gram9_run0 := by decide +kernel

private theorem box27135_0_gram9_run : box27135_0_gram3_right.bind (run row27135Orientation.signs 3 0x54a050a4a094) = box27135_0_gram9_run0 :=
  box27135_0_gram9_run0_eq

private def box27135_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_0_gram9_run0 0 0 4 6 (-53233834805466) false).map Grid.toRows)
private def box27135_0_gram9_left : Option (Grid 12) := box27135_0_gram9_leftRows.map Grid.ofRows
private theorem box27135_0_gram9_left_eq : splitChild? row27135Orientation.signs box27135_0_gram9_run0 0 0 4 6 (-53233834805466) false = box27135_0_gram9_left := by decide +kernel

private def box27135_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_0_gram9_run0 0 0 4 6 (-53233834805466) true).map Grid.toRows)
private def box27135_0_gram9_right : Option (Grid 12) := box27135_0_gram9_rightRows.map Grid.ofRows
private theorem box27135_0_gram9_right_eq : splitChild? row27135Orientation.signs box27135_0_gram9_run0 0 0 4 6 (-53233834805466) true = box27135_0_gram9_right := by decide +kernel

private def box27135_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_0_gram9_left.bind (run row27135Orientation.signs 1 0xa694))).map Grid.toRows)
private def box27135_0_gram10_run0 : Option (Grid 12) := box27135_0_gram10_run0Rows.map Grid.ofRows
private theorem box27135_0_gram10_run0_eq : (box27135_0_gram9_left.bind (run row27135Orientation.signs 1 0xa694)) = box27135_0_gram10_run0 := by decide +kernel

private theorem box27135_0_gram10_run : box27135_0_gram9_left.bind (run row27135Orientation.signs 1 0xa694) = box27135_0_gram10_run0 :=
  box27135_0_gram10_run0_eq

private def box27135_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_0_gram10_run0 0 0 0 9 (-103062562376258) false).map Grid.toRows)
private def box27135_0_gram10_left : Option (Grid 12) := box27135_0_gram10_leftRows.map Grid.ofRows
private theorem box27135_0_gram10_left_eq : splitChild? row27135Orientation.signs box27135_0_gram10_run0 0 0 0 9 (-103062562376258) false = box27135_0_gram10_left := by decide +kernel

private def box27135_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_0_gram10_run0 0 0 0 9 (-103062562376258) true).map Grid.toRows)
private def box27135_0_gram10_right : Option (Grid 12) := box27135_0_gram10_rightRows.map Grid.ofRows
private theorem box27135_0_gram10_right_eq : splitChild? row27135Orientation.signs box27135_0_gram10_run0 0 0 0 9 (-103062562376258) true = box27135_0_gram10_right := by decide +kernel

private def box27135_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_0_gram10_left.bind (run row27135Orientation.signs 21 0x3142324142312190925021404230213052b6429665a4925354903250521052b665a45391509193409140))).map Grid.toRows)
private def box27135_0_gram11_run0 : Option (Grid 12) := box27135_0_gram11_run0Rows.map Grid.ofRows
private theorem box27135_0_gram11_run0_eq : (box27135_0_gram10_left.bind (run row27135Orientation.signs 21 0x3142324142312190925021404230213052b6429665a4925354903250521052b665a45391509193409140)) = box27135_0_gram11_run0 := by decide +kernel

private theorem box27135_0_gram11_run : box27135_0_gram10_left.bind (run row27135Orientation.signs 21 0x3142324142312190925021404230213052b6429665a4925354903250521052b665a45391509193409140) = box27135_0_gram11_run0 :=
  box27135_0_gram11_run0_eq

def box27135_0_gram11 : Tree 12 := .close 21 0x3142324142312190925021404230213052b6429665a4925354903250521052b665a45391509193409140
private theorem box27135_0_gram11_checked : box27135_0_gram11.checkToFrom row27135Orientation.signs (fun _ => false) box27135_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box27135_0_gram11_run (by decide +kernel)

private def box27135_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_0_gram10_right.bind (run row27135Orientation.signs 11 0xa072a2313250a140521052b665a470a4a09450919140))).map Grid.toRows)
private def box27135_0_gram12_run0 : Option (Grid 12) := box27135_0_gram12_run0Rows.map Grid.ofRows
private theorem box27135_0_gram12_run0_eq : (box27135_0_gram10_right.bind (run row27135Orientation.signs 11 0xa072a2313250a140521052b665a470a4a09450919140)) = box27135_0_gram12_run0 := by decide +kernel

private theorem box27135_0_gram12_run : box27135_0_gram10_right.bind (run row27135Orientation.signs 11 0xa072a2313250a140521052b665a470a4a09450919140) = box27135_0_gram12_run0 :=
  box27135_0_gram12_run0_eq

def box27135_0_gram12 : Tree 12 := .close 11 0xa072a2313250a140521052b665a470a4a09450919140
private theorem box27135_0_gram12_checked : box27135_0_gram12.checkToFrom row27135Orientation.signs (fun _ => false) box27135_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box27135_0_gram12_run (by decide +kernel)

def box27135_0_gram10 : Tree 12 := .split 1 0xa694 0 9 (-103062562376258) box27135_0_gram11 box27135_0_gram12
private theorem box27135_0_gram10_checked : box27135_0_gram10.checkToFrom row27135Orientation.signs (fun _ => false) box27135_0_gram9_left = true :=
  Tree.checkToFrom_split_eq box27135_0_gram10_run box27135_0_gram10_left_eq box27135_0_gram10_right_eq box27135_0_gram11_checked box27135_0_gram12_checked

private def box27135_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_0_gram9_right.bind (run row27135Orientation.signs 1 0x6094))).map Grid.toRows)
private def box27135_0_gram13_run0 : Option (Grid 12) := box27135_0_gram13_run0Rows.map Grid.ofRows
private theorem box27135_0_gram13_run0_eq : (box27135_0_gram9_right.bind (run row27135Orientation.signs 1 0x6094)) = box27135_0_gram13_run0 := by decide +kernel

private theorem box27135_0_gram13_run : box27135_0_gram9_right.bind (run row27135Orientation.signs 1 0x6094) = box27135_0_gram13_run0 :=
  box27135_0_gram13_run0_eq

private def box27135_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_0_gram13_run0 0 0 0 9 (-103062562376258) false).map Grid.toRows)
private def box27135_0_gram13_left : Option (Grid 12) := box27135_0_gram13_leftRows.map Grid.ofRows
private theorem box27135_0_gram13_left_eq : splitChild? row27135Orientation.signs box27135_0_gram13_run0 0 0 0 9 (-103062562376258) false = box27135_0_gram13_left := by decide +kernel

private def box27135_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_0_gram13_run0 0 0 0 9 (-103062562376258) true).map Grid.toRows)
private def box27135_0_gram13_right : Option (Grid 12) := box27135_0_gram13_rightRows.map Grid.ofRows
private theorem box27135_0_gram13_right_eq : splitChild? row27135Orientation.signs box27135_0_gram13_run0 0 0 0 9 (-103062562376258) true = box27135_0_gram13_right := by decide +kernel

private def box27135_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_0_gram13_left.bind (run row27135Orientation.signs 15 0x5391509195a35391543195a3a39454a093409310a0946094539193409140))).map Grid.toRows)
private def box27135_0_gram14_run0 : Option (Grid 12) := box27135_0_gram14_run0Rows.map Grid.ofRows
private theorem box27135_0_gram14_run0_eq : (box27135_0_gram13_left.bind (run row27135Orientation.signs 15 0x5391509195a35391543195a3a39454a093409310a0946094539193409140)) = box27135_0_gram14_run0 := by decide +kernel

private theorem box27135_0_gram14_run : box27135_0_gram13_left.bind (run row27135Orientation.signs 15 0x5391509195a35391543195a3a39454a093409310a0946094539193409140) = box27135_0_gram14_run0 :=
  box27135_0_gram14_run0_eq

private def box27135_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_0_gram14_run0 0 0 4 6 (-33421856439688) false).map Grid.toRows)
private def box27135_0_gram14_left : Option (Grid 12) := box27135_0_gram14_leftRows.map Grid.ofRows
private theorem box27135_0_gram14_left_eq : splitChild? row27135Orientation.signs box27135_0_gram14_run0 0 0 4 6 (-33421856439688) false = box27135_0_gram14_left := by decide +kernel

private def box27135_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_0_gram14_run0 0 0 4 6 (-33421856439688) true).map Grid.toRows)
private def box27135_0_gram14_right : Option (Grid 12) := box27135_0_gram14_rightRows.map Grid.ofRows
private theorem box27135_0_gram14_right_eq : splitChild? row27135Orientation.signs box27135_0_gram14_run0 0 0 4 6 (-33421856439688) true = box27135_0_gram14_right := by decide +kernel

private def box27135_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_0_gram14_left.bind (run row27135Orientation.signs 9 0x9062925052b692a665a4a69495a354315210))).map Grid.toRows)
private def box27135_0_gram15_run0 : Option (Grid 12) := box27135_0_gram15_run0Rows.map Grid.ofRows
private theorem box27135_0_gram15_run0_eq : (box27135_0_gram14_left.bind (run row27135Orientation.signs 9 0x9062925052b692a665a4a69495a354315210)) = box27135_0_gram15_run0 := by decide +kernel

private theorem box27135_0_gram15_run : box27135_0_gram14_left.bind (run row27135Orientation.signs 9 0x9062925052b692a665a4a69495a354315210) = box27135_0_gram15_run0 :=
  box27135_0_gram15_run0_eq

def box27135_0_gram15 : Tree 12 := .close 9 0x9062925052b692a665a4a69495a354315210
private theorem box27135_0_gram15_checked : box27135_0_gram15.checkToFrom row27135Orientation.signs (fun _ => false) box27135_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box27135_0_gram15_run (by decide +kernel)

private def box27135_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_0_gram14_right.bind (run row27135Orientation.signs 13 0x9062925052a3a26392533250634052b6a6946394609465405210))).map Grid.toRows)
private def box27135_0_gram16_run0 : Option (Grid 12) := box27135_0_gram16_run0Rows.map Grid.ofRows
private theorem box27135_0_gram16_run0_eq : (box27135_0_gram14_right.bind (run row27135Orientation.signs 13 0x9062925052a3a26392533250634052b6a6946394609465405210)) = box27135_0_gram16_run0 := by decide +kernel

private theorem box27135_0_gram16_run : box27135_0_gram14_right.bind (run row27135Orientation.signs 13 0x9062925052a3a26392533250634052b6a6946394609465405210) = box27135_0_gram16_run0 :=
  box27135_0_gram16_run0_eq

def box27135_0_gram16 : Tree 12 := .close 13 0x9062925052a3a26392533250634052b6a6946394609465405210
private theorem box27135_0_gram16_checked : box27135_0_gram16.checkToFrom row27135Orientation.signs (fun _ => false) box27135_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box27135_0_gram16_run (by decide +kernel)

def box27135_0_gram14 : Tree 12 := .split 15 0x5391509195a35391543195a3a39454a093409310a0946094539193409140 4 6 (-33421856439688) box27135_0_gram15 box27135_0_gram16
private theorem box27135_0_gram14_checked : box27135_0_gram14.checkToFrom row27135Orientation.signs (fun _ => false) box27135_0_gram13_left = true :=
  Tree.checkToFrom_split_eq box27135_0_gram14_run box27135_0_gram14_left_eq box27135_0_gram14_right_eq box27135_0_gram15_checked box27135_0_gram16_checked

private def box27135_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_0_gram13_right.bind (run row27135Orientation.signs 15 0x925352b6654052105091a14095a3534154a070a4a394a094934091409310))).map Grid.toRows)
private def box27135_0_gram17_run0 : Option (Grid 12) := box27135_0_gram17_run0Rows.map Grid.ofRows
private theorem box27135_0_gram17_run0_eq : (box27135_0_gram13_right.bind (run row27135Orientation.signs 15 0x925352b6654052105091a14095a3534154a070a4a394a094934091409310)) = box27135_0_gram17_run0 := by decide +kernel

private theorem box27135_0_gram17_run : box27135_0_gram13_right.bind (run row27135Orientation.signs 15 0x925352b6654052105091a14095a3534154a070a4a394a094934091409310) = box27135_0_gram17_run0 :=
  box27135_0_gram17_run0_eq

private def box27135_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_0_gram17_run0 0 0 4 6 (-33421856439688) false).map Grid.toRows)
private def box27135_0_gram17_left : Option (Grid 12) := box27135_0_gram17_leftRows.map Grid.ofRows
private theorem box27135_0_gram17_left_eq : splitChild? row27135Orientation.signs box27135_0_gram17_run0 0 0 4 6 (-33421856439688) false = box27135_0_gram17_left := by decide +kernel

private def box27135_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_0_gram17_run0 0 0 4 6 (-33421856439688) true).map Grid.toRows)
private def box27135_0_gram17_right : Option (Grid 12) := box27135_0_gram17_rightRows.map Grid.ofRows
private theorem box27135_0_gram17_right_eq : splitChild? row27135Orientation.signs box27135_0_gram17_run0 0 0 4 6 (-33421856439688) true = box27135_0_gram17_right := by decide +kernel

private def box27135_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_0_gram17_left.bind (run row27135Orientation.signs 11 0x90626042423142909250325060a952b6429665a4a694))).map Grid.toRows)
private def box27135_0_gram18_run0 : Option (Grid 12) := box27135_0_gram18_run0Rows.map Grid.ofRows
private theorem box27135_0_gram18_run0_eq : (box27135_0_gram17_left.bind (run row27135Orientation.signs 11 0x90626042423142909250325060a952b6429665a4a694)) = box27135_0_gram18_run0 := by decide +kernel

private theorem box27135_0_gram18_run : box27135_0_gram17_left.bind (run row27135Orientation.signs 11 0x90626042423142909250325060a952b6429665a4a694) = box27135_0_gram18_run0 :=
  box27135_0_gram18_run0_eq

def box27135_0_gram18 : Tree 12 := .close 11 0x90626042423142909250325060a952b6429665a4a694
private theorem box27135_0_gram18_checked : box27135_0_gram18.checkToFrom row27135Orientation.signs (fun _ => false) box27135_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box27135_0_gram18_run (by decide +kernel)

private def box27135_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_0_gram17_right.bind (run row27135Orientation.signs 5 0xa072a231325052b66540))).map Grid.toRows)
private def box27135_0_gram19_run0 : Option (Grid 12) := box27135_0_gram19_run0Rows.map Grid.ofRows
private theorem box27135_0_gram19_run0_eq : (box27135_0_gram17_right.bind (run row27135Orientation.signs 5 0xa072a231325052b66540)) = box27135_0_gram19_run0 := by decide +kernel

private theorem box27135_0_gram19_run : box27135_0_gram17_right.bind (run row27135Orientation.signs 5 0xa072a231325052b66540) = box27135_0_gram19_run0 :=
  box27135_0_gram19_run0_eq

def box27135_0_gram19 : Tree 12 := .close 5 0xa072a231325052b66540
private theorem box27135_0_gram19_checked : box27135_0_gram19.checkToFrom row27135Orientation.signs (fun _ => false) box27135_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box27135_0_gram19_run (by decide +kernel)

def box27135_0_gram17 : Tree 12 := .split 15 0x925352b6654052105091a14095a3534154a070a4a394a094934091409310 4 6 (-33421856439688) box27135_0_gram18 box27135_0_gram19
private theorem box27135_0_gram17_checked : box27135_0_gram17.checkToFrom row27135Orientation.signs (fun _ => false) box27135_0_gram13_right = true :=
  Tree.checkToFrom_split_eq box27135_0_gram17_run box27135_0_gram17_left_eq box27135_0_gram17_right_eq box27135_0_gram18_checked box27135_0_gram19_checked

def box27135_0_gram13 : Tree 12 := .split 1 0x6094 0 9 (-103062562376258) box27135_0_gram14 box27135_0_gram17
private theorem box27135_0_gram13_checked : box27135_0_gram13.checkToFrom row27135Orientation.signs (fun _ => false) box27135_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box27135_0_gram13_run box27135_0_gram13_left_eq box27135_0_gram13_right_eq box27135_0_gram14_checked box27135_0_gram17_checked

def box27135_0_gram9 : Tree 12 := .split 3 0x54a050a4a094 4 6 (-53233834805466) box27135_0_gram10 box27135_0_gram13
private theorem box27135_0_gram9_checked : box27135_0_gram9.checkToFrom row27135Orientation.signs (fun _ => false) box27135_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box27135_0_gram9_run box27135_0_gram9_left_eq box27135_0_gram9_right_eq box27135_0_gram10_checked box27135_0_gram13_checked

def box27135_0_gram3 : Tree 12 := .split 0 0x0 0 9 (-128117960019281) box27135_0_gram4 box27135_0_gram9
private theorem box27135_0_gram3_checked : box27135_0_gram3.checkToFrom row27135Orientation.signs (fun _ => false) box27135_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box27135_0_gram3_run box27135_0_gram3_left_eq box27135_0_gram3_right_eq box27135_0_gram4_checked box27135_0_gram9_checked

def box27135_0_gram1 : Tree 12 := .split 0 0x0 4 6 (-92857791537021) box27135_0_gram2 box27135_0_gram3
private theorem box27135_0_gram1_checked : box27135_0_gram1.checkToFrom row27135Orientation.signs (fun _ => false) box27135_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27135_0_gram1_run box27135_0_gram1_left_eq box27135_0_gram1_right_eq box27135_0_gram2_checked box27135_0_gram3_checked

private def box27135_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_0_gram0_right.bind (run row27135Orientation.signs 32 0x90a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535341504195a05490504195a0549090a5a094a05353415041549090a5a0945041549090a5a0945041549090a5a09490a5a0945041549090a5a0945041549090a5a09450919310))).map Grid.toRows)
private def box27135_0_gram20_run0 : Option (Grid 12) := box27135_0_gram20_run0Rows.map Grid.ofRows
private theorem box27135_0_gram20_run0_eq : (box27135_0_gram0_right.bind (run row27135Orientation.signs 32 0x90a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535341504195a05490504195a0549090a5a094a05353415041549090a5a0945041549090a5a0945041549090a5a09490a5a0945041549090a5a0945041549090a5a09450919310)) = box27135_0_gram20_run0 := by decide +kernel

private def box27135_0_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_0_gram20_run0.bind (run row27135Orientation.signs 23 0x90a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535341504195a0))).map Grid.toRows)
private def box27135_0_gram20_run32 : Option (Grid 12) := box27135_0_gram20_run32Rows.map Grid.ofRows
private theorem box27135_0_gram20_run32_eq : (box27135_0_gram20_run0.bind (run row27135Orientation.signs 23 0x90a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535341504195a0)) = box27135_0_gram20_run32 := by decide +kernel

private theorem box27135_0_gram20_run : box27135_0_gram0_right.bind (run row27135Orientation.signs 55 0x90a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535341504195a05490504195a0549090a5a094a05353415041549090a5a0945041549090a5a0945041549090a5a09490a5a0945041549090a5a0945041549090a5a09450919310) = box27135_0_gram20_run32 :=
  run_from_eq row27135Orientation.signs 32 23 0x90a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535341504195a05490504195a0549090a5a094a05353415041549090a5a0945041549090a5a0945041549090a5a09490a5a0945041549090a5a0945041549090a5a09450919310 box27135_0_gram20_run0_eq (box27135_0_gram20_run32_eq)

private def box27135_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_0_gram20_run32 0 0 4 6 (-92857791537021) false).map Grid.toRows)
private def box27135_0_gram20_left : Option (Grid 12) := box27135_0_gram20_leftRows.map Grid.ofRows
private theorem box27135_0_gram20_left_eq : splitChild? row27135Orientation.signs box27135_0_gram20_run32 0 0 4 6 (-92857791537021) false = box27135_0_gram20_left := by decide +kernel

private def box27135_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_0_gram20_run32 0 0 4 6 (-92857791537021) true).map Grid.toRows)
private def box27135_0_gram20_right : Option (Grid 12) := box27135_0_gram20_rightRows.map Grid.ofRows
private theorem box27135_0_gram20_right_eq : splitChild? row27135Orientation.signs box27135_0_gram20_run32 0 0 4 6 (-92857791537021) true = box27135_0_gram20_right := by decide +kernel

private def box27135_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_0_gram20_left.bind (run row27135Orientation.signs 4 0x3096639460949340))).map Grid.toRows)
private def box27135_0_gram21_run0 : Option (Grid 12) := box27135_0_gram21_run0Rows.map Grid.ofRows
private theorem box27135_0_gram21_run0_eq : (box27135_0_gram20_left.bind (run row27135Orientation.signs 4 0x3096639460949340)) = box27135_0_gram21_run0 := by decide +kernel

private theorem box27135_0_gram21_run : box27135_0_gram20_left.bind (run row27135Orientation.signs 4 0x3096639460949340) = box27135_0_gram21_run0 :=
  box27135_0_gram21_run0_eq

def box27135_0_gram21 : Tree 12 := .close 4 0x3096639460949340
private theorem box27135_0_gram21_checked : box27135_0_gram21.checkToFrom row27135Orientation.signs (fun _ => false) box27135_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box27135_0_gram21_run (by decide +kernel)

private def box27135_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_0_gram20_right.bind (run row27135Orientation.signs 32 0x90a5a394a0946072504195a05490934090a570a4a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340))).map Grid.toRows)
private def box27135_0_gram22_run0 : Option (Grid 12) := box27135_0_gram22_run0Rows.map Grid.ofRows
private theorem box27135_0_gram22_run0_eq : (box27135_0_gram20_right.bind (run row27135Orientation.signs 32 0x90a5a394a0946072504195a05490934090a570a4a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340)) = box27135_0_gram22_run0 := by decide +kernel

private def box27135_0_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_0_gram22_run0.bind (run row27135Orientation.signs 32 0x90a5a394a0946072504195a05490934090a570a4a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a053))).map Grid.toRows)
private def box27135_0_gram22_run32 : Option (Grid 12) := box27135_0_gram22_run32Rows.map Grid.ofRows
private theorem box27135_0_gram22_run32_eq : (box27135_0_gram22_run0.bind (run row27135Orientation.signs 32 0x90a5a394a0946072504195a05490934090a570a4a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a053)) = box27135_0_gram22_run32 := by decide +kernel

private def box27135_0_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_0_gram22_run32.bind (run row27135Orientation.signs 32 0x90a5a394a0946072504195a05490934090a570a4a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0))).map Grid.toRows)
private def box27135_0_gram22_run64 : Option (Grid 12) := box27135_0_gram22_run64Rows.map Grid.ofRows
private theorem box27135_0_gram22_run64_eq : (box27135_0_gram22_run32.bind (run row27135Orientation.signs 32 0x90a5a394a0946072504195a05490934090a570a4a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0)) = box27135_0_gram22_run64 := by decide +kernel

private def box27135_0_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_0_gram22_run64.bind (run row27135Orientation.signs 8 0x90a5a394a0946072504195a054909340))).map Grid.toRows)
private def box27135_0_gram22_run96 : Option (Grid 12) := box27135_0_gram22_run96Rows.map Grid.ofRows
private theorem box27135_0_gram22_run96_eq : (box27135_0_gram22_run64.bind (run row27135Orientation.signs 8 0x90a5a394a0946072504195a054909340)) = box27135_0_gram22_run96 := by decide +kernel

private theorem box27135_0_gram22_run : box27135_0_gram20_right.bind (run row27135Orientation.signs 104 0x90a5a394a0946072504195a05490934090a570a4a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340) = box27135_0_gram22_run96 :=
  run_from_eq row27135Orientation.signs 32 72 0x90a5a394a0946072504195a05490934090a570a4a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340 box27135_0_gram22_run0_eq (run_from_eq row27135Orientation.signs 32 40 0x90a5a394a0946072504195a05490934090a570a4a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a053 box27135_0_gram22_run32_eq (run_from_eq row27135Orientation.signs 32 8 0x90a5a394a0946072504195a05490934090a570a4a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0 box27135_0_gram22_run64_eq (box27135_0_gram22_run96_eq)))

private def box27135_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_0_gram22_run96 0 0 4 6 (-53233834805466) false).map Grid.toRows)
private def box27135_0_gram22_left : Option (Grid 12) := box27135_0_gram22_leftRows.map Grid.ofRows
private theorem box27135_0_gram22_left_eq : splitChild? row27135Orientation.signs box27135_0_gram22_run96 0 0 4 6 (-53233834805466) false = box27135_0_gram22_left := by decide +kernel

private def box27135_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_0_gram22_run96 0 0 4 6 (-53233834805466) true).map Grid.toRows)
private def box27135_0_gram22_right : Option (Grid 12) := box27135_0_gram22_rightRows.map Grid.ofRows
private theorem box27135_0_gram22_right_eq : splitChild? row27135Orientation.signs box27135_0_gram22_run96 0 0 4 6 (-53233834805466) true = box27135_0_gram22_right := by decide +kernel

private def box27135_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_0_gram22_left.bind (run row27135Orientation.signs 8 0xa072a2313250a140521052b665a4a694))).map Grid.toRows)
private def box27135_0_gram23_run0 : Option (Grid 12) := box27135_0_gram23_run0Rows.map Grid.ofRows
private theorem box27135_0_gram23_run0_eq : (box27135_0_gram22_left.bind (run row27135Orientation.signs 8 0xa072a2313250a140521052b665a4a694)) = box27135_0_gram23_run0 := by decide +kernel

private theorem box27135_0_gram23_run : box27135_0_gram22_left.bind (run row27135Orientation.signs 8 0xa072a2313250a140521052b665a4a694) = box27135_0_gram23_run0 :=
  box27135_0_gram23_run0_eq

def box27135_0_gram23 : Tree 12 := .close 8 0xa072a2313250a140521052b665a4a694
private theorem box27135_0_gram23_checked : box27135_0_gram23.checkToFrom row27135Orientation.signs (fun _ => false) box27135_0_gram22_left = true :=
  Tree.checkToFrom_close_eq box27135_0_gram23_run (by decide +kernel)

private def box27135_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_0_gram22_right.bind (run row27135Orientation.signs 15 0xa940a072a2313250a140521052b6a394a094a05353415041549065409340))).map Grid.toRows)
private def box27135_0_gram24_run0 : Option (Grid 12) := box27135_0_gram24_run0Rows.map Grid.ofRows
private theorem box27135_0_gram24_run0_eq : (box27135_0_gram22_right.bind (run row27135Orientation.signs 15 0xa940a072a2313250a140521052b6a394a094a05353415041549065409340)) = box27135_0_gram24_run0 := by decide +kernel

private theorem box27135_0_gram24_run : box27135_0_gram22_right.bind (run row27135Orientation.signs 15 0xa940a072a2313250a140521052b6a394a094a05353415041549065409340) = box27135_0_gram24_run0 :=
  box27135_0_gram24_run0_eq

def box27135_0_gram24 : Tree 12 := .close 15 0xa940a072a2313250a140521052b6a394a094a05353415041549065409340
private theorem box27135_0_gram24_checked : box27135_0_gram24.checkToFrom row27135Orientation.signs (fun _ => false) box27135_0_gram22_right = true :=
  Tree.checkToFrom_close_eq box27135_0_gram24_run (by decide +kernel)

def box27135_0_gram22 : Tree 12 := .split 104 0x90a5a394a0946072504195a05490934090a570a4a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340 4 6 (-53233834805466) box27135_0_gram23 box27135_0_gram24
private theorem box27135_0_gram22_checked : box27135_0_gram22.checkToFrom row27135Orientation.signs (fun _ => false) box27135_0_gram20_right = true :=
  Tree.checkToFrom_split_eq box27135_0_gram22_run box27135_0_gram22_left_eq box27135_0_gram22_right_eq box27135_0_gram23_checked box27135_0_gram24_checked

def box27135_0_gram20 : Tree 12 := .split 55 0x90a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094a0535341504195a05490504195a0549090a5a094a05353415041549090a5a0945041549090a5a0945041549090a5a09490a5a0945041549090a5a0945041549090a5a09450919310 4 6 (-92857791537021) box27135_0_gram21 box27135_0_gram22
private theorem box27135_0_gram20_checked : box27135_0_gram20.checkToFrom row27135Orientation.signs (fun _ => false) box27135_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27135_0_gram20_run box27135_0_gram20_left_eq box27135_0_gram20_right_eq box27135_0_gram21_checked box27135_0_gram22_checked

def box27135_0_gram0 : Tree 12 := .split 11 0x21303210213032102130321064a9a043904121303210 0 9 (-78007164733235) box27135_0_gram1 box27135_0_gram20
private theorem box27135_0_gram0_checked : box27135_0_gram0.checkToFrom row27135Orientation.signs (fun _ => false) box27135_0_start = true :=
  Tree.checkToFrom_split_eq box27135_0_gram0_run box27135_0_gram0_left_eq box27135_0_gram0_right_eq box27135_0_gram1_checked box27135_0_gram20_checked

def box27135_0 : CoherenceTree 12 := .box box27135_0_gram0

theorem box27135_0_checked : box27135_0.withAngles row27135Pattern row27135Orientation.signs row27135Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27135Pattern) (s := row27135Orientation.signs) (cuts := row27135Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27135_0_gram0)
    box27135_0_start_eq box27135_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27135 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27135_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27135Pattern row27135Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27135_8_start : Option (Grid 12) := box27135_8_startRows.map Grid.ofRows
private theorem box27135_8_start_eq : (some (angleStart row27135Pattern row27135Cuts (206743370393976, 207112806300908))) = box27135_8_start := by decide +kernel

private def box27135_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_start.bind (run row27135Orientation.signs 11 0x21303210213032102130321064a9a043904121303210))).map Grid.toRows)
private def box27135_8_gram0_run0 : Option (Grid 12) := box27135_8_gram0_run0Rows.map Grid.ofRows
private theorem box27135_8_gram0_run0_eq : (box27135_8_start.bind (run row27135Orientation.signs 11 0x21303210213032102130321064a9a043904121303210)) = box27135_8_gram0_run0 := by decide +kernel

private theorem box27135_8_gram0_run : box27135_8_start.bind (run row27135Orientation.signs 11 0x21303210213032102130321064a9a043904121303210) = box27135_8_gram0_run0 :=
  box27135_8_gram0_run0_eq

private def box27135_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram0_run0 0 0 0 9 (-68644783127123) false).map Grid.toRows)
private def box27135_8_gram0_left : Option (Grid 12) := box27135_8_gram0_leftRows.map Grid.ofRows
private theorem box27135_8_gram0_left_eq : splitChild? row27135Orientation.signs box27135_8_gram0_run0 0 0 0 9 (-68644783127123) false = box27135_8_gram0_left := by decide +kernel

private def box27135_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram0_run0 0 0 0 9 (-68644783127123) true).map Grid.toRows)
private def box27135_8_gram0_right : Option (Grid 12) := box27135_8_gram0_rightRows.map Grid.ofRows
private theorem box27135_8_gram0_right_eq : splitChild? row27135Orientation.signs box27135_8_gram0_run0 0 0 0 9 (-68644783127123) true = box27135_8_gram0_right := by decide +kernel

private theorem box27135_8_gram1_run : box27135_8_gram0_left.bind (run row27135Orientation.signs 0 0x0) = box27135_8_gram0_left :=
  run_from_zero row27135Orientation.signs 0 box27135_8_gram0_left

private def box27135_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram0_left 0 0 4 6 (-99142224510929) false).map Grid.toRows)
private def box27135_8_gram1_left : Option (Grid 12) := box27135_8_gram1_leftRows.map Grid.ofRows
private theorem box27135_8_gram1_left_eq : splitChild? row27135Orientation.signs box27135_8_gram0_left 0 0 4 6 (-99142224510929) false = box27135_8_gram1_left := by decide +kernel

private def box27135_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram0_left 0 0 4 6 (-99142224510929) true).map Grid.toRows)
private def box27135_8_gram1_right : Option (Grid 12) := box27135_8_gram1_rightRows.map Grid.ofRows
private theorem box27135_8_gram1_right_eq : splitChild? row27135Orientation.signs box27135_8_gram0_left 0 0 4 6 (-99142224510929) true = box27135_8_gram1_right := by decide +kernel

private def box27135_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram1_left.bind (run row27135Orientation.signs 10 0x43213240214042a6429664a992a6a69464a9a694))).map Grid.toRows)
private def box27135_8_gram2_run0 : Option (Grid 12) := box27135_8_gram2_run0Rows.map Grid.ofRows
private theorem box27135_8_gram2_run0_eq : (box27135_8_gram1_left.bind (run row27135Orientation.signs 10 0x43213240214042a6429664a992a6a69464a9a694)) = box27135_8_gram2_run0 := by decide +kernel

private theorem box27135_8_gram2_run : box27135_8_gram1_left.bind (run row27135Orientation.signs 10 0x43213240214042a6429664a992a6a69464a9a694) = box27135_8_gram2_run0 :=
  box27135_8_gram2_run0_eq

def box27135_8_gram2 : Tree 12 := .close 10 0x43213240214042a6429664a992a6a69464a9a694
private theorem box27135_8_gram2_checked : box27135_8_gram2.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box27135_8_gram2_run (by decide +kernel)

private theorem box27135_8_gram3_run : box27135_8_gram1_right.bind (run row27135Orientation.signs 0 0x0) = box27135_8_gram1_right :=
  run_from_zero row27135Orientation.signs 0 box27135_8_gram1_right

private def box27135_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram1_right 0 0 0 9 (-118135292120189) false).map Grid.toRows)
private def box27135_8_gram3_left : Option (Grid 12) := box27135_8_gram3_leftRows.map Grid.ofRows
private theorem box27135_8_gram3_left_eq : splitChild? row27135Orientation.signs box27135_8_gram1_right 0 0 0 9 (-118135292120189) false = box27135_8_gram3_left := by decide +kernel

private def box27135_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram1_right 0 0 0 9 (-118135292120189) true).map Grid.toRows)
private def box27135_8_gram3_right : Option (Grid 12) := box27135_8_gram3_rightRows.map Grid.ofRows
private theorem box27135_8_gram3_right_eq : splitChild? row27135Orientation.signs box27135_8_gram1_right 0 0 0 9 (-118135292120189) true = box27135_8_gram3_right := by decide +kernel

private def box27135_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram3_left.bind (run row27135Orientation.signs 1 0x6094))).map Grid.toRows)
private def box27135_8_gram4_run0 : Option (Grid 12) := box27135_8_gram4_run0Rows.map Grid.ofRows
private theorem box27135_8_gram4_run0_eq : (box27135_8_gram3_left.bind (run row27135Orientation.signs 1 0x6094)) = box27135_8_gram4_run0 := by decide +kernel

private theorem box27135_8_gram4_run : box27135_8_gram3_left.bind (run row27135Orientation.signs 1 0x6094) = box27135_8_gram4_run0 :=
  box27135_8_gram4_run0_eq

private def box27135_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram4_run0 0 0 4 6 (-60686629454511) false).map Grid.toRows)
private def box27135_8_gram4_left : Option (Grid 12) := box27135_8_gram4_leftRows.map Grid.ofRows
private theorem box27135_8_gram4_left_eq : splitChild? row27135Orientation.signs box27135_8_gram4_run0 0 0 4 6 (-60686629454511) false = box27135_8_gram4_left := by decide +kernel

private def box27135_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram4_run0 0 0 4 6 (-60686629454511) true).map Grid.toRows)
private def box27135_8_gram4_right : Option (Grid 12) := box27135_8_gram4_rightRows.map Grid.ofRows
private theorem box27135_8_gram4_right_eq : splitChild? row27135Orientation.signs box27135_8_gram4_run0 0 0 4 6 (-60686629454511) true = box27135_8_gram4_right := by decide +kernel

private theorem box27135_8_gram5_run : box27135_8_gram4_left.bind (run row27135Orientation.signs 0 0x0) = box27135_8_gram4_left :=
  run_from_zero row27135Orientation.signs 0 box27135_8_gram4_left

private def box27135_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram4_left 0 0 4 6 (-79914426982720) false).map Grid.toRows)
private def box27135_8_gram5_left : Option (Grid 12) := box27135_8_gram5_leftRows.map Grid.ofRows
private theorem box27135_8_gram5_left_eq : splitChild? row27135Orientation.signs box27135_8_gram4_left 0 0 4 6 (-79914426982720) false = box27135_8_gram5_left := by decide +kernel

private def box27135_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram4_left 0 0 4 6 (-79914426982720) true).map Grid.toRows)
private def box27135_8_gram5_right : Option (Grid 12) := box27135_8_gram5_rightRows.map Grid.ofRows
private theorem box27135_8_gram5_right_eq : splitChild? row27135Orientation.signs box27135_8_gram4_left 0 0 4 6 (-79914426982720) true = box27135_8_gram5_right := by decide +kernel

private def box27135_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram5_left.bind (run row27135Orientation.signs 3 0x906292a6a694))).map Grid.toRows)
private def box27135_8_gram6_run0 : Option (Grid 12) := box27135_8_gram6_run0Rows.map Grid.ofRows
private theorem box27135_8_gram6_run0_eq : (box27135_8_gram5_left.bind (run row27135Orientation.signs 3 0x906292a6a694)) = box27135_8_gram6_run0 := by decide +kernel

private theorem box27135_8_gram6_run : box27135_8_gram5_left.bind (run row27135Orientation.signs 3 0x906292a6a694) = box27135_8_gram6_run0 :=
  box27135_8_gram6_run0_eq

def box27135_8_gram6 : Tree 12 := .close 3 0x906292a6a694
private theorem box27135_8_gram6_checked : box27135_8_gram6.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box27135_8_gram6_run (by decide +kernel)

private def box27135_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram5_right.bind (run row27135Orientation.signs 4 0x906292a6a6946094))).map Grid.toRows)
private def box27135_8_gram7_run0 : Option (Grid 12) := box27135_8_gram7_run0Rows.map Grid.ofRows
private theorem box27135_8_gram7_run0_eq : (box27135_8_gram5_right.bind (run row27135Orientation.signs 4 0x906292a6a6946094)) = box27135_8_gram7_run0 := by decide +kernel

private theorem box27135_8_gram7_run : box27135_8_gram5_right.bind (run row27135Orientation.signs 4 0x906292a6a6946094) = box27135_8_gram7_run0 :=
  box27135_8_gram7_run0_eq

def box27135_8_gram7 : Tree 12 := .close 4 0x906292a6a6946094
private theorem box27135_8_gram7_checked : box27135_8_gram7.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box27135_8_gram7_run (by decide +kernel)

def box27135_8_gram5 : Tree 12 := .split 0 0x0 4 6 (-79914426982720) box27135_8_gram6 box27135_8_gram7
private theorem box27135_8_gram5_checked : box27135_8_gram5.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box27135_8_gram5_run box27135_8_gram5_left_eq box27135_8_gram5_right_eq box27135_8_gram6_checked box27135_8_gram7_checked

private def box27135_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram4_right.bind (run row27135Orientation.signs 2 0x61946094))).map Grid.toRows)
private def box27135_8_gram8_run0 : Option (Grid 12) := box27135_8_gram8_run0Rows.map Grid.ofRows
private theorem box27135_8_gram8_run0_eq : (box27135_8_gram4_right.bind (run row27135Orientation.signs 2 0x61946094)) = box27135_8_gram8_run0 := by decide +kernel

private theorem box27135_8_gram8_run : box27135_8_gram4_right.bind (run row27135Orientation.signs 2 0x61946094) = box27135_8_gram8_run0 :=
  box27135_8_gram8_run0_eq

private def box27135_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram8_run0 0 0 0 9 (-142880546616722) false).map Grid.toRows)
private def box27135_8_gram8_left : Option (Grid 12) := box27135_8_gram8_leftRows.map Grid.ofRows
private theorem box27135_8_gram8_left_eq : splitChild? row27135Orientation.signs box27135_8_gram8_run0 0 0 0 9 (-142880546616722) false = box27135_8_gram8_left := by decide +kernel

private def box27135_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram8_run0 0 0 0 9 (-142880546616722) true).map Grid.toRows)
private def box27135_8_gram8_right : Option (Grid 12) := box27135_8_gram8_rightRows.map Grid.ofRows
private theorem box27135_8_gram8_right_eq : splitChild? row27135Orientation.signs box27135_8_gram8_run0 0 0 0 9 (-142880546616722) true = box27135_8_gram8_right := by decide +kernel

private def box27135_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram8_left.bind (run row27135Orientation.signs 1 0x9140))).map Grid.toRows)
private def box27135_8_gram9_run0 : Option (Grid 12) := box27135_8_gram9_run0Rows.map Grid.ofRows
private theorem box27135_8_gram9_run0_eq : (box27135_8_gram8_left.bind (run row27135Orientation.signs 1 0x9140)) = box27135_8_gram9_run0 := by decide +kernel

private theorem box27135_8_gram9_run : box27135_8_gram8_left.bind (run row27135Orientation.signs 1 0x9140) = box27135_8_gram9_run0 :=
  box27135_8_gram9_run0_eq

def box27135_8_gram9 : Tree 12 := .close 1 0x9140
private theorem box27135_8_gram9_checked : box27135_8_gram9.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box27135_8_gram9_run (by decide +kernel)

private def box27135_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram8_right.bind (run row27135Orientation.signs 5 0x639495a3a19353919340))).map Grid.toRows)
private def box27135_8_gram10_run0 : Option (Grid 12) := box27135_8_gram10_run0Rows.map Grid.ofRows
private theorem box27135_8_gram10_run0_eq : (box27135_8_gram8_right.bind (run row27135Orientation.signs 5 0x639495a3a19353919340)) = box27135_8_gram10_run0 := by decide +kernel

private theorem box27135_8_gram10_run : box27135_8_gram8_right.bind (run row27135Orientation.signs 5 0x639495a3a19353919340) = box27135_8_gram10_run0 :=
  box27135_8_gram10_run0_eq

private def box27135_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram10_run0 0 0 4 6 (-41458831926302) false).map Grid.toRows)
private def box27135_8_gram10_left : Option (Grid 12) := box27135_8_gram10_leftRows.map Grid.ofRows
private theorem box27135_8_gram10_left_eq : splitChild? row27135Orientation.signs box27135_8_gram10_run0 0 0 4 6 (-41458831926302) false = box27135_8_gram10_left := by decide +kernel

private def box27135_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram10_run0 0 0 4 6 (-41458831926302) true).map Grid.toRows)
private def box27135_8_gram10_right : Option (Grid 12) := box27135_8_gram10_rightRows.map Grid.ofRows
private theorem box27135_8_gram10_right_eq : splitChild? row27135Orientation.signs box27135_8_gram10_run0 0 0 4 6 (-41458831926302) true = box27135_8_gram10_right := by decide +kernel

private def box27135_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram10_left.bind (run row27135Orientation.signs 32 0x604242313250213052b642a6429632966394a26392535391509152619340321091a461a495a365a3a19390625391216052b692a691a461a4639495a350a3a193a26353919340a1403210a094a364a0646593906221606340631092a661a4a694))).map Grid.toRows)
private def box27135_8_gram11_run0 : Option (Grid 12) := box27135_8_gram11_run0Rows.map Grid.ofRows
private theorem box27135_8_gram11_run0_eq : (box27135_8_gram10_left.bind (run row27135Orientation.signs 32 0x604242313250213052b642a6429632966394a26392535391509152619340321091a461a495a365a3a19390625391216052b692a691a461a4639495a350a3a193a26353919340a1403210a094a364a0646593906221606340631092a661a4a694)) = box27135_8_gram11_run0 := by decide +kernel

private def box27135_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram11_run0.bind (run row27135Orientation.signs 16 0x604242313250213052b642a6429632966394a263925353915091526193403210))).map Grid.toRows)
private def box27135_8_gram11_run32 : Option (Grid 12) := box27135_8_gram11_run32Rows.map Grid.ofRows
private theorem box27135_8_gram11_run32_eq : (box27135_8_gram11_run0.bind (run row27135Orientation.signs 16 0x604242313250213052b642a6429632966394a263925353915091526193403210)) = box27135_8_gram11_run32 := by decide +kernel

private theorem box27135_8_gram11_run : box27135_8_gram10_left.bind (run row27135Orientation.signs 48 0x604242313250213052b642a6429632966394a26392535391509152619340321091a461a495a365a3a19390625391216052b692a691a461a4639495a350a3a193a26353919340a1403210a094a364a0646593906221606340631092a661a4a694) = box27135_8_gram11_run32 :=
  run_from_eq row27135Orientation.signs 32 16 0x604242313250213052b642a6429632966394a26392535391509152619340321091a461a495a365a3a19390625391216052b692a691a461a4639495a350a3a193a26353919340a1403210a094a364a0646593906221606340631092a661a4a694 box27135_8_gram11_run0_eq (box27135_8_gram11_run32_eq)

def box27135_8_gram11 : Tree 12 := .close 48 0x604242313250213052b642a6429632966394a26392535391509152619340321091a461a495a365a3a19390625391216052b692a691a461a4639495a350a3a193a26353919340a1403210a094a364a0646593906221606340631092a661a4a694
private theorem box27135_8_gram11_checked : box27135_8_gram11.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box27135_8_gram11_run (by decide +kernel)

private def box27135_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram10_right.bind (run row27135Orientation.signs 7 0x209692312160614061a4a6946094))).map Grid.toRows)
private def box27135_8_gram12_run0 : Option (Grid 12) := box27135_8_gram12_run0Rows.map Grid.ofRows
private theorem box27135_8_gram12_run0_eq : (box27135_8_gram10_right.bind (run row27135Orientation.signs 7 0x209692312160614061a4a6946094)) = box27135_8_gram12_run0 := by decide +kernel

private theorem box27135_8_gram12_run : box27135_8_gram10_right.bind (run row27135Orientation.signs 7 0x209692312160614061a4a6946094) = box27135_8_gram12_run0 :=
  box27135_8_gram12_run0_eq

def box27135_8_gram12 : Tree 12 := .close 7 0x209692312160614061a4a6946094
private theorem box27135_8_gram12_checked : box27135_8_gram12.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box27135_8_gram12_run (by decide +kernel)

def box27135_8_gram10 : Tree 12 := .split 5 0x639495a3a19353919340 4 6 (-41458831926302) box27135_8_gram11 box27135_8_gram12
private theorem box27135_8_gram10_checked : box27135_8_gram10.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box27135_8_gram10_run box27135_8_gram10_left_eq box27135_8_gram10_right_eq box27135_8_gram11_checked box27135_8_gram12_checked

def box27135_8_gram8 : Tree 12 := .split 2 0x61946094 0 9 (-142880546616722) box27135_8_gram9 box27135_8_gram10
private theorem box27135_8_gram8_checked : box27135_8_gram8.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box27135_8_gram8_run box27135_8_gram8_left_eq box27135_8_gram8_right_eq box27135_8_gram9_checked box27135_8_gram10_checked

def box27135_8_gram4 : Tree 12 := .split 1 0x6094 4 6 (-60686629454511) box27135_8_gram5 box27135_8_gram8
private theorem box27135_8_gram4_checked : box27135_8_gram4.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box27135_8_gram4_run box27135_8_gram4_left_eq box27135_8_gram4_right_eq box27135_8_gram5_checked box27135_8_gram8_checked

private def box27135_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram3_right.bind (run row27135Orientation.signs 5 0x504154a0a09450435491))).map Grid.toRows)
private def box27135_8_gram13_run0 : Option (Grid 12) := box27135_8_gram13_run0Rows.map Grid.ofRows
private theorem box27135_8_gram13_run0_eq : (box27135_8_gram3_right.bind (run row27135Orientation.signs 5 0x504154a0a09450435491)) = box27135_8_gram13_run0 := by decide +kernel

private theorem box27135_8_gram13_run : box27135_8_gram3_right.bind (run row27135Orientation.signs 5 0x504154a0a09450435491) = box27135_8_gram13_run0 :=
  box27135_8_gram13_run0_eq

private def box27135_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram13_run0 0 0 4 6 (-60686629454511) false).map Grid.toRows)
private def box27135_8_gram13_left : Option (Grid 12) := box27135_8_gram13_leftRows.map Grid.ofRows
private theorem box27135_8_gram13_left_eq : splitChild? row27135Orientation.signs box27135_8_gram13_run0 0 0 4 6 (-60686629454511) false = box27135_8_gram13_left := by decide +kernel

private def box27135_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram13_run0 0 0 4 6 (-60686629454511) true).map Grid.toRows)
private def box27135_8_gram13_right : Option (Grid 12) := box27135_8_gram13_rightRows.map Grid.ofRows
private theorem box27135_8_gram13_right_eq : splitChild? row27135Orientation.signs box27135_8_gram13_run0 0 0 4 6 (-60686629454511) true = box27135_8_gram13_right := by decide +kernel

private def box27135_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram13_left.bind (run row27135Orientation.signs 2 0x92a6a694))).map Grid.toRows)
private def box27135_8_gram14_run0 : Option (Grid 12) := box27135_8_gram14_run0Rows.map Grid.ofRows
private theorem box27135_8_gram14_run0_eq : (box27135_8_gram13_left.bind (run row27135Orientation.signs 2 0x92a6a694)) = box27135_8_gram14_run0 := by decide +kernel

private theorem box27135_8_gram14_run : box27135_8_gram13_left.bind (run row27135Orientation.signs 2 0x92a6a694) = box27135_8_gram14_run0 :=
  box27135_8_gram14_run0_eq

private def box27135_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram14_run0 0 0 0 9 (-93390037623656) false).map Grid.toRows)
private def box27135_8_gram14_left : Option (Grid 12) := box27135_8_gram14_leftRows.map Grid.ofRows
private theorem box27135_8_gram14_left_eq : splitChild? row27135Orientation.signs box27135_8_gram14_run0 0 0 0 9 (-93390037623656) false = box27135_8_gram14_left := by decide +kernel

private def box27135_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram14_run0 0 0 0 9 (-93390037623656) true).map Grid.toRows)
private def box27135_8_gram14_right : Option (Grid 12) := box27135_8_gram14_rightRows.map Grid.ofRows
private theorem box27135_8_gram14_right_eq : splitChild? row27135Orientation.signs box27135_8_gram14_run0 0 0 0 9 (-93390037623656) true = box27135_8_gram14_right := by decide +kernel

private def box27135_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram14_left.bind (run row27135Orientation.signs 5 0x639493409310a0949140))).map Grid.toRows)
private def box27135_8_gram15_run0 : Option (Grid 12) := box27135_8_gram15_run0Rows.map Grid.ofRows
private theorem box27135_8_gram15_run0_eq : (box27135_8_gram14_left.bind (run row27135Orientation.signs 5 0x639493409310a0949140)) = box27135_8_gram15_run0 := by decide +kernel

private theorem box27135_8_gram15_run : box27135_8_gram14_left.bind (run row27135Orientation.signs 5 0x639493409310a0949140) = box27135_8_gram15_run0 :=
  box27135_8_gram15_run0_eq

private def box27135_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram15_run0 0 0 4 6 (-79914426982720) false).map Grid.toRows)
private def box27135_8_gram15_left : Option (Grid 12) := box27135_8_gram15_leftRows.map Grid.ofRows
private theorem box27135_8_gram15_left_eq : splitChild? row27135Orientation.signs box27135_8_gram15_run0 0 0 4 6 (-79914426982720) false = box27135_8_gram15_left := by decide +kernel

private def box27135_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram15_run0 0 0 4 6 (-79914426982720) true).map Grid.toRows)
private def box27135_8_gram15_right : Option (Grid 12) := box27135_8_gram15_rightRows.map Grid.ofRows
private theorem box27135_8_gram15_right_eq : splitChild? row27135Orientation.signs box27135_8_gram15_run0 0 0 4 6 (-79914426982720) true = box27135_8_gram15_right := by decide +kernel

private def box27135_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram15_left.bind (run row27135Orientation.signs 10 0x97627640972070a997a692a676a4a69460946043))).map Grid.toRows)
private def box27135_8_gram16_run0 : Option (Grid 12) := box27135_8_gram16_run0Rows.map Grid.ofRows
private theorem box27135_8_gram16_run0_eq : (box27135_8_gram15_left.bind (run row27135Orientation.signs 10 0x97627640972070a997a692a676a4a69460946043)) = box27135_8_gram16_run0 := by decide +kernel

private theorem box27135_8_gram16_run : box27135_8_gram15_left.bind (run row27135Orientation.signs 10 0x97627640972070a997a692a676a4a69460946043) = box27135_8_gram16_run0 :=
  box27135_8_gram16_run0_eq

def box27135_8_gram16 : Tree 12 := .close 10 0x97627640972070a997a692a676a4a69460946043
private theorem box27135_8_gram16_checked : box27135_8_gram16.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box27135_8_gram16_run (by decide +kernel)

private def box27135_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram15_right.bind (run row27135Orientation.signs 5 0x906292a6a69460946043))).map Grid.toRows)
private def box27135_8_gram17_run0 : Option (Grid 12) := box27135_8_gram17_run0Rows.map Grid.ofRows
private theorem box27135_8_gram17_run0_eq : (box27135_8_gram15_right.bind (run row27135Orientation.signs 5 0x906292a6a69460946043)) = box27135_8_gram17_run0 := by decide +kernel

private theorem box27135_8_gram17_run : box27135_8_gram15_right.bind (run row27135Orientation.signs 5 0x906292a6a69460946043) = box27135_8_gram17_run0 :=
  box27135_8_gram17_run0_eq

def box27135_8_gram17 : Tree 12 := .close 5 0x906292a6a69460946043
private theorem box27135_8_gram17_checked : box27135_8_gram17.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box27135_8_gram17_run (by decide +kernel)

def box27135_8_gram15 : Tree 12 := .split 5 0x639493409310a0949140 4 6 (-79914426982720) box27135_8_gram16 box27135_8_gram17
private theorem box27135_8_gram15_checked : box27135_8_gram15.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box27135_8_gram15_run box27135_8_gram15_left_eq box27135_8_gram15_right_eq box27135_8_gram16_checked box27135_8_gram17_checked

private def box27135_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram14_right.bind (run row27135Orientation.signs 18 0x704242312140213042a64296a23192503250a140521052b665a470a4a094509154909140))).map Grid.toRows)
private def box27135_8_gram18_run0 : Option (Grid 12) := box27135_8_gram18_run0Rows.map Grid.ofRows
private theorem box27135_8_gram18_run0_eq : (box27135_8_gram14_right.bind (run row27135Orientation.signs 18 0x704242312140213042a64296a23192503250a140521052b665a470a4a094509154909140)) = box27135_8_gram18_run0 := by decide +kernel

private theorem box27135_8_gram18_run : box27135_8_gram14_right.bind (run row27135Orientation.signs 18 0x704242312140213042a64296a23192503250a140521052b665a470a4a094509154909140) = box27135_8_gram18_run0 :=
  box27135_8_gram18_run0_eq

def box27135_8_gram18 : Tree 12 := .close 18 0x704242312140213042a64296a23192503250a140521052b665a470a4a094509154909140
private theorem box27135_8_gram18_checked : box27135_8_gram18.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box27135_8_gram18_run (by decide +kernel)

def box27135_8_gram14 : Tree 12 := .split 2 0x92a6a694 0 9 (-93390037623656) box27135_8_gram15 box27135_8_gram18
private theorem box27135_8_gram14_checked : box27135_8_gram14.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box27135_8_gram14_run box27135_8_gram14_left_eq box27135_8_gram14_right_eq box27135_8_gram15_checked box27135_8_gram18_checked

private theorem box27135_8_gram19_run : box27135_8_gram13_right.bind (run row27135Orientation.signs 0 0x0) = box27135_8_gram13_right :=
  run_from_zero row27135Orientation.signs 0 box27135_8_gram13_right

private def box27135_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram13_right 0 0 0 9 (-93390037623656) false).map Grid.toRows)
private def box27135_8_gram19_left : Option (Grid 12) := box27135_8_gram19_leftRows.map Grid.ofRows
private theorem box27135_8_gram19_left_eq : splitChild? row27135Orientation.signs box27135_8_gram13_right 0 0 0 9 (-93390037623656) false = box27135_8_gram19_left := by decide +kernel

private def box27135_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram13_right 0 0 0 9 (-93390037623656) true).map Grid.toRows)
private def box27135_8_gram19_right : Option (Grid 12) := box27135_8_gram19_rightRows.map Grid.ofRows
private theorem box27135_8_gram19_right_eq : splitChild? row27135Orientation.signs box27135_8_gram13_right 0 0 0 9 (-93390037623656) true = box27135_8_gram19_right := by decide +kernel

private def box27135_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram19_left.bind (run row27135Orientation.signs 8 0xa3949340931052105391509193409140))).map Grid.toRows)
private def box27135_8_gram20_run0 : Option (Grid 12) := box27135_8_gram20_run0Rows.map Grid.ofRows
private theorem box27135_8_gram20_run0_eq : (box27135_8_gram19_left.bind (run row27135Orientation.signs 8 0xa3949340931052105391509193409140)) = box27135_8_gram20_run0 := by decide +kernel

private theorem box27135_8_gram20_run : box27135_8_gram19_left.bind (run row27135Orientation.signs 8 0xa3949340931052105391509193409140) = box27135_8_gram20_run0 :=
  box27135_8_gram20_run0_eq

private def box27135_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram20_run0 0 0 4 6 (-41458831926302) false).map Grid.toRows)
private def box27135_8_gram20_left : Option (Grid 12) := box27135_8_gram20_leftRows.map Grid.ofRows
private theorem box27135_8_gram20_left_eq : splitChild? row27135Orientation.signs box27135_8_gram20_run0 0 0 4 6 (-41458831926302) false = box27135_8_gram20_left := by decide +kernel

private def box27135_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram20_run0 0 0 4 6 (-41458831926302) true).map Grid.toRows)
private def box27135_8_gram20_right : Option (Grid 12) := box27135_8_gram20_rightRows.map Grid.ofRows
private theorem box27135_8_gram20_right_eq : splitChild? row27135Orientation.signs box27135_8_gram20_run0 0 0 4 6 (-41458831926302) true = box27135_8_gram20_right := by decide +kernel

private def box27135_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram20_left.bind (run row27135Orientation.signs 21 0x432121404230213032102143429192503250521042969250213052b665a3325052b692a665a4a6946394))).map Grid.toRows)
private def box27135_8_gram21_run0 : Option (Grid 12) := box27135_8_gram21_run0Rows.map Grid.ofRows
private theorem box27135_8_gram21_run0_eq : (box27135_8_gram20_left.bind (run row27135Orientation.signs 21 0x432121404230213032102143429192503250521042969250213052b665a3325052b692a665a4a6946394)) = box27135_8_gram21_run0 := by decide +kernel

private theorem box27135_8_gram21_run : box27135_8_gram20_left.bind (run row27135Orientation.signs 21 0x432121404230213032102143429192503250521042969250213052b665a3325052b692a665a4a6946394) = box27135_8_gram21_run0 :=
  box27135_8_gram21_run0_eq

def box27135_8_gram21 : Tree 12 := .close 21 0x432121404230213032102143429192503250521042969250213052b665a3325052b692a665a4a6946394
private theorem box27135_8_gram21_checked : box27135_8_gram21.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box27135_8_gram21_run (by decide +kernel)

private def box27135_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram20_right.bind (run row27135Orientation.signs 5 0x52b670626540a6946094))).map Grid.toRows)
private def box27135_8_gram22_run0 : Option (Grid 12) := box27135_8_gram22_run0Rows.map Grid.ofRows
private theorem box27135_8_gram22_run0_eq : (box27135_8_gram20_right.bind (run row27135Orientation.signs 5 0x52b670626540a6946094)) = box27135_8_gram22_run0 := by decide +kernel

private theorem box27135_8_gram22_run : box27135_8_gram20_right.bind (run row27135Orientation.signs 5 0x52b670626540a6946094) = box27135_8_gram22_run0 :=
  box27135_8_gram22_run0_eq

private def box27135_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram22_run0 0 0 0 9 (-105762664871923) false).map Grid.toRows)
private def box27135_8_gram22_left : Option (Grid 12) := box27135_8_gram22_leftRows.map Grid.ofRows
private theorem box27135_8_gram22_left_eq : splitChild? row27135Orientation.signs box27135_8_gram22_run0 0 0 0 9 (-105762664871923) false = box27135_8_gram22_left := by decide +kernel

private def box27135_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram22_run0 0 0 0 9 (-105762664871923) true).map Grid.toRows)
private def box27135_8_gram22_right : Option (Grid 12) := box27135_8_gram22_rightRows.map Grid.ofRows
private theorem box27135_8_gram22_right_eq : splitChild? row27135Orientation.signs box27135_8_gram22_run0 0 0 0 9 (-105762664871923) true = box27135_8_gram22_right := by decide +kernel

private def box27135_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram22_left.bind (run row27135Orientation.signs 17 0x9062925052b695a365a3a6939253539163405210a3946394609495a3509193409140))).map Grid.toRows)
private def box27135_8_gram23_run0 : Option (Grid 12) := box27135_8_gram23_run0Rows.map Grid.ofRows
private theorem box27135_8_gram23_run0_eq : (box27135_8_gram22_left.bind (run row27135Orientation.signs 17 0x9062925052b695a365a3a6939253539163405210a3946394609495a3509193409140)) = box27135_8_gram23_run0 := by decide +kernel

private theorem box27135_8_gram23_run : box27135_8_gram22_left.bind (run row27135Orientation.signs 17 0x9062925052b695a365a3a6939253539163405210a3946394609495a3509193409140) = box27135_8_gram23_run0 :=
  box27135_8_gram23_run0_eq

def box27135_8_gram23 : Tree 12 := .close 17 0x9062925052b695a365a3a6939253539163405210a3946394609495a3509193409140
private theorem box27135_8_gram23_checked : box27135_8_gram23.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box27135_8_gram23_run (by decide +kernel)

private def box27135_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram22_right.bind (run row27135Orientation.signs 20 0x20a77064a2636072325076407620521052b6706465a353915091762070a4a3946394a09493409140))).map Grid.toRows)
private def box27135_8_gram24_run0 : Option (Grid 12) := box27135_8_gram24_run0Rows.map Grid.ofRows
private theorem box27135_8_gram24_run0_eq : (box27135_8_gram22_right.bind (run row27135Orientation.signs 20 0x20a77064a2636072325076407620521052b6706465a353915091762070a4a3946394a09493409140)) = box27135_8_gram24_run0 := by decide +kernel

private theorem box27135_8_gram24_run : box27135_8_gram22_right.bind (run row27135Orientation.signs 20 0x20a77064a2636072325076407620521052b6706465a353915091762070a4a3946394a09493409140) = box27135_8_gram24_run0 :=
  box27135_8_gram24_run0_eq

def box27135_8_gram24 : Tree 12 := .close 20 0x20a77064a2636072325076407620521052b6706465a353915091762070a4a3946394a09493409140
private theorem box27135_8_gram24_checked : box27135_8_gram24.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box27135_8_gram24_run (by decide +kernel)

def box27135_8_gram22 : Tree 12 := .split 5 0x52b670626540a6946094 0 9 (-105762664871923) box27135_8_gram23 box27135_8_gram24
private theorem box27135_8_gram22_checked : box27135_8_gram22.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box27135_8_gram22_run box27135_8_gram22_left_eq box27135_8_gram22_right_eq box27135_8_gram23_checked box27135_8_gram24_checked

def box27135_8_gram20 : Tree 12 := .split 8 0xa3949340931052105391509193409140 4 6 (-41458831926302) box27135_8_gram21 box27135_8_gram22
private theorem box27135_8_gram20_checked : box27135_8_gram20.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram19_left = true :=
  Tree.checkToFrom_split_eq box27135_8_gram20_run box27135_8_gram20_left_eq box27135_8_gram20_right_eq box27135_8_gram21_checked box27135_8_gram22_checked

private def box27135_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram19_right.bind (run row27135Orientation.signs 11 0x52105091a14095a3534154a0a394a094934091409310))).map Grid.toRows)
private def box27135_8_gram25_run0 : Option (Grid 12) := box27135_8_gram25_run0Rows.map Grid.ofRows
private theorem box27135_8_gram25_run0_eq : (box27135_8_gram19_right.bind (run row27135Orientation.signs 11 0x52105091a14095a3534154a0a394a094934091409310)) = box27135_8_gram25_run0 := by decide +kernel

private theorem box27135_8_gram25_run : box27135_8_gram19_right.bind (run row27135Orientation.signs 11 0x52105091a14095a3534154a0a394a094934091409310) = box27135_8_gram25_run0 :=
  box27135_8_gram25_run0_eq

private def box27135_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram25_run0 0 0 4 6 (-41458831926302) false).map Grid.toRows)
private def box27135_8_gram25_left : Option (Grid 12) := box27135_8_gram25_leftRows.map Grid.ofRows
private theorem box27135_8_gram25_left_eq : splitChild? row27135Orientation.signs box27135_8_gram25_run0 0 0 4 6 (-41458831926302) false = box27135_8_gram25_left := by decide +kernel

private def box27135_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram25_run0 0 0 4 6 (-41458831926302) true).map Grid.toRows)
private def box27135_8_gram25_right : Option (Grid 12) := box27135_8_gram25_rightRows.map Grid.ofRows
private theorem box27135_8_gram25_right_eq : splitChild? row27135Orientation.signs box27135_8_gram25_run0 0 0 4 6 (-41458831926302) true = box27135_8_gram25_right := by decide +kernel

private def box27135_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram25_left.bind (run row27135Orientation.signs 11 0x20966094607476a2a2319250325060a952b665a4a694))).map Grid.toRows)
private def box27135_8_gram26_run0 : Option (Grid 12) := box27135_8_gram26_run0Rows.map Grid.ofRows
private theorem box27135_8_gram26_run0_eq : (box27135_8_gram25_left.bind (run row27135Orientation.signs 11 0x20966094607476a2a2319250325060a952b665a4a694)) = box27135_8_gram26_run0 := by decide +kernel

private theorem box27135_8_gram26_run : box27135_8_gram25_left.bind (run row27135Orientation.signs 11 0x20966094607476a2a2319250325060a952b665a4a694) = box27135_8_gram26_run0 :=
  box27135_8_gram26_run0_eq

def box27135_8_gram26 : Tree 12 := .close 11 0x20966094607476a2a2319250325060a952b665a4a694
private theorem box27135_8_gram26_checked : box27135_8_gram26.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box27135_8_gram26_run (by decide +kernel)

private def box27135_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram25_right.bind (run row27135Orientation.signs 4 0x4296a69463946094))).map Grid.toRows)
private def box27135_8_gram27_run0 : Option (Grid 12) := box27135_8_gram27_run0Rows.map Grid.ofRows
private theorem box27135_8_gram27_run0_eq : (box27135_8_gram25_right.bind (run row27135Orientation.signs 4 0x4296a69463946094)) = box27135_8_gram27_run0 := by decide +kernel

private theorem box27135_8_gram27_run : box27135_8_gram25_right.bind (run row27135Orientation.signs 4 0x4296a69463946094) = box27135_8_gram27_run0 :=
  box27135_8_gram27_run0_eq

private def box27135_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram27_run0 0 0 0 9 (-81017410375390) false).map Grid.toRows)
private def box27135_8_gram27_left : Option (Grid 12) := box27135_8_gram27_leftRows.map Grid.ofRows
private theorem box27135_8_gram27_left_eq : splitChild? row27135Orientation.signs box27135_8_gram27_run0 0 0 0 9 (-81017410375390) false = box27135_8_gram27_left := by decide +kernel

private def box27135_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram27_run0 0 0 0 9 (-81017410375390) true).map Grid.toRows)
private def box27135_8_gram27_right : Option (Grid 12) := box27135_8_gram27_rightRows.map Grid.ofRows
private theorem box27135_8_gram27_right_eq : splitChild? row27135Orientation.signs box27135_8_gram27_run0 0 0 0 9 (-81017410375390) true = box27135_8_gram27_right := by decide +kernel

private def box27135_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram27_left.bind (run row27135Orientation.signs 11 0xa072a23121902130325052b670a4a09465a350919140))).map Grid.toRows)
private def box27135_8_gram28_run0 : Option (Grid 12) := box27135_8_gram28_run0Rows.map Grid.ofRows
private theorem box27135_8_gram28_run0_eq : (box27135_8_gram27_left.bind (run row27135Orientation.signs 11 0xa072a23121902130325052b670a4a09465a350919140)) = box27135_8_gram28_run0 := by decide +kernel

private theorem box27135_8_gram28_run : box27135_8_gram27_left.bind (run row27135Orientation.signs 11 0xa072a23121902130325052b670a4a09465a350919140) = box27135_8_gram28_run0 :=
  box27135_8_gram28_run0_eq

def box27135_8_gram28 : Tree 12 := .close 11 0xa072a23121902130325052b670a4a09465a350919140
private theorem box27135_8_gram28_checked : box27135_8_gram28.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram27_left = true :=
  Tree.checkToFrom_close_eq box27135_8_gram28_run (by decide +kernel)

private def box27135_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram27_right.bind (run row27135Orientation.signs 23 0x90626042423142902190925032502130521052b665a4925360725490325052b670a4a09495a365a3509193409140))).map Grid.toRows)
private def box27135_8_gram29_run0 : Option (Grid 12) := box27135_8_gram29_run0Rows.map Grid.ofRows
private theorem box27135_8_gram29_run0_eq : (box27135_8_gram27_right.bind (run row27135Orientation.signs 23 0x90626042423142902190925032502130521052b665a4925360725490325052b670a4a09495a365a3509193409140)) = box27135_8_gram29_run0 := by decide +kernel

private theorem box27135_8_gram29_run : box27135_8_gram27_right.bind (run row27135Orientation.signs 23 0x90626042423142902190925032502130521052b665a4925360725490325052b670a4a09495a365a3509193409140) = box27135_8_gram29_run0 :=
  box27135_8_gram29_run0_eq

def box27135_8_gram29 : Tree 12 := .close 23 0x90626042423142902190925032502130521052b665a4925360725490325052b670a4a09495a365a3509193409140
private theorem box27135_8_gram29_checked : box27135_8_gram29.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram27_right = true :=
  Tree.checkToFrom_close_eq box27135_8_gram29_run (by decide +kernel)

def box27135_8_gram27 : Tree 12 := .split 4 0x4296a69463946094 0 9 (-81017410375390) box27135_8_gram28 box27135_8_gram29
private theorem box27135_8_gram27_checked : box27135_8_gram27.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram25_right = true :=
  Tree.checkToFrom_split_eq box27135_8_gram27_run box27135_8_gram27_left_eq box27135_8_gram27_right_eq box27135_8_gram28_checked box27135_8_gram29_checked

def box27135_8_gram25 : Tree 12 := .split 11 0x52105091a14095a3534154a0a394a094934091409310 4 6 (-41458831926302) box27135_8_gram26 box27135_8_gram27
private theorem box27135_8_gram25_checked : box27135_8_gram25.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram19_right = true :=
  Tree.checkToFrom_split_eq box27135_8_gram25_run box27135_8_gram25_left_eq box27135_8_gram25_right_eq box27135_8_gram26_checked box27135_8_gram27_checked

def box27135_8_gram19 : Tree 12 := .split 0 0x0 0 9 (-93390037623656) box27135_8_gram20 box27135_8_gram25
private theorem box27135_8_gram19_checked : box27135_8_gram19.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box27135_8_gram19_run box27135_8_gram19_left_eq box27135_8_gram19_right_eq box27135_8_gram20_checked box27135_8_gram25_checked

def box27135_8_gram13 : Tree 12 := .split 5 0x504154a0a09450435491 4 6 (-60686629454511) box27135_8_gram14 box27135_8_gram19
private theorem box27135_8_gram13_checked : box27135_8_gram13.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box27135_8_gram13_run box27135_8_gram13_left_eq box27135_8_gram13_right_eq box27135_8_gram14_checked box27135_8_gram19_checked

def box27135_8_gram3 : Tree 12 := .split 0 0x0 0 9 (-118135292120189) box27135_8_gram4 box27135_8_gram13
private theorem box27135_8_gram3_checked : box27135_8_gram3.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box27135_8_gram3_run box27135_8_gram3_left_eq box27135_8_gram3_right_eq box27135_8_gram4_checked box27135_8_gram13_checked

def box27135_8_gram1 : Tree 12 := .split 0 0x0 4 6 (-99142224510929) box27135_8_gram2 box27135_8_gram3
private theorem box27135_8_gram1_checked : box27135_8_gram1.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27135_8_gram1_run box27135_8_gram1_left_eq box27135_8_gram1_right_eq box27135_8_gram2_checked box27135_8_gram3_checked

private def box27135_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram0_right.bind (run row27135Orientation.signs 32 0x90a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094504195a0549090a5a0945041549090a5a094a05353415041549090a5a09450415490935090a5a0945091))).map Grid.toRows)
private def box27135_8_gram30_run0 : Option (Grid 12) := box27135_8_gram30_run0Rows.map Grid.ofRows
private theorem box27135_8_gram30_run0_eq : (box27135_8_gram0_right.bind (run row27135Orientation.signs 32 0x90a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094504195a0549090a5a0945041549090a5a094a05353415041549090a5a09450415490935090a5a0945091)) = box27135_8_gram30_run0 := by decide +kernel

private def box27135_8_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram30_run0.bind (run row27135Orientation.signs 30 0x90a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a053))).map Grid.toRows)
private def box27135_8_gram30_run32 : Option (Grid 12) := box27135_8_gram30_run32Rows.map Grid.ofRows
private theorem box27135_8_gram30_run32_eq : (box27135_8_gram30_run0.bind (run row27135Orientation.signs 30 0x90a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a053)) = box27135_8_gram30_run32 := by decide +kernel

private theorem box27135_8_gram30_run : box27135_8_gram0_right.bind (run row27135Orientation.signs 62 0x90a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094504195a0549090a5a0945041549090a5a094a05353415041549090a5a09450415490935090a5a0945091) = box27135_8_gram30_run32 :=
  run_from_eq row27135Orientation.signs 32 30 0x90a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094504195a0549090a5a0945041549090a5a094a05353415041549090a5a09450415490935090a5a0945091 box27135_8_gram30_run0_eq (box27135_8_gram30_run32_eq)

private def box27135_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram30_run32 0 0 4 6 (-99142224510929) false).map Grid.toRows)
private def box27135_8_gram30_left : Option (Grid 12) := box27135_8_gram30_leftRows.map Grid.ofRows
private theorem box27135_8_gram30_left_eq : splitChild? row27135Orientation.signs box27135_8_gram30_run32 0 0 4 6 (-99142224510929) false = box27135_8_gram30_left := by decide +kernel

private def box27135_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram30_run32 0 0 4 6 (-99142224510929) true).map Grid.toRows)
private def box27135_8_gram30_right : Option (Grid 12) := box27135_8_gram30_rightRows.map Grid.ofRows
private theorem box27135_8_gram30_right_eq : splitChild? row27135Orientation.signs box27135_8_gram30_run32 0 0 4 6 (-99142224510929) true = box27135_8_gram30_right := by decide +kernel

private def box27135_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram30_left.bind (run row27135Orientation.signs 3 0x60a4a6946094))).map Grid.toRows)
private def box27135_8_gram31_run0 : Option (Grid 12) := box27135_8_gram31_run0Rows.map Grid.ofRows
private theorem box27135_8_gram31_run0_eq : (box27135_8_gram30_left.bind (run row27135Orientation.signs 3 0x60a4a6946094)) = box27135_8_gram31_run0 := by decide +kernel

private theorem box27135_8_gram31_run : box27135_8_gram30_left.bind (run row27135Orientation.signs 3 0x60a4a6946094) = box27135_8_gram31_run0 :=
  box27135_8_gram31_run0_eq

def box27135_8_gram31 : Tree 12 := .close 3 0x60a4a6946094
private theorem box27135_8_gram31_checked : box27135_8_gram31.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box27135_8_gram31_run (by decide +kernel)

private def box27135_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram30_right.bind (run row27135Orientation.signs 32 0x50a952b690a5a394a094a0535341504195a0659054909540934050a990a5a394a094a05360725341504195a054909540934090a570a4a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340))).map Grid.toRows)
private def box27135_8_gram32_run0 : Option (Grid 12) := box27135_8_gram32_run0Rows.map Grid.ofRows
private theorem box27135_8_gram32_run0_eq : (box27135_8_gram30_right.bind (run row27135Orientation.signs 32 0x50a952b690a5a394a094a0535341504195a0659054909540934050a990a5a394a094a05360725341504195a054909540934090a570a4a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340)) = box27135_8_gram32_run0 := by decide +kernel

private def box27135_8_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram32_run0.bind (run row27135Orientation.signs 32 0x50a952b690a5a394a094a0535341504195a0659054909540934050a990a5a394a094a05360725341504195a054909540934090a570a4a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a053))).map Grid.toRows)
private def box27135_8_gram32_run32 : Option (Grid 12) := box27135_8_gram32_run32Rows.map Grid.ofRows
private theorem box27135_8_gram32_run32_eq : (box27135_8_gram32_run0.bind (run row27135Orientation.signs 32 0x50a952b690a5a394a094a0535341504195a0659054909540934050a990a5a394a094a05360725341504195a054909540934090a570a4a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a053)) = box27135_8_gram32_run32 := by decide +kernel

private def box27135_8_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram32_run32.bind (run row27135Orientation.signs 32 0x50a952b690a5a394a094a0535341504195a0659054909540934050a990a5a394a094a05360725341504195a054909540934090a570a4a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a394))).map Grid.toRows)
private def box27135_8_gram32_run64 : Option (Grid 12) := box27135_8_gram32_run64Rows.map Grid.ofRows
private theorem box27135_8_gram32_run64_eq : (box27135_8_gram32_run32.bind (run row27135Orientation.signs 32 0x50a952b690a5a394a094a0535341504195a0659054909540934050a990a5a394a094a05360725341504195a054909540934090a570a4a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a394)) = box27135_8_gram32_run64 := by decide +kernel

private def box27135_8_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram32_run64.bind (run row27135Orientation.signs 24 0x50a952b690a5a394a094a0535341504195a0659054909540934050a990a5a394a094a05360725341504195a054909540))).map Grid.toRows)
private def box27135_8_gram32_run96 : Option (Grid 12) := box27135_8_gram32_run96Rows.map Grid.ofRows
private theorem box27135_8_gram32_run96_eq : (box27135_8_gram32_run64.bind (run row27135Orientation.signs 24 0x50a952b690a5a394a094a0535341504195a0659054909540934050a990a5a394a094a05360725341504195a054909540)) = box27135_8_gram32_run96 := by decide +kernel

private theorem box27135_8_gram32_run : box27135_8_gram30_right.bind (run row27135Orientation.signs 120 0x50a952b690a5a394a094a0535341504195a0659054909540934050a990a5a394a094a05360725341504195a054909540934090a570a4a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340) = box27135_8_gram32_run96 :=
  run_from_eq row27135Orientation.signs 32 88 0x50a952b690a5a394a094a0535341504195a0659054909540934050a990a5a394a094a05360725341504195a054909540934090a570a4a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340 box27135_8_gram32_run0_eq (run_from_eq row27135Orientation.signs 32 56 0x50a952b690a5a394a094a0535341504195a0659054909540934050a990a5a394a094a05360725341504195a054909540934090a570a4a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a053 box27135_8_gram32_run32_eq (run_from_eq row27135Orientation.signs 32 24 0x50a952b690a5a394a094a0535341504195a0659054909540934050a990a5a394a094a05360725341504195a054909540934090a570a4a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a394 box27135_8_gram32_run64_eq (box27135_8_gram32_run96_eq)))

private def box27135_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram32_run96 0 0 4 6 (-60686629454511) false).map Grid.toRows)
private def box27135_8_gram32_left : Option (Grid 12) := box27135_8_gram32_leftRows.map Grid.ofRows
private theorem box27135_8_gram32_left_eq : splitChild? row27135Orientation.signs box27135_8_gram32_run96 0 0 4 6 (-60686629454511) false = box27135_8_gram32_left := by decide +kernel

private def box27135_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_8_gram32_run96 0 0 4 6 (-60686629454511) true).map Grid.toRows)
private def box27135_8_gram32_right : Option (Grid 12) := box27135_8_gram32_rightRows.map Grid.ofRows
private theorem box27135_8_gram32_right_eq : splitChild? row27135Orientation.signs box27135_8_gram32_run96 0 0 4 6 (-60686629454511) true = box27135_8_gram32_right := by decide +kernel

private def box27135_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram32_left.bind (run row27135Orientation.signs 6 0xa094a072a2313250a1405210))).map Grid.toRows)
private def box27135_8_gram33_run0 : Option (Grid 12) := box27135_8_gram33_run0Rows.map Grid.ofRows
private theorem box27135_8_gram33_run0_eq : (box27135_8_gram32_left.bind (run row27135Orientation.signs 6 0xa094a072a2313250a1405210)) = box27135_8_gram33_run0 := by decide +kernel

private theorem box27135_8_gram33_run : box27135_8_gram32_left.bind (run row27135Orientation.signs 6 0xa094a072a2313250a1405210) = box27135_8_gram33_run0 :=
  box27135_8_gram33_run0_eq

def box27135_8_gram33 : Tree 12 := .close 6 0xa094a072a2313250a1405210
private theorem box27135_8_gram33_checked : box27135_8_gram33.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box27135_8_gram33_run (by decide +kernel)

private def box27135_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_8_gram32_right.bind (run row27135Orientation.signs 6 0xa094a072a2313250a1405210))).map Grid.toRows)
private def box27135_8_gram34_run0 : Option (Grid 12) := box27135_8_gram34_run0Rows.map Grid.ofRows
private theorem box27135_8_gram34_run0_eq : (box27135_8_gram32_right.bind (run row27135Orientation.signs 6 0xa094a072a2313250a1405210)) = box27135_8_gram34_run0 := by decide +kernel

private theorem box27135_8_gram34_run : box27135_8_gram32_right.bind (run row27135Orientation.signs 6 0xa094a072a2313250a1405210) = box27135_8_gram34_run0 :=
  box27135_8_gram34_run0_eq

def box27135_8_gram34 : Tree 12 := .close 6 0xa094a072a2313250a1405210
private theorem box27135_8_gram34_checked : box27135_8_gram34.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box27135_8_gram34_run (by decide +kernel)

def box27135_8_gram32 : Tree 12 := .split 120 0x50a952b690a5a394a094a0535341504195a0659054909540934050a990a5a394a094a05360725341504195a054909540934090a570a4a394a094a0535341504195a054909540934090a5a094a0535341504195a05490954090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a054909340 4 6 (-60686629454511) box27135_8_gram33 box27135_8_gram34
private theorem box27135_8_gram32_checked : box27135_8_gram32.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram30_right = true :=
  Tree.checkToFrom_split_eq box27135_8_gram32_run box27135_8_gram32_left_eq box27135_8_gram32_right_eq box27135_8_gram33_checked box27135_8_gram34_checked

def box27135_8_gram30 : Tree 12 := .split 62 0x90a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a094504195a0549090a5a0945041549090a5a094a05353415041549090a5a09450415490935090a5a0945091 4 6 (-99142224510929) box27135_8_gram31 box27135_8_gram32
private theorem box27135_8_gram30_checked : box27135_8_gram30.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27135_8_gram30_run box27135_8_gram30_left_eq box27135_8_gram30_right_eq box27135_8_gram31_checked box27135_8_gram32_checked

def box27135_8_gram0 : Tree 12 := .split 11 0x21303210213032102130321064a9a043904121303210 0 9 (-68644783127123) box27135_8_gram1 box27135_8_gram30
private theorem box27135_8_gram0_checked : box27135_8_gram0.checkToFrom row27135Orientation.signs (fun _ => false) box27135_8_start = true :=
  Tree.checkToFrom_split_eq box27135_8_gram0_run box27135_8_gram0_left_eq box27135_8_gram0_right_eq box27135_8_gram1_checked box27135_8_gram30_checked

def box27135_8 : CoherenceTree 12 := .box box27135_8_gram0

theorem box27135_8_checked : box27135_8.withAngles row27135Pattern row27135Orientation.signs row27135Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27135Pattern) (s := row27135Orientation.signs) (cuts := row27135Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27135_8_gram0)
    box27135_8_start_eq box27135_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

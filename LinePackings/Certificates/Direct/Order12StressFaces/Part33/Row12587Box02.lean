module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12587 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12587_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12587Pattern row12587Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box12587_2_start : Option (Grid 12) := box12587_2_startRows.map Grid.ofRows
private theorem box12587_2_start_eq : (some (angleStart row12587Pattern row12587Cuts (204526754952379, 204896190859312))) = box12587_2_start := by decide +kernel

private def box12587_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_2_start.bind (run row12587Orientation.signs 8 0x42a5b38465a23210a265438121303210))).map Grid.toRows)
private def box12587_2_gram0_run0 : Option (Grid 12) := box12587_2_gram0_run0Rows.map Grid.ofRows
private theorem box12587_2_gram0_run0_eq : (box12587_2_start.bind (run row12587Orientation.signs 8 0x42a5b38465a23210a265438121303210)) = box12587_2_gram0_run0 := by decide +kernel

private theorem box12587_2_gram0_run : box12587_2_start.bind (run row12587Orientation.signs 8 0x42a5b38465a23210a265438121303210) = box12587_2_gram0_run0 :=
  box12587_2_gram0_run0_eq

private def box12587_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_2_gram0_run0 0 0 3 10 (-113440809084477) false).map Grid.toRows)
private def box12587_2_gram0_left : Option (Grid 12) := box12587_2_gram0_leftRows.map Grid.ofRows
private theorem box12587_2_gram0_left_eq : splitChild? row12587Orientation.signs box12587_2_gram0_run0 0 0 3 10 (-113440809084477) false = box12587_2_gram0_left := by decide +kernel

private def box12587_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_2_gram0_run0 0 0 3 10 (-113440809084477) true).map Grid.toRows)
private def box12587_2_gram0_right : Option (Grid 12) := box12587_2_gram0_rightRows.map Grid.ofRows
private theorem box12587_2_gram0_right_eq : splitChild? row12587Orientation.signs box12587_2_gram0_run0 0 0 3 10 (-113440809084477) true = box12587_2_gram0_right := by decide +kernel

private theorem box12587_2_gram1_run : box12587_2_gram0_left.bind (run row12587Orientation.signs 0 0x0) = box12587_2_gram0_left :=
  run_from_zero row12587Orientation.signs 0 box12587_2_gram0_left

private def box12587_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_2_gram0_left 0 0 3 4 (70961749335137) false).map Grid.toRows)
private def box12587_2_gram1_left : Option (Grid 12) := box12587_2_gram1_leftRows.map Grid.ofRows
private theorem box12587_2_gram1_left_eq : splitChild? row12587Orientation.signs box12587_2_gram0_left 0 0 3 4 (70961749335137) false = box12587_2_gram1_left := by decide +kernel

private def box12587_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_2_gram0_left 0 0 3 4 (70961749335137) true).map Grid.toRows)
private def box12587_2_gram1_right : Option (Grid 12) := box12587_2_gram1_rightRows.map Grid.ofRows
private theorem box12587_2_gram1_right_eq : splitChild? row12587Orientation.signs box12587_2_gram0_left 0 0 3 4 (70961749335137) true = box12587_2_gram1_right := by decide +kernel

private def box12587_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_2_gram1_left.bind (run row12587Orientation.signs 9 0x612021309084903132409843914381434031))).map Grid.toRows)
private def box12587_2_gram2_run0 : Option (Grid 12) := box12587_2_gram2_run0Rows.map Grid.ofRows
private theorem box12587_2_gram2_run0_eq : (box12587_2_gram1_left.bind (run row12587Orientation.signs 9 0x612021309084903132409843914381434031)) = box12587_2_gram2_run0 := by decide +kernel

private theorem box12587_2_gram2_run : box12587_2_gram1_left.bind (run row12587Orientation.signs 9 0x612021309084903132409843914381434031) = box12587_2_gram2_run0 :=
  box12587_2_gram2_run0_eq

private def box12587_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_2_gram2_run0 0 0 3 10 (-159168499971895) false).map Grid.toRows)
private def box12587_2_gram2_left : Option (Grid 12) := box12587_2_gram2_leftRows.map Grid.ofRows
private theorem box12587_2_gram2_left_eq : splitChild? row12587Orientation.signs box12587_2_gram2_run0 0 0 3 10 (-159168499971895) false = box12587_2_gram2_left := by decide +kernel

private def box12587_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_2_gram2_run0 0 0 3 10 (-159168499971895) true).map Grid.toRows)
private def box12587_2_gram2_right : Option (Grid 12) := box12587_2_gram2_rightRows.map Grid.ofRows
private theorem box12587_2_gram2_right_eq : splitChild? row12587Orientation.signs box12587_2_gram2_run0 0 0 3 10 (-159168499971895) true = box12587_2_gram2_right := by decide +kernel

private def box12587_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_2_gram2_left.bind (run row12587Orientation.signs 11 0x64a565a242a5a265a07365978173708196ba87a3a943))).map Grid.toRows)
private def box12587_2_gram3_run0 : Option (Grid 12) := box12587_2_gram3_run0Rows.map Grid.ofRows
private theorem box12587_2_gram3_run0_eq : (box12587_2_gram2_left.bind (run row12587Orientation.signs 11 0x64a565a242a5a265a07365978173708196ba87a3a943)) = box12587_2_gram3_run0 := by decide +kernel

private theorem box12587_2_gram3_run : box12587_2_gram2_left.bind (run row12587Orientation.signs 11 0x64a565a242a5a265a07365978173708196ba87a3a943) = box12587_2_gram3_run0 :=
  box12587_2_gram3_run0_eq

private def box12587_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_2_gram3_run0 0 0 3 4 (43357639629511) false).map Grid.toRows)
private def box12587_2_gram3_left : Option (Grid 12) := box12587_2_gram3_leftRows.map Grid.ofRows
private theorem box12587_2_gram3_left_eq : splitChild? row12587Orientation.signs box12587_2_gram3_run0 0 0 3 4 (43357639629511) false = box12587_2_gram3_left := by decide +kernel

private def box12587_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_2_gram3_run0 0 0 3 4 (43357639629511) true).map Grid.toRows)
private def box12587_2_gram3_right : Option (Grid 12) := box12587_2_gram3_rightRows.map Grid.ofRows
private theorem box12587_2_gram3_right_eq : splitChild? row12587Orientation.signs box12587_2_gram3_run0 0 0 3 4 (43357639629511) true = box12587_2_gram3_right := by decide +kernel

private def box12587_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_2_gram3_left.bind (run row12587Orientation.signs 12 0x61522130b08370813240b39861a751949143814380434031))).map Grid.toRows)
private def box12587_2_gram4_run0 : Option (Grid 12) := box12587_2_gram4_run0Rows.map Grid.ofRows
private theorem box12587_2_gram4_run0_eq : (box12587_2_gram3_left.bind (run row12587Orientation.signs 12 0x61522130b08370813240b39861a751949143814380434031)) = box12587_2_gram4_run0 := by decide +kernel

private theorem box12587_2_gram4_run : box12587_2_gram3_left.bind (run row12587Orientation.signs 12 0x61522130b08370813240b39861a751949143814380434031) = box12587_2_gram4_run0 :=
  box12587_2_gram4_run0_eq

private def box12587_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_2_gram4_run0 0 0 3 10 (-182032345415604) false).map Grid.toRows)
private def box12587_2_gram4_left : Option (Grid 12) := box12587_2_gram4_leftRows.map Grid.ofRows
private theorem box12587_2_gram4_left_eq : splitChild? row12587Orientation.signs box12587_2_gram4_run0 0 0 3 10 (-182032345415604) false = box12587_2_gram4_left := by decide +kernel

private def box12587_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_2_gram4_run0 0 0 3 10 (-182032345415604) true).map Grid.toRows)
private def box12587_2_gram4_right : Option (Grid 12) := box12587_2_gram4_rightRows.map Grid.ofRows
private theorem box12587_2_gram4_right_eq : splitChild? row12587Orientation.signs box12587_2_gram4_run0 0 0 3 10 (-182032345415604) true = box12587_2_gram4_right := by decide +kernel

private def box12587_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_2_gram4_left.bind (run row12587Orientation.signs 1 0xa031))).map Grid.toRows)
private def box12587_2_gram5_run0 : Option (Grid 12) := box12587_2_gram5_run0Rows.map Grid.ofRows
private theorem box12587_2_gram5_run0_eq : (box12587_2_gram4_left.bind (run row12587Orientation.signs 1 0xa031)) = box12587_2_gram5_run0 := by decide +kernel

private theorem box12587_2_gram5_run : box12587_2_gram4_left.bind (run row12587Orientation.signs 1 0xa031) = box12587_2_gram5_run0 :=
  box12587_2_gram5_run0_eq

def box12587_2_gram5 : Tree 12 := .close 1 0xa031
private theorem box12587_2_gram5_checked : box12587_2_gram5.checkToFrom row12587Orientation.signs (fun _ => false) box12587_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box12587_2_gram5_run (by decide +kernel)

private def box12587_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_2_gram4_right.bind (run row12587Orientation.signs 26 0x90b6b096907696a460a46493b04396a163a164a061a06430632064b9b493a0739043b062605260a1708193a750a487a3a073a043))).map Grid.toRows)
private def box12587_2_gram6_run0 : Option (Grid 12) := box12587_2_gram6_run0Rows.map Grid.ofRows
private theorem box12587_2_gram6_run0_eq : (box12587_2_gram4_right.bind (run row12587Orientation.signs 26 0x90b6b096907696a460a46493b04396a163a164a061a06430632064b9b493a0739043b062605260a1708193a750a487a3a073a043)) = box12587_2_gram6_run0 := by decide +kernel

private theorem box12587_2_gram6_run : box12587_2_gram4_right.bind (run row12587Orientation.signs 26 0x90b6b096907696a460a46493b04396a163a164a061a06430632064b9b493a0739043b062605260a1708193a750a487a3a073a043) = box12587_2_gram6_run0 :=
  box12587_2_gram6_run0_eq

def box12587_2_gram6 : Tree 12 := .close 26 0x90b6b096907696a460a46493b04396a163a164a061a06430632064b9b493a0739043b062605260a1708193a750a487a3a073a043
private theorem box12587_2_gram6_checked : box12587_2_gram6.checkToFrom row12587Orientation.signs (fun _ => false) box12587_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box12587_2_gram6_run (by decide +kernel)

def box12587_2_gram4 : Tree 12 := .split 12 0x61522130b08370813240b39861a751949143814380434031 3 10 (-182032345415604) box12587_2_gram5 box12587_2_gram6
private theorem box12587_2_gram4_checked : box12587_2_gram4.checkToFrom row12587Orientation.signs (fun _ => false) box12587_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box12587_2_gram4_run box12587_2_gram4_left_eq box12587_2_gram4_right_eq box12587_2_gram5_checked box12587_2_gram6_checked

private def box12587_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_2_gram3_right.bind (run row12587Orientation.signs 2 0xa0434031))).map Grid.toRows)
private def box12587_2_gram7_run0 : Option (Grid 12) := box12587_2_gram7_run0Rows.map Grid.ofRows
private theorem box12587_2_gram7_run0_eq : (box12587_2_gram3_right.bind (run row12587Orientation.signs 2 0xa0434031)) = box12587_2_gram7_run0 := by decide +kernel

private theorem box12587_2_gram7_run : box12587_2_gram3_right.bind (run row12587Orientation.signs 2 0xa0434031) = box12587_2_gram7_run0 :=
  box12587_2_gram7_run0_eq

def box12587_2_gram7 : Tree 12 := .close 2 0xa0434031
private theorem box12587_2_gram7_checked : box12587_2_gram7.checkToFrom row12587Orientation.signs (fun _ => false) box12587_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box12587_2_gram7_run (by decide +kernel)

def box12587_2_gram3 : Tree 12 := .split 11 0x64a565a242a5a265a07365978173708196ba87a3a943 3 4 (43357639629511) box12587_2_gram4 box12587_2_gram7
private theorem box12587_2_gram3_checked : box12587_2_gram3.checkToFrom row12587Orientation.signs (fun _ => false) box12587_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box12587_2_gram3_run box12587_2_gram3_left_eq box12587_2_gram3_right_eq box12587_2_gram4_checked box12587_2_gram7_checked

private def box12587_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_2_gram2_right.bind (run row12587Orientation.signs 4 0xa0739081708187a3))).map Grid.toRows)
private def box12587_2_gram8_run0 : Option (Grid 12) := box12587_2_gram8_run0Rows.map Grid.ofRows
private theorem box12587_2_gram8_run0_eq : (box12587_2_gram2_right.bind (run row12587Orientation.signs 4 0xa0739081708187a3)) = box12587_2_gram8_run0 := by decide +kernel

private theorem box12587_2_gram8_run : box12587_2_gram2_right.bind (run row12587Orientation.signs 4 0xa0739081708187a3) = box12587_2_gram8_run0 :=
  box12587_2_gram8_run0_eq

private def box12587_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_2_gram8_run0 0 0 3 4 (43357639629511) false).map Grid.toRows)
private def box12587_2_gram8_left : Option (Grid 12) := box12587_2_gram8_leftRows.map Grid.ofRows
private theorem box12587_2_gram8_left_eq : splitChild? row12587Orientation.signs box12587_2_gram8_run0 0 0 3 4 (43357639629511) false = box12587_2_gram8_left := by decide +kernel

private def box12587_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_2_gram8_run0 0 0 3 4 (43357639629511) true).map Grid.toRows)
private def box12587_2_gram8_right : Option (Grid 12) := box12587_2_gram8_rightRows.map Grid.ofRows
private theorem box12587_2_gram8_right_eq : splitChild? row12587Orientation.signs box12587_2_gram8_run0 0 0 3 4 (43357639629511) true = box12587_2_gram8_right := by decide +kernel

private def box12587_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_2_gram8_left.bind (run row12587Orientation.signs 8 0x2130324063a8b3987093904353414031))).map Grid.toRows)
private def box12587_2_gram9_run0 : Option (Grid 12) := box12587_2_gram9_run0Rows.map Grid.ofRows
private theorem box12587_2_gram9_run0_eq : (box12587_2_gram8_left.bind (run row12587Orientation.signs 8 0x2130324063a8b3987093904353414031)) = box12587_2_gram9_run0 := by decide +kernel

private theorem box12587_2_gram9_run : box12587_2_gram8_left.bind (run row12587Orientation.signs 8 0x2130324063a8b3987093904353414031) = box12587_2_gram9_run0 :=
  box12587_2_gram9_run0_eq

private def box12587_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_2_gram9_run0 0 0 3 10 (-136304654528186) false).map Grid.toRows)
private def box12587_2_gram9_left : Option (Grid 12) := box12587_2_gram9_leftRows.map Grid.ofRows
private theorem box12587_2_gram9_left_eq : splitChild? row12587Orientation.signs box12587_2_gram9_run0 0 0 3 10 (-136304654528186) false = box12587_2_gram9_left := by decide +kernel

private def box12587_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_2_gram9_run0 0 0 3 10 (-136304654528186) true).map Grid.toRows)
private def box12587_2_gram9_right : Option (Grid 12) := box12587_2_gram9_rightRows.map Grid.ofRows
private theorem box12587_2_gram9_right_eq : splitChild? row12587Orientation.signs box12587_2_gram9_run0 0 0 3 10 (-136304654528186) true = box12587_2_gram9_right := by decide +kernel

private def box12587_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_2_gram9_left.bind (run row12587Orientation.signs 32 0x863161a08640634063a7649740a664a5605296a160a161a0612064b9659750a4a073605296a160a1612061a750a4b4937093a98374837183a073914390436052708193a76597968750a487a3a073a943a043))).map Grid.toRows)
private def box12587_2_gram10_run0 : Option (Grid 12) := box12587_2_gram10_run0Rows.map Grid.ofRows
private theorem box12587_2_gram10_run0_eq : (box12587_2_gram9_left.bind (run row12587Orientation.signs 32 0x863161a08640634063a7649740a664a5605296a160a161a0612064b9659750a4a073605296a160a1612061a750a4b4937093a98374837183a073914390436052708193a76597968750a487a3a073a943a043)) = box12587_2_gram10_run0 := by decide +kernel

private def box12587_2_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_2_gram10_run0.bind (run row12587Orientation.signs 9 0x863161a08640634063a7649740a664a56052))).map Grid.toRows)
private def box12587_2_gram10_run32 : Option (Grid 12) := box12587_2_gram10_run32Rows.map Grid.ofRows
private theorem box12587_2_gram10_run32_eq : (box12587_2_gram10_run0.bind (run row12587Orientation.signs 9 0x863161a08640634063a7649740a664a56052)) = box12587_2_gram10_run32 := by decide +kernel

private theorem box12587_2_gram10_run : box12587_2_gram9_left.bind (run row12587Orientation.signs 41 0x863161a08640634063a7649740a664a5605296a160a161a0612064b9659750a4a073605296a160a1612061a750a4b4937093a98374837183a073914390436052708193a76597968750a487a3a073a943a043) = box12587_2_gram10_run32 :=
  run_from_eq row12587Orientation.signs 32 9 0x863161a08640634063a7649740a664a5605296a160a161a0612064b9659750a4a073605296a160a1612061a750a4b4937093a98374837183a073914390436052708193a76597968750a487a3a073a943a043 box12587_2_gram10_run0_eq (box12587_2_gram10_run32_eq)

def box12587_2_gram10 : Tree 12 := .close 41 0x863161a08640634063a7649740a664a5605296a160a161a0612064b9659750a4a073605296a160a1612061a750a4b4937093a98374837183a073914390436052708193a76597968750a487a3a073a943a043
private theorem box12587_2_gram10_checked : box12587_2_gram10.checkToFrom row12587Orientation.signs (fun _ => false) box12587_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box12587_2_gram10_run (by decide +kernel)

private def box12587_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_2_gram9_right.bind (run row12587Orientation.signs 8 0x5362635253a963a853a8659796a3a943))).map Grid.toRows)
private def box12587_2_gram11_run0 : Option (Grid 12) := box12587_2_gram11_run0Rows.map Grid.ofRows
private theorem box12587_2_gram11_run0_eq : (box12587_2_gram9_right.bind (run row12587Orientation.signs 8 0x5362635253a963a853a8659796a3a943)) = box12587_2_gram11_run0 := by decide +kernel

private theorem box12587_2_gram11_run : box12587_2_gram9_right.bind (run row12587Orientation.signs 8 0x5362635253a963a853a8659796a3a943) = box12587_2_gram11_run0 :=
  box12587_2_gram11_run0_eq

def box12587_2_gram11 : Tree 12 := .close 8 0x5362635253a963a853a8659796a3a943
private theorem box12587_2_gram11_checked : box12587_2_gram11.checkToFrom row12587Orientation.signs (fun _ => false) box12587_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box12587_2_gram11_run (by decide +kernel)

def box12587_2_gram9 : Tree 12 := .split 8 0x2130324063a8b3987093904353414031 3 10 (-136304654528186) box12587_2_gram10 box12587_2_gram11
private theorem box12587_2_gram9_checked : box12587_2_gram9.checkToFrom row12587Orientation.signs (fun _ => false) box12587_2_gram8_left = true :=
  Tree.checkToFrom_split_eq box12587_2_gram9_run box12587_2_gram9_left_eq box12587_2_gram9_right_eq box12587_2_gram10_checked box12587_2_gram11_checked

private def box12587_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_2_gram8_right.bind (run row12587Orientation.signs 23 0x92767253924396a1a971534172314231928053408240324051402140823021304320421050a49084914332414031))).map Grid.toRows)
private def box12587_2_gram12_run0 : Option (Grid 12) := box12587_2_gram12_run0Rows.map Grid.ofRows
private theorem box12587_2_gram12_run0_eq : (box12587_2_gram8_right.bind (run row12587Orientation.signs 23 0x92767253924396a1a971534172314231928053408240324051402140823021304320421050a49084914332414031)) = box12587_2_gram12_run0 := by decide +kernel

private theorem box12587_2_gram12_run : box12587_2_gram8_right.bind (run row12587Orientation.signs 23 0x92767253924396a1a971534172314231928053408240324051402140823021304320421050a49084914332414031) = box12587_2_gram12_run0 :=
  box12587_2_gram12_run0_eq

def box12587_2_gram12 : Tree 12 := .close 23 0x92767253924396a1a971534172314231928053408240324051402140823021304320421050a49084914332414031
private theorem box12587_2_gram12_checked : box12587_2_gram12.checkToFrom row12587Orientation.signs (fun _ => false) box12587_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box12587_2_gram12_run (by decide +kernel)

def box12587_2_gram8 : Tree 12 := .split 4 0xa0739081708187a3 3 4 (43357639629511) box12587_2_gram9 box12587_2_gram12
private theorem box12587_2_gram8_checked : box12587_2_gram8.checkToFrom row12587Orientation.signs (fun _ => false) box12587_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box12587_2_gram8_run box12587_2_gram8_left_eq box12587_2_gram8_right_eq box12587_2_gram9_checked box12587_2_gram12_checked

def box12587_2_gram2 : Tree 12 := .split 9 0x612021309084903132409843914381434031 3 10 (-159168499971895) box12587_2_gram3 box12587_2_gram8
private theorem box12587_2_gram2_checked : box12587_2_gram2.checkToFrom row12587Orientation.signs (fun _ => false) box12587_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box12587_2_gram2_run box12587_2_gram2_left_eq box12587_2_gram2_right_eq box12587_2_gram3_checked box12587_2_gram8_checked

private def box12587_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_2_gram1_right.bind (run row12587Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12587_2_gram13_run0 : Option (Grid 12) := box12587_2_gram13_run0Rows.map Grid.ofRows
private theorem box12587_2_gram13_run0_eq : (box12587_2_gram1_right.bind (run row12587Orientation.signs 2 0x43204031)) = box12587_2_gram13_run0 := by decide +kernel

private theorem box12587_2_gram13_run : box12587_2_gram1_right.bind (run row12587Orientation.signs 2 0x43204031) = box12587_2_gram13_run0 :=
  box12587_2_gram13_run0_eq

def box12587_2_gram13 : Tree 12 := .close 2 0x43204031
private theorem box12587_2_gram13_checked : box12587_2_gram13.checkToFrom row12587Orientation.signs (fun _ => false) box12587_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box12587_2_gram13_run (by decide +kernel)

def box12587_2_gram1 : Tree 12 := .split 0 0x0 3 4 (70961749335137) box12587_2_gram2 box12587_2_gram13
private theorem box12587_2_gram1_checked : box12587_2_gram1.checkToFrom row12587Orientation.signs (fun _ => false) box12587_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box12587_2_gram1_run box12587_2_gram1_left_eq box12587_2_gram1_right_eq box12587_2_gram2_checked box12587_2_gram13_checked

private def box12587_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_2_gram0_right.bind (run row12587Orientation.signs 28 0x934191a743a5a9535362324053a8439898a76597a38642a5a26595a496a38573a9535362403163a8439863a753a76597968787a3a9839843))).map Grid.toRows)
private def box12587_2_gram14_run0 : Option (Grid 12) := box12587_2_gram14_run0Rows.map Grid.ofRows
private theorem box12587_2_gram14_run0_eq : (box12587_2_gram0_right.bind (run row12587Orientation.signs 28 0x934191a743a5a9535362324053a8439898a76597a38642a5a26595a496a38573a9535362403163a8439863a753a76597968787a3a9839843)) = box12587_2_gram14_run0 := by decide +kernel

private theorem box12587_2_gram14_run : box12587_2_gram0_right.bind (run row12587Orientation.signs 28 0x934191a743a5a9535362324053a8439898a76597a38642a5a26595a496a38573a9535362403163a8439863a753a76597968787a3a9839843) = box12587_2_gram14_run0 :=
  box12587_2_gram14_run0_eq

def box12587_2_gram14 : Tree 12 := .close 28 0x934191a743a5a9535362324053a8439898a76597a38642a5a26595a496a38573a9535362403163a8439863a753a76597968787a3a9839843
private theorem box12587_2_gram14_checked : box12587_2_gram14.checkToFrom row12587Orientation.signs (fun _ => false) box12587_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box12587_2_gram14_run (by decide +kernel)

def box12587_2_gram0 : Tree 12 := .split 8 0x42a5b38465a23210a265438121303210 3 10 (-113440809084477) box12587_2_gram1 box12587_2_gram14
private theorem box12587_2_gram0_checked : box12587_2_gram0.checkToFrom row12587Orientation.signs (fun _ => false) box12587_2_start = true :=
  Tree.checkToFrom_split_eq box12587_2_gram0_run box12587_2_gram0_left_eq box12587_2_gram0_right_eq box12587_2_gram1_checked box12587_2_gram14_checked

def box12587_2 : CoherenceTree 12 := .box box12587_2_gram0

theorem box12587_2_checked : box12587_2.withAngles row12587Pattern row12587Orientation.signs row12587Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12587Pattern) (s := row12587Orientation.signs) (cuts := row12587Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box12587_2_gram0)
    box12587_2_start_eq box12587_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

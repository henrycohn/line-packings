module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14942Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14942Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14942 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14942_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14942Pattern row14942Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box14942_15_start : Option (Grid 12) := box14942_15_startRows.map Grid.ofRows
private theorem box14942_15_start_eq : (some (angleStart row14942Pattern row14942Cuts (209329421742506, 209698857649439))) = box14942_15_start := by decide +kernel

private def box14942_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_15_start.bind (run row14942Orientation.signs 4 0x213082a532a54253))).map Grid.toRows)
private def box14942_15_gram0_run0 : Option (Grid 12) := box14942_15_gram0_run0Rows.map Grid.ofRows
private theorem box14942_15_gram0_run0_eq : (box14942_15_start.bind (run row14942Orientation.signs 4 0x213082a532a54253)) = box14942_15_gram0_run0 := by decide +kernel

private theorem box14942_15_gram0_run : box14942_15_start.bind (run row14942Orientation.signs 4 0x213082a532a54253) = box14942_15_gram0_run0 :=
  box14942_15_gram0_run0_eq

private def box14942_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_15_gram0_run0 0 0 3 4 (114083754110161) false).map Grid.toRows)
private def box14942_15_gram0_left : Option (Grid 12) := box14942_15_gram0_leftRows.map Grid.ofRows
private theorem box14942_15_gram0_left_eq : splitChild? row14942Orientation.signs box14942_15_gram0_run0 0 0 3 4 (114083754110161) false = box14942_15_gram0_left := by decide +kernel

private def box14942_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_15_gram0_run0 0 0 3 4 (114083754110161) true).map Grid.toRows)
private def box14942_15_gram0_right : Option (Grid 12) := box14942_15_gram0_rightRows.map Grid.ofRows
private theorem box14942_15_gram0_right_eq : splitChild? row14942Orientation.signs box14942_15_gram0_run0 0 0 3 4 (114083754110161) true = box14942_15_gram0_right := by decide +kernel

private theorem box14942_15_gram1_run : box14942_15_gram0_left.bind (run row14942Orientation.signs 0 0x0) = box14942_15_gram0_left :=
  run_from_zero row14942Orientation.signs 0 box14942_15_gram0_left

private def box14942_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_15_gram0_left 0 0 3 4 (71980063031881) false).map Grid.toRows)
private def box14942_15_gram1_left : Option (Grid 12) := box14942_15_gram1_leftRows.map Grid.ofRows
private theorem box14942_15_gram1_left_eq : splitChild? row14942Orientation.signs box14942_15_gram0_left 0 0 3 4 (71980063031881) false = box14942_15_gram1_left := by decide +kernel

private def box14942_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_15_gram0_left 0 0 3 4 (71980063031881) true).map Grid.toRows)
private def box14942_15_gram1_right : Option (Grid 12) := box14942_15_gram1_rightRows.map Grid.ofRows
private theorem box14942_15_gram1_right_eq : splitChild? row14942Orientation.signs box14942_15_gram0_left 0 0 3 4 (71980063031881) true = box14942_15_gram1_right := by decide +kernel

private theorem box14942_15_gram2_run : box14942_15_gram1_left.bind (run row14942Orientation.signs 0 0x0) = box14942_15_gram1_left :=
  run_from_zero row14942Orientation.signs 0 box14942_15_gram1_left

private def box14942_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_15_gram1_left 0 0 1 7 (55194638474759) false).map Grid.toRows)
private def box14942_15_gram2_left : Option (Grid 12) := box14942_15_gram2_leftRows.map Grid.ofRows
private theorem box14942_15_gram2_left_eq : splitChild? row14942Orientation.signs box14942_15_gram1_left 0 0 1 7 (55194638474759) false = box14942_15_gram2_left := by decide +kernel

private def box14942_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_15_gram1_left 0 0 1 7 (55194638474759) true).map Grid.toRows)
private def box14942_15_gram2_right : Option (Grid 12) := box14942_15_gram2_rightRows.map Grid.ofRows
private theorem box14942_15_gram2_right_eq : splitChild? row14942Orientation.signs box14942_15_gram1_left 0 0 1 7 (55194638474759) true = box14942_15_gram2_right := by decide +kernel

private theorem box14942_15_gram3_run : box14942_15_gram2_left.bind (run row14942Orientation.signs 0 0x0) = box14942_15_gram2_left :=
  run_from_zero row14942Orientation.signs 0 box14942_15_gram2_left

private def box14942_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_15_gram2_left 0 0 3 4 (50928217492741) false).map Grid.toRows)
private def box14942_15_gram3_left : Option (Grid 12) := box14942_15_gram3_leftRows.map Grid.ofRows
private theorem box14942_15_gram3_left_eq : splitChild? row14942Orientation.signs box14942_15_gram2_left 0 0 3 4 (50928217492741) false = box14942_15_gram3_left := by decide +kernel

private def box14942_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_15_gram2_left 0 0 3 4 (50928217492741) true).map Grid.toRows)
private def box14942_15_gram3_right : Option (Grid 12) := box14942_15_gram3_rightRows.map Grid.ofRows
private theorem box14942_15_gram3_right_eq : splitChild? row14942Orientation.signs box14942_15_gram2_left 0 0 3 4 (50928217492741) true = box14942_15_gram3_right := by decide +kernel

private theorem box14942_15_gram4_run : box14942_15_gram3_left.bind (run row14942Orientation.signs 0 0x0) = box14942_15_gram3_left :=
  run_from_zero row14942Orientation.signs 0 box14942_15_gram3_left

private def box14942_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_15_gram3_left 0 0 1 7 (44474261025825) false).map Grid.toRows)
private def box14942_15_gram4_left : Option (Grid 12) := box14942_15_gram4_leftRows.map Grid.ofRows
private theorem box14942_15_gram4_left_eq : splitChild? row14942Orientation.signs box14942_15_gram3_left 0 0 1 7 (44474261025825) false = box14942_15_gram4_left := by decide +kernel

private def box14942_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_15_gram3_left 0 0 1 7 (44474261025825) true).map Grid.toRows)
private def box14942_15_gram4_right : Option (Grid 12) := box14942_15_gram4_rightRows.map Grid.ofRows
private theorem box14942_15_gram4_right_eq : splitChild? row14942Orientation.signs box14942_15_gram3_left 0 0 1 7 (44474261025825) true = box14942_15_gram4_right := by decide +kernel

private def box14942_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_15_gram4_left.bind (run row14942Orientation.signs 7 0xa143b987b38791738073b8717031))).map Grid.toRows)
private def box14942_15_gram5_run0 : Option (Grid 12) := box14942_15_gram5_run0Rows.map Grid.ofRows
private theorem box14942_15_gram5_run0_eq : (box14942_15_gram4_left.bind (run row14942Orientation.signs 7 0xa143b987b38791738073b8717031)) = box14942_15_gram5_run0 := by decide +kernel

private theorem box14942_15_gram5_run : box14942_15_gram4_left.bind (run row14942Orientation.signs 7 0xa143b987b38791738073b8717031) = box14942_15_gram5_run0 :=
  box14942_15_gram5_run0_eq

private def box14942_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_15_gram5_run0 0 0 3 4 (40402294723171) false).map Grid.toRows)
private def box14942_15_gram5_left : Option (Grid 12) := box14942_15_gram5_leftRows.map Grid.ofRows
private theorem box14942_15_gram5_left_eq : splitChild? row14942Orientation.signs box14942_15_gram5_run0 0 0 3 4 (40402294723171) false = box14942_15_gram5_left := by decide +kernel

private def box14942_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_15_gram5_run0 0 0 3 4 (40402294723171) true).map Grid.toRows)
private def box14942_15_gram5_right : Option (Grid 12) := box14942_15_gram5_rightRows.map Grid.ofRows
private theorem box14942_15_gram5_right_eq : splitChild? row14942Orientation.signs box14942_15_gram5_run0 0 0 3 4 (40402294723171) true = box14942_15_gram5_right := by decide +kernel

private def box14942_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_15_gram5_left.bind (run row14942Orientation.signs 16 0x91a7a197a193a7b4a3b4a791ba81a890a840a143a043a741a041843174314031))).map Grid.toRows)
private def box14942_15_gram6_run0 : Option (Grid 12) := box14942_15_gram6_run0Rows.map Grid.ofRows
private theorem box14942_15_gram6_run0_eq : (box14942_15_gram5_left.bind (run row14942Orientation.signs 16 0x91a7a197a193a7b4a3b4a791ba81a890a840a143a043a741a041843174314031)) = box14942_15_gram6_run0 := by decide +kernel

private theorem box14942_15_gram6_run : box14942_15_gram5_left.bind (run row14942Orientation.signs 16 0x91a7a197a193a7b4a3b4a791ba81a890a840a143a043a741a041843174314031) = box14942_15_gram6_run0 :=
  box14942_15_gram6_run0_eq

def box14942_15_gram6 : Tree 12 := .close 16 0x91a7a197a193a7b4a3b4a791ba81a890a840a143a043a741a041843174314031
private theorem box14942_15_gram6_checked : box14942_15_gram6.checkToFrom row14942Orientation.signs (fun _ => false) box14942_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box14942_15_gram6_run (by decide +kernel)

private def box14942_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_15_gram5_right.bind (run row14942Orientation.signs 13 0xb197b9a4ba81b971a890a895a09494839543a043a04194314031))).map Grid.toRows)
private def box14942_15_gram7_run0 : Option (Grid 12) := box14942_15_gram7_run0Rows.map Grid.ofRows
private theorem box14942_15_gram7_run0_eq : (box14942_15_gram5_right.bind (run row14942Orientation.signs 13 0xb197b9a4ba81b971a890a895a09494839543a043a04194314031)) = box14942_15_gram7_run0 := by decide +kernel

private theorem box14942_15_gram7_run : box14942_15_gram5_right.bind (run row14942Orientation.signs 13 0xb197b9a4ba81b971a890a895a09494839543a043a04194314031) = box14942_15_gram7_run0 :=
  box14942_15_gram7_run0_eq

def box14942_15_gram7 : Tree 12 := .close 13 0xb197b9a4ba81b971a890a895a09494839543a043a04194314031
private theorem box14942_15_gram7_checked : box14942_15_gram7.checkToFrom row14942Orientation.signs (fun _ => false) box14942_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box14942_15_gram7_run (by decide +kernel)

def box14942_15_gram5 : Tree 12 := .split 7 0xa143b987b38791738073b8717031 3 4 (40402294723171) box14942_15_gram6 box14942_15_gram7
private theorem box14942_15_gram5_checked : box14942_15_gram5.checkToFrom row14942Orientation.signs (fun _ => false) box14942_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box14942_15_gram5_run box14942_15_gram5_left_eq box14942_15_gram5_right_eq box14942_15_gram6_checked box14942_15_gram7_checked

private def box14942_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_15_gram4_right.bind (run row14942Orientation.signs 12 0xba42a14394b1b971b871b9878193917390738073b8717031))).map Grid.toRows)
private def box14942_15_gram8_run0 : Option (Grid 12) := box14942_15_gram8_run0Rows.map Grid.ofRows
private theorem box14942_15_gram8_run0_eq : (box14942_15_gram4_right.bind (run row14942Orientation.signs 12 0xba42a14394b1b971b871b9878193917390738073b8717031)) = box14942_15_gram8_run0 := by decide +kernel

private theorem box14942_15_gram8_run : box14942_15_gram4_right.bind (run row14942Orientation.signs 12 0xba42a14394b1b971b871b9878193917390738073b8717031) = box14942_15_gram8_run0 :=
  box14942_15_gram8_run0_eq

private def box14942_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_15_gram8_run0 0 0 3 4 (40402294723171) false).map Grid.toRows)
private def box14942_15_gram8_left : Option (Grid 12) := box14942_15_gram8_leftRows.map Grid.ofRows
private theorem box14942_15_gram8_left_eq : splitChild? row14942Orientation.signs box14942_15_gram8_run0 0 0 3 4 (40402294723171) false = box14942_15_gram8_left := by decide +kernel

private def box14942_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_15_gram8_run0 0 0 3 4 (40402294723171) true).map Grid.toRows)
private def box14942_15_gram8_right : Option (Grid 12) := box14942_15_gram8_rightRows.map Grid.ofRows
private theorem box14942_15_gram8_right_eq : splitChild? row14942Orientation.signs box14942_15_gram8_run0 0 0 3 4 (40402294723171) true = box14942_15_gram8_right := by decide +kernel

private def box14942_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_15_gram8_left.bind (run row14942Orientation.signs 32 0xb987b8a5ba85b9a4b584849394b1b97194a0a89091a7a097a7b4ba81a081a890a197a7b47493b543a143a043a791ba81a841a741b341a0419431843174314031))).map Grid.toRows)
private def box14942_15_gram9_run0 : Option (Grid 12) := box14942_15_gram9_run0Rows.map Grid.ofRows
private theorem box14942_15_gram9_run0_eq : (box14942_15_gram8_left.bind (run row14942Orientation.signs 32 0xb987b8a5ba85b9a4b584849394b1b97194a0a89091a7a097a7b4ba81a081a890a197a7b47493b543a143a043a791ba81a841a741b341a0419431843174314031)) = box14942_15_gram9_run0 := by decide +kernel

private theorem box14942_15_gram9_run : box14942_15_gram8_left.bind (run row14942Orientation.signs 32 0xb987b8a5ba85b9a4b584849394b1b97194a0a89091a7a097a7b4ba81a081a890a197a7b47493b543a143a043a791ba81a841a741b341a0419431843174314031) = box14942_15_gram9_run0 :=
  box14942_15_gram9_run0_eq

def box14942_15_gram9 : Tree 12 := .close 32 0xb987b8a5ba85b9a4b584849394b1b97194a0a89091a7a097a7b4ba81a081a890a197a7b47493b543a143a043a791ba81a841a741b341a0419431843174314031
private theorem box14942_15_gram9_checked : box14942_15_gram9.checkToFrom row14942Orientation.signs (fun _ => false) box14942_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box14942_15_gram9_run (by decide +kernel)

private def box14942_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_15_gram8_right.bind (run row14942Orientation.signs 3 0xb197b9a49431))).map Grid.toRows)
private def box14942_15_gram10_run0 : Option (Grid 12) := box14942_15_gram10_run0Rows.map Grid.ofRows
private theorem box14942_15_gram10_run0_eq : (box14942_15_gram8_right.bind (run row14942Orientation.signs 3 0xb197b9a49431)) = box14942_15_gram10_run0 := by decide +kernel

private theorem box14942_15_gram10_run : box14942_15_gram8_right.bind (run row14942Orientation.signs 3 0xb197b9a49431) = box14942_15_gram10_run0 :=
  box14942_15_gram10_run0_eq

def box14942_15_gram10 : Tree 12 := .close 3 0xb197b9a49431
private theorem box14942_15_gram10_checked : box14942_15_gram10.checkToFrom row14942Orientation.signs (fun _ => false) box14942_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box14942_15_gram10_run (by decide +kernel)

def box14942_15_gram8 : Tree 12 := .split 12 0xba42a14394b1b971b871b9878193917390738073b8717031 3 4 (40402294723171) box14942_15_gram9 box14942_15_gram10
private theorem box14942_15_gram8_checked : box14942_15_gram8.checkToFrom row14942Orientation.signs (fun _ => false) box14942_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box14942_15_gram8_run box14942_15_gram8_left_eq box14942_15_gram8_right_eq box14942_15_gram9_checked box14942_15_gram10_checked

def box14942_15_gram4 : Tree 12 := .split 0 0x0 1 7 (44474261025825) box14942_15_gram5 box14942_15_gram8
private theorem box14942_15_gram4_checked : box14942_15_gram4.checkToFrom row14942Orientation.signs (fun _ => false) box14942_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box14942_15_gram4_run box14942_15_gram4_left_eq box14942_15_gram4_right_eq box14942_15_gram5_checked box14942_15_gram8_checked

private def box14942_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_15_gram3_right.bind (run row14942Orientation.signs 3 0x432042104031))).map Grid.toRows)
private def box14942_15_gram11_run0 : Option (Grid 12) := box14942_15_gram11_run0Rows.map Grid.ofRows
private theorem box14942_15_gram11_run0_eq : (box14942_15_gram3_right.bind (run row14942Orientation.signs 3 0x432042104031)) = box14942_15_gram11_run0 := by decide +kernel

private theorem box14942_15_gram11_run : box14942_15_gram3_right.bind (run row14942Orientation.signs 3 0x432042104031) = box14942_15_gram11_run0 :=
  box14942_15_gram11_run0_eq

def box14942_15_gram11 : Tree 12 := .close 3 0x432042104031
private theorem box14942_15_gram11_checked : box14942_15_gram11.checkToFrom row14942Orientation.signs (fun _ => false) box14942_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box14942_15_gram11_run (by decide +kernel)

def box14942_15_gram3 : Tree 12 := .split 0 0x0 3 4 (50928217492741) box14942_15_gram4 box14942_15_gram11
private theorem box14942_15_gram3_checked : box14942_15_gram3.checkToFrom row14942Orientation.signs (fun _ => false) box14942_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box14942_15_gram3_run box14942_15_gram3_left_eq box14942_15_gram3_right_eq box14942_15_gram4_checked box14942_15_gram11_checked

private def box14942_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_15_gram2_right.bind (run row14942Orientation.signs 10 0xb983b973b381b87181939173b073907380737031))).map Grid.toRows)
private def box14942_15_gram12_run0 : Option (Grid 12) := box14942_15_gram12_run0Rows.map Grid.ofRows
private theorem box14942_15_gram12_run0_eq : (box14942_15_gram2_right.bind (run row14942Orientation.signs 10 0xb983b973b381b87181939173b073907380737031)) = box14942_15_gram12_run0 := by decide +kernel

private theorem box14942_15_gram12_run : box14942_15_gram2_right.bind (run row14942Orientation.signs 10 0xb983b973b381b87181939173b073907380737031) = box14942_15_gram12_run0 :=
  box14942_15_gram12_run0_eq

private def box14942_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_15_gram12_run0 0 0 3 4 (50928217492741) false).map Grid.toRows)
private def box14942_15_gram12_left : Option (Grid 12) := box14942_15_gram12_leftRows.map Grid.ofRows
private theorem box14942_15_gram12_left_eq : splitChild? row14942Orientation.signs box14942_15_gram12_run0 0 0 3 4 (50928217492741) false = box14942_15_gram12_left := by decide +kernel

private def box14942_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_15_gram12_run0 0 0 3 4 (50928217492741) true).map Grid.toRows)
private def box14942_15_gram12_right : Option (Grid 12) := box14942_15_gram12_rightRows.map Grid.ofRows
private theorem box14942_15_gram12_right_eq : splitChild? row14942Orientation.signs box14942_15_gram12_run0 0 0 3 4 (50928217492741) true = box14942_15_gram12_right := by decide +kernel

private def box14942_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_15_gram12_left.bind (run row14942Orientation.signs 11 0xa798a890a0417493a143a043a841a341943184314031))).map Grid.toRows)
private def box14942_15_gram13_run0 : Option (Grid 12) := box14942_15_gram13_run0Rows.map Grid.ofRows
private theorem box14942_15_gram13_run0_eq : (box14942_15_gram12_left.bind (run row14942Orientation.signs 11 0xa798a890a0417493a143a043a841a341943184314031)) = box14942_15_gram13_run0 := by decide +kernel

private theorem box14942_15_gram13_run : box14942_15_gram12_left.bind (run row14942Orientation.signs 11 0xa798a890a0417493a143a043a841a341943184314031) = box14942_15_gram13_run0 :=
  box14942_15_gram13_run0_eq

private def box14942_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_15_gram13_run0 0 0 1 7 (65915015923693) false).map Grid.toRows)
private def box14942_15_gram13_left : Option (Grid 12) := box14942_15_gram13_leftRows.map Grid.ofRows
private theorem box14942_15_gram13_left_eq : splitChild? row14942Orientation.signs box14942_15_gram13_run0 0 0 1 7 (65915015923693) false = box14942_15_gram13_left := by decide +kernel

private def box14942_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_15_gram13_run0 0 0 1 7 (65915015923693) true).map Grid.toRows)
private def box14942_15_gram13_right : Option (Grid 12) := box14942_15_gram13_rightRows.map Grid.ofRows
private theorem box14942_15_gram13_right_eq : splitChild? row14942Orientation.signs box14942_15_gram13_run0 0 0 1 7 (65915015923693) true = box14942_15_gram13_right := by decide +kernel

private def box14942_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_15_gram13_left.bind (run row14942Orientation.signs 10 0xa791ba81a890b081a081b971b871903181939173))).map Grid.toRows)
private def box14942_15_gram14_run0 : Option (Grid 12) := box14942_15_gram14_run0Rows.map Grid.ofRows
private theorem box14942_15_gram14_run0_eq : (box14942_15_gram13_left.bind (run row14942Orientation.signs 10 0xa791ba81a890b081a081b971b871903181939173)) = box14942_15_gram14_run0 := by decide +kernel

private theorem box14942_15_gram14_run : box14942_15_gram13_left.bind (run row14942Orientation.signs 10 0xa791ba81a890b081a081b971b871903181939173) = box14942_15_gram14_run0 :=
  box14942_15_gram14_run0_eq

private def box14942_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_15_gram14_run0 0 0 3 4 (40402294723171) false).map Grid.toRows)
private def box14942_15_gram14_left : Option (Grid 12) := box14942_15_gram14_leftRows.map Grid.ofRows
private theorem box14942_15_gram14_left_eq : splitChild? row14942Orientation.signs box14942_15_gram14_run0 0 0 3 4 (40402294723171) false = box14942_15_gram14_left := by decide +kernel

private def box14942_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_15_gram14_run0 0 0 3 4 (40402294723171) true).map Grid.toRows)
private def box14942_15_gram14_right : Option (Grid 12) := box14942_15_gram14_rightRows.map Grid.ofRows
private theorem box14942_15_gram14_right_eq : splitChild? row14942Orientation.signs box14942_15_gram14_run0 0 0 3 4 (40402294723171) true = box14942_15_gram14_right := by decide +kernel

private def box14942_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_15_gram14_left.bind (run row14942Orientation.signs 8 0x83a9a397a7b4a3b4b394749394317431))).map Grid.toRows)
private def box14942_15_gram15_run0 : Option (Grid 12) := box14942_15_gram15_run0Rows.map Grid.ofRows
private theorem box14942_15_gram15_run0_eq : (box14942_15_gram14_left.bind (run row14942Orientation.signs 8 0x83a9a397a7b4a3b4b394749394317431)) = box14942_15_gram15_run0 := by decide +kernel

private theorem box14942_15_gram15_run : box14942_15_gram14_left.bind (run row14942Orientation.signs 8 0x83a9a397a7b4a3b4b394749394317431) = box14942_15_gram15_run0 :=
  box14942_15_gram15_run0_eq

def box14942_15_gram15 : Tree 12 := .close 8 0x83a9a397a7b4a3b4b394749394317431
private theorem box14942_15_gram15_checked : box14942_15_gram15.checkToFrom row14942Orientation.signs (fun _ => false) box14942_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box14942_15_gram15_run (by decide +kernel)

private def box14942_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_15_gram14_right.bind (run row14942Orientation.signs 3 0xb097b9a49431))).map Grid.toRows)
private def box14942_15_gram16_run0 : Option (Grid 12) := box14942_15_gram16_run0Rows.map Grid.ofRows
private theorem box14942_15_gram16_run0_eq : (box14942_15_gram14_right.bind (run row14942Orientation.signs 3 0xb097b9a49431)) = box14942_15_gram16_run0 := by decide +kernel

private theorem box14942_15_gram16_run : box14942_15_gram14_right.bind (run row14942Orientation.signs 3 0xb097b9a49431) = box14942_15_gram16_run0 :=
  box14942_15_gram16_run0_eq

def box14942_15_gram16 : Tree 12 := .close 3 0xb097b9a49431
private theorem box14942_15_gram16_checked : box14942_15_gram16.checkToFrom row14942Orientation.signs (fun _ => false) box14942_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box14942_15_gram16_run (by decide +kernel)

def box14942_15_gram14 : Tree 12 := .split 10 0xa791ba81a890b081a081b971b871903181939173 3 4 (40402294723171) box14942_15_gram15 box14942_15_gram16
private theorem box14942_15_gram14_checked : box14942_15_gram14.checkToFrom row14942Orientation.signs (fun _ => false) box14942_15_gram13_left = true :=
  Tree.checkToFrom_split_eq box14942_15_gram14_run box14942_15_gram14_left_eq box14942_15_gram14_right_eq box14942_15_gram15_checked box14942_15_gram16_checked

private def box14942_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_15_gram13_right.bind (run row14942Orientation.signs 32 0xb3a2ba62ba81a281b27172a0a89021308210321021a8a398a197a097a2b6b2a6a7b474937491ba81a081b37194a082a0a890b270213082103210a197a097b387a2b6a7b47493ba91a7917491a0914091b081a081b971b87194312180b27021707230a197a7b48193917390738073a791ba81b08174317031))).map Grid.toRows)
private def box14942_15_gram17_run0 : Option (Grid 12) := box14942_15_gram17_run0Rows.map Grid.ofRows
private theorem box14942_15_gram17_run0_eq : (box14942_15_gram13_right.bind (run row14942Orientation.signs 32 0xb3a2ba62ba81a281b27172a0a89021308210321021a8a398a197a097a2b6b2a6a7b474937491ba81a081b37194a082a0a890b270213082103210a197a097b387a2b6a7b47493ba91a7917491a0914091b081a081b971b87194312180b27021707230a197a7b48193917390738073a791ba81b08174317031)) = box14942_15_gram17_run0 := by decide +kernel

private def box14942_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_15_gram17_run0.bind (run row14942Orientation.signs 28 0xb3a2ba62ba81a281b27172a0a89021308210321021a8a398a197a097a2b6b2a6a7b474937491ba81a081b37194a082a0a890b27021308210))).map Grid.toRows)
private def box14942_15_gram17_run32 : Option (Grid 12) := box14942_15_gram17_run32Rows.map Grid.ofRows
private theorem box14942_15_gram17_run32_eq : (box14942_15_gram17_run0.bind (run row14942Orientation.signs 28 0xb3a2ba62ba81a281b27172a0a89021308210321021a8a398a197a097a2b6b2a6a7b474937491ba81a081b37194a082a0a890b27021308210)) = box14942_15_gram17_run32 := by decide +kernel

private theorem box14942_15_gram17_run : box14942_15_gram13_right.bind (run row14942Orientation.signs 60 0xb3a2ba62ba81a281b27172a0a89021308210321021a8a398a197a097a2b6b2a6a7b474937491ba81a081b37194a082a0a890b270213082103210a197a097b387a2b6a7b47493ba91a7917491a0914091b081a081b971b87194312180b27021707230a197a7b48193917390738073a791ba81b08174317031) = box14942_15_gram17_run32 :=
  run_from_eq row14942Orientation.signs 32 28 0xb3a2ba62ba81a281b27172a0a89021308210321021a8a398a197a097a2b6b2a6a7b474937491ba81a081b37194a082a0a890b270213082103210a197a097b387a2b6a7b47493ba91a7917491a0914091b081a081b971b87194312180b27021707230a197a7b48193917390738073a791ba81b08174317031 box14942_15_gram17_run0_eq (box14942_15_gram17_run32_eq)

def box14942_15_gram17 : Tree 12 := .close 60 0xb3a2ba62ba81a281b27172a0a89021308210321021a8a398a197a097a2b6b2a6a7b474937491ba81a081b37194a082a0a890b270213082103210a197a097b387a2b6a7b47493ba91a7917491a0914091b081a081b971b87194312180b27021707230a197a7b48193917390738073a791ba81b08174317031
private theorem box14942_15_gram17_checked : box14942_15_gram17.checkToFrom row14942Orientation.signs (fun _ => false) box14942_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box14942_15_gram17_run (by decide +kernel)

def box14942_15_gram13 : Tree 12 := .split 11 0xa798a890a0417493a143a043a841a341943184314031 1 7 (65915015923693) box14942_15_gram14 box14942_15_gram17
private theorem box14942_15_gram13_checked : box14942_15_gram13.checkToFrom row14942Orientation.signs (fun _ => false) box14942_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box14942_15_gram13_run box14942_15_gram13_left_eq box14942_15_gram13_right_eq box14942_15_gram14_checked box14942_15_gram17_checked

private def box14942_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_15_gram12_right.bind (run row14942Orientation.signs 3 0x432042104031))).map Grid.toRows)
private def box14942_15_gram18_run0 : Option (Grid 12) := box14942_15_gram18_run0Rows.map Grid.ofRows
private theorem box14942_15_gram18_run0_eq : (box14942_15_gram12_right.bind (run row14942Orientation.signs 3 0x432042104031)) = box14942_15_gram18_run0 := by decide +kernel

private theorem box14942_15_gram18_run : box14942_15_gram12_right.bind (run row14942Orientation.signs 3 0x432042104031) = box14942_15_gram18_run0 :=
  box14942_15_gram18_run0_eq

def box14942_15_gram18 : Tree 12 := .close 3 0x432042104031
private theorem box14942_15_gram18_checked : box14942_15_gram18.checkToFrom row14942Orientation.signs (fun _ => false) box14942_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box14942_15_gram18_run (by decide +kernel)

def box14942_15_gram12 : Tree 12 := .split 10 0xb983b973b381b87181939173b073907380737031 3 4 (50928217492741) box14942_15_gram13 box14942_15_gram18
private theorem box14942_15_gram12_checked : box14942_15_gram12.checkToFrom row14942Orientation.signs (fun _ => false) box14942_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box14942_15_gram12_run box14942_15_gram12_left_eq box14942_15_gram12_right_eq box14942_15_gram13_checked box14942_15_gram18_checked

def box14942_15_gram2 : Tree 12 := .split 0 0x0 1 7 (55194638474759) box14942_15_gram3 box14942_15_gram12
private theorem box14942_15_gram2_checked : box14942_15_gram2.checkToFrom row14942Orientation.signs (fun _ => false) box14942_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box14942_15_gram2_run box14942_15_gram2_left_eq box14942_15_gram2_right_eq box14942_15_gram3_checked box14942_15_gram12_checked

private def box14942_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_15_gram1_right.bind (run row14942Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box14942_15_gram19_run0 : Option (Grid 12) := box14942_15_gram19_run0Rows.map Grid.ofRows
private theorem box14942_15_gram19_run0_eq : (box14942_15_gram1_right.bind (run row14942Orientation.signs 2 0x43204031)) = box14942_15_gram19_run0 := by decide +kernel

private theorem box14942_15_gram19_run : box14942_15_gram1_right.bind (run row14942Orientation.signs 2 0x43204031) = box14942_15_gram19_run0 :=
  box14942_15_gram19_run0_eq

def box14942_15_gram19 : Tree 12 := .close 2 0x43204031
private theorem box14942_15_gram19_checked : box14942_15_gram19.checkToFrom row14942Orientation.signs (fun _ => false) box14942_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box14942_15_gram19_run (by decide +kernel)

def box14942_15_gram1 : Tree 12 := .split 0 0x0 3 4 (71980063031881) box14942_15_gram2 box14942_15_gram19
private theorem box14942_15_gram1_checked : box14942_15_gram1.checkToFrom row14942Orientation.signs (fun _ => false) box14942_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box14942_15_gram1_run box14942_15_gram1_left_eq box14942_15_gram1_right_eq box14942_15_gram2_checked box14942_15_gram19_checked

private def box14942_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_15_gram0_right.bind (run row14942Orientation.signs 1 0x3041))).map Grid.toRows)
private def box14942_15_gram20_run0 : Option (Grid 12) := box14942_15_gram20_run0Rows.map Grid.ofRows
private theorem box14942_15_gram20_run0_eq : (box14942_15_gram0_right.bind (run row14942Orientation.signs 1 0x3041)) = box14942_15_gram20_run0 := by decide +kernel

private theorem box14942_15_gram20_run : box14942_15_gram0_right.bind (run row14942Orientation.signs 1 0x3041) = box14942_15_gram20_run0 :=
  box14942_15_gram20_run0_eq

def box14942_15_gram20 : Tree 12 := .close 1 0x3041
private theorem box14942_15_gram20_checked : box14942_15_gram20.checkToFrom row14942Orientation.signs (fun _ => false) box14942_15_gram0_right = true :=
  Tree.checkToFrom_close_eq box14942_15_gram20_run (by decide +kernel)

def box14942_15_gram0 : Tree 12 := .split 4 0x213082a532a54253 3 4 (114083754110161) box14942_15_gram1 box14942_15_gram20
private theorem box14942_15_gram0_checked : box14942_15_gram0.checkToFrom row14942Orientation.signs (fun _ => false) box14942_15_start = true :=
  Tree.checkToFrom_split_eq box14942_15_gram0_run box14942_15_gram0_left_eq box14942_15_gram0_right_eq box14942_15_gram1_checked box14942_15_gram20_checked

def box14942_15 : CoherenceTree 12 := .box box14942_15_gram0

theorem box14942_15_checked : box14942_15.withAngles row14942Pattern row14942Orientation.signs row14942Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14942Pattern) (s := row14942Orientation.signs) (cuts := row14942Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box14942_15_gram0)
    box14942_15_start_eq box14942_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

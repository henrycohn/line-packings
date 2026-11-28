module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box14.Bounds

/-! # Gram checks for row 11133 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11133_14_gram24_run : box11133_14_gram2_right.bind (run row11133Orientation.signs 0 0x0) = box11133_14_gram2_right :=
  run_from_zero row11133Orientation.signs 0 box11133_14_gram2_right

private def box11133_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram2_right 0 0 3 4 (67173165541299) false).map Grid.toRows)
private def box11133_14_gram24_left : Option (Grid 12) := box11133_14_gram24_leftRows.map Grid.ofRows
private theorem box11133_14_gram24_left_eq : splitChild? row11133Orientation.signs box11133_14_gram2_right 0 0 3 4 (67173165541299) false = box11133_14_gram24_left := by decide +kernel

private def box11133_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram2_right 0 0 3 4 (67173165541299) true).map Grid.toRows)
private def box11133_14_gram24_right : Option (Grid 12) := box11133_14_gram24_rightRows.map Grid.ofRows
private theorem box11133_14_gram24_right_eq : splitChild? row11133Orientation.signs box11133_14_gram2_right 0 0 3 4 (67173165541299) true = box11133_14_gram24_right := by decide +kernel

private theorem box11133_14_gram25_run : box11133_14_gram24_left.bind (run row11133Orientation.signs 0 0x0) = box11133_14_gram24_left :=
  run_from_zero row11133Orientation.signs 0 box11133_14_gram24_left

private def box11133_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram24_left 0 0 3 6 (91302213281259) false).map Grid.toRows)
private def box11133_14_gram25_left : Option (Grid 12) := box11133_14_gram25_leftRows.map Grid.ofRows
private theorem box11133_14_gram25_left_eq : splitChild? row11133Orientation.signs box11133_14_gram24_left 0 0 3 6 (91302213281259) false = box11133_14_gram25_left := by decide +kernel

private def box11133_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram24_left 0 0 3 6 (91302213281259) true).map Grid.toRows)
private def box11133_14_gram25_right : Option (Grid 12) := box11133_14_gram25_rightRows.map Grid.ofRows
private theorem box11133_14_gram25_right_eq : splitChild? row11133Orientation.signs box11133_14_gram24_left 0 0 3 6 (91302213281259) true = box11133_14_gram25_right := by decide +kernel

private theorem box11133_14_gram26_run : box11133_14_gram25_left.bind (run row11133Orientation.signs 0 0x0) = box11133_14_gram25_left :=
  run_from_zero row11133Orientation.signs 0 box11133_14_gram25_left

private def box11133_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram25_left 0 0 3 4 (47975763900004) false).map Grid.toRows)
private def box11133_14_gram26_left : Option (Grid 12) := box11133_14_gram26_leftRows.map Grid.ofRows
private theorem box11133_14_gram26_left_eq : splitChild? row11133Orientation.signs box11133_14_gram25_left 0 0 3 4 (47975763900004) false = box11133_14_gram26_left := by decide +kernel

private def box11133_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram25_left 0 0 3 4 (47975763900004) true).map Grid.toRows)
private def box11133_14_gram26_right : Option (Grid 12) := box11133_14_gram26_rightRows.map Grid.ofRows
private theorem box11133_14_gram26_right_eq : splitChild? row11133Orientation.signs box11133_14_gram25_left 0 0 3 4 (47975763900004) true = box11133_14_gram26_right := by decide +kernel

private theorem box11133_14_gram27_run : box11133_14_gram26_left.bind (run row11133Orientation.signs 0 0x0) = box11133_14_gram26_left :=
  run_from_zero row11133Orientation.signs 0 box11133_14_gram26_left

private def box11133_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram26_left 0 0 3 6 (80881571444167) false).map Grid.toRows)
private def box11133_14_gram27_left : Option (Grid 12) := box11133_14_gram27_leftRows.map Grid.ofRows
private theorem box11133_14_gram27_left_eq : splitChild? row11133Orientation.signs box11133_14_gram26_left 0 0 3 6 (80881571444167) false = box11133_14_gram27_left := by decide +kernel

private def box11133_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram26_left 0 0 3 6 (80881571444167) true).map Grid.toRows)
private def box11133_14_gram27_right : Option (Grid 12) := box11133_14_gram27_rightRows.map Grid.ofRows
private theorem box11133_14_gram27_right_eq : splitChild? row11133Orientation.signs box11133_14_gram26_left 0 0 3 6 (80881571444167) true = box11133_14_gram27_right := by decide +kernel

private theorem box11133_14_gram28_run : box11133_14_gram27_left.bind (run row11133Orientation.signs 0 0x0) = box11133_14_gram27_left :=
  run_from_zero row11133Orientation.signs 0 box11133_14_gram27_left

private def box11133_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram27_left 0 0 3 4 (38377063079357) false).map Grid.toRows)
private def box11133_14_gram28_left : Option (Grid 12) := box11133_14_gram28_leftRows.map Grid.ofRows
private theorem box11133_14_gram28_left_eq : splitChild? row11133Orientation.signs box11133_14_gram27_left 0 0 3 4 (38377063079357) false = box11133_14_gram28_left := by decide +kernel

private def box11133_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram27_left 0 0 3 4 (38377063079357) true).map Grid.toRows)
private def box11133_14_gram28_right : Option (Grid 12) := box11133_14_gram28_rightRows.map Grid.ofRows
private theorem box11133_14_gram28_right_eq : splitChild? row11133Orientation.signs box11133_14_gram27_left 0 0 3 4 (38377063079357) true = box11133_14_gram28_right := by decide +kernel

private def box11133_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram28_left.bind (run row11133Orientation.signs 8 0x632032b4b38484936031b2a59364a243))).map Grid.toRows)
private def box11133_14_gram29_run0 : Option (Grid 12) := box11133_14_gram29_run0Rows.map Grid.ofRows
private theorem box11133_14_gram29_run0_eq : (box11133_14_gram28_left.bind (run row11133Orientation.signs 8 0x632032b4b38484936031b2a59364a243)) = box11133_14_gram29_run0 := by decide +kernel

private theorem box11133_14_gram29_run : box11133_14_gram28_left.bind (run row11133Orientation.signs 8 0x632032b4b38484936031b2a59364a243) = box11133_14_gram29_run0 :=
  box11133_14_gram29_run0_eq

def box11133_14_gram29 : Tree 12 := .close 8 0x632032b4b38484936031b2a59364a243
private theorem box11133_14_gram29_checked : box11133_14_gram29.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box11133_14_gram29_run (by decide +kernel)

private def box11133_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram28_right.bind (run row11133Orientation.signs 8 0xb3848493b3423240b2a59364a2434031))).map Grid.toRows)
private def box11133_14_gram30_run0 : Option (Grid 12) := box11133_14_gram30_run0Rows.map Grid.ofRows
private theorem box11133_14_gram30_run0_eq : (box11133_14_gram28_right.bind (run row11133Orientation.signs 8 0xb3848493b3423240b2a59364a2434031)) = box11133_14_gram30_run0 := by decide +kernel

private theorem box11133_14_gram30_run : box11133_14_gram28_right.bind (run row11133Orientation.signs 8 0xb3848493b3423240b2a59364a2434031) = box11133_14_gram30_run0 :=
  box11133_14_gram30_run0_eq

def box11133_14_gram30 : Tree 12 := .close 8 0xb3848493b3423240b2a59364a2434031
private theorem box11133_14_gram30_checked : box11133_14_gram30.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box11133_14_gram30_run (by decide +kernel)

def box11133_14_gram28 : Tree 12 := .split 0 0x0 3 4 (38377063079357) box11133_14_gram29 box11133_14_gram30
private theorem box11133_14_gram28_checked : box11133_14_gram28.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram27_left = true :=
  Tree.checkToFrom_split_eq box11133_14_gram28_run box11133_14_gram28_left_eq box11133_14_gram28_right_eq box11133_14_gram29_checked box11133_14_gram30_checked

private theorem box11133_14_gram31_run : box11133_14_gram27_right.bind (run row11133Orientation.signs 0 0x0) = box11133_14_gram27_right :=
  run_from_zero row11133Orientation.signs 0 box11133_14_gram27_right

private def box11133_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram27_right 0 0 3 4 (38377063079357) false).map Grid.toRows)
private def box11133_14_gram31_left : Option (Grid 12) := box11133_14_gram31_leftRows.map Grid.ofRows
private theorem box11133_14_gram31_left_eq : splitChild? row11133Orientation.signs box11133_14_gram27_right 0 0 3 4 (38377063079357) false = box11133_14_gram31_left := by decide +kernel

private def box11133_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram27_right 0 0 3 4 (38377063079357) true).map Grid.toRows)
private def box11133_14_gram31_right : Option (Grid 12) := box11133_14_gram31_rightRows.map Grid.ofRows
private theorem box11133_14_gram31_right_eq : splitChild? row11133Orientation.signs box11133_14_gram27_right 0 0 3 4 (38377063079357) true = box11133_14_gram31_right := by decide +kernel

private def box11133_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram31_left.bind (run row11133Orientation.signs 13 0x326442b33261213032b4b3848493b3423240b2a59364a2434031))).map Grid.toRows)
private def box11133_14_gram32_run0 : Option (Grid 12) := box11133_14_gram32_run0Rows.map Grid.ofRows
private theorem box11133_14_gram32_run0_eq : (box11133_14_gram31_left.bind (run row11133Orientation.signs 13 0x326442b33261213032b4b3848493b3423240b2a59364a2434031)) = box11133_14_gram32_run0 := by decide +kernel

private theorem box11133_14_gram32_run : box11133_14_gram31_left.bind (run row11133Orientation.signs 13 0x326442b33261213032b4b3848493b3423240b2a59364a2434031) = box11133_14_gram32_run0 :=
  box11133_14_gram32_run0_eq

def box11133_14_gram32 : Tree 12 := .close 13 0x326442b33261213032b4b3848493b3423240b2a59364a2434031
private theorem box11133_14_gram32_checked : box11133_14_gram32.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box11133_14_gram32_run (by decide +kernel)

private def box11133_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram31_right.bind (run row11133Orientation.signs 8 0x43b88493b3423240b2a59364a2434031))).map Grid.toRows)
private def box11133_14_gram33_run0 : Option (Grid 12) := box11133_14_gram33_run0Rows.map Grid.ofRows
private theorem box11133_14_gram33_run0_eq : (box11133_14_gram31_right.bind (run row11133Orientation.signs 8 0x43b88493b3423240b2a59364a2434031)) = box11133_14_gram33_run0 := by decide +kernel

private theorem box11133_14_gram33_run : box11133_14_gram31_right.bind (run row11133Orientation.signs 8 0x43b88493b3423240b2a59364a2434031) = box11133_14_gram33_run0 :=
  box11133_14_gram33_run0_eq

def box11133_14_gram33 : Tree 12 := .close 8 0x43b88493b3423240b2a59364a2434031
private theorem box11133_14_gram33_checked : box11133_14_gram33.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box11133_14_gram33_run (by decide +kernel)

def box11133_14_gram31 : Tree 12 := .split 0 0x0 3 4 (38377063079357) box11133_14_gram32 box11133_14_gram33
private theorem box11133_14_gram31_checked : box11133_14_gram31.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram27_right = true :=
  Tree.checkToFrom_split_eq box11133_14_gram31_run box11133_14_gram31_left_eq box11133_14_gram31_right_eq box11133_14_gram32_checked box11133_14_gram33_checked

def box11133_14_gram27 : Tree 12 := .split 0 0x0 3 6 (80881571444167) box11133_14_gram28 box11133_14_gram31
private theorem box11133_14_gram27_checked : box11133_14_gram27.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram26_left = true :=
  Tree.checkToFrom_split_eq box11133_14_gram27_run box11133_14_gram27_left_eq box11133_14_gram27_right_eq box11133_14_gram28_checked box11133_14_gram31_checked

private def box11133_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram26_right.bind (run row11133Orientation.signs 16 0x3240b2a5b243a243a0427432726342639243b043b3423240b2a59364a2434031))).map Grid.toRows)
private def box11133_14_gram34_run0 : Option (Grid 12) := box11133_14_gram34_run0Rows.map Grid.ofRows
private theorem box11133_14_gram34_run0_eq : (box11133_14_gram26_right.bind (run row11133Orientation.signs 16 0x3240b2a5b243a243a0427432726342639243b043b3423240b2a59364a2434031)) = box11133_14_gram34_run0 := by decide +kernel

private theorem box11133_14_gram34_run : box11133_14_gram26_right.bind (run row11133Orientation.signs 16 0x3240b2a5b243a243a0427432726342639243b043b3423240b2a59364a2434031) = box11133_14_gram34_run0 :=
  box11133_14_gram34_run0_eq

private def box11133_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram34_run0 0 0 3 6 (80881571444167) false).map Grid.toRows)
private def box11133_14_gram34_left : Option (Grid 12) := box11133_14_gram34_leftRows.map Grid.ofRows
private theorem box11133_14_gram34_left_eq : splitChild? row11133Orientation.signs box11133_14_gram34_run0 0 0 3 6 (80881571444167) false = box11133_14_gram34_left := by decide +kernel

private def box11133_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram34_run0 0 0 3 6 (80881571444167) true).map Grid.toRows)
private def box11133_14_gram34_right : Option (Grid 12) := box11133_14_gram34_rightRows.map Grid.ofRows
private theorem box11133_14_gram34_right_eq : splitChild? row11133Orientation.signs box11133_14_gram34_run0 0 0 3 6 (80881571444167) true = box11133_14_gram34_right := by decide +kernel

private def box11133_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram34_left.bind (run row11133Orientation.signs 25 0xb653b6435362b632653253bab398b943b643b2435362b342653253bab398b9a7b2a5a243b742a34297649364746372634263))).map Grid.toRows)
private def box11133_14_gram35_run0 : Option (Grid 12) := box11133_14_gram35_run0Rows.map Grid.ofRows
private theorem box11133_14_gram35_run0_eq : (box11133_14_gram34_left.bind (run row11133Orientation.signs 25 0xb653b6435362b632653253bab398b943b643b2435362b342653253bab398b9a7b2a5a243b742a34297649364746372634263)) = box11133_14_gram35_run0 := by decide +kernel

private theorem box11133_14_gram35_run : box11133_14_gram34_left.bind (run row11133Orientation.signs 25 0xb653b6435362b632653253bab398b943b643b2435362b342653253bab398b9a7b2a5a243b742a34297649364746372634263) = box11133_14_gram35_run0 :=
  box11133_14_gram35_run0_eq

def box11133_14_gram35 : Tree 12 := .close 25 0xb653b6435362b632653253bab398b943b643b2435362b342653253bab398b9a7b2a5a243b742a34297649364746372634263
private theorem box11133_14_gram35_checked : box11133_14_gram35.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box11133_14_gram35_run (by decide +kernel)

private def box11133_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram34_right.bind (run row11133Orientation.signs 32 0xa3b993b8b398a398b9a7b3a553b4a9649764a673a643a3b2b7a274a254a25362a34265325432a8b0b980a84093b8b398a097a2b5b2a553b454637263a253b943b243b043804353629062b342a342b0426532543284b0324053bab398b9a7b2a59264849342637063a243b043904353629062b742b342a342b04260313240976493647463726342636543614360435362))).map Grid.toRows)
private def box11133_14_gram36_run0 : Option (Grid 12) := box11133_14_gram36_run0Rows.map Grid.ofRows
private theorem box11133_14_gram36_run0_eq : (box11133_14_gram34_right.bind (run row11133Orientation.signs 32 0xa3b993b8b398a398b9a7b3a553b4a9649764a673a643a3b2b7a274a254a25362a34265325432a8b0b980a84093b8b398a097a2b5b2a553b454637263a253b943b243b043804353629062b342a342b0426532543284b0324053bab398b9a7b2a59264849342637063a243b043904353629062b742b342a342b04260313240976493647463726342636543614360435362)) = box11133_14_gram36_run0 := by decide +kernel

private def box11133_14_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram36_run0.bind (run row11133Orientation.signs 32 0xa3b993b8b398a398b9a7b3a553b4a9649764a673a643a3b2b7a274a254a25362a34265325432a8b0b980a84093b8b398a097a2b5b2a553b454637263a253b943b243b043804353629062b342a342b042))).map Grid.toRows)
private def box11133_14_gram36_run32 : Option (Grid 12) := box11133_14_gram36_run32Rows.map Grid.ofRows
private theorem box11133_14_gram36_run32_eq : (box11133_14_gram36_run0.bind (run row11133Orientation.signs 32 0xa3b993b8b398a398b9a7b3a553b4a9649764a673a643a3b2b7a274a254a25362a34265325432a8b0b980a84093b8b398a097a2b5b2a553b454637263a253b943b243b043804353629062b342a342b042)) = box11133_14_gram36_run32 := by decide +kernel

private def box11133_14_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram36_run32.bind (run row11133Orientation.signs 8 0xa3b993b8b398a398b9a7b3a553b4a964))).map Grid.toRows)
private def box11133_14_gram36_run64 : Option (Grid 12) := box11133_14_gram36_run64Rows.map Grid.ofRows
private theorem box11133_14_gram36_run64_eq : (box11133_14_gram36_run32.bind (run row11133Orientation.signs 8 0xa3b993b8b398a398b9a7b3a553b4a964)) = box11133_14_gram36_run64 := by decide +kernel

private theorem box11133_14_gram36_run : box11133_14_gram34_right.bind (run row11133Orientation.signs 72 0xa3b993b8b398a398b9a7b3a553b4a9649764a673a643a3b2b7a274a254a25362a34265325432a8b0b980a84093b8b398a097a2b5b2a553b454637263a253b943b243b043804353629062b342a342b0426532543284b0324053bab398b9a7b2a59264849342637063a243b043904353629062b742b342a342b04260313240976493647463726342636543614360435362) = box11133_14_gram36_run64 :=
  run_from_eq row11133Orientation.signs 32 40 0xa3b993b8b398a398b9a7b3a553b4a9649764a673a643a3b2b7a274a254a25362a34265325432a8b0b980a84093b8b398a097a2b5b2a553b454637263a253b943b243b043804353629062b342a342b0426532543284b0324053bab398b9a7b2a59264849342637063a243b043904353629062b742b342a342b04260313240976493647463726342636543614360435362 box11133_14_gram36_run0_eq (run_from_eq row11133Orientation.signs 32 8 0xa3b993b8b398a398b9a7b3a553b4a9649764a673a643a3b2b7a274a254a25362a34265325432a8b0b980a84093b8b398a097a2b5b2a553b454637263a253b943b243b043804353629062b342a342b042 box11133_14_gram36_run32_eq (box11133_14_gram36_run64_eq))

def box11133_14_gram36 : Tree 12 := .close 72 0xa3b993b8b398a398b9a7b3a553b4a9649764a673a643a3b2b7a274a254a25362a34265325432a8b0b980a84093b8b398a097a2b5b2a553b454637263a253b943b243b043804353629062b342a342b0426532543284b0324053bab398b9a7b2a59264849342637063a243b043904353629062b742b342a342b04260313240976493647463726342636543614360435362
private theorem box11133_14_gram36_checked : box11133_14_gram36.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box11133_14_gram36_run (by decide +kernel)

def box11133_14_gram34 : Tree 12 := .split 16 0x3240b2a5b243a243a0427432726342639243b043b3423240b2a59364a2434031 3 6 (80881571444167) box11133_14_gram35 box11133_14_gram36
private theorem box11133_14_gram34_checked : box11133_14_gram34.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box11133_14_gram34_run box11133_14_gram34_left_eq box11133_14_gram34_right_eq box11133_14_gram35_checked box11133_14_gram36_checked

def box11133_14_gram26 : Tree 12 := .split 0 0x0 3 4 (47975763900004) box11133_14_gram27 box11133_14_gram34
private theorem box11133_14_gram26_checked : box11133_14_gram26.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box11133_14_gram26_run box11133_14_gram26_left_eq box11133_14_gram26_right_eq box11133_14_gram27_checked box11133_14_gram34_checked

private theorem box11133_14_gram37_run : box11133_14_gram25_right.bind (run row11133Orientation.signs 0 0x0) = box11133_14_gram25_right :=
  run_from_zero row11133Orientation.signs 0 box11133_14_gram25_right

private def box11133_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram25_right 0 0 3 4 (47975763900004) false).map Grid.toRows)
private def box11133_14_gram37_left : Option (Grid 12) := box11133_14_gram37_leftRows.map Grid.ofRows
private theorem box11133_14_gram37_left_eq : splitChild? row11133Orientation.signs box11133_14_gram25_right 0 0 3 4 (47975763900004) false = box11133_14_gram37_left := by decide +kernel

private def box11133_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram25_right 0 0 3 4 (47975763900004) true).map Grid.toRows)
private def box11133_14_gram37_right : Option (Grid 12) := box11133_14_gram37_rightRows.map Grid.ofRows
private theorem box11133_14_gram37_right_eq : splitChild? row11133Orientation.signs box11133_14_gram25_right 0 0 3 4 (47975763900004) true = box11133_14_gram37_right := by decide +kernel

private def box11133_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram37_left.bind (run row11133Orientation.signs 3 0xa04290414031))).map Grid.toRows)
private def box11133_14_gram38_run0 : Option (Grid 12) := box11133_14_gram38_run0Rows.map Grid.ofRows
private theorem box11133_14_gram38_run0_eq : (box11133_14_gram37_left.bind (run row11133Orientation.signs 3 0xa04290414031)) = box11133_14_gram38_run0 := by decide +kernel

private theorem box11133_14_gram38_run : box11133_14_gram37_left.bind (run row11133Orientation.signs 3 0xa04290414031) = box11133_14_gram38_run0 :=
  box11133_14_gram38_run0_eq

private def box11133_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram38_run0 0 0 3 6 (101722855118350) false).map Grid.toRows)
private def box11133_14_gram38_left : Option (Grid 12) := box11133_14_gram38_leftRows.map Grid.ofRows
private theorem box11133_14_gram38_left_eq : splitChild? row11133Orientation.signs box11133_14_gram38_run0 0 0 3 6 (101722855118350) false = box11133_14_gram38_left := by decide +kernel

private def box11133_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram38_run0 0 0 3 6 (101722855118350) true).map Grid.toRows)
private def box11133_14_gram38_right : Option (Grid 12) := box11133_14_gram38_rightRows.map Grid.ofRows
private theorem box11133_14_gram38_right_eq : splitChild? row11133Orientation.signs box11133_14_gram38_run0 0 0 3 6 (101722855118350) true = box11133_14_gram38_right := by decide +kernel

private def box11133_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram38_left.bind (run row11133Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11133_14_gram39_run0 : Option (Grid 12) := box11133_14_gram39_run0Rows.map Grid.ofRows
private theorem box11133_14_gram39_run0_eq : (box11133_14_gram38_left.bind (run row11133Orientation.signs 1 0x9364)) = box11133_14_gram39_run0 := by decide +kernel

private theorem box11133_14_gram39_run : box11133_14_gram38_left.bind (run row11133Orientation.signs 1 0x9364) = box11133_14_gram39_run0 :=
  box11133_14_gram39_run0_eq

private def box11133_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram39_run0 0 0 3 4 (38377063079357) false).map Grid.toRows)
private def box11133_14_gram39_left : Option (Grid 12) := box11133_14_gram39_leftRows.map Grid.ofRows
private theorem box11133_14_gram39_left_eq : splitChild? row11133Orientation.signs box11133_14_gram39_run0 0 0 3 4 (38377063079357) false = box11133_14_gram39_left := by decide +kernel

private def box11133_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram39_run0 0 0 3 4 (38377063079357) true).map Grid.toRows)
private def box11133_14_gram39_right : Option (Grid 12) := box11133_14_gram39_rightRows.map Grid.ofRows
private theorem box11133_14_gram39_right_eq : splitChild? row11133Orientation.signs box11133_14_gram39_run0 0 0 3 4 (38377063079357) true = box11133_14_gram39_right := by decide +kernel

private def box11133_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram39_left.bind (run row11133Orientation.signs 11 0x726332402140a376b2a5a67474637063a24360434031))).map Grid.toRows)
private def box11133_14_gram40_run0 : Option (Grid 12) := box11133_14_gram40_run0Rows.map Grid.ofRows
private theorem box11133_14_gram40_run0_eq : (box11133_14_gram39_left.bind (run row11133Orientation.signs 11 0x726332402140a376b2a5a67474637063a24360434031)) = box11133_14_gram40_run0 := by decide +kernel

private theorem box11133_14_gram40_run : box11133_14_gram39_left.bind (run row11133Orientation.signs 11 0x726332402140a376b2a5a67474637063a24360434031) = box11133_14_gram40_run0 :=
  box11133_14_gram40_run0_eq

private def box11133_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram40_run0 0 0 3 6 (96512534199804) false).map Grid.toRows)
private def box11133_14_gram40_left : Option (Grid 12) := box11133_14_gram40_leftRows.map Grid.ofRows
private theorem box11133_14_gram40_left_eq : splitChild? row11133Orientation.signs box11133_14_gram40_run0 0 0 3 6 (96512534199804) false = box11133_14_gram40_left := by decide +kernel

private def box11133_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram40_run0 0 0 3 6 (96512534199804) true).map Grid.toRows)
private def box11133_14_gram40_right : Option (Grid 12) := box11133_14_gram40_rightRows.map Grid.ofRows
private theorem box11133_14_gram40_right_eq : splitChild? row11133Orientation.signs box11133_14_gram40_run0 0 0 3 6 (96512534199804) true = box11133_14_gram40_right := by decide +kernel

private def box11133_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram40_left.bind (run row11133Orientation.signs 27 0xb263b653b643b652b3426532b4323261423021305320321053baa397509732b4b38484939043217095a7957697649364746370636043))).map Grid.toRows)
private def box11133_14_gram41_run0 : Option (Grid 12) := box11133_14_gram41_run0Rows.map Grid.ofRows
private theorem box11133_14_gram41_run0_eq : (box11133_14_gram40_left.bind (run row11133Orientation.signs 27 0xb263b653b643b652b3426532b4323261423021305320321053baa397509732b4b38484939043217095a7957697649364746370636043)) = box11133_14_gram41_run0 := by decide +kernel

private theorem box11133_14_gram41_run : box11133_14_gram40_left.bind (run row11133Orientation.signs 27 0xb263b653b643b652b3426532b4323261423021305320321053baa397509732b4b38484939043217095a7957697649364746370636043) = box11133_14_gram41_run0 :=
  box11133_14_gram41_run0_eq

def box11133_14_gram41 : Tree 12 := .close 27 0xb263b653b643b652b3426532b4323261423021305320321053baa397509732b4b38484939043217095a7957697649364746370636043
private theorem box11133_14_gram41_checked : box11133_14_gram41.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box11133_14_gram41_run (by decide +kernel)

private def box11133_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram40_right.bind (run row11133Orientation.signs 32 0xb2a5a2b3b253a253b243a243b342326121305320321053ba32b4b384b398a3975097b2a5a9648493a263b9439043b3422170321095a7a3979576a674a9649764936474637063a6432170))).map Grid.toRows)
private def box11133_14_gram42_run0 : Option (Grid 12) := box11133_14_gram42_run0Rows.map Grid.ofRows
private theorem box11133_14_gram42_run0_eq : (box11133_14_gram40_right.bind (run row11133Orientation.signs 32 0xb2a5a2b3b253a253b243a243b342326121305320321053ba32b4b384b398a3975097b2a5a9648493a263b9439043b3422170321095a7a3979576a674a9649764936474637063a6432170)) = box11133_14_gram42_run0 := by decide +kernel

private def box11133_14_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram42_run0.bind (run row11133Orientation.signs 5 0xb2a5a2b3b253a253b243))).map Grid.toRows)
private def box11133_14_gram42_run32 : Option (Grid 12) := box11133_14_gram42_run32Rows.map Grid.ofRows
private theorem box11133_14_gram42_run32_eq : (box11133_14_gram42_run0.bind (run row11133Orientation.signs 5 0xb2a5a2b3b253a253b243)) = box11133_14_gram42_run32 := by decide +kernel

private theorem box11133_14_gram42_run : box11133_14_gram40_right.bind (run row11133Orientation.signs 37 0xb2a5a2b3b253a253b243a243b342326121305320321053ba32b4b384b398a3975097b2a5a9648493a263b9439043b3422170321095a7a3979576a674a9649764936474637063a6432170) = box11133_14_gram42_run32 :=
  run_from_eq row11133Orientation.signs 32 5 0xb2a5a2b3b253a253b243a243b342326121305320321053ba32b4b384b398a3975097b2a5a9648493a263b9439043b3422170321095a7a3979576a674a9649764936474637063a6432170 box11133_14_gram42_run0_eq (box11133_14_gram42_run32_eq)

def box11133_14_gram42 : Tree 12 := .close 37 0xb2a5a2b3b253a253b243a243b342326121305320321053ba32b4b384b398a3975097b2a5a9648493a263b9439043b3422170321095a7a3979576a674a9649764936474637063a6432170
private theorem box11133_14_gram42_checked : box11133_14_gram42.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram40_right = true :=
  Tree.checkToFrom_close_eq box11133_14_gram42_run (by decide +kernel)

def box11133_14_gram40 : Tree 12 := .split 11 0x726332402140a376b2a5a67474637063a24360434031 3 6 (96512534199804) box11133_14_gram41 box11133_14_gram42
private theorem box11133_14_gram40_checked : box11133_14_gram40.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram39_left = true :=
  Tree.checkToFrom_split_eq box11133_14_gram40_run box11133_14_gram40_left_eq box11133_14_gram40_right_eq box11133_14_gram41_checked box11133_14_gram42_checked

private def box11133_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram39_right.bind (run row11133Orientation.signs 32 0xb0a4b084b4838043a0b2b052b342b340b240a097a2b5b2a550b4b084a96484935463a2634263b243b043904380435362b342324065a7a397a376b2a5a67497649364849374637063a643a2436043b0424031))).map Grid.toRows)
private def box11133_14_gram43_run0 : Option (Grid 12) := box11133_14_gram43_run0Rows.map Grid.ofRows
private theorem box11133_14_gram43_run0_eq : (box11133_14_gram39_right.bind (run row11133Orientation.signs 32 0xb0a4b084b4838043a0b2b052b342b340b240a097a2b5b2a550b4b084a96484935463a2634263b243b043904380435362b342324065a7a397a376b2a5a67497649364849374637063a643a2436043b0424031)) = box11133_14_gram43_run0 := by decide +kernel

private def box11133_14_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram43_run0.bind (run row11133Orientation.signs 9 0xb0a4b084b4838043a0b2b052b342b340b240))).map Grid.toRows)
private def box11133_14_gram43_run32 : Option (Grid 12) := box11133_14_gram43_run32Rows.map Grid.ofRows
private theorem box11133_14_gram43_run32_eq : (box11133_14_gram43_run0.bind (run row11133Orientation.signs 9 0xb0a4b084b4838043a0b2b052b342b340b240)) = box11133_14_gram43_run32 := by decide +kernel

private theorem box11133_14_gram43_run : box11133_14_gram39_right.bind (run row11133Orientation.signs 41 0xb0a4b084b4838043a0b2b052b342b340b240a097a2b5b2a550b4b084a96484935463a2634263b243b043904380435362b342324065a7a397a376b2a5a67497649364849374637063a643a2436043b0424031) = box11133_14_gram43_run32 :=
  run_from_eq row11133Orientation.signs 32 9 0xb0a4b084b4838043a0b2b052b342b340b240a097a2b5b2a550b4b084a96484935463a2634263b243b043904380435362b342324065a7a397a376b2a5a67497649364849374637063a643a2436043b0424031 box11133_14_gram43_run0_eq (box11133_14_gram43_run32_eq)

def box11133_14_gram43 : Tree 12 := .close 41 0xb0a4b084b4838043a0b2b052b342b340b240a097a2b5b2a550b4b084a96484935463a2634263b243b043904380435362b342324065a7a397a376b2a5a67497649364849374637063a643a2436043b0424031
private theorem box11133_14_gram43_checked : box11133_14_gram43.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box11133_14_gram43_run (by decide +kernel)

def box11133_14_gram39 : Tree 12 := .split 1 0x9364 3 4 (38377063079357) box11133_14_gram40 box11133_14_gram43
private theorem box11133_14_gram39_checked : box11133_14_gram39.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram38_left = true :=
  Tree.checkToFrom_split_eq box11133_14_gram39_run box11133_14_gram39_left_eq box11133_14_gram39_right_eq box11133_14_gram40_checked box11133_14_gram43_checked

private theorem box11133_14_gram44_run : box11133_14_gram38_right.bind (run row11133Orientation.signs 0 0x0) = box11133_14_gram38_right :=
  run_from_zero row11133Orientation.signs 0 box11133_14_gram38_right

private def box11133_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram38_right 0 0 3 4 (38377063079357) false).map Grid.toRows)
private def box11133_14_gram44_left : Option (Grid 12) := box11133_14_gram44_leftRows.map Grid.ofRows
private theorem box11133_14_gram44_left_eq : splitChild? row11133Orientation.signs box11133_14_gram38_right 0 0 3 4 (38377063079357) false = box11133_14_gram44_left := by decide +kernel

private def box11133_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram38_right 0 0 3 4 (38377063079357) true).map Grid.toRows)
private def box11133_14_gram44_right : Option (Grid 12) := box11133_14_gram44_rightRows.map Grid.ofRows
private theorem box11133_14_gram44_right_eq : splitChild? row11133Orientation.signs box11133_14_gram38_right 0 0 3 4 (38377063079357) true = box11133_14_gram44_right := by decide +kernel

private def box11133_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram44_left.bind (run row11133Orientation.signs 18 0x72612170619472639143726132402140a397a376a6749764936474637063614360434031))).map Grid.toRows)
private def box11133_14_gram45_run0 : Option (Grid 12) := box11133_14_gram45_run0Rows.map Grid.ofRows
private theorem box11133_14_gram45_run0_eq : (box11133_14_gram44_left.bind (run row11133Orientation.signs 18 0x72612170619472639143726132402140a397a376a6749764936474637063614360434031)) = box11133_14_gram45_run0 := by decide +kernel

private theorem box11133_14_gram45_run : box11133_14_gram44_left.bind (run row11133Orientation.signs 18 0x72612170619472639143726132402140a397a376a6749764936474637063614360434031) = box11133_14_gram45_run0 :=
  box11133_14_gram45_run0_eq

private def box11133_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram45_run0 0 0 3 6 (106933176036896) false).map Grid.toRows)
private def box11133_14_gram45_left : Option (Grid 12) := box11133_14_gram45_leftRows.map Grid.ofRows
private theorem box11133_14_gram45_left_eq : splitChild? row11133Orientation.signs box11133_14_gram45_run0 0 0 3 6 (106933176036896) false = box11133_14_gram45_left := by decide +kernel

private def box11133_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram45_run0 0 0 3 6 (106933176036896) true).map Grid.toRows)
private def box11133_14_gram45_right : Option (Grid 12) := box11133_14_gram45_rightRows.map Grid.ofRows
private theorem box11133_14_gram45_right_eq : splitChild? row11133Orientation.signs box11133_14_gram45_run0 0 0 3 6 (106933176036896) true = box11133_14_gram45_right := by decide +kernel

private def box11133_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram45_left.bind (run row11133Orientation.signs 32 0x20b5b2a5b0a55063a253b243b043b042653260325320321053ba32b4b3842170b398b9a7a0975097b2a5a9648493a26390439562b742b34295a7a397b2a5a674a964976493647463a26372637063a6433210))).map Grid.toRows)
private def box11133_14_gram46_run0 : Option (Grid 12) := box11133_14_gram46_run0Rows.map Grid.ofRows
private theorem box11133_14_gram46_run0_eq : (box11133_14_gram45_left.bind (run row11133Orientation.signs 32 0x20b5b2a5b0a55063a253b243b043b042653260325320321053ba32b4b3842170b398b9a7a0975097b2a5a9648493a26390439562b742b34295a7a397b2a5a674a964976493647463a26372637063a6433210)) = box11133_14_gram46_run0 := by decide +kernel

private def box11133_14_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram46_run0.bind (run row11133Orientation.signs 9 0x20b5b2a5b0a55063a253b243b043b0426532))).map Grid.toRows)
private def box11133_14_gram46_run32 : Option (Grid 12) := box11133_14_gram46_run32Rows.map Grid.ofRows
private theorem box11133_14_gram46_run32_eq : (box11133_14_gram46_run0.bind (run row11133Orientation.signs 9 0x20b5b2a5b0a55063a253b243b043b0426532)) = box11133_14_gram46_run32 := by decide +kernel

private theorem box11133_14_gram46_run : box11133_14_gram45_left.bind (run row11133Orientation.signs 41 0x20b5b2a5b0a55063a253b243b043b042653260325320321053ba32b4b3842170b398b9a7a0975097b2a5a9648493a26390439562b742b34295a7a397b2a5a674a964976493647463a26372637063a6433210) = box11133_14_gram46_run32 :=
  run_from_eq row11133Orientation.signs 32 9 0x20b5b2a5b0a55063a253b243b043b042653260325320321053ba32b4b3842170b398b9a7a0975097b2a5a9648493a26390439562b742b34295a7a397b2a5a674a964976493647463a26372637063a6433210 box11133_14_gram46_run0_eq (box11133_14_gram46_run32_eq)

def box11133_14_gram46 : Tree 12 := .close 41 0x20b5b2a5b0a55063a253b243b043b042653260325320321053ba32b4b3842170b398b9a7a0975097b2a5a9648493a26390439562b742b34295a7a397b2a5a674a964976493647463a26372637063a6433210
private theorem box11133_14_gram46_checked : box11133_14_gram46.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram45_left = true :=
  Tree.checkToFrom_close_eq box11133_14_gram46_run (by decide +kernel)

private def box11133_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram45_right.bind (run row11133Orientation.signs 32 0xb3525320321053ba32bab398a2b5b2a55063b943b243b34265322130532053baa2b5b2a532b4b384a2634263b2433210b398b9a7b2a5a9648493a263b7422170a397b2a5a674a9649764936484637463a26372637063a643604332613210))).map Grid.toRows)
private def box11133_14_gram47_run0 : Option (Grid 12) := box11133_14_gram47_run0Rows.map Grid.ofRows
private theorem box11133_14_gram47_run0_eq : (box11133_14_gram45_right.bind (run row11133Orientation.signs 32 0xb3525320321053ba32bab398a2b5b2a55063b943b243b34265322130532053baa2b5b2a532b4b384a2634263b2433210b398b9a7b2a5a9648493a263b7422170a397b2a5a674a9649764936484637463a26372637063a643604332613210)) = box11133_14_gram47_run0 := by decide +kernel

private def box11133_14_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram47_run0.bind (run row11133Orientation.signs 15 0xb3525320321053ba32bab398a2b5b2a55063b943b243b342653221305320))).map Grid.toRows)
private def box11133_14_gram47_run32 : Option (Grid 12) := box11133_14_gram47_run32Rows.map Grid.ofRows
private theorem box11133_14_gram47_run32_eq : (box11133_14_gram47_run0.bind (run row11133Orientation.signs 15 0xb3525320321053ba32bab398a2b5b2a55063b943b243b342653221305320)) = box11133_14_gram47_run32 := by decide +kernel

private theorem box11133_14_gram47_run : box11133_14_gram45_right.bind (run row11133Orientation.signs 47 0xb3525320321053ba32bab398a2b5b2a55063b943b243b34265322130532053baa2b5b2a532b4b384a2634263b2433210b398b9a7b2a5a9648493a263b7422170a397b2a5a674a9649764936484637463a26372637063a643604332613210) = box11133_14_gram47_run32 :=
  run_from_eq row11133Orientation.signs 32 15 0xb3525320321053ba32bab398a2b5b2a55063b943b243b34265322130532053baa2b5b2a532b4b384a2634263b2433210b398b9a7b2a5a9648493a263b7422170a397b2a5a674a9649764936484637463a26372637063a643604332613210 box11133_14_gram47_run0_eq (box11133_14_gram47_run32_eq)

def box11133_14_gram47 : Tree 12 := .close 47 0xb3525320321053ba32bab398a2b5b2a55063b943b243b34265322130532053baa2b5b2a532b4b384a2634263b2433210b398b9a7b2a5a9648493a263b7422170a397b2a5a674a9649764936484637463a26372637063a643604332613210
private theorem box11133_14_gram47_checked : box11133_14_gram47.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram45_right = true :=
  Tree.checkToFrom_close_eq box11133_14_gram47_run (by decide +kernel)

def box11133_14_gram45 : Tree 12 := .split 18 0x72612170619472639143726132402140a397a376a6749764936474637063614360434031 3 6 (106933176036896) box11133_14_gram46 box11133_14_gram47
private theorem box11133_14_gram45_checked : box11133_14_gram45.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram44_left = true :=
  Tree.checkToFrom_split_eq box11133_14_gram45_run box11133_14_gram45_left_eq box11133_14_gram45_right_eq box11133_14_gram46_checked box11133_14_gram47_checked

private def box11133_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram44_right.bind (run row11133Orientation.signs 29 0xb253b24353725362b342653253bab398b9a7b2a55362b742b342a2b5b2a5a96472634263b243a2433240a376a6749764936432647463a6434031))).map Grid.toRows)
private def box11133_14_gram48_run0 : Option (Grid 12) := box11133_14_gram48_run0Rows.map Grid.ofRows
private theorem box11133_14_gram48_run0_eq : (box11133_14_gram44_right.bind (run row11133Orientation.signs 29 0xb253b24353725362b342653253bab398b9a7b2a55362b742b342a2b5b2a5a96472634263b243a2433240a376a6749764936432647463a6434031)) = box11133_14_gram48_run0 := by decide +kernel

private theorem box11133_14_gram48_run : box11133_14_gram44_right.bind (run row11133Orientation.signs 29 0xb253b24353725362b342653253bab398b9a7b2a55362b742b342a2b5b2a5a96472634263b243a2433240a376a6749764936432647463a6434031) = box11133_14_gram48_run0 :=
  box11133_14_gram48_run0_eq

def box11133_14_gram48 : Tree 12 := .close 29 0xb253b24353725362b342653253bab398b9a7b2a55362b742b342a2b5b2a5a96472634263b243a2433240a376a6749764936432647463a6434031
private theorem box11133_14_gram48_checked : box11133_14_gram48.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box11133_14_gram48_run (by decide +kernel)

def box11133_14_gram44 : Tree 12 := .split 0 0x0 3 4 (38377063079357) box11133_14_gram45 box11133_14_gram48
private theorem box11133_14_gram44_checked : box11133_14_gram44.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram38_right = true :=
  Tree.checkToFrom_split_eq box11133_14_gram44_run box11133_14_gram44_left_eq box11133_14_gram44_right_eq box11133_14_gram45_checked box11133_14_gram48_checked

def box11133_14_gram38 : Tree 12 := .split 3 0xa04290414031 3 6 (101722855118350) box11133_14_gram39 box11133_14_gram44
private theorem box11133_14_gram38_checked : box11133_14_gram38.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram37_left = true :=
  Tree.checkToFrom_split_eq box11133_14_gram38_run box11133_14_gram38_left_eq box11133_14_gram38_right_eq box11133_14_gram39_checked box11133_14_gram44_checked

private def box11133_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram37_right.bind (run row11133Orientation.signs 32 0x85baa8b58043856284908694654382438043536284b08490804384908043b0428490b2a5b6436543a243804353629062b742604284907430b2a5926442637063a243b0439062b342b04260427432603232408296b2a5a2649264726342639243324065a793643264a6434031))).map Grid.toRows)
private def box11133_14_gram49_run0 : Option (Grid 12) := box11133_14_gram49_run0Rows.map Grid.ofRows
private theorem box11133_14_gram49_run0_eq : (box11133_14_gram37_right.bind (run row11133Orientation.signs 32 0x85baa8b58043856284908694654382438043536284b08490804384908043b0428490b2a5b6436543a243804353629062b742604284907430b2a5926442637063a243b0439062b342b04260427432603232408296b2a5a2649264726342639243324065a793643264a6434031)) = box11133_14_gram49_run0 := by decide +kernel

private def box11133_14_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram49_run0.bind (run row11133Orientation.signs 22 0x85baa8b58043856284908694654382438043536284b08490804384908043b0428490b2a5b6436543a2438043))).map Grid.toRows)
private def box11133_14_gram49_run32 : Option (Grid 12) := box11133_14_gram49_run32Rows.map Grid.ofRows
private theorem box11133_14_gram49_run32_eq : (box11133_14_gram49_run0.bind (run row11133Orientation.signs 22 0x85baa8b58043856284908694654382438043536284b08490804384908043b0428490b2a5b6436543a2438043)) = box11133_14_gram49_run32 := by decide +kernel

private theorem box11133_14_gram49_run : box11133_14_gram37_right.bind (run row11133Orientation.signs 54 0x85baa8b58043856284908694654382438043536284b08490804384908043b0428490b2a5b6436543a243804353629062b742604284907430b2a5926442637063a243b0439062b342b04260427432603232408296b2a5a2649264726342639243324065a793643264a6434031) = box11133_14_gram49_run32 :=
  run_from_eq row11133Orientation.signs 32 22 0x85baa8b58043856284908694654382438043536284b08490804384908043b0428490b2a5b6436543a243804353629062b742604284907430b2a5926442637063a243b0439062b342b04260427432603232408296b2a5a2649264726342639243324065a793643264a6434031 box11133_14_gram49_run0_eq (box11133_14_gram49_run32_eq)

private def box11133_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram49_run32 0 0 3 6 (101722855118350) false).map Grid.toRows)
private def box11133_14_gram49_left : Option (Grid 12) := box11133_14_gram49_leftRows.map Grid.ofRows
private theorem box11133_14_gram49_left_eq : splitChild? row11133Orientation.signs box11133_14_gram49_run32 0 0 3 6 (101722855118350) false = box11133_14_gram49_left := by decide +kernel

private def box11133_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram49_run32 0 0 3 6 (101722855118350) true).map Grid.toRows)
private def box11133_14_gram49_right : Option (Grid 12) := box11133_14_gram49_rightRows.map Grid.ofRows
private theorem box11133_14_gram49_right_eq : splitChild? row11133Orientation.signs box11133_14_gram49_run32 0 0 3 6 (101722855118350) true = box11133_14_gram49_right := by decide +kernel

private def box11133_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram49_left.bind (run row11133Orientation.signs 32 0x504254ba50baa0b9a097b084a964b483b0438043a642b342b042a04284b08490b980b398b098b9a7a2b5b265b694b964b24380439062b742653260318490b980b68053b8b398b9a7b6a78694a674b96497649364926474635463726342636143804360439062603184b08490))).map Grid.toRows)
private def box11133_14_gram50_run0 : Option (Grid 12) := box11133_14_gram50_run0Rows.map Grid.ofRows
private theorem box11133_14_gram50_run0_eq : (box11133_14_gram49_left.bind (run row11133Orientation.signs 32 0x504254ba50baa0b9a097b084a964b483b0438043a642b342b042a04284b08490b980b398b098b9a7a2b5b265b694b964b24380439062b742653260318490b980b68053b8b398b9a7b6a78694a674b96497649364926474635463726342636143804360439062603184b08490)) = box11133_14_gram50_run0 := by decide +kernel

private def box11133_14_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram50_run0.bind (run row11133Orientation.signs 22 0x504254ba50baa0b9a097b084a964b483b0438043a642b342b042a04284b08490b980b398b098b9a7a2b5b265))).map Grid.toRows)
private def box11133_14_gram50_run32 : Option (Grid 12) := box11133_14_gram50_run32Rows.map Grid.ofRows
private theorem box11133_14_gram50_run32_eq : (box11133_14_gram50_run0.bind (run row11133Orientation.signs 22 0x504254ba50baa0b9a097b084a964b483b0438043a642b342b042a04284b08490b980b398b098b9a7a2b5b265)) = box11133_14_gram50_run32 := by decide +kernel

private theorem box11133_14_gram50_run : box11133_14_gram49_left.bind (run row11133Orientation.signs 54 0x504254ba50baa0b9a097b084a964b483b0438043a642b342b042a04284b08490b980b398b098b9a7a2b5b265b694b964b24380439062b742653260318490b980b68053b8b398b9a7b6a78694a674b96497649364926474635463726342636143804360439062603184b08490) = box11133_14_gram50_run32 :=
  run_from_eq row11133Orientation.signs 32 22 0x504254ba50baa0b9a097b084a964b483b0438043a642b342b042a04284b08490b980b398b098b9a7a2b5b265b694b964b24380439062b742653260318490b980b68053b8b398b9a7b6a78694a674b96497649364926474635463726342636143804360439062603184b08490 box11133_14_gram50_run0_eq (box11133_14_gram50_run32_eq)

def box11133_14_gram50 : Tree 12 := .close 54 0x504254ba50baa0b9a097b084a964b483b0438043a642b342b042a04284b08490b980b398b098b9a7a2b5b265b694b964b24380439062b742653260318490b980b68053b8b398b9a7b6a78694a674b96497649364926474635463726342636143804360439062603184b08490
private theorem box11133_14_gram50_checked : box11133_14_gram50.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram49_left = true :=
  Tree.checkToFrom_close_eq box11133_14_gram50_run (by decide +kernel)

private def box11133_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram49_right.bind (run row11133Orientation.signs 25 0xb098b9a5b095a9649043804395729562936290625062a64260425042603240314321b980b94021309264326472634263a643))).map Grid.toRows)
private def box11133_14_gram51_run0 : Option (Grid 12) := box11133_14_gram51_run0Rows.map Grid.ofRows
private theorem box11133_14_gram51_run0_eq : (box11133_14_gram49_right.bind (run row11133Orientation.signs 25 0xb098b9a5b095a9649043804395729562936290625062a64260425042603240314321b980b94021309264326472634263a643)) = box11133_14_gram51_run0 := by decide +kernel

private theorem box11133_14_gram51_run : box11133_14_gram49_right.bind (run row11133Orientation.signs 25 0xb098b9a5b095a9649043804395729562936290625062a64260425042603240314321b980b94021309264326472634263a643) = box11133_14_gram51_run0 :=
  box11133_14_gram51_run0_eq

def box11133_14_gram51 : Tree 12 := .close 25 0xb098b9a5b095a9649043804395729562936290625062a64260425042603240314321b980b94021309264326472634263a643
private theorem box11133_14_gram51_checked : box11133_14_gram51.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram49_right = true :=
  Tree.checkToFrom_close_eq box11133_14_gram51_run (by decide +kernel)

def box11133_14_gram49 : Tree 12 := .split 54 0x85baa8b58043856284908694654382438043536284b08490804384908043b0428490b2a5b6436543a243804353629062b742604284907430b2a5926442637063a243b0439062b342b04260427432603232408296b2a5a2649264726342639243324065a793643264a6434031 3 6 (101722855118350) box11133_14_gram50 box11133_14_gram51
private theorem box11133_14_gram49_checked : box11133_14_gram49.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box11133_14_gram49_run box11133_14_gram49_left_eq box11133_14_gram49_right_eq box11133_14_gram50_checked box11133_14_gram51_checked

def box11133_14_gram37 : Tree 12 := .split 0 0x0 3 4 (47975763900004) box11133_14_gram38 box11133_14_gram49
private theorem box11133_14_gram37_checked : box11133_14_gram37.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box11133_14_gram37_run box11133_14_gram37_left_eq box11133_14_gram37_right_eq box11133_14_gram38_checked box11133_14_gram49_checked

def box11133_14_gram25 : Tree 12 := .split 0 0x0 3 6 (91302213281259) box11133_14_gram26 box11133_14_gram37
private theorem box11133_14_gram25_checked : box11133_14_gram25.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box11133_14_gram25_run box11133_14_gram25_left_eq box11133_14_gram25_right_eq box11133_14_gram26_checked box11133_14_gram37_checked

private def box11133_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram24_right.bind (run row11133Orientation.signs 6 0x924332409364a643a3424031))).map Grid.toRows)
private def box11133_14_gram52_run0 : Option (Grid 12) := box11133_14_gram52_run0Rows.map Grid.ofRows
private theorem box11133_14_gram52_run0_eq : (box11133_14_gram24_right.bind (run row11133Orientation.signs 6 0x924332409364a643a3424031)) = box11133_14_gram52_run0 := by decide +kernel

private theorem box11133_14_gram52_run : box11133_14_gram24_right.bind (run row11133Orientation.signs 6 0x924332409364a643a3424031) = box11133_14_gram52_run0 :=
  box11133_14_gram52_run0_eq

private def box11133_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram52_run0 0 0 3 6 (91302213281259) false).map Grid.toRows)
private def box11133_14_gram52_left : Option (Grid 12) := box11133_14_gram52_leftRows.map Grid.ofRows
private theorem box11133_14_gram52_left_eq : splitChild? row11133Orientation.signs box11133_14_gram52_run0 0 0 3 6 (91302213281259) false = box11133_14_gram52_left := by decide +kernel

private def box11133_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram52_run0 0 0 3 6 (91302213281259) true).map Grid.toRows)
private def box11133_14_gram52_right : Option (Grid 12) := box11133_14_gram52_rightRows.map Grid.ofRows
private theorem box11133_14_gram52_right_eq : splitChild? row11133Orientation.signs box11133_14_gram52_run0 0 0 3 6 (91302213281259) true = box11133_14_gram52_right := by decide +kernel

private def box11133_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram52_left.bind (run row11133Orientation.signs 13 0x84904263b04390439062b34260323240b2a59264a26342636031))).map Grid.toRows)
private def box11133_14_gram53_run0 : Option (Grid 12) := box11133_14_gram53_run0Rows.map Grid.ofRows
private theorem box11133_14_gram53_run0_eq : (box11133_14_gram52_left.bind (run row11133Orientation.signs 13 0x84904263b04390439062b34260323240b2a59264a26342636031)) = box11133_14_gram53_run0 := by decide +kernel

private theorem box11133_14_gram53_run : box11133_14_gram52_left.bind (run row11133Orientation.signs 13 0x84904263b04390439062b34260323240b2a59264a26342636031) = box11133_14_gram53_run0 :=
  box11133_14_gram53_run0_eq

private def box11133_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram53_run0 0 0 3 4 (86370567182594) false).map Grid.toRows)
private def box11133_14_gram53_left : Option (Grid 12) := box11133_14_gram53_leftRows.map Grid.ofRows
private theorem box11133_14_gram53_left_eq : splitChild? row11133Orientation.signs box11133_14_gram53_run0 0 0 3 4 (86370567182594) false = box11133_14_gram53_left := by decide +kernel

private def box11133_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram53_run0 0 0 3 4 (86370567182594) true).map Grid.toRows)
private def box11133_14_gram53_right : Option (Grid 12) := box11133_14_gram53_rightRows.map Grid.ofRows
private theorem box11133_14_gram53_right_eq : splitChild? row11133Orientation.signs box11133_14_gram53_run0 0 0 3 4 (86370567182594) true = box11133_14_gram53_right := by decide +kernel

private def box11133_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram53_left.bind (run row11133Orientation.signs 32 0x40b8b098b9a7b094a96480439062b7426042a63284b08490b980b94032407430b2a59264726342637063a243b043904380439062b342a342b0426032603184903240b2a5936492644263a243614380439062603240313240))).map Grid.toRows)
private def box11133_14_gram54_run0 : Option (Grid 12) := box11133_14_gram54_run0Rows.map Grid.ofRows
private theorem box11133_14_gram54_run0_eq : (box11133_14_gram53_left.bind (run row11133Orientation.signs 32 0x40b8b098b9a7b094a96480439062b7426042a63284b08490b980b94032407430b2a59264726342637063a243b043904380439062b342a342b0426032603184903240b2a5936492644263a243614380439062603240313240)) = box11133_14_gram54_run0 := by decide +kernel

private def box11133_14_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram54_run0.bind (run row11133Orientation.signs 12 0x40b8b098b9a7b094a96480439062b7426042a63284b08490))).map Grid.toRows)
private def box11133_14_gram54_run32 : Option (Grid 12) := box11133_14_gram54_run32Rows.map Grid.ofRows
private theorem box11133_14_gram54_run32_eq : (box11133_14_gram54_run0.bind (run row11133Orientation.signs 12 0x40b8b098b9a7b094a96480439062b7426042a63284b08490)) = box11133_14_gram54_run32 := by decide +kernel

private theorem box11133_14_gram54_run : box11133_14_gram53_left.bind (run row11133Orientation.signs 44 0x40b8b098b9a7b094a96480439062b7426042a63284b08490b980b94032407430b2a59264726342637063a243b043904380439062b342a342b0426032603184903240b2a5936492644263a243614380439062603240313240) = box11133_14_gram54_run32 :=
  run_from_eq row11133Orientation.signs 32 12 0x40b8b098b9a7b094a96480439062b7426042a63284b08490b980b94032407430b2a59264726342637063a243b043904380439062b342a342b0426032603184903240b2a5936492644263a243614380439062603240313240 box11133_14_gram54_run0_eq (box11133_14_gram54_run32_eq)

def box11133_14_gram54 : Tree 12 := .close 44 0x40b8b098b9a7b094a96480439062b7426042a63284b08490b980b94032407430b2a59264726342637063a243b043904380439062b342a342b0426032603184903240b2a5936492644263a243614380439062603240313240
private theorem box11133_14_gram54_checked : box11133_14_gram54.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram53_left = true :=
  Tree.checkToFrom_close_eq box11133_14_gram54_run (by decide +kernel)

private def box11133_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram53_right.bind (run row11133Orientation.signs 2 0x43203264))).map Grid.toRows)
private def box11133_14_gram55_run0 : Option (Grid 12) := box11133_14_gram55_run0Rows.map Grid.ofRows
private theorem box11133_14_gram55_run0_eq : (box11133_14_gram53_right.bind (run row11133Orientation.signs 2 0x43203264)) = box11133_14_gram55_run0 := by decide +kernel

private theorem box11133_14_gram55_run : box11133_14_gram53_right.bind (run row11133Orientation.signs 2 0x43203264) = box11133_14_gram55_run0 :=
  box11133_14_gram55_run0_eq

def box11133_14_gram55 : Tree 12 := .close 2 0x43203264
private theorem box11133_14_gram55_checked : box11133_14_gram55.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram53_right = true :=
  Tree.checkToFrom_close_eq box11133_14_gram55_run (by decide +kernel)

def box11133_14_gram53 : Tree 12 := .split 13 0x84904263b04390439062b34260323240b2a59264a26342636031 3 4 (86370567182594) box11133_14_gram54 box11133_14_gram55
private theorem box11133_14_gram53_checked : box11133_14_gram53.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram52_left = true :=
  Tree.checkToFrom_split_eq box11133_14_gram53_run box11133_14_gram53_left_eq box11133_14_gram53_right_eq box11133_14_gram54_checked box11133_14_gram55_checked

private def box11133_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram52_right.bind (run row11133Orientation.signs 2 0x43203264))).map Grid.toRows)
private def box11133_14_gram56_run0 : Option (Grid 12) := box11133_14_gram56_run0Rows.map Grid.ofRows
private theorem box11133_14_gram56_run0_eq : (box11133_14_gram52_right.bind (run row11133Orientation.signs 2 0x43203264)) = box11133_14_gram56_run0 := by decide +kernel

private theorem box11133_14_gram56_run : box11133_14_gram52_right.bind (run row11133Orientation.signs 2 0x43203264) = box11133_14_gram56_run0 :=
  box11133_14_gram56_run0_eq

def box11133_14_gram56 : Tree 12 := .close 2 0x43203264
private theorem box11133_14_gram56_checked : box11133_14_gram56.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram52_right = true :=
  Tree.checkToFrom_close_eq box11133_14_gram56_run (by decide +kernel)

def box11133_14_gram52 : Tree 12 := .split 6 0x924332409364a643a3424031 3 6 (91302213281259) box11133_14_gram53 box11133_14_gram56
private theorem box11133_14_gram52_checked : box11133_14_gram52.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box11133_14_gram52_run box11133_14_gram52_left_eq box11133_14_gram52_right_eq box11133_14_gram53_checked box11133_14_gram56_checked

def box11133_14_gram24 : Tree 12 := .split 0 0x0 3 4 (67173165541299) box11133_14_gram25 box11133_14_gram52
theorem box11133_14_gram24_checked : box11133_14_gram24.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box11133_14_gram24_run box11133_14_gram24_left_eq box11133_14_gram24_right_eq box11133_14_gram25_checked box11133_14_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

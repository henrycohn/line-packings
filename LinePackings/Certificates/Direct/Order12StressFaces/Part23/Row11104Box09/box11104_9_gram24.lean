module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box09.Bounds

/-! # Gram checks for row 11104 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11104_9_gram24_run : box11104_9_gram2_right.bind (run row11104Orientation.signs 0 0x0) = box11104_9_gram2_right :=
  run_from_zero row11104Orientation.signs 0 box11104_9_gram2_right

private def box11104_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram2_right 0 0 3 4 (63244974698219) false).map Grid.toRows)
private def box11104_9_gram24_left : Option (Grid 12) := box11104_9_gram24_leftRows.map Grid.ofRows
private theorem box11104_9_gram24_left_eq : splitChild? row11104Orientation.signs box11104_9_gram2_right 0 0 3 4 (63244974698219) false = box11104_9_gram24_left := by decide +kernel

private def box11104_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram2_right 0 0 3 4 (63244974698219) true).map Grid.toRows)
private def box11104_9_gram24_right : Option (Grid 12) := box11104_9_gram24_rightRows.map Grid.ofRows
private theorem box11104_9_gram24_right_eq : splitChild? row11104Orientation.signs box11104_9_gram2_right 0 0 3 4 (63244974698219) true = box11104_9_gram24_right := by decide +kernel

private def box11104_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram24_left.bind (run row11104Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11104_9_gram25_run0 : Option (Grid 12) := box11104_9_gram25_run0Rows.map Grid.ofRows
private theorem box11104_9_gram25_run0_eq : (box11104_9_gram24_left.bind (run row11104Orientation.signs 1 0x4031)) = box11104_9_gram25_run0 := by decide +kernel

private theorem box11104_9_gram25_run : box11104_9_gram24_left.bind (run row11104Orientation.signs 1 0x4031) = box11104_9_gram25_run0 :=
  box11104_9_gram25_run0_eq

private def box11104_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram25_run0 0 0 3 6 (90230925574166) false).map Grid.toRows)
private def box11104_9_gram25_left : Option (Grid 12) := box11104_9_gram25_leftRows.map Grid.ofRows
private theorem box11104_9_gram25_left_eq : splitChild? row11104Orientation.signs box11104_9_gram25_run0 0 0 3 6 (90230925574166) false = box11104_9_gram25_left := by decide +kernel

private def box11104_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram25_run0 0 0 3 6 (90230925574166) true).map Grid.toRows)
private def box11104_9_gram25_right : Option (Grid 12) := box11104_9_gram25_rightRows.map Grid.ofRows
private theorem box11104_9_gram25_right_eq : splitChild? row11104Orientation.signs box11104_9_gram25_run0 0 0 3 6 (90230925574166) true = box11104_9_gram25_right := by decide +kernel

private theorem box11104_9_gram26_run : box11104_9_gram25_left.bind (run row11104Orientation.signs 0 0x0) = box11104_9_gram25_left :=
  run_from_zero row11104Orientation.signs 0 box11104_9_gram25_left

private def box11104_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram25_left 0 0 3 4 (43281190780066) false).map Grid.toRows)
private def box11104_9_gram26_left : Option (Grid 12) := box11104_9_gram26_leftRows.map Grid.ofRows
private theorem box11104_9_gram26_left_eq : splitChild? row11104Orientation.signs box11104_9_gram25_left 0 0 3 4 (43281190780066) false = box11104_9_gram26_left := by decide +kernel

private def box11104_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram25_left 0 0 3 4 (43281190780066) true).map Grid.toRows)
private def box11104_9_gram26_right : Option (Grid 12) := box11104_9_gram26_rightRows.map Grid.ofRows
private theorem box11104_9_gram26_right_eq : splitChild? row11104Orientation.signs box11104_9_gram25_left 0 0 3 4 (43281190780066) true = box11104_9_gram26_right := by decide +kernel

private def box11104_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram26_left.bind (run row11104Orientation.signs 5 0x32406543a341a0414031))).map Grid.toRows)
private def box11104_9_gram27_run0 : Option (Grid 12) := box11104_9_gram27_run0Rows.map Grid.ofRows
private theorem box11104_9_gram27_run0_eq : (box11104_9_gram26_left.bind (run row11104Orientation.signs 5 0x32406543a341a0414031)) = box11104_9_gram27_run0 := by decide +kernel

private theorem box11104_9_gram27_run : box11104_9_gram26_left.bind (run row11104Orientation.signs 5 0x32406543a341a0414031) = box11104_9_gram27_run0 :=
  box11104_9_gram27_run0_eq

private def box11104_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram27_run0 0 0 3 6 (79078672455457) false).map Grid.toRows)
private def box11104_9_gram27_left : Option (Grid 12) := box11104_9_gram27_leftRows.map Grid.ofRows
private theorem box11104_9_gram27_left_eq : splitChild? row11104Orientation.signs box11104_9_gram27_run0 0 0 3 6 (79078672455457) false = box11104_9_gram27_left := by decide +kernel

private def box11104_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram27_run0 0 0 3 6 (79078672455457) true).map Grid.toRows)
private def box11104_9_gram27_right : Option (Grid 12) := box11104_9_gram27_rightRows.map Grid.ofRows
private theorem box11104_9_gram27_right_eq : splitChild? row11104Orientation.signs box11104_9_gram27_run0 0 0 3 6 (79078672455457) true = box11104_9_gram27_right := by decide +kernel

private def box11104_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram27_left.bind (run row11104Orientation.signs 32 0xa376a164a643a376a643a376a643a376a643a376a643a376a643a376a6433260a376903160316194a674746372639143756265323260743093647263706360436031))).map Grid.toRows)
private def box11104_9_gram28_run0 : Option (Grid 12) := box11104_9_gram28_run0Rows.map Grid.ofRows
private theorem box11104_9_gram28_run0_eq : (box11104_9_gram27_left.bind (run row11104Orientation.signs 32 0xa376a164a643a376a643a376a643a376a643a376a643a376a643a376a6433260a376903160316194a674746372639143756265323260743093647263706360436031)) = box11104_9_gram28_run0 := by decide +kernel

private def box11104_9_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram28_run0.bind (run row11104Orientation.signs 1 0xa376))).map Grid.toRows)
private def box11104_9_gram28_run32 : Option (Grid 12) := box11104_9_gram28_run32Rows.map Grid.ofRows
private theorem box11104_9_gram28_run32_eq : (box11104_9_gram28_run0.bind (run row11104Orientation.signs 1 0xa376)) = box11104_9_gram28_run32 := by decide +kernel

private theorem box11104_9_gram28_run : box11104_9_gram27_left.bind (run row11104Orientation.signs 33 0xa376a164a643a376a643a376a643a376a643a376a643a376a643a376a6433260a376903160316194a674746372639143756265323260743093647263706360436031) = box11104_9_gram28_run32 :=
  run_from_eq row11104Orientation.signs 32 1 0xa376a164a643a376a643a376a643a376a643a376a643a376a643a376a6433260a376903160316194a674746372639143756265323260743093647263706360436031 box11104_9_gram28_run0_eq (box11104_9_gram28_run32_eq)

private def box11104_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram28_run32 0 0 3 4 (33299298820990) false).map Grid.toRows)
private def box11104_9_gram28_left : Option (Grid 12) := box11104_9_gram28_leftRows.map Grid.ofRows
private theorem box11104_9_gram28_left_eq : splitChild? row11104Orientation.signs box11104_9_gram28_run32 0 0 3 4 (33299298820990) false = box11104_9_gram28_left := by decide +kernel

private def box11104_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram28_run32 0 0 3 4 (33299298820990) true).map Grid.toRows)
private def box11104_9_gram28_right : Option (Grid 12) := box11104_9_gram28_rightRows.map Grid.ofRows
private theorem box11104_9_gram28_right_eq : splitChild? row11104Orientation.signs box11104_9_gram28_run32 0 0 3 4 (33299298820990) true = box11104_9_gram28_right := by decide +kernel

private def box11104_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram28_left.bind (run row11104Orientation.signs 31 0x534232405376407642a575a454a3756354637063a2436532a3616031752132602140a7b9a376a7649764a1647463426371635163a64361436043a3414031))).map Grid.toRows)
private def box11104_9_gram29_run0 : Option (Grid 12) := box11104_9_gram29_run0Rows.map Grid.ofRows
private theorem box11104_9_gram29_run0_eq : (box11104_9_gram28_left.bind (run row11104Orientation.signs 31 0x534232405376407642a575a454a3756354637063a2436532a3616031752132602140a7b9a376a7649764a1647463426371635163a64361436043a3414031)) = box11104_9_gram29_run0 := by decide +kernel

private theorem box11104_9_gram29_run : box11104_9_gram28_left.bind (run row11104Orientation.signs 31 0x534232405376407642a575a454a3756354637063a2436532a3616031752132602140a7b9a376a7649764a1647463426371635163a64361436043a3414031) = box11104_9_gram29_run0 :=
  box11104_9_gram29_run0_eq

def box11104_9_gram29 : Tree 12 := .close 31 0x534232405376407642a575a454a3756354637063a2436532a3616031752132602140a7b9a376a7649764a1647463426371635163a64361436043a3414031
private theorem box11104_9_gram29_checked : box11104_9_gram29.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram28_left = true :=
  Tree.checkToFrom_close_eq box11104_9_gram29_run (by decide +kernel)

private def box11104_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram28_right.bind (run row11104Orientation.signs 23 0x10a4a154a05454a35463514350435342504265323240a097976454a37463546342635163706390436043a3414031))).map Grid.toRows)
private def box11104_9_gram30_run0 : Option (Grid 12) := box11104_9_gram30_run0Rows.map Grid.ofRows
private theorem box11104_9_gram30_run0_eq : (box11104_9_gram28_right.bind (run row11104Orientation.signs 23 0x10a4a154a05454a35463514350435342504265323240a097976454a37463546342635163706390436043a3414031)) = box11104_9_gram30_run0 := by decide +kernel

private theorem box11104_9_gram30_run : box11104_9_gram28_right.bind (run row11104Orientation.signs 23 0x10a4a154a05454a35463514350435342504265323240a097976454a37463546342635163706390436043a3414031) = box11104_9_gram30_run0 :=
  box11104_9_gram30_run0_eq

def box11104_9_gram30 : Tree 12 := .close 23 0x10a4a154a05454a35463514350435342504265323240a097976454a37463546342635163706390436043a3414031
private theorem box11104_9_gram30_checked : box11104_9_gram30.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box11104_9_gram30_run (by decide +kernel)

def box11104_9_gram28 : Tree 12 := .split 33 0xa376a164a643a376a643a376a643a376a643a376a643a376a643a376a6433260a376903160316194a674746372639143756265323260743093647263706360436031 3 4 (33299298820990) box11104_9_gram29 box11104_9_gram30
private theorem box11104_9_gram28_checked : box11104_9_gram28.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram27_left = true :=
  Tree.checkToFrom_split_eq box11104_9_gram28_run box11104_9_gram28_left_eq box11104_9_gram28_right_eq box11104_9_gram29_checked box11104_9_gram30_checked

private def box11104_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram27_right.bind (run row11104Orientation.signs 4 0x5463726370636031))).map Grid.toRows)
private def box11104_9_gram31_run0 : Option (Grid 12) := box11104_9_gram31_run0Rows.map Grid.ofRows
private theorem box11104_9_gram31_run0_eq : (box11104_9_gram27_right.bind (run row11104Orientation.signs 4 0x5463726370636031)) = box11104_9_gram31_run0 := by decide +kernel

private theorem box11104_9_gram31_run : box11104_9_gram27_right.bind (run row11104Orientation.signs 4 0x5463726370636031) = box11104_9_gram31_run0 :=
  box11104_9_gram31_run0_eq

private def box11104_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram31_run0 0 0 3 4 (33299298820990) false).map Grid.toRows)
private def box11104_9_gram31_left : Option (Grid 12) := box11104_9_gram31_leftRows.map Grid.ofRows
private theorem box11104_9_gram31_left_eq : splitChild? row11104Orientation.signs box11104_9_gram31_run0 0 0 3 4 (33299298820990) false = box11104_9_gram31_left := by decide +kernel

private def box11104_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram31_run0 0 0 3 4 (33299298820990) true).map Grid.toRows)
private def box11104_9_gram31_right : Option (Grid 12) := box11104_9_gram31_rightRows.map Grid.ofRows
private theorem box11104_9_gram31_right_eq : splitChild? row11104Orientation.signs box11104_9_gram31_run0 0 0 3 4 (33299298820990) true = box11104_9_gram31_right := by decide +kernel

private def box11104_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram31_left.bind (run row11104Orientation.signs 27 0x54a3b5938493954390439031752121407520a7b9a376a674976493649164746371635163706365439143614360435043a34174314031))).map Grid.toRows)
private def box11104_9_gram32_run0 : Option (Grid 12) := box11104_9_gram32_run0Rows.map Grid.ofRows
private theorem box11104_9_gram32_run0_eq : (box11104_9_gram31_left.bind (run row11104Orientation.signs 27 0x54a3b5938493954390439031752121407520a7b9a376a674976493649164746371635163706365439143614360435043a34174314031)) = box11104_9_gram32_run0 := by decide +kernel

private theorem box11104_9_gram32_run : box11104_9_gram31_left.bind (run row11104Orientation.signs 27 0x54a3b5938493954390439031752121407520a7b9a376a674976493649164746371635163706365439143614360435043a34174314031) = box11104_9_gram32_run0 :=
  box11104_9_gram32_run0_eq

private def box11104_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram32_run0 0 0 3 6 (84654799014811) false).map Grid.toRows)
private def box11104_9_gram32_left : Option (Grid 12) := box11104_9_gram32_leftRows.map Grid.ofRows
private theorem box11104_9_gram32_left_eq : splitChild? row11104Orientation.signs box11104_9_gram32_run0 0 0 3 6 (84654799014811) false = box11104_9_gram32_left := by decide +kernel

private def box11104_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram32_run0 0 0 3 6 (84654799014811) true).map Grid.toRows)
private def box11104_9_gram32_right : Option (Grid 12) := box11104_9_gram32_rightRows.map Grid.ofRows
private theorem box11104_9_gram32_right_eq : splitChild? row11104Orientation.signs box11104_9_gram32_run0 0 0 3 6 (84654799014811) true = box11104_9_gram32_right := by decide +kernel

private def box11104_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram32_left.bind (run row11104Orientation.signs 15 0x75a454a3756354636532a3613260a7b9a376a7649764a1647463a6436031))).map Grid.toRows)
private def box11104_9_gram33_run0 : Option (Grid 12) := box11104_9_gram33_run0Rows.map Grid.ofRows
private theorem box11104_9_gram33_run0_eq : (box11104_9_gram32_left.bind (run row11104Orientation.signs 15 0x75a454a3756354636532a3613260a7b9a376a7649764a1647463a6436031)) = box11104_9_gram33_run0 := by decide +kernel

private theorem box11104_9_gram33_run : box11104_9_gram32_left.bind (run row11104Orientation.signs 15 0x75a454a3756354636532a3613260a7b9a376a7649764a1647463a6436031) = box11104_9_gram33_run0 :=
  box11104_9_gram33_run0_eq

def box11104_9_gram33 : Tree 12 := .close 15 0x75a454a3756354636532a3613260a7b9a376a7649764a1647463a6436031
private theorem box11104_9_gram33_checked : box11104_9_gram33.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box11104_9_gram33_run (by decide +kernel)

private def box11104_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram32_right.bind (run row11104Orientation.signs 32 0x42b7b476427672a5b685b2858265a25465738643a2438243a361326054ba75b8b4a7a376a1648493b483b5738763756372634263a6436532603187903260a7b9b397a37675a4a7649764936474638643614360436031))).map Grid.toRows)
private def box11104_9_gram34_run0 : Option (Grid 12) := box11104_9_gram34_run0Rows.map Grid.ofRows
private theorem box11104_9_gram34_run0_eq : (box11104_9_gram32_right.bind (run row11104Orientation.signs 32 0x42b7b476427672a5b685b2858265a25465738643a2438243a361326054ba75b8b4a7a376a1648493b483b5738763756372634263a6436532603187903260a7b9b397a37675a4a7649764936474638643614360436031)) = box11104_9_gram34_run0 := by decide +kernel

private def box11104_9_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram34_run0.bind (run row11104Orientation.signs 11 0x42b7b476427672a5b685b2858265a25465738643a243))).map Grid.toRows)
private def box11104_9_gram34_run32 : Option (Grid 12) := box11104_9_gram34_run32Rows.map Grid.ofRows
private theorem box11104_9_gram34_run32_eq : (box11104_9_gram34_run0.bind (run row11104Orientation.signs 11 0x42b7b476427672a5b685b2858265a25465738643a243)) = box11104_9_gram34_run32 := by decide +kernel

private theorem box11104_9_gram34_run : box11104_9_gram32_right.bind (run row11104Orientation.signs 43 0x42b7b476427672a5b685b2858265a25465738643a2438243a361326054ba75b8b4a7a376a1648493b483b5738763756372634263a6436532603187903260a7b9b397a37675a4a7649764936474638643614360436031) = box11104_9_gram34_run32 :=
  run_from_eq row11104Orientation.signs 32 11 0x42b7b476427672a5b685b2858265a25465738643a2438243a361326054ba75b8b4a7a376a1648493b483b5738763756372634263a6436532603187903260a7b9b397a37675a4a7649764936474638643614360436031 box11104_9_gram34_run0_eq (box11104_9_gram34_run32_eq)

def box11104_9_gram34 : Tree 12 := .close 43 0x42b7b476427672a5b685b2858265a25465738643a2438243a361326054ba75b8b4a7a376a1648493b483b5738763756372634263a6436532603187903260a7b9b397a37675a4a7649764936474638643614360436031
private theorem box11104_9_gram34_checked : box11104_9_gram34.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box11104_9_gram34_run (by decide +kernel)

def box11104_9_gram32 : Tree 12 := .split 27 0x54a3b5938493954390439031752121407520a7b9a376a674976493649164746371635163706365439143614360435043a34174314031 3 6 (84654799014811) box11104_9_gram33 box11104_9_gram34
private theorem box11104_9_gram32_checked : box11104_9_gram32.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram31_left = true :=
  Tree.checkToFrom_split_eq box11104_9_gram32_run box11104_9_gram32_left_eq box11104_9_gram32_right_eq box11104_9_gram33_checked box11104_9_gram34_checked

private def box11104_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram31_right.bind (run row11104Orientation.signs 13 0x75a454a375637562653254323240a376a6747463a34140317430))).map Grid.toRows)
private def box11104_9_gram35_run0 : Option (Grid 12) := box11104_9_gram35_run0Rows.map Grid.ofRows
private theorem box11104_9_gram35_run0_eq : (box11104_9_gram31_right.bind (run row11104Orientation.signs 13 0x75a454a375637562653254323240a376a6747463a34140317430)) = box11104_9_gram35_run0 := by decide +kernel

private theorem box11104_9_gram35_run : box11104_9_gram31_right.bind (run row11104Orientation.signs 13 0x75a454a375637562653254323240a376a6747463a34140317430) = box11104_9_gram35_run0 :=
  box11104_9_gram35_run0_eq

def box11104_9_gram35 : Tree 12 := .close 13 0x75a454a375637562653254323240a376a6747463a34140317430
private theorem box11104_9_gram35_checked : box11104_9_gram35.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box11104_9_gram35_run (by decide +kernel)

def box11104_9_gram31 : Tree 12 := .split 4 0x5463726370636031 3 4 (33299298820990) box11104_9_gram32 box11104_9_gram35
private theorem box11104_9_gram31_checked : box11104_9_gram31.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram27_right = true :=
  Tree.checkToFrom_split_eq box11104_9_gram31_run box11104_9_gram31_left_eq box11104_9_gram31_right_eq box11104_9_gram32_checked box11104_9_gram35_checked

def box11104_9_gram27 : Tree 12 := .split 5 0x32406543a341a0414031 3 6 (79078672455457) box11104_9_gram28 box11104_9_gram31
private theorem box11104_9_gram27_checked : box11104_9_gram27.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram26_left = true :=
  Tree.checkToFrom_split_eq box11104_9_gram27_run box11104_9_gram27_left_eq box11104_9_gram27_right_eq box11104_9_gram28_checked box11104_9_gram31_checked

private def box11104_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram26_right.bind (run row11104Orientation.signs 29 0x637575a4a76454a37563a653a342a376a653a25354327561a376a67474635163a653a2437562653232407430a3b7b397936470636043a3414031))).map Grid.toRows)
private def box11104_9_gram36_run0 : Option (Grid 12) := box11104_9_gram36_run0Rows.map Grid.ofRows
private theorem box11104_9_gram36_run0_eq : (box11104_9_gram26_right.bind (run row11104Orientation.signs 29 0x637575a4a76454a37563a653a342a376a653a25354327561a376a67474635163a653a2437562653232407430a3b7b397936470636043a3414031)) = box11104_9_gram36_run0 := by decide +kernel

private theorem box11104_9_gram36_run : box11104_9_gram26_right.bind (run row11104Orientation.signs 29 0x637575a4a76454a37563a653a342a376a653a25354327561a376a67474635163a653a2437562653232407430a3b7b397936470636043a3414031) = box11104_9_gram36_run0 :=
  box11104_9_gram36_run0_eq

def box11104_9_gram36 : Tree 12 := .close 29 0x637575a4a76454a37563a653a342a376a653a25354327561a376a67474635163a653a2437562653232407430a3b7b397936470636043a3414031
private theorem box11104_9_gram36_checked : box11104_9_gram36.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box11104_9_gram36_run (by decide +kernel)

def box11104_9_gram26 : Tree 12 := .split 0 0x0 3 4 (43281190780066) box11104_9_gram27 box11104_9_gram36
private theorem box11104_9_gram26_checked : box11104_9_gram26.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box11104_9_gram26_run box11104_9_gram26_left_eq box11104_9_gram26_right_eq box11104_9_gram27_checked box11104_9_gram36_checked

private def box11104_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram25_right.bind (run row11104Orientation.signs 1 0x6031))).map Grid.toRows)
private def box11104_9_gram37_run0 : Option (Grid 12) := box11104_9_gram37_run0Rows.map Grid.ofRows
private theorem box11104_9_gram37_run0_eq : (box11104_9_gram25_right.bind (run row11104Orientation.signs 1 0x6031)) = box11104_9_gram37_run0 := by decide +kernel

private theorem box11104_9_gram37_run : box11104_9_gram25_right.bind (run row11104Orientation.signs 1 0x6031) = box11104_9_gram37_run0 :=
  box11104_9_gram37_run0_eq

private def box11104_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram37_run0 0 0 3 4 (43281190780066) false).map Grid.toRows)
private def box11104_9_gram37_left : Option (Grid 12) := box11104_9_gram37_leftRows.map Grid.ofRows
private theorem box11104_9_gram37_left_eq : splitChild? row11104Orientation.signs box11104_9_gram37_run0 0 0 3 4 (43281190780066) false = box11104_9_gram37_left := by decide +kernel

private def box11104_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram37_run0 0 0 3 4 (43281190780066) true).map Grid.toRows)
private def box11104_9_gram37_right : Option (Grid 12) := box11104_9_gram37_rightRows.map Grid.ofRows
private theorem box11104_9_gram37_right_eq : splitChild? row11104Orientation.signs box11104_9_gram37_run0 0 0 3 4 (43281190780066) true = box11104_9_gram37_right := by decide +kernel

private def box11104_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram37_left.bind (run row11104Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11104_9_gram38_run0 : Option (Grid 12) := box11104_9_gram38_run0Rows.map Grid.ofRows
private theorem box11104_9_gram38_run0_eq : (box11104_9_gram37_left.bind (run row11104Orientation.signs 2 0x32404031)) = box11104_9_gram38_run0 := by decide +kernel

private theorem box11104_9_gram38_run : box11104_9_gram37_left.bind (run row11104Orientation.signs 2 0x32404031) = box11104_9_gram38_run0 :=
  box11104_9_gram38_run0_eq

private def box11104_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram38_run0 0 0 3 6 (101383178692875) false).map Grid.toRows)
private def box11104_9_gram38_left : Option (Grid 12) := box11104_9_gram38_leftRows.map Grid.ofRows
private theorem box11104_9_gram38_left_eq : splitChild? row11104Orientation.signs box11104_9_gram38_run0 0 0 3 6 (101383178692875) false = box11104_9_gram38_left := by decide +kernel

private def box11104_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram38_run0 0 0 3 6 (101383178692875) true).map Grid.toRows)
private def box11104_9_gram38_right : Option (Grid 12) := box11104_9_gram38_rightRows.map Grid.ofRows
private theorem box11104_9_gram38_right_eq : splitChild? row11104Orientation.signs box11104_9_gram38_run0 0 0 3 6 (101383178692875) true = box11104_9_gram38_right := by decide +kernel

private def box11104_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram38_left.bind (run row11104Orientation.signs 2 0x54637263))).map Grid.toRows)
private def box11104_9_gram39_run0 : Option (Grid 12) := box11104_9_gram39_run0Rows.map Grid.ofRows
private theorem box11104_9_gram39_run0_eq : (box11104_9_gram38_left.bind (run row11104Orientation.signs 2 0x54637263)) = box11104_9_gram39_run0 := by decide +kernel

private theorem box11104_9_gram39_run : box11104_9_gram38_left.bind (run row11104Orientation.signs 2 0x54637263) = box11104_9_gram39_run0 :=
  box11104_9_gram39_run0_eq

private def box11104_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram39_run0 0 0 3 4 (33299298820990) false).map Grid.toRows)
private def box11104_9_gram39_left : Option (Grid 12) := box11104_9_gram39_leftRows.map Grid.ofRows
private theorem box11104_9_gram39_left_eq : splitChild? row11104Orientation.signs box11104_9_gram39_run0 0 0 3 4 (33299298820990) false = box11104_9_gram39_left := by decide +kernel

private def box11104_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram39_run0 0 0 3 4 (33299298820990) true).map Grid.toRows)
private def box11104_9_gram39_right : Option (Grid 12) := box11104_9_gram39_rightRows.map Grid.ofRows
private theorem box11104_9_gram39_right_eq : splitChild? row11104Orientation.signs box11104_9_gram39_run0 0 0 3 4 (33299298820990) true = box11104_9_gram39_right := by decide +kernel

private def box11104_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram39_left.bind (run row11104Orientation.signs 22 0xb593a64395437521217032407520b398a376a674936474637163516370636543614360435043a34174314031))).map Grid.toRows)
private def box11104_9_gram40_run0 : Option (Grid 12) := box11104_9_gram40_run0Rows.map Grid.ofRows
private theorem box11104_9_gram40_run0_eq : (box11104_9_gram39_left.bind (run row11104Orientation.signs 22 0xb593a64395437521217032407520b398a376a674936474637163516370636543614360435043a34174314031)) = box11104_9_gram40_run0 := by decide +kernel

private theorem box11104_9_gram40_run : box11104_9_gram39_left.bind (run row11104Orientation.signs 22 0xb593a64395437521217032407520b398a376a674936474637163516370636543614360435043a34174314031) = box11104_9_gram40_run0 :=
  box11104_9_gram40_run0_eq

private def box11104_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram40_run0 0 0 3 6 (95807052133520) false).map Grid.toRows)
private def box11104_9_gram40_left : Option (Grid 12) := box11104_9_gram40_leftRows.map Grid.ofRows
private theorem box11104_9_gram40_left_eq : splitChild? row11104Orientation.signs box11104_9_gram40_run0 0 0 3 6 (95807052133520) false = box11104_9_gram40_left := by decide +kernel

private def box11104_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram40_run0 0 0 3 6 (95807052133520) true).map Grid.toRows)
private def box11104_9_gram40_right : Option (Grid 12) := box11104_9_gram40_rightRows.map Grid.ofRows
private theorem box11104_9_gram40_right_eq : splitChild? row11104Orientation.signs box11104_9_gram40_run0 0 0 3 6 (95807052133520) true = box11104_9_gram40_right := by decide +kernel

private def box11104_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram40_left.bind (run row11104Orientation.signs 32 0x715251427261213054bab5974276327672a575a4a25475635163a2436532a361326054bab497a197a376b493b483b5737563a643603175baa7b9b397a376a7649764936474637163614360436532))).map Grid.toRows)
private def box11104_9_gram41_run0 : Option (Grid 12) := box11104_9_gram41_run0Rows.map Grid.ofRows
private theorem box11104_9_gram41_run0_eq : (box11104_9_gram40_left.bind (run row11104Orientation.signs 32 0x715251427261213054bab5974276327672a575a4a25475635163a2436532a361326054bab497a197a376b493b483b5737563a643603175baa7b9b397a376a7649764936474637163614360436532)) = box11104_9_gram41_run0 := by decide +kernel

private def box11104_9_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram41_run0.bind (run row11104Orientation.signs 7 0x715251427261213054bab5974276))).map Grid.toRows)
private def box11104_9_gram41_run32 : Option (Grid 12) := box11104_9_gram41_run32Rows.map Grid.ofRows
private theorem box11104_9_gram41_run32_eq : (box11104_9_gram41_run0.bind (run row11104Orientation.signs 7 0x715251427261213054bab5974276)) = box11104_9_gram41_run32 := by decide +kernel

private theorem box11104_9_gram41_run : box11104_9_gram40_left.bind (run row11104Orientation.signs 39 0x715251427261213054bab5974276327672a575a4a25475635163a2436532a361326054bab497a197a376b493b483b5737563a643603175baa7b9b397a376a7649764936474637163614360436532) = box11104_9_gram41_run32 :=
  run_from_eq row11104Orientation.signs 32 7 0x715251427261213054bab5974276327672a575a4a25475635163a2436532a361326054bab497a197a376b493b483b5737563a643603175baa7b9b397a376a7649764936474637163614360436532 box11104_9_gram41_run0_eq (box11104_9_gram41_run32_eq)

def box11104_9_gram41 : Tree 12 := .close 39 0x715251427261213054bab5974276327672a575a4a25475635163a2436532a361326054bab497a197a376b493b483b5737563a643603175baa7b9b397a376a7649764936474637163614360436532
private theorem box11104_9_gram41_checked : box11104_9_gram41.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram40_left = true :=
  Tree.checkToFrom_close_eq box11104_9_gram41_run (by decide +kernel)

private def box11104_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram40_right.bind (run row11104Orientation.signs 32 0x71525142726121304276327672a575a451a4a164a2547163a643a24354bab497a3766194b493b483b573a643914375baa7b9b398b397a376a76497649364756374636532))).map Grid.toRows)
private def box11104_9_gram42_run0 : Option (Grid 12) := box11104_9_gram42_run0Rows.map Grid.ofRows
private theorem box11104_9_gram42_run0_eq : (box11104_9_gram40_right.bind (run row11104Orientation.signs 32 0x71525142726121304276327672a575a451a4a164a2547163a643a24354bab497a3766194b493b483b573a643914375baa7b9b398b397a376a76497649364756374636532)) = box11104_9_gram42_run0 := by decide +kernel

private def box11104_9_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram42_run0.bind (run row11104Orientation.signs 2 0x71525142))).map Grid.toRows)
private def box11104_9_gram42_run32 : Option (Grid 12) := box11104_9_gram42_run32Rows.map Grid.ofRows
private theorem box11104_9_gram42_run32_eq : (box11104_9_gram42_run0.bind (run row11104Orientation.signs 2 0x71525142)) = box11104_9_gram42_run32 := by decide +kernel

private theorem box11104_9_gram42_run : box11104_9_gram40_right.bind (run row11104Orientation.signs 34 0x71525142726121304276327672a575a451a4a164a2547163a643a24354bab497a3766194b493b483b573a643914375baa7b9b398b397a376a76497649364756374636532) = box11104_9_gram42_run32 :=
  run_from_eq row11104Orientation.signs 32 2 0x71525142726121304276327672a575a451a4a164a2547163a643a24354bab497a3766194b493b483b573a643914375baa7b9b398b397a376a76497649364756374636532 box11104_9_gram42_run0_eq (box11104_9_gram42_run32_eq)

def box11104_9_gram42 : Tree 12 := .close 34 0x71525142726121304276327672a575a451a4a164a2547163a643a24354bab497a3766194b493b483b573a643914375baa7b9b398b397a376a76497649364756374636532
private theorem box11104_9_gram42_checked : box11104_9_gram42.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram40_right = true :=
  Tree.checkToFrom_close_eq box11104_9_gram42_run (by decide +kernel)

def box11104_9_gram40 : Tree 12 := .split 22 0xb593a64395437521217032407520b398a376a674936474637163516370636543614360435043a34174314031 3 6 (95807052133520) box11104_9_gram41 box11104_9_gram42
private theorem box11104_9_gram40_checked : box11104_9_gram40.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram39_left = true :=
  Tree.checkToFrom_split_eq box11104_9_gram40_run box11104_9_gram40_left_eq box11104_9_gram40_right_eq box11104_9_gram41_checked box11104_9_gram42_checked

private def box11104_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram39_right.bind (run row11104Orientation.signs 19 0x72a4a25454a3a763726342635432a3413240a7b9a197a376a674976491647463614374324031))).map Grid.toRows)
private def box11104_9_gram43_run0 : Option (Grid 12) := box11104_9_gram43_run0Rows.map Grid.ofRows
private theorem box11104_9_gram43_run0_eq : (box11104_9_gram39_right.bind (run row11104Orientation.signs 19 0x72a4a25454a3a763726342635432a3413240a7b9a197a376a674976491647463614374324031)) = box11104_9_gram43_run0 := by decide +kernel

private theorem box11104_9_gram43_run : box11104_9_gram39_right.bind (run row11104Orientation.signs 19 0x72a4a25454a3a763726342635432a3413240a7b9a197a376a674976491647463614374324031) = box11104_9_gram43_run0 :=
  box11104_9_gram43_run0_eq

def box11104_9_gram43 : Tree 12 := .close 19 0x72a4a25454a3a763726342635432a3413240a7b9a197a376a674976491647463614374324031
private theorem box11104_9_gram43_checked : box11104_9_gram43.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram39_right = true :=
  Tree.checkToFrom_close_eq box11104_9_gram43_run (by decide +kernel)

def box11104_9_gram39 : Tree 12 := .split 2 0x54637263 3 4 (33299298820990) box11104_9_gram40 box11104_9_gram43
private theorem box11104_9_gram39_checked : box11104_9_gram39.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram38_left = true :=
  Tree.checkToFrom_split_eq box11104_9_gram39_run box11104_9_gram39_left_eq box11104_9_gram39_right_eq box11104_9_gram40_checked box11104_9_gram43_checked

private def box11104_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram38_right.bind (run row11104Orientation.signs 9 0xa674b673746375627432b386546372636543))).map Grid.toRows)
private def box11104_9_gram44_run0 : Option (Grid 12) := box11104_9_gram44_run0Rows.map Grid.ofRows
private theorem box11104_9_gram44_run0_eq : (box11104_9_gram38_right.bind (run row11104Orientation.signs 9 0xa674b673746375627432b386546372636543)) = box11104_9_gram44_run0 := by decide +kernel

private theorem box11104_9_gram44_run : box11104_9_gram38_right.bind (run row11104Orientation.signs 9 0xa674b673746375627432b386546372636543) = box11104_9_gram44_run0 :=
  box11104_9_gram44_run0_eq

private def box11104_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram44_run0 0 0 3 4 (33299298820990) false).map Grid.toRows)
private def box11104_9_gram44_left : Option (Grid 12) := box11104_9_gram44_leftRows.map Grid.ofRows
private theorem box11104_9_gram44_left_eq : splitChild? row11104Orientation.signs box11104_9_gram44_run0 0 0 3 4 (33299298820990) false = box11104_9_gram44_left := by decide +kernel

private def box11104_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram44_run0 0 0 3 4 (33299298820990) true).map Grid.toRows)
private def box11104_9_gram44_right : Option (Grid 12) := box11104_9_gram44_rightRows.map Grid.ofRows
private theorem box11104_9_gram44_right_eq : splitChild? row11104Orientation.signs box11104_9_gram44_run0 0 0 3 4 (33299298820990) true = box11104_9_gram44_right := by decide +kernel

private def box11104_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram44_left.bind (run row11104Orientation.signs 32 0x107371b2b172b162b2a5a254b6737263a243a3412170321054bab476b376a1547263706351626052b621217072b9b297b1a6a376b2a5a2543254657372637063a643a2439243514350436052b632b271217054ba72b9b1a6a376b2a575a4a164a2543254b573657372637063a643a243924350435062605254ba53b8a37675a43254b57365737563a6436532b271217054ba53b8b1a6a37675a4a164b57375637263a643653254baa37675a43254b573a643504354baa37675a4b573a64354bab197a37675a4b57354ba75a46194b274b493b483b183b673b573b273b5637563914365327261752121703240a7b9b398b39775a4976493647463716351637063814361436043a3414031))).map Grid.toRows)
private def box11104_9_gram45_run0 : Option (Grid 12) := box11104_9_gram45_run0Rows.map Grid.ofRows
private theorem box11104_9_gram45_run0_eq : (box11104_9_gram44_left.bind (run row11104Orientation.signs 32 0x107371b2b172b162b2a5a254b6737263a243a3412170321054bab476b376a1547263706351626052b621217072b9b297b1a6a376b2a5a2543254657372637063a643a2439243514350436052b632b271217054ba72b9b1a6a376b2a575a4a164a2543254b573657372637063a643a243924350435062605254ba53b8a37675a43254b57365737563a6436532b271217054ba53b8b1a6a37675a4a164b57375637263a643653254baa37675a43254b573a643504354baa37675a4b573a64354bab197a37675a4b57354ba75a46194b274b493b483b183b673b573b273b5637563914365327261752121703240a7b9b398b39775a4976493647463716351637063814361436043a3414031)) = box11104_9_gram45_run0 := by decide +kernel

private def box11104_9_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram45_run0.bind (run row11104Orientation.signs 32 0x107371b2b172b162b2a5a254b6737263a243a3412170321054bab476b376a1547263706351626052b621217072b9b297b1a6a376b2a5a2543254657372637063a643a2439243514350436052b632b271217054ba72b9b1a6a376b2a575a4a164a2543254b573657372637063a643a243924350435062605254ba53b8a37675a43254b57365737563a6436532b271217054ba53b8b1a6a37675a4a164b57375637263a643653254baa37675a43254b573a643504354baa37675a4b573a64354bab197a37675a4b57354ba))).map Grid.toRows)
private def box11104_9_gram45_run32 : Option (Grid 12) := box11104_9_gram45_run32Rows.map Grid.ofRows
private theorem box11104_9_gram45_run32_eq : (box11104_9_gram45_run0.bind (run row11104Orientation.signs 32 0x107371b2b172b162b2a5a254b6737263a243a3412170321054bab476b376a1547263706351626052b621217072b9b297b1a6a376b2a5a2543254657372637063a643a2439243514350436052b632b271217054ba72b9b1a6a376b2a575a4a164a2543254b573657372637063a643a243924350435062605254ba53b8a37675a43254b57365737563a6436532b271217054ba53b8b1a6a37675a4a164b57375637263a643653254baa37675a43254b573a643504354baa37675a4b573a64354bab197a37675a4b57354ba)) = box11104_9_gram45_run32 := by decide +kernel

private def box11104_9_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram45_run32.bind (run row11104Orientation.signs 32 0x107371b2b172b162b2a5a254b6737263a243a3412170321054bab476b376a1547263706351626052b621217072b9b297b1a6a376b2a5a2543254657372637063a643a2439243514350436052b632b271217054ba72b9b1a6a376b2a575a4a164a2543254b573657372637063a643a243924350435062605254ba53b8a37675a43254b57365737563a643))).map Grid.toRows)
private def box11104_9_gram45_run64 : Option (Grid 12) := box11104_9_gram45_run64Rows.map Grid.ofRows
private theorem box11104_9_gram45_run64_eq : (box11104_9_gram45_run32.bind (run row11104Orientation.signs 32 0x107371b2b172b162b2a5a254b6737263a243a3412170321054bab476b376a1547263706351626052b621217072b9b297b1a6a376b2a5a2543254657372637063a643a2439243514350436052b632b271217054ba72b9b1a6a376b2a575a4a164a2543254b573657372637063a643a243924350435062605254ba53b8a37675a43254b57365737563a643)) = box11104_9_gram45_run64 := by decide +kernel

private def box11104_9_gram45_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram45_run64.bind (run row11104Orientation.signs 32 0x107371b2b172b162b2a5a254b6737263a243a3412170321054bab476b376a1547263706351626052b621217072b9b297b1a6a376b2a5a2543254657372637063a643a243924351435043))).map Grid.toRows)
private def box11104_9_gram45_run96 : Option (Grid 12) := box11104_9_gram45_run96Rows.map Grid.ofRows
private theorem box11104_9_gram45_run96_eq : (box11104_9_gram45_run64.bind (run row11104Orientation.signs 32 0x107371b2b172b162b2a5a254b6737263a243a3412170321054bab476b376a1547263706351626052b621217072b9b297b1a6a376b2a5a2543254657372637063a643a243924351435043)) = box11104_9_gram45_run96 := by decide +kernel

private def box11104_9_gram45_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram45_run96.bind (run row11104Orientation.signs 5 0x107371b2b172b162b2a5))).map Grid.toRows)
private def box11104_9_gram45_run128 : Option (Grid 12) := box11104_9_gram45_run128Rows.map Grid.ofRows
private theorem box11104_9_gram45_run128_eq : (box11104_9_gram45_run96.bind (run row11104Orientation.signs 5 0x107371b2b172b162b2a5)) = box11104_9_gram45_run128 := by decide +kernel

private theorem box11104_9_gram45_run : box11104_9_gram44_left.bind (run row11104Orientation.signs 133 0x107371b2b172b162b2a5a254b6737263a243a3412170321054bab476b376a1547263706351626052b621217072b9b297b1a6a376b2a5a2543254657372637063a643a2439243514350436052b632b271217054ba72b9b1a6a376b2a575a4a164a2543254b573657372637063a643a243924350435062605254ba53b8a37675a43254b57365737563a6436532b271217054ba53b8b1a6a37675a4a164b57375637263a643653254baa37675a43254b573a643504354baa37675a4b573a64354bab197a37675a4b57354ba75a46194b274b493b483b183b673b573b273b5637563914365327261752121703240a7b9b398b39775a4976493647463716351637063814361436043a3414031) = box11104_9_gram45_run128 :=
  run_from_eq row11104Orientation.signs 32 101 0x107371b2b172b162b2a5a254b6737263a243a3412170321054bab476b376a1547263706351626052b621217072b9b297b1a6a376b2a5a2543254657372637063a643a2439243514350436052b632b271217054ba72b9b1a6a376b2a575a4a164a2543254b573657372637063a643a243924350435062605254ba53b8a37675a43254b57365737563a6436532b271217054ba53b8b1a6a37675a4a164b57375637263a643653254baa37675a43254b573a643504354baa37675a4b573a64354bab197a37675a4b57354ba75a46194b274b493b483b183b673b573b273b5637563914365327261752121703240a7b9b398b39775a4976493647463716351637063814361436043a3414031 box11104_9_gram45_run0_eq (run_from_eq row11104Orientation.signs 32 69 0x107371b2b172b162b2a5a254b6737263a243a3412170321054bab476b376a1547263706351626052b621217072b9b297b1a6a376b2a5a2543254657372637063a643a2439243514350436052b632b271217054ba72b9b1a6a376b2a575a4a164a2543254b573657372637063a643a243924350435062605254ba53b8a37675a43254b57365737563a6436532b271217054ba53b8b1a6a37675a4a164b57375637263a643653254baa37675a43254b573a643504354baa37675a4b573a64354bab197a37675a4b57354ba box11104_9_gram45_run32_eq (run_from_eq row11104Orientation.signs 32 37 0x107371b2b172b162b2a5a254b6737263a243a3412170321054bab476b376a1547263706351626052b621217072b9b297b1a6a376b2a5a2543254657372637063a643a2439243514350436052b632b271217054ba72b9b1a6a376b2a575a4a164a2543254b573657372637063a643a243924350435062605254ba53b8a37675a43254b57365737563a643 box11104_9_gram45_run64_eq (run_from_eq row11104Orientation.signs 32 5 0x107371b2b172b162b2a5a254b6737263a243a3412170321054bab476b376a1547263706351626052b621217072b9b297b1a6a376b2a5a2543254657372637063a643a243924351435043 box11104_9_gram45_run96_eq (box11104_9_gram45_run128_eq))))

def box11104_9_gram45 : Tree 12 := .close 133 0x107371b2b172b162b2a5a254b6737263a243a3412170321054bab476b376a1547263706351626052b621217072b9b297b1a6a376b2a5a2543254657372637063a643a2439243514350436052b632b271217054ba72b9b1a6a376b2a575a4a164a2543254b573657372637063a643a243924350435062605254ba53b8a37675a43254b57365737563a6436532b271217054ba53b8b1a6a37675a4a164b57375637263a643653254baa37675a43254b573a643504354baa37675a4b573a64354bab197a37675a4b57354ba75a46194b274b493b483b183b673b573b273b5637563914365327261752121703240a7b9b398b39775a4976493647463716351637063814361436043a3414031
private theorem box11104_9_gram45_checked : box11104_9_gram45.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram44_left = true :=
  Tree.checkToFrom_close_eq box11104_9_gram45_run (by decide +kernel)

private def box11104_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram44_right.bind (run row11104Orientation.signs 13 0xa25454a34263a2435432a3413240a397a3769764936474634031))).map Grid.toRows)
private def box11104_9_gram46_run0 : Option (Grid 12) := box11104_9_gram46_run0Rows.map Grid.ofRows
private theorem box11104_9_gram46_run0_eq : (box11104_9_gram44_right.bind (run row11104Orientation.signs 13 0xa25454a34263a2435432a3413240a397a3769764936474634031)) = box11104_9_gram46_run0 := by decide +kernel

private theorem box11104_9_gram46_run : box11104_9_gram44_right.bind (run row11104Orientation.signs 13 0xa25454a34263a2435432a3413240a397a3769764936474634031) = box11104_9_gram46_run0 :=
  box11104_9_gram46_run0_eq

def box11104_9_gram46 : Tree 12 := .close 13 0xa25454a34263a2435432a3413240a397a3769764936474634031
private theorem box11104_9_gram46_checked : box11104_9_gram46.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram44_right = true :=
  Tree.checkToFrom_close_eq box11104_9_gram46_run (by decide +kernel)

def box11104_9_gram44 : Tree 12 := .split 9 0xa674b673746375627432b386546372636543 3 4 (33299298820990) box11104_9_gram45 box11104_9_gram46
private theorem box11104_9_gram44_checked : box11104_9_gram44.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram38_right = true :=
  Tree.checkToFrom_split_eq box11104_9_gram44_run box11104_9_gram44_left_eq box11104_9_gram44_right_eq box11104_9_gram45_checked box11104_9_gram46_checked

def box11104_9_gram38 : Tree 12 := .split 2 0x32404031 3 6 (101383178692875) box11104_9_gram39 box11104_9_gram44
private theorem box11104_9_gram38_checked : box11104_9_gram38.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram37_left = true :=
  Tree.checkToFrom_split_eq box11104_9_gram38_run box11104_9_gram38_left_eq box11104_9_gram38_right_eq box11104_9_gram39_checked box11104_9_gram44_checked

private def box11104_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram37_right.bind (run row11104Orientation.signs 22 0x75a47563746354325376637575a4756374637562653274325432324074305463726370636543604340313240))).map Grid.toRows)
private def box11104_9_gram47_run0 : Option (Grid 12) := box11104_9_gram47_run0Rows.map Grid.ofRows
private theorem box11104_9_gram47_run0_eq : (box11104_9_gram37_right.bind (run row11104Orientation.signs 22 0x75a47563746354325376637575a4756374637562653274325432324074305463726370636543604340313240)) = box11104_9_gram47_run0 := by decide +kernel

private theorem box11104_9_gram47_run : box11104_9_gram37_right.bind (run row11104Orientation.signs 22 0x75a47563746354325376637575a4756374637562653274325432324074305463726370636543604340313240) = box11104_9_gram47_run0 :=
  box11104_9_gram47_run0_eq

def box11104_9_gram47 : Tree 12 := .close 22 0x75a47563746354325376637575a4756374637562653274325432324074305463726370636543604340313240
private theorem box11104_9_gram47_checked : box11104_9_gram47.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box11104_9_gram47_run (by decide +kernel)

def box11104_9_gram37 : Tree 12 := .split 1 0x6031 3 4 (43281190780066) box11104_9_gram38 box11104_9_gram47
private theorem box11104_9_gram37_checked : box11104_9_gram37.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram25_right = true :=
  Tree.checkToFrom_split_eq box11104_9_gram37_run box11104_9_gram37_left_eq box11104_9_gram37_right_eq box11104_9_gram38_checked box11104_9_gram47_checked

def box11104_9_gram25 : Tree 12 := .split 1 0x4031 3 6 (90230925574166) box11104_9_gram26 box11104_9_gram37
private theorem box11104_9_gram25_checked : box11104_9_gram25.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box11104_9_gram25_run box11104_9_gram25_left_eq box11104_9_gram25_right_eq box11104_9_gram26_checked box11104_9_gram37_checked

private def box11104_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram24_right.bind (run row11104Orientation.signs 13 0x7562a042926472634263924365326032324093646543a3414031))).map Grid.toRows)
private def box11104_9_gram48_run0 : Option (Grid 12) := box11104_9_gram48_run0Rows.map Grid.ofRows
private theorem box11104_9_gram48_run0_eq : (box11104_9_gram24_right.bind (run row11104Orientation.signs 13 0x7562a042926472634263924365326032324093646543a3414031)) = box11104_9_gram48_run0 := by decide +kernel

private theorem box11104_9_gram48_run : box11104_9_gram24_right.bind (run row11104Orientation.signs 13 0x7562a042926472634263924365326032324093646543a3414031) = box11104_9_gram48_run0 :=
  box11104_9_gram48_run0_eq

private def box11104_9_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram48_run0 0 0 3 6 (90230925574166) false).map Grid.toRows)
private def box11104_9_gram48_left : Option (Grid 12) := box11104_9_gram48_leftRows.map Grid.ofRows
private theorem box11104_9_gram48_left_eq : splitChild? row11104Orientation.signs box11104_9_gram48_run0 0 0 3 6 (90230925574166) false = box11104_9_gram48_left := by decide +kernel

private def box11104_9_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram48_run0 0 0 3 6 (90230925574166) true).map Grid.toRows)
private def box11104_9_gram48_right : Option (Grid 12) := box11104_9_gram48_rightRows.map Grid.ofRows
private theorem box11104_9_gram48_right_eq : splitChild? row11104Orientation.signs box11104_9_gram48_run0 0 0 3 6 (90230925574166) true = box11104_9_gram48_right := by decide +kernel

private def box11104_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram48_left.bind (run row11104Orientation.signs 32 0x54324321213032b7b3765376b3a5b2a5b6856375326554a3b673b5736573a253a243b3a2a372a34275ba72b9b2a5b573b273a253a243b3a2a372a342a73275bab5a9b2a5956454a3b273a253a243a372a342a732b5a9b3a995a3a253a243a372a342a732a340a0978653a25393629062a042a732a341a17275637263a2532143653254326032a341a3403240a1727261a297a0979264726342632163a253214390439362a3403240a0979264a25454634263706390626031))).map Grid.toRows)
private def box11104_9_gram49_run0 : Option (Grid 12) := box11104_9_gram49_run0Rows.map Grid.ofRows
private theorem box11104_9_gram49_run0_eq : (box11104_9_gram48_left.bind (run row11104Orientation.signs 32 0x54324321213032b7b3765376b3a5b2a5b6856375326554a3b673b5736573a253a243b3a2a372a34275ba72b9b2a5b573b273a253a243b3a2a372a342a73275bab5a9b2a5956454a3b273a253a243a372a342a732b5a9b3a995a3a253a243a372a342a732a340a0978653a25393629062a042a732a341a17275637263a2532143653254326032a341a3403240a1727261a297a0979264726342632163a253214390439362a3403240a0979264a25454634263706390626031)) = box11104_9_gram49_run0 := by decide +kernel

private def box11104_9_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram49_run0.bind (run row11104Orientation.signs 32 0x54324321213032b7b3765376b3a5b2a5b6856375326554a3b673b5736573a253a243b3a2a372a34275ba72b9b2a5b573b273a253a243b3a2a372a342a73275bab5a9b2a5956454a3b273a253a243a372a342a732b5a9b3a995a3a253a243a372a342a732a340a0978653a25393629062a042a732a341a172))).map Grid.toRows)
private def box11104_9_gram49_run32 : Option (Grid 12) := box11104_9_gram49_run32Rows.map Grid.ofRows
private theorem box11104_9_gram49_run32_eq : (box11104_9_gram49_run0.bind (run row11104Orientation.signs 32 0x54324321213032b7b3765376b3a5b2a5b6856375326554a3b673b5736573a253a243b3a2a372a34275ba72b9b2a5b573b273a253a243b3a2a372a342a73275bab5a9b2a5956454a3b273a253a243a372a342a732b5a9b3a995a3a253a243a372a342a732a340a0978653a25393629062a042a732a341a172)) = box11104_9_gram49_run32 := by decide +kernel

private def box11104_9_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram49_run32.bind (run row11104Orientation.signs 28 0x54324321213032b7b3765376b3a5b2a5b6856375326554a3b673b5736573a253a243b3a2a372a34275ba72b9b2a5b573b273a253a243b3a2))).map Grid.toRows)
private def box11104_9_gram49_run64 : Option (Grid 12) := box11104_9_gram49_run64Rows.map Grid.ofRows
private theorem box11104_9_gram49_run64_eq : (box11104_9_gram49_run32.bind (run row11104Orientation.signs 28 0x54324321213032b7b3765376b3a5b2a5b6856375326554a3b673b5736573a253a243b3a2a372a34275ba72b9b2a5b573b273a253a243b3a2)) = box11104_9_gram49_run64 := by decide +kernel

private theorem box11104_9_gram49_run : box11104_9_gram48_left.bind (run row11104Orientation.signs 92 0x54324321213032b7b3765376b3a5b2a5b6856375326554a3b673b5736573a253a243b3a2a372a34275ba72b9b2a5b573b273a253a243b3a2a372a342a73275bab5a9b2a5956454a3b273a253a243a372a342a732b5a9b3a995a3a253a243a372a342a732a340a0978653a25393629062a042a732a341a17275637263a2532143653254326032a341a3403240a1727261a297a0979264726342632163a253214390439362a3403240a0979264a25454634263706390626031) = box11104_9_gram49_run64 :=
  run_from_eq row11104Orientation.signs 32 60 0x54324321213032b7b3765376b3a5b2a5b6856375326554a3b673b5736573a253a243b3a2a372a34275ba72b9b2a5b573b273a253a243b3a2a372a342a73275bab5a9b2a5956454a3b273a253a243a372a342a732b5a9b3a995a3a253a243a372a342a732a340a0978653a25393629062a042a732a341a17275637263a2532143653254326032a341a3403240a1727261a297a0979264726342632163a253214390439362a3403240a0979264a25454634263706390626031 box11104_9_gram49_run0_eq (run_from_eq row11104Orientation.signs 32 28 0x54324321213032b7b3765376b3a5b2a5b6856375326554a3b673b5736573a253a243b3a2a372a34275ba72b9b2a5b573b273a253a243b3a2a372a342a73275bab5a9b2a5956454a3b273a253a243a372a342a732b5a9b3a995a3a253a243a372a342a732a340a0978653a25393629062a042a732a341a172 box11104_9_gram49_run32_eq (box11104_9_gram49_run64_eq))

def box11104_9_gram49 : Tree 12 := .close 92 0x54324321213032b7b3765376b3a5b2a5b6856375326554a3b673b5736573a253a243b3a2a372a34275ba72b9b2a5b573b273a253a243b3a2a372a342a73275bab5a9b2a5956454a3b273a253a243a372a342a732b5a9b3a995a3a253a243a372a342a732a340a0978653a25393629062a042a732a341a17275637263a2532143653254326032a341a3403240a1727261a297a0979264726342632163a253214390439362a3403240a0979264a25454634263706390626031
private theorem box11104_9_gram49_checked : box11104_9_gram49.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram48_left = true :=
  Tree.checkToFrom_close_eq box11104_9_gram49_run (by decide +kernel)

private def box11104_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram48_right.bind (run row11104Orientation.signs 4 0x3120326421434362))).map Grid.toRows)
private def box11104_9_gram50_run0 : Option (Grid 12) := box11104_9_gram50_run0Rows.map Grid.ofRows
private theorem box11104_9_gram50_run0_eq : (box11104_9_gram48_right.bind (run row11104Orientation.signs 4 0x3120326421434362)) = box11104_9_gram50_run0 := by decide +kernel

private theorem box11104_9_gram50_run : box11104_9_gram48_right.bind (run row11104Orientation.signs 4 0x3120326421434362) = box11104_9_gram50_run0 :=
  box11104_9_gram50_run0_eq

def box11104_9_gram50 : Tree 12 := .close 4 0x3120326421434362
private theorem box11104_9_gram50_checked : box11104_9_gram50.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram48_right = true :=
  Tree.checkToFrom_close_eq box11104_9_gram50_run (by decide +kernel)

def box11104_9_gram48 : Tree 12 := .split 13 0x7562a042926472634263924365326032324093646543a3414031 3 6 (90230925574166) box11104_9_gram49 box11104_9_gram50
private theorem box11104_9_gram48_checked : box11104_9_gram48.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box11104_9_gram48_run box11104_9_gram48_left_eq box11104_9_gram48_right_eq box11104_9_gram49_checked box11104_9_gram50_checked

def box11104_9_gram24 : Tree 12 := .split 0 0x0 3 4 (63244974698219) box11104_9_gram25 box11104_9_gram48
theorem box11104_9_gram24_checked : box11104_9_gram24.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box11104_9_gram24_run box11104_9_gram24_left_eq box11104_9_gram24_right_eq box11104_9_gram25_checked box11104_9_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

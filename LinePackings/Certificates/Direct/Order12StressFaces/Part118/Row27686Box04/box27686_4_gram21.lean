module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_4_gram21_run : box27686_4_gram20_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram20_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram20_left

private def box27686_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram20_left 0 0 3 7 (-37358548929089) false).map Grid.toRows)
private def box27686_4_gram21_left : Option (Grid 12) := box27686_4_gram21_leftRows.map Grid.ofRows
private theorem box27686_4_gram21_left_eq : splitChild? row27686Orientation.signs box27686_4_gram20_left 0 0 3 7 (-37358548929089) false = box27686_4_gram21_left := by decide +kernel

private def box27686_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram20_left 0 0 3 7 (-37358548929089) true).map Grid.toRows)
private def box27686_4_gram21_right : Option (Grid 12) := box27686_4_gram21_rightRows.map Grid.ofRows
private theorem box27686_4_gram21_right_eq : splitChild? row27686Orientation.signs box27686_4_gram20_left 0 0 3 7 (-37358548929089) true = box27686_4_gram21_right := by decide +kernel

private theorem box27686_4_gram22_run : box27686_4_gram21_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram21_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram21_left

private def box27686_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram21_left 0 0 1 7 (-157471987160356) false).map Grid.toRows)
private def box27686_4_gram22_left : Option (Grid 12) := box27686_4_gram22_leftRows.map Grid.ofRows
private theorem box27686_4_gram22_left_eq : splitChild? row27686Orientation.signs box27686_4_gram21_left 0 0 1 7 (-157471987160356) false = box27686_4_gram22_left := by decide +kernel

private def box27686_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram21_left 0 0 1 7 (-157471987160356) true).map Grid.toRows)
private def box27686_4_gram22_right : Option (Grid 12) := box27686_4_gram22_rightRows.map Grid.ofRows
private theorem box27686_4_gram22_right_eq : splitChild? row27686Orientation.signs box27686_4_gram21_left 0 0 1 7 (-157471987160356) true = box27686_4_gram22_right := by decide +kernel

private def box27686_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram22_left.bind (run row27686Orientation.signs 7 0x4391954191745471974075417031))).map Grid.toRows)
private def box27686_4_gram23_run0 : Option (Grid 12) := box27686_4_gram23_run0Rows.map Grid.ofRows
private theorem box27686_4_gram23_run0_eq : (box27686_4_gram22_left.bind (run row27686Orientation.signs 7 0x4391954191745471974075417031)) = box27686_4_gram23_run0 := by decide +kernel

private theorem box27686_4_gram23_run : box27686_4_gram22_left.bind (run row27686Orientation.signs 7 0x4391954191745471974075417031) = box27686_4_gram23_run0 :=
  box27686_4_gram23_run0_eq

private def box27686_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram23_run0 0 0 1 10 (62993015669375) false).map Grid.toRows)
private def box27686_4_gram23_left : Option (Grid 12) := box27686_4_gram23_leftRows.map Grid.ofRows
private theorem box27686_4_gram23_left_eq : splitChild? row27686Orientation.signs box27686_4_gram23_run0 0 0 1 10 (62993015669375) false = box27686_4_gram23_left := by decide +kernel

private def box27686_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram23_run0 0 0 1 10 (62993015669375) true).map Grid.toRows)
private def box27686_4_gram23_right : Option (Grid 12) := box27686_4_gram23_rightRows.map Grid.ofRows
private theorem box27686_4_gram23_right_eq : splitChild? row27686Orientation.signs box27686_4_gram23_run0 0 0 1 10 (62993015669375) true = box27686_4_gram23_right := by decide +kernel

private def box27686_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram23_left.bind (run row27686Orientation.signs 20 0x73a88793a34173419831974071a4a17491734391a47171a4a1749173a4717341703171a4a174a451))).map Grid.toRows)
private def box27686_4_gram24_run0 : Option (Grid 12) := box27686_4_gram24_run0Rows.map Grid.ofRows
private theorem box27686_4_gram24_run0_eq : (box27686_4_gram23_left.bind (run row27686Orientation.signs 20 0x73a88793a34173419831974071a4a17491734391a47171a4a1749173a4717341703171a4a174a451)) = box27686_4_gram24_run0 := by decide +kernel

private theorem box27686_4_gram24_run : box27686_4_gram23_left.bind (run row27686Orientation.signs 20 0x73a88793a34173419831974071a4a17491734391a47171a4a1749173a4717341703171a4a174a451) = box27686_4_gram24_run0 :=
  box27686_4_gram24_run0_eq

def box27686_4_gram24 : Tree 12 := .close 20 0x73a88793a34173419831974071a4a17491734391a47171a4a1749173a4717341703171a4a174a451
private theorem box27686_4_gram24_checked : box27686_4_gram24.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram23_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram24_run (by decide +kernel)

private def box27686_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram23_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_4_gram25_run0 : Option (Grid 12) := box27686_4_gram25_run0Rows.map Grid.ofRows
private theorem box27686_4_gram25_run0_eq : (box27686_4_gram23_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_4_gram25_run0 := by decide +kernel

private theorem box27686_4_gram25_run : box27686_4_gram23_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_4_gram25_run0 :=
  box27686_4_gram25_run0_eq

private def box27686_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram25_run0 0 0 3 7 (-61565551112582) false).map Grid.toRows)
private def box27686_4_gram25_left : Option (Grid 12) := box27686_4_gram25_leftRows.map Grid.ofRows
private theorem box27686_4_gram25_left_eq : splitChild? row27686Orientation.signs box27686_4_gram25_run0 0 0 3 7 (-61565551112582) false = box27686_4_gram25_left := by decide +kernel

private def box27686_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram25_run0 0 0 3 7 (-61565551112582) true).map Grid.toRows)
private def box27686_4_gram25_right : Option (Grid 12) := box27686_4_gram25_rightRows.map Grid.ofRows
private theorem box27686_4_gram25_right_eq : splitChild? row27686Orientation.signs box27686_4_gram25_run0 0 0 3 7 (-61565551112582) true = box27686_4_gram25_right := by decide +kernel

private def box27686_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram25_left.bind (run row27686Orientation.signs 10 0x73a88793a3417341983191734391974091737031))).map Grid.toRows)
private def box27686_4_gram26_run0 : Option (Grid 12) := box27686_4_gram26_run0Rows.map Grid.ofRows
private theorem box27686_4_gram26_run0_eq : (box27686_4_gram25_left.bind (run row27686Orientation.signs 10 0x73a88793a3417341983191734391974091737031)) = box27686_4_gram26_run0 := by decide +kernel

private theorem box27686_4_gram26_run : box27686_4_gram25_left.bind (run row27686Orientation.signs 10 0x73a88793a3417341983191734391974091737031) = box27686_4_gram26_run0 :=
  box27686_4_gram26_run0_eq

def box27686_4_gram26 : Tree 12 := .close 10 0x73a88793a3417341983191734391974091737031
private theorem box27686_4_gram26_checked : box27686_4_gram26.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram26_run (by decide +kernel)

private def box27686_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram25_right.bind (run row27686Orientation.signs 6 0x917390734031437097407031))).map Grid.toRows)
private def box27686_4_gram27_run0 : Option (Grid 12) := box27686_4_gram27_run0Rows.map Grid.ofRows
private theorem box27686_4_gram27_run0_eq : (box27686_4_gram25_right.bind (run row27686Orientation.signs 6 0x917390734031437097407031)) = box27686_4_gram27_run0 := by decide +kernel

private theorem box27686_4_gram27_run : box27686_4_gram25_right.bind (run row27686Orientation.signs 6 0x917390734031437097407031) = box27686_4_gram27_run0 :=
  box27686_4_gram27_run0_eq

private def box27686_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram27_run0 0 0 1 10 (86612758542120) false).map Grid.toRows)
private def box27686_4_gram27_left : Option (Grid 12) := box27686_4_gram27_leftRows.map Grid.ofRows
private theorem box27686_4_gram27_left_eq : splitChild? row27686Orientation.signs box27686_4_gram27_run0 0 0 1 10 (86612758542120) false = box27686_4_gram27_left := by decide +kernel

private def box27686_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram27_run0 0 0 1 10 (86612758542120) true).map Grid.toRows)
private def box27686_4_gram27_right : Option (Grid 12) := box27686_4_gram27_rightRows.map Grid.ofRows
private theorem box27686_4_gram27_right_eq : splitChild? row27686Orientation.signs box27686_4_gram27_run0 0 0 1 10 (86612758542120) true = box27686_4_gram27_right := by decide +kernel

private def box27686_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram27_left.bind (run row27686Orientation.signs 10 0xa983a3419230321021a7957375a1a47198319740))).map Grid.toRows)
private def box27686_4_gram28_run0 : Option (Grid 12) := box27686_4_gram28_run0Rows.map Grid.ofRows
private theorem box27686_4_gram28_run0_eq : (box27686_4_gram27_left.bind (run row27686Orientation.signs 10 0xa983a3419230321021a7957375a1a47198319740)) = box27686_4_gram28_run0 := by decide +kernel

private theorem box27686_4_gram28_run : box27686_4_gram27_left.bind (run row27686Orientation.signs 10 0xa983a3419230321021a7957375a1a47198319740) = box27686_4_gram28_run0 :=
  box27686_4_gram28_run0_eq

private def box27686_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram28_run0 0 0 1 7 (-181091730033101) false).map Grid.toRows)
private def box27686_4_gram28_left : Option (Grid 12) := box27686_4_gram28_leftRows.map Grid.ofRows
private theorem box27686_4_gram28_left_eq : splitChild? row27686Orientation.signs box27686_4_gram28_run0 0 0 1 7 (-181091730033101) false = box27686_4_gram28_left := by decide +kernel

private def box27686_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram28_run0 0 0 1 7 (-181091730033101) true).map Grid.toRows)
private def box27686_4_gram28_right : Option (Grid 12) := box27686_4_gram28_rightRows.map Grid.ofRows
private theorem box27686_4_gram28_right_eq : splitChild? row27686Orientation.signs box27686_4_gram28_run0 0 0 1 7 (-181091730033101) true = box27686_4_gram28_right := by decide +kernel

private def box27686_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram28_left.bind (run row27686Orientation.signs 20 0x20a5a094a974a983907398538532a032503282a152a18291a471a271927182713271a25170312170))).map Grid.toRows)
private def box27686_4_gram29_run0 : Option (Grid 12) := box27686_4_gram29_run0Rows.map Grid.ofRows
private theorem box27686_4_gram29_run0_eq : (box27686_4_gram28_left.bind (run row27686Orientation.signs 20 0x20a5a094a974a983907398538532a032503282a152a18291a471a271927182713271a25170312170)) = box27686_4_gram29_run0 := by decide +kernel

private theorem box27686_4_gram29_run : box27686_4_gram28_left.bind (run row27686Orientation.signs 20 0x20a5a094a974a983907398538532a032503282a152a18291a471a271927182713271a25170312170) = box27686_4_gram29_run0 :=
  box27686_4_gram29_run0_eq

def box27686_4_gram29 : Tree 12 := .close 20 0x20a5a094a974a983907398538532a032503282a152a18291a471a271927182713271a25170312170
private theorem box27686_4_gram29_checked : box27686_4_gram29.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram28_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram29_run (by decide +kernel)

private def box27686_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram28_right.bind (run row27686Orientation.signs 11 0xa98398a1a971a34198319740a9749173a47173417031))).map Grid.toRows)
private def box27686_4_gram30_run0 : Option (Grid 12) := box27686_4_gram30_run0Rows.map Grid.ofRows
private theorem box27686_4_gram30_run0_eq : (box27686_4_gram28_right.bind (run row27686Orientation.signs 11 0xa98398a1a971a34198319740a9749173a47173417031)) = box27686_4_gram30_run0 := by decide +kernel

private theorem box27686_4_gram30_run : box27686_4_gram28_right.bind (run row27686Orientation.signs 11 0xa98398a1a971a34198319740a9749173a47173417031) = box27686_4_gram30_run0 :=
  box27686_4_gram30_run0_eq

def box27686_4_gram30 : Tree 12 := .close 11 0xa98398a1a971a34198319740a9749173a47173417031
private theorem box27686_4_gram30_checked : box27686_4_gram30.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram30_run (by decide +kernel)

def box27686_4_gram28 : Tree 12 := .split 10 0xa983a3419230321021a7957375a1a47198319740 1 7 (-181091730033101) box27686_4_gram29 box27686_4_gram30
private theorem box27686_4_gram28_checked : box27686_4_gram28.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram27_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram28_run box27686_4_gram28_left_eq box27686_4_gram28_right_eq box27686_4_gram29_checked box27686_4_gram30_checked

private theorem box27686_4_gram31_run : box27686_4_gram27_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram27_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram27_right

private def box27686_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram27_right 0 0 1 7 (-181091730033101) false).map Grid.toRows)
private def box27686_4_gram31_left : Option (Grid 12) := box27686_4_gram31_leftRows.map Grid.ofRows
private theorem box27686_4_gram31_left_eq : splitChild? row27686Orientation.signs box27686_4_gram27_right 0 0 1 7 (-181091730033101) false = box27686_4_gram31_left := by decide +kernel

private def box27686_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram27_right 0 0 1 7 (-181091730033101) true).map Grid.toRows)
private def box27686_4_gram31_right : Option (Grid 12) := box27686_4_gram31_rightRows.map Grid.ofRows
private theorem box27686_4_gram31_right_eq : splitChild? row27686Orientation.signs box27686_4_gram27_right 0 0 1 7 (-181091730033101) true = box27686_4_gram31_right := by decide +kernel

private def box27686_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram31_left.bind (run row27686Orientation.signs 2 0x74107031))).map Grid.toRows)
private def box27686_4_gram32_run0 : Option (Grid 12) := box27686_4_gram32_run0Rows.map Grid.ofRows
private theorem box27686_4_gram32_run0_eq : (box27686_4_gram31_left.bind (run row27686Orientation.signs 2 0x74107031)) = box27686_4_gram32_run0 := by decide +kernel

private theorem box27686_4_gram32_run : box27686_4_gram31_left.bind (run row27686Orientation.signs 2 0x74107031) = box27686_4_gram32_run0 :=
  box27686_4_gram32_run0_eq

def box27686_4_gram32 : Tree 12 := .close 2 0x74107031
private theorem box27686_4_gram32_checked : box27686_4_gram32.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram31_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram32_run (by decide +kernel)

private def box27686_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram31_right.bind (run row27686Orientation.signs 11 0xa08480a38493a0838091a341a04198319173a4714371))).map Grid.toRows)
private def box27686_4_gram33_run0 : Option (Grid 12) := box27686_4_gram33_run0Rows.map Grid.ofRows
private theorem box27686_4_gram33_run0_eq : (box27686_4_gram31_right.bind (run row27686Orientation.signs 11 0xa08480a38493a0838091a341a04198319173a4714371)) = box27686_4_gram33_run0 := by decide +kernel

private theorem box27686_4_gram33_run : box27686_4_gram31_right.bind (run row27686Orientation.signs 11 0xa08480a38493a0838091a341a04198319173a4714371) = box27686_4_gram33_run0 :=
  box27686_4_gram33_run0_eq

def box27686_4_gram33 : Tree 12 := .close 11 0xa08480a38493a0838091a341a04198319173a4714371
private theorem box27686_4_gram33_checked : box27686_4_gram33.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram31_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram33_run (by decide +kernel)

def box27686_4_gram31 : Tree 12 := .split 0 0x0 1 7 (-181091730033101) box27686_4_gram32 box27686_4_gram33
private theorem box27686_4_gram31_checked : box27686_4_gram31.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram27_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram31_run box27686_4_gram31_left_eq box27686_4_gram31_right_eq box27686_4_gram32_checked box27686_4_gram33_checked

def box27686_4_gram27 : Tree 12 := .split 6 0x917390734031437097407031 1 10 (86612758542120) box27686_4_gram28 box27686_4_gram31
private theorem box27686_4_gram27_checked : box27686_4_gram27.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram25_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram27_run box27686_4_gram27_left_eq box27686_4_gram27_right_eq box27686_4_gram28_checked box27686_4_gram31_checked

def box27686_4_gram25 : Tree 12 := .split 1 0xa471 3 7 (-61565551112582) box27686_4_gram26 box27686_4_gram27
private theorem box27686_4_gram25_checked : box27686_4_gram25.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram23_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram25_run box27686_4_gram25_left_eq box27686_4_gram25_right_eq box27686_4_gram26_checked box27686_4_gram27_checked

def box27686_4_gram23 : Tree 12 := .split 7 0x4391954191745471974075417031 1 10 (62993015669375) box27686_4_gram24 box27686_4_gram25
private theorem box27686_4_gram23_checked : box27686_4_gram23.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram22_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram23_run box27686_4_gram23_left_eq box27686_4_gram23_right_eq box27686_4_gram24_checked box27686_4_gram25_checked

private def box27686_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram22_right.bind (run row27686Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27686_4_gram34_run0 : Option (Grid 12) := box27686_4_gram34_run0Rows.map Grid.ofRows
private theorem box27686_4_gram34_run0_eq : (box27686_4_gram22_right.bind (run row27686Orientation.signs 1 0x5471)) = box27686_4_gram34_run0 := by decide +kernel

private theorem box27686_4_gram34_run : box27686_4_gram22_right.bind (run row27686Orientation.signs 1 0x5471) = box27686_4_gram34_run0 :=
  box27686_4_gram34_run0_eq

private def box27686_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram34_run0 0 0 1 10 (62993015669375) false).map Grid.toRows)
private def box27686_4_gram34_left : Option (Grid 12) := box27686_4_gram34_leftRows.map Grid.ofRows
private theorem box27686_4_gram34_left_eq : splitChild? row27686Orientation.signs box27686_4_gram34_run0 0 0 1 10 (62993015669375) false = box27686_4_gram34_left := by decide +kernel

private def box27686_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram34_run0 0 0 1 10 (62993015669375) true).map Grid.toRows)
private def box27686_4_gram34_right : Option (Grid 12) := box27686_4_gram34_rightRows.map Grid.ofRows
private theorem box27686_4_gram34_right_eq : splitChild? row27686Orientation.signs box27686_4_gram34_run0 0 0 1 10 (62993015669375) true = box27686_4_gram34_right := by decide +kernel

private def box27686_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram34_left.bind (run row27686Orientation.signs 5 0x43757341437575a154a1))).map Grid.toRows)
private def box27686_4_gram35_run0 : Option (Grid 12) := box27686_4_gram35_run0Rows.map Grid.ofRows
private theorem box27686_4_gram35_run0_eq : (box27686_4_gram34_left.bind (run row27686Orientation.signs 5 0x43757341437575a154a1)) = box27686_4_gram35_run0 := by decide +kernel

private theorem box27686_4_gram35_run : box27686_4_gram34_left.bind (run row27686Orientation.signs 5 0x43757341437575a154a1) = box27686_4_gram35_run0 :=
  box27686_4_gram35_run0_eq

private def box27686_4_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram35_run0 0 0 1 7 (-133852244287611) false).map Grid.toRows)
private def box27686_4_gram35_left : Option (Grid 12) := box27686_4_gram35_leftRows.map Grid.ofRows
private theorem box27686_4_gram35_left_eq : splitChild? row27686Orientation.signs box27686_4_gram35_run0 0 0 1 7 (-133852244287611) false = box27686_4_gram35_left := by decide +kernel

private def box27686_4_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram35_run0 0 0 1 7 (-133852244287611) true).map Grid.toRows)
private def box27686_4_gram35_right : Option (Grid 12) := box27686_4_gram35_rightRows.map Grid.ofRows
private theorem box27686_4_gram35_right_eq : splitChild? row27686Orientation.signs box27686_4_gram35_run0 0 0 1 7 (-133852244287611) true = box27686_4_gram35_right := by decide +kernel

private def box27686_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram35_left.bind (run row27686Orientation.signs 4 0x4173734143717341))).map Grid.toRows)
private def box27686_4_gram36_run0 : Option (Grid 12) := box27686_4_gram36_run0Rows.map Grid.ofRows
private theorem box27686_4_gram36_run0_eq : (box27686_4_gram35_left.bind (run row27686Orientation.signs 4 0x4173734143717341)) = box27686_4_gram36_run0 := by decide +kernel

private theorem box27686_4_gram36_run : box27686_4_gram35_left.bind (run row27686Orientation.signs 4 0x4173734143717341) = box27686_4_gram36_run0 :=
  box27686_4_gram36_run0_eq

def box27686_4_gram36 : Tree 12 := .close 4 0x4173734143717341
private theorem box27686_4_gram36_checked : box27686_4_gram36.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram35_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram36_run (by decide +kernel)

private def box27686_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram35_right.bind (run row27686Orientation.signs 6 0x714343717341437575a17341))).map Grid.toRows)
private def box27686_4_gram37_run0 : Option (Grid 12) := box27686_4_gram37_run0Rows.map Grid.ofRows
private theorem box27686_4_gram37_run0_eq : (box27686_4_gram35_right.bind (run row27686Orientation.signs 6 0x714343717341437575a17341)) = box27686_4_gram37_run0 := by decide +kernel

private theorem box27686_4_gram37_run : box27686_4_gram35_right.bind (run row27686Orientation.signs 6 0x714343717341437575a17341) = box27686_4_gram37_run0 :=
  box27686_4_gram37_run0_eq

def box27686_4_gram37 : Tree 12 := .close 6 0x714343717341437575a17341
private theorem box27686_4_gram37_checked : box27686_4_gram37.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram35_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram37_run (by decide +kernel)

def box27686_4_gram35 : Tree 12 := .split 5 0x43757341437575a154a1 1 7 (-133852244287611) box27686_4_gram36 box27686_4_gram37
private theorem box27686_4_gram35_checked : box27686_4_gram35.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram34_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram35_run box27686_4_gram35_left_eq box27686_4_gram35_right_eq box27686_4_gram36_checked box27686_4_gram37_checked

private theorem box27686_4_gram38_run : box27686_4_gram34_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram34_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram34_right

private def box27686_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram34_right 0 0 1 7 (-133852244287611) false).map Grid.toRows)
private def box27686_4_gram38_left : Option (Grid 12) := box27686_4_gram38_leftRows.map Grid.ofRows
private theorem box27686_4_gram38_left_eq : splitChild? row27686Orientation.signs box27686_4_gram34_right 0 0 1 7 (-133852244287611) false = box27686_4_gram38_left := by decide +kernel

private def box27686_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram34_right 0 0 1 7 (-133852244287611) true).map Grid.toRows)
private def box27686_4_gram38_right : Option (Grid 12) := box27686_4_gram38_rightRows.map Grid.ofRows
private theorem box27686_4_gram38_right_eq : splitChild? row27686Orientation.signs box27686_4_gram34_right 0 0 1 7 (-133852244287611) true = box27686_4_gram38_right := by decide +kernel

private def box27686_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram38_left.bind (run row27686Orientation.signs 6 0x417343717341437575a15471))).map Grid.toRows)
private def box27686_4_gram39_run0 : Option (Grid 12) := box27686_4_gram39_run0Rows.map Grid.ofRows
private theorem box27686_4_gram39_run0_eq : (box27686_4_gram38_left.bind (run row27686Orientation.signs 6 0x417343717341437575a15471)) = box27686_4_gram39_run0 := by decide +kernel

private theorem box27686_4_gram39_run : box27686_4_gram38_left.bind (run row27686Orientation.signs 6 0x417343717341437575a15471) = box27686_4_gram39_run0 :=
  box27686_4_gram39_run0_eq

def box27686_4_gram39 : Tree 12 := .close 6 0x417343717341437575a15471
private theorem box27686_4_gram39_checked : box27686_4_gram39.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram38_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram39_run (by decide +kernel)

private def box27686_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram38_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471))).map Grid.toRows)
private def box27686_4_gram40_run0 : Option (Grid 12) := box27686_4_gram40_run0Rows.map Grid.ofRows
private theorem box27686_4_gram40_run0_eq : (box27686_4_gram38_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471)) = box27686_4_gram40_run0 := by decide +kernel

private theorem box27686_4_gram40_run : box27686_4_gram38_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471) = box27686_4_gram40_run0 :=
  box27686_4_gram40_run0_eq

def box27686_4_gram40 : Tree 12 := .close 5 0x7341437575a154a1a471
private theorem box27686_4_gram40_checked : box27686_4_gram40.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram38_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram40_run (by decide +kernel)

def box27686_4_gram38 : Tree 12 := .split 0 0x0 1 7 (-133852244287611) box27686_4_gram39 box27686_4_gram40
private theorem box27686_4_gram38_checked : box27686_4_gram38.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram34_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram38_run box27686_4_gram38_left_eq box27686_4_gram38_right_eq box27686_4_gram39_checked box27686_4_gram40_checked

def box27686_4_gram34 : Tree 12 := .split 1 0x5471 1 10 (62993015669375) box27686_4_gram35 box27686_4_gram38
private theorem box27686_4_gram34_checked : box27686_4_gram34.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram22_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram34_run box27686_4_gram34_left_eq box27686_4_gram34_right_eq box27686_4_gram35_checked box27686_4_gram38_checked

def box27686_4_gram22 : Tree 12 := .split 0 0x0 1 7 (-157471987160356) box27686_4_gram23 box27686_4_gram34
private theorem box27686_4_gram22_checked : box27686_4_gram22.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram21_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram22_run box27686_4_gram22_left_eq box27686_4_gram22_right_eq box27686_4_gram23_checked box27686_4_gram34_checked

private theorem box27686_4_gram41_run : box27686_4_gram21_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram21_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram21_right

private def box27686_4_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram21_right 0 0 1 7 (-157471987160356) false).map Grid.toRows)
private def box27686_4_gram41_left : Option (Grid 12) := box27686_4_gram41_leftRows.map Grid.ofRows
private theorem box27686_4_gram41_left_eq : splitChild? row27686Orientation.signs box27686_4_gram21_right 0 0 1 7 (-157471987160356) false = box27686_4_gram41_left := by decide +kernel

private def box27686_4_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram21_right 0 0 1 7 (-157471987160356) true).map Grid.toRows)
private def box27686_4_gram41_right : Option (Grid 12) := box27686_4_gram41_rightRows.map Grid.ofRows
private theorem box27686_4_gram41_right_eq : splitChild? row27686Orientation.signs box27686_4_gram21_right 0 0 1 7 (-157471987160356) true = box27686_4_gram41_right := by decide +kernel

private def box27686_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram41_left.bind (run row27686Orientation.signs 6 0x907397407130213032717041))).map Grid.toRows)
private def box27686_4_gram42_run0 : Option (Grid 12) := box27686_4_gram42_run0Rows.map Grid.ofRows
private theorem box27686_4_gram42_run0_eq : (box27686_4_gram41_left.bind (run row27686Orientation.signs 6 0x907397407130213032717041)) = box27686_4_gram42_run0 := by decide +kernel

private theorem box27686_4_gram42_run : box27686_4_gram41_left.bind (run row27686Orientation.signs 6 0x907397407130213032717041) = box27686_4_gram42_run0 :=
  box27686_4_gram42_run0_eq

private def box27686_4_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram42_run0 0 0 1 10 (62993015669375) false).map Grid.toRows)
private def box27686_4_gram42_left : Option (Grid 12) := box27686_4_gram42_leftRows.map Grid.ofRows
private theorem box27686_4_gram42_left_eq : splitChild? row27686Orientation.signs box27686_4_gram42_run0 0 0 1 10 (62993015669375) false = box27686_4_gram42_left := by decide +kernel

private def box27686_4_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram42_run0 0 0 1 10 (62993015669375) true).map Grid.toRows)
private def box27686_4_gram42_right : Option (Grid 12) := box27686_4_gram42_rightRows.map Grid.ofRows
private theorem box27686_4_gram42_right_eq : splitChild? row27686Orientation.signs box27686_4_gram42_run0 0 0 1 10 (62993015669375) true = box27686_4_gram42_right := by decide +kernel

private def box27686_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram42_left.bind (run row27686Orientation.signs 32 0x21a7639771a4a174967390736073765375a1a471703163709740639771a4a174a4717031974071a4a174765375a1a471639771a4a47171a4a174a47171a4a1747653a47171a4a47196706370a17476536352a471632052a76097765375a1a271))).map Grid.toRows)
private def box27686_4_gram43_run0 : Option (Grid 12) := box27686_4_gram43_run0Rows.map Grid.ofRows
private theorem box27686_4_gram43_run0_eq : (box27686_4_gram42_left.bind (run row27686Orientation.signs 32 0x21a7639771a4a174967390736073765375a1a471703163709740639771a4a174a4717031974071a4a174765375a1a471639771a4a47171a4a174a47171a4a1747653a47171a4a47196706370a17476536352a471632052a76097765375a1a271)) = box27686_4_gram43_run0 := by decide +kernel

private def box27686_4_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram43_run0.bind (run row27686Orientation.signs 16 0x21a7639771a4a174967390736073765375a1a471703163709740639771a4a174))).map Grid.toRows)
private def box27686_4_gram43_run32 : Option (Grid 12) := box27686_4_gram43_run32Rows.map Grid.ofRows
private theorem box27686_4_gram43_run32_eq : (box27686_4_gram43_run0.bind (run row27686Orientation.signs 16 0x21a7639771a4a174967390736073765375a1a471703163709740639771a4a174)) = box27686_4_gram43_run32 := by decide +kernel

private theorem box27686_4_gram43_run : box27686_4_gram42_left.bind (run row27686Orientation.signs 48 0x21a7639771a4a174967390736073765375a1a471703163709740639771a4a174a4717031974071a4a174765375a1a471639771a4a47171a4a174a47171a4a1747653a47171a4a47196706370a17476536352a471632052a76097765375a1a271) = box27686_4_gram43_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x21a7639771a4a174967390736073765375a1a471703163709740639771a4a174a4717031974071a4a174765375a1a471639771a4a47171a4a174a47171a4a1747653a47171a4a47196706370a17476536352a471632052a76097765375a1a271 box27686_4_gram43_run0_eq (box27686_4_gram43_run32_eq)

private def box27686_4_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram43_run32 0 0 3 7 (-13151546745596) false).map Grid.toRows)
private def box27686_4_gram43_left : Option (Grid 12) := box27686_4_gram43_leftRows.map Grid.ofRows
private theorem box27686_4_gram43_left_eq : splitChild? row27686Orientation.signs box27686_4_gram43_run32 0 0 3 7 (-13151546745596) false = box27686_4_gram43_left := by decide +kernel

private def box27686_4_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram43_run32 0 0 3 7 (-13151546745596) true).map Grid.toRows)
private def box27686_4_gram43_right : Option (Grid 12) := box27686_4_gram43_rightRows.map Grid.ofRows
private theorem box27686_4_gram43_right_eq : splitChild? row27686Orientation.signs box27686_4_gram43_run32 0 0 3 7 (-13151546745596) true = box27686_4_gram43_right := by decide +kernel

private def box27686_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram43_left.bind (run row27686Orientation.signs 1 0x4370))).map Grid.toRows)
private def box27686_4_gram44_run0 : Option (Grid 12) := box27686_4_gram44_run0Rows.map Grid.ofRows
private theorem box27686_4_gram44_run0_eq : (box27686_4_gram43_left.bind (run row27686Orientation.signs 1 0x4370)) = box27686_4_gram44_run0 := by decide +kernel

private theorem box27686_4_gram44_run : box27686_4_gram43_left.bind (run row27686Orientation.signs 1 0x4370) = box27686_4_gram44_run0 :=
  box27686_4_gram44_run0_eq

private def box27686_4_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram44_run0 0 0 1 10 (41442886343524) false).map Grid.toRows)
private def box27686_4_gram44_left : Option (Grid 12) := box27686_4_gram44_leftRows.map Grid.ofRows
private theorem box27686_4_gram44_left_eq : splitChild? row27686Orientation.signs box27686_4_gram44_run0 0 0 1 10 (41442886343524) false = box27686_4_gram44_left := by decide +kernel

private def box27686_4_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram44_run0 0 0 1 10 (41442886343524) true).map Grid.toRows)
private def box27686_4_gram44_right : Option (Grid 12) := box27686_4_gram44_rightRows.map Grid.ofRows
private theorem box27686_4_gram44_right_eq : splitChild? row27686Orientation.signs box27686_4_gram44_run0 0 0 1 10 (41442886343524) true = box27686_4_gram44_right := by decide +kernel

private def box27686_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram44_left.bind (run row27686Orientation.signs 2 0x705275a1))).map Grid.toRows)
private def box27686_4_gram45_run0 : Option (Grid 12) := box27686_4_gram45_run0Rows.map Grid.ofRows
private theorem box27686_4_gram45_run0_eq : (box27686_4_gram44_left.bind (run row27686Orientation.signs 2 0x705275a1)) = box27686_4_gram45_run0 := by decide +kernel

private theorem box27686_4_gram45_run : box27686_4_gram44_left.bind (run row27686Orientation.signs 2 0x705275a1) = box27686_4_gram45_run0 :=
  box27686_4_gram45_run0_eq

def box27686_4_gram45 : Tree 12 := .close 2 0x705275a1
private theorem box27686_4_gram45_checked : box27686_4_gram45.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram44_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram45_run (by decide +kernel)

private def box27686_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram44_right.bind (run row27686Orientation.signs 18 0xa19791a471a4a983a471987097409140a97487a380a39073a071a341a041703171a4a471))).map Grid.toRows)
private def box27686_4_gram46_run0 : Option (Grid 12) := box27686_4_gram46_run0Rows.map Grid.ofRows
private theorem box27686_4_gram46_run0_eq : (box27686_4_gram44_right.bind (run row27686Orientation.signs 18 0xa19791a471a4a983a471987097409140a97487a380a39073a071a341a041703171a4a471)) = box27686_4_gram46_run0 := by decide +kernel

private theorem box27686_4_gram46_run : box27686_4_gram44_right.bind (run row27686Orientation.signs 18 0xa19791a471a4a983a471987097409140a97487a380a39073a071a341a041703171a4a471) = box27686_4_gram46_run0 :=
  box27686_4_gram46_run0_eq

def box27686_4_gram46 : Tree 12 := .close 18 0xa19791a471a4a983a471987097409140a97487a380a39073a071a341a041703171a4a471
private theorem box27686_4_gram46_checked : box27686_4_gram46.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram44_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram46_run (by decide +kernel)

def box27686_4_gram44 : Tree 12 := .split 1 0x4370 1 10 (41442886343524) box27686_4_gram45 box27686_4_gram46
private theorem box27686_4_gram44_checked : box27686_4_gram44.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram43_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram44_run box27686_4_gram44_left_eq box27686_4_gram44_right_eq box27686_4_gram45_checked box27686_4_gram46_checked

private def box27686_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram43_right.bind (run row27686Orientation.signs 32 0x30a880a7a397a0978793a9839073807398638763a07286a1a651a251a3417031a621a321a9704370974071302130321073a8639761a5a174879396736173907398637653a07275a1a471a271a2517031a621a32153219740713021306320321052a76397a974a17496736173765375a1a471a271a071a2517031637097407130213032106397a1749673217390736073765375a1a47132717031637097403210))).map Grid.toRows)
private def box27686_4_gram47_run0 : Option (Grid 12) := box27686_4_gram47_run0Rows.map Grid.ofRows
private theorem box27686_4_gram47_run0_eq : (box27686_4_gram43_right.bind (run row27686Orientation.signs 32 0x30a880a7a397a0978793a9839073807398638763a07286a1a651a251a3417031a621a321a9704370974071302130321073a8639761a5a174879396736173907398637653a07275a1a471a271a2517031a621a32153219740713021306320321052a76397a974a17496736173765375a1a471a271a071a2517031637097407130213032106397a1749673217390736073765375a1a47132717031637097403210)) = box27686_4_gram47_run0 := by decide +kernel

private def box27686_4_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram47_run0.bind (run row27686Orientation.signs 32 0x30a880a7a397a0978793a9839073807398638763a07286a1a651a251a3417031a621a321a9704370974071302130321073a8639761a5a174879396736173907398637653a07275a1a471a271a2517031a621a321532197407130213063203210))).map Grid.toRows)
private def box27686_4_gram47_run32 : Option (Grid 12) := box27686_4_gram47_run32Rows.map Grid.ofRows
private theorem box27686_4_gram47_run32_eq : (box27686_4_gram47_run0.bind (run row27686Orientation.signs 32 0x30a880a7a397a0978793a9839073807398638763a07286a1a651a251a3417031a621a321a9704370974071302130321073a8639761a5a174879396736173907398637653a07275a1a471a271a2517031a621a321532197407130213063203210)) = box27686_4_gram47_run32 := by decide +kernel

private def box27686_4_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram47_run32.bind (run row27686Orientation.signs 16 0x30a880a7a397a0978793a9839073807398638763a07286a1a651a251a3417031))).map Grid.toRows)
private def box27686_4_gram47_run64 : Option (Grid 12) := box27686_4_gram47_run64Rows.map Grid.ofRows
private theorem box27686_4_gram47_run64_eq : (box27686_4_gram47_run32.bind (run row27686Orientation.signs 16 0x30a880a7a397a0978793a9839073807398638763a07286a1a651a251a3417031)) = box27686_4_gram47_run64 := by decide +kernel

private theorem box27686_4_gram47_run : box27686_4_gram43_right.bind (run row27686Orientation.signs 80 0x30a880a7a397a0978793a9839073807398638763a07286a1a651a251a3417031a621a321a9704370974071302130321073a8639761a5a174879396736173907398637653a07275a1a471a271a2517031a621a32153219740713021306320321052a76397a974a17496736173765375a1a471a271a071a2517031637097407130213032106397a1749673217390736073765375a1a47132717031637097403210) = box27686_4_gram47_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x30a880a7a397a0978793a9839073807398638763a07286a1a651a251a3417031a621a321a9704370974071302130321073a8639761a5a174879396736173907398637653a07275a1a471a271a2517031a621a32153219740713021306320321052a76397a974a17496736173765375a1a471a271a071a2517031637097407130213032106397a1749673217390736073765375a1a47132717031637097403210 box27686_4_gram47_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x30a880a7a397a0978793a9839073807398638763a07286a1a651a251a3417031a621a321a9704370974071302130321073a8639761a5a174879396736173907398637653a07275a1a471a271a2517031a621a321532197407130213063203210 box27686_4_gram47_run32_eq (box27686_4_gram47_run64_eq))

def box27686_4_gram47 : Tree 12 := .close 80 0x30a880a7a397a0978793a9839073807398638763a07286a1a651a251a3417031a621a321a9704370974071302130321073a8639761a5a174879396736173907398637653a07275a1a471a271a2517031a621a32153219740713021306320321052a76397a974a17496736173765375a1a471a271a071a2517031637097407130213032106397a1749673217390736073765375a1a47132717031637097403210
private theorem box27686_4_gram47_checked : box27686_4_gram47.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram43_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram47_run (by decide +kernel)

def box27686_4_gram43 : Tree 12 := .split 48 0x21a7639771a4a174967390736073765375a1a471703163709740639771a4a174a4717031974071a4a174765375a1a471639771a4a47171a4a174a47171a4a1747653a47171a4a47196706370a17476536352a471632052a76097765375a1a271 3 7 (-13151546745596) box27686_4_gram44 box27686_4_gram47
private theorem box27686_4_gram43_checked : box27686_4_gram43.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram42_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram43_run box27686_4_gram43_left_eq box27686_4_gram43_right_eq box27686_4_gram44_checked box27686_4_gram47_checked

private def box27686_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram42_right.bind (run row27686Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27686_4_gram48_run0 : Option (Grid 12) := box27686_4_gram48_run0Rows.map Grid.ofRows
private theorem box27686_4_gram48_run0_eq : (box27686_4_gram42_right.bind (run row27686Orientation.signs 1 0xa974)) = box27686_4_gram48_run0 := by decide +kernel

private theorem box27686_4_gram48_run : box27686_4_gram42_right.bind (run row27686Orientation.signs 1 0xa974) = box27686_4_gram48_run0 :=
  box27686_4_gram48_run0_eq

private def box27686_4_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram48_run0 0 0 3 7 (-13151546745596) false).map Grid.toRows)
private def box27686_4_gram48_left : Option (Grid 12) := box27686_4_gram48_leftRows.map Grid.ofRows
private theorem box27686_4_gram48_left_eq : splitChild? row27686Orientation.signs box27686_4_gram48_run0 0 0 3 7 (-13151546745596) false = box27686_4_gram48_left := by decide +kernel

private def box27686_4_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram48_run0 0 0 3 7 (-13151546745596) true).map Grid.toRows)
private def box27686_4_gram48_right : Option (Grid 12) := box27686_4_gram48_rightRows.map Grid.ofRows
private theorem box27686_4_gram48_right_eq : splitChild? row27686Orientation.signs box27686_4_gram48_run0 0 0 3 7 (-13151546745596) true = box27686_4_gram48_right := by decide +kernel

private def box27686_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram48_left.bind (run row27686Orientation.signs 5 0x97407130907370314370))).map Grid.toRows)
private def box27686_4_gram49_run0 : Option (Grid 12) := box27686_4_gram49_run0Rows.map Grid.ofRows
private theorem box27686_4_gram49_run0_eq : (box27686_4_gram48_left.bind (run row27686Orientation.signs 5 0x97407130907370314370)) = box27686_4_gram49_run0 := by decide +kernel

private theorem box27686_4_gram49_run : box27686_4_gram48_left.bind (run row27686Orientation.signs 5 0x97407130907370314370) = box27686_4_gram49_run0 :=
  box27686_4_gram49_run0_eq

private def box27686_4_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram49_run0 0 0 1 10 (86612758542120) false).map Grid.toRows)
private def box27686_4_gram49_left : Option (Grid 12) := box27686_4_gram49_leftRows.map Grid.ofRows
private theorem box27686_4_gram49_left_eq : splitChild? row27686Orientation.signs box27686_4_gram49_run0 0 0 1 10 (86612758542120) false = box27686_4_gram49_left := by decide +kernel

private def box27686_4_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram49_run0 0 0 1 10 (86612758542120) true).map Grid.toRows)
private def box27686_4_gram49_right : Option (Grid 12) := box27686_4_gram49_rightRows.map Grid.ofRows
private theorem box27686_4_gram49_right_eq : splitChild? row27686Orientation.signs box27686_4_gram49_run0 0 0 1 10 (86612758542120) true = box27686_4_gram49_right := by decide +kernel

private def box27686_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram49_left.bind (run row27686Orientation.signs 6 0x73a88793987087a3a341a471))).map Grid.toRows)
private def box27686_4_gram50_run0 : Option (Grid 12) := box27686_4_gram50_run0Rows.map Grid.ofRows
private theorem box27686_4_gram50_run0_eq : (box27686_4_gram49_left.bind (run row27686Orientation.signs 6 0x73a88793987087a3a341a471)) = box27686_4_gram50_run0 := by decide +kernel

private theorem box27686_4_gram50_run : box27686_4_gram49_left.bind (run row27686Orientation.signs 6 0x73a88793987087a3a341a471) = box27686_4_gram50_run0 :=
  box27686_4_gram50_run0_eq

def box27686_4_gram50 : Tree 12 := .close 6 0x73a88793987087a3a341a471
private theorem box27686_4_gram50_checked : box27686_4_gram50.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram49_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram50_run (by decide +kernel)

private theorem box27686_4_gram51_run : box27686_4_gram49_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram49_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram49_right

private def box27686_4_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram49_right 0 0 1 7 (-178724086925045) false).map Grid.toRows)
private def box27686_4_gram51_left : Option (Grid 12) := box27686_4_gram51_leftRows.map Grid.ofRows
private theorem box27686_4_gram51_left_eq : splitChild? row27686Orientation.signs box27686_4_gram49_right 0 0 1 7 (-178724086925045) false = box27686_4_gram51_left := by decide +kernel

private def box27686_4_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram49_right 0 0 1 7 (-178724086925045) true).map Grid.toRows)
private def box27686_4_gram51_right : Option (Grid 12) := box27686_4_gram51_rightRows.map Grid.ofRows
private theorem box27686_4_gram51_right_eq : splitChild? row27686Orientation.signs box27686_4_gram49_right 0 0 1 7 (-178724086925045) true = box27686_4_gram51_right := by decide +kernel

private def box27686_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram51_left.bind (run row27686Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27686_4_gram52_run0 : Option (Grid 12) := box27686_4_gram52_run0Rows.map Grid.ofRows
private theorem box27686_4_gram52_run0_eq : (box27686_4_gram51_left.bind (run row27686Orientation.signs 1 0x3071)) = box27686_4_gram52_run0 := by decide +kernel

private theorem box27686_4_gram52_run : box27686_4_gram51_left.bind (run row27686Orientation.signs 1 0x3071) = box27686_4_gram52_run0 :=
  box27686_4_gram52_run0_eq

def box27686_4_gram52 : Tree 12 := .close 1 0x3071
private theorem box27686_4_gram52_checked : box27686_4_gram52.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram51_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram52_run (by decide +kernel)

private def box27686_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram51_right.bind (run row27686Orientation.signs 10 0xa094a983a083a341a041983140319173a4714371))).map Grid.toRows)
private def box27686_4_gram53_run0 : Option (Grid 12) := box27686_4_gram53_run0Rows.map Grid.ofRows
private theorem box27686_4_gram53_run0_eq : (box27686_4_gram51_right.bind (run row27686Orientation.signs 10 0xa094a983a083a341a041983140319173a4714371)) = box27686_4_gram53_run0 := by decide +kernel

private theorem box27686_4_gram53_run : box27686_4_gram51_right.bind (run row27686Orientation.signs 10 0xa094a983a083a341a041983140319173a4714371) = box27686_4_gram53_run0 :=
  box27686_4_gram53_run0_eq

def box27686_4_gram53 : Tree 12 := .close 10 0xa094a983a083a341a041983140319173a4714371
private theorem box27686_4_gram53_checked : box27686_4_gram53.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram51_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram53_run (by decide +kernel)

def box27686_4_gram51 : Tree 12 := .split 0 0x0 1 7 (-178724086925045) box27686_4_gram52 box27686_4_gram53
private theorem box27686_4_gram51_checked : box27686_4_gram51.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram49_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram51_run box27686_4_gram51_left_eq box27686_4_gram51_right_eq box27686_4_gram52_checked box27686_4_gram53_checked

def box27686_4_gram49 : Tree 12 := .split 5 0x97407130907370314370 1 10 (86612758542120) box27686_4_gram50 box27686_4_gram51
private theorem box27686_4_gram49_checked : box27686_4_gram49.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram48_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram49_run box27686_4_gram49_left_eq box27686_4_gram49_right_eq box27686_4_gram50_checked box27686_4_gram51_checked

private def box27686_4_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram48_right.bind (run row27686Orientation.signs 10 0xa471437097408093907370319740713090737031))).map Grid.toRows)
private def box27686_4_gram54_run0 : Option (Grid 12) := box27686_4_gram54_run0Rows.map Grid.ofRows
private theorem box27686_4_gram54_run0_eq : (box27686_4_gram48_right.bind (run row27686Orientation.signs 10 0xa471437097408093907370319740713090737031)) = box27686_4_gram54_run0 := by decide +kernel

private theorem box27686_4_gram54_run : box27686_4_gram48_right.bind (run row27686Orientation.signs 10 0xa471437097408093907370319740713090737031) = box27686_4_gram54_run0 :=
  box27686_4_gram54_run0_eq

private def box27686_4_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram54_run0 0 0 1 10 (86612758542120) false).map Grid.toRows)
private def box27686_4_gram54_left : Option (Grid 12) := box27686_4_gram54_leftRows.map Grid.ofRows
private theorem box27686_4_gram54_left_eq : splitChild? row27686Orientation.signs box27686_4_gram54_run0 0 0 1 10 (86612758542120) false = box27686_4_gram54_left := by decide +kernel

private def box27686_4_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram54_run0 0 0 1 10 (86612758542120) true).map Grid.toRows)
private def box27686_4_gram54_right : Option (Grid 12) := box27686_4_gram54_rightRows.map Grid.ofRows
private theorem box27686_4_gram54_right_eq : splitChild? row27686Orientation.signs box27686_4_gram54_run0 0 0 1 10 (86612758542120) true = box27686_4_gram54_right := by decide +kernel

private def box27686_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram54_left.bind (run row27686Orientation.signs 7 0xa983a970987087a380a3a073a341))).map Grid.toRows)
private def box27686_4_gram55_run0 : Option (Grid 12) := box27686_4_gram55_run0Rows.map Grid.ofRows
private theorem box27686_4_gram55_run0_eq : (box27686_4_gram54_left.bind (run row27686Orientation.signs 7 0xa983a970987087a380a3a073a341)) = box27686_4_gram55_run0 := by decide +kernel

private theorem box27686_4_gram55_run : box27686_4_gram54_left.bind (run row27686Orientation.signs 7 0xa983a970987087a380a3a073a341) = box27686_4_gram55_run0 :=
  box27686_4_gram55_run0_eq

def box27686_4_gram55 : Tree 12 := .close 7 0xa983a970987087a380a3a073a341
private theorem box27686_4_gram55_checked : box27686_4_gram55.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram54_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram55_run (by decide +kernel)

private def box27686_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram54_right.bind (run row27686Orientation.signs 19 0xa983a341a490a970987080a98793a9838073a0519870a94087a380a3a073507375a1a471a341))).map Grid.toRows)
private def box27686_4_gram56_run0 : Option (Grid 12) := box27686_4_gram56_run0Rows.map Grid.ofRows
private theorem box27686_4_gram56_run0_eq : (box27686_4_gram54_right.bind (run row27686Orientation.signs 19 0xa983a341a490a970987080a98793a9838073a0519870a94087a380a3a073507375a1a471a341)) = box27686_4_gram56_run0 := by decide +kernel

private theorem box27686_4_gram56_run : box27686_4_gram54_right.bind (run row27686Orientation.signs 19 0xa983a341a490a970987080a98793a9838073a0519870a94087a380a3a073507375a1a471a341) = box27686_4_gram56_run0 :=
  box27686_4_gram56_run0_eq

def box27686_4_gram56 : Tree 12 := .close 19 0xa983a341a490a970987080a98793a9838073a0519870a94087a380a3a073507375a1a471a341
private theorem box27686_4_gram56_checked : box27686_4_gram56.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram54_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram56_run (by decide +kernel)

def box27686_4_gram54 : Tree 12 := .split 10 0xa471437097408093907370319740713090737031 1 10 (86612758542120) box27686_4_gram55 box27686_4_gram56
private theorem box27686_4_gram54_checked : box27686_4_gram54.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram48_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram54_run box27686_4_gram54_left_eq box27686_4_gram54_right_eq box27686_4_gram55_checked box27686_4_gram56_checked

def box27686_4_gram48 : Tree 12 := .split 1 0xa974 3 7 (-13151546745596) box27686_4_gram49 box27686_4_gram54
private theorem box27686_4_gram48_checked : box27686_4_gram48.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram42_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram48_run box27686_4_gram48_left_eq box27686_4_gram48_right_eq box27686_4_gram49_checked box27686_4_gram54_checked

def box27686_4_gram42 : Tree 12 := .split 6 0x907397407130213032717041 1 10 (62993015669375) box27686_4_gram43 box27686_4_gram48
private theorem box27686_4_gram42_checked : box27686_4_gram42.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram41_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram42_run box27686_4_gram42_left_eq box27686_4_gram42_right_eq box27686_4_gram43_checked box27686_4_gram48_checked

private theorem box27686_4_gram57_run : box27686_4_gram41_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram41_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram41_right

private def box27686_4_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram41_right 0 0 1 10 (62993015669375) false).map Grid.toRows)
private def box27686_4_gram57_left : Option (Grid 12) := box27686_4_gram57_leftRows.map Grid.ofRows
private theorem box27686_4_gram57_left_eq : splitChild? row27686Orientation.signs box27686_4_gram41_right 0 0 1 10 (62993015669375) false = box27686_4_gram57_left := by decide +kernel

private def box27686_4_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram41_right 0 0 1 10 (62993015669375) true).map Grid.toRows)
private def box27686_4_gram57_right : Option (Grid 12) := box27686_4_gram57_rightRows.map Grid.ofRows
private theorem box27686_4_gram57_right_eq : splitChild? row27686Orientation.signs box27686_4_gram41_right 0 0 1 10 (62993015669375) true = box27686_4_gram57_right := by decide +kernel

private theorem box27686_4_gram58_run : box27686_4_gram57_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram57_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram57_left

private def box27686_4_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram57_left 0 0 3 7 (-13151546745596) false).map Grid.toRows)
private def box27686_4_gram58_left : Option (Grid 12) := box27686_4_gram58_leftRows.map Grid.ofRows
private theorem box27686_4_gram58_left_eq : splitChild? row27686Orientation.signs box27686_4_gram57_left 0 0 3 7 (-13151546745596) false = box27686_4_gram58_left := by decide +kernel

private def box27686_4_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram57_left 0 0 3 7 (-13151546745596) true).map Grid.toRows)
private def box27686_4_gram58_right : Option (Grid 12) := box27686_4_gram58_rightRows.map Grid.ofRows
private theorem box27686_4_gram58_right_eq : splitChild? row27686Orientation.signs box27686_4_gram57_left 0 0 3 7 (-13151546745596) true = box27686_4_gram58_right := by decide +kernel

private theorem box27686_4_gram59_run : box27686_4_gram58_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram58_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram58_left

private def box27686_4_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram58_left 0 0 1 7 (-133852244287611) false).map Grid.toRows)
private def box27686_4_gram59_left : Option (Grid 12) := box27686_4_gram59_leftRows.map Grid.ofRows
private theorem box27686_4_gram59_left_eq : splitChild? row27686Orientation.signs box27686_4_gram58_left 0 0 1 7 (-133852244287611) false = box27686_4_gram59_left := by decide +kernel

private def box27686_4_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram58_left 0 0 1 7 (-133852244287611) true).map Grid.toRows)
private def box27686_4_gram59_right : Option (Grid 12) := box27686_4_gram59_rightRows.map Grid.ofRows
private theorem box27686_4_gram59_right_eq : splitChild? row27686Orientation.signs box27686_4_gram58_left 0 0 1 7 (-133852244287611) true = box27686_4_gram59_right := by decide +kernel

private def box27686_4_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram59_left.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031))).map Grid.toRows)
private def box27686_4_gram60_run0 : Option (Grid 12) := box27686_4_gram60_run0Rows.map Grid.ofRows
private theorem box27686_4_gram60_run0_eq : (box27686_4_gram59_left.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031)) = box27686_4_gram60_run0 := by decide +kernel

private theorem box27686_4_gram60_run : box27686_4_gram59_left.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031) = box27686_4_gram60_run0 :=
  box27686_4_gram60_run0_eq

def box27686_4_gram60 : Tree 12 := .close 7 0x73a8879191739740a37197417031
private theorem box27686_4_gram60_checked : box27686_4_gram60.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram59_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram60_run (by decide +kernel)

private def box27686_4_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram59_right.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031))).map Grid.toRows)
private def box27686_4_gram61_run0 : Option (Grid 12) := box27686_4_gram61_run0Rows.map Grid.ofRows
private theorem box27686_4_gram61_run0_eq : (box27686_4_gram59_right.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031)) = box27686_4_gram61_run0 := by decide +kernel

private theorem box27686_4_gram61_run : box27686_4_gram59_right.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031) = box27686_4_gram61_run0 :=
  box27686_4_gram61_run0_eq

def box27686_4_gram61 : Tree 12 := .close 7 0x73a8879191739740a37197417031
private theorem box27686_4_gram61_checked : box27686_4_gram61.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram59_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram61_run (by decide +kernel)

def box27686_4_gram59 : Tree 12 := .split 0 0x0 1 7 (-133852244287611) box27686_4_gram60 box27686_4_gram61
private theorem box27686_4_gram59_checked : box27686_4_gram59.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram58_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram59_run box27686_4_gram59_left_eq box27686_4_gram59_right_eq box27686_4_gram60_checked box27686_4_gram61_checked

private theorem box27686_4_gram62_run : box27686_4_gram58_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram58_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram58_right

private def box27686_4_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram58_right 0 0 1 7 (-133852244287611) false).map Grid.toRows)
private def box27686_4_gram62_left : Option (Grid 12) := box27686_4_gram62_leftRows.map Grid.ofRows
private theorem box27686_4_gram62_left_eq : splitChild? row27686Orientation.signs box27686_4_gram58_right 0 0 1 7 (-133852244287611) false = box27686_4_gram62_left := by decide +kernel

private def box27686_4_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram58_right 0 0 1 7 (-133852244287611) true).map Grid.toRows)
private def box27686_4_gram62_right : Option (Grid 12) := box27686_4_gram62_rightRows.map Grid.ofRows
private theorem box27686_4_gram62_right_eq : splitChild? row27686Orientation.signs box27686_4_gram58_right 0 0 1 7 (-133852244287611) true = box27686_4_gram62_right := by decide +kernel

private def box27686_4_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram62_left.bind (run row27686Orientation.signs 10 0x8791917397409073437143709740a47197417031))).map Grid.toRows)
private def box27686_4_gram63_run0 : Option (Grid 12) := box27686_4_gram63_run0Rows.map Grid.ofRows
private theorem box27686_4_gram63_run0_eq : (box27686_4_gram62_left.bind (run row27686Orientation.signs 10 0x8791917397409073437143709740a47197417031)) = box27686_4_gram63_run0 := by decide +kernel

private theorem box27686_4_gram63_run : box27686_4_gram62_left.bind (run row27686Orientation.signs 10 0x8791917397409073437143709740a47197417031) = box27686_4_gram63_run0 :=
  box27686_4_gram63_run0_eq

private def box27686_4_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram63_run0 0 0 1 10 (39373272796630) false).map Grid.toRows)
private def box27686_4_gram63_left : Option (Grid 12) := box27686_4_gram63_leftRows.map Grid.ofRows
private theorem box27686_4_gram63_left_eq : splitChild? row27686Orientation.signs box27686_4_gram63_run0 0 0 1 10 (39373272796630) false = box27686_4_gram63_left := by decide +kernel

private def box27686_4_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram63_run0 0 0 1 10 (39373272796630) true).map Grid.toRows)
private def box27686_4_gram63_right : Option (Grid 12) := box27686_4_gram63_rightRows.map Grid.ofRows
private theorem box27686_4_gram63_right_eq : splitChild? row27686Orientation.signs box27686_4_gram63_run0 0 0 1 10 (39373272796630) true = box27686_4_gram63_right := by decide +kernel

private def box27686_4_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram63_left.bind (run row27686Orientation.signs 3 0x73a8a341a471))).map Grid.toRows)
private def box27686_4_gram64_run0 : Option (Grid 12) := box27686_4_gram64_run0Rows.map Grid.ofRows
private theorem box27686_4_gram64_run0_eq : (box27686_4_gram63_left.bind (run row27686Orientation.signs 3 0x73a8a341a471)) = box27686_4_gram64_run0 := by decide +kernel

private theorem box27686_4_gram64_run : box27686_4_gram63_left.bind (run row27686Orientation.signs 3 0x73a8a341a471) = box27686_4_gram64_run0 :=
  box27686_4_gram64_run0_eq

def box27686_4_gram64 : Tree 12 := .close 3 0x73a8a341a471
private theorem box27686_4_gram64_checked : box27686_4_gram64.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram63_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram64_run (by decide +kernel)

private def box27686_4_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram63_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_4_gram65_run0 : Option (Grid 12) := box27686_4_gram65_run0Rows.map Grid.ofRows
private theorem box27686_4_gram65_run0_eq : (box27686_4_gram63_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_4_gram65_run0 := by decide +kernel

private theorem box27686_4_gram65_run : box27686_4_gram63_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_4_gram65_run0 :=
  box27686_4_gram65_run0_eq

def box27686_4_gram65 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_4_gram65_checked : box27686_4_gram65.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram63_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram65_run (by decide +kernel)

def box27686_4_gram63 : Tree 12 := .split 10 0x8791917397409073437143709740a47197417031 1 10 (39373272796630) box27686_4_gram64 box27686_4_gram65
private theorem box27686_4_gram63_checked : box27686_4_gram63.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram62_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram63_run box27686_4_gram63_left_eq box27686_4_gram63_right_eq box27686_4_gram64_checked box27686_4_gram65_checked

private def box27686_4_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram62_right.bind (run row27686Orientation.signs 7 0x4371439191739740a47197417031))).map Grid.toRows)
private def box27686_4_gram66_run0 : Option (Grid 12) := box27686_4_gram66_run0Rows.map Grid.ofRows
private theorem box27686_4_gram66_run0_eq : (box27686_4_gram62_right.bind (run row27686Orientation.signs 7 0x4371439191739740a47197417031)) = box27686_4_gram66_run0 := by decide +kernel

private theorem box27686_4_gram66_run : box27686_4_gram62_right.bind (run row27686Orientation.signs 7 0x4371439191739740a47197417031) = box27686_4_gram66_run0 :=
  box27686_4_gram66_run0_eq

private def box27686_4_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram66_run0 0 0 1 10 (39373272796630) false).map Grid.toRows)
private def box27686_4_gram66_left : Option (Grid 12) := box27686_4_gram66_leftRows.map Grid.ofRows
private theorem box27686_4_gram66_left_eq : splitChild? row27686Orientation.signs box27686_4_gram66_run0 0 0 1 10 (39373272796630) false = box27686_4_gram66_left := by decide +kernel

private def box27686_4_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram66_run0 0 0 1 10 (39373272796630) true).map Grid.toRows)
private def box27686_4_gram66_right : Option (Grid 12) := box27686_4_gram66_rightRows.map Grid.ofRows
private theorem box27686_4_gram66_right_eq : splitChild? row27686Orientation.signs box27686_4_gram66_run0 0 0 1 10 (39373272796630) true = box27686_4_gram66_right := by decide +kernel

private def box27686_4_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram66_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341))).map Grid.toRows)
private def box27686_4_gram67_run0 : Option (Grid 12) := box27686_4_gram67_run0Rows.map Grid.ofRows
private theorem box27686_4_gram67_run0_eq : (box27686_4_gram66_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341)) = box27686_4_gram67_run0 := by decide +kernel

private theorem box27686_4_gram67_run : box27686_4_gram66_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341) = box27686_4_gram67_run0 :=
  box27686_4_gram67_run0_eq

def box27686_4_gram67 : Tree 12 := .close 6 0x90839873807387a187a3a341
private theorem box27686_4_gram67_checked : box27686_4_gram67.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram66_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram67_run (by decide +kernel)

private def box27686_4_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram66_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_4_gram68_run0 : Option (Grid 12) := box27686_4_gram68_run0Rows.map Grid.ofRows
private theorem box27686_4_gram68_run0_eq : (box27686_4_gram66_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_4_gram68_run0 := by decide +kernel

private theorem box27686_4_gram68_run : box27686_4_gram66_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_4_gram68_run0 :=
  box27686_4_gram68_run0_eq

def box27686_4_gram68 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_4_gram68_checked : box27686_4_gram68.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram66_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram68_run (by decide +kernel)

def box27686_4_gram66 : Tree 12 := .split 7 0x4371439191739740a47197417031 1 10 (39373272796630) box27686_4_gram67 box27686_4_gram68
private theorem box27686_4_gram66_checked : box27686_4_gram66.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram62_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram66_run box27686_4_gram66_left_eq box27686_4_gram66_right_eq box27686_4_gram67_checked box27686_4_gram68_checked

def box27686_4_gram62 : Tree 12 := .split 0 0x0 1 7 (-133852244287611) box27686_4_gram63 box27686_4_gram66
private theorem box27686_4_gram62_checked : box27686_4_gram62.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram58_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram62_run box27686_4_gram62_left_eq box27686_4_gram62_right_eq box27686_4_gram63_checked box27686_4_gram66_checked

def box27686_4_gram58 : Tree 12 := .split 0 0x0 3 7 (-13151546745596) box27686_4_gram59 box27686_4_gram62
private theorem box27686_4_gram58_checked : box27686_4_gram58.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram57_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram58_run box27686_4_gram58_left_eq box27686_4_gram58_right_eq box27686_4_gram59_checked box27686_4_gram62_checked

private theorem box27686_4_gram69_run : box27686_4_gram57_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram57_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram57_right

private def box27686_4_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram57_right 0 0 3 7 (-13151546745596) false).map Grid.toRows)
private def box27686_4_gram69_left : Option (Grid 12) := box27686_4_gram69_leftRows.map Grid.ofRows
private theorem box27686_4_gram69_left_eq : splitChild? row27686Orientation.signs box27686_4_gram57_right 0 0 3 7 (-13151546745596) false = box27686_4_gram69_left := by decide +kernel

private def box27686_4_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram57_right 0 0 3 7 (-13151546745596) true).map Grid.toRows)
private def box27686_4_gram69_right : Option (Grid 12) := box27686_4_gram69_rightRows.map Grid.ofRows
private theorem box27686_4_gram69_right_eq : splitChild? row27686Orientation.signs box27686_4_gram57_right 0 0 3 7 (-13151546745596) true = box27686_4_gram69_right := by decide +kernel

private theorem box27686_4_gram70_run : box27686_4_gram69_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram69_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram69_left

private def box27686_4_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram69_left 0 0 1 7 (-133852244287611) false).map Grid.toRows)
private def box27686_4_gram70_left : Option (Grid 12) := box27686_4_gram70_leftRows.map Grid.ofRows
private theorem box27686_4_gram70_left_eq : splitChild? row27686Orientation.signs box27686_4_gram69_left 0 0 1 7 (-133852244287611) false = box27686_4_gram70_left := by decide +kernel

private def box27686_4_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram69_left 0 0 1 7 (-133852244287611) true).map Grid.toRows)
private def box27686_4_gram70_right : Option (Grid 12) := box27686_4_gram70_rightRows.map Grid.ofRows
private theorem box27686_4_gram70_right_eq : splitChild? row27686Orientation.signs box27686_4_gram69_left 0 0 1 7 (-133852244287611) true = box27686_4_gram70_right := by decide +kernel

private def box27686_4_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram70_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031))).map Grid.toRows)
private def box27686_4_gram71_run0 : Option (Grid 12) := box27686_4_gram71_run0Rows.map Grid.ofRows
private theorem box27686_4_gram71_run0_eq : (box27686_4_gram70_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031)) = box27686_4_gram71_run0 := by decide +kernel

private theorem box27686_4_gram71_run : box27686_4_gram70_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031) = box27686_4_gram71_run0 :=
  box27686_4_gram71_run0_eq

def box27686_4_gram71 : Tree 12 := .close 8 0x73a88793983191739740a37197417031
private theorem box27686_4_gram71_checked : box27686_4_gram71.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram70_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram71_run (by decide +kernel)

private def box27686_4_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram70_right.bind (run row27686Orientation.signs 14 0x73a88793a37173419831917343719740437575a154a1a47197417031))).map Grid.toRows)
private def box27686_4_gram72_run0 : Option (Grid 12) := box27686_4_gram72_run0Rows.map Grid.ofRows
private theorem box27686_4_gram72_run0_eq : (box27686_4_gram70_right.bind (run row27686Orientation.signs 14 0x73a88793a37173419831917343719740437575a154a1a47197417031)) = box27686_4_gram72_run0 := by decide +kernel

private theorem box27686_4_gram72_run : box27686_4_gram70_right.bind (run row27686Orientation.signs 14 0x73a88793a37173419831917343719740437575a154a1a47197417031) = box27686_4_gram72_run0 :=
  box27686_4_gram72_run0_eq

def box27686_4_gram72 : Tree 12 := .close 14 0x73a88793a37173419831917343719740437575a154a1a47197417031
private theorem box27686_4_gram72_checked : box27686_4_gram72.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram70_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram72_run (by decide +kernel)

def box27686_4_gram70 : Tree 12 := .split 0 0x0 1 7 (-133852244287611) box27686_4_gram71 box27686_4_gram72
private theorem box27686_4_gram70_checked : box27686_4_gram70.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram69_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram70_run box27686_4_gram70_left_eq box27686_4_gram70_right_eq box27686_4_gram71_checked box27686_4_gram72_checked

private theorem box27686_4_gram73_run : box27686_4_gram69_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram69_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram69_right

private def box27686_4_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram69_right 0 0 1 7 (-133852244287611) false).map Grid.toRows)
private def box27686_4_gram73_left : Option (Grid 12) := box27686_4_gram73_leftRows.map Grid.ofRows
private theorem box27686_4_gram73_left_eq : splitChild? row27686Orientation.signs box27686_4_gram69_right 0 0 1 7 (-133852244287611) false = box27686_4_gram73_left := by decide +kernel

private def box27686_4_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram69_right 0 0 1 7 (-133852244287611) true).map Grid.toRows)
private def box27686_4_gram73_right : Option (Grid 12) := box27686_4_gram73_rightRows.map Grid.ofRows
private theorem box27686_4_gram73_right_eq : splitChild? row27686Orientation.signs box27686_4_gram69_right 0 0 1 7 (-133852244287611) true = box27686_4_gram73_right := by decide +kernel

private def box27686_4_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram73_left.bind (run row27686Orientation.signs 12 0x9073504140319740a97454714371437075a1a47197417031))).map Grid.toRows)
private def box27686_4_gram74_run0 : Option (Grid 12) := box27686_4_gram74_run0Rows.map Grid.ofRows
private theorem box27686_4_gram74_run0_eq : (box27686_4_gram73_left.bind (run row27686Orientation.signs 12 0x9073504140319740a97454714371437075a1a47197417031)) = box27686_4_gram74_run0 := by decide +kernel

private theorem box27686_4_gram74_run : box27686_4_gram73_left.bind (run row27686Orientation.signs 12 0x9073504140319740a97454714371437075a1a47197417031) = box27686_4_gram74_run0 :=
  box27686_4_gram74_run0_eq

private def box27686_4_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram74_run0 0 0 1 10 (86612758542120) false).map Grid.toRows)
private def box27686_4_gram74_left : Option (Grid 12) := box27686_4_gram74_leftRows.map Grid.ofRows
private theorem box27686_4_gram74_left_eq : splitChild? row27686Orientation.signs box27686_4_gram74_run0 0 0 1 10 (86612758542120) false = box27686_4_gram74_left := by decide +kernel

private def box27686_4_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram74_run0 0 0 1 10 (86612758542120) true).map Grid.toRows)
private def box27686_4_gram74_right : Option (Grid 12) := box27686_4_gram74_rightRows.map Grid.ofRows
private theorem box27686_4_gram74_right_eq : splitChild? row27686Orientation.signs box27686_4_gram74_run0 0 0 1 10 (86612758542120) true = box27686_4_gram74_right := by decide +kernel

private def box27686_4_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram74_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341))).map Grid.toRows)
private def box27686_4_gram75_run0 : Option (Grid 12) := box27686_4_gram75_run0Rows.map Grid.ofRows
private theorem box27686_4_gram75_run0_eq : (box27686_4_gram74_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341)) = box27686_4_gram75_run0 := by decide +kernel

private theorem box27686_4_gram75_run : box27686_4_gram74_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341) = box27686_4_gram75_run0 :=
  box27686_4_gram75_run0_eq

def box27686_4_gram75 : Tree 12 := .close 5 0x987387a1987087a3a341
private theorem box27686_4_gram75_checked : box27686_4_gram75.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram74_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram75_run (by decide +kernel)

private def box27686_4_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram74_right.bind (run row27686Orientation.signs 11 0xa094a983a341a041987087a380a3a471a051a341a041))).map Grid.toRows)
private def box27686_4_gram76_run0 : Option (Grid 12) := box27686_4_gram76_run0Rows.map Grid.ofRows
private theorem box27686_4_gram76_run0_eq : (box27686_4_gram74_right.bind (run row27686Orientation.signs 11 0xa094a983a341a041987087a380a3a471a051a341a041)) = box27686_4_gram76_run0 := by decide +kernel

private theorem box27686_4_gram76_run : box27686_4_gram74_right.bind (run row27686Orientation.signs 11 0xa094a983a341a041987087a380a3a471a051a341a041) = box27686_4_gram76_run0 :=
  box27686_4_gram76_run0_eq

def box27686_4_gram76 : Tree 12 := .close 11 0xa094a983a341a041987087a380a3a471a051a341a041
private theorem box27686_4_gram76_checked : box27686_4_gram76.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram74_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram76_run (by decide +kernel)

def box27686_4_gram74 : Tree 12 := .split 12 0x9073504140319740a97454714371437075a1a47197417031 1 10 (86612758542120) box27686_4_gram75 box27686_4_gram76
private theorem box27686_4_gram74_checked : box27686_4_gram74.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram73_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram74_run box27686_4_gram74_left_eq box27686_4_gram74_right_eq box27686_4_gram75_checked box27686_4_gram76_checked

private def box27686_4_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram73_right.bind (run row27686Orientation.signs 8 0x917343714351974054a1a47197417031))).map Grid.toRows)
private def box27686_4_gram77_run0 : Option (Grid 12) := box27686_4_gram77_run0Rows.map Grid.ofRows
private theorem box27686_4_gram77_run0_eq : (box27686_4_gram73_right.bind (run row27686Orientation.signs 8 0x917343714351974054a1a47197417031)) = box27686_4_gram77_run0 := by decide +kernel

private theorem box27686_4_gram77_run : box27686_4_gram73_right.bind (run row27686Orientation.signs 8 0x917343714351974054a1a47197417031) = box27686_4_gram77_run0 :=
  box27686_4_gram77_run0_eq

private def box27686_4_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram77_run0 0 0 1 10 (86612758542120) false).map Grid.toRows)
private def box27686_4_gram77_left : Option (Grid 12) := box27686_4_gram77_leftRows.map Grid.ofRows
private theorem box27686_4_gram77_left_eq : splitChild? row27686Orientation.signs box27686_4_gram77_run0 0 0 1 10 (86612758542120) false = box27686_4_gram77_left := by decide +kernel

private def box27686_4_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram77_run0 0 0 1 10 (86612758542120) true).map Grid.toRows)
private def box27686_4_gram77_right : Option (Grid 12) := box27686_4_gram77_rightRows.map Grid.ofRows
private theorem box27686_4_gram77_right_eq : splitChild? row27686Orientation.signs box27686_4_gram77_run0 0 0 1 10 (86612758542120) true = box27686_4_gram77_right := by decide +kernel

private def box27686_4_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram77_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_4_gram78_run0 : Option (Grid 12) := box27686_4_gram78_run0Rows.map Grid.ofRows
private theorem box27686_4_gram78_run0_eq : (box27686_4_gram77_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_4_gram78_run0 := by decide +kernel

private theorem box27686_4_gram78_run : box27686_4_gram77_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_4_gram78_run0 :=
  box27686_4_gram78_run0_eq

def box27686_4_gram78 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_4_gram78_checked : box27686_4_gram78.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram77_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram78_run (by decide +kernel)

private def box27686_4_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram77_right.bind (run row27686Orientation.signs 8 0x90749783987387a1987187a3a341a471))).map Grid.toRows)
private def box27686_4_gram79_run0 : Option (Grid 12) := box27686_4_gram79_run0Rows.map Grid.ofRows
private theorem box27686_4_gram79_run0_eq : (box27686_4_gram77_right.bind (run row27686Orientation.signs 8 0x90749783987387a1987187a3a341a471)) = box27686_4_gram79_run0 := by decide +kernel

private theorem box27686_4_gram79_run : box27686_4_gram77_right.bind (run row27686Orientation.signs 8 0x90749783987387a1987187a3a341a471) = box27686_4_gram79_run0 :=
  box27686_4_gram79_run0_eq

def box27686_4_gram79 : Tree 12 := .close 8 0x90749783987387a1987187a3a341a471
private theorem box27686_4_gram79_checked : box27686_4_gram79.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram77_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram79_run (by decide +kernel)

def box27686_4_gram77 : Tree 12 := .split 8 0x917343714351974054a1a47197417031 1 10 (86612758542120) box27686_4_gram78 box27686_4_gram79
private theorem box27686_4_gram77_checked : box27686_4_gram77.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram73_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram77_run box27686_4_gram77_left_eq box27686_4_gram77_right_eq box27686_4_gram78_checked box27686_4_gram79_checked

def box27686_4_gram73 : Tree 12 := .split 0 0x0 1 7 (-133852244287611) box27686_4_gram74 box27686_4_gram77
private theorem box27686_4_gram73_checked : box27686_4_gram73.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram69_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram73_run box27686_4_gram73_left_eq box27686_4_gram73_right_eq box27686_4_gram74_checked box27686_4_gram77_checked

def box27686_4_gram69 : Tree 12 := .split 0 0x0 3 7 (-13151546745596) box27686_4_gram70 box27686_4_gram73
private theorem box27686_4_gram69_checked : box27686_4_gram69.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram57_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram69_run box27686_4_gram69_left_eq box27686_4_gram69_right_eq box27686_4_gram70_checked box27686_4_gram73_checked

def box27686_4_gram57 : Tree 12 := .split 0 0x0 1 10 (62993015669375) box27686_4_gram58 box27686_4_gram69
private theorem box27686_4_gram57_checked : box27686_4_gram57.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram41_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram57_run box27686_4_gram57_left_eq box27686_4_gram57_right_eq box27686_4_gram58_checked box27686_4_gram69_checked

def box27686_4_gram41 : Tree 12 := .split 0 0x0 1 7 (-157471987160356) box27686_4_gram42 box27686_4_gram57
private theorem box27686_4_gram41_checked : box27686_4_gram41.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram21_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram41_run box27686_4_gram41_left_eq box27686_4_gram41_right_eq box27686_4_gram42_checked box27686_4_gram57_checked

def box27686_4_gram21 : Tree 12 := .split 0 0x0 3 7 (-37358548929089) box27686_4_gram22 box27686_4_gram41
theorem box27686_4_gram21_checked : box27686_4_gram21.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram21_run box27686_4_gram21_left_eq box27686_4_gram21_right_eq box27686_4_gram22_checked box27686_4_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

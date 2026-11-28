module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.Bounds

/-! # Gram checks for row 8141 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8141_13_gram121_run : box8141_13_gram53_right.bind (run row8141Orientation.signs 0 0x0) = box8141_13_gram53_right :=
  run_from_zero row8141Orientation.signs 0 box8141_13_gram53_right

private def box8141_13_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram53_right 0 0 1 7 (48122099088641) false).map Grid.toRows)
private def box8141_13_gram121_left : Option (Grid 12) := box8141_13_gram121_leftRows.map Grid.ofRows
private theorem box8141_13_gram121_left_eq : splitChild? row8141Orientation.signs box8141_13_gram53_right 0 0 1 7 (48122099088641) false = box8141_13_gram121_left := by decide +kernel

private def box8141_13_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram53_right 0 0 1 7 (48122099088641) true).map Grid.toRows)
private def box8141_13_gram121_right : Option (Grid 12) := box8141_13_gram121_rightRows.map Grid.ofRows
private theorem box8141_13_gram121_right_eq : splitChild? row8141Orientation.signs box8141_13_gram53_right 0 0 1 7 (48122099088641) true = box8141_13_gram121_right := by decide +kernel

private theorem box8141_13_gram122_run : box8141_13_gram121_left.bind (run row8141Orientation.signs 0 0x0) = box8141_13_gram121_left :=
  run_from_zero row8141Orientation.signs 0 box8141_13_gram121_left

private def box8141_13_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram121_left 0 0 1 9 (182939413078792) false).map Grid.toRows)
private def box8141_13_gram122_left : Option (Grid 12) := box8141_13_gram122_leftRows.map Grid.ofRows
private theorem box8141_13_gram122_left_eq : splitChild? row8141Orientation.signs box8141_13_gram121_left 0 0 1 9 (182939413078792) false = box8141_13_gram122_left := by decide +kernel

private def box8141_13_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram121_left 0 0 1 9 (182939413078792) true).map Grid.toRows)
private def box8141_13_gram122_right : Option (Grid 12) := box8141_13_gram122_rightRows.map Grid.ofRows
private theorem box8141_13_gram122_right_eq : splitChild? row8141Orientation.signs box8141_13_gram121_left 0 0 1 9 (182939413078792) true = box8141_13_gram122_right := by decide +kernel

private theorem box8141_13_gram123_run : box8141_13_gram122_left.bind (run row8141Orientation.signs 0 0x0) = box8141_13_gram122_left :=
  run_from_zero row8141Orientation.signs 0 box8141_13_gram122_left

private def box8141_13_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram122_left 0 0 1 7 (37902195595484) false).map Grid.toRows)
private def box8141_13_gram123_left : Option (Grid 12) := box8141_13_gram123_leftRows.map Grid.ofRows
private theorem box8141_13_gram123_left_eq : splitChild? row8141Orientation.signs box8141_13_gram122_left 0 0 1 7 (37902195595484) false = box8141_13_gram123_left := by decide +kernel

private def box8141_13_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram122_left 0 0 1 7 (37902195595484) true).map Grid.toRows)
private def box8141_13_gram123_right : Option (Grid 12) := box8141_13_gram123_rightRows.map Grid.ofRows
private theorem box8141_13_gram123_right_eq : splitChild? row8141Orientation.signs box8141_13_gram122_left 0 0 1 7 (37902195595484) true = box8141_13_gram123_right := by decide +kernel

private def box8141_13_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram123_left.bind (run row8141Orientation.signs 22 0x96b7b49676b196b7617476b1b1946174b49696b776b1b194b49696b7617476b1617476b1b197967474917031))).map Grid.toRows)
private def box8141_13_gram124_run0 : Option (Grid 12) := box8141_13_gram124_run0Rows.map Grid.ofRows
private theorem box8141_13_gram124_run0_eq : (box8141_13_gram123_left.bind (run row8141Orientation.signs 22 0x96b7b49676b196b7617476b1b1946174b49696b776b1b194b49696b7617476b1617476b1b197967474917031)) = box8141_13_gram124_run0 := by decide +kernel

private theorem box8141_13_gram124_run : box8141_13_gram123_left.bind (run row8141Orientation.signs 22 0x96b7b49676b196b7617476b1b1946174b49696b776b1b194b49696b7617476b1617476b1b197967474917031) = box8141_13_gram124_run0 :=
  box8141_13_gram124_run0_eq

private def box8141_13_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram124_run0 0 0 1 9 (173040082012002) false).map Grid.toRows)
private def box8141_13_gram124_left : Option (Grid 12) := box8141_13_gram124_leftRows.map Grid.ofRows
private theorem box8141_13_gram124_left_eq : splitChild? row8141Orientation.signs box8141_13_gram124_run0 0 0 1 9 (173040082012002) false = box8141_13_gram124_left := by decide +kernel

private def box8141_13_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram124_run0 0 0 1 9 (173040082012002) true).map Grid.toRows)
private def box8141_13_gram124_right : Option (Grid 12) := box8141_13_gram124_rightRows.map Grid.ofRows
private theorem box8141_13_gram124_right_eq : splitChild? row8141Orientation.signs box8141_13_gram124_run0 0 0 1 9 (173040082012002) true = box8141_13_gram124_right := by decide +kernel

private def box8141_13_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram124_left.bind (run row8141Orientation.signs 32 0x219551b29271b26172612130321021b6b2a56174a2717261a1b874a88197a1b561748764816476b17240213051b874a8b19461748764816476b1b4713240b194617476b1b47143714071b496b19451949674a1747491))).map Grid.toRows)
private def box8141_13_gram125_run0 : Option (Grid 12) := box8141_13_gram125_run0Rows.map Grid.ofRows
private theorem box8141_13_gram125_run0_eq : (box8141_13_gram124_left.bind (run row8141Orientation.signs 32 0x219551b29271b26172612130321021b6b2a56174a2717261a1b874a88197a1b561748764816476b17240213051b874a8b19461748764816476b1b4713240b194617476b1b47143714071b496b19451949674a1747491)) = box8141_13_gram125_run0 := by decide +kernel

private def box8141_13_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram125_run0.bind (run row8141Orientation.signs 11 0x219551b29271b26172612130321021b6b2a56174a271))).map Grid.toRows)
private def box8141_13_gram125_run32 : Option (Grid 12) := box8141_13_gram125_run32Rows.map Grid.ofRows
private theorem box8141_13_gram125_run32_eq : (box8141_13_gram125_run0.bind (run row8141Orientation.signs 11 0x219551b29271b26172612130321021b6b2a56174a271)) = box8141_13_gram125_run32 := by decide +kernel

private theorem box8141_13_gram125_run : box8141_13_gram124_left.bind (run row8141Orientation.signs 43 0x219551b29271b26172612130321021b6b2a56174a2717261a1b874a88197a1b561748764816476b17240213051b874a8b19461748764816476b1b4713240b194617476b1b47143714071b496b19451949674a1747491) = box8141_13_gram125_run32 :=
  run_from_eq row8141Orientation.signs 32 11 0x219551b29271b26172612130321021b6b2a56174a2717261a1b874a88197a1b561748764816476b17240213051b874a8b19461748764816476b1b4713240b194617476b1b47143714071b496b19451949674a1747491 box8141_13_gram125_run0_eq (box8141_13_gram125_run32_eq)

def box8141_13_gram125 : Tree 12 := .close 43 0x219551b29271b26172612130321021b6b2a56174a2717261a1b874a88197a1b561748764816476b17240213051b874a8b19461748764816476b1b4713240b194617476b1b47143714071b496b19451949674a1747491
private theorem box8141_13_gram125_checked : box8141_13_gram125.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram124_left = true :=
  Tree.checkToFrom_close_eq box8141_13_gram125_run (by decide +kernel)

private def box8141_13_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram124_right.bind (run row8141Orientation.signs 1 0x9031))).map Grid.toRows)
private def box8141_13_gram126_run0 : Option (Grid 12) := box8141_13_gram126_run0Rows.map Grid.ofRows
private theorem box8141_13_gram126_run0_eq : (box8141_13_gram124_right.bind (run row8141Orientation.signs 1 0x9031)) = box8141_13_gram126_run0 := by decide +kernel

private theorem box8141_13_gram126_run : box8141_13_gram124_right.bind (run row8141Orientation.signs 1 0x9031) = box8141_13_gram126_run0 :=
  box8141_13_gram126_run0_eq

def box8141_13_gram126 : Tree 12 := .close 1 0x9031
private theorem box8141_13_gram126_checked : box8141_13_gram126.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram124_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram126_run (by decide +kernel)

def box8141_13_gram124 : Tree 12 := .split 22 0x96b7b49676b196b7617476b1b1946174b49696b776b1b194b49696b7617476b1617476b1b197967474917031 1 9 (173040082012002) box8141_13_gram125 box8141_13_gram126
private theorem box8141_13_gram124_checked : box8141_13_gram124.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram123_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram124_run box8141_13_gram124_left_eq box8141_13_gram124_right_eq box8141_13_gram125_checked box8141_13_gram126_checked

private def box8141_13_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram123_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_13_gram127_run0 : Option (Grid 12) := box8141_13_gram127_run0Rows.map Grid.ofRows
private theorem box8141_13_gram127_run0_eq : (box8141_13_gram123_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_13_gram127_run0 := by decide +kernel

private theorem box8141_13_gram127_run : box8141_13_gram123_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_13_gram127_run0 :=
  box8141_13_gram127_run0_eq

def box8141_13_gram127 : Tree 12 := .close 1 0x9071
private theorem box8141_13_gram127_checked : box8141_13_gram127.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram123_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram127_run (by decide +kernel)

def box8141_13_gram123 : Tree 12 := .split 0 0x0 1 7 (37902195595484) box8141_13_gram124 box8141_13_gram127
private theorem box8141_13_gram123_checked : box8141_13_gram123.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram122_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram123_run box8141_13_gram123_left_eq box8141_13_gram123_right_eq box8141_13_gram124_checked box8141_13_gram127_checked

private def box8141_13_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram122_right.bind (run row8141Orientation.signs 1 0x9031))).map Grid.toRows)
private def box8141_13_gram128_run0 : Option (Grid 12) := box8141_13_gram128_run0Rows.map Grid.ofRows
private theorem box8141_13_gram128_run0_eq : (box8141_13_gram122_right.bind (run row8141Orientation.signs 1 0x9031)) = box8141_13_gram128_run0 := by decide +kernel

private theorem box8141_13_gram128_run : box8141_13_gram122_right.bind (run row8141Orientation.signs 1 0x9031) = box8141_13_gram128_run0 :=
  box8141_13_gram128_run0_eq

def box8141_13_gram128 : Tree 12 := .close 1 0x9031
private theorem box8141_13_gram128_checked : box8141_13_gram128.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram122_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram128_run (by decide +kernel)

def box8141_13_gram122 : Tree 12 := .split 0 0x0 1 9 (182939413078792) box8141_13_gram123 box8141_13_gram128
private theorem box8141_13_gram122_checked : box8141_13_gram122.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram121_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram122_run box8141_13_gram122_left_eq box8141_13_gram122_right_eq box8141_13_gram123_checked box8141_13_gram128_checked

private def box8141_13_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram121_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_13_gram129_run0 : Option (Grid 12) := box8141_13_gram129_run0Rows.map Grid.ofRows
private theorem box8141_13_gram129_run0_eq : (box8141_13_gram121_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_13_gram129_run0 := by decide +kernel

private theorem box8141_13_gram129_run : box8141_13_gram121_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_13_gram129_run0 :=
  box8141_13_gram129_run0_eq

def box8141_13_gram129 : Tree 12 := .close 1 0x9071
private theorem box8141_13_gram129_checked : box8141_13_gram129.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram121_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram129_run (by decide +kernel)

def box8141_13_gram121 : Tree 12 := .split 0 0x0 1 7 (48122099088641) box8141_13_gram122 box8141_13_gram129
theorem box8141_13_gram121_checked : box8141_13_gram121.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram53_right = true :=
  Tree.checkToFrom_split_eq box8141_13_gram121_run box8141_13_gram121_left_eq box8141_13_gram121_right_eq box8141_13_gram122_checked box8141_13_gram129_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

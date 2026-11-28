module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box13.Bounds

/-! # Gram checks for row 13172 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box13172_13_gram21_run : box13172_13_gram20_left.bind (run row13172Orientation.signs 0 0x0) = box13172_13_gram20_left :=
  run_from_zero row13172Orientation.signs 0 box13172_13_gram20_left

private def box13172_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram20_left 0 0 3 10 (-106077981028177) false).map Grid.toRows)
private def box13172_13_gram21_left : Option (Grid 12) := box13172_13_gram21_leftRows.map Grid.ofRows
private theorem box13172_13_gram21_left_eq : splitChild? row13172Orientation.signs box13172_13_gram20_left 0 0 3 10 (-106077981028177) false = box13172_13_gram21_left := by decide +kernel

private def box13172_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram20_left 0 0 3 10 (-106077981028177) true).map Grid.toRows)
private def box13172_13_gram21_right : Option (Grid 12) := box13172_13_gram21_rightRows.map Grid.ofRows
private theorem box13172_13_gram21_right_eq : splitChild? row13172Orientation.signs box13172_13_gram20_left 0 0 3 10 (-106077981028177) true = box13172_13_gram21_right := by decide +kernel

private def box13172_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram21_left.bind (run row13172Orientation.signs 14 0xb3a853a7a5745483a87384738730704340717043b3a770a3a073a031))).map Grid.toRows)
private def box13172_13_gram22_run0 : Option (Grid 12) := box13172_13_gram22_run0Rows.map Grid.ofRows
private theorem box13172_13_gram22_run0_eq : (box13172_13_gram21_left.bind (run row13172Orientation.signs 14 0xb3a853a7a5745483a87384738730704340717043b3a770a3a073a031)) = box13172_13_gram22_run0 := by decide +kernel

private theorem box13172_13_gram22_run : box13172_13_gram21_left.bind (run row13172Orientation.signs 14 0xb3a853a7a5745483a87384738730704340717043b3a770a3a073a031) = box13172_13_gram22_run0 :=
  box13172_13_gram22_run0_eq

private def box13172_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram22_run0 0 0 3 4 (48070656776209) false).map Grid.toRows)
private def box13172_13_gram22_left : Option (Grid 12) := box13172_13_gram22_leftRows.map Grid.ofRows
private theorem box13172_13_gram22_left_eq : splitChild? row13172Orientation.signs box13172_13_gram22_run0 0 0 3 4 (48070656776209) false = box13172_13_gram22_left := by decide +kernel

private def box13172_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram22_run0 0 0 3 4 (48070656776209) true).map Grid.toRows)
private def box13172_13_gram22_right : Option (Grid 12) := box13172_13_gram22_rightRows.map Grid.ofRows
private theorem box13172_13_gram22_right_eq : splitChild? row13172Orientation.signs box13172_13_gram22_run0 0 0 3 4 (48070656776209) true = box13172_13_gram22_right := by decide +kernel

private def box13172_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram22_left.bind (run row13172Orientation.signs 8 0x43baa3b8b3a8a3b4b3a4a87387438431))).map Grid.toRows)
private def box13172_13_gram23_run0 : Option (Grid 12) := box13172_13_gram23_run0Rows.map Grid.ofRows
private theorem box13172_13_gram23_run0_eq : (box13172_13_gram22_left.bind (run row13172Orientation.signs 8 0x43baa3b8b3a8a3b4b3a4a87387438431)) = box13172_13_gram23_run0 := by decide +kernel

private theorem box13172_13_gram23_run : box13172_13_gram22_left.bind (run row13172Orientation.signs 8 0x43baa3b8b3a8a3b4b3a4a87387438431) = box13172_13_gram23_run0 :=
  box13172_13_gram23_run0_eq

def box13172_13_gram23 : Tree 12 := .close 8 0x43baa3b8b3a8a3b4b3a4a87387438431
private theorem box13172_13_gram23_checked : box13172_13_gram23.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box13172_13_gram23_run (by decide +kernel)

private def box13172_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram22_right.bind (run row13172Orientation.signs 16 0x53a85374a5b354b3b3a45374b3a7b783b3a853a85483a8738753537454838473))).map Grid.toRows)
private def box13172_13_gram24_run0 : Option (Grid 12) := box13172_13_gram24_run0Rows.map Grid.ofRows
private theorem box13172_13_gram24_run0_eq : (box13172_13_gram22_right.bind (run row13172Orientation.signs 16 0x53a85374a5b354b3b3a45374b3a7b783b3a853a85483a8738753537454838473)) = box13172_13_gram24_run0 := by decide +kernel

private theorem box13172_13_gram24_run : box13172_13_gram22_right.bind (run row13172Orientation.signs 16 0x53a85374a5b354b3b3a45374b3a7b783b3a853a85483a8738753537454838473) = box13172_13_gram24_run0 :=
  box13172_13_gram24_run0_eq

private def box13172_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram24_run0 0 0 3 10 (-116366181508917) false).map Grid.toRows)
private def box13172_13_gram24_left : Option (Grid 12) := box13172_13_gram24_leftRows.map Grid.ofRows
private theorem box13172_13_gram24_left_eq : splitChild? row13172Orientation.signs box13172_13_gram24_run0 0 0 3 10 (-116366181508917) false = box13172_13_gram24_left := by decide +kernel

private def box13172_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram24_run0 0 0 3 10 (-116366181508917) true).map Grid.toRows)
private def box13172_13_gram24_right : Option (Grid 12) := box13172_13_gram24_rightRows.map Grid.ofRows
private theorem box13172_13_gram24_right_eq : splitChild? row13172Orientation.signs box13172_13_gram24_run0 0 0 3 10 (-116366181508917) true = box13172_13_gram24_right := by decide +kernel

private def box13172_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram24_left.bind (run row13172Orientation.signs 12 0x837553a4a5735473875353a853a7a5b353a8a8b3a5b3a873))).map Grid.toRows)
private def box13172_13_gram25_run0 : Option (Grid 12) := box13172_13_gram25_run0Rows.map Grid.ofRows
private theorem box13172_13_gram25_run0_eq : (box13172_13_gram24_left.bind (run row13172Orientation.signs 12 0x837553a4a5735473875353a853a7a5b353a8a8b3a5b3a873)) = box13172_13_gram25_run0 := by decide +kernel

private theorem box13172_13_gram25_run : box13172_13_gram24_left.bind (run row13172Orientation.signs 12 0x837553a4a5735473875353a853a7a5b353a8a8b3a5b3a873) = box13172_13_gram25_run0 :=
  box13172_13_gram25_run0_eq

def box13172_13_gram25 : Tree 12 := .close 12 0x837553a4a5735473875353a853a7a5b353a8a8b3a5b3a873
private theorem box13172_13_gram25_checked : box13172_13_gram25.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box13172_13_gram25_run (by decide +kernel)

private def box13172_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram24_right.bind (run row13172Orientation.signs 9 0x53a4538484a354a3a583a873a8538453a543))).map Grid.toRows)
private def box13172_13_gram26_run0 : Option (Grid 12) := box13172_13_gram26_run0Rows.map Grid.ofRows
private theorem box13172_13_gram26_run0_eq : (box13172_13_gram24_right.bind (run row13172Orientation.signs 9 0x53a4538484a354a3a583a873a8538453a543)) = box13172_13_gram26_run0 := by decide +kernel

private theorem box13172_13_gram26_run : box13172_13_gram24_right.bind (run row13172Orientation.signs 9 0x53a4538484a354a3a583a873a8538453a543) = box13172_13_gram26_run0 :=
  box13172_13_gram26_run0_eq

def box13172_13_gram26 : Tree 12 := .close 9 0x53a4538484a354a3a583a873a8538453a543
private theorem box13172_13_gram26_checked : box13172_13_gram26.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box13172_13_gram26_run (by decide +kernel)

def box13172_13_gram24 : Tree 12 := .split 16 0x53a85374a5b354b3b3a45374b3a7b783b3a853a85483a8738753537454838473 3 10 (-116366181508917) box13172_13_gram25 box13172_13_gram26
private theorem box13172_13_gram24_checked : box13172_13_gram24.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box13172_13_gram24_run box13172_13_gram24_left_eq box13172_13_gram24_right_eq box13172_13_gram25_checked box13172_13_gram26_checked

def box13172_13_gram22 : Tree 12 := .split 14 0xb3a853a7a5745483a87384738730704340717043b3a770a3a073a031 3 4 (48070656776209) box13172_13_gram23 box13172_13_gram24
private theorem box13172_13_gram22_checked : box13172_13_gram22.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box13172_13_gram22_run box13172_13_gram22_left_eq box13172_13_gram22_right_eq box13172_13_gram23_checked box13172_13_gram24_checked

private def box13172_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram21_right.bind (run row13172Orientation.signs 2 0x703232a7))).map Grid.toRows)
private def box13172_13_gram27_run0 : Option (Grid 12) := box13172_13_gram27_run0Rows.map Grid.ofRows
private theorem box13172_13_gram27_run0_eq : (box13172_13_gram21_right.bind (run row13172Orientation.signs 2 0x703232a7)) = box13172_13_gram27_run0 := by decide +kernel

private theorem box13172_13_gram27_run : box13172_13_gram21_right.bind (run row13172Orientation.signs 2 0x703232a7) = box13172_13_gram27_run0 :=
  box13172_13_gram27_run0_eq

private def box13172_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram27_run0 0 0 3 4 (48070656776209) false).map Grid.toRows)
private def box13172_13_gram27_left : Option (Grid 12) := box13172_13_gram27_leftRows.map Grid.ofRows
private theorem box13172_13_gram27_left_eq : splitChild? row13172Orientation.signs box13172_13_gram27_run0 0 0 3 4 (48070656776209) false = box13172_13_gram27_left := by decide +kernel

private def box13172_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram27_run0 0 0 3 4 (48070656776209) true).map Grid.toRows)
private def box13172_13_gram27_right : Option (Grid 12) := box13172_13_gram27_rightRows.map Grid.ofRows
private theorem box13172_13_gram27_right_eq : splitChild? row13172Orientation.signs box13172_13_gram27_run0 0 0 3 4 (48070656776209) true = box13172_13_gram27_right := by decide +kernel

private def box13172_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram27_left.bind (run row13172Orientation.signs 6 0xa043a0714071a07370434031))).map Grid.toRows)
private def box13172_13_gram28_run0 : Option (Grid 12) := box13172_13_gram28_run0Rows.map Grid.ofRows
private theorem box13172_13_gram28_run0_eq : (box13172_13_gram27_left.bind (run row13172Orientation.signs 6 0xa043a0714071a07370434031)) = box13172_13_gram28_run0 := by decide +kernel

private theorem box13172_13_gram28_run : box13172_13_gram27_left.bind (run row13172Orientation.signs 6 0xa043a0714071a07370434031) = box13172_13_gram28_run0 :=
  box13172_13_gram28_run0_eq

def box13172_13_gram28 : Tree 12 := .close 6 0xa043a0714071a07370434031
private theorem box13172_13_gram28_checked : box13172_13_gram28.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box13172_13_gram28_run (by decide +kernel)

private def box13172_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram27_right.bind (run row13172Orientation.signs 6 0xa043a031a0737043a0414031))).map Grid.toRows)
private def box13172_13_gram29_run0 : Option (Grid 12) := box13172_13_gram29_run0Rows.map Grid.ofRows
private theorem box13172_13_gram29_run0_eq : (box13172_13_gram27_right.bind (run row13172Orientation.signs 6 0xa043a031a0737043a0414031)) = box13172_13_gram29_run0 := by decide +kernel

private theorem box13172_13_gram29_run : box13172_13_gram27_right.bind (run row13172Orientation.signs 6 0xa043a031a0737043a0414031) = box13172_13_gram29_run0 :=
  box13172_13_gram29_run0_eq

def box13172_13_gram29 : Tree 12 := .close 6 0xa043a031a0737043a0414031
private theorem box13172_13_gram29_checked : box13172_13_gram29.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box13172_13_gram29_run (by decide +kernel)

def box13172_13_gram27 : Tree 12 := .split 2 0x703232a7 3 4 (48070656776209) box13172_13_gram28 box13172_13_gram29
private theorem box13172_13_gram27_checked : box13172_13_gram27.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box13172_13_gram27_run box13172_13_gram27_left_eq box13172_13_gram27_right_eq box13172_13_gram28_checked box13172_13_gram29_checked

def box13172_13_gram21 : Tree 12 := .split 0 0x0 3 10 (-106077981028177) box13172_13_gram22 box13172_13_gram27
theorem box13172_13_gram21_checked : box13172_13_gram21.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box13172_13_gram21_run box13172_13_gram21_left_eq box13172_13_gram21_right_eq box13172_13_gram22_checked box13172_13_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

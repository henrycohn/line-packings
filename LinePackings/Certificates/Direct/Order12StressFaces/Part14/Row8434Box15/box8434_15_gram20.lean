module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box15.Bounds

/-! # Gram checks for row 8434 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8434_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram0_right.bind (run row8434Orientation.signs 1 0xb184))).map Grid.toRows)
private def box8434_15_gram20_run0 : Option (Grid 12) := box8434_15_gram20_run0Rows.map Grid.ofRows
private theorem box8434_15_gram20_run0_eq : (box8434_15_gram0_right.bind (run row8434Orientation.signs 1 0xb184)) = box8434_15_gram20_run0 := by decide +kernel

private theorem box8434_15_gram20_run : box8434_15_gram0_right.bind (run row8434Orientation.signs 1 0xb184) = box8434_15_gram20_run0 :=
  box8434_15_gram20_run0_eq

private def box8434_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram20_run0 0 0 1 7 (70909893250011) false).map Grid.toRows)
private def box8434_15_gram20_left : Option (Grid 12) := box8434_15_gram20_leftRows.map Grid.ofRows
private theorem box8434_15_gram20_left_eq : splitChild? row8434Orientation.signs box8434_15_gram20_run0 0 0 1 7 (70909893250011) false = box8434_15_gram20_left := by decide +kernel

private def box8434_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram20_run0 0 0 1 7 (70909893250011) true).map Grid.toRows)
private def box8434_15_gram20_right : Option (Grid 12) := box8434_15_gram20_rightRows.map Grid.ofRows
private theorem box8434_15_gram20_right_eq : splitChild? row8434Orientation.signs box8434_15_gram20_run0 0 0 1 7 (70909893250011) true = box8434_15_gram20_right := by decide +kernel

private def box8434_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram20_left.bind (run row8434Orientation.signs 7 0x9041a04161a991a451a4a174a197))).map Grid.toRows)
private def box8434_15_gram21_run0 : Option (Grid 12) := box8434_15_gram21_run0Rows.map Grid.ofRows
private theorem box8434_15_gram21_run0_eq : (box8434_15_gram20_left.bind (run row8434Orientation.signs 7 0x9041a04161a991a451a4a174a197)) = box8434_15_gram21_run0 := by decide +kernel

private theorem box8434_15_gram21_run : box8434_15_gram20_left.bind (run row8434Orientation.signs 7 0x9041a04161a991a451a4a174a197) = box8434_15_gram21_run0 :=
  box8434_15_gram21_run0_eq

private def box8434_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram21_run0 0 0 1 8 (178911635240903) false).map Grid.toRows)
private def box8434_15_gram21_left : Option (Grid 12) := box8434_15_gram21_leftRows.map Grid.ofRows
private theorem box8434_15_gram21_left_eq : splitChild? row8434Orientation.signs box8434_15_gram21_run0 0 0 1 8 (178911635240903) false = box8434_15_gram21_left := by decide +kernel

private def box8434_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram21_run0 0 0 1 8 (178911635240903) true).map Grid.toRows)
private def box8434_15_gram21_right : Option (Grid 12) := box8434_15_gram21_rightRows.map Grid.ofRows
private theorem box8434_15_gram21_right_eq : splitChild? row8434Orientation.signs box8434_15_gram21_run0 0 0 1 8 (178911635240903) true = box8434_15_gram21_right := by decide +kernel

private theorem box8434_15_gram22_run : box8434_15_gram21_left.bind (run row8434Orientation.signs 0 0x0) = box8434_15_gram21_left :=
  run_from_zero row8434Orientation.signs 0 box8434_15_gram21_left

private def box8434_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram21_left 0 0 1 7 (50393132601806) false).map Grid.toRows)
private def box8434_15_gram22_left : Option (Grid 12) := box8434_15_gram22_leftRows.map Grid.ofRows
private theorem box8434_15_gram22_left_eq : splitChild? row8434Orientation.signs box8434_15_gram21_left 0 0 1 7 (50393132601806) false = box8434_15_gram22_left := by decide +kernel

private def box8434_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram21_left 0 0 1 7 (50393132601806) true).map Grid.toRows)
private def box8434_15_gram22_right : Option (Grid 12) := box8434_15_gram22_rightRows.map Grid.ofRows
private theorem box8434_15_gram22_right_eq : splitChild? row8434Orientation.signs box8434_15_gram21_left 0 0 1 7 (50393132601806) true = box8434_15_gram22_right := by decide +kernel

private def box8434_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram22_left.bind (run row8434Orientation.signs 4 0x91a4a174b0737031))).map Grid.toRows)
private def box8434_15_gram23_run0 : Option (Grid 12) := box8434_15_gram23_run0Rows.map Grid.ofRows
private theorem box8434_15_gram23_run0_eq : (box8434_15_gram22_left.bind (run row8434Orientation.signs 4 0x91a4a174b0737031)) = box8434_15_gram23_run0 := by decide +kernel

private theorem box8434_15_gram23_run : box8434_15_gram22_left.bind (run row8434Orientation.signs 4 0x91a4a174b0737031) = box8434_15_gram23_run0 :=
  box8434_15_gram23_run0_eq

private def box8434_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram23_run0 0 0 1 8 (163518024036635) false).map Grid.toRows)
private def box8434_15_gram23_left : Option (Grid 12) := box8434_15_gram23_leftRows.map Grid.ofRows
private theorem box8434_15_gram23_left_eq : splitChild? row8434Orientation.signs box8434_15_gram23_run0 0 0 1 8 (163518024036635) false = box8434_15_gram23_left := by decide +kernel

private def box8434_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram23_run0 0 0 1 8 (163518024036635) true).map Grid.toRows)
private def box8434_15_gram23_right : Option (Grid 12) := box8434_15_gram23_rightRows.map Grid.ofRows
private theorem box8434_15_gram23_right_eq : splitChild? row8434Orientation.signs box8434_15_gram23_run0 0 0 1 8 (163518024036635) true = box8434_15_gram23_right := by decide +kernel

private def box8434_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram23_left.bind (run row8434Orientation.signs 6 0xb174769161a8b487a8418741))).map Grid.toRows)
private def box8434_15_gram24_run0 : Option (Grid 12) := box8434_15_gram24_run0Rows.map Grid.ofRows
private theorem box8434_15_gram24_run0_eq : (box8434_15_gram23_left.bind (run row8434Orientation.signs 6 0xb174769161a8b487a8418741)) = box8434_15_gram24_run0 := by decide +kernel

private theorem box8434_15_gram24_run : box8434_15_gram23_left.bind (run row8434Orientation.signs 6 0xb174769161a8b487a8418741) = box8434_15_gram24_run0 :=
  box8434_15_gram24_run0_eq

private def box8434_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram24_run0 0 0 1 7 (40134752277704) false).map Grid.toRows)
private def box8434_15_gram24_left : Option (Grid 12) := box8434_15_gram24_leftRows.map Grid.ofRows
private theorem box8434_15_gram24_left_eq : splitChild? row8434Orientation.signs box8434_15_gram24_run0 0 0 1 7 (40134752277704) false = box8434_15_gram24_left := by decide +kernel

private def box8434_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram24_run0 0 0 1 7 (40134752277704) true).map Grid.toRows)
private def box8434_15_gram24_right : Option (Grid 12) := box8434_15_gram24_rightRows.map Grid.ofRows
private theorem box8434_15_gram24_right_eq : splitChild? row8434Orientation.signs box8434_15_gram24_run0 0 0 1 7 (40134752277704) true = box8434_15_gram24_right := by decide +kernel

private def box8434_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram24_left.bind (run row8434Orientation.signs 23 0x40a770a6a0b5ba745062605250a1ba916591b471b071607151b961a8b18791a4a174a0747691b971407187417031))).map Grid.toRows)
private def box8434_15_gram25_run0 : Option (Grid 12) := box8434_15_gram25_run0Rows.map Grid.ofRows
private theorem box8434_15_gram25_run0_eq : (box8434_15_gram24_left.bind (run row8434Orientation.signs 23 0x40a770a6a0b5ba745062605250a1ba916591b471b071607151b961a8b18791a4a174a0747691b971407187417031)) = box8434_15_gram25_run0 := by decide +kernel

private theorem box8434_15_gram25_run : box8434_15_gram24_left.bind (run row8434Orientation.signs 23 0x40a770a6a0b5ba745062605250a1ba916591b471b071607151b961a8b18791a4a174a0747691b971407187417031) = box8434_15_gram25_run0 :=
  box8434_15_gram25_run0_eq

def box8434_15_gram25 : Tree 12 := .close 23 0x40a770a6a0b5ba745062605250a1ba916591b471b071607151b961a8b18791a4a174a0747691b971407187417031
private theorem box8434_15_gram25_checked : box8434_15_gram25.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box8434_15_gram25_run (by decide +kernel)

private def box8434_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram24_right.bind (run row8434Orientation.signs 12 0x605250a1659151a051b9b187a07450626071407187417031))).map Grid.toRows)
private def box8434_15_gram26_run0 : Option (Grid 12) := box8434_15_gram26_run0Rows.map Grid.ofRows
private theorem box8434_15_gram26_run0_eq : (box8434_15_gram24_right.bind (run row8434Orientation.signs 12 0x605250a1659151a051b9b187a07450626071407187417031)) = box8434_15_gram26_run0 := by decide +kernel

private theorem box8434_15_gram26_run : box8434_15_gram24_right.bind (run row8434Orientation.signs 12 0x605250a1659151a051b9b187a07450626071407187417031) = box8434_15_gram26_run0 :=
  box8434_15_gram26_run0_eq

def box8434_15_gram26 : Tree 12 := .close 12 0x605250a1659151a051b9b187a07450626071407187417031
private theorem box8434_15_gram26_checked : box8434_15_gram26.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box8434_15_gram26_run (by decide +kernel)

def box8434_15_gram24 : Tree 12 := .split 6 0xb174769161a8b487a8418741 1 7 (40134752277704) box8434_15_gram25 box8434_15_gram26
private theorem box8434_15_gram24_checked : box8434_15_gram24.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box8434_15_gram24_run box8434_15_gram24_left_eq box8434_15_gram24_right_eq box8434_15_gram25_checked box8434_15_gram26_checked

private def box8434_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram23_right.bind (run row8434Orientation.signs 7 0xb184b174769161a8b487a8418741))).map Grid.toRows)
private def box8434_15_gram27_run0 : Option (Grid 12) := box8434_15_gram27_run0Rows.map Grid.ofRows
private theorem box8434_15_gram27_run0_eq : (box8434_15_gram23_right.bind (run row8434Orientation.signs 7 0xb184b174769161a8b487a8418741)) = box8434_15_gram27_run0 := by decide +kernel

private theorem box8434_15_gram27_run : box8434_15_gram23_right.bind (run row8434Orientation.signs 7 0xb184b174769161a8b487a8418741) = box8434_15_gram27_run0 :=
  box8434_15_gram27_run0_eq

private def box8434_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram27_run0 0 0 1 7 (40134752277704) false).map Grid.toRows)
private def box8434_15_gram27_left : Option (Grid 12) := box8434_15_gram27_leftRows.map Grid.ofRows
private theorem box8434_15_gram27_left_eq : splitChild? row8434Orientation.signs box8434_15_gram27_run0 0 0 1 7 (40134752277704) false = box8434_15_gram27_left := by decide +kernel

private def box8434_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram27_run0 0 0 1 7 (40134752277704) true).map Grid.toRows)
private def box8434_15_gram27_right : Option (Grid 12) := box8434_15_gram27_rightRows.map Grid.ofRows
private theorem box8434_15_gram27_right_eq : splitChild? row8434Orientation.signs box8434_15_gram27_run0 0 0 1 7 (40134752277704) true = box8434_15_gram27_right := by decide +kernel

private def box8434_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram27_left.bind (run row8434Orientation.signs 2 0x74b88741))).map Grid.toRows)
private def box8434_15_gram28_run0 : Option (Grid 12) := box8434_15_gram28_run0Rows.map Grid.ofRows
private theorem box8434_15_gram28_run0_eq : (box8434_15_gram27_left.bind (run row8434Orientation.signs 2 0x74b88741)) = box8434_15_gram28_run0 := by decide +kernel

private theorem box8434_15_gram28_run : box8434_15_gram27_left.bind (run row8434Orientation.signs 2 0x74b88741) = box8434_15_gram28_run0 :=
  box8434_15_gram28_run0_eq

def box8434_15_gram28 : Tree 12 := .close 2 0x74b88741
private theorem box8434_15_gram28_checked : box8434_15_gram28.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box8434_15_gram28_run (by decide +kernel)

private def box8434_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram27_right.bind (run row8434Orientation.signs 14 0xb09550626591b971b0719071607151b961a8b18791a4a17487417031))).map Grid.toRows)
private def box8434_15_gram29_run0 : Option (Grid 12) := box8434_15_gram29_run0Rows.map Grid.ofRows
private theorem box8434_15_gram29_run0_eq : (box8434_15_gram27_right.bind (run row8434Orientation.signs 14 0xb09550626591b971b0719071607151b961a8b18791a4a17487417031)) = box8434_15_gram29_run0 := by decide +kernel

private theorem box8434_15_gram29_run : box8434_15_gram27_right.bind (run row8434Orientation.signs 14 0xb09550626591b971b0719071607151b961a8b18791a4a17487417031) = box8434_15_gram29_run0 :=
  box8434_15_gram29_run0_eq

def box8434_15_gram29 : Tree 12 := .close 14 0xb09550626591b971b0719071607151b961a8b18791a4a17487417031
private theorem box8434_15_gram29_checked : box8434_15_gram29.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box8434_15_gram29_run (by decide +kernel)

def box8434_15_gram27 : Tree 12 := .split 7 0xb184b174769161a8b487a8418741 1 7 (40134752277704) box8434_15_gram28 box8434_15_gram29
private theorem box8434_15_gram27_checked : box8434_15_gram27.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram23_right = true :=
  Tree.checkToFrom_split_eq box8434_15_gram27_run box8434_15_gram27_left_eq box8434_15_gram27_right_eq box8434_15_gram28_checked box8434_15_gram29_checked

def box8434_15_gram23 : Tree 12 := .split 4 0x91a4a174b0737031 1 8 (163518024036635) box8434_15_gram24 box8434_15_gram27
private theorem box8434_15_gram23_checked : box8434_15_gram23.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram22_left = true :=
  Tree.checkToFrom_split_eq box8434_15_gram23_run box8434_15_gram23_left_eq box8434_15_gram23_right_eq box8434_15_gram24_checked box8434_15_gram27_checked

private def box8434_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram22_right.bind (run row8434Orientation.signs 14 0x769153a961a8a397937493a491a4a174a0745074b073437140717031))).map Grid.toRows)
private def box8434_15_gram30_run0 : Option (Grid 12) := box8434_15_gram30_run0Rows.map Grid.ofRows
private theorem box8434_15_gram30_run0_eq : (box8434_15_gram22_right.bind (run row8434Orientation.signs 14 0x769153a961a8a397937493a491a4a174a0745074b073437140717031)) = box8434_15_gram30_run0 := by decide +kernel

private theorem box8434_15_gram30_run : box8434_15_gram22_right.bind (run row8434Orientation.signs 14 0x769153a961a8a397937493a491a4a174a0745074b073437140717031) = box8434_15_gram30_run0 :=
  box8434_15_gram30_run0_eq

private def box8434_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram30_run0 0 0 1 8 (163518024036635) false).map Grid.toRows)
private def box8434_15_gram30_left : Option (Grid 12) := box8434_15_gram30_leftRows.map Grid.ofRows
private theorem box8434_15_gram30_left_eq : splitChild? row8434Orientation.signs box8434_15_gram30_run0 0 0 1 8 (163518024036635) false = box8434_15_gram30_left := by decide +kernel

private def box8434_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram30_run0 0 0 1 8 (163518024036635) true).map Grid.toRows)
private def box8434_15_gram30_right : Option (Grid 12) := box8434_15_gram30_rightRows.map Grid.ofRows
private theorem box8434_15_gram30_right_eq : splitChild? row8434Orientation.signs box8434_15_gram30_run0 0 0 1 8 (163518024036635) true = box8434_15_gram30_right := by decide +kernel

private def box8434_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram30_left.bind (run row8434Orientation.signs 17 0x705454a350626052659151a05340531050626591607151a050627691607161a8a841))).map Grid.toRows)
private def box8434_15_gram31_run0 : Option (Grid 12) := box8434_15_gram31_run0Rows.map Grid.ofRows
private theorem box8434_15_gram31_run0_eq : (box8434_15_gram30_left.bind (run row8434Orientation.signs 17 0x705454a350626052659151a05340531050626591607151a050627691607161a8a841)) = box8434_15_gram31_run0 := by decide +kernel

private theorem box8434_15_gram31_run : box8434_15_gram30_left.bind (run row8434Orientation.signs 17 0x705454a350626052659151a05340531050626591607151a050627691607161a8a841) = box8434_15_gram31_run0 :=
  box8434_15_gram31_run0_eq

def box8434_15_gram31 : Tree 12 := .close 17 0x705454a350626052659151a05340531050626591607151a050627691607161a8a841
private theorem box8434_15_gram31_checked : box8434_15_gram31.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram30_left = true :=
  Tree.checkToFrom_close_eq box8434_15_gram31_run (by decide +kernel)

private def box8434_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram30_right.bind (run row8434Orientation.signs 7 0xb043769161a8b487a84187418341))).map Grid.toRows)
private def box8434_15_gram32_run0 : Option (Grid 12) := box8434_15_gram32_run0Rows.map Grid.ofRows
private theorem box8434_15_gram32_run0_eq : (box8434_15_gram30_right.bind (run row8434Orientation.signs 7 0xb043769161a8b487a84187418341)) = box8434_15_gram32_run0 := by decide +kernel

private theorem box8434_15_gram32_run : box8434_15_gram30_right.bind (run row8434Orientation.signs 7 0xb043769161a8b487a84187418341) = box8434_15_gram32_run0 :=
  box8434_15_gram32_run0_eq

private def box8434_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram32_run0 0 0 1 7 (60651512925908) false).map Grid.toRows)
private def box8434_15_gram32_left : Option (Grid 12) := box8434_15_gram32_leftRows.map Grid.ofRows
private theorem box8434_15_gram32_left_eq : splitChild? row8434Orientation.signs box8434_15_gram32_run0 0 0 1 7 (60651512925908) false = box8434_15_gram32_left := by decide +kernel

private def box8434_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram32_run0 0 0 1 7 (60651512925908) true).map Grid.toRows)
private def box8434_15_gram32_right : Option (Grid 12) := box8434_15_gram32_rightRows.map Grid.ofRows
private theorem box8434_15_gram32_right_eq : splitChild? row8434Orientation.signs box8434_15_gram32_run0 0 0 1 7 (60651512925908) true = box8434_15_gram32_right := by decide +kernel

private def box8434_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram32_left.bind (run row8434Orientation.signs 14 0x6052659151a050b9b087b074a0745062907180716071407187417031))).map Grid.toRows)
private def box8434_15_gram33_run0 : Option (Grid 12) := box8434_15_gram33_run0Rows.map Grid.ofRows
private theorem box8434_15_gram33_run0_eq : (box8434_15_gram32_left.bind (run row8434Orientation.signs 14 0x6052659151a050b9b087b074a0745062907180716071407187417031)) = box8434_15_gram33_run0 := by decide +kernel

private theorem box8434_15_gram33_run : box8434_15_gram32_left.bind (run row8434Orientation.signs 14 0x6052659151a050b9b087b074a0745062907180716071407187417031) = box8434_15_gram33_run0 :=
  box8434_15_gram33_run0_eq

def box8434_15_gram33 : Tree 12 := .close 14 0x6052659151a050b9b087b074a0745062907180716071407187417031
private theorem box8434_15_gram33_checked : box8434_15_gram33.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box8434_15_gram33_run (by decide +kernel)

private def box8434_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram32_right.bind (run row8434Orientation.signs 21 0x5043506260526591607154a051a0534053b961a8b387a174a07450745062937183716071407187417031))).map Grid.toRows)
private def box8434_15_gram34_run0 : Option (Grid 12) := box8434_15_gram34_run0Rows.map Grid.ofRows
private theorem box8434_15_gram34_run0_eq : (box8434_15_gram32_right.bind (run row8434Orientation.signs 21 0x5043506260526591607154a051a0534053b961a8b387a174a07450745062937183716071407187417031)) = box8434_15_gram34_run0 := by decide +kernel

private theorem box8434_15_gram34_run : box8434_15_gram32_right.bind (run row8434Orientation.signs 21 0x5043506260526591607154a051a0534053b961a8b387a174a07450745062937183716071407187417031) = box8434_15_gram34_run0 :=
  box8434_15_gram34_run0_eq

def box8434_15_gram34 : Tree 12 := .close 21 0x5043506260526591607154a051a0534053b961a8b387a174a07450745062937183716071407187417031
private theorem box8434_15_gram34_checked : box8434_15_gram34.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box8434_15_gram34_run (by decide +kernel)

def box8434_15_gram32 : Tree 12 := .split 7 0xb043769161a8b487a84187418341 1 7 (60651512925908) box8434_15_gram33 box8434_15_gram34
private theorem box8434_15_gram32_checked : box8434_15_gram32.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram30_right = true :=
  Tree.checkToFrom_split_eq box8434_15_gram32_run box8434_15_gram32_left_eq box8434_15_gram32_right_eq box8434_15_gram33_checked box8434_15_gram34_checked

def box8434_15_gram30 : Tree 12 := .split 14 0x769153a961a8a397937493a491a4a174a0745074b073437140717031 1 8 (163518024036635) box8434_15_gram31 box8434_15_gram32
private theorem box8434_15_gram30_checked : box8434_15_gram30.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram22_right = true :=
  Tree.checkToFrom_split_eq box8434_15_gram30_run box8434_15_gram30_left_eq box8434_15_gram30_right_eq box8434_15_gram31_checked box8434_15_gram32_checked

def box8434_15_gram22 : Tree 12 := .split 0 0x0 1 7 (50393132601806) box8434_15_gram23 box8434_15_gram30
private theorem box8434_15_gram22_checked : box8434_15_gram22.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box8434_15_gram22_run box8434_15_gram22_left_eq box8434_15_gram22_right_eq box8434_15_gram23_checked box8434_15_gram30_checked

private theorem box8434_15_gram35_run : box8434_15_gram21_right.bind (run row8434Orientation.signs 0 0x0) = box8434_15_gram21_right :=
  run_from_zero row8434Orientation.signs 0 box8434_15_gram21_right

private def box8434_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram21_right 0 0 1 7 (50393132601806) false).map Grid.toRows)
private def box8434_15_gram35_left : Option (Grid 12) := box8434_15_gram35_leftRows.map Grid.ofRows
private theorem box8434_15_gram35_left_eq : splitChild? row8434Orientation.signs box8434_15_gram21_right 0 0 1 7 (50393132601806) false = box8434_15_gram35_left := by decide +kernel

private def box8434_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram21_right 0 0 1 7 (50393132601806) true).map Grid.toRows)
private def box8434_15_gram35_right : Option (Grid 12) := box8434_15_gram35_rightRows.map Grid.ofRows
private theorem box8434_15_gram35_right_eq : splitChild? row8434Orientation.signs box8434_15_gram21_right 0 0 1 7 (50393132601806) true = box8434_15_gram35_right := by decide +kernel

private def box8434_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram35_left.bind (run row8434Orientation.signs 4 0xb184b174b4878741))).map Grid.toRows)
private def box8434_15_gram36_run0 : Option (Grid 12) := box8434_15_gram36_run0Rows.map Grid.ofRows
private theorem box8434_15_gram36_run0_eq : (box8434_15_gram35_left.bind (run row8434Orientation.signs 4 0xb184b174b4878741)) = box8434_15_gram36_run0 := by decide +kernel

private theorem box8434_15_gram36_run : box8434_15_gram35_left.bind (run row8434Orientation.signs 4 0xb184b174b4878741) = box8434_15_gram36_run0 :=
  box8434_15_gram36_run0_eq

private def box8434_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram36_run0 0 0 1 8 (194305246445171) false).map Grid.toRows)
private def box8434_15_gram36_left : Option (Grid 12) := box8434_15_gram36_leftRows.map Grid.ofRows
private theorem box8434_15_gram36_left_eq : splitChild? row8434Orientation.signs box8434_15_gram36_run0 0 0 1 8 (194305246445171) false = box8434_15_gram36_left := by decide +kernel

private def box8434_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram36_run0 0 0 1 8 (194305246445171) true).map Grid.toRows)
private def box8434_15_gram36_right : Option (Grid 12) := box8434_15_gram36_rightRows.map Grid.ofRows
private theorem box8434_15_gram36_right_eq : splitChild? row8434Orientation.signs box8434_15_gram36_run0 0 0 1 8 (194305246445171) true = box8434_15_gram36_right := by decide +kernel

private def box8434_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram36_left.bind (run row8434Orientation.signs 7 0xb18787b4b184b481b471b1878741))).map Grid.toRows)
private def box8434_15_gram37_run0 : Option (Grid 12) := box8434_15_gram37_run0Rows.map Grid.ofRows
private theorem box8434_15_gram37_run0_eq : (box8434_15_gram36_left.bind (run row8434Orientation.signs 7 0xb18787b4b184b481b471b1878741)) = box8434_15_gram37_run0 := by decide +kernel

private theorem box8434_15_gram37_run : box8434_15_gram36_left.bind (run row8434Orientation.signs 7 0xb18787b4b184b481b471b1878741) = box8434_15_gram37_run0 :=
  box8434_15_gram37_run0_eq

def box8434_15_gram37 : Tree 12 := .close 7 0xb18787b4b184b481b471b1878741
private theorem box8434_15_gram37_checked : box8434_15_gram37.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram36_left = true :=
  Tree.checkToFrom_close_eq box8434_15_gram37_run (by decide +kernel)

private def box8434_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram36_right.bind (run row8434Orientation.signs 2 0x74b88741))).map Grid.toRows)
private def box8434_15_gram38_run0 : Option (Grid 12) := box8434_15_gram38_run0Rows.map Grid.ofRows
private theorem box8434_15_gram38_run0_eq : (box8434_15_gram36_right.bind (run row8434Orientation.signs 2 0x74b88741)) = box8434_15_gram38_run0 := by decide +kernel

private theorem box8434_15_gram38_run : box8434_15_gram36_right.bind (run row8434Orientation.signs 2 0x74b88741) = box8434_15_gram38_run0 :=
  box8434_15_gram38_run0_eq

def box8434_15_gram38 : Tree 12 := .close 2 0x74b88741
private theorem box8434_15_gram38_checked : box8434_15_gram38.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box8434_15_gram38_run (by decide +kernel)

def box8434_15_gram36 : Tree 12 := .split 4 0xb184b174b4878741 1 8 (194305246445171) box8434_15_gram37 box8434_15_gram38
private theorem box8434_15_gram36_checked : box8434_15_gram36.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram35_left = true :=
  Tree.checkToFrom_split_eq box8434_15_gram36_run box8434_15_gram36_left_eq box8434_15_gram36_right_eq box8434_15_gram37_checked box8434_15_gram38_checked

private def box8434_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram35_right.bind (run row8434Orientation.signs 16 0x53b9a397937461747691907161a8648793a491a4a174b0734371407187417031))).map Grid.toRows)
private def box8434_15_gram39_run0 : Option (Grid 12) := box8434_15_gram39_run0Rows.map Grid.ofRows
private theorem box8434_15_gram39_run0_eq : (box8434_15_gram35_right.bind (run row8434Orientation.signs 16 0x53b9a397937461747691907161a8648793a491a4a174b0734371407187417031)) = box8434_15_gram39_run0 := by decide +kernel

private theorem box8434_15_gram39_run : box8434_15_gram35_right.bind (run row8434Orientation.signs 16 0x53b9a397937461747691907161a8648793a491a4a174b0734371407187417031) = box8434_15_gram39_run0 :=
  box8434_15_gram39_run0_eq

private def box8434_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram39_run0 0 0 1 8 (194305246445171) false).map Grid.toRows)
private def box8434_15_gram39_left : Option (Grid 12) := box8434_15_gram39_leftRows.map Grid.ofRows
private theorem box8434_15_gram39_left_eq : splitChild? row8434Orientation.signs box8434_15_gram39_run0 0 0 1 8 (194305246445171) false = box8434_15_gram39_left := by decide +kernel

private def box8434_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram39_run0 0 0 1 8 (194305246445171) true).map Grid.toRows)
private def box8434_15_gram39_right : Option (Grid 12) := box8434_15_gram39_rightRows.map Grid.ofRows
private theorem box8434_15_gram39_right_eq : splitChild? row8434Orientation.signs box8434_15_gram39_run0 0 0 1 8 (194305246445171) true = box8434_15_gram39_right := by decide +kernel

private def box8434_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram39_left.bind (run row8434Orientation.signs 7 0x51b9b184b04361a8b487a8418741))).map Grid.toRows)
private def box8434_15_gram40_run0 : Option (Grid 12) := box8434_15_gram40_run0Rows.map Grid.ofRows
private theorem box8434_15_gram40_run0_eq : (box8434_15_gram39_left.bind (run row8434Orientation.signs 7 0x51b9b184b04361a8b487a8418741)) = box8434_15_gram40_run0 := by decide +kernel

private theorem box8434_15_gram40_run : box8434_15_gram39_left.bind (run row8434Orientation.signs 7 0x51b9b184b04361a8b487a8418741) = box8434_15_gram40_run0 :=
  box8434_15_gram40_run0_eq

private def box8434_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram40_run0 0 0 1 7 (60651512925908) false).map Grid.toRows)
private def box8434_15_gram40_left : Option (Grid 12) := box8434_15_gram40_leftRows.map Grid.ofRows
private theorem box8434_15_gram40_left_eq : splitChild? row8434Orientation.signs box8434_15_gram40_run0 0 0 1 7 (60651512925908) false = box8434_15_gram40_left := by decide +kernel

private def box8434_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram40_run0 0 0 1 7 (60651512925908) true).map Grid.toRows)
private def box8434_15_gram40_right : Option (Grid 12) := box8434_15_gram40_rightRows.map Grid.ofRows
private theorem box8434_15_gram40_right_eq : splitChild? row8434Orientation.signs box8434_15_gram40_run0 0 0 1 7 (60651512925908) true = box8434_15_gram40_right := by decide +kernel

private def box8434_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram40_left.bind (run row8434Orientation.signs 30 0xb480b47070b880b7b095506260526591b97151b950b9b19851b76187b08791a49874b174a1746174b074907460747691759164718071407187417031))).map Grid.toRows)
private def box8434_15_gram41_run0 : Option (Grid 12) := box8434_15_gram41_run0Rows.map Grid.ofRows
private theorem box8434_15_gram41_run0_eq : (box8434_15_gram40_left.bind (run row8434Orientation.signs 30 0xb480b47070b880b7b095506260526591b97151b950b9b19851b76187b08791a49874b174a1746174b074907460747691759164718071407187417031)) = box8434_15_gram41_run0 := by decide +kernel

private theorem box8434_15_gram41_run : box8434_15_gram40_left.bind (run row8434Orientation.signs 30 0xb480b47070b880b7b095506260526591b97151b950b9b19851b76187b08791a49874b174a1746174b074907460747691759164718071407187417031) = box8434_15_gram41_run0 :=
  box8434_15_gram41_run0_eq

def box8434_15_gram41 : Tree 12 := .close 30 0xb480b47070b880b7b095506260526591b97151b950b9b19851b76187b08791a49874b174a1746174b074907460747691759164718071407187417031
private theorem box8434_15_gram41_checked : box8434_15_gram41.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box8434_15_gram41_run (by decide +kernel)

private def box8434_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram40_right.bind (run row8434Orientation.signs 16 0xb09550626591607151a050b961a8b087a174b074a07490718071407187417031))).map Grid.toRows)
private def box8434_15_gram42_run0 : Option (Grid 12) := box8434_15_gram42_run0Rows.map Grid.ofRows
private theorem box8434_15_gram42_run0_eq : (box8434_15_gram40_right.bind (run row8434Orientation.signs 16 0xb09550626591607151a050b961a8b087a174b074a07490718071407187417031)) = box8434_15_gram42_run0 := by decide +kernel

private theorem box8434_15_gram42_run : box8434_15_gram40_right.bind (run row8434Orientation.signs 16 0xb09550626591607151a050b961a8b087a174b074a07490718071407187417031) = box8434_15_gram42_run0 :=
  box8434_15_gram42_run0_eq

def box8434_15_gram42 : Tree 12 := .close 16 0xb09550626591607151a050b961a8b087a174b074a07490718071407187417031
private theorem box8434_15_gram42_checked : box8434_15_gram42.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box8434_15_gram42_run (by decide +kernel)

def box8434_15_gram40 : Tree 12 := .split 7 0x51b9b184b04361a8b487a8418741 1 7 (60651512925908) box8434_15_gram41 box8434_15_gram42
private theorem box8434_15_gram40_checked : box8434_15_gram40.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box8434_15_gram40_run box8434_15_gram40_left_eq box8434_15_gram40_right_eq box8434_15_gram41_checked box8434_15_gram42_checked

private def box8434_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram39_right.bind (run row8434Orientation.signs 32 0xb184b174b480b47080b7b095506265a7754054a37691534050b953b750626591b07151b9b087b184b3746174b0746074b043769161a8b48764878071a8418741))).map Grid.toRows)
private def box8434_15_gram43_run0 : Option (Grid 12) := box8434_15_gram43_run0Rows.map Grid.ofRows
private theorem box8434_15_gram43_run0_eq : (box8434_15_gram39_right.bind (run row8434Orientation.signs 32 0xb184b174b480b47080b7b095506265a7754054a37691534050b953b750626591b07151b9b087b184b3746174b0746074b043769161a8b48764878071a8418741)) = box8434_15_gram43_run0 := by decide +kernel

private theorem box8434_15_gram43_run : box8434_15_gram39_right.bind (run row8434Orientation.signs 32 0xb184b174b480b47080b7b095506265a7754054a37691534050b953b750626591b07151b9b087b184b3746174b0746074b043769161a8b48764878071a8418741) = box8434_15_gram43_run0 :=
  box8434_15_gram43_run0_eq

def box8434_15_gram43 : Tree 12 := .close 32 0xb184b174b480b47080b7b095506265a7754054a37691534050b953b750626591b07151b9b087b184b3746174b0746074b043769161a8b48764878071a8418741
private theorem box8434_15_gram43_checked : box8434_15_gram43.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram39_right = true :=
  Tree.checkToFrom_close_eq box8434_15_gram43_run (by decide +kernel)

def box8434_15_gram39 : Tree 12 := .split 16 0x53b9a397937461747691907161a8648793a491a4a174b0734371407187417031 1 8 (194305246445171) box8434_15_gram40 box8434_15_gram43
private theorem box8434_15_gram39_checked : box8434_15_gram39.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram35_right = true :=
  Tree.checkToFrom_split_eq box8434_15_gram39_run box8434_15_gram39_left_eq box8434_15_gram39_right_eq box8434_15_gram40_checked box8434_15_gram43_checked

def box8434_15_gram35 : Tree 12 := .split 0 0x0 1 7 (50393132601806) box8434_15_gram36 box8434_15_gram39
private theorem box8434_15_gram35_checked : box8434_15_gram35.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram21_right = true :=
  Tree.checkToFrom_split_eq box8434_15_gram35_run box8434_15_gram35_left_eq box8434_15_gram35_right_eq box8434_15_gram36_checked box8434_15_gram39_checked

def box8434_15_gram21 : Tree 12 := .split 7 0x9041a04161a991a451a4a174a197 1 8 (178911635240903) box8434_15_gram22 box8434_15_gram35
private theorem box8434_15_gram21_checked : box8434_15_gram21.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram20_left = true :=
  Tree.checkToFrom_split_eq box8434_15_gram21_run box8434_15_gram21_left_eq box8434_15_gram21_right_eq box8434_15_gram22_checked box8434_15_gram35_checked

private def box8434_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram20_right.bind (run row8434Orientation.signs 19 0x91a4a1747143437151b991a4a374a1747143437190414031a19793a4a374b174917471434371))).map Grid.toRows)
private def box8434_15_gram44_run0 : Option (Grid 12) := box8434_15_gram44_run0Rows.map Grid.ofRows
private theorem box8434_15_gram44_run0_eq : (box8434_15_gram20_right.bind (run row8434Orientation.signs 19 0x91a4a1747143437151b991a4a374a1747143437190414031a19793a4a374b174917471434371)) = box8434_15_gram44_run0 := by decide +kernel

private theorem box8434_15_gram44_run : box8434_15_gram20_right.bind (run row8434Orientation.signs 19 0x91a4a1747143437151b991a4a374a1747143437190414031a19793a4a374b174917471434371) = box8434_15_gram44_run0 :=
  box8434_15_gram44_run0_eq

private def box8434_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram44_run0 0 0 1 8 (178911635240903) false).map Grid.toRows)
private def box8434_15_gram44_left : Option (Grid 12) := box8434_15_gram44_leftRows.map Grid.ofRows
private theorem box8434_15_gram44_left_eq : splitChild? row8434Orientation.signs box8434_15_gram44_run0 0 0 1 8 (178911635240903) false = box8434_15_gram44_left := by decide +kernel

private def box8434_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram44_run0 0 0 1 8 (178911635240903) true).map Grid.toRows)
private def box8434_15_gram44_right : Option (Grid 12) := box8434_15_gram44_rightRows.map Grid.ofRows
private theorem box8434_15_gram44_right_eq : splitChild? row8434Orientation.signs box8434_15_gram44_run0 0 0 1 8 (178911635240903) true = box8434_15_gram44_right := by decide +kernel

private def box8434_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram44_left.bind (run row8434Orientation.signs 17 0x76914371403161a8a09751a4a894a17490745074714398a143719071407170314031))).map Grid.toRows)
private def box8434_15_gram45_run0 : Option (Grid 12) := box8434_15_gram45_run0Rows.map Grid.ofRows
private theorem box8434_15_gram45_run0_eq : (box8434_15_gram44_left.bind (run row8434Orientation.signs 17 0x76914371403161a8a09751a4a894a17490745074714398a143719071407170314031)) = box8434_15_gram45_run0 := by decide +kernel

private theorem box8434_15_gram45_run : box8434_15_gram44_left.bind (run row8434Orientation.signs 17 0x76914371403161a8a09751a4a894a17490745074714398a143719071407170314031) = box8434_15_gram45_run0 :=
  box8434_15_gram45_run0_eq

private def box8434_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram45_run0 0 0 1 8 (163518024036635) false).map Grid.toRows)
private def box8434_15_gram45_left : Option (Grid 12) := box8434_15_gram45_leftRows.map Grid.ofRows
private theorem box8434_15_gram45_left_eq : splitChild? row8434Orientation.signs box8434_15_gram45_run0 0 0 1 8 (163518024036635) false = box8434_15_gram45_left := by decide +kernel

private def box8434_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram45_run0 0 0 1 8 (163518024036635) true).map Grid.toRows)
private def box8434_15_gram45_right : Option (Grid 12) := box8434_15_gram45_rightRows.map Grid.ofRows
private theorem box8434_15_gram45_right_eq : splitChild? row8434Orientation.signs box8434_15_gram45_run0 0 0 1 8 (163518024036635) true = box8434_15_gram45_right := by decide +kernel

private def box8434_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram45_left.bind (run row8434Orientation.signs 23 0x513053105374507454a3506265915190754053405310506260526591607151a0506276916591607161a8a89498a1))).map Grid.toRows)
private def box8434_15_gram46_run0 : Option (Grid 12) := box8434_15_gram46_run0Rows.map Grid.ofRows
private theorem box8434_15_gram46_run0_eq : (box8434_15_gram45_left.bind (run row8434Orientation.signs 23 0x513053105374507454a3506265915190754053405310506260526591607151a0506276916591607161a8a89498a1)) = box8434_15_gram46_run0 := by decide +kernel

private theorem box8434_15_gram46_run : box8434_15_gram45_left.bind (run row8434Orientation.signs 23 0x513053105374507454a3506265915190754053405310506260526591607151a0506276916591607161a8a89498a1) = box8434_15_gram46_run0 :=
  box8434_15_gram46_run0_eq

def box8434_15_gram46 : Tree 12 := .close 23 0x513053105374507454a3506265915190754053405310506260526591607151a0506276916591607161a8a89498a1
private theorem box8434_15_gram46_checked : box8434_15_gram46.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram45_left = true :=
  Tree.checkToFrom_close_eq box8434_15_gram46_run (by decide +kernel)

private def box8434_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram45_right.bind (run row8434Orientation.signs 6 0x7691659161a8a89498a18341))).map Grid.toRows)
private def box8434_15_gram47_run0 : Option (Grid 12) := box8434_15_gram47_run0Rows.map Grid.ofRows
private theorem box8434_15_gram47_run0_eq : (box8434_15_gram45_right.bind (run row8434Orientation.signs 6 0x7691659161a8a89498a18341)) = box8434_15_gram47_run0 := by decide +kernel

private theorem box8434_15_gram47_run : box8434_15_gram45_right.bind (run row8434Orientation.signs 6 0x7691659161a8a89498a18341) = box8434_15_gram47_run0 :=
  box8434_15_gram47_run0_eq

private def box8434_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram47_run0 0 0 1 7 (85022431942583) false).map Grid.toRows)
private def box8434_15_gram47_left : Option (Grid 12) := box8434_15_gram47_leftRows.map Grid.ofRows
private theorem box8434_15_gram47_left_eq : splitChild? row8434Orientation.signs box8434_15_gram47_run0 0 0 1 7 (85022431942583) false = box8434_15_gram47_left := by decide +kernel

private def box8434_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram47_run0 0 0 1 7 (85022431942583) true).map Grid.toRows)
private def box8434_15_gram47_right : Option (Grid 12) := box8434_15_gram47_rightRows.map Grid.ofRows
private theorem box8434_15_gram47_right_eq : splitChild? row8434Orientation.signs box8434_15_gram47_run0 0 0 1 7 (85022431942583) true = box8434_15_gram47_right := by decide +kernel

private def box8434_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram47_left.bind (run row8434Orientation.signs 28 0x507454a353625062605275916591607151a063a861a8a39791a451a4a894638498749374a174a07450627691837143716071407187417031))).map Grid.toRows)
private def box8434_15_gram48_run0 : Option (Grid 12) := box8434_15_gram48_run0Rows.map Grid.ofRows
private theorem box8434_15_gram48_run0_eq : (box8434_15_gram47_left.bind (run row8434Orientation.signs 28 0x507454a353625062605275916591607151a063a861a8a39791a451a4a894638498749374a174a07450627691837143716071407187417031)) = box8434_15_gram48_run0 := by decide +kernel

private theorem box8434_15_gram48_run : box8434_15_gram47_left.bind (run row8434Orientation.signs 28 0x507454a353625062605275916591607151a063a861a8a39791a451a4a894638498749374a174a07450627691837143716071407187417031) = box8434_15_gram48_run0 :=
  box8434_15_gram48_run0_eq

def box8434_15_gram48 : Tree 12 := .close 28 0x507454a353625062605275916591607151a063a861a8a39791a451a4a894638498749374a174a07450627691837143716071407187417031
private theorem box8434_15_gram48_checked : box8434_15_gram48.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram47_left = true :=
  Tree.checkToFrom_close_eq box8434_15_gram48_run (by decide +kernel)

private def box8434_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram47_right.bind (run row8434Orientation.signs 22 0x60526591609150919071703151a061a8a09751a4a8949874a174917490747143506243719071607187417031))).map Grid.toRows)
private def box8434_15_gram49_run0 : Option (Grid 12) := box8434_15_gram49_run0Rows.map Grid.ofRows
private theorem box8434_15_gram49_run0_eq : (box8434_15_gram47_right.bind (run row8434Orientation.signs 22 0x60526591609150919071703151a061a8a09751a4a8949874a174917490747143506243719071607187417031)) = box8434_15_gram49_run0 := by decide +kernel

private theorem box8434_15_gram49_run : box8434_15_gram47_right.bind (run row8434Orientation.signs 22 0x60526591609150919071703151a061a8a09751a4a8949874a174917490747143506243719071607187417031) = box8434_15_gram49_run0 :=
  box8434_15_gram49_run0_eq

def box8434_15_gram49 : Tree 12 := .close 22 0x60526591609150919071703151a061a8a09751a4a8949874a174917490747143506243719071607187417031
private theorem box8434_15_gram49_checked : box8434_15_gram49.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram47_right = true :=
  Tree.checkToFrom_close_eq box8434_15_gram49_run (by decide +kernel)

def box8434_15_gram47 : Tree 12 := .split 6 0x7691659161a8a89498a18341 1 7 (85022431942583) box8434_15_gram48 box8434_15_gram49
private theorem box8434_15_gram47_checked : box8434_15_gram47.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram45_right = true :=
  Tree.checkToFrom_split_eq box8434_15_gram47_run box8434_15_gram47_left_eq box8434_15_gram47_right_eq box8434_15_gram48_checked box8434_15_gram49_checked

def box8434_15_gram45 : Tree 12 := .split 17 0x76914371403161a8a09751a4a894a17490745074714398a143719071407170314031 1 8 (163518024036635) box8434_15_gram46 box8434_15_gram47
private theorem box8434_15_gram45_checked : box8434_15_gram45.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram44_left = true :=
  Tree.checkToFrom_split_eq box8434_15_gram45_run box8434_15_gram45_left_eq box8434_15_gram45_right_eq box8434_15_gram46_checked box8434_15_gram47_checked

private def box8434_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram44_right.bind (run row8434Orientation.signs 6 0xa097b0737143437190717031))).map Grid.toRows)
private def box8434_15_gram50_run0 : Option (Grid 12) := box8434_15_gram50_run0Rows.map Grid.ofRows
private theorem box8434_15_gram50_run0_eq : (box8434_15_gram44_right.bind (run row8434Orientation.signs 6 0xa097b0737143437190717031)) = box8434_15_gram50_run0 := by decide +kernel

private theorem box8434_15_gram50_run : box8434_15_gram44_right.bind (run row8434Orientation.signs 6 0xa097b0737143437190717031) = box8434_15_gram50_run0 :=
  box8434_15_gram50_run0_eq

private def box8434_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram50_run0 0 0 1 8 (194305246445171) false).map Grid.toRows)
private def box8434_15_gram50_left : Option (Grid 12) := box8434_15_gram50_leftRows.map Grid.ofRows
private theorem box8434_15_gram50_left_eq : splitChild? row8434Orientation.signs box8434_15_gram50_run0 0 0 1 8 (194305246445171) false = box8434_15_gram50_left := by decide +kernel

private def box8434_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram50_run0 0 0 1 8 (194305246445171) true).map Grid.toRows)
private def box8434_15_gram50_right : Option (Grid 12) := box8434_15_gram50_rightRows.map Grid.ofRows
private theorem box8434_15_gram50_right_eq : splitChild? row8434Orientation.signs box8434_15_gram50_run0 0 0 1 8 (194305246445171) true = box8434_15_gram50_right := by decide +kernel

private theorem box8434_15_gram51_run : box8434_15_gram50_left.bind (run row8434Orientation.signs 0 0x0) = box8434_15_gram50_left :=
  run_from_zero row8434Orientation.signs 0 box8434_15_gram50_left

private def box8434_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram50_left 0 0 1 7 (85022431942583) false).map Grid.toRows)
private def box8434_15_gram51_left : Option (Grid 12) := box8434_15_gram51_leftRows.map Grid.ofRows
private theorem box8434_15_gram51_left_eq : splitChild? row8434Orientation.signs box8434_15_gram50_left 0 0 1 7 (85022431942583) false = box8434_15_gram51_left := by decide +kernel

private def box8434_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram50_left 0 0 1 7 (85022431942583) true).map Grid.toRows)
private def box8434_15_gram51_right : Option (Grid 12) := box8434_15_gram51_rightRows.map Grid.ofRows
private theorem box8434_15_gram51_right_eq : splitChild? row8434Orientation.signs box8434_15_gram50_left 0 0 1 7 (85022431942583) true = box8434_15_gram51_right := by decide +kernel

private def box8434_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram51_left.bind (run row8434Orientation.signs 19 0x80b7b095b0745062659151a061a860a8b48791a451a4a174a074507490718071407187417031))).map Grid.toRows)
private def box8434_15_gram52_run0 : Option (Grid 12) := box8434_15_gram52_run0Rows.map Grid.ofRows
private theorem box8434_15_gram52_run0_eq : (box8434_15_gram51_left.bind (run row8434Orientation.signs 19 0x80b7b095b0745062659151a061a860a8b48791a451a4a174a074507490718071407187417031)) = box8434_15_gram52_run0 := by decide +kernel

private theorem box8434_15_gram52_run : box8434_15_gram51_left.bind (run row8434Orientation.signs 19 0x80b7b095b0745062659151a061a860a8b48791a451a4a174a074507490718071407187417031) = box8434_15_gram52_run0 :=
  box8434_15_gram52_run0_eq

def box8434_15_gram52 : Tree 12 := .close 19 0x80b7b095b0745062659151a061a860a8b48791a451a4a174a074507490718071407187417031
private theorem box8434_15_gram52_checked : box8434_15_gram52.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram51_left = true :=
  Tree.checkToFrom_close_eq box8434_15_gram52_run (by decide +kernel)

private def box8434_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram51_right.bind (run row8434Orientation.signs 21 0x40b7b487b087b09550626591b09160919071807140718741703151b961a851a4b174a174917471434371))).map Grid.toRows)
private def box8434_15_gram53_run0 : Option (Grid 12) := box8434_15_gram53_run0Rows.map Grid.ofRows
private theorem box8434_15_gram53_run0_eq : (box8434_15_gram51_right.bind (run row8434Orientation.signs 21 0x40b7b487b087b09550626591b09160919071807140718741703151b961a851a4b174a174917471434371)) = box8434_15_gram53_run0 := by decide +kernel

private theorem box8434_15_gram53_run : box8434_15_gram51_right.bind (run row8434Orientation.signs 21 0x40b7b487b087b09550626591b09160919071807140718741703151b961a851a4b174a174917471434371) = box8434_15_gram53_run0 :=
  box8434_15_gram53_run0_eq

def box8434_15_gram53 : Tree 12 := .close 21 0x40b7b487b087b09550626591b09160919071807140718741703151b961a851a4b174a174917471434371
private theorem box8434_15_gram53_checked : box8434_15_gram53.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram51_right = true :=
  Tree.checkToFrom_close_eq box8434_15_gram53_run (by decide +kernel)

def box8434_15_gram51 : Tree 12 := .split 0 0x0 1 7 (85022431942583) box8434_15_gram52 box8434_15_gram53
private theorem box8434_15_gram51_checked : box8434_15_gram51.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram50_left = true :=
  Tree.checkToFrom_split_eq box8434_15_gram51_run box8434_15_gram51_left_eq box8434_15_gram51_right_eq box8434_15_gram52_checked box8434_15_gram53_checked

private def box8434_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram50_right.bind (run row8434Orientation.signs 1 0x8341))).map Grid.toRows)
private def box8434_15_gram54_run0 : Option (Grid 12) := box8434_15_gram54_run0Rows.map Grid.ofRows
private theorem box8434_15_gram54_run0_eq : (box8434_15_gram50_right.bind (run row8434Orientation.signs 1 0x8341)) = box8434_15_gram54_run0 := by decide +kernel

private theorem box8434_15_gram54_run : box8434_15_gram50_right.bind (run row8434Orientation.signs 1 0x8341) = box8434_15_gram54_run0 :=
  box8434_15_gram54_run0_eq

private def box8434_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram54_run0 0 0 1 7 (85022431942583) false).map Grid.toRows)
private def box8434_15_gram54_left : Option (Grid 12) := box8434_15_gram54_leftRows.map Grid.ofRows
private theorem box8434_15_gram54_left_eq : splitChild? row8434Orientation.signs box8434_15_gram54_run0 0 0 1 7 (85022431942583) false = box8434_15_gram54_left := by decide +kernel

private def box8434_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_15_gram54_run0 0 0 1 7 (85022431942583) true).map Grid.toRows)
private def box8434_15_gram54_right : Option (Grid 12) := box8434_15_gram54_rightRows.map Grid.ofRows
private theorem box8434_15_gram54_right_eq : splitChild? row8434Orientation.signs box8434_15_gram54_run0 0 0 1 7 (85022431942583) true = box8434_15_gram54_right := by decide +kernel

private def box8434_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram54_left.bind (run row8434Orientation.signs 32 0x70b880b7b0955062659151a050b9b095607450627691659151a050b961a860a8b087b043a841b4876487b38791a451a4a174b074a0749074837190718071407187417031))).map Grid.toRows)
private def box8434_15_gram55_run0 : Option (Grid 12) := box8434_15_gram55_run0Rows.map Grid.ofRows
private theorem box8434_15_gram55_run0_eq : (box8434_15_gram54_left.bind (run row8434Orientation.signs 32 0x70b880b7b0955062659151a050b9b095607450627691659151a050b961a860a8b087b043a841b4876487b38791a451a4a174b074a0749074837190718071407187417031)) = box8434_15_gram55_run0 := by decide +kernel

private def box8434_15_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram55_run0.bind (run row8434Orientation.signs 2 0x70b880b7))).map Grid.toRows)
private def box8434_15_gram55_run32 : Option (Grid 12) := box8434_15_gram55_run32Rows.map Grid.ofRows
private theorem box8434_15_gram55_run32_eq : (box8434_15_gram55_run0.bind (run row8434Orientation.signs 2 0x70b880b7)) = box8434_15_gram55_run32 := by decide +kernel

private theorem box8434_15_gram55_run : box8434_15_gram54_left.bind (run row8434Orientation.signs 34 0x70b880b7b0955062659151a050b9b095607450627691659151a050b961a860a8b087b043a841b4876487b38791a451a4a174b074a0749074837190718071407187417031) = box8434_15_gram55_run32 :=
  run_from_eq row8434Orientation.signs 32 2 0x70b880b7b0955062659151a050b9b095607450627691659151a050b961a860a8b087b043a841b4876487b38791a451a4a174b074a0749074837190718071407187417031 box8434_15_gram55_run0_eq (box8434_15_gram55_run32_eq)

def box8434_15_gram55 : Tree 12 := .close 34 0x70b880b7b0955062659151a050b9b095607450627691659151a050b961a860a8b087b043a841b4876487b38791a451a4a174b074a0749074837190718071407187417031
private theorem box8434_15_gram55_checked : box8434_15_gram55.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram54_left = true :=
  Tree.checkToFrom_close_eq box8434_15_gram55_run (by decide +kernel)

private def box8434_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_15_gram54_right.bind (run row8434Orientation.signs 26 0x80b7b095b074b043506265918741703151a061a860a8a097b487b38751a4a1749074a84371438371437190718071407187417031))).map Grid.toRows)
private def box8434_15_gram56_run0 : Option (Grid 12) := box8434_15_gram56_run0Rows.map Grid.ofRows
private theorem box8434_15_gram56_run0_eq : (box8434_15_gram54_right.bind (run row8434Orientation.signs 26 0x80b7b095b074b043506265918741703151a061a860a8a097b487b38751a4a1749074a84371438371437190718071407187417031)) = box8434_15_gram56_run0 := by decide +kernel

private theorem box8434_15_gram56_run : box8434_15_gram54_right.bind (run row8434Orientation.signs 26 0x80b7b095b074b043506265918741703151a061a860a8a097b487b38751a4a1749074a84371438371437190718071407187417031) = box8434_15_gram56_run0 :=
  box8434_15_gram56_run0_eq

def box8434_15_gram56 : Tree 12 := .close 26 0x80b7b095b074b043506265918741703151a061a860a8a097b487b38751a4a1749074a84371438371437190718071407187417031
private theorem box8434_15_gram56_checked : box8434_15_gram56.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram54_right = true :=
  Tree.checkToFrom_close_eq box8434_15_gram56_run (by decide +kernel)

def box8434_15_gram54 : Tree 12 := .split 1 0x8341 1 7 (85022431942583) box8434_15_gram55 box8434_15_gram56
private theorem box8434_15_gram54_checked : box8434_15_gram54.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram50_right = true :=
  Tree.checkToFrom_split_eq box8434_15_gram54_run box8434_15_gram54_left_eq box8434_15_gram54_right_eq box8434_15_gram55_checked box8434_15_gram56_checked

def box8434_15_gram50 : Tree 12 := .split 6 0xa097b0737143437190717031 1 8 (194305246445171) box8434_15_gram51 box8434_15_gram54
private theorem box8434_15_gram50_checked : box8434_15_gram50.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram44_right = true :=
  Tree.checkToFrom_split_eq box8434_15_gram50_run box8434_15_gram50_left_eq box8434_15_gram50_right_eq box8434_15_gram51_checked box8434_15_gram54_checked

def box8434_15_gram44 : Tree 12 := .split 19 0x91a4a1747143437151b991a4a374a1747143437190414031a19793a4a374b174917471434371 1 8 (178911635240903) box8434_15_gram45 box8434_15_gram50
private theorem box8434_15_gram44_checked : box8434_15_gram44.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box8434_15_gram44_run box8434_15_gram44_left_eq box8434_15_gram44_right_eq box8434_15_gram45_checked box8434_15_gram50_checked

def box8434_15_gram20 : Tree 12 := .split 1 0xb184 1 7 (70909893250011) box8434_15_gram21 box8434_15_gram44
theorem box8434_15_gram20_checked : box8434_15_gram20.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box8434_15_gram20_run box8434_15_gram20_left_eq box8434_15_gram20_right_eq box8434_15_gram21_checked box8434_15_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

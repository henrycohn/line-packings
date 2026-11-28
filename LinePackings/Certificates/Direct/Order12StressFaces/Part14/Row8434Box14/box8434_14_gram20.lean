module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box14.Bounds

/-! # Gram checks for row 8434 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8434_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram0_right.bind (run row8434Orientation.signs 1 0xb184))).map Grid.toRows)
private def box8434_14_gram20_run0 : Option (Grid 12) := box8434_14_gram20_run0Rows.map Grid.ofRows
private theorem box8434_14_gram20_run0_eq : (box8434_14_gram0_right.bind (run row8434Orientation.signs 1 0xb184)) = box8434_14_gram20_run0 := by decide +kernel

private theorem box8434_14_gram20_run : box8434_14_gram0_right.bind (run row8434Orientation.signs 1 0xb184) = box8434_14_gram20_run0 :=
  box8434_14_gram20_run0_eq

private def box8434_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram20_run0 0 0 1 7 (70628218400458) false).map Grid.toRows)
private def box8434_14_gram20_left : Option (Grid 12) := box8434_14_gram20_leftRows.map Grid.ofRows
private theorem box8434_14_gram20_left_eq : splitChild? row8434Orientation.signs box8434_14_gram20_run0 0 0 1 7 (70628218400458) false = box8434_14_gram20_left := by decide +kernel

private def box8434_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram20_run0 0 0 1 7 (70628218400458) true).map Grid.toRows)
private def box8434_14_gram20_right : Option (Grid 12) := box8434_14_gram20_rightRows.map Grid.ofRows
private theorem box8434_14_gram20_right_eq : splitChild? row8434Orientation.signs box8434_14_gram20_run0 0 0 1 7 (70628218400458) true = box8434_14_gram20_right := by decide +kernel

private def box8434_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram20_left.bind (run row8434Orientation.signs 10 0x51a490a4a174a074a041a1976487917440717031))).map Grid.toRows)
private def box8434_14_gram21_run0 : Option (Grid 12) := box8434_14_gram21_run0Rows.map Grid.ofRows
private theorem box8434_14_gram21_run0_eq : (box8434_14_gram20_left.bind (run row8434Orientation.signs 10 0x51a490a4a174a074a041a1976487917440717031)) = box8434_14_gram21_run0 := by decide +kernel

private theorem box8434_14_gram21_run : box8434_14_gram20_left.bind (run row8434Orientation.signs 10 0x51a490a4a174a074a041a1976487917440717031) = box8434_14_gram21_run0 :=
  box8434_14_gram21_run0_eq

private def box8434_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram21_run0 0 0 1 8 (177701080676495) false).map Grid.toRows)
private def box8434_14_gram21_left : Option (Grid 12) := box8434_14_gram21_leftRows.map Grid.ofRows
private theorem box8434_14_gram21_left_eq : splitChild? row8434Orientation.signs box8434_14_gram21_run0 0 0 1 8 (177701080676495) false = box8434_14_gram21_left := by decide +kernel

private def box8434_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram21_run0 0 0 1 8 (177701080676495) true).map Grid.toRows)
private def box8434_14_gram21_right : Option (Grid 12) := box8434_14_gram21_rightRows.map Grid.ofRows
private theorem box8434_14_gram21_right_eq : splitChild? row8434Orientation.signs box8434_14_gram21_run0 0 0 1 8 (177701080676495) true = box8434_14_gram21_right := by decide +kernel

private def box8434_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram21_left.bind (run row8434Orientation.signs 1 0x6184))).map Grid.toRows)
private def box8434_14_gram22_run0 : Option (Grid 12) := box8434_14_gram22_run0Rows.map Grid.ofRows
private theorem box8434_14_gram22_run0_eq : (box8434_14_gram21_left.bind (run row8434Orientation.signs 1 0x6184)) = box8434_14_gram22_run0 := by decide +kernel

private theorem box8434_14_gram22_run : box8434_14_gram21_left.bind (run row8434Orientation.signs 1 0x6184) = box8434_14_gram22_run0 :=
  box8434_14_gram22_run0_eq

private def box8434_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram22_run0 0 0 1 7 (49703290329584) false).map Grid.toRows)
private def box8434_14_gram22_left : Option (Grid 12) := box8434_14_gram22_leftRows.map Grid.ofRows
private theorem box8434_14_gram22_left_eq : splitChild? row8434Orientation.signs box8434_14_gram22_run0 0 0 1 7 (49703290329584) false = box8434_14_gram22_left := by decide +kernel

private def box8434_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram22_run0 0 0 1 7 (49703290329584) true).map Grid.toRows)
private def box8434_14_gram22_right : Option (Grid 12) := box8434_14_gram22_rightRows.map Grid.ofRows
private theorem box8434_14_gram22_right_eq : splitChild? row8434Orientation.signs box8434_14_gram22_run0 0 0 1 7 (49703290329584) true = box8434_14_gram22_right := by decide +kernel

private def box8434_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram22_left.bind (run row8434Orientation.signs 5 0x91a4a174b07343717031))).map Grid.toRows)
private def box8434_14_gram23_run0 : Option (Grid 12) := box8434_14_gram23_run0Rows.map Grid.ofRows
private theorem box8434_14_gram23_run0_eq : (box8434_14_gram22_left.bind (run row8434Orientation.signs 5 0x91a4a174b07343717031)) = box8434_14_gram23_run0 := by decide +kernel

private theorem box8434_14_gram23_run : box8434_14_gram22_left.bind (run row8434Orientation.signs 5 0x91a4a174b07343717031) = box8434_14_gram23_run0 :=
  box8434_14_gram23_run0_eq

private def box8434_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram23_run0 0 0 1 8 (161886910143489) false).map Grid.toRows)
private def box8434_14_gram23_left : Option (Grid 12) := box8434_14_gram23_leftRows.map Grid.ofRows
private theorem box8434_14_gram23_left_eq : splitChild? row8434Orientation.signs box8434_14_gram23_run0 0 0 1 8 (161886910143489) false = box8434_14_gram23_left := by decide +kernel

private def box8434_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram23_run0 0 0 1 8 (161886910143489) true).map Grid.toRows)
private def box8434_14_gram23_right : Option (Grid 12) := box8434_14_gram23_rightRows.map Grid.ofRows
private theorem box8434_14_gram23_right_eq : splitChild? row8434Orientation.signs box8434_14_gram23_run0 0 0 1 8 (161886910143489) true = box8434_14_gram23_right := by decide +kernel

private def box8434_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram23_left.bind (run row8434Orientation.signs 11 0x659151b9b971b187b174b043769161a8b487a8418741))).map Grid.toRows)
private def box8434_14_gram24_run0 : Option (Grid 12) := box8434_14_gram24_run0Rows.map Grid.ofRows
private theorem box8434_14_gram24_run0_eq : (box8434_14_gram23_left.bind (run row8434Orientation.signs 11 0x659151b9b971b187b174b043769161a8b487a8418741)) = box8434_14_gram24_run0 := by decide +kernel

private theorem box8434_14_gram24_run : box8434_14_gram23_left.bind (run row8434Orientation.signs 11 0x659151b9b971b187b174b043769161a8b487a8418741) = box8434_14_gram24_run0 :=
  box8434_14_gram24_run0_eq

private def box8434_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram24_run0 0 0 1 7 (39240826294147) false).map Grid.toRows)
private def box8434_14_gram24_left : Option (Grid 12) := box8434_14_gram24_leftRows.map Grid.ofRows
private theorem box8434_14_gram24_left_eq : splitChild? row8434Orientation.signs box8434_14_gram24_run0 0 0 1 7 (39240826294147) false = box8434_14_gram24_left := by decide +kernel

private def box8434_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram24_run0 0 0 1 7 (39240826294147) true).map Grid.toRows)
private def box8434_14_gram24_right : Option (Grid 12) := box8434_14_gram24_rightRows.map Grid.ofRows
private theorem box8434_14_gram24_right_eq : splitChild? row8434Orientation.signs box8434_14_gram24_run0 0 0 1 7 (39240826294147) true = box8434_14_gram24_right := by decide +kernel

private def box8434_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram24_left.bind (run row8434Orientation.signs 16 0xb0a5ba745062605250a1ba916591b471b071607151b9b187a074407187417031))).map Grid.toRows)
private def box8434_14_gram25_run0 : Option (Grid 12) := box8434_14_gram25_run0Rows.map Grid.ofRows
private theorem box8434_14_gram25_run0_eq : (box8434_14_gram24_left.bind (run row8434Orientation.signs 16 0xb0a5ba745062605250a1ba916591b471b071607151b9b187a074407187417031)) = box8434_14_gram25_run0 := by decide +kernel

private theorem box8434_14_gram25_run : box8434_14_gram24_left.bind (run row8434Orientation.signs 16 0xb0a5ba745062605250a1ba916591b471b071607151b9b187a074407187417031) = box8434_14_gram25_run0 :=
  box8434_14_gram25_run0_eq

def box8434_14_gram25 : Tree 12 := .close 16 0xb0a5ba745062605250a1ba916591b471b071607151b9b187a074407187417031
private theorem box8434_14_gram25_checked : box8434_14_gram25.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box8434_14_gram25_run (by decide +kernel)

private def box8434_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram24_right.bind (run row8434Orientation.signs 13 0x80b7b0a5a074506250a1ba91b071a07180716071407187417031))).map Grid.toRows)
private def box8434_14_gram26_run0 : Option (Grid 12) := box8434_14_gram26_run0Rows.map Grid.ofRows
private theorem box8434_14_gram26_run0_eq : (box8434_14_gram24_right.bind (run row8434Orientation.signs 13 0x80b7b0a5a074506250a1ba91b071a07180716071407187417031)) = box8434_14_gram26_run0 := by decide +kernel

private theorem box8434_14_gram26_run : box8434_14_gram24_right.bind (run row8434Orientation.signs 13 0x80b7b0a5a074506250a1ba91b071a07180716071407187417031) = box8434_14_gram26_run0 :=
  box8434_14_gram26_run0_eq

def box8434_14_gram26 : Tree 12 := .close 13 0x80b7b0a5a074506250a1ba91b071a07180716071407187417031
private theorem box8434_14_gram26_checked : box8434_14_gram26.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram24_right = true :=
  Tree.checkToFrom_close_eq box8434_14_gram26_run (by decide +kernel)

def box8434_14_gram24 : Tree 12 := .split 11 0x659151b9b971b187b174b043769161a8b487a8418741 1 7 (39240826294147) box8434_14_gram25 box8434_14_gram26
private theorem box8434_14_gram24_checked : box8434_14_gram24.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram23_left = true :=
  Tree.checkToFrom_split_eq box8434_14_gram24_run box8434_14_gram24_left_eq box8434_14_gram24_right_eq box8434_14_gram25_checked box8434_14_gram26_checked

private def box8434_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram23_right.bind (run row8434Orientation.signs 7 0xb174b043769161a8b487a8418741))).map Grid.toRows)
private def box8434_14_gram27_run0 : Option (Grid 12) := box8434_14_gram27_run0Rows.map Grid.ofRows
private theorem box8434_14_gram27_run0_eq : (box8434_14_gram23_right.bind (run row8434Orientation.signs 7 0xb174b043769161a8b487a8418741)) = box8434_14_gram27_run0 := by decide +kernel

private theorem box8434_14_gram27_run : box8434_14_gram23_right.bind (run row8434Orientation.signs 7 0xb174b043769161a8b487a8418741) = box8434_14_gram27_run0 :=
  box8434_14_gram27_run0_eq

private def box8434_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram27_run0 0 0 1 7 (39240826294147) false).map Grid.toRows)
private def box8434_14_gram27_left : Option (Grid 12) := box8434_14_gram27_leftRows.map Grid.ofRows
private theorem box8434_14_gram27_left_eq : splitChild? row8434Orientation.signs box8434_14_gram27_run0 0 0 1 7 (39240826294147) false = box8434_14_gram27_left := by decide +kernel

private def box8434_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram27_run0 0 0 1 7 (39240826294147) true).map Grid.toRows)
private def box8434_14_gram27_right : Option (Grid 12) := box8434_14_gram27_rightRows.map Grid.ofRows
private theorem box8434_14_gram27_right_eq : splitChild? row8434Orientation.signs box8434_14_gram27_run0 0 0 1 7 (39240826294147) true = box8434_14_gram27_right := by decide +kernel

private def box8434_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram27_left.bind (run row8434Orientation.signs 2 0x74b88741))).map Grid.toRows)
private def box8434_14_gram28_run0 : Option (Grid 12) := box8434_14_gram28_run0Rows.map Grid.ofRows
private theorem box8434_14_gram28_run0_eq : (box8434_14_gram27_left.bind (run row8434Orientation.signs 2 0x74b88741)) = box8434_14_gram28_run0 := by decide +kernel

private theorem box8434_14_gram28_run : box8434_14_gram27_left.bind (run row8434Orientation.signs 2 0x74b88741) = box8434_14_gram28_run0 :=
  box8434_14_gram28_run0_eq

def box8434_14_gram28 : Tree 12 := .close 2 0x74b88741
private theorem box8434_14_gram28_checked : box8434_14_gram28.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box8434_14_gram28_run (by decide +kernel)

private def box8434_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram27_right.bind (run row8434Orientation.signs 21 0x605250a16591607151a051b950b961a8b187b087a1749174b074a0745062907180716071407187417031))).map Grid.toRows)
private def box8434_14_gram29_run0 : Option (Grid 12) := box8434_14_gram29_run0Rows.map Grid.ofRows
private theorem box8434_14_gram29_run0_eq : (box8434_14_gram27_right.bind (run row8434Orientation.signs 21 0x605250a16591607151a051b950b961a8b187b087a1749174b074a0745062907180716071407187417031)) = box8434_14_gram29_run0 := by decide +kernel

private theorem box8434_14_gram29_run : box8434_14_gram27_right.bind (run row8434Orientation.signs 21 0x605250a16591607151a051b950b961a8b187b087a1749174b074a0745062907180716071407187417031) = box8434_14_gram29_run0 :=
  box8434_14_gram29_run0_eq

def box8434_14_gram29 : Tree 12 := .close 21 0x605250a16591607151a051b950b961a8b187b087a1749174b074a0745062907180716071407187417031
private theorem box8434_14_gram29_checked : box8434_14_gram29.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box8434_14_gram29_run (by decide +kernel)

def box8434_14_gram27 : Tree 12 := .split 7 0xb174b043769161a8b487a8418741 1 7 (39240826294147) box8434_14_gram28 box8434_14_gram29
private theorem box8434_14_gram27_checked : box8434_14_gram27.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box8434_14_gram27_run box8434_14_gram27_left_eq box8434_14_gram27_right_eq box8434_14_gram28_checked box8434_14_gram29_checked

def box8434_14_gram23 : Tree 12 := .split 5 0x91a4a174b07343717031 1 8 (161886910143489) box8434_14_gram24 box8434_14_gram27
private theorem box8434_14_gram23_checked : box8434_14_gram23.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box8434_14_gram23_run box8434_14_gram23_left_eq box8434_14_gram23_right_eq box8434_14_gram24_checked box8434_14_gram27_checked

private def box8434_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram22_right.bind (run row8434Orientation.signs 12 0x769161a8a84191a4a174a07490745074b073a07140717031))).map Grid.toRows)
private def box8434_14_gram30_run0 : Option (Grid 12) := box8434_14_gram30_run0Rows.map Grid.ofRows
private theorem box8434_14_gram30_run0_eq : (box8434_14_gram22_right.bind (run row8434Orientation.signs 12 0x769161a8a84191a4a174a07490745074b073a07140717031)) = box8434_14_gram30_run0 := by decide +kernel

private theorem box8434_14_gram30_run : box8434_14_gram22_right.bind (run row8434Orientation.signs 12 0x769161a8a84191a4a174a07490745074b073a07140717031) = box8434_14_gram30_run0 :=
  box8434_14_gram30_run0_eq

private def box8434_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram30_run0 0 0 1 8 (161886910143489) false).map Grid.toRows)
private def box8434_14_gram30_left : Option (Grid 12) := box8434_14_gram30_leftRows.map Grid.ofRows
private theorem box8434_14_gram30_left_eq : splitChild? row8434Orientation.signs box8434_14_gram30_run0 0 0 1 8 (161886910143489) false = box8434_14_gram30_left := by decide +kernel

private def box8434_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram30_run0 0 0 1 8 (161886910143489) true).map Grid.toRows)
private def box8434_14_gram30_right : Option (Grid 12) := box8434_14_gram30_rightRows.map Grid.ofRows
private theorem box8434_14_gram30_right_eq : splitChild? row8434Orientation.signs box8434_14_gram30_run0 0 0 1 8 (161886910143489) true = box8434_14_gram30_right := by decide +kernel

private def box8434_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram30_left.bind (run row8434Orientation.signs 16 0x70b880b7b0955062659151a0b0a5b074b0435062607161a8b4878071a8418741))).map Grid.toRows)
private def box8434_14_gram31_run0 : Option (Grid 12) := box8434_14_gram31_run0Rows.map Grid.ofRows
private theorem box8434_14_gram31_run0_eq : (box8434_14_gram30_left.bind (run row8434Orientation.signs 16 0x70b880b7b0955062659151a0b0a5b074b0435062607161a8b4878071a8418741)) = box8434_14_gram31_run0 := by decide +kernel

private theorem box8434_14_gram31_run : box8434_14_gram30_left.bind (run row8434Orientation.signs 16 0x70b880b7b0955062659151a0b0a5b074b0435062607161a8b4878071a8418741) = box8434_14_gram31_run0 :=
  box8434_14_gram31_run0_eq

def box8434_14_gram31 : Tree 12 := .close 16 0x70b880b7b0955062659151a0b0a5b074b0435062607161a8b4878071a8418741
private theorem box8434_14_gram31_checked : box8434_14_gram31.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box8434_14_gram31_run (by decide +kernel)

private def box8434_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram30_right.bind (run row8434Orientation.signs 5 0x769161a8b487a8418741))).map Grid.toRows)
private def box8434_14_gram32_run0 : Option (Grid 12) := box8434_14_gram32_run0Rows.map Grid.ofRows
private theorem box8434_14_gram32_run0_eq : (box8434_14_gram30_right.bind (run row8434Orientation.signs 5 0x769161a8b487a8418741)) = box8434_14_gram32_run0 := by decide +kernel

private theorem box8434_14_gram32_run : box8434_14_gram30_right.bind (run row8434Orientation.signs 5 0x769161a8b487a8418741) = box8434_14_gram32_run0 :=
  box8434_14_gram32_run0_eq

private def box8434_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram32_run0 0 0 1 7 (60165754365021) false).map Grid.toRows)
private def box8434_14_gram32_left : Option (Grid 12) := box8434_14_gram32_leftRows.map Grid.ofRows
private theorem box8434_14_gram32_left_eq : splitChild? row8434Orientation.signs box8434_14_gram32_run0 0 0 1 7 (60165754365021) false = box8434_14_gram32_left := by decide +kernel

private def box8434_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram32_run0 0 0 1 7 (60165754365021) true).map Grid.toRows)
private def box8434_14_gram32_right : Option (Grid 12) := box8434_14_gram32_rightRows.map Grid.ofRows
private theorem box8434_14_gram32_right_eq : splitChild? row8434Orientation.signs box8434_14_gram32_run0 0 0 1 7 (60165754365021) true = box8434_14_gram32_right := by decide +kernel

private def box8434_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram32_left.bind (run row8434Orientation.signs 15 0x6052659151a050b9b087b074a074b0435062437180716071407187417031))).map Grid.toRows)
private def box8434_14_gram33_run0 : Option (Grid 12) := box8434_14_gram33_run0Rows.map Grid.ofRows
private theorem box8434_14_gram33_run0_eq : (box8434_14_gram32_left.bind (run row8434Orientation.signs 15 0x6052659151a050b9b087b074a074b0435062437180716071407187417031)) = box8434_14_gram33_run0 := by decide +kernel

private theorem box8434_14_gram33_run : box8434_14_gram32_left.bind (run row8434Orientation.signs 15 0x6052659151a050b9b087b074a074b0435062437180716071407187417031) = box8434_14_gram33_run0 :=
  box8434_14_gram33_run0_eq

def box8434_14_gram33 : Tree 12 := .close 15 0x6052659151a050b9b087b074a074b0435062437180716071407187417031
private theorem box8434_14_gram33_checked : box8434_14_gram33.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box8434_14_gram33_run (by decide +kernel)

private def box8434_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram32_right.bind (run row8434Orientation.signs 13 0x605250a16591607151a061a891a4a174a0745062607140717031))).map Grid.toRows)
private def box8434_14_gram34_run0 : Option (Grid 12) := box8434_14_gram34_run0Rows.map Grid.ofRows
private theorem box8434_14_gram34_run0_eq : (box8434_14_gram32_right.bind (run row8434Orientation.signs 13 0x605250a16591607151a061a891a4a174a0745062607140717031)) = box8434_14_gram34_run0 := by decide +kernel

private theorem box8434_14_gram34_run : box8434_14_gram32_right.bind (run row8434Orientation.signs 13 0x605250a16591607151a061a891a4a174a0745062607140717031) = box8434_14_gram34_run0 :=
  box8434_14_gram34_run0_eq

def box8434_14_gram34 : Tree 12 := .close 13 0x605250a16591607151a061a891a4a174a0745062607140717031
private theorem box8434_14_gram34_checked : box8434_14_gram34.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box8434_14_gram34_run (by decide +kernel)

def box8434_14_gram32 : Tree 12 := .split 5 0x769161a8b487a8418741 1 7 (60165754365021) box8434_14_gram33 box8434_14_gram34
private theorem box8434_14_gram32_checked : box8434_14_gram32.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box8434_14_gram32_run box8434_14_gram32_left_eq box8434_14_gram32_right_eq box8434_14_gram33_checked box8434_14_gram34_checked

def box8434_14_gram30 : Tree 12 := .split 12 0x769161a8a84191a4a174a07490745074b073a07140717031 1 8 (161886910143489) box8434_14_gram31 box8434_14_gram32
private theorem box8434_14_gram30_checked : box8434_14_gram30.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box8434_14_gram30_run box8434_14_gram30_left_eq box8434_14_gram30_right_eq box8434_14_gram31_checked box8434_14_gram32_checked

def box8434_14_gram22 : Tree 12 := .split 1 0x6184 1 7 (49703290329584) box8434_14_gram23 box8434_14_gram30
private theorem box8434_14_gram22_checked : box8434_14_gram22.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box8434_14_gram22_run box8434_14_gram22_left_eq box8434_14_gram22_right_eq box8434_14_gram23_checked box8434_14_gram30_checked

private def box8434_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram21_right.bind (run row8434Orientation.signs 1 0x6184))).map Grid.toRows)
private def box8434_14_gram35_run0 : Option (Grid 12) := box8434_14_gram35_run0Rows.map Grid.ofRows
private theorem box8434_14_gram35_run0_eq : (box8434_14_gram21_right.bind (run row8434Orientation.signs 1 0x6184)) = box8434_14_gram35_run0 := by decide +kernel

private theorem box8434_14_gram35_run : box8434_14_gram21_right.bind (run row8434Orientation.signs 1 0x6184) = box8434_14_gram35_run0 :=
  box8434_14_gram35_run0_eq

private def box8434_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram35_run0 0 0 1 7 (49703290329584) false).map Grid.toRows)
private def box8434_14_gram35_left : Option (Grid 12) := box8434_14_gram35_leftRows.map Grid.ofRows
private theorem box8434_14_gram35_left_eq : splitChild? row8434Orientation.signs box8434_14_gram35_run0 0 0 1 7 (49703290329584) false = box8434_14_gram35_left := by decide +kernel

private def box8434_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram35_run0 0 0 1 7 (49703290329584) true).map Grid.toRows)
private def box8434_14_gram35_right : Option (Grid 12) := box8434_14_gram35_rightRows.map Grid.ofRows
private theorem box8434_14_gram35_right_eq : splitChild? row8434Orientation.signs box8434_14_gram35_run0 0 0 1 7 (49703290329584) true = box8434_14_gram35_right := by decide +kernel

private def box8434_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram35_left.bind (run row8434Orientation.signs 4 0xb184b174b4878741))).map Grid.toRows)
private def box8434_14_gram36_run0 : Option (Grid 12) := box8434_14_gram36_run0Rows.map Grid.ofRows
private theorem box8434_14_gram36_run0_eq : (box8434_14_gram35_left.bind (run row8434Orientation.signs 4 0xb184b174b4878741)) = box8434_14_gram36_run0 := by decide +kernel

private theorem box8434_14_gram36_run : box8434_14_gram35_left.bind (run row8434Orientation.signs 4 0xb184b174b4878741) = box8434_14_gram36_run0 :=
  box8434_14_gram36_run0_eq

private def box8434_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram36_run0 0 0 1 8 (193515251209500) false).map Grid.toRows)
private def box8434_14_gram36_left : Option (Grid 12) := box8434_14_gram36_leftRows.map Grid.ofRows
private theorem box8434_14_gram36_left_eq : splitChild? row8434Orientation.signs box8434_14_gram36_run0 0 0 1 8 (193515251209500) false = box8434_14_gram36_left := by decide +kernel

private def box8434_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram36_run0 0 0 1 8 (193515251209500) true).map Grid.toRows)
private def box8434_14_gram36_right : Option (Grid 12) := box8434_14_gram36_rightRows.map Grid.ofRows
private theorem box8434_14_gram36_right_eq : splitChild? row8434Orientation.signs box8434_14_gram36_run0 0 0 1 8 (193515251209500) true = box8434_14_gram36_right := by decide +kernel

private def box8434_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram36_left.bind (run row8434Orientation.signs 4 0xb184b471b1878741))).map Grid.toRows)
private def box8434_14_gram37_run0 : Option (Grid 12) := box8434_14_gram37_run0Rows.map Grid.ofRows
private theorem box8434_14_gram37_run0_eq : (box8434_14_gram36_left.bind (run row8434Orientation.signs 4 0xb184b471b1878741)) = box8434_14_gram37_run0 := by decide +kernel

private theorem box8434_14_gram37_run : box8434_14_gram36_left.bind (run row8434Orientation.signs 4 0xb184b471b1878741) = box8434_14_gram37_run0 :=
  box8434_14_gram37_run0_eq

def box8434_14_gram37 : Tree 12 := .close 4 0xb184b471b1878741
private theorem box8434_14_gram37_checked : box8434_14_gram37.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box8434_14_gram37_run (by decide +kernel)

private def box8434_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram36_right.bind (run row8434Orientation.signs 2 0x74b88741))).map Grid.toRows)
private def box8434_14_gram38_run0 : Option (Grid 12) := box8434_14_gram38_run0Rows.map Grid.ofRows
private theorem box8434_14_gram38_run0_eq : (box8434_14_gram36_right.bind (run row8434Orientation.signs 2 0x74b88741)) = box8434_14_gram38_run0 := by decide +kernel

private theorem box8434_14_gram38_run : box8434_14_gram36_right.bind (run row8434Orientation.signs 2 0x74b88741) = box8434_14_gram38_run0 :=
  box8434_14_gram38_run0_eq

def box8434_14_gram38 : Tree 12 := .close 2 0x74b88741
private theorem box8434_14_gram38_checked : box8434_14_gram38.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box8434_14_gram38_run (by decide +kernel)

def box8434_14_gram36 : Tree 12 := .split 4 0xb184b174b4878741 1 8 (193515251209500) box8434_14_gram37 box8434_14_gram38
private theorem box8434_14_gram36_checked : box8434_14_gram36.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram35_left = true :=
  Tree.checkToFrom_split_eq box8434_14_gram36_run box8434_14_gram36_left_eq box8434_14_gram36_right_eq box8434_14_gram37_checked box8434_14_gram38_checked

private def box8434_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram35_right.bind (run row8434Orientation.signs 22 0x6174769161747691617461a876919071a84161a8b487648791a4a174a0749074b0734371a071407187417031))).map Grid.toRows)
private def box8434_14_gram39_run0 : Option (Grid 12) := box8434_14_gram39_run0Rows.map Grid.ofRows
private theorem box8434_14_gram39_run0_eq : (box8434_14_gram35_right.bind (run row8434Orientation.signs 22 0x6174769161747691617461a876919071a84161a8b487648791a4a174a0749074b0734371a071407187417031)) = box8434_14_gram39_run0 := by decide +kernel

private theorem box8434_14_gram39_run : box8434_14_gram35_right.bind (run row8434Orientation.signs 22 0x6174769161747691617461a876919071a84161a8b487648791a4a174a0749074b0734371a071407187417031) = box8434_14_gram39_run0 :=
  box8434_14_gram39_run0_eq

private def box8434_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram39_run0 0 0 1 8 (193515251209500) false).map Grid.toRows)
private def box8434_14_gram39_left : Option (Grid 12) := box8434_14_gram39_leftRows.map Grid.ofRows
private theorem box8434_14_gram39_left_eq : splitChild? row8434Orientation.signs box8434_14_gram39_run0 0 0 1 8 (193515251209500) false = box8434_14_gram39_left := by decide +kernel

private def box8434_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram39_run0 0 0 1 8 (193515251209500) true).map Grid.toRows)
private def box8434_14_gram39_right : Option (Grid 12) := box8434_14_gram39_rightRows.map Grid.ofRows
private theorem box8434_14_gram39_right_eq : splitChild? row8434Orientation.signs box8434_14_gram39_run0 0 0 1 8 (193515251209500) true = box8434_14_gram39_right := by decide +kernel

private def box8434_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram39_left.bind (run row8434Orientation.signs 5 0xb04361a8b487a8418741))).map Grid.toRows)
private def box8434_14_gram40_run0 : Option (Grid 12) := box8434_14_gram40_run0Rows.map Grid.ofRows
private theorem box8434_14_gram40_run0_eq : (box8434_14_gram39_left.bind (run row8434Orientation.signs 5 0xb04361a8b487a8418741)) = box8434_14_gram40_run0 := by decide +kernel

private theorem box8434_14_gram40_run : box8434_14_gram39_left.bind (run row8434Orientation.signs 5 0xb04361a8b487a8418741) = box8434_14_gram40_run0 :=
  box8434_14_gram40_run0_eq

private def box8434_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram40_run0 0 0 1 7 (60165754365021) false).map Grid.toRows)
private def box8434_14_gram40_left : Option (Grid 12) := box8434_14_gram40_leftRows.map Grid.ofRows
private theorem box8434_14_gram40_left_eq : splitChild? row8434Orientation.signs box8434_14_gram40_run0 0 0 1 7 (60165754365021) false = box8434_14_gram40_left := by decide +kernel

private def box8434_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram40_run0 0 0 1 7 (60165754365021) true).map Grid.toRows)
private def box8434_14_gram40_right : Option (Grid 12) := box8434_14_gram40_rightRows.map Grid.ofRows
private theorem box8434_14_gram40_right_eq : splitChild? row8434Orientation.signs box8434_14_gram40_run0 0 0 1 7 (60165754365021) true = box8434_14_gram40_right := by decide +kernel

private def box8434_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram40_left.bind (run row8434Orientation.signs 26 0xb095506260526591b971b0719071607151a051b950b9b187b08791a4b174a1746174b074a0749074506280716071407187417031))).map Grid.toRows)
private def box8434_14_gram41_run0 : Option (Grid 12) := box8434_14_gram41_run0Rows.map Grid.ofRows
private theorem box8434_14_gram41_run0_eq : (box8434_14_gram40_left.bind (run row8434Orientation.signs 26 0xb095506260526591b971b0719071607151a051b950b9b187b08791a4b174a1746174b074a0749074506280716071407187417031)) = box8434_14_gram41_run0 := by decide +kernel

private theorem box8434_14_gram41_run : box8434_14_gram40_left.bind (run row8434Orientation.signs 26 0xb095506260526591b971b0719071607151a051b950b9b187b08791a4b174a1746174b074a0749074506280716071407187417031) = box8434_14_gram41_run0 :=
  box8434_14_gram41_run0_eq

def box8434_14_gram41 : Tree 12 := .close 26 0xb095506260526591b971b0719071607151a051b950b9b187b08791a4b174a1746174b074a0749074506280716071407187417031
private theorem box8434_14_gram41_checked : box8434_14_gram41.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box8434_14_gram41_run (by decide +kernel)

private def box8434_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram40_right.bind (run row8434Orientation.signs 15 0xb09550626591607151a050b9b087a174b074a07490718071407187417031))).map Grid.toRows)
private def box8434_14_gram42_run0 : Option (Grid 12) := box8434_14_gram42_run0Rows.map Grid.ofRows
private theorem box8434_14_gram42_run0_eq : (box8434_14_gram40_right.bind (run row8434Orientation.signs 15 0xb09550626591607151a050b9b087a174b074a07490718071407187417031)) = box8434_14_gram42_run0 := by decide +kernel

private theorem box8434_14_gram42_run : box8434_14_gram40_right.bind (run row8434Orientation.signs 15 0xb09550626591607151a050b9b087a174b074a07490718071407187417031) = box8434_14_gram42_run0 :=
  box8434_14_gram42_run0_eq

def box8434_14_gram42 : Tree 12 := .close 15 0xb09550626591607151a050b9b087a174b074a07490718071407187417031
private theorem box8434_14_gram42_checked : box8434_14_gram42.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram40_right = true :=
  Tree.checkToFrom_close_eq box8434_14_gram42_run (by decide +kernel)

def box8434_14_gram40 : Tree 12 := .split 5 0xb04361a8b487a8418741 1 7 (60165754365021) box8434_14_gram41 box8434_14_gram42
private theorem box8434_14_gram40_checked : box8434_14_gram40.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram39_left = true :=
  Tree.checkToFrom_split_eq box8434_14_gram40_run box8434_14_gram40_left_eq box8434_14_gram40_right_eq box8434_14_gram41_checked box8434_14_gram42_checked

private def box8434_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram39_right.bind (run row8434Orientation.signs 32 0xb184b174b480b47080b7b087b09587b450626591807151a0b48050b9b087b09587b461746074506276916591807151b950b9b487b08787b4b1846174b0746074b0437691b07161a8b4876487b1848071a8418741))).map Grid.toRows)
private def box8434_14_gram43_run0 : Option (Grid 12) := box8434_14_gram43_run0Rows.map Grid.ofRows
private theorem box8434_14_gram43_run0_eq : (box8434_14_gram39_right.bind (run row8434Orientation.signs 32 0xb184b174b480b47080b7b087b09587b450626591807151a0b48050b9b087b09587b461746074506276916591807151b950b9b487b08787b4b1846174b0746074b0437691b07161a8b4876487b1848071a8418741)) = box8434_14_gram43_run0 := by decide +kernel

private def box8434_14_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram43_run0.bind (run row8434Orientation.signs 10 0xb184b174b480b47080b7b087b09587b450626591))).map Grid.toRows)
private def box8434_14_gram43_run32 : Option (Grid 12) := box8434_14_gram43_run32Rows.map Grid.ofRows
private theorem box8434_14_gram43_run32_eq : (box8434_14_gram43_run0.bind (run row8434Orientation.signs 10 0xb184b174b480b47080b7b087b09587b450626591)) = box8434_14_gram43_run32 := by decide +kernel

private theorem box8434_14_gram43_run : box8434_14_gram39_right.bind (run row8434Orientation.signs 42 0xb184b174b480b47080b7b087b09587b450626591807151a0b48050b9b087b09587b461746074506276916591807151b950b9b487b08787b4b1846174b0746074b0437691b07161a8b4876487b1848071a8418741) = box8434_14_gram43_run32 :=
  run_from_eq row8434Orientation.signs 32 10 0xb184b174b480b47080b7b087b09587b450626591807151a0b48050b9b087b09587b461746074506276916591807151b950b9b487b08787b4b1846174b0746074b0437691b07161a8b4876487b1848071a8418741 box8434_14_gram43_run0_eq (box8434_14_gram43_run32_eq)

def box8434_14_gram43 : Tree 12 := .close 42 0xb184b174b480b47080b7b087b09587b450626591807151a0b48050b9b087b09587b461746074506276916591807151b950b9b487b08787b4b1846174b0746074b0437691b07161a8b4876487b1848071a8418741
private theorem box8434_14_gram43_checked : box8434_14_gram43.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box8434_14_gram43_run (by decide +kernel)

def box8434_14_gram39 : Tree 12 := .split 22 0x6174769161747691617461a876919071a84161a8b487648791a4a174a0749074b0734371a071407187417031 1 8 (193515251209500) box8434_14_gram40 box8434_14_gram43
private theorem box8434_14_gram39_checked : box8434_14_gram39.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram35_right = true :=
  Tree.checkToFrom_split_eq box8434_14_gram39_run box8434_14_gram39_left_eq box8434_14_gram39_right_eq box8434_14_gram40_checked box8434_14_gram43_checked

def box8434_14_gram35 : Tree 12 := .split 1 0x6184 1 7 (49703290329584) box8434_14_gram36 box8434_14_gram39
private theorem box8434_14_gram35_checked : box8434_14_gram35.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box8434_14_gram35_run box8434_14_gram35_left_eq box8434_14_gram35_right_eq box8434_14_gram36_checked box8434_14_gram39_checked

def box8434_14_gram21 : Tree 12 := .split 10 0x51a490a4a174a074a041a1976487917440717031 1 8 (177701080676495) box8434_14_gram22 box8434_14_gram35
private theorem box8434_14_gram21_checked : box8434_14_gram21.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box8434_14_gram21_run box8434_14_gram21_left_eq box8434_14_gram21_right_eq box8434_14_gram22_checked box8434_14_gram35_checked

private def box8434_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram20_right.bind (run row8434Orientation.signs 21 0x7143437151b991a451a4a17471434371b073714343717143437190417031a19793a4b174917471434371))).map Grid.toRows)
private def box8434_14_gram44_run0 : Option (Grid 12) := box8434_14_gram44_run0Rows.map Grid.ofRows
private theorem box8434_14_gram44_run0_eq : (box8434_14_gram20_right.bind (run row8434Orientation.signs 21 0x7143437151b991a451a4a17471434371b073714343717143437190417031a19793a4b174917471434371)) = box8434_14_gram44_run0 := by decide +kernel

private theorem box8434_14_gram44_run : box8434_14_gram20_right.bind (run row8434Orientation.signs 21 0x7143437151b991a451a4a17471434371b073714343717143437190417031a19793a4b174917471434371) = box8434_14_gram44_run0 :=
  box8434_14_gram44_run0_eq

private def box8434_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram44_run0 0 0 1 8 (177701080676495) false).map Grid.toRows)
private def box8434_14_gram44_left : Option (Grid 12) := box8434_14_gram44_leftRows.map Grid.ofRows
private theorem box8434_14_gram44_left_eq : splitChild? row8434Orientation.signs box8434_14_gram44_run0 0 0 1 8 (177701080676495) false = box8434_14_gram44_left := by decide +kernel

private def box8434_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram44_run0 0 0 1 8 (177701080676495) true).map Grid.toRows)
private def box8434_14_gram44_right : Option (Grid 12) := box8434_14_gram44_rightRows.map Grid.ofRows
private theorem box8434_14_gram44_right_eq : splitChild? row8434Orientation.signs box8434_14_gram44_run0 0 0 1 8 (177701080676495) true = box8434_14_gram44_right := by decide +kernel

private def box8434_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram44_left.bind (run row8434Orientation.signs 10 0x53a9a397a0979374907450749071407170314031))).map Grid.toRows)
private def box8434_14_gram45_run0 : Option (Grid 12) := box8434_14_gram45_run0Rows.map Grid.ofRows
private theorem box8434_14_gram45_run0_eq : (box8434_14_gram44_left.bind (run row8434Orientation.signs 10 0x53a9a397a0979374907450749071407170314031)) = box8434_14_gram45_run0 := by decide +kernel

private theorem box8434_14_gram45_run : box8434_14_gram44_left.bind (run row8434Orientation.signs 10 0x53a9a397a0979374907450749071407170314031) = box8434_14_gram45_run0 :=
  box8434_14_gram45_run0_eq

private def box8434_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram45_run0 0 0 1 8 (161886910143489) false).map Grid.toRows)
private def box8434_14_gram45_left : Option (Grid 12) := box8434_14_gram45_leftRows.map Grid.ofRows
private theorem box8434_14_gram45_left_eq : splitChild? row8434Orientation.signs box8434_14_gram45_run0 0 0 1 8 (161886910143489) false = box8434_14_gram45_left := by decide +kernel

private def box8434_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram45_run0 0 0 1 8 (161886910143489) true).map Grid.toRows)
private def box8434_14_gram45_right : Option (Grid 12) := box8434_14_gram45_rightRows.map Grid.ofRows
private theorem box8434_14_gram45_right_eq : splitChild? row8434Orientation.signs box8434_14_gram45_run0 0 0 1 8 (161886910143489) true = box8434_14_gram45_right := by decide +kernel

private def box8434_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram45_left.bind (run row8434Orientation.signs 25 0x51305310537454a3506260526591519075405310507450626591607151a0759050627691659161a860a8a89498a180718741))).map Grid.toRows)
private def box8434_14_gram46_run0 : Option (Grid 12) := box8434_14_gram46_run0Rows.map Grid.ofRows
private theorem box8434_14_gram46_run0_eq : (box8434_14_gram45_left.bind (run row8434Orientation.signs 25 0x51305310537454a3506260526591519075405310507450626591607151a0759050627691659161a860a8a89498a180718741)) = box8434_14_gram46_run0 := by decide +kernel

private theorem box8434_14_gram46_run : box8434_14_gram45_left.bind (run row8434Orientation.signs 25 0x51305310537454a3506260526591519075405310507450626591607151a0759050627691659161a860a8a89498a180718741) = box8434_14_gram46_run0 :=
  box8434_14_gram46_run0_eq

def box8434_14_gram46 : Tree 12 := .close 25 0x51305310537454a3506260526591519075405310507450626591607151a0759050627691659161a860a8a89498a180718741
private theorem box8434_14_gram46_checked : box8434_14_gram46.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram45_left = true :=
  Tree.checkToFrom_close_eq box8434_14_gram46_run (by decide +kernel)

private def box8434_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram45_right.bind (run row8434Orientation.signs 6 0x7691659161a8a89498a18341))).map Grid.toRows)
private def box8434_14_gram47_run0 : Option (Grid 12) := box8434_14_gram47_run0Rows.map Grid.ofRows
private theorem box8434_14_gram47_run0_eq : (box8434_14_gram45_right.bind (run row8434Orientation.signs 6 0x7691659161a8a89498a18341)) = box8434_14_gram47_run0 := by decide +kernel

private theorem box8434_14_gram47_run : box8434_14_gram45_right.bind (run row8434Orientation.signs 6 0x7691659161a8a89498a18341) = box8434_14_gram47_run0 :=
  box8434_14_gram47_run0_eq

private def box8434_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram47_run0 0 0 1 7 (85195556557629) false).map Grid.toRows)
private def box8434_14_gram47_left : Option (Grid 12) := box8434_14_gram47_leftRows.map Grid.ofRows
private theorem box8434_14_gram47_left_eq : splitChild? row8434Orientation.signs box8434_14_gram47_run0 0 0 1 7 (85195556557629) false = box8434_14_gram47_left := by decide +kernel

private def box8434_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram47_run0 0 0 1 7 (85195556557629) true).map Grid.toRows)
private def box8434_14_gram47_right : Option (Grid 12) := box8434_14_gram47_rightRows.map Grid.ofRows
private theorem box8434_14_gram47_right_eq : splitChild? row8434Orientation.signs box8434_14_gram47_run0 0 0 1 7 (85195556557629) true = box8434_14_gram47_right := by decide +kernel

private def box8434_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram47_left.bind (run row8434Orientation.signs 32 0x705454a340535362506260526591607154a051a0754053b963a861a8a397b38791a451a4a894638498749374a174a074507450627691837143716071407187417031))).map Grid.toRows)
private def box8434_14_gram48_run0 : Option (Grid 12) := box8434_14_gram48_run0Rows.map Grid.ofRows
private theorem box8434_14_gram48_run0_eq : (box8434_14_gram47_left.bind (run row8434Orientation.signs 32 0x705454a340535362506260526591607154a051a0754053b963a861a8a397b38791a451a4a894638498749374a174a074507450627691837143716071407187417031)) = box8434_14_gram48_run0 := by decide +kernel

private def box8434_14_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram48_run0.bind (run row8434Orientation.signs 1 0x7054))).map Grid.toRows)
private def box8434_14_gram48_run32 : Option (Grid 12) := box8434_14_gram48_run32Rows.map Grid.ofRows
private theorem box8434_14_gram48_run32_eq : (box8434_14_gram48_run0.bind (run row8434Orientation.signs 1 0x7054)) = box8434_14_gram48_run32 := by decide +kernel

private theorem box8434_14_gram48_run : box8434_14_gram47_left.bind (run row8434Orientation.signs 33 0x705454a340535362506260526591607154a051a0754053b963a861a8a397b38791a451a4a894638498749374a174a074507450627691837143716071407187417031) = box8434_14_gram48_run32 :=
  run_from_eq row8434Orientation.signs 32 1 0x705454a340535362506260526591607154a051a0754053b963a861a8a397b38791a451a4a894638498749374a174a074507450627691837143716071407187417031 box8434_14_gram48_run0_eq (box8434_14_gram48_run32_eq)

def box8434_14_gram48 : Tree 12 := .close 33 0x705454a340535362506260526591607154a051a0754053b963a861a8a397b38791a451a4a894638498749374a174a074507450627691837143716071407187417031
private theorem box8434_14_gram48_checked : box8434_14_gram48.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram47_left = true :=
  Tree.checkToFrom_close_eq box8434_14_gram48_run (by decide +kernel)

private def box8434_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram47_right.bind (run row8434Orientation.signs 18 0x60526591609150919071703151a061a8a09751a4a1749174714350624371907160717031))).map Grid.toRows)
private def box8434_14_gram49_run0 : Option (Grid 12) := box8434_14_gram49_run0Rows.map Grid.ofRows
private theorem box8434_14_gram49_run0_eq : (box8434_14_gram47_right.bind (run row8434Orientation.signs 18 0x60526591609150919071703151a061a8a09751a4a1749174714350624371907160717031)) = box8434_14_gram49_run0 := by decide +kernel

private theorem box8434_14_gram49_run : box8434_14_gram47_right.bind (run row8434Orientation.signs 18 0x60526591609150919071703151a061a8a09751a4a1749174714350624371907160717031) = box8434_14_gram49_run0 :=
  box8434_14_gram49_run0_eq

def box8434_14_gram49 : Tree 12 := .close 18 0x60526591609150919071703151a061a8a09751a4a1749174714350624371907160717031
private theorem box8434_14_gram49_checked : box8434_14_gram49.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram47_right = true :=
  Tree.checkToFrom_close_eq box8434_14_gram49_run (by decide +kernel)

def box8434_14_gram47 : Tree 12 := .split 6 0x7691659161a8a89498a18341 1 7 (85195556557629) box8434_14_gram48 box8434_14_gram49
private theorem box8434_14_gram47_checked : box8434_14_gram47.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram45_right = true :=
  Tree.checkToFrom_split_eq box8434_14_gram47_run box8434_14_gram47_left_eq box8434_14_gram47_right_eq box8434_14_gram48_checked box8434_14_gram49_checked

def box8434_14_gram45 : Tree 12 := .split 10 0x53a9a397a0979374907450749071407170314031 1 8 (161886910143489) box8434_14_gram46 box8434_14_gram47
private theorem box8434_14_gram45_checked : box8434_14_gram45.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram44_left = true :=
  Tree.checkToFrom_split_eq box8434_14_gram45_run box8434_14_gram45_left_eq box8434_14_gram45_right_eq box8434_14_gram46_checked box8434_14_gram47_checked

private def box8434_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram44_right.bind (run row8434Orientation.signs 4 0xa397a09793749074))).map Grid.toRows)
private def box8434_14_gram50_run0 : Option (Grid 12) := box8434_14_gram50_run0Rows.map Grid.ofRows
private theorem box8434_14_gram50_run0_eq : (box8434_14_gram44_right.bind (run row8434Orientation.signs 4 0xa397a09793749074)) = box8434_14_gram50_run0 := by decide +kernel

private theorem box8434_14_gram50_run : box8434_14_gram44_right.bind (run row8434Orientation.signs 4 0xa397a09793749074) = box8434_14_gram50_run0 :=
  box8434_14_gram50_run0_eq

private def box8434_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram50_run0 0 0 1 8 (193515251209500) false).map Grid.toRows)
private def box8434_14_gram50_left : Option (Grid 12) := box8434_14_gram50_leftRows.map Grid.ofRows
private theorem box8434_14_gram50_left_eq : splitChild? row8434Orientation.signs box8434_14_gram50_run0 0 0 1 8 (193515251209500) false = box8434_14_gram50_left := by decide +kernel

private def box8434_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram50_run0 0 0 1 8 (193515251209500) true).map Grid.toRows)
private def box8434_14_gram50_right : Option (Grid 12) := box8434_14_gram50_rightRows.map Grid.ofRows
private theorem box8434_14_gram50_right_eq : splitChild? row8434Orientation.signs box8434_14_gram50_run0 0 0 1 8 (193515251209500) true = box8434_14_gram50_right := by decide +kernel

private def box8434_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram50_left.bind (run row8434Orientation.signs 2 0x98a18341))).map Grid.toRows)
private def box8434_14_gram51_run0 : Option (Grid 12) := box8434_14_gram51_run0Rows.map Grid.ofRows
private theorem box8434_14_gram51_run0_eq : (box8434_14_gram50_left.bind (run row8434Orientation.signs 2 0x98a18341)) = box8434_14_gram51_run0 := by decide +kernel

private theorem box8434_14_gram51_run : box8434_14_gram50_left.bind (run row8434Orientation.signs 2 0x98a18341) = box8434_14_gram51_run0 :=
  box8434_14_gram51_run0_eq

private def box8434_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram51_run0 0 0 1 7 (85195556557629) false).map Grid.toRows)
private def box8434_14_gram51_left : Option (Grid 12) := box8434_14_gram51_leftRows.map Grid.ofRows
private theorem box8434_14_gram51_left_eq : splitChild? row8434Orientation.signs box8434_14_gram51_run0 0 0 1 7 (85195556557629) false = box8434_14_gram51_left := by decide +kernel

private def box8434_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram51_run0 0 0 1 7 (85195556557629) true).map Grid.toRows)
private def box8434_14_gram51_right : Option (Grid 12) := box8434_14_gram51_rightRows.map Grid.ofRows
private theorem box8434_14_gram51_right_eq : splitChild? row8434Orientation.signs box8434_14_gram51_run0 0 0 1 7 (85195556557629) true = box8434_14_gram51_right := by decide +kernel

private def box8434_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram51_left.bind (run row8434Orientation.signs 21 0xb087b095b0745062659151a061a860a8b48791a451a4a8949874a174a074507490718071407187417031))).map Grid.toRows)
private def box8434_14_gram52_run0 : Option (Grid 12) := box8434_14_gram52_run0Rows.map Grid.ofRows
private theorem box8434_14_gram52_run0_eq : (box8434_14_gram51_left.bind (run row8434Orientation.signs 21 0xb087b095b0745062659151a061a860a8b48791a451a4a8949874a174a074507490718071407187417031)) = box8434_14_gram52_run0 := by decide +kernel

private theorem box8434_14_gram52_run : box8434_14_gram51_left.bind (run row8434Orientation.signs 21 0xb087b095b0745062659151a061a860a8b48791a451a4a8949874a174a074507490718071407187417031) = box8434_14_gram52_run0 :=
  box8434_14_gram52_run0_eq

def box8434_14_gram52 : Tree 12 := .close 21 0xb087b095b0745062659151a061a860a8b48791a451a4a8949874a174a074507490718071407187417031
private theorem box8434_14_gram52_checked : box8434_14_gram52.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram51_left = true :=
  Tree.checkToFrom_close_eq box8434_14_gram52_run (by decide +kernel)

private def box8434_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram51_right.bind (run row8434Orientation.signs 27 0x90b5b074b0435062659160914371907140717031403151a061a8a097b487a174917490745074a8437143837143719071407187417031))).map Grid.toRows)
private def box8434_14_gram53_run0 : Option (Grid 12) := box8434_14_gram53_run0Rows.map Grid.ofRows
private theorem box8434_14_gram53_run0_eq : (box8434_14_gram51_right.bind (run row8434Orientation.signs 27 0x90b5b074b0435062659160914371907140717031403151a061a8a097b487a174917490745074a8437143837143719071407187417031)) = box8434_14_gram53_run0 := by decide +kernel

private theorem box8434_14_gram53_run : box8434_14_gram51_right.bind (run row8434Orientation.signs 27 0x90b5b074b0435062659160914371907140717031403151a061a8a097b487a174917490745074a8437143837143719071407187417031) = box8434_14_gram53_run0 :=
  box8434_14_gram53_run0_eq

def box8434_14_gram53 : Tree 12 := .close 27 0x90b5b074b0435062659160914371907140717031403151a061a8a097b487a174917490745074a8437143837143719071407187417031
private theorem box8434_14_gram53_checked : box8434_14_gram53.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram51_right = true :=
  Tree.checkToFrom_close_eq box8434_14_gram53_run (by decide +kernel)

def box8434_14_gram51 : Tree 12 := .split 2 0x98a18341 1 7 (85195556557629) box8434_14_gram52 box8434_14_gram53
private theorem box8434_14_gram51_checked : box8434_14_gram51.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box8434_14_gram51_run box8434_14_gram51_left_eq box8434_14_gram51_right_eq box8434_14_gram52_checked box8434_14_gram53_checked

private def box8434_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram50_right.bind (run row8434Orientation.signs 1 0x8341))).map Grid.toRows)
private def box8434_14_gram54_run0 : Option (Grid 12) := box8434_14_gram54_run0Rows.map Grid.ofRows
private theorem box8434_14_gram54_run0_eq : (box8434_14_gram50_right.bind (run row8434Orientation.signs 1 0x8341)) = box8434_14_gram54_run0 := by decide +kernel

private theorem box8434_14_gram54_run : box8434_14_gram50_right.bind (run row8434Orientation.signs 1 0x8341) = box8434_14_gram54_run0 :=
  box8434_14_gram54_run0_eq

private def box8434_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram54_run0 0 0 1 7 (85195556557629) false).map Grid.toRows)
private def box8434_14_gram54_left : Option (Grid 12) := box8434_14_gram54_leftRows.map Grid.ofRows
private theorem box8434_14_gram54_left_eq : splitChild? row8434Orientation.signs box8434_14_gram54_run0 0 0 1 7 (85195556557629) false = box8434_14_gram54_left := by decide +kernel

private def box8434_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_14_gram54_run0 0 0 1 7 (85195556557629) true).map Grid.toRows)
private def box8434_14_gram54_right : Option (Grid 12) := box8434_14_gram54_rightRows.map Grid.ofRows
private theorem box8434_14_gram54_right_eq : splitChild? row8434Orientation.signs box8434_14_gram54_run0 0 0 1 7 (85195556557629) true = box8434_14_gram54_right := by decide +kernel

private def box8434_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram54_left.bind (run row8434Orientation.signs 32 0xb05454a35062659151a0b480b470534050b980b7b095607454a350627691659151a0534053b950b961a8b087b0746074b0437691a84161a8a397b487648791a451a49374a174a074437190718071407187417031))).map Grid.toRows)
private def box8434_14_gram55_run0 : Option (Grid 12) := box8434_14_gram55_run0Rows.map Grid.ofRows
private theorem box8434_14_gram55_run0_eq : (box8434_14_gram54_left.bind (run row8434Orientation.signs 32 0xb05454a35062659151a0b480b470534050b980b7b095607454a350627691659151a0534053b950b961a8b087b0746074b0437691a84161a8a397b487648791a451a49374a174a074437190718071407187417031)) = box8434_14_gram55_run0 := by decide +kernel

private def box8434_14_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram55_run0.bind (run row8434Orientation.signs 10 0xb05454a35062659151a0b480b470534050b980b7))).map Grid.toRows)
private def box8434_14_gram55_run32 : Option (Grid 12) := box8434_14_gram55_run32Rows.map Grid.ofRows
private theorem box8434_14_gram55_run32_eq : (box8434_14_gram55_run0.bind (run row8434Orientation.signs 10 0xb05454a35062659151a0b480b470534050b980b7)) = box8434_14_gram55_run32 := by decide +kernel

private theorem box8434_14_gram55_run : box8434_14_gram54_left.bind (run row8434Orientation.signs 42 0xb05454a35062659151a0b480b470534050b980b7b095607454a350627691659151a0534053b950b961a8b087b0746074b0437691a84161a8a397b487648791a451a49374a174a074437190718071407187417031) = box8434_14_gram55_run32 :=
  run_from_eq row8434Orientation.signs 32 10 0xb05454a35062659151a0b480b470534050b980b7b095607454a350627691659151a0534053b950b961a8b087b0746074b0437691a84161a8a397b487648791a451a49374a174a074437190718071407187417031 box8434_14_gram55_run0_eq (box8434_14_gram55_run32_eq)

def box8434_14_gram55 : Tree 12 := .close 42 0xb05454a35062659151a0b480b470534050b980b7b095607454a350627691659151a0534053b950b961a8b087b0746074b0437691a84161a8a397b487648791a451a49374a174a074437190718071407187417031
private theorem box8434_14_gram55_checked : box8434_14_gram55.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram54_left = true :=
  Tree.checkToFrom_close_eq box8434_14_gram55_run (by decide +kernel)

private def box8434_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram54_right.bind (run row8434Orientation.signs 32 0xb087b095b074b483b043506283a16591609143719071807187417031403151a061a8a397a097b487b3879374a17491749074a8437143837143719071407187417031))).map Grid.toRows)
private def box8434_14_gram56_run0 : Option (Grid 12) := box8434_14_gram56_run0Rows.map Grid.ofRows
private theorem box8434_14_gram56_run0_eq : (box8434_14_gram54_right.bind (run row8434Orientation.signs 32 0xb087b095b074b483b043506283a16591609143719071807187417031403151a061a8a397a097b487b3879374a17491749074a8437143837143719071407187417031)) = box8434_14_gram56_run0 := by decide +kernel

private def box8434_14_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_14_gram56_run0.bind (run row8434Orientation.signs 1 0xb087))).map Grid.toRows)
private def box8434_14_gram56_run32 : Option (Grid 12) := box8434_14_gram56_run32Rows.map Grid.ofRows
private theorem box8434_14_gram56_run32_eq : (box8434_14_gram56_run0.bind (run row8434Orientation.signs 1 0xb087)) = box8434_14_gram56_run32 := by decide +kernel

private theorem box8434_14_gram56_run : box8434_14_gram54_right.bind (run row8434Orientation.signs 33 0xb087b095b074b483b043506283a16591609143719071807187417031403151a061a8a397a097b487b3879374a17491749074a8437143837143719071407187417031) = box8434_14_gram56_run32 :=
  run_from_eq row8434Orientation.signs 32 1 0xb087b095b074b483b043506283a16591609143719071807187417031403151a061a8a397a097b487b3879374a17491749074a8437143837143719071407187417031 box8434_14_gram56_run0_eq (box8434_14_gram56_run32_eq)

def box8434_14_gram56 : Tree 12 := .close 33 0xb087b095b074b483b043506283a16591609143719071807187417031403151a061a8a397a097b487b3879374a17491749074a8437143837143719071407187417031
private theorem box8434_14_gram56_checked : box8434_14_gram56.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram54_right = true :=
  Tree.checkToFrom_close_eq box8434_14_gram56_run (by decide +kernel)

def box8434_14_gram54 : Tree 12 := .split 1 0x8341 1 7 (85195556557629) box8434_14_gram55 box8434_14_gram56
private theorem box8434_14_gram54_checked : box8434_14_gram54.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram50_right = true :=
  Tree.checkToFrom_split_eq box8434_14_gram54_run box8434_14_gram54_left_eq box8434_14_gram54_right_eq box8434_14_gram55_checked box8434_14_gram56_checked

def box8434_14_gram50 : Tree 12 := .split 4 0xa397a09793749074 1 8 (193515251209500) box8434_14_gram51 box8434_14_gram54
private theorem box8434_14_gram50_checked : box8434_14_gram50.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram44_right = true :=
  Tree.checkToFrom_split_eq box8434_14_gram50_run box8434_14_gram50_left_eq box8434_14_gram50_right_eq box8434_14_gram51_checked box8434_14_gram54_checked

def box8434_14_gram44 : Tree 12 := .split 21 0x7143437151b991a451a4a17471434371b073714343717143437190417031a19793a4b174917471434371 1 8 (177701080676495) box8434_14_gram45 box8434_14_gram50
private theorem box8434_14_gram44_checked : box8434_14_gram44.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram20_right = true :=
  Tree.checkToFrom_split_eq box8434_14_gram44_run box8434_14_gram44_left_eq box8434_14_gram44_right_eq box8434_14_gram45_checked box8434_14_gram50_checked

def box8434_14_gram20 : Tree 12 := .split 1 0xb184 1 7 (70628218400458) box8434_14_gram21 box8434_14_gram44
theorem box8434_14_gram20_checked : box8434_14_gram20.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box8434_14_gram20_run box8434_14_gram20_left_eq box8434_14_gram20_right_eq box8434_14_gram21_checked box8434_14_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

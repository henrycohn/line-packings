module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.Bounds

/-! # Gram checks for row 30328 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_0_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram180_right.bind (run row30328Orientation.signs 2 0x72a07230))).map Grid.toRows)
private def box30328_0_gram208_run0 : Option (Grid 12) := box30328_0_gram208_run0Rows.map Grid.ofRows
private theorem box30328_0_gram208_run0_eq : (box30328_0_gram180_right.bind (run row30328Orientation.signs 2 0x72a07230)) = box30328_0_gram208_run0 := by decide +kernel

private theorem box30328_0_gram208_run : box30328_0_gram180_right.bind (run row30328Orientation.signs 2 0x72a07230) = box30328_0_gram208_run0 :=
  box30328_0_gram208_run0_eq

private def box30328_0_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram208_run0 0 0 5 7 (-157600471973857) false).map Grid.toRows)
private def box30328_0_gram208_left : Option (Grid 12) := box30328_0_gram208_leftRows.map Grid.ofRows
private theorem box30328_0_gram208_left_eq : splitChild? row30328Orientation.signs box30328_0_gram208_run0 0 0 5 7 (-157600471973857) false = box30328_0_gram208_left := by decide +kernel

private def box30328_0_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram208_run0 0 0 5 7 (-157600471973857) true).map Grid.toRows)
private def box30328_0_gram208_right : Option (Grid 12) := box30328_0_gram208_rightRows.map Grid.ofRows
private theorem box30328_0_gram208_right_eq : splitChild? row30328Orientation.signs box30328_0_gram208_run0 0 0 5 7 (-157600471973857) true = box30328_0_gram208_right := by decide +kernel

private def box30328_0_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram208_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_0_gram209_run0 : Option (Grid 12) := box30328_0_gram209_run0Rows.map Grid.ofRows
private theorem box30328_0_gram209_run0_eq : (box30328_0_gram208_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_0_gram209_run0 := by decide +kernel

private theorem box30328_0_gram209_run : box30328_0_gram208_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_0_gram209_run0 :=
  box30328_0_gram209_run0_eq

def box30328_0_gram209 : Tree 12 := .close 1 0x7150
private theorem box30328_0_gram209_checked : box30328_0_gram209.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram208_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram209_run (by decide +kernel)

private def box30328_0_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram208_right.bind (run row30328Orientation.signs 14 0x72a6a0b5b0a5a67272a6a073a67272a6a0b5a67272a6b076ba75a672))).map Grid.toRows)
private def box30328_0_gram210_run0 : Option (Grid 12) := box30328_0_gram210_run0Rows.map Grid.ofRows
private theorem box30328_0_gram210_run0_eq : (box30328_0_gram208_right.bind (run row30328Orientation.signs 14 0x72a6a0b5b0a5a67272a6a073a67272a6a0b5a67272a6b076ba75a672)) = box30328_0_gram210_run0 := by decide +kernel

private theorem box30328_0_gram210_run : box30328_0_gram208_right.bind (run row30328Orientation.signs 14 0x72a6a0b5b0a5a67272a6a073a67272a6a0b5a67272a6b076ba75a672) = box30328_0_gram210_run0 :=
  box30328_0_gram210_run0_eq

private def box30328_0_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram210_run0 0 0 0 7 (180177260714721) false).map Grid.toRows)
private def box30328_0_gram210_left : Option (Grid 12) := box30328_0_gram210_leftRows.map Grid.ofRows
private theorem box30328_0_gram210_left_eq : splitChild? row30328Orientation.signs box30328_0_gram210_run0 0 0 0 7 (180177260714721) false = box30328_0_gram210_left := by decide +kernel

private def box30328_0_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram210_run0 0 0 0 7 (180177260714721) true).map Grid.toRows)
private def box30328_0_gram210_right : Option (Grid 12) := box30328_0_gram210_rightRows.map Grid.ofRows
private theorem box30328_0_gram210_right_eq : splitChild? row30328Orientation.signs box30328_0_gram210_run0 0 0 0 7 (180177260714721) true = box30328_0_gram210_right := by decide +kernel

private def box30328_0_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram210_left.bind (run row30328Orientation.signs 7 0xa270723032a7a073a37272a03270))).map Grid.toRows)
private def box30328_0_gram211_run0 : Option (Grid 12) := box30328_0_gram211_run0Rows.map Grid.ofRows
private theorem box30328_0_gram211_run0_eq : (box30328_0_gram210_left.bind (run row30328Orientation.signs 7 0xa270723032a7a073a37272a03270)) = box30328_0_gram211_run0 := by decide +kernel

private theorem box30328_0_gram211_run : box30328_0_gram210_left.bind (run row30328Orientation.signs 7 0xa270723032a7a073a37272a03270) = box30328_0_gram211_run0 :=
  box30328_0_gram211_run0_eq

def box30328_0_gram211 : Tree 12 := .close 7 0xa270723032a7a073a37272a03270
private theorem box30328_0_gram211_checked : box30328_0_gram211.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram210_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram211_run (by decide +kernel)

private def box30328_0_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram210_right.bind (run row30328Orientation.signs 4 0xa273327072507230))).map Grid.toRows)
private def box30328_0_gram212_run0 : Option (Grid 12) := box30328_0_gram212_run0Rows.map Grid.ofRows
private theorem box30328_0_gram212_run0_eq : (box30328_0_gram210_right.bind (run row30328Orientation.signs 4 0xa273327072507230)) = box30328_0_gram212_run0 := by decide +kernel

private theorem box30328_0_gram212_run : box30328_0_gram210_right.bind (run row30328Orientation.signs 4 0xa273327072507230) = box30328_0_gram212_run0 :=
  box30328_0_gram212_run0_eq

def box30328_0_gram212 : Tree 12 := .close 4 0xa273327072507230
private theorem box30328_0_gram212_checked : box30328_0_gram212.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram210_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram212_run (by decide +kernel)

def box30328_0_gram210 : Tree 12 := .split 14 0x72a6a0b5b0a5a67272a6a073a67272a6a0b5a67272a6b076ba75a672 0 7 (180177260714721) box30328_0_gram211 box30328_0_gram212
private theorem box30328_0_gram210_checked : box30328_0_gram210.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram208_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram210_run box30328_0_gram210_left_eq box30328_0_gram210_right_eq box30328_0_gram211_checked box30328_0_gram212_checked

def box30328_0_gram208 : Tree 12 := .split 2 0x72a07230 5 7 (-157600471973857) box30328_0_gram209 box30328_0_gram210
theorem box30328_0_gram208_checked : box30328_0_gram208.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram180_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram208_run box30328_0_gram208_left_eq box30328_0_gram208_right_eq box30328_0_gram209_checked box30328_0_gram210_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

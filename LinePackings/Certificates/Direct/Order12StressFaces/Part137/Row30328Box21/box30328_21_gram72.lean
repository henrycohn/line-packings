module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

/-! # Gram checks for row 30328 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_21_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram2_right.bind (run row30328Orientation.signs 9 0x75a6b2a6ba7565b775a6a6b765b765a7ba75))).map Grid.toRows)
private def box30328_21_gram72_run0 : Option (Grid 12) := box30328_21_gram72_run0Rows.map Grid.ofRows
private theorem box30328_21_gram72_run0_eq : (box30328_21_gram2_right.bind (run row30328Orientation.signs 9 0x75a6b2a6ba7565b775a6a6b765b765a7ba75)) = box30328_21_gram72_run0 := by decide +kernel

private theorem box30328_21_gram72_run : box30328_21_gram2_right.bind (run row30328Orientation.signs 9 0x75a6b2a6ba7565b775a6a6b765b765a7ba75) = box30328_21_gram72_run0 :=
  box30328_21_gram72_run0_eq

private def box30328_21_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram72_run0 0 0 0 5 (70675871172963) false).map Grid.toRows)
private def box30328_21_gram72_left : Option (Grid 12) := box30328_21_gram72_leftRows.map Grid.ofRows
private theorem box30328_21_gram72_left_eq : splitChild? row30328Orientation.signs box30328_21_gram72_run0 0 0 0 5 (70675871172963) false = box30328_21_gram72_left := by decide +kernel

private def box30328_21_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram72_run0 0 0 0 5 (70675871172963) true).map Grid.toRows)
private def box30328_21_gram72_right : Option (Grid 12) := box30328_21_gram72_rightRows.map Grid.ofRows
private theorem box30328_21_gram72_right_eq : splitChild? row30328Orientation.signs box30328_21_gram72_run0 0 0 0 5 (70675871172963) true = box30328_21_gram72_right := by decide +kernel

private def box30328_21_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram72_left.bind (run row30328Orientation.signs 6 0x605265706075605250212150))).map Grid.toRows)
private def box30328_21_gram73_run0 : Option (Grid 12) := box30328_21_gram73_run0Rows.map Grid.ofRows
private theorem box30328_21_gram73_run0_eq : (box30328_21_gram72_left.bind (run row30328Orientation.signs 6 0x605265706075605250212150)) = box30328_21_gram73_run0 := by decide +kernel

private theorem box30328_21_gram73_run : box30328_21_gram72_left.bind (run row30328Orientation.signs 6 0x605265706075605250212150) = box30328_21_gram73_run0 :=
  box30328_21_gram73_run0_eq

def box30328_21_gram73 : Tree 12 := .close 6 0x605265706075605250212150
private theorem box30328_21_gram73_checked : box30328_21_gram73.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram72_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram73_run (by decide +kernel)

private def box30328_21_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram72_right.bind (run row30328Orientation.signs 24 0x876565206075652060756520607565206075652060756520607565206075652060756520312032106075b05260522150))).map Grid.toRows)
private def box30328_21_gram74_run0 : Option (Grid 12) := box30328_21_gram74_run0Rows.map Grid.ofRows
private theorem box30328_21_gram74_run0_eq : (box30328_21_gram72_right.bind (run row30328Orientation.signs 24 0x876565206075652060756520607565206075652060756520607565206075652060756520312032106075b05260522150)) = box30328_21_gram74_run0 := by decide +kernel

private theorem box30328_21_gram74_run : box30328_21_gram72_right.bind (run row30328Orientation.signs 24 0x876565206075652060756520607565206075652060756520607565206075652060756520312032106075b05260522150) = box30328_21_gram74_run0 :=
  box30328_21_gram74_run0_eq

private def box30328_21_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram74_run0 0 0 0 7 (71295538421163) false).map Grid.toRows)
private def box30328_21_gram74_left : Option (Grid 12) := box30328_21_gram74_leftRows.map Grid.ofRows
private theorem box30328_21_gram74_left_eq : splitChild? row30328Orientation.signs box30328_21_gram74_run0 0 0 0 7 (71295538421163) false = box30328_21_gram74_left := by decide +kernel

private def box30328_21_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram74_run0 0 0 0 7 (71295538421163) true).map Grid.toRows)
private def box30328_21_gram74_right : Option (Grid 12) := box30328_21_gram74_rightRows.map Grid.ofRows
private theorem box30328_21_gram74_right_eq : splitChild? row30328Orientation.signs box30328_21_gram74_run0 0 0 0 7 (71295538421163) true = box30328_21_gram74_right := by decide +kernel

private def box30328_21_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram74_left.bind (run row30328Orientation.signs 2 0x65707560))).map Grid.toRows)
private def box30328_21_gram75_run0 : Option (Grid 12) := box30328_21_gram75_run0Rows.map Grid.ofRows
private theorem box30328_21_gram75_run0_eq : (box30328_21_gram74_left.bind (run row30328Orientation.signs 2 0x65707560)) = box30328_21_gram75_run0 := by decide +kernel

private theorem box30328_21_gram75_run : box30328_21_gram74_left.bind (run row30328Orientation.signs 2 0x65707560) = box30328_21_gram75_run0 :=
  box30328_21_gram75_run0_eq

def box30328_21_gram75 : Tree 12 := .close 2 0x65707560
private theorem box30328_21_gram75_checked : box30328_21_gram75.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram74_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram75_run (by decide +kernel)

private def box30328_21_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram74_right.bind (run row30328Orientation.signs 22 0x70657083508187b075808570657087508130652060b8b0a7a0857085a8758675807580738750a8b7a0738073))).map Grid.toRows)
private def box30328_21_gram76_run0 : Option (Grid 12) := box30328_21_gram76_run0Rows.map Grid.ofRows
private theorem box30328_21_gram76_run0_eq : (box30328_21_gram74_right.bind (run row30328Orientation.signs 22 0x70657083508187b075808570657087508130652060b8b0a7a0857085a8758675807580738750a8b7a0738073)) = box30328_21_gram76_run0 := by decide +kernel

private theorem box30328_21_gram76_run : box30328_21_gram74_right.bind (run row30328Orientation.signs 22 0x70657083508187b075808570657087508130652060b8b0a7a0857085a8758675807580738750a8b7a0738073) = box30328_21_gram76_run0 :=
  box30328_21_gram76_run0_eq

def box30328_21_gram76 : Tree 12 := .close 22 0x70657083508187b075808570657087508130652060b8b0a7a0857085a8758675807580738750a8b7a0738073
private theorem box30328_21_gram76_checked : box30328_21_gram76.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram74_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram76_run (by decide +kernel)

def box30328_21_gram74 : Tree 12 := .split 24 0x876565206075652060756520607565206075652060756520607565206075652060756520312032106075b05260522150 0 7 (71295538421163) box30328_21_gram75 box30328_21_gram76
private theorem box30328_21_gram74_checked : box30328_21_gram74.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram72_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram74_run box30328_21_gram74_left_eq box30328_21_gram74_right_eq box30328_21_gram75_checked box30328_21_gram76_checked

def box30328_21_gram72 : Tree 12 := .split 9 0x75a6b2a6ba7565b775a6a6b765b765a7ba75 0 5 (70675871172963) box30328_21_gram73 box30328_21_gram74
theorem box30328_21_gram72_checked : box30328_21_gram72.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram2_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram72_run box30328_21_gram72_left_eq box30328_21_gram72_right_eq box30328_21_gram73_checked box30328_21_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

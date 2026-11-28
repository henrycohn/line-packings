module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

/-! # Gram checks for row 30328 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_20_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram2_right.bind (run row30328Orientation.signs 10 0xb2a6ba75607565b775a672a6a6b765b765a7ba75))).map Grid.toRows)
private def box30328_20_gram68_run0 : Option (Grid 12) := box30328_20_gram68_run0Rows.map Grid.ofRows
private theorem box30328_20_gram68_run0_eq : (box30328_20_gram2_right.bind (run row30328Orientation.signs 10 0xb2a6ba75607565b775a672a6a6b765b765a7ba75)) = box30328_20_gram68_run0 := by decide +kernel

private theorem box30328_20_gram68_run : box30328_20_gram2_right.bind (run row30328Orientation.signs 10 0xb2a6ba75607565b775a672a6a6b765b765a7ba75) = box30328_20_gram68_run0 :=
  box30328_20_gram68_run0_eq

private def box30328_20_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram68_run0 0 0 0 5 (70221029188514) false).map Grid.toRows)
private def box30328_20_gram68_left : Option (Grid 12) := box30328_20_gram68_leftRows.map Grid.ofRows
private theorem box30328_20_gram68_left_eq : splitChild? row30328Orientation.signs box30328_20_gram68_run0 0 0 0 5 (70221029188514) false = box30328_20_gram68_left := by decide +kernel

private def box30328_20_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram68_run0 0 0 0 5 (70221029188514) true).map Grid.toRows)
private def box30328_20_gram68_right : Option (Grid 12) := box30328_20_gram68_rightRows.map Grid.ofRows
private theorem box30328_20_gram68_right_eq : splitChild? row30328Orientation.signs box30328_20_gram68_run0 0 0 0 5 (70221029188514) true = box30328_20_gram68_right := by decide +kernel

private def box30328_20_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram68_left.bind (run row30328Orientation.signs 9 0x657075607650652060757065605250212150))).map Grid.toRows)
private def box30328_20_gram69_run0 : Option (Grid 12) := box30328_20_gram69_run0Rows.map Grid.ofRows
private theorem box30328_20_gram69_run0_eq : (box30328_20_gram68_left.bind (run row30328Orientation.signs 9 0x657075607650652060757065605250212150)) = box30328_20_gram69_run0 := by decide +kernel

private theorem box30328_20_gram69_run : box30328_20_gram68_left.bind (run row30328Orientation.signs 9 0x657075607650652060757065605250212150) = box30328_20_gram69_run0 :=
  box30328_20_gram69_run0_eq

def box30328_20_gram69 : Tree 12 := .close 9 0x657075607650652060757065605250212150
private theorem box30328_20_gram69_checked : box30328_20_gram69.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram68_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram69_run (by decide +kernel)

private def box30328_20_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram68_right.bind (run row30328Orientation.signs 9 0x8765652060756520607565206075b0526052))).map Grid.toRows)
private def box30328_20_gram70_run0 : Option (Grid 12) := box30328_20_gram70_run0Rows.map Grid.ofRows
private theorem box30328_20_gram70_run0_eq : (box30328_20_gram68_right.bind (run row30328Orientation.signs 9 0x8765652060756520607565206075b0526052)) = box30328_20_gram70_run0 := by decide +kernel

private theorem box30328_20_gram70_run : box30328_20_gram68_right.bind (run row30328Orientation.signs 9 0x8765652060756520607565206075b0526052) = box30328_20_gram70_run0 :=
  box30328_20_gram70_run0_eq

private def box30328_20_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram70_run0 0 0 0 7 (75139020473886) false).map Grid.toRows)
private def box30328_20_gram70_left : Option (Grid 12) := box30328_20_gram70_leftRows.map Grid.ofRows
private theorem box30328_20_gram70_left_eq : splitChild? row30328Orientation.signs box30328_20_gram70_run0 0 0 0 7 (75139020473886) false = box30328_20_gram70_left := by decide +kernel

private def box30328_20_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram70_run0 0 0 0 7 (75139020473886) true).map Grid.toRows)
private def box30328_20_gram70_right : Option (Grid 12) := box30328_20_gram70_rightRows.map Grid.ofRows
private theorem box30328_20_gram70_right_eq : splitChild? row30328Orientation.signs box30328_20_gram70_run0 0 0 0 7 (75139020473886) true = box30328_20_gram70_right := by decide +kernel

private def box30328_20_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram70_left.bind (run row30328Orientation.signs 1 0x6570))).map Grid.toRows)
private def box30328_20_gram71_run0 : Option (Grid 12) := box30328_20_gram71_run0Rows.map Grid.ofRows
private theorem box30328_20_gram71_run0_eq : (box30328_20_gram70_left.bind (run row30328Orientation.signs 1 0x6570)) = box30328_20_gram71_run0 := by decide +kernel

private theorem box30328_20_gram71_run : box30328_20_gram70_left.bind (run row30328Orientation.signs 1 0x6570) = box30328_20_gram71_run0 :=
  box30328_20_gram71_run0_eq

def box30328_20_gram71 : Tree 12 := .close 1 0x6570
private theorem box30328_20_gram71_checked : box30328_20_gram71.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram70_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram71_run (by decide +kernel)

private def box30328_20_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram70_right.bind (run row30328Orientation.signs 15 0x87b08750b0a7a0857085a8758075807375808750a8b7a0738073a0727230))).map Grid.toRows)
private def box30328_20_gram72_run0 : Option (Grid 12) := box30328_20_gram72_run0Rows.map Grid.ofRows
private theorem box30328_20_gram72_run0_eq : (box30328_20_gram70_right.bind (run row30328Orientation.signs 15 0x87b08750b0a7a0857085a8758075807375808750a8b7a0738073a0727230)) = box30328_20_gram72_run0 := by decide +kernel

private theorem box30328_20_gram72_run : box30328_20_gram70_right.bind (run row30328Orientation.signs 15 0x87b08750b0a7a0857085a8758075807375808750a8b7a0738073a0727230) = box30328_20_gram72_run0 :=
  box30328_20_gram72_run0_eq

def box30328_20_gram72 : Tree 12 := .close 15 0x87b08750b0a7a0857085a8758075807375808750a8b7a0738073a0727230
private theorem box30328_20_gram72_checked : box30328_20_gram72.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram70_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram72_run (by decide +kernel)

def box30328_20_gram70 : Tree 12 := .split 9 0x8765652060756520607565206075b0526052 0 7 (75139020473886) box30328_20_gram71 box30328_20_gram72
private theorem box30328_20_gram70_checked : box30328_20_gram70.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram68_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram70_run box30328_20_gram70_left_eq box30328_20_gram70_right_eq box30328_20_gram71_checked box30328_20_gram72_checked

def box30328_20_gram68 : Tree 12 := .split 10 0xb2a6ba75607565b775a672a6a6b765b765a7ba75 0 5 (70221029188514) box30328_20_gram69 box30328_20_gram70
theorem box30328_20_gram68_checked : box30328_20_gram68.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram2_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram68_run box30328_20_gram68_left_eq box30328_20_gram68_right_eq box30328_20_gram69_checked box30328_20_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

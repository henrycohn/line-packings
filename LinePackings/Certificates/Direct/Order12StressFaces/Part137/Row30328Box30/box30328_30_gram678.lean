module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_30_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram677_left.bind (run row30328Orientation.signs 9 0x6372327072b5b2a0a0b5b0a5ba75b0757250))).map Grid.toRows)
private def box30328_30_gram678_run0 : Option (Grid 12) := box30328_30_gram678_run0Rows.map Grid.ofRows
private theorem box30328_30_gram678_run0_eq : (box30328_30_gram677_left.bind (run row30328Orientation.signs 9 0x6372327072b5b2a0a0b5b0a5ba75b0757250)) = box30328_30_gram678_run0 := by decide +kernel

private theorem box30328_30_gram678_run : box30328_30_gram677_left.bind (run row30328Orientation.signs 9 0x6372327072b5b2a0a0b5b0a5ba75b0757250) = box30328_30_gram678_run0 :=
  box30328_30_gram678_run0_eq

private def box30328_30_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram678_run0 0 0 0 5 (198286779212073) false).map Grid.toRows)
private def box30328_30_gram678_left : Option (Grid 12) := box30328_30_gram678_leftRows.map Grid.ofRows
private theorem box30328_30_gram678_left_eq : splitChild? row30328Orientation.signs box30328_30_gram678_run0 0 0 0 5 (198286779212073) false = box30328_30_gram678_left := by decide +kernel

private def box30328_30_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram678_run0 0 0 0 5 (198286779212073) true).map Grid.toRows)
private def box30328_30_gram678_right : Option (Grid 12) := box30328_30_gram678_rightRows.map Grid.ofRows
private theorem box30328_30_gram678_right_eq : splitChild? row30328Orientation.signs box30328_30_gram678_run0 0 0 0 5 (198286779212073) true = box30328_30_gram678_right := by decide +kernel

private def box30328_30_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram678_left.bind (run row30328Orientation.signs 6 0x71a5a1726072725071502150))).map Grid.toRows)
private def box30328_30_gram679_run0 : Option (Grid 12) := box30328_30_gram679_run0Rows.map Grid.ofRows
private theorem box30328_30_gram679_run0_eq : (box30328_30_gram678_left.bind (run row30328Orientation.signs 6 0x71a5a1726072725071502150)) = box30328_30_gram679_run0 := by decide +kernel

private theorem box30328_30_gram679_run : box30328_30_gram678_left.bind (run row30328Orientation.signs 6 0x71a5a1726072725071502150) = box30328_30_gram679_run0 :=
  box30328_30_gram679_run0_eq

private def box30328_30_gram679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram679_run0 0 0 0 7 (86013174373092) false).map Grid.toRows)
private def box30328_30_gram679_left : Option (Grid 12) := box30328_30_gram679_leftRows.map Grid.ofRows
private theorem box30328_30_gram679_left_eq : splitChild? row30328Orientation.signs box30328_30_gram679_run0 0 0 0 7 (86013174373092) false = box30328_30_gram679_left := by decide +kernel

private def box30328_30_gram679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram679_run0 0 0 0 7 (86013174373092) true).map Grid.toRows)
private def box30328_30_gram679_right : Option (Grid 12) := box30328_30_gram679_rightRows.map Grid.ofRows
private theorem box30328_30_gram679_right_eq : splitChild? row30328Orientation.signs box30328_30_gram679_run0 0 0 0 7 (86013174373092) true = box30328_30_gram679_right := by decide +kernel

private def box30328_30_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram679_left.bind (run row30328Orientation.signs 32 0x652065878765607360526532873063b86587b387328580528670873082b68673805263b882b6b3a58673807387538253b310531063b8b1a5b0a58673a172b352b052b271a05182a063703170312063b8a8b782b6a2b5b3a5b1a586738073a8538753a1726072b352b27163705370327072507150))).map Grid.toRows)
private def box30328_30_gram680_run0 : Option (Grid 12) := box30328_30_gram680_run0Rows.map Grid.ofRows
private theorem box30328_30_gram680_run0_eq : (box30328_30_gram679_left.bind (run row30328Orientation.signs 32 0x652065878765607360526532873063b86587b387328580528670873082b68673805263b882b6b3a58673807387538253b310531063b8b1a5b0a58673a172b352b052b271a05182a063703170312063b8a8b782b6a2b5b3a5b1a586738073a8538753a1726072b352b27163705370327072507150)) = box30328_30_gram680_run0 := by decide +kernel

private def box30328_30_gram680_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram680_run0.bind (run row30328Orientation.signs 26 0x652065878765607360526532873063b86587b387328580528670873082b68673805263b882b6b3a58673807387538253b3105310))).map Grid.toRows)
private def box30328_30_gram680_run32 : Option (Grid 12) := box30328_30_gram680_run32Rows.map Grid.ofRows
private theorem box30328_30_gram680_run32_eq : (box30328_30_gram680_run0.bind (run row30328Orientation.signs 26 0x652065878765607360526532873063b86587b387328580528670873082b68673805263b882b6b3a58673807387538253b3105310)) = box30328_30_gram680_run32 := by decide +kernel

private theorem box30328_30_gram680_run : box30328_30_gram679_left.bind (run row30328Orientation.signs 58 0x652065878765607360526532873063b86587b387328580528670873082b68673805263b882b6b3a58673807387538253b310531063b8b1a5b0a58673a172b352b052b271a05182a063703170312063b8a8b782b6a2b5b3a5b1a586738073a8538753a1726072b352b27163705370327072507150) = box30328_30_gram680_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x652065878765607360526532873063b86587b387328580528670873082b68673805263b882b6b3a58673807387538253b310531063b8b1a5b0a58673a172b352b052b271a05182a063703170312063b8a8b782b6a2b5b3a5b1a586738073a8538753a1726072b352b27163705370327072507150 box30328_30_gram680_run0_eq (box30328_30_gram680_run32_eq)

def box30328_30_gram680 : Tree 12 := .close 58 0x652065878765607360526532873063b86587b387328580528670873082b68673805263b882b6b3a58673807387538253b310531063b8b1a5b0a58673a172b352b052b271a05182a063703170312063b8a8b782b6a2b5b3a5b1a586738073a8538753a1726072b352b27163705370327072507150
private theorem box30328_30_gram680_checked : box30328_30_gram680.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram679_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram680_run (by decide +kernel)

private def box30328_30_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram679_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram681_run0 : Option (Grid 12) := box30328_30_gram681_run0Rows.map Grid.ofRows
private theorem box30328_30_gram681_run0_eq : (box30328_30_gram679_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram681_run0 := by decide +kernel

private theorem box30328_30_gram681_run : box30328_30_gram679_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram681_run0 :=
  box30328_30_gram681_run0_eq

def box30328_30_gram681 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram681_checked : box30328_30_gram681.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram679_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram681_run (by decide +kernel)

def box30328_30_gram679 : Tree 12 := .split 6 0x71a5a1726072725071502150 0 7 (86013174373092) box30328_30_gram680 box30328_30_gram681
private theorem box30328_30_gram679_checked : box30328_30_gram679.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram678_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram679_run box30328_30_gram679_left_eq box30328_30_gram679_right_eq box30328_30_gram680_checked box30328_30_gram681_checked

private def box30328_30_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram678_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram682_run0 : Option (Grid 12) := box30328_30_gram682_run0Rows.map Grid.ofRows
private theorem box30328_30_gram682_run0_eq : (box30328_30_gram678_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram682_run0 := by decide +kernel

private theorem box30328_30_gram682_run : box30328_30_gram678_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram682_run0 :=
  box30328_30_gram682_run0_eq

def box30328_30_gram682 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram682_checked : box30328_30_gram682.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram678_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram682_run (by decide +kernel)

def box30328_30_gram678 : Tree 12 := .split 9 0x6372327072b5b2a0a0b5b0a5ba75b0757250 0 5 (198286779212073) box30328_30_gram679 box30328_30_gram682
theorem box30328_30_gram678_checked : box30328_30_gram678.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram677_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram678_run box30328_30_gram678_left_eq box30328_30_gram678_right_eq box30328_30_gram679_checked box30328_30_gram682_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

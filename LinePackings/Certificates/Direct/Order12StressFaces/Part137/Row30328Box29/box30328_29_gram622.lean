module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_29_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram621_left.bind (run row30328Orientation.signs 9 0x6372327072b5b2a0a0b5b0a5ba75b0757250))).map Grid.toRows)
private def box30328_29_gram622_run0 : Option (Grid 12) := box30328_29_gram622_run0Rows.map Grid.ofRows
private theorem box30328_29_gram622_run0_eq : (box30328_29_gram621_left.bind (run row30328Orientation.signs 9 0x6372327072b5b2a0a0b5b0a5ba75b0757250)) = box30328_29_gram622_run0 := by decide +kernel

private theorem box30328_29_gram622_run : box30328_29_gram621_left.bind (run row30328Orientation.signs 9 0x6372327072b5b2a0a0b5b0a5ba75b0757250) = box30328_29_gram622_run0 :=
  box30328_29_gram622_run0_eq

private def box30328_29_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram622_run0 0 0 0 5 (198079278175089) false).map Grid.toRows)
private def box30328_29_gram622_left : Option (Grid 12) := box30328_29_gram622_leftRows.map Grid.ofRows
private theorem box30328_29_gram622_left_eq : splitChild? row30328Orientation.signs box30328_29_gram622_run0 0 0 0 5 (198079278175089) false = box30328_29_gram622_left := by decide +kernel

private def box30328_29_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram622_run0 0 0 0 5 (198079278175089) true).map Grid.toRows)
private def box30328_29_gram622_right : Option (Grid 12) := box30328_29_gram622_rightRows.map Grid.ofRows
private theorem box30328_29_gram622_right_eq : splitChild? row30328Orientation.signs box30328_29_gram622_run0 0 0 0 5 (198079278175089) true = box30328_29_gram622_right := by decide +kernel

private def box30328_29_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram622_left.bind (run row30328Orientation.signs 5 0x71a5a172607271502150))).map Grid.toRows)
private def box30328_29_gram623_run0 : Option (Grid 12) := box30328_29_gram623_run0Rows.map Grid.ofRows
private theorem box30328_29_gram623_run0_eq : (box30328_29_gram622_left.bind (run row30328Orientation.signs 5 0x71a5a172607271502150)) = box30328_29_gram623_run0 := by decide +kernel

private theorem box30328_29_gram623_run : box30328_29_gram622_left.bind (run row30328Orientation.signs 5 0x71a5a172607271502150) = box30328_29_gram623_run0 :=
  box30328_29_gram623_run0_eq

private def box30328_29_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram623_run0 0 0 0 7 (85577842500922) false).map Grid.toRows)
private def box30328_29_gram623_left : Option (Grid 12) := box30328_29_gram623_leftRows.map Grid.ofRows
private theorem box30328_29_gram623_left_eq : splitChild? row30328Orientation.signs box30328_29_gram623_run0 0 0 0 7 (85577842500922) false = box30328_29_gram623_left := by decide +kernel

private def box30328_29_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram623_run0 0 0 0 7 (85577842500922) true).map Grid.toRows)
private def box30328_29_gram623_right : Option (Grid 12) := box30328_29_gram623_rightRows.map Grid.ofRows
private theorem box30328_29_gram623_right_eq : splitChild? row30328Orientation.signs box30328_29_gram623_run0 0 0 0 7 (85577842500922) true = box30328_29_gram623_right := by decide +kernel

private def box30328_29_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram623_left.bind (run row30328Orientation.signs 16 0x82a06370a8b782b6a0b586738073a85387536072b052b2716370537072507150))).map Grid.toRows)
private def box30328_29_gram624_run0 : Option (Grid 12) := box30328_29_gram624_run0Rows.map Grid.ofRows
private theorem box30328_29_gram624_run0_eq : (box30328_29_gram623_left.bind (run row30328Orientation.signs 16 0x82a06370a8b782b6a0b586738073a85387536072b052b2716370537072507150)) = box30328_29_gram624_run0 := by decide +kernel

private theorem box30328_29_gram624_run : box30328_29_gram623_left.bind (run row30328Orientation.signs 16 0x82a06370a8b782b6a0b586738073a85387536072b052b2716370537072507150) = box30328_29_gram624_run0 :=
  box30328_29_gram624_run0_eq

private def box30328_29_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram624_run0 0 0 5 7 (-159402334219390) false).map Grid.toRows)
private def box30328_29_gram624_left : Option (Grid 12) := box30328_29_gram624_leftRows.map Grid.ofRows
private theorem box30328_29_gram624_left_eq : splitChild? row30328Orientation.signs box30328_29_gram624_run0 0 0 5 7 (-159402334219390) false = box30328_29_gram624_left := by decide +kernel

private def box30328_29_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram624_run0 0 0 5 7 (-159402334219390) true).map Grid.toRows)
private def box30328_29_gram624_right : Option (Grid 12) := box30328_29_gram624_rightRows.map Grid.ofRows
private theorem box30328_29_gram624_right_eq : splitChild? row30328Orientation.signs box30328_29_gram624_run0 0 0 5 7 (-159402334219390) true = box30328_29_gram624_right := by decide +kernel

private def box30328_29_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram624_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram625_run0 : Option (Grid 12) := box30328_29_gram625_run0Rows.map Grid.ofRows
private theorem box30328_29_gram625_run0_eq : (box30328_29_gram624_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram625_run0 := by decide +kernel

private theorem box30328_29_gram625_run : box30328_29_gram624_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram625_run0 :=
  box30328_29_gram625_run0_eq

def box30328_29_gram625 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram625_checked : box30328_29_gram625.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram624_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram625_run (by decide +kernel)

private def box30328_29_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram624_right.bind (run row30328Orientation.signs 32 0x80767685876576837083608386738073876360728052653282a07680637087608730763063b8a8b782b6a2b5a0b5b3a586738073a85387538052b2a08730b3105310321082b6b1a5b0a58673b0528052a051a1b0b2a06370317063b8b3a782b6a0b5b0a5867382536572a37231726072b052b271a051327063b8b376a2b572b5b3a5b1a571a5ba75b275a17587535370))).map Grid.toRows)
private def box30328_29_gram626_run0 : Option (Grid 12) := box30328_29_gram626_run0Rows.map Grid.ofRows
private theorem box30328_29_gram626_run0_eq : (box30328_29_gram624_right.bind (run row30328Orientation.signs 32 0x80767685876576837083608386738073876360728052653282a07680637087608730763063b8a8b782b6a2b5a0b5b3a586738073a85387538052b2a08730b3105310321082b6b1a5b0a58673b0528052a051a1b0b2a06370317063b8b3a782b6a0b5b0a5867382536572a37231726072b052b271a051327063b8b376a2b572b5b3a5b1a571a5ba75b275a17587535370)) = box30328_29_gram626_run0 := by decide +kernel

private def box30328_29_gram626_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram626_run0.bind (run row30328Orientation.signs 32 0x80767685876576837083608386738073876360728052653282a07680637087608730763063b8a8b782b6a2b5a0b5b3a586738073a85387538052b2a08730b3105310321082b6b1a5b0a58673b0528052))).map Grid.toRows)
private def box30328_29_gram626_run32 : Option (Grid 12) := box30328_29_gram626_run32Rows.map Grid.ofRows
private theorem box30328_29_gram626_run32_eq : (box30328_29_gram626_run0.bind (run row30328Orientation.signs 32 0x80767685876576837083608386738073876360728052653282a07680637087608730763063b8a8b782b6a2b5a0b5b3a586738073a85387538052b2a08730b3105310321082b6b1a5b0a58673b0528052)) = box30328_29_gram626_run32 := by decide +kernel

private def box30328_29_gram626_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram626_run32.bind (run row30328Orientation.signs 8 0x80767685876576837083608386738073))).map Grid.toRows)
private def box30328_29_gram626_run64 : Option (Grid 12) := box30328_29_gram626_run64Rows.map Grid.ofRows
private theorem box30328_29_gram626_run64_eq : (box30328_29_gram626_run32.bind (run row30328Orientation.signs 8 0x80767685876576837083608386738073)) = box30328_29_gram626_run64 := by decide +kernel

private theorem box30328_29_gram626_run : box30328_29_gram624_right.bind (run row30328Orientation.signs 72 0x80767685876576837083608386738073876360728052653282a07680637087608730763063b8a8b782b6a2b5a0b5b3a586738073a85387538052b2a08730b3105310321082b6b1a5b0a58673b0528052a051a1b0b2a06370317063b8b3a782b6a0b5b0a5867382536572a37231726072b052b271a051327063b8b376a2b572b5b3a5b1a571a5ba75b275a17587535370) = box30328_29_gram626_run64 :=
  run_from_eq row30328Orientation.signs 32 40 0x80767685876576837083608386738073876360728052653282a07680637087608730763063b8a8b782b6a2b5a0b5b3a586738073a85387538052b2a08730b3105310321082b6b1a5b0a58673b0528052a051a1b0b2a06370317063b8b3a782b6a0b5b0a5867382536572a37231726072b052b271a051327063b8b376a2b572b5b3a5b1a571a5ba75b275a17587535370 box30328_29_gram626_run0_eq (run_from_eq row30328Orientation.signs 32 8 0x80767685876576837083608386738073876360728052653282a07680637087608730763063b8a8b782b6a2b5a0b5b3a586738073a85387538052b2a08730b3105310321082b6b1a5b0a58673b0528052 box30328_29_gram626_run32_eq (box30328_29_gram626_run64_eq))

def box30328_29_gram626 : Tree 12 := .close 72 0x80767685876576837083608386738073876360728052653282a07680637087608730763063b8a8b782b6a2b5a0b5b3a586738073a85387538052b2a08730b3105310321082b6b1a5b0a58673b0528052a051a1b0b2a06370317063b8b3a782b6a0b5b0a5867382536572a37231726072b052b271a051327063b8b376a2b572b5b3a5b1a571a5ba75b275a17587535370
private theorem box30328_29_gram626_checked : box30328_29_gram626.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram624_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram626_run (by decide +kernel)

def box30328_29_gram624 : Tree 12 := .split 16 0x82a06370a8b782b6a0b586738073a85387536072b052b2716370537072507150 5 7 (-159402334219390) box30328_29_gram625 box30328_29_gram626
private theorem box30328_29_gram624_checked : box30328_29_gram624.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram623_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram624_run box30328_29_gram624_left_eq box30328_29_gram624_right_eq box30328_29_gram625_checked box30328_29_gram626_checked

private def box30328_29_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram623_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram627_run0 : Option (Grid 12) := box30328_29_gram627_run0Rows.map Grid.ofRows
private theorem box30328_29_gram627_run0_eq : (box30328_29_gram623_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram627_run0 := by decide +kernel

private theorem box30328_29_gram627_run : box30328_29_gram623_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram627_run0 :=
  box30328_29_gram627_run0_eq

def box30328_29_gram627 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram627_checked : box30328_29_gram627.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram623_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram627_run (by decide +kernel)

def box30328_29_gram623 : Tree 12 := .split 5 0x71a5a172607271502150 0 7 (85577842500922) box30328_29_gram624 box30328_29_gram627
private theorem box30328_29_gram623_checked : box30328_29_gram623.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram622_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram623_run box30328_29_gram623_left_eq box30328_29_gram623_right_eq box30328_29_gram624_checked box30328_29_gram627_checked

private def box30328_29_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram622_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram628_run0 : Option (Grid 12) := box30328_29_gram628_run0Rows.map Grid.ofRows
private theorem box30328_29_gram628_run0_eq : (box30328_29_gram622_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram628_run0 := by decide +kernel

private theorem box30328_29_gram628_run : box30328_29_gram622_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram628_run0 :=
  box30328_29_gram628_run0_eq

def box30328_29_gram628 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram628_checked : box30328_29_gram628.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram622_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram628_run (by decide +kernel)

def box30328_29_gram622 : Tree 12 := .split 9 0x6372327072b5b2a0a0b5b0a5ba75b0757250 0 5 (198079278175089) box30328_29_gram623 box30328_29_gram628
theorem box30328_29_gram622_checked : box30328_29_gram622.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram621_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram622_run box30328_29_gram622_left_eq box30328_29_gram622_right_eq box30328_29_gram623_checked box30328_29_gram628_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.Bounds

/-! # Gram checks for row 21995 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram42_left.bind (run row21995Orientation.signs 32 0xa1b5a532a5b1a321a2b5a1b5a532a5b1a321a2b5a1b5a532a5b1a321a2b5a1b5a532a5b1a321a2b5a1b5a532a5b1a321a2b5a1b5a532a5b1a321a2b5a1b5a532a5b1a321a1b5a532a321a1b5a532a321a3b8a2b5a8b1a5b1a1b8a1b5a8b2b352b251))).map Grid.toRows)
private def box21995_15_gram43_run0 : Option (Grid 12) := box21995_15_gram43_run0Rows.map Grid.ofRows
private theorem box21995_15_gram43_run0_eq : (box21995_15_gram42_left.bind (run row21995Orientation.signs 32 0xa1b5a532a5b1a321a2b5a1b5a532a5b1a321a2b5a1b5a532a5b1a321a2b5a1b5a532a5b1a321a2b5a1b5a532a5b1a321a2b5a1b5a532a5b1a321a2b5a1b5a532a5b1a321a1b5a532a321a1b5a532a321a3b8a2b5a8b1a5b1a1b8a1b5a8b2b352b251)) = box21995_15_gram43_run0 := by decide +kernel

private def box21995_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram43_run0.bind (run row21995Orientation.signs 17 0xa1b5a532a5b1a321a2b5a1b5a532a5b1a321a2b5a1b5a532a5b1a321a2b5a1b5a532))).map Grid.toRows)
private def box21995_15_gram43_run32 : Option (Grid 12) := box21995_15_gram43_run32Rows.map Grid.ofRows
private theorem box21995_15_gram43_run32_eq : (box21995_15_gram43_run0.bind (run row21995Orientation.signs 17 0xa1b5a532a5b1a321a2b5a1b5a532a5b1a321a2b5a1b5a532a5b1a321a2b5a1b5a532)) = box21995_15_gram43_run32 := by decide +kernel

private theorem box21995_15_gram43_run : box21995_15_gram42_left.bind (run row21995Orientation.signs 49 0xa1b5a532a5b1a321a2b5a1b5a532a5b1a321a2b5a1b5a532a5b1a321a2b5a1b5a532a5b1a321a2b5a1b5a532a5b1a321a2b5a1b5a532a5b1a321a2b5a1b5a532a5b1a321a1b5a532a321a1b5a532a321a3b8a2b5a8b1a5b1a1b8a1b5a8b2b352b251) = box21995_15_gram43_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0xa1b5a532a5b1a321a2b5a1b5a532a5b1a321a2b5a1b5a532a5b1a321a2b5a1b5a532a5b1a321a2b5a1b5a532a5b1a321a2b5a1b5a532a5b1a321a2b5a1b5a532a5b1a321a1b5a532a321a1b5a532a321a3b8a2b5a8b1a5b1a1b8a1b5a8b2b352b251 box21995_15_gram43_run0_eq (box21995_15_gram43_run32_eq)

private def box21995_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram43_run32 0 0 0 5 (198955038082296) false).map Grid.toRows)
private def box21995_15_gram43_left : Option (Grid 12) := box21995_15_gram43_leftRows.map Grid.ofRows
private theorem box21995_15_gram43_left_eq : splitChild? row21995Orientation.signs box21995_15_gram43_run32 0 0 0 5 (198955038082296) false = box21995_15_gram43_left := by decide +kernel

private def box21995_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram43_run32 0 0 0 5 (198955038082296) true).map Grid.toRows)
private def box21995_15_gram43_right : Option (Grid 12) := box21995_15_gram43_rightRows.map Grid.ofRows
private theorem box21995_15_gram43_right_eq : splitChild? row21995Orientation.signs box21995_15_gram43_run32 0 0 0 5 (198955038082296) true = box21995_15_gram43_right := by decide +kernel

private def box21995_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram43_left.bind (run row21995Orientation.signs 24 0xb185853181b5853181baa1b8a1b5a532a32181baa2b5a1b5a532a5b1a3213210a2b5a1b5a532a351b251325021505310))).map Grid.toRows)
private def box21995_15_gram44_run0 : Option (Grid 12) := box21995_15_gram44_run0Rows.map Grid.ofRows
private theorem box21995_15_gram44_run0_eq : (box21995_15_gram43_left.bind (run row21995Orientation.signs 24 0xb185853181b5853181baa1b8a1b5a532a32181baa2b5a1b5a532a5b1a3213210a2b5a1b5a532a351b251325021505310)) = box21995_15_gram44_run0 := by decide +kernel

private theorem box21995_15_gram44_run : box21995_15_gram43_left.bind (run row21995Orientation.signs 24 0xb185853181b5853181baa1b8a1b5a532a32181baa2b5a1b5a532a5b1a3213210a2b5a1b5a532a351b251325021505310) = box21995_15_gram44_run0 :=
  box21995_15_gram44_run0_eq

def box21995_15_gram44 : Tree 12 := .close 24 0xb185853181b5853181baa1b8a1b5a532a32181baa2b5a1b5a532a5b1a3213210a2b5a1b5a532a351b251325021505310
private theorem box21995_15_gram44_checked : box21995_15_gram44.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram43_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram44_run (by decide +kernel)

private def box21995_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram43_right.bind (run row21995Orientation.signs 32 0x502121baa1b881b521b5b185b2a38153a382b38185318231b321a321321081baa1b8a1b521b5b2a3b3a2a382b352a532b251a321321082ba81ba82a7a2b5a1b5b2a32153a8b2a382b352a532a8b1a5b1a2b182b1b2a1a351b251325021505310))).map Grid.toRows)
private def box21995_15_gram45_run0 : Option (Grid 12) := box21995_15_gram45_run0Rows.map Grid.ofRows
private theorem box21995_15_gram45_run0_eq : (box21995_15_gram43_right.bind (run row21995Orientation.signs 32 0x502121baa1b881b521b5b185b2a38153a382b38185318231b321a321321081baa1b8a1b521b5b2a3b3a2a382b352a532b251a321321082ba81ba82a7a2b5a1b5b2a32153a8b2a382b352a532a8b1a5b1a2b182b1b2a1a351b251325021505310)) = box21995_15_gram45_run0 := by decide +kernel

private def box21995_15_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram45_run0.bind (run row21995Orientation.signs 16 0x502121baa1b881b521b5b185b2a38153a382b38185318231b321a321321081ba))).map Grid.toRows)
private def box21995_15_gram45_run32 : Option (Grid 12) := box21995_15_gram45_run32Rows.map Grid.ofRows
private theorem box21995_15_gram45_run32_eq : (box21995_15_gram45_run0.bind (run row21995Orientation.signs 16 0x502121baa1b881b521b5b185b2a38153a382b38185318231b321a321321081ba)) = box21995_15_gram45_run32 := by decide +kernel

private theorem box21995_15_gram45_run : box21995_15_gram43_right.bind (run row21995Orientation.signs 48 0x502121baa1b881b521b5b185b2a38153a382b38185318231b321a321321081baa1b8a1b521b5b2a3b3a2a382b352a532b251a321321082ba81ba82a7a2b5a1b5b2a32153a8b2a382b352a532a8b1a5b1a2b182b1b2a1a351b251325021505310) = box21995_15_gram45_run32 :=
  run_from_eq row21995Orientation.signs 32 16 0x502121baa1b881b521b5b185b2a38153a382b38185318231b321a321321081baa1b8a1b521b5b2a3b3a2a382b352a532b251a321321082ba81ba82a7a2b5a1b5b2a32153a8b2a382b352a532a8b1a5b1a2b182b1b2a1a351b251325021505310 box21995_15_gram45_run0_eq (box21995_15_gram45_run32_eq)

def box21995_15_gram45 : Tree 12 := .close 48 0x502121baa1b881b521b5b185b2a38153a382b38185318231b321a321321081baa1b8a1b521b5b2a3b3a2a382b352a532b251a321321082ba81ba82a7a2b5a1b5b2a32153a8b2a382b352a532a8b1a5b1a2b182b1b2a1a351b251325021505310
private theorem box21995_15_gram45_checked : box21995_15_gram45.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram43_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram45_run (by decide +kernel)

def box21995_15_gram43 : Tree 12 := .split 49 0xa1b5a532a5b1a321a2b5a1b5a532a5b1a321a2b5a1b5a532a5b1a321a2b5a1b5a532a5b1a321a2b5a1b5a532a5b1a321a2b5a1b5a532a5b1a321a2b5a1b5a532a5b1a321a1b5a532a321a1b5a532a321a3b8a2b5a8b1a5b1a1b8a1b5a8b2b352b251 0 5 (198955038082296) box21995_15_gram44 box21995_15_gram45
theorem box21995_15_gram43_checked : box21995_15_gram43.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram42_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram43_run box21995_15_gram43_left_eq box21995_15_gram43_right_eq box21995_15_gram44_checked box21995_15_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

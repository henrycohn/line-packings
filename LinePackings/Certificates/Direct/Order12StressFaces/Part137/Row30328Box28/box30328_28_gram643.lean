module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

/-! # Gram checks for row 30328 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_28_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram625_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_28_gram643_run0 : Option (Grid 12) := box30328_28_gram643_run0Rows.map Grid.ofRows
private theorem box30328_28_gram643_run0_eq : (box30328_28_gram625_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_28_gram643_run0 := by decide +kernel

private theorem box30328_28_gram643_run : box30328_28_gram625_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_28_gram643_run0 :=
  box30328_28_gram643_run0_eq

private def box30328_28_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram643_run0 0 0 5 7 (-91432236094843) false).map Grid.toRows)
private def box30328_28_gram643_left : Option (Grid 12) := box30328_28_gram643_leftRows.map Grid.ofRows
private theorem box30328_28_gram643_left_eq : splitChild? row30328Orientation.signs box30328_28_gram643_run0 0 0 5 7 (-91432236094843) false = box30328_28_gram643_left := by decide +kernel

private def box30328_28_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram643_run0 0 0 5 7 (-91432236094843) true).map Grid.toRows)
private def box30328_28_gram643_right : Option (Grid 12) := box30328_28_gram643_rightRows.map Grid.ofRows
private theorem box30328_28_gram643_right_eq : splitChild? row30328Orientation.signs box30328_28_gram643_run0 0 0 5 7 (-91432236094843) true = box30328_28_gram643_right := by decide +kernel

private def box30328_28_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram643_left.bind (run row30328Orientation.signs 6 0xb2a672a68765a6b765b7ba75))).map Grid.toRows)
private def box30328_28_gram644_run0 : Option (Grid 12) := box30328_28_gram644_run0Rows.map Grid.ofRows
private theorem box30328_28_gram644_run0_eq : (box30328_28_gram643_left.bind (run row30328Orientation.signs 6 0xb2a672a68765a6b765b7ba75)) = box30328_28_gram644_run0 := by decide +kernel

private theorem box30328_28_gram644_run : box30328_28_gram643_left.bind (run row30328Orientation.signs 6 0xb2a672a68765a6b765b7ba75) = box30328_28_gram644_run0 :=
  box30328_28_gram644_run0_eq

private def box30328_28_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram644_run0 0 0 0 5 (186598911097747) false).map Grid.toRows)
private def box30328_28_gram644_left : Option (Grid 12) := box30328_28_gram644_leftRows.map Grid.ofRows
private theorem box30328_28_gram644_left_eq : splitChild? row30328Orientation.signs box30328_28_gram644_run0 0 0 0 5 (186598911097747) false = box30328_28_gram644_left := by decide +kernel

private def box30328_28_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram644_run0 0 0 0 5 (186598911097747) true).map Grid.toRows)
private def box30328_28_gram644_right : Option (Grid 12) := box30328_28_gram644_rightRows.map Grid.ofRows
private theorem box30328_28_gram644_right_eq : splitChild? row30328Orientation.signs box30328_28_gram644_run0 0 0 0 5 (186598911097747) true = box30328_28_gram644_right := by decide +kernel

private def box30328_28_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram644_left.bind (run row30328Orientation.signs 2 0x60522150))).map Grid.toRows)
private def box30328_28_gram645_run0 : Option (Grid 12) := box30328_28_gram645_run0Rows.map Grid.ofRows
private theorem box30328_28_gram645_run0_eq : (box30328_28_gram644_left.bind (run row30328Orientation.signs 2 0x60522150)) = box30328_28_gram645_run0 := by decide +kernel

private theorem box30328_28_gram645_run : box30328_28_gram644_left.bind (run row30328Orientation.signs 2 0x60522150) = box30328_28_gram645_run0 :=
  box30328_28_gram645_run0_eq

private def box30328_28_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram645_run0 0 0 0 7 (96415740332583) false).map Grid.toRows)
private def box30328_28_gram645_left : Option (Grid 12) := box30328_28_gram645_leftRows.map Grid.ofRows
private theorem box30328_28_gram645_left_eq : splitChild? row30328Orientation.signs box30328_28_gram645_run0 0 0 0 7 (96415740332583) false = box30328_28_gram645_left := by decide +kernel

private def box30328_28_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram645_run0 0 0 0 7 (96415740332583) true).map Grid.toRows)
private def box30328_28_gram645_right : Option (Grid 12) := box30328_28_gram645_rightRows.map Grid.ofRows
private theorem box30328_28_gram645_right_eq : splitChild? row30328Orientation.signs box30328_28_gram645_run0 0 0 0 7 (96415740332583) true = box30328_28_gram645_right := by decide +kernel

private theorem box30328_28_gram646_run : box30328_28_gram645_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram645_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram645_left

private def box30328_28_gram646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram645_left 0 0 5 7 (-110072460114927) false).map Grid.toRows)
private def box30328_28_gram646_left : Option (Grid 12) := box30328_28_gram646_leftRows.map Grid.ofRows
private theorem box30328_28_gram646_left_eq : splitChild? row30328Orientation.signs box30328_28_gram645_left 0 0 5 7 (-110072460114927) false = box30328_28_gram646_left := by decide +kernel

private def box30328_28_gram646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram645_left 0 0 5 7 (-110072460114927) true).map Grid.toRows)
private def box30328_28_gram646_right : Option (Grid 12) := box30328_28_gram646_rightRows.map Grid.ofRows
private theorem box30328_28_gram646_right_eq : splitChild? row30328Orientation.signs box30328_28_gram645_left 0 0 5 7 (-110072460114927) true = box30328_28_gram646_right := by decide +kernel

private def box30328_28_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram646_left.bind (run row30328Orientation.signs 32 0x7280827087308720827676857285867582758073857265728752805282a072a0a870873082b67285867380738052a05182a0873063b8a8b7a0b782b6a1758765867380736572b0528052a05171b082a072a06370b31063b8a8b7a0b7b0a782b6b376b275a175876586738073657231726072b052a05171b072a06370327063b8a0b7b3768675b275a175876565726072b052a05171b072a0637063b8b376b1a571a58675b275a175a0726072b071a05171b072a06370a1b7a0b7b0a7b1a571a56372b052a05132707210a1b7b1a571a57120a1b7b2a6a2b572b5b1a571a5a1527120a6b765b7b3a7b2a6a2b572b5ba75))).map Grid.toRows)
private def box30328_28_gram647_run0 : Option (Grid 12) := box30328_28_gram647_run0Rows.map Grid.ofRows
private theorem box30328_28_gram647_run0_eq : (box30328_28_gram646_left.bind (run row30328Orientation.signs 32 0x7280827087308720827676857285867582758073857265728752805282a072a0a870873082b67285867380738052a05182a0873063b8a8b7a0b782b6a1758765867380736572b0528052a05171b082a072a06370b31063b8a8b7a0b7b0a782b6b376b275a175876586738073657231726072b052a05171b072a06370327063b8a0b7b3768675b275a175876565726072b052a05171b072a0637063b8b376b1a571a58675b275a175a0726072b071a05171b072a06370a1b7a0b7b0a7b1a571a56372b052a05132707210a1b7b1a571a57120a1b7b2a6a2b572b5b1a571a5a1527120a6b765b7b3a7b2a6a2b572b5ba75)) = box30328_28_gram647_run0 := by decide +kernel

private def box30328_28_gram647_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram647_run0.bind (run row30328Orientation.signs 32 0x7280827087308720827676857285867582758073857265728752805282a072a0a870873082b67285867380738052a05182a0873063b8a8b7a0b782b6a1758765867380736572b0528052a05171b082a072a06370b31063b8a8b7a0b7b0a782b6b376b275a175876586738073657231726072b052a05171b072a06370327063b8a0b7b3768675b275a175876565726072b052a05171b072a0637063b8b376b1a571a58675b275a175a0726072b071a051))).map Grid.toRows)
private def box30328_28_gram647_run32 : Option (Grid 12) := box30328_28_gram647_run32Rows.map Grid.ofRows
private theorem box30328_28_gram647_run32_eq : (box30328_28_gram647_run0.bind (run row30328Orientation.signs 32 0x7280827087308720827676857285867582758073857265728752805282a072a0a870873082b67285867380738052a05182a0873063b8a8b7a0b782b6a1758765867380736572b0528052a05171b082a072a06370b31063b8a8b7a0b7b0a782b6b376b275a175876586738073657231726072b052a05171b072a06370327063b8a0b7b3768675b275a175876565726072b052a05171b072a0637063b8b376b1a571a58675b275a175a0726072b071a051)) = box30328_28_gram647_run32 := by decide +kernel

private def box30328_28_gram647_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram647_run32.bind (run row30328Orientation.signs 32 0x7280827087308720827676857285867582758073857265728752805282a072a0a870873082b67285867380738052a05182a0873063b8a8b7a0b782b6a1758765867380736572b0528052a05171b082a072a06370b31063b8a8b7a0b7b0a782b6b376b275a17587658673807365723172))).map Grid.toRows)
private def box30328_28_gram647_run64 : Option (Grid 12) := box30328_28_gram647_run64Rows.map Grid.ofRows
private theorem box30328_28_gram647_run64_eq : (box30328_28_gram647_run32.bind (run row30328Orientation.signs 32 0x7280827087308720827676857285867582758073857265728752805282a072a0a870873082b67285867380738052a05182a0873063b8a8b7a0b782b6a1758765867380736572b0528052a05171b082a072a06370b31063b8a8b7a0b7b0a782b6b376b275a17587658673807365723172)) = box30328_28_gram647_run64 := by decide +kernel

private def box30328_28_gram647_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram647_run64.bind (run row30328Orientation.signs 24 0x7280827087308720827676857285867582758073857265728752805282a072a0a870873082b67285867380738052a051))).map Grid.toRows)
private def box30328_28_gram647_run96 : Option (Grid 12) := box30328_28_gram647_run96Rows.map Grid.ofRows
private theorem box30328_28_gram647_run96_eq : (box30328_28_gram647_run64.bind (run row30328Orientation.signs 24 0x7280827087308720827676857285867582758073857265728752805282a072a0a870873082b67285867380738052a051)) = box30328_28_gram647_run96 := by decide +kernel

private theorem box30328_28_gram647_run : box30328_28_gram646_left.bind (run row30328Orientation.signs 120 0x7280827087308720827676857285867582758073857265728752805282a072a0a870873082b67285867380738052a05182a0873063b8a8b7a0b782b6a1758765867380736572b0528052a05171b082a072a06370b31063b8a8b7a0b7b0a782b6b376b275a175876586738073657231726072b052a05171b072a06370327063b8a0b7b3768675b275a175876565726072b052a05171b072a0637063b8b376b1a571a58675b275a175a0726072b071a05171b072a06370a1b7a0b7b0a7b1a571a56372b052a05132707210a1b7b1a571a57120a1b7b2a6a2b572b5b1a571a5a1527120a6b765b7b3a7b2a6a2b572b5ba75) = box30328_28_gram647_run96 :=
  run_from_eq row30328Orientation.signs 32 88 0x7280827087308720827676857285867582758073857265728752805282a072a0a870873082b67285867380738052a05182a0873063b8a8b7a0b782b6a1758765867380736572b0528052a05171b082a072a06370b31063b8a8b7a0b7b0a782b6b376b275a175876586738073657231726072b052a05171b072a06370327063b8a0b7b3768675b275a175876565726072b052a05171b072a0637063b8b376b1a571a58675b275a175a0726072b071a05171b072a06370a1b7a0b7b0a7b1a571a56372b052a05132707210a1b7b1a571a57120a1b7b2a6a2b572b5b1a571a5a1527120a6b765b7b3a7b2a6a2b572b5ba75 box30328_28_gram647_run0_eq (run_from_eq row30328Orientation.signs 32 56 0x7280827087308720827676857285867582758073857265728752805282a072a0a870873082b67285867380738052a05182a0873063b8a8b7a0b782b6a1758765867380736572b0528052a05171b082a072a06370b31063b8a8b7a0b7b0a782b6b376b275a175876586738073657231726072b052a05171b072a06370327063b8a0b7b3768675b275a175876565726072b052a05171b072a0637063b8b376b1a571a58675b275a175a0726072b071a051 box30328_28_gram647_run32_eq (run_from_eq row30328Orientation.signs 32 24 0x7280827087308720827676857285867582758073857265728752805282a072a0a870873082b67285867380738052a05182a0873063b8a8b7a0b782b6a1758765867380736572b0528052a05171b082a072a06370b31063b8a8b7a0b7b0a782b6b376b275a17587658673807365723172 box30328_28_gram647_run64_eq (box30328_28_gram647_run96_eq)))

def box30328_28_gram647 : Tree 12 := .close 120 0x7280827087308720827676857285867582758073857265728752805282a072a0a870873082b67285867380738052a05182a0873063b8a8b7a0b782b6a1758765867380736572b0528052a05171b082a072a06370b31063b8a8b7a0b7b0a782b6b376b275a175876586738073657231726072b052a05171b072a06370327063b8a0b7b3768675b275a175876565726072b052a05171b072a0637063b8b376b1a571a58675b275a175a0726072b071a05171b072a06370a1b7a0b7b0a7b1a571a56372b052a05132707210a1b7b1a571a57120a1b7b2a6a2b572b5b1a571a5a1527120a6b765b7b3a7b2a6a2b572b5ba75
private theorem box30328_28_gram647_checked : box30328_28_gram647.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram646_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram647_run (by decide +kernel)

private def box30328_28_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram646_right.bind (run row30328Orientation.signs 12 0x6051657061707560765065a776a571a5a165615260526570))).map Grid.toRows)
private def box30328_28_gram648_run0 : Option (Grid 12) := box30328_28_gram648_run0Rows.map Grid.ofRows
private theorem box30328_28_gram648_run0_eq : (box30328_28_gram646_right.bind (run row30328Orientation.signs 12 0x6051657061707560765065a776a571a5a165615260526570)) = box30328_28_gram648_run0 := by decide +kernel

private theorem box30328_28_gram648_run : box30328_28_gram646_right.bind (run row30328Orientation.signs 12 0x6051657061707560765065a776a571a5a165615260526570) = box30328_28_gram648_run0 :=
  box30328_28_gram648_run0_eq

def box30328_28_gram648 : Tree 12 := .close 12 0x6051657061707560765065a776a571a5a165615260526570
private theorem box30328_28_gram648_checked : box30328_28_gram648.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram646_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram648_run (by decide +kernel)

def box30328_28_gram646 : Tree 12 := .split 0 0x0 5 7 (-110072460114927) box30328_28_gram647 box30328_28_gram648
private theorem box30328_28_gram646_checked : box30328_28_gram646.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram645_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram646_run box30328_28_gram646_left_eq box30328_28_gram646_right_eq box30328_28_gram647_checked box30328_28_gram648_checked

private def box30328_28_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram645_right.bind (run row30328Orientation.signs 4 0x8230a07380733270))).map Grid.toRows)
private def box30328_28_gram649_run0 : Option (Grid 12) := box30328_28_gram649_run0Rows.map Grid.ofRows
private theorem box30328_28_gram649_run0_eq : (box30328_28_gram645_right.bind (run row30328Orientation.signs 4 0x8230a07380733270)) = box30328_28_gram649_run0 := by decide +kernel

private theorem box30328_28_gram649_run : box30328_28_gram645_right.bind (run row30328Orientation.signs 4 0x8230a07380733270) = box30328_28_gram649_run0 :=
  box30328_28_gram649_run0_eq

private def box30328_28_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram649_run0 0 0 5 7 (-110072460114927) false).map Grid.toRows)
private def box30328_28_gram649_left : Option (Grid 12) := box30328_28_gram649_leftRows.map Grid.ofRows
private theorem box30328_28_gram649_left_eq : splitChild? row30328Orientation.signs box30328_28_gram649_run0 0 0 5 7 (-110072460114927) false = box30328_28_gram649_left := by decide +kernel

private def box30328_28_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram649_run0 0 0 5 7 (-110072460114927) true).map Grid.toRows)
private def box30328_28_gram649_right : Option (Grid 12) := box30328_28_gram649_rightRows.map Grid.ofRows
private theorem box30328_28_gram649_right_eq : splitChild? row30328Orientation.signs box30328_28_gram649_run0 0 0 5 7 (-110072460114927) true = box30328_28_gram649_right := by decide +kernel

private def box30328_28_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram649_left.bind (run row30328Orientation.signs 32 0x8073805282a0a8b782b686758765b265873065206073805263b882b6b376867382a063b8b376807363706372a05260523270a8b765b7b3a7a2b572b5ba7586758765))).map Grid.toRows)
private def box30328_28_gram650_run0 : Option (Grid 12) := box30328_28_gram650_run0Rows.map Grid.ofRows
private theorem box30328_28_gram650_run0_eq : (box30328_28_gram649_left.bind (run row30328Orientation.signs 32 0x8073805282a0a8b782b686758765b265873065206073805263b882b6b376867382a063b8b376807363706372a05260523270a8b765b7b3a7a2b572b5ba7586758765)) = box30328_28_gram650_run0 := by decide +kernel

private def box30328_28_gram650_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram650_run0.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_28_gram650_run32 : Option (Grid 12) := box30328_28_gram650_run32Rows.map Grid.ofRows
private theorem box30328_28_gram650_run32_eq : (box30328_28_gram650_run0.bind (run row30328Orientation.signs 1 0x8073)) = box30328_28_gram650_run32 := by decide +kernel

private theorem box30328_28_gram650_run : box30328_28_gram649_left.bind (run row30328Orientation.signs 33 0x8073805282a0a8b782b686758765b265873065206073805263b882b6b376867382a063b8b376807363706372a05260523270a8b765b7b3a7a2b572b5ba7586758765) = box30328_28_gram650_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x8073805282a0a8b782b686758765b265873065206073805263b882b6b376867382a063b8b376807363706372a05260523270a8b765b7b3a7a2b572b5ba7586758765 box30328_28_gram650_run0_eq (box30328_28_gram650_run32_eq)

def box30328_28_gram650 : Tree 12 := .close 33 0x8073805282a0a8b782b686758765b265873065206073805263b882b6b376867382a063b8b376807363706372a05260523270a8b765b7b3a7a2b572b5ba7586758765
private theorem box30328_28_gram650_checked : box30328_28_gram650.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram649_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram650_run (by decide +kernel)

private def box30328_28_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram649_right.bind (run row30328Orientation.signs 22 0x8073805282a0a86087608730a8b782b680b6a076a6b5867587658073b052a052605265b765a7b2a6ba758765))).map Grid.toRows)
private def box30328_28_gram651_run0 : Option (Grid 12) := box30328_28_gram651_run0Rows.map Grid.ofRows
private theorem box30328_28_gram651_run0_eq : (box30328_28_gram649_right.bind (run row30328Orientation.signs 22 0x8073805282a0a86087608730a8b782b680b6a076a6b5867587658073b052a052605265b765a7b2a6ba758765)) = box30328_28_gram651_run0 := by decide +kernel

private theorem box30328_28_gram651_run : box30328_28_gram649_right.bind (run row30328Orientation.signs 22 0x8073805282a0a86087608730a8b782b680b6a076a6b5867587658073b052a052605265b765a7b2a6ba758765) = box30328_28_gram651_run0 :=
  box30328_28_gram651_run0_eq

def box30328_28_gram651 : Tree 12 := .close 22 0x8073805282a0a86087608730a8b782b680b6a076a6b5867587658073b052a052605265b765a7b2a6ba758765
private theorem box30328_28_gram651_checked : box30328_28_gram651.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram649_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram651_run (by decide +kernel)

def box30328_28_gram649 : Tree 12 := .split 4 0x8230a07380733270 5 7 (-110072460114927) box30328_28_gram650 box30328_28_gram651
private theorem box30328_28_gram649_checked : box30328_28_gram649.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram645_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram649_run box30328_28_gram649_left_eq box30328_28_gram649_right_eq box30328_28_gram650_checked box30328_28_gram651_checked

def box30328_28_gram645 : Tree 12 := .split 2 0x60522150 0 7 (96415740332583) box30328_28_gram646 box30328_28_gram649
private theorem box30328_28_gram645_checked : box30328_28_gram645.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram644_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram645_run box30328_28_gram645_left_eq box30328_28_gram645_right_eq box30328_28_gram646_checked box30328_28_gram649_checked

private theorem box30328_28_gram652_run : box30328_28_gram644_right.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram644_right :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram644_right

private def box30328_28_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram644_right 0 0 0 7 (96415740332583) false).map Grid.toRows)
private def box30328_28_gram652_left : Option (Grid 12) := box30328_28_gram652_leftRows.map Grid.ofRows
private theorem box30328_28_gram652_left_eq : splitChild? row30328Orientation.signs box30328_28_gram644_right 0 0 0 7 (96415740332583) false = box30328_28_gram652_left := by decide +kernel

private def box30328_28_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram644_right 0 0 0 7 (96415740332583) true).map Grid.toRows)
private def box30328_28_gram652_right : Option (Grid 12) := box30328_28_gram652_rightRows.map Grid.ofRows
private theorem box30328_28_gram652_right_eq : splitChild? row30328Orientation.signs box30328_28_gram644_right 0 0 0 7 (96415740332583) true = box30328_28_gram652_right := by decide +kernel

private theorem box30328_28_gram653_run : box30328_28_gram652_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram652_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram652_left

private def box30328_28_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram652_left 0 0 5 7 (-110072460114927) false).map Grid.toRows)
private def box30328_28_gram653_left : Option (Grid 12) := box30328_28_gram653_leftRows.map Grid.ofRows
private theorem box30328_28_gram653_left_eq : splitChild? row30328Orientation.signs box30328_28_gram652_left 0 0 5 7 (-110072460114927) false = box30328_28_gram653_left := by decide +kernel

private def box30328_28_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram652_left 0 0 5 7 (-110072460114927) true).map Grid.toRows)
private def box30328_28_gram653_right : Option (Grid 12) := box30328_28_gram653_rightRows.map Grid.ofRows
private theorem box30328_28_gram653_right_eq : splitChild? row30328Orientation.signs box30328_28_gram652_left 0 0 5 7 (-110072460114927) true = box30328_28_gram653_right := by decide +kernel

private def box30328_28_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram653_left.bind (run row30328Orientation.signs 14 0x63a26372327072a6a2b572b5a8b7a6b765b7b3a7b2a6ba7586758765))).map Grid.toRows)
private def box30328_28_gram654_run0 : Option (Grid 12) := box30328_28_gram654_run0Rows.map Grid.ofRows
private theorem box30328_28_gram654_run0_eq : (box30328_28_gram653_left.bind (run row30328Orientation.signs 14 0x63a26372327072a6a2b572b5a8b7a6b765b7b3a7b2a6ba7586758765)) = box30328_28_gram654_run0 := by decide +kernel

private theorem box30328_28_gram654_run : box30328_28_gram653_left.bind (run row30328Orientation.signs 14 0x63a26372327072a6a2b572b5a8b7a6b765b7b3a7b2a6ba7586758765) = box30328_28_gram654_run0 :=
  box30328_28_gram654_run0_eq

private def box30328_28_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram654_run0 0 0 0 5 (197871807443393) false).map Grid.toRows)
private def box30328_28_gram654_left : Option (Grid 12) := box30328_28_gram654_leftRows.map Grid.ofRows
private theorem box30328_28_gram654_left_eq : splitChild? row30328Orientation.signs box30328_28_gram654_run0 0 0 0 5 (197871807443393) false = box30328_28_gram654_left := by decide +kernel

private def box30328_28_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram654_run0 0 0 0 5 (197871807443393) true).map Grid.toRows)
private def box30328_28_gram654_right : Option (Grid 12) := box30328_28_gram654_rightRows.map Grid.ofRows
private theorem box30328_28_gram654_right_eq : splitChild? row30328Orientation.signs box30328_28_gram654_run0 0 0 0 5 (197871807443393) true = box30328_28_gram654_right := by decide +kernel

private def box30328_28_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram654_left.bind (run row30328Orientation.signs 15 0x63b8b37663b8b37663706372a0726072b05232707210b1a571a5a1522150))).map Grid.toRows)
private def box30328_28_gram655_run0 : Option (Grid 12) := box30328_28_gram655_run0Rows.map Grid.ofRows
private theorem box30328_28_gram655_run0_eq : (box30328_28_gram654_left.bind (run row30328Orientation.signs 15 0x63b8b37663b8b37663706372a0726072b05232707210b1a571a5a1522150)) = box30328_28_gram655_run0 := by decide +kernel

private theorem box30328_28_gram655_run : box30328_28_gram654_left.bind (run row30328Orientation.signs 15 0x63b8b37663b8b37663706372a0726072b05232707210b1a571a5a1522150) = box30328_28_gram655_run0 :=
  box30328_28_gram655_run0_eq

private def box30328_28_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram655_run0 0 0 0 7 (85142843986937) false).map Grid.toRows)
private def box30328_28_gram655_left : Option (Grid 12) := box30328_28_gram655_leftRows.map Grid.ofRows
private theorem box30328_28_gram655_left_eq : splitChild? row30328Orientation.signs box30328_28_gram655_run0 0 0 0 7 (85142843986937) false = box30328_28_gram655_left := by decide +kernel

private def box30328_28_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram655_run0 0 0 0 7 (85142843986937) true).map Grid.toRows)
private def box30328_28_gram655_right : Option (Grid 12) := box30328_28_gram655_rightRows.map Grid.ofRows
private theorem box30328_28_gram655_right_eq : splitChild? row30328Orientation.signs box30328_28_gram655_run0 0 0 0 7 (85142843986937) true = box30328_28_gram655_right := by decide +kernel

private def box30328_28_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram655_left.bind (run row30328Orientation.signs 32 0x7653658253828572827032708760725087307620531063b8b38782b672858673807360738752805282a072a0a8706370873063b8a8b782b686738073a07260728752805282a072a0b31063b882b6b37686738073b052a051637063b8a8b7b3768675b275a175876565723172a0726072b0716370327071207210))).map Grid.toRows)
private def box30328_28_gram656_run0 : Option (Grid 12) := box30328_28_gram656_run0Rows.map Grid.ofRows
private theorem box30328_28_gram656_run0_eq : (box30328_28_gram655_left.bind (run row30328Orientation.signs 32 0x7653658253828572827032708760725087307620531063b8b38782b672858673807360738752805282a072a0a8706370873063b8a8b782b686738073a07260728752805282a072a0b31063b882b6b37686738073b052a051637063b8a8b7b3768675b275a175876565723172a0726072b0716370327071207210)) = box30328_28_gram656_run0 := by decide +kernel

private def box30328_28_gram656_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram656_run0.bind (run row30328Orientation.signs 29 0x7653658253828572827032708760725087307620531063b8b38782b672858673807360738752805282a072a0a8706370873063b8a8b782b68673))).map Grid.toRows)
private def box30328_28_gram656_run32 : Option (Grid 12) := box30328_28_gram656_run32Rows.map Grid.ofRows
private theorem box30328_28_gram656_run32_eq : (box30328_28_gram656_run0.bind (run row30328Orientation.signs 29 0x7653658253828572827032708760725087307620531063b8b38782b672858673807360738752805282a072a0a8706370873063b8a8b782b68673)) = box30328_28_gram656_run32 := by decide +kernel

private theorem box30328_28_gram656_run : box30328_28_gram655_left.bind (run row30328Orientation.signs 61 0x7653658253828572827032708760725087307620531063b8b38782b672858673807360738752805282a072a0a8706370873063b8a8b782b686738073a07260728752805282a072a0b31063b882b6b37686738073b052a051637063b8a8b7b3768675b275a175876565723172a0726072b0716370327071207210) = box30328_28_gram656_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x7653658253828572827032708760725087307620531063b8b38782b672858673807360738752805282a072a0a8706370873063b8a8b782b686738073a07260728752805282a072a0b31063b882b6b37686738073b052a051637063b8a8b7b3768675b275a175876565723172a0726072b0716370327071207210 box30328_28_gram656_run0_eq (box30328_28_gram656_run32_eq)

def box30328_28_gram656 : Tree 12 := .close 61 0x7653658253828572827032708760725087307620531063b8b38782b672858673807360738752805282a072a0a8706370873063b8a8b782b686738073a07260728752805282a072a0b31063b882b6b37686738073b052a051637063b8a8b7b3768675b275a175876565723172a0726072b0716370327071207210
private theorem box30328_28_gram656_checked : box30328_28_gram656.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram655_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram656_run (by decide +kernel)

private def box30328_28_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram655_right.bind (run row30328Orientation.signs 32 0x60b880b6b086867380736073b062605263708730652063b8b3768675876560738052605282a0652063b882b6b37686736073637063b8b3768673a072607272a063b8b3768673a07380736370))).map Grid.toRows)
private def box30328_28_gram657_run0 : Option (Grid 12) := box30328_28_gram657_run0Rows.map Grid.ofRows
private theorem box30328_28_gram657_run0_eq : (box30328_28_gram655_right.bind (run row30328Orientation.signs 32 0x60b880b6b086867380736073b062605263708730652063b8b3768675876560738052605282a0652063b882b6b37686736073637063b8b3768673a072607272a063b8b3768673a07380736370)) = box30328_28_gram657_run0 := by decide +kernel

private def box30328_28_gram657_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram657_run0.bind (run row30328Orientation.signs 6 0x60b880b6b086867380736073))).map Grid.toRows)
private def box30328_28_gram657_run32 : Option (Grid 12) := box30328_28_gram657_run32Rows.map Grid.ofRows
private theorem box30328_28_gram657_run32_eq : (box30328_28_gram657_run0.bind (run row30328Orientation.signs 6 0x60b880b6b086867380736073)) = box30328_28_gram657_run32 := by decide +kernel

private theorem box30328_28_gram657_run : box30328_28_gram655_right.bind (run row30328Orientation.signs 38 0x60b880b6b086867380736073b062605263708730652063b8b3768675876560738052605282a0652063b882b6b37686736073637063b8b3768673a072607272a063b8b3768673a07380736370) = box30328_28_gram657_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x60b880b6b086867380736073b062605263708730652063b8b3768675876560738052605282a0652063b882b6b37686736073637063b8b3768673a072607272a063b8b3768673a07380736370 box30328_28_gram657_run0_eq (box30328_28_gram657_run32_eq)

def box30328_28_gram657 : Tree 12 := .close 38 0x60b880b6b086867380736073b062605263708730652063b8b3768675876560738052605282a0652063b882b6b37686736073637063b8b3768673a072607272a063b8b3768673a07380736370
private theorem box30328_28_gram657_checked : box30328_28_gram657.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram655_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram657_run (by decide +kernel)

def box30328_28_gram655 : Tree 12 := .split 15 0x63b8b37663b8b37663706372a0726072b05232707210b1a571a5a1522150 0 7 (85142843986937) box30328_28_gram656 box30328_28_gram657
private theorem box30328_28_gram655_checked : box30328_28_gram655.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram654_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram655_run box30328_28_gram655_left_eq box30328_28_gram655_right_eq box30328_28_gram656_checked box30328_28_gram657_checked

private def box30328_28_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram654_right.bind (run row30328Orientation.signs 15 0x605265206052652060526520605265206052652071a5a152a05260522150))).map Grid.toRows)
private def box30328_28_gram658_run0 : Option (Grid 12) := box30328_28_gram658_run0Rows.map Grid.ofRows
private theorem box30328_28_gram658_run0_eq : (box30328_28_gram654_right.bind (run row30328Orientation.signs 15 0x605265206052652060526520605265206052652071a5a152a05260522150)) = box30328_28_gram658_run0 := by decide +kernel

private theorem box30328_28_gram658_run : box30328_28_gram654_right.bind (run row30328Orientation.signs 15 0x605265206052652060526520605265206052652071a5a152a05260522150) = box30328_28_gram658_run0 :=
  box30328_28_gram658_run0_eq

private def box30328_28_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram658_run0 0 0 0 7 (85142843986937) false).map Grid.toRows)
private def box30328_28_gram658_left : Option (Grid 12) := box30328_28_gram658_leftRows.map Grid.ofRows
private theorem box30328_28_gram658_left_eq : splitChild? row30328Orientation.signs box30328_28_gram658_run0 0 0 0 7 (85142843986937) false = box30328_28_gram658_left := by decide +kernel

private def box30328_28_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram658_run0 0 0 0 7 (85142843986937) true).map Grid.toRows)
private def box30328_28_gram658_right : Option (Grid 12) := box30328_28_gram658_rightRows.map Grid.ofRows
private theorem box30328_28_gram658_right_eq : splitChild? row30328Orientation.signs box30328_28_gram658_run0 0 0 0 7 (85142843986937) true = box30328_28_gram658_right := by decide +kernel

private def box30328_28_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram658_left.bind (run row30328Orientation.signs 16 0xb37663b8a3b782b6b376867363b8b37686758765807363706520637260727210))).map Grid.toRows)
private def box30328_28_gram659_run0 : Option (Grid 12) := box30328_28_gram659_run0Rows.map Grid.ofRows
private theorem box30328_28_gram659_run0_eq : (box30328_28_gram658_left.bind (run row30328Orientation.signs 16 0xb37663b8a3b782b6b376867363b8b37686758765807363706520637260727210)) = box30328_28_gram659_run0 := by decide +kernel

private theorem box30328_28_gram659_run : box30328_28_gram658_left.bind (run row30328Orientation.signs 16 0xb37663b8a3b782b6b376867363b8b37686758765807363706520637260727210) = box30328_28_gram659_run0 :=
  box30328_28_gram659_run0_eq

private def box30328_28_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram659_run0 0 0 5 7 (-119392572124969) false).map Grid.toRows)
private def box30328_28_gram659_left : Option (Grid 12) := box30328_28_gram659_leftRows.map Grid.ofRows
private theorem box30328_28_gram659_left_eq : splitChild? row30328Orientation.signs box30328_28_gram659_run0 0 0 5 7 (-119392572124969) false = box30328_28_gram659_left := by decide +kernel

private def box30328_28_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram659_run0 0 0 5 7 (-119392572124969) true).map Grid.toRows)
private def box30328_28_gram659_right : Option (Grid 12) := box30328_28_gram659_rightRows.map Grid.ofRows
private theorem box30328_28_gram659_right_eq : splitChild? row30328Orientation.signs box30328_28_gram659_run0 0 0 5 7 (-119392572124969) true = box30328_28_gram659_right := by decide +kernel

private def box30328_28_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram659_left.bind (run row30328Orientation.signs 32 0x763063a8a8b7a6b7a3b7b3767685867587656073605263708730652063b886738073607380a2a05182a063b8a8b782b6b376a2b5876586738073a152b25163708730652063b8b376a2b5b1a587658673807380a26072a152b25182a0721063b8a8b765b7b3a7a2b572b5b1a571a5ba7587658673))).map Grid.toRows)
private def box30328_28_gram660_run0 : Option (Grid 12) := box30328_28_gram660_run0Rows.map Grid.ofRows
private theorem box30328_28_gram660_run0_eq : (box30328_28_gram659_left.bind (run row30328Orientation.signs 32 0x763063a8a8b7a6b7a3b7b3767685867587656073605263708730652063b886738073607380a2a05182a063b8a8b782b6b376a2b5876586738073a152b25163708730652063b8b376a2b5b1a587658673807380a26072a152b25182a0721063b8a8b765b7b3a7a2b572b5b1a571a5ba7587658673)) = box30328_28_gram660_run0 := by decide +kernel

private def box30328_28_gram660_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram660_run0.bind (run row30328Orientation.signs 26 0x763063a8a8b7a6b7a3b7b3767685867587656073605263708730652063b886738073607380a2a05182a063b8a8b782b6b376a2b5))).map Grid.toRows)
private def box30328_28_gram660_run32 : Option (Grid 12) := box30328_28_gram660_run32Rows.map Grid.ofRows
private theorem box30328_28_gram660_run32_eq : (box30328_28_gram660_run0.bind (run row30328Orientation.signs 26 0x763063a8a8b7a6b7a3b7b3767685867587656073605263708730652063b886738073607380a2a05182a063b8a8b782b6b376a2b5)) = box30328_28_gram660_run32 := by decide +kernel

private theorem box30328_28_gram660_run : box30328_28_gram659_left.bind (run row30328Orientation.signs 58 0x763063a8a8b7a6b7a3b7b3767685867587656073605263708730652063b886738073607380a2a05182a063b8a8b782b6b376a2b5876586738073a152b25163708730652063b8b376a2b5b1a587658673807380a26072a152b25182a0721063b8a8b765b7b3a7a2b572b5b1a571a5ba7587658673) = box30328_28_gram660_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x763063a8a8b7a6b7a3b7b3767685867587656073605263708730652063b886738073607380a2a05182a063b8a8b782b6b376a2b5876586738073a152b25163708730652063b8b376a2b5b1a587658673807380a26072a152b25182a0721063b8a8b765b7b3a7a2b572b5b1a571a5ba7587658673 box30328_28_gram660_run0_eq (box30328_28_gram660_run32_eq)

def box30328_28_gram660 : Tree 12 := .close 58 0x763063a8a8b7a6b7a3b7b3767685867587656073605263708730652063b886738073607380a2a05182a063b8a8b782b6b376a2b5876586738073a152b25163708730652063b8b376a2b5b1a587658673807380a26072a152b25182a0721063b8a8b765b7b3a7a2b572b5b1a571a5ba7587658673
private theorem box30328_28_gram660_checked : box30328_28_gram660.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram659_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram660_run (by decide +kernel)

private def box30328_28_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram659_right.bind (run row30328Orientation.signs 31 0x632032a8a8b7a3b782b6b37676b586758765607363708730652063b8b37686738073607380a2607282a0721063b8a8b765b7b3a7a2b572b571a5ba758765))).map Grid.toRows)
private def box30328_28_gram661_run0 : Option (Grid 12) := box30328_28_gram661_run0Rows.map Grid.ofRows
private theorem box30328_28_gram661_run0_eq : (box30328_28_gram659_right.bind (run row30328Orientation.signs 31 0x632032a8a8b7a3b782b6b37676b586758765607363708730652063b8b37686738073607380a2607282a0721063b8a8b765b7b3a7a2b572b571a5ba758765)) = box30328_28_gram661_run0 := by decide +kernel

private theorem box30328_28_gram661_run : box30328_28_gram659_right.bind (run row30328Orientation.signs 31 0x632032a8a8b7a3b782b6b37676b586758765607363708730652063b8b37686738073607380a2607282a0721063b8a8b765b7b3a7a2b572b571a5ba758765) = box30328_28_gram661_run0 :=
  box30328_28_gram661_run0_eq

def box30328_28_gram661 : Tree 12 := .close 31 0x632032a8a8b7a3b782b6b37676b586758765607363708730652063b8b37686738073607380a2607282a0721063b8a8b765b7b3a7a2b572b571a5ba758765
private theorem box30328_28_gram661_checked : box30328_28_gram661.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram659_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram661_run (by decide +kernel)

def box30328_28_gram659 : Tree 12 := .split 16 0xb37663b8a3b782b6b376867363b8b37686758765807363706520637260727210 5 7 (-119392572124969) box30328_28_gram660 box30328_28_gram661
private theorem box30328_28_gram659_checked : box30328_28_gram659.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram658_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram659_run box30328_28_gram659_left_eq box30328_28_gram659_right_eq box30328_28_gram660_checked box30328_28_gram661_checked

private def box30328_28_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram658_right.bind (run row30328Orientation.signs 32 0xa820a8b782b686758765807387306520876586738073607380a2605282a0652063b8a8b782b6b3768765867360736370652063b8b37686738073607272a063b8b37686758765a0736370))).map Grid.toRows)
private def box30328_28_gram662_run0 : Option (Grid 12) := box30328_28_gram662_run0Rows.map Grid.ofRows
private theorem box30328_28_gram662_run0_eq : (box30328_28_gram658_right.bind (run row30328Orientation.signs 32 0xa820a8b782b686758765807387306520876586738073607380a2605282a0652063b8a8b782b6b3768765867360736370652063b8b37686738073607272a063b8b37686758765a0736370)) = box30328_28_gram662_run0 := by decide +kernel

private def box30328_28_gram662_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram662_run0.bind (run row30328Orientation.signs 5 0xa820a8b782b686758765))).map Grid.toRows)
private def box30328_28_gram662_run32 : Option (Grid 12) := box30328_28_gram662_run32Rows.map Grid.ofRows
private theorem box30328_28_gram662_run32_eq : (box30328_28_gram662_run0.bind (run row30328Orientation.signs 5 0xa820a8b782b686758765)) = box30328_28_gram662_run32 := by decide +kernel

private theorem box30328_28_gram662_run : box30328_28_gram658_right.bind (run row30328Orientation.signs 37 0xa820a8b782b686758765807387306520876586738073607380a2605282a0652063b8a8b782b6b3768765867360736370652063b8b37686738073607272a063b8b37686758765a0736370) = box30328_28_gram662_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0xa820a8b782b686758765807387306520876586738073607380a2605282a0652063b8a8b782b6b3768765867360736370652063b8b37686738073607272a063b8b37686758765a0736370 box30328_28_gram662_run0_eq (box30328_28_gram662_run32_eq)

def box30328_28_gram662 : Tree 12 := .close 37 0xa820a8b782b686758765807387306520876586738073607380a2605282a0652063b8a8b782b6b3768765867360736370652063b8b37686738073607272a063b8b37686758765a0736370
private theorem box30328_28_gram662_checked : box30328_28_gram662.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram658_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram662_run (by decide +kernel)

def box30328_28_gram658 : Tree 12 := .split 15 0x605265206052652060526520605265206052652071a5a152a05260522150 0 7 (85142843986937) box30328_28_gram659 box30328_28_gram662
private theorem box30328_28_gram658_checked : box30328_28_gram658.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram654_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram658_run box30328_28_gram658_left_eq box30328_28_gram658_right_eq box30328_28_gram659_checked box30328_28_gram662_checked

def box30328_28_gram654 : Tree 12 := .split 14 0x63a26372327072a6a2b572b5a8b7a6b765b7b3a7b2a6ba7586758765 0 5 (197871807443393) box30328_28_gram655 box30328_28_gram658
private theorem box30328_28_gram654_checked : box30328_28_gram654.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram653_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram654_run box30328_28_gram654_left_eq box30328_28_gram654_right_eq box30328_28_gram655_checked box30328_28_gram658_checked

private def box30328_28_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram653_right.bind (run row30328Orientation.signs 32 0x87608730763063b880b6b086b37686738073607387608730763063b8b3768073805282a06370876063b7b3a7807380a2a3726372b0523270a8b782b6a076a6b5a2b572b586758765a072605265b765a7b2a672b5ba75))).map Grid.toRows)
private def box30328_28_gram663_run0 : Option (Grid 12) := box30328_28_gram663_run0Rows.map Grid.ofRows
private theorem box30328_28_gram663_run0_eq : (box30328_28_gram653_right.bind (run row30328Orientation.signs 32 0x87608730763063b880b6b086b37686738073607387608730763063b8b3768073805282a06370876063b7b3a7807380a2a3726372b0523270a8b782b6a076a6b5a2b572b586758765a072605265b765a7b2a672b5ba75)) = box30328_28_gram663_run0 := by decide +kernel

private def box30328_28_gram663_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram663_run0.bind (run row30328Orientation.signs 11 0x87608730763063b880b6b086b3768673807360738760))).map Grid.toRows)
private def box30328_28_gram663_run32 : Option (Grid 12) := box30328_28_gram663_run32Rows.map Grid.ofRows
private theorem box30328_28_gram663_run32_eq : (box30328_28_gram663_run0.bind (run row30328Orientation.signs 11 0x87608730763063b880b6b086b3768673807360738760)) = box30328_28_gram663_run32 := by decide +kernel

private theorem box30328_28_gram663_run : box30328_28_gram653_right.bind (run row30328Orientation.signs 43 0x87608730763063b880b6b086b37686738073607387608730763063b8b3768073805282a06370876063b7b3a7807380a2a3726372b0523270a8b782b6a076a6b5a2b572b586758765a072605265b765a7b2a672b5ba75) = box30328_28_gram663_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x87608730763063b880b6b086b37686738073607387608730763063b8b3768073805282a06370876063b7b3a7807380a2a3726372b0523270a8b782b6a076a6b5a2b572b586758765a072605265b765a7b2a672b5ba75 box30328_28_gram663_run0_eq (box30328_28_gram663_run32_eq)

def box30328_28_gram663 : Tree 12 := .close 43 0x87608730763063b880b6b086b37686738073607387608730763063b8b3768073805282a06370876063b7b3a7807380a2a3726372b0523270a8b782b6a076a6b5a2b572b586758765a072605265b765a7b2a672b5ba75
private theorem box30328_28_gram663_checked : box30328_28_gram663.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram653_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram663_run (by decide +kernel)

def box30328_28_gram653 : Tree 12 := .split 0 0x0 5 7 (-110072460114927) box30328_28_gram654 box30328_28_gram663
private theorem box30328_28_gram653_checked : box30328_28_gram653.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram652_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram653_run box30328_28_gram653_left_eq box30328_28_gram653_right_eq box30328_28_gram654_checked box30328_28_gram663_checked

private def box30328_28_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram652_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_28_gram664_run0 : Option (Grid 12) := box30328_28_gram664_run0Rows.map Grid.ofRows
private theorem box30328_28_gram664_run0_eq : (box30328_28_gram652_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_28_gram664_run0 := by decide +kernel

private theorem box30328_28_gram664_run : box30328_28_gram652_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_28_gram664_run0 :=
  box30328_28_gram664_run0_eq

private def box30328_28_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram664_run0 0 0 5 7 (-110072460114927) false).map Grid.toRows)
private def box30328_28_gram664_left : Option (Grid 12) := box30328_28_gram664_leftRows.map Grid.ofRows
private theorem box30328_28_gram664_left_eq : splitChild? row30328Orientation.signs box30328_28_gram664_run0 0 0 5 7 (-110072460114927) false = box30328_28_gram664_left := by decide +kernel

private def box30328_28_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram664_run0 0 0 5 7 (-110072460114927) true).map Grid.toRows)
private def box30328_28_gram664_right : Option (Grid 12) := box30328_28_gram664_rightRows.map Grid.ofRows
private theorem box30328_28_gram664_right_eq : splitChild? row30328Orientation.signs box30328_28_gram664_run0 0 0 5 7 (-110072460114927) true = box30328_28_gram664_right := by decide +kernel

private def box30328_28_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram664_left.bind (run row30328Orientation.signs 27 0x63b882b6b376867363b8b37663b8b3766370a2b5a87586758765807363a26372a05260523270a8b765b7b3a7b2a6a8b5a2b572b5ba75))).map Grid.toRows)
private def box30328_28_gram665_run0 : Option (Grid 12) := box30328_28_gram665_run0Rows.map Grid.ofRows
private theorem box30328_28_gram665_run0_eq : (box30328_28_gram664_left.bind (run row30328Orientation.signs 27 0x63b882b6b376867363b8b37663b8b3766370a2b5a87586758765807363a26372a05260523270a8b765b7b3a7b2a6a8b5a2b572b5ba75)) = box30328_28_gram665_run0 := by decide +kernel

private theorem box30328_28_gram665_run : box30328_28_gram664_left.bind (run row30328Orientation.signs 27 0x63b882b6b376867363b8b37663b8b3766370a2b5a87586758765807363a26372a05260523270a8b765b7b3a7b2a6a8b5a2b572b5ba75) = box30328_28_gram665_run0 :=
  box30328_28_gram665_run0_eq

private def box30328_28_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram665_run0 0 0 0 5 (197871807443393) false).map Grid.toRows)
private def box30328_28_gram665_left : Option (Grid 12) := box30328_28_gram665_leftRows.map Grid.ofRows
private theorem box30328_28_gram665_left_eq : splitChild? row30328Orientation.signs box30328_28_gram665_run0 0 0 0 5 (197871807443393) false = box30328_28_gram665_left := by decide +kernel

private def box30328_28_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram665_run0 0 0 0 5 (197871807443393) true).map Grid.toRows)
private def box30328_28_gram665_right : Option (Grid 12) := box30328_28_gram665_rightRows.map Grid.ofRows
private theorem box30328_28_gram665_right_eq : splitChild? row30328Orientation.signs box30328_28_gram665_run0 0 0 0 5 (197871807443393) true = box30328_28_gram665_right := by decide +kernel

private def box30328_28_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram665_left.bind (run row30328Orientation.signs 17 0x807380a2a8b782b686758765873065206073805282a063b882b6b376867363706052))).map Grid.toRows)
private def box30328_28_gram666_run0 : Option (Grid 12) := box30328_28_gram666_run0Rows.map Grid.ofRows
private theorem box30328_28_gram666_run0_eq : (box30328_28_gram665_left.bind (run row30328Orientation.signs 17 0x807380a2a8b782b686758765873065206073805282a063b882b6b376867363706052)) = box30328_28_gram666_run0 := by decide +kernel

private theorem box30328_28_gram666_run : box30328_28_gram665_left.bind (run row30328Orientation.signs 17 0x807380a2a8b782b686758765873065206073805282a063b882b6b376867363706052) = box30328_28_gram666_run0 :=
  box30328_28_gram666_run0_eq

def box30328_28_gram666 : Tree 12 := .close 17 0x807380a2a8b782b686758765873065206073805282a063b882b6b376867363706052
private theorem box30328_28_gram666_checked : box30328_28_gram666.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram665_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram666_run (by decide +kernel)

private def box30328_28_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram665_right.bind (run row30328Orientation.signs 32 0x7086807676858675876580736073605287b08730652063b8b37686738073607380a2605287b082a0652063b8a8b782b6b3768673807380a287b082a0637063b8a8b782b6b376b0a58765867380a2a05260526520))).map Grid.toRows)
private def box30328_28_gram667_run0 : Option (Grid 12) := box30328_28_gram667_run0Rows.map Grid.ofRows
private theorem box30328_28_gram667_run0_eq : (box30328_28_gram665_right.bind (run row30328Orientation.signs 32 0x7086807676858675876580736073605287b08730652063b8b37686738073607380a2605287b082a0652063b8a8b782b6b3768673807380a287b082a0637063b8a8b782b6b376b0a58765867380a2a05260526520)) = box30328_28_gram667_run0 := by decide +kernel

private def box30328_28_gram667_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram667_run0.bind (run row30328Orientation.signs 10 0x7086807676858675876580736073605287b08730))).map Grid.toRows)
private def box30328_28_gram667_run32 : Option (Grid 12) := box30328_28_gram667_run32Rows.map Grid.ofRows
private theorem box30328_28_gram667_run32_eq : (box30328_28_gram667_run0.bind (run row30328Orientation.signs 10 0x7086807676858675876580736073605287b08730)) = box30328_28_gram667_run32 := by decide +kernel

private theorem box30328_28_gram667_run : box30328_28_gram665_right.bind (run row30328Orientation.signs 42 0x7086807676858675876580736073605287b08730652063b8b37686738073607380a2605287b082a0652063b8a8b782b6b3768673807380a287b082a0637063b8a8b782b6b376b0a58765867380a2a05260526520) = box30328_28_gram667_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x7086807676858675876580736073605287b08730652063b8b37686738073607380a2605287b082a0652063b8a8b782b6b3768673807380a287b082a0637063b8a8b782b6b376b0a58765867380a2a05260526520 box30328_28_gram667_run0_eq (box30328_28_gram667_run32_eq)

def box30328_28_gram667 : Tree 12 := .close 42 0x7086807676858675876580736073605287b08730652063b8b37686738073607380a2605287b082a0652063b8a8b782b6b3768673807380a287b082a0637063b8a8b782b6b376b0a58765867380a2a05260526520
private theorem box30328_28_gram667_checked : box30328_28_gram667.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram665_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram667_run (by decide +kernel)

def box30328_28_gram665 : Tree 12 := .split 27 0x63b882b6b376867363b8b37663b8b3766370a2b5a87586758765807363a26372a05260523270a8b765b7b3a7b2a6a8b5a2b572b5ba75 0 5 (197871807443393) box30328_28_gram666 box30328_28_gram667
private theorem box30328_28_gram665_checked : box30328_28_gram665.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram664_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram665_run box30328_28_gram665_left_eq box30328_28_gram665_right_eq box30328_28_gram666_checked box30328_28_gram667_checked

private def box30328_28_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram664_right.bind (run row30328Orientation.signs 14 0x763063b8b3a7b376a376637063726052327065b765a772b5ba758675))).map Grid.toRows)
private def box30328_28_gram668_run0 : Option (Grid 12) := box30328_28_gram668_run0Rows.map Grid.ofRows
private theorem box30328_28_gram668_run0_eq : (box30328_28_gram664_right.bind (run row30328Orientation.signs 14 0x763063b8b3a7b376a376637063726052327065b765a772b5ba758675)) = box30328_28_gram668_run0 := by decide +kernel

private theorem box30328_28_gram668_run : box30328_28_gram664_right.bind (run row30328Orientation.signs 14 0x763063b8b3a7b376a376637063726052327065b765a772b5ba758675) = box30328_28_gram668_run0 :=
  box30328_28_gram668_run0_eq

def box30328_28_gram668 : Tree 12 := .close 14 0x763063b8b3a7b376a376637063726052327065b765a772b5ba758675
private theorem box30328_28_gram668_checked : box30328_28_gram668.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram664_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram668_run (by decide +kernel)

def box30328_28_gram664 : Tree 12 := .split 1 0xa073 5 7 (-110072460114927) box30328_28_gram665 box30328_28_gram668
private theorem box30328_28_gram664_checked : box30328_28_gram664.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram652_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram664_run box30328_28_gram664_left_eq box30328_28_gram664_right_eq box30328_28_gram665_checked box30328_28_gram668_checked

def box30328_28_gram652 : Tree 12 := .split 0 0x0 0 7 (96415740332583) box30328_28_gram653 box30328_28_gram664
private theorem box30328_28_gram652_checked : box30328_28_gram652.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram644_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram652_run box30328_28_gram652_left_eq box30328_28_gram652_right_eq box30328_28_gram653_checked box30328_28_gram664_checked

def box30328_28_gram644 : Tree 12 := .split 6 0xb2a672a68765a6b765b7ba75 0 5 (186598911097747) box30328_28_gram645 box30328_28_gram652
private theorem box30328_28_gram644_checked : box30328_28_gram644.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram643_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram644_run box30328_28_gram644_left_eq box30328_28_gram644_right_eq box30328_28_gram645_checked box30328_28_gram652_checked

private def box30328_28_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram643_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_28_gram669_run0 : Option (Grid 12) := box30328_28_gram669_run0Rows.map Grid.ofRows
private theorem box30328_28_gram669_run0_eq : (box30328_28_gram643_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_28_gram669_run0 := by decide +kernel

private theorem box30328_28_gram669_run : box30328_28_gram643_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_28_gram669_run0 :=
  box30328_28_gram669_run0_eq

def box30328_28_gram669 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_28_gram669_checked : box30328_28_gram669.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram643_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram669_run (by decide +kernel)

def box30328_28_gram643 : Tree 12 := .split 1 0xa073 5 7 (-91432236094843) box30328_28_gram644 box30328_28_gram669
theorem box30328_28_gram643_checked : box30328_28_gram643.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram625_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram643_run box30328_28_gram643_left_eq box30328_28_gram643_right_eq box30328_28_gram644_checked box30328_28_gram669_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

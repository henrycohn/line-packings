module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

/-! # Gram checks for row 30328 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_24_gram364_run : box30328_24_gram363_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram363_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram363_left

private def box30328_24_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram363_left 0 0 5 7 (-146494155052863) false).map Grid.toRows)
private def box30328_24_gram364_left : Option (Grid 12) := box30328_24_gram364_leftRows.map Grid.ofRows
private theorem box30328_24_gram364_left_eq : splitChild? row30328Orientation.signs box30328_24_gram363_left 0 0 5 7 (-146494155052863) false = box30328_24_gram364_left := by decide +kernel

private def box30328_24_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram363_left 0 0 5 7 (-146494155052863) true).map Grid.toRows)
private def box30328_24_gram364_right : Option (Grid 12) := box30328_24_gram364_rightRows.map Grid.ofRows
private theorem box30328_24_gram364_right_eq : splitChild? row30328Orientation.signs box30328_24_gram363_left 0 0 5 7 (-146494155052863) true = box30328_24_gram364_right := by decide +kernel

private def box30328_24_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram364_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_24_gram365_run0 : Option (Grid 12) := box30328_24_gram365_run0Rows.map Grid.ofRows
private theorem box30328_24_gram365_run0_eq : (box30328_24_gram364_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_24_gram365_run0 := by decide +kernel

private theorem box30328_24_gram365_run : box30328_24_gram364_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_24_gram365_run0 :=
  box30328_24_gram365_run0_eq

private def box30328_24_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram365_run0 0 0 0 5 (197042227569503) false).map Grid.toRows)
private def box30328_24_gram365_left : Option (Grid 12) := box30328_24_gram365_leftRows.map Grid.ofRows
private theorem box30328_24_gram365_left_eq : splitChild? row30328Orientation.signs box30328_24_gram365_run0 0 0 0 5 (197042227569503) false = box30328_24_gram365_left := by decide +kernel

private def box30328_24_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram365_run0 0 0 0 5 (197042227569503) true).map Grid.toRows)
private def box30328_24_gram365_right : Option (Grid 12) := box30328_24_gram365_rightRows.map Grid.ofRows
private theorem box30328_24_gram365_right_eq : splitChild? row30328Orientation.signs box30328_24_gram365_run0 0 0 0 5 (197042227569503) true = box30328_24_gram365_right := by decide +kernel

private def box30328_24_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram365_left.bind (run row30328Orientation.signs 32 0xa07272b1a051a1b071b0b2a072a0ba70a270b1702170a072b05272b170b1b271b071a05171b0b17021707210a2b572b571a5b275a175a172b052b2717120721072b571a5a152b2512150))).map Grid.toRows)
private def box30328_24_gram366_run0 : Option (Grid 12) := box30328_24_gram366_run0Rows.map Grid.ofRows
private theorem box30328_24_gram366_run0_eq : (box30328_24_gram365_left.bind (run row30328Orientation.signs 32 0xa07272b1a051a1b071b0b2a072a0ba70a270b1702170a072b05272b170b1b271b071a05171b0b17021707210a2b572b571a5b275a175a172b052b2717120721072b571a5a152b2512150)) = box30328_24_gram366_run0 := by decide +kernel

private def box30328_24_gram366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram366_run0.bind (run row30328Orientation.signs 5 0xa07272b1a051a1b071b0))).map Grid.toRows)
private def box30328_24_gram366_run32 : Option (Grid 12) := box30328_24_gram366_run32Rows.map Grid.ofRows
private theorem box30328_24_gram366_run32_eq : (box30328_24_gram366_run0.bind (run row30328Orientation.signs 5 0xa07272b1a051a1b071b0)) = box30328_24_gram366_run32 := by decide +kernel

private theorem box30328_24_gram366_run : box30328_24_gram365_left.bind (run row30328Orientation.signs 37 0xa07272b1a051a1b071b0b2a072a0ba70a270b1702170a072b05272b170b1b271b071a05171b0b17021707210a2b572b571a5b275a175a172b052b2717120721072b571a5a152b2512150) = box30328_24_gram366_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0xa07272b1a051a1b071b0b2a072a0ba70a270b1702170a072b05272b170b1b271b071a05171b0b17021707210a2b572b571a5b275a175a172b052b2717120721072b571a5a152b2512150 box30328_24_gram366_run0_eq (box30328_24_gram366_run32_eq)

def box30328_24_gram366 : Tree 12 := .close 37 0xa07272b1a051a1b071b0b2a072a0ba70a270b1702170a072b05272b170b1b271b071a05171b0b17021707210a2b572b571a5b275a175a172b052b2717120721072b571a5a152b2512150
private theorem box30328_24_gram366_checked : box30328_24_gram366.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram365_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram366_run (by decide +kernel)

private def box30328_24_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram365_right.bind (run row30328Orientation.signs 32 0xb052b271b071b261726172a02170716061a9b1a570a2a672a172917261726072a051a1b071b072a0a670a2b597a2a0726072b052b271b071a051ba21a1b071b061b072a0a2b5b1a5a172a0726072b052b271b071a051ba21a1b071b02170721092a6a2b572b5b1a571a5a172a072b052b271b071a0517120721072b571a5a152b052b2512150))).map Grid.toRows)
private def box30328_24_gram367_run0 : Option (Grid 12) := box30328_24_gram367_run0Rows.map Grid.ofRows
private theorem box30328_24_gram367_run0_eq : (box30328_24_gram365_right.bind (run row30328Orientation.signs 32 0xb052b271b071b261726172a02170716061a9b1a570a2a672a172917261726072a051a1b071b072a0a670a2b597a2a0726072b052b271b071a051ba21a1b071b061b072a0a2b5b1a5a172a0726072b052b271b071a051ba21a1b071b02170721092a6a2b572b5b1a571a5a172a072b052b271b071a0517120721072b571a5a152b052b2512150)) = box30328_24_gram367_run0 := by decide +kernel

private def box30328_24_gram367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram367_run0.bind (run row30328Orientation.signs 32 0xb052b271b071b261726172a02170716061a9b1a570a2a672a172917261726072a051a1b071b072a0a670a2b597a2a0726072b052b271b071a051ba21a1b071b061b072a0a2b5))).map Grid.toRows)
private def box30328_24_gram367_run32 : Option (Grid 12) := box30328_24_gram367_run32Rows.map Grid.ofRows
private theorem box30328_24_gram367_run32_eq : (box30328_24_gram367_run0.bind (run row30328Orientation.signs 32 0xb052b271b071b261726172a02170716061a9b1a570a2a672a172917261726072a051a1b071b072a0a670a2b597a2a0726072b052b271b071a051ba21a1b071b061b072a0a2b5)) = box30328_24_gram367_run32 := by decide +kernel

private def box30328_24_gram367_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram367_run32.bind (run row30328Orientation.signs 3 0xb052b271b071))).map Grid.toRows)
private def box30328_24_gram367_run64 : Option (Grid 12) := box30328_24_gram367_run64Rows.map Grid.ofRows
private theorem box30328_24_gram367_run64_eq : (box30328_24_gram367_run32.bind (run row30328Orientation.signs 3 0xb052b271b071)) = box30328_24_gram367_run64 := by decide +kernel

private theorem box30328_24_gram367_run : box30328_24_gram365_right.bind (run row30328Orientation.signs 67 0xb052b271b071b261726172a02170716061a9b1a570a2a672a172917261726072a051a1b071b072a0a670a2b597a2a0726072b052b271b071a051ba21a1b071b061b072a0a2b5b1a5a172a0726072b052b271b071a051ba21a1b071b02170721092a6a2b572b5b1a571a5a172a072b052b271b071a0517120721072b571a5a152b052b2512150) = box30328_24_gram367_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0xb052b271b071b261726172a02170716061a9b1a570a2a672a172917261726072a051a1b071b072a0a670a2b597a2a0726072b052b271b071a051ba21a1b071b061b072a0a2b5b1a5a172a0726072b052b271b071a051ba21a1b071b02170721092a6a2b572b5b1a571a5a172a072b052b271b071a0517120721072b571a5a152b052b2512150 box30328_24_gram367_run0_eq (run_from_eq row30328Orientation.signs 32 3 0xb052b271b071b261726172a02170716061a9b1a570a2a672a172917261726072a051a1b071b072a0a670a2b597a2a0726072b052b271b071a051ba21a1b071b061b072a0a2b5 box30328_24_gram367_run32_eq (box30328_24_gram367_run64_eq))

def box30328_24_gram367 : Tree 12 := .close 67 0xb052b271b071b261726172a02170716061a9b1a570a2a672a172917261726072a051a1b071b072a0a670a2b597a2a0726072b052b271b071a051ba21a1b071b061b072a0a2b5b1a5a172a0726072b052b271b071a051ba21a1b071b02170721092a6a2b572b5b1a571a5a172a072b052b271b071a0517120721072b571a5a152b052b2512150
private theorem box30328_24_gram367_checked : box30328_24_gram367.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram365_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram367_run (by decide +kernel)

def box30328_24_gram365 : Tree 12 := .split 1 0xba75 0 5 (197042227569503) box30328_24_gram366 box30328_24_gram367
private theorem box30328_24_gram365_checked : box30328_24_gram365.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram364_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram365_run box30328_24_gram365_left_eq box30328_24_gram365_right_eq box30328_24_gram366_checked box30328_24_gram367_checked

private def box30328_24_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram364_right.bind (run row30328Orientation.signs 6 0x712072b5b2a6a6b771a5ba75))).map Grid.toRows)
private def box30328_24_gram368_run0 : Option (Grid 12) := box30328_24_gram368_run0Rows.map Grid.ofRows
private theorem box30328_24_gram368_run0_eq : (box30328_24_gram364_right.bind (run row30328Orientation.signs 6 0x712072b5b2a6a6b771a5ba75)) = box30328_24_gram368_run0 := by decide +kernel

private theorem box30328_24_gram368_run : box30328_24_gram364_right.bind (run row30328Orientation.signs 6 0x712072b5b2a6a6b771a5ba75) = box30328_24_gram368_run0 :=
  box30328_24_gram368_run0_eq

private def box30328_24_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram368_run0 0 0 0 5 (197042227569503) false).map Grid.toRows)
private def box30328_24_gram368_left : Option (Grid 12) := box30328_24_gram368_leftRows.map Grid.ofRows
private theorem box30328_24_gram368_left_eq : splitChild? row30328Orientation.signs box30328_24_gram368_run0 0 0 0 5 (197042227569503) false = box30328_24_gram368_left := by decide +kernel

private def box30328_24_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram368_run0 0 0 0 5 (197042227569503) true).map Grid.toRows)
private def box30328_24_gram368_right : Option (Grid 12) := box30328_24_gram368_rightRows.map Grid.ofRows
private theorem box30328_24_gram368_right_eq : splitChild? row30328Orientation.signs box30328_24_gram368_run0 0 0 0 5 (197042227569503) true = box30328_24_gram368_right := by decide +kernel

private def box30328_24_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram368_left.bind (run row30328Orientation.signs 4 0x2170725071502150))).map Grid.toRows)
private def box30328_24_gram369_run0 : Option (Grid 12) := box30328_24_gram369_run0Rows.map Grid.ofRows
private theorem box30328_24_gram369_run0_eq : (box30328_24_gram368_left.bind (run row30328Orientation.signs 4 0x2170725071502150)) = box30328_24_gram369_run0 := by decide +kernel

private theorem box30328_24_gram369_run : box30328_24_gram368_left.bind (run row30328Orientation.signs 4 0x2170725071502150) = box30328_24_gram369_run0 :=
  box30328_24_gram369_run0_eq

def box30328_24_gram369 : Tree 12 := .close 4 0x2170725071502150
private theorem box30328_24_gram369_checked : box30328_24_gram369.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram368_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram369_run (by decide +kernel)

private def box30328_24_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram368_right.bind (run row30328Orientation.signs 32 0x61a9a1729172617271b061b072a0a6702170a2b597a2a6726072b052b271b071a051721092a6a2b572b5b1a571a5a175b052b27172512170712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_24_gram370_run0 : Option (Grid 12) := box30328_24_gram370_run0Rows.map Grid.ofRows
private theorem box30328_24_gram370_run0_eq : (box30328_24_gram368_right.bind (run row30328Orientation.signs 32 0x61a9a1729172617271b061b072a0a6702170a2b597a2a6726072b052b271b071a051721092a6a2b572b5b1a571a5a175b052b27172512170712072b571a5a152b2512150)) = box30328_24_gram370_run0 := by decide +kernel

private def box30328_24_gram370_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram370_run0.bind (run row30328Orientation.signs 2 0x61a9a172))).map Grid.toRows)
private def box30328_24_gram370_run32 : Option (Grid 12) := box30328_24_gram370_run32Rows.map Grid.ofRows
private theorem box30328_24_gram370_run32_eq : (box30328_24_gram370_run0.bind (run row30328Orientation.signs 2 0x61a9a172)) = box30328_24_gram370_run32 := by decide +kernel

private theorem box30328_24_gram370_run : box30328_24_gram368_right.bind (run row30328Orientation.signs 34 0x61a9a1729172617271b061b072a0a6702170a2b597a2a6726072b052b271b071a051721092a6a2b572b5b1a571a5a175b052b27172512170712072b571a5a152b2512150) = box30328_24_gram370_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x61a9a1729172617271b061b072a0a6702170a2b597a2a6726072b052b271b071a051721092a6a2b572b5b1a571a5a175b052b27172512170712072b571a5a152b2512150 box30328_24_gram370_run0_eq (box30328_24_gram370_run32_eq)

def box30328_24_gram370 : Tree 12 := .close 34 0x61a9a1729172617271b061b072a0a6702170a2b597a2a6726072b052b271b071a051721092a6a2b572b5b1a571a5a175b052b27172512170712072b571a5a152b2512150
private theorem box30328_24_gram370_checked : box30328_24_gram370.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram368_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram370_run (by decide +kernel)

def box30328_24_gram368 : Tree 12 := .split 6 0x712072b5b2a6a6b771a5ba75 0 5 (197042227569503) box30328_24_gram369 box30328_24_gram370
private theorem box30328_24_gram368_checked : box30328_24_gram368.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram364_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram368_run box30328_24_gram368_left_eq box30328_24_gram368_right_eq box30328_24_gram369_checked box30328_24_gram370_checked

def box30328_24_gram364 : Tree 12 := .split 0 0x0 5 7 (-146494155052863) box30328_24_gram365 box30328_24_gram368
theorem box30328_24_gram364_checked : box30328_24_gram364.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram363_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram364_run box30328_24_gram364_left_eq box30328_24_gram364_right_eq box30328_24_gram365_checked box30328_24_gram368_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

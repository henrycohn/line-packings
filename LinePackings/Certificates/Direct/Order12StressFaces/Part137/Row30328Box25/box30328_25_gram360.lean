module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_25_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram344_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_25_gram360_run0 : Option (Grid 12) := box30328_25_gram360_run0Rows.map Grid.ofRows
private theorem box30328_25_gram360_run0_eq : (box30328_25_gram344_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_25_gram360_run0 := by decide +kernel

private theorem box30328_25_gram360_run : box30328_25_gram344_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_25_gram360_run0 :=
  box30328_25_gram360_run0_eq

private def box30328_25_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram360_run0 0 0 0 7 (49816930048273) false).map Grid.toRows)
private def box30328_25_gram360_left : Option (Grid 12) := box30328_25_gram360_leftRows.map Grid.ofRows
private theorem box30328_25_gram360_left_eq : splitChild? row30328Orientation.signs box30328_25_gram360_run0 0 0 0 7 (49816930048273) false = box30328_25_gram360_left := by decide +kernel

private def box30328_25_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram360_run0 0 0 0 7 (49816930048273) true).map Grid.toRows)
private def box30328_25_gram360_right : Option (Grid 12) := box30328_25_gram360_rightRows.map Grid.ofRows
private theorem box30328_25_gram360_right_eq : splitChild? row30328Orientation.signs box30328_25_gram360_run0 0 0 0 7 (49816930048273) true = box30328_25_gram360_right := by decide +kernel

private theorem box30328_25_gram361_run : box30328_25_gram360_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram360_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram360_left

private def box30328_25_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram360_left 0 0 5 7 (-188082736438698) false).map Grid.toRows)
private def box30328_25_gram361_left : Option (Grid 12) := box30328_25_gram361_leftRows.map Grid.ofRows
private theorem box30328_25_gram361_left_eq : splitChild? row30328Orientation.signs box30328_25_gram360_left 0 0 5 7 (-188082736438698) false = box30328_25_gram361_left := by decide +kernel

private def box30328_25_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram360_left 0 0 5 7 (-188082736438698) true).map Grid.toRows)
private def box30328_25_gram361_right : Option (Grid 12) := box30328_25_gram361_rightRows.map Grid.ofRows
private theorem box30328_25_gram361_right_eq : splitChild? row30328Orientation.signs box30328_25_gram360_left 0 0 5 7 (-188082736438698) true = box30328_25_gram361_right := by decide +kernel

private def box30328_25_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram361_left.bind (run row30328Orientation.signs 32 0x21baa2b5a0b5b1a5b0a5b0a290a26072a0b1ba2176b0a1b0b2a072a021ba92a6a2b5a0b5b1a5b0a5b0a26072a0b1ba21a6b0a1b0b2a072a021baa2b5a0b5b1a5b0a5b0a26072a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a672a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa0b5b0a5b0a2a0b1ba21a1b0b2a021baa0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a2a0b1b271b0717251ba21a1b072b5a0b571a5b0a5b0a2a172a0b1b271a05121ba72b5a1b5b2a571a5b0a5ba75a075a172b052b27172507150))).map Grid.toRows)
private def box30328_25_gram362_run0 : Option (Grid 12) := box30328_25_gram362_run0Rows.map Grid.ofRows
private theorem box30328_25_gram362_run0_eq : (box30328_25_gram361_left.bind (run row30328Orientation.signs 32 0x21baa2b5a0b5b1a5b0a5b0a290a26072a0b1ba2176b0a1b0b2a072a021ba92a6a2b5a0b5b1a5b0a5b0a26072a0b1ba21a6b0a1b0b2a072a021baa2b5a0b5b1a5b0a5b0a26072a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a672a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa0b5b0a5b0a2a0b1ba21a1b0b2a021baa0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a2a0b1b271b0717251ba21a1b072b5a0b571a5b0a5b0a2a172a0b1b271a05121ba72b5a1b5b2a571a5b0a5ba75a075a172b052b27172507150)) = box30328_25_gram362_run0 := by decide +kernel

private def box30328_25_gram362_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram362_run0.bind (run row30328Orientation.signs 32 0x21baa2b5a0b5b1a5b0a5b0a290a26072a0b1ba2176b0a1b0b2a072a021ba92a6a2b5a0b5b1a5b0a5b0a26072a0b1ba21a6b0a1b0b2a072a021baa2b5a0b5b1a5b0a5b0a26072a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a672a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa0b5b0a5b0a2a0b1ba21a1b0b2a021baa0b5b0a5b0a2a0b1))).map Grid.toRows)
private def box30328_25_gram362_run32 : Option (Grid 12) := box30328_25_gram362_run32Rows.map Grid.ofRows
private theorem box30328_25_gram362_run32_eq : (box30328_25_gram362_run0.bind (run row30328Orientation.signs 32 0x21baa2b5a0b5b1a5b0a5b0a290a26072a0b1ba2176b0a1b0b2a072a021ba92a6a2b5a0b5b1a5b0a5b0a26072a0b1ba21a6b0a1b0b2a072a021baa2b5a0b5b1a5b0a5b0a26072a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a672a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa0b5b0a5b0a2a0b1ba21a1b0b2a021baa0b5b0a5b0a2a0b1)) = box30328_25_gram362_run32 := by decide +kernel

private def box30328_25_gram362_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram362_run32.bind (run row30328Orientation.signs 32 0x21baa2b5a0b5b1a5b0a5b0a290a26072a0b1ba2176b0a1b0b2a072a021ba92a6a2b5a0b5b1a5b0a5b0a26072a0b1ba21a6b0a1b0b2a072a021baa2b5a0b5b1a5b0a5b0a26072a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5))).map Grid.toRows)
private def box30328_25_gram362_run64 : Option (Grid 12) := box30328_25_gram362_run64Rows.map Grid.ofRows
private theorem box30328_25_gram362_run64_eq : (box30328_25_gram362_run32.bind (run row30328Orientation.signs 32 0x21baa2b5a0b5b1a5b0a5b0a290a26072a0b1ba2176b0a1b0b2a072a021ba92a6a2b5a0b5b1a5b0a5b0a26072a0b1ba21a6b0a1b0b2a072a021baa2b5a0b5b1a5b0a5b0a26072a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5)) = box30328_25_gram362_run64 := by decide +kernel

private def box30328_25_gram362_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram362_run64.bind (run row30328Orientation.signs 29 0x21baa2b5a0b5b1a5b0a5b0a290a26072a0b1ba2176b0a1b0b2a072a021ba92a6a2b5a0b5b1a5b0a5b0a26072a0b1ba21a6b0a1b0b2a072a021ba))).map Grid.toRows)
private def box30328_25_gram362_run96 : Option (Grid 12) := box30328_25_gram362_run96Rows.map Grid.ofRows
private theorem box30328_25_gram362_run96_eq : (box30328_25_gram362_run64.bind (run row30328Orientation.signs 29 0x21baa2b5a0b5b1a5b0a5b0a290a26072a0b1ba2176b0a1b0b2a072a021ba92a6a2b5a0b5b1a5b0a5b0a26072a0b1ba21a6b0a1b0b2a072a021ba)) = box30328_25_gram362_run96 := by decide +kernel

private theorem box30328_25_gram362_run : box30328_25_gram361_left.bind (run row30328Orientation.signs 125 0x21baa2b5a0b5b1a5b0a5b0a290a26072a0b1ba2176b0a1b0b2a072a021ba92a6a2b5a0b5b1a5b0a5b0a26072a0b1ba21a6b0a1b0b2a072a021baa2b5a0b5b1a5b0a5b0a26072a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a672a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa0b5b0a5b0a2a0b1ba21a1b0b2a021baa0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a2a0b1b271b0717251ba21a1b072b5a0b571a5b0a5b0a2a172a0b1b271a05121ba72b5a1b5b2a571a5b0a5ba75a075a172b052b27172507150) = box30328_25_gram362_run96 :=
  run_from_eq row30328Orientation.signs 32 93 0x21baa2b5a0b5b1a5b0a5b0a290a26072a0b1ba2176b0a1b0b2a072a021ba92a6a2b5a0b5b1a5b0a5b0a26072a0b1ba21a6b0a1b0b2a072a021baa2b5a0b5b1a5b0a5b0a26072a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a672a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa0b5b0a5b0a2a0b1ba21a1b0b2a021baa0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a2a0b1b271b0717251ba21a1b072b5a0b571a5b0a5b0a2a172a0b1b271a05121ba72b5a1b5b2a571a5b0a5ba75a075a172b052b27172507150 box30328_25_gram362_run0_eq (run_from_eq row30328Orientation.signs 32 61 0x21baa2b5a0b5b1a5b0a5b0a290a26072a0b1ba2176b0a1b0b2a072a021ba92a6a2b5a0b5b1a5b0a5b0a26072a0b1ba21a6b0a1b0b2a072a021baa2b5a0b5b1a5b0a5b0a26072a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a672a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa0b5b0a5b0a2a0b1ba21a1b0b2a021baa0b5b0a5b0a2a0b1 box30328_25_gram362_run32_eq (run_from_eq row30328Orientation.signs 32 29 0x21baa2b5a0b5b1a5b0a5b0a290a26072a0b1ba2176b0a1b0b2a072a021ba92a6a2b5a0b5b1a5b0a5b0a26072a0b1ba21a6b0a1b0b2a072a021baa2b5a0b5b1a5b0a5b0a26072a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5 box30328_25_gram362_run64_eq (box30328_25_gram362_run96_eq)))

private def box30328_25_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram362_run96 0 0 0 5 (197249577080042) false).map Grid.toRows)
private def box30328_25_gram362_left : Option (Grid 12) := box30328_25_gram362_leftRows.map Grid.ofRows
private theorem box30328_25_gram362_left_eq : splitChild? row30328Orientation.signs box30328_25_gram362_run96 0 0 0 5 (197249577080042) false = box30328_25_gram362_left := by decide +kernel

private def box30328_25_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram362_run96 0 0 0 5 (197249577080042) true).map Grid.toRows)
private def box30328_25_gram362_right : Option (Grid 12) := box30328_25_gram362_rightRows.map Grid.ofRows
private theorem box30328_25_gram362_right_eq : splitChild? row30328Orientation.signs box30328_25_gram362_run96 0 0 0 5 (197249577080042) true = box30328_25_gram362_right := by decide +kernel

private def box30328_25_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram362_left.bind (run row30328Orientation.signs 32 0x71a2a1727152a2b1b261726176b0a1b0b2a072a021ba61a9a0b5b1a5b0a5ba7571a2b0a2a672a17261726072a2b172b1a0b1ba21a6b076b0a1b071b0b2a072a075ba21ba61a9a0b5b1a5b0a571a2b0a291726072a2b172b1a051ba21a6b076b0a1b071b097a0b2a072a02150))).map Grid.toRows)
private def box30328_25_gram363_run0 : Option (Grid 12) := box30328_25_gram363_run0Rows.map Grid.ofRows
private theorem box30328_25_gram363_run0_eq : (box30328_25_gram362_left.bind (run row30328Orientation.signs 32 0x71a2a1727152a2b1b261726176b0a1b0b2a072a021ba61a9a0b5b1a5b0a5ba7571a2b0a2a672a17261726072a2b172b1a0b1ba21a6b076b0a1b071b0b2a072a075ba21ba61a9a0b5b1a5b0a571a2b0a291726072a2b172b1a051ba21a6b076b0a1b071b097a0b2a072a02150)) = box30328_25_gram363_run0 := by decide +kernel

private def box30328_25_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram363_run0.bind (run row30328Orientation.signs 22 0x71a2a1727152a2b1b261726176b0a1b0b2a072a021ba61a9a0b5b1a5b0a5ba7571a2b0a2a672a17261726072))).map Grid.toRows)
private def box30328_25_gram363_run32 : Option (Grid 12) := box30328_25_gram363_run32Rows.map Grid.ofRows
private theorem box30328_25_gram363_run32_eq : (box30328_25_gram363_run0.bind (run row30328Orientation.signs 22 0x71a2a1727152a2b1b261726176b0a1b0b2a072a021ba61a9a0b5b1a5b0a5ba7571a2b0a2a672a17261726072)) = box30328_25_gram363_run32 := by decide +kernel

private theorem box30328_25_gram363_run : box30328_25_gram362_left.bind (run row30328Orientation.signs 54 0x71a2a1727152a2b1b261726176b0a1b0b2a072a021ba61a9a0b5b1a5b0a5ba7571a2b0a2a672a17261726072a2b172b1a0b1ba21a6b076b0a1b071b0b2a072a075ba21ba61a9a0b5b1a5b0a571a2b0a291726072a2b172b1a051ba21a6b076b0a1b071b097a0b2a072a02150) = box30328_25_gram363_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x71a2a1727152a2b1b261726176b0a1b0b2a072a021ba61a9a0b5b1a5b0a5ba7571a2b0a2a672a17261726072a2b172b1a0b1ba21a6b076b0a1b071b0b2a072a075ba21ba61a9a0b5b1a5b0a571a2b0a291726072a2b172b1a051ba21a6b076b0a1b071b097a0b2a072a02150 box30328_25_gram363_run0_eq (box30328_25_gram363_run32_eq)

def box30328_25_gram363 : Tree 12 := .close 54 0x71a2a1727152a2b1b261726176b0a1b0b2a072a021ba61a9a0b5b1a5b0a5ba7571a2b0a2a672a17261726072a2b172b1a0b1ba21a6b076b0a1b071b0b2a072a075ba21ba61a9a0b5b1a5b0a571a2b0a291726072a2b172b1a051ba21a6b076b0a1b071b097a0b2a072a02150
private theorem box30328_25_gram363_checked : box30328_25_gram363.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram362_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram363_run (by decide +kernel)

private def box30328_25_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram362_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram364_run0 : Option (Grid 12) := box30328_25_gram364_run0Rows.map Grid.ofRows
private theorem box30328_25_gram364_run0_eq : (box30328_25_gram362_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram364_run0 := by decide +kernel

private theorem box30328_25_gram364_run : box30328_25_gram362_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram364_run0 :=
  box30328_25_gram364_run0_eq

def box30328_25_gram364 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram364_checked : box30328_25_gram364.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram362_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram364_run (by decide +kernel)

def box30328_25_gram362 : Tree 12 := .split 125 0x21baa2b5a0b5b1a5b0a5b0a290a26072a0b1ba2176b0a1b0b2a072a021ba92a6a2b5a0b5b1a5b0a5b0a26072a0b1ba21a6b0a1b0b2a072a021baa2b5a0b5b1a5b0a5b0a26072a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a672a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa0b5b0a5b0a2a0b1ba21a1b0b2a021baa0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a2a0b1b271b0717251ba21a1b072b5a0b571a5b0a5b0a2a172a0b1b271a05121ba72b5a1b5b2a571a5b0a5ba75a075a172b052b27172507150 0 5 (197249577080042) box30328_25_gram363 box30328_25_gram364
private theorem box30328_25_gram362_checked : box30328_25_gram362.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram361_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram362_run box30328_25_gram362_left_eq box30328_25_gram362_right_eq box30328_25_gram363_checked box30328_25_gram364_checked

private def box30328_25_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram361_right.bind (run row30328Orientation.signs 32 0x92a6a2b5b1a5a672a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0217072b571a5a072b052b071a051a1b0b2a072a0712021ba72b571a5b0a2a072b071a051a1b0b2a072a0712072b571a5a072b052b071a051a1b0b2a072a0712021ba72b571a5a051a1b0b2a0a072b052a051a1b0b2a072a0a072b07172a071a5b0a5a072b052a051712021ba72b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_25_gram365_run0 : Option (Grid 12) := box30328_25_gram365_run0Rows.map Grid.ofRows
private theorem box30328_25_gram365_run0_eq : (box30328_25_gram361_right.bind (run row30328Orientation.signs 32 0x92a6a2b5b1a5a672a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0217072b571a5a072b052b071a051a1b0b2a072a0712021ba72b571a5b0a2a072b071a051a1b0b2a072a0712072b571a5a072b052b071a051a1b0b2a072a0712021ba72b571a5a051a1b0b2a0a072b052a051a1b0b2a072a0a072b07172a071a5b0a5a072b052a051712021ba72b5a1b5b2a5ba75)) = box30328_25_gram365_run0 := by decide +kernel

private def box30328_25_gram365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram365_run0.bind (run row30328Orientation.signs 32 0x92a6a2b5b1a5a672a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0217072b571a5a072b052b071a051a1b0b2a072a0712021ba72b571a5b0a2a072b071a051a1b0b2a072a0712072b571a5a072b052))).map Grid.toRows)
private def box30328_25_gram365_run32 : Option (Grid 12) := box30328_25_gram365_run32Rows.map Grid.ofRows
private theorem box30328_25_gram365_run32_eq : (box30328_25_gram365_run0.bind (run row30328Orientation.signs 32 0x92a6a2b5b1a5a672a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0217072b571a5a072b052b071a051a1b0b2a072a0712021ba72b571a5b0a2a072b071a051a1b0b2a072a0712072b571a5a072b052)) = box30328_25_gram365_run32 := by decide +kernel

private def box30328_25_gram365_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram365_run32.bind (run row30328Orientation.signs 32 0x92a6a2b5b1a5a672a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a072b052b071))).map Grid.toRows)
private def box30328_25_gram365_run64 : Option (Grid 12) := box30328_25_gram365_run64Rows.map Grid.ofRows
private theorem box30328_25_gram365_run64_eq : (box30328_25_gram365_run32.bind (run row30328Orientation.signs 32 0x92a6a2b5b1a5a672a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a072b052b071)) = box30328_25_gram365_run64 := by decide +kernel

private def box30328_25_gram365_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram365_run64.bind (run row30328Orientation.signs 8 0x92a6a2b5b1a5a672a072b052b071a051))).map Grid.toRows)
private def box30328_25_gram365_run96 : Option (Grid 12) := box30328_25_gram365_run96Rows.map Grid.ofRows
private theorem box30328_25_gram365_run96_eq : (box30328_25_gram365_run64.bind (run row30328Orientation.signs 8 0x92a6a2b5b1a5a672a072b052b071a051)) = box30328_25_gram365_run96 := by decide +kernel

private theorem box30328_25_gram365_run : box30328_25_gram361_right.bind (run row30328Orientation.signs 104 0x92a6a2b5b1a5a672a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0217072b571a5a072b052b071a051a1b0b2a072a0712021ba72b571a5b0a2a072b071a051a1b0b2a072a0712072b571a5a072b052b071a051a1b0b2a072a0712021ba72b571a5a051a1b0b2a0a072b052a051a1b0b2a072a0a072b07172a071a5b0a5a072b052a051712021ba72b5a1b5b2a5ba75) = box30328_25_gram365_run96 :=
  run_from_eq row30328Orientation.signs 32 72 0x92a6a2b5b1a5a672a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0217072b571a5a072b052b071a051a1b0b2a072a0712021ba72b571a5b0a2a072b071a051a1b0b2a072a0712072b571a5a072b052b071a051a1b0b2a072a0712021ba72b571a5a051a1b0b2a0a072b052a051a1b0b2a072a0a072b07172a071a5b0a5a072b052a051712021ba72b5a1b5b2a5ba75 box30328_25_gram365_run0_eq (run_from_eq row30328Orientation.signs 32 40 0x92a6a2b5b1a5a672a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0217072b571a5a072b052b071a051a1b0b2a072a0712021ba72b571a5b0a2a072b071a051a1b0b2a072a0712072b571a5a072b052 box30328_25_gram365_run32_eq (run_from_eq row30328Orientation.signs 32 8 0x92a6a2b5b1a5a672a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a072b052b071 box30328_25_gram365_run64_eq (box30328_25_gram365_run96_eq)))

private def box30328_25_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram365_run96 0 0 0 5 (197249577080042) false).map Grid.toRows)
private def box30328_25_gram365_left : Option (Grid 12) := box30328_25_gram365_leftRows.map Grid.ofRows
private theorem box30328_25_gram365_left_eq : splitChild? row30328Orientation.signs box30328_25_gram365_run96 0 0 0 5 (197249577080042) false = box30328_25_gram365_left := by decide +kernel

private def box30328_25_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram365_run96 0 0 0 5 (197249577080042) true).map Grid.toRows)
private def box30328_25_gram365_right : Option (Grid 12) := box30328_25_gram365_rightRows.map Grid.ofRows
private theorem box30328_25_gram365_right_eq : splitChild? row30328Orientation.signs box30328_25_gram365_run96 0 0 0 5 (197249577080042) true = box30328_25_gram365_right := by decide +kernel

private def box30328_25_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram365_left.bind (run row30328Orientation.signs 32 0x61a96172a6b076b0a1b072a0ba7061a9a6729172a0726072b052b271b071a051ba21a6b076b0a1b071b072a0ba70a270b17097a2a0726072b052b071a051ba21a1b071b0b2a072a02150))).map Grid.toRows)
private def box30328_25_gram366_run0 : Option (Grid 12) := box30328_25_gram366_run0Rows.map Grid.ofRows
private theorem box30328_25_gram366_run0_eq : (box30328_25_gram365_left.bind (run row30328Orientation.signs 32 0x61a96172a6b076b0a1b072a0ba7061a9a6729172a0726072b052b271b071a051ba21a6b076b0a1b071b072a0ba70a270b17097a2a0726072b052b071a051ba21a1b071b0b2a072a02150)) = box30328_25_gram366_run0 := by decide +kernel

private def box30328_25_gram366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram366_run0.bind (run row30328Orientation.signs 5 0x61a96172a6b076b0a1b0))).map Grid.toRows)
private def box30328_25_gram366_run32 : Option (Grid 12) := box30328_25_gram366_run32Rows.map Grid.ofRows
private theorem box30328_25_gram366_run32_eq : (box30328_25_gram366_run0.bind (run row30328Orientation.signs 5 0x61a96172a6b076b0a1b0)) = box30328_25_gram366_run32 := by decide +kernel

private theorem box30328_25_gram366_run : box30328_25_gram365_left.bind (run row30328Orientation.signs 37 0x61a96172a6b076b0a1b072a0ba7061a9a6729172a0726072b052b271b071a051ba21a6b076b0a1b071b072a0ba70a270b17097a2a0726072b052b071a051ba21a1b071b0b2a072a02150) = box30328_25_gram366_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x61a96172a6b076b0a1b072a0ba7061a9a6729172a0726072b052b271b071a051ba21a6b076b0a1b071b072a0ba70a270b17097a2a0726072b052b071a051ba21a1b071b0b2a072a02150 box30328_25_gram366_run0_eq (box30328_25_gram366_run32_eq)

def box30328_25_gram366 : Tree 12 := .close 37 0x61a96172a6b076b0a1b072a0ba7061a9a6729172a0726072b052b271b071a051ba21a6b076b0a1b071b072a0ba70a270b17097a2a0726072b052b071a051ba21a1b071b0b2a072a02150
private theorem box30328_25_gram366_checked : box30328_25_gram366.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram365_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram366_run (by decide +kernel)

private def box30328_25_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram365_right.bind (run row30328Orientation.signs 32 0x21ba61a9a2b5b1a5b0a29172a0726072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a597a2b0a2a072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072a0b1b071ba21a1b071b0b2a021baa2b5b1a5a072b071ba21a1b071b0b2a072a021baa072b052b071a051ba21a1b071b0b2a072a02150))).map Grid.toRows)
private def box30328_25_gram367_run0 : Option (Grid 12) := box30328_25_gram367_run0Rows.map Grid.ofRows
private theorem box30328_25_gram367_run0_eq : (box30328_25_gram365_right.bind (run row30328Orientation.signs 32 0x21ba61a9a2b5b1a5b0a29172a0726072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a597a2b0a2a072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072a0b1b071ba21a1b071b0b2a021baa2b5b1a5a072b071ba21a1b071b0b2a072a021baa072b052b071a051ba21a1b071b0b2a072a02150)) = box30328_25_gram367_run0 := by decide +kernel

private def box30328_25_gram367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram367_run0.bind (run row30328Orientation.signs 32 0x21ba61a9a2b5b1a5b0a29172a0726072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a597a2b0a2a072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072a0b1b071ba21a1b071b0b2a072a0))).map Grid.toRows)
private def box30328_25_gram367_run32 : Option (Grid 12) := box30328_25_gram367_run32Rows.map Grid.ofRows
private theorem box30328_25_gram367_run32_eq : (box30328_25_gram367_run0.bind (run row30328Orientation.signs 32 0x21ba61a9a2b5b1a5b0a29172a0726072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a597a2b0a2a072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072a0b1b071ba21a1b071b0b2a072a0)) = box30328_25_gram367_run32 := by decide +kernel

private def box30328_25_gram367_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram367_run32.bind (run row30328Orientation.signs 20 0x21ba61a9a2b5b1a5b0a29172a0726072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a597a2b0a2))).map Grid.toRows)
private def box30328_25_gram367_run64 : Option (Grid 12) := box30328_25_gram367_run64Rows.map Grid.ofRows
private theorem box30328_25_gram367_run64_eq : (box30328_25_gram367_run32.bind (run row30328Orientation.signs 20 0x21ba61a9a2b5b1a5b0a29172a0726072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a597a2b0a2)) = box30328_25_gram367_run64 := by decide +kernel

private theorem box30328_25_gram367_run : box30328_25_gram365_right.bind (run row30328Orientation.signs 84 0x21ba61a9a2b5b1a5b0a29172a0726072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a597a2b0a2a072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072a0b1b071ba21a1b071b0b2a021baa2b5b1a5a072b071ba21a1b071b0b2a072a021baa072b052b071a051ba21a1b071b0b2a072a02150) = box30328_25_gram367_run64 :=
  run_from_eq row30328Orientation.signs 32 52 0x21ba61a9a2b5b1a5b0a29172a0726072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a597a2b0a2a072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072a0b1b071ba21a1b071b0b2a021baa2b5b1a5a072b071ba21a1b071b0b2a072a021baa072b052b071a051ba21a1b071b0b2a072a02150 box30328_25_gram367_run0_eq (run_from_eq row30328Orientation.signs 32 20 0x21ba61a9a2b5b1a5b0a29172a0726072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a597a2b0a2a072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072a0b1b071ba21a1b071b0b2a072a0 box30328_25_gram367_run32_eq (box30328_25_gram367_run64_eq))

private def box30328_25_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram367_run64 0 0 0 7 (38475957199675) false).map Grid.toRows)
private def box30328_25_gram367_left : Option (Grid 12) := box30328_25_gram367_leftRows.map Grid.ofRows
private theorem box30328_25_gram367_left_eq : splitChild? row30328Orientation.signs box30328_25_gram367_run64 0 0 0 7 (38475957199675) false = box30328_25_gram367_left := by decide +kernel

private def box30328_25_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram367_run64 0 0 0 7 (38475957199675) true).map Grid.toRows)
private def box30328_25_gram367_right : Option (Grid 12) := box30328_25_gram367_rightRows.map Grid.ofRows
private theorem box30328_25_gram367_right_eq : splitChild? row30328Orientation.signs box30328_25_gram367_run64 0 0 0 7 (38475957199675) true = box30328_25_gram367_right := by decide +kernel

private def box30328_25_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram367_left.bind (run row30328Orientation.signs 11 0x61a9a672a172617272b1b27176b071b072a0a6702170))).map Grid.toRows)
private def box30328_25_gram368_run0 : Option (Grid 12) := box30328_25_gram368_run0Rows.map Grid.ofRows
private theorem box30328_25_gram368_run0_eq : (box30328_25_gram367_left.bind (run row30328Orientation.signs 11 0x61a9a672a172617272b1b27176b071b072a0a6702170)) = box30328_25_gram368_run0 := by decide +kernel

private theorem box30328_25_gram368_run : box30328_25_gram367_left.bind (run row30328Orientation.signs 11 0x61a9a672a172617272b1b27176b071b072a0a6702170) = box30328_25_gram368_run0 :=
  box30328_25_gram368_run0_eq

def box30328_25_gram368 : Tree 12 := .close 11 0x61a9a672a172617272b1b27176b071b072a0a6702170
private theorem box30328_25_gram368_checked : box30328_25_gram368.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram367_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram368_run (by decide +kernel)

private theorem box30328_25_gram369_run : box30328_25_gram367_right.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram367_right :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram367_right

private def box30328_25_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram367_right 0 0 5 7 (-177828829693727) false).map Grid.toRows)
private def box30328_25_gram369_left : Option (Grid 12) := box30328_25_gram369_leftRows.map Grid.ofRows
private theorem box30328_25_gram369_left_eq : splitChild? row30328Orientation.signs box30328_25_gram367_right 0 0 5 7 (-177828829693727) false = box30328_25_gram369_left := by decide +kernel

private def box30328_25_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram367_right 0 0 5 7 (-177828829693727) true).map Grid.toRows)
private def box30328_25_gram369_right : Option (Grid 12) := box30328_25_gram369_rightRows.map Grid.ofRows
private theorem box30328_25_gram369_right_eq : splitChild? row30328Orientation.signs box30328_25_gram367_right 0 0 5 7 (-177828829693727) true = box30328_25_gram369_right := by decide +kernel

private def box30328_25_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram369_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram370_run0 : Option (Grid 12) := box30328_25_gram370_run0Rows.map Grid.ofRows
private theorem box30328_25_gram370_run0_eq : (box30328_25_gram369_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram370_run0 := by decide +kernel

private theorem box30328_25_gram370_run : box30328_25_gram369_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram370_run0 :=
  box30328_25_gram370_run0_eq

def box30328_25_gram370 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram370_checked : box30328_25_gram370.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram369_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram370_run (by decide +kernel)

private def box30328_25_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram369_right.bind (run row30328Orientation.signs 12 0x61a9a1726172a6b021707120721021ba72b571a5b0a5ba75))).map Grid.toRows)
private def box30328_25_gram371_run0 : Option (Grid 12) := box30328_25_gram371_run0Rows.map Grid.ofRows
private theorem box30328_25_gram371_run0_eq : (box30328_25_gram369_right.bind (run row30328Orientation.signs 12 0x61a9a1726172a6b021707120721021ba72b571a5b0a5ba75)) = box30328_25_gram371_run0 := by decide +kernel

private theorem box30328_25_gram371_run : box30328_25_gram369_right.bind (run row30328Orientation.signs 12 0x61a9a1726172a6b021707120721021ba72b571a5b0a5ba75) = box30328_25_gram371_run0 :=
  box30328_25_gram371_run0_eq

def box30328_25_gram371 : Tree 12 := .close 12 0x61a9a1726172a6b021707120721021ba72b571a5b0a5ba75
private theorem box30328_25_gram371_checked : box30328_25_gram371.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram369_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram371_run (by decide +kernel)

def box30328_25_gram369 : Tree 12 := .split 0 0x0 5 7 (-177828829693727) box30328_25_gram370 box30328_25_gram371
private theorem box30328_25_gram369_checked : box30328_25_gram369.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram367_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram369_run box30328_25_gram369_left_eq box30328_25_gram369_right_eq box30328_25_gram370_checked box30328_25_gram371_checked

def box30328_25_gram367 : Tree 12 := .split 84 0x21ba61a9a2b5b1a5b0a29172a0726072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a597a2b0a2a072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072a0b1b071ba21a1b071b0b2a021baa2b5b1a5a072b071ba21a1b071b0b2a072a021baa072b052b071a051ba21a1b071b0b2a072a02150 0 7 (38475957199675) box30328_25_gram368 box30328_25_gram369
private theorem box30328_25_gram367_checked : box30328_25_gram367.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram365_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram367_run box30328_25_gram367_left_eq box30328_25_gram367_right_eq box30328_25_gram368_checked box30328_25_gram369_checked

def box30328_25_gram365 : Tree 12 := .split 104 0x92a6a2b5b1a5a672a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0217072b571a5a072b052b071a051a1b0b2a072a0712021ba72b571a5b0a2a072b071a051a1b0b2a072a0712072b571a5a072b052b071a051a1b0b2a072a0712021ba72b571a5a051a1b0b2a0a072b052a051a1b0b2a072a0a072b07172a071a5b0a5a072b052a051712021ba72b5a1b5b2a5ba75 0 5 (197249577080042) box30328_25_gram366 box30328_25_gram367
private theorem box30328_25_gram365_checked : box30328_25_gram365.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram361_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram365_run box30328_25_gram365_left_eq box30328_25_gram365_right_eq box30328_25_gram366_checked box30328_25_gram367_checked

def box30328_25_gram361 : Tree 12 := .split 0 0x0 5 7 (-188082736438698) box30328_25_gram362 box30328_25_gram365
private theorem box30328_25_gram361_checked : box30328_25_gram361.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram360_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram361_run box30328_25_gram361_left_eq box30328_25_gram361_right_eq box30328_25_gram362_checked box30328_25_gram365_checked

private theorem box30328_25_gram372_run : box30328_25_gram360_right.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram360_right :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram360_right

private def box30328_25_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram360_right 0 0 5 7 (-188082736438698) false).map Grid.toRows)
private def box30328_25_gram372_left : Option (Grid 12) := box30328_25_gram372_leftRows.map Grid.ofRows
private theorem box30328_25_gram372_left_eq : splitChild? row30328Orientation.signs box30328_25_gram360_right 0 0 5 7 (-188082736438698) false = box30328_25_gram372_left := by decide +kernel

private def box30328_25_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram360_right 0 0 5 7 (-188082736438698) true).map Grid.toRows)
private def box30328_25_gram372_right : Option (Grid 12) := box30328_25_gram372_rightRows.map Grid.ofRows
private theorem box30328_25_gram372_right_eq : splitChild? row30328Orientation.signs box30328_25_gram360_right 0 0 5 7 (-188082736438698) true = box30328_25_gram372_right := by decide +kernel

private def box30328_25_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram372_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram373_run0 : Option (Grid 12) := box30328_25_gram373_run0Rows.map Grid.ofRows
private theorem box30328_25_gram373_run0_eq : (box30328_25_gram372_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram373_run0 := by decide +kernel

private theorem box30328_25_gram373_run : box30328_25_gram372_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram373_run0 :=
  box30328_25_gram373_run0_eq

def box30328_25_gram373 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram373_checked : box30328_25_gram373.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram372_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram373_run (by decide +kernel)

private def box30328_25_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram372_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_25_gram374_run0 : Option (Grid 12) := box30328_25_gram374_run0Rows.map Grid.ofRows
private theorem box30328_25_gram374_run0_eq : (box30328_25_gram372_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_25_gram374_run0 := by decide +kernel

private theorem box30328_25_gram374_run : box30328_25_gram372_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_25_gram374_run0 :=
  box30328_25_gram374_run0_eq

private def box30328_25_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram374_run0 0 0 0 5 (197249577080042) false).map Grid.toRows)
private def box30328_25_gram374_left : Option (Grid 12) := box30328_25_gram374_leftRows.map Grid.ofRows
private theorem box30328_25_gram374_left_eq : splitChild? row30328Orientation.signs box30328_25_gram374_run0 0 0 0 5 (197249577080042) false = box30328_25_gram374_left := by decide +kernel

private def box30328_25_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram374_run0 0 0 0 5 (197249577080042) true).map Grid.toRows)
private def box30328_25_gram374_right : Option (Grid 12) := box30328_25_gram374_rightRows.map Grid.ofRows
private theorem box30328_25_gram374_right_eq : splitChild? row30328Orientation.signs box30328_25_gram374_run0 0 0 0 5 (197249577080042) true = box30328_25_gram374_right := by decide +kernel

private def box30328_25_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram374_left.bind (run row30328Orientation.signs 32 0x72a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a0b5b0a5a051a1727152b052b2717251ba2172b571a5a172b271725071502150))).map Grid.toRows)
private def box30328_25_gram375_run0 : Option (Grid 12) := box30328_25_gram375_run0Rows.map Grid.ofRows
private theorem box30328_25_gram375_run0_eq : (box30328_25_gram374_left.bind (run row30328Orientation.signs 32 0x72a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a0b5b0a5a051a1727152b052b2717251ba2172b571a5a172b271725071502150)) = box30328_25_gram375_run0 := by decide +kernel

private def box30328_25_gram375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram375_run0.bind (run row30328Orientation.signs 3 0x72a0a2b5a0b5))).map Grid.toRows)
private def box30328_25_gram375_run32 : Option (Grid 12) := box30328_25_gram375_run32Rows.map Grid.ofRows
private theorem box30328_25_gram375_run32_eq : (box30328_25_gram375_run0.bind (run row30328Orientation.signs 3 0x72a0a2b5a0b5)) = box30328_25_gram375_run32 := by decide +kernel

private theorem box30328_25_gram375_run : box30328_25_gram374_left.bind (run row30328Orientation.signs 35 0x72a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a0b5b0a5a051a1727152b052b2717251ba2172b571a5a172b271725071502150) = box30328_25_gram375_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x72a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a0b5b0a5a051a1727152b052b2717251ba2172b571a5a172b271725071502150 box30328_25_gram375_run0_eq (box30328_25_gram375_run32_eq)

private def box30328_25_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram375_run32 0 0 0 7 (61157902896870) false).map Grid.toRows)
private def box30328_25_gram375_left : Option (Grid 12) := box30328_25_gram375_leftRows.map Grid.ofRows
private theorem box30328_25_gram375_left_eq : splitChild? row30328Orientation.signs box30328_25_gram375_run32 0 0 0 7 (61157902896870) false = box30328_25_gram375_left := by decide +kernel

private def box30328_25_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram375_run32 0 0 0 7 (61157902896870) true).map Grid.toRows)
private def box30328_25_gram375_right : Option (Grid 12) := box30328_25_gram375_rightRows.map Grid.ofRows
private theorem box30328_25_gram375_right_eq : splitChild? row30328Orientation.signs box30328_25_gram375_run32 0 0 0 7 (61157902896870) true = box30328_25_gram375_right := by decide +kernel

private def box30328_25_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram375_left.bind (run row30328Orientation.signs 32 0x61848653538261728532643165b072a0438063703270316076308130652064a963b881b782b63285619480736073875386538253a482617260728052a832873285326532a051405164314231a1b071b072a0a6706370327031707630b31061a963b843b8a3b753b782b64296a2b5b1a543858673a853875382536172a0726072b05254a1b071a051ba21a6b0a1b071b0b2a072a06370b310531061a963b892a6a2b5b1a58653a482a67265729172a0726072b052a832b071a0514231ba21a370637032703170873031208073a8538753825397a2a6b0a1b071b0b2a072a0b3703270b3105310421063b84296a2b5b1a5a0726072b0528052b071a0514051ba21a1b071b0b2a072a0312082b692a6a2b5b1a586538253a072b052b071a051ba21a6b0a1b071b0b2a072a063703270652063b8a2b5b1a58673b3a2a0726072b052b071a051ba21a1b071b0b2a082a072a0b370a37063703270a8b782b6a2b5b1a58073a8538753a67265726372a172a0726072b052b271b071a051ba21a1b071b072a053703270))).map Grid.toRows)
private def box30328_25_gram376_run0 : Option (Grid 12) := box30328_25_gram376_run0Rows.map Grid.ofRows
private theorem box30328_25_gram376_run0_eq : (box30328_25_gram375_left.bind (run row30328Orientation.signs 32 0x61848653538261728532643165b072a0438063703270316076308130652064a963b881b782b63285619480736073875386538253a482617260728052a832873285326532a051405164314231a1b071b072a0a6706370327031707630b31061a963b843b8a3b753b782b64296a2b5b1a543858673a853875382536172a0726072b05254a1b071a051ba21a6b0a1b071b0b2a072a06370b310531061a963b892a6a2b5b1a58653a482a67265729172a0726072b052a832b071a0514231ba21a370637032703170873031208073a8538753825397a2a6b0a1b071b0b2a072a0b3703270b3105310421063b84296a2b5b1a5a0726072b0528052b071a0514051ba21a1b071b0b2a072a0312082b692a6a2b5b1a586538253a072b052b071a051ba21a6b0a1b071b0b2a072a063703270652063b8a2b5b1a58673b3a2a0726072b052b071a051ba21a1b071b0b2a082a072a0b370a37063703270a8b782b6a2b5b1a58073a8538753a67265726372a172a0726072b052b271b071a051ba21a1b071b072a053703270)) = box30328_25_gram376_run0 := by decide +kernel

private def box30328_25_gram376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram376_run0.bind (run row30328Orientation.signs 32 0x61848653538261728532643165b072a0438063703270316076308130652064a963b881b782b63285619480736073875386538253a482617260728052a832873285326532a051405164314231a1b071b072a0a6706370327031707630b31061a963b843b8a3b753b782b64296a2b5b1a543858673a853875382536172a0726072b05254a1b071a051ba21a6b0a1b071b0b2a072a06370b310531061a963b892a6a2b5b1a58653a482a67265729172a0726072b052a832b071a0514231ba21a370637032703170873031208073a8538753825397a2a6b0a1b071b0b2a072a0b3703270b3105310421063b84296a2b5b1a5a0726072b0528052b071a0514051ba21a1b071b0b2a072a0312082b692a6a2b5b1a586538253a072b052b071a051ba21a6b0a1b071b0b2a072a063703270652063b8a2b5b1a58673b3a2a0726072b052b071a051ba21))).map Grid.toRows)
private def box30328_25_gram376_run32 : Option (Grid 12) := box30328_25_gram376_run32Rows.map Grid.ofRows
private theorem box30328_25_gram376_run32_eq : (box30328_25_gram376_run0.bind (run row30328Orientation.signs 32 0x61848653538261728532643165b072a0438063703270316076308130652064a963b881b782b63285619480736073875386538253a482617260728052a832873285326532a051405164314231a1b071b072a0a6706370327031707630b31061a963b843b8a3b753b782b64296a2b5b1a543858673a853875382536172a0726072b05254a1b071a051ba21a6b0a1b071b0b2a072a06370b310531061a963b892a6a2b5b1a58653a482a67265729172a0726072b052a832b071a0514231ba21a370637032703170873031208073a8538753825397a2a6b0a1b071b0b2a072a0b3703270b3105310421063b84296a2b5b1a5a0726072b0528052b071a0514051ba21a1b071b0b2a072a0312082b692a6a2b5b1a586538253a072b052b071a051ba21a6b0a1b071b0b2a072a063703270652063b8a2b5b1a58673b3a2a0726072b052b071a051ba21)) = box30328_25_gram376_run32 := by decide +kernel

private def box30328_25_gram376_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram376_run32.bind (run row30328Orientation.signs 32 0x61848653538261728532643165b072a0438063703270316076308130652064a963b881b782b63285619480736073875386538253a482617260728052a832873285326532a051405164314231a1b071b072a0a6706370327031707630b31061a963b843b8a3b753b782b64296a2b5b1a543858673a853875382536172a0726072b05254a1b071a051ba21a6b0a1b071b0b2a072a06370b310531061a963b892a6a2b5b1a58653a482a67265729172a0726072b052a832b071a0514231ba21a370637032703170873031208073a8538753825397a2a6b0a1b071b0b2a072a0b3703270b3105310421063b84296a2b5b1a5a0726072b0528052b071a0514051ba21a1b071b0b2a0))).map Grid.toRows)
private def box30328_25_gram376_run64 : Option (Grid 12) := box30328_25_gram376_run64Rows.map Grid.ofRows
private theorem box30328_25_gram376_run64_eq : (box30328_25_gram376_run32.bind (run row30328Orientation.signs 32 0x61848653538261728532643165b072a0438063703270316076308130652064a963b881b782b63285619480736073875386538253a482617260728052a832873285326532a051405164314231a1b071b072a0a6706370327031707630b31061a963b843b8a3b753b782b64296a2b5b1a543858673a853875382536172a0726072b05254a1b071a051ba21a6b0a1b071b0b2a072a06370b310531061a963b892a6a2b5b1a58653a482a67265729172a0726072b052a832b071a0514231ba21a370637032703170873031208073a8538753825397a2a6b0a1b071b0b2a072a0b3703270b3105310421063b84296a2b5b1a5a0726072b0528052b071a0514051ba21a1b071b0b2a0)) = box30328_25_gram376_run64 := by decide +kernel

private def box30328_25_gram376_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram376_run64.bind (run row30328Orientation.signs 32 0x61848653538261728532643165b072a0438063703270316076308130652064a963b881b782b63285619480736073875386538253a482617260728052a832873285326532a051405164314231a1b071b072a0a6706370327031707630b31061a963b843b8a3b753b782b64296a2b5b1a543858673a853875382536172a0726072b05254a1b071a051ba21a6b0a1b071b0b2a072a06370b310531061a963b892a6a2b5b1a58653a482a67265729172a0726072b052a832b071a0514231ba21a370637032703170))).map Grid.toRows)
private def box30328_25_gram376_run96 : Option (Grid 12) := box30328_25_gram376_run96Rows.map Grid.ofRows
private theorem box30328_25_gram376_run96_eq : (box30328_25_gram376_run64.bind (run row30328Orientation.signs 32 0x61848653538261728532643165b072a0438063703270316076308130652064a963b881b782b63285619480736073875386538253a482617260728052a832873285326532a051405164314231a1b071b072a0a6706370327031707630b31061a963b843b8a3b753b782b64296a2b5b1a543858673a853875382536172a0726072b05254a1b071a051ba21a6b0a1b071b0b2a072a06370b310531061a963b892a6a2b5b1a58653a482a67265729172a0726072b052a832b071a0514231ba21a370637032703170)) = box30328_25_gram376_run96 := by decide +kernel

private def box30328_25_gram376_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram376_run96.bind (run row30328Orientation.signs 32 0x61848653538261728532643165b072a0438063703270316076308130652064a963b881b782b63285619480736073875386538253a482617260728052a832873285326532a051405164314231a1b071b072a0a6706370327031707630b31061a963b843b8a3b753b782b64296a2b5b1a543858673a853875382536172a0726072b05254a1b071))).map Grid.toRows)
private def box30328_25_gram376_run128 : Option (Grid 12) := box30328_25_gram376_run128Rows.map Grid.ofRows
private theorem box30328_25_gram376_run128_eq : (box30328_25_gram376_run96.bind (run row30328Orientation.signs 32 0x61848653538261728532643165b072a0438063703270316076308130652064a963b881b782b63285619480736073875386538253a482617260728052a832873285326532a051405164314231a1b071b072a0a6706370327031707630b31061a963b843b8a3b753b782b64296a2b5b1a543858673a853875382536172a0726072b05254a1b071)) = box30328_25_gram376_run128 := by decide +kernel

private def box30328_25_gram376_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram376_run128.bind (run row30328Orientation.signs 32 0x61848653538261728532643165b072a0438063703270316076308130652064a963b881b782b63285619480736073875386538253a482617260728052a832873285326532a051))).map Grid.toRows)
private def box30328_25_gram376_run160 : Option (Grid 12) := box30328_25_gram376_run160Rows.map Grid.ofRows
private theorem box30328_25_gram376_run160_eq : (box30328_25_gram376_run128.bind (run row30328Orientation.signs 32 0x61848653538261728532643165b072a0438063703270316076308130652064a963b881b782b63285619480736073875386538253a482617260728052a832873285326532a051)) = box30328_25_gram376_run160 := by decide +kernel

private def box30328_25_gram376_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram376_run160.bind (run row30328Orientation.signs 3 0x618486535382))).map Grid.toRows)
private def box30328_25_gram376_run192 : Option (Grid 12) := box30328_25_gram376_run192Rows.map Grid.ofRows
private theorem box30328_25_gram376_run192_eq : (box30328_25_gram376_run160.bind (run row30328Orientation.signs 3 0x618486535382)) = box30328_25_gram376_run192 := by decide +kernel

private theorem box30328_25_gram376_run : box30328_25_gram375_left.bind (run row30328Orientation.signs 195 0x61848653538261728532643165b072a0438063703270316076308130652064a963b881b782b63285619480736073875386538253a482617260728052a832873285326532a051405164314231a1b071b072a0a6706370327031707630b31061a963b843b8a3b753b782b64296a2b5b1a543858673a853875382536172a0726072b05254a1b071a051ba21a6b0a1b071b0b2a072a06370b310531061a963b892a6a2b5b1a58653a482a67265729172a0726072b052a832b071a0514231ba21a370637032703170873031208073a8538753825397a2a6b0a1b071b0b2a072a0b3703270b3105310421063b84296a2b5b1a5a0726072b0528052b071a0514051ba21a1b071b0b2a072a0312082b692a6a2b5b1a586538253a072b052b071a051ba21a6b0a1b071b0b2a072a063703270652063b8a2b5b1a58673b3a2a0726072b052b071a051ba21a1b071b0b2a082a072a0b370a37063703270a8b782b6a2b5b1a58073a8538753a67265726372a172a0726072b052b271b071a051ba21a1b071b072a053703270) = box30328_25_gram376_run192 :=
  run_from_eq row30328Orientation.signs 32 163 0x61848653538261728532643165b072a0438063703270316076308130652064a963b881b782b63285619480736073875386538253a482617260728052a832873285326532a051405164314231a1b071b072a0a6706370327031707630b31061a963b843b8a3b753b782b64296a2b5b1a543858673a853875382536172a0726072b05254a1b071a051ba21a6b0a1b071b0b2a072a06370b310531061a963b892a6a2b5b1a58653a482a67265729172a0726072b052a832b071a0514231ba21a370637032703170873031208073a8538753825397a2a6b0a1b071b0b2a072a0b3703270b3105310421063b84296a2b5b1a5a0726072b0528052b071a0514051ba21a1b071b0b2a072a0312082b692a6a2b5b1a586538253a072b052b071a051ba21a6b0a1b071b0b2a072a063703270652063b8a2b5b1a58673b3a2a0726072b052b071a051ba21a1b071b0b2a082a072a0b370a37063703270a8b782b6a2b5b1a58073a8538753a67265726372a172a0726072b052b271b071a051ba21a1b071b072a053703270 box30328_25_gram376_run0_eq (run_from_eq row30328Orientation.signs 32 131 0x61848653538261728532643165b072a0438063703270316076308130652064a963b881b782b63285619480736073875386538253a482617260728052a832873285326532a051405164314231a1b071b072a0a6706370327031707630b31061a963b843b8a3b753b782b64296a2b5b1a543858673a853875382536172a0726072b05254a1b071a051ba21a6b0a1b071b0b2a072a06370b310531061a963b892a6a2b5b1a58653a482a67265729172a0726072b052a832b071a0514231ba21a370637032703170873031208073a8538753825397a2a6b0a1b071b0b2a072a0b3703270b3105310421063b84296a2b5b1a5a0726072b0528052b071a0514051ba21a1b071b0b2a072a0312082b692a6a2b5b1a586538253a072b052b071a051ba21a6b0a1b071b0b2a072a063703270652063b8a2b5b1a58673b3a2a0726072b052b071a051ba21 box30328_25_gram376_run32_eq (run_from_eq row30328Orientation.signs 32 99 0x61848653538261728532643165b072a0438063703270316076308130652064a963b881b782b63285619480736073875386538253a482617260728052a832873285326532a051405164314231a1b071b072a0a6706370327031707630b31061a963b843b8a3b753b782b64296a2b5b1a543858673a853875382536172a0726072b05254a1b071a051ba21a6b0a1b071b0b2a072a06370b310531061a963b892a6a2b5b1a58653a482a67265729172a0726072b052a832b071a0514231ba21a370637032703170873031208073a8538753825397a2a6b0a1b071b0b2a072a0b3703270b3105310421063b84296a2b5b1a5a0726072b0528052b071a0514051ba21a1b071b0b2a0 box30328_25_gram376_run64_eq (run_from_eq row30328Orientation.signs 32 67 0x61848653538261728532643165b072a0438063703270316076308130652064a963b881b782b63285619480736073875386538253a482617260728052a832873285326532a051405164314231a1b071b072a0a6706370327031707630b31061a963b843b8a3b753b782b64296a2b5b1a543858673a853875382536172a0726072b05254a1b071a051ba21a6b0a1b071b0b2a072a06370b310531061a963b892a6a2b5b1a58653a482a67265729172a0726072b052a832b071a0514231ba21a370637032703170 box30328_25_gram376_run96_eq (run_from_eq row30328Orientation.signs 32 35 0x61848653538261728532643165b072a0438063703270316076308130652064a963b881b782b63285619480736073875386538253a482617260728052a832873285326532a051405164314231a1b071b072a0a6706370327031707630b31061a963b843b8a3b753b782b64296a2b5b1a543858673a853875382536172a0726072b05254a1b071 box30328_25_gram376_run128_eq (run_from_eq row30328Orientation.signs 32 3 0x61848653538261728532643165b072a0438063703270316076308130652064a963b881b782b63285619480736073875386538253a482617260728052a832873285326532a051 box30328_25_gram376_run160_eq (box30328_25_gram376_run192_eq))))))

def box30328_25_gram376 : Tree 12 := .close 195 0x61848653538261728532643165b072a0438063703270316076308130652064a963b881b782b63285619480736073875386538253a482617260728052a832873285326532a051405164314231a1b071b072a0a6706370327031707630b31061a963b843b8a3b753b782b64296a2b5b1a543858673a853875382536172a0726072b05254a1b071a051ba21a6b0a1b071b0b2a072a06370b310531061a963b892a6a2b5b1a58653a482a67265729172a0726072b052a832b071a0514231ba21a370637032703170873031208073a8538753825397a2a6b0a1b071b0b2a072a0b3703270b3105310421063b84296a2b5b1a5a0726072b0528052b071a0514051ba21a1b071b0b2a072a0312082b692a6a2b5b1a586538253a072b052b071a051ba21a6b0a1b071b0b2a072a063703270652063b8a2b5b1a58673b3a2a0726072b052b071a051ba21a1b071b0b2a082a072a0b370a37063703270a8b782b6a2b5b1a58073a8538753a67265726372a172a0726072b052b271b071a051ba21a1b071b072a053703270
private theorem box30328_25_gram376_checked : box30328_25_gram376.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram375_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram376_run (by decide +kernel)

private def box30328_25_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram375_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram377_run0 : Option (Grid 12) := box30328_25_gram377_run0Rows.map Grid.ofRows
private theorem box30328_25_gram377_run0_eq : (box30328_25_gram375_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram377_run0 := by decide +kernel

private theorem box30328_25_gram377_run : box30328_25_gram375_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram377_run0 :=
  box30328_25_gram377_run0_eq

def box30328_25_gram377 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram377_checked : box30328_25_gram377.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram375_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram377_run (by decide +kernel)

def box30328_25_gram375 : Tree 12 := .split 35 0x72a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a0b5b0a5a051a1727152b052b2717251ba2172b571a5a172b271725071502150 0 7 (61157902896870) box30328_25_gram376 box30328_25_gram377
private theorem box30328_25_gram375_checked : box30328_25_gram375.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram374_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram375_run box30328_25_gram375_left_eq box30328_25_gram375_right_eq box30328_25_gram376_checked box30328_25_gram377_checked

private def box30328_25_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram374_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram378_run0 : Option (Grid 12) := box30328_25_gram378_run0Rows.map Grid.ofRows
private theorem box30328_25_gram378_run0_eq : (box30328_25_gram374_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram378_run0 := by decide +kernel

private theorem box30328_25_gram378_run : box30328_25_gram374_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram378_run0 :=
  box30328_25_gram378_run0_eq

def box30328_25_gram378 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram378_checked : box30328_25_gram378.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram374_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram378_run (by decide +kernel)

def box30328_25_gram374 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (197249577080042) box30328_25_gram375 box30328_25_gram378
private theorem box30328_25_gram374_checked : box30328_25_gram374.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram372_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram374_run box30328_25_gram374_left_eq box30328_25_gram374_right_eq box30328_25_gram375_checked box30328_25_gram378_checked

def box30328_25_gram372 : Tree 12 := .split 0 0x0 5 7 (-188082736438698) box30328_25_gram373 box30328_25_gram374
private theorem box30328_25_gram372_checked : box30328_25_gram372.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram360_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram372_run box30328_25_gram372_left_eq box30328_25_gram372_right_eq box30328_25_gram373_checked box30328_25_gram374_checked

def box30328_25_gram360 : Tree 12 := .split 1 0x2150 0 7 (49816930048273) box30328_25_gram361 box30328_25_gram372
theorem box30328_25_gram360_checked : box30328_25_gram360.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram344_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram360_run box30328_25_gram360_left_eq box30328_25_gram360_right_eq box30328_25_gram361_checked box30328_25_gram372_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

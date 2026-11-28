module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

/-! # Gram checks for row 30328 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_26_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram370_right.bind (run row30328Orientation.signs 2 0x61202150))).map Grid.toRows)
private def box30328_26_gram390_run0 : Option (Grid 12) := box30328_26_gram390_run0Rows.map Grid.ofRows
private theorem box30328_26_gram390_run0_eq : (box30328_26_gram370_right.bind (run row30328Orientation.signs 2 0x61202150)) = box30328_26_gram390_run0 := by decide +kernel

private theorem box30328_26_gram390_run : box30328_26_gram370_right.bind (run row30328Orientation.signs 2 0x61202150) = box30328_26_gram390_run0 :=
  box30328_26_gram390_run0_eq

private def box30328_26_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram390_run0 0 0 0 7 (50318914074800) false).map Grid.toRows)
private def box30328_26_gram390_left : Option (Grid 12) := box30328_26_gram390_leftRows.map Grid.ofRows
private theorem box30328_26_gram390_left_eq : splitChild? row30328Orientation.signs box30328_26_gram390_run0 0 0 0 7 (50318914074800) false = box30328_26_gram390_left := by decide +kernel

private def box30328_26_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram390_run0 0 0 0 7 (50318914074800) true).map Grid.toRows)
private def box30328_26_gram390_right : Option (Grid 12) := box30328_26_gram390_rightRows.map Grid.ofRows
private theorem box30328_26_gram390_right_eq : splitChild? row30328Orientation.signs box30328_26_gram390_run0 0 0 0 7 (50318914074800) true = box30328_26_gram390_right := by decide +kernel

private theorem box30328_26_gram391_run : box30328_26_gram390_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram390_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram390_left

private def box30328_26_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram390_left 0 0 5 7 (-188398786697939) false).map Grid.toRows)
private def box30328_26_gram391_left : Option (Grid 12) := box30328_26_gram391_leftRows.map Grid.ofRows
private theorem box30328_26_gram391_left_eq : splitChild? row30328Orientation.signs box30328_26_gram390_left 0 0 5 7 (-188398786697939) false = box30328_26_gram391_left := by decide +kernel

private def box30328_26_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram390_left 0 0 5 7 (-188398786697939) true).map Grid.toRows)
private def box30328_26_gram391_right : Option (Grid 12) := box30328_26_gram391_rightRows.map Grid.ofRows
private theorem box30328_26_gram391_right_eq : splitChild? row30328Orientation.signs box30328_26_gram390_left 0 0 5 7 (-188398786697939) true = box30328_26_gram391_right := by decide +kernel

private def box30328_26_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram391_left.bind (run row30328Orientation.signs 32 0x21ba92a6a2b5a0b5b1a5b0a5b0a26072a0b1a1b0b2a072a0a2b5a0b5b1a5b0a5b0a2a0b1ba21a6b0a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a6726072a0b1ba21a1b0b2a072a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a0a2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa0b5b0a5b0a2a0b1ba21a1b0b2a072b5a0b5b0a5b0a2a0b1ba21a1b0b2a0a0b5b0a5b0a2a0b1b27172b571a5b0a2a172a0b1b271a051ba2121ba72b5b0a5ba75a075a172b052b27172507150))).map Grid.toRows)
private def box30328_26_gram392_run0 : Option (Grid 12) := box30328_26_gram392_run0Rows.map Grid.ofRows
private theorem box30328_26_gram392_run0_eq : (box30328_26_gram391_left.bind (run row30328Orientation.signs 32 0x21ba92a6a2b5a0b5b1a5b0a5b0a26072a0b1a1b0b2a072a0a2b5a0b5b1a5b0a5b0a2a0b1ba21a6b0a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a6726072a0b1ba21a1b0b2a072a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a0a2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa0b5b0a5b0a2a0b1ba21a1b0b2a072b5a0b5b0a5b0a2a0b1ba21a1b0b2a0a0b5b0a5b0a2a0b1b27172b571a5b0a2a172a0b1b271a051ba2121ba72b5b0a5ba75a075a172b052b27172507150)) = box30328_26_gram392_run0 := by decide +kernel

private def box30328_26_gram392_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram392_run0.bind (run row30328Orientation.signs 32 0x21ba92a6a2b5a0b5b1a5b0a5b0a26072a0b1a1b0b2a072a0a2b5a0b5b1a5b0a5b0a2a0b1ba21a6b0a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a6726072a0b1ba21a1b0b2a072a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a0a2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa0b5b0a5b0a2a0b1ba21a1b0))).map Grid.toRows)
private def box30328_26_gram392_run32 : Option (Grid 12) := box30328_26_gram392_run32Rows.map Grid.ofRows
private theorem box30328_26_gram392_run32_eq : (box30328_26_gram392_run0.bind (run row30328Orientation.signs 32 0x21ba92a6a2b5a0b5b1a5b0a5b0a26072a0b1a1b0b2a072a0a2b5a0b5b1a5b0a5b0a2a0b1ba21a6b0a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a6726072a0b1ba21a1b0b2a072a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a0a2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa0b5b0a5b0a2a0b1ba21a1b0)) = box30328_26_gram392_run32 := by decide +kernel

private def box30328_26_gram392_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram392_run32.bind (run row30328Orientation.signs 32 0x21ba92a6a2b5a0b5b1a5b0a5b0a26072a0b1a1b0b2a072a0a2b5a0b5b1a5b0a5b0a2a0b1ba21a6b0a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a6726072a0b1ba21a1b0b2a072a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5))).map Grid.toRows)
private def box30328_26_gram392_run64 : Option (Grid 12) := box30328_26_gram392_run64Rows.map Grid.ofRows
private theorem box30328_26_gram392_run64_eq : (box30328_26_gram392_run32.bind (run row30328Orientation.signs 32 0x21ba92a6a2b5a0b5b1a5b0a5b0a26072a0b1a1b0b2a072a0a2b5a0b5b1a5b0a5b0a2a0b1ba21a6b0a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a6726072a0b1ba21a1b0b2a072a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5)) = box30328_26_gram392_run64 := by decide +kernel

private def box30328_26_gram392_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram392_run64.bind (run row30328Orientation.signs 17 0x21ba92a6a2b5a0b5b1a5b0a5b0a26072a0b1a1b0b2a072a0a2b5a0b5b1a5b0a5b0a2))).map Grid.toRows)
private def box30328_26_gram392_run96 : Option (Grid 12) := box30328_26_gram392_run96Rows.map Grid.ofRows
private theorem box30328_26_gram392_run96_eq : (box30328_26_gram392_run64.bind (run row30328Orientation.signs 17 0x21ba92a6a2b5a0b5b1a5b0a5b0a26072a0b1a1b0b2a072a0a2b5a0b5b1a5b0a5b0a2)) = box30328_26_gram392_run96 := by decide +kernel

private theorem box30328_26_gram392_run : box30328_26_gram391_left.bind (run row30328Orientation.signs 113 0x21ba92a6a2b5a0b5b1a5b0a5b0a26072a0b1a1b0b2a072a0a2b5a0b5b1a5b0a5b0a2a0b1ba21a6b0a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a6726072a0b1ba21a1b0b2a072a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a0a2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa0b5b0a5b0a2a0b1ba21a1b0b2a072b5a0b5b0a5b0a2a0b1ba21a1b0b2a0a0b5b0a5b0a2a0b1b27172b571a5b0a2a172a0b1b271a051ba2121ba72b5b0a5ba75a075a172b052b27172507150) = box30328_26_gram392_run96 :=
  run_from_eq row30328Orientation.signs 32 81 0x21ba92a6a2b5a0b5b1a5b0a5b0a26072a0b1a1b0b2a072a0a2b5a0b5b1a5b0a5b0a2a0b1ba21a6b0a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a6726072a0b1ba21a1b0b2a072a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a0a2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa0b5b0a5b0a2a0b1ba21a1b0b2a072b5a0b5b0a5b0a2a0b1ba21a1b0b2a0a0b5b0a5b0a2a0b1b27172b571a5b0a2a172a0b1b271a051ba2121ba72b5b0a5ba75a075a172b052b27172507150 box30328_26_gram392_run0_eq (run_from_eq row30328Orientation.signs 32 49 0x21ba92a6a2b5a0b5b1a5b0a5b0a26072a0b1a1b0b2a072a0a2b5a0b5b1a5b0a5b0a2a0b1ba21a6b0a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a6726072a0b1ba21a1b0b2a072a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a0a2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa0b5b0a5b0a2a0b1ba21a1b0 box30328_26_gram392_run32_eq (run_from_eq row30328Orientation.signs 32 17 0x21ba92a6a2b5a0b5b1a5b0a5b0a26072a0b1a1b0b2a072a0a2b5a0b5b1a5b0a5b0a2a0b1ba21a6b0a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a6726072a0b1ba21a1b0b2a072a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5 box30328_26_gram392_run64_eq (box30328_26_gram392_run96_eq)))

private def box30328_26_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram392_run96 0 0 0 5 (197456956895869) false).map Grid.toRows)
private def box30328_26_gram392_left : Option (Grid 12) := box30328_26_gram392_leftRows.map Grid.ofRows
private theorem box30328_26_gram392_left_eq : splitChild? row30328Orientation.signs box30328_26_gram392_run96 0 0 0 5 (197456956895869) false = box30328_26_gram392_left := by decide +kernel

private def box30328_26_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram392_run96 0 0 0 5 (197456956895869) true).map Grid.toRows)
private def box30328_26_gram392_right : Option (Grid 12) := box30328_26_gram392_rightRows.map Grid.ofRows
private theorem box30328_26_gram392_right_eq : splitChild? row30328Orientation.signs box30328_26_gram392_run96 0 0 0 5 (197456956895869) true = box30328_26_gram392_right := by decide +kernel

private def box30328_26_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram392_left.bind (run row30328Orientation.signs 32 0x547074605460761065107410641064a961a940a974969076a0b570b5b0a5ba7565b297a271a2b0a290a270a2a67261726072a2b172b1a0b164a19271a4514051a6b076b0a1b071b097a0b2a072a075ba21ba61a992a6a0b5b1a5b0a5ba7571a2b0a290a2a672917261726072a2b172b1a0b154a1a451ba21a6b076b0a1b071b097a0b2a072a075ba21ba92a6a0b5b1a5b0a571a2b0a290a2a6726072a2b172b1a051ba21a6b0a1b071b0b2a072a02150))).map Grid.toRows)
private def box30328_26_gram393_run0 : Option (Grid 12) := box30328_26_gram393_run0Rows.map Grid.ofRows
private theorem box30328_26_gram393_run0_eq : (box30328_26_gram392_left.bind (run row30328Orientation.signs 32 0x547074605460761065107410641064a961a940a974969076a0b570b5b0a5ba7565b297a271a2b0a290a270a2a67261726072a2b172b1a0b164a19271a4514051a6b076b0a1b071b097a0b2a072a075ba21ba61a992a6a0b5b1a5b0a5ba7571a2b0a290a2a672917261726072a2b172b1a0b154a1a451ba21a6b076b0a1b071b097a0b2a072a075ba21ba92a6a0b5b1a5b0a571a2b0a290a2a6726072a2b172b1a051ba21a6b0a1b071b0b2a072a02150)) = box30328_26_gram393_run0 := by decide +kernel

private def box30328_26_gram393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram393_run0.bind (run row30328Orientation.signs 32 0x547074605460761065107410641064a961a940a974969076a0b570b5b0a5ba7565b297a271a2b0a290a270a2a67261726072a2b172b1a0b164a19271a4514051a6b076b0a1b071b097a0b2a072a075ba21ba61a992a6a0b5b1a5b0a5ba7571a2b0a290a2a672917261726072a2b172b1))).map Grid.toRows)
private def box30328_26_gram393_run32 : Option (Grid 12) := box30328_26_gram393_run32Rows.map Grid.ofRows
private theorem box30328_26_gram393_run32_eq : (box30328_26_gram393_run0.bind (run row30328Orientation.signs 32 0x547074605460761065107410641064a961a940a974969076a0b570b5b0a5ba7565b297a271a2b0a290a270a2a67261726072a2b172b1a0b164a19271a4514051a6b076b0a1b071b097a0b2a072a075ba21ba61a992a6a0b5b1a5b0a5ba7571a2b0a290a2a672917261726072a2b172b1)) = box30328_26_gram393_run32 := by decide +kernel

private def box30328_26_gram393_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram393_run32.bind (run row30328Orientation.signs 24 0x547074605460761065107410641064a961a940a974969076a0b570b5b0a5ba7565b297a271a2b0a290a270a2a6726172))).map Grid.toRows)
private def box30328_26_gram393_run64 : Option (Grid 12) := box30328_26_gram393_run64Rows.map Grid.ofRows
private theorem box30328_26_gram393_run64_eq : (box30328_26_gram393_run32.bind (run row30328Orientation.signs 24 0x547074605460761065107410641064a961a940a974969076a0b570b5b0a5ba7565b297a271a2b0a290a270a2a6726172)) = box30328_26_gram393_run64 := by decide +kernel

private theorem box30328_26_gram393_run : box30328_26_gram392_left.bind (run row30328Orientation.signs 88 0x547074605460761065107410641064a961a940a974969076a0b570b5b0a5ba7565b297a271a2b0a290a270a2a67261726072a2b172b1a0b164a19271a4514051a6b076b0a1b071b097a0b2a072a075ba21ba61a992a6a0b5b1a5b0a5ba7571a2b0a290a2a672917261726072a2b172b1a0b154a1a451ba21a6b076b0a1b071b097a0b2a072a075ba21ba92a6a0b5b1a5b0a571a2b0a290a2a6726072a2b172b1a051ba21a6b0a1b071b0b2a072a02150) = box30328_26_gram393_run64 :=
  run_from_eq row30328Orientation.signs 32 56 0x547074605460761065107410641064a961a940a974969076a0b570b5b0a5ba7565b297a271a2b0a290a270a2a67261726072a2b172b1a0b164a19271a4514051a6b076b0a1b071b097a0b2a072a075ba21ba61a992a6a0b5b1a5b0a5ba7571a2b0a290a2a672917261726072a2b172b1a0b154a1a451ba21a6b076b0a1b071b097a0b2a072a075ba21ba92a6a0b5b1a5b0a571a2b0a290a2a6726072a2b172b1a051ba21a6b0a1b071b0b2a072a02150 box30328_26_gram393_run0_eq (run_from_eq row30328Orientation.signs 32 24 0x547074605460761065107410641064a961a940a974969076a0b570b5b0a5ba7565b297a271a2b0a290a270a2a67261726072a2b172b1a0b164a19271a4514051a6b076b0a1b071b097a0b2a072a075ba21ba61a992a6a0b5b1a5b0a5ba7571a2b0a290a2a672917261726072a2b172b1 box30328_26_gram393_run32_eq (box30328_26_gram393_run64_eq))

def box30328_26_gram393 : Tree 12 := .close 88 0x547074605460761065107410641064a961a940a974969076a0b570b5b0a5ba7565b297a271a2b0a290a270a2a67261726072a2b172b1a0b164a19271a4514051a6b076b0a1b071b097a0b2a072a075ba21ba61a992a6a0b5b1a5b0a5ba7571a2b0a290a2a672917261726072a2b172b1a0b154a1a451ba21a6b076b0a1b071b097a0b2a072a075ba21ba92a6a0b5b1a5b0a571a2b0a290a2a6726072a2b172b1a051ba21a6b0a1b071b0b2a072a02150
private theorem box30328_26_gram393_checked : box30328_26_gram393.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram392_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram393_run (by decide +kernel)

private def box30328_26_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram392_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram394_run0 : Option (Grid 12) := box30328_26_gram394_run0Rows.map Grid.ofRows
private theorem box30328_26_gram394_run0_eq : (box30328_26_gram392_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram394_run0 := by decide +kernel

private theorem box30328_26_gram394_run : box30328_26_gram392_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram394_run0 :=
  box30328_26_gram394_run0_eq

def box30328_26_gram394 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram394_checked : box30328_26_gram394.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram392_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram394_run (by decide +kernel)

def box30328_26_gram392 : Tree 12 := .split 113 0x21ba92a6a2b5a0b5b1a5b0a5b0a26072a0b1a1b0b2a072a0a2b5a0b5b1a5b0a5b0a2a0b1ba21a6b0a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a6726072a0b1ba21a1b0b2a072a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a0a2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa2b5a0b5b1a5b0a5b0a2a0b1ba21a1b0b2a021baa0b5b0a5b0a2a0b1ba21a1b0b2a072b5a0b5b0a5b0a2a0b1ba21a1b0b2a0a0b5b0a5b0a2a0b1b27172b571a5b0a2a172a0b1b271a051ba2121ba72b5b0a5ba75a075a172b052b27172507150 0 5 (197456956895869) box30328_26_gram393 box30328_26_gram394
private theorem box30328_26_gram392_checked : box30328_26_gram392.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram391_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram392_run box30328_26_gram392_left_eq box30328_26_gram392_right_eq box30328_26_gram393_checked box30328_26_gram394_checked

private def box30328_26_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram391_right.bind (run row30328Orientation.signs 7 0x71a5b0a5a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_26_gram395_run0 : Option (Grid 12) := box30328_26_gram395_run0Rows.map Grid.ofRows
private theorem box30328_26_gram395_run0_eq : (box30328_26_gram391_right.bind (run row30328Orientation.signs 7 0x71a5b0a5a05172b5a1b5b2a5ba75)) = box30328_26_gram395_run0 := by decide +kernel

private theorem box30328_26_gram395_run : box30328_26_gram391_right.bind (run row30328Orientation.signs 7 0x71a5b0a5a05172b5a1b5b2a5ba75) = box30328_26_gram395_run0 :=
  box30328_26_gram395_run0_eq

private def box30328_26_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram395_run0 0 0 0 5 (197456956895869) false).map Grid.toRows)
private def box30328_26_gram395_left : Option (Grid 12) := box30328_26_gram395_leftRows.map Grid.ofRows
private theorem box30328_26_gram395_left_eq : splitChild? row30328Orientation.signs box30328_26_gram395_run0 0 0 0 5 (197456956895869) false = box30328_26_gram395_left := by decide +kernel

private def box30328_26_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram395_run0 0 0 0 5 (197456956895869) true).map Grid.toRows)
private def box30328_26_gram395_right : Option (Grid 12) := box30328_26_gram395_rightRows.map Grid.ofRows
private theorem box30328_26_gram395_right_eq : splitChild? row30328Orientation.signs box30328_26_gram395_run0 0 0 0 5 (197456956895869) true = box30328_26_gram395_right := by decide +kernel

private def box30328_26_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram395_left.bind (run row30328Orientation.signs 32 0x641064a961a940a990a790a6907697a270a260729271607197617261a451a05140517621a6b076b0a1b071b097a072a0ba70a61061a992a6a2b590a2a67291726172a0726072b05254a1b071a451a051ba21a6b076b0a1b071b097a0b2a072a0ba7092a6a2b590a2a672a0726072b052b271b071a051ba21a6b0a1b071b072a092a6a2b5b1a5a672a172a0726072b052a2b1b271b071a051ba21a1b071b072a0b17072b571a5a072b052b271b071a051ba21a1b07120721072b571a5a1b2a072b052b2a1b0717251a05171502150))).map Grid.toRows)
private def box30328_26_gram396_run0 : Option (Grid 12) := box30328_26_gram396_run0Rows.map Grid.ofRows
private theorem box30328_26_gram396_run0_eq : (box30328_26_gram395_left.bind (run row30328Orientation.signs 32 0x641064a961a940a990a790a6907697a270a260729271607197617261a451a05140517621a6b076b0a1b071b097a072a0ba70a61061a992a6a2b590a2a67291726172a0726072b05254a1b071a451a051ba21a6b076b0a1b071b097a0b2a072a0ba7092a6a2b590a2a672a0726072b052b271b071a051ba21a6b0a1b071b072a092a6a2b5b1a5a672a172a0726072b052a2b1b271b071a051ba21a1b071b072a0b17072b571a5a072b052b271b071a051ba21a1b07120721072b571a5a1b2a072b052b2a1b0717251a05171502150)) = box30328_26_gram396_run0 := by decide +kernel

private def box30328_26_gram396_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram396_run0.bind (run row30328Orientation.signs 32 0x641064a961a940a990a790a6907697a270a260729271607197617261a451a05140517621a6b076b0a1b071b097a072a0ba70a61061a992a6a2b590a2a67291726172a0726072b05254a1b071a451a051ba21a6b076b0a1b071b097a0b2a072a0ba7092a6a2b590a2a672a0726072b052b271b071a051ba21a6b0a1b071b072a092a6a2b5b1a5a672a172a0726072))).map Grid.toRows)
private def box30328_26_gram396_run32 : Option (Grid 12) := box30328_26_gram396_run32Rows.map Grid.ofRows
private theorem box30328_26_gram396_run32_eq : (box30328_26_gram396_run0.bind (run row30328Orientation.signs 32 0x641064a961a940a990a790a6907697a270a260729271607197617261a451a05140517621a6b076b0a1b071b097a072a0ba70a61061a992a6a2b590a2a67291726172a0726072b05254a1b071a451a051ba21a6b076b0a1b071b097a0b2a072a0ba7092a6a2b590a2a672a0726072b052b271b071a051ba21a6b0a1b071b072a092a6a2b5b1a5a672a172a0726072)) = box30328_26_gram396_run32 := by decide +kernel

private def box30328_26_gram396_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram396_run32.bind (run row30328Orientation.signs 32 0x641064a961a940a990a790a6907697a270a260729271607197617261a451a05140517621a6b076b0a1b071b097a072a0ba70a61061a992a6a2b590a2a67291726172a0726072b05254a1b071a451))).map Grid.toRows)
private def box30328_26_gram396_run64 : Option (Grid 12) := box30328_26_gram396_run64Rows.map Grid.ofRows
private theorem box30328_26_gram396_run64_eq : (box30328_26_gram396_run32.bind (run row30328Orientation.signs 32 0x641064a961a940a990a790a6907697a270a260729271607197617261a451a05140517621a6b076b0a1b071b097a072a0ba70a61061a992a6a2b590a2a67291726172a0726072b05254a1b071a451)) = box30328_26_gram396_run64 := by decide +kernel

private def box30328_26_gram396_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram396_run64.bind (run row30328Orientation.signs 7 0x641064a961a940a990a790a69076))).map Grid.toRows)
private def box30328_26_gram396_run96 : Option (Grid 12) := box30328_26_gram396_run96Rows.map Grid.ofRows
private theorem box30328_26_gram396_run96_eq : (box30328_26_gram396_run64.bind (run row30328Orientation.signs 7 0x641064a961a940a990a790a69076)) = box30328_26_gram396_run96 := by decide +kernel

private theorem box30328_26_gram396_run : box30328_26_gram395_left.bind (run row30328Orientation.signs 103 0x641064a961a940a990a790a6907697a270a260729271607197617261a451a05140517621a6b076b0a1b071b097a072a0ba70a61061a992a6a2b590a2a67291726172a0726072b05254a1b071a451a051ba21a6b076b0a1b071b097a0b2a072a0ba7092a6a2b590a2a672a0726072b052b271b071a051ba21a6b0a1b071b072a092a6a2b5b1a5a672a172a0726072b052a2b1b271b071a051ba21a1b071b072a0b17072b571a5a072b052b271b071a051ba21a1b07120721072b571a5a1b2a072b052b2a1b0717251a05171502150) = box30328_26_gram396_run96 :=
  run_from_eq row30328Orientation.signs 32 71 0x641064a961a940a990a790a6907697a270a260729271607197617261a451a05140517621a6b076b0a1b071b097a072a0ba70a61061a992a6a2b590a2a67291726172a0726072b05254a1b071a451a051ba21a6b076b0a1b071b097a0b2a072a0ba7092a6a2b590a2a672a0726072b052b271b071a051ba21a6b0a1b071b072a092a6a2b5b1a5a672a172a0726072b052a2b1b271b071a051ba21a1b071b072a0b17072b571a5a072b052b271b071a051ba21a1b07120721072b571a5a1b2a072b052b2a1b0717251a05171502150 box30328_26_gram396_run0_eq (run_from_eq row30328Orientation.signs 32 39 0x641064a961a940a990a790a6907697a270a260729271607197617261a451a05140517621a6b076b0a1b071b097a072a0ba70a61061a992a6a2b590a2a67291726172a0726072b05254a1b071a451a051ba21a6b076b0a1b071b097a0b2a072a0ba7092a6a2b590a2a672a0726072b052b271b071a051ba21a6b0a1b071b072a092a6a2b5b1a5a672a172a0726072 box30328_26_gram396_run32_eq (run_from_eq row30328Orientation.signs 32 7 0x641064a961a940a990a790a6907697a270a260729271607197617261a451a05140517621a6b076b0a1b071b097a072a0ba70a61061a992a6a2b590a2a67291726172a0726072b05254a1b071a451 box30328_26_gram396_run64_eq (box30328_26_gram396_run96_eq)))

def box30328_26_gram396 : Tree 12 := .close 103 0x641064a961a940a990a790a6907697a270a260729271607197617261a451a05140517621a6b076b0a1b071b097a072a0ba70a61061a992a6a2b590a2a67291726172a0726072b05254a1b071a451a051ba21a6b076b0a1b071b097a0b2a072a0ba7092a6a2b590a2a672a0726072b052b271b071a051ba21a6b0a1b071b072a092a6a2b5b1a5a672a172a0726072b052a2b1b271b071a051ba21a1b071b072a0b17072b571a5a072b052b271b071a051ba21a1b07120721072b571a5a1b2a072b052b2a1b0717251a05171502150
private theorem box30328_26_gram396_checked : box30328_26_gram396.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram395_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram396_run (by decide +kernel)

private def box30328_26_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram395_right.bind (run row30328Orientation.signs 32 0x21baa2b5b1a597a2b0a2a0726072a0b1b071ba21a1b071b0b2a072a021ba92a6a2b5b1a5b0a2a072a0b1b071ba21a6b0a1b071b0b2a072a021baa2b5b1a5b0a2a072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072b071a051ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa072b052a2b1b271b0717251a051ba21a1b072b5b1a2a0727152b052a2b1b271b0717251a05172b571a5a1727152b2717251ba2171502150))).map Grid.toRows)
private def box30328_26_gram397_run0 : Option (Grid 12) := box30328_26_gram397_run0Rows.map Grid.ofRows
private theorem box30328_26_gram397_run0_eq : (box30328_26_gram395_right.bind (run row30328Orientation.signs 32 0x21baa2b5b1a597a2b0a2a0726072a0b1b071ba21a1b071b0b2a072a021ba92a6a2b5b1a5b0a2a072a0b1b071ba21a6b0a1b071b0b2a072a021baa2b5b1a5b0a2a072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072b071a051ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa072b052a2b1b271b0717251a051ba21a1b072b5b1a2a0727152b052a2b1b271b0717251a05172b571a5a1727152b2717251ba2171502150)) = box30328_26_gram397_run0 := by decide +kernel

private def box30328_26_gram397_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram397_run0.bind (run row30328Orientation.signs 32 0x21baa2b5b1a597a2b0a2a0726072a0b1b071ba21a1b071b0b2a072a021ba92a6a2b5b1a5b0a2a072a0b1b071ba21a6b0a1b071b0b2a072a021baa2b5b1a5b0a2a072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072b071a051ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b0))).map Grid.toRows)
private def box30328_26_gram397_run32 : Option (Grid 12) := box30328_26_gram397_run32Rows.map Grid.ofRows
private theorem box30328_26_gram397_run32_eq : (box30328_26_gram397_run0.bind (run row30328Orientation.signs 32 0x21baa2b5b1a597a2b0a2a0726072a0b1b071ba21a1b071b0b2a072a021ba92a6a2b5b1a5b0a2a072a0b1b071ba21a6b0a1b071b0b2a072a021baa2b5b1a5b0a2a072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072b071a051ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b0)) = box30328_26_gram397_run32 := by decide +kernel

private def box30328_26_gram397_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram397_run32.bind (run row30328Orientation.signs 32 0x21baa2b5b1a597a2b0a2a0726072a0b1b071ba21a1b071b0b2a072a021ba92a6a2b5b1a5b0a2a072a0b1b071ba21a6b0a1b071b0b2a072a021baa2b5b1a5b0a2a072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072b071a051ba21a1b071b0b2a072a021ba))).map Grid.toRows)
private def box30328_26_gram397_run64 : Option (Grid 12) := box30328_26_gram397_run64Rows.map Grid.ofRows
private theorem box30328_26_gram397_run64_eq : (box30328_26_gram397_run32.bind (run row30328Orientation.signs 32 0x21baa2b5b1a597a2b0a2a0726072a0b1b071ba21a1b071b0b2a072a021ba92a6a2b5b1a5b0a2a072a0b1b071ba21a6b0a1b071b0b2a072a021baa2b5b1a5b0a2a072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072b071a051ba21a1b071b0b2a072a021ba)) = box30328_26_gram397_run64 := by decide +kernel

private def box30328_26_gram397_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram397_run64.bind (run row30328Orientation.signs 21 0x21baa2b5b1a597a2b0a2a0726072a0b1b071ba21a1b071b0b2a072a021ba92a6a2b5b1a5b0a2a072a0b1))).map Grid.toRows)
private def box30328_26_gram397_run96 : Option (Grid 12) := box30328_26_gram397_run96Rows.map Grid.ofRows
private theorem box30328_26_gram397_run96_eq : (box30328_26_gram397_run64.bind (run row30328Orientation.signs 21 0x21baa2b5b1a597a2b0a2a0726072a0b1b071ba21a1b071b0b2a072a021ba92a6a2b5b1a5b0a2a072a0b1)) = box30328_26_gram397_run96 := by decide +kernel

private theorem box30328_26_gram397_run : box30328_26_gram395_right.bind (run row30328Orientation.signs 117 0x21baa2b5b1a597a2b0a2a0726072a0b1b071ba21a1b071b0b2a072a021ba92a6a2b5b1a5b0a2a072a0b1b071ba21a6b0a1b071b0b2a072a021baa2b5b1a5b0a2a072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072b071a051ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa072b052a2b1b271b0717251a051ba21a1b072b5b1a2a0727152b052a2b1b271b0717251a05172b571a5a1727152b2717251ba2171502150) = box30328_26_gram397_run96 :=
  run_from_eq row30328Orientation.signs 32 85 0x21baa2b5b1a597a2b0a2a0726072a0b1b071ba21a1b071b0b2a072a021ba92a6a2b5b1a5b0a2a072a0b1b071ba21a6b0a1b071b0b2a072a021baa2b5b1a5b0a2a072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072b071a051ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa072b052a2b1b271b0717251a051ba21a1b072b5b1a2a0727152b052a2b1b271b0717251a05172b571a5a1727152b2717251ba2171502150 box30328_26_gram397_run0_eq (run_from_eq row30328Orientation.signs 32 53 0x21baa2b5b1a597a2b0a2a0726072a0b1b071ba21a1b071b0b2a072a021ba92a6a2b5b1a5b0a2a072a0b1b071ba21a6b0a1b071b0b2a072a021baa2b5b1a5b0a2a072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072b071a051ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b0 box30328_26_gram397_run32_eq (run_from_eq row30328Orientation.signs 32 21 0x21baa2b5b1a597a2b0a2a0726072a0b1b071ba21a1b071b0b2a072a021ba92a6a2b5b1a5b0a2a072a0b1b071ba21a6b0a1b071b0b2a072a021baa2b5b1a5b0a2a072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072b071a051ba21a1b071b0b2a072a021ba box30328_26_gram397_run64_eq (box30328_26_gram397_run96_eq)))

private def box30328_26_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram397_run96 0 0 0 7 (39000603088564) false).map Grid.toRows)
private def box30328_26_gram397_left : Option (Grid 12) := box30328_26_gram397_leftRows.map Grid.ofRows
private theorem box30328_26_gram397_left_eq : splitChild? row30328Orientation.signs box30328_26_gram397_run96 0 0 0 7 (39000603088564) false = box30328_26_gram397_left := by decide +kernel

private def box30328_26_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram397_run96 0 0 0 7 (39000603088564) true).map Grid.toRows)
private def box30328_26_gram397_right : Option (Grid 12) := box30328_26_gram397_rightRows.map Grid.ofRows
private theorem box30328_26_gram397_right_eq : splitChild? row30328Orientation.signs box30328_26_gram397_run96 0 0 0 7 (39000603088564) true = box30328_26_gram397_right := by decide +kernel

private def box30328_26_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram397_left.bind (run row30328Orientation.signs 21 0x726176b072a06170217061a971a2a672a1729172a072b05272b1a0b1b271b071a1b071b072a0a6702170))).map Grid.toRows)
private def box30328_26_gram398_run0 : Option (Grid 12) := box30328_26_gram398_run0Rows.map Grid.ofRows
private theorem box30328_26_gram398_run0_eq : (box30328_26_gram397_left.bind (run row30328Orientation.signs 21 0x726176b072a06170217061a971a2a672a1729172a072b05272b1a0b1b271b071a1b071b072a0a6702170)) = box30328_26_gram398_run0 := by decide +kernel

private theorem box30328_26_gram398_run : box30328_26_gram397_left.bind (run row30328Orientation.signs 21 0x726176b072a06170217061a971a2a672a1729172a072b05272b1a0b1b271b071a1b071b072a0a6702170) = box30328_26_gram398_run0 :=
  box30328_26_gram398_run0_eq

def box30328_26_gram398 : Tree 12 := .close 21 0x726176b072a06170217061a971a2a672a1729172a072b05272b1a0b1b271b071a1b071b072a0a6702170
private theorem box30328_26_gram398_checked : box30328_26_gram398.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram397_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram398_run (by decide +kernel)

private theorem box30328_26_gram399_run : box30328_26_gram397_right.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram397_right :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram397_right

private def box30328_26_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram397_right 0 0 5 7 (-178210546105856) false).map Grid.toRows)
private def box30328_26_gram399_left : Option (Grid 12) := box30328_26_gram399_leftRows.map Grid.ofRows
private theorem box30328_26_gram399_left_eq : splitChild? row30328Orientation.signs box30328_26_gram397_right 0 0 5 7 (-178210546105856) false = box30328_26_gram399_left := by decide +kernel

private def box30328_26_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram397_right 0 0 5 7 (-178210546105856) true).map Grid.toRows)
private def box30328_26_gram399_right : Option (Grid 12) := box30328_26_gram399_rightRows.map Grid.ofRows
private theorem box30328_26_gram399_right_eq : splitChild? row30328Orientation.signs box30328_26_gram397_right 0 0 5 7 (-178210546105856) true = box30328_26_gram399_right := by decide +kernel

private def box30328_26_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram399_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram400_run0 : Option (Grid 12) := box30328_26_gram400_run0Rows.map Grid.ofRows
private theorem box30328_26_gram400_run0_eq : (box30328_26_gram399_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram400_run0 := by decide +kernel

private theorem box30328_26_gram400_run : box30328_26_gram399_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram400_run0 :=
  box30328_26_gram400_run0_eq

def box30328_26_gram400 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram400_checked : box30328_26_gram400.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram399_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram400_run (by decide +kernel)

private def box30328_26_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram399_right.bind (run row30328Orientation.signs 24 0x762176b0721021ba61a9b0a2a672a17291727152a2b1a0b1b271ba21a6b061702170721021ba72b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_26_gram401_run0 : Option (Grid 12) := box30328_26_gram401_run0Rows.map Grid.ofRows
private theorem box30328_26_gram401_run0_eq : (box30328_26_gram399_right.bind (run row30328Orientation.signs 24 0x762176b0721021ba61a9b0a2a672a17291727152a2b1a0b1b271ba21a6b061702170721021ba72b5a0b571a5b0a5ba75)) = box30328_26_gram401_run0 := by decide +kernel

private theorem box30328_26_gram401_run : box30328_26_gram399_right.bind (run row30328Orientation.signs 24 0x762176b0721021ba61a9b0a2a672a17291727152a2b1a0b1b271ba21a6b061702170721021ba72b5a0b571a5b0a5ba75) = box30328_26_gram401_run0 :=
  box30328_26_gram401_run0_eq

def box30328_26_gram401 : Tree 12 := .close 24 0x762176b0721021ba61a9b0a2a672a17291727152a2b1a0b1b271ba21a6b061702170721021ba72b5a0b571a5b0a5ba75
private theorem box30328_26_gram401_checked : box30328_26_gram401.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram399_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram401_run (by decide +kernel)

def box30328_26_gram399 : Tree 12 := .split 0 0x0 5 7 (-178210546105856) box30328_26_gram400 box30328_26_gram401
private theorem box30328_26_gram399_checked : box30328_26_gram399.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram397_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram399_run box30328_26_gram399_left_eq box30328_26_gram399_right_eq box30328_26_gram400_checked box30328_26_gram401_checked

def box30328_26_gram397 : Tree 12 := .split 117 0x21baa2b5b1a597a2b0a2a0726072a0b1b071ba21a1b071b0b2a072a021ba92a6a2b5b1a5b0a2a072a0b1b071ba21a6b0a1b071b0b2a072a021baa2b5b1a5b0a2a072a0b1b071ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072b071a051ba21a1b071b0b2a072a021baa2b5b1a5b0a2a072b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa2b5b1a5a072b052b071a051ba21a1b071b0b2a072a021baa072b052a2b1b271b0717251a051ba21a1b072b5b1a2a0727152b052a2b1b271b0717251a05172b571a5a1727152b2717251ba2171502150 0 7 (39000603088564) box30328_26_gram398 box30328_26_gram399
private theorem box30328_26_gram397_checked : box30328_26_gram397.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram395_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram397_run box30328_26_gram397_left_eq box30328_26_gram397_right_eq box30328_26_gram398_checked box30328_26_gram399_checked

def box30328_26_gram395 : Tree 12 := .split 7 0x71a5b0a5a05172b5a1b5b2a5ba75 0 5 (197456956895869) box30328_26_gram396 box30328_26_gram397
private theorem box30328_26_gram395_checked : box30328_26_gram395.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram391_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram395_run box30328_26_gram395_left_eq box30328_26_gram395_right_eq box30328_26_gram396_checked box30328_26_gram397_checked

def box30328_26_gram391 : Tree 12 := .split 0 0x0 5 7 (-188398786697939) box30328_26_gram392 box30328_26_gram395
private theorem box30328_26_gram391_checked : box30328_26_gram391.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram390_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram391_run box30328_26_gram391_left_eq box30328_26_gram391_right_eq box30328_26_gram392_checked box30328_26_gram395_checked

private theorem box30328_26_gram402_run : box30328_26_gram390_right.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram390_right :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram390_right

private def box30328_26_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram390_right 0 0 5 7 (-188398786697939) false).map Grid.toRows)
private def box30328_26_gram402_left : Option (Grid 12) := box30328_26_gram402_leftRows.map Grid.ofRows
private theorem box30328_26_gram402_left_eq : splitChild? row30328Orientation.signs box30328_26_gram390_right 0 0 5 7 (-188398786697939) false = box30328_26_gram402_left := by decide +kernel

private def box30328_26_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram390_right 0 0 5 7 (-188398786697939) true).map Grid.toRows)
private def box30328_26_gram402_right : Option (Grid 12) := box30328_26_gram402_rightRows.map Grid.ofRows
private theorem box30328_26_gram402_right_eq : splitChild? row30328Orientation.signs box30328_26_gram390_right 0 0 5 7 (-188398786697939) true = box30328_26_gram402_right := by decide +kernel

private def box30328_26_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram402_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram403_run0 : Option (Grid 12) := box30328_26_gram403_run0Rows.map Grid.ofRows
private theorem box30328_26_gram403_run0_eq : (box30328_26_gram402_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram403_run0 := by decide +kernel

private theorem box30328_26_gram403_run : box30328_26_gram402_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram403_run0 :=
  box30328_26_gram403_run0_eq

def box30328_26_gram403 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram403_checked : box30328_26_gram403.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram402_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram403_run (by decide +kernel)

private def box30328_26_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram402_right.bind (run row30328Orientation.signs 4 0x71a572b5a1b5ba75))).map Grid.toRows)
private def box30328_26_gram404_run0 : Option (Grid 12) := box30328_26_gram404_run0Rows.map Grid.ofRows
private theorem box30328_26_gram404_run0_eq : (box30328_26_gram402_right.bind (run row30328Orientation.signs 4 0x71a572b5a1b5ba75)) = box30328_26_gram404_run0 := by decide +kernel

private theorem box30328_26_gram404_run : box30328_26_gram402_right.bind (run row30328Orientation.signs 4 0x71a572b5a1b5ba75) = box30328_26_gram404_run0 :=
  box30328_26_gram404_run0_eq

private def box30328_26_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram404_run0 0 0 0 5 (197456956895869) false).map Grid.toRows)
private def box30328_26_gram404_left : Option (Grid 12) := box30328_26_gram404_leftRows.map Grid.ofRows
private theorem box30328_26_gram404_left_eq : splitChild? row30328Orientation.signs box30328_26_gram404_run0 0 0 0 5 (197456956895869) false = box30328_26_gram404_left := by decide +kernel

private def box30328_26_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram404_run0 0 0 0 5 (197456956895869) true).map Grid.toRows)
private def box30328_26_gram404_right : Option (Grid 12) := box30328_26_gram404_rightRows.map Grid.ofRows
private theorem box30328_26_gram404_right_eq : splitChild? row30328Orientation.signs box30328_26_gram404_run0 0 0 0 5 (197456956895869) true = box30328_26_gram404_right := by decide +kernel

private def box30328_26_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram404_left.bind (run row30328Orientation.signs 32 0x72a0a2b5a051a1b0b2a0a2b5a0b5b1a5b052a051ba21a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a0b5b0a5b052b2717251a051ba21a1b072b5a0b571a5b0a5a172b052b271a051725071502150))).map Grid.toRows)
private def box30328_26_gram405_run0 : Option (Grid 12) := box30328_26_gram405_run0Rows.map Grid.ofRows
private theorem box30328_26_gram405_run0_eq : (box30328_26_gram404_left.bind (run row30328Orientation.signs 32 0x72a0a2b5a051a1b0b2a0a2b5a0b5b1a5b052a051ba21a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a0b5b0a5b052b2717251a051ba21a1b072b5a0b571a5b0a5a172b052b271a051725071502150)) = box30328_26_gram405_run0 := by decide +kernel

private def box30328_26_gram405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram405_run0.bind (run row30328Orientation.signs 9 0x72a0a2b5a051a1b0b2a0a2b5a0b5b1a5b052))).map Grid.toRows)
private def box30328_26_gram405_run32 : Option (Grid 12) := box30328_26_gram405_run32Rows.map Grid.ofRows
private theorem box30328_26_gram405_run32_eq : (box30328_26_gram405_run0.bind (run row30328Orientation.signs 9 0x72a0a2b5a051a1b0b2a0a2b5a0b5b1a5b052)) = box30328_26_gram405_run32 := by decide +kernel

private theorem box30328_26_gram405_run : box30328_26_gram404_left.bind (run row30328Orientation.signs 41 0x72a0a2b5a051a1b0b2a0a2b5a0b5b1a5b052a051ba21a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a0b5b0a5b052b2717251a051ba21a1b072b5a0b571a5b0a5a172b052b271a051725071502150) = box30328_26_gram405_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x72a0a2b5a051a1b0b2a0a2b5a0b5b1a5b052a051ba21a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a0b5b0a5b052b2717251a051ba21a1b072b5a0b571a5b0a5a172b052b271a051725071502150 box30328_26_gram405_run0_eq (box30328_26_gram405_run32_eq)

private def box30328_26_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram405_run32 0 0 0 7 (61637225061036) false).map Grid.toRows)
private def box30328_26_gram405_left : Option (Grid 12) := box30328_26_gram405_leftRows.map Grid.ofRows
private theorem box30328_26_gram405_left_eq : splitChild? row30328Orientation.signs box30328_26_gram405_run32 0 0 0 7 (61637225061036) false = box30328_26_gram405_left := by decide +kernel

private def box30328_26_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram405_run32 0 0 0 7 (61637225061036) true).map Grid.toRows)
private def box30328_26_gram405_right : Option (Grid 12) := box30328_26_gram405_rightRows.map Grid.ofRows
private theorem box30328_26_gram405_right_eq : splitChild? row30328Orientation.signs box30328_26_gram405_run32 0 0 0 7 (61637225061036) true = box30328_26_gram405_right := by decide +kernel

private def box30328_26_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram405_left.bind (run row30328Orientation.signs 32 0xa2b5a072a051ba21a1b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0b052b071a051a1b071b0b2a082a086706520a8b782b692a6a2b5b1a58073a85387536372a172a0726072b052b271b071ba2171b072a053703270))).map Grid.toRows)
private def box30328_26_gram406_run0 : Option (Grid 12) := box30328_26_gram406_run0Rows.map Grid.ofRows
private theorem box30328_26_gram406_run0_eq : (box30328_26_gram405_left.bind (run row30328Orientation.signs 32 0xa2b5a072a051ba21a1b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0b052b071a051a1b071b0b2a082a086706520a8b782b692a6a2b5b1a58073a85387536372a172a0726072b052b271b071ba2171b072a053703270)) = box30328_26_gram406_run0 := by decide +kernel

private def box30328_26_gram406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram406_run0.bind (run row30328Orientation.signs 32 0xa2b5a072a051ba21a1b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b0))).map Grid.toRows)
private def box30328_26_gram406_run32 : Option (Grid 12) := box30328_26_gram406_run32Rows.map Grid.ofRows
private theorem box30328_26_gram406_run32_eq : (box30328_26_gram406_run0.bind (run row30328Orientation.signs 32 0xa2b5a072a051ba21a1b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b0)) = box30328_26_gram406_run32 := by decide +kernel

private def box30328_26_gram406_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram406_run32.bind (run row30328Orientation.signs 24 0xa2b5a072a051ba21a1b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051))).map Grid.toRows)
private def box30328_26_gram406_run64 : Option (Grid 12) := box30328_26_gram406_run64Rows.map Grid.ofRows
private theorem box30328_26_gram406_run64_eq : (box30328_26_gram406_run32.bind (run row30328Orientation.signs 24 0xa2b5a072a051ba21a1b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051)) = box30328_26_gram406_run64 := by decide +kernel

private theorem box30328_26_gram406_run : box30328_26_gram405_left.bind (run row30328Orientation.signs 88 0xa2b5a072a051ba21a1b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0b052b071a051a1b071b0b2a082a086706520a8b782b692a6a2b5b1a58073a85387536372a172a0726072b052b271b071ba2171b072a053703270) = box30328_26_gram406_run64 :=
  run_from_eq row30328Orientation.signs 32 56 0xa2b5a072a051ba21a1b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0b052b071a051a1b071b0b2a082a086706520a8b782b692a6a2b5b1a58073a85387536372a172a0726072b052b271b071ba2171b072a053703270 box30328_26_gram406_run0_eq (run_from_eq row30328Orientation.signs 32 24 0xa2b5a072a051ba21a1b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b0 box30328_26_gram406_run32_eq (box30328_26_gram406_run64_eq))

private def box30328_26_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram406_run64 0 0 5 7 (-178210546105856) false).map Grid.toRows)
private def box30328_26_gram406_left : Option (Grid 12) := box30328_26_gram406_leftRows.map Grid.ofRows
private theorem box30328_26_gram406_left_eq : splitChild? row30328Orientation.signs box30328_26_gram406_run64 0 0 5 7 (-178210546105856) false = box30328_26_gram406_left := by decide +kernel

private def box30328_26_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram406_run64 0 0 5 7 (-178210546105856) true).map Grid.toRows)
private def box30328_26_gram406_right : Option (Grid 12) := box30328_26_gram406_rightRows.map Grid.ofRows
private theorem box30328_26_gram406_right_eq : splitChild? row30328Orientation.signs box30328_26_gram406_run64 0 0 5 7 (-178210546105856) true = box30328_26_gram406_right := by decide +kernel

private def box30328_26_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram406_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram407_run0 : Option (Grid 12) := box30328_26_gram407_run0Rows.map Grid.ofRows
private theorem box30328_26_gram407_run0_eq : (box30328_26_gram406_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram407_run0 := by decide +kernel

private theorem box30328_26_gram407_run : box30328_26_gram406_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram407_run0 :=
  box30328_26_gram407_run0_eq

def box30328_26_gram407 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram407_checked : box30328_26_gram407.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram406_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram407_run (by decide +kernel)

private def box30328_26_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram406_right.bind (run row30328Orientation.signs 32 0x6194918498729172817261728732643171b097a072a064707410321021ba61a963b881b7b3a782b692a68653825390a2a6726572a372a17291726172a0726072b05274b1a0514051a6b0a1b071b0b2a072a0b37063703270317021ba63b831b7b3a792a6a2b572b571a5b0a5ba75b275865397a2a6726572607254b172a0b370a37063705370))).map Grid.toRows)
private def box30328_26_gram408_run0 : Option (Grid 12) := box30328_26_gram408_run0Rows.map Grid.ofRows
private theorem box30328_26_gram408_run0_eq : (box30328_26_gram406_right.bind (run row30328Orientation.signs 32 0x6194918498729172817261728732643171b097a072a064707410321021ba61a963b881b7b3a782b692a68653825390a2a6726572a372a17291726172a0726072b05274b1a0514051a6b0a1b071b0b2a072a0b37063703270317021ba63b831b7b3a792a6a2b572b571a5b0a5ba75b275865397a2a6726572607254b172a0b370a37063705370)) = box30328_26_gram408_run0 := by decide +kernel

private def box30328_26_gram408_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram408_run0.bind (run row30328Orientation.signs 32 0x6194918498729172817261728732643171b097a072a064707410321021ba61a963b881b7b3a782b692a68653825390a2a6726572a372a17291726172a0726072b05274b1a051))).map Grid.toRows)
private def box30328_26_gram408_run32 : Option (Grid 12) := box30328_26_gram408_run32Rows.map Grid.ofRows
private theorem box30328_26_gram408_run32_eq : (box30328_26_gram408_run0.bind (run row30328Orientation.signs 32 0x6194918498729172817261728732643171b097a072a064707410321021ba61a963b881b7b3a782b692a68653825390a2a6726572a372a17291726172a0726072b05274b1a051)) = box30328_26_gram408_run32 := by decide +kernel

private def box30328_26_gram408_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram408_run32.bind (run row30328Orientation.signs 3 0x619491849872))).map Grid.toRows)
private def box30328_26_gram408_run64 : Option (Grid 12) := box30328_26_gram408_run64Rows.map Grid.ofRows
private theorem box30328_26_gram408_run64_eq : (box30328_26_gram408_run32.bind (run row30328Orientation.signs 3 0x619491849872)) = box30328_26_gram408_run64 := by decide +kernel

private theorem box30328_26_gram408_run : box30328_26_gram406_right.bind (run row30328Orientation.signs 67 0x6194918498729172817261728732643171b097a072a064707410321021ba61a963b881b7b3a782b692a68653825390a2a6726572a372a17291726172a0726072b05274b1a0514051a6b0a1b071b0b2a072a0b37063703270317021ba63b831b7b3a792a6a2b572b571a5b0a5ba75b275865397a2a6726572607254b172a0b370a37063705370) = box30328_26_gram408_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0x6194918498729172817261728732643171b097a072a064707410321021ba61a963b881b7b3a782b692a68653825390a2a6726572a372a17291726172a0726072b05274b1a0514051a6b0a1b071b0b2a072a0b37063703270317021ba63b831b7b3a792a6a2b572b571a5b0a5ba75b275865397a2a6726572607254b172a0b370a37063705370 box30328_26_gram408_run0_eq (run_from_eq row30328Orientation.signs 32 3 0x6194918498729172817261728732643171b097a072a064707410321021ba61a963b881b7b3a782b692a68653825390a2a6726572a372a17291726172a0726072b05274b1a051 box30328_26_gram408_run32_eq (box30328_26_gram408_run64_eq))

def box30328_26_gram408 : Tree 12 := .close 67 0x6194918498729172817261728732643171b097a072a064707410321021ba61a963b881b7b3a782b692a68653825390a2a6726572a372a17291726172a0726072b05274b1a0514051a6b0a1b071b0b2a072a0b37063703270317021ba63b831b7b3a792a6a2b572b571a5b0a5ba75b275865397a2a6726572607254b172a0b370a37063705370
private theorem box30328_26_gram408_checked : box30328_26_gram408.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram406_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram408_run (by decide +kernel)

def box30328_26_gram406 : Tree 12 := .split 88 0xa2b5a072a051ba21a1b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a0a2b5b1a5a072b052b071a051ba21a1b071b0b2a072a0b052b071a051a1b071b0b2a082a086706520a8b782b692a6a2b5b1a58073a85387536372a172a0726072b052b271b071ba2171b072a053703270 5 7 (-178210546105856) box30328_26_gram407 box30328_26_gram408
private theorem box30328_26_gram406_checked : box30328_26_gram406.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram405_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram406_run box30328_26_gram406_left_eq box30328_26_gram406_right_eq box30328_26_gram407_checked box30328_26_gram408_checked

private def box30328_26_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram405_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram409_run0 : Option (Grid 12) := box30328_26_gram409_run0Rows.map Grid.ofRows
private theorem box30328_26_gram409_run0_eq : (box30328_26_gram405_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram409_run0 := by decide +kernel

private theorem box30328_26_gram409_run : box30328_26_gram405_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram409_run0 :=
  box30328_26_gram409_run0_eq

def box30328_26_gram409 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram409_checked : box30328_26_gram409.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram405_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram409_run (by decide +kernel)

def box30328_26_gram405 : Tree 12 := .split 41 0x72a0a2b5a051a1b0b2a0a2b5a0b5b1a5b052a051ba21a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a0b5b0a5b052b2717251a051ba21a1b072b5a0b571a5b0a5a172b052b271a051725071502150 0 7 (61637225061036) box30328_26_gram406 box30328_26_gram409
private theorem box30328_26_gram405_checked : box30328_26_gram405.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram404_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram405_run box30328_26_gram405_left_eq box30328_26_gram405_right_eq box30328_26_gram406_checked box30328_26_gram409_checked

private def box30328_26_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram404_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram410_run0 : Option (Grid 12) := box30328_26_gram410_run0Rows.map Grid.ofRows
private theorem box30328_26_gram410_run0_eq : (box30328_26_gram404_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram410_run0 := by decide +kernel

private theorem box30328_26_gram410_run : box30328_26_gram404_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram410_run0 :=
  box30328_26_gram410_run0_eq

def box30328_26_gram410 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram410_checked : box30328_26_gram410.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram404_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram410_run (by decide +kernel)

def box30328_26_gram404 : Tree 12 := .split 4 0x71a572b5a1b5ba75 0 5 (197456956895869) box30328_26_gram405 box30328_26_gram410
private theorem box30328_26_gram404_checked : box30328_26_gram404.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram402_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram404_run box30328_26_gram404_left_eq box30328_26_gram404_right_eq box30328_26_gram405_checked box30328_26_gram410_checked

def box30328_26_gram402 : Tree 12 := .split 0 0x0 5 7 (-188398786697939) box30328_26_gram403 box30328_26_gram404
private theorem box30328_26_gram402_checked : box30328_26_gram402.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram390_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram402_run box30328_26_gram402_left_eq box30328_26_gram402_right_eq box30328_26_gram403_checked box30328_26_gram404_checked

def box30328_26_gram390 : Tree 12 := .split 2 0x61202150 0 7 (50318914074800) box30328_26_gram391 box30328_26_gram402
theorem box30328_26_gram390_checked : box30328_26_gram390.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram370_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram390_run box30328_26_gram390_left_eq box30328_26_gram390_right_eq box30328_26_gram391_checked box30328_26_gram402_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

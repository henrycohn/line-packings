module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram146_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_10_gram178_run0 : Option (Grid 11) := box17503_10_gram178_run0Rows.map Grid.ofRows
private theorem box17503_10_gram178_run0_eq : (box17503_10_gram146_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_10_gram178_run0 := by decide +kernel

private theorem box17503_10_gram178_run : box17503_10_gram146_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_10_gram178_run0 :=
  box17503_10_gram178_run0_eq

private def box17503_10_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram178_run0 0 0 8 10 (-173895602054987) false).map Grid.toRows)
private def box17503_10_gram178_left : Option (Grid 11) := box17503_10_gram178_leftRows.map Grid.ofRows
private theorem box17503_10_gram178_left_eq : splitChild? row17503Orientation.signs box17503_10_gram178_run0 0 0 8 10 (-173895602054987) false = box17503_10_gram178_left := by decide +kernel

private def box17503_10_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram178_run0 0 0 8 10 (-173895602054987) true).map Grid.toRows)
private def box17503_10_gram178_right : Option (Grid 11) := box17503_10_gram178_rightRows.map Grid.ofRows
private theorem box17503_10_gram178_right_eq : splitChild? row17503Orientation.signs box17503_10_gram178_run0 0 0 8 10 (-173895602054987) true = box17503_10_gram178_right := by decide +kernel

private def box17503_10_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram178_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_10_gram179_run0 : Option (Grid 11) := box17503_10_gram179_run0Rows.map Grid.ofRows
private theorem box17503_10_gram179_run0_eq : (box17503_10_gram178_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_10_gram179_run0 := by decide +kernel

private theorem box17503_10_gram179_run : box17503_10_gram178_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_10_gram179_run0 :=
  box17503_10_gram179_run0_eq

private def box17503_10_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram179_run0 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram179_left : Option (Grid 11) := box17503_10_gram179_leftRows.map Grid.ofRows
private theorem box17503_10_gram179_left_eq : splitChild? row17503Orientation.signs box17503_10_gram179_run0 0 0 1 8 (126034387028458) false = box17503_10_gram179_left := by decide +kernel

private def box17503_10_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram179_run0 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram179_right : Option (Grid 11) := box17503_10_gram179_rightRows.map Grid.ofRows
private theorem box17503_10_gram179_right_eq : splitChild? row17503Orientation.signs box17503_10_gram179_run0 0 0 1 8 (126034387028458) true = box17503_10_gram179_right := by decide +kernel

private def box17503_10_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram179_left.bind (run row17503Orientation.signs 8 0x9081a98090a17481a0419041a98484a1a08140818031))).map Grid.toRows)
private def box17503_10_gram180_run0 : Option (Grid 11) := box17503_10_gram180_run0Rows.map Grid.ofRows
private theorem box17503_10_gram180_run0_eq : (box17503_10_gram179_left.bind (run row17503Orientation.signs 8 0x9081a98090a17481a0419041a98484a1a08140818031)) = box17503_10_gram180_run0 := by decide +kernel

private def box17503_10_gram180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram180_run0.bind (run row17503Orientation.signs 3 0x9081a98090a1))).map Grid.toRows)
private def box17503_10_gram180_run8 : Option (Grid 11) := box17503_10_gram180_run8Rows.map Grid.ofRows
private theorem box17503_10_gram180_run8_eq : (box17503_10_gram180_run0.bind (run row17503Orientation.signs 3 0x9081a98090a1)) = box17503_10_gram180_run8 := by decide +kernel

private theorem box17503_10_gram180_run : box17503_10_gram179_left.bind (run row17503Orientation.signs 11 0x9081a98090a17481a0419041a98484a1a08140818031) = box17503_10_gram180_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x9081a98090a17481a0419041a98484a1a08140818031 box17503_10_gram180_run0_eq (box17503_10_gram180_run8_eq)

private def box17503_10_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram180_run8 0 0 1 10 (86218335450390) false).map Grid.toRows)
private def box17503_10_gram180_left : Option (Grid 11) := box17503_10_gram180_leftRows.map Grid.ofRows
private theorem box17503_10_gram180_left_eq : splitChild? row17503Orientation.signs box17503_10_gram180_run8 0 0 1 10 (86218335450390) false = box17503_10_gram180_left := by decide +kernel

private def box17503_10_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram180_run8 0 0 1 10 (86218335450390) true).map Grid.toRows)
private def box17503_10_gram180_right : Option (Grid 11) := box17503_10_gram180_rightRows.map Grid.ofRows
private theorem box17503_10_gram180_right_eq : splitChild? row17503Orientation.signs box17503_10_gram180_run8 0 0 1 10 (86218335450390) true = box17503_10_gram180_right := by decide +kernel

private def box17503_10_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram180_left.bind (run row17503Orientation.signs 8 0x518353a8a38575a8908497a187a184a1a041))).map Grid.toRows)
private def box17503_10_gram181_run0 : Option (Grid 11) := box17503_10_gram181_run0Rows.map Grid.ofRows
private theorem box17503_10_gram181_run0_eq : (box17503_10_gram180_left.bind (run row17503Orientation.signs 8 0x518353a8a38575a8908497a187a184a1a041)) = box17503_10_gram181_run0 := by decide +kernel

private def box17503_10_gram181_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram181_run0.bind (run row17503Orientation.signs 1 0x5183))).map Grid.toRows)
private def box17503_10_gram181_run8 : Option (Grid 11) := box17503_10_gram181_run8Rows.map Grid.ofRows
private theorem box17503_10_gram181_run8_eq : (box17503_10_gram181_run0.bind (run row17503Orientation.signs 1 0x5183)) = box17503_10_gram181_run8 := by decide +kernel

private theorem box17503_10_gram181_run : box17503_10_gram180_left.bind (run row17503Orientation.signs 9 0x518353a8a38575a8908497a187a184a1a041) = box17503_10_gram181_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x518353a8a38575a8908497a187a184a1a041 box17503_10_gram181_run0_eq (box17503_10_gram181_run8_eq)

private def box17503_10_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram181_run8 0 0 8 10 (-186420925855644) false).map Grid.toRows)
private def box17503_10_gram181_left : Option (Grid 11) := box17503_10_gram181_leftRows.map Grid.ofRows
private theorem box17503_10_gram181_left_eq : splitChild? row17503Orientation.signs box17503_10_gram181_run8 0 0 8 10 (-186420925855644) false = box17503_10_gram181_left := by decide +kernel

private def box17503_10_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram181_run8 0 0 8 10 (-186420925855644) true).map Grid.toRows)
private def box17503_10_gram181_right : Option (Grid 11) := box17503_10_gram181_rightRows.map Grid.ofRows
private theorem box17503_10_gram181_right_eq : splitChild? row17503Orientation.signs box17503_10_gram181_run8 0 0 8 10 (-186420925855644) true = box17503_10_gram181_right := by decide +kernel

private def box17503_10_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram181_left.bind (run row17503Orientation.signs 8 0xa852a2712180824042107296429692a1218064a921a0a980a08184a0))).map Grid.toRows)
private def box17503_10_gram182_run0 : Option (Grid 11) := box17503_10_gram182_run0Rows.map Grid.ofRows
private theorem box17503_10_gram182_run0_eq : (box17503_10_gram181_left.bind (run row17503Orientation.signs 8 0xa852a2712180824042107296429692a1218064a921a0a980a08184a0)) = box17503_10_gram182_run0 := by decide +kernel

private def box17503_10_gram182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram182_run0.bind (run row17503Orientation.signs 6 0xa852a2712180824042107296))).map Grid.toRows)
private def box17503_10_gram182_run8 : Option (Grid 11) := box17503_10_gram182_run8Rows.map Grid.ofRows
private theorem box17503_10_gram182_run8_eq : (box17503_10_gram182_run0.bind (run row17503Orientation.signs 6 0xa852a2712180824042107296)) = box17503_10_gram182_run8 := by decide +kernel

private theorem box17503_10_gram182_run : box17503_10_gram181_left.bind (run row17503Orientation.signs 14 0xa852a2712180824042107296429692a1218064a921a0a980a08184a0) = box17503_10_gram182_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa852a2712180824042107296429692a1218064a921a0a980a08184a0 box17503_10_gram182_run0_eq (box17503_10_gram182_run8_eq)

def box17503_10_gram182 : Tree 11 := .close 14 0xa852a2712180824042107296429692a1218064a921a0a980a08184a0
private theorem box17503_10_gram182_checked : box17503_10_gram182.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram181_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram182_run (by decide +kernel)

private def box17503_10_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram181_right.bind (run row17503Orientation.signs 7 0x64a954a1a98051a8518787a1a081))).map Grid.toRows)
private def box17503_10_gram183_run0 : Option (Grid 11) := box17503_10_gram183_run0Rows.map Grid.ofRows
private theorem box17503_10_gram183_run0_eq : (box17503_10_gram181_right.bind (run row17503Orientation.signs 7 0x64a954a1a98051a8518787a1a081)) = box17503_10_gram183_run0 := by decide +kernel

private theorem box17503_10_gram183_run : box17503_10_gram181_right.bind (run row17503Orientation.signs 7 0x64a954a1a98051a8518787a1a081) = box17503_10_gram183_run0 :=
  box17503_10_gram183_run0_eq

private def box17503_10_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram183_run0 0 0 1 8 (113882409923818) false).map Grid.toRows)
private def box17503_10_gram183_left : Option (Grid 11) := box17503_10_gram183_leftRows.map Grid.ofRows
private theorem box17503_10_gram183_left_eq : splitChild? row17503Orientation.signs box17503_10_gram183_run0 0 0 1 8 (113882409923818) false = box17503_10_gram183_left := by decide +kernel

private def box17503_10_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram183_run0 0 0 1 8 (113882409923818) true).map Grid.toRows)
private def box17503_10_gram183_right : Option (Grid 11) := box17503_10_gram183_rightRows.map Grid.ofRows
private theorem box17503_10_gram183_right_eq : splitChild? row17503Orientation.signs box17503_10_gram183_run0 0 0 1 8 (113882409923818) true = box17503_10_gram183_right := by decide +kernel

private def box17503_10_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram183_left.bind (run row17503Orientation.signs 8 0x84204296927682a592a172a142814081a251425180312180))).map Grid.toRows)
private def box17503_10_gram184_run0 : Option (Grid 11) := box17503_10_gram184_run0Rows.map Grid.ofRows
private theorem box17503_10_gram184_run0_eq : (box17503_10_gram183_left.bind (run row17503Orientation.signs 8 0x84204296927682a592a172a142814081a251425180312180)) = box17503_10_gram184_run0 := by decide +kernel

private def box17503_10_gram184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram184_run0.bind (run row17503Orientation.signs 4 0x84204296927682a5))).map Grid.toRows)
private def box17503_10_gram184_run8 : Option (Grid 11) := box17503_10_gram184_run8Rows.map Grid.ofRows
private theorem box17503_10_gram184_run8_eq : (box17503_10_gram184_run0.bind (run row17503Orientation.signs 4 0x84204296927682a5)) = box17503_10_gram184_run8 := by decide +kernel

private theorem box17503_10_gram184_run : box17503_10_gram183_left.bind (run row17503Orientation.signs 12 0x84204296927682a592a172a142814081a251425180312180) = box17503_10_gram184_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x84204296927682a592a172a142814081a251425180312180 box17503_10_gram184_run0_eq (box17503_10_gram184_run8_eq)

def box17503_10_gram184 : Tree 11 := .close 12 0x84204296927682a592a172a142814081a251425180312180
private theorem box17503_10_gram184_checked : box17503_10_gram184.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram183_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram184_run (by decide +kernel)

private def box17503_10_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram183_right.bind (run row17503Orientation.signs 8 0x21a721877296927682a5a28592a182a172a1a2512180215051a850a8a081))).map Grid.toRows)
private def box17503_10_gram185_run0 : Option (Grid 11) := box17503_10_gram185_run0Rows.map Grid.ofRows
private theorem box17503_10_gram185_run0_eq : (box17503_10_gram183_right.bind (run row17503Orientation.signs 8 0x21a721877296927682a5a28592a182a172a1a2512180215051a850a8a081)) = box17503_10_gram185_run0 := by decide +kernel

private def box17503_10_gram185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram185_run0.bind (run row17503Orientation.signs 7 0x21a721877296927682a5a28592a1))).map Grid.toRows)
private def box17503_10_gram185_run8 : Option (Grid 11) := box17503_10_gram185_run8Rows.map Grid.ofRows
private theorem box17503_10_gram185_run8_eq : (box17503_10_gram185_run0.bind (run row17503Orientation.signs 7 0x21a721877296927682a5a28592a1)) = box17503_10_gram185_run8 := by decide +kernel

private theorem box17503_10_gram185_run : box17503_10_gram183_right.bind (run row17503Orientation.signs 15 0x21a721877296927682a5a28592a182a172a1a2512180215051a850a8a081) = box17503_10_gram185_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a721877296927682a5a28592a182a172a1a2512180215051a850a8a081 box17503_10_gram185_run0_eq (box17503_10_gram185_run8_eq)

def box17503_10_gram185 : Tree 11 := .close 15 0x21a721877296927682a5a28592a182a172a1a2512180215051a850a8a081
private theorem box17503_10_gram185_checked : box17503_10_gram185.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram183_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram185_run (by decide +kernel)

def box17503_10_gram183 : Tree 11 := .split 7 0x64a954a1a98051a8518787a1a081 1 8 (113882409923818) box17503_10_gram184 box17503_10_gram185
private theorem box17503_10_gram183_checked : box17503_10_gram183.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram181_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram183_run box17503_10_gram183_left_eq box17503_10_gram183_right_eq box17503_10_gram184_checked box17503_10_gram185_checked

def box17503_10_gram181 : Tree 11 := .split 9 0x518353a8a38575a8908497a187a184a1a041 8 10 (-186420925855644) box17503_10_gram182 box17503_10_gram183
private theorem box17503_10_gram181_checked : box17503_10_gram181.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram180_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram181_run box17503_10_gram181_left_eq box17503_10_gram181_right_eq box17503_10_gram182_checked box17503_10_gram183_checked

private def box17503_10_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram180_right.bind (run row17503Orientation.signs 6 0x64a9a98097a1908191a891a4))).map Grid.toRows)
private def box17503_10_gram186_run0 : Option (Grid 11) := box17503_10_gram186_run0Rows.map Grid.ofRows
private theorem box17503_10_gram186_run0_eq : (box17503_10_gram180_right.bind (run row17503Orientation.signs 6 0x64a9a98097a1908191a891a4)) = box17503_10_gram186_run0 := by decide +kernel

private theorem box17503_10_gram186_run : box17503_10_gram180_right.bind (run row17503Orientation.signs 6 0x64a9a98097a1908191a891a4) = box17503_10_gram186_run0 :=
  box17503_10_gram186_run0_eq

private def box17503_10_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram186_run0 0 0 8 10 (-186420925855644) false).map Grid.toRows)
private def box17503_10_gram186_left : Option (Grid 11) := box17503_10_gram186_leftRows.map Grid.ofRows
private theorem box17503_10_gram186_left_eq : splitChild? row17503Orientation.signs box17503_10_gram186_run0 0 0 8 10 (-186420925855644) false = box17503_10_gram186_left := by decide +kernel

private def box17503_10_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram186_run0 0 0 8 10 (-186420925855644) true).map Grid.toRows)
private def box17503_10_gram186_right : Option (Grid 11) := box17503_10_gram186_rightRows.map Grid.ofRows
private theorem box17503_10_gram186_right_eq : splitChild? row17503Orientation.signs box17503_10_gram186_run0 0 0 8 10 (-186420925855644) true = box17503_10_gram186_right := by decide +kernel

private def box17503_10_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram186_left.bind (run row17503Orientation.signs 8 0x8420427682a5a285824372a1a27172612180321061a972964296619497a174a192a1438142a021a064a991a8718387a184a1a081a980))).map Grid.toRows)
private def box17503_10_gram187_run0 : Option (Grid 11) := box17503_10_gram187_run0Rows.map Grid.ofRows
private theorem box17503_10_gram187_run0_eq : (box17503_10_gram186_left.bind (run row17503Orientation.signs 8 0x8420427682a5a285824372a1a27172612180321061a972964296619497a174a192a1438142a021a064a991a8718387a184a1a081a980)) = box17503_10_gram187_run0 := by decide +kernel

private def box17503_10_gram187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram187_run0.bind (run row17503Orientation.signs 8 0x8420427682a5a285824372a1a27172612180321061a972964296619497a174a192a1438142a0))).map Grid.toRows)
private def box17503_10_gram187_run8 : Option (Grid 11) := box17503_10_gram187_run8Rows.map Grid.ofRows
private theorem box17503_10_gram187_run8_eq : (box17503_10_gram187_run0.bind (run row17503Orientation.signs 8 0x8420427682a5a285824372a1a27172612180321061a972964296619497a174a192a1438142a0)) = box17503_10_gram187_run8 := by decide +kernel

private def box17503_10_gram187_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram187_run8.bind (run row17503Orientation.signs 8 0x8420427682a5a285824372a1a27172612180321061a9))).map Grid.toRows)
private def box17503_10_gram187_run16 : Option (Grid 11) := box17503_10_gram187_run16Rows.map Grid.ofRows
private theorem box17503_10_gram187_run16_eq : (box17503_10_gram187_run8.bind (run row17503Orientation.signs 8 0x8420427682a5a285824372a1a27172612180321061a9)) = box17503_10_gram187_run16 := by decide +kernel

private def box17503_10_gram187_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram187_run16.bind (run row17503Orientation.signs 3 0x8420427682a5))).map Grid.toRows)
private def box17503_10_gram187_run24 : Option (Grid 11) := box17503_10_gram187_run24Rows.map Grid.ofRows
private theorem box17503_10_gram187_run24_eq : (box17503_10_gram187_run16.bind (run row17503Orientation.signs 3 0x8420427682a5)) = box17503_10_gram187_run24 := by decide +kernel

private theorem box17503_10_gram187_run : box17503_10_gram186_left.bind (run row17503Orientation.signs 27 0x8420427682a5a285824372a1a27172612180321061a972964296619497a174a192a1438142a021a064a991a8718387a184a1a081a980) = box17503_10_gram187_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x8420427682a5a285824372a1a27172612180321061a972964296619497a174a192a1438142a021a064a991a8718387a184a1a081a980 box17503_10_gram187_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x8420427682a5a285824372a1a27172612180321061a972964296619497a174a192a1438142a0 box17503_10_gram187_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x8420427682a5a285824372a1a27172612180321061a9 box17503_10_gram187_run16_eq (box17503_10_gram187_run24_eq)))

def box17503_10_gram187 : Tree 11 := .close 27 0x8420427682a5a285824372a1a27172612180321061a972964296619497a174a192a1438142a021a064a991a8718387a184a1a081a980
private theorem box17503_10_gram187_checked : box17503_10_gram187.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram186_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram187_run (by decide +kernel)

private def box17503_10_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram186_right.bind (run row17503Orientation.signs 8 0x75a1a385518353a8a38575a853a851a8a381))).map Grid.toRows)
private def box17503_10_gram188_run0 : Option (Grid 11) := box17503_10_gram188_run0Rows.map Grid.ofRows
private theorem box17503_10_gram188_run0_eq : (box17503_10_gram186_right.bind (run row17503Orientation.signs 8 0x75a1a385518353a8a38575a853a851a8a381)) = box17503_10_gram188_run0 := by decide +kernel

private def box17503_10_gram188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram188_run0.bind (run row17503Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box17503_10_gram188_run8 : Option (Grid 11) := box17503_10_gram188_run8Rows.map Grid.ofRows
private theorem box17503_10_gram188_run8_eq : (box17503_10_gram188_run0.bind (run row17503Orientation.signs 1 0x75a1)) = box17503_10_gram188_run8 := by decide +kernel

private theorem box17503_10_gram188_run : box17503_10_gram186_right.bind (run row17503Orientation.signs 9 0x75a1a385518353a8a38575a853a851a8a381) = box17503_10_gram188_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x75a1a385518353a8a38575a853a851a8a381 box17503_10_gram188_run0_eq (box17503_10_gram188_run8_eq)

private def box17503_10_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram188_run8 0 0 1 8 (113882409923818) false).map Grid.toRows)
private def box17503_10_gram188_left : Option (Grid 11) := box17503_10_gram188_leftRows.map Grid.ofRows
private theorem box17503_10_gram188_left_eq : splitChild? row17503Orientation.signs box17503_10_gram188_run8 0 0 1 8 (113882409923818) false = box17503_10_gram188_left := by decide +kernel

private def box17503_10_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram188_run8 0 0 1 8 (113882409923818) true).map Grid.toRows)
private def box17503_10_gram188_right : Option (Grid 11) := box17503_10_gram188_rightRows.map Grid.ofRows
private theorem box17503_10_gram188_right_eq : splitChild? row17503Orientation.signs box17503_10_gram188_run8 0 0 1 8 (113882409923818) true = box17503_10_gram188_right := by decide +kernel

private def box17503_10_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram188_left.bind (run row17503Orientation.signs 8 0x21a721877296927682a5a285718392a182a172a1a271a251872121808240421051a87296429687a184a192a1408180312180))).map Grid.toRows)
private def box17503_10_gram189_run0 : Option (Grid 11) := box17503_10_gram189_run0Rows.map Grid.ofRows
private theorem box17503_10_gram189_run0_eq : (box17503_10_gram188_left.bind (run row17503Orientation.signs 8 0x21a721877296927682a5a285718392a182a172a1a271a251872121808240421051a87296429687a184a192a1408180312180)) = box17503_10_gram189_run0 := by decide +kernel

private def box17503_10_gram189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram189_run0.bind (run row17503Orientation.signs 8 0x21a721877296927682a5a285718392a182a172a1a271a251872121808240421051a8))).map Grid.toRows)
private def box17503_10_gram189_run8 : Option (Grid 11) := box17503_10_gram189_run8Rows.map Grid.ofRows
private theorem box17503_10_gram189_run8_eq : (box17503_10_gram189_run0.bind (run row17503Orientation.signs 8 0x21a721877296927682a5a285718392a182a172a1a271a251872121808240421051a8)) = box17503_10_gram189_run8 := by decide +kernel

private def box17503_10_gram189_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram189_run8.bind (run row17503Orientation.signs 8 0x21a721877296927682a5a285718392a182a1))).map Grid.toRows)
private def box17503_10_gram189_run16 : Option (Grid 11) := box17503_10_gram189_run16Rows.map Grid.ofRows
private theorem box17503_10_gram189_run16_eq : (box17503_10_gram189_run8.bind (run row17503Orientation.signs 8 0x21a721877296927682a5a285718392a182a1)) = box17503_10_gram189_run16 := by decide +kernel

private def box17503_10_gram189_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram189_run16.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_10_gram189_run24 : Option (Grid 11) := box17503_10_gram189_run24Rows.map Grid.ofRows
private theorem box17503_10_gram189_run24_eq : (box17503_10_gram189_run16.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_10_gram189_run24 := by decide +kernel

private theorem box17503_10_gram189_run : box17503_10_gram188_left.bind (run row17503Orientation.signs 25 0x21a721877296927682a5a285718392a182a172a1a271a251872121808240421051a87296429687a184a192a1408180312180) = box17503_10_gram189_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a721877296927682a5a285718392a182a172a1a271a251872121808240421051a87296429687a184a192a1408180312180 box17503_10_gram189_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a721877296927682a5a285718392a182a172a1a271a251872121808240421051a8 box17503_10_gram189_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a721877296927682a5a285718392a182a1 box17503_10_gram189_run16_eq (box17503_10_gram189_run24_eq)))

def box17503_10_gram189 : Tree 11 := .close 25 0x21a721877296927682a5a285718392a182a172a1a271a251872121808240421051a87296429687a184a192a1408180312180
private theorem box17503_10_gram189_checked : box17503_10_gram189.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram188_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram189_run (by decide +kernel)

private def box17503_10_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram188_right.bind (run row17503Orientation.signs 8 0x52a1a271a2512180824051a8729642969276518397a192a142a14081a251725142a0a9802180512053a851a850a8718387a1a381a08190818031))).map Grid.toRows)
private def box17503_10_gram190_run0 : Option (Grid 11) := box17503_10_gram190_run0Rows.map Grid.ofRows
private theorem box17503_10_gram190_run0_eq : (box17503_10_gram188_right.bind (run row17503Orientation.signs 8 0x52a1a271a2512180824051a8729642969276518397a192a142a14081a251725142a0a9802180512053a851a850a8718387a1a381a08190818031)) = box17503_10_gram190_run0 := by decide +kernel

private def box17503_10_gram190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram190_run0.bind (run row17503Orientation.signs 8 0x52a1a271a2512180824051a8729642969276518397a192a142a14081a251725142a0a9802180512053a8))).map Grid.toRows)
private def box17503_10_gram190_run8 : Option (Grid 11) := box17503_10_gram190_run8Rows.map Grid.ofRows
private theorem box17503_10_gram190_run8_eq : (box17503_10_gram190_run0.bind (run row17503Orientation.signs 8 0x52a1a271a2512180824051a8729642969276518397a192a142a14081a251725142a0a9802180512053a8)) = box17503_10_gram190_run8 := by decide +kernel

private def box17503_10_gram190_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram190_run8.bind (run row17503Orientation.signs 8 0x52a1a271a2512180824051a8729642969276518397a192a142a1))).map Grid.toRows)
private def box17503_10_gram190_run16 : Option (Grid 11) := box17503_10_gram190_run16Rows.map Grid.ofRows
private theorem box17503_10_gram190_run16_eq : (box17503_10_gram190_run8.bind (run row17503Orientation.signs 8 0x52a1a271a2512180824051a8729642969276518397a192a142a1)) = box17503_10_gram190_run16 := by decide +kernel

private def box17503_10_gram190_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram190_run16.bind (run row17503Orientation.signs 5 0x52a1a271a25121808240))).map Grid.toRows)
private def box17503_10_gram190_run24 : Option (Grid 11) := box17503_10_gram190_run24Rows.map Grid.ofRows
private theorem box17503_10_gram190_run24_eq : (box17503_10_gram190_run16.bind (run row17503Orientation.signs 5 0x52a1a271a25121808240)) = box17503_10_gram190_run24 := by decide +kernel

private theorem box17503_10_gram190_run : box17503_10_gram188_right.bind (run row17503Orientation.signs 29 0x52a1a271a2512180824051a8729642969276518397a192a142a14081a251725142a0a9802180512053a851a850a8718387a1a381a08190818031) = box17503_10_gram190_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x52a1a271a2512180824051a8729642969276518397a192a142a14081a251725142a0a9802180512053a851a850a8718387a1a381a08190818031 box17503_10_gram190_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x52a1a271a2512180824051a8729642969276518397a192a142a14081a251725142a0a9802180512053a8 box17503_10_gram190_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x52a1a271a2512180824051a8729642969276518397a192a142a1 box17503_10_gram190_run16_eq (box17503_10_gram190_run24_eq)))

def box17503_10_gram190 : Tree 11 := .close 29 0x52a1a271a2512180824051a8729642969276518397a192a142a14081a251725142a0a9802180512053a851a850a8718387a1a381a08190818031
private theorem box17503_10_gram190_checked : box17503_10_gram190.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram188_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram190_run (by decide +kernel)

def box17503_10_gram188 : Tree 11 := .split 9 0x75a1a385518353a8a38575a853a851a8a381 1 8 (113882409923818) box17503_10_gram189 box17503_10_gram190
private theorem box17503_10_gram188_checked : box17503_10_gram188.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram186_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram188_run box17503_10_gram188_left_eq box17503_10_gram188_right_eq box17503_10_gram189_checked box17503_10_gram190_checked

def box17503_10_gram186 : Tree 11 := .split 6 0x64a9a98097a1908191a891a4 8 10 (-186420925855644) box17503_10_gram187 box17503_10_gram188
private theorem box17503_10_gram186_checked : box17503_10_gram186.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram180_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram186_run box17503_10_gram186_left_eq box17503_10_gram186_right_eq box17503_10_gram187_checked box17503_10_gram188_checked

def box17503_10_gram180 : Tree 11 := .split 11 0x9081a98090a17481a0419041a98484a1a08140818031 1 10 (86218335450390) box17503_10_gram181 box17503_10_gram186
private theorem box17503_10_gram180_checked : box17503_10_gram180.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram179_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram180_run box17503_10_gram180_left_eq box17503_10_gram180_right_eq box17503_10_gram181_checked box17503_10_gram186_checked

private def box17503_10_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram179_right.bind (run row17503Orientation.signs 8 0x9081a041403190a14381a94191a874837183908387a184a193814381a0818031))).map Grid.toRows)
private def box17503_10_gram191_run0 : Option (Grid 11) := box17503_10_gram191_run0Rows.map Grid.ofRows
private theorem box17503_10_gram191_run0_eq : (box17503_10_gram179_right.bind (run row17503Orientation.signs 8 0x9081a041403190a14381a94191a874837183908387a184a193814381a0818031)) = box17503_10_gram191_run0 := by decide +kernel

private def box17503_10_gram191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram191_run0.bind (run row17503Orientation.signs 8 0x9081a041403190a14381a94191a87483))).map Grid.toRows)
private def box17503_10_gram191_run8 : Option (Grid 11) := box17503_10_gram191_run8Rows.map Grid.ofRows
private theorem box17503_10_gram191_run8_eq : (box17503_10_gram191_run0.bind (run row17503Orientation.signs 8 0x9081a041403190a14381a94191a87483)) = box17503_10_gram191_run8 := by decide +kernel

private theorem box17503_10_gram191_run : box17503_10_gram179_right.bind (run row17503Orientation.signs 16 0x9081a041403190a14381a94191a874837183908387a184a193814381a0818031) = box17503_10_gram191_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x9081a041403190a14381a94191a874837183908387a184a193814381a0818031 box17503_10_gram191_run0_eq (box17503_10_gram191_run8_eq)

private def box17503_10_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram191_run8 0 0 1 10 (86218335450390) false).map Grid.toRows)
private def box17503_10_gram191_left : Option (Grid 11) := box17503_10_gram191_leftRows.map Grid.ofRows
private theorem box17503_10_gram191_left_eq : splitChild? row17503Orientation.signs box17503_10_gram191_run8 0 0 1 10 (86218335450390) false = box17503_10_gram191_left := by decide +kernel

private def box17503_10_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram191_run8 0 0 1 10 (86218335450390) true).map Grid.toRows)
private def box17503_10_gram191_right : Option (Grid 11) := box17503_10_gram191_rightRows.map Grid.ofRows
private theorem box17503_10_gram191_right_eq : splitChild? row17503Orientation.signs box17503_10_gram191_run8 0 0 1 10 (86218335450390) true = box17503_10_gram191_right := by decide +kernel

private def box17503_10_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram191_left.bind (run row17503Orientation.signs 8 0x4276a0414031321064a7729697a174a192a172a1438121a0a98084a140a1a041))).map Grid.toRows)
private def box17503_10_gram192_run0 : Option (Grid 11) := box17503_10_gram192_run0Rows.map Grid.ofRows
private theorem box17503_10_gram192_run0_eq : (box17503_10_gram191_left.bind (run row17503Orientation.signs 8 0x4276a0414031321064a7729697a174a192a172a1438121a0a98084a140a1a041)) = box17503_10_gram192_run0 := by decide +kernel

private def box17503_10_gram192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram192_run0.bind (run row17503Orientation.signs 8 0x4276a0414031321064a7729697a174a1))).map Grid.toRows)
private def box17503_10_gram192_run8 : Option (Grid 11) := box17503_10_gram192_run8Rows.map Grid.ofRows
private theorem box17503_10_gram192_run8_eq : (box17503_10_gram192_run0.bind (run row17503Orientation.signs 8 0x4276a0414031321064a7729697a174a1)) = box17503_10_gram192_run8 := by decide +kernel

private theorem box17503_10_gram192_run : box17503_10_gram191_left.bind (run row17503Orientation.signs 16 0x4276a0414031321064a7729697a174a192a172a1438121a0a98084a140a1a041) = box17503_10_gram192_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x4276a0414031321064a7729697a174a192a172a1438121a0a98084a140a1a041 box17503_10_gram192_run0_eq (box17503_10_gram192_run8_eq)

private def box17503_10_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram192_run8 0 0 8 10 (-186420925855644) false).map Grid.toRows)
private def box17503_10_gram192_left : Option (Grid 11) := box17503_10_gram192_leftRows.map Grid.ofRows
private theorem box17503_10_gram192_left_eq : splitChild? row17503Orientation.signs box17503_10_gram192_run8 0 0 8 10 (-186420925855644) false = box17503_10_gram192_left := by decide +kernel

private def box17503_10_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram192_run8 0 0 8 10 (-186420925855644) true).map Grid.toRows)
private def box17503_10_gram192_right : Option (Grid 11) := box17503_10_gram192_rightRows.map Grid.ofRows
private theorem box17503_10_gram192_right_eq : splitChild? row17503Orientation.signs box17503_10_gram192_run8 0 0 8 10 (-186420925855644) true = box17503_10_gram192_right := by decide +kernel

private def box17503_10_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram192_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285824397a192a14381a27142a021a087a991a87296718387a184a192a1a081a980))).map Grid.toRows)
private def box17503_10_gram193_run0 : Option (Grid 11) := box17503_10_gram193_run0Rows.map Grid.ofRows
private theorem box17503_10_gram193_run0_eq : (box17503_10_gram192_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285824397a192a14381a27142a021a087a991a87296718387a184a192a1a081a980)) = box17503_10_gram193_run0 := by decide +kernel

private def box17503_10_gram193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram193_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285824397a192a14381a27142a021a087a9))).map Grid.toRows)
private def box17503_10_gram193_run8 : Option (Grid 11) := box17503_10_gram193_run8Rows.map Grid.ofRows
private theorem box17503_10_gram193_run8_eq : (box17503_10_gram193_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285824397a192a14381a27142a021a087a9)) = box17503_10_gram193_run8 := by decide +kernel

private def box17503_10_gram193_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram193_run8.bind (run row17503Orientation.signs 5 0x21a72187729682a5a285))).map Grid.toRows)
private def box17503_10_gram193_run16 : Option (Grid 11) := box17503_10_gram193_run16Rows.map Grid.ofRows
private theorem box17503_10_gram193_run16_eq : (box17503_10_gram193_run8.bind (run row17503Orientation.signs 5 0x21a72187729682a5a285)) = box17503_10_gram193_run16 := by decide +kernel

private theorem box17503_10_gram193_run : box17503_10_gram192_left.bind (run row17503Orientation.signs 21 0x21a72187729682a5a285824397a192a14381a27142a021a087a991a87296718387a184a192a1a081a980) = box17503_10_gram193_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a72187729682a5a285824397a192a14381a27142a021a087a991a87296718387a184a192a1a081a980 box17503_10_gram193_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a72187729682a5a285824397a192a14381a27142a021a087a9 box17503_10_gram193_run8_eq (box17503_10_gram193_run16_eq))

def box17503_10_gram193 : Tree 11 := .close 21 0x21a72187729682a5a285824397a192a14381a27142a021a087a991a87296718387a184a192a1a081a980
private theorem box17503_10_gram193_checked : box17503_10_gram193.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram192_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram193_run (by decide +kernel)

private def box17503_10_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram192_right.bind (run row17503Orientation.signs 8 0x42763210729692a172a142a021a0a285))).map Grid.toRows)
private def box17503_10_gram194_run0 : Option (Grid 11) := box17503_10_gram194_run0Rows.map Grid.ofRows
private theorem box17503_10_gram194_run0_eq : (box17503_10_gram192_right.bind (run row17503Orientation.signs 8 0x42763210729692a172a142a021a0a285)) = box17503_10_gram194_run0 := by decide +kernel

private theorem box17503_10_gram194_run : box17503_10_gram192_right.bind (run row17503Orientation.signs 8 0x42763210729692a172a142a021a0a285) = box17503_10_gram194_run0 :=
  box17503_10_gram194_run0_eq

private def box17503_10_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram194_run0 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram194_left : Option (Grid 11) := box17503_10_gram194_leftRows.map Grid.ofRows
private theorem box17503_10_gram194_left_eq : splitChild? row17503Orientation.signs box17503_10_gram194_run0 0 0 1 8 (138186364133098) false = box17503_10_gram194_left := by decide +kernel

private def box17503_10_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram194_run0 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram194_right : Option (Grid 11) := box17503_10_gram194_rightRows.map Grid.ofRows
private theorem box17503_10_gram194_right_eq : splitChild? row17503Orientation.signs box17503_10_gram194_run0 0 0 1 8 (138186364133098) true = box17503_10_gram194_right := by decide +kernel

private def box17503_10_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram194_left.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a0218082a5a285824384a14381))).map Grid.toRows)
private def box17503_10_gram195_run0 : Option (Grid 11) := box17503_10_gram195_run0Rows.map Grid.ofRows
private theorem box17503_10_gram195_run0_eq : (box17503_10_gram194_left.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a0218082a5a285824384a14381)) = box17503_10_gram195_run0 := by decide +kernel

private def box17503_10_gram195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram195_run0.bind (run row17503Orientation.signs 4 0x21a77296a2858243))).map Grid.toRows)
private def box17503_10_gram195_run8 : Option (Grid 11) := box17503_10_gram195_run8Rows.map Grid.ofRows
private theorem box17503_10_gram195_run8_eq : (box17503_10_gram195_run0.bind (run row17503Orientation.signs 4 0x21a77296a2858243)) = box17503_10_gram195_run8 := by decide +kernel

private theorem box17503_10_gram195_run : box17503_10_gram194_left.bind (run row17503Orientation.signs 12 0x21a77296a285824392a142a0218082a5a285824384a14381) = box17503_10_gram195_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x21a77296a285824392a142a0218082a5a285824384a14381 box17503_10_gram195_run0_eq (box17503_10_gram195_run8_eq)

def box17503_10_gram195 : Tree 11 := .close 12 0x21a77296a285824392a142a0218082a5a285824384a14381
private theorem box17503_10_gram195_checked : box17503_10_gram195.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram194_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram195_run (by decide +kernel)

private def box17503_10_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram194_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1218082a5a2857183824387a184a143818031))).map Grid.toRows)
private def box17503_10_gram196_run0 : Option (Grid 11) := box17503_10_gram196_run0Rows.map Grid.ofRows
private theorem box17503_10_gram196_run0_eq : (box17503_10_gram194_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1218082a5a2857183824387a184a143818031)) = box17503_10_gram196_run0 := by decide +kernel

private def box17503_10_gram196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram196_run0.bind (run row17503Orientation.signs 5 0x927697a192a172a12180))).map Grid.toRows)
private def box17503_10_gram196_run8 : Option (Grid 11) := box17503_10_gram196_run8Rows.map Grid.ofRows
private theorem box17503_10_gram196_run8_eq : (box17503_10_gram196_run0.bind (run row17503Orientation.signs 5 0x927697a192a172a12180)) = box17503_10_gram196_run8 := by decide +kernel

private theorem box17503_10_gram196_run : box17503_10_gram194_right.bind (run row17503Orientation.signs 13 0x927697a192a172a1218082a5a2857183824387a184a143818031) = box17503_10_gram196_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x927697a192a172a1218082a5a2857183824387a184a143818031 box17503_10_gram196_run0_eq (box17503_10_gram196_run8_eq)

def box17503_10_gram196 : Tree 11 := .close 13 0x927697a192a172a1218082a5a2857183824387a184a143818031
private theorem box17503_10_gram196_checked : box17503_10_gram196.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram194_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram196_run (by decide +kernel)

def box17503_10_gram194 : Tree 11 := .split 8 0x42763210729692a172a142a021a0a285 1 8 (138186364133098) box17503_10_gram195 box17503_10_gram196
private theorem box17503_10_gram194_checked : box17503_10_gram194.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram192_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram194_run box17503_10_gram194_left_eq box17503_10_gram194_right_eq box17503_10_gram195_checked box17503_10_gram196_checked

def box17503_10_gram192 : Tree 11 := .split 16 0x4276a0414031321064a7729697a174a192a172a1438121a0a98084a140a1a041 8 10 (-186420925855644) box17503_10_gram193 box17503_10_gram194
private theorem box17503_10_gram192_checked : box17503_10_gram192.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram191_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram192_run box17503_10_gram192_left_eq box17503_10_gram192_right_eq box17503_10_gram193_checked box17503_10_gram194_checked

private def box17503_10_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram191_right.bind (run row17503Orientation.signs 8 0xa852a27182717261218061a982a5a671a27161a9a6977296619497a192a1a94121a091a864a791a4718387a174a1a081))).map Grid.toRows)
private def box17503_10_gram197_run0 : Option (Grid 11) := box17503_10_gram197_run0Rows.map Grid.ofRows
private theorem box17503_10_gram197_run0_eq : (box17503_10_gram191_right.bind (run row17503Orientation.signs 8 0xa852a27182717261218061a982a5a671a27161a9a6977296619497a192a1a94121a091a864a791a4718387a174a1a081)) = box17503_10_gram197_run0 := by decide +kernel

private def box17503_10_gram197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram197_run0.bind (run row17503Orientation.signs 8 0xa852a27182717261218061a982a5a671a27161a9a6977296619497a192a1a941))).map Grid.toRows)
private def box17503_10_gram197_run8 : Option (Grid 11) := box17503_10_gram197_run8Rows.map Grid.ofRows
private theorem box17503_10_gram197_run8_eq : (box17503_10_gram197_run0.bind (run row17503Orientation.signs 8 0xa852a27182717261218061a982a5a671a27161a9a6977296619497a192a1a941)) = box17503_10_gram197_run8 := by decide +kernel

private def box17503_10_gram197_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram197_run8.bind (run row17503Orientation.signs 8 0xa852a27182717261218061a982a5a671))).map Grid.toRows)
private def box17503_10_gram197_run16 : Option (Grid 11) := box17503_10_gram197_run16Rows.map Grid.ofRows
private theorem box17503_10_gram197_run16_eq : (box17503_10_gram197_run8.bind (run row17503Orientation.signs 8 0xa852a27182717261218061a982a5a671)) = box17503_10_gram197_run16 := by decide +kernel

private theorem box17503_10_gram197_run : box17503_10_gram191_right.bind (run row17503Orientation.signs 24 0xa852a27182717261218061a982a5a671a27161a9a6977296619497a192a1a94121a091a864a791a4718387a174a1a081) = box17503_10_gram197_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa852a27182717261218061a982a5a671a27161a9a6977296619497a192a1a94121a091a864a791a4718387a174a1a081 box17503_10_gram197_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa852a27182717261218061a982a5a671a27161a9a6977296619497a192a1a941 box17503_10_gram197_run8_eq (box17503_10_gram197_run16_eq))

def box17503_10_gram197 : Tree 11 := .close 24 0xa852a27182717261218061a982a5a671a27161a9a6977296619497a192a1a94121a091a864a791a4718387a174a1a081
private theorem box17503_10_gram197_checked : box17503_10_gram197.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram191_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram197_run (by decide +kernel)

def box17503_10_gram191 : Tree 11 := .split 16 0x9081a041403190a14381a94191a874837183908387a184a193814381a0818031 1 10 (86218335450390) box17503_10_gram192 box17503_10_gram197
private theorem box17503_10_gram191_checked : box17503_10_gram191.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram179_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram191_run box17503_10_gram191_left_eq box17503_10_gram191_right_eq box17503_10_gram192_checked box17503_10_gram197_checked

def box17503_10_gram179 : Tree 11 := .split 1 0x91a8 1 8 (126034387028458) box17503_10_gram180 box17503_10_gram191
private theorem box17503_10_gram179_checked : box17503_10_gram179.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram178_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram179_run box17503_10_gram179_left_eq box17503_10_gram179_right_eq box17503_10_gram180_checked box17503_10_gram191_checked

private theorem box17503_10_gram198_run : box17503_10_gram178_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram178_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram178_right

private def box17503_10_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram178_right 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram198_left : Option (Grid 11) := box17503_10_gram198_leftRows.map Grid.ofRows
private theorem box17503_10_gram198_left_eq : splitChild? row17503Orientation.signs box17503_10_gram178_right 0 0 1 8 (126034387028458) false = box17503_10_gram198_left := by decide +kernel

private def box17503_10_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram178_right 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram198_right : Option (Grid 11) := box17503_10_gram198_rightRows.map Grid.ofRows
private theorem box17503_10_gram198_right_eq : splitChild? row17503Orientation.signs box17503_10_gram178_right 0 0 1 8 (126034387028458) true = box17503_10_gram198_right := by decide +kernel

private def box17503_10_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram198_left.bind (run row17503Orientation.signs 3 0xa04140818031))).map Grid.toRows)
private def box17503_10_gram199_run0 : Option (Grid 11) := box17503_10_gram199_run0Rows.map Grid.ofRows
private theorem box17503_10_gram199_run0_eq : (box17503_10_gram198_left.bind (run row17503Orientation.signs 3 0xa04140818031)) = box17503_10_gram199_run0 := by decide +kernel

private theorem box17503_10_gram199_run : box17503_10_gram198_left.bind (run row17503Orientation.signs 3 0xa04140818031) = box17503_10_gram199_run0 :=
  box17503_10_gram199_run0_eq

private def box17503_10_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram199_run0 0 0 1 10 (86218335450390) false).map Grid.toRows)
private def box17503_10_gram199_left : Option (Grid 11) := box17503_10_gram199_leftRows.map Grid.ofRows
private theorem box17503_10_gram199_left_eq : splitChild? row17503Orientation.signs box17503_10_gram199_run0 0 0 1 10 (86218335450390) false = box17503_10_gram199_left := by decide +kernel

private def box17503_10_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram199_run0 0 0 1 10 (86218335450390) true).map Grid.toRows)
private def box17503_10_gram199_right : Option (Grid 11) := box17503_10_gram199_rightRows.map Grid.ofRows
private theorem box17503_10_gram199_right_eq : splitChild? row17503Orientation.signs box17503_10_gram199_run0 0 0 1 10 (86218335450390) true = box17503_10_gram199_right := by decide +kernel

private def box17503_10_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram199_left.bind (run row17503Orientation.signs 4 0x9041518353a8a381))).map Grid.toRows)
private def box17503_10_gram200_run0 : Option (Grid 11) := box17503_10_gram200_run0Rows.map Grid.ofRows
private theorem box17503_10_gram200_run0_eq : (box17503_10_gram199_left.bind (run row17503Orientation.signs 4 0x9041518353a8a381)) = box17503_10_gram200_run0 := by decide +kernel

private theorem box17503_10_gram200_run : box17503_10_gram199_left.bind (run row17503Orientation.signs 4 0x9041518353a8a381) = box17503_10_gram200_run0 :=
  box17503_10_gram200_run0_eq

private def box17503_10_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram200_run0 0 0 8 10 (-161370278254331) false).map Grid.toRows)
private def box17503_10_gram200_left : Option (Grid 11) := box17503_10_gram200_leftRows.map Grid.ofRows
private theorem box17503_10_gram200_left_eq : splitChild? row17503Orientation.signs box17503_10_gram200_run0 0 0 8 10 (-161370278254331) false = box17503_10_gram200_left := by decide +kernel

private def box17503_10_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram200_run0 0 0 8 10 (-161370278254331) true).map Grid.toRows)
private def box17503_10_gram200_right : Option (Grid 11) := box17503_10_gram200_rightRows.map Grid.ofRows
private theorem box17503_10_gram200_right_eq : splitChild? row17503Orientation.signs box17503_10_gram200_run0 0 0 8 10 (-161370278254331) true = box17503_10_gram200_right := by decide +kernel

private def box17503_10_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram200_left.bind (run row17503Orientation.signs 8 0x82a5918497a187a1a25184a0a98051a89184a081))).map Grid.toRows)
private def box17503_10_gram201_run0 : Option (Grid 11) := box17503_10_gram201_run0Rows.map Grid.ofRows
private theorem box17503_10_gram201_run0_eq : (box17503_10_gram200_left.bind (run row17503Orientation.signs 8 0x82a5918497a187a1a25184a0a98051a89184a081)) = box17503_10_gram201_run0 := by decide +kernel

private def box17503_10_gram201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram201_run0.bind (run row17503Orientation.signs 2 0x82a59184))).map Grid.toRows)
private def box17503_10_gram201_run8 : Option (Grid 11) := box17503_10_gram201_run8Rows.map Grid.ofRows
private theorem box17503_10_gram201_run8_eq : (box17503_10_gram201_run0.bind (run row17503Orientation.signs 2 0x82a59184)) = box17503_10_gram201_run8 := by decide +kernel

private theorem box17503_10_gram201_run : box17503_10_gram200_left.bind (run row17503Orientation.signs 10 0x82a5918497a187a1a25184a0a98051a89184a081) = box17503_10_gram201_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x82a5918497a187a1a25184a0a98051a89184a081 box17503_10_gram201_run0_eq (box17503_10_gram201_run8_eq)

private def box17503_10_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram201_run8 0 0 1 8 (113882409923818) false).map Grid.toRows)
private def box17503_10_gram201_left : Option (Grid 11) := box17503_10_gram201_leftRows.map Grid.ofRows
private theorem box17503_10_gram201_left_eq : splitChild? row17503Orientation.signs box17503_10_gram201_run8 0 0 1 8 (113882409923818) false = box17503_10_gram201_left := by decide +kernel

private def box17503_10_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram201_run8 0 0 1 8 (113882409923818) true).map Grid.toRows)
private def box17503_10_gram201_right : Option (Grid 11) := box17503_10_gram201_rightRows.map Grid.ofRows
private theorem box17503_10_gram201_right_eq : splitChild? row17503Orientation.signs box17503_10_gram201_run8 0 0 1 8 (113882409923818) true = box17503_10_gram201_right := by decide +kernel

private def box17503_10_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram201_left.bind (run row17503Orientation.signs 8 0x21877296927682a5a285718387a192a182a172a1a2818271a2512180))).map Grid.toRows)
private def box17503_10_gram202_run0 : Option (Grid 11) := box17503_10_gram202_run0Rows.map Grid.ofRows
private theorem box17503_10_gram202_run0_eq : (box17503_10_gram201_left.bind (run row17503Orientation.signs 8 0x21877296927682a5a285718387a192a182a172a1a2818271a2512180)) = box17503_10_gram202_run0 := by decide +kernel

private def box17503_10_gram202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram202_run0.bind (run row17503Orientation.signs 6 0x21877296927682a5a2857183))).map Grid.toRows)
private def box17503_10_gram202_run8 : Option (Grid 11) := box17503_10_gram202_run8Rows.map Grid.ofRows
private theorem box17503_10_gram202_run8_eq : (box17503_10_gram202_run0.bind (run row17503Orientation.signs 6 0x21877296927682a5a2857183)) = box17503_10_gram202_run8 := by decide +kernel

private theorem box17503_10_gram202_run : box17503_10_gram201_left.bind (run row17503Orientation.signs 14 0x21877296927682a5a285718387a192a182a172a1a2818271a2512180) = box17503_10_gram202_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x21877296927682a5a285718387a192a182a172a1a2818271a2512180 box17503_10_gram202_run0_eq (box17503_10_gram202_run8_eq)

def box17503_10_gram202 : Tree 11 := .close 14 0x21877296927682a5a285718387a192a182a172a1a2818271a2512180
private theorem box17503_10_gram202_checked : box17503_10_gram202.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram201_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram202_run (by decide +kernel)

private def box17503_10_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram201_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a25182a02180a0818031))).map Grid.toRows)
private def box17503_10_gram203_run0 : Option (Grid 11) := box17503_10_gram203_run0Rows.map Grid.ofRows
private theorem box17503_10_gram203_run0_eq : (box17503_10_gram201_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a25182a02180a0818031)) = box17503_10_gram203_run0 := by decide +kernel

private def box17503_10_gram203_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram203_run0.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_10_gram203_run8 : Option (Grid 11) := box17503_10_gram203_run8Rows.map Grid.ofRows
private theorem box17503_10_gram203_run8_eq : (box17503_10_gram203_run0.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_10_gram203_run8 := by decide +kernel

private theorem box17503_10_gram203_run : box17503_10_gram201_right.bind (run row17503Orientation.signs 9 0x21a77296a28592a1a25182a02180a0818031) = box17503_10_gram203_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x21a77296a28592a1a25182a02180a0818031 box17503_10_gram203_run0_eq (box17503_10_gram203_run8_eq)

def box17503_10_gram203 : Tree 11 := .close 9 0x21a77296a28592a1a25182a02180a0818031
private theorem box17503_10_gram203_checked : box17503_10_gram203.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram201_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram203_run (by decide +kernel)

def box17503_10_gram201 : Tree 11 := .split 10 0x82a5918497a187a1a25184a0a98051a89184a081 1 8 (113882409923818) box17503_10_gram202 box17503_10_gram203
private theorem box17503_10_gram201_checked : box17503_10_gram201.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram200_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram201_run box17503_10_gram201_left_eq box17503_10_gram201_right_eq box17503_10_gram202_checked box17503_10_gram203_checked

private def box17503_10_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram200_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a1a28182a0a9802180215050a882a5a2859184908450a282a1a25151a884a1a081))).map Grid.toRows)
private def box17503_10_gram204_run0 : Option (Grid 11) := box17503_10_gram204_run0Rows.map Grid.ofRows
private theorem box17503_10_gram204_run0_eq : (box17503_10_gram200_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a1a28182a0a9802180215050a882a5a2859184908450a282a1a25151a884a1a081)) = box17503_10_gram204_run0 := by decide +kernel

private def box17503_10_gram204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram204_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a1a28182a0a9802180215050a882a5a285))).map Grid.toRows)
private def box17503_10_gram204_run8 : Option (Grid 11) := box17503_10_gram204_run8Rows.map Grid.ofRows
private theorem box17503_10_gram204_run8_eq : (box17503_10_gram204_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a1a28182a0a9802180215050a882a5a285)) = box17503_10_gram204_run8 := by decide +kernel

private def box17503_10_gram204_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram204_run8.bind (run row17503Orientation.signs 6 0x21a77296a28597a192a182a1))).map Grid.toRows)
private def box17503_10_gram204_run16 : Option (Grid 11) := box17503_10_gram204_run16Rows.map Grid.ofRows
private theorem box17503_10_gram204_run16_eq : (box17503_10_gram204_run8.bind (run row17503Orientation.signs 6 0x21a77296a28597a192a182a1)) = box17503_10_gram204_run16 := by decide +kernel

private theorem box17503_10_gram204_run : box17503_10_gram200_right.bind (run row17503Orientation.signs 22 0x21a77296a28597a192a182a1a28182a0a9802180215050a882a5a2859184908450a282a1a25151a884a1a081) = box17503_10_gram204_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x21a77296a28597a192a182a1a28182a0a9802180215050a882a5a2859184908450a282a1a25151a884a1a081 box17503_10_gram204_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x21a77296a28597a192a182a1a28182a0a9802180215050a882a5a285 box17503_10_gram204_run8_eq (box17503_10_gram204_run16_eq))

def box17503_10_gram204 : Tree 11 := .close 22 0x21a77296a28597a192a182a1a28182a0a9802180215050a882a5a2859184908450a282a1a25151a884a1a081
private theorem box17503_10_gram204_checked : box17503_10_gram204.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram200_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram204_run (by decide +kernel)

def box17503_10_gram200 : Tree 11 := .split 4 0x9041518353a8a381 8 10 (-161370278254331) box17503_10_gram201 box17503_10_gram204
private theorem box17503_10_gram200_checked : box17503_10_gram200.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram199_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram200_run box17503_10_gram200_left_eq box17503_10_gram200_right_eq box17503_10_gram201_checked box17503_10_gram204_checked

private def box17503_10_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram199_right.bind (run row17503Orientation.signs 7 0x518353a8a3819041a31091a4a081))).map Grid.toRows)
private def box17503_10_gram205_run0 : Option (Grid 11) := box17503_10_gram205_run0Rows.map Grid.ofRows
private theorem box17503_10_gram205_run0_eq : (box17503_10_gram199_right.bind (run row17503Orientation.signs 7 0x518353a8a3819041a31091a4a081)) = box17503_10_gram205_run0 := by decide +kernel

private theorem box17503_10_gram205_run : box17503_10_gram199_right.bind (run row17503Orientation.signs 7 0x518353a8a3819041a31091a4a081) = box17503_10_gram205_run0 :=
  box17503_10_gram205_run0_eq

private def box17503_10_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram205_run0 0 0 8 10 (-161370278254331) false).map Grid.toRows)
private def box17503_10_gram205_left : Option (Grid 11) := box17503_10_gram205_leftRows.map Grid.ofRows
private theorem box17503_10_gram205_left_eq : splitChild? row17503Orientation.signs box17503_10_gram205_run0 0 0 8 10 (-161370278254331) false = box17503_10_gram205_left := by decide +kernel

private def box17503_10_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram205_run0 0 0 8 10 (-161370278254331) true).map Grid.toRows)
private def box17503_10_gram205_right : Option (Grid 11) := box17503_10_gram205_rightRows.map Grid.ofRows
private theorem box17503_10_gram205_right_eq : splitChild? row17503Orientation.signs box17503_10_gram205_run0 0 0 8 10 (-161370278254331) true = box17503_10_gram205_right := by decide +kernel

private def box17503_10_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram205_left.bind (run row17503Orientation.signs 8 0x97a1a980605290a151a850a89184a08184a0a980))).map Grid.toRows)
private def box17503_10_gram206_run0 : Option (Grid 11) := box17503_10_gram206_run0Rows.map Grid.ofRows
private theorem box17503_10_gram206_run0_eq : (box17503_10_gram205_left.bind (run row17503Orientation.signs 8 0x97a1a980605290a151a850a89184a08184a0a980)) = box17503_10_gram206_run0 := by decide +kernel

private def box17503_10_gram206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram206_run0.bind (run row17503Orientation.signs 2 0x97a1a980))).map Grid.toRows)
private def box17503_10_gram206_run8 : Option (Grid 11) := box17503_10_gram206_run8Rows.map Grid.ofRows
private theorem box17503_10_gram206_run8_eq : (box17503_10_gram206_run0.bind (run row17503Orientation.signs 2 0x97a1a980)) = box17503_10_gram206_run8 := by decide +kernel

private theorem box17503_10_gram206_run : box17503_10_gram205_left.bind (run row17503Orientation.signs 10 0x97a1a980605290a151a850a89184a08184a0a980) = box17503_10_gram206_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x97a1a980605290a151a850a89184a08184a0a980 box17503_10_gram206_run0_eq (box17503_10_gram206_run8_eq)

private def box17503_10_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram206_run8 0 0 1 8 (113882409923818) false).map Grid.toRows)
private def box17503_10_gram206_left : Option (Grid 11) := box17503_10_gram206_leftRows.map Grid.ofRows
private theorem box17503_10_gram206_left_eq : splitChild? row17503Orientation.signs box17503_10_gram206_run8 0 0 1 8 (113882409923818) false = box17503_10_gram206_left := by decide +kernel

private def box17503_10_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram206_run8 0 0 1 8 (113882409923818) true).map Grid.toRows)
private def box17503_10_gram206_right : Option (Grid 11) := box17503_10_gram206_rightRows.map Grid.ofRows
private theorem box17503_10_gram206_right_eq : splitChild? row17503Orientation.signs box17503_10_gram206_run8 0 0 1 8 (113882409923818) true = box17503_10_gram206_right := by decide +kernel

private def box17503_10_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram206_left.bind (run row17503Orientation.signs 8 0xa852a27182a021a0a280729682a5a28592a182a1a081a25180312180))).map Grid.toRows)
private def box17503_10_gram207_run0 : Option (Grid 11) := box17503_10_gram207_run0Rows.map Grid.ofRows
private theorem box17503_10_gram207_run0_eq : (box17503_10_gram206_left.bind (run row17503Orientation.signs 8 0xa852a27182a021a0a280729682a5a28592a182a1a081a25180312180)) = box17503_10_gram207_run0 := by decide +kernel

private def box17503_10_gram207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram207_run0.bind (run row17503Orientation.signs 6 0xa852a27182a021a0a2807296))).map Grid.toRows)
private def box17503_10_gram207_run8 : Option (Grid 11) := box17503_10_gram207_run8Rows.map Grid.ofRows
private theorem box17503_10_gram207_run8_eq : (box17503_10_gram207_run0.bind (run row17503Orientation.signs 6 0xa852a27182a021a0a2807296)) = box17503_10_gram207_run8 := by decide +kernel

private theorem box17503_10_gram207_run : box17503_10_gram206_left.bind (run row17503Orientation.signs 14 0xa852a27182a021a0a280729682a5a28592a182a1a081a25180312180) = box17503_10_gram207_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa852a27182a021a0a280729682a5a28592a182a1a081a25180312180 box17503_10_gram207_run0_eq (box17503_10_gram207_run8_eq)

def box17503_10_gram207 : Tree 11 := .close 14 0xa852a27182a021a0a280729682a5a28592a182a1a081a25180312180
private theorem box17503_10_gram207_checked : box17503_10_gram207.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram206_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram207_run (by decide +kernel)

private def box17503_10_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram206_right.bind (run row17503Orientation.signs 8 0x8642867187214280218082408420612021a772964296927682a5a285619492a172a142a14081a25182a042a0a9806480218051a8918484a140a1a08190818031))).map Grid.toRows)
private def box17503_10_gram208_run0 : Option (Grid 11) := box17503_10_gram208_run0Rows.map Grid.ofRows
private theorem box17503_10_gram208_run0_eq : (box17503_10_gram206_right.bind (run row17503Orientation.signs 8 0x8642867187214280218082408420612021a772964296927682a5a285619492a172a142a14081a25182a042a0a9806480218051a8918484a140a1a08190818031)) = box17503_10_gram208_run0 := by decide +kernel

private def box17503_10_gram208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram208_run0.bind (run row17503Orientation.signs 8 0x8642867187214280218082408420612021a772964296927682a5a285619492a172a142a14081a25182a042a0a9806480))).map Grid.toRows)
private def box17503_10_gram208_run8 : Option (Grid 11) := box17503_10_gram208_run8Rows.map Grid.ofRows
private theorem box17503_10_gram208_run8_eq : (box17503_10_gram208_run0.bind (run row17503Orientation.signs 8 0x8642867187214280218082408420612021a772964296927682a5a285619492a172a142a14081a25182a042a0a9806480)) = box17503_10_gram208_run8 := by decide +kernel

private def box17503_10_gram208_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram208_run8.bind (run row17503Orientation.signs 8 0x8642867187214280218082408420612021a772964296927682a5a285619492a1))).map Grid.toRows)
private def box17503_10_gram208_run16 : Option (Grid 11) := box17503_10_gram208_run16Rows.map Grid.ofRows
private theorem box17503_10_gram208_run16_eq : (box17503_10_gram208_run8.bind (run row17503Orientation.signs 8 0x8642867187214280218082408420612021a772964296927682a5a285619492a1)) = box17503_10_gram208_run16 := by decide +kernel

private def box17503_10_gram208_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram208_run16.bind (run row17503Orientation.signs 8 0x86428671872142802180824084206120))).map Grid.toRows)
private def box17503_10_gram208_run24 : Option (Grid 11) := box17503_10_gram208_run24Rows.map Grid.ofRows
private theorem box17503_10_gram208_run24_eq : (box17503_10_gram208_run16.bind (run row17503Orientation.signs 8 0x86428671872142802180824084206120)) = box17503_10_gram208_run24 := by decide +kernel

private theorem box17503_10_gram208_run : box17503_10_gram206_right.bind (run row17503Orientation.signs 32 0x8642867187214280218082408420612021a772964296927682a5a285619492a172a142a14081a25182a042a0a9806480218051a8918484a140a1a08190818031) = box17503_10_gram208_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x8642867187214280218082408420612021a772964296927682a5a285619492a172a142a14081a25182a042a0a9806480218051a8918484a140a1a08190818031 box17503_10_gram208_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x8642867187214280218082408420612021a772964296927682a5a285619492a172a142a14081a25182a042a0a9806480 box17503_10_gram208_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x8642867187214280218082408420612021a772964296927682a5a285619492a1 box17503_10_gram208_run16_eq (box17503_10_gram208_run24_eq)))

def box17503_10_gram208 : Tree 11 := .close 32 0x8642867187214280218082408420612021a772964296927682a5a285619492a172a142a14081a25182a042a0a9806480218051a8918484a140a1a08190818031
private theorem box17503_10_gram208_checked : box17503_10_gram208.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram206_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram208_run (by decide +kernel)

def box17503_10_gram206 : Tree 11 := .split 10 0x97a1a980605290a151a850a89184a08184a0a980 1 8 (113882409923818) box17503_10_gram207 box17503_10_gram208
private theorem box17503_10_gram206_checked : box17503_10_gram206.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram205_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram206_run box17503_10_gram206_left_eq box17503_10_gram206_right_eq box17503_10_gram207_checked box17503_10_gram208_checked

private def box17503_10_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram205_right.bind (run row17503Orientation.signs 8 0x97a1a98090a1a9809184904184a0408151a887a184a1a081))).map Grid.toRows)
private def box17503_10_gram209_run0 : Option (Grid 11) := box17503_10_gram209_run0Rows.map Grid.ofRows
private theorem box17503_10_gram209_run0_eq : (box17503_10_gram205_right.bind (run row17503Orientation.signs 8 0x97a1a98090a1a9809184904184a0408151a887a184a1a081)) = box17503_10_gram209_run0 := by decide +kernel

private def box17503_10_gram209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram209_run0.bind (run row17503Orientation.signs 4 0x97a1a98090a1a980))).map Grid.toRows)
private def box17503_10_gram209_run8 : Option (Grid 11) := box17503_10_gram209_run8Rows.map Grid.ofRows
private theorem box17503_10_gram209_run8_eq : (box17503_10_gram209_run0.bind (run row17503Orientation.signs 4 0x97a1a98090a1a980)) = box17503_10_gram209_run8 := by decide +kernel

private theorem box17503_10_gram209_run : box17503_10_gram205_right.bind (run row17503Orientation.signs 12 0x97a1a98090a1a9809184904184a0408151a887a184a1a081) = box17503_10_gram209_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x97a1a98090a1a9809184904184a0408151a887a184a1a081 box17503_10_gram209_run0_eq (box17503_10_gram209_run8_eq)

private def box17503_10_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram209_run8 0 0 1 8 (113882409923818) false).map Grid.toRows)
private def box17503_10_gram209_left : Option (Grid 11) := box17503_10_gram209_leftRows.map Grid.ofRows
private theorem box17503_10_gram209_left_eq : splitChild? row17503Orientation.signs box17503_10_gram209_run8 0 0 1 8 (113882409923818) false = box17503_10_gram209_left := by decide +kernel

private def box17503_10_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram209_run8 0 0 1 8 (113882409923818) true).map Grid.toRows)
private def box17503_10_gram209_right : Option (Grid 11) := box17503_10_gram209_rightRows.map Grid.ofRows
private theorem box17503_10_gram209_right_eq : splitChild? row17503Orientation.signs box17503_10_gram209_run8 0 0 1 8 (113882409923818) true = box17503_10_gram209_right := by decide +kernel

private def box17503_10_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram209_left.bind (run row17503Orientation.signs 8 0x21a721877296927682a5a285718387a192a182a172a1a2818271a2512180))).map Grid.toRows)
private def box17503_10_gram210_run0 : Option (Grid 11) := box17503_10_gram210_run0Rows.map Grid.ofRows
private theorem box17503_10_gram210_run0_eq : (box17503_10_gram209_left.bind (run row17503Orientation.signs 8 0x21a721877296927682a5a285718387a192a182a172a1a2818271a2512180)) = box17503_10_gram210_run0 := by decide +kernel

private def box17503_10_gram210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram210_run0.bind (run row17503Orientation.signs 7 0x21a721877296927682a5a2857183))).map Grid.toRows)
private def box17503_10_gram210_run8 : Option (Grid 11) := box17503_10_gram210_run8Rows.map Grid.ofRows
private theorem box17503_10_gram210_run8_eq : (box17503_10_gram210_run0.bind (run row17503Orientation.signs 7 0x21a721877296927682a5a2857183)) = box17503_10_gram210_run8 := by decide +kernel

private theorem box17503_10_gram210_run : box17503_10_gram209_left.bind (run row17503Orientation.signs 15 0x21a721877296927682a5a285718387a192a182a172a1a2818271a2512180) = box17503_10_gram210_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a721877296927682a5a285718387a192a182a172a1a2818271a2512180 box17503_10_gram210_run0_eq (box17503_10_gram210_run8_eq)

def box17503_10_gram210 : Tree 11 := .close 15 0x21a721877296927682a5a285718387a192a182a172a1a2818271a2512180
private theorem box17503_10_gram210_checked : box17503_10_gram210.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram209_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram210_run (by decide +kernel)

private def box17503_10_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram209_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a9802180918484a1a0818031))).map Grid.toRows)
private def box17503_10_gram211_run0 : Option (Grid 11) := box17503_10_gram211_run0Rows.map Grid.ofRows
private theorem box17503_10_gram211_run0_eq : (box17503_10_gram209_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a9802180918484a1a0818031)) = box17503_10_gram211_run0 := by decide +kernel

private def box17503_10_gram211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram211_run0.bind (run row17503Orientation.signs 5 0x21a77296a28597a192a1))).map Grid.toRows)
private def box17503_10_gram211_run8 : Option (Grid 11) := box17503_10_gram211_run8Rows.map Grid.ofRows
private theorem box17503_10_gram211_run8_eq : (box17503_10_gram211_run0.bind (run row17503Orientation.signs 5 0x21a77296a28597a192a1)) = box17503_10_gram211_run8 := by decide +kernel

private theorem box17503_10_gram211_run : box17503_10_gram209_right.bind (run row17503Orientation.signs 13 0x21a77296a28597a192a1a25182a0a9802180918484a1a0818031) = box17503_10_gram211_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x21a77296a28597a192a1a25182a0a9802180918484a1a0818031 box17503_10_gram211_run0_eq (box17503_10_gram211_run8_eq)

def box17503_10_gram211 : Tree 11 := .close 13 0x21a77296a28597a192a1a25182a0a9802180918484a1a0818031
private theorem box17503_10_gram211_checked : box17503_10_gram211.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram209_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram211_run (by decide +kernel)

def box17503_10_gram209 : Tree 11 := .split 12 0x97a1a98090a1a9809184904184a0408151a887a184a1a081 1 8 (113882409923818) box17503_10_gram210 box17503_10_gram211
private theorem box17503_10_gram209_checked : box17503_10_gram209.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram205_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram209_run box17503_10_gram209_left_eq box17503_10_gram209_right_eq box17503_10_gram210_checked box17503_10_gram211_checked

def box17503_10_gram205 : Tree 11 := .split 7 0x518353a8a3819041a31091a4a081 8 10 (-161370278254331) box17503_10_gram206 box17503_10_gram209
private theorem box17503_10_gram205_checked : box17503_10_gram205.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram199_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram205_run box17503_10_gram205_left_eq box17503_10_gram205_right_eq box17503_10_gram206_checked box17503_10_gram209_checked

def box17503_10_gram199 : Tree 11 := .split 3 0xa04140818031 1 10 (86218335450390) box17503_10_gram200 box17503_10_gram205
private theorem box17503_10_gram199_checked : box17503_10_gram199.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram198_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram199_run box17503_10_gram199_left_eq box17503_10_gram199_right_eq box17503_10_gram200_checked box17503_10_gram205_checked

private def box17503_10_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram198_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_10_gram212_run0 : Option (Grid 11) := box17503_10_gram212_run0Rows.map Grid.ofRows
private theorem box17503_10_gram212_run0_eq : (box17503_10_gram198_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_10_gram212_run0 := by decide +kernel

private theorem box17503_10_gram212_run : box17503_10_gram198_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_10_gram212_run0 :=
  box17503_10_gram212_run0_eq

private def box17503_10_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram212_run0 0 0 1 10 (86218335450390) false).map Grid.toRows)
private def box17503_10_gram212_left : Option (Grid 11) := box17503_10_gram212_leftRows.map Grid.ofRows
private theorem box17503_10_gram212_left_eq : splitChild? row17503Orientation.signs box17503_10_gram212_run0 0 0 1 10 (86218335450390) false = box17503_10_gram212_left := by decide +kernel

private def box17503_10_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram212_run0 0 0 1 10 (86218335450390) true).map Grid.toRows)
private def box17503_10_gram212_right : Option (Grid 11) := box17503_10_gram212_rightRows.map Grid.ofRows
private theorem box17503_10_gram212_right_eq : splitChild? row17503Orientation.signs box17503_10_gram212_run0 0 0 1 10 (86218335450390) true = box17503_10_gram212_right := by decide +kernel

private def box17503_10_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram212_left.bind (run row17503Orientation.signs 6 0xa3859083938153a89184a981))).map Grid.toRows)
private def box17503_10_gram213_run0 : Option (Grid 11) := box17503_10_gram213_run0Rows.map Grid.ofRows
private theorem box17503_10_gram213_run0_eq : (box17503_10_gram212_left.bind (run row17503Orientation.signs 6 0xa3859083938153a89184a981)) = box17503_10_gram213_run0 := by decide +kernel

private theorem box17503_10_gram213_run : box17503_10_gram212_left.bind (run row17503Orientation.signs 6 0xa3859083938153a89184a981) = box17503_10_gram213_run0 :=
  box17503_10_gram213_run0_eq

private def box17503_10_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram213_run0 0 0 8 10 (-161370278254331) false).map Grid.toRows)
private def box17503_10_gram213_left : Option (Grid 11) := box17503_10_gram213_leftRows.map Grid.ofRows
private theorem box17503_10_gram213_left_eq : splitChild? row17503Orientation.signs box17503_10_gram213_run0 0 0 8 10 (-161370278254331) false = box17503_10_gram213_left := by decide +kernel

private def box17503_10_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram213_run0 0 0 8 10 (-161370278254331) true).map Grid.toRows)
private def box17503_10_gram213_right : Option (Grid 11) := box17503_10_gram213_rightRows.map Grid.ofRows
private theorem box17503_10_gram213_right_eq : splitChild? row17503Orientation.signs box17503_10_gram213_run0 0 0 8 10 (-161370278254331) true = box17503_10_gram213_right := by decide +kernel

private def box17503_10_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram213_left.bind (run row17503Orientation.signs 8 0x90a1a04140314381a94153a891a884a1a381a081))).map Grid.toRows)
private def box17503_10_gram214_run0 : Option (Grid 11) := box17503_10_gram214_run0Rows.map Grid.ofRows
private theorem box17503_10_gram214_run0_eq : (box17503_10_gram213_left.bind (run row17503Orientation.signs 8 0x90a1a04140314381a94153a891a884a1a381a081)) = box17503_10_gram214_run0 := by decide +kernel

private def box17503_10_gram214_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram214_run0.bind (run row17503Orientation.signs 2 0x90a1a041))).map Grid.toRows)
private def box17503_10_gram214_run8 : Option (Grid 11) := box17503_10_gram214_run8Rows.map Grid.ofRows
private theorem box17503_10_gram214_run8_eq : (box17503_10_gram214_run0.bind (run row17503Orientation.signs 2 0x90a1a041)) = box17503_10_gram214_run8 := by decide +kernel

private theorem box17503_10_gram214_run : box17503_10_gram213_left.bind (run row17503Orientation.signs 10 0x90a1a04140314381a94153a891a884a1a381a081) = box17503_10_gram214_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x90a1a04140314381a94153a891a884a1a381a081 box17503_10_gram214_run0_eq (box17503_10_gram214_run8_eq)

private def box17503_10_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram214_run8 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram214_left : Option (Grid 11) := box17503_10_gram214_leftRows.map Grid.ofRows
private theorem box17503_10_gram214_left_eq : splitChild? row17503Orientation.signs box17503_10_gram214_run8 0 0 1 8 (138186364133098) false = box17503_10_gram214_left := by decide +kernel

private def box17503_10_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram214_run8 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram214_right : Option (Grid 11) := box17503_10_gram214_rightRows.map Grid.ofRows
private theorem box17503_10_gram214_right_eq : splitChild? row17503Orientation.signs box17503_10_gram214_run8 0 0 1 8 (138186364133098) true = box17503_10_gram214_right := by decide +kernel

private def box17503_10_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram214_left.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a182a172a1a251a9802180215051a850a85183a0818031))).map Grid.toRows)
private def box17503_10_gram215_run0 : Option (Grid 11) := box17503_10_gram215_run0Rows.map Grid.ofRows
private theorem box17503_10_gram215_run0_eq : (box17503_10_gram214_left.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a182a172a1a251a9802180215051a850a85183a0818031)) = box17503_10_gram215_run0 := by decide +kernel

private def box17503_10_gram215_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram215_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a182a172a1a251))).map Grid.toRows)
private def box17503_10_gram215_run8 : Option (Grid 11) := box17503_10_gram215_run8Rows.map Grid.ofRows
private theorem box17503_10_gram215_run8_eq : (box17503_10_gram215_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a182a172a1a251)) = box17503_10_gram215_run8 := by decide +kernel

private def box17503_10_gram215_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram215_run8.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_10_gram215_run16 : Option (Grid 11) := box17503_10_gram215_run16Rows.map Grid.ofRows
private theorem box17503_10_gram215_run16_eq : (box17503_10_gram215_run8.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_10_gram215_run16 := by decide +kernel

private theorem box17503_10_gram215_run : box17503_10_gram214_left.bind (run row17503Orientation.signs 17 0x21a772969276a28597a192a182a172a1a251a9802180215051a850a85183a0818031) = box17503_10_gram215_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a772969276a28597a192a182a172a1a251a9802180215051a850a85183a0818031 box17503_10_gram215_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a772969276a28597a192a182a172a1a251 box17503_10_gram215_run8_eq (box17503_10_gram215_run16_eq))

def box17503_10_gram215 : Tree 11 := .close 17 0x21a772969276a28597a192a182a172a1a251a9802180215051a850a85183a0818031
private theorem box17503_10_gram215_checked : box17503_10_gram215.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram214_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram215_run (by decide +kernel)

private def box17503_10_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram214_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a2518231a98021805120321050a897a1a0819081a041403121a0a98051a89184718387a184a14381a0818031))).map Grid.toRows)
private def box17503_10_gram216_run0 : Option (Grid 11) := box17503_10_gram216_run0Rows.map Grid.ofRows
private theorem box17503_10_gram216_run0_eq : (box17503_10_gram214_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a2518231a98021805120321050a897a1a0819081a041403121a0a98051a89184718387a184a14381a0818031)) = box17503_10_gram216_run0 := by decide +kernel

private def box17503_10_gram216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram216_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a2518231a98021805120321050a897a1a0819081a041403121a0a980))).map Grid.toRows)
private def box17503_10_gram216_run8 : Option (Grid 11) := box17503_10_gram216_run8Rows.map Grid.ofRows
private theorem box17503_10_gram216_run8_eq : (box17503_10_gram216_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a2518231a98021805120321050a897a1a0819081a041403121a0a980)) = box17503_10_gram216_run8 := by decide +kernel

private def box17503_10_gram216_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram216_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a2518231a980218051203210))).map Grid.toRows)
private def box17503_10_gram216_run16 : Option (Grid 11) := box17503_10_gram216_run16Rows.map Grid.ofRows
private theorem box17503_10_gram216_run16_eq : (box17503_10_gram216_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a2518231a980218051203210)) = box17503_10_gram216_run16 := by decide +kernel

private def box17503_10_gram216_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram216_run16.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_10_gram216_run24 : Option (Grid 11) := box17503_10_gram216_run24Rows.map Grid.ofRows
private theorem box17503_10_gram216_run24_eq : (box17503_10_gram216_run16.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_10_gram216_run24 := by decide +kernel

private theorem box17503_10_gram216_run : box17503_10_gram214_right.bind (run row17503Orientation.signs 26 0x21a77296a28592a1a2518231a98021805120321050a897a1a0819081a041403121a0a98051a89184718387a184a14381a0818031) = box17503_10_gram216_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a77296a28592a1a2518231a98021805120321050a897a1a0819081a041403121a0a98051a89184718387a184a14381a0818031 box17503_10_gram216_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a77296a28592a1a2518231a98021805120321050a897a1a0819081a041403121a0a980 box17503_10_gram216_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a77296a28592a1a2518231a980218051203210 box17503_10_gram216_run16_eq (box17503_10_gram216_run24_eq)))

def box17503_10_gram216 : Tree 11 := .close 26 0x21a77296a28592a1a2518231a98021805120321050a897a1a0819081a041403121a0a98051a89184718387a184a14381a0818031
private theorem box17503_10_gram216_checked : box17503_10_gram216.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram214_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram216_run (by decide +kernel)

def box17503_10_gram214 : Tree 11 := .split 10 0x90a1a04140314381a94153a891a884a1a381a081 1 8 (138186364133098) box17503_10_gram215 box17503_10_gram216
private theorem box17503_10_gram214_checked : box17503_10_gram214.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram213_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram214_run box17503_10_gram214_left_eq box17503_10_gram214_right_eq box17503_10_gram215_checked box17503_10_gram216_checked

private def box17503_10_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram213_right.bind (run row17503Orientation.signs 8 0x21766194645391a265929582637292a172a182312130321021a953a832a87296927682a5a28592a172a1a32182a021802130321032a882a5a28582a0a25121a0a25121a0a25121a054a1a25151a8512050a897a14381a081a031918484a1a381))).map Grid.toRows)
private def box17503_10_gram217_run0 : Option (Grid 11) := box17503_10_gram217_run0Rows.map Grid.ofRows
private theorem box17503_10_gram217_run0_eq : (box17503_10_gram213_right.bind (run row17503Orientation.signs 8 0x21766194645391a265929582637292a172a182312130321021a953a832a87296927682a5a28592a172a1a32182a021802130321032a882a5a28582a0a25121a0a25121a0a25121a054a1a25151a8512050a897a14381a081a031918484a1a381)) = box17503_10_gram217_run0 := by decide +kernel

private def box17503_10_gram217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram217_run0.bind (run row17503Orientation.signs 8 0x21766194645391a265929582637292a172a182312130321021a953a832a87296927682a5a28592a172a1a32182a021802130321032a882a5a28582a0a25121a0a25121a0a25121a054a1a25151a85120))).map Grid.toRows)
private def box17503_10_gram217_run8 : Option (Grid 11) := box17503_10_gram217_run8Rows.map Grid.ofRows
private theorem box17503_10_gram217_run8_eq : (box17503_10_gram217_run0.bind (run row17503Orientation.signs 8 0x21766194645391a265929582637292a172a182312130321021a953a832a87296927682a5a28592a172a1a32182a021802130321032a882a5a28582a0a25121a0a25121a0a25121a054a1a25151a85120)) = box17503_10_gram217_run8 := by decide +kernel

private def box17503_10_gram217_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram217_run8.bind (run row17503Orientation.signs 8 0x21766194645391a265929582637292a172a182312130321021a953a832a87296927682a5a28592a172a1a32182a021802130321032a882a5a28582a0a25121a0))).map Grid.toRows)
private def box17503_10_gram217_run16 : Option (Grid 11) := box17503_10_gram217_run16Rows.map Grid.ofRows
private theorem box17503_10_gram217_run16_eq : (box17503_10_gram217_run8.bind (run row17503Orientation.signs 8 0x21766194645391a265929582637292a172a182312130321021a953a832a87296927682a5a28592a172a1a32182a021802130321032a882a5a28582a0a25121a0)) = box17503_10_gram217_run16 := by decide +kernel

private def box17503_10_gram217_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram217_run16.bind (run row17503Orientation.signs 8 0x21766194645391a265929582637292a172a182312130321021a953a832a87296927682a5a28592a172a1a32182a02180))).map Grid.toRows)
private def box17503_10_gram217_run24 : Option (Grid 11) := box17503_10_gram217_run24Rows.map Grid.ofRows
private theorem box17503_10_gram217_run24_eq : (box17503_10_gram217_run16.bind (run row17503Orientation.signs 8 0x21766194645391a265929582637292a172a182312130321021a953a832a87296927682a5a28592a172a1a32182a02180)) = box17503_10_gram217_run24 := by decide +kernel

private def box17503_10_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram217_run24.bind (run row17503Orientation.signs 8 0x21766194645391a265929582637292a172a182312130321021a953a832a87296))).map Grid.toRows)
private def box17503_10_gram217_run32 : Option (Grid 11) := box17503_10_gram217_run32Rows.map Grid.ofRows
private theorem box17503_10_gram217_run32_eq : (box17503_10_gram217_run24.bind (run row17503Orientation.signs 8 0x21766194645391a265929582637292a172a182312130321021a953a832a87296)) = box17503_10_gram217_run32 := by decide +kernel

private def box17503_10_gram217_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram217_run32.bind (run row17503Orientation.signs 8 0x21766194645391a265929582637292a1))).map Grid.toRows)
private def box17503_10_gram217_run40 : Option (Grid 11) := box17503_10_gram217_run40Rows.map Grid.ofRows
private theorem box17503_10_gram217_run40_eq : (box17503_10_gram217_run32.bind (run row17503Orientation.signs 8 0x21766194645391a265929582637292a1)) = box17503_10_gram217_run40 := by decide +kernel

private theorem box17503_10_gram217_run : box17503_10_gram213_right.bind (run row17503Orientation.signs 48 0x21766194645391a265929582637292a172a182312130321021a953a832a87296927682a5a28592a172a1a32182a021802130321032a882a5a28582a0a25121a0a25121a0a25121a054a1a25151a8512050a897a14381a081a031918484a1a381) = box17503_10_gram217_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x21766194645391a265929582637292a172a182312130321021a953a832a87296927682a5a28592a172a1a32182a021802130321032a882a5a28582a0a25121a0a25121a0a25121a054a1a25151a8512050a897a14381a081a031918484a1a381 box17503_10_gram217_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x21766194645391a265929582637292a172a182312130321021a953a832a87296927682a5a28592a172a1a32182a021802130321032a882a5a28582a0a25121a0a25121a0a25121a054a1a25151a85120 box17503_10_gram217_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x21766194645391a265929582637292a172a182312130321021a953a832a87296927682a5a28592a172a1a32182a021802130321032a882a5a28582a0a25121a0 box17503_10_gram217_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x21766194645391a265929582637292a172a182312130321021a953a832a87296927682a5a28592a172a1a32182a02180 box17503_10_gram217_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x21766194645391a265929582637292a172a182312130321021a953a832a87296 box17503_10_gram217_run32_eq (box17503_10_gram217_run40_eq)))))

def box17503_10_gram217 : Tree 11 := .close 48 0x21766194645391a265929582637292a172a182312130321021a953a832a87296927682a5a28592a172a1a32182a021802130321032a882a5a28582a0a25121a0a25121a0a25121a054a1a25151a8512050a897a14381a081a031918484a1a381
private theorem box17503_10_gram217_checked : box17503_10_gram217.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram213_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram217_run (by decide +kernel)

def box17503_10_gram213 : Tree 11 := .split 6 0xa3859083938153a89184a981 8 10 (-161370278254331) box17503_10_gram214 box17503_10_gram217
private theorem box17503_10_gram213_checked : box17503_10_gram213.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram212_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram213_run box17503_10_gram213_left_eq box17503_10_gram213_right_eq box17503_10_gram214_checked box17503_10_gram217_checked

private def box17503_10_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram212_right.bind (run row17503Orientation.signs 8 0xa041403190839381438191a891a484a1))).map Grid.toRows)
private def box17503_10_gram218_run0 : Option (Grid 11) := box17503_10_gram218_run0Rows.map Grid.ofRows
private theorem box17503_10_gram218_run0_eq : (box17503_10_gram212_right.bind (run row17503Orientation.signs 8 0xa041403190839381438191a891a484a1)) = box17503_10_gram218_run0 := by decide +kernel

private theorem box17503_10_gram218_run : box17503_10_gram212_right.bind (run row17503Orientation.signs 8 0xa041403190839381438191a891a484a1) = box17503_10_gram218_run0 :=
  box17503_10_gram218_run0_eq

private def box17503_10_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram218_run0 0 0 8 10 (-161370278254331) false).map Grid.toRows)
private def box17503_10_gram218_left : Option (Grid 11) := box17503_10_gram218_leftRows.map Grid.ofRows
private theorem box17503_10_gram218_left_eq : splitChild? row17503Orientation.signs box17503_10_gram218_run0 0 0 8 10 (-161370278254331) false = box17503_10_gram218_left := by decide +kernel

private def box17503_10_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram218_run0 0 0 8 10 (-161370278254331) true).map Grid.toRows)
private def box17503_10_gram218_right : Option (Grid 11) := box17503_10_gram218_rightRows.map Grid.ofRows
private theorem box17503_10_gram218_right_eq : splitChild? row17503Orientation.signs box17503_10_gram218_run0 0 0 8 10 (-161370278254331) true = box17503_10_gram218_right := by decide +kernel

private def box17503_10_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram218_left.bind (run row17503Orientation.signs 8 0xa0414031a385438153a891a884a190a1a981a381a081))).map Grid.toRows)
private def box17503_10_gram219_run0 : Option (Grid 11) := box17503_10_gram219_run0Rows.map Grid.ofRows
private theorem box17503_10_gram219_run0_eq : (box17503_10_gram218_left.bind (run row17503Orientation.signs 8 0xa0414031a385438153a891a884a190a1a981a381a081)) = box17503_10_gram219_run0 := by decide +kernel

private def box17503_10_gram219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram219_run0.bind (run row17503Orientation.signs 3 0xa0414031a385))).map Grid.toRows)
private def box17503_10_gram219_run8 : Option (Grid 11) := box17503_10_gram219_run8Rows.map Grid.ofRows
private theorem box17503_10_gram219_run8_eq : (box17503_10_gram219_run0.bind (run row17503Orientation.signs 3 0xa0414031a385)) = box17503_10_gram219_run8 := by decide +kernel

private theorem box17503_10_gram219_run : box17503_10_gram218_left.bind (run row17503Orientation.signs 11 0xa0414031a385438153a891a884a190a1a981a381a081) = box17503_10_gram219_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa0414031a385438153a891a884a190a1a981a381a081 box17503_10_gram219_run0_eq (box17503_10_gram219_run8_eq)

private def box17503_10_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram219_run8 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram219_left : Option (Grid 11) := box17503_10_gram219_leftRows.map Grid.ofRows
private theorem box17503_10_gram219_left_eq : splitChild? row17503Orientation.signs box17503_10_gram219_run8 0 0 1 8 (138186364133098) false = box17503_10_gram219_left := by decide +kernel

private def box17503_10_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram219_run8 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram219_right : Option (Grid 11) := box17503_10_gram219_rightRows.map Grid.ofRows
private theorem box17503_10_gram219_right_eq : splitChild? row17503Orientation.signs box17503_10_gram219_run8 0 0 1 8 (138186364133098) true = box17503_10_gram219_right := by decide +kernel

private def box17503_10_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram219_left.bind (run row17503Orientation.signs 8 0x21a921a77296927692a172a1a251a980218051a8518397a121a053a8718387a1a381a08190818031))).map Grid.toRows)
private def box17503_10_gram220_run0 : Option (Grid 11) := box17503_10_gram220_run0Rows.map Grid.ofRows
private theorem box17503_10_gram220_run0_eq : (box17503_10_gram219_left.bind (run row17503Orientation.signs 8 0x21a921a77296927692a172a1a251a980218051a8518397a121a053a8718387a1a381a08190818031)) = box17503_10_gram220_run0 := by decide +kernel

private def box17503_10_gram220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram220_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927692a172a1a251a980218051a8518397a1))).map Grid.toRows)
private def box17503_10_gram220_run8 : Option (Grid 11) := box17503_10_gram220_run8Rows.map Grid.ofRows
private theorem box17503_10_gram220_run8_eq : (box17503_10_gram220_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927692a172a1a251a980218051a8518397a1)) = box17503_10_gram220_run8 := by decide +kernel

private def box17503_10_gram220_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram220_run8.bind (run row17503Orientation.signs 4 0x21a921a772969276))).map Grid.toRows)
private def box17503_10_gram220_run16 : Option (Grid 11) := box17503_10_gram220_run16Rows.map Grid.ofRows
private theorem box17503_10_gram220_run16_eq : (box17503_10_gram220_run8.bind (run row17503Orientation.signs 4 0x21a921a772969276)) = box17503_10_gram220_run16 := by decide +kernel

private theorem box17503_10_gram220_run : box17503_10_gram219_left.bind (run row17503Orientation.signs 20 0x21a921a77296927692a172a1a251a980218051a8518397a121a053a8718387a1a381a08190818031) = box17503_10_gram220_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a921a77296927692a172a1a251a980218051a8518397a121a053a8718387a1a381a08190818031 box17503_10_gram220_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a921a77296927692a172a1a251a980218051a8518397a1 box17503_10_gram220_run8_eq (box17503_10_gram220_run16_eq))

def box17503_10_gram220 : Tree 11 := .close 20 0x21a921a77296927692a172a1a251a980218051a8518397a121a053a8718387a1a381a08190818031
private theorem box17503_10_gram220_checked : box17503_10_gram220.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram219_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram220_run (by decide +kernel)

private def box17503_10_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram219_right.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a1a271823121803210729697a192a121a0a98091a8718387a1a08190818031))).map Grid.toRows)
private def box17503_10_gram221_run0 : Option (Grid 11) := box17503_10_gram221_run0Rows.map Grid.ofRows
private theorem box17503_10_gram221_run0_eq : (box17503_10_gram219_right.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a1a271823121803210729697a192a121a0a98091a8718387a1a08190818031)) = box17503_10_gram221_run0 := by decide +kernel

private def box17503_10_gram221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram221_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a1a271823121803210729697a192a1))).map Grid.toRows)
private def box17503_10_gram221_run8 : Option (Grid 11) := box17503_10_gram221_run8Rows.map Grid.ofRows
private theorem box17503_10_gram221_run8_eq : (box17503_10_gram221_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a1a271823121803210729697a192a1)) = box17503_10_gram221_run8 := by decide +kernel

private def box17503_10_gram221_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram221_run8.bind (run row17503Orientation.signs 5 0x21a72187729682a5a285))).map Grid.toRows)
private def box17503_10_gram221_run16 : Option (Grid 11) := box17503_10_gram221_run16Rows.map Grid.ofRows
private theorem box17503_10_gram221_run16_eq : (box17503_10_gram221_run8.bind (run row17503Orientation.signs 5 0x21a72187729682a5a285)) = box17503_10_gram221_run16 := by decide +kernel

private theorem box17503_10_gram221_run : box17503_10_gram219_right.bind (run row17503Orientation.signs 21 0x21a72187729682a5a28592a1a271823121803210729697a192a121a0a98091a8718387a1a08190818031) = box17503_10_gram221_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a72187729682a5a28592a1a271823121803210729697a192a121a0a98091a8718387a1a08190818031 box17503_10_gram221_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a72187729682a5a28592a1a271823121803210729697a192a1 box17503_10_gram221_run8_eq (box17503_10_gram221_run16_eq))

def box17503_10_gram221 : Tree 11 := .close 21 0x21a72187729682a5a28592a1a271823121803210729697a192a121a0a98091a8718387a1a08190818031
private theorem box17503_10_gram221_checked : box17503_10_gram221.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram219_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram221_run (by decide +kernel)

def box17503_10_gram219 : Tree 11 := .split 11 0xa0414031a385438153a891a884a190a1a981a381a081 1 8 (138186364133098) box17503_10_gram220 box17503_10_gram221
private theorem box17503_10_gram219_checked : box17503_10_gram219.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram218_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram219_run box17503_10_gram219_left_eq box17503_10_gram219_right_eq box17503_10_gram220_checked box17503_10_gram221_checked

private def box17503_10_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram218_right.bind (run row17503Orientation.signs 3 0xa38553a8a381))).map Grid.toRows)
private def box17503_10_gram222_run0 : Option (Grid 11) := box17503_10_gram222_run0Rows.map Grid.ofRows
private theorem box17503_10_gram222_run0_eq : (box17503_10_gram218_right.bind (run row17503Orientation.signs 3 0xa38553a8a381)) = box17503_10_gram222_run0 := by decide +kernel

private theorem box17503_10_gram222_run : box17503_10_gram218_right.bind (run row17503Orientation.signs 3 0xa38553a8a381) = box17503_10_gram222_run0 :=
  box17503_10_gram222_run0_eq

private def box17503_10_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram222_run0 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram222_left : Option (Grid 11) := box17503_10_gram222_leftRows.map Grid.ofRows
private theorem box17503_10_gram222_left_eq : splitChild? row17503Orientation.signs box17503_10_gram222_run0 0 0 1 8 (138186364133098) false = box17503_10_gram222_left := by decide +kernel

private def box17503_10_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram222_run0 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram222_right : Option (Grid 11) := box17503_10_gram222_rightRows.map Grid.ofRows
private theorem box17503_10_gram222_right_eq : splitChild? row17503Orientation.signs box17503_10_gram222_run0 0 0 1 8 (138186364133098) true = box17503_10_gram222_right := by decide +kernel

private def box17503_10_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram222_left.bind (run row17503Orientation.signs 8 0x809490a2a0529052a27172969276a28597a192a172a14081a25182a0a9802180215051a850a8518384a190a1a981a0818031))).map Grid.toRows)
private def box17503_10_gram223_run0 : Option (Grid 11) := box17503_10_gram223_run0Rows.map Grid.ofRows
private theorem box17503_10_gram223_run0_eq : (box17503_10_gram222_left.bind (run row17503Orientation.signs 8 0x809490a2a0529052a27172969276a28597a192a172a14081a25182a0a9802180215051a850a8518384a190a1a981a0818031)) = box17503_10_gram223_run0 := by decide +kernel

private def box17503_10_gram223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram223_run0.bind (run row17503Orientation.signs 8 0x809490a2a0529052a27172969276a28597a192a172a14081a25182a0a98021802150))).map Grid.toRows)
private def box17503_10_gram223_run8 : Option (Grid 11) := box17503_10_gram223_run8Rows.map Grid.ofRows
private theorem box17503_10_gram223_run8_eq : (box17503_10_gram223_run0.bind (run row17503Orientation.signs 8 0x809490a2a0529052a27172969276a28597a192a172a14081a25182a0a98021802150)) = box17503_10_gram223_run8 := by decide +kernel

private def box17503_10_gram223_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram223_run8.bind (run row17503Orientation.signs 8 0x809490a2a0529052a27172969276a28597a1))).map Grid.toRows)
private def box17503_10_gram223_run16 : Option (Grid 11) := box17503_10_gram223_run16Rows.map Grid.ofRows
private theorem box17503_10_gram223_run16_eq : (box17503_10_gram223_run8.bind (run row17503Orientation.signs 8 0x809490a2a0529052a27172969276a28597a1)) = box17503_10_gram223_run16 := by decide +kernel

private def box17503_10_gram223_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram223_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_10_gram223_run24 : Option (Grid 11) := box17503_10_gram223_run24Rows.map Grid.ofRows
private theorem box17503_10_gram223_run24_eq : (box17503_10_gram223_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_10_gram223_run24 := by decide +kernel

private theorem box17503_10_gram223_run : box17503_10_gram222_left.bind (run row17503Orientation.signs 25 0x809490a2a0529052a27172969276a28597a192a172a14081a25182a0a9802180215051a850a8518384a190a1a981a0818031) = box17503_10_gram223_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x809490a2a0529052a27172969276a28597a192a172a14081a25182a0a9802180215051a850a8518384a190a1a981a0818031 box17503_10_gram223_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x809490a2a0529052a27172969276a28597a192a172a14081a25182a0a98021802150 box17503_10_gram223_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2a0529052a27172969276a28597a1 box17503_10_gram223_run16_eq (box17503_10_gram223_run24_eq)))

def box17503_10_gram223 : Tree 11 := .close 25 0x809490a2a0529052a27172969276a28597a192a172a14081a25182a0a9802180215051a850a8518384a190a1a981a0818031
private theorem box17503_10_gram223_checked : box17503_10_gram223.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram222_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram223_run (by decide +kernel)

private def box17503_10_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram222_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a1a25182312180321051a8729682a5a28592a182a021a0a980512050a897a1a0819081a03191a8718387a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_10_gram224_run0 : Option (Grid 11) := box17503_10_gram224_run0Rows.map Grid.ofRows
private theorem box17503_10_gram224_run0_eq : (box17503_10_gram222_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a1a25182312180321051a8729682a5a28592a182a021a0a980512050a897a1a0819081a03191a8718387a190a1a981a381a0818031)) = box17503_10_gram224_run0 := by decide +kernel

private def box17503_10_gram224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram224_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a1a25182312180321051a8729682a5a28592a182a021a0a980512050a897a1a0819081a031))).map Grid.toRows)
private def box17503_10_gram224_run8 : Option (Grid 11) := box17503_10_gram224_run8Rows.map Grid.ofRows
private theorem box17503_10_gram224_run8_eq : (box17503_10_gram224_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a1a25182312180321051a8729682a5a28592a182a021a0a980512050a897a1a0819081a031)) = box17503_10_gram224_run8 := by decide +kernel

private def box17503_10_gram224_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram224_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a1a25182312180321051a8729682a5a28592a182a0))).map Grid.toRows)
private def box17503_10_gram224_run16 : Option (Grid 11) := box17503_10_gram224_run16Rows.map Grid.ofRows
private theorem box17503_10_gram224_run16_eq : (box17503_10_gram224_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a1a25182312180321051a8729682a5a28592a182a0)) = box17503_10_gram224_run16 := by decide +kernel

private def box17503_10_gram224_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram224_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a1a2518231))).map Grid.toRows)
private def box17503_10_gram224_run24 : Option (Grid 11) := box17503_10_gram224_run24Rows.map Grid.ofRows
private theorem box17503_10_gram224_run24_eq : (box17503_10_gram224_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a1a2518231)) = box17503_10_gram224_run24 := by decide +kernel

private def box17503_10_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram224_run24.bind (run row17503Orientation.signs 2 0x21a72197))).map Grid.toRows)
private def box17503_10_gram224_run32 : Option (Grid 11) := box17503_10_gram224_run32Rows.map Grid.ofRows
private theorem box17503_10_gram224_run32_eq : (box17503_10_gram224_run24.bind (run row17503Orientation.signs 2 0x21a72197)) = box17503_10_gram224_run32 := by decide +kernel

private theorem box17503_10_gram224_run : box17503_10_gram222_right.bind (run row17503Orientation.signs 34 0x21a7219772969276a285976292a172a1a25182312180321051a8729682a5a28592a182a021a0a980512050a897a1a0819081a03191a8718387a190a1a981a381a0818031) = box17503_10_gram224_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x21a7219772969276a285976292a172a1a25182312180321051a8729682a5a28592a182a021a0a980512050a897a1a0819081a03191a8718387a190a1a981a381a0818031 box17503_10_gram224_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x21a7219772969276a285976292a172a1a25182312180321051a8729682a5a28592a182a021a0a980512050a897a1a0819081a031 box17503_10_gram224_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x21a7219772969276a285976292a172a1a25182312180321051a8729682a5a28592a182a0 box17503_10_gram224_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x21a7219772969276a285976292a172a1a2518231 box17503_10_gram224_run24_eq (box17503_10_gram224_run32_eq))))

def box17503_10_gram224 : Tree 11 := .close 34 0x21a7219772969276a285976292a172a1a25182312180321051a8729682a5a28592a182a021a0a980512050a897a1a0819081a03191a8718387a190a1a981a381a0818031
private theorem box17503_10_gram224_checked : box17503_10_gram224.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram222_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram224_run (by decide +kernel)

def box17503_10_gram222 : Tree 11 := .split 3 0xa38553a8a381 1 8 (138186364133098) box17503_10_gram223 box17503_10_gram224
private theorem box17503_10_gram222_checked : box17503_10_gram222.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram218_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram222_run box17503_10_gram222_left_eq box17503_10_gram222_right_eq box17503_10_gram223_checked box17503_10_gram224_checked

def box17503_10_gram218 : Tree 11 := .split 8 0xa041403190839381438191a891a484a1 8 10 (-161370278254331) box17503_10_gram219 box17503_10_gram222
private theorem box17503_10_gram218_checked : box17503_10_gram218.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram212_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram218_run box17503_10_gram218_left_eq box17503_10_gram218_right_eq box17503_10_gram219_checked box17503_10_gram222_checked

def box17503_10_gram212 : Tree 11 := .split 1 0x8031 1 10 (86218335450390) box17503_10_gram213 box17503_10_gram218
private theorem box17503_10_gram212_checked : box17503_10_gram212.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram198_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram212_run box17503_10_gram212_left_eq box17503_10_gram212_right_eq box17503_10_gram213_checked box17503_10_gram218_checked

def box17503_10_gram198 : Tree 11 := .split 0 0x0 1 8 (126034387028458) box17503_10_gram199 box17503_10_gram212
private theorem box17503_10_gram198_checked : box17503_10_gram198.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram178_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram198_run box17503_10_gram198_left_eq box17503_10_gram198_right_eq box17503_10_gram199_checked box17503_10_gram212_checked

def box17503_10_gram178 : Tree 11 := .split 1 0x84a1 8 10 (-173895602054987) box17503_10_gram179 box17503_10_gram198
theorem box17503_10_gram178_checked : box17503_10_gram178.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram146_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram178_run box17503_10_gram178_left_eq box17503_10_gram178_right_eq box17503_10_gram179_checked box17503_10_gram198_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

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
private def box30328_24_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram89_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75))).map Grid.toRows)
private def box30328_24_gram113_run0 : Option (Grid 12) := box30328_24_gram113_run0Rows.map Grid.ofRows
private theorem box30328_24_gram113_run0_eq : (box30328_24_gram89_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75)) = box30328_24_gram113_run0 := by decide +kernel

private theorem box30328_24_gram113_run : box30328_24_gram89_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75) = box30328_24_gram113_run0 :=
  box30328_24_gram113_run0_eq

private def box30328_24_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram113_run0 0 0 0 5 (94769787918475) false).map Grid.toRows)
private def box30328_24_gram113_left : Option (Grid 12) := box30328_24_gram113_leftRows.map Grid.ofRows
private theorem box30328_24_gram113_left_eq : splitChild? row30328Orientation.signs box30328_24_gram113_run0 0 0 0 5 (94769787918475) false = box30328_24_gram113_left := by decide +kernel

private def box30328_24_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram113_run0 0 0 0 5 (94769787918475) true).map Grid.toRows)
private def box30328_24_gram113_right : Option (Grid 12) := box30328_24_gram113_rightRows.map Grid.ofRows
private theorem box30328_24_gram113_right_eq : splitChild? row30328Orientation.signs box30328_24_gram113_run0 0 0 0 5 (94769787918475) true = box30328_24_gram113_right := by decide +kernel

private def box30328_24_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram113_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_24_gram114_run0 : Option (Grid 12) := box30328_24_gram114_run0Rows.map Grid.ofRows
private theorem box30328_24_gram114_run0_eq : (box30328_24_gram113_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_24_gram114_run0 := by decide +kernel

private theorem box30328_24_gram114_run : box30328_24_gram113_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_24_gram114_run0 :=
  box30328_24_gram114_run0_eq

private def box30328_24_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram114_run0 0 0 0 7 (140224205541154) false).map Grid.toRows)
private def box30328_24_gram114_left : Option (Grid 12) := box30328_24_gram114_leftRows.map Grid.ofRows
private theorem box30328_24_gram114_left_eq : splitChild? row30328Orientation.signs box30328_24_gram114_run0 0 0 0 7 (140224205541154) false = box30328_24_gram114_left := by decide +kernel

private def box30328_24_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram114_run0 0 0 0 7 (140224205541154) true).map Grid.toRows)
private def box30328_24_gram114_right : Option (Grid 12) := box30328_24_gram114_rightRows.map Grid.ofRows
private theorem box30328_24_gram114_right_eq : splitChild? row30328Orientation.signs box30328_24_gram114_run0 0 0 0 7 (140224205541154) true = box30328_24_gram114_right := by decide +kernel

private def box30328_24_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram114_left.bind (run row30328Orientation.signs 19 0xa1b753a771a5a372a072327072a0a1b771a5a07272a0a1b771a5a07272a07120a07272a0a072))).map Grid.toRows)
private def box30328_24_gram115_run0 : Option (Grid 12) := box30328_24_gram115_run0Rows.map Grid.ofRows
private theorem box30328_24_gram115_run0_eq : (box30328_24_gram114_left.bind (run row30328Orientation.signs 19 0xa1b753a771a5a372a072327072a0a1b771a5a07272a0a1b771a5a07272a07120a07272a0a072)) = box30328_24_gram115_run0 := by decide +kernel

private theorem box30328_24_gram115_run : box30328_24_gram114_left.bind (run row30328Orientation.signs 19 0xa1b753a771a5a372a072327072a0a1b771a5a07272a0a1b771a5a07272a07120a07272a0a072) = box30328_24_gram115_run0 :=
  box30328_24_gram115_run0_eq

private def box30328_24_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram115_run0 0 0 5 7 (-146494155052863) false).map Grid.toRows)
private def box30328_24_gram115_left : Option (Grid 12) := box30328_24_gram115_leftRows.map Grid.ofRows
private theorem box30328_24_gram115_left_eq : splitChild? row30328Orientation.signs box30328_24_gram115_run0 0 0 5 7 (-146494155052863) false = box30328_24_gram115_left := by decide +kernel

private def box30328_24_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram115_run0 0 0 5 7 (-146494155052863) true).map Grid.toRows)
private def box30328_24_gram115_right : Option (Grid 12) := box30328_24_gram115_rightRows.map Grid.ofRows
private theorem box30328_24_gram115_right_eq : splitChild? row30328Orientation.signs box30328_24_gram115_run0 0 0 5 7 (-146494155052863) true = box30328_24_gram115_right := by decide +kernel

private theorem box30328_24_gram116_run : box30328_24_gram115_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram115_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram115_left

private def box30328_24_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram115_left 0 0 0 5 (83406183512805) false).map Grid.toRows)
private def box30328_24_gram116_left : Option (Grid 12) := box30328_24_gram116_leftRows.map Grid.ofRows
private theorem box30328_24_gram116_left_eq : splitChild? row30328Orientation.signs box30328_24_gram115_left 0 0 0 5 (83406183512805) false = box30328_24_gram116_left := by decide +kernel

private def box30328_24_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram115_left 0 0 0 5 (83406183512805) true).map Grid.toRows)
private def box30328_24_gram116_right : Option (Grid 12) := box30328_24_gram116_rightRows.map Grid.ofRows
private theorem box30328_24_gram116_right_eq : splitChild? row30328Orientation.signs box30328_24_gram115_left 0 0 0 5 (83406183512805) true = box30328_24_gram116_right := by decide +kernel

private theorem box30328_24_gram117_run : box30328_24_gram116_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram116_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram116_left

private def box30328_24_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram116_left 0 0 0 7 (128860601135484) false).map Grid.toRows)
private def box30328_24_gram117_left : Option (Grid 12) := box30328_24_gram117_leftRows.map Grid.ofRows
private theorem box30328_24_gram117_left_eq : splitChild? row30328Orientation.signs box30328_24_gram116_left 0 0 0 7 (128860601135484) false = box30328_24_gram117_left := by decide +kernel

private def box30328_24_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram116_left 0 0 0 7 (128860601135484) true).map Grid.toRows)
private def box30328_24_gram117_right : Option (Grid 12) := box30328_24_gram117_rightRows.map Grid.ofRows
private theorem box30328_24_gram117_right_eq : splitChild? row30328Orientation.signs box30328_24_gram116_left 0 0 0 7 (128860601135484) true = box30328_24_gram117_right := by decide +kernel

private def box30328_24_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram117_left.bind (run row30328Orientation.signs 4 0xa072a052a2707250))).map Grid.toRows)
private def box30328_24_gram118_run0 : Option (Grid 12) := box30328_24_gram118_run0Rows.map Grid.ofRows
private theorem box30328_24_gram118_run0_eq : (box30328_24_gram117_left.bind (run row30328Orientation.signs 4 0xa072a052a2707250)) = box30328_24_gram118_run0 := by decide +kernel

private theorem box30328_24_gram118_run : box30328_24_gram117_left.bind (run row30328Orientation.signs 4 0xa072a052a2707250) = box30328_24_gram118_run0 :=
  box30328_24_gram118_run0_eq

def box30328_24_gram118 : Tree 12 := .close 4 0xa072a052a2707250
private theorem box30328_24_gram118_checked : box30328_24_gram118.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram117_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram118_run (by decide +kernel)

private def box30328_24_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram117_right.bind (run row30328Orientation.signs 6 0x70a5a075a073a07272507230))).map Grid.toRows)
private def box30328_24_gram119_run0 : Option (Grid 12) := box30328_24_gram119_run0Rows.map Grid.ofRows
private theorem box30328_24_gram119_run0_eq : (box30328_24_gram117_right.bind (run row30328Orientation.signs 6 0x70a5a075a073a07272507230)) = box30328_24_gram119_run0 := by decide +kernel

private theorem box30328_24_gram119_run : box30328_24_gram117_right.bind (run row30328Orientation.signs 6 0x70a5a075a073a07272507230) = box30328_24_gram119_run0 :=
  box30328_24_gram119_run0_eq

def box30328_24_gram119 : Tree 12 := .close 6 0x70a5a075a073a07272507230
private theorem box30328_24_gram119_checked : box30328_24_gram119.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram117_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram119_run (by decide +kernel)

def box30328_24_gram117 : Tree 12 := .split 0 0x0 0 7 (128860601135484) box30328_24_gram118 box30328_24_gram119
private theorem box30328_24_gram117_checked : box30328_24_gram117.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram116_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram117_run box30328_24_gram117_left_eq box30328_24_gram117_right_eq box30328_24_gram118_checked box30328_24_gram119_checked

private theorem box30328_24_gram120_run : box30328_24_gram116_right.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram116_right :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram116_right

private def box30328_24_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram116_right 0 0 0 7 (128860601135484) false).map Grid.toRows)
private def box30328_24_gram120_left : Option (Grid 12) := box30328_24_gram120_leftRows.map Grid.ofRows
private theorem box30328_24_gram120_left_eq : splitChild? row30328Orientation.signs box30328_24_gram116_right 0 0 0 7 (128860601135484) false = box30328_24_gram120_left := by decide +kernel

private def box30328_24_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram116_right 0 0 0 7 (128860601135484) true).map Grid.toRows)
private def box30328_24_gram120_right : Option (Grid 12) := box30328_24_gram120_rightRows.map Grid.ofRows
private theorem box30328_24_gram120_right_eq : splitChild? row30328Orientation.signs box30328_24_gram116_right 0 0 0 7 (128860601135484) true = box30328_24_gram120_right := by decide +kernel

private def box30328_24_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram120_left.bind (run row30328Orientation.signs 5 0xa075a072a052a2707250))).map Grid.toRows)
private def box30328_24_gram121_run0 : Option (Grid 12) := box30328_24_gram121_run0Rows.map Grid.ofRows
private theorem box30328_24_gram121_run0_eq : (box30328_24_gram120_left.bind (run row30328Orientation.signs 5 0xa075a072a052a2707250)) = box30328_24_gram121_run0 := by decide +kernel

private theorem box30328_24_gram121_run : box30328_24_gram120_left.bind (run row30328Orientation.signs 5 0xa075a072a052a2707250) = box30328_24_gram121_run0 :=
  box30328_24_gram121_run0_eq

def box30328_24_gram121 : Tree 12 := .close 5 0xa075a072a052a2707250
private theorem box30328_24_gram121_checked : box30328_24_gram121.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram120_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram121_run (by decide +kernel)

private def box30328_24_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram120_right.bind (run row30328Orientation.signs 7 0x50a770a5a075a073a07272507230))).map Grid.toRows)
private def box30328_24_gram122_run0 : Option (Grid 12) := box30328_24_gram122_run0Rows.map Grid.ofRows
private theorem box30328_24_gram122_run0_eq : (box30328_24_gram120_right.bind (run row30328Orientation.signs 7 0x50a770a5a075a073a07272507230)) = box30328_24_gram122_run0 := by decide +kernel

private theorem box30328_24_gram122_run : box30328_24_gram120_right.bind (run row30328Orientation.signs 7 0x50a770a5a075a073a07272507230) = box30328_24_gram122_run0 :=
  box30328_24_gram122_run0_eq

def box30328_24_gram122 : Tree 12 := .close 7 0x50a770a5a075a073a07272507230
private theorem box30328_24_gram122_checked : box30328_24_gram122.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram120_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram122_run (by decide +kernel)

def box30328_24_gram120 : Tree 12 := .split 0 0x0 0 7 (128860601135484) box30328_24_gram121 box30328_24_gram122
private theorem box30328_24_gram120_checked : box30328_24_gram120.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram116_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram120_run box30328_24_gram120_left_eq box30328_24_gram120_right_eq box30328_24_gram121_checked box30328_24_gram122_checked

def box30328_24_gram116 : Tree 12 := .split 0 0x0 0 5 (83406183512805) box30328_24_gram117 box30328_24_gram120
private theorem box30328_24_gram116_checked : box30328_24_gram116.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram115_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram116_run box30328_24_gram116_left_eq box30328_24_gram116_right_eq box30328_24_gram117_checked box30328_24_gram120_checked

private def box30328_24_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram115_right.bind (run row30328Orientation.signs 20 0x705353705320321053b731b7b3a5b1a571a5a1753120a3b7a1b7b3a7b3a571a5ba75a37272a05320))).map Grid.toRows)
private def box30328_24_gram123_run0 : Option (Grid 12) := box30328_24_gram123_run0Rows.map Grid.ofRows
private theorem box30328_24_gram123_run0_eq : (box30328_24_gram115_right.bind (run row30328Orientation.signs 20 0x705353705320321053b731b7b3a5b1a571a5a1753120a3b7a1b7b3a7b3a571a5ba75a37272a05320)) = box30328_24_gram123_run0 := by decide +kernel

private theorem box30328_24_gram123_run : box30328_24_gram115_right.bind (run row30328Orientation.signs 20 0x705353705320321053b731b7b3a5b1a571a5a1753120a3b7a1b7b3a7b3a571a5ba75a37272a05320) = box30328_24_gram123_run0 :=
  box30328_24_gram123_run0_eq

def box30328_24_gram123 : Tree 12 := .close 20 0x705353705320321053b731b7b3a5b1a571a5a1753120a3b7a1b7b3a7b3a571a5ba75a37272a05320
private theorem box30328_24_gram123_checked : box30328_24_gram123.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram115_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram123_run (by decide +kernel)

def box30328_24_gram115 : Tree 12 := .split 19 0xa1b753a771a5a372a072327072a0a1b771a5a07272a0a1b771a5a07272a07120a07272a0a072 5 7 (-146494155052863) box30328_24_gram116 box30328_24_gram123
private theorem box30328_24_gram115_checked : box30328_24_gram115.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram114_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram115_run box30328_24_gram115_left_eq box30328_24_gram115_right_eq box30328_24_gram116_checked box30328_24_gram123_checked

private def box30328_24_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram114_right.bind (run row30328Orientation.signs 21 0x805372a03270532053a7a372a072607272a03270a07272a0a07272a0a07272a6a0738073a67265727230))).map Grid.toRows)
private def box30328_24_gram124_run0 : Option (Grid 12) := box30328_24_gram124_run0Rows.map Grid.ofRows
private theorem box30328_24_gram124_run0_eq : (box30328_24_gram114_right.bind (run row30328Orientation.signs 21 0x805372a03270532053a7a372a072607272a03270a07272a0a07272a0a07272a6a0738073a67265727230)) = box30328_24_gram124_run0 := by decide +kernel

private theorem box30328_24_gram124_run : box30328_24_gram114_right.bind (run row30328Orientation.signs 21 0x805372a03270532053a7a372a072607272a03270a07272a0a07272a0a07272a6a0738073a67265727230) = box30328_24_gram124_run0 :=
  box30328_24_gram124_run0_eq

private def box30328_24_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram124_run0 0 0 5 7 (-146494155052863) false).map Grid.toRows)
private def box30328_24_gram124_left : Option (Grid 12) := box30328_24_gram124_leftRows.map Grid.ofRows
private theorem box30328_24_gram124_left_eq : splitChild? row30328Orientation.signs box30328_24_gram124_run0 0 0 5 7 (-146494155052863) false = box30328_24_gram124_left := by decide +kernel

private def box30328_24_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram124_run0 0 0 5 7 (-146494155052863) true).map Grid.toRows)
private def box30328_24_gram124_right : Option (Grid 12) := box30328_24_gram124_rightRows.map Grid.ofRows
private theorem box30328_24_gram124_right_eq : splitChild? row30328Orientation.signs box30328_24_gram124_run0 0 0 5 7 (-146494155052863) true = box30328_24_gram124_right := by decide +kernel

private def box30328_24_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram124_left.bind (run row30328Orientation.signs 32 0x80b6b086b073607370638653805363726072b0528052726082503250762065205320b210321063b853b782b6b3a5b07360738053a372607286523152b05282503250823053203120b210321063b853b782b6b3a5b073865380536572a37263723152b05272a032505320312063b853b7b2a7b3a5b2a5ba75a372a072327086505320))).map Grid.toRows)
private def box30328_24_gram125_run0 : Option (Grid 12) := box30328_24_gram125_run0Rows.map Grid.ofRows
private theorem box30328_24_gram125_run0_eq : (box30328_24_gram124_left.bind (run row30328Orientation.signs 32 0x80b6b086b073607370638653805363726072b0528052726082503250762065205320b210321063b853b782b6b3a5b07360738053a372607286523152b05282503250823053203120b210321063b853b782b6b3a5b073865380536572a37263723152b05272a032505320312063b853b7b2a7b3a5b2a5ba75a372a072327086505320)) = box30328_24_gram125_run0 := by decide +kernel

private def box30328_24_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram125_run0.bind (run row30328Orientation.signs 32 0x80b6b086b073607370638653805363726072b0528052726082503250762065205320b210321063b853b782b6b3a5b07360738053a372607286523152b05282503250))).map Grid.toRows)
private def box30328_24_gram125_run32 : Option (Grid 12) := box30328_24_gram125_run32Rows.map Grid.ofRows
private theorem box30328_24_gram125_run32_eq : (box30328_24_gram125_run0.bind (run row30328Orientation.signs 32 0x80b6b086b073607370638653805363726072b0528052726082503250762065205320b210321063b853b782b6b3a5b07360738053a372607286523152b05282503250)) = box30328_24_gram125_run32 := by decide +kernel

private def box30328_24_gram125_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram125_run32.bind (run row30328Orientation.signs 1 0x80b6))).map Grid.toRows)
private def box30328_24_gram125_run64 : Option (Grid 12) := box30328_24_gram125_run64Rows.map Grid.ofRows
private theorem box30328_24_gram125_run64_eq : (box30328_24_gram125_run32.bind (run row30328Orientation.signs 1 0x80b6)) = box30328_24_gram125_run64 := by decide +kernel

private theorem box30328_24_gram125_run : box30328_24_gram124_left.bind (run row30328Orientation.signs 65 0x80b6b086b073607370638653805363726072b0528052726082503250762065205320b210321063b853b782b6b3a5b07360738053a372607286523152b05282503250823053203120b210321063b853b782b6b3a5b073865380536572a37263723152b05272a032505320312063b853b7b2a7b3a5b2a5ba75a372a072327086505320) = box30328_24_gram125_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x80b6b086b073607370638653805363726072b0528052726082503250762065205320b210321063b853b782b6b3a5b07360738053a372607286523152b05282503250823053203120b210321063b853b782b6b3a5b073865380536572a37263723152b05272a032505320312063b853b7b2a7b3a5b2a5ba75a372a072327086505320 box30328_24_gram125_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x80b6b086b073607370638653805363726072b0528052726082503250762065205320b210321063b853b782b6b3a5b07360738053a372607286523152b05282503250 box30328_24_gram125_run32_eq (box30328_24_gram125_run64_eq))

def box30328_24_gram125 : Tree 12 := .close 65 0x80b6b086b073607370638653805363726072b0528052726082503250762065205320b210321063b853b782b6b3a5b07360738053a372607286523152b05282503250823053203120b210321063b853b782b6b3a5b073865380536572a37263723152b05272a032505320312063b853b7b2a7b3a5b2a5ba75a372a072327086505320
private theorem box30328_24_gram125_checked : box30328_24_gram125.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram124_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram125_run (by decide +kernel)

private def box30328_24_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram124_right.bind (run row30328Orientation.signs 12 0x53705320321053b731b7b3a7b3a571a5ba75a13271203120))).map Grid.toRows)
private def box30328_24_gram126_run0 : Option (Grid 12) := box30328_24_gram126_run0Rows.map Grid.ofRows
private theorem box30328_24_gram126_run0_eq : (box30328_24_gram124_right.bind (run row30328Orientation.signs 12 0x53705320321053b731b7b3a7b3a571a5ba75a13271203120)) = box30328_24_gram126_run0 := by decide +kernel

private theorem box30328_24_gram126_run : box30328_24_gram124_right.bind (run row30328Orientation.signs 12 0x53705320321053b731b7b3a7b3a571a5ba75a13271203120) = box30328_24_gram126_run0 :=
  box30328_24_gram126_run0_eq

def box30328_24_gram126 : Tree 12 := .close 12 0x53705320321053b731b7b3a7b3a571a5ba75a13271203120
private theorem box30328_24_gram126_checked : box30328_24_gram126.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram124_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram126_run (by decide +kernel)

def box30328_24_gram124 : Tree 12 := .split 21 0x805372a03270532053a7a372a072607272a03270a07272a0a07272a0a07272a6a0738073a67265727230 5 7 (-146494155052863) box30328_24_gram125 box30328_24_gram126
private theorem box30328_24_gram124_checked : box30328_24_gram124.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram114_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram124_run box30328_24_gram124_left_eq box30328_24_gram124_right_eq box30328_24_gram125_checked box30328_24_gram126_checked

def box30328_24_gram114 : Tree 12 := .split 1 0x2150 0 7 (140224205541154) box30328_24_gram115 box30328_24_gram124
private theorem box30328_24_gram114_checked : box30328_24_gram114.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram113_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram114_run box30328_24_gram114_left_eq box30328_24_gram114_right_eq box30328_24_gram115_checked box30328_24_gram124_checked

private def box30328_24_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram113_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_24_gram127_run0 : Option (Grid 12) := box30328_24_gram127_run0Rows.map Grid.ofRows
private theorem box30328_24_gram127_run0_eq : (box30328_24_gram113_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_24_gram127_run0 := by decide +kernel

private theorem box30328_24_gram127_run : box30328_24_gram113_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_24_gram127_run0 :=
  box30328_24_gram127_run0_eq

private def box30328_24_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram127_run0 0 0 0 7 (140224205541154) false).map Grid.toRows)
private def box30328_24_gram127_left : Option (Grid 12) := box30328_24_gram127_leftRows.map Grid.ofRows
private theorem box30328_24_gram127_left_eq : splitChild? row30328Orientation.signs box30328_24_gram127_run0 0 0 0 7 (140224205541154) false = box30328_24_gram127_left := by decide +kernel

private def box30328_24_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram127_run0 0 0 0 7 (140224205541154) true).map Grid.toRows)
private def box30328_24_gram127_right : Option (Grid 12) := box30328_24_gram127_rightRows.map Grid.ofRows
private theorem box30328_24_gram127_right_eq : splitChild? row30328Orientation.signs box30328_24_gram127_run0 0 0 0 7 (140224205541154) true = box30328_24_gram127_right := by decide +kernel

private def box30328_24_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram127_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_24_gram128_run0 : Option (Grid 12) := box30328_24_gram128_run0Rows.map Grid.ofRows
private theorem box30328_24_gram128_run0_eq : (box30328_24_gram127_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_24_gram128_run0 := by decide +kernel

private theorem box30328_24_gram128_run : box30328_24_gram127_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_24_gram128_run0 :=
  box30328_24_gram128_run0_eq

private def box30328_24_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram128_run0 0 0 5 7 (-146494155052863) false).map Grid.toRows)
private def box30328_24_gram128_left : Option (Grid 12) := box30328_24_gram128_leftRows.map Grid.ofRows
private theorem box30328_24_gram128_left_eq : splitChild? row30328Orientation.signs box30328_24_gram128_run0 0 0 5 7 (-146494155052863) false = box30328_24_gram128_left := by decide +kernel

private def box30328_24_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram128_run0 0 0 5 7 (-146494155052863) true).map Grid.toRows)
private def box30328_24_gram128_right : Option (Grid 12) := box30328_24_gram128_rightRows.map Grid.ofRows
private theorem box30328_24_gram128_right_eq : splitChild? row30328Orientation.signs box30328_24_gram128_run0 0 0 5 7 (-146494155052863) true = box30328_24_gram128_right := by decide +kernel

private def box30328_24_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram128_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_24_gram129_run0 : Option (Grid 12) := box30328_24_gram129_run0Rows.map Grid.ofRows
private theorem box30328_24_gram129_run0_eq : (box30328_24_gram128_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75)) = box30328_24_gram129_run0 := by decide +kernel

private theorem box30328_24_gram129_run : box30328_24_gram128_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75) = box30328_24_gram129_run0 :=
  box30328_24_gram129_run0_eq

private def box30328_24_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram129_run0 0 0 0 5 (106133392324145) false).map Grid.toRows)
private def box30328_24_gram129_left : Option (Grid 12) := box30328_24_gram129_leftRows.map Grid.ofRows
private theorem box30328_24_gram129_left_eq : splitChild? row30328Orientation.signs box30328_24_gram129_run0 0 0 0 5 (106133392324145) false = box30328_24_gram129_left := by decide +kernel

private def box30328_24_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram129_run0 0 0 0 5 (106133392324145) true).map Grid.toRows)
private def box30328_24_gram129_right : Option (Grid 12) := box30328_24_gram129_rightRows.map Grid.ofRows
private theorem box30328_24_gram129_right_eq : splitChild? row30328Orientation.signs box30328_24_gram129_run0 0 0 0 5 (106133392324145) true = box30328_24_gram129_right := by decide +kernel

private def box30328_24_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram129_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150))).map Grid.toRows)
private def box30328_24_gram130_run0 : Option (Grid 12) := box30328_24_gram130_run0Rows.map Grid.ofRows
private theorem box30328_24_gram130_run0_eq : (box30328_24_gram129_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150)) = box30328_24_gram130_run0 := by decide +kernel

private theorem box30328_24_gram130_run : box30328_24_gram129_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150) = box30328_24_gram130_run0 :=
  box30328_24_gram130_run0_eq

private def box30328_24_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram130_run0 0 0 0 7 (128860601135484) false).map Grid.toRows)
private def box30328_24_gram130_left : Option (Grid 12) := box30328_24_gram130_leftRows.map Grid.ofRows
private theorem box30328_24_gram130_left_eq : splitChild? row30328Orientation.signs box30328_24_gram130_run0 0 0 0 7 (128860601135484) false = box30328_24_gram130_left := by decide +kernel

private def box30328_24_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram130_run0 0 0 0 7 (128860601135484) true).map Grid.toRows)
private def box30328_24_gram130_right : Option (Grid 12) := box30328_24_gram130_rightRows.map Grid.ofRows
private theorem box30328_24_gram130_right_eq : splitChild? row30328Orientation.signs box30328_24_gram130_run0 0 0 0 7 (128860601135484) true = box30328_24_gram130_right := by decide +kernel

private def box30328_24_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram130_left.bind (run row30328Orientation.signs 12 0xb0a5b075b073b3a2a372a072b27132707250715071207210))).map Grid.toRows)
private def box30328_24_gram131_run0 : Option (Grid 12) := box30328_24_gram131_run0Rows.map Grid.ofRows
private theorem box30328_24_gram131_run0_eq : (box30328_24_gram130_left.bind (run row30328Orientation.signs 12 0xb0a5b075b073b3a2a372a072b27132707250715071207210)) = box30328_24_gram131_run0 := by decide +kernel

private theorem box30328_24_gram131_run : box30328_24_gram130_left.bind (run row30328Orientation.signs 12 0xb0a5b075b073b3a2a372a072b27132707250715071207210) = box30328_24_gram131_run0 :=
  box30328_24_gram131_run0_eq

def box30328_24_gram131 : Tree 12 := .close 12 0xb0a5b075b073b3a2a372a072b27132707250715071207210
private theorem box30328_24_gram131_checked : box30328_24_gram131.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram130_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram131_run (by decide +kernel)

private def box30328_24_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram130_right.bind (run row30328Orientation.signs 32 0x82b6b2868276b2656583b2738753865382536372b352653272a0637053705310321063b853b731b7b3a5b1a571a5a175a372a07272a08650823053207120312053a7a07380736572a372a0726072327072507230))).map Grid.toRows)
private def box30328_24_gram132_run0 : Option (Grid 12) := box30328_24_gram132_run0Rows.map Grid.ofRows
private theorem box30328_24_gram132_run0_eq : (box30328_24_gram130_right.bind (run row30328Orientation.signs 32 0x82b6b2868276b2656583b2738753865382536372b352653272a0637053705310321063b853b731b7b3a5b1a571a5a175a372a07272a08650823053207120312053a7a07380736572a372a0726072327072507230)) = box30328_24_gram132_run0 := by decide +kernel

private def box30328_24_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram132_run0.bind (run row30328Orientation.signs 10 0x82b6b2868276b2656583b2738753865382536372))).map Grid.toRows)
private def box30328_24_gram132_run32 : Option (Grid 12) := box30328_24_gram132_run32Rows.map Grid.ofRows
private theorem box30328_24_gram132_run32_eq : (box30328_24_gram132_run0.bind (run row30328Orientation.signs 10 0x82b6b2868276b2656583b2738753865382536372)) = box30328_24_gram132_run32 := by decide +kernel

private theorem box30328_24_gram132_run : box30328_24_gram130_right.bind (run row30328Orientation.signs 42 0x82b6b2868276b2656583b2738753865382536372b352653272a0637053705310321063b853b731b7b3a5b1a571a5a175a372a07272a08650823053207120312053a7a07380736572a372a0726072327072507230) = box30328_24_gram132_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x82b6b2868276b2656583b2738753865382536372b352653272a0637053705310321063b853b731b7b3a5b1a571a5a175a372a07272a08650823053207120312053a7a07380736572a372a0726072327072507230 box30328_24_gram132_run0_eq (box30328_24_gram132_run32_eq)

def box30328_24_gram132 : Tree 12 := .close 42 0x82b6b2868276b2656583b2738753865382536372b352653272a0637053705310321063b853b731b7b3a5b1a571a5a175a372a07272a08650823053207120312053a7a07380736572a372a0726072327072507230
private theorem box30328_24_gram132_checked : box30328_24_gram132.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram130_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram132_run (by decide +kernel)

def box30328_24_gram130 : Tree 12 := .split 4 0x71a5a1b771202150 0 7 (128860601135484) box30328_24_gram131 box30328_24_gram132
private theorem box30328_24_gram130_checked : box30328_24_gram130.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram129_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram130_run box30328_24_gram130_left_eq box30328_24_gram130_right_eq box30328_24_gram131_checked box30328_24_gram132_checked

private def box30328_24_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram129_right.bind (run row30328Orientation.signs 6 0x71a5a1b771203120b0522150))).map Grid.toRows)
private def box30328_24_gram133_run0 : Option (Grid 12) := box30328_24_gram133_run0Rows.map Grid.ofRows
private theorem box30328_24_gram133_run0_eq : (box30328_24_gram129_right.bind (run row30328Orientation.signs 6 0x71a5a1b771203120b0522150)) = box30328_24_gram133_run0 := by decide +kernel

private theorem box30328_24_gram133_run : box30328_24_gram129_right.bind (run row30328Orientation.signs 6 0x71a5a1b771203120b0522150) = box30328_24_gram133_run0 :=
  box30328_24_gram133_run0_eq

private def box30328_24_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram133_run0 0 0 0 7 (128860601135484) false).map Grid.toRows)
private def box30328_24_gram133_left : Option (Grid 12) := box30328_24_gram133_leftRows.map Grid.ofRows
private theorem box30328_24_gram133_left_eq : splitChild? row30328Orientation.signs box30328_24_gram133_run0 0 0 0 7 (128860601135484) false = box30328_24_gram133_left := by decide +kernel

private def box30328_24_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram133_run0 0 0 0 7 (128860601135484) true).map Grid.toRows)
private def box30328_24_gram133_right : Option (Grid 12) := box30328_24_gram133_rightRows.map Grid.ofRows
private theorem box30328_24_gram133_right_eq : splitChild? row30328Orientation.signs box30328_24_gram133_run0 0 0 0 7 (128860601135484) true = box30328_24_gram133_right := by decide +kernel

private def box30328_24_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram133_left.bind (run row30328Orientation.signs 32 0x20b5b265b065658386536372725165b053708650715071305320b210321053b7b073b3a03170b073b3a2a3723172a0726072b052b271721071a5a175a172327071207210))).map Grid.toRows)
private def box30328_24_gram134_run0 : Option (Grid 12) := box30328_24_gram134_run0Rows.map Grid.ofRows
private theorem box30328_24_gram134_run0_eq : (box30328_24_gram133_left.bind (run row30328Orientation.signs 32 0x20b5b265b065658386536372725165b053708650715071305320b210321053b7b073b3a03170b073b3a2a3723172a0726072b052b271721071a5a175a172327071207210)) = box30328_24_gram134_run0 := by decide +kernel

private def box30328_24_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram134_run0.bind (run row30328Orientation.signs 2 0x20b5b265))).map Grid.toRows)
private def box30328_24_gram134_run32 : Option (Grid 12) := box30328_24_gram134_run32Rows.map Grid.ofRows
private theorem box30328_24_gram134_run32_eq : (box30328_24_gram134_run0.bind (run row30328Orientation.signs 2 0x20b5b265)) = box30328_24_gram134_run32 := by decide +kernel

private theorem box30328_24_gram134_run : box30328_24_gram133_left.bind (run row30328Orientation.signs 34 0x20b5b265b065658386536372725165b053708650715071305320b210321053b7b073b3a03170b073b3a2a3723172a0726072b052b271721071a5a175a172327071207210) = box30328_24_gram134_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x20b5b265b065658386536372725165b053708650715071305320b210321053b7b073b3a03170b073b3a2a3723172a0726072b052b271721071a5a175a172327071207210 box30328_24_gram134_run0_eq (box30328_24_gram134_run32_eq)

def box30328_24_gram134 : Tree 12 := .close 34 0x20b5b265b065658386536372725165b053708650715071305320b210321053b7b073b3a03170b073b3a2a3723172a0726072b052b271721071a5a175a172327071207210
private theorem box30328_24_gram134_checked : box30328_24_gram134.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram133_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram134_run (by decide +kernel)

private def box30328_24_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram133_right.bind (run row30328Orientation.signs 32 0x827676b572b58765b2656583865382536372873265b087305320b210321063b853b731b782b680b6b3a5b0736072b052b3a072a0865082305320b210321031b7b3a5b1a571a5a175b0736572a372a172a0726072b052b3a072a0a37053207120b21053a7b2a7b0a7a0738073a372a072327072507230))).map Grid.toRows)
private def box30328_24_gram135_run0 : Option (Grid 12) := box30328_24_gram135_run0Rows.map Grid.ofRows
private theorem box30328_24_gram135_run0_eq : (box30328_24_gram133_right.bind (run row30328Orientation.signs 32 0x827676b572b58765b2656583865382536372873265b087305320b210321063b853b731b782b680b6b3a5b0736072b052b3a072a0865082305320b210321031b7b3a5b1a571a5a175b0736572a372a172a0726072b052b3a072a0a37053207120b21053a7b2a7b0a7a0738073a372a072327072507230)) = box30328_24_gram135_run0 := by decide +kernel

private def box30328_24_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram135_run0.bind (run row30328Orientation.signs 27 0x827676b572b58765b2656583865382536372873265b087305320b210321063b853b731b782b680b6b3a5b0736072b052b3a072a08650))).map Grid.toRows)
private def box30328_24_gram135_run32 : Option (Grid 12) := box30328_24_gram135_run32Rows.map Grid.ofRows
private theorem box30328_24_gram135_run32_eq : (box30328_24_gram135_run0.bind (run row30328Orientation.signs 27 0x827676b572b58765b2656583865382536372873265b087305320b210321063b853b731b782b680b6b3a5b0736072b052b3a072a08650)) = box30328_24_gram135_run32 := by decide +kernel

private theorem box30328_24_gram135_run : box30328_24_gram133_right.bind (run row30328Orientation.signs 59 0x827676b572b58765b2656583865382536372873265b087305320b210321063b853b731b782b680b6b3a5b0736072b052b3a072a0865082305320b210321031b7b3a5b1a571a5a175b0736572a372a172a0726072b052b3a072a0a37053207120b21053a7b2a7b0a7a0738073a372a072327072507230) = box30328_24_gram135_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x827676b572b58765b2656583865382536372873265b087305320b210321063b853b731b782b680b6b3a5b0736072b052b3a072a0865082305320b210321031b7b3a5b1a571a5a175b0736572a372a172a0726072b052b3a072a0a37053207120b21053a7b2a7b0a7a0738073a372a072327072507230 box30328_24_gram135_run0_eq (box30328_24_gram135_run32_eq)

def box30328_24_gram135 : Tree 12 := .close 59 0x827676b572b58765b2656583865382536372873265b087305320b210321063b853b731b782b680b6b3a5b0736072b052b3a072a0865082305320b210321031b7b3a5b1a571a5a175b0736572a372a172a0726072b052b3a072a0a37053207120b21053a7b2a7b0a7a0738073a372a072327072507230
private theorem box30328_24_gram135_checked : box30328_24_gram135.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram133_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram135_run (by decide +kernel)

def box30328_24_gram133 : Tree 12 := .split 6 0x71a5a1b771203120b0522150 0 7 (128860601135484) box30328_24_gram134 box30328_24_gram135
private theorem box30328_24_gram133_checked : box30328_24_gram133.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram129_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram133_run box30328_24_gram133_left_eq box30328_24_gram133_right_eq box30328_24_gram134_checked box30328_24_gram135_checked

def box30328_24_gram129 : Tree 12 := .split 4 0x71a5a1b5b2a5ba75 0 5 (106133392324145) box30328_24_gram130 box30328_24_gram133
private theorem box30328_24_gram129_checked : box30328_24_gram129.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram128_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram129_run box30328_24_gram129_left_eq box30328_24_gram129_right_eq box30328_24_gram130_checked box30328_24_gram133_checked

private def box30328_24_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram128_right.bind (run row30328Orientation.signs 32 0xa320a3b7a0b5b375b075b073b3525320b210321053b731b7b3a5b073a372b0525320321031b7b3a5532053a7a37232707210b1a571a5a175a1b7b1a571a5a1b7b3a7b2a571a5ba757120))).map Grid.toRows)
private def box30328_24_gram136_run0 : Option (Grid 12) := box30328_24_gram136_run0Rows.map Grid.ofRows
private theorem box30328_24_gram136_run0_eq : (box30328_24_gram128_right.bind (run row30328Orientation.signs 32 0xa320a3b7a0b5b375b075b073b3525320b210321053b731b7b3a5b073a372b0525320321031b7b3a5532053a7a37232707210b1a571a5a175a1b7b1a571a5a1b7b3a7b2a571a5ba757120)) = box30328_24_gram136_run0 := by decide +kernel

private def box30328_24_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram136_run0.bind (run row30328Orientation.signs 5 0xa320a3b7a0b5b375b075))).map Grid.toRows)
private def box30328_24_gram136_run32 : Option (Grid 12) := box30328_24_gram136_run32Rows.map Grid.ofRows
private theorem box30328_24_gram136_run32_eq : (box30328_24_gram136_run0.bind (run row30328Orientation.signs 5 0xa320a3b7a0b5b375b075)) = box30328_24_gram136_run32 := by decide +kernel

private theorem box30328_24_gram136_run : box30328_24_gram128_right.bind (run row30328Orientation.signs 37 0xa320a3b7a0b5b375b075b073b3525320b210321053b731b7b3a5b073a372b0525320321031b7b3a5532053a7a37232707210b1a571a5a175a1b7b1a571a5a1b7b3a7b2a571a5ba757120) = box30328_24_gram136_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0xa320a3b7a0b5b375b075b073b3525320b210321053b731b7b3a5b073a372b0525320321031b7b3a5532053a7a37232707210b1a571a5a175a1b7b1a571a5a1b7b3a7b2a571a5ba757120 box30328_24_gram136_run0_eq (box30328_24_gram136_run32_eq)

def box30328_24_gram136 : Tree 12 := .close 37 0xa320a3b7a0b5b375b075b073b3525320b210321053b731b7b3a5b073a372b0525320321031b7b3a5532053a7a37232707210b1a571a5a175a1b7b1a571a5a1b7b3a7b2a571a5ba757120
private theorem box30328_24_gram136_checked : box30328_24_gram136.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram128_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram136_run (by decide +kernel)

def box30328_24_gram128 : Tree 12 := .split 2 0x63723270 5 7 (-146494155052863) box30328_24_gram129 box30328_24_gram136
private theorem box30328_24_gram128_checked : box30328_24_gram128.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram127_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram128_run box30328_24_gram128_left_eq box30328_24_gram128_right_eq box30328_24_gram129_checked box30328_24_gram136_checked

private def box30328_24_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram127_right.bind (run row30328Orientation.signs 14 0xa07272a03270a07272a0a07253a772a6a0738073a672a37232707230))).map Grid.toRows)
private def box30328_24_gram137_run0 : Option (Grid 12) := box30328_24_gram137_run0Rows.map Grid.ofRows
private theorem box30328_24_gram137_run0_eq : (box30328_24_gram127_right.bind (run row30328Orientation.signs 14 0xa07272a03270a07272a0a07253a772a6a0738073a672a37232707230)) = box30328_24_gram137_run0 := by decide +kernel

private theorem box30328_24_gram137_run : box30328_24_gram127_right.bind (run row30328Orientation.signs 14 0xa07272a03270a07272a0a07253a772a6a0738073a672a37232707230) = box30328_24_gram137_run0 :=
  box30328_24_gram137_run0_eq

private def box30328_24_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram137_run0 0 0 5 7 (-146494155052863) false).map Grid.toRows)
private def box30328_24_gram137_left : Option (Grid 12) := box30328_24_gram137_leftRows.map Grid.ofRows
private theorem box30328_24_gram137_left_eq : splitChild? row30328Orientation.signs box30328_24_gram137_run0 0 0 5 7 (-146494155052863) false = box30328_24_gram137_left := by decide +kernel

private def box30328_24_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram137_run0 0 0 5 7 (-146494155052863) true).map Grid.toRows)
private def box30328_24_gram137_right : Option (Grid 12) := box30328_24_gram137_rightRows.map Grid.ofRows
private theorem box30328_24_gram137_right_eq : splitChild? row30328Orientation.signs box30328_24_gram137_run0 0 0 5 7 (-146494155052863) true = box30328_24_gram137_right := by decide +kernel

private def box30328_24_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram137_left.bind (run row30328Orientation.signs 32 0x852082768675876580738052873232707260825087307620652082b687656073865380536520b21063b853b7b073607380526052b3a072a08650652063b882b6607380536572a372a072b05280526052b3a072a0637032708650823065205320b21063b853b782b6b073607380536572a372a072b052b3a072a0327086505320b21063b853b7b073a072b0526052b3a072a032708650b210b073b3a26572a3726372a072b052605272a03270b2a7b2a5ba756572a07272a0))).map Grid.toRows)
private def box30328_24_gram138_run0 : Option (Grid 12) := box30328_24_gram138_run0Rows.map Grid.ofRows
private theorem box30328_24_gram138_run0_eq : (box30328_24_gram137_left.bind (run row30328Orientation.signs 32 0x852082768675876580738052873232707260825087307620652082b687656073865380536520b21063b853b7b073607380526052b3a072a08650652063b882b6607380536572a372a072b05280526052b3a072a0637032708650823065205320b21063b853b782b6b073607380536572a372a072b052b3a072a0327086505320b21063b853b7b073a072b0526052b3a072a032708650b210b073b3a26572a3726372a072b052605272a03270b2a7b2a5ba756572a07272a0)) = box30328_24_gram138_run0 := by decide +kernel

private def box30328_24_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram138_run0.bind (run row30328Orientation.signs 32 0x852082768675876580738052873232707260825087307620652082b687656073865380536520b21063b853b7b073607380526052b3a072a08650652063b882b6607380536572a372a072b05280526052b3a072a0637032708650823065205320b21063b853b782b6b073607380536572a372a072b052b3a0))).map Grid.toRows)
private def box30328_24_gram138_run32 : Option (Grid 12) := box30328_24_gram138_run32Rows.map Grid.ofRows
private theorem box30328_24_gram138_run32_eq : (box30328_24_gram138_run0.bind (run row30328Orientation.signs 32 0x852082768675876580738052873232707260825087307620652082b687656073865380536520b21063b853b7b073607380526052b3a072a08650652063b882b6607380536572a372a072b05280526052b3a072a0637032708650823065205320b21063b853b782b6b073607380536572a372a072b052b3a0)) = box30328_24_gram138_run32 := by decide +kernel

private def box30328_24_gram138_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram138_run32.bind (run row30328Orientation.signs 28 0x852082768675876580738052873232707260825087307620652082b687656073865380536520b21063b853b7b073607380526052b3a072a0))).map Grid.toRows)
private def box30328_24_gram138_run64 : Option (Grid 12) := box30328_24_gram138_run64Rows.map Grid.ofRows
private theorem box30328_24_gram138_run64_eq : (box30328_24_gram138_run32.bind (run row30328Orientation.signs 28 0x852082768675876580738052873232707260825087307620652082b687656073865380536520b21063b853b7b073607380526052b3a072a0)) = box30328_24_gram138_run64 := by decide +kernel

private theorem box30328_24_gram138_run : box30328_24_gram137_left.bind (run row30328Orientation.signs 92 0x852082768675876580738052873232707260825087307620652082b687656073865380536520b21063b853b7b073607380526052b3a072a08650652063b882b6607380536572a372a072b05280526052b3a072a0637032708650823065205320b21063b853b782b6b073607380536572a372a072b052b3a072a0327086505320b21063b853b7b073a072b0526052b3a072a032708650b210b073b3a26572a3726372a072b052605272a03270b2a7b2a5ba756572a07272a0) = box30328_24_gram138_run64 :=
  run_from_eq row30328Orientation.signs 32 60 0x852082768675876580738052873232707260825087307620652082b687656073865380536520b21063b853b7b073607380526052b3a072a08650652063b882b6607380536572a372a072b05280526052b3a072a0637032708650823065205320b21063b853b782b6b073607380536572a372a072b052b3a072a0327086505320b21063b853b7b073a072b0526052b3a072a032708650b210b073b3a26572a3726372a072b052605272a03270b2a7b2a5ba756572a07272a0 box30328_24_gram138_run0_eq (run_from_eq row30328Orientation.signs 32 28 0x852082768675876580738052873232707260825087307620652082b687656073865380536520b21063b853b7b073607380526052b3a072a08650652063b882b6607380536572a372a072b05280526052b3a072a0637032708650823065205320b21063b853b782b6b073607380536572a372a072b052b3a0 box30328_24_gram138_run32_eq (box30328_24_gram138_run64_eq))

def box30328_24_gram138 : Tree 12 := .close 92 0x852082768675876580738052873232707260825087307620652082b687656073865380536520b21063b853b7b073607380526052b3a072a08650652063b882b6607380536572a372a072b05280526052b3a072a0637032708650823065205320b21063b853b782b6b073607380536572a372a072b052b3a072a0327086505320b21063b853b7b073a072b0526052b3a072a032708650b210b073b3a26572a3726372a072b052605272a03270b2a7b2a5ba756572a07272a0
private theorem box30328_24_gram138_checked : box30328_24_gram138.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram137_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram138_run (by decide +kernel)

private def box30328_24_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram137_right.bind (run row30328Orientation.signs 32 0x706363726072763272a0a230321063b8a3b7b3a531528650325053203210a3b753b731b7b3a571a580535320a3b753b7a1b765a7b3a7b3a5ba756572a372607272a0327053207120))).map Grid.toRows)
private def box30328_24_gram139_run0 : Option (Grid 12) := box30328_24_gram139_run0Rows.map Grid.ofRows
private theorem box30328_24_gram139_run0_eq : (box30328_24_gram137_right.bind (run row30328Orientation.signs 32 0x706363726072763272a0a230321063b8a3b7b3a531528650325053203210a3b753b731b7b3a571a580535320a3b753b7a1b765a7b3a7b3a5ba756572a372607272a0327053207120)) = box30328_24_gram139_run0 := by decide +kernel

private def box30328_24_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram139_run0.bind (run row30328Orientation.signs 4 0x7063637260727632))).map Grid.toRows)
private def box30328_24_gram139_run32 : Option (Grid 12) := box30328_24_gram139_run32Rows.map Grid.ofRows
private theorem box30328_24_gram139_run32_eq : (box30328_24_gram139_run0.bind (run row30328Orientation.signs 4 0x7063637260727632)) = box30328_24_gram139_run32 := by decide +kernel

private theorem box30328_24_gram139_run : box30328_24_gram137_right.bind (run row30328Orientation.signs 36 0x706363726072763272a0a230321063b8a3b7b3a531528650325053203210a3b753b731b7b3a571a580535320a3b753b7a1b765a7b3a7b3a5ba756572a372607272a0327053207120) = box30328_24_gram139_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x706363726072763272a0a230321063b8a3b7b3a531528650325053203210a3b753b731b7b3a571a580535320a3b753b7a1b765a7b3a7b3a5ba756572a372607272a0327053207120 box30328_24_gram139_run0_eq (box30328_24_gram139_run32_eq)

def box30328_24_gram139 : Tree 12 := .close 36 0x706363726072763272a0a230321063b8a3b7b3a531528650325053203210a3b753b731b7b3a571a580535320a3b753b7a1b765a7b3a7b3a5ba756572a372607272a0327053207120
private theorem box30328_24_gram139_checked : box30328_24_gram139.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram137_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram139_run (by decide +kernel)

def box30328_24_gram137 : Tree 12 := .split 14 0xa07272a03270a07272a0a07253a772a6a0738073a672a37232707230 5 7 (-146494155052863) box30328_24_gram138 box30328_24_gram139
private theorem box30328_24_gram137_checked : box30328_24_gram137.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram127_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram137_run box30328_24_gram137_left_eq box30328_24_gram137_right_eq box30328_24_gram138_checked box30328_24_gram139_checked

def box30328_24_gram127 : Tree 12 := .split 2 0x31202150 0 7 (140224205541154) box30328_24_gram128 box30328_24_gram137
private theorem box30328_24_gram127_checked : box30328_24_gram127.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram113_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram127_run box30328_24_gram127_left_eq box30328_24_gram127_right_eq box30328_24_gram128_checked box30328_24_gram137_checked

def box30328_24_gram113 : Tree 12 := .split 3 0x65a7a1b5ba75 0 5 (94769787918475) box30328_24_gram114 box30328_24_gram127
theorem box30328_24_gram113_checked : box30328_24_gram113.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram89_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram113_run box30328_24_gram113_left_eq box30328_24_gram113_right_eq box30328_24_gram114_checked box30328_24_gram127_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

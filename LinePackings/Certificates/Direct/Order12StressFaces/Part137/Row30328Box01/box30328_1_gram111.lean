module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.Bounds

/-! # Gram checks for row 30328 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_1_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram95_right.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_1_gram111_run0 : Option (Grid 12) := box30328_1_gram111_run0Rows.map Grid.ofRows
private theorem box30328_1_gram111_run0_eq : (box30328_1_gram95_right.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_1_gram111_run0 := by decide +kernel

private theorem box30328_1_gram111_run : box30328_1_gram95_right.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_1_gram111_run0 :=
  box30328_1_gram111_run0_eq

private def box30328_1_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram111_run0 0 0 0 5 (132902723294452) false).map Grid.toRows)
private def box30328_1_gram111_left : Option (Grid 12) := box30328_1_gram111_leftRows.map Grid.ofRows
private theorem box30328_1_gram111_left_eq : splitChild? row30328Orientation.signs box30328_1_gram111_run0 0 0 0 5 (132902723294452) false = box30328_1_gram111_left := by decide +kernel

private def box30328_1_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram111_run0 0 0 0 5 (132902723294452) true).map Grid.toRows)
private def box30328_1_gram111_right : Option (Grid 12) := box30328_1_gram111_rightRows.map Grid.ofRows
private theorem box30328_1_gram111_right_eq : splitChild? row30328Orientation.signs box30328_1_gram111_run0 0 0 0 5 (132902723294452) true = box30328_1_gram111_right := by decide +kernel

private def box30328_1_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram111_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_1_gram112_run0 : Option (Grid 12) := box30328_1_gram112_run0Rows.map Grid.ofRows
private theorem box30328_1_gram112_run0_eq : (box30328_1_gram111_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_1_gram112_run0 := by decide +kernel

private theorem box30328_1_gram112_run : box30328_1_gram111_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_1_gram112_run0 :=
  box30328_1_gram112_run0_eq

private def box30328_1_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram112_run0 0 0 0 7 (85399659460456) false).map Grid.toRows)
private def box30328_1_gram112_left : Option (Grid 12) := box30328_1_gram112_leftRows.map Grid.ofRows
private theorem box30328_1_gram112_left_eq : splitChild? row30328Orientation.signs box30328_1_gram112_run0 0 0 0 7 (85399659460456) false = box30328_1_gram112_left := by decide +kernel

private def box30328_1_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram112_run0 0 0 0 7 (85399659460456) true).map Grid.toRows)
private def box30328_1_gram112_right : Option (Grid 12) := box30328_1_gram112_rightRows.map Grid.ofRows
private theorem box30328_1_gram112_right_eq : splitChild? row30328Orientation.signs box30328_1_gram112_run0 0 0 0 7 (85399659460456) true = box30328_1_gram112_right := by decide +kernel

private theorem box30328_1_gram113_run : box30328_1_gram112_left.bind (run row30328Orientation.signs 0 0x0) = box30328_1_gram112_left :=
  run_from_zero row30328Orientation.signs 0 box30328_1_gram112_left

private def box30328_1_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram112_left 0 0 5 7 (-134823739128203) false).map Grid.toRows)
private def box30328_1_gram113_left : Option (Grid 12) := box30328_1_gram113_leftRows.map Grid.ofRows
private theorem box30328_1_gram113_left_eq : splitChild? row30328Orientation.signs box30328_1_gram112_left 0 0 5 7 (-134823739128203) false = box30328_1_gram113_left := by decide +kernel

private def box30328_1_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram112_left 0 0 5 7 (-134823739128203) true).map Grid.toRows)
private def box30328_1_gram113_right : Option (Grid 12) := box30328_1_gram113_rightRows.map Grid.ofRows
private theorem box30328_1_gram113_right_eq : splitChild? row30328Orientation.signs box30328_1_gram112_left 0 0 5 7 (-134823739128203) true = box30328_1_gram113_right := by decide +kernel

private def box30328_1_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram113_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_1_gram114_run0 : Option (Grid 12) := box30328_1_gram114_run0Rows.map Grid.ofRows
private theorem box30328_1_gram114_run0_eq : (box30328_1_gram113_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75)) = box30328_1_gram114_run0 := by decide +kernel

private theorem box30328_1_gram114_run : box30328_1_gram113_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75) = box30328_1_gram114_run0 :=
  box30328_1_gram114_run0_eq

def box30328_1_gram114 : Tree 12 := .close 8 0xa075a072a051725072b5a1b5b2a5ba75
private theorem box30328_1_gram114_checked : box30328_1_gram114.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram113_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram114_run (by decide +kernel)

private def box30328_1_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram113_right.bind (run row30328Orientation.signs 7 0x50717150712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_1_gram115_run0 : Option (Grid 12) := box30328_1_gram115_run0Rows.map Grid.ofRows
private theorem box30328_1_gram115_run0_eq : (box30328_1_gram113_right.bind (run row30328Orientation.signs 7 0x50717150712072b5b2a571a5ba75)) = box30328_1_gram115_run0 := by decide +kernel

private theorem box30328_1_gram115_run : box30328_1_gram113_right.bind (run row30328Orientation.signs 7 0x50717150712072b5b2a571a5ba75) = box30328_1_gram115_run0 :=
  box30328_1_gram115_run0_eq

def box30328_1_gram115 : Tree 12 := .close 7 0x50717150712072b5b2a571a5ba75
private theorem box30328_1_gram115_checked : box30328_1_gram115.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram113_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram115_run (by decide +kernel)

def box30328_1_gram113 : Tree 12 := .split 0 0x0 5 7 (-134823739128203) box30328_1_gram114 box30328_1_gram115
private theorem box30328_1_gram113_checked : box30328_1_gram113.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram112_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram113_run box30328_1_gram113_left_eq box30328_1_gram113_right_eq box30328_1_gram114_checked box30328_1_gram115_checked

private def box30328_1_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram112_right.bind (run row30328Orientation.signs 3 0x7120a0737230))).map Grid.toRows)
private def box30328_1_gram116_run0 : Option (Grid 12) := box30328_1_gram116_run0Rows.map Grid.ofRows
private theorem box30328_1_gram116_run0_eq : (box30328_1_gram112_right.bind (run row30328Orientation.signs 3 0x7120a0737230)) = box30328_1_gram116_run0 := by decide +kernel

private theorem box30328_1_gram116_run : box30328_1_gram112_right.bind (run row30328Orientation.signs 3 0x7120a0737230) = box30328_1_gram116_run0 :=
  box30328_1_gram116_run0_eq

private def box30328_1_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram116_run0 0 0 5 7 (-134823739128203) false).map Grid.toRows)
private def box30328_1_gram116_left : Option (Grid 12) := box30328_1_gram116_leftRows.map Grid.ofRows
private theorem box30328_1_gram116_left_eq : splitChild? row30328Orientation.signs box30328_1_gram116_run0 0 0 5 7 (-134823739128203) false = box30328_1_gram116_left := by decide +kernel

private def box30328_1_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram116_run0 0 0 5 7 (-134823739128203) true).map Grid.toRows)
private def box30328_1_gram116_right : Option (Grid 12) := box30328_1_gram116_rightRows.map Grid.ofRows
private theorem box30328_1_gram116_right_eq : splitChild? row30328Orientation.signs box30328_1_gram116_run0 0 0 5 7 (-134823739128203) true = box30328_1_gram116_right := by decide +kernel

private def box30328_1_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram116_left.bind (run row30328Orientation.signs 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_1_gram117_run0 : Option (Grid 12) := box30328_1_gram117_run0Rows.map Grid.ofRows
private theorem box30328_1_gram117_run0_eq : (box30328_1_gram116_left.bind (run row30328Orientation.signs 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_1_gram117_run0 := by decide +kernel

private theorem box30328_1_gram117_run : box30328_1_gram116_left.bind (run row30328Orientation.signs 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75) = box30328_1_gram117_run0 :=
  box30328_1_gram117_run0_eq

def box30328_1_gram117 : Tree 12 := .close 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_1_gram117_checked : box30328_1_gram117.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram116_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram117_run (by decide +kernel)

private def box30328_1_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram116_right.bind (run row30328Orientation.signs 10 0xb0a7a075b052a051b210a1b7b0a7a0b571a5ba75))).map Grid.toRows)
private def box30328_1_gram118_run0 : Option (Grid 12) := box30328_1_gram118_run0Rows.map Grid.ofRows
private theorem box30328_1_gram118_run0_eq : (box30328_1_gram116_right.bind (run row30328Orientation.signs 10 0xb0a7a075b052a051b210a1b7b0a7a0b571a5ba75)) = box30328_1_gram118_run0 := by decide +kernel

private theorem box30328_1_gram118_run : box30328_1_gram116_right.bind (run row30328Orientation.signs 10 0xb0a7a075b052a051b210a1b7b0a7a0b571a5ba75) = box30328_1_gram118_run0 :=
  box30328_1_gram118_run0_eq

def box30328_1_gram118 : Tree 12 := .close 10 0xb0a7a075b052a051b210a1b7b0a7a0b571a5ba75
private theorem box30328_1_gram118_checked : box30328_1_gram118.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram116_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram118_run (by decide +kernel)

def box30328_1_gram116 : Tree 12 := .split 3 0x7120a0737230 5 7 (-134823739128203) box30328_1_gram117 box30328_1_gram118
private theorem box30328_1_gram116_checked : box30328_1_gram116.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram112_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram116_run box30328_1_gram116_left_eq box30328_1_gram116_right_eq box30328_1_gram117_checked box30328_1_gram118_checked

def box30328_1_gram112 : Tree 12 := .split 1 0x2150 0 7 (85399659460456) box30328_1_gram113 box30328_1_gram116
private theorem box30328_1_gram112_checked : box30328_1_gram112.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram111_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram112_run box30328_1_gram112_left_eq box30328_1_gram112_right_eq box30328_1_gram113_checked box30328_1_gram116_checked

private def box30328_1_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram111_right.bind (run row30328Orientation.signs 6 0xa05172b5a152b052b2512150))).map Grid.toRows)
private def box30328_1_gram119_run0 : Option (Grid 12) := box30328_1_gram119_run0Rows.map Grid.ofRows
private theorem box30328_1_gram119_run0_eq : (box30328_1_gram111_right.bind (run row30328Orientation.signs 6 0xa05172b5a152b052b2512150)) = box30328_1_gram119_run0 := by decide +kernel

private theorem box30328_1_gram119_run : box30328_1_gram111_right.bind (run row30328Orientation.signs 6 0xa05172b5a152b052b2512150) = box30328_1_gram119_run0 :=
  box30328_1_gram119_run0_eq

private def box30328_1_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram119_run0 0 0 0 7 (85399659460456) false).map Grid.toRows)
private def box30328_1_gram119_left : Option (Grid 12) := box30328_1_gram119_leftRows.map Grid.ofRows
private theorem box30328_1_gram119_left_eq : splitChild? row30328Orientation.signs box30328_1_gram119_run0 0 0 0 7 (85399659460456) false = box30328_1_gram119_left := by decide +kernel

private def box30328_1_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram119_run0 0 0 0 7 (85399659460456) true).map Grid.toRows)
private def box30328_1_gram119_right : Option (Grid 12) := box30328_1_gram119_rightRows.map Grid.ofRows
private theorem box30328_1_gram119_right_eq : splitChild? row30328Orientation.signs box30328_1_gram119_run0 0 0 0 7 (85399659460456) true = box30328_1_gram119_right := by decide +kernel

private def box30328_1_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram119_left.bind (run row30328Orientation.signs 8 0x72a0a07272a0a07272a0a07272a07120))).map Grid.toRows)
private def box30328_1_gram120_run0 : Option (Grid 12) := box30328_1_gram120_run0Rows.map Grid.ofRows
private theorem box30328_1_gram120_run0_eq : (box30328_1_gram119_left.bind (run row30328Orientation.signs 8 0x72a0a07272a0a07272a0a07272a07120)) = box30328_1_gram120_run0 := by decide +kernel

private theorem box30328_1_gram120_run : box30328_1_gram119_left.bind (run row30328Orientation.signs 8 0x72a0a07272a0a07272a0a07272a07120) = box30328_1_gram120_run0 :=
  box30328_1_gram120_run0_eq

private def box30328_1_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram120_run0 0 0 5 7 (-134823739128203) false).map Grid.toRows)
private def box30328_1_gram120_left : Option (Grid 12) := box30328_1_gram120_leftRows.map Grid.ofRows
private theorem box30328_1_gram120_left_eq : splitChild? row30328Orientation.signs box30328_1_gram120_run0 0 0 5 7 (-134823739128203) false = box30328_1_gram120_left := by decide +kernel

private def box30328_1_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram120_run0 0 0 5 7 (-134823739128203) true).map Grid.toRows)
private def box30328_1_gram120_right : Option (Grid 12) := box30328_1_gram120_rightRows.map Grid.ofRows
private theorem box30328_1_gram120_right_eq : splitChild? row30328Orientation.signs box30328_1_gram120_run0 0 0 5 7 (-134823739128203) true = box30328_1_gram120_right := by decide +kernel

private def box30328_1_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram120_left.bind (run row30328Orientation.signs 16 0x705171b0b1707150b0a771a5a172b052a0517120721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_1_gram121_run0 : Option (Grid 12) := box30328_1_gram121_run0Rows.map Grid.ofRows
private theorem box30328_1_gram121_run0_eq : (box30328_1_gram120_left.bind (run row30328Orientation.signs 16 0x705171b0b1707150b0a771a5a172b052a0517120721072b5a1b5b2a571a5ba75)) = box30328_1_gram121_run0 := by decide +kernel

private theorem box30328_1_gram121_run : box30328_1_gram120_left.bind (run row30328Orientation.signs 16 0x705171b0b1707150b0a771a5a172b052a0517120721072b5a1b5b2a571a5ba75) = box30328_1_gram121_run0 :=
  box30328_1_gram121_run0_eq

def box30328_1_gram121 : Tree 12 := .close 16 0x705171b0b1707150b0a771a5a172b052a0517120721072b5a1b5b2a571a5ba75
private theorem box30328_1_gram121_checked : box30328_1_gram121.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram120_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram121_run (by decide +kernel)

private def box30328_1_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram120_right.bind (run row30328Orientation.signs 10 0xb0a7b075b052a051a120b210a0b7b0a7a0b5ba75))).map Grid.toRows)
private def box30328_1_gram122_run0 : Option (Grid 12) := box30328_1_gram122_run0Rows.map Grid.ofRows
private theorem box30328_1_gram122_run0_eq : (box30328_1_gram120_right.bind (run row30328Orientation.signs 10 0xb0a7b075b052a051a120b210a0b7b0a7a0b5ba75)) = box30328_1_gram122_run0 := by decide +kernel

private theorem box30328_1_gram122_run : box30328_1_gram120_right.bind (run row30328Orientation.signs 10 0xb0a7b075b052a051a120b210a0b7b0a7a0b5ba75) = box30328_1_gram122_run0 :=
  box30328_1_gram122_run0_eq

def box30328_1_gram122 : Tree 12 := .close 10 0xb0a7b075b052a051a120b210a0b7b0a7a0b5ba75
private theorem box30328_1_gram122_checked : box30328_1_gram122.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram120_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram122_run (by decide +kernel)

def box30328_1_gram120 : Tree 12 := .split 8 0x72a0a07272a0a07272a0a07272a07120 5 7 (-134823739128203) box30328_1_gram121 box30328_1_gram122
private theorem box30328_1_gram120_checked : box30328_1_gram120.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram119_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram120_run box30328_1_gram120_left_eq box30328_1_gram120_right_eq box30328_1_gram121_checked box30328_1_gram122_checked

private def box30328_1_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram119_right.bind (run row30328Orientation.signs 2 0xa0738073))).map Grid.toRows)
private def box30328_1_gram123_run0 : Option (Grid 12) := box30328_1_gram123_run0Rows.map Grid.ofRows
private theorem box30328_1_gram123_run0_eq : (box30328_1_gram119_right.bind (run row30328Orientation.signs 2 0xa0738073)) = box30328_1_gram123_run0 := by decide +kernel

private theorem box30328_1_gram123_run : box30328_1_gram119_right.bind (run row30328Orientation.signs 2 0xa0738073) = box30328_1_gram123_run0 :=
  box30328_1_gram123_run0_eq

private def box30328_1_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram123_run0 0 0 5 7 (-134823739128203) false).map Grid.toRows)
private def box30328_1_gram123_left : Option (Grid 12) := box30328_1_gram123_leftRows.map Grid.ofRows
private theorem box30328_1_gram123_left_eq : splitChild? row30328Orientation.signs box30328_1_gram123_run0 0 0 5 7 (-134823739128203) false = box30328_1_gram123_left := by decide +kernel

private def box30328_1_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram123_run0 0 0 5 7 (-134823739128203) true).map Grid.toRows)
private def box30328_1_gram123_right : Option (Grid 12) := box30328_1_gram123_rightRows.map Grid.ofRows
private theorem box30328_1_gram123_right_eq : splitChild? row30328Orientation.signs box30328_1_gram123_run0 0 0 5 7 (-134823739128203) true = box30328_1_gram123_right := by decide +kernel

private def box30328_1_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram123_left.bind (run row30328Orientation.signs 32 0x8263865382538572637287327632653282a072a032a0531063b8a8b753b782b6a2b58675b27587656572a3723172a072b3a072a032a0a370a0b772b5b052b271a051a1b071b072a07120a0b7b0a772b5b052b271a051a1b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_1_gram124_run0 : Option (Grid 12) := box30328_1_gram124_run0Rows.map Grid.ofRows
private theorem box30328_1_gram124_run0_eq : (box30328_1_gram123_left.bind (run row30328Orientation.signs 32 0x8263865382538572637287327632653282a072a032a0531063b8a8b753b782b6a2b58675b27587656572a3723172a072b3a072a032a0a370a0b772b5b052b271a051a1b071b072a07120a0b7b0a772b5b052b271a051a1b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75)) = box30328_1_gram124_run0 := by decide +kernel

private def box30328_1_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram124_run0.bind (run row30328Orientation.signs 23 0x8263865382538572637287327632653282a072a032a0531063b8a8b753b782b6a2b58675b27587656572a3723172))).map Grid.toRows)
private def box30328_1_gram124_run32 : Option (Grid 12) := box30328_1_gram124_run32Rows.map Grid.ofRows
private theorem box30328_1_gram124_run32_eq : (box30328_1_gram124_run0.bind (run row30328Orientation.signs 23 0x8263865382538572637287327632653282a072a032a0531063b8a8b753b782b6a2b58675b27587656572a3723172)) = box30328_1_gram124_run32 := by decide +kernel

private theorem box30328_1_gram124_run : box30328_1_gram123_left.bind (run row30328Orientation.signs 55 0x8263865382538572637287327632653282a072a032a0531063b8a8b753b782b6a2b58675b27587656572a3723172a072b3a072a032a0a370a0b772b5b052b271a051a1b071b072a07120a0b7b0a772b5b052b271a051a1b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75) = box30328_1_gram124_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x8263865382538572637287327632653282a072a032a0531063b8a8b753b782b6a2b58675b27587656572a3723172a072b3a072a032a0a370a0b772b5b052b271a051a1b071b072a07120a0b7b0a772b5b052b271a051a1b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75 box30328_1_gram124_run0_eq (box30328_1_gram124_run32_eq)

def box30328_1_gram124 : Tree 12 := .close 55 0x8263865382538572637287327632653282a072a032a0531063b8a8b753b782b6a2b58675b27587656572a3723172a072b3a072a032a0a370a0b772b5b052b271a051a1b071b072a07120a0b7b0a772b5b052b271a051a1b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75
private theorem box30328_1_gram124_checked : box30328_1_gram124.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram123_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram124_run (by decide +kernel)

private def box30328_1_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram123_right.bind (run row30328Orientation.signs 14 0xb0a7a075b052a051a1b0b210b0a7a051a120a0b7b052b210b0a7ba75))).map Grid.toRows)
private def box30328_1_gram125_run0 : Option (Grid 12) := box30328_1_gram125_run0Rows.map Grid.ofRows
private theorem box30328_1_gram125_run0_eq : (box30328_1_gram123_right.bind (run row30328Orientation.signs 14 0xb0a7a075b052a051a1b0b210b0a7a051a120a0b7b052b210b0a7ba75)) = box30328_1_gram125_run0 := by decide +kernel

private theorem box30328_1_gram125_run : box30328_1_gram123_right.bind (run row30328Orientation.signs 14 0xb0a7a075b052a051a1b0b210b0a7a051a120a0b7b052b210b0a7ba75) = box30328_1_gram125_run0 :=
  box30328_1_gram125_run0_eq

def box30328_1_gram125 : Tree 12 := .close 14 0xb0a7a075b052a051a1b0b210b0a7a051a120a0b7b052b210b0a7ba75
private theorem box30328_1_gram125_checked : box30328_1_gram125.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram123_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram125_run (by decide +kernel)

def box30328_1_gram123 : Tree 12 := .split 2 0xa0738073 5 7 (-134823739128203) box30328_1_gram124 box30328_1_gram125
private theorem box30328_1_gram123_checked : box30328_1_gram123.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram119_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram123_run box30328_1_gram123_left_eq box30328_1_gram123_right_eq box30328_1_gram124_checked box30328_1_gram125_checked

def box30328_1_gram119 : Tree 12 := .split 6 0xa05172b5a152b052b2512150 0 7 (85399659460456) box30328_1_gram120 box30328_1_gram123
private theorem box30328_1_gram119_checked : box30328_1_gram119.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram111_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram119_run box30328_1_gram119_left_eq box30328_1_gram119_right_eq box30328_1_gram120_checked box30328_1_gram123_checked

def box30328_1_gram111 : Tree 12 := .split 2 0xa1b5ba75 0 5 (132902723294452) box30328_1_gram112 box30328_1_gram119
theorem box30328_1_gram111_checked : box30328_1_gram111.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram95_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram111_run box30328_1_gram111_left_eq box30328_1_gram111_right_eq box30328_1_gram112_checked box30328_1_gram119_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

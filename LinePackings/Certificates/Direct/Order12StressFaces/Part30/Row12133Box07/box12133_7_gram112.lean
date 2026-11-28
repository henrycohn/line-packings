module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07.Bounds

/-! # Gram checks for row 12133 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_7_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram78_right.bind (run row12133Orientation.signs 2 0xba84b498))).map Grid.toRows)
private def box12133_7_gram112_run0 : Option (Grid 12) := box12133_7_gram112_run0Rows.map Grid.ofRows
private theorem box12133_7_gram112_run0_eq : (box12133_7_gram78_right.bind (run row12133Orientation.signs 2 0xba84b498)) = box12133_7_gram112_run0 := by decide +kernel

private theorem box12133_7_gram112_run : box12133_7_gram78_right.bind (run row12133Orientation.signs 2 0xba84b498) = box12133_7_gram112_run0 :=
  box12133_7_gram112_run0_eq

private def box12133_7_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram112_run0 0 0 1 10 (44346197587929) false).map Grid.toRows)
private def box12133_7_gram112_left : Option (Grid 12) := box12133_7_gram112_leftRows.map Grid.ofRows
private theorem box12133_7_gram112_left_eq : splitChild? row12133Orientation.signs box12133_7_gram112_run0 0 0 1 10 (44346197587929) false = box12133_7_gram112_left := by decide +kernel

private def box12133_7_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram112_run0 0 0 1 10 (44346197587929) true).map Grid.toRows)
private def box12133_7_gram112_right : Option (Grid 12) := box12133_7_gram112_rightRows.map Grid.ofRows
private theorem box12133_7_gram112_right_eq : splitChild? row12133Orientation.signs box12133_7_gram112_run0 0 0 1 10 (44346197587929) true = box12133_7_gram112_right := by decide +kernel

private def box12133_7_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram112_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_7_gram113_run0 : Option (Grid 12) := box12133_7_gram113_run0Rows.map Grid.ofRows
private theorem box12133_7_gram113_run0_eq : (box12133_7_gram112_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_7_gram113_run0 := by decide +kernel

private theorem box12133_7_gram113_run : box12133_7_gram112_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_7_gram113_run0 :=
  box12133_7_gram113_run0_eq

private def box12133_7_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram113_run0 0 0 1 8 (138790687257739) false).map Grid.toRows)
private def box12133_7_gram113_left : Option (Grid 12) := box12133_7_gram113_leftRows.map Grid.ofRows
private theorem box12133_7_gram113_left_eq : splitChild? row12133Orientation.signs box12133_7_gram113_run0 0 0 1 8 (138790687257739) false = box12133_7_gram113_left := by decide +kernel

private def box12133_7_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram113_run0 0 0 1 8 (138790687257739) true).map Grid.toRows)
private def box12133_7_gram113_right : Option (Grid 12) := box12133_7_gram113_rightRows.map Grid.ofRows
private theorem box12133_7_gram113_right_eq : splitChild? row12133Orientation.signs box12133_7_gram113_run0 0 0 1 8 (138790687257739) true = box12133_7_gram113_right := by decide +kernel

private def box12133_7_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram113_left.bind (run row12133Orientation.signs 22 0x103232b1b371b72121402130321021b772b642b371b3b243b7a1ba41b73132404210b198b384918443814081))).map Grid.toRows)
private def box12133_7_gram114_run0 : Option (Grid 12) := box12133_7_gram114_run0Rows.map Grid.ofRows
private theorem box12133_7_gram114_run0_eq : (box12133_7_gram113_left.bind (run row12133Orientation.signs 22 0x103232b1b371b72121402130321021b772b642b371b3b243b7a1ba41b73132404210b198b384918443814081)) = box12133_7_gram114_run0 := by decide +kernel

private theorem box12133_7_gram114_run : box12133_7_gram113_left.bind (run row12133Orientation.signs 22 0x103232b1b371b72121402130321021b772b642b371b3b243b7a1ba41b73132404210b198b384918443814081) = box12133_7_gram114_run0 :=
  box12133_7_gram114_run0_eq

def box12133_7_gram114 : Tree 12 := .close 22 0x103232b1b371b72121402130321021b772b642b371b3b243b7a1ba41b73132404210b198b384918443814081
private theorem box12133_7_gram114_checked : box12133_7_gram114.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram113_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram114_run (by decide +kernel)

private def box12133_7_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram113_right.bind (run row12133Orientation.signs 7 0x9031421093849184438140818031))).map Grid.toRows)
private def box12133_7_gram115_run0 : Option (Grid 12) := box12133_7_gram115_run0Rows.map Grid.ofRows
private theorem box12133_7_gram115_run0_eq : (box12133_7_gram113_right.bind (run row12133Orientation.signs 7 0x9031421093849184438140818031)) = box12133_7_gram115_run0 := by decide +kernel

private theorem box12133_7_gram115_run : box12133_7_gram113_right.bind (run row12133Orientation.signs 7 0x9031421093849184438140818031) = box12133_7_gram115_run0 :=
  box12133_7_gram115_run0_eq

private def box12133_7_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram115_run0 0 0 4 8 (79051115936339) false).map Grid.toRows)
private def box12133_7_gram115_left : Option (Grid 12) := box12133_7_gram115_leftRows.map Grid.ofRows
private theorem box12133_7_gram115_left_eq : splitChild? row12133Orientation.signs box12133_7_gram115_run0 0 0 4 8 (79051115936339) false = box12133_7_gram115_left := by decide +kernel

private def box12133_7_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram115_run0 0 0 4 8 (79051115936339) true).map Grid.toRows)
private def box12133_7_gram115_right : Option (Grid 12) := box12133_7_gram115_rightRows.map Grid.ofRows
private theorem box12133_7_gram115_right_eq : splitChild? row12133Orientation.signs box12133_7_gram115_run0 0 0 4 8 (79051115936339) true = box12133_7_gram115_right := by decide +kernel

private def box12133_7_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram115_left.bind (run row12133Orientation.signs 32 0x103232b12130321021b772b6b7a6b7a1ba71b271ba51b731b58072b6b384b184b0845183b243b7a1ba415380b4985398b1985098ba84b3849384918490844381))).map Grid.toRows)
private def box12133_7_gram116_run0 : Option (Grid 12) := box12133_7_gram116_run0Rows.map Grid.ofRows
private theorem box12133_7_gram116_run0_eq : (box12133_7_gram115_left.bind (run row12133Orientation.signs 32 0x103232b12130321021b772b6b7a6b7a1ba71b271ba51b731b58072b6b384b184b0845183b243b7a1ba415380b4985398b1985098ba84b3849384918490844381)) = box12133_7_gram116_run0 := by decide +kernel

private theorem box12133_7_gram116_run : box12133_7_gram115_left.bind (run row12133Orientation.signs 32 0x103232b12130321021b772b6b7a6b7a1ba71b271ba51b731b58072b6b384b184b0845183b243b7a1ba415380b4985398b1985098ba84b3849384918490844381) = box12133_7_gram116_run0 :=
  box12133_7_gram116_run0_eq

def box12133_7_gram116 : Tree 12 := .close 32 0x103232b12130321021b772b6b7a6b7a1ba71b271ba51b731b58072b6b384b184b0845183b243b7a1ba415380b4985398b1985098ba84b3849384918490844381
private theorem box12133_7_gram116_checked : box12133_7_gram116.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram115_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram116_run (by decide +kernel)

private def box12133_7_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram115_right.bind (run row12133Orientation.signs 14 0xb3212130321021b772b6b7a1b2a1ba71ba41b731b198ba84b3849184))).map Grid.toRows)
private def box12133_7_gram117_run0 : Option (Grid 12) := box12133_7_gram117_run0Rows.map Grid.ofRows
private theorem box12133_7_gram117_run0_eq : (box12133_7_gram115_right.bind (run row12133Orientation.signs 14 0xb3212130321021b772b6b7a1b2a1ba71ba41b731b198ba84b3849184)) = box12133_7_gram117_run0 := by decide +kernel

private theorem box12133_7_gram117_run : box12133_7_gram115_right.bind (run row12133Orientation.signs 14 0xb3212130321021b772b6b7a1b2a1ba71ba41b731b198ba84b3849184) = box12133_7_gram117_run0 :=
  box12133_7_gram117_run0_eq

def box12133_7_gram117 : Tree 12 := .close 14 0xb3212130321021b772b6b7a1b2a1ba71ba41b731b198ba84b3849184
private theorem box12133_7_gram117_checked : box12133_7_gram117.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram115_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram117_run (by decide +kernel)

def box12133_7_gram115 : Tree 12 := .split 7 0x9031421093849184438140818031 4 8 (79051115936339) box12133_7_gram116 box12133_7_gram117
private theorem box12133_7_gram115_checked : box12133_7_gram115.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram113_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram115_run box12133_7_gram115_left_eq box12133_7_gram115_right_eq box12133_7_gram116_checked box12133_7_gram117_checked

def box12133_7_gram113 : Tree 12 := .split 1 0x42a1 1 8 (138790687257739) box12133_7_gram114 box12133_7_gram115
private theorem box12133_7_gram113_checked : box12133_7_gram113.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram112_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram113_run box12133_7_gram113_left_eq box12133_7_gram113_right_eq box12133_7_gram114_checked box12133_7_gram115_checked

private def box12133_7_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram112_right.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_7_gram118_run0 : Option (Grid 12) := box12133_7_gram118_run0Rows.map Grid.ofRows
private theorem box12133_7_gram118_run0_eq : (box12133_7_gram112_right.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_7_gram118_run0 := by decide +kernel

private theorem box12133_7_gram118_run : box12133_7_gram112_right.bind (run row12133Orientation.signs 1 0x42a1) = box12133_7_gram118_run0 :=
  box12133_7_gram118_run0_eq

private def box12133_7_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram118_run0 0 0 1 8 (138790687257739) false).map Grid.toRows)
private def box12133_7_gram118_left : Option (Grid 12) := box12133_7_gram118_leftRows.map Grid.ofRows
private theorem box12133_7_gram118_left_eq : splitChild? row12133Orientation.signs box12133_7_gram118_run0 0 0 1 8 (138790687257739) false = box12133_7_gram118_left := by decide +kernel

private def box12133_7_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram118_run0 0 0 1 8 (138790687257739) true).map Grid.toRows)
private def box12133_7_gram118_right : Option (Grid 12) := box12133_7_gram118_rightRows.map Grid.ofRows
private theorem box12133_7_gram118_right_eq : splitChild? row12133Orientation.signs box12133_7_gram118_run0 0 0 1 8 (138790687257739) true = box12133_7_gram118_right := by decide +kernel

private def box12133_7_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram118_left.bind (run row12133Orientation.signs 15 0x60b35183b2439031b580324042105398b38493849184b084438140818031))).map Grid.toRows)
private def box12133_7_gram119_run0 : Option (Grid 12) := box12133_7_gram119_run0Rows.map Grid.ofRows
private theorem box12133_7_gram119_run0_eq : (box12133_7_gram118_left.bind (run row12133Orientation.signs 15 0x60b35183b2439031b580324042105398b38493849184b084438140818031)) = box12133_7_gram119_run0 := by decide +kernel

private theorem box12133_7_gram119_run : box12133_7_gram118_left.bind (run row12133Orientation.signs 15 0x60b35183b2439031b580324042105398b38493849184b084438140818031) = box12133_7_gram119_run0 :=
  box12133_7_gram119_run0_eq

private def box12133_7_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram119_run0 0 0 4 8 (79051115936339) false).map Grid.toRows)
private def box12133_7_gram119_left : Option (Grid 12) := box12133_7_gram119_leftRows.map Grid.ofRows
private theorem box12133_7_gram119_left_eq : splitChild? row12133Orientation.signs box12133_7_gram119_run0 0 0 4 8 (79051115936339) false = box12133_7_gram119_left := by decide +kernel

private def box12133_7_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram119_run0 0 0 4 8 (79051115936339) true).map Grid.toRows)
private def box12133_7_gram119_right : Option (Grid 12) := box12133_7_gram119_rightRows.map Grid.ofRows
private theorem box12133_7_gram119_right_eq : splitChild? row12133Orientation.signs box12133_7_gram119_run0 0 0 4 8 (79051115936339) true = box12133_7_gram119_right := by decide +kernel

private def box12133_7_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram119_left.bind (run row12133Orientation.signs 14 0x821082a521a551a4a2b1ba71b73154b8b198ba85ba849184a8412130))).map Grid.toRows)
private def box12133_7_gram120_run0 : Option (Grid 12) := box12133_7_gram120_run0Rows.map Grid.ofRows
private theorem box12133_7_gram120_run0_eq : (box12133_7_gram119_left.bind (run row12133Orientation.signs 14 0x821082a521a551a4a2b1ba71b73154b8b198ba85ba849184a8412130)) = box12133_7_gram120_run0 := by decide +kernel

private theorem box12133_7_gram120_run : box12133_7_gram119_left.bind (run row12133Orientation.signs 14 0x821082a521a551a4a2b1ba71b73154b8b198ba85ba849184a8412130) = box12133_7_gram120_run0 :=
  box12133_7_gram120_run0_eq

def box12133_7_gram120 : Tree 12 := .close 14 0x821082a521a551a4a2b1ba71b73154b8b198ba85ba849184a8412130
private theorem box12133_7_gram120_checked : box12133_7_gram120.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram119_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram120_run (by decide +kernel)

private def box12133_7_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram119_right.bind (run row12133Orientation.signs 21 0xb2a1ba71a251b731ba2121b05180b2404210b19851985098ba85ba849184b0849084b0624081a8412130))).map Grid.toRows)
private def box12133_7_gram121_run0 : Option (Grid 12) := box12133_7_gram121_run0Rows.map Grid.ofRows
private theorem box12133_7_gram121_run0_eq : (box12133_7_gram119_right.bind (run row12133Orientation.signs 21 0xb2a1ba71a251b731ba2121b05180b2404210b19851985098ba85ba849184b0849084b0624081a8412130)) = box12133_7_gram121_run0 := by decide +kernel

private theorem box12133_7_gram121_run : box12133_7_gram119_right.bind (run row12133Orientation.signs 21 0xb2a1ba71a251b731ba2121b05180b2404210b19851985098ba85ba849184b0849084b0624081a8412130) = box12133_7_gram121_run0 :=
  box12133_7_gram121_run0_eq

def box12133_7_gram121 : Tree 12 := .close 21 0xb2a1ba71a251b731ba2121b05180b2404210b19851985098ba85ba849184b0849084b0624081a8412130
private theorem box12133_7_gram121_checked : box12133_7_gram121.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram119_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram121_run (by decide +kernel)

def box12133_7_gram119 : Tree 12 := .split 15 0x60b35183b2439031b580324042105398b38493849184b084438140818031 4 8 (79051115936339) box12133_7_gram120 box12133_7_gram121
private theorem box12133_7_gram119_checked : box12133_7_gram119.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram118_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram119_run box12133_7_gram119_left_eq box12133_7_gram119_right_eq box12133_7_gram120_checked box12133_7_gram121_checked

private def box12133_7_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram118_right.bind (run row12133Orientation.signs 8 0x5183b58053989384b084438140818031))).map Grid.toRows)
private def box12133_7_gram122_run0 : Option (Grid 12) := box12133_7_gram122_run0Rows.map Grid.ofRows
private theorem box12133_7_gram122_run0_eq : (box12133_7_gram118_right.bind (run row12133Orientation.signs 8 0x5183b58053989384b084438140818031)) = box12133_7_gram122_run0 := by decide +kernel

private theorem box12133_7_gram122_run : box12133_7_gram118_right.bind (run row12133Orientation.signs 8 0x5183b58053989384b084438140818031) = box12133_7_gram122_run0 :=
  box12133_7_gram122_run0_eq

private def box12133_7_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram122_run0 0 0 4 8 (79051115936339) false).map Grid.toRows)
private def box12133_7_gram122_left : Option (Grid 12) := box12133_7_gram122_leftRows.map Grid.ofRows
private theorem box12133_7_gram122_left_eq : splitChild? row12133Orientation.signs box12133_7_gram122_run0 0 0 4 8 (79051115936339) false = box12133_7_gram122_left := by decide +kernel

private def box12133_7_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram122_run0 0 0 4 8 (79051115936339) true).map Grid.toRows)
private def box12133_7_gram122_right : Option (Grid 12) := box12133_7_gram122_rightRows.map Grid.ofRows
private theorem box12133_7_gram122_right_eq : splitChild? row12133Orientation.signs box12133_7_gram122_run0 0 0 4 8 (79051115936339) true = box12133_7_gram122_right := by decide +kernel

private def box12133_7_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram122_left.bind (run row12133Orientation.signs 32 0x72b172a1a2512130321021b772b6b7a651a4b7a1b2a1ba51a25154b8a6b751a4b5a1ba4154b8ba8551a4b1845183b5a1ba4154b8b4985398b198ba85ba84938491844381a841))).map Grid.toRows)
private def box12133_7_gram123_run0 : Option (Grid 12) := box12133_7_gram123_run0Rows.map Grid.ofRows
private theorem box12133_7_gram123_run0_eq : (box12133_7_gram122_left.bind (run row12133Orientation.signs 32 0x72b172a1a2512130321021b772b6b7a651a4b7a1b2a1ba51a25154b8a6b751a4b5a1ba4154b8ba8551a4b1845183b5a1ba4154b8b4985398b198ba85ba84938491844381a841)) = box12133_7_gram123_run0 := by decide +kernel

private def box12133_7_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram123_run0.bind (run row12133Orientation.signs 3 0x72b172a1a251))).map Grid.toRows)
private def box12133_7_gram123_run32 : Option (Grid 12) := box12133_7_gram123_run32Rows.map Grid.ofRows
private theorem box12133_7_gram123_run32_eq : (box12133_7_gram123_run0.bind (run row12133Orientation.signs 3 0x72b172a1a251)) = box12133_7_gram123_run32 := by decide +kernel

private theorem box12133_7_gram123_run : box12133_7_gram122_left.bind (run row12133Orientation.signs 35 0x72b172a1a2512130321021b772b6b7a651a4b7a1b2a1ba51a25154b8a6b751a4b5a1ba4154b8ba8551a4b1845183b5a1ba4154b8b4985398b198ba85ba84938491844381a841) = box12133_7_gram123_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0x72b172a1a2512130321021b772b6b7a651a4b7a1b2a1ba51a25154b8a6b751a4b5a1ba4154b8ba8551a4b1845183b5a1ba4154b8b4985398b198ba85ba84938491844381a841 box12133_7_gram123_run0_eq (box12133_7_gram123_run32_eq)

def box12133_7_gram123 : Tree 12 := .close 35 0x72b172a1a2512130321021b772b6b7a651a4b7a1b2a1ba51a25154b8a6b751a4b5a1ba4154b8ba8551a4b1845183b5a1ba4154b8b4985398b198ba85ba84938491844381a841
private theorem box12133_7_gram123_checked : box12133_7_gram123.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram122_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram123_run (by decide +kernel)

private def box12133_7_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram122_right.bind (run row12133Orientation.signs 21 0x72b1b731b231b3212130321021b772b6b243b7a1b73132404210b498b198ba85ba84b38491844081a841))).map Grid.toRows)
private def box12133_7_gram124_run0 : Option (Grid 12) := box12133_7_gram124_run0Rows.map Grid.ofRows
private theorem box12133_7_gram124_run0_eq : (box12133_7_gram122_right.bind (run row12133Orientation.signs 21 0x72b1b731b231b3212130321021b772b6b243b7a1b73132404210b498b198ba85ba84b38491844081a841)) = box12133_7_gram124_run0 := by decide +kernel

private theorem box12133_7_gram124_run : box12133_7_gram122_right.bind (run row12133Orientation.signs 21 0x72b1b731b231b3212130321021b772b6b243b7a1b73132404210b498b198ba85ba84b38491844081a841) = box12133_7_gram124_run0 :=
  box12133_7_gram124_run0_eq

def box12133_7_gram124 : Tree 12 := .close 21 0x72b1b731b231b3212130321021b772b6b243b7a1b73132404210b498b198ba85ba84b38491844081a841
private theorem box12133_7_gram124_checked : box12133_7_gram124.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram122_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram124_run (by decide +kernel)

def box12133_7_gram122 : Tree 12 := .split 8 0x5183b58053989384b084438140818031 4 8 (79051115936339) box12133_7_gram123 box12133_7_gram124
private theorem box12133_7_gram122_checked : box12133_7_gram122.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram118_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram122_run box12133_7_gram122_left_eq box12133_7_gram122_right_eq box12133_7_gram123_checked box12133_7_gram124_checked

def box12133_7_gram118 : Tree 12 := .split 1 0x42a1 1 8 (138790687257739) box12133_7_gram119 box12133_7_gram122
private theorem box12133_7_gram118_checked : box12133_7_gram118.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram112_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram118_run box12133_7_gram118_left_eq box12133_7_gram118_right_eq box12133_7_gram119_checked box12133_7_gram122_checked

def box12133_7_gram112 : Tree 12 := .split 2 0xba84b498 1 10 (44346197587929) box12133_7_gram113 box12133_7_gram118
theorem box12133_7_gram112_checked : box12133_7_gram112.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram78_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram112_run box12133_7_gram112_left_eq box12133_7_gram112_right_eq box12133_7_gram113_checked box12133_7_gram118_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

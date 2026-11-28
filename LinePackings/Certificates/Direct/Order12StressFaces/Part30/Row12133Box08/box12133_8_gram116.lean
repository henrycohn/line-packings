module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box08.Bounds

/-! # Gram checks for row 12133 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_8_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram80_right.bind (run row12133Orientation.signs 2 0xba84b498))).map Grid.toRows)
private def box12133_8_gram116_run0 : Option (Grid 12) := box12133_8_gram116_run0Rows.map Grid.ofRows
private theorem box12133_8_gram116_run0_eq : (box12133_8_gram80_right.bind (run row12133Orientation.signs 2 0xba84b498)) = box12133_8_gram116_run0 := by decide +kernel

private theorem box12133_8_gram116_run : box12133_8_gram80_right.bind (run row12133Orientation.signs 2 0xba84b498) = box12133_8_gram116_run0 :=
  box12133_8_gram116_run0_eq

private def box12133_8_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram116_run0 0 0 1 10 (45341255885944) false).map Grid.toRows)
private def box12133_8_gram116_left : Option (Grid 12) := box12133_8_gram116_leftRows.map Grid.ofRows
private theorem box12133_8_gram116_left_eq : splitChild? row12133Orientation.signs box12133_8_gram116_run0 0 0 1 10 (45341255885944) false = box12133_8_gram116_left := by decide +kernel

private def box12133_8_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram116_run0 0 0 1 10 (45341255885944) true).map Grid.toRows)
private def box12133_8_gram116_right : Option (Grid 12) := box12133_8_gram116_rightRows.map Grid.ofRows
private theorem box12133_8_gram116_right_eq : splitChild? row12133Orientation.signs box12133_8_gram116_run0 0 0 1 10 (45341255885944) true = box12133_8_gram116_right := by decide +kernel

private def box12133_8_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram116_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_8_gram117_run0 : Option (Grid 12) := box12133_8_gram117_run0Rows.map Grid.ofRows
private theorem box12133_8_gram117_run0_eq : (box12133_8_gram116_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_8_gram117_run0 := by decide +kernel

private theorem box12133_8_gram117_run : box12133_8_gram116_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_8_gram117_run0 :=
  box12133_8_gram117_run0_eq

private def box12133_8_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram117_run0 0 0 1 8 (139403343787288) false).map Grid.toRows)
private def box12133_8_gram117_left : Option (Grid 12) := box12133_8_gram117_leftRows.map Grid.ofRows
private theorem box12133_8_gram117_left_eq : splitChild? row12133Orientation.signs box12133_8_gram117_run0 0 0 1 8 (139403343787288) false = box12133_8_gram117_left := by decide +kernel

private def box12133_8_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram117_run0 0 0 1 8 (139403343787288) true).map Grid.toRows)
private def box12133_8_gram117_right : Option (Grid 12) := box12133_8_gram117_rightRows.map Grid.ofRows
private theorem box12133_8_gram117_right_eq : splitChild? row12133Orientation.signs box12133_8_gram117_run0 0 0 1 8 (139403343787288) true = box12133_8_gram117_right := by decide +kernel

private def box12133_8_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram117_left.bind (run row12133Orientation.signs 24 0xa052a2b1ba71b731ba21b721b3212130a210321021b772b6b243b7a1ba41a041b73132404210b198b384918443814081))).map Grid.toRows)
private def box12133_8_gram118_run0 : Option (Grid 12) := box12133_8_gram118_run0Rows.map Grid.ofRows
private theorem box12133_8_gram118_run0_eq : (box12133_8_gram117_left.bind (run row12133Orientation.signs 24 0xa052a2b1ba71b731ba21b721b3212130a210321021b772b6b243b7a1ba41a041b73132404210b198b384918443814081)) = box12133_8_gram118_run0 := by decide +kernel

private theorem box12133_8_gram118_run : box12133_8_gram117_left.bind (run row12133Orientation.signs 24 0xa052a2b1ba71b731ba21b721b3212130a210321021b772b6b243b7a1ba41a041b73132404210b198b384918443814081) = box12133_8_gram118_run0 :=
  box12133_8_gram118_run0_eq

def box12133_8_gram118 : Tree 12 := .close 24 0xa052a2b1ba71b731ba21b721b3212130a210321021b772b6b243b7a1ba41a041b73132404210b198b384918443814081
private theorem box12133_8_gram118_checked : box12133_8_gram118.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram117_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram118_run (by decide +kernel)

private def box12133_8_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram117_right.bind (run row12133Orientation.signs 3 0x421040818031))).map Grid.toRows)
private def box12133_8_gram119_run0 : Option (Grid 12) := box12133_8_gram119_run0Rows.map Grid.ofRows
private theorem box12133_8_gram119_run0_eq : (box12133_8_gram117_right.bind (run row12133Orientation.signs 3 0x421040818031)) = box12133_8_gram119_run0 := by decide +kernel

private theorem box12133_8_gram119_run : box12133_8_gram117_right.bind (run row12133Orientation.signs 3 0x421040818031) = box12133_8_gram119_run0 :=
  box12133_8_gram119_run0_eq

private def box12133_8_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram119_run0 0 0 4 8 (79914426982719) false).map Grid.toRows)
private def box12133_8_gram119_left : Option (Grid 12) := box12133_8_gram119_leftRows.map Grid.ofRows
private theorem box12133_8_gram119_left_eq : splitChild? row12133Orientation.signs box12133_8_gram119_run0 0 0 4 8 (79914426982719) false = box12133_8_gram119_left := by decide +kernel

private def box12133_8_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram119_run0 0 0 4 8 (79914426982719) true).map Grid.toRows)
private def box12133_8_gram119_right : Option (Grid 12) := box12133_8_gram119_rightRows.map Grid.ofRows
private theorem box12133_8_gram119_right_eq : splitChild? row12133Orientation.signs box12133_8_gram119_run0 0 0 4 8 (79914426982719) true = box12133_8_gram119_right := by decide +kernel

private def box12133_8_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram119_left.bind (run row12133Orientation.signs 32 0x2180214021308210321082a542a521a5a2b1ba71a8712130321054b821b772b6b7a687b4518374b1b7a1b5a1ba71b271ba51b731b5805380509872b6b1845183b243b043b7a19081ba419031b4985398b198ba84b3849384b18491844381))).map Grid.toRows)
private def box12133_8_gram120_run0 : Option (Grid 12) := box12133_8_gram120_run0Rows.map Grid.ofRows
private theorem box12133_8_gram120_run0_eq : (box12133_8_gram119_left.bind (run row12133Orientation.signs 32 0x2180214021308210321082a542a521a5a2b1ba71a8712130321054b821b772b6b7a687b4518374b1b7a1b5a1ba71b271ba51b731b5805380509872b6b1845183b243b043b7a19081ba419031b4985398b198ba84b3849384b18491844381)) = box12133_8_gram120_run0 := by decide +kernel

private def box12133_8_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram120_run0.bind (run row12133Orientation.signs 15 0x2180214021308210321082a542a521a5a2b1ba71a8712130321054b821b7))).map Grid.toRows)
private def box12133_8_gram120_run32 : Option (Grid 12) := box12133_8_gram120_run32Rows.map Grid.ofRows
private theorem box12133_8_gram120_run32_eq : (box12133_8_gram120_run0.bind (run row12133Orientation.signs 15 0x2180214021308210321082a542a521a5a2b1ba71a8712130321054b821b7)) = box12133_8_gram120_run32 := by decide +kernel

private theorem box12133_8_gram120_run : box12133_8_gram119_left.bind (run row12133Orientation.signs 47 0x2180214021308210321082a542a521a5a2b1ba71a8712130321054b821b772b6b7a687b4518374b1b7a1b5a1ba71b271ba51b731b5805380509872b6b1845183b243b043b7a19081ba419031b4985398b198ba84b3849384b18491844381) = box12133_8_gram120_run32 :=
  run_from_eq row12133Orientation.signs 32 15 0x2180214021308210321082a542a521a5a2b1ba71a8712130321054b821b772b6b7a687b4518374b1b7a1b5a1ba71b271ba51b731b5805380509872b6b1845183b243b043b7a19081ba419031b4985398b198ba84b3849384b18491844381 box12133_8_gram120_run0_eq (box12133_8_gram120_run32_eq)

def box12133_8_gram120 : Tree 12 := .close 47 0x2180214021308210321082a542a521a5a2b1ba71a8712130321054b821b772b6b7a687b4518374b1b7a1b5a1ba71b271ba51b731b5805380509872b6b1845183b243b043b7a19081ba419031b4985398b198ba84b3849384b18491844381
private theorem box12133_8_gram120_checked : box12133_8_gram120.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram119_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram120_run (by decide +kernel)

private def box12133_8_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram119_right.bind (run row12133Orientation.signs 16 0xb3212130321021b772b6b384b7a1b2a1ba71ba41b731b498b198ba8491844381))).map Grid.toRows)
private def box12133_8_gram121_run0 : Option (Grid 12) := box12133_8_gram121_run0Rows.map Grid.ofRows
private theorem box12133_8_gram121_run0_eq : (box12133_8_gram119_right.bind (run row12133Orientation.signs 16 0xb3212130321021b772b6b384b7a1b2a1ba71ba41b731b498b198ba8491844381)) = box12133_8_gram121_run0 := by decide +kernel

private theorem box12133_8_gram121_run : box12133_8_gram119_right.bind (run row12133Orientation.signs 16 0xb3212130321021b772b6b384b7a1b2a1ba71ba41b731b498b198ba8491844381) = box12133_8_gram121_run0 :=
  box12133_8_gram121_run0_eq

def box12133_8_gram121 : Tree 12 := .close 16 0xb3212130321021b772b6b384b7a1b2a1ba71ba41b731b498b198ba8491844381
private theorem box12133_8_gram121_checked : box12133_8_gram121.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram119_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram121_run (by decide +kernel)

def box12133_8_gram119 : Tree 12 := .split 3 0x421040818031 4 8 (79914426982719) box12133_8_gram120 box12133_8_gram121
private theorem box12133_8_gram119_checked : box12133_8_gram119.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram117_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram119_run box12133_8_gram119_left_eq box12133_8_gram119_right_eq box12133_8_gram120_checked box12133_8_gram121_checked

def box12133_8_gram117 : Tree 12 := .split 1 0x42a1 1 8 (139403343787288) box12133_8_gram118 box12133_8_gram119
private theorem box12133_8_gram117_checked : box12133_8_gram117.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram116_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram117_run box12133_8_gram117_left_eq box12133_8_gram117_right_eq box12133_8_gram118_checked box12133_8_gram119_checked

private def box12133_8_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram116_right.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_8_gram122_run0 : Option (Grid 12) := box12133_8_gram122_run0Rows.map Grid.ofRows
private theorem box12133_8_gram122_run0_eq : (box12133_8_gram116_right.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_8_gram122_run0 := by decide +kernel

private theorem box12133_8_gram122_run : box12133_8_gram116_right.bind (run row12133Orientation.signs 1 0x42a1) = box12133_8_gram122_run0 :=
  box12133_8_gram122_run0_eq

private def box12133_8_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram122_run0 0 0 1 8 (139403343787288) false).map Grid.toRows)
private def box12133_8_gram122_left : Option (Grid 12) := box12133_8_gram122_leftRows.map Grid.ofRows
private theorem box12133_8_gram122_left_eq : splitChild? row12133Orientation.signs box12133_8_gram122_run0 0 0 1 8 (139403343787288) false = box12133_8_gram122_left := by decide +kernel

private def box12133_8_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram122_run0 0 0 1 8 (139403343787288) true).map Grid.toRows)
private def box12133_8_gram122_right : Option (Grid 12) := box12133_8_gram122_rightRows.map Grid.ofRows
private theorem box12133_8_gram122_right_eq : splitChild? row12133Orientation.signs box12133_8_gram122_run0 0 0 1 8 (139403343787288) true = box12133_8_gram122_right := by decide +kernel

private def box12133_8_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram122_left.bind (run row12133Orientation.signs 18 0xb24332404210213060b35183a0419031b58032404210539893849184b084438140818031))).map Grid.toRows)
private def box12133_8_gram123_run0 : Option (Grid 12) := box12133_8_gram123_run0Rows.map Grid.ofRows
private theorem box12133_8_gram123_run0_eq : (box12133_8_gram122_left.bind (run row12133Orientation.signs 18 0xb24332404210213060b35183a0419031b58032404210539893849184b084438140818031)) = box12133_8_gram123_run0 := by decide +kernel

private theorem box12133_8_gram123_run : box12133_8_gram122_left.bind (run row12133Orientation.signs 18 0xb24332404210213060b35183a0419031b58032404210539893849184b084438140818031) = box12133_8_gram123_run0 :=
  box12133_8_gram123_run0_eq

private def box12133_8_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram123_run0 0 0 4 8 (79914426982719) false).map Grid.toRows)
private def box12133_8_gram123_left : Option (Grid 12) := box12133_8_gram123_leftRows.map Grid.ofRows
private theorem box12133_8_gram123_left_eq : splitChild? row12133Orientation.signs box12133_8_gram123_run0 0 0 4 8 (79914426982719) false = box12133_8_gram123_left := by decide +kernel

private def box12133_8_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram123_run0 0 0 4 8 (79914426982719) true).map Grid.toRows)
private def box12133_8_gram123_right : Option (Grid 12) := box12133_8_gram123_rightRows.map Grid.ofRows
private theorem box12133_8_gram123_right_eq : splitChild? row12133Orientation.signs box12133_8_gram123_run0 0 0 4 8 (79914426982719) true = box12133_8_gram123_right := by decide +kernel

private def box12133_8_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram123_left.bind (run row12133Orientation.signs 20 0x821082a521a5a28551a45183a2b1ba71b73154b85398b198ba85ba849384b1849184a84182402130))).map Grid.toRows)
private def box12133_8_gram124_run0 : Option (Grid 12) := box12133_8_gram124_run0Rows.map Grid.ofRows
private theorem box12133_8_gram124_run0_eq : (box12133_8_gram123_left.bind (run row12133Orientation.signs 20 0x821082a521a5a28551a45183a2b1ba71b73154b85398b198ba85ba849384b1849184a84182402130)) = box12133_8_gram124_run0 := by decide +kernel

private theorem box12133_8_gram124_run : box12133_8_gram123_left.bind (run row12133Orientation.signs 20 0x821082a521a5a28551a45183a2b1ba71b73154b85398b198ba85ba849384b1849184a84182402130) = box12133_8_gram124_run0 :=
  box12133_8_gram124_run0_eq

def box12133_8_gram124 : Tree 12 := .close 20 0x821082a521a5a28551a45183a2b1ba71b73154b85398b198ba85ba849384b1849184a84182402130
private theorem box12133_8_gram124_checked : box12133_8_gram124.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram123_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram124_run (by decide +kernel)

private def box12133_8_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram123_right.bind (run row12133Orientation.signs 22 0xb2a1ba71a251b731ba2121b05180b240a210b498b19851985098ba85ba849184b0849084b0624081a8412130))).map Grid.toRows)
private def box12133_8_gram125_run0 : Option (Grid 12) := box12133_8_gram125_run0Rows.map Grid.ofRows
private theorem box12133_8_gram125_run0_eq : (box12133_8_gram123_right.bind (run row12133Orientation.signs 22 0xb2a1ba71a251b731ba2121b05180b240a210b498b19851985098ba85ba849184b0849084b0624081a8412130)) = box12133_8_gram125_run0 := by decide +kernel

private theorem box12133_8_gram125_run : box12133_8_gram123_right.bind (run row12133Orientation.signs 22 0xb2a1ba71a251b731ba2121b05180b240a210b498b19851985098ba85ba849184b0849084b0624081a8412130) = box12133_8_gram125_run0 :=
  box12133_8_gram125_run0_eq

def box12133_8_gram125 : Tree 12 := .close 22 0xb2a1ba71a251b731ba2121b05180b240a210b498b19851985098ba85ba849184b0849084b0624081a8412130
private theorem box12133_8_gram125_checked : box12133_8_gram125.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram123_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram125_run (by decide +kernel)

def box12133_8_gram123 : Tree 12 := .split 18 0xb24332404210213060b35183a0419031b58032404210539893849184b084438140818031 4 8 (79914426982719) box12133_8_gram124 box12133_8_gram125
private theorem box12133_8_gram123_checked : box12133_8_gram123.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram122_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram123_run box12133_8_gram123_left_eq box12133_8_gram123_right_eq box12133_8_gram124_checked box12133_8_gram125_checked

private def box12133_8_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram122_right.bind (run row12133Orientation.signs 9 0x51839083b58053989384b084438140818031))).map Grid.toRows)
private def box12133_8_gram126_run0 : Option (Grid 12) := box12133_8_gram126_run0Rows.map Grid.ofRows
private theorem box12133_8_gram126_run0_eq : (box12133_8_gram122_right.bind (run row12133Orientation.signs 9 0x51839083b58053989384b084438140818031)) = box12133_8_gram126_run0 := by decide +kernel

private theorem box12133_8_gram126_run : box12133_8_gram122_right.bind (run row12133Orientation.signs 9 0x51839083b58053989384b084438140818031) = box12133_8_gram126_run0 :=
  box12133_8_gram126_run0_eq

private def box12133_8_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram126_run0 0 0 4 8 (79914426982719) false).map Grid.toRows)
private def box12133_8_gram126_left : Option (Grid 12) := box12133_8_gram126_leftRows.map Grid.ofRows
private theorem box12133_8_gram126_left_eq : splitChild? row12133Orientation.signs box12133_8_gram126_run0 0 0 4 8 (79914426982719) false = box12133_8_gram126_left := by decide +kernel

private def box12133_8_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram126_run0 0 0 4 8 (79914426982719) true).map Grid.toRows)
private def box12133_8_gram126_right : Option (Grid 12) := box12133_8_gram126_rightRows.map Grid.ofRows
private theorem box12133_8_gram126_right_eq : splitChild? row12133Orientation.signs box12133_8_gram126_run0 0 0 4 8 (79914426982719) true = box12133_8_gram126_right := by decide +kernel

private def box12133_8_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram126_left.bind (run row12133Orientation.signs 32 0xa1b2a2b1b2a1a2512130321021b772b6b7a651a4b7a1b2a1ba51a25154b851a4b5a1ba4154b8b1845183b5a1ba41b4985398b198ba85ba849384b18491844381a841))).map Grid.toRows)
private def box12133_8_gram127_run0 : Option (Grid 12) := box12133_8_gram127_run0Rows.map Grid.ofRows
private theorem box12133_8_gram127_run0_eq : (box12133_8_gram126_left.bind (run row12133Orientation.signs 32 0xa1b2a2b1b2a1a2512130321021b772b6b7a651a4b7a1b2a1ba51a25154b851a4b5a1ba4154b8b1845183b5a1ba41b4985398b198ba85ba849384b18491844381a841)) = box12133_8_gram127_run0 := by decide +kernel

private def box12133_8_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram127_run0.bind (run row12133Orientation.signs 1 0xa1b2))).map Grid.toRows)
private def box12133_8_gram127_run32 : Option (Grid 12) := box12133_8_gram127_run32Rows.map Grid.ofRows
private theorem box12133_8_gram127_run32_eq : (box12133_8_gram127_run0.bind (run row12133Orientation.signs 1 0xa1b2)) = box12133_8_gram127_run32 := by decide +kernel

private theorem box12133_8_gram127_run : box12133_8_gram126_left.bind (run row12133Orientation.signs 33 0xa1b2a2b1b2a1a2512130321021b772b6b7a651a4b7a1b2a1ba51a25154b851a4b5a1ba4154b8b1845183b5a1ba41b4985398b198ba85ba849384b18491844381a841) = box12133_8_gram127_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0xa1b2a2b1b2a1a2512130321021b772b6b7a651a4b7a1b2a1ba51a25154b851a4b5a1ba4154b8b1845183b5a1ba41b4985398b198ba85ba849384b18491844381a841 box12133_8_gram127_run0_eq (box12133_8_gram127_run32_eq)

def box12133_8_gram127 : Tree 12 := .close 33 0xa1b2a2b1b2a1a2512130321021b772b6b7a651a4b7a1b2a1ba51a25154b851a4b5a1ba4154b8b1845183b5a1ba41b4985398b198ba85ba849384b18491844381a841
private theorem box12133_8_gram127_checked : box12133_8_gram127.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram126_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram127_run (by decide +kernel)

private def box12133_8_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram126_right.bind (run row12133Orientation.signs 30 0xb152b132b23121303210b59821b772b6b3845183b243b7a1b5a1ba71b731958032404210b4985398b198ba85ba84b38493849184908443814081a841))).map Grid.toRows)
private def box12133_8_gram128_run0 : Option (Grid 12) := box12133_8_gram128_run0Rows.map Grid.ofRows
private theorem box12133_8_gram128_run0_eq : (box12133_8_gram126_right.bind (run row12133Orientation.signs 30 0xb152b132b23121303210b59821b772b6b3845183b243b7a1b5a1ba71b731958032404210b4985398b198ba85ba84b38493849184908443814081a841)) = box12133_8_gram128_run0 := by decide +kernel

private theorem box12133_8_gram128_run : box12133_8_gram126_right.bind (run row12133Orientation.signs 30 0xb152b132b23121303210b59821b772b6b3845183b243b7a1b5a1ba71b731958032404210b4985398b198ba85ba84b38493849184908443814081a841) = box12133_8_gram128_run0 :=
  box12133_8_gram128_run0_eq

def box12133_8_gram128 : Tree 12 := .close 30 0xb152b132b23121303210b59821b772b6b3845183b243b7a1b5a1ba71b731958032404210b4985398b198ba85ba84b38493849184908443814081a841
private theorem box12133_8_gram128_checked : box12133_8_gram128.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram126_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram128_run (by decide +kernel)

def box12133_8_gram126 : Tree 12 := .split 9 0x51839083b58053989384b084438140818031 4 8 (79914426982719) box12133_8_gram127 box12133_8_gram128
private theorem box12133_8_gram126_checked : box12133_8_gram126.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram122_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram126_run box12133_8_gram126_left_eq box12133_8_gram126_right_eq box12133_8_gram127_checked box12133_8_gram128_checked

def box12133_8_gram122 : Tree 12 := .split 1 0x42a1 1 8 (139403343787288) box12133_8_gram123 box12133_8_gram126
private theorem box12133_8_gram122_checked : box12133_8_gram122.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram116_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram122_run box12133_8_gram122_left_eq box12133_8_gram122_right_eq box12133_8_gram123_checked box12133_8_gram126_checked

def box12133_8_gram116 : Tree 12 := .split 2 0xba84b498 1 10 (45341255885944) box12133_8_gram117 box12133_8_gram122
theorem box12133_8_gram116_checked : box12133_8_gram116.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram80_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram116_run box12133_8_gram116_left_eq box12133_8_gram116_right_eq box12133_8_gram117_checked box12133_8_gram122_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

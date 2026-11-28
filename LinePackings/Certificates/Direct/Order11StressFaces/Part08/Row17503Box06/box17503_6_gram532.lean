module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_6_gram532_run : box17503_6_gram531_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram531_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram531_left

private def box17503_6_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram531_left 0 0 8 10 (-120908491555489) false).map Grid.toRows)
private def box17503_6_gram532_left : Option (Grid 11) := box17503_6_gram532_leftRows.map Grid.ofRows
private theorem box17503_6_gram532_left_eq : splitChild? row17503Orientation.signs box17503_6_gram531_left 0 0 8 10 (-120908491555489) false = box17503_6_gram532_left := by decide +kernel

private def box17503_6_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram531_left 0 0 8 10 (-120908491555489) true).map Grid.toRows)
private def box17503_6_gram532_right : Option (Grid 11) := box17503_6_gram532_rightRows.map Grid.ofRows
private theorem box17503_6_gram532_right_eq : splitChild? row17503Orientation.signs box17503_6_gram531_left 0 0 8 10 (-120908491555489) true = box17503_6_gram532_right := by decide +kernel

private def box17503_6_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram532_left.bind (run row17503Orientation.signs 3 0x82a5a28584a1))).map Grid.toRows)
private def box17503_6_gram533_run0 : Option (Grid 11) := box17503_6_gram533_run0Rows.map Grid.ofRows
private theorem box17503_6_gram533_run0_eq : (box17503_6_gram532_left.bind (run row17503Orientation.signs 3 0x82a5a28584a1)) = box17503_6_gram533_run0 := by decide +kernel

private theorem box17503_6_gram533_run : box17503_6_gram532_left.bind (run row17503Orientation.signs 3 0x82a5a28584a1) = box17503_6_gram533_run0 :=
  box17503_6_gram533_run0_eq

private def box17503_6_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram533_run0 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram533_left : Option (Grid 11) := box17503_6_gram533_leftRows.map Grid.ofRows
private theorem box17503_6_gram533_left_eq : splitChild? row17503Orientation.signs box17503_6_gram533_run0 0 0 1 8 (123295766157314) false = box17503_6_gram533_left := by decide +kernel

private def box17503_6_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram533_run0 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram533_right : Option (Grid 11) := box17503_6_gram533_rightRows.map Grid.ofRows
private theorem box17503_6_gram533_right_eq : splitChild? row17503Orientation.signs box17503_6_gram533_run0 0 0 1 8 (123295766157314) true = box17503_6_gram533_right := by decide +kernel

private def box17503_6_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram533_left.bind (run row17503Orientation.signs 3 0xa04140818031))).map Grid.toRows)
private def box17503_6_gram534_run0 : Option (Grid 11) := box17503_6_gram534_run0Rows.map Grid.ofRows
private theorem box17503_6_gram534_run0_eq : (box17503_6_gram533_left.bind (run row17503Orientation.signs 3 0xa04140818031)) = box17503_6_gram534_run0 := by decide +kernel

private theorem box17503_6_gram534_run : box17503_6_gram533_left.bind (run row17503Orientation.signs 3 0xa04140818031) = box17503_6_gram534_run0 :=
  box17503_6_gram534_run0_eq

private def box17503_6_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram534_run0 0 0 1 10 (108188775249349) false).map Grid.toRows)
private def box17503_6_gram534_left : Option (Grid 11) := box17503_6_gram534_leftRows.map Grid.ofRows
private theorem box17503_6_gram534_left_eq : splitChild? row17503Orientation.signs box17503_6_gram534_run0 0 0 1 10 (108188775249349) false = box17503_6_gram534_left := by decide +kernel

private def box17503_6_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram534_run0 0 0 1 10 (108188775249349) true).map Grid.toRows)
private def box17503_6_gram534_right : Option (Grid 11) := box17503_6_gram534_rightRows.map Grid.ofRows
private theorem box17503_6_gram534_right_eq : splitChild? row17503Orientation.signs box17503_6_gram534_run0 0 0 1 10 (108188775249349) true = box17503_6_gram534_right := by decide +kernel

private def box17503_6_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram534_left.bind (run row17503Orientation.signs 8 0x90418731718387a1408187a384a1a381a081a371))).map Grid.toRows)
private def box17503_6_gram535_run0 : Option (Grid 11) := box17503_6_gram535_run0Rows.map Grid.ofRows
private theorem box17503_6_gram535_run0_eq : (box17503_6_gram534_left.bind (run row17503Orientation.signs 8 0x90418731718387a1408187a384a1a381a081a371)) = box17503_6_gram535_run0 := by decide +kernel

private def box17503_6_gram535_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram535_run0.bind (run row17503Orientation.signs 2 0x90418731))).map Grid.toRows)
private def box17503_6_gram535_run8 : Option (Grid 11) := box17503_6_gram535_run8Rows.map Grid.ofRows
private theorem box17503_6_gram535_run8_eq : (box17503_6_gram535_run0.bind (run row17503Orientation.signs 2 0x90418731)) = box17503_6_gram535_run8 := by decide +kernel

private theorem box17503_6_gram535_run : box17503_6_gram534_left.bind (run row17503Orientation.signs 10 0x90418731718387a1408187a384a1a381a081a371) = box17503_6_gram535_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x90418731718387a1408187a384a1a381a081a371 box17503_6_gram535_run0_eq (box17503_6_gram535_run8_eq)

private def box17503_6_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram535_run8 0 0 8 10 (-133628207861628) false).map Grid.toRows)
private def box17503_6_gram535_left : Option (Grid 11) := box17503_6_gram535_leftRows.map Grid.ofRows
private theorem box17503_6_gram535_left_eq : splitChild? row17503Orientation.signs box17503_6_gram535_run8 0 0 8 10 (-133628207861628) false = box17503_6_gram535_left := by decide +kernel

private def box17503_6_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram535_run8 0 0 8 10 (-133628207861628) true).map Grid.toRows)
private def box17503_6_gram535_right : Option (Grid 11) := box17503_6_gram535_rightRows.map Grid.ofRows
private theorem box17503_6_gram535_right_eq : splitChild? row17503Orientation.signs box17503_6_gram535_run8 0 0 8 10 (-133628207861628) true = box17503_6_gram535_right := by decide +kernel

private def box17503_6_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram535_left.bind (run row17503Orientation.signs 8 0xa28772969276a28592a182a197817281a251a980218051a882a59184a08184a0))).map Grid.toRows)
private def box17503_6_gram536_run0 : Option (Grid 11) := box17503_6_gram536_run0Rows.map Grid.ofRows
private theorem box17503_6_gram536_run0_eq : (box17503_6_gram535_left.bind (run row17503Orientation.signs 8 0xa28772969276a28592a182a197817281a251a980218051a882a59184a08184a0)) = box17503_6_gram536_run0 := by decide +kernel

private def box17503_6_gram536_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram536_run0.bind (run row17503Orientation.signs 8 0xa28772969276a28592a182a197817281))).map Grid.toRows)
private def box17503_6_gram536_run8 : Option (Grid 11) := box17503_6_gram536_run8Rows.map Grid.ofRows
private theorem box17503_6_gram536_run8_eq : (box17503_6_gram536_run0.bind (run row17503Orientation.signs 8 0xa28772969276a28592a182a197817281)) = box17503_6_gram536_run8 := by decide +kernel

private theorem box17503_6_gram536_run : box17503_6_gram535_left.bind (run row17503Orientation.signs 16 0xa28772969276a28592a182a197817281a251a980218051a882a59184a08184a0) = box17503_6_gram536_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa28772969276a28592a182a197817281a251a980218051a882a59184a08184a0 box17503_6_gram536_run0_eq (box17503_6_gram536_run8_eq)

def box17503_6_gram536 : Tree 11 := .close 16 0xa28772969276a28592a182a197817281a251a980218051a882a59184a08184a0
private theorem box17503_6_gram536_checked : box17503_6_gram536.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram535_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram536_run (by decide +kernel)

private def box17503_6_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram535_right.bind (run row17503Orientation.signs 8 0x312021a99276a285918482a1a9819781a251725184a075a851a89184718387a184a1a081408184a0))).map Grid.toRows)
private def box17503_6_gram537_run0 : Option (Grid 11) := box17503_6_gram537_run0Rows.map Grid.ofRows
private theorem box17503_6_gram537_run0_eq : (box17503_6_gram535_right.bind (run row17503Orientation.signs 8 0x312021a99276a285918482a1a9819781a251725184a075a851a89184718387a184a1a081408184a0)) = box17503_6_gram537_run0 := by decide +kernel

private def box17503_6_gram537_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram537_run0.bind (run row17503Orientation.signs 8 0x312021a99276a285918482a1a9819781a251725184a075a8))).map Grid.toRows)
private def box17503_6_gram537_run8 : Option (Grid 11) := box17503_6_gram537_run8Rows.map Grid.ofRows
private theorem box17503_6_gram537_run8_eq : (box17503_6_gram537_run0.bind (run row17503Orientation.signs 8 0x312021a99276a285918482a1a9819781a251725184a075a8)) = box17503_6_gram537_run8 := by decide +kernel

private def box17503_6_gram537_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram537_run8.bind (run row17503Orientation.signs 4 0x312021a99276a285))).map Grid.toRows)
private def box17503_6_gram537_run16 : Option (Grid 11) := box17503_6_gram537_run16Rows.map Grid.ofRows
private theorem box17503_6_gram537_run16_eq : (box17503_6_gram537_run8.bind (run row17503Orientation.signs 4 0x312021a99276a285)) = box17503_6_gram537_run16 := by decide +kernel

private theorem box17503_6_gram537_run : box17503_6_gram535_right.bind (run row17503Orientation.signs 20 0x312021a99276a285918482a1a9819781a251725184a075a851a89184718387a184a1a081408184a0) = box17503_6_gram537_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x312021a99276a285918482a1a9819781a251725184a075a851a89184718387a184a1a081408184a0 box17503_6_gram537_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x312021a99276a285918482a1a9819781a251725184a075a8 box17503_6_gram537_run8_eq (box17503_6_gram537_run16_eq))

def box17503_6_gram537 : Tree 11 := .close 20 0x312021a99276a285918482a1a9819781a251725184a075a851a89184718387a184a1a081408184a0
private theorem box17503_6_gram537_checked : box17503_6_gram537.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram535_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram537_run (by decide +kernel)

def box17503_6_gram535 : Tree 11 := .split 10 0x90418731718387a1408187a384a1a381a081a371 8 10 (-133628207861628) box17503_6_gram536 box17503_6_gram537
private theorem box17503_6_gram535_checked : box17503_6_gram535.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram534_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram535_run box17503_6_gram535_left_eq box17503_6_gram535_right_eq box17503_6_gram536_checked box17503_6_gram537_checked

private def box17503_6_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram534_right.bind (run row17503Orientation.signs 6 0x9041408191a451a484a1a081))).map Grid.toRows)
private def box17503_6_gram538_run0 : Option (Grid 11) := box17503_6_gram538_run0Rows.map Grid.ofRows
private theorem box17503_6_gram538_run0_eq : (box17503_6_gram534_right.bind (run row17503Orientation.signs 6 0x9041408191a451a484a1a081)) = box17503_6_gram538_run0 := by decide +kernel

private theorem box17503_6_gram538_run : box17503_6_gram534_right.bind (run row17503Orientation.signs 6 0x9041408191a451a484a1a081) = box17503_6_gram538_run0 :=
  box17503_6_gram538_run0_eq

private def box17503_6_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram538_run0 0 0 8 10 (-133628207861628) false).map Grid.toRows)
private def box17503_6_gram538_left : Option (Grid 11) := box17503_6_gram538_leftRows.map Grid.ofRows
private theorem box17503_6_gram538_left_eq : splitChild? row17503Orientation.signs box17503_6_gram538_run0 0 0 8 10 (-133628207861628) false = box17503_6_gram538_left := by decide +kernel

private def box17503_6_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram538_run0 0 0 8 10 (-133628207861628) true).map Grid.toRows)
private def box17503_6_gram538_right : Option (Grid 11) := box17503_6_gram538_rightRows.map Grid.ofRows
private theorem box17503_6_gram538_right_eq : splitChild? row17503Orientation.signs box17503_6_gram538_run0 0 0 8 10 (-133628207861628) true = box17503_6_gram538_right := by decide +kernel

private def box17503_6_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram538_left.bind (run row17503Orientation.signs 8 0x4296927672a5a28597a1928182a0a98064804280605275a192a142a190a1a25142a0a980218075a851a850a882a5a28571a4918474a17481a08184a0))).map Grid.toRows)
private def box17503_6_gram539_run0 : Option (Grid 11) := box17503_6_gram539_run0Rows.map Grid.ofRows
private theorem box17503_6_gram539_run0_eq : (box17503_6_gram538_left.bind (run row17503Orientation.signs 8 0x4296927672a5a28597a1928182a0a98064804280605275a192a142a190a1a25142a0a980218075a851a850a882a5a28571a4918474a17481a08184a0)) = box17503_6_gram539_run0 := by decide +kernel

private def box17503_6_gram539_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram539_run0.bind (run row17503Orientation.signs 8 0x4296927672a5a28597a1928182a0a98064804280605275a192a142a190a1a25142a0a980218075a851a850a8))).map Grid.toRows)
private def box17503_6_gram539_run8 : Option (Grid 11) := box17503_6_gram539_run8Rows.map Grid.ofRows
private theorem box17503_6_gram539_run8_eq : (box17503_6_gram539_run0.bind (run row17503Orientation.signs 8 0x4296927672a5a28597a1928182a0a98064804280605275a192a142a190a1a25142a0a980218075a851a850a8)) = box17503_6_gram539_run8 := by decide +kernel

private def box17503_6_gram539_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram539_run8.bind (run row17503Orientation.signs 8 0x4296927672a5a28597a1928182a0a98064804280605275a192a142a1))).map Grid.toRows)
private def box17503_6_gram539_run16 : Option (Grid 11) := box17503_6_gram539_run16Rows.map Grid.ofRows
private theorem box17503_6_gram539_run16_eq : (box17503_6_gram539_run8.bind (run row17503Orientation.signs 8 0x4296927672a5a28597a1928182a0a98064804280605275a192a142a1)) = box17503_6_gram539_run16 := by decide +kernel

private def box17503_6_gram539_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram539_run16.bind (run row17503Orientation.signs 6 0x4296927672a5a28597a19281))).map Grid.toRows)
private def box17503_6_gram539_run24 : Option (Grid 11) := box17503_6_gram539_run24Rows.map Grid.ofRows
private theorem box17503_6_gram539_run24_eq : (box17503_6_gram539_run16.bind (run row17503Orientation.signs 6 0x4296927672a5a28597a19281)) = box17503_6_gram539_run24 := by decide +kernel

private theorem box17503_6_gram539_run : box17503_6_gram538_left.bind (run row17503Orientation.signs 30 0x4296927672a5a28597a1928182a0a98064804280605275a192a142a190a1a25142a0a980218075a851a850a882a5a28571a4918474a17481a08184a0) = box17503_6_gram539_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x4296927672a5a28597a1928182a0a98064804280605275a192a142a190a1a25142a0a980218075a851a850a882a5a28571a4918474a17481a08184a0 box17503_6_gram539_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x4296927672a5a28597a1928182a0a98064804280605275a192a142a190a1a25142a0a980218075a851a850a8 box17503_6_gram539_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x4296927672a5a28597a1928182a0a98064804280605275a192a142a1 box17503_6_gram539_run16_eq (box17503_6_gram539_run24_eq)))

def box17503_6_gram539 : Tree 11 := .close 30 0x4296927672a5a28597a1928182a0a98064804280605275a192a142a190a1a25142a0a980218075a851a850a882a5a28571a4918474a17481a08184a0
private theorem box17503_6_gram539_checked : box17503_6_gram539.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram538_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram539_run (by decide +kernel)

private def box17503_6_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram538_right.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285918475a1a9819781873184a082a0918487a14081a25184a0215075a851a850a887a3a381a081408184a0))).map Grid.toRows)
private def box17503_6_gram540_run0 : Option (Grid 11) := box17503_6_gram540_run0Rows.map Grid.ofRows
private theorem box17503_6_gram540_run0_eq : (box17503_6_gram538_right.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285918475a1a9819781873184a082a0918487a14081a25184a0215075a851a850a887a3a381a081408184a0)) = box17503_6_gram540_run0 := by decide +kernel

private def box17503_6_gram540_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram540_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285918475a1a9819781873184a082a0918487a14081a25184a02150))).map Grid.toRows)
private def box17503_6_gram540_run8 : Option (Grid 11) := box17503_6_gram540_run8Rows.map Grid.ofRows
private theorem box17503_6_gram540_run8_eq : (box17503_6_gram540_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285918475a1a9819781873184a082a0918487a14081a25184a02150)) = box17503_6_gram540_run8 := by decide +kernel

private def box17503_6_gram540_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram540_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285918475a1a98197818731))).map Grid.toRows)
private def box17503_6_gram540_run16 : Option (Grid 11) := box17503_6_gram540_run16Rows.map Grid.ofRows
private theorem box17503_6_gram540_run16_eq : (box17503_6_gram540_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285918475a1a98197818731)) = box17503_6_gram540_run16 := by decide +kernel

private def box17503_6_gram540_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram540_run16.bind (run row17503Orientation.signs 2 0xa21021a9))).map Grid.toRows)
private def box17503_6_gram540_run24 : Option (Grid 11) := box17503_6_gram540_run24Rows.map Grid.ofRows
private theorem box17503_6_gram540_run24_eq : (box17503_6_gram540_run16.bind (run row17503Orientation.signs 2 0xa21021a9)) = box17503_6_gram540_run24 := by decide +kernel

private theorem box17503_6_gram540_run : box17503_6_gram538_right.bind (run row17503Orientation.signs 26 0xa21021a99276a2857285918475a1a9819781873184a082a0918487a14081a25184a0215075a851a850a887a3a381a081408184a0) = box17503_6_gram540_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa21021a99276a2857285918475a1a9819781873184a082a0918487a14081a25184a0215075a851a850a887a3a381a081408184a0 box17503_6_gram540_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa21021a99276a2857285918475a1a9819781873184a082a0918487a14081a25184a02150 box17503_6_gram540_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa21021a99276a2857285918475a1a98197818731 box17503_6_gram540_run16_eq (box17503_6_gram540_run24_eq)))

def box17503_6_gram540 : Tree 11 := .close 26 0xa21021a99276a2857285918475a1a9819781873184a082a0918487a14081a25184a0215075a851a850a887a3a381a081408184a0
private theorem box17503_6_gram540_checked : box17503_6_gram540.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram538_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram540_run (by decide +kernel)

def box17503_6_gram538 : Tree 11 := .split 6 0x9041408191a451a484a1a081 8 10 (-133628207861628) box17503_6_gram539 box17503_6_gram540
private theorem box17503_6_gram538_checked : box17503_6_gram538.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram534_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram538_run box17503_6_gram538_left_eq box17503_6_gram538_right_eq box17503_6_gram539_checked box17503_6_gram540_checked

def box17503_6_gram534 : Tree 11 := .split 3 0xa04140818031 1 10 (108188775249349) box17503_6_gram535 box17503_6_gram538
private theorem box17503_6_gram534_checked : box17503_6_gram534.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram533_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram534_run box17503_6_gram534_left_eq box17503_6_gram534_right_eq box17503_6_gram535_checked box17503_6_gram538_checked

private def box17503_6_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram533_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_6_gram541_run0 : Option (Grid 11) := box17503_6_gram541_run0Rows.map Grid.ofRows
private theorem box17503_6_gram541_run0_eq : (box17503_6_gram533_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_6_gram541_run0 := by decide +kernel

private theorem box17503_6_gram541_run : box17503_6_gram533_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_6_gram541_run0 :=
  box17503_6_gram541_run0_eq

private def box17503_6_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram541_run0 0 0 1 10 (108188775249349) false).map Grid.toRows)
private def box17503_6_gram541_left : Option (Grid 11) := box17503_6_gram541_leftRows.map Grid.ofRows
private theorem box17503_6_gram541_left_eq : splitChild? row17503Orientation.signs box17503_6_gram541_run0 0 0 1 10 (108188775249349) false = box17503_6_gram541_left := by decide +kernel

private def box17503_6_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram541_run0 0 0 1 10 (108188775249349) true).map Grid.toRows)
private def box17503_6_gram541_right : Option (Grid 11) := box17503_6_gram541_rightRows.map Grid.ofRows
private theorem box17503_6_gram541_right_eq : splitChild? row17503Orientation.signs box17503_6_gram541_run0 0 0 1 10 (108188775249349) true = box17503_6_gram541_right := by decide +kernel

private def box17503_6_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram541_left.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_6_gram542_run0 : Option (Grid 11) := box17503_6_gram542_run0Rows.map Grid.ofRows
private theorem box17503_6_gram542_run0_eq : (box17503_6_gram541_left.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_6_gram542_run0 := by decide +kernel

private theorem box17503_6_gram542_run : box17503_6_gram541_left.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_6_gram542_run0 :=
  box17503_6_gram542_run0_eq

private def box17503_6_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram542_run0 0 0 8 10 (-133628207861628) false).map Grid.toRows)
private def box17503_6_gram542_left : Option (Grid 11) := box17503_6_gram542_leftRows.map Grid.ofRows
private theorem box17503_6_gram542_left_eq : splitChild? row17503Orientation.signs box17503_6_gram542_run0 0 0 8 10 (-133628207861628) false = box17503_6_gram542_left := by decide +kernel

private def box17503_6_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram542_run0 0 0 8 10 (-133628207861628) true).map Grid.toRows)
private def box17503_6_gram542_right : Option (Grid 11) := box17503_6_gram542_rightRows.map Grid.ofRows
private theorem box17503_6_gram542_right_eq : splitChild? row17503Orientation.signs box17503_6_gram542_run0 0 0 8 10 (-133628207861628) true = box17503_6_gram542_right := by decide +kernel

private def box17503_6_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram542_left.bind (run row17503Orientation.signs 5 0x9083938191a882a5a285))).map Grid.toRows)
private def box17503_6_gram543_run0 : Option (Grid 11) := box17503_6_gram543_run0Rows.map Grid.ofRows
private theorem box17503_6_gram543_run0_eq : (box17503_6_gram542_left.bind (run row17503Orientation.signs 5 0x9083938191a882a5a285)) = box17503_6_gram543_run0 := by decide +kernel

private theorem box17503_6_gram543_run : box17503_6_gram542_left.bind (run row17503Orientation.signs 5 0x9083938191a882a5a285) = box17503_6_gram543_run0 :=
  box17503_6_gram543_run0_eq

private def box17503_6_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram543_run0 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram543_left : Option (Grid 11) := box17503_6_gram543_leftRows.map Grid.ofRows
private theorem box17503_6_gram543_left_eq : splitChild? row17503Orientation.signs box17503_6_gram543_run0 0 0 1 8 (135617603363148) false = box17503_6_gram543_left := by decide +kernel

private def box17503_6_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram543_run0 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram543_right : Option (Grid 11) := box17503_6_gram543_rightRows.map Grid.ofRows
private theorem box17503_6_gram543_right_eq : splitChild? row17503Orientation.signs box17503_6_gram543_run0 0 0 1 8 (135617603363148) true = box17503_6_gram543_right := by decide +kernel

private def box17503_6_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram543_left.bind (run row17503Orientation.signs 8 0x927672a5a28597a175a192a1a25182a0a9802180215051a850a8918484a190a1a981a0818031))).map Grid.toRows)
private def box17503_6_gram544_run0 : Option (Grid 11) := box17503_6_gram544_run0Rows.map Grid.ofRows
private theorem box17503_6_gram544_run0_eq : (box17503_6_gram543_left.bind (run row17503Orientation.signs 8 0x927672a5a28597a175a192a1a25182a0a9802180215051a850a8918484a190a1a981a0818031)) = box17503_6_gram544_run0 := by decide +kernel

private def box17503_6_gram544_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram544_run0.bind (run row17503Orientation.signs 8 0x927672a5a28597a175a192a1a25182a0a98021802150))).map Grid.toRows)
private def box17503_6_gram544_run8 : Option (Grid 11) := box17503_6_gram544_run8Rows.map Grid.ofRows
private theorem box17503_6_gram544_run8_eq : (box17503_6_gram544_run0.bind (run row17503Orientation.signs 8 0x927672a5a28597a175a192a1a25182a0a98021802150)) = box17503_6_gram544_run8 := by decide +kernel

private def box17503_6_gram544_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram544_run8.bind (run row17503Orientation.signs 3 0x927672a5a285))).map Grid.toRows)
private def box17503_6_gram544_run16 : Option (Grid 11) := box17503_6_gram544_run16Rows.map Grid.ofRows
private theorem box17503_6_gram544_run16_eq : (box17503_6_gram544_run8.bind (run row17503Orientation.signs 3 0x927672a5a285)) = box17503_6_gram544_run16 := by decide +kernel

private theorem box17503_6_gram544_run : box17503_6_gram543_left.bind (run row17503Orientation.signs 19 0x927672a5a28597a175a192a1a25182a0a9802180215051a850a8918484a190a1a981a0818031) = box17503_6_gram544_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x927672a5a28597a175a192a1a25182a0a9802180215051a850a8918484a190a1a981a0818031 box17503_6_gram544_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x927672a5a28597a175a192a1a25182a0a98021802150 box17503_6_gram544_run8_eq (box17503_6_gram544_run16_eq))

def box17503_6_gram544 : Tree 11 := .close 19 0x927672a5a28597a175a192a1a25182a0a9802180215051a850a8918484a190a1a981a0818031
private theorem box17503_6_gram544_checked : box17503_6_gram544.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram543_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram544_run (by decide +kernel)

private def box17503_6_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram543_right.bind (run row17503Orientation.signs 8 0x2176619491a272a1a980648021306120321032a8a285605282a021a050a884a190a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_6_gram545_run0 : Option (Grid 11) := box17503_6_gram545_run0Rows.map Grid.ofRows
private theorem box17503_6_gram545_run0_eq : (box17503_6_gram543_right.bind (run row17503Orientation.signs 8 0x2176619491a272a1a980648021306120321032a8a285605282a021a050a884a190a140a1a981a381a0818031)) = box17503_6_gram545_run0 := by decide +kernel

private def box17503_6_gram545_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram545_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a1a980648021306120321032a8a285605282a021a0))).map Grid.toRows)
private def box17503_6_gram545_run8 : Option (Grid 11) := box17503_6_gram545_run8Rows.map Grid.ofRows
private theorem box17503_6_gram545_run8_eq : (box17503_6_gram545_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a1a980648021306120321032a8a285605282a021a0)) = box17503_6_gram545_run8 := by decide +kernel

private def box17503_6_gram545_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram545_run8.bind (run row17503Orientation.signs 6 0x2176619491a272a1a9806480))).map Grid.toRows)
private def box17503_6_gram545_run16 : Option (Grid 11) := box17503_6_gram545_run16Rows.map Grid.ofRows
private theorem box17503_6_gram545_run16_eq : (box17503_6_gram545_run8.bind (run row17503Orientation.signs 6 0x2176619491a272a1a9806480)) = box17503_6_gram545_run16 := by decide +kernel

private theorem box17503_6_gram545_run : box17503_6_gram543_right.bind (run row17503Orientation.signs 22 0x2176619491a272a1a980648021306120321032a8a285605282a021a050a884a190a140a1a981a381a0818031) = box17503_6_gram545_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x2176619491a272a1a980648021306120321032a8a285605282a021a050a884a190a140a1a981a381a0818031 box17503_6_gram545_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x2176619491a272a1a980648021306120321032a8a285605282a021a0 box17503_6_gram545_run8_eq (box17503_6_gram545_run16_eq))

def box17503_6_gram545 : Tree 11 := .close 22 0x2176619491a272a1a980648021306120321032a8a285605282a021a050a884a190a140a1a981a381a0818031
private theorem box17503_6_gram545_checked : box17503_6_gram545.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram543_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram545_run (by decide +kernel)

def box17503_6_gram543 : Tree 11 := .split 5 0x9083938191a882a5a285 1 8 (135617603363148) box17503_6_gram544 box17503_6_gram545
private theorem box17503_6_gram543_checked : box17503_6_gram543.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram542_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram543_run box17503_6_gram543_left_eq box17503_6_gram543_right_eq box17503_6_gram544_checked box17503_6_gram545_checked

private def box17503_6_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram542_right.bind (run row17503Orientation.signs 8 0xa14221a042989276a28597a4a08274a192a172a182a042a02180213032a8a28582a071a4745375a154a1a25151a843814081a980512075a853a891a850a884a1a381a081))).map Grid.toRows)
private def box17503_6_gram546_run0 : Option (Grid 11) := box17503_6_gram546_run0Rows.map Grid.ofRows
private theorem box17503_6_gram546_run0_eq : (box17503_6_gram542_right.bind (run row17503Orientation.signs 8 0xa14221a042989276a28597a4a08274a192a172a182a042a02180213032a8a28582a071a4745375a154a1a25151a843814081a980512075a853a891a850a884a1a381a081)) = box17503_6_gram546_run0 := by decide +kernel

private def box17503_6_gram546_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram546_run0.bind (run row17503Orientation.signs 8 0xa14221a042989276a28597a4a08274a192a172a182a042a02180213032a8a28582a071a4745375a154a1a25151a843814081a980))).map Grid.toRows)
private def box17503_6_gram546_run8 : Option (Grid 11) := box17503_6_gram546_run8Rows.map Grid.ofRows
private theorem box17503_6_gram546_run8_eq : (box17503_6_gram546_run0.bind (run row17503Orientation.signs 8 0xa14221a042989276a28597a4a08274a192a172a182a042a02180213032a8a28582a071a4745375a154a1a25151a843814081a980)) = box17503_6_gram546_run8 := by decide +kernel

private def box17503_6_gram546_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram546_run8.bind (run row17503Orientation.signs 8 0xa14221a042989276a28597a4a08274a192a172a182a042a02180213032a8a28582a071a4))).map Grid.toRows)
private def box17503_6_gram546_run16 : Option (Grid 11) := box17503_6_gram546_run16Rows.map Grid.ofRows
private theorem box17503_6_gram546_run16_eq : (box17503_6_gram546_run8.bind (run row17503Orientation.signs 8 0xa14221a042989276a28597a4a08274a192a172a182a042a02180213032a8a28582a071a4)) = box17503_6_gram546_run16 := by decide +kernel

private def box17503_6_gram546_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram546_run16.bind (run row17503Orientation.signs 8 0xa14221a042989276a28597a4a08274a192a172a1))).map Grid.toRows)
private def box17503_6_gram546_run24 : Option (Grid 11) := box17503_6_gram546_run24Rows.map Grid.ofRows
private theorem box17503_6_gram546_run24_eq : (box17503_6_gram546_run16.bind (run row17503Orientation.signs 8 0xa14221a042989276a28597a4a08274a192a172a1)) = box17503_6_gram546_run24 := by decide +kernel

private def box17503_6_gram546_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram546_run24.bind (run row17503Orientation.signs 2 0xa14221a0))).map Grid.toRows)
private def box17503_6_gram546_run32 : Option (Grid 11) := box17503_6_gram546_run32Rows.map Grid.ofRows
private theorem box17503_6_gram546_run32_eq : (box17503_6_gram546_run24.bind (run row17503Orientation.signs 2 0xa14221a0)) = box17503_6_gram546_run32 := by decide +kernel

private theorem box17503_6_gram546_run : box17503_6_gram542_right.bind (run row17503Orientation.signs 34 0xa14221a042989276a28597a4a08274a192a172a182a042a02180213032a8a28582a071a4745375a154a1a25151a843814081a980512075a853a891a850a884a1a381a081) = box17503_6_gram546_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa14221a042989276a28597a4a08274a192a172a182a042a02180213032a8a28582a071a4745375a154a1a25151a843814081a980512075a853a891a850a884a1a381a081 box17503_6_gram546_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa14221a042989276a28597a4a08274a192a172a182a042a02180213032a8a28582a071a4745375a154a1a25151a843814081a980 box17503_6_gram546_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa14221a042989276a28597a4a08274a192a172a182a042a02180213032a8a28582a071a4 box17503_6_gram546_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa14221a042989276a28597a4a08274a192a172a1 box17503_6_gram546_run24_eq (box17503_6_gram546_run32_eq))))

def box17503_6_gram546 : Tree 11 := .close 34 0xa14221a042989276a28597a4a08274a192a172a182a042a02180213032a8a28582a071a4745375a154a1a25151a843814081a980512075a853a891a850a884a1a381a081
private theorem box17503_6_gram546_checked : box17503_6_gram546.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram542_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram546_run (by decide +kernel)

def box17503_6_gram542 : Tree 11 := .split 2 0xa031a381 8 10 (-133628207861628) box17503_6_gram543 box17503_6_gram546
private theorem box17503_6_gram542_checked : box17503_6_gram542.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram541_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram542_run box17503_6_gram542_left_eq box17503_6_gram542_right_eq box17503_6_gram543_checked box17503_6_gram546_checked

private def box17503_6_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram541_right.bind (run row17503Orientation.signs 4 0xa981938191a451a4))).map Grid.toRows)
private def box17503_6_gram547_run0 : Option (Grid 11) := box17503_6_gram547_run0Rows.map Grid.ofRows
private theorem box17503_6_gram547_run0_eq : (box17503_6_gram541_right.bind (run row17503Orientation.signs 4 0xa981938191a451a4)) = box17503_6_gram547_run0 := by decide +kernel

private theorem box17503_6_gram547_run : box17503_6_gram541_right.bind (run row17503Orientation.signs 4 0xa981938191a451a4) = box17503_6_gram547_run0 :=
  box17503_6_gram547_run0_eq

private def box17503_6_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram547_run0 0 0 8 10 (-133628207861628) false).map Grid.toRows)
private def box17503_6_gram547_left : Option (Grid 11) := box17503_6_gram547_leftRows.map Grid.ofRows
private theorem box17503_6_gram547_left_eq : splitChild? row17503Orientation.signs box17503_6_gram547_run0 0 0 8 10 (-133628207861628) false = box17503_6_gram547_left := by decide +kernel

private def box17503_6_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram547_run0 0 0 8 10 (-133628207861628) true).map Grid.toRows)
private def box17503_6_gram547_right : Option (Grid 11) := box17503_6_gram547_rightRows.map Grid.ofRows
private theorem box17503_6_gram547_right_eq : splitChild? row17503Orientation.signs box17503_6_gram547_run0 0 0 8 10 (-133628207861628) true = box17503_6_gram547_right := by decide +kernel

private def box17503_6_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram547_left.bind (run row17503Orientation.signs 8 0x504354a14381408153a891a851a882a584a1))).map Grid.toRows)
private def box17503_6_gram548_run0 : Option (Grid 11) := box17503_6_gram548_run0Rows.map Grid.ofRows
private theorem box17503_6_gram548_run0_eq : (box17503_6_gram547_left.bind (run row17503Orientation.signs 8 0x504354a14381408153a891a851a882a584a1)) = box17503_6_gram548_run0 := by decide +kernel

private def box17503_6_gram548_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram548_run0.bind (run row17503Orientation.signs 1 0x5043))).map Grid.toRows)
private def box17503_6_gram548_run8 : Option (Grid 11) := box17503_6_gram548_run8Rows.map Grid.ofRows
private theorem box17503_6_gram548_run8_eq : (box17503_6_gram548_run0.bind (run row17503Orientation.signs 1 0x5043)) = box17503_6_gram548_run8 := by decide +kernel

private theorem box17503_6_gram548_run : box17503_6_gram547_left.bind (run row17503Orientation.signs 9 0x504354a14381408153a891a851a882a584a1) = box17503_6_gram548_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x504354a14381408153a891a851a882a584a1 box17503_6_gram548_run0_eq (box17503_6_gram548_run8_eq)

private def box17503_6_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram548_run8 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram548_left : Option (Grid 11) := box17503_6_gram548_leftRows.map Grid.ofRows
private theorem box17503_6_gram548_left_eq : splitChild? row17503Orientation.signs box17503_6_gram548_run8 0 0 1 8 (135617603363148) false = box17503_6_gram548_left := by decide +kernel

private def box17503_6_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram548_run8 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram548_right : Option (Grid 11) := box17503_6_gram548_rightRows.map Grid.ofRows
private theorem box17503_6_gram548_right_eq : splitChild? row17503Orientation.signs box17503_6_gram548_run8 0 0 1 8 (135617603363148) true = box17503_6_gram548_right := by decide +kernel

private def box17503_6_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram548_left.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a172a1a28021306120321032a87296a9859543605254a192a1a081a2512180215053a851a850a8a08397a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram549_run0 : Option (Grid 11) := box17503_6_gram549_run0Rows.map Grid.ofRows
private theorem box17503_6_gram549_run0_eq : (box17503_6_gram548_left.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a172a1a28021306120321032a87296a9859543605254a192a1a081a2512180215053a851a850a8a08397a1a981a38193814381a0818031)) = box17503_6_gram549_run0 := by decide +kernel

private def box17503_6_gram549_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram549_run0.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a172a1a28021306120321032a87296a9859543605254a192a1a081a2512180215053a851a850a8))).map Grid.toRows)
private def box17503_6_gram549_run8 : Option (Grid 11) := box17503_6_gram549_run8Rows.map Grid.ofRows
private theorem box17503_6_gram549_run8_eq : (box17503_6_gram549_run0.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a172a1a28021306120321032a87296a9859543605254a192a1a081a2512180215053a851a850a8)) = box17503_6_gram549_run8 := by decide +kernel

private def box17503_6_gram549_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram549_run8.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a172a1a28021306120321032a87296a9859543605254a1))).map Grid.toRows)
private def box17503_6_gram549_run16 : Option (Grid 11) := box17503_6_gram549_run16Rows.map Grid.ofRows
private theorem box17503_6_gram549_run16_eq : (box17503_6_gram549_run8.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a172a1a28021306120321032a87296a9859543605254a1)) = box17503_6_gram549_run16 := by decide +kernel

private def box17503_6_gram549_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram549_run16.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a172a1a2802130))).map Grid.toRows)
private def box17503_6_gram549_run24 : Option (Grid 11) := box17503_6_gram549_run24Rows.map Grid.ofRows
private theorem box17503_6_gram549_run24_eq : (box17503_6_gram549_run16.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a172a1a2802130)) = box17503_6_gram549_run24 := by decide +kernel

private def box17503_6_gram549_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram549_run24.bind (run row17503Orientation.signs 3 0x217661946453))).map Grid.toRows)
private def box17503_6_gram549_run32 : Option (Grid 11) := box17503_6_gram549_run32Rows.map Grid.ofRows
private theorem box17503_6_gram549_run32_eq : (box17503_6_gram549_run24.bind (run row17503Orientation.signs 3 0x217661946453)) = box17503_6_gram549_run32 := by decide +kernel

private theorem box17503_6_gram549_run : box17503_6_gram548_left.bind (run row17503Orientation.signs 35 0x217661946453659263729172976292a172a1a28021306120321032a87296a9859543605254a192a1a081a2512180215053a851a850a8a08397a1a981a38193814381a0818031) = box17503_6_gram549_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x217661946453659263729172976292a172a1a28021306120321032a87296a9859543605254a192a1a081a2512180215053a851a850a8a08397a1a981a38193814381a0818031 box17503_6_gram549_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x217661946453659263729172976292a172a1a28021306120321032a87296a9859543605254a192a1a081a2512180215053a851a850a8 box17503_6_gram549_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x217661946453659263729172976292a172a1a28021306120321032a87296a9859543605254a1 box17503_6_gram549_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x217661946453659263729172976292a172a1a2802130 box17503_6_gram549_run24_eq (box17503_6_gram549_run32_eq))))

def box17503_6_gram549 : Tree 11 := .close 35 0x217661946453659263729172976292a172a1a28021306120321032a87296a9859543605254a192a1a081a2512180215053a851a850a8a08397a1a981a38193814381a0818031
private theorem box17503_6_gram549_checked : box17503_6_gram549.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram548_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram549_run (by decide +kernel)

private def box17503_6_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram548_right.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130321021a9429692769076605297a192a197816571a251725142517031612050a85198619471839543605287a175a154a1a04151a850a8519864a771a4954374a1438190814081a941a04153a891a874837183908387a184a1a3819381a08140818031))).map Grid.toRows)
private def box17503_6_gram550_run0 : Option (Grid 11) := box17503_6_gram550_run0Rows.map Grid.ofRows
private theorem box17503_6_gram550_run0_eq : (box17503_6_gram548_right.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130321021a9429692769076605297a192a197816571a251725142517031612050a85198619471839543605287a175a154a1a04151a850a8519864a771a4954374a1438190814081a941a04153a891a874837183908387a184a1a3819381a08140818031)) = box17503_6_gram550_run0 := by decide +kernel

private def box17503_6_gram550_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram550_run0.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130321021a9429692769076605297a192a197816571a251725142517031612050a85198619471839543605287a175a154a1a04151a850a8519864a771a4954374a1438190814081a941a04153a891a874837183))).map Grid.toRows)
private def box17503_6_gram550_run8 : Option (Grid 11) := box17503_6_gram550_run8Rows.map Grid.ofRows
private theorem box17503_6_gram550_run8_eq : (box17503_6_gram550_run0.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130321021a9429692769076605297a192a197816571a251725142517031612050a85198619471839543605287a175a154a1a04151a850a8519864a771a4954374a1438190814081a941a04153a891a874837183)) = box17503_6_gram550_run8 := by decide +kernel

private def box17503_6_gram550_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram550_run8.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130321021a9429692769076605297a192a197816571a251725142517031612050a85198619471839543605287a175a154a1a04151a850a8519864a771a4954374a14381))).map Grid.toRows)
private def box17503_6_gram550_run16 : Option (Grid 11) := box17503_6_gram550_run16Rows.map Grid.ofRows
private theorem box17503_6_gram550_run16_eq : (box17503_6_gram550_run8.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130321021a9429692769076605297a192a197816571a251725142517031612050a85198619471839543605287a175a154a1a04151a850a8519864a771a4954374a14381)) = box17503_6_gram550_run16 := by decide +kernel

private def box17503_6_gram550_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram550_run16.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130321021a9429692769076605297a192a197816571a251725142517031612050a85198619471839543605287a175a154a1a041))).map Grid.toRows)
private def box17503_6_gram550_run24 : Option (Grid 11) := box17503_6_gram550_run24Rows.map Grid.ofRows
private theorem box17503_6_gram550_run24_eq : (box17503_6_gram550_run16.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130321021a9429692769076605297a192a197816571a251725142517031612050a85198619471839543605287a175a154a1a041)) = box17503_6_gram550_run24 := by decide +kernel

private def box17503_6_gram550_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram550_run24.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130321021a9429692769076605297a192a197816571a251725142517031612050a85198))).map Grid.toRows)
private def box17503_6_gram550_run32 : Option (Grid 11) := box17503_6_gram550_run32Rows.map Grid.ofRows
private theorem box17503_6_gram550_run32_eq : (box17503_6_gram550_run24.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130321021a9429692769076605297a192a197816571a251725142517031612050a85198)) = box17503_6_gram550_run32 := by decide +kernel

private def box17503_6_gram550_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram550_run32.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130321021a9429692769076605297a192a19781))).map Grid.toRows)
private def box17503_6_gram550_run40 : Option (Grid 11) := box17503_6_gram550_run40Rows.map Grid.ofRows
private theorem box17503_6_gram550_run40_eq : (box17503_6_gram550_run32.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130321021a9429692769076605297a192a19781)) = box17503_6_gram550_run40 := by decide +kernel

private def box17503_6_gram550_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram550_run40.bind (run row17503Orientation.signs 7 0xa941a92191802180824021303210))).map Grid.toRows)
private def box17503_6_gram550_run48 : Option (Grid 11) := box17503_6_gram550_run48Rows.map Grid.ofRows
private theorem box17503_6_gram550_run48_eq : (box17503_6_gram550_run40.bind (run row17503Orientation.signs 7 0xa941a92191802180824021303210)) = box17503_6_gram550_run48 := by decide +kernel

private theorem box17503_6_gram550_run : box17503_6_gram548_right.bind (run row17503Orientation.signs 55 0xa941a9219180218082402130321021a9429692769076605297a192a197816571a251725142517031612050a85198619471839543605287a175a154a1a04151a850a8519864a771a4954374a1438190814081a941a04153a891a874837183908387a184a1a3819381a08140818031) = box17503_6_gram550_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0xa941a9219180218082402130321021a9429692769076605297a192a197816571a251725142517031612050a85198619471839543605287a175a154a1a04151a850a8519864a771a4954374a1438190814081a941a04153a891a874837183908387a184a1a3819381a08140818031 box17503_6_gram550_run0_eq (run_from_eq row17503Orientation.signs 8 39 0xa941a9219180218082402130321021a9429692769076605297a192a197816571a251725142517031612050a85198619471839543605287a175a154a1a04151a850a8519864a771a4954374a1438190814081a941a04153a891a874837183 box17503_6_gram550_run8_eq (run_from_eq row17503Orientation.signs 8 31 0xa941a9219180218082402130321021a9429692769076605297a192a197816571a251725142517031612050a85198619471839543605287a175a154a1a04151a850a8519864a771a4954374a14381 box17503_6_gram550_run16_eq (run_from_eq row17503Orientation.signs 8 23 0xa941a9219180218082402130321021a9429692769076605297a192a197816571a251725142517031612050a85198619471839543605287a175a154a1a041 box17503_6_gram550_run24_eq (run_from_eq row17503Orientation.signs 8 15 0xa941a9219180218082402130321021a9429692769076605297a192a197816571a251725142517031612050a85198 box17503_6_gram550_run32_eq (run_from_eq row17503Orientation.signs 8 7 0xa941a9219180218082402130321021a9429692769076605297a192a19781 box17503_6_gram550_run40_eq (box17503_6_gram550_run48_eq))))))

def box17503_6_gram550 : Tree 11 := .close 55 0xa941a9219180218082402130321021a9429692769076605297a192a197816571a251725142517031612050a85198619471839543605287a175a154a1a04151a850a8519864a771a4954374a1438190814081a941a04153a891a874837183908387a184a1a3819381a08140818031
private theorem box17503_6_gram550_checked : box17503_6_gram550.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram548_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram550_run (by decide +kernel)

def box17503_6_gram548 : Tree 11 := .split 9 0x504354a14381408153a891a851a882a584a1 1 8 (135617603363148) box17503_6_gram549 box17503_6_gram550
private theorem box17503_6_gram548_checked : box17503_6_gram548.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram547_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram548_run box17503_6_gram548_left_eq box17503_6_gram548_right_eq box17503_6_gram549_checked box17503_6_gram550_checked

private def box17503_6_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram547_right.bind (run row17503Orientation.signs 4 0xa031903191a8a381))).map Grid.toRows)
private def box17503_6_gram551_run0 : Option (Grid 11) := box17503_6_gram551_run0Rows.map Grid.ofRows
private theorem box17503_6_gram551_run0_eq : (box17503_6_gram547_right.bind (run row17503Orientation.signs 4 0xa031903191a8a381)) = box17503_6_gram551_run0 := by decide +kernel

private theorem box17503_6_gram551_run : box17503_6_gram547_right.bind (run row17503Orientation.signs 4 0xa031903191a8a381) = box17503_6_gram551_run0 :=
  box17503_6_gram551_run0_eq

private def box17503_6_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram551_run0 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram551_left : Option (Grid 11) := box17503_6_gram551_leftRows.map Grid.ofRows
private theorem box17503_6_gram551_left_eq : splitChild? row17503Orientation.signs box17503_6_gram551_run0 0 0 1 8 (135617603363148) false = box17503_6_gram551_left := by decide +kernel

private def box17503_6_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram551_run0 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram551_right : Option (Grid 11) := box17503_6_gram551_rightRows.map Grid.ofRows
private theorem box17503_6_gram551_right_eq : splitChild? row17503Orientation.signs box17503_6_gram551_run0 0 0 1 8 (135617603363148) true = box17503_6_gram551_right := by decide +kernel

private def box17503_6_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram551_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a9802180215051a850a89184908484a190a1a08140818031))).map Grid.toRows)
private def box17503_6_gram552_run0 : Option (Grid 11) := box17503_6_gram552_run0Rows.map Grid.ofRows
private theorem box17503_6_gram552_run0_eq : (box17503_6_gram551_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a9802180215051a850a89184908484a190a1a08140818031)) = box17503_6_gram552_run0 := by decide +kernel

private def box17503_6_gram552_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram552_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a9802180215051a8))).map Grid.toRows)
private def box17503_6_gram552_run8 : Option (Grid 11) := box17503_6_gram552_run8Rows.map Grid.ofRows
private theorem box17503_6_gram552_run8_eq : (box17503_6_gram552_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a9802180215051a8)) = box17503_6_gram552_run8 := by decide +kernel

private def box17503_6_gram552_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram552_run8.bind (run row17503Orientation.signs 3 0x21a77296a285))).map Grid.toRows)
private def box17503_6_gram552_run16 : Option (Grid 11) := box17503_6_gram552_run16Rows.map Grid.ofRows
private theorem box17503_6_gram552_run16_eq : (box17503_6_gram552_run8.bind (run row17503Orientation.signs 3 0x21a77296a285)) = box17503_6_gram552_run16 := by decide +kernel

private theorem box17503_6_gram552_run : box17503_6_gram551_left.bind (run row17503Orientation.signs 19 0x21a77296a28597a192a1a25182a0a9802180215051a850a89184908484a190a1a08140818031) = box17503_6_gram552_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x21a77296a28597a192a1a25182a0a9802180215051a850a89184908484a190a1a08140818031 box17503_6_gram552_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x21a77296a28597a192a1a25182a0a9802180215051a8 box17503_6_gram552_run8_eq (box17503_6_gram552_run16_eq))

def box17503_6_gram552 : Tree 11 := .close 19 0x21a77296a28597a192a1a25182a0a9802180215051a850a89184908484a190a1a08140818031
private theorem box17503_6_gram552_checked : box17503_6_gram552.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram551_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram552_run (by decide +kernel)

private def box17503_6_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram551_right.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a1725182a0a980213032a8a28575a1908182a091a851a890a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram553_run0 : Option (Grid 11) := box17503_6_gram553_run0Rows.map Grid.ofRows
private theorem box17503_6_gram553_run0_eq : (box17503_6_gram551_right.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a1725182a0a980213032a8a28575a1908182a091a851a890a1a381a0818031)) = box17503_6_gram553_run0 := by decide +kernel

private def box17503_6_gram553_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram553_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a1725182a0a980213032a8a28575a1))).map Grid.toRows)
private def box17503_6_gram553_run8 : Option (Grid 11) := box17503_6_gram553_run8Rows.map Grid.ofRows
private theorem box17503_6_gram553_run8_eq : (box17503_6_gram553_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a1725182a0a980213032a8a28575a1)) = box17503_6_gram553_run8 := by decide +kernel

private def box17503_6_gram553_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram553_run8.bind (run row17503Orientation.signs 5 0x21a772969276a28597a1))).map Grid.toRows)
private def box17503_6_gram553_run16 : Option (Grid 11) := box17503_6_gram553_run16Rows.map Grid.ofRows
private theorem box17503_6_gram553_run16_eq : (box17503_6_gram553_run8.bind (run row17503Orientation.signs 5 0x21a772969276a28597a1)) = box17503_6_gram553_run16 := by decide +kernel

private theorem box17503_6_gram553_run : box17503_6_gram551_right.bind (run row17503Orientation.signs 21 0x21a772969276a28597a192a1725182a0a980213032a8a28575a1908182a091a851a890a1a381a0818031) = box17503_6_gram553_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a772969276a28597a192a1725182a0a980213032a8a28575a1908182a091a851a890a1a381a0818031 box17503_6_gram553_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a772969276a28597a192a1725182a0a980213032a8a28575a1 box17503_6_gram553_run8_eq (box17503_6_gram553_run16_eq))

def box17503_6_gram553 : Tree 11 := .close 21 0x21a772969276a28597a192a1725182a0a980213032a8a28575a1908182a091a851a890a1a381a0818031
private theorem box17503_6_gram553_checked : box17503_6_gram553.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram551_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram553_run (by decide +kernel)

def box17503_6_gram551 : Tree 11 := .split 4 0xa031903191a8a381 1 8 (135617603363148) box17503_6_gram552 box17503_6_gram553
private theorem box17503_6_gram551_checked : box17503_6_gram551.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram547_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram551_run box17503_6_gram551_left_eq box17503_6_gram551_right_eq box17503_6_gram552_checked box17503_6_gram553_checked

def box17503_6_gram547 : Tree 11 := .split 4 0xa981938191a451a4 8 10 (-133628207861628) box17503_6_gram548 box17503_6_gram551
private theorem box17503_6_gram547_checked : box17503_6_gram547.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram541_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram547_run box17503_6_gram547_left_eq box17503_6_gram547_right_eq box17503_6_gram548_checked box17503_6_gram551_checked

def box17503_6_gram541 : Tree 11 := .split 1 0x8031 1 10 (108188775249349) box17503_6_gram542 box17503_6_gram547
private theorem box17503_6_gram541_checked : box17503_6_gram541.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram533_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram541_run box17503_6_gram541_left_eq box17503_6_gram541_right_eq box17503_6_gram542_checked box17503_6_gram547_checked

def box17503_6_gram533 : Tree 11 := .split 3 0x82a5a28584a1 1 8 (123295766157314) box17503_6_gram534 box17503_6_gram541
private theorem box17503_6_gram533_checked : box17503_6_gram533.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram532_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram533_run box17503_6_gram533_left_eq box17503_6_gram533_right_eq box17503_6_gram534_checked box17503_6_gram541_checked

private theorem box17503_6_gram554_run : box17503_6_gram532_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram532_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram532_right

private def box17503_6_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram532_right 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram554_left : Option (Grid 11) := box17503_6_gram554_leftRows.map Grid.ofRows
private theorem box17503_6_gram554_left_eq : splitChild? row17503Orientation.signs box17503_6_gram532_right 0 0 1 8 (123295766157314) false = box17503_6_gram554_left := by decide +kernel

private def box17503_6_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram532_right 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram554_right : Option (Grid 11) := box17503_6_gram554_rightRows.map Grid.ofRows
private theorem box17503_6_gram554_right_eq : splitChild? row17503Orientation.signs box17503_6_gram532_right 0 0 1 8 (123295766157314) true = box17503_6_gram554_right := by decide +kernel

private def box17503_6_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram554_left.bind (run row17503Orientation.signs 6 0x50a8a081a083a38187318031))).map Grid.toRows)
private def box17503_6_gram555_run0 : Option (Grid 11) := box17503_6_gram555_run0Rows.map Grid.ofRows
private theorem box17503_6_gram555_run0_eq : (box17503_6_gram554_left.bind (run row17503Orientation.signs 6 0x50a8a081a083a38187318031)) = box17503_6_gram555_run0 := by decide +kernel

private theorem box17503_6_gram555_run : box17503_6_gram554_left.bind (run row17503Orientation.signs 6 0x50a8a081a083a38187318031) = box17503_6_gram555_run0 :=
  box17503_6_gram555_run0_eq

private def box17503_6_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram555_run0 0 0 1 10 (108188775249349) false).map Grid.toRows)
private def box17503_6_gram555_left : Option (Grid 11) := box17503_6_gram555_leftRows.map Grid.ofRows
private theorem box17503_6_gram555_left_eq : splitChild? row17503Orientation.signs box17503_6_gram555_run0 0 0 1 10 (108188775249349) false = box17503_6_gram555_left := by decide +kernel

private def box17503_6_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram555_run0 0 0 1 10 (108188775249349) true).map Grid.toRows)
private def box17503_6_gram555_right : Option (Grid 11) := box17503_6_gram555_rightRows.map Grid.ofRows
private theorem box17503_6_gram555_right_eq : splitChild? row17503Orientation.signs box17503_6_gram555_run0 0 0 1 10 (108188775249349) true = box17503_6_gram555_right := by decide +kernel

private def box17503_6_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram555_left.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a28572859184a97450a275a174a182a19781a251873184a0215050a85187a08791847183708350a287a175a174814081a25175a851a887a384a1a381a081))).map Grid.toRows)
private def box17503_6_gram556_run0 : Option (Grid 11) := box17503_6_gram556_run0Rows.map Grid.ofRows
private theorem box17503_6_gram556_run0_eq : (box17503_6_gram555_left.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a28572859184a97450a275a174a182a19781a251873184a0215050a85187a08791847183708350a287a175a174814081a25175a851a887a384a1a381a081)) = box17503_6_gram556_run0 := by decide +kernel

private def box17503_6_gram556_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram556_run0.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a28572859184a97450a275a174a182a19781a251873184a0215050a85187a08791847183708350a287a175a17481))).map Grid.toRows)
private def box17503_6_gram556_run8 : Option (Grid 11) := box17503_6_gram556_run8Rows.map Grid.ofRows
private theorem box17503_6_gram556_run8_eq : (box17503_6_gram556_run0.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a28572859184a97450a275a174a182a19781a251873184a0215050a85187a08791847183708350a287a175a17481)) = box17503_6_gram556_run8 := by decide +kernel

private def box17503_6_gram556_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram556_run8.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a28572859184a97450a275a174a182a19781a251873184a0215050a85187))).map Grid.toRows)
private def box17503_6_gram556_run16 : Option (Grid 11) := box17503_6_gram556_run16Rows.map Grid.ofRows
private theorem box17503_6_gram556_run16_eq : (box17503_6_gram556_run8.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a28572859184a97450a275a174a182a19781a251873184a0215050a85187)) = box17503_6_gram556_run16 := by decide +kernel

private def box17503_6_gram556_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram556_run16.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a28572859184a97450a275a174a1))).map Grid.toRows)
private def box17503_6_gram556_run24 : Option (Grid 11) := box17503_6_gram556_run24Rows.map Grid.ofRows
private theorem box17503_6_gram556_run24_eq : (box17503_6_gram556_run16.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a28572859184a97450a275a174a1)) = box17503_6_gram556_run24 := by decide +kernel

private def box17503_6_gram556_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram556_run24.bind (run row17503Orientation.signs 5 0x521021a950a85187a087))).map Grid.toRows)
private def box17503_6_gram556_run32 : Option (Grid 11) := box17503_6_gram556_run32Rows.map Grid.ofRows
private theorem box17503_6_gram556_run32_eq : (box17503_6_gram556_run24.bind (run row17503Orientation.signs 5 0x521021a950a85187a087)) = box17503_6_gram556_run32 := by decide +kernel

private theorem box17503_6_gram556_run : box17503_6_gram555_left.bind (run row17503Orientation.signs 37 0x521021a950a85187a0879276a28572859184a97450a275a174a182a19781a251873184a0215050a85187a08791847183708350a287a175a174814081a25175a851a887a384a1a381a081) = box17503_6_gram556_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x521021a950a85187a0879276a28572859184a97450a275a174a182a19781a251873184a0215050a85187a08791847183708350a287a175a174814081a25175a851a887a384a1a381a081 box17503_6_gram556_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x521021a950a85187a0879276a28572859184a97450a275a174a182a19781a251873184a0215050a85187a08791847183708350a287a175a17481 box17503_6_gram556_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x521021a950a85187a0879276a28572859184a97450a275a174a182a19781a251873184a0215050a85187 box17503_6_gram556_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x521021a950a85187a0879276a28572859184a97450a275a174a1 box17503_6_gram556_run24_eq (box17503_6_gram556_run32_eq))))

def box17503_6_gram556 : Tree 11 := .close 37 0x521021a950a85187a0879276a28572859184a97450a275a174a182a19781a251873184a0215050a85187a08791847183708350a287a175a174814081a25175a851a887a384a1a381a081
private theorem box17503_6_gram556_checked : box17503_6_gram556.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram555_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram556_run (by decide +kernel)

private def box17503_6_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram555_right.bind (run row17503Orientation.signs 8 0x4081a251725184a0518775a14081873184a05187718387a175a1408184a075a851a887a3a371a04151a0))).map Grid.toRows)
private def box17503_6_gram557_run0 : Option (Grid 11) := box17503_6_gram557_run0Rows.map Grid.ofRows
private theorem box17503_6_gram557_run0_eq : (box17503_6_gram555_right.bind (run row17503Orientation.signs 8 0x4081a251725184a0518775a14081873184a05187718387a175a1408184a075a851a887a3a371a04151a0)) = box17503_6_gram557_run0 := by decide +kernel

private def box17503_6_gram557_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram557_run0.bind (run row17503Orientation.signs 8 0x4081a251725184a0518775a14081873184a05187718387a175a1))).map Grid.toRows)
private def box17503_6_gram557_run8 : Option (Grid 11) := box17503_6_gram557_run8Rows.map Grid.ofRows
private theorem box17503_6_gram557_run8_eq : (box17503_6_gram557_run0.bind (run row17503Orientation.signs 8 0x4081a251725184a0518775a14081873184a05187718387a175a1)) = box17503_6_gram557_run8 := by decide +kernel

private def box17503_6_gram557_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram557_run8.bind (run row17503Orientation.signs 5 0x4081a251725184a05187))).map Grid.toRows)
private def box17503_6_gram557_run16 : Option (Grid 11) := box17503_6_gram557_run16Rows.map Grid.ofRows
private theorem box17503_6_gram557_run16_eq : (box17503_6_gram557_run8.bind (run row17503Orientation.signs 5 0x4081a251725184a05187)) = box17503_6_gram557_run16 := by decide +kernel

private theorem box17503_6_gram557_run : box17503_6_gram555_right.bind (run row17503Orientation.signs 21 0x4081a251725184a0518775a14081873184a05187718387a175a1408184a075a851a887a3a371a04151a0) = box17503_6_gram557_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x4081a251725184a0518775a14081873184a05187718387a175a1408184a075a851a887a3a371a04151a0 box17503_6_gram557_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x4081a251725184a0518775a14081873184a05187718387a175a1 box17503_6_gram557_run8_eq (box17503_6_gram557_run16_eq))

private def box17503_6_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram557_run16 0 0 8 10 (-108188775249351) false).map Grid.toRows)
private def box17503_6_gram557_left : Option (Grid 11) := box17503_6_gram557_leftRows.map Grid.ofRows
private theorem box17503_6_gram557_left_eq : splitChild? row17503Orientation.signs box17503_6_gram557_run16 0 0 8 10 (-108188775249351) false = box17503_6_gram557_left := by decide +kernel

private def box17503_6_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram557_run16 0 0 8 10 (-108188775249351) true).map Grid.toRows)
private def box17503_6_gram557_right : Option (Grid 11) := box17503_6_gram557_rightRows.map Grid.ofRows
private theorem box17503_6_gram557_right_eq : splitChild? row17503Orientation.signs box17503_6_gram557_run16 0 0 8 10 (-108188775249351) true = box17503_6_gram557_right := by decide +kernel

private def box17503_6_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram557_left.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285918482a1a9819781a251725184a075a851a882a59184a081408184a0))).map Grid.toRows)
private def box17503_6_gram558_run0 : Option (Grid 11) := box17503_6_gram558_run0Rows.map Grid.ofRows
private theorem box17503_6_gram558_run0_eq : (box17503_6_gram557_left.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285918482a1a9819781a251725184a075a851a882a59184a081408184a0)) = box17503_6_gram558_run0 := by decide +kernel

private def box17503_6_gram558_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram558_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285918482a1a9819781a2517251))).map Grid.toRows)
private def box17503_6_gram558_run8 : Option (Grid 11) := box17503_6_gram558_run8Rows.map Grid.ofRows
private theorem box17503_6_gram558_run8_eq : (box17503_6_gram558_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285918482a1a9819781a2517251)) = box17503_6_gram558_run8 := by decide +kernel

private def box17503_6_gram558_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram558_run8.bind (run row17503Orientation.signs 5 0x218021308210321021a9))).map Grid.toRows)
private def box17503_6_gram558_run16 : Option (Grid 11) := box17503_6_gram558_run16Rows.map Grid.ofRows
private theorem box17503_6_gram558_run16_eq : (box17503_6_gram558_run8.bind (run row17503Orientation.signs 5 0x218021308210321021a9)) = box17503_6_gram558_run16 := by decide +kernel

private theorem box17503_6_gram558_run : box17503_6_gram557_left.bind (run row17503Orientation.signs 21 0x218021308210321021a99276a285918482a1a9819781a251725184a075a851a882a59184a081408184a0) = box17503_6_gram558_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x218021308210321021a99276a285918482a1a9819781a251725184a075a851a882a59184a081408184a0 box17503_6_gram558_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x218021308210321021a99276a285918482a1a9819781a2517251 box17503_6_gram558_run8_eq (box17503_6_gram558_run16_eq))

def box17503_6_gram558 : Tree 11 := .close 21 0x218021308210321021a99276a285918482a1a9819781a251725184a075a851a882a59184a081408184a0
private theorem box17503_6_gram558_checked : box17503_6_gram558.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram557_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram558_run (by decide +kernel)

private def box17503_6_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram557_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728592a1a9819781a25182a08270215070a850a85187a087918487a1a08184a0))).map Grid.toRows)
private def box17503_6_gram559_run0 : Option (Grid 11) := box17503_6_gram559_run0Rows.map Grid.ofRows
private theorem box17503_6_gram559_run0_eq : (box17503_6_gram557_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728592a1a9819781a25182a08270215070a850a85187a087918487a1a08184a0)) = box17503_6_gram559_run0 := by decide +kernel

private def box17503_6_gram559_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram559_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728592a1a9819781a25182a082702150))).map Grid.toRows)
private def box17503_6_gram559_run8 : Option (Grid 11) := box17503_6_gram559_run8Rows.map Grid.ofRows
private theorem box17503_6_gram559_run8_eq : (box17503_6_gram559_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728592a1a9819781a25182a082702150)) = box17503_6_gram559_run8 := by decide +kernel

private def box17503_6_gram559_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram559_run8.bind (run row17503Orientation.signs 5 0x21a7219772969276a285))).map Grid.toRows)
private def box17503_6_gram559_run16 : Option (Grid 11) := box17503_6_gram559_run16Rows.map Grid.ofRows
private theorem box17503_6_gram559_run16_eq : (box17503_6_gram559_run8.bind (run row17503Orientation.signs 5 0x21a7219772969276a285)) = box17503_6_gram559_run16 := by decide +kernel

private theorem box17503_6_gram559_run : box17503_6_gram557_right.bind (run row17503Orientation.signs 21 0x21a7219772969276a285728592a1a9819781a25182a08270215070a850a85187a087918487a1a08184a0) = box17503_6_gram559_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276a285728592a1a9819781a25182a08270215070a850a85187a087918487a1a08184a0 box17503_6_gram559_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276a285728592a1a9819781a25182a082702150 box17503_6_gram559_run8_eq (box17503_6_gram559_run16_eq))

def box17503_6_gram559 : Tree 11 := .close 21 0x21a7219772969276a285728592a1a9819781a25182a08270215070a850a85187a087918487a1a08184a0
private theorem box17503_6_gram559_checked : box17503_6_gram559.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram557_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram559_run (by decide +kernel)

def box17503_6_gram557 : Tree 11 := .split 21 0x4081a251725184a0518775a14081873184a05187718387a175a1408184a075a851a887a3a371a04151a0 8 10 (-108188775249351) box17503_6_gram558 box17503_6_gram559
private theorem box17503_6_gram557_checked : box17503_6_gram557.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram555_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram557_run box17503_6_gram557_left_eq box17503_6_gram557_right_eq box17503_6_gram558_checked box17503_6_gram559_checked

def box17503_6_gram555 : Tree 11 := .split 6 0x50a8a081a083a38187318031 1 10 (108188775249349) box17503_6_gram556 box17503_6_gram557
private theorem box17503_6_gram555_checked : box17503_6_gram555.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram554_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram555_run box17503_6_gram555_left_eq box17503_6_gram555_right_eq box17503_6_gram556_checked box17503_6_gram557_checked

private def box17503_6_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram554_right.bind (run row17503Orientation.signs 3 0x408184a18031))).map Grid.toRows)
private def box17503_6_gram560_run0 : Option (Grid 11) := box17503_6_gram560_run0Rows.map Grid.ofRows
private theorem box17503_6_gram560_run0_eq : (box17503_6_gram554_right.bind (run row17503Orientation.signs 3 0x408184a18031)) = box17503_6_gram560_run0 := by decide +kernel

private theorem box17503_6_gram560_run : box17503_6_gram554_right.bind (run row17503Orientation.signs 3 0x408184a18031) = box17503_6_gram560_run0 :=
  box17503_6_gram560_run0_eq

private def box17503_6_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram560_run0 0 0 1 10 (108188775249349) false).map Grid.toRows)
private def box17503_6_gram560_left : Option (Grid 11) := box17503_6_gram560_leftRows.map Grid.ofRows
private theorem box17503_6_gram560_left_eq : splitChild? row17503Orientation.signs box17503_6_gram560_run0 0 0 1 10 (108188775249349) false = box17503_6_gram560_left := by decide +kernel

private def box17503_6_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram560_run0 0 0 1 10 (108188775249349) true).map Grid.toRows)
private def box17503_6_gram560_right : Option (Grid 11) := box17503_6_gram560_rightRows.map Grid.ofRows
private theorem box17503_6_gram560_right_eq : splitChild? row17503Orientation.signs box17503_6_gram560_run0 0 0 1 10 (108188775249349) true = box17503_6_gram560_right := by decide +kernel

private def box17503_6_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram560_left.bind (run row17503Orientation.signs 7 0x87a384a140a1a381a081a371a041))).map Grid.toRows)
private def box17503_6_gram561_run0 : Option (Grid 11) := box17503_6_gram561_run0Rows.map Grid.ofRows
private theorem box17503_6_gram561_run0_eq : (box17503_6_gram560_left.bind (run row17503Orientation.signs 7 0x87a384a140a1a381a081a371a041)) = box17503_6_gram561_run0 := by decide +kernel

private theorem box17503_6_gram561_run : box17503_6_gram560_left.bind (run row17503Orientation.signs 7 0x87a384a140a1a381a081a371a041) = box17503_6_gram561_run0 :=
  box17503_6_gram561_run0_eq

private def box17503_6_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram561_run0 0 0 8 10 (-108188775249351) false).map Grid.toRows)
private def box17503_6_gram561_left : Option (Grid 11) := box17503_6_gram561_leftRows.map Grid.ofRows
private theorem box17503_6_gram561_left_eq : splitChild? row17503Orientation.signs box17503_6_gram561_run0 0 0 8 10 (-108188775249351) false = box17503_6_gram561_left := by decide +kernel

private def box17503_6_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram561_run0 0 0 8 10 (-108188775249351) true).map Grid.toRows)
private def box17503_6_gram561_right : Option (Grid 11) := box17503_6_gram561_rightRows.map Grid.ofRows
private theorem box17503_6_gram561_right_eq : splitChild? row17503Orientation.signs box17503_6_gram561_run0 0 0 8 10 (-108188775249351) true = box17503_6_gram561_right := by decide +kernel

private def box17503_6_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram561_left.bind (run row17503Orientation.signs 8 0x9142913292a142a12130321021a932a842989276a28592857285954375a1978193814381a37182a042a0a98082a571a4918454a17481a251904184a053a851a887a1a381a081408184a0))).map Grid.toRows)
private def box17503_6_gram562_run0 : Option (Grid 11) := box17503_6_gram562_run0Rows.map Grid.ofRows
private theorem box17503_6_gram562_run0_eq : (box17503_6_gram561_left.bind (run row17503Orientation.signs 8 0x9142913292a142a12130321021a932a842989276a28592857285954375a1978193814381a37182a042a0a98082a571a4918454a17481a251904184a053a851a887a1a381a081408184a0)) = box17503_6_gram562_run0 := by decide +kernel

private def box17503_6_gram562_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram562_run0.bind (run row17503Orientation.signs 8 0x9142913292a142a12130321021a932a842989276a28592857285954375a1978193814381a37182a042a0a98082a571a4918454a17481a2519041))).map Grid.toRows)
private def box17503_6_gram562_run8 : Option (Grid 11) := box17503_6_gram562_run8Rows.map Grid.ofRows
private theorem box17503_6_gram562_run8_eq : (box17503_6_gram562_run0.bind (run row17503Orientation.signs 8 0x9142913292a142a12130321021a932a842989276a28592857285954375a1978193814381a37182a042a0a98082a571a4918454a17481a2519041)) = box17503_6_gram562_run8 := by decide +kernel

private def box17503_6_gram562_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram562_run8.bind (run row17503Orientation.signs 8 0x9142913292a142a12130321021a932a842989276a28592857285954375a1978193814381a37182a042a0))).map Grid.toRows)
private def box17503_6_gram562_run16 : Option (Grid 11) := box17503_6_gram562_run16Rows.map Grid.ofRows
private theorem box17503_6_gram562_run16_eq : (box17503_6_gram562_run8.bind (run row17503Orientation.signs 8 0x9142913292a142a12130321021a932a842989276a28592857285954375a1978193814381a37182a042a0)) = box17503_6_gram562_run16 := by decide +kernel

private def box17503_6_gram562_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram562_run16.bind (run row17503Orientation.signs 8 0x9142913292a142a12130321021a932a842989276a28592857285))).map Grid.toRows)
private def box17503_6_gram562_run24 : Option (Grid 11) := box17503_6_gram562_run24Rows.map Grid.ofRows
private theorem box17503_6_gram562_run24_eq : (box17503_6_gram562_run16.bind (run row17503Orientation.signs 8 0x9142913292a142a12130321021a932a842989276a28592857285)) = box17503_6_gram562_run24 := by decide +kernel

private def box17503_6_gram562_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram562_run24.bind (run row17503Orientation.signs 5 0x9142913292a142a12130))).map Grid.toRows)
private def box17503_6_gram562_run32 : Option (Grid 11) := box17503_6_gram562_run32Rows.map Grid.ofRows
private theorem box17503_6_gram562_run32_eq : (box17503_6_gram562_run24.bind (run row17503Orientation.signs 5 0x9142913292a142a12130)) = box17503_6_gram562_run32 := by decide +kernel

private theorem box17503_6_gram562_run : box17503_6_gram561_left.bind (run row17503Orientation.signs 37 0x9142913292a142a12130321021a932a842989276a28592857285954375a1978193814381a37182a042a0a98082a571a4918454a17481a251904184a053a851a887a1a381a081408184a0) = box17503_6_gram562_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x9142913292a142a12130321021a932a842989276a28592857285954375a1978193814381a37182a042a0a98082a571a4918454a17481a251904184a053a851a887a1a381a081408184a0 box17503_6_gram562_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x9142913292a142a12130321021a932a842989276a28592857285954375a1978193814381a37182a042a0a98082a571a4918454a17481a2519041 box17503_6_gram562_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x9142913292a142a12130321021a932a842989276a28592857285954375a1978193814381a37182a042a0 box17503_6_gram562_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x9142913292a142a12130321021a932a842989276a28592857285 box17503_6_gram562_run24_eq (box17503_6_gram562_run32_eq))))

def box17503_6_gram562 : Tree 11 := .close 37 0x9142913292a142a12130321021a932a842989276a28592857285954375a1978193814381a37182a042a0a98082a571a4918454a17481a251904184a053a851a887a1a381a081408184a0
private theorem box17503_6_gram562_checked : box17503_6_gram562.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram561_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram562_run (by decide +kernel)

private def box17503_6_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram561_right.bind (run row17503Orientation.signs 8 0x50a2a0925092905292a1a251a9212130321021a9927691849084a974954374a154a197817481938143814081a2517251904184a075a853a851a850a8a087918487a184a1a081))).map Grid.toRows)
private def box17503_6_gram563_run0 : Option (Grid 11) := box17503_6_gram563_run0Rows.map Grid.ofRows
private theorem box17503_6_gram563_run0_eq : (box17503_6_gram561_right.bind (run row17503Orientation.signs 8 0x50a2a0925092905292a1a251a9212130321021a9927691849084a974954374a154a197817481938143814081a2517251904184a075a853a851a850a8a087918487a184a1a081)) = box17503_6_gram563_run0 := by decide +kernel

private def box17503_6_gram563_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram563_run0.bind (run row17503Orientation.signs 8 0x50a2a0925092905292a1a251a9212130321021a9927691849084a974954374a154a197817481938143814081a2517251904184a075a8))).map Grid.toRows)
private def box17503_6_gram563_run8 : Option (Grid 11) := box17503_6_gram563_run8Rows.map Grid.ofRows
private theorem box17503_6_gram563_run8_eq : (box17503_6_gram563_run0.bind (run row17503Orientation.signs 8 0x50a2a0925092905292a1a251a9212130321021a9927691849084a974954374a154a197817481938143814081a2517251904184a075a8)) = box17503_6_gram563_run8 := by decide +kernel

private def box17503_6_gram563_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram563_run8.bind (run row17503Orientation.signs 8 0x50a2a0925092905292a1a251a9212130321021a9927691849084a974954374a154a197817481))).map Grid.toRows)
private def box17503_6_gram563_run16 : Option (Grid 11) := box17503_6_gram563_run16Rows.map Grid.ofRows
private theorem box17503_6_gram563_run16_eq : (box17503_6_gram563_run8.bind (run row17503Orientation.signs 8 0x50a2a0925092905292a1a251a9212130321021a9927691849084a974954374a154a197817481)) = box17503_6_gram563_run16 := by decide +kernel

private def box17503_6_gram563_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram563_run16.bind (run row17503Orientation.signs 8 0x50a2a0925092905292a1a251a9212130321021a99276))).map Grid.toRows)
private def box17503_6_gram563_run24 : Option (Grid 11) := box17503_6_gram563_run24Rows.map Grid.ofRows
private theorem box17503_6_gram563_run24_eq : (box17503_6_gram563_run16.bind (run row17503Orientation.signs 8 0x50a2a0925092905292a1a251a9212130321021a99276)) = box17503_6_gram563_run24 := by decide +kernel

private def box17503_6_gram563_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram563_run24.bind (run row17503Orientation.signs 3 0x50a2a0925092))).map Grid.toRows)
private def box17503_6_gram563_run32 : Option (Grid 11) := box17503_6_gram563_run32Rows.map Grid.ofRows
private theorem box17503_6_gram563_run32_eq : (box17503_6_gram563_run24.bind (run row17503Orientation.signs 3 0x50a2a0925092)) = box17503_6_gram563_run32 := by decide +kernel

private theorem box17503_6_gram563_run : box17503_6_gram561_right.bind (run row17503Orientation.signs 35 0x50a2a0925092905292a1a251a9212130321021a9927691849084a974954374a154a197817481938143814081a2517251904184a075a853a851a850a8a087918487a184a1a081) = box17503_6_gram563_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x50a2a0925092905292a1a251a9212130321021a9927691849084a974954374a154a197817481938143814081a2517251904184a075a853a851a850a8a087918487a184a1a081 box17503_6_gram563_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x50a2a0925092905292a1a251a9212130321021a9927691849084a974954374a154a197817481938143814081a2517251904184a075a8 box17503_6_gram563_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x50a2a0925092905292a1a251a9212130321021a9927691849084a974954374a154a197817481 box17503_6_gram563_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x50a2a0925092905292a1a251a9212130321021a99276 box17503_6_gram563_run24_eq (box17503_6_gram563_run32_eq))))

def box17503_6_gram563 : Tree 11 := .close 35 0x50a2a0925092905292a1a251a9212130321021a9927691849084a974954374a154a197817481938143814081a2517251904184a075a853a851a850a8a087918487a184a1a081
private theorem box17503_6_gram563_checked : box17503_6_gram563.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram561_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram563_run (by decide +kernel)

def box17503_6_gram561 : Tree 11 := .split 7 0x87a384a140a1a381a081a371a041 8 10 (-108188775249351) box17503_6_gram562 box17503_6_gram563
private theorem box17503_6_gram561_checked : box17503_6_gram561.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram560_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram561_run box17503_6_gram561_left_eq box17503_6_gram561_right_eq box17503_6_gram562_checked box17503_6_gram563_checked

private def box17503_6_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram560_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
private def box17503_6_gram564_run0 : Option (Grid 11) := box17503_6_gram564_run0Rows.map Grid.ofRows
private theorem box17503_6_gram564_run0_eq : (box17503_6_gram560_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_6_gram564_run0 := by decide +kernel

private theorem box17503_6_gram564_run : box17503_6_gram560_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_6_gram564_run0 :=
  box17503_6_gram564_run0_eq

private def box17503_6_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram564_run0 0 0 8 10 (-108188775249351) false).map Grid.toRows)
private def box17503_6_gram564_left : Option (Grid 11) := box17503_6_gram564_leftRows.map Grid.ofRows
private theorem box17503_6_gram564_left_eq : splitChild? row17503Orientation.signs box17503_6_gram564_run0 0 0 8 10 (-108188775249351) false = box17503_6_gram564_left := by decide +kernel

private def box17503_6_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram564_run0 0 0 8 10 (-108188775249351) true).map Grid.toRows)
private def box17503_6_gram564_right : Option (Grid 11) := box17503_6_gram564_rightRows.map Grid.ofRows
private theorem box17503_6_gram564_right_eq : splitChild? row17503Orientation.signs box17503_6_gram564_run0 0 0 8 10 (-108188775249351) true = box17503_6_gram564_right := by decide +kernel

private def box17503_6_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram564_left.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a941927691a272a121a050a8a28582a0a285904182a0a25151a884a1a981a081))).map Grid.toRows)
private def box17503_6_gram565_run0 : Option (Grid 11) := box17503_6_gram565_run0Rows.map Grid.ofRows
private theorem box17503_6_gram565_run0_eq : (box17503_6_gram564_left.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a941927691a272a121a050a8a28582a0a285904182a0a25151a884a1a981a081)) = box17503_6_gram565_run0 := by decide +kernel

private def box17503_6_gram565_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram565_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a941927691a272a121a050a8a28582a0))).map Grid.toRows)
private def box17503_6_gram565_run8 : Option (Grid 11) := box17503_6_gram565_run8Rows.map Grid.ofRows
private theorem box17503_6_gram565_run8_eq : (box17503_6_gram565_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a190a1a941927691a272a121a050a8a28582a0)) = box17503_6_gram565_run8 := by decide +kernel

private def box17503_6_gram565_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram565_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a190a1))).map Grid.toRows)
private def box17503_6_gram565_run16 : Option (Grid 11) := box17503_6_gram565_run16Rows.map Grid.ofRows
private theorem box17503_6_gram565_run16_eq : (box17503_6_gram565_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a190a1)) = box17503_6_gram565_run16 := by decide +kernel

private theorem box17503_6_gram565_run : box17503_6_gram564_left.bind (run row17503Orientation.signs 21 0x809490a2905292a190a1a941927691a272a121a050a8a28582a0a285904182a0a25151a884a1a981a081) = box17503_6_gram565_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490a2905292a190a1a941927691a272a121a050a8a28582a0a285904182a0a25151a884a1a981a081 box17503_6_gram565_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2905292a190a1a941927691a272a121a050a8a28582a0 box17503_6_gram565_run8_eq (box17503_6_gram565_run16_eq))

def box17503_6_gram565 : Tree 11 := .close 21 0x809490a2905292a190a1a941927691a272a121a050a8a28582a0a285904182a0a25151a884a1a981a081
private theorem box17503_6_gram565_checked : box17503_6_gram565.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram564_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram565_run (by decide +kernel)

private def box17503_6_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram564_right.bind (run row17503Orientation.signs 8 0xa14221a042989276a28592a172a1a981978184a082a042a021a0a28571a47481408182a087a1a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_6_gram566_run0 : Option (Grid 11) := box17503_6_gram566_run0Rows.map Grid.ofRows
private theorem box17503_6_gram566_run0_eq : (box17503_6_gram564_right.bind (run row17503Orientation.signs 8 0xa14221a042989276a28592a172a1a981978184a082a042a021a0a28571a47481408182a087a1a25151a8918487a384a1a381a081)) = box17503_6_gram566_run0 := by decide +kernel

private def box17503_6_gram566_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram566_run0.bind (run row17503Orientation.signs 8 0xa14221a042989276a28592a172a1a981978184a082a042a021a0a28571a47481408182a0))).map Grid.toRows)
private def box17503_6_gram566_run8 : Option (Grid 11) := box17503_6_gram566_run8Rows.map Grid.ofRows
private theorem box17503_6_gram566_run8_eq : (box17503_6_gram566_run0.bind (run row17503Orientation.signs 8 0xa14221a042989276a28592a172a1a981978184a082a042a021a0a28571a47481408182a0)) = box17503_6_gram566_run8 := by decide +kernel

private def box17503_6_gram566_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram566_run8.bind (run row17503Orientation.signs 8 0xa14221a042989276a28592a172a1a981978184a0))).map Grid.toRows)
private def box17503_6_gram566_run16 : Option (Grid 11) := box17503_6_gram566_run16Rows.map Grid.ofRows
private theorem box17503_6_gram566_run16_eq : (box17503_6_gram566_run8.bind (run row17503Orientation.signs 8 0xa14221a042989276a28592a172a1a981978184a0)) = box17503_6_gram566_run16 := by decide +kernel

private def box17503_6_gram566_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram566_run16.bind (run row17503Orientation.signs 2 0xa14221a0))).map Grid.toRows)
private def box17503_6_gram566_run24 : Option (Grid 11) := box17503_6_gram566_run24Rows.map Grid.ofRows
private theorem box17503_6_gram566_run24_eq : (box17503_6_gram566_run16.bind (run row17503Orientation.signs 2 0xa14221a0)) = box17503_6_gram566_run24 := by decide +kernel

private theorem box17503_6_gram566_run : box17503_6_gram564_right.bind (run row17503Orientation.signs 26 0xa14221a042989276a28592a172a1a981978184a082a042a021a0a28571a47481408182a087a1a25151a8918487a384a1a381a081) = box17503_6_gram566_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa14221a042989276a28592a172a1a981978184a082a042a021a0a28571a47481408182a087a1a25151a8918487a384a1a381a081 box17503_6_gram566_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa14221a042989276a28592a172a1a981978184a082a042a021a0a28571a47481408182a0 box17503_6_gram566_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa14221a042989276a28592a172a1a981978184a0 box17503_6_gram566_run16_eq (box17503_6_gram566_run24_eq)))

def box17503_6_gram566 : Tree 11 := .close 26 0xa14221a042989276a28592a172a1a981978184a082a042a021a0a28571a47481408182a087a1a25151a8918487a384a1a381a081
private theorem box17503_6_gram566_checked : box17503_6_gram566.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram564_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram566_run (by decide +kernel)

def box17503_6_gram564 : Tree 11 := .split 3 0x91a451a4a041 8 10 (-108188775249351) box17503_6_gram565 box17503_6_gram566
private theorem box17503_6_gram564_checked : box17503_6_gram564.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram560_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram564_run box17503_6_gram564_left_eq box17503_6_gram564_right_eq box17503_6_gram565_checked box17503_6_gram566_checked

def box17503_6_gram560 : Tree 11 := .split 3 0x408184a18031 1 10 (108188775249349) box17503_6_gram561 box17503_6_gram564
private theorem box17503_6_gram560_checked : box17503_6_gram560.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram554_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram560_run box17503_6_gram560_left_eq box17503_6_gram560_right_eq box17503_6_gram561_checked box17503_6_gram564_checked

def box17503_6_gram554 : Tree 11 := .split 0 0x0 1 8 (123295766157314) box17503_6_gram555 box17503_6_gram560
private theorem box17503_6_gram554_checked : box17503_6_gram554.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram532_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram554_run box17503_6_gram554_left_eq box17503_6_gram554_right_eq box17503_6_gram555_checked box17503_6_gram560_checked

def box17503_6_gram532 : Tree 11 := .split 0 0x0 8 10 (-120908491555489) box17503_6_gram533 box17503_6_gram554
theorem box17503_6_gram532_checked : box17503_6_gram532.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram531_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram532_run box17503_6_gram532_left_eq box17503_6_gram532_right_eq box17503_6_gram533_checked box17503_6_gram554_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_14_gram666_run : box17503_14_gram614_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram614_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram614_right

private def box17503_14_gram666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram614_right 0 0 1 8 (176708850399454) false).map Grid.toRows)
private def box17503_14_gram666_left : Option (Grid 11) := box17503_14_gram666_leftRows.map Grid.ofRows
private theorem box17503_14_gram666_left_eq : splitChild? row17503Orientation.signs box17503_14_gram614_right 0 0 1 8 (176708850399454) false = box17503_14_gram666_left := by decide +kernel

private def box17503_14_gram666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram614_right 0 0 1 8 (176708850399454) true).map Grid.toRows)
private def box17503_14_gram666_right : Option (Grid 11) := box17503_14_gram666_rightRows.map Grid.ofRows
private theorem box17503_14_gram666_right_eq : splitChild? row17503Orientation.signs box17503_14_gram614_right 0 0 1 8 (176708850399454) true = box17503_14_gram666_right := by decide +kernel

private def box17503_14_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram666_left.bind (run row17503Orientation.signs 5 0x518353a8a083a3818031))).map Grid.toRows)
private def box17503_14_gram667_run0 : Option (Grid 11) := box17503_14_gram667_run0Rows.map Grid.ofRows
private theorem box17503_14_gram667_run0_eq : (box17503_14_gram666_left.bind (run row17503Orientation.signs 5 0x518353a8a083a3818031)) = box17503_14_gram667_run0 := by decide +kernel

private theorem box17503_14_gram667_run : box17503_14_gram666_left.bind (run row17503Orientation.signs 5 0x518353a8a083a3818031) = box17503_14_gram667_run0 :=
  box17503_14_gram667_run0_eq

private def box17503_14_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram667_run0 0 0 1 10 (89710961707705) false).map Grid.toRows)
private def box17503_14_gram667_left : Option (Grid 11) := box17503_14_gram667_leftRows.map Grid.ofRows
private theorem box17503_14_gram667_left_eq : splitChild? row17503Orientation.signs box17503_14_gram667_run0 0 0 1 10 (89710961707705) false = box17503_14_gram667_left := by decide +kernel

private def box17503_14_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram667_run0 0 0 1 10 (89710961707705) true).map Grid.toRows)
private def box17503_14_gram667_right : Option (Grid 11) := box17503_14_gram667_rightRows.map Grid.ofRows
private theorem box17503_14_gram667_right_eq : splitChild? row17503Orientation.signs box17503_14_gram667_run0 0 0 1 10 (89710961707705) true = box17503_14_gram667_right := by decide +kernel

private def box17503_14_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram667_left.bind (run row17503Orientation.signs 8 0x934242a1a2913291938121a0321021a99276a285728597a491a491a2a251a92182a042a021a09276a28572859184a97475a1978184a082a05187a285918375a174a140a19381745182a075a871a85187a0879183708387a175a154a193814381a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_14_gram668_run0 : Option (Grid 11) := box17503_14_gram668_run0Rows.map Grid.ofRows
private theorem box17503_14_gram668_run0_eq : (box17503_14_gram667_left.bind (run row17503Orientation.signs 8 0x934242a1a2913291938121a0321021a99276a285728597a491a491a2a251a92182a042a021a09276a28572859184a97475a1978184a082a05187a285918375a174a140a19381745182a075a871a85187a0879183708387a175a154a193814381a25151a8918487a384a1a381a081)) = box17503_14_gram668_run0 := by decide +kernel

private def box17503_14_gram668_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram668_run0.bind (run row17503Orientation.signs 8 0x934242a1a2913291938121a0321021a99276a285728597a491a491a2a251a92182a042a021a09276a28572859184a97475a1978184a082a05187a285918375a174a140a19381745182a075a871a85187a0879183708387a175a154a19381))).map Grid.toRows)
private def box17503_14_gram668_run8 : Option (Grid 11) := box17503_14_gram668_run8Rows.map Grid.ofRows
private theorem box17503_14_gram668_run8_eq : (box17503_14_gram668_run0.bind (run row17503Orientation.signs 8 0x934242a1a2913291938121a0321021a99276a285728597a491a491a2a251a92182a042a021a09276a28572859184a97475a1978184a082a05187a285918375a174a140a19381745182a075a871a85187a0879183708387a175a154a19381)) = box17503_14_gram668_run8 := by decide +kernel

private def box17503_14_gram668_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram668_run8.bind (run row17503Orientation.signs 8 0x934242a1a2913291938121a0321021a99276a285728597a491a491a2a251a92182a042a021a09276a28572859184a97475a1978184a082a05187a285918375a174a140a19381745182a075a871a8))).map Grid.toRows)
private def box17503_14_gram668_run16 : Option (Grid 11) := box17503_14_gram668_run16Rows.map Grid.ofRows
private theorem box17503_14_gram668_run16_eq : (box17503_14_gram668_run8.bind (run row17503Orientation.signs 8 0x934242a1a2913291938121a0321021a99276a285728597a491a491a2a251a92182a042a021a09276a28572859184a97475a1978184a082a05187a285918375a174a140a19381745182a075a871a8)) = box17503_14_gram668_run16 := by decide +kernel

private def box17503_14_gram668_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram668_run16.bind (run row17503Orientation.signs 8 0x934242a1a2913291938121a0321021a99276a285728597a491a491a2a251a92182a042a021a09276a28572859184a97475a1978184a082a05187a2859183))).map Grid.toRows)
private def box17503_14_gram668_run24 : Option (Grid 11) := box17503_14_gram668_run24Rows.map Grid.ofRows
private theorem box17503_14_gram668_run24_eq : (box17503_14_gram668_run16.bind (run row17503Orientation.signs 8 0x934242a1a2913291938121a0321021a99276a285728597a491a491a2a251a92182a042a021a09276a28572859184a97475a1978184a082a05187a2859183)) = box17503_14_gram668_run24 := by decide +kernel

private def box17503_14_gram668_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram668_run24.bind (run row17503Orientation.signs 8 0x934242a1a2913291938121a0321021a99276a285728597a491a491a2a251a92182a042a021a09276a28572859184))).map Grid.toRows)
private def box17503_14_gram668_run32 : Option (Grid 11) := box17503_14_gram668_run32Rows.map Grid.ofRows
private theorem box17503_14_gram668_run32_eq : (box17503_14_gram668_run24.bind (run row17503Orientation.signs 8 0x934242a1a2913291938121a0321021a99276a285728597a491a491a2a251a92182a042a021a09276a28572859184)) = box17503_14_gram668_run32 := by decide +kernel

private def box17503_14_gram668_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram668_run32.bind (run row17503Orientation.signs 8 0x934242a1a2913291938121a0321021a99276a285728597a491a491a2a251))).map Grid.toRows)
private def box17503_14_gram668_run40 : Option (Grid 11) := box17503_14_gram668_run40Rows.map Grid.ofRows
private theorem box17503_14_gram668_run40_eq : (box17503_14_gram668_run32.bind (run row17503Orientation.signs 8 0x934242a1a2913291938121a0321021a99276a285728597a491a491a2a251)) = box17503_14_gram668_run40 := by decide +kernel

private def box17503_14_gram668_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram668_run40.bind (run row17503Orientation.signs 7 0x934242a1a2913291938121a03210))).map Grid.toRows)
private def box17503_14_gram668_run48 : Option (Grid 11) := box17503_14_gram668_run48Rows.map Grid.ofRows
private theorem box17503_14_gram668_run48_eq : (box17503_14_gram668_run40.bind (run row17503Orientation.signs 7 0x934242a1a2913291938121a03210)) = box17503_14_gram668_run48 := by decide +kernel

private theorem box17503_14_gram668_run : box17503_14_gram667_left.bind (run row17503Orientation.signs 55 0x934242a1a2913291938121a0321021a99276a285728597a491a491a2a251a92182a042a021a09276a28572859184a97475a1978184a082a05187a285918375a174a140a19381745182a075a871a85187a0879183708387a175a154a193814381a25151a8918487a384a1a381a081) = box17503_14_gram668_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x934242a1a2913291938121a0321021a99276a285728597a491a491a2a251a92182a042a021a09276a28572859184a97475a1978184a082a05187a285918375a174a140a19381745182a075a871a85187a0879183708387a175a154a193814381a25151a8918487a384a1a381a081 box17503_14_gram668_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x934242a1a2913291938121a0321021a99276a285728597a491a491a2a251a92182a042a021a09276a28572859184a97475a1978184a082a05187a285918375a174a140a19381745182a075a871a85187a0879183708387a175a154a19381 box17503_14_gram668_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x934242a1a2913291938121a0321021a99276a285728597a491a491a2a251a92182a042a021a09276a28572859184a97475a1978184a082a05187a285918375a174a140a19381745182a075a871a8 box17503_14_gram668_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x934242a1a2913291938121a0321021a99276a285728597a491a491a2a251a92182a042a021a09276a28572859184a97475a1978184a082a05187a2859183 box17503_14_gram668_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x934242a1a2913291938121a0321021a99276a285728597a491a491a2a251a92182a042a021a09276a28572859184 box17503_14_gram668_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x934242a1a2913291938121a0321021a99276a285728597a491a491a2a251 box17503_14_gram668_run40_eq (box17503_14_gram668_run48_eq))))))

def box17503_14_gram668 : Tree 11 := .close 55 0x934242a1a2913291938121a0321021a99276a285728597a491a491a2a251a92182a042a021a09276a28572859184a97475a1978184a082a05187a285918375a174a140a19381745182a075a871a85187a0879183708387a175a154a193814381a25151a8918487a384a1a381a081
private theorem box17503_14_gram668_checked : box17503_14_gram668.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram667_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram668_run (by decide +kernel)

private def box17503_14_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram667_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_14_gram669_run0 : Option (Grid 11) := box17503_14_gram669_run0Rows.map Grid.ofRows
private theorem box17503_14_gram669_run0_eq : (box17503_14_gram667_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_14_gram669_run0 := by decide +kernel

private theorem box17503_14_gram669_run : box17503_14_gram667_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_14_gram669_run0 :=
  box17503_14_gram669_run0_eq

private def box17503_14_gram669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram669_run0 0 0 8 10 (-65054350993799) false).map Grid.toRows)
private def box17503_14_gram669_left : Option (Grid 11) := box17503_14_gram669_leftRows.map Grid.ofRows
private theorem box17503_14_gram669_left_eq : splitChild? row17503Orientation.signs box17503_14_gram669_run0 0 0 8 10 (-65054350993799) false = box17503_14_gram669_left := by decide +kernel

private def box17503_14_gram669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram669_run0 0 0 8 10 (-65054350993799) true).map Grid.toRows)
private def box17503_14_gram669_right : Option (Grid 11) := box17503_14_gram669_rightRows.map Grid.ofRows
private theorem box17503_14_gram669_right_eq : splitChild? row17503Orientation.signs box17503_14_gram669_run0 0 0 8 10 (-65054350993799) true = box17503_14_gram669_right := by decide +kernel

private def box17503_14_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram669_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a042a0a285918340a1938182a075a8a0879183708387a175a19381a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_14_gram670_run0 : Option (Grid 11) := box17503_14_gram670_run0Rows.map Grid.ofRows
private theorem box17503_14_gram670_run0_eq : (box17503_14_gram669_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a042a0a285918340a1938182a075a8a0879183708387a175a19381a25151a8918487a384a1a381a081)) = box17503_14_gram670_run0 := by decide +kernel

private def box17503_14_gram670_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram670_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a042a0a285918340a1938182a075a8a0879183708387a175a1))).map Grid.toRows)
private def box17503_14_gram670_run8 : Option (Grid 11) := box17503_14_gram670_run8Rows.map Grid.ofRows
private theorem box17503_14_gram670_run8_eq : (box17503_14_gram670_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a042a0a285918340a1938182a075a8a0879183708387a175a1)) = box17503_14_gram670_run8 := by decide +kernel

private def box17503_14_gram670_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram670_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a042a0a285918340a1))).map Grid.toRows)
private def box17503_14_gram670_run16 : Option (Grid 11) := box17503_14_gram670_run16Rows.map Grid.ofRows
private theorem box17503_14_gram670_run16_eq : (box17503_14_gram670_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a042a0a285918340a1)) = box17503_14_gram670_run16 := by decide +kernel

private def box17503_14_gram670_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram670_run16.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_14_gram670_run24 : Option (Grid 11) := box17503_14_gram670_run24Rows.map Grid.ofRows
private theorem box17503_14_gram670_run24_eq : (box17503_14_gram670_run16.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_14_gram670_run24 := by decide +kernel

private theorem box17503_14_gram670_run : box17503_14_gram669_left.bind (run row17503Orientation.signs 30 0xa28582a0a28582a0a28582a0a28582a0a28582a042a0a285918340a1938182a075a8a0879183708387a175a19381a25151a8918487a384a1a381a081) = box17503_14_gram670_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa28582a0a28582a0a28582a0a28582a0a28582a042a0a285918340a1938182a075a8a0879183708387a175a19381a25151a8918487a384a1a381a081 box17503_14_gram670_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa28582a0a28582a0a28582a0a28582a0a28582a042a0a285918340a1938182a075a8a0879183708387a175a1 box17503_14_gram670_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a0a28582a0a28582a042a0a285918340a1 box17503_14_gram670_run16_eq (box17503_14_gram670_run24_eq)))

private def box17503_14_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram670_run24 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram670_left : Option (Grid 11) := box17503_14_gram670_leftRows.map Grid.ofRows
private theorem box17503_14_gram670_left_eq : splitChild? row17503Orientation.signs box17503_14_gram670_run24 0 0 1 8 (164730420639040) false = box17503_14_gram670_left := by decide +kernel

private def box17503_14_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram670_run24 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram670_right : Option (Grid 11) := box17503_14_gram670_rightRows.map Grid.ofRows
private theorem box17503_14_gram670_right_eq : splitChild? row17503Orientation.signs box17503_14_gram670_run24 0 0 1 8 (164730420639040) true = box17503_14_gram670_right := by decide +kernel

private def box17503_14_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram670_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a981a92121a021a94298a0879276a28572859184708387a184a192a1a9819781a081803182a021a0))).map Grid.toRows)
private def box17503_14_gram671_run0 : Option (Grid 11) := box17503_14_gram671_run0Rows.map Grid.ofRows
private theorem box17503_14_gram671_run0_eq : (box17503_14_gram670_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a981a92121a021a94298a0879276a28572859184708387a184a192a1a9819781a081803182a021a0)) = box17503_14_gram671_run0 := by decide +kernel

private def box17503_14_gram671_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram671_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a981a92121a021a94298a0879276a28572859184708387a1))).map Grid.toRows)
private def box17503_14_gram671_run8 : Option (Grid 11) := box17503_14_gram671_run8Rows.map Grid.ofRows
private theorem box17503_14_gram671_run8_eq : (box17503_14_gram671_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a981a92121a021a94298a0879276a28572859184708387a1)) = box17503_14_gram671_run8 := by decide +kernel

private def box17503_14_gram671_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram671_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a981a92121a021a9))).map Grid.toRows)
private def box17503_14_gram671_run16 : Option (Grid 11) := box17503_14_gram671_run16Rows.map Grid.ofRows
private theorem box17503_14_gram671_run16_eq : (box17503_14_gram671_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a981a92121a021a9)) = box17503_14_gram671_run16 := by decide +kernel

private theorem box17503_14_gram671_run : box17503_14_gram670_left.bind (run row17503Orientation.signs 24 0xa94292a142a1a291a981a92121a021a94298a0879276a28572859184708387a184a192a1a9819781a081803182a021a0) = box17503_14_gram671_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa94292a142a1a291a981a92121a021a94298a0879276a28572859184708387a184a192a1a9819781a081803182a021a0 box17503_14_gram671_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa94292a142a1a291a981a92121a021a94298a0879276a28572859184708387a1 box17503_14_gram671_run8_eq (box17503_14_gram671_run16_eq))

def box17503_14_gram671 : Tree 11 := .close 24 0xa94292a142a1a291a981a92121a021a94298a0879276a28572859184708387a184a192a1a9819781a081803182a021a0
private theorem box17503_14_gram671_checked : box17503_14_gram671.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram670_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram671_run (by decide +kernel)

private def box17503_14_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram670_right.bind (run row17503Orientation.signs 8 0x729192717251972121a921a772969276a285928591839543976254a192a1a981978193814381725182a021a053a851a8a2859184918384a1a3819381a081803182a0))).map Grid.toRows)
private def box17503_14_gram672_run0 : Option (Grid 11) := box17503_14_gram672_run0Rows.map Grid.ofRows
private theorem box17503_14_gram672_run0_eq : (box17503_14_gram670_right.bind (run row17503Orientation.signs 8 0x729192717251972121a921a772969276a285928591839543976254a192a1a981978193814381725182a021a053a851a8a2859184918384a1a3819381a081803182a0)) = box17503_14_gram672_run0 := by decide +kernel

private def box17503_14_gram672_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram672_run0.bind (run row17503Orientation.signs 8 0x729192717251972121a921a772969276a285928591839543976254a192a1a981978193814381725182a021a053a851a8a285))).map Grid.toRows)
private def box17503_14_gram672_run8 : Option (Grid 11) := box17503_14_gram672_run8Rows.map Grid.ofRows
private theorem box17503_14_gram672_run8_eq : (box17503_14_gram672_run0.bind (run row17503Orientation.signs 8 0x729192717251972121a921a772969276a285928591839543976254a192a1a981978193814381725182a021a053a851a8a285)) = box17503_14_gram672_run8 := by decide +kernel

private def box17503_14_gram672_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram672_run8.bind (run row17503Orientation.signs 8 0x729192717251972121a921a772969276a285928591839543976254a192a1a9819781))).map Grid.toRows)
private def box17503_14_gram672_run16 : Option (Grid 11) := box17503_14_gram672_run16Rows.map Grid.ofRows
private theorem box17503_14_gram672_run16_eq : (box17503_14_gram672_run8.bind (run row17503Orientation.signs 8 0x729192717251972121a921a772969276a285928591839543976254a192a1a9819781)) = box17503_14_gram672_run16 := by decide +kernel

private def box17503_14_gram672_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram672_run16.bind (run row17503Orientation.signs 8 0x729192717251972121a921a772969276a285))).map Grid.toRows)
private def box17503_14_gram672_run24 : Option (Grid 11) := box17503_14_gram672_run24Rows.map Grid.ofRows
private theorem box17503_14_gram672_run24_eq : (box17503_14_gram672_run16.bind (run row17503Orientation.signs 8 0x729192717251972121a921a772969276a285)) = box17503_14_gram672_run24 := by decide +kernel

private def box17503_14_gram672_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram672_run24.bind (run row17503Orientation.signs 1 0x7291))).map Grid.toRows)
private def box17503_14_gram672_run32 : Option (Grid 11) := box17503_14_gram672_run32Rows.map Grid.ofRows
private theorem box17503_14_gram672_run32_eq : (box17503_14_gram672_run24.bind (run row17503Orientation.signs 1 0x7291)) = box17503_14_gram672_run32 := by decide +kernel

private theorem box17503_14_gram672_run : box17503_14_gram670_right.bind (run row17503Orientation.signs 33 0x729192717251972121a921a772969276a285928591839543976254a192a1a981978193814381725182a021a053a851a8a2859184918384a1a3819381a081803182a0) = box17503_14_gram672_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x729192717251972121a921a772969276a285928591839543976254a192a1a981978193814381725182a021a053a851a8a2859184918384a1a3819381a081803182a0 box17503_14_gram672_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x729192717251972121a921a772969276a285928591839543976254a192a1a981978193814381725182a021a053a851a8a285 box17503_14_gram672_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x729192717251972121a921a772969276a285928591839543976254a192a1a9819781 box17503_14_gram672_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x729192717251972121a921a772969276a285 box17503_14_gram672_run24_eq (box17503_14_gram672_run32_eq))))

def box17503_14_gram672 : Tree 11 := .close 33 0x729192717251972121a921a772969276a285928591839543976254a192a1a981978193814381725182a021a053a851a8a2859184918384a1a3819381a081803182a0
private theorem box17503_14_gram672_checked : box17503_14_gram672.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram670_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram672_run (by decide +kernel)

def box17503_14_gram670 : Tree 11 := .split 30 0xa28582a0a28582a0a28582a0a28582a0a28582a042a0a285918340a1938182a075a8a0879183708387a175a19381a25151a8918487a384a1a381a081 1 8 (164730420639040) box17503_14_gram671 box17503_14_gram672
private theorem box17503_14_gram670_checked : box17503_14_gram670.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram669_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram670_run box17503_14_gram670_left_eq box17503_14_gram670_right_eq box17503_14_gram671_checked box17503_14_gram672_checked

private def box17503_14_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram669_right.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a0a9809276a285728591849084978184a082a0a28574a140a17451904182a075a871a8a0879183708387a175a154a193814081a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_14_gram673_run0 : Option (Grid 11) := box17503_14_gram673_run0Rows.map Grid.ofRows
private theorem box17503_14_gram673_run0_eq : (box17503_14_gram669_right.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a0a9809276a285728591849084978184a082a0a28574a140a17451904182a075a871a8a0879183708387a175a154a193814081a25151a8918487a384a1a381a081)) = box17503_14_gram673_run0 := by decide +kernel

private def box17503_14_gram673_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram673_run0.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a0a9809276a285728591849084978184a082a0a28574a140a17451904182a075a871a8a0879183708387a175a154a19381))).map Grid.toRows)
private def box17503_14_gram673_run8 : Option (Grid 11) := box17503_14_gram673_run8Rows.map Grid.ofRows
private theorem box17503_14_gram673_run8_eq : (box17503_14_gram673_run0.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a0a9809276a285728591849084978184a082a0a28574a140a17451904182a075a871a8a0879183708387a175a154a19381)) = box17503_14_gram673_run8 := by decide +kernel

private def box17503_14_gram673_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram673_run8.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a0a9809276a285728591849084978184a082a0a28574a140a17451904182a075a8))).map Grid.toRows)
private def box17503_14_gram673_run16 : Option (Grid 11) := box17503_14_gram673_run16Rows.map Grid.ofRows
private theorem box17503_14_gram673_run16_eq : (box17503_14_gram673_run8.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a0a9809276a285728591849084978184a082a0a28574a140a17451904182a075a8)) = box17503_14_gram673_run16 := by decide +kernel

private def box17503_14_gram673_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram673_run16.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a0a9809276a285728591849084978184a0))).map Grid.toRows)
private def box17503_14_gram673_run24 : Option (Grid 11) := box17503_14_gram673_run24Rows.map Grid.ofRows
private theorem box17503_14_gram673_run24_eq : (box17503_14_gram673_run16.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a0a9809276a285728591849084978184a0)) = box17503_14_gram673_run24 := by decide +kernel

private def box17503_14_gram673_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram673_run24.bind (run row17503Orientation.signs 5 0x729697a492a1a92121a0))).map Grid.toRows)
private def box17503_14_gram673_run32 : Option (Grid 11) := box17503_14_gram673_run32Rows.map Grid.ofRows
private theorem box17503_14_gram673_run32_eq : (box17503_14_gram673_run24.bind (run row17503Orientation.signs 5 0x729697a492a1a92121a0)) = box17503_14_gram673_run32 := by decide +kernel

private theorem box17503_14_gram673_run : box17503_14_gram669_right.bind (run row17503Orientation.signs 37 0x729697a492a1a92121a0a9809276a285728591849084978184a082a0a28574a140a17451904182a075a871a8a0879183708387a175a154a193814081a25151a8918487a384a1a381a081) = box17503_14_gram673_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x729697a492a1a92121a0a9809276a285728591849084978184a082a0a28574a140a17451904182a075a871a8a0879183708387a175a154a193814081a25151a8918487a384a1a381a081 box17503_14_gram673_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x729697a492a1a92121a0a9809276a285728591849084978184a082a0a28574a140a17451904182a075a871a8a0879183708387a175a154a19381 box17503_14_gram673_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x729697a492a1a92121a0a9809276a285728591849084978184a082a0a28574a140a17451904182a075a8 box17503_14_gram673_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x729697a492a1a92121a0a9809276a285728591849084978184a0 box17503_14_gram673_run24_eq (box17503_14_gram673_run32_eq))))

def box17503_14_gram673 : Tree 11 := .close 37 0x729697a492a1a92121a0a9809276a285728591849084978184a082a0a28574a140a17451904182a075a871a8a0879183708387a175a154a193814081a25151a8918487a384a1a381a081
private theorem box17503_14_gram673_checked : box17503_14_gram673.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram669_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram673_run (by decide +kernel)

def box17503_14_gram669 : Tree 11 := .split 1 0xa371 8 10 (-65054350993799) box17503_14_gram670 box17503_14_gram673
private theorem box17503_14_gram669_checked : box17503_14_gram669.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram667_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram669_run box17503_14_gram669_left_eq box17503_14_gram669_right_eq box17503_14_gram670_checked box17503_14_gram673_checked

def box17503_14_gram667 : Tree 11 := .split 5 0x518353a8a083a3818031 1 10 (89710961707705) box17503_14_gram668 box17503_14_gram669
private theorem box17503_14_gram667_checked : box17503_14_gram667.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram666_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram667_run box17503_14_gram667_left_eq box17503_14_gram667_right_eq box17503_14_gram668_checked box17503_14_gram669_checked

private def box17503_14_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram666_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_14_gram674_run0 : Option (Grid 11) := box17503_14_gram674_run0Rows.map Grid.ofRows
private theorem box17503_14_gram674_run0_eq : (box17503_14_gram666_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_14_gram674_run0 := by decide +kernel

private theorem box17503_14_gram674_run : box17503_14_gram666_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_14_gram674_run0 :=
  box17503_14_gram674_run0_eq

private def box17503_14_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram674_run0 0 0 1 10 (89710961707705) false).map Grid.toRows)
private def box17503_14_gram674_left : Option (Grid 11) := box17503_14_gram674_leftRows.map Grid.ofRows
private theorem box17503_14_gram674_left_eq : splitChild? row17503Orientation.signs box17503_14_gram674_run0 0 0 1 10 (89710961707705) false = box17503_14_gram674_left := by decide +kernel

private def box17503_14_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram674_run0 0 0 1 10 (89710961707705) true).map Grid.toRows)
private def box17503_14_gram674_right : Option (Grid 11) := box17503_14_gram674_rightRows.map Grid.ofRows
private theorem box17503_14_gram674_right_eq : splitChild? row17503Orientation.signs box17503_14_gram674_run0 0 0 1 10 (89710961707705) true = box17503_14_gram674_right := by decide +kernel

private theorem box17503_14_gram675_run : box17503_14_gram674_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram674_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram674_left

private def box17503_14_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram674_left 0 0 8 10 (-65054350993799) false).map Grid.toRows)
private def box17503_14_gram675_left : Option (Grid 11) := box17503_14_gram675_leftRows.map Grid.ofRows
private theorem box17503_14_gram675_left_eq : splitChild? row17503Orientation.signs box17503_14_gram674_left 0 0 8 10 (-65054350993799) false = box17503_14_gram675_left := by decide +kernel

private def box17503_14_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram674_left 0 0 8 10 (-65054350993799) true).map Grid.toRows)
private def box17503_14_gram675_right : Option (Grid 11) := box17503_14_gram675_rightRows.map Grid.ofRows
private theorem box17503_14_gram675_right_eq : splitChild? row17503Orientation.signs box17503_14_gram674_left 0 0 8 10 (-65054350993799) true = box17503_14_gram675_right := by decide +kernel

private def box17503_14_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram675_left.bind (run row17503Orientation.signs 7 0xa087708387a187a575a151a884a1))).map Grid.toRows)
private def box17503_14_gram676_run0 : Option (Grid 11) := box17503_14_gram676_run0Rows.map Grid.ofRows
private theorem box17503_14_gram676_run0_eq : (box17503_14_gram675_left.bind (run row17503Orientation.signs 7 0xa087708387a187a575a151a884a1)) = box17503_14_gram676_run0 := by decide +kernel

private theorem box17503_14_gram676_run : box17503_14_gram675_left.bind (run row17503Orientation.signs 7 0xa087708387a187a575a151a884a1) = box17503_14_gram676_run0 :=
  box17503_14_gram676_run0_eq

private def box17503_14_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram676_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram676_left : Option (Grid 11) := box17503_14_gram676_leftRows.map Grid.ofRows
private theorem box17503_14_gram676_left_eq : splitChild? row17503Orientation.signs box17503_14_gram676_run0 0 0 1 8 (188687280159868) false = box17503_14_gram676_left := by decide +kernel

private def box17503_14_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram676_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram676_right : Option (Grid 11) := box17503_14_gram676_rightRows.map Grid.ofRows
private theorem box17503_14_gram676_right_eq : splitChild? row17503Orientation.signs box17503_14_gram676_run0 0 0 1 8 (188687280159868) true = box17503_14_gram676_right := by decide +kernel

private def box17503_14_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram676_left.bind (run row17503Orientation.signs 8 0x9183934242a1425121a0321021a942989276a2859285728597a1978182a09183954375a154a1a9814381a251215075a853a851a850a8a08793849184708387a184a1a3814381a0818031))).map Grid.toRows)
private def box17503_14_gram677_run0 : Option (Grid 11) := box17503_14_gram677_run0Rows.map Grid.ofRows
private theorem box17503_14_gram677_run0_eq : (box17503_14_gram676_left.bind (run row17503Orientation.signs 8 0x9183934242a1425121a0321021a942989276a2859285728597a1978182a09183954375a154a1a9814381a251215075a853a851a850a8a08793849184708387a184a1a3814381a0818031)) = box17503_14_gram677_run0 := by decide +kernel

private def box17503_14_gram677_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram677_run0.bind (run row17503Orientation.signs 8 0x9183934242a1425121a0321021a942989276a2859285728597a1978182a09183954375a154a1a9814381a251215075a853a851a850a8a0879384))).map Grid.toRows)
private def box17503_14_gram677_run8 : Option (Grid 11) := box17503_14_gram677_run8Rows.map Grid.ofRows
private theorem box17503_14_gram677_run8_eq : (box17503_14_gram677_run0.bind (run row17503Orientation.signs 8 0x9183934242a1425121a0321021a942989276a2859285728597a1978182a09183954375a154a1a9814381a251215075a853a851a850a8a0879384)) = box17503_14_gram677_run8 := by decide +kernel

private def box17503_14_gram677_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram677_run8.bind (run row17503Orientation.signs 8 0x9183934242a1425121a0321021a942989276a2859285728597a1978182a09183954375a154a1a9814381))).map Grid.toRows)
private def box17503_14_gram677_run16 : Option (Grid 11) := box17503_14_gram677_run16Rows.map Grid.ofRows
private theorem box17503_14_gram677_run16_eq : (box17503_14_gram677_run8.bind (run row17503Orientation.signs 8 0x9183934242a1425121a0321021a942989276a2859285728597a1978182a09183954375a154a1a9814381)) = box17503_14_gram677_run16 := by decide +kernel

private def box17503_14_gram677_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram677_run16.bind (run row17503Orientation.signs 8 0x9183934242a1425121a0321021a942989276a2859285728597a1))).map Grid.toRows)
private def box17503_14_gram677_run24 : Option (Grid 11) := box17503_14_gram677_run24Rows.map Grid.ofRows
private theorem box17503_14_gram677_run24_eq : (box17503_14_gram677_run16.bind (run row17503Orientation.signs 8 0x9183934242a1425121a0321021a942989276a2859285728597a1)) = box17503_14_gram677_run24 := by decide +kernel

private def box17503_14_gram677_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram677_run24.bind (run row17503Orientation.signs 5 0x9183934242a1425121a0))).map Grid.toRows)
private def box17503_14_gram677_run32 : Option (Grid 11) := box17503_14_gram677_run32Rows.map Grid.ofRows
private theorem box17503_14_gram677_run32_eq : (box17503_14_gram677_run24.bind (run row17503Orientation.signs 5 0x9183934242a1425121a0)) = box17503_14_gram677_run32 := by decide +kernel

private theorem box17503_14_gram677_run : box17503_14_gram676_left.bind (run row17503Orientation.signs 37 0x9183934242a1425121a0321021a942989276a2859285728597a1978182a09183954375a154a1a9814381a251215075a853a851a850a8a08793849184708387a184a1a3814381a0818031) = box17503_14_gram677_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x9183934242a1425121a0321021a942989276a2859285728597a1978182a09183954375a154a1a9814381a251215075a853a851a850a8a08793849184708387a184a1a3814381a0818031 box17503_14_gram677_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x9183934242a1425121a0321021a942989276a2859285728597a1978182a09183954375a154a1a9814381a251215075a853a851a850a8a0879384 box17503_14_gram677_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x9183934242a1425121a0321021a942989276a2859285728597a1978182a09183954375a154a1a9814381 box17503_14_gram677_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x9183934242a1425121a0321021a942989276a2859285728597a1 box17503_14_gram677_run24_eq (box17503_14_gram677_run32_eq))))

def box17503_14_gram677 : Tree 11 := .close 37 0x9183934242a1425121a0321021a942989276a2859285728597a1978182a09183954375a154a1a9814381a251215075a853a851a850a8a08793849184708387a184a1a3814381a0818031
private theorem box17503_14_gram677_checked : box17503_14_gram677.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram676_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram677_run (by decide +kernel)

private def box17503_14_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram676_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a251215051a850a8a0818031))).map Grid.toRows)
private def box17503_14_gram678_run0 : Option (Grid 11) := box17503_14_gram678_run0Rows.map Grid.ofRows
private theorem box17503_14_gram678_run0_eq : (box17503_14_gram676_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a251215051a850a8a0818031)) = box17503_14_gram678_run0 := by decide +kernel

private def box17503_14_gram678_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram678_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_14_gram678_run8 : Option (Grid 11) := box17503_14_gram678_run8Rows.map Grid.ofRows
private theorem box17503_14_gram678_run8_eq : (box17503_14_gram678_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0)) = box17503_14_gram678_run8 := by decide +kernel

private theorem box17503_14_gram678_run : box17503_14_gram676_right.bind (run row17503Orientation.signs 16 0xa28582a0a28582a0a28582a0a28582a0a28582a0a251215051a850a8a0818031) = box17503_14_gram678_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a251215051a850a8a0818031 box17503_14_gram678_run0_eq (box17503_14_gram678_run8_eq)

private def box17503_14_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram678_run8 0 0 1 10 (83546809029228) false).map Grid.toRows)
private def box17503_14_gram678_left : Option (Grid 11) := box17503_14_gram678_leftRows.map Grid.ofRows
private theorem box17503_14_gram678_left_eq : splitChild? row17503Orientation.signs box17503_14_gram678_run8 0 0 1 10 (83546809029228) false = box17503_14_gram678_left := by decide +kernel

private def box17503_14_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram678_run8 0 0 1 10 (83546809029228) true).map Grid.toRows)
private def box17503_14_gram678_right : Option (Grid 11) := box17503_14_gram678_rightRows.map Grid.ofRows
private theorem box17503_14_gram678_right_eq : splitChild? row17503Orientation.signs box17503_14_gram678_run8 0 0 1 10 (83546809029228) true = box17503_14_gram678_right := by decide +kernel

private def box17503_14_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram678_left.bind (run row17503Orientation.signs 8 0x927697a192a1a981a251725121a0918475a184a1a081))).map Grid.toRows)
private def box17503_14_gram679_run0 : Option (Grid 11) := box17503_14_gram679_run0Rows.map Grid.ofRows
private theorem box17503_14_gram679_run0_eq : (box17503_14_gram678_left.bind (run row17503Orientation.signs 8 0x927697a192a1a981a251725121a0918475a184a1a081)) = box17503_14_gram679_run0 := by decide +kernel

private def box17503_14_gram679_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram679_run0.bind (run row17503Orientation.signs 3 0x927697a192a1))).map Grid.toRows)
private def box17503_14_gram679_run8 : Option (Grid 11) := box17503_14_gram679_run8Rows.map Grid.ofRows
private theorem box17503_14_gram679_run8_eq : (box17503_14_gram679_run0.bind (run row17503Orientation.signs 3 0x927697a192a1)) = box17503_14_gram679_run8 := by decide +kernel

private theorem box17503_14_gram679_run : box17503_14_gram678_left.bind (run row17503Orientation.signs 11 0x927697a192a1a981a251725121a0918475a184a1a081) = box17503_14_gram679_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x927697a192a1a981a251725121a0918475a184a1a081 box17503_14_gram679_run0_eq (box17503_14_gram679_run8_eq)

def box17503_14_gram679 : Tree 11 := .close 11 0x927697a192a1a981a251725121a0918475a184a1a081
private theorem box17503_14_gram679_checked : box17503_14_gram679.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram678_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram679_run (by decide +kernel)

private def box17503_14_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram678_right.bind (run row17503Orientation.signs 8 0x927697a192a17251a94121a091a851a8a285918484a1a08182a0))).map Grid.toRows)
private def box17503_14_gram680_run0 : Option (Grid 11) := box17503_14_gram680_run0Rows.map Grid.ofRows
private theorem box17503_14_gram680_run0_eq : (box17503_14_gram678_right.bind (run row17503Orientation.signs 8 0x927697a192a17251a94121a091a851a8a285918484a1a08182a0)) = box17503_14_gram680_run0 := by decide +kernel

private def box17503_14_gram680_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram680_run0.bind (run row17503Orientation.signs 5 0x927697a192a17251a941))).map Grid.toRows)
private def box17503_14_gram680_run8 : Option (Grid 11) := box17503_14_gram680_run8Rows.map Grid.ofRows
private theorem box17503_14_gram680_run8_eq : (box17503_14_gram680_run0.bind (run row17503Orientation.signs 5 0x927697a192a17251a941)) = box17503_14_gram680_run8 := by decide +kernel

private theorem box17503_14_gram680_run : box17503_14_gram678_right.bind (run row17503Orientation.signs 13 0x927697a192a17251a94121a091a851a8a285918484a1a08182a0) = box17503_14_gram680_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x927697a192a17251a94121a091a851a8a285918484a1a08182a0 box17503_14_gram680_run0_eq (box17503_14_gram680_run8_eq)

def box17503_14_gram680 : Tree 11 := .close 13 0x927697a192a17251a94121a091a851a8a285918484a1a08182a0
private theorem box17503_14_gram680_checked : box17503_14_gram680.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram678_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram680_run (by decide +kernel)

def box17503_14_gram678 : Tree 11 := .split 16 0xa28582a0a28582a0a28582a0a28582a0a28582a0a251215051a850a8a0818031 1 10 (83546809029228) box17503_14_gram679 box17503_14_gram680
private theorem box17503_14_gram678_checked : box17503_14_gram678.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram676_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram678_run box17503_14_gram678_left_eq box17503_14_gram678_right_eq box17503_14_gram679_checked box17503_14_gram680_checked

def box17503_14_gram676 : Tree 11 := .split 7 0xa087708387a187a575a151a884a1 1 8 (188687280159868) box17503_14_gram677 box17503_14_gram678
private theorem box17503_14_gram676_checked : box17503_14_gram676.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram675_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram676_run box17503_14_gram676_left_eq box17503_14_gram676_right_eq box17503_14_gram677_checked box17503_14_gram678_checked

private def box17503_14_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram675_right.bind (run row17503Orientation.signs 8 0xa087708387a5918375a151a8918484a1))).map Grid.toRows)
private def box17503_14_gram681_run0 : Option (Grid 11) := box17503_14_gram681_run0Rows.map Grid.ofRows
private theorem box17503_14_gram681_run0_eq : (box17503_14_gram675_right.bind (run row17503Orientation.signs 8 0xa087708387a5918375a151a8918484a1)) = box17503_14_gram681_run0 := by decide +kernel

private theorem box17503_14_gram681_run : box17503_14_gram675_right.bind (run row17503Orientation.signs 8 0xa087708387a5918375a151a8918484a1) = box17503_14_gram681_run0 :=
  box17503_14_gram681_run0_eq

private def box17503_14_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram681_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram681_left : Option (Grid 11) := box17503_14_gram681_leftRows.map Grid.ofRows
private theorem box17503_14_gram681_left_eq : splitChild? row17503Orientation.signs box17503_14_gram681_run0 0 0 1 8 (188687280159868) false = box17503_14_gram681_left := by decide +kernel

private def box17503_14_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram681_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram681_right : Option (Grid 11) := box17503_14_gram681_rightRows.map Grid.ofRows
private theorem box17503_14_gram681_right_eq : splitChild? row17503Orientation.signs box17503_14_gram681_run0 0 0 1 8 (188687280159868) true = box17503_14_gram681_right := by decide +kernel

private def box17503_14_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram681_left.bind (run row17503Orientation.signs 8 0x8094905292a140a121a09276954354a1a981978193814381a25172519031215075a853a871a851a850a8a08791849183708387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_14_gram682_run0 : Option (Grid 11) := box17503_14_gram682_run0Rows.map Grid.ofRows
private theorem box17503_14_gram682_run0_eq : (box17503_14_gram681_left.bind (run row17503Orientation.signs 8 0x8094905292a140a121a09276954354a1a981978193814381a25172519031215075a853a871a851a850a8a08791849183708387a184a1a3819381a0818031)) = box17503_14_gram682_run0 := by decide +kernel

private def box17503_14_gram682_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram682_run0.bind (run row17503Orientation.signs 8 0x8094905292a140a121a09276954354a1a981978193814381a25172519031215075a853a871a851a850a8a0879184))).map Grid.toRows)
private def box17503_14_gram682_run8 : Option (Grid 11) := box17503_14_gram682_run8Rows.map Grid.ofRows
private theorem box17503_14_gram682_run8_eq : (box17503_14_gram682_run0.bind (run row17503Orientation.signs 8 0x8094905292a140a121a09276954354a1a981978193814381a25172519031215075a853a871a851a850a8a0879184)) = box17503_14_gram682_run8 := by decide +kernel

private def box17503_14_gram682_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram682_run8.bind (run row17503Orientation.signs 8 0x8094905292a140a121a09276954354a1a981978193814381a25172519031))).map Grid.toRows)
private def box17503_14_gram682_run16 : Option (Grid 11) := box17503_14_gram682_run16Rows.map Grid.ofRows
private theorem box17503_14_gram682_run16_eq : (box17503_14_gram682_run8.bind (run row17503Orientation.signs 8 0x8094905292a140a121a09276954354a1a981978193814381a25172519031)) = box17503_14_gram682_run16 := by decide +kernel

private def box17503_14_gram682_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram682_run16.bind (run row17503Orientation.signs 7 0x8094905292a140a121a092769543))).map Grid.toRows)
private def box17503_14_gram682_run24 : Option (Grid 11) := box17503_14_gram682_run24Rows.map Grid.ofRows
private theorem box17503_14_gram682_run24_eq : (box17503_14_gram682_run16.bind (run row17503Orientation.signs 7 0x8094905292a140a121a092769543)) = box17503_14_gram682_run24 := by decide +kernel

private theorem box17503_14_gram682_run : box17503_14_gram681_left.bind (run row17503Orientation.signs 31 0x8094905292a140a121a09276954354a1a981978193814381a25172519031215075a853a871a851a850a8a08791849183708387a184a1a3819381a0818031) = box17503_14_gram682_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x8094905292a140a121a09276954354a1a981978193814381a25172519031215075a853a871a851a850a8a08791849183708387a184a1a3819381a0818031 box17503_14_gram682_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x8094905292a140a121a09276954354a1a981978193814381a25172519031215075a853a871a851a850a8a0879184 box17503_14_gram682_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x8094905292a140a121a09276954354a1a981978193814381a25172519031 box17503_14_gram682_run16_eq (box17503_14_gram682_run24_eq)))

def box17503_14_gram682 : Tree 11 := .close 31 0x8094905292a140a121a09276954354a1a981978193814381a25172519031215075a853a871a851a850a8a08791849183708387a184a1a3819381a0818031
private theorem box17503_14_gram682_checked : box17503_14_gram682.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram681_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram682_run (by decide +kernel)

private def box17503_14_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram681_right.bind (run row17503Orientation.signs 8 0x9183903151a870a89384918484a14381a0818031))).map Grid.toRows)
private def box17503_14_gram683_run0 : Option (Grid 11) := box17503_14_gram683_run0Rows.map Grid.ofRows
private theorem box17503_14_gram683_run0_eq : (box17503_14_gram681_right.bind (run row17503Orientation.signs 8 0x9183903151a870a89384918484a14381a0818031)) = box17503_14_gram683_run0 := by decide +kernel

private def box17503_14_gram683_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram683_run0.bind (run row17503Orientation.signs 2 0x91839031))).map Grid.toRows)
private def box17503_14_gram683_run8 : Option (Grid 11) := box17503_14_gram683_run8Rows.map Grid.ofRows
private theorem box17503_14_gram683_run8_eq : (box17503_14_gram683_run0.bind (run row17503Orientation.signs 2 0x91839031)) = box17503_14_gram683_run8 := by decide +kernel

private theorem box17503_14_gram683_run : box17503_14_gram681_right.bind (run row17503Orientation.signs 10 0x9183903151a870a89384918484a14381a0818031) = box17503_14_gram683_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x9183903151a870a89384918484a14381a0818031 box17503_14_gram683_run0_eq (box17503_14_gram683_run8_eq)

private def box17503_14_gram683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram683_run8 0 0 1 10 (83546809029228) false).map Grid.toRows)
private def box17503_14_gram683_left : Option (Grid 11) := box17503_14_gram683_leftRows.map Grid.ofRows
private theorem box17503_14_gram683_left_eq : splitChild? row17503Orientation.signs box17503_14_gram683_run8 0 0 1 10 (83546809029228) false = box17503_14_gram683_left := by decide +kernel

private def box17503_14_gram683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram683_run8 0 0 1 10 (83546809029228) true).map Grid.toRows)
private def box17503_14_gram683_right : Option (Grid 11) := box17503_14_gram683_rightRows.map Grid.ofRows
private theorem box17503_14_gram683_right_eq : splitChild? row17503Orientation.signs box17503_14_gram683_run8 0 0 1 10 (83546809029228) true = box17503_14_gram683_right := by decide +kernel

private def box17503_14_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram683_left.bind (run row17503Orientation.signs 8 0x943242a1a291a2514251a94193212130321021a99276918397a14381a2517251a941215051a850a8a08793849184918387a175a184a154a19381a081))).map Grid.toRows)
private def box17503_14_gram684_run0 : Option (Grid 11) := box17503_14_gram684_run0Rows.map Grid.ofRows
private theorem box17503_14_gram684_run0_eq : (box17503_14_gram683_left.bind (run row17503Orientation.signs 8 0x943242a1a291a2514251a94193212130321021a99276918397a14381a2517251a941215051a850a8a08793849184918387a175a184a154a19381a081)) = box17503_14_gram684_run0 := by decide +kernel

private def box17503_14_gram684_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram684_run0.bind (run row17503Orientation.signs 8 0x943242a1a291a2514251a94193212130321021a99276918397a14381a2517251a941215051a850a8a0879384))).map Grid.toRows)
private def box17503_14_gram684_run8 : Option (Grid 11) := box17503_14_gram684_run8Rows.map Grid.ofRows
private theorem box17503_14_gram684_run8_eq : (box17503_14_gram684_run0.bind (run row17503Orientation.signs 8 0x943242a1a291a2514251a94193212130321021a99276918397a14381a2517251a941215051a850a8a0879384)) = box17503_14_gram684_run8 := by decide +kernel

private def box17503_14_gram684_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram684_run8.bind (run row17503Orientation.signs 8 0x943242a1a291a2514251a94193212130321021a99276918397a14381))).map Grid.toRows)
private def box17503_14_gram684_run16 : Option (Grid 11) := box17503_14_gram684_run16Rows.map Grid.ofRows
private theorem box17503_14_gram684_run16_eq : (box17503_14_gram684_run8.bind (run row17503Orientation.signs 8 0x943242a1a291a2514251a94193212130321021a99276918397a14381)) = box17503_14_gram684_run16 := by decide +kernel

private def box17503_14_gram684_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram684_run16.bind (run row17503Orientation.signs 6 0x943242a1a291a2514251a941))).map Grid.toRows)
private def box17503_14_gram684_run24 : Option (Grid 11) := box17503_14_gram684_run24Rows.map Grid.ofRows
private theorem box17503_14_gram684_run24_eq : (box17503_14_gram684_run16.bind (run row17503Orientation.signs 6 0x943242a1a291a2514251a941)) = box17503_14_gram684_run24 := by decide +kernel

private theorem box17503_14_gram684_run : box17503_14_gram683_left.bind (run row17503Orientation.signs 30 0x943242a1a291a2514251a94193212130321021a99276918397a14381a2517251a941215051a850a8a08793849184918387a175a184a154a19381a081) = box17503_14_gram684_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x943242a1a291a2514251a94193212130321021a99276918397a14381a2517251a941215051a850a8a08793849184918387a175a184a154a19381a081 box17503_14_gram684_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x943242a1a291a2514251a94193212130321021a99276918397a14381a2517251a941215051a850a8a0879384 box17503_14_gram684_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x943242a1a291a2514251a94193212130321021a99276918397a14381 box17503_14_gram684_run16_eq (box17503_14_gram684_run24_eq)))

def box17503_14_gram684 : Tree 11 := .close 30 0x943242a1a291a2514251a94193212130321021a99276918397a14381a2517251a941215051a850a8a08793849184918387a175a184a154a19381a081
private theorem box17503_14_gram684_checked : box17503_14_gram684.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram683_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram684_run (by decide +kernel)

private def box17503_14_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram683_right.bind (run row17503Orientation.signs 8 0x8094905292a1a251a94121a092769183954397a14381a2517251a941215053a851a850a89384918484a154a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram685_run0 : Option (Grid 11) := box17503_14_gram685_run0Rows.map Grid.ofRows
private theorem box17503_14_gram685_run0_eq : (box17503_14_gram683_right.bind (run row17503Orientation.signs 8 0x8094905292a1a251a94121a092769183954397a14381a2517251a941215053a851a850a89384918484a154a140a1a381a081)) = box17503_14_gram685_run0 := by decide +kernel

private def box17503_14_gram685_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram685_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a251a94121a092769183954397a14381a2517251a941215053a851a8))).map Grid.toRows)
private def box17503_14_gram685_run8 : Option (Grid 11) := box17503_14_gram685_run8Rows.map Grid.ofRows
private theorem box17503_14_gram685_run8_eq : (box17503_14_gram685_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a251a94121a092769183954397a14381a2517251a941215053a851a8)) = box17503_14_gram685_run8 := by decide +kernel

private def box17503_14_gram685_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram685_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a251a94121a0927691839543))).map Grid.toRows)
private def box17503_14_gram685_run16 : Option (Grid 11) := box17503_14_gram685_run16Rows.map Grid.ofRows
private theorem box17503_14_gram685_run16_eq : (box17503_14_gram685_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a251a94121a0927691839543)) = box17503_14_gram685_run16 := by decide +kernel

private def box17503_14_gram685_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram685_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_14_gram685_run24 : Option (Grid 11) := box17503_14_gram685_run24Rows.map Grid.ofRows
private theorem box17503_14_gram685_run24_eq : (box17503_14_gram685_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_14_gram685_run24 := by decide +kernel

private theorem box17503_14_gram685_run : box17503_14_gram683_right.bind (run row17503Orientation.signs 25 0x8094905292a1a251a94121a092769183954397a14381a2517251a941215053a851a850a89384918484a154a140a1a381a081) = box17503_14_gram685_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x8094905292a1a251a94121a092769183954397a14381a2517251a941215053a851a850a89384918484a154a140a1a381a081 box17503_14_gram685_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x8094905292a1a251a94121a092769183954397a14381a2517251a941215053a851a8 box17503_14_gram685_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x8094905292a1a251a94121a0927691839543 box17503_14_gram685_run16_eq (box17503_14_gram685_run24_eq)))

def box17503_14_gram685 : Tree 11 := .close 25 0x8094905292a1a251a94121a092769183954397a14381a2517251a941215053a851a850a89384918484a154a140a1a381a081
private theorem box17503_14_gram685_checked : box17503_14_gram685.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram683_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram685_run (by decide +kernel)

def box17503_14_gram683 : Tree 11 := .split 10 0x9183903151a870a89384918484a14381a0818031 1 10 (83546809029228) box17503_14_gram684 box17503_14_gram685
private theorem box17503_14_gram683_checked : box17503_14_gram683.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram681_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram683_run box17503_14_gram683_left_eq box17503_14_gram683_right_eq box17503_14_gram684_checked box17503_14_gram685_checked

def box17503_14_gram681 : Tree 11 := .split 8 0xa087708387a5918375a151a8918484a1 1 8 (188687280159868) box17503_14_gram682 box17503_14_gram683
private theorem box17503_14_gram681_checked : box17503_14_gram681.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram675_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram681_run box17503_14_gram681_left_eq box17503_14_gram681_right_eq box17503_14_gram682_checked box17503_14_gram683_checked

def box17503_14_gram675 : Tree 11 := .split 0 0x0 8 10 (-65054350993799) box17503_14_gram676 box17503_14_gram681
private theorem box17503_14_gram675_checked : box17503_14_gram675.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram674_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram675_run box17503_14_gram675_left_eq box17503_14_gram675_right_eq box17503_14_gram676_checked box17503_14_gram681_checked

private def box17503_14_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram674_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_14_gram686_run0 : Option (Grid 11) := box17503_14_gram686_run0Rows.map Grid.ofRows
private theorem box17503_14_gram686_run0_eq : (box17503_14_gram674_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_14_gram686_run0 := by decide +kernel

private theorem box17503_14_gram686_run : box17503_14_gram674_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_14_gram686_run0 :=
  box17503_14_gram686_run0_eq

private def box17503_14_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram686_run0 0 0 8 10 (-65054350993799) false).map Grid.toRows)
private def box17503_14_gram686_left : Option (Grid 11) := box17503_14_gram686_leftRows.map Grid.ofRows
private theorem box17503_14_gram686_left_eq : splitChild? row17503Orientation.signs box17503_14_gram686_run0 0 0 8 10 (-65054350993799) false = box17503_14_gram686_left := by decide +kernel

private def box17503_14_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram686_run0 0 0 8 10 (-65054350993799) true).map Grid.toRows)
private def box17503_14_gram686_right : Option (Grid 11) := box17503_14_gram686_rightRows.map Grid.ofRows
private theorem box17503_14_gram686_right_eq : splitChild? row17503Orientation.signs box17503_14_gram686_run0 0 0 8 10 (-65054350993799) true = box17503_14_gram686_right := by decide +kernel

private def box17503_14_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram686_left.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_14_gram687_run0 : Option (Grid 11) := box17503_14_gram687_run0Rows.map Grid.ofRows
private theorem box17503_14_gram687_run0_eq : (box17503_14_gram686_left.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_14_gram687_run0 := by decide +kernel

private theorem box17503_14_gram687_run : box17503_14_gram686_left.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_14_gram687_run0 :=
  box17503_14_gram687_run0_eq

private def box17503_14_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram687_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram687_left : Option (Grid 11) := box17503_14_gram687_leftRows.map Grid.ofRows
private theorem box17503_14_gram687_left_eq : splitChild? row17503Orientation.signs box17503_14_gram687_run0 0 0 1 8 (188687280159868) false = box17503_14_gram687_left := by decide +kernel

private def box17503_14_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram687_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram687_right : Option (Grid 11) := box17503_14_gram687_rightRows.map Grid.ofRows
private theorem box17503_14_gram687_right_eq : splitChild? row17503Orientation.signs box17503_14_gram687_run0 0 0 1 8 (188687280159868) true = box17503_14_gram687_right := by decide +kernel

private def box17503_14_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram687_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25151a8a0818031))).map Grid.toRows)
private def box17503_14_gram688_run0 : Option (Grid 11) := box17503_14_gram688_run0Rows.map Grid.ofRows
private theorem box17503_14_gram688_run0_eq : (box17503_14_gram687_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25151a8a0818031)) = box17503_14_gram688_run0 := by decide +kernel

private theorem box17503_14_gram688_run : box17503_14_gram687_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25151a8a0818031) = box17503_14_gram688_run0 :=
  box17503_14_gram688_run0_eq

private def box17503_14_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram688_run0 0 0 1 10 (95875114386181) false).map Grid.toRows)
private def box17503_14_gram688_left : Option (Grid 11) := box17503_14_gram688_leftRows.map Grid.ofRows
private theorem box17503_14_gram688_left_eq : splitChild? row17503Orientation.signs box17503_14_gram688_run0 0 0 1 10 (95875114386181) false = box17503_14_gram688_left := by decide +kernel

private def box17503_14_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram688_run0 0 0 1 10 (95875114386181) true).map Grid.toRows)
private def box17503_14_gram688_right : Option (Grid 11) := box17503_14_gram688_rightRows.map Grid.ofRows
private theorem box17503_14_gram688_right_eq : splitChild? row17503Orientation.signs box17503_14_gram688_run0 0 0 1 10 (95875114386181) true = box17503_14_gram688_right := by decide +kernel

private def box17503_14_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram688_left.bind (run row17503Orientation.signs 8 0x927697a192a1a9817251a285918475a184a182a021a0))).map Grid.toRows)
private def box17503_14_gram689_run0 : Option (Grid 11) := box17503_14_gram689_run0Rows.map Grid.ofRows
private theorem box17503_14_gram689_run0_eq : (box17503_14_gram688_left.bind (run row17503Orientation.signs 8 0x927697a192a1a9817251a285918475a184a182a021a0)) = box17503_14_gram689_run0 := by decide +kernel

private def box17503_14_gram689_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram689_run0.bind (run row17503Orientation.signs 3 0x927697a192a1))).map Grid.toRows)
private def box17503_14_gram689_run8 : Option (Grid 11) := box17503_14_gram689_run8Rows.map Grid.ofRows
private theorem box17503_14_gram689_run8_eq : (box17503_14_gram689_run0.bind (run row17503Orientation.signs 3 0x927697a192a1)) = box17503_14_gram689_run8 := by decide +kernel

private theorem box17503_14_gram689_run : box17503_14_gram688_left.bind (run row17503Orientation.signs 11 0x927697a192a1a9817251a285918475a184a182a021a0) = box17503_14_gram689_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x927697a192a1a9817251a285918475a184a182a021a0 box17503_14_gram689_run0_eq (box17503_14_gram689_run8_eq)

def box17503_14_gram689 : Tree 11 := .close 11 0x927697a192a1a9817251a285918475a184a182a021a0
private theorem box17503_14_gram689_checked : box17503_14_gram689.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram688_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram689_run (by decide +kernel)

private def box17503_14_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram688_right.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a0a285918475a184a1a08182a0))).map Grid.toRows)
private def box17503_14_gram690_run0 : Option (Grid 11) := box17503_14_gram690_run0Rows.map Grid.ofRows
private theorem box17503_14_gram690_run0_eq : (box17503_14_gram688_right.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a0a285918475a184a1a08182a0)) = box17503_14_gram690_run0 := by decide +kernel

private def box17503_14_gram690_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram690_run0.bind (run row17503Orientation.signs 4 0x927697a192a1a981))).map Grid.toRows)
private def box17503_14_gram690_run8 : Option (Grid 11) := box17503_14_gram690_run8Rows.map Grid.ofRows
private theorem box17503_14_gram690_run8_eq : (box17503_14_gram690_run0.bind (run row17503Orientation.signs 4 0x927697a192a1a981)) = box17503_14_gram690_run8 := by decide +kernel

private theorem box17503_14_gram690_run : box17503_14_gram688_right.bind (run row17503Orientation.signs 12 0x927697a192a1a981725121a0a285918475a184a1a08182a0) = box17503_14_gram690_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x927697a192a1a981725121a0a285918475a184a1a08182a0 box17503_14_gram690_run0_eq (box17503_14_gram690_run8_eq)

def box17503_14_gram690 : Tree 11 := .close 12 0x927697a192a1a981725121a0a285918475a184a1a08182a0
private theorem box17503_14_gram690_checked : box17503_14_gram690.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram688_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram690_run (by decide +kernel)

def box17503_14_gram688 : Tree 11 := .split 8 0xa28582a0a28582a0a25151a8a0818031 1 10 (95875114386181) box17503_14_gram689 box17503_14_gram690
private theorem box17503_14_gram688_checked : box17503_14_gram688.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram687_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram688_run box17503_14_gram688_left_eq box17503_14_gram688_right_eq box17503_14_gram689_checked box17503_14_gram690_checked

private def box17503_14_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram687_right.bind (run row17503Orientation.signs 8 0x4381a2519031215091a851a850a89384918484a14381a0818031))).map Grid.toRows)
private def box17503_14_gram691_run0 : Option (Grid 11) := box17503_14_gram691_run0Rows.map Grid.ofRows
private theorem box17503_14_gram691_run0_eq : (box17503_14_gram687_right.bind (run row17503Orientation.signs 8 0x4381a2519031215091a851a850a89384918484a14381a0818031)) = box17503_14_gram691_run0 := by decide +kernel

private def box17503_14_gram691_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram691_run0.bind (run row17503Orientation.signs 5 0x4381a2519031215091a8))).map Grid.toRows)
private def box17503_14_gram691_run8 : Option (Grid 11) := box17503_14_gram691_run8Rows.map Grid.ofRows
private theorem box17503_14_gram691_run8_eq : (box17503_14_gram691_run0.bind (run row17503Orientation.signs 5 0x4381a2519031215091a8)) = box17503_14_gram691_run8 := by decide +kernel

private theorem box17503_14_gram691_run : box17503_14_gram687_right.bind (run row17503Orientation.signs 13 0x4381a2519031215091a851a850a89384918484a14381a0818031) = box17503_14_gram691_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x4381a2519031215091a851a850a89384918484a14381a0818031 box17503_14_gram691_run0_eq (box17503_14_gram691_run8_eq)

private def box17503_14_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram691_run8 0 0 1 10 (95875114386181) false).map Grid.toRows)
private def box17503_14_gram691_left : Option (Grid 11) := box17503_14_gram691_leftRows.map Grid.ofRows
private theorem box17503_14_gram691_left_eq : splitChild? row17503Orientation.signs box17503_14_gram691_run8 0 0 1 10 (95875114386181) false = box17503_14_gram691_left := by decide +kernel

private def box17503_14_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram691_run8 0 0 1 10 (95875114386181) true).map Grid.toRows)
private def box17503_14_gram691_right : Option (Grid 11) := box17503_14_gram691_rightRows.map Grid.ofRows
private theorem box17503_14_gram691_right_eq : splitChild? row17503Orientation.signs box17503_14_gram691_run8 0 0 1 10 (95875114386181) true = box17503_14_gram691_right := by decide +kernel

private def box17503_14_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram691_left.bind (run row17503Orientation.signs 8 0x4098905292a1a25121a09276954397a154a1a2517251a94121a053a851a850a89384918475a184a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram692_run0 : Option (Grid 11) := box17503_14_gram692_run0Rows.map Grid.ofRows
private theorem box17503_14_gram692_run0_eq : (box17503_14_gram691_left.bind (run row17503Orientation.signs 8 0x4098905292a1a25121a09276954397a154a1a2517251a94121a053a851a850a89384918475a184a140a1a381a081a25121a0)) = box17503_14_gram692_run0 := by decide +kernel

private def box17503_14_gram692_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram692_run0.bind (run row17503Orientation.signs 8 0x4098905292a1a25121a09276954397a154a1a2517251a94121a053a851a850a89384))).map Grid.toRows)
private def box17503_14_gram692_run8 : Option (Grid 11) := box17503_14_gram692_run8Rows.map Grid.ofRows
private theorem box17503_14_gram692_run8_eq : (box17503_14_gram692_run0.bind (run row17503Orientation.signs 8 0x4098905292a1a25121a09276954397a154a1a2517251a94121a053a851a850a89384)) = box17503_14_gram692_run8 := by decide +kernel

private def box17503_14_gram692_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram692_run8.bind (run row17503Orientation.signs 8 0x4098905292a1a25121a09276954397a154a1))).map Grid.toRows)
private def box17503_14_gram692_run16 : Option (Grid 11) := box17503_14_gram692_run16Rows.map Grid.ofRows
private theorem box17503_14_gram692_run16_eq : (box17503_14_gram692_run8.bind (run row17503Orientation.signs 8 0x4098905292a1a25121a09276954397a154a1)) = box17503_14_gram692_run16 := by decide +kernel

private def box17503_14_gram692_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram692_run16.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_14_gram692_run24 : Option (Grid 11) := box17503_14_gram692_run24Rows.map Grid.ofRows
private theorem box17503_14_gram692_run24_eq : (box17503_14_gram692_run16.bind (run row17503Orientation.signs 1 0x4098)) = box17503_14_gram692_run24 := by decide +kernel

private theorem box17503_14_gram692_run : box17503_14_gram691_left.bind (run row17503Orientation.signs 25 0x4098905292a1a25121a09276954397a154a1a2517251a94121a053a851a850a89384918475a184a140a1a381a081a25121a0) = box17503_14_gram692_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x4098905292a1a25121a09276954397a154a1a2517251a94121a053a851a850a89384918475a184a140a1a381a081a25121a0 box17503_14_gram692_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x4098905292a1a25121a09276954397a154a1a2517251a94121a053a851a850a89384 box17503_14_gram692_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x4098905292a1a25121a09276954397a154a1 box17503_14_gram692_run16_eq (box17503_14_gram692_run24_eq)))

def box17503_14_gram692 : Tree 11 := .close 25 0x4098905292a1a25121a09276954397a154a1a2517251a94121a053a851a850a89384918475a184a140a1a381a081a25121a0
private theorem box17503_14_gram692_checked : box17503_14_gram692.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram691_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram692_run (by decide +kernel)

private def box17503_14_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram691_right.bind (run row17503Orientation.signs 8 0xa092905292a1a251a04121a0a290a94040989276905292a1a251725121a092769543a251725121a097a175a14381a251a94121a053a891a851a850a893849184908484a154a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram693_run0 : Option (Grid 11) := box17503_14_gram693_run0Rows.map Grid.ofRows
private theorem box17503_14_gram693_run0_eq : (box17503_14_gram691_right.bind (run row17503Orientation.signs 8 0xa092905292a1a251a04121a0a290a94040989276905292a1a251725121a092769543a251725121a097a175a14381a251a94121a053a891a851a850a893849184908484a154a140a1a381a081)) = box17503_14_gram693_run0 := by decide +kernel

private def box17503_14_gram693_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram693_run0.bind (run row17503Orientation.signs 8 0xa092905292a1a251a04121a0a290a94040989276905292a1a251725121a092769543a251725121a097a175a14381a251a94121a053a891a851a850a8))).map Grid.toRows)
private def box17503_14_gram693_run8 : Option (Grid 11) := box17503_14_gram693_run8Rows.map Grid.ofRows
private theorem box17503_14_gram693_run8_eq : (box17503_14_gram693_run0.bind (run row17503Orientation.signs 8 0xa092905292a1a251a04121a0a290a94040989276905292a1a251725121a092769543a251725121a097a175a14381a251a94121a053a891a851a850a8)) = box17503_14_gram693_run8 := by decide +kernel

private def box17503_14_gram693_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram693_run8.bind (run row17503Orientation.signs 8 0xa092905292a1a251a04121a0a290a94040989276905292a1a251725121a092769543a251725121a097a175a1))).map Grid.toRows)
private def box17503_14_gram693_run16 : Option (Grid 11) := box17503_14_gram693_run16Rows.map Grid.ofRows
private theorem box17503_14_gram693_run16_eq : (box17503_14_gram693_run8.bind (run row17503Orientation.signs 8 0xa092905292a1a251a04121a0a290a94040989276905292a1a251725121a092769543a251725121a097a175a1)) = box17503_14_gram693_run16 := by decide +kernel

private def box17503_14_gram693_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram693_run16.bind (run row17503Orientation.signs 8 0xa092905292a1a251a04121a0a290a94040989276905292a1a2517251))).map Grid.toRows)
private def box17503_14_gram693_run24 : Option (Grid 11) := box17503_14_gram693_run24Rows.map Grid.ofRows
private theorem box17503_14_gram693_run24_eq : (box17503_14_gram693_run16.bind (run row17503Orientation.signs 8 0xa092905292a1a251a04121a0a290a94040989276905292a1a2517251)) = box17503_14_gram693_run24 := by decide +kernel

private def box17503_14_gram693_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram693_run24.bind (run row17503Orientation.signs 6 0xa092905292a1a251a04121a0))).map Grid.toRows)
private def box17503_14_gram693_run32 : Option (Grid 11) := box17503_14_gram693_run32Rows.map Grid.ofRows
private theorem box17503_14_gram693_run32_eq : (box17503_14_gram693_run24.bind (run row17503Orientation.signs 6 0xa092905292a1a251a04121a0)) = box17503_14_gram693_run32 := by decide +kernel

private theorem box17503_14_gram693_run : box17503_14_gram691_right.bind (run row17503Orientation.signs 38 0xa092905292a1a251a04121a0a290a94040989276905292a1a251725121a092769543a251725121a097a175a14381a251a94121a053a891a851a850a893849184908484a154a140a1a381a081) = box17503_14_gram693_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa092905292a1a251a04121a0a290a94040989276905292a1a251725121a092769543a251725121a097a175a14381a251a94121a053a891a851a850a893849184908484a154a140a1a381a081 box17503_14_gram693_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa092905292a1a251a04121a0a290a94040989276905292a1a251725121a092769543a251725121a097a175a14381a251a94121a053a891a851a850a8 box17503_14_gram693_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa092905292a1a251a04121a0a290a94040989276905292a1a251725121a092769543a251725121a097a175a1 box17503_14_gram693_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa092905292a1a251a04121a0a290a94040989276905292a1a2517251 box17503_14_gram693_run24_eq (box17503_14_gram693_run32_eq))))

def box17503_14_gram693 : Tree 11 := .close 38 0xa092905292a1a251a04121a0a290a94040989276905292a1a251725121a092769543a251725121a097a175a14381a251a94121a053a891a851a850a893849184908484a154a140a1a381a081
private theorem box17503_14_gram693_checked : box17503_14_gram693.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram691_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram693_run (by decide +kernel)

def box17503_14_gram691 : Tree 11 := .split 13 0x4381a2519031215091a851a850a89384918484a14381a0818031 1 10 (95875114386181) box17503_14_gram692 box17503_14_gram693
private theorem box17503_14_gram691_checked : box17503_14_gram691.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram687_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram691_run box17503_14_gram691_left_eq box17503_14_gram691_right_eq box17503_14_gram692_checked box17503_14_gram693_checked

def box17503_14_gram687 : Tree 11 := .split 2 0xa083a381 1 8 (188687280159868) box17503_14_gram688 box17503_14_gram691
private theorem box17503_14_gram687_checked : box17503_14_gram687.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram686_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram687_run box17503_14_gram687_left_eq box17503_14_gram687_right_eq box17503_14_gram688_checked box17503_14_gram691_checked

private def box17503_14_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram686_right.bind (run row17503Orientation.signs 5 0x87a575a151a8a083a381))).map Grid.toRows)
private def box17503_14_gram694_run0 : Option (Grid 11) := box17503_14_gram694_run0Rows.map Grid.ofRows
private theorem box17503_14_gram694_run0_eq : (box17503_14_gram686_right.bind (run row17503Orientation.signs 5 0x87a575a151a8a083a381)) = box17503_14_gram694_run0 := by decide +kernel

private theorem box17503_14_gram694_run : box17503_14_gram686_right.bind (run row17503Orientation.signs 5 0x87a575a151a8a083a381) = box17503_14_gram694_run0 :=
  box17503_14_gram694_run0_eq

private def box17503_14_gram694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram694_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram694_left : Option (Grid 11) := box17503_14_gram694_leftRows.map Grid.ofRows
private theorem box17503_14_gram694_left_eq : splitChild? row17503Orientation.signs box17503_14_gram694_run0 0 0 1 8 (188687280159868) false = box17503_14_gram694_left := by decide +kernel

private def box17503_14_gram694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram694_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram694_right : Option (Grid 11) := box17503_14_gram694_rightRows.map Grid.ofRows
private theorem box17503_14_gram694_right_eq : splitChild? row17503Orientation.signs box17503_14_gram694_run0 0 0 1 8 (188687280159868) true = box17503_14_gram694_right := by decide +kernel

private def box17503_14_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram694_left.bind (run row17503Orientation.signs 8 0x9183934242a13210a28521a482944293924342a121a0324042989276a2859781725182a021a0a285918392a19381a94182a021a0a2859183938182a042a0a2859183938182a0a28582a0a285918382a075a143814081a25151a89384918487a184a14381a0818031))).map Grid.toRows)
private def box17503_14_gram695_run0 : Option (Grid 11) := box17503_14_gram695_run0Rows.map Grid.ofRows
private theorem box17503_14_gram695_run0_eq : (box17503_14_gram694_left.bind (run row17503Orientation.signs 8 0x9183934242a13210a28521a482944293924342a121a0324042989276a2859781725182a021a0a285918392a19381a94182a021a0a2859183938182a042a0a2859183938182a0a28582a0a285918382a075a143814081a25151a89384918487a184a14381a0818031)) = box17503_14_gram695_run0 := by decide +kernel

private def box17503_14_gram695_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram695_run0.bind (run row17503Orientation.signs 8 0x9183934242a13210a28521a482944293924342a121a0324042989276a2859781725182a021a0a285918392a19381a94182a021a0a2859183938182a042a0a2859183938182a0a28582a0a285918382a075a143814081a251))).map Grid.toRows)
private def box17503_14_gram695_run8 : Option (Grid 11) := box17503_14_gram695_run8Rows.map Grid.ofRows
private theorem box17503_14_gram695_run8_eq : (box17503_14_gram695_run0.bind (run row17503Orientation.signs 8 0x9183934242a13210a28521a482944293924342a121a0324042989276a2859781725182a021a0a285918392a19381a94182a021a0a2859183938182a042a0a2859183938182a0a28582a0a285918382a075a143814081a251)) = box17503_14_gram695_run8 := by decide +kernel

private def box17503_14_gram695_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram695_run8.bind (run row17503Orientation.signs 8 0x9183934242a13210a28521a482944293924342a121a0324042989276a2859781725182a021a0a285918392a19381a94182a021a0a2859183938182a042a0a2859183938182a0a285))).map Grid.toRows)
private def box17503_14_gram695_run16 : Option (Grid 11) := box17503_14_gram695_run16Rows.map Grid.ofRows
private theorem box17503_14_gram695_run16_eq : (box17503_14_gram695_run8.bind (run row17503Orientation.signs 8 0x9183934242a13210a28521a482944293924342a121a0324042989276a2859781725182a021a0a285918392a19381a94182a021a0a2859183938182a042a0a2859183938182a0a285)) = box17503_14_gram695_run16 := by decide +kernel

private def box17503_14_gram695_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram695_run16.bind (run row17503Orientation.signs 8 0x9183934242a13210a28521a482944293924342a121a0324042989276a2859781725182a021a0a285918392a19381a94182a021a0a2859183))).map Grid.toRows)
private def box17503_14_gram695_run24 : Option (Grid 11) := box17503_14_gram695_run24Rows.map Grid.ofRows
private theorem box17503_14_gram695_run24_eq : (box17503_14_gram695_run16.bind (run row17503Orientation.signs 8 0x9183934242a13210a28521a482944293924342a121a0324042989276a2859781725182a021a0a285918392a19381a94182a021a0a2859183)) = box17503_14_gram695_run24 := by decide +kernel

private def box17503_14_gram695_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram695_run24.bind (run row17503Orientation.signs 8 0x9183934242a13210a28521a482944293924342a121a0324042989276a2859781725182a021a0a285))).map Grid.toRows)
private def box17503_14_gram695_run32 : Option (Grid 11) := box17503_14_gram695_run32Rows.map Grid.ofRows
private theorem box17503_14_gram695_run32_eq : (box17503_14_gram695_run24.bind (run row17503Orientation.signs 8 0x9183934242a13210a28521a482944293924342a121a0324042989276a2859781725182a021a0a285)) = box17503_14_gram695_run32 := by decide +kernel

private def box17503_14_gram695_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram695_run32.bind (run row17503Orientation.signs 8 0x9183934242a13210a28521a482944293924342a121a03240))).map Grid.toRows)
private def box17503_14_gram695_run40 : Option (Grid 11) := box17503_14_gram695_run40Rows.map Grid.ofRows
private theorem box17503_14_gram695_run40_eq : (box17503_14_gram695_run32.bind (run row17503Orientation.signs 8 0x9183934242a13210a28521a482944293924342a121a03240)) = box17503_14_gram695_run40 := by decide +kernel

private def box17503_14_gram695_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram695_run40.bind (run row17503Orientation.signs 4 0x9183934242a13210))).map Grid.toRows)
private def box17503_14_gram695_run48 : Option (Grid 11) := box17503_14_gram695_run48Rows.map Grid.ofRows
private theorem box17503_14_gram695_run48_eq : (box17503_14_gram695_run40.bind (run row17503Orientation.signs 4 0x9183934242a13210)) = box17503_14_gram695_run48 := by decide +kernel

private theorem box17503_14_gram695_run : box17503_14_gram694_left.bind (run row17503Orientation.signs 52 0x9183934242a13210a28521a482944293924342a121a0324042989276a2859781725182a021a0a285918392a19381a94182a021a0a2859183938182a042a0a2859183938182a0a28582a0a285918382a075a143814081a25151a89384918487a184a14381a0818031) = box17503_14_gram695_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x9183934242a13210a28521a482944293924342a121a0324042989276a2859781725182a021a0a285918392a19381a94182a021a0a2859183938182a042a0a2859183938182a0a28582a0a285918382a075a143814081a25151a89384918487a184a14381a0818031 box17503_14_gram695_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x9183934242a13210a28521a482944293924342a121a0324042989276a2859781725182a021a0a285918392a19381a94182a021a0a2859183938182a042a0a2859183938182a0a28582a0a285918382a075a143814081a251 box17503_14_gram695_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x9183934242a13210a28521a482944293924342a121a0324042989276a2859781725182a021a0a285918392a19381a94182a021a0a2859183938182a042a0a2859183938182a0a285 box17503_14_gram695_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x9183934242a13210a28521a482944293924342a121a0324042989276a2859781725182a021a0a285918392a19381a94182a021a0a2859183 box17503_14_gram695_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x9183934242a13210a28521a482944293924342a121a0324042989276a2859781725182a021a0a285 box17503_14_gram695_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x9183934242a13210a28521a482944293924342a121a03240 box17503_14_gram695_run40_eq (box17503_14_gram695_run48_eq))))))

def box17503_14_gram695 : Tree 11 := .close 52 0x9183934242a13210a28521a482944293924342a121a0324042989276a2859781725182a021a0a285918392a19381a94182a021a0a2859183938182a042a0a2859183938182a0a28582a0a285918382a075a143814081a25151a89384918487a184a14381a0818031
private theorem box17503_14_gram695_checked : box17503_14_gram695.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram694_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram695_run (by decide +kernel)

private def box17503_14_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram694_right.bind (run row17503Orientation.signs 8 0x4381903191a851a89384918484a143818031))).map Grid.toRows)
private def box17503_14_gram696_run0 : Option (Grid 11) := box17503_14_gram696_run0Rows.map Grid.ofRows
private theorem box17503_14_gram696_run0_eq : (box17503_14_gram694_right.bind (run row17503Orientation.signs 8 0x4381903191a851a89384918484a143818031)) = box17503_14_gram696_run0 := by decide +kernel

private def box17503_14_gram696_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram696_run0.bind (run row17503Orientation.signs 1 0x4381))).map Grid.toRows)
private def box17503_14_gram696_run8 : Option (Grid 11) := box17503_14_gram696_run8Rows.map Grid.ofRows
private theorem box17503_14_gram696_run8_eq : (box17503_14_gram696_run0.bind (run row17503Orientation.signs 1 0x4381)) = box17503_14_gram696_run8 := by decide +kernel

private theorem box17503_14_gram696_run : box17503_14_gram694_right.bind (run row17503Orientation.signs 9 0x4381903191a851a89384918484a143818031) = box17503_14_gram696_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x4381903191a851a89384918484a143818031 box17503_14_gram696_run0_eq (box17503_14_gram696_run8_eq)

private def box17503_14_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram696_run8 0 0 1 10 (95875114386181) false).map Grid.toRows)
private def box17503_14_gram696_left : Option (Grid 11) := box17503_14_gram696_leftRows.map Grid.ofRows
private theorem box17503_14_gram696_left_eq : splitChild? row17503Orientation.signs box17503_14_gram696_run8 0 0 1 10 (95875114386181) false = box17503_14_gram696_left := by decide +kernel

private def box17503_14_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram696_run8 0 0 1 10 (95875114386181) true).map Grid.toRows)
private def box17503_14_gram696_right : Option (Grid 11) := box17503_14_gram696_rightRows.map Grid.ofRows
private theorem box17503_14_gram696_right_eq : splitChild? row17503Orientation.signs box17503_14_gram696_run8 0 0 1 10 (95875114386181) true = box17503_14_gram696_right := by decide +kernel

private def box17503_14_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram696_left.bind (run row17503Orientation.signs 8 0x843043104098905292a1a25121a09276954397a154a14381a2517251a941215053a851a850a893849184918375a184a140a1a3819381a081))).map Grid.toRows)
private def box17503_14_gram697_run0 : Option (Grid 11) := box17503_14_gram697_run0Rows.map Grid.ofRows
private theorem box17503_14_gram697_run0_eq : (box17503_14_gram696_left.bind (run row17503Orientation.signs 8 0x843043104098905292a1a25121a09276954397a154a14381a2517251a941215053a851a850a893849184918375a184a140a1a3819381a081)) = box17503_14_gram697_run0 := by decide +kernel

private def box17503_14_gram697_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram697_run0.bind (run row17503Orientation.signs 8 0x843043104098905292a1a25121a09276954397a154a14381a2517251a941215053a851a850a89384))).map Grid.toRows)
private def box17503_14_gram697_run8 : Option (Grid 11) := box17503_14_gram697_run8Rows.map Grid.ofRows
private theorem box17503_14_gram697_run8_eq : (box17503_14_gram697_run0.bind (run row17503Orientation.signs 8 0x843043104098905292a1a25121a09276954397a154a14381a2517251a941215053a851a850a89384)) = box17503_14_gram697_run8 := by decide +kernel

private def box17503_14_gram697_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram697_run8.bind (run row17503Orientation.signs 8 0x843043104098905292a1a25121a09276954397a154a14381))).map Grid.toRows)
private def box17503_14_gram697_run16 : Option (Grid 11) := box17503_14_gram697_run16Rows.map Grid.ofRows
private theorem box17503_14_gram697_run16_eq : (box17503_14_gram697_run8.bind (run row17503Orientation.signs 8 0x843043104098905292a1a25121a09276954397a154a14381)) = box17503_14_gram697_run16 := by decide +kernel

private def box17503_14_gram697_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram697_run16.bind (run row17503Orientation.signs 4 0x8430431040989052))).map Grid.toRows)
private def box17503_14_gram697_run24 : Option (Grid 11) := box17503_14_gram697_run24Rows.map Grid.ofRows
private theorem box17503_14_gram697_run24_eq : (box17503_14_gram697_run16.bind (run row17503Orientation.signs 4 0x8430431040989052)) = box17503_14_gram697_run24 := by decide +kernel

private theorem box17503_14_gram697_run : box17503_14_gram696_left.bind (run row17503Orientation.signs 28 0x843043104098905292a1a25121a09276954397a154a14381a2517251a941215053a851a850a893849184918375a184a140a1a3819381a081) = box17503_14_gram697_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x843043104098905292a1a25121a09276954397a154a14381a2517251a941215053a851a850a893849184918375a184a140a1a3819381a081 box17503_14_gram697_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x843043104098905292a1a25121a09276954397a154a14381a2517251a941215053a851a850a89384 box17503_14_gram697_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x843043104098905292a1a25121a09276954397a154a14381 box17503_14_gram697_run16_eq (box17503_14_gram697_run24_eq)))

def box17503_14_gram697 : Tree 11 := .close 28 0x843043104098905292a1a25121a09276954397a154a14381a2517251a941215053a851a850a893849184918375a184a140a1a3819381a081
private theorem box17503_14_gram697_checked : box17503_14_gram697.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram696_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram697_run (by decide +kernel)

private def box17503_14_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram696_right.bind (run row17503Orientation.signs 8 0xa092905292a190a1a251a04121a0a290a94040989276905292a1a251725121a09276a285954397a17251a94182a021a093a8918375a154a14381a251a941215053a891a851a850a893849184908484a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram698_run0 : Option (Grid 11) := box17503_14_gram698_run0Rows.map Grid.ofRows
private theorem box17503_14_gram698_run0_eq : (box17503_14_gram696_right.bind (run row17503Orientation.signs 8 0xa092905292a190a1a251a04121a0a290a94040989276905292a1a251725121a09276a285954397a17251a94182a021a093a8918375a154a14381a251a941215053a891a851a850a893849184908484a140a1a381a081)) = box17503_14_gram698_run0 := by decide +kernel

private def box17503_14_gram698_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram698_run0.bind (run row17503Orientation.signs 8 0xa092905292a190a1a251a04121a0a290a94040989276905292a1a251725121a09276a285954397a17251a94182a021a093a8918375a154a14381a251a941215053a891a851a8))).map Grid.toRows)
private def box17503_14_gram698_run8 : Option (Grid 11) := box17503_14_gram698_run8Rows.map Grid.ofRows
private theorem box17503_14_gram698_run8_eq : (box17503_14_gram698_run0.bind (run row17503Orientation.signs 8 0xa092905292a190a1a251a04121a0a290a94040989276905292a1a251725121a09276a285954397a17251a94182a021a093a8918375a154a14381a251a941215053a891a851a8)) = box17503_14_gram698_run8 := by decide +kernel

private def box17503_14_gram698_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram698_run8.bind (run row17503Orientation.signs 8 0xa092905292a190a1a251a04121a0a290a94040989276905292a1a251725121a09276a285954397a17251a94182a021a093a8918375a1))).map Grid.toRows)
private def box17503_14_gram698_run16 : Option (Grid 11) := box17503_14_gram698_run16Rows.map Grid.ofRows
private theorem box17503_14_gram698_run16_eq : (box17503_14_gram698_run8.bind (run row17503Orientation.signs 8 0xa092905292a190a1a251a04121a0a290a94040989276905292a1a251725121a09276a285954397a17251a94182a021a093a8918375a1)) = box17503_14_gram698_run16 := by decide +kernel

private def box17503_14_gram698_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram698_run16.bind (run row17503Orientation.signs 8 0xa092905292a190a1a251a04121a0a290a94040989276905292a1a251725121a09276a2859543))).map Grid.toRows)
private def box17503_14_gram698_run24 : Option (Grid 11) := box17503_14_gram698_run24Rows.map Grid.ofRows
private theorem box17503_14_gram698_run24_eq : (box17503_14_gram698_run16.bind (run row17503Orientation.signs 8 0xa092905292a190a1a251a04121a0a290a94040989276905292a1a251725121a09276a2859543)) = box17503_14_gram698_run24 := by decide +kernel

private def box17503_14_gram698_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram698_run24.bind (run row17503Orientation.signs 8 0xa092905292a190a1a251a04121a0a290a94040989276))).map Grid.toRows)
private def box17503_14_gram698_run32 : Option (Grid 11) := box17503_14_gram698_run32Rows.map Grid.ofRows
private theorem box17503_14_gram698_run32_eq : (box17503_14_gram698_run24.bind (run row17503Orientation.signs 8 0xa092905292a190a1a251a04121a0a290a94040989276)) = box17503_14_gram698_run32 := by decide +kernel

private def box17503_14_gram698_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram698_run32.bind (run row17503Orientation.signs 3 0xa092905292a1))).map Grid.toRows)
private def box17503_14_gram698_run40 : Option (Grid 11) := box17503_14_gram698_run40Rows.map Grid.ofRows
private theorem box17503_14_gram698_run40_eq : (box17503_14_gram698_run32.bind (run row17503Orientation.signs 3 0xa092905292a1)) = box17503_14_gram698_run40 := by decide +kernel

private theorem box17503_14_gram698_run : box17503_14_gram696_right.bind (run row17503Orientation.signs 43 0xa092905292a190a1a251a04121a0a290a94040989276905292a1a251725121a09276a285954397a17251a94182a021a093a8918375a154a14381a251a941215053a891a851a850a893849184908484a140a1a381a081) = box17503_14_gram698_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0xa092905292a190a1a251a04121a0a290a94040989276905292a1a251725121a09276a285954397a17251a94182a021a093a8918375a154a14381a251a941215053a891a851a850a893849184908484a140a1a381a081 box17503_14_gram698_run0_eq (run_from_eq row17503Orientation.signs 8 27 0xa092905292a190a1a251a04121a0a290a94040989276905292a1a251725121a09276a285954397a17251a94182a021a093a8918375a154a14381a251a941215053a891a851a8 box17503_14_gram698_run8_eq (run_from_eq row17503Orientation.signs 8 19 0xa092905292a190a1a251a04121a0a290a94040989276905292a1a251725121a09276a285954397a17251a94182a021a093a8918375a1 box17503_14_gram698_run16_eq (run_from_eq row17503Orientation.signs 8 11 0xa092905292a190a1a251a04121a0a290a94040989276905292a1a251725121a09276a2859543 box17503_14_gram698_run24_eq (run_from_eq row17503Orientation.signs 8 3 0xa092905292a190a1a251a04121a0a290a94040989276 box17503_14_gram698_run32_eq (box17503_14_gram698_run40_eq)))))

def box17503_14_gram698 : Tree 11 := .close 43 0xa092905292a190a1a251a04121a0a290a94040989276905292a1a251725121a09276a285954397a17251a94182a021a093a8918375a154a14381a251a941215053a891a851a850a893849184908484a140a1a381a081
private theorem box17503_14_gram698_checked : box17503_14_gram698.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram696_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram698_run (by decide +kernel)

def box17503_14_gram696 : Tree 11 := .split 9 0x4381903191a851a89384918484a143818031 1 10 (95875114386181) box17503_14_gram697 box17503_14_gram698
private theorem box17503_14_gram696_checked : box17503_14_gram696.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram694_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram696_run box17503_14_gram696_left_eq box17503_14_gram696_right_eq box17503_14_gram697_checked box17503_14_gram698_checked

def box17503_14_gram694 : Tree 11 := .split 5 0x87a575a151a8a083a381 1 8 (188687280159868) box17503_14_gram695 box17503_14_gram696
private theorem box17503_14_gram694_checked : box17503_14_gram694.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram686_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram694_run box17503_14_gram694_left_eq box17503_14_gram694_right_eq box17503_14_gram695_checked box17503_14_gram696_checked

def box17503_14_gram686 : Tree 11 := .split 1 0x51a4 8 10 (-65054350993799) box17503_14_gram687 box17503_14_gram694
private theorem box17503_14_gram686_checked : box17503_14_gram686.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram674_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram686_run box17503_14_gram686_left_eq box17503_14_gram686_right_eq box17503_14_gram687_checked box17503_14_gram694_checked

def box17503_14_gram674 : Tree 11 := .split 1 0x8431 1 10 (89710961707705) box17503_14_gram675 box17503_14_gram686
private theorem box17503_14_gram674_checked : box17503_14_gram674.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram666_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram674_run box17503_14_gram674_left_eq box17503_14_gram674_right_eq box17503_14_gram675_checked box17503_14_gram686_checked

def box17503_14_gram666 : Tree 11 := .split 0 0x0 1 8 (176708850399454) box17503_14_gram667 box17503_14_gram674
theorem box17503_14_gram666_checked : box17503_14_gram666.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram614_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram666_run box17503_14_gram666_left_eq box17503_14_gram666_right_eq box17503_14_gram667_checked box17503_14_gram674_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

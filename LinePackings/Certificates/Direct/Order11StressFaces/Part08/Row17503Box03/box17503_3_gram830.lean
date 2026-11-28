module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_3_gram830_run : box17503_3_gram829_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram829_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram829_left

private def box17503_3_gram830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram829_left 0 0 1 10 (118754469714581) false).map Grid.toRows)
private def box17503_3_gram830_left : Option (Grid 11) := box17503_3_gram830_leftRows.map Grid.ofRows
private theorem box17503_3_gram830_left_eq : splitChild? row17503Orientation.signs box17503_3_gram829_left 0 0 1 10 (118754469714581) false = box17503_3_gram830_left := by decide +kernel

private def box17503_3_gram830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram829_left 0 0 1 10 (118754469714581) true).map Grid.toRows)
private def box17503_3_gram830_right : Option (Grid 11) := box17503_3_gram830_rightRows.map Grid.ofRows
private theorem box17503_3_gram830_right_eq : splitChild? row17503Orientation.signs box17503_3_gram829_left 0 0 1 10 (118754469714581) true = box17503_3_gram830_right := by decide +kernel

private theorem box17503_3_gram831_run : box17503_3_gram830_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram830_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram830_left

private def box17503_3_gram831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram830_left 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram831_left : Option (Grid 11) := box17503_3_gram831_leftRows.map Grid.ofRows
private theorem box17503_3_gram831_left_eq : splitChild? row17503Orientation.signs box17503_3_gram830_left 0 0 1 8 (171043600849265) false = box17503_3_gram831_left := by decide +kernel

private def box17503_3_gram831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram830_left 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram831_right : Option (Grid 11) := box17503_3_gram831_rightRows.map Grid.ofRows
private theorem box17503_3_gram831_right_eq : splitChild? row17503Orientation.signs box17503_3_gram830_left 0 0 1 8 (171043600849265) true = box17503_3_gram831_right := by decide +kernel

private def box17503_3_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram831_left.bind (run row17503Orientation.signs 8 0x5183a0819031403153a891849183a08384a1a38143818031))).map Grid.toRows)
private def box17503_3_gram832_run0 : Option (Grid 11) := box17503_3_gram832_run0Rows.map Grid.ofRows
private theorem box17503_3_gram832_run0_eq : (box17503_3_gram831_left.bind (run row17503Orientation.signs 8 0x5183a0819031403153a891849183a08384a1a38143818031)) = box17503_3_gram832_run0 := by decide +kernel

private def box17503_3_gram832_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram832_run0.bind (run row17503Orientation.signs 4 0x5183a08190314031))).map Grid.toRows)
private def box17503_3_gram832_run8 : Option (Grid 11) := box17503_3_gram832_run8Rows.map Grid.ofRows
private theorem box17503_3_gram832_run8_eq : (box17503_3_gram832_run0.bind (run row17503Orientation.signs 4 0x5183a08190314031)) = box17503_3_gram832_run8 := by decide +kernel

private theorem box17503_3_gram832_run : box17503_3_gram831_left.bind (run row17503Orientation.signs 12 0x5183a0819031403153a891849183a08384a1a38143818031) = box17503_3_gram832_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x5183a0819031403153a891849183a08384a1a38143818031 box17503_3_gram832_run0_eq (box17503_3_gram832_run8_eq)

private def box17503_3_gram832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram832_run8 0 0 8 10 (-28707957821540) false).map Grid.toRows)
private def box17503_3_gram832_left : Option (Grid 11) := box17503_3_gram832_leftRows.map Grid.ofRows
private theorem box17503_3_gram832_left_eq : splitChild? row17503Orientation.signs box17503_3_gram832_run8 0 0 8 10 (-28707957821540) false = box17503_3_gram832_left := by decide +kernel

private def box17503_3_gram832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram832_run8 0 0 8 10 (-28707957821540) true).map Grid.toRows)
private def box17503_3_gram832_right : Option (Grid 11) := box17503_3_gram832_rightRows.map Grid.ofRows
private theorem box17503_3_gram832_right_eq : splitChild? row17503Orientation.signs box17503_3_gram832_run8 0 0 8 10 (-28707957821540) true = box17503_3_gram832_right := by decide +kernel

private def box17503_3_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram832_left.bind (run row17503Orientation.signs 8 0x9276928572859781957182a075a8a087718387a1a25151a887a3a381))).map Grid.toRows)
private def box17503_3_gram833_run0 : Option (Grid 11) := box17503_3_gram833_run0Rows.map Grid.ofRows
private theorem box17503_3_gram833_run0_eq : (box17503_3_gram832_left.bind (run row17503Orientation.signs 8 0x9276928572859781957182a075a8a087718387a1a25151a887a3a381)) = box17503_3_gram833_run0 := by decide +kernel

private def box17503_3_gram833_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram833_run0.bind (run row17503Orientation.signs 6 0x9276928572859781957182a0))).map Grid.toRows)
private def box17503_3_gram833_run8 : Option (Grid 11) := box17503_3_gram833_run8Rows.map Grid.ofRows
private theorem box17503_3_gram833_run8_eq : (box17503_3_gram833_run0.bind (run row17503Orientation.signs 6 0x9276928572859781957182a0)) = box17503_3_gram833_run8 := by decide +kernel

private theorem box17503_3_gram833_run : box17503_3_gram832_left.bind (run row17503Orientation.signs 14 0x9276928572859781957182a075a8a087718387a1a25151a887a3a381) = box17503_3_gram833_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x9276928572859781957182a075a8a087718387a1a25151a887a3a381 box17503_3_gram833_run0_eq (box17503_3_gram833_run8_eq)

def box17503_3_gram833 : Tree 11 := .close 14 0x9276928572859781957182a075a8a087718387a1a25151a887a3a381
private theorem box17503_3_gram833_checked : box17503_3_gram833.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram832_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram833_run (by decide +kernel)

private def box17503_3_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram832_right.bind (run row17503Orientation.signs 8 0x80949062605240a1a0816571803184a075a851a850a8619881a7a187a08787a14081918487a384a1a081))).map Grid.toRows)
private def box17503_3_gram834_run0 : Option (Grid 11) := box17503_3_gram834_run0Rows.map Grid.ofRows
private theorem box17503_3_gram834_run0_eq : (box17503_3_gram832_right.bind (run row17503Orientation.signs 8 0x80949062605240a1a0816571803184a075a851a850a8619881a7a187a08787a14081918487a384a1a081)) = box17503_3_gram834_run0 := by decide +kernel

private def box17503_3_gram834_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram834_run0.bind (run row17503Orientation.signs 8 0x80949062605240a1a0816571803184a075a851a850a8619881a7))).map Grid.toRows)
private def box17503_3_gram834_run8 : Option (Grid 11) := box17503_3_gram834_run8Rows.map Grid.ofRows
private theorem box17503_3_gram834_run8_eq : (box17503_3_gram834_run0.bind (run row17503Orientation.signs 8 0x80949062605240a1a0816571803184a075a851a850a8619881a7)) = box17503_3_gram834_run8 := by decide +kernel

private def box17503_3_gram834_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram834_run8.bind (run row17503Orientation.signs 5 0x80949062605240a1a081))).map Grid.toRows)
private def box17503_3_gram834_run16 : Option (Grid 11) := box17503_3_gram834_run16Rows.map Grid.ofRows
private theorem box17503_3_gram834_run16_eq : (box17503_3_gram834_run8.bind (run row17503Orientation.signs 5 0x80949062605240a1a081)) = box17503_3_gram834_run16 := by decide +kernel

private theorem box17503_3_gram834_run : box17503_3_gram832_right.bind (run row17503Orientation.signs 21 0x80949062605240a1a0816571803184a075a851a850a8619881a7a187a08787a14081918487a384a1a081) = box17503_3_gram834_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x80949062605240a1a0816571803184a075a851a850a8619881a7a187a08787a14081918487a384a1a081 box17503_3_gram834_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x80949062605240a1a0816571803184a075a851a850a8619881a7 box17503_3_gram834_run8_eq (box17503_3_gram834_run16_eq))

def box17503_3_gram834 : Tree 11 := .close 21 0x80949062605240a1a0816571803184a075a851a850a8619881a7a187a08787a14081918487a384a1a081
private theorem box17503_3_gram834_checked : box17503_3_gram834.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram832_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram834_run (by decide +kernel)

def box17503_3_gram832 : Tree 11 := .split 12 0x5183a0819031403153a891849183a08384a1a38143818031 8 10 (-28707957821540) box17503_3_gram833 box17503_3_gram834
private theorem box17503_3_gram832_checked : box17503_3_gram832.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram831_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram832_run box17503_3_gram832_left_eq box17503_3_gram832_right_eq box17503_3_gram833_checked box17503_3_gram834_checked

private def box17503_3_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram831_right.bind (run row17503Orientation.signs 8 0x9183938191839381918393814381a08191849183a08384a1a38184318031))).map Grid.toRows)
private def box17503_3_gram835_run0 : Option (Grid 11) := box17503_3_gram835_run0Rows.map Grid.ofRows
private theorem box17503_3_gram835_run0_eq : (box17503_3_gram831_right.bind (run row17503Orientation.signs 8 0x9183938191839381918393814381a08191849183a08384a1a38184318031)) = box17503_3_gram835_run0 := by decide +kernel

private def box17503_3_gram835_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram835_run0.bind (run row17503Orientation.signs 7 0x9183938191839381918393814381))).map Grid.toRows)
private def box17503_3_gram835_run8 : Option (Grid 11) := box17503_3_gram835_run8Rows.map Grid.ofRows
private theorem box17503_3_gram835_run8_eq : (box17503_3_gram835_run0.bind (run row17503Orientation.signs 7 0x9183938191839381918393814381)) = box17503_3_gram835_run8 := by decide +kernel

private theorem box17503_3_gram835_run : box17503_3_gram831_right.bind (run row17503Orientation.signs 15 0x9183938191839381918393814381a08191849183a08384a1a38184318031) = box17503_3_gram835_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x9183938191839381918393814381a08191849183a08384a1a38184318031 box17503_3_gram835_run0_eq (box17503_3_gram835_run8_eq)

private def box17503_3_gram835_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram835_run8 0 0 8 10 (-28707957821540) false).map Grid.toRows)
private def box17503_3_gram835_left : Option (Grid 11) := box17503_3_gram835_leftRows.map Grid.ofRows
private theorem box17503_3_gram835_left_eq : splitChild? row17503Orientation.signs box17503_3_gram835_run8 0 0 8 10 (-28707957821540) false = box17503_3_gram835_left := by decide +kernel

private def box17503_3_gram835_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram835_run8 0 0 8 10 (-28707957821540) true).map Grid.toRows)
private def box17503_3_gram835_right : Option (Grid 11) := box17503_3_gram835_rightRows.map Grid.ofRows
private theorem box17503_3_gram835_right_eq : splitChild? row17503Orientation.signs box17503_3_gram835_run8 0 0 8 10 (-28707957821540) true = box17503_3_gram835_right := by decide +kernel

private def box17503_3_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram835_left.bind (run row17503Orientation.signs 8 0x82a021a0a28582a0a28582a042a0a28582a0a28582a0a28582a0a28582a075a8a08771a487a140a1745187a575a154a1a25151a891839381))).map Grid.toRows)
private def box17503_3_gram836_run0 : Option (Grid 11) := box17503_3_gram836_run0Rows.map Grid.ofRows
private theorem box17503_3_gram836_run0_eq : (box17503_3_gram835_left.bind (run row17503Orientation.signs 8 0x82a021a0a28582a0a28582a042a0a28582a0a28582a0a28582a0a28582a075a8a08771a487a140a1745187a575a154a1a25151a891839381)) = box17503_3_gram836_run0 := by decide +kernel

private def box17503_3_gram836_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram836_run0.bind (run row17503Orientation.signs 8 0x82a021a0a28582a0a28582a042a0a28582a0a28582a0a28582a0a28582a075a8a08771a487a140a1))).map Grid.toRows)
private def box17503_3_gram836_run8 : Option (Grid 11) := box17503_3_gram836_run8Rows.map Grid.ofRows
private theorem box17503_3_gram836_run8_eq : (box17503_3_gram836_run0.bind (run row17503Orientation.signs 8 0x82a021a0a28582a0a28582a042a0a28582a0a28582a0a28582a0a28582a075a8a08771a487a140a1)) = box17503_3_gram836_run8 := by decide +kernel

private def box17503_3_gram836_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram836_run8.bind (run row17503Orientation.signs 8 0x82a021a0a28582a0a28582a042a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_3_gram836_run16 : Option (Grid 11) := box17503_3_gram836_run16Rows.map Grid.ofRows
private theorem box17503_3_gram836_run16_eq : (box17503_3_gram836_run8.bind (run row17503Orientation.signs 8 0x82a021a0a28582a0a28582a042a0a28582a0a28582a0a285)) = box17503_3_gram836_run16 := by decide +kernel

private def box17503_3_gram836_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram836_run16.bind (run row17503Orientation.signs 4 0x82a021a0a28582a0))).map Grid.toRows)
private def box17503_3_gram836_run24 : Option (Grid 11) := box17503_3_gram836_run24Rows.map Grid.ofRows
private theorem box17503_3_gram836_run24_eq : (box17503_3_gram836_run16.bind (run row17503Orientation.signs 4 0x82a021a0a28582a0)) = box17503_3_gram836_run24 := by decide +kernel

private theorem box17503_3_gram836_run : box17503_3_gram835_left.bind (run row17503Orientation.signs 28 0x82a021a0a28582a0a28582a042a0a28582a0a28582a0a28582a0a28582a075a8a08771a487a140a1745187a575a154a1a25151a891839381) = box17503_3_gram836_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x82a021a0a28582a0a28582a042a0a28582a0a28582a0a28582a0a28582a075a8a08771a487a140a1745187a575a154a1a25151a891839381 box17503_3_gram836_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x82a021a0a28582a0a28582a042a0a28582a0a28582a0a28582a0a28582a075a8a08771a487a140a1 box17503_3_gram836_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x82a021a0a28582a0a28582a042a0a28582a0a28582a0a285 box17503_3_gram836_run16_eq (box17503_3_gram836_run24_eq)))

private def box17503_3_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram836_run24 0 0 1 10 (105890682301289) false).map Grid.toRows)
private def box17503_3_gram836_left : Option (Grid 11) := box17503_3_gram836_leftRows.map Grid.ofRows
private theorem box17503_3_gram836_left_eq : splitChild? row17503Orientation.signs box17503_3_gram836_run24 0 0 1 10 (105890682301289) false = box17503_3_gram836_left := by decide +kernel

private def box17503_3_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram836_run24 0 0 1 10 (105890682301289) true).map Grid.toRows)
private def box17503_3_gram836_right : Option (Grid 11) := box17503_3_gram836_rightRows.map Grid.ofRows
private theorem box17503_3_gram836_right_eq : splitChild? row17503Orientation.signs box17503_3_gram836_run24 0 0 1 10 (105890682301289) true = box17503_3_gram836_right := by decide +kernel

private def box17503_3_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram836_left.bind (run row17503Orientation.signs 8 0xa291a251a94121a0512021a950a8a0879276728597a4918487a175a184a174a1a081a941))).map Grid.toRows)
private def box17503_3_gram837_run0 : Option (Grid 11) := box17503_3_gram837_run0Rows.map Grid.ofRows
private theorem box17503_3_gram837_run0_eq : (box17503_3_gram836_left.bind (run row17503Orientation.signs 8 0xa291a251a94121a0512021a950a8a0879276728597a4918487a175a184a174a1a081a941)) = box17503_3_gram837_run0 := by decide +kernel

private def box17503_3_gram837_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram837_run0.bind (run row17503Orientation.signs 8 0xa291a251a94121a0512021a950a8a08792767285))).map Grid.toRows)
private def box17503_3_gram837_run8 : Option (Grid 11) := box17503_3_gram837_run8Rows.map Grid.ofRows
private theorem box17503_3_gram837_run8_eq : (box17503_3_gram837_run0.bind (run row17503Orientation.signs 8 0xa291a251a94121a0512021a950a8a08792767285)) = box17503_3_gram837_run8 := by decide +kernel

private def box17503_3_gram837_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram837_run8.bind (run row17503Orientation.signs 2 0xa291a251))).map Grid.toRows)
private def box17503_3_gram837_run16 : Option (Grid 11) := box17503_3_gram837_run16Rows.map Grid.ofRows
private theorem box17503_3_gram837_run16_eq : (box17503_3_gram837_run8.bind (run row17503Orientation.signs 2 0xa291a251)) = box17503_3_gram837_run16 := by decide +kernel

private theorem box17503_3_gram837_run : box17503_3_gram836_left.bind (run row17503Orientation.signs 18 0xa291a251a94121a0512021a950a8a0879276728597a4918487a175a184a174a1a081a941) = box17503_3_gram837_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa291a251a94121a0512021a950a8a0879276728597a4918487a175a184a174a1a081a941 box17503_3_gram837_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa291a251a94121a0512021a950a8a08792767285 box17503_3_gram837_run8_eq (box17503_3_gram837_run16_eq))

def box17503_3_gram837 : Tree 11 := .close 18 0xa291a251a94121a0512021a950a8a0879276728597a4918487a175a184a174a1a081a941
private theorem box17503_3_gram837_checked : box17503_3_gram837.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram836_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram837_run (by decide +kernel)

private def box17503_3_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram836_right.bind (run row17503Orientation.signs 8 0x917697a491a46194a982917297626452615292a142a16571a94121a942987296927672856194918375a154a192a197819381a94151a864a771a4918484a174a1))).map Grid.toRows)
private def box17503_3_gram838_run0 : Option (Grid 11) := box17503_3_gram838_run0Rows.map Grid.ofRows
private theorem box17503_3_gram838_run0_eq : (box17503_3_gram836_right.bind (run row17503Orientation.signs 8 0x917697a491a46194a982917297626452615292a142a16571a94121a942987296927672856194918375a154a192a197819381a94151a864a771a4918484a174a1)) = box17503_3_gram838_run0 := by decide +kernel

private def box17503_3_gram838_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram838_run0.bind (run row17503Orientation.signs 8 0x917697a491a46194a982917297626452615292a142a16571a94121a942987296927672856194918375a154a192a19781))).map Grid.toRows)
private def box17503_3_gram838_run8 : Option (Grid 11) := box17503_3_gram838_run8Rows.map Grid.ofRows
private theorem box17503_3_gram838_run8_eq : (box17503_3_gram838_run0.bind (run row17503Orientation.signs 8 0x917697a491a46194a982917297626452615292a142a16571a94121a942987296927672856194918375a154a192a19781)) = box17503_3_gram838_run8 := by decide +kernel

private def box17503_3_gram838_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram838_run8.bind (run row17503Orientation.signs 8 0x917697a491a46194a982917297626452615292a142a16571a94121a942987296))).map Grid.toRows)
private def box17503_3_gram838_run16 : Option (Grid 11) := box17503_3_gram838_run16Rows.map Grid.ofRows
private theorem box17503_3_gram838_run16_eq : (box17503_3_gram838_run8.bind (run row17503Orientation.signs 8 0x917697a491a46194a982917297626452615292a142a16571a94121a942987296)) = box17503_3_gram838_run16 := by decide +kernel

private def box17503_3_gram838_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram838_run16.bind (run row17503Orientation.signs 8 0x917697a491a46194a982917297626452))).map Grid.toRows)
private def box17503_3_gram838_run24 : Option (Grid 11) := box17503_3_gram838_run24Rows.map Grid.ofRows
private theorem box17503_3_gram838_run24_eq : (box17503_3_gram838_run16.bind (run row17503Orientation.signs 8 0x917697a491a46194a982917297626452)) = box17503_3_gram838_run24 := by decide +kernel

private theorem box17503_3_gram838_run : box17503_3_gram836_right.bind (run row17503Orientation.signs 32 0x917697a491a46194a982917297626452615292a142a16571a94121a942987296927672856194918375a154a192a197819381a94151a864a771a4918484a174a1) = box17503_3_gram838_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x917697a491a46194a982917297626452615292a142a16571a94121a942987296927672856194918375a154a192a197819381a94151a864a771a4918484a174a1 box17503_3_gram838_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x917697a491a46194a982917297626452615292a142a16571a94121a942987296927672856194918375a154a192a19781 box17503_3_gram838_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x917697a491a46194a982917297626452615292a142a16571a94121a942987296 box17503_3_gram838_run16_eq (box17503_3_gram838_run24_eq)))

def box17503_3_gram838 : Tree 11 := .close 32 0x917697a491a46194a982917297626452615292a142a16571a94121a942987296927672856194918375a154a192a197819381a94151a864a771a4918484a174a1
private theorem box17503_3_gram838_checked : box17503_3_gram838.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram836_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram838_run (by decide +kernel)

def box17503_3_gram836 : Tree 11 := .split 28 0x82a021a0a28582a0a28582a042a0a28582a0a28582a0a28582a0a28582a075a8a08771a487a140a1745187a575a154a1a25151a891839381 1 10 (105890682301289) box17503_3_gram837 box17503_3_gram838
private theorem box17503_3_gram836_checked : box17503_3_gram836.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram835_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram836_run box17503_3_gram836_left_eq box17503_3_gram836_right_eq box17503_3_gram837_checked box17503_3_gram838_checked

private def box17503_3_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram835_right.bind (run row17503Orientation.signs 8 0xa541542142a0213051204210321021a940989276a2857285905292a1a94182a097a89276a2859783918395437251a94182a075a893a853a871a850a8a387a087918387a19381a94187a5918375a154a19381a25151a8918484a1a0819031))).map Grid.toRows)
private def box17503_3_gram839_run0 : Option (Grid 11) := box17503_3_gram839_run0Rows.map Grid.ofRows
private theorem box17503_3_gram839_run0_eq : (box17503_3_gram835_right.bind (run row17503Orientation.signs 8 0xa541542142a0213051204210321021a940989276a2857285905292a1a94182a097a89276a2859783918395437251a94182a075a893a853a871a850a8a387a087918387a19381a94187a5918375a154a19381a25151a8918484a1a0819031)) = box17503_3_gram839_run0 := by decide +kernel

private def box17503_3_gram839_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram839_run0.bind (run row17503Orientation.signs 8 0xa541542142a0213051204210321021a940989276a2857285905292a1a94182a097a89276a2859783918395437251a94182a075a893a853a871a850a8a387a087918387a19381a94187a5918375a1))).map Grid.toRows)
private def box17503_3_gram839_run8 : Option (Grid 11) := box17503_3_gram839_run8Rows.map Grid.ofRows
private theorem box17503_3_gram839_run8_eq : (box17503_3_gram839_run0.bind (run row17503Orientation.signs 8 0xa541542142a0213051204210321021a940989276a2857285905292a1a94182a097a89276a2859783918395437251a94182a075a893a853a871a850a8a387a087918387a19381a94187a5918375a1)) = box17503_3_gram839_run8 := by decide +kernel

private def box17503_3_gram839_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram839_run8.bind (run row17503Orientation.signs 8 0xa541542142a0213051204210321021a940989276a2857285905292a1a94182a097a89276a2859783918395437251a94182a075a893a853a871a850a8a387))).map Grid.toRows)
private def box17503_3_gram839_run16 : Option (Grid 11) := box17503_3_gram839_run16Rows.map Grid.ofRows
private theorem box17503_3_gram839_run16_eq : (box17503_3_gram839_run8.bind (run row17503Orientation.signs 8 0xa541542142a0213051204210321021a940989276a2857285905292a1a94182a097a89276a2859783918395437251a94182a075a893a853a871a850a8a387)) = box17503_3_gram839_run16 := by decide +kernel

private def box17503_3_gram839_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram839_run16.bind (run row17503Orientation.signs 8 0xa541542142a0213051204210321021a940989276a2857285905292a1a94182a097a89276a2859783918395437251))).map Grid.toRows)
private def box17503_3_gram839_run24 : Option (Grid 11) := box17503_3_gram839_run24Rows.map Grid.ofRows
private theorem box17503_3_gram839_run24_eq : (box17503_3_gram839_run16.bind (run row17503Orientation.signs 8 0xa541542142a0213051204210321021a940989276a2857285905292a1a94182a097a89276a2859783918395437251)) = box17503_3_gram839_run24 := by decide +kernel

private def box17503_3_gram839_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram839_run24.bind (run row17503Orientation.signs 8 0xa541542142a0213051204210321021a940989276a2857285905292a1a941))).map Grid.toRows)
private def box17503_3_gram839_run32 : Option (Grid 11) := box17503_3_gram839_run32Rows.map Grid.ofRows
private theorem box17503_3_gram839_run32_eq : (box17503_3_gram839_run24.bind (run row17503Orientation.signs 8 0xa541542142a0213051204210321021a940989276a2857285905292a1a941)) = box17503_3_gram839_run32 := by decide +kernel

private def box17503_3_gram839_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram839_run32.bind (run row17503Orientation.signs 7 0xa541542142a02130512042103210))).map Grid.toRows)
private def box17503_3_gram839_run40 : Option (Grid 11) := box17503_3_gram839_run40Rows.map Grid.ofRows
private theorem box17503_3_gram839_run40_eq : (box17503_3_gram839_run32.bind (run row17503Orientation.signs 7 0xa541542142a02130512042103210)) = box17503_3_gram839_run40 := by decide +kernel

private theorem box17503_3_gram839_run : box17503_3_gram835_right.bind (run row17503Orientation.signs 47 0xa541542142a0213051204210321021a940989276a2857285905292a1a94182a097a89276a2859783918395437251a94182a075a893a853a871a850a8a387a087918387a19381a94187a5918375a154a19381a25151a8918484a1a0819031) = box17503_3_gram839_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0xa541542142a0213051204210321021a940989276a2857285905292a1a94182a097a89276a2859783918395437251a94182a075a893a853a871a850a8a387a087918387a19381a94187a5918375a154a19381a25151a8918484a1a0819031 box17503_3_gram839_run0_eq (run_from_eq row17503Orientation.signs 8 31 0xa541542142a0213051204210321021a940989276a2857285905292a1a94182a097a89276a2859783918395437251a94182a075a893a853a871a850a8a387a087918387a19381a94187a5918375a1 box17503_3_gram839_run8_eq (run_from_eq row17503Orientation.signs 8 23 0xa541542142a0213051204210321021a940989276a2857285905292a1a94182a097a89276a2859783918395437251a94182a075a893a853a871a850a8a387 box17503_3_gram839_run16_eq (run_from_eq row17503Orientation.signs 8 15 0xa541542142a0213051204210321021a940989276a2857285905292a1a94182a097a89276a2859783918395437251 box17503_3_gram839_run24_eq (run_from_eq row17503Orientation.signs 8 7 0xa541542142a0213051204210321021a940989276a2857285905292a1a941 box17503_3_gram839_run32_eq (box17503_3_gram839_run40_eq)))))

def box17503_3_gram839 : Tree 11 := .close 47 0xa541542142a0213051204210321021a940989276a2857285905292a1a94182a097a89276a2859783918395437251a94182a075a893a853a871a850a8a387a087918387a19381a94187a5918375a154a19381a25151a8918484a1a0819031
private theorem box17503_3_gram839_checked : box17503_3_gram839.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram835_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram839_run (by decide +kernel)

def box17503_3_gram835 : Tree 11 := .split 15 0x9183938191839381918393814381a08191849183a08384a1a38184318031 8 10 (-28707957821540) box17503_3_gram836 box17503_3_gram839
private theorem box17503_3_gram835_checked : box17503_3_gram835.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram831_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram835_run box17503_3_gram835_left_eq box17503_3_gram835_right_eq box17503_3_gram836_checked box17503_3_gram839_checked

def box17503_3_gram831 : Tree 11 := .split 0 0x0 1 8 (171043600849265) box17503_3_gram832 box17503_3_gram835
private theorem box17503_3_gram831_checked : box17503_3_gram831.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram830_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram831_run box17503_3_gram831_left_eq box17503_3_gram831_right_eq box17503_3_gram832_checked box17503_3_gram835_checked

private def box17503_3_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram830_right.bind (run row17503Orientation.signs 4 0x91a451a440a1a041))).map Grid.toRows)
private def box17503_3_gram840_run0 : Option (Grid 11) := box17503_3_gram840_run0Rows.map Grid.ofRows
private theorem box17503_3_gram840_run0_eq : (box17503_3_gram830_right.bind (run row17503Orientation.signs 4 0x91a451a440a1a041)) = box17503_3_gram840_run0 := by decide +kernel

private theorem box17503_3_gram840_run : box17503_3_gram830_right.bind (run row17503Orientation.signs 4 0x91a451a440a1a041) = box17503_3_gram840_run0 :=
  box17503_3_gram840_run0_eq

private def box17503_3_gram840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram840_run0 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram840_left : Option (Grid 11) := box17503_3_gram840_leftRows.map Grid.ofRows
private theorem box17503_3_gram840_left_eq : splitChild? row17503Orientation.signs box17503_3_gram840_run0 0 0 1 8 (171043600849265) false = box17503_3_gram840_left := by decide +kernel

private def box17503_3_gram840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram840_run0 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram840_right : Option (Grid 11) := box17503_3_gram840_rightRows.map Grid.ofRows
private theorem box17503_3_gram840_right_eq : splitChild? row17503Orientation.signs box17503_3_gram840_run0 0 0 1 8 (171043600849265) true = box17503_3_gram840_right := by decide +kernel

private def box17503_3_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram840_left.bind (run row17503Orientation.signs 8 0x903193814381918484a1a08184a0a083a3818031))).map Grid.toRows)
private def box17503_3_gram841_run0 : Option (Grid 11) := box17503_3_gram841_run0Rows.map Grid.ofRows
private theorem box17503_3_gram841_run0_eq : (box17503_3_gram840_left.bind (run row17503Orientation.signs 8 0x903193814381918484a1a08184a0a083a3818031)) = box17503_3_gram841_run0 := by decide +kernel

private def box17503_3_gram841_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram841_run0.bind (run row17503Orientation.signs 2 0x90319381))).map Grid.toRows)
private def box17503_3_gram841_run8 : Option (Grid 11) := box17503_3_gram841_run8Rows.map Grid.ofRows
private theorem box17503_3_gram841_run8_eq : (box17503_3_gram841_run0.bind (run row17503Orientation.signs 2 0x90319381)) = box17503_3_gram841_run8 := by decide +kernel

private theorem box17503_3_gram841_run : box17503_3_gram840_left.bind (run row17503Orientation.signs 10 0x903193814381918484a1a08184a0a083a3818031) = box17503_3_gram841_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x903193814381918484a1a08184a0a083a3818031 box17503_3_gram841_run0_eq (box17503_3_gram841_run8_eq)

private def box17503_3_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram841_run8 0 0 1 10 (131618257127873) false).map Grid.toRows)
private def box17503_3_gram841_left : Option (Grid 11) := box17503_3_gram841_leftRows.map Grid.ofRows
private theorem box17503_3_gram841_left_eq : splitChild? row17503Orientation.signs box17503_3_gram841_run8 0 0 1 10 (131618257127873) false = box17503_3_gram841_left := by decide +kernel

private def box17503_3_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram841_run8 0 0 1 10 (131618257127873) true).map Grid.toRows)
private def box17503_3_gram841_right : Option (Grid 11) := box17503_3_gram841_rightRows.map Grid.ofRows
private theorem box17503_3_gram841_right_eq : splitChild? row17503Orientation.signs box17503_3_gram841_run8 0 0 1 10 (131618257127873) true = box17503_3_gram841_right := by decide +kernel

private def box17503_3_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram841_left.bind (run row17503Orientation.signs 8 0x509295829052923182a021a09580324093a842969276a28572859084a97475a174a140a1978193817451425182a075a871a850a8a087918387a154a1a25151a8918487a384a1a381a081a371))).map Grid.toRows)
private def box17503_3_gram842_run0 : Option (Grid 11) := box17503_3_gram842_run0Rows.map Grid.ofRows
private theorem box17503_3_gram842_run0_eq : (box17503_3_gram841_left.bind (run row17503Orientation.signs 8 0x509295829052923182a021a09580324093a842969276a28572859084a97475a174a140a1978193817451425182a075a871a850a8a087918387a154a1a25151a8918487a384a1a381a081a371)) = box17503_3_gram842_run0 := by decide +kernel

private def box17503_3_gram842_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram842_run0.bind (run row17503Orientation.signs 8 0x509295829052923182a021a09580324093a842969276a28572859084a97475a174a140a1978193817451425182a075a871a850a8a087918387a154a1))).map Grid.toRows)
private def box17503_3_gram842_run8 : Option (Grid 11) := box17503_3_gram842_run8Rows.map Grid.ofRows
private theorem box17503_3_gram842_run8_eq : (box17503_3_gram842_run0.bind (run row17503Orientation.signs 8 0x509295829052923182a021a09580324093a842969276a28572859084a97475a174a140a1978193817451425182a075a871a850a8a087918387a154a1)) = box17503_3_gram842_run8 := by decide +kernel

private def box17503_3_gram842_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram842_run8.bind (run row17503Orientation.signs 8 0x509295829052923182a021a09580324093a842969276a28572859084a97475a174a140a19781938174514251))).map Grid.toRows)
private def box17503_3_gram842_run16 : Option (Grid 11) := box17503_3_gram842_run16Rows.map Grid.ofRows
private theorem box17503_3_gram842_run16_eq : (box17503_3_gram842_run8.bind (run row17503Orientation.signs 8 0x509295829052923182a021a09580324093a842969276a28572859084a97475a174a140a19781938174514251)) = box17503_3_gram842_run16 := by decide +kernel

private def box17503_3_gram842_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram842_run16.bind (run row17503Orientation.signs 8 0x509295829052923182a021a09580324093a842969276a28572859084))).map Grid.toRows)
private def box17503_3_gram842_run24 : Option (Grid 11) := box17503_3_gram842_run24Rows.map Grid.ofRows
private theorem box17503_3_gram842_run24_eq : (box17503_3_gram842_run16.bind (run row17503Orientation.signs 8 0x509295829052923182a021a09580324093a842969276a28572859084)) = box17503_3_gram842_run24 := by decide +kernel

private def box17503_3_gram842_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram842_run24.bind (run row17503Orientation.signs 6 0x509295829052923182a021a0))).map Grid.toRows)
private def box17503_3_gram842_run32 : Option (Grid 11) := box17503_3_gram842_run32Rows.map Grid.ofRows
private theorem box17503_3_gram842_run32_eq : (box17503_3_gram842_run24.bind (run row17503Orientation.signs 6 0x509295829052923182a021a0)) = box17503_3_gram842_run32 := by decide +kernel

private theorem box17503_3_gram842_run : box17503_3_gram841_left.bind (run row17503Orientation.signs 38 0x509295829052923182a021a09580324093a842969276a28572859084a97475a174a140a1978193817451425182a075a871a850a8a087918387a154a1a25151a8918487a384a1a381a081a371) = box17503_3_gram842_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x509295829052923182a021a09580324093a842969276a28572859084a97475a174a140a1978193817451425182a075a871a850a8a087918387a154a1a25151a8918487a384a1a381a081a371 box17503_3_gram842_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x509295829052923182a021a09580324093a842969276a28572859084a97475a174a140a1978193817451425182a075a871a850a8a087918387a154a1 box17503_3_gram842_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x509295829052923182a021a09580324093a842969276a28572859084a97475a174a140a19781938174514251 box17503_3_gram842_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x509295829052923182a021a09580324093a842969276a28572859084 box17503_3_gram842_run24_eq (box17503_3_gram842_run32_eq))))

def box17503_3_gram842 : Tree 11 := .close 38 0x509295829052923182a021a09580324093a842969276a28572859084a97475a174a140a1978193817451425182a075a871a850a8a087918387a154a1a25151a8918487a384a1a381a081a371
private theorem box17503_3_gram842_checked : box17503_3_gram842.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram841_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram842_run (by decide +kernel)

private def box17503_3_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram841_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a042a0a28582a0a28582a0a285a94182a0a2859183938182a0a285918382a0a28582a0a28582a054a1a25151a851a49184908484a140a1a371a041))).map Grid.toRows)
private def box17503_3_gram843_run0 : Option (Grid 11) := box17503_3_gram843_run0Rows.map Grid.ofRows
private theorem box17503_3_gram843_run0_eq : (box17503_3_gram841_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a042a0a28582a0a28582a0a285a94182a0a2859183938182a0a285918382a0a28582a0a28582a054a1a25151a851a49184908484a140a1a371a041)) = box17503_3_gram843_run0 := by decide +kernel

private def box17503_3_gram843_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram843_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a042a0a28582a0a28582a0a285a94182a0a2859183938182a0a285918382a0a28582a0a28582a054a1a251))).map Grid.toRows)
private def box17503_3_gram843_run8 : Option (Grid 11) := box17503_3_gram843_run8Rows.map Grid.ofRows
private theorem box17503_3_gram843_run8_eq : (box17503_3_gram843_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a042a0a28582a0a28582a0a285a94182a0a2859183938182a0a285918382a0a28582a0a28582a054a1a251)) = box17503_3_gram843_run8 := by decide +kernel

private def box17503_3_gram843_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram843_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a042a0a28582a0a28582a0a285a94182a0a2859183938182a0a285))).map Grid.toRows)
private def box17503_3_gram843_run16 : Option (Grid 11) := box17503_3_gram843_run16Rows.map Grid.ofRows
private theorem box17503_3_gram843_run16_eq : (box17503_3_gram843_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a042a0a28582a0a28582a0a285a94182a0a2859183938182a0a285)) = box17503_3_gram843_run16 := by decide +kernel

private def box17503_3_gram843_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram843_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a042a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_3_gram843_run24 : Option (Grid 11) := box17503_3_gram843_run24Rows.map Grid.ofRows
private theorem box17503_3_gram843_run24_eq : (box17503_3_gram843_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a042a0a28582a0a28582a0)) = box17503_3_gram843_run24 := by decide +kernel

private def box17503_3_gram843_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram843_run24.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_3_gram843_run32 : Option (Grid 11) := box17503_3_gram843_run32Rows.map Grid.ofRows
private theorem box17503_3_gram843_run32_eq : (box17503_3_gram843_run24.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_3_gram843_run32 := by decide +kernel

private theorem box17503_3_gram843_run : box17503_3_gram841_right.bind (run row17503Orientation.signs 35 0xa28582a0a28582a0a28582a042a0a28582a0a28582a0a285a94182a0a2859183938182a0a285918382a0a28582a0a28582a054a1a25151a851a49184908484a140a1a371a041) = box17503_3_gram843_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa28582a0a28582a0a28582a042a0a28582a0a28582a0a285a94182a0a2859183938182a0a285918382a0a28582a0a28582a054a1a25151a851a49184908484a140a1a371a041 box17503_3_gram843_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa28582a0a28582a0a28582a042a0a28582a0a28582a0a285a94182a0a2859183938182a0a285918382a0a28582a0a28582a054a1a251 box17503_3_gram843_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa28582a0a28582a0a28582a042a0a28582a0a28582a0a285a94182a0a2859183938182a0a285 box17503_3_gram843_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a0a28582a042a0a28582a0a28582a0 box17503_3_gram843_run24_eq (box17503_3_gram843_run32_eq))))

private def box17503_3_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram843_run32 0 0 8 10 (-28707957821540) false).map Grid.toRows)
private def box17503_3_gram843_left : Option (Grid 11) := box17503_3_gram843_leftRows.map Grid.ofRows
private theorem box17503_3_gram843_left_eq : splitChild? row17503Orientation.signs box17503_3_gram843_run32 0 0 8 10 (-28707957821540) false = box17503_3_gram843_left := by decide +kernel

private def box17503_3_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram843_run32 0 0 8 10 (-28707957821540) true).map Grid.toRows)
private def box17503_3_gram843_right : Option (Grid 11) := box17503_3_gram843_rightRows.map Grid.ofRows
private theorem box17503_3_gram843_right_eq : splitChild? row17503Orientation.signs box17503_3_gram843_run32 0 0 8 10 (-28707957821540) true = box17503_3_gram843_right := by decide +kernel

private def box17503_3_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram843_left.bind (run row17503Orientation.signs 8 0x7192976292a17251a941a9219721a92021977296927697a491a4a9829762905274a17451725121a07296a28592859183954375a154a182a075a893a853a851a850a8a28587a3a381))).map Grid.toRows)
private def box17503_3_gram844_run0 : Option (Grid 11) := box17503_3_gram844_run0Rows.map Grid.ofRows
private theorem box17503_3_gram844_run0_eq : (box17503_3_gram843_left.bind (run row17503Orientation.signs 8 0x7192976292a17251a941a9219721a92021977296927697a491a4a9829762905274a17451725121a07296a28592859183954375a154a182a075a893a853a851a850a8a28587a3a381)) = box17503_3_gram844_run0 := by decide +kernel

private def box17503_3_gram844_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram844_run0.bind (run row17503Orientation.signs 8 0x7192976292a17251a941a9219721a92021977296927697a491a4a9829762905274a17451725121a07296a28592859183954375a154a182a0))).map Grid.toRows)
private def box17503_3_gram844_run8 : Option (Grid 11) := box17503_3_gram844_run8Rows.map Grid.ofRows
private theorem box17503_3_gram844_run8_eq : (box17503_3_gram844_run0.bind (run row17503Orientation.signs 8 0x7192976292a17251a941a9219721a92021977296927697a491a4a9829762905274a17451725121a07296a28592859183954375a154a182a0)) = box17503_3_gram844_run8 := by decide +kernel

private def box17503_3_gram844_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram844_run8.bind (run row17503Orientation.signs 8 0x7192976292a17251a941a9219721a92021977296927697a491a4a9829762905274a17451725121a0))).map Grid.toRows)
private def box17503_3_gram844_run16 : Option (Grid 11) := box17503_3_gram844_run16Rows.map Grid.ofRows
private theorem box17503_3_gram844_run16_eq : (box17503_3_gram844_run8.bind (run row17503Orientation.signs 8 0x7192976292a17251a941a9219721a92021977296927697a491a4a9829762905274a17451725121a0)) = box17503_3_gram844_run16 := by decide +kernel

private def box17503_3_gram844_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram844_run16.bind (run row17503Orientation.signs 8 0x7192976292a17251a941a9219721a92021977296927697a4))).map Grid.toRows)
private def box17503_3_gram844_run24 : Option (Grid 11) := box17503_3_gram844_run24Rows.map Grid.ofRows
private theorem box17503_3_gram844_run24_eq : (box17503_3_gram844_run16.bind (run row17503Orientation.signs 8 0x7192976292a17251a941a9219721a92021977296927697a4)) = box17503_3_gram844_run24 := by decide +kernel

private def box17503_3_gram844_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram844_run24.bind (run row17503Orientation.signs 4 0x7192976292a17251))).map Grid.toRows)
private def box17503_3_gram844_run32 : Option (Grid 11) := box17503_3_gram844_run32Rows.map Grid.ofRows
private theorem box17503_3_gram844_run32_eq : (box17503_3_gram844_run24.bind (run row17503Orientation.signs 4 0x7192976292a17251)) = box17503_3_gram844_run32 := by decide +kernel

private theorem box17503_3_gram844_run : box17503_3_gram843_left.bind (run row17503Orientation.signs 36 0x7192976292a17251a941a9219721a92021977296927697a491a4a9829762905274a17451725121a07296a28592859183954375a154a182a075a893a853a851a850a8a28587a3a381) = box17503_3_gram844_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x7192976292a17251a941a9219721a92021977296927697a491a4a9829762905274a17451725121a07296a28592859183954375a154a182a075a893a853a851a850a8a28587a3a381 box17503_3_gram844_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x7192976292a17251a941a9219721a92021977296927697a491a4a9829762905274a17451725121a07296a28592859183954375a154a182a0 box17503_3_gram844_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x7192976292a17251a941a9219721a92021977296927697a491a4a9829762905274a17451725121a0 box17503_3_gram844_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x7192976292a17251a941a9219721a92021977296927697a4 box17503_3_gram844_run24_eq (box17503_3_gram844_run32_eq))))

def box17503_3_gram844 : Tree 11 := .close 36 0x7192976292a17251a941a9219721a92021977296927697a491a4a9829762905274a17451725121a07296a28592859183954375a154a182a075a893a853a851a850a8a28587a3a381
private theorem box17503_3_gram844_checked : box17503_3_gram844.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram843_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram844_run (by decide +kernel)

private def box17503_3_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram843_right.bind (run row17503Orientation.signs 8 0x932132a721a72197a28772969276a2859285728597a491a49543a98287a175a174a154a17451923182a021a0324075a893a853a832a851a843984298a285918487a384a192a140a1a381a08182a021a0))).map Grid.toRows)
private def box17503_3_gram845_run0 : Option (Grid 11) := box17503_3_gram845_run0Rows.map Grid.ofRows
private theorem box17503_3_gram845_run0_eq : (box17503_3_gram843_right.bind (run row17503Orientation.signs 8 0x932132a721a72197a28772969276a2859285728597a491a49543a98287a175a174a154a17451923182a021a0324075a893a853a832a851a843984298a285918487a384a192a140a1a381a08182a021a0)) = box17503_3_gram845_run0 := by decide +kernel

private def box17503_3_gram845_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram845_run0.bind (run row17503Orientation.signs 8 0x932132a721a72197a28772969276a2859285728597a491a49543a98287a175a174a154a17451923182a021a0324075a893a853a832a851a843984298a2859184))).map Grid.toRows)
private def box17503_3_gram845_run8 : Option (Grid 11) := box17503_3_gram845_run8Rows.map Grid.ofRows
private theorem box17503_3_gram845_run8_eq : (box17503_3_gram845_run0.bind (run row17503Orientation.signs 8 0x932132a721a72197a28772969276a2859285728597a491a49543a98287a175a174a154a17451923182a021a0324075a893a853a832a851a843984298a2859184)) = box17503_3_gram845_run8 := by decide +kernel

private def box17503_3_gram845_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram845_run8.bind (run row17503Orientation.signs 8 0x932132a721a72197a28772969276a2859285728597a491a49543a98287a175a174a154a17451923182a021a0324075a8))).map Grid.toRows)
private def box17503_3_gram845_run16 : Option (Grid 11) := box17503_3_gram845_run16Rows.map Grid.ofRows
private theorem box17503_3_gram845_run16_eq : (box17503_3_gram845_run8.bind (run row17503Orientation.signs 8 0x932132a721a72197a28772969276a2859285728597a491a49543a98287a175a174a154a17451923182a021a0324075a8)) = box17503_3_gram845_run16 := by decide +kernel

private def box17503_3_gram845_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram845_run16.bind (run row17503Orientation.signs 8 0x932132a721a72197a28772969276a2859285728597a491a49543a98287a175a1))).map Grid.toRows)
private def box17503_3_gram845_run24 : Option (Grid 11) := box17503_3_gram845_run24Rows.map Grid.ofRows
private theorem box17503_3_gram845_run24_eq : (box17503_3_gram845_run16.bind (run row17503Orientation.signs 8 0x932132a721a72197a28772969276a2859285728597a491a49543a98287a175a1)) = box17503_3_gram845_run24 := by decide +kernel

private def box17503_3_gram845_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram845_run24.bind (run row17503Orientation.signs 8 0x932132a721a72197a28772969276a285))).map Grid.toRows)
private def box17503_3_gram845_run32 : Option (Grid 11) := box17503_3_gram845_run32Rows.map Grid.ofRows
private theorem box17503_3_gram845_run32_eq : (box17503_3_gram845_run24.bind (run row17503Orientation.signs 8 0x932132a721a72197a28772969276a285)) = box17503_3_gram845_run32 := by decide +kernel

private theorem box17503_3_gram845_run : box17503_3_gram843_right.bind (run row17503Orientation.signs 40 0x932132a721a72197a28772969276a2859285728597a491a49543a98287a175a174a154a17451923182a021a0324075a893a853a832a851a843984298a285918487a384a192a140a1a381a08182a021a0) = box17503_3_gram845_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x932132a721a72197a28772969276a2859285728597a491a49543a98287a175a174a154a17451923182a021a0324075a893a853a832a851a843984298a285918487a384a192a140a1a381a08182a021a0 box17503_3_gram845_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x932132a721a72197a28772969276a2859285728597a491a49543a98287a175a174a154a17451923182a021a0324075a893a853a832a851a843984298a2859184 box17503_3_gram845_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x932132a721a72197a28772969276a2859285728597a491a49543a98287a175a174a154a17451923182a021a0324075a8 box17503_3_gram845_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x932132a721a72197a28772969276a2859285728597a491a49543a98287a175a1 box17503_3_gram845_run24_eq (box17503_3_gram845_run32_eq))))

def box17503_3_gram845 : Tree 11 := .close 40 0x932132a721a72197a28772969276a2859285728597a491a49543a98287a175a174a154a17451923182a021a0324075a893a853a832a851a843984298a285918487a384a192a140a1a381a08182a021a0
private theorem box17503_3_gram845_checked : box17503_3_gram845.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram843_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram845_run (by decide +kernel)

def box17503_3_gram843 : Tree 11 := .split 35 0xa28582a0a28582a0a28582a042a0a28582a0a28582a0a285a94182a0a2859183938182a0a285918382a0a28582a0a28582a054a1a25151a851a49184908484a140a1a371a041 8 10 (-28707957821540) box17503_3_gram844 box17503_3_gram845
private theorem box17503_3_gram843_checked : box17503_3_gram843.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram841_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram843_run box17503_3_gram843_left_eq box17503_3_gram843_right_eq box17503_3_gram844_checked box17503_3_gram845_checked

def box17503_3_gram841 : Tree 11 := .split 10 0x903193814381918484a1a08184a0a083a3818031 1 10 (131618257127873) box17503_3_gram842 box17503_3_gram843
private theorem box17503_3_gram841_checked : box17503_3_gram841.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram840_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram841_run box17503_3_gram841_left_eq box17503_3_gram841_right_eq box17503_3_gram842_checked box17503_3_gram843_checked

private def box17503_3_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram840_right.bind (run row17503Orientation.signs 6 0x918393819183938191838431))).map Grid.toRows)
private def box17503_3_gram846_run0 : Option (Grid 11) := box17503_3_gram846_run0Rows.map Grid.ofRows
private theorem box17503_3_gram846_run0_eq : (box17503_3_gram840_right.bind (run row17503Orientation.signs 6 0x918393819183938191838431)) = box17503_3_gram846_run0 := by decide +kernel

private theorem box17503_3_gram846_run : box17503_3_gram840_right.bind (run row17503Orientation.signs 6 0x918393819183938191838431) = box17503_3_gram846_run0 :=
  box17503_3_gram846_run0_eq

private def box17503_3_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram846_run0 0 0 1 10 (131618257127873) false).map Grid.toRows)
private def box17503_3_gram846_left : Option (Grid 11) := box17503_3_gram846_leftRows.map Grid.ofRows
private theorem box17503_3_gram846_left_eq : splitChild? row17503Orientation.signs box17503_3_gram846_run0 0 0 1 10 (131618257127873) false = box17503_3_gram846_left := by decide +kernel

private def box17503_3_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram846_run0 0 0 1 10 (131618257127873) true).map Grid.toRows)
private def box17503_3_gram846_right : Option (Grid 11) := box17503_3_gram846_rightRows.map Grid.ofRows
private theorem box17503_3_gram846_right_eq : splitChild? row17503Orientation.signs box17503_3_gram846_run0 0 0 1 10 (131618257127873) true = box17503_3_gram846_right := by decide +kernel

private def box17503_3_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram846_left.bind (run row17503Orientation.signs 8 0xa37171a4745187a575a154a1438151a884a1a9419031))).map Grid.toRows)
private def box17503_3_gram847_run0 : Option (Grid 11) := box17503_3_gram847_run0Rows.map Grid.ofRows
private theorem box17503_3_gram847_run0_eq : (box17503_3_gram846_left.bind (run row17503Orientation.signs 8 0xa37171a4745187a575a154a1438151a884a1a9419031)) = box17503_3_gram847_run0 := by decide +kernel

private def box17503_3_gram847_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram847_run0.bind (run row17503Orientation.signs 3 0xa37171a47451))).map Grid.toRows)
private def box17503_3_gram847_run8 : Option (Grid 11) := box17503_3_gram847_run8Rows.map Grid.ofRows
private theorem box17503_3_gram847_run8_eq : (box17503_3_gram847_run0.bind (run row17503Orientation.signs 3 0xa37171a47451)) = box17503_3_gram847_run8 := by decide +kernel

private theorem box17503_3_gram847_run : box17503_3_gram846_left.bind (run row17503Orientation.signs 11 0xa37171a4745187a575a154a1438151a884a1a9419031) = box17503_3_gram847_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa37171a4745187a575a154a1438151a884a1a9419031 box17503_3_gram847_run0_eq (box17503_3_gram847_run8_eq)

private def box17503_3_gram847_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram847_run8 0 0 8 10 (-28707957821540) false).map Grid.toRows)
private def box17503_3_gram847_left : Option (Grid 11) := box17503_3_gram847_leftRows.map Grid.ofRows
private theorem box17503_3_gram847_left_eq : splitChild? row17503Orientation.signs box17503_3_gram847_run8 0 0 8 10 (-28707957821540) false = box17503_3_gram847_left := by decide +kernel

private def box17503_3_gram847_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram847_run8 0 0 8 10 (-28707957821540) true).map Grid.toRows)
private def box17503_3_gram847_right : Option (Grid 11) := box17503_3_gram847_rightRows.map Grid.ofRows
private theorem box17503_3_gram847_right_eq : splitChild? row17503Orientation.signs box17503_3_gram847_run8 0 0 8 10 (-28707957821540) true = box17503_3_gram847_right := by decide +kernel

private def box17503_3_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram847_left.bind (run row17503Orientation.signs 3 0x75a1a25151a8))).map Grid.toRows)
private def box17503_3_gram848_run0 : Option (Grid 11) := box17503_3_gram848_run0Rows.map Grid.ofRows
private theorem box17503_3_gram848_run0_eq : (box17503_3_gram847_left.bind (run row17503Orientation.signs 3 0x75a1a25151a8)) = box17503_3_gram848_run0 := by decide +kernel

private theorem box17503_3_gram848_run : box17503_3_gram847_left.bind (run row17503Orientation.signs 3 0x75a1a25151a8) = box17503_3_gram848_run0 :=
  box17503_3_gram848_run0_eq

private def box17503_3_gram848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram848_run0 0 0 1 8 (183490397521799) false).map Grid.toRows)
private def box17503_3_gram848_left : Option (Grid 11) := box17503_3_gram848_leftRows.map Grid.ofRows
private theorem box17503_3_gram848_left_eq : splitChild? row17503Orientation.signs box17503_3_gram848_run0 0 0 1 8 (183490397521799) false = box17503_3_gram848_left := by decide +kernel

private def box17503_3_gram848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram848_run0 0 0 1 8 (183490397521799) true).map Grid.toRows)
private def box17503_3_gram848_right : Option (Grid 11) := box17503_3_gram848_rightRows.map Grid.ofRows
private theorem box17503_3_gram848_right_eq : splitChild? row17503Orientation.signs box17503_3_gram848_run0 0 0 1 8 (183490397521799) true = box17503_3_gram848_right := by decide +kernel

private def box17503_3_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram848_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276a28592a19781a2517251a94182a0215075a851a850a8a0879184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_3_gram849_run0 : Option (Grid 11) := box17503_3_gram849_run0Rows.map Grid.ofRows
private theorem box17503_3_gram849_run0_eq : (box17503_3_gram848_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276a28592a19781a2517251a94182a0215075a851a850a8a0879184918387a184a1a3819381a0818031)) = box17503_3_gram849_run0 := by decide +kernel

private def box17503_3_gram849_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram849_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276a28592a19781a2517251a94182a0215075a851a850a8a087))).map Grid.toRows)
private def box17503_3_gram849_run8 : Option (Grid 11) := box17503_3_gram849_run8Rows.map Grid.ofRows
private theorem box17503_3_gram849_run8_eq : (box17503_3_gram849_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276a28592a19781a2517251a94182a0215075a851a850a8a087)) = box17503_3_gram849_run8 := by decide +kernel

private def box17503_3_gram849_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram849_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276a28592a19781a251))).map Grid.toRows)
private def box17503_3_gram849_run16 : Option (Grid 11) := box17503_3_gram849_run16Rows.map Grid.ofRows
private theorem box17503_3_gram849_run16_eq : (box17503_3_gram849_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276a28592a19781a251)) = box17503_3_gram849_run16 := by decide +kernel

private def box17503_3_gram849_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram849_run16.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_3_gram849_run24 : Option (Grid 11) := box17503_3_gram849_run24Rows.map Grid.ofRows
private theorem box17503_3_gram849_run24_eq : (box17503_3_gram849_run16.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_3_gram849_run24 := by decide +kernel

private theorem box17503_3_gram849_run : box17503_3_gram848_left.bind (run row17503Orientation.signs 26 0x321032a921a993a8a2989276a28592a19781a2517251a94182a0215075a851a850a8a0879184918387a184a1a3819381a0818031) = box17503_3_gram849_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x321032a921a993a8a2989276a28592a19781a2517251a94182a0215075a851a850a8a0879184918387a184a1a3819381a0818031 box17503_3_gram849_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a921a993a8a2989276a28592a19781a2517251a94182a0215075a851a850a8a087 box17503_3_gram849_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a993a8a2989276a28592a19781a251 box17503_3_gram849_run16_eq (box17503_3_gram849_run24_eq)))

def box17503_3_gram849 : Tree 11 := .close 26 0x321032a921a993a8a2989276a28592a19781a2517251a94182a0215075a851a850a8a0879184918387a184a1a3819381a0818031
private theorem box17503_3_gram849_checked : box17503_3_gram849.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram848_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram849_run (by decide +kernel)

private def box17503_3_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram848_right.bind (run row17503Orientation.signs 8 0x80944093905293a892769285954397a154a17251a94182a0215093a853a851a850a89184918384a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram850_run0 : Option (Grid 11) := box17503_3_gram850_run0Rows.map Grid.ofRows
private theorem box17503_3_gram850_run0_eq : (box17503_3_gram848_right.bind (run row17503Orientation.signs 8 0x80944093905293a892769285954397a154a17251a94182a0215093a853a851a850a89184918384a140a1a38193814381a0818031)) = box17503_3_gram850_run0 := by decide +kernel

private def box17503_3_gram850_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram850_run0.bind (run row17503Orientation.signs 8 0x80944093905293a892769285954397a154a17251a94182a0215093a853a851a850a89184))).map Grid.toRows)
private def box17503_3_gram850_run8 : Option (Grid 11) := box17503_3_gram850_run8Rows.map Grid.ofRows
private theorem box17503_3_gram850_run8_eq : (box17503_3_gram850_run0.bind (run row17503Orientation.signs 8 0x80944093905293a892769285954397a154a17251a94182a0215093a853a851a850a89184)) = box17503_3_gram850_run8 := by decide +kernel

private def box17503_3_gram850_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram850_run8.bind (run row17503Orientation.signs 8 0x80944093905293a892769285954397a154a17251))).map Grid.toRows)
private def box17503_3_gram850_run16 : Option (Grid 11) := box17503_3_gram850_run16Rows.map Grid.ofRows
private theorem box17503_3_gram850_run16_eq : (box17503_3_gram850_run8.bind (run row17503Orientation.signs 8 0x80944093905293a892769285954397a154a17251)) = box17503_3_gram850_run16 := by decide +kernel

private def box17503_3_gram850_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram850_run16.bind (run row17503Orientation.signs 2 0x80944093))).map Grid.toRows)
private def box17503_3_gram850_run24 : Option (Grid 11) := box17503_3_gram850_run24Rows.map Grid.ofRows
private theorem box17503_3_gram850_run24_eq : (box17503_3_gram850_run16.bind (run row17503Orientation.signs 2 0x80944093)) = box17503_3_gram850_run24 := by decide +kernel

private theorem box17503_3_gram850_run : box17503_3_gram848_right.bind (run row17503Orientation.signs 26 0x80944093905293a892769285954397a154a17251a94182a0215093a853a851a850a89184918384a140a1a38193814381a0818031) = box17503_3_gram850_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x80944093905293a892769285954397a154a17251a94182a0215093a853a851a850a89184918384a140a1a38193814381a0818031 box17503_3_gram850_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x80944093905293a892769285954397a154a17251a94182a0215093a853a851a850a89184 box17503_3_gram850_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x80944093905293a892769285954397a154a17251 box17503_3_gram850_run16_eq (box17503_3_gram850_run24_eq)))

def box17503_3_gram850 : Tree 11 := .close 26 0x80944093905293a892769285954397a154a17251a94182a0215093a853a851a850a89184918384a140a1a38193814381a0818031
private theorem box17503_3_gram850_checked : box17503_3_gram850.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram848_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram850_run (by decide +kernel)

def box17503_3_gram848 : Tree 11 := .split 3 0x75a1a25151a8 1 8 (183490397521799) box17503_3_gram849 box17503_3_gram850
private theorem box17503_3_gram848_checked : box17503_3_gram848.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram847_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram848_run box17503_3_gram848_left_eq box17503_3_gram848_right_eq box17503_3_gram849_checked box17503_3_gram850_checked

private def box17503_3_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram847_right.bind (run row17503Orientation.signs 8 0x93212130321091a821977296927632949271a94197a893a891a8729642969276918392a1a94197a893a891a89183a94193a8918372514251a94193a8918387a175a154a19381a251a94151a8439887a5918484a1a381))).map Grid.toRows)
private def box17503_3_gram851_run0 : Option (Grid 11) := box17503_3_gram851_run0Rows.map Grid.ofRows
private theorem box17503_3_gram851_run0_eq : (box17503_3_gram847_right.bind (run row17503Orientation.signs 8 0x93212130321091a821977296927632949271a94197a893a891a8729642969276918392a1a94197a893a891a89183a94193a8918372514251a94193a8918387a175a154a19381a251a94151a8439887a5918484a1a381)) = box17503_3_gram851_run0 := by decide +kernel

private def box17503_3_gram851_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram851_run0.bind (run row17503Orientation.signs 8 0x93212130321091a821977296927632949271a94197a893a891a8729642969276918392a1a94197a893a891a89183a94193a8918372514251a94193a8918387a175a154a19381))).map Grid.toRows)
private def box17503_3_gram851_run8 : Option (Grid 11) := box17503_3_gram851_run8Rows.map Grid.ofRows
private theorem box17503_3_gram851_run8_eq : (box17503_3_gram851_run0.bind (run row17503Orientation.signs 8 0x93212130321091a821977296927632949271a94197a893a891a8729642969276918392a1a94197a893a891a89183a94193a8918372514251a94193a8918387a175a154a19381)) = box17503_3_gram851_run8 := by decide +kernel

private def box17503_3_gram851_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram851_run8.bind (run row17503Orientation.signs 8 0x93212130321091a821977296927632949271a94197a893a891a8729642969276918392a1a94197a893a891a89183a94193a891837251))).map Grid.toRows)
private def box17503_3_gram851_run16 : Option (Grid 11) := box17503_3_gram851_run16Rows.map Grid.ofRows
private theorem box17503_3_gram851_run16_eq : (box17503_3_gram851_run8.bind (run row17503Orientation.signs 8 0x93212130321091a821977296927632949271a94197a893a891a8729642969276918392a1a94197a893a891a89183a94193a891837251)) = box17503_3_gram851_run16 := by decide +kernel

private def box17503_3_gram851_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram851_run16.bind (run row17503Orientation.signs 8 0x93212130321091a821977296927632949271a94197a893a891a8729642969276918392a1a941))).map Grid.toRows)
private def box17503_3_gram851_run24 : Option (Grid 11) := box17503_3_gram851_run24Rows.map Grid.ofRows
private theorem box17503_3_gram851_run24_eq : (box17503_3_gram851_run16.bind (run row17503Orientation.signs 8 0x93212130321091a821977296927632949271a94197a893a891a8729642969276918392a1a941)) = box17503_3_gram851_run24 := by decide +kernel

private def box17503_3_gram851_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram851_run24.bind (run row17503Orientation.signs 8 0x93212130321091a821977296927632949271a94197a8))).map Grid.toRows)
private def box17503_3_gram851_run32 : Option (Grid 11) := box17503_3_gram851_run32Rows.map Grid.ofRows
private theorem box17503_3_gram851_run32_eq : (box17503_3_gram851_run24.bind (run row17503Orientation.signs 8 0x93212130321091a821977296927632949271a94197a8)) = box17503_3_gram851_run32 := by decide +kernel

private def box17503_3_gram851_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram851_run32.bind (run row17503Orientation.signs 3 0x932121303210))).map Grid.toRows)
private def box17503_3_gram851_run40 : Option (Grid 11) := box17503_3_gram851_run40Rows.map Grid.ofRows
private theorem box17503_3_gram851_run40_eq : (box17503_3_gram851_run32.bind (run row17503Orientation.signs 3 0x932121303210)) = box17503_3_gram851_run40 := by decide +kernel

private theorem box17503_3_gram851_run : box17503_3_gram847_right.bind (run row17503Orientation.signs 43 0x93212130321091a821977296927632949271a94197a893a891a8729642969276918392a1a94197a893a891a89183a94193a8918372514251a94193a8918387a175a154a19381a251a94151a8439887a5918484a1a381) = box17503_3_gram851_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x93212130321091a821977296927632949271a94197a893a891a8729642969276918392a1a94197a893a891a89183a94193a8918372514251a94193a8918387a175a154a19381a251a94151a8439887a5918484a1a381 box17503_3_gram851_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x93212130321091a821977296927632949271a94197a893a891a8729642969276918392a1a94197a893a891a89183a94193a8918372514251a94193a8918387a175a154a19381 box17503_3_gram851_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x93212130321091a821977296927632949271a94197a893a891a8729642969276918392a1a94197a893a891a89183a94193a891837251 box17503_3_gram851_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x93212130321091a821977296927632949271a94197a893a891a8729642969276918392a1a941 box17503_3_gram851_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x93212130321091a821977296927632949271a94197a8 box17503_3_gram851_run32_eq (box17503_3_gram851_run40_eq)))))

def box17503_3_gram851 : Tree 11 := .close 43 0x93212130321091a821977296927632949271a94197a893a891a8729642969276918392a1a94197a893a891a89183a94193a8918372514251a94193a8918387a175a154a19381a251a94151a8439887a5918484a1a381
private theorem box17503_3_gram851_checked : box17503_3_gram851.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram847_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram851_run (by decide +kernel)

def box17503_3_gram847 : Tree 11 := .split 11 0xa37171a4745187a575a154a1438151a884a1a9419031 8 10 (-28707957821540) box17503_3_gram848 box17503_3_gram851
private theorem box17503_3_gram847_checked : box17503_3_gram847.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram846_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram847_run box17503_3_gram847_left_eq box17503_3_gram847_right_eq box17503_3_gram848_checked box17503_3_gram851_checked

private def box17503_3_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram846_right.bind (run row17503Orientation.signs 5 0x54a151a891a451a4a371))).map Grid.toRows)
private def box17503_3_gram852_run0 : Option (Grid 11) := box17503_3_gram852_run0Rows.map Grid.ofRows
private theorem box17503_3_gram852_run0_eq : (box17503_3_gram846_right.bind (run row17503Orientation.signs 5 0x54a151a891a451a4a371)) = box17503_3_gram852_run0 := by decide +kernel

private theorem box17503_3_gram852_run : box17503_3_gram846_right.bind (run row17503Orientation.signs 5 0x54a151a891a451a4a371) = box17503_3_gram852_run0 :=
  box17503_3_gram852_run0_eq

private def box17503_3_gram852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram852_run0 0 0 8 10 (-28707957821540) false).map Grid.toRows)
private def box17503_3_gram852_left : Option (Grid 11) := box17503_3_gram852_leftRows.map Grid.ofRows
private theorem box17503_3_gram852_left_eq : splitChild? row17503Orientation.signs box17503_3_gram852_run0 0 0 8 10 (-28707957821540) false = box17503_3_gram852_left := by decide +kernel

private def box17503_3_gram852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram852_run0 0 0 8 10 (-28707957821540) true).map Grid.toRows)
private def box17503_3_gram852_right : Option (Grid 11) := box17503_3_gram852_rightRows.map Grid.ofRows
private theorem box17503_3_gram852_right_eq : splitChild? row17503Orientation.signs box17503_3_gram852_run0 0 0 8 10 (-28707957821540) true = box17503_3_gram852_right := by decide +kernel

private def box17503_3_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram852_left.bind (run row17503Orientation.signs 8 0x918393a8a941918374a17451a25193a851a8a381a941))).map Grid.toRows)
private def box17503_3_gram853_run0 : Option (Grid 11) := box17503_3_gram853_run0Rows.map Grid.ofRows
private theorem box17503_3_gram853_run0_eq : (box17503_3_gram852_left.bind (run row17503Orientation.signs 8 0x918393a8a941918374a17451a25193a851a8a381a941)) = box17503_3_gram853_run0 := by decide +kernel

private def box17503_3_gram853_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram853_run0.bind (run row17503Orientation.signs 3 0x918393a8a941))).map Grid.toRows)
private def box17503_3_gram853_run8 : Option (Grid 11) := box17503_3_gram853_run8Rows.map Grid.ofRows
private theorem box17503_3_gram853_run8_eq : (box17503_3_gram853_run0.bind (run row17503Orientation.signs 3 0x918393a8a941)) = box17503_3_gram853_run8 := by decide +kernel

private theorem box17503_3_gram853_run : box17503_3_gram852_left.bind (run row17503Orientation.signs 11 0x918393a8a941918374a17451a25193a851a8a381a941) = box17503_3_gram853_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x918393a8a941918374a17451a25193a851a8a381a941 box17503_3_gram853_run0_eq (box17503_3_gram853_run8_eq)

private def box17503_3_gram853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram853_run8 0 0 1 8 (183490397521799) false).map Grid.toRows)
private def box17503_3_gram853_left : Option (Grid 11) := box17503_3_gram853_leftRows.map Grid.ofRows
private theorem box17503_3_gram853_left_eq : splitChild? row17503Orientation.signs box17503_3_gram853_run8 0 0 1 8 (183490397521799) false = box17503_3_gram853_left := by decide +kernel

private def box17503_3_gram853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram853_run8 0 0 1 8 (183490397521799) true).map Grid.toRows)
private def box17503_3_gram853_right : Option (Grid 11) := box17503_3_gram853_rightRows.map Grid.ofRows
private theorem box17503_3_gram853_right_eq : splitChild? row17503Orientation.signs box17503_3_gram853_run8 0 0 1 8 (183490397521799) true = box17503_3_gram853_right := by decide +kernel

private def box17503_3_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram853_left.bind (run row17503Orientation.signs 8 0x429882a742a7729692768295a28592857251425182a097a895a8954387a175a154a14381a251a941215053a851a850a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_3_gram854_run0 : Option (Grid 11) := box17503_3_gram854_run0Rows.map Grid.ofRows
private theorem box17503_3_gram854_run0_eq : (box17503_3_gram853_left.bind (run row17503Orientation.signs 8 0x429882a742a7729692768295a28592857251425182a097a895a8954387a175a154a14381a251a941215053a851a850a8918487a384a1a381a0818031)) = box17503_3_gram854_run0 := by decide +kernel

private def box17503_3_gram854_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram854_run0.bind (run row17503Orientation.signs 8 0x429882a742a7729692768295a28592857251425182a097a895a8954387a175a154a14381a251a941215053a8))).map Grid.toRows)
private def box17503_3_gram854_run8 : Option (Grid 11) := box17503_3_gram854_run8Rows.map Grid.ofRows
private theorem box17503_3_gram854_run8_eq : (box17503_3_gram854_run0.bind (run row17503Orientation.signs 8 0x429882a742a7729692768295a28592857251425182a097a895a8954387a175a154a14381a251a941215053a8)) = box17503_3_gram854_run8 := by decide +kernel

private def box17503_3_gram854_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram854_run8.bind (run row17503Orientation.signs 8 0x429882a742a7729692768295a28592857251425182a097a895a89543))).map Grid.toRows)
private def box17503_3_gram854_run16 : Option (Grid 11) := box17503_3_gram854_run16Rows.map Grid.ofRows
private theorem box17503_3_gram854_run16_eq : (box17503_3_gram854_run8.bind (run row17503Orientation.signs 8 0x429882a742a7729692768295a28592857251425182a097a895a89543)) = box17503_3_gram854_run16 := by decide +kernel

private def box17503_3_gram854_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram854_run16.bind (run row17503Orientation.signs 6 0x429882a742a7729692768295))).map Grid.toRows)
private def box17503_3_gram854_run24 : Option (Grid 11) := box17503_3_gram854_run24Rows.map Grid.ofRows
private theorem box17503_3_gram854_run24_eq : (box17503_3_gram854_run16.bind (run row17503Orientation.signs 6 0x429882a742a7729692768295)) = box17503_3_gram854_run24 := by decide +kernel

private theorem box17503_3_gram854_run : box17503_3_gram853_left.bind (run row17503Orientation.signs 30 0x429882a742a7729692768295a28592857251425182a097a895a8954387a175a154a14381a251a941215053a851a850a8918487a384a1a381a0818031) = box17503_3_gram854_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x429882a742a7729692768295a28592857251425182a097a895a8954387a175a154a14381a251a941215053a851a850a8918487a384a1a381a0818031 box17503_3_gram854_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x429882a742a7729692768295a28592857251425182a097a895a8954387a175a154a14381a251a941215053a8 box17503_3_gram854_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x429882a742a7729692768295a28592857251425182a097a895a89543 box17503_3_gram854_run16_eq (box17503_3_gram854_run24_eq)))

def box17503_3_gram854 : Tree 11 := .close 30 0x429882a742a7729692768295a28592857251425182a097a895a8954387a175a154a14381a251a941215053a851a850a8918487a384a1a381a0818031
private theorem box17503_3_gram854_checked : box17503_3_gram854.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram853_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram854_run (by decide +kernel)

private def box17503_3_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram853_right.bind (run row17503Orientation.signs 8 0x2054429350929052504250a140a14251a0413240952095a890a842985098409882959285849390524381a94182a095a893a8a285928584939183954354a14381a94182a093a853a851a850a8918384a150a140a1a381a08190318031))).map Grid.toRows)
private def box17503_3_gram855_run0 : Option (Grid 11) := box17503_3_gram855_run0Rows.map Grid.ofRows
private theorem box17503_3_gram855_run0_eq : (box17503_3_gram853_right.bind (run row17503Orientation.signs 8 0x2054429350929052504250a140a14251a0413240952095a890a842985098409882959285849390524381a94182a095a893a8a285928584939183954354a14381a94182a093a853a851a850a8918384a150a140a1a381a08190318031)) = box17503_3_gram855_run0 := by decide +kernel

private def box17503_3_gram855_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram855_run0.bind (run row17503Orientation.signs 8 0x2054429350929052504250a140a14251a0413240952095a890a842985098409882959285849390524381a94182a095a893a8a285928584939183954354a14381a94182a093a853a851a850a8))).map Grid.toRows)
private def box17503_3_gram855_run8 : Option (Grid 11) := box17503_3_gram855_run8Rows.map Grid.ofRows
private theorem box17503_3_gram855_run8_eq : (box17503_3_gram855_run0.bind (run row17503Orientation.signs 8 0x2054429350929052504250a140a14251a0413240952095a890a842985098409882959285849390524381a94182a095a893a8a285928584939183954354a14381a94182a093a853a851a850a8)) = box17503_3_gram855_run8 := by decide +kernel

private def box17503_3_gram855_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram855_run8.bind (run row17503Orientation.signs 8 0x2054429350929052504250a140a14251a0413240952095a890a842985098409882959285849390524381a94182a095a893a8a2859285849391839543))).map Grid.toRows)
private def box17503_3_gram855_run16 : Option (Grid 11) := box17503_3_gram855_run16Rows.map Grid.ofRows
private theorem box17503_3_gram855_run16_eq : (box17503_3_gram855_run8.bind (run row17503Orientation.signs 8 0x2054429350929052504250a140a14251a0413240952095a890a842985098409882959285849390524381a94182a095a893a8a2859285849391839543)) = box17503_3_gram855_run16 := by decide +kernel

private def box17503_3_gram855_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram855_run16.bind (run row17503Orientation.signs 8 0x2054429350929052504250a140a14251a0413240952095a890a842985098409882959285849390524381a941))).map Grid.toRows)
private def box17503_3_gram855_run24 : Option (Grid 11) := box17503_3_gram855_run24Rows.map Grid.ofRows
private theorem box17503_3_gram855_run24_eq : (box17503_3_gram855_run16.bind (run row17503Orientation.signs 8 0x2054429350929052504250a140a14251a0413240952095a890a842985098409882959285849390524381a941)) = box17503_3_gram855_run24 := by decide +kernel

private def box17503_3_gram855_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram855_run24.bind (run row17503Orientation.signs 8 0x2054429350929052504250a140a14251a0413240952095a890a84298))).map Grid.toRows)
private def box17503_3_gram855_run32 : Option (Grid 11) := box17503_3_gram855_run32Rows.map Grid.ofRows
private theorem box17503_3_gram855_run32_eq : (box17503_3_gram855_run24.bind (run row17503Orientation.signs 8 0x2054429350929052504250a140a14251a0413240952095a890a84298)) = box17503_3_gram855_run32 := by decide +kernel

private def box17503_3_gram855_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram855_run32.bind (run row17503Orientation.signs 6 0x2054429350929052504250a1))).map Grid.toRows)
private def box17503_3_gram855_run40 : Option (Grid 11) := box17503_3_gram855_run40Rows.map Grid.ofRows
private theorem box17503_3_gram855_run40_eq : (box17503_3_gram855_run32.bind (run row17503Orientation.signs 6 0x2054429350929052504250a1)) = box17503_3_gram855_run40 := by decide +kernel

private theorem box17503_3_gram855_run : box17503_3_gram853_right.bind (run row17503Orientation.signs 46 0x2054429350929052504250a140a14251a0413240952095a890a842985098409882959285849390524381a94182a095a893a8a285928584939183954354a14381a94182a093a853a851a850a8918384a150a140a1a381a08190318031) = box17503_3_gram855_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x2054429350929052504250a140a14251a0413240952095a890a842985098409882959285849390524381a94182a095a893a8a285928584939183954354a14381a94182a093a853a851a850a8918384a150a140a1a381a08190318031 box17503_3_gram855_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x2054429350929052504250a140a14251a0413240952095a890a842985098409882959285849390524381a94182a095a893a8a285928584939183954354a14381a94182a093a853a851a850a8 box17503_3_gram855_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x2054429350929052504250a140a14251a0413240952095a890a842985098409882959285849390524381a94182a095a893a8a2859285849391839543 box17503_3_gram855_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x2054429350929052504250a140a14251a0413240952095a890a842985098409882959285849390524381a941 box17503_3_gram855_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x2054429350929052504250a140a14251a0413240952095a890a84298 box17503_3_gram855_run32_eq (box17503_3_gram855_run40_eq)))))

def box17503_3_gram855 : Tree 11 := .close 46 0x2054429350929052504250a140a14251a0413240952095a890a842985098409882959285849390524381a94182a095a893a8a285928584939183954354a14381a94182a093a853a851a850a8918384a150a140a1a381a08190318031
private theorem box17503_3_gram855_checked : box17503_3_gram855.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram853_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram855_run (by decide +kernel)

def box17503_3_gram853 : Tree 11 := .split 11 0x918393a8a941918374a17451a25193a851a8a381a941 1 8 (183490397521799) box17503_3_gram854 box17503_3_gram855
private theorem box17503_3_gram853_checked : box17503_3_gram853.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram852_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram853_run box17503_3_gram853_left_eq box17503_3_gram853_right_eq box17503_3_gram854_checked box17503_3_gram855_checked

private def box17503_3_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram852_right.bind (run row17503Orientation.signs 8 0x918393a8a94187a5918375a1a25193a851a884a1a381a9419031))).map Grid.toRows)
private def box17503_3_gram856_run0 : Option (Grid 11) := box17503_3_gram856_run0Rows.map Grid.ofRows
private theorem box17503_3_gram856_run0_eq : (box17503_3_gram852_right.bind (run row17503Orientation.signs 8 0x918393a8a94187a5918375a1a25193a851a884a1a381a9419031)) = box17503_3_gram856_run0 := by decide +kernel

private def box17503_3_gram856_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram856_run0.bind (run row17503Orientation.signs 5 0x918393a8a94187a59183))).map Grid.toRows)
private def box17503_3_gram856_run8 : Option (Grid 11) := box17503_3_gram856_run8Rows.map Grid.ofRows
private theorem box17503_3_gram856_run8_eq : (box17503_3_gram856_run0.bind (run row17503Orientation.signs 5 0x918393a8a94187a59183)) = box17503_3_gram856_run8 := by decide +kernel

private theorem box17503_3_gram856_run : box17503_3_gram852_right.bind (run row17503Orientation.signs 13 0x918393a8a94187a5918375a1a25193a851a884a1a381a9419031) = box17503_3_gram856_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x918393a8a94187a5918375a1a25193a851a884a1a381a9419031 box17503_3_gram856_run0_eq (box17503_3_gram856_run8_eq)

private def box17503_3_gram856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram856_run8 0 0 1 8 (183490397521799) false).map Grid.toRows)
private def box17503_3_gram856_left : Option (Grid 11) := box17503_3_gram856_leftRows.map Grid.ofRows
private theorem box17503_3_gram856_left_eq : splitChild? row17503Orientation.signs box17503_3_gram856_run8 0 0 1 8 (183490397521799) false = box17503_3_gram856_left := by decide +kernel

private def box17503_3_gram856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram856_run8 0 0 1 8 (183490397521799) true).map Grid.toRows)
private def box17503_3_gram856_right : Option (Grid 11) := box17503_3_gram856_rightRows.map Grid.ofRows
private theorem box17503_3_gram856_right_eq : splitChild? row17503Orientation.signs box17503_3_gram856_run8 0 0 1 8 (183490397521799) true = box17503_3_gram856_right := by decide +kernel

private def box17503_3_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram856_left.bind (run row17503Orientation.signs 8 0x312032a921a993a892a891a821977296927692a1a2517251a94182a0215097a875a851a850a8918487a184a1a381a081a9418031))).map Grid.toRows)
private def box17503_3_gram857_run0 : Option (Grid 11) := box17503_3_gram857_run0Rows.map Grid.ofRows
private theorem box17503_3_gram857_run0_eq : (box17503_3_gram856_left.bind (run row17503Orientation.signs 8 0x312032a921a993a892a891a821977296927692a1a2517251a94182a0215097a875a851a850a8918487a184a1a381a081a9418031)) = box17503_3_gram857_run0 := by decide +kernel

private def box17503_3_gram857_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram857_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a892a891a821977296927692a1a2517251a94182a0215097a875a851a8))).map Grid.toRows)
private def box17503_3_gram857_run8 : Option (Grid 11) := box17503_3_gram857_run8Rows.map Grid.ofRows
private theorem box17503_3_gram857_run8_eq : (box17503_3_gram857_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a892a891a821977296927692a1a2517251a94182a0215097a875a851a8)) = box17503_3_gram857_run8 := by decide +kernel

private def box17503_3_gram857_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram857_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a892a891a821977296927692a1))).map Grid.toRows)
private def box17503_3_gram857_run16 : Option (Grid 11) := box17503_3_gram857_run16Rows.map Grid.ofRows
private theorem box17503_3_gram857_run16_eq : (box17503_3_gram857_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a892a891a821977296927692a1)) = box17503_3_gram857_run16 := by decide +kernel

private def box17503_3_gram857_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram857_run16.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_3_gram857_run24 : Option (Grid 11) := box17503_3_gram857_run24Rows.map Grid.ofRows
private theorem box17503_3_gram857_run24_eq : (box17503_3_gram857_run16.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_3_gram857_run24 := by decide +kernel

private theorem box17503_3_gram857_run : box17503_3_gram856_left.bind (run row17503Orientation.signs 26 0x312032a921a993a892a891a821977296927692a1a2517251a94182a0215097a875a851a850a8918487a184a1a381a081a9418031) = box17503_3_gram857_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x312032a921a993a892a891a821977296927692a1a2517251a94182a0215097a875a851a850a8918487a184a1a381a081a9418031 box17503_3_gram857_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x312032a921a993a892a891a821977296927692a1a2517251a94182a0215097a875a851a8 box17503_3_gram857_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a921a993a892a891a821977296927692a1 box17503_3_gram857_run16_eq (box17503_3_gram857_run24_eq)))

def box17503_3_gram857 : Tree 11 := .close 26 0x312032a921a993a892a891a821977296927692a1a2517251a94182a0215097a875a851a850a8918487a184a1a381a081a9418031
private theorem box17503_3_gram857_checked : box17503_3_gram857.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram856_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram857_run (by decide +kernel)

private def box17503_3_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram856_right.bind (run row17503Orientation.signs 8 0x905292a1a271a2517251a94195419180215091a890a850a8a09872969052a94197a892a891a8a28592859183954387a154a14381a94182a093a853a851a850a8918487a38493918384a1a3814381a0815081a9418031))).map Grid.toRows)
private def box17503_3_gram858_run0 : Option (Grid 11) := box17503_3_gram858_run0Rows.map Grid.ofRows
private theorem box17503_3_gram858_run0_eq : (box17503_3_gram856_right.bind (run row17503Orientation.signs 8 0x905292a1a271a2517251a94195419180215091a890a850a8a09872969052a94197a892a891a8a28592859183954387a154a14381a94182a093a853a851a850a8918487a38493918384a1a3814381a0815081a9418031)) = box17503_3_gram858_run0 := by decide +kernel

private def box17503_3_gram858_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram858_run0.bind (run row17503Orientation.signs 8 0x905292a1a271a2517251a94195419180215091a890a850a8a09872969052a94197a892a891a8a28592859183954387a154a14381a94182a093a853a851a850a8918487a38493))).map Grid.toRows)
private def box17503_3_gram858_run8 : Option (Grid 11) := box17503_3_gram858_run8Rows.map Grid.ofRows
private theorem box17503_3_gram858_run8_eq : (box17503_3_gram858_run0.bind (run row17503Orientation.signs 8 0x905292a1a271a2517251a94195419180215091a890a850a8a09872969052a94197a892a891a8a28592859183954387a154a14381a94182a093a853a851a850a8918487a38493)) = box17503_3_gram858_run8 := by decide +kernel

private def box17503_3_gram858_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram858_run8.bind (run row17503Orientation.signs 8 0x905292a1a271a2517251a94195419180215091a890a850a8a09872969052a94197a892a891a8a28592859183954387a154a14381a941))).map Grid.toRows)
private def box17503_3_gram858_run16 : Option (Grid 11) := box17503_3_gram858_run16Rows.map Grid.ofRows
private theorem box17503_3_gram858_run16_eq : (box17503_3_gram858_run8.bind (run row17503Orientation.signs 8 0x905292a1a271a2517251a94195419180215091a890a850a8a09872969052a94197a892a891a8a28592859183954387a154a14381a941)) = box17503_3_gram858_run16 := by decide +kernel

private def box17503_3_gram858_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram858_run16.bind (run row17503Orientation.signs 8 0x905292a1a271a2517251a94195419180215091a890a850a8a09872969052a94197a892a891a8))).map Grid.toRows)
private def box17503_3_gram858_run24 : Option (Grid 11) := box17503_3_gram858_run24Rows.map Grid.ofRows
private theorem box17503_3_gram858_run24_eq : (box17503_3_gram858_run16.bind (run row17503Orientation.signs 8 0x905292a1a271a2517251a94195419180215091a890a850a8a09872969052a94197a892a891a8)) = box17503_3_gram858_run24 := by decide +kernel

private def box17503_3_gram858_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram858_run24.bind (run row17503Orientation.signs 8 0x905292a1a271a2517251a94195419180215091a890a8))).map Grid.toRows)
private def box17503_3_gram858_run32 : Option (Grid 11) := box17503_3_gram858_run32Rows.map Grid.ofRows
private theorem box17503_3_gram858_run32_eq : (box17503_3_gram858_run24.bind (run row17503Orientation.signs 8 0x905292a1a271a2517251a94195419180215091a890a8)) = box17503_3_gram858_run32 := by decide +kernel

private def box17503_3_gram858_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram858_run32.bind (run row17503Orientation.signs 3 0x905292a1a271))).map Grid.toRows)
private def box17503_3_gram858_run40 : Option (Grid 11) := box17503_3_gram858_run40Rows.map Grid.ofRows
private theorem box17503_3_gram858_run40_eq : (box17503_3_gram858_run32.bind (run row17503Orientation.signs 3 0x905292a1a271)) = box17503_3_gram858_run40 := by decide +kernel

private theorem box17503_3_gram858_run : box17503_3_gram856_right.bind (run row17503Orientation.signs 43 0x905292a1a271a2517251a94195419180215091a890a850a8a09872969052a94197a892a891a8a28592859183954387a154a14381a94182a093a853a851a850a8918487a38493918384a1a3814381a0815081a9418031) = box17503_3_gram858_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x905292a1a271a2517251a94195419180215091a890a850a8a09872969052a94197a892a891a8a28592859183954387a154a14381a94182a093a853a851a850a8918487a38493918384a1a3814381a0815081a9418031 box17503_3_gram858_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x905292a1a271a2517251a94195419180215091a890a850a8a09872969052a94197a892a891a8a28592859183954387a154a14381a94182a093a853a851a850a8918487a38493 box17503_3_gram858_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x905292a1a271a2517251a94195419180215091a890a850a8a09872969052a94197a892a891a8a28592859183954387a154a14381a941 box17503_3_gram858_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x905292a1a271a2517251a94195419180215091a890a850a8a09872969052a94197a892a891a8 box17503_3_gram858_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a1a271a2517251a94195419180215091a890a8 box17503_3_gram858_run32_eq (box17503_3_gram858_run40_eq)))))

def box17503_3_gram858 : Tree 11 := .close 43 0x905292a1a271a2517251a94195419180215091a890a850a8a09872969052a94197a892a891a8a28592859183954387a154a14381a94182a093a853a851a850a8918487a38493918384a1a3814381a0815081a9418031
private theorem box17503_3_gram858_checked : box17503_3_gram858.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram856_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram858_run (by decide +kernel)

def box17503_3_gram856 : Tree 11 := .split 13 0x918393a8a94187a5918375a1a25193a851a884a1a381a9419031 1 8 (183490397521799) box17503_3_gram857 box17503_3_gram858
private theorem box17503_3_gram856_checked : box17503_3_gram856.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram852_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram856_run box17503_3_gram856_left_eq box17503_3_gram856_right_eq box17503_3_gram857_checked box17503_3_gram858_checked

def box17503_3_gram852 : Tree 11 := .split 5 0x54a151a891a451a4a371 8 10 (-28707957821540) box17503_3_gram853 box17503_3_gram856
private theorem box17503_3_gram852_checked : box17503_3_gram852.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram846_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram852_run box17503_3_gram852_left_eq box17503_3_gram852_right_eq box17503_3_gram853_checked box17503_3_gram856_checked

def box17503_3_gram846 : Tree 11 := .split 6 0x918393819183938191838431 1 10 (131618257127873) box17503_3_gram847 box17503_3_gram852
private theorem box17503_3_gram846_checked : box17503_3_gram846.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram840_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram846_run box17503_3_gram846_left_eq box17503_3_gram846_right_eq box17503_3_gram847_checked box17503_3_gram852_checked

def box17503_3_gram840 : Tree 11 := .split 4 0x91a451a440a1a041 1 8 (171043600849265) box17503_3_gram841 box17503_3_gram846
private theorem box17503_3_gram840_checked : box17503_3_gram840.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram830_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram840_run box17503_3_gram840_left_eq box17503_3_gram840_right_eq box17503_3_gram841_checked box17503_3_gram846_checked

def box17503_3_gram830 : Tree 11 := .split 0 0x0 1 10 (118754469714581) box17503_3_gram831 box17503_3_gram840
theorem box17503_3_gram830_checked : box17503_3_gram830.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram829_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram830_run box17503_3_gram830_left_eq box17503_3_gram830_right_eq box17503_3_gram831_checked box17503_3_gram840_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

/-! # Gram checks for row 17503 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_0_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram429_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_0_gram430_run0 : Option (Grid 11) := box17503_0_gram430_run0Rows.map Grid.ofRows
private theorem box17503_0_gram430_run0_eq : (box17503_0_gram429_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_0_gram430_run0 := by decide +kernel

private theorem box17503_0_gram430_run : box17503_0_gram429_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_0_gram430_run0 :=
  box17503_0_gram430_run0_eq

private def box17503_0_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram430_run0 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram430_left : Option (Grid 11) := box17503_0_gram430_leftRows.map Grid.ofRows
private theorem box17503_0_gram430_left_eq : splitChild? row17503Orientation.signs box17503_0_gram430_run0 0 0 1 8 (169508286910362) false = box17503_0_gram430_left := by decide +kernel

private def box17503_0_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram430_run0 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram430_right : Option (Grid 11) := box17503_0_gram430_rightRows.map Grid.ofRows
private theorem box17503_0_gram430_right_eq : splitChild? row17503Orientation.signs box17503_0_gram430_run0 0 0 1 8 (169508286910362) true = box17503_0_gram430_right := by decide +kernel

private def box17503_0_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram430_left.bind (run row17503Orientation.signs 2 0x75a851a8))).map Grid.toRows)
private def box17503_0_gram431_run0 : Option (Grid 11) := box17503_0_gram431_run0Rows.map Grid.ofRows
private theorem box17503_0_gram431_run0_eq : (box17503_0_gram430_left.bind (run row17503Orientation.signs 2 0x75a851a8)) = box17503_0_gram431_run0 := by decide +kernel

private theorem box17503_0_gram431_run : box17503_0_gram430_left.bind (run row17503Orientation.signs 2 0x75a851a8) = box17503_0_gram431_run0 :=
  box17503_0_gram431_run0_eq

private def box17503_0_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram431_run0 0 0 1 10 (103602928984982) false).map Grid.toRows)
private def box17503_0_gram431_left : Option (Grid 11) := box17503_0_gram431_leftRows.map Grid.ofRows
private theorem box17503_0_gram431_left_eq : splitChild? row17503Orientation.signs box17503_0_gram431_run0 0 0 1 10 (103602928984982) false = box17503_0_gram431_left := by decide +kernel

private def box17503_0_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram431_run0 0 0 1 10 (103602928984982) true).map Grid.toRows)
private def box17503_0_gram431_right : Option (Grid 11) := box17503_0_gram431_rightRows.map Grid.ofRows
private theorem box17503_0_gram431_right_eq : splitChild? row17503Orientation.signs box17503_0_gram431_run0 0 0 1 10 (103602928984982) true = box17503_0_gram431_right := by decide +kernel

private def box17503_0_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram431_left.bind (run row17503Orientation.signs 2 0x75a1a371))).map Grid.toRows)
private def box17503_0_gram432_run0 : Option (Grid 11) := box17503_0_gram432_run0Rows.map Grid.ofRows
private theorem box17503_0_gram432_run0_eq : (box17503_0_gram431_left.bind (run row17503Orientation.signs 2 0x75a1a371)) = box17503_0_gram432_run0 := by decide +kernel

private theorem box17503_0_gram432_run : box17503_0_gram431_left.bind (run row17503Orientation.signs 2 0x75a1a371) = box17503_0_gram432_run0 :=
  box17503_0_gram432_run0_eq

private def box17503_0_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram432_run0 0 0 8 10 (-129615691845373) false).map Grid.toRows)
private def box17503_0_gram432_left : Option (Grid 11) := box17503_0_gram432_leftRows.map Grid.ofRows
private theorem box17503_0_gram432_left_eq : splitChild? row17503Orientation.signs box17503_0_gram432_run0 0 0 8 10 (-129615691845373) false = box17503_0_gram432_left := by decide +kernel

private def box17503_0_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram432_run0 0 0 8 10 (-129615691845373) true).map Grid.toRows)
private def box17503_0_gram432_right : Option (Grid 11) := box17503_0_gram432_rightRows.map Grid.ofRows
private theorem box17503_0_gram432_right_eq : splitChild? row17503Orientation.signs box17503_0_gram432_run0 0 0 8 10 (-129615691845373) true = box17503_0_gram432_right := by decide +kernel

private def box17503_0_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram432_left.bind (run row17503Orientation.signs 8 0x97a154a1a94153a891a851a882a5a28584a1))).map Grid.toRows)
private def box17503_0_gram433_run0 : Option (Grid 11) := box17503_0_gram433_run0Rows.map Grid.ofRows
private theorem box17503_0_gram433_run0_eq : (box17503_0_gram432_left.bind (run row17503Orientation.signs 8 0x97a154a1a94153a891a851a882a5a28584a1)) = box17503_0_gram433_run0 := by decide +kernel

private def box17503_0_gram433_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram433_run0.bind (run row17503Orientation.signs 1 0x97a1))).map Grid.toRows)
private def box17503_0_gram433_run8 : Option (Grid 11) := box17503_0_gram433_run8Rows.map Grid.ofRows
private theorem box17503_0_gram433_run8_eq : (box17503_0_gram433_run0.bind (run row17503Orientation.signs 1 0x97a1)) = box17503_0_gram433_run8 := by decide +kernel

private theorem box17503_0_gram433_run : box17503_0_gram432_left.bind (run row17503Orientation.signs 9 0x97a154a1a94153a891a851a882a5a28584a1) = box17503_0_gram433_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x97a154a1a94153a891a851a882a5a28584a1 box17503_0_gram433_run0_eq (box17503_0_gram433_run8_eq)

private def box17503_0_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram433_run8 0 0 1 8 (156938630867369) false).map Grid.toRows)
private def box17503_0_gram433_left : Option (Grid 11) := box17503_0_gram433_leftRows.map Grid.ofRows
private theorem box17503_0_gram433_left_eq : splitChild? row17503Orientation.signs box17503_0_gram433_run8 0 0 1 8 (156938630867369) false = box17503_0_gram433_left := by decide +kernel

private def box17503_0_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram433_run8 0 0 1 8 (156938630867369) true).map Grid.toRows)
private def box17503_0_gram433_right : Option (Grid 11) := box17503_0_gram433_rightRows.map Grid.ofRows
private theorem box17503_0_gram433_right_eq : splitChild? row17503Orientation.signs box17503_0_gram433_run8 0 0 1 8 (156938630867369) true = box17503_0_gram433_right := by decide +kernel

private def box17503_0_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram433_left.bind (run row17503Orientation.signs 8 0x312021a932a8927672a1a251215051a850a85198a0839543a38193814381a0818031))).map Grid.toRows)
private def box17503_0_gram434_run0 : Option (Grid 11) := box17503_0_gram434_run0Rows.map Grid.ofRows
private theorem box17503_0_gram434_run0_eq : (box17503_0_gram433_left.bind (run row17503Orientation.signs 8 0x312021a932a8927672a1a251215051a850a85198a0839543a38193814381a0818031)) = box17503_0_gram434_run0 := by decide +kernel

private def box17503_0_gram434_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram434_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927672a1a251215051a850a8))).map Grid.toRows)
private def box17503_0_gram434_run8 : Option (Grid 11) := box17503_0_gram434_run8Rows.map Grid.ofRows
private theorem box17503_0_gram434_run8_eq : (box17503_0_gram434_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927672a1a251215051a850a8)) = box17503_0_gram434_run8 := by decide +kernel

private def box17503_0_gram434_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram434_run8.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_0_gram434_run16 : Option (Grid 11) := box17503_0_gram434_run16Rows.map Grid.ofRows
private theorem box17503_0_gram434_run16_eq : (box17503_0_gram434_run8.bind (run row17503Orientation.signs 1 0x3120)) = box17503_0_gram434_run16 := by decide +kernel

private theorem box17503_0_gram434_run : box17503_0_gram433_left.bind (run row17503Orientation.signs 17 0x312021a932a8927672a1a251215051a850a85198a0839543a38193814381a0818031) = box17503_0_gram434_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x312021a932a8927672a1a251215051a850a85198a0839543a38193814381a0818031 box17503_0_gram434_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x312021a932a8927672a1a251215051a850a8 box17503_0_gram434_run8_eq (box17503_0_gram434_run16_eq))

def box17503_0_gram434 : Tree 11 := .close 17 0x312021a932a8927672a1a251215051a850a85198a0839543a38193814381a0818031
private theorem box17503_0_gram434_checked : box17503_0_gram434.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram433_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram434_run (by decide +kernel)

private def box17503_0_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram433_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a474a1a251725121a05198a98571a4954375a174a154a193814381a941a041403153a891a851a8519891847453954384a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_0_gram435_run0 : Option (Grid 11) := box17503_0_gram435_run0Rows.map Grid.ofRows
private theorem box17503_0_gram435_run0_eq : (box17503_0_gram433_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a474a1a251725121a05198a98571a4954375a174a154a193814381a941a041403153a891a851a8519891847453954384a1a38193814381a08184318031)) = box17503_0_gram435_run0 := by decide +kernel

private def box17503_0_gram435_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram435_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a474a1a251725121a05198a98571a4954375a174a154a193814381a941a041403153a891a851a8519891847453))).map Grid.toRows)
private def box17503_0_gram435_run8 : Option (Grid 11) := box17503_0_gram435_run8Rows.map Grid.ofRows
private theorem box17503_0_gram435_run8_eq : (box17503_0_gram435_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a474a1a251725121a05198a98571a4954375a174a154a193814381a941a041403153a891a851a8519891847453)) = box17503_0_gram435_run8 := by decide +kernel

private def box17503_0_gram435_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram435_run8.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a474a1a251725121a05198a98571a4954375a174a154a193814381a941))).map Grid.toRows)
private def box17503_0_gram435_run16 : Option (Grid 11) := box17503_0_gram435_run16Rows.map Grid.ofRows
private theorem box17503_0_gram435_run16_eq : (box17503_0_gram435_run8.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a474a1a251725121a05198a98571a4954375a174a154a193814381a941)) = box17503_0_gram435_run16 := by decide +kernel

private def box17503_0_gram435_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram435_run16.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a474a1a251725121a05198a985))).map Grid.toRows)
private def box17503_0_gram435_run24 : Option (Grid 11) := box17503_0_gram435_run24Rows.map Grid.ofRows
private theorem box17503_0_gram435_run24_eq : (box17503_0_gram435_run16.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a474a1a251725121a05198a985)) = box17503_0_gram435_run24 := by decide +kernel

private def box17503_0_gram435_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram435_run24.bind (run row17503Orientation.signs 3 0xa21021a99276))).map Grid.toRows)
private def box17503_0_gram435_run32 : Option (Grid 11) := box17503_0_gram435_run32Rows.map Grid.ofRows
private theorem box17503_0_gram435_run32_eq : (box17503_0_gram435_run24.bind (run row17503Orientation.signs 3 0xa21021a99276)) = box17503_0_gram435_run32 := by decide +kernel

private theorem box17503_0_gram435_run : box17503_0_gram433_right.bind (run row17503Orientation.signs 35 0xa21021a9927697a491a474a1a251725121a05198a98571a4954375a174a154a193814381a941a041403153a891a851a8519891847453954384a1a38193814381a08184318031) = box17503_0_gram435_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa21021a9927697a491a474a1a251725121a05198a98571a4954375a174a154a193814381a941a041403153a891a851a8519891847453954384a1a38193814381a08184318031 box17503_0_gram435_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa21021a9927697a491a474a1a251725121a05198a98571a4954375a174a154a193814381a941a041403153a891a851a8519891847453 box17503_0_gram435_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa21021a9927697a491a474a1a251725121a05198a98571a4954375a174a154a193814381a941 box17503_0_gram435_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa21021a9927697a491a474a1a251725121a05198a985 box17503_0_gram435_run24_eq (box17503_0_gram435_run32_eq))))

def box17503_0_gram435 : Tree 11 := .close 35 0xa21021a9927697a491a474a1a251725121a05198a98571a4954375a174a154a193814381a941a041403153a891a851a8519891847453954384a1a38193814381a08184318031
private theorem box17503_0_gram435_checked : box17503_0_gram435.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram433_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram435_run (by decide +kernel)

def box17503_0_gram433 : Tree 11 := .split 9 0x97a154a1a94153a891a851a882a5a28584a1 1 8 (156938630867369) box17503_0_gram434 box17503_0_gram435
private theorem box17503_0_gram433_checked : box17503_0_gram433.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram432_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram433_run box17503_0_gram433_left_eq box17503_0_gram433_right_eq box17503_0_gram434_checked box17503_0_gram435_checked

private def box17503_0_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram432_right.bind (run row17503Orientation.signs 8 0x64a771a474a19031745354a193814381a03153a891a851a884a1a381))).map Grid.toRows)
private def box17503_0_gram436_run0 : Option (Grid 11) := box17503_0_gram436_run0Rows.map Grid.ofRows
private theorem box17503_0_gram436_run0_eq : (box17503_0_gram432_right.bind (run row17503Orientation.signs 8 0x64a771a474a19031745354a193814381a03153a891a851a884a1a381)) = box17503_0_gram436_run0 := by decide +kernel

private def box17503_0_gram436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram436_run0.bind (run row17503Orientation.signs 6 0x64a771a474a19031745354a1))).map Grid.toRows)
private def box17503_0_gram436_run8 : Option (Grid 11) := box17503_0_gram436_run8Rows.map Grid.ofRows
private theorem box17503_0_gram436_run8_eq : (box17503_0_gram436_run0.bind (run row17503Orientation.signs 6 0x64a771a474a19031745354a1)) = box17503_0_gram436_run8 := by decide +kernel

private theorem box17503_0_gram436_run : box17503_0_gram432_right.bind (run row17503Orientation.signs 14 0x64a771a474a19031745354a193814381a03153a891a851a884a1a381) = box17503_0_gram436_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x64a771a474a19031745354a193814381a03153a891a851a884a1a381 box17503_0_gram436_run0_eq (box17503_0_gram436_run8_eq)

private def box17503_0_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram436_run8 0 0 1 8 (156938630867369) false).map Grid.toRows)
private def box17503_0_gram436_left : Option (Grid 11) := box17503_0_gram436_leftRows.map Grid.ofRows
private theorem box17503_0_gram436_left_eq : splitChild? row17503Orientation.signs box17503_0_gram436_run8 0 0 1 8 (156938630867369) false = box17503_0_gram436_left := by decide +kernel

private def box17503_0_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram436_run8 0 0 1 8 (156938630867369) true).map Grid.toRows)
private def box17503_0_gram436_right : Option (Grid 11) := box17503_0_gram436_rightRows.map Grid.ofRows
private theorem box17503_0_gram436_right_eq : splitChild? row17503Orientation.signs box17503_0_gram436_run8 0 0 1 8 (156938630867369) true = box17503_0_gram436_right := by decide +kernel

private def box17503_0_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram436_left.bind (run row17503Orientation.signs 8 0x9076908460739762605292a190a1a981978140816571a25172517031215075a851a850a86194918487a184a170a1a0818031))).map Grid.toRows)
private def box17503_0_gram437_run0 : Option (Grid 11) := box17503_0_gram437_run0Rows.map Grid.ofRows
private theorem box17503_0_gram437_run0_eq : (box17503_0_gram436_left.bind (run row17503Orientation.signs 8 0x9076908460739762605292a190a1a981978140816571a25172517031215075a851a850a86194918487a184a170a1a0818031)) = box17503_0_gram437_run0 := by decide +kernel

private def box17503_0_gram437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram437_run0.bind (run row17503Orientation.signs 8 0x9076908460739762605292a190a1a981978140816571a25172517031215075a851a8))).map Grid.toRows)
private def box17503_0_gram437_run8 : Option (Grid 11) := box17503_0_gram437_run8Rows.map Grid.ofRows
private theorem box17503_0_gram437_run8_eq : (box17503_0_gram437_run0.bind (run row17503Orientation.signs 8 0x9076908460739762605292a190a1a981978140816571a25172517031215075a851a8)) = box17503_0_gram437_run8 := by decide +kernel

private def box17503_0_gram437_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram437_run8.bind (run row17503Orientation.signs 8 0x9076908460739762605292a190a1a9819781))).map Grid.toRows)
private def box17503_0_gram437_run16 : Option (Grid 11) := box17503_0_gram437_run16Rows.map Grid.ofRows
private theorem box17503_0_gram437_run16_eq : (box17503_0_gram437_run8.bind (run row17503Orientation.signs 8 0x9076908460739762605292a190a1a9819781)) = box17503_0_gram437_run16 := by decide +kernel

private def box17503_0_gram437_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram437_run16.bind (run row17503Orientation.signs 1 0x9076))).map Grid.toRows)
private def box17503_0_gram437_run24 : Option (Grid 11) := box17503_0_gram437_run24Rows.map Grid.ofRows
private theorem box17503_0_gram437_run24_eq : (box17503_0_gram437_run16.bind (run row17503Orientation.signs 1 0x9076)) = box17503_0_gram437_run24 := by decide +kernel

private theorem box17503_0_gram437_run : box17503_0_gram436_left.bind (run row17503Orientation.signs 25 0x9076908460739762605292a190a1a981978140816571a25172517031215075a851a850a86194918487a184a170a1a0818031) = box17503_0_gram437_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x9076908460739762605292a190a1a981978140816571a25172517031215075a851a850a86194918487a184a170a1a0818031 box17503_0_gram437_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x9076908460739762605292a190a1a981978140816571a25172517031215075a851a8 box17503_0_gram437_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x9076908460739762605292a190a1a9819781 box17503_0_gram437_run16_eq (box17503_0_gram437_run24_eq)))

def box17503_0_gram437 : Tree 11 := .close 25 0x9076908460739762605292a190a1a981978140816571a25172517031215075a851a850a86194918487a184a170a1a0818031
private theorem box17503_0_gram437_checked : box17503_0_gram437.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram436_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram437_run (by decide +kernel)

private def box17503_0_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram436_right.bind (run row17503Orientation.signs 8 0x802182a0a2802130a210321021a932a89276a985a285a073954397a154a192a14381a3717251703182a021a0a980512075a853a891a851a850a8908487a387a184a190a170a140a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_0_gram438_run0 : Option (Grid 11) := box17503_0_gram438_run0Rows.map Grid.ofRows
private theorem box17503_0_gram438_run0_eq : (box17503_0_gram436_right.bind (run row17503Orientation.signs 8 0x802182a0a2802130a210321021a932a89276a985a285a073954397a154a192a14381a3717251703182a021a0a980512075a853a891a851a850a8908487a387a184a190a170a140a1a981a3819381a0818031)) = box17503_0_gram438_run0 := by decide +kernel

private def box17503_0_gram438_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram438_run0.bind (run row17503Orientation.signs 8 0x802182a0a2802130a210321021a932a89276a985a285a073954397a154a192a14381a3717251703182a021a0a980512075a853a891a851a850a8908487a387a184a1))).map Grid.toRows)
private def box17503_0_gram438_run8 : Option (Grid 11) := box17503_0_gram438_run8Rows.map Grid.ofRows
private theorem box17503_0_gram438_run8_eq : (box17503_0_gram438_run0.bind (run row17503Orientation.signs 8 0x802182a0a2802130a210321021a932a89276a985a285a073954397a154a192a14381a3717251703182a021a0a980512075a853a891a851a850a8908487a387a184a1)) = box17503_0_gram438_run8 := by decide +kernel

private def box17503_0_gram438_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram438_run8.bind (run row17503Orientation.signs 8 0x802182a0a2802130a210321021a932a89276a985a285a073954397a154a192a14381a3717251703182a021a0a980512075a8))).map Grid.toRows)
private def box17503_0_gram438_run16 : Option (Grid 11) := box17503_0_gram438_run16Rows.map Grid.ofRows
private theorem box17503_0_gram438_run16_eq : (box17503_0_gram438_run8.bind (run row17503Orientation.signs 8 0x802182a0a2802130a210321021a932a89276a985a285a073954397a154a192a14381a3717251703182a021a0a980512075a8)) = box17503_0_gram438_run16 := by decide +kernel

private def box17503_0_gram438_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram438_run16.bind (run row17503Orientation.signs 8 0x802182a0a2802130a210321021a932a89276a985a285a073954397a154a192a14381))).map Grid.toRows)
private def box17503_0_gram438_run24 : Option (Grid 11) := box17503_0_gram438_run24Rows.map Grid.ofRows
private theorem box17503_0_gram438_run24_eq : (box17503_0_gram438_run16.bind (run row17503Orientation.signs 8 0x802182a0a2802130a210321021a932a89276a985a285a073954397a154a192a14381)) = box17503_0_gram438_run24 := by decide +kernel

private def box17503_0_gram438_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram438_run24.bind (run row17503Orientation.signs 8 0x802182a0a2802130a210321021a932a89276))).map Grid.toRows)
private def box17503_0_gram438_run32 : Option (Grid 11) := box17503_0_gram438_run32Rows.map Grid.ofRows
private theorem box17503_0_gram438_run32_eq : (box17503_0_gram438_run24.bind (run row17503Orientation.signs 8 0x802182a0a2802130a210321021a932a89276)) = box17503_0_gram438_run32 := by decide +kernel

private def box17503_0_gram438_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram438_run32.bind (run row17503Orientation.signs 1 0x8021))).map Grid.toRows)
private def box17503_0_gram438_run40 : Option (Grid 11) := box17503_0_gram438_run40Rows.map Grid.ofRows
private theorem box17503_0_gram438_run40_eq : (box17503_0_gram438_run32.bind (run row17503Orientation.signs 1 0x8021)) = box17503_0_gram438_run40 := by decide +kernel

private theorem box17503_0_gram438_run : box17503_0_gram436_right.bind (run row17503Orientation.signs 41 0x802182a0a2802130a210321021a932a89276a985a285a073954397a154a192a14381a3717251703182a021a0a980512075a853a891a851a850a8908487a387a184a190a170a140a1a981a3819381a0818031) = box17503_0_gram438_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x802182a0a2802130a210321021a932a89276a985a285a073954397a154a192a14381a3717251703182a021a0a980512075a853a891a851a850a8908487a387a184a190a170a140a1a981a3819381a0818031 box17503_0_gram438_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x802182a0a2802130a210321021a932a89276a985a285a073954397a154a192a14381a3717251703182a021a0a980512075a853a891a851a850a8908487a387a184a1 box17503_0_gram438_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x802182a0a2802130a210321021a932a89276a985a285a073954397a154a192a14381a3717251703182a021a0a980512075a8 box17503_0_gram438_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x802182a0a2802130a210321021a932a89276a985a285a073954397a154a192a14381 box17503_0_gram438_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x802182a0a2802130a210321021a932a89276 box17503_0_gram438_run32_eq (box17503_0_gram438_run40_eq)))))

def box17503_0_gram438 : Tree 11 := .close 41 0x802182a0a2802130a210321021a932a89276a985a285a073954397a154a192a14381a3717251703182a021a0a980512075a853a891a851a850a8908487a387a184a190a170a140a1a981a3819381a0818031
private theorem box17503_0_gram438_checked : box17503_0_gram438.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram436_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram438_run (by decide +kernel)

def box17503_0_gram436 : Tree 11 := .split 14 0x64a771a474a19031745354a193814381a03153a891a851a884a1a381 1 8 (156938630867369) box17503_0_gram437 box17503_0_gram438
private theorem box17503_0_gram436_checked : box17503_0_gram436.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram432_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram436_run box17503_0_gram436_left_eq box17503_0_gram436_right_eq box17503_0_gram437_checked box17503_0_gram438_checked

def box17503_0_gram432 : Tree 11 := .split 2 0x75a1a371 8 10 (-129615691845373) box17503_0_gram433 box17503_0_gram436
private theorem box17503_0_gram432_checked : box17503_0_gram432.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram431_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram432_run box17503_0_gram432_left_eq box17503_0_gram432_right_eq box17503_0_gram433_checked box17503_0_gram436_checked

private def box17503_0_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram431_right.bind (run row17503Orientation.signs 5 0x75a191a451a484a1a371))).map Grid.toRows)
private def box17503_0_gram439_run0 : Option (Grid 11) := box17503_0_gram439_run0Rows.map Grid.ofRows
private theorem box17503_0_gram439_run0_eq : (box17503_0_gram431_right.bind (run row17503Orientation.signs 5 0x75a191a451a484a1a371)) = box17503_0_gram439_run0 := by decide +kernel

private theorem box17503_0_gram439_run : box17503_0_gram431_right.bind (run row17503Orientation.signs 5 0x75a191a451a484a1a371) = box17503_0_gram439_run0 :=
  box17503_0_gram439_run0_eq

private def box17503_0_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram439_run0 0 0 8 10 (-129615691845373) false).map Grid.toRows)
private def box17503_0_gram439_left : Option (Grid 11) := box17503_0_gram439_leftRows.map Grid.ofRows
private theorem box17503_0_gram439_left_eq : splitChild? row17503Orientation.signs box17503_0_gram439_run0 0 0 8 10 (-129615691845373) false = box17503_0_gram439_left := by decide +kernel

private def box17503_0_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram439_run0 0 0 8 10 (-129615691845373) true).map Grid.toRows)
private def box17503_0_gram439_right : Option (Grid 11) := box17503_0_gram439_rightRows.map Grid.ofRows
private theorem box17503_0_gram439_right_eq : splitChild? row17503Orientation.signs box17503_0_gram439_run0 0 0 8 10 (-129615691845373) true = box17503_0_gram439_right := by decide +kernel

private def box17503_0_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram439_left.bind (run row17503Orientation.signs 8 0x42934253321021a94296927697a172514251519864a77183954387a175a154a1519871a4954374a154a174515198954354a192a193814381a94153a891a851a8a28584a1a381))).map Grid.toRows)
private def box17503_0_gram440_run0 : Option (Grid 11) := box17503_0_gram440_run0Rows.map Grid.ofRows
private theorem box17503_0_gram440_run0_eq : (box17503_0_gram439_left.bind (run row17503Orientation.signs 8 0x42934253321021a94296927697a172514251519864a77183954387a175a154a1519871a4954374a154a174515198954354a192a193814381a94153a891a851a8a28584a1a381)) = box17503_0_gram440_run0 := by decide +kernel

private def box17503_0_gram440_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram440_run0.bind (run row17503Orientation.signs 8 0x42934253321021a94296927697a172514251519864a77183954387a175a154a1519871a4954374a154a174515198954354a192a19381))).map Grid.toRows)
private def box17503_0_gram440_run8 : Option (Grid 11) := box17503_0_gram440_run8Rows.map Grid.ofRows
private theorem box17503_0_gram440_run8_eq : (box17503_0_gram440_run0.bind (run row17503Orientation.signs 8 0x42934253321021a94296927697a172514251519864a77183954387a175a154a1519871a4954374a154a174515198954354a192a19381)) = box17503_0_gram440_run8 := by decide +kernel

private def box17503_0_gram440_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram440_run8.bind (run row17503Orientation.signs 8 0x42934253321021a94296927697a172514251519864a77183954387a175a154a1519871a49543))).map Grid.toRows)
private def box17503_0_gram440_run16 : Option (Grid 11) := box17503_0_gram440_run16Rows.map Grid.ofRows
private theorem box17503_0_gram440_run16_eq : (box17503_0_gram440_run8.bind (run row17503Orientation.signs 8 0x42934253321021a94296927697a172514251519864a77183954387a175a154a1519871a49543)) = box17503_0_gram440_run16 := by decide +kernel

private def box17503_0_gram440_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram440_run16.bind (run row17503Orientation.signs 8 0x42934253321021a94296927697a172514251519864a7))).map Grid.toRows)
private def box17503_0_gram440_run24 : Option (Grid 11) := box17503_0_gram440_run24Rows.map Grid.ofRows
private theorem box17503_0_gram440_run24_eq : (box17503_0_gram440_run16.bind (run row17503Orientation.signs 8 0x42934253321021a94296927697a172514251519864a7)) = box17503_0_gram440_run24 := by decide +kernel

private def box17503_0_gram440_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram440_run24.bind (run row17503Orientation.signs 3 0x429342533210))).map Grid.toRows)
private def box17503_0_gram440_run32 : Option (Grid 11) := box17503_0_gram440_run32Rows.map Grid.ofRows
private theorem box17503_0_gram440_run32_eq : (box17503_0_gram440_run24.bind (run row17503Orientation.signs 3 0x429342533210)) = box17503_0_gram440_run32 := by decide +kernel

private theorem box17503_0_gram440_run : box17503_0_gram439_left.bind (run row17503Orientation.signs 35 0x42934253321021a94296927697a172514251519864a77183954387a175a154a1519871a4954374a154a174515198954354a192a193814381a94153a891a851a8a28584a1a381) = box17503_0_gram440_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x42934253321021a94296927697a172514251519864a77183954387a175a154a1519871a4954374a154a174515198954354a192a193814381a94153a891a851a8a28584a1a381 box17503_0_gram440_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x42934253321021a94296927697a172514251519864a77183954387a175a154a1519871a4954374a154a174515198954354a192a19381 box17503_0_gram440_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x42934253321021a94296927697a172514251519864a77183954387a175a154a1519871a49543 box17503_0_gram440_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x42934253321021a94296927697a172514251519864a7 box17503_0_gram440_run24_eq (box17503_0_gram440_run32_eq))))

def box17503_0_gram440 : Tree 11 := .close 35 0x42934253321021a94296927697a172514251519864a77183954387a175a154a1519871a4954374a154a174515198954354a192a193814381a94153a891a851a8a28584a1a381
private theorem box17503_0_gram440_checked : box17503_0_gram440.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram439_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram440_run (by decide +kernel)

private def box17503_0_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram439_right.bind (run row17503Orientation.signs 5 0x97a154a1a94153a891a8))).map Grid.toRows)
private def box17503_0_gram441_run0 : Option (Grid 11) := box17503_0_gram441_run0Rows.map Grid.ofRows
private theorem box17503_0_gram441_run0_eq : (box17503_0_gram439_right.bind (run row17503Orientation.signs 5 0x97a154a1a94153a891a8)) = box17503_0_gram441_run0 := by decide +kernel

private theorem box17503_0_gram441_run : box17503_0_gram439_right.bind (run row17503Orientation.signs 5 0x97a154a1a94153a891a8) = box17503_0_gram441_run0 :=
  box17503_0_gram441_run0_eq

private def box17503_0_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram441_run0 0 0 1 8 (156938630867369) false).map Grid.toRows)
private def box17503_0_gram441_left : Option (Grid 11) := box17503_0_gram441_leftRows.map Grid.ofRows
private theorem box17503_0_gram441_left_eq : splitChild? row17503Orientation.signs box17503_0_gram441_run0 0 0 1 8 (156938630867369) false = box17503_0_gram441_left := by decide +kernel

private def box17503_0_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram441_run0 0 0 1 8 (156938630867369) true).map Grid.toRows)
private def box17503_0_gram441_right : Option (Grid 11) := box17503_0_gram441_rightRows.map Grid.ofRows
private theorem box17503_0_gram441_right_eq : splitChild? row17503Orientation.signs box17503_0_gram441_run0 0 0 1 8 (156938630867369) true = box17503_0_gram441_right := by decide +kernel

private def box17503_0_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram441_left.bind (run row17503Orientation.signs 8 0x802182a0a2802130a210321021a932a8927682a5a985a943954354a14381a081a2517251215075a851a850a887a3a08387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_0_gram442_run0 : Option (Grid 11) := box17503_0_gram442_run0Rows.map Grid.ofRows
private theorem box17503_0_gram442_run0_eq : (box17503_0_gram441_left.bind (run row17503Orientation.signs 8 0x802182a0a2802130a210321021a932a8927682a5a985a943954354a14381a081a2517251215075a851a850a887a3a08387a184a1a3819381a0818031)) = box17503_0_gram442_run0 := by decide +kernel

private def box17503_0_gram442_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram442_run0.bind (run row17503Orientation.signs 8 0x802182a0a2802130a210321021a932a8927682a5a985a943954354a14381a081a2517251215075a851a850a8))).map Grid.toRows)
private def box17503_0_gram442_run8 : Option (Grid 11) := box17503_0_gram442_run8Rows.map Grid.ofRows
private theorem box17503_0_gram442_run8_eq : (box17503_0_gram442_run0.bind (run row17503Orientation.signs 8 0x802182a0a2802130a210321021a932a8927682a5a985a943954354a14381a081a2517251215075a851a850a8)) = box17503_0_gram442_run8 := by decide +kernel

private def box17503_0_gram442_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram442_run8.bind (run row17503Orientation.signs 8 0x802182a0a2802130a210321021a932a8927682a5a985a943954354a1))).map Grid.toRows)
private def box17503_0_gram442_run16 : Option (Grid 11) := box17503_0_gram442_run16Rows.map Grid.ofRows
private theorem box17503_0_gram442_run16_eq : (box17503_0_gram442_run8.bind (run row17503Orientation.signs 8 0x802182a0a2802130a210321021a932a8927682a5a985a943954354a1)) = box17503_0_gram442_run16 := by decide +kernel

private def box17503_0_gram442_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram442_run16.bind (run row17503Orientation.signs 6 0x802182a0a2802130a2103210))).map Grid.toRows)
private def box17503_0_gram442_run24 : Option (Grid 11) := box17503_0_gram442_run24Rows.map Grid.ofRows
private theorem box17503_0_gram442_run24_eq : (box17503_0_gram442_run16.bind (run row17503Orientation.signs 6 0x802182a0a2802130a2103210)) = box17503_0_gram442_run24 := by decide +kernel

private theorem box17503_0_gram442_run : box17503_0_gram441_left.bind (run row17503Orientation.signs 30 0x802182a0a2802130a210321021a932a8927682a5a985a943954354a14381a081a2517251215075a851a850a887a3a08387a184a1a3819381a0818031) = box17503_0_gram442_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x802182a0a2802130a210321021a932a8927682a5a985a943954354a14381a081a2517251215075a851a850a887a3a08387a184a1a3819381a0818031 box17503_0_gram442_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x802182a0a2802130a210321021a932a8927682a5a985a943954354a14381a081a2517251215075a851a850a8 box17503_0_gram442_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x802182a0a2802130a210321021a932a8927682a5a985a943954354a1 box17503_0_gram442_run16_eq (box17503_0_gram442_run24_eq)))

def box17503_0_gram442 : Tree 11 := .close 30 0x802182a0a2802130a210321021a932a8927682a5a985a943954354a14381a081a2517251215075a851a850a887a3a08387a184a1a3819381a0818031
private theorem box17503_0_gram442_checked : box17503_0_gram442.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram441_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram442_run (by decide +kernel)

private def box17503_0_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram441_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a49381a2517251a94191a85198a98571a4954374a154a153a891a851a87453a381938143818431))).map Grid.toRows)
private def box17503_0_gram443_run0 : Option (Grid 11) := box17503_0_gram443_run0Rows.map Grid.ofRows
private theorem box17503_0_gram443_run0_eq : (box17503_0_gram441_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a49381a2517251a94191a85198a98571a4954374a154a153a891a851a87453a381938143818431)) = box17503_0_gram443_run0 := by decide +kernel

private def box17503_0_gram443_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram443_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a49381a2517251a94191a85198a98571a4954374a154a1))).map Grid.toRows)
private def box17503_0_gram443_run8 : Option (Grid 11) := box17503_0_gram443_run8Rows.map Grid.ofRows
private theorem box17503_0_gram443_run8_eq : (box17503_0_gram443_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a49381a2517251a94191a85198a98571a4954374a154a1)) = box17503_0_gram443_run8 := by decide +kernel

private def box17503_0_gram443_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram443_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a49381a2517251))).map Grid.toRows)
private def box17503_0_gram443_run16 : Option (Grid 11) := box17503_0_gram443_run16Rows.map Grid.ofRows
private theorem box17503_0_gram443_run16_eq : (box17503_0_gram443_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a49381a2517251)) = box17503_0_gram443_run16 := by decide +kernel

private def box17503_0_gram443_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram443_run16.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_0_gram443_run24 : Option (Grid 11) := box17503_0_gram443_run24Rows.map Grid.ofRows
private theorem box17503_0_gram443_run24_eq : (box17503_0_gram443_run16.bind (run row17503Orientation.signs 1 0x3210)) = box17503_0_gram443_run24 := by decide +kernel

private theorem box17503_0_gram443_run : box17503_0_gram441_right.bind (run row17503Orientation.signs 25 0x321032a921a9927697a491a49381a2517251a94191a85198a98571a4954374a154a153a891a851a87453a381938143818431) = box17503_0_gram443_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x321032a921a9927697a491a49381a2517251a94191a85198a98571a4954374a154a153a891a851a87453a381938143818431 box17503_0_gram443_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a921a9927697a491a49381a2517251a94191a85198a98571a4954374a154a1 box17503_0_gram443_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a9927697a491a49381a2517251 box17503_0_gram443_run16_eq (box17503_0_gram443_run24_eq)))

def box17503_0_gram443 : Tree 11 := .close 25 0x321032a921a9927697a491a49381a2517251a94191a85198a98571a4954374a154a153a891a851a87453a381938143818431
private theorem box17503_0_gram443_checked : box17503_0_gram443.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram441_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram443_run (by decide +kernel)

def box17503_0_gram441 : Tree 11 := .split 5 0x97a154a1a94153a891a8 1 8 (156938630867369) box17503_0_gram442 box17503_0_gram443
private theorem box17503_0_gram441_checked : box17503_0_gram441.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram439_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram441_run box17503_0_gram441_left_eq box17503_0_gram441_right_eq box17503_0_gram442_checked box17503_0_gram443_checked

def box17503_0_gram439 : Tree 11 := .split 5 0x75a191a451a484a1a371 8 10 (-129615691845373) box17503_0_gram440 box17503_0_gram441
private theorem box17503_0_gram439_checked : box17503_0_gram439.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram431_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram439_run box17503_0_gram439_left_eq box17503_0_gram439_right_eq box17503_0_gram440_checked box17503_0_gram441_checked

def box17503_0_gram431 : Tree 11 := .split 2 0x75a851a8 1 10 (103602928984982) box17503_0_gram432 box17503_0_gram439
private theorem box17503_0_gram431_checked : box17503_0_gram431.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram430_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram431_run box17503_0_gram431_left_eq box17503_0_gram431_right_eq box17503_0_gram432_checked box17503_0_gram439_checked

private def box17503_0_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram430_right.bind (run row17503Orientation.signs 8 0x9031938175a891a851a8a08184318031))).map Grid.toRows)
private def box17503_0_gram444_run0 : Option (Grid 11) := box17503_0_gram444_run0Rows.map Grid.ofRows
private theorem box17503_0_gram444_run0_eq : (box17503_0_gram430_right.bind (run row17503Orientation.signs 8 0x9031938175a891a851a8a08184318031)) = box17503_0_gram444_run0 := by decide +kernel

private theorem box17503_0_gram444_run : box17503_0_gram430_right.bind (run row17503Orientation.signs 8 0x9031938175a891a851a8a08184318031) = box17503_0_gram444_run0 :=
  box17503_0_gram444_run0_eq

private def box17503_0_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram444_run0 0 0 1 10 (103602928984982) false).map Grid.toRows)
private def box17503_0_gram444_left : Option (Grid 11) := box17503_0_gram444_leftRows.map Grid.ofRows
private theorem box17503_0_gram444_left_eq : splitChild? row17503Orientation.signs box17503_0_gram444_run0 0 0 1 10 (103602928984982) false = box17503_0_gram444_left := by decide +kernel

private def box17503_0_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram444_run0 0 0 1 10 (103602928984982) true).map Grid.toRows)
private def box17503_0_gram444_right : Option (Grid 11) := box17503_0_gram444_rightRows.map Grid.ofRows
private theorem box17503_0_gram444_right_eq : splitChild? row17503Orientation.signs box17503_0_gram444_run0 0 0 1 10 (103602928984982) true = box17503_0_gram444_right := by decide +kernel

private def box17503_0_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram444_left.bind (run row17503Orientation.signs 8 0x90a1a341a0414031504354a1438153a851a875a184a140a1a371a941))).map Grid.toRows)
private def box17503_0_gram445_run0 : Option (Grid 11) := box17503_0_gram445_run0Rows.map Grid.ofRows
private theorem box17503_0_gram445_run0_eq : (box17503_0_gram444_left.bind (run row17503Orientation.signs 8 0x90a1a341a0414031504354a1438153a851a875a184a140a1a371a941)) = box17503_0_gram445_run0 := by decide +kernel

private def box17503_0_gram445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram445_run0.bind (run row17503Orientation.signs 6 0x90a1a341a0414031504354a1))).map Grid.toRows)
private def box17503_0_gram445_run8 : Option (Grid 11) := box17503_0_gram445_run8Rows.map Grid.ofRows
private theorem box17503_0_gram445_run8_eq : (box17503_0_gram445_run0.bind (run row17503Orientation.signs 6 0x90a1a341a0414031504354a1)) = box17503_0_gram445_run8 := by decide +kernel

private theorem box17503_0_gram445_run : box17503_0_gram444_left.bind (run row17503Orientation.signs 14 0x90a1a341a0414031504354a1438153a851a875a184a140a1a371a941) = box17503_0_gram445_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x90a1a341a0414031504354a1438153a851a875a184a140a1a371a941 box17503_0_gram445_run0_eq (box17503_0_gram445_run8_eq)

private def box17503_0_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram445_run8 0 0 8 10 (-129615691845373) false).map Grid.toRows)
private def box17503_0_gram445_left : Option (Grid 11) := box17503_0_gram445_leftRows.map Grid.ofRows
private theorem box17503_0_gram445_left_eq : splitChild? row17503Orientation.signs box17503_0_gram445_run8 0 0 8 10 (-129615691845373) false = box17503_0_gram445_left := by decide +kernel

private def box17503_0_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram445_run8 0 0 8 10 (-129615691845373) true).map Grid.toRows)
private def box17503_0_gram445_right : Option (Grid 11) := box17503_0_gram445_rightRows.map Grid.ofRows
private theorem box17503_0_gram445_right_eq : splitChild? row17503Orientation.signs box17503_0_gram445_run8 0 0 8 10 (-129615691845373) true = box17503_0_gram445_right := by decide +kernel

private def box17503_0_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram445_left.bind (run row17503Orientation.signs 8 0x907697a46084978360527081867165718731a98561949084504387a175a174a154a1403195a853a8519864a771a4954374a154a1938143817451a941a31053a891a851a884a140a1a081))).map Grid.toRows)
private def box17503_0_gram446_run0 : Option (Grid 11) := box17503_0_gram446_run0Rows.map Grid.ofRows
private theorem box17503_0_gram446_run0_eq : (box17503_0_gram445_left.bind (run row17503Orientation.signs 8 0x907697a46084978360527081867165718731a98561949084504387a175a174a154a1403195a853a8519864a771a4954374a154a1938143817451a941a31053a891a851a884a140a1a081)) = box17503_0_gram446_run0 := by decide +kernel

private def box17503_0_gram446_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram446_run0.bind (run row17503Orientation.signs 8 0x907697a46084978360527081867165718731a98561949084504387a175a174a154a1403195a853a8519864a771a4954374a154a1938143817451))).map Grid.toRows)
private def box17503_0_gram446_run8 : Option (Grid 11) := box17503_0_gram446_run8Rows.map Grid.ofRows
private theorem box17503_0_gram446_run8_eq : (box17503_0_gram446_run0.bind (run row17503Orientation.signs 8 0x907697a46084978360527081867165718731a98561949084504387a175a174a154a1403195a853a8519864a771a4954374a154a1938143817451)) = box17503_0_gram446_run8 := by decide +kernel

private def box17503_0_gram446_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram446_run8.bind (run row17503Orientation.signs 8 0x907697a46084978360527081867165718731a98561949084504387a175a174a154a1403195a853a85198))).map Grid.toRows)
private def box17503_0_gram446_run16 : Option (Grid 11) := box17503_0_gram446_run16Rows.map Grid.ofRows
private theorem box17503_0_gram446_run16_eq : (box17503_0_gram446_run8.bind (run row17503Orientation.signs 8 0x907697a46084978360527081867165718731a98561949084504387a175a174a154a1403195a853a85198)) = box17503_0_gram446_run16 := by decide +kernel

private def box17503_0_gram446_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram446_run16.bind (run row17503Orientation.signs 8 0x907697a46084978360527081867165718731a985619490845043))).map Grid.toRows)
private def box17503_0_gram446_run24 : Option (Grid 11) := box17503_0_gram446_run24Rows.map Grid.ofRows
private theorem box17503_0_gram446_run24_eq : (box17503_0_gram446_run16.bind (run row17503Orientation.signs 8 0x907697a46084978360527081867165718731a985619490845043)) = box17503_0_gram446_run24 := by decide +kernel

private def box17503_0_gram446_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram446_run24.bind (run row17503Orientation.signs 5 0x907697a4608497836052))).map Grid.toRows)
private def box17503_0_gram446_run32 : Option (Grid 11) := box17503_0_gram446_run32Rows.map Grid.ofRows
private theorem box17503_0_gram446_run32_eq : (box17503_0_gram446_run24.bind (run row17503Orientation.signs 5 0x907697a4608497836052)) = box17503_0_gram446_run32 := by decide +kernel

private theorem box17503_0_gram446_run : box17503_0_gram445_left.bind (run row17503Orientation.signs 37 0x907697a46084978360527081867165718731a98561949084504387a175a174a154a1403195a853a8519864a771a4954374a154a1938143817451a941a31053a891a851a884a140a1a081) = box17503_0_gram446_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x907697a46084978360527081867165718731a98561949084504387a175a174a154a1403195a853a8519864a771a4954374a154a1938143817451a941a31053a891a851a884a140a1a081 box17503_0_gram446_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x907697a46084978360527081867165718731a98561949084504387a175a174a154a1403195a853a8519864a771a4954374a154a1938143817451 box17503_0_gram446_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x907697a46084978360527081867165718731a98561949084504387a175a174a154a1403195a853a85198 box17503_0_gram446_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x907697a46084978360527081867165718731a985619490845043 box17503_0_gram446_run24_eq (box17503_0_gram446_run32_eq))))

def box17503_0_gram446 : Tree 11 := .close 37 0x907697a46084978360527081867165718731a98561949084504387a175a174a154a1403195a853a8519864a771a4954374a154a1938143817451a941a31053a891a851a884a140a1a081
private theorem box17503_0_gram446_checked : box17503_0_gram446.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram445_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram446_run (by decide +kernel)

private def box17503_0_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram445_right.bind (run row17503Orientation.signs 8 0x9062605292a190a160a1a6716571a271a941612061a991a851987296a98597a491a4a674605275a192a16571a941648095a891a85198a98591a49543605275a154a19381657191a85198a9856194954375a154a153a8519864a7954374a154a1a371519871a4954374a154a193817451a94153a891a851a850a8))).map Grid.toRows)
private def box17503_0_gram447_run0 : Option (Grid 11) := box17503_0_gram447_run0Rows.map Grid.ofRows
private theorem box17503_0_gram447_run0_eq : (box17503_0_gram445_right.bind (run row17503Orientation.signs 8 0x9062605292a190a160a1a6716571a271a941612061a991a851987296a98597a491a4a674605275a192a16571a941648095a891a85198a98591a49543605275a154a19381657191a85198a9856194954375a154a153a8519864a7954374a154a1a371519871a4954374a154a193817451a94153a891a851a850a8)) = box17503_0_gram447_run0 := by decide +kernel

private def box17503_0_gram447_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram447_run0.bind (run row17503Orientation.signs 8 0x9062605292a190a160a1a6716571a271a941612061a991a851987296a98597a491a4a674605275a192a16571a941648095a891a85198a98591a49543605275a154a19381657191a85198a9856194954375a154a153a8519864a7954374a154a1a371519871a4954374a1))).map Grid.toRows)
private def box17503_0_gram447_run8 : Option (Grid 11) := box17503_0_gram447_run8Rows.map Grid.ofRows
private theorem box17503_0_gram447_run8_eq : (box17503_0_gram447_run0.bind (run row17503Orientation.signs 8 0x9062605292a190a160a1a6716571a271a941612061a991a851987296a98597a491a4a674605275a192a16571a941648095a891a85198a98591a49543605275a154a19381657191a85198a9856194954375a154a153a8519864a7954374a154a1a371519871a4954374a1)) = box17503_0_gram447_run8 := by decide +kernel

private def box17503_0_gram447_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram447_run8.bind (run row17503Orientation.signs 8 0x9062605292a190a160a1a6716571a271a941612061a991a851987296a98597a491a4a674605275a192a16571a941648095a891a85198a98591a49543605275a154a19381657191a85198a9856194954375a154a153a8519864a7))).map Grid.toRows)
private def box17503_0_gram447_run16 : Option (Grid 11) := box17503_0_gram447_run16Rows.map Grid.ofRows
private theorem box17503_0_gram447_run16_eq : (box17503_0_gram447_run8.bind (run row17503Orientation.signs 8 0x9062605292a190a160a1a6716571a271a941612061a991a851987296a98597a491a4a674605275a192a16571a941648095a891a85198a98591a49543605275a154a19381657191a85198a9856194954375a154a153a8519864a7)) = box17503_0_gram447_run16 := by decide +kernel

private def box17503_0_gram447_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram447_run16.bind (run row17503Orientation.signs 8 0x9062605292a190a160a1a6716571a271a941612061a991a851987296a98597a491a4a674605275a192a16571a941648095a891a85198a98591a49543605275a154a19381657191a85198))).map Grid.toRows)
private def box17503_0_gram447_run24 : Option (Grid 11) := box17503_0_gram447_run24Rows.map Grid.ofRows
private theorem box17503_0_gram447_run24_eq : (box17503_0_gram447_run16.bind (run row17503Orientation.signs 8 0x9062605292a190a160a1a6716571a271a941612061a991a851987296a98597a491a4a674605275a192a16571a941648095a891a85198a98591a49543605275a154a19381657191a85198)) = box17503_0_gram447_run24 := by decide +kernel

private def box17503_0_gram447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram447_run24.bind (run row17503Orientation.signs 8 0x9062605292a190a160a1a6716571a271a941612061a991a851987296a98597a491a4a674605275a192a16571a941648095a891a85198a98591a4))).map Grid.toRows)
private def box17503_0_gram447_run32 : Option (Grid 11) := box17503_0_gram447_run32Rows.map Grid.ofRows
private theorem box17503_0_gram447_run32_eq : (box17503_0_gram447_run24.bind (run row17503Orientation.signs 8 0x9062605292a190a160a1a6716571a271a941612061a991a851987296a98597a491a4a674605275a192a16571a941648095a891a85198a98591a4)) = box17503_0_gram447_run32 := by decide +kernel

private def box17503_0_gram447_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram447_run32.bind (run row17503Orientation.signs 8 0x9062605292a190a160a1a6716571a271a941612061a991a851987296a98597a491a4a674605275a192a1))).map Grid.toRows)
private def box17503_0_gram447_run40 : Option (Grid 11) := box17503_0_gram447_run40Rows.map Grid.ofRows
private theorem box17503_0_gram447_run40_eq : (box17503_0_gram447_run32.bind (run row17503Orientation.signs 8 0x9062605292a190a160a1a6716571a271a941612061a991a851987296a98597a491a4a674605275a192a1)) = box17503_0_gram447_run40 := by decide +kernel

private def box17503_0_gram447_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram447_run40.bind (run row17503Orientation.signs 8 0x9062605292a190a160a1a6716571a271a941612061a991a85198))).map Grid.toRows)
private def box17503_0_gram447_run48 : Option (Grid 11) := box17503_0_gram447_run48Rows.map Grid.ofRows
private theorem box17503_0_gram447_run48_eq : (box17503_0_gram447_run40.bind (run row17503Orientation.signs 8 0x9062605292a190a160a1a6716571a271a941612061a991a85198)) = box17503_0_gram447_run48 := by decide +kernel

private def box17503_0_gram447_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram447_run48.bind (run row17503Orientation.signs 5 0x9062605292a190a160a1))).map Grid.toRows)
private def box17503_0_gram447_run56 : Option (Grid 11) := box17503_0_gram447_run56Rows.map Grid.ofRows
private theorem box17503_0_gram447_run56_eq : (box17503_0_gram447_run48.bind (run row17503Orientation.signs 5 0x9062605292a190a160a1)) = box17503_0_gram447_run56 := by decide +kernel

private theorem box17503_0_gram447_run : box17503_0_gram445_right.bind (run row17503Orientation.signs 61 0x9062605292a190a160a1a6716571a271a941612061a991a851987296a98597a491a4a674605275a192a16571a941648095a891a85198a98591a49543605275a154a19381657191a85198a9856194954375a154a153a8519864a7954374a154a1a371519871a4954374a154a193817451a94153a891a851a850a8) = box17503_0_gram447_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0x9062605292a190a160a1a6716571a271a941612061a991a851987296a98597a491a4a674605275a192a16571a941648095a891a85198a98591a49543605275a154a19381657191a85198a9856194954375a154a153a8519864a7954374a154a1a371519871a4954374a154a193817451a94153a891a851a850a8 box17503_0_gram447_run0_eq (run_from_eq row17503Orientation.signs 8 45 0x9062605292a190a160a1a6716571a271a941612061a991a851987296a98597a491a4a674605275a192a16571a941648095a891a85198a98591a49543605275a154a19381657191a85198a9856194954375a154a153a8519864a7954374a154a1a371519871a4954374a1 box17503_0_gram447_run8_eq (run_from_eq row17503Orientation.signs 8 37 0x9062605292a190a160a1a6716571a271a941612061a991a851987296a98597a491a4a674605275a192a16571a941648095a891a85198a98591a49543605275a154a19381657191a85198a9856194954375a154a153a8519864a7 box17503_0_gram447_run16_eq (run_from_eq row17503Orientation.signs 8 29 0x9062605292a190a160a1a6716571a271a941612061a991a851987296a98597a491a4a674605275a192a16571a941648095a891a85198a98591a49543605275a154a19381657191a85198 box17503_0_gram447_run24_eq (run_from_eq row17503Orientation.signs 8 21 0x9062605292a190a160a1a6716571a271a941612061a991a851987296a98597a491a4a674605275a192a16571a941648095a891a85198a98591a4 box17503_0_gram447_run32_eq (run_from_eq row17503Orientation.signs 8 13 0x9062605292a190a160a1a6716571a271a941612061a991a851987296a98597a491a4a674605275a192a1 box17503_0_gram447_run40_eq (run_from_eq row17503Orientation.signs 8 5 0x9062605292a190a160a1a6716571a271a941612061a991a85198 box17503_0_gram447_run48_eq (box17503_0_gram447_run56_eq)))))))

def box17503_0_gram447 : Tree 11 := .close 61 0x9062605292a190a160a1a6716571a271a941612061a991a851987296a98597a491a4a674605275a192a16571a941648095a891a85198a98591a49543605275a154a19381657191a85198a9856194954375a154a153a8519864a7954374a154a1a371519871a4954374a154a193817451a94153a891a851a850a8
private theorem box17503_0_gram447_checked : box17503_0_gram447.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram445_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram447_run (by decide +kernel)

def box17503_0_gram445 : Tree 11 := .split 14 0x90a1a341a0414031504354a1438153a851a875a184a140a1a371a941 8 10 (-129615691845373) box17503_0_gram446 box17503_0_gram447
private theorem box17503_0_gram445_checked : box17503_0_gram445.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram444_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram445_run box17503_0_gram445_left_eq box17503_0_gram445_right_eq box17503_0_gram446_checked box17503_0_gram447_checked

private def box17503_0_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram444_right.bind (run row17503Orientation.signs 8 0x512021a9519850989276907697a491a4605274a190a170a165717251a94191a85198a98571a46194504375a174a154a17451403164a995a853a85198954354a193814381a941a31053a891a851a891a451a484a1a081a371))).map Grid.toRows)
private def box17503_0_gram448_run0 : Option (Grid 11) := box17503_0_gram448_run0Rows.map Grid.ofRows
private theorem box17503_0_gram448_run0_eq : (box17503_0_gram444_right.bind (run row17503Orientation.signs 8 0x512021a9519850989276907697a491a4605274a190a170a165717251a94191a85198a98571a46194504375a174a154a17451403164a995a853a85198954354a193814381a941a31053a891a851a891a451a484a1a081a371)) = box17503_0_gram448_run0 := by decide +kernel

private def box17503_0_gram448_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram448_run0.bind (run row17503Orientation.signs 8 0x512021a9519850989276907697a491a4605274a190a170a165717251a94191a85198a98571a46194504375a174a154a17451403164a995a853a85198954354a193814381a941a310))).map Grid.toRows)
private def box17503_0_gram448_run8 : Option (Grid 11) := box17503_0_gram448_run8Rows.map Grid.ofRows
private theorem box17503_0_gram448_run8_eq : (box17503_0_gram448_run0.bind (run row17503Orientation.signs 8 0x512021a9519850989276907697a491a4605274a190a170a165717251a94191a85198a98571a46194504375a174a154a17451403164a995a853a85198954354a193814381a941a310)) = box17503_0_gram448_run8 := by decide +kernel

private def box17503_0_gram448_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram448_run8.bind (run row17503Orientation.signs 8 0x512021a9519850989276907697a491a4605274a190a170a165717251a94191a85198a98571a46194504375a174a154a17451403164a995a8))).map Grid.toRows)
private def box17503_0_gram448_run16 : Option (Grid 11) := box17503_0_gram448_run16Rows.map Grid.ofRows
private theorem box17503_0_gram448_run16_eq : (box17503_0_gram448_run8.bind (run row17503Orientation.signs 8 0x512021a9519850989276907697a491a4605274a190a170a165717251a94191a85198a98571a46194504375a174a154a17451403164a995a8)) = box17503_0_gram448_run16 := by decide +kernel

private def box17503_0_gram448_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram448_run16.bind (run row17503Orientation.signs 8 0x512021a9519850989276907697a491a4605274a190a170a165717251a94191a85198a98571a46194))).map Grid.toRows)
private def box17503_0_gram448_run24 : Option (Grid 11) := box17503_0_gram448_run24Rows.map Grid.ofRows
private theorem box17503_0_gram448_run24_eq : (box17503_0_gram448_run16.bind (run row17503Orientation.signs 8 0x512021a9519850989276907697a491a4605274a190a170a165717251a94191a85198a98571a46194)) = box17503_0_gram448_run24 := by decide +kernel

private def box17503_0_gram448_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram448_run24.bind (run row17503Orientation.signs 8 0x512021a9519850989276907697a491a4605274a190a170a1))).map Grid.toRows)
private def box17503_0_gram448_run32 : Option (Grid 11) := box17503_0_gram448_run32Rows.map Grid.ofRows
private theorem box17503_0_gram448_run32_eq : (box17503_0_gram448_run24.bind (run row17503Orientation.signs 8 0x512021a9519850989276907697a491a4605274a190a170a1)) = box17503_0_gram448_run32 := by decide +kernel

private def box17503_0_gram448_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram448_run32.bind (run row17503Orientation.signs 4 0x512021a951985098))).map Grid.toRows)
private def box17503_0_gram448_run40 : Option (Grid 11) := box17503_0_gram448_run40Rows.map Grid.ofRows
private theorem box17503_0_gram448_run40_eq : (box17503_0_gram448_run32.bind (run row17503Orientation.signs 4 0x512021a951985098)) = box17503_0_gram448_run40 := by decide +kernel

private theorem box17503_0_gram448_run : box17503_0_gram444_right.bind (run row17503Orientation.signs 44 0x512021a9519850989276907697a491a4605274a190a170a165717251a94191a85198a98571a46194504375a174a154a17451403164a995a853a85198954354a193814381a941a31053a891a851a891a451a484a1a081a371) = box17503_0_gram448_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x512021a9519850989276907697a491a4605274a190a170a165717251a94191a85198a98571a46194504375a174a154a17451403164a995a853a85198954354a193814381a941a31053a891a851a891a451a484a1a081a371 box17503_0_gram448_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x512021a9519850989276907697a491a4605274a190a170a165717251a94191a85198a98571a46194504375a174a154a17451403164a995a853a85198954354a193814381a941a310 box17503_0_gram448_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x512021a9519850989276907697a491a4605274a190a170a165717251a94191a85198a98571a46194504375a174a154a17451403164a995a8 box17503_0_gram448_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x512021a9519850989276907697a491a4605274a190a170a165717251a94191a85198a98571a46194 box17503_0_gram448_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x512021a9519850989276907697a491a4605274a190a170a1 box17503_0_gram448_run32_eq (box17503_0_gram448_run40_eq)))))

def box17503_0_gram448 : Tree 11 := .close 44 0x512021a9519850989276907697a491a4605274a190a170a165717251a94191a85198a98571a46194504375a174a154a17451403164a995a853a85198954354a193814381a941a31053a891a851a891a451a484a1a081a371
private theorem box17503_0_gram448_checked : box17503_0_gram448.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram444_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram448_run (by decide +kernel)

def box17503_0_gram444 : Tree 11 := .split 8 0x9031938175a891a851a8a08184318031 1 10 (103602928984982) box17503_0_gram445 box17503_0_gram448
private theorem box17503_0_gram444_checked : box17503_0_gram444.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram430_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram444_run box17503_0_gram444_left_eq box17503_0_gram444_right_eq box17503_0_gram445_checked box17503_0_gram448_checked

def box17503_0_gram430 : Tree 11 := .split 2 0x82a5a285 1 8 (169508286910362) box17503_0_gram431 box17503_0_gram444
theorem box17503_0_gram430_checked : box17503_0_gram430.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram429_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram430_run box17503_0_gram430_left_eq box17503_0_gram430_right_eq box17503_0_gram431_checked box17503_0_gram444_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

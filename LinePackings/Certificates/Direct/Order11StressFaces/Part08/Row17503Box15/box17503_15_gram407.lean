module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_15_gram407_run : box17503_15_gram371_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram371_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram371_right

private def box17503_15_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram371_right 0 0 1 8 (177226635255925) false).map Grid.toRows)
private def box17503_15_gram407_left : Option (Grid 11) := box17503_15_gram407_leftRows.map Grid.ofRows
private theorem box17503_15_gram407_left_eq : splitChild? row17503Orientation.signs box17503_15_gram371_right 0 0 1 8 (177226635255925) false = box17503_15_gram407_left := by decide +kernel

private def box17503_15_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram371_right 0 0 1 8 (177226635255925) true).map Grid.toRows)
private def box17503_15_gram407_right : Option (Grid 11) := box17503_15_gram407_rightRows.map Grid.ofRows
private theorem box17503_15_gram407_right_eq : splitChild? row17503Orientation.signs box17503_15_gram371_right 0 0 1 8 (177226635255925) true = box17503_15_gram407_right := by decide +kernel

private def box17503_15_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram407_left.bind (run row17503Orientation.signs 4 0xa041403143818031))).map Grid.toRows)
private def box17503_15_gram408_run0 : Option (Grid 11) := box17503_15_gram408_run0Rows.map Grid.ofRows
private theorem box17503_15_gram408_run0_eq : (box17503_15_gram407_left.bind (run row17503Orientation.signs 4 0xa041403143818031)) = box17503_15_gram408_run0 := by decide +kernel

private theorem box17503_15_gram408_run : box17503_15_gram407_left.bind (run row17503Orientation.signs 4 0xa041403143818031) = box17503_15_gram408_run0 :=
  box17503_15_gram408_run0_eq

private def box17503_15_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram408_run0 0 0 1 10 (66030530111298) false).map Grid.toRows)
private def box17503_15_gram408_left : Option (Grid 11) := box17503_15_gram408_leftRows.map Grid.ofRows
private theorem box17503_15_gram408_left_eq : splitChild? row17503Orientation.signs box17503_15_gram408_run0 0 0 1 10 (66030530111298) false = box17503_15_gram408_left := by decide +kernel

private def box17503_15_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram408_run0 0 0 1 10 (66030530111298) true).map Grid.toRows)
private def box17503_15_gram408_right : Option (Grid 11) := box17503_15_gram408_rightRows.map Grid.ofRows
private theorem box17503_15_gram408_right_eq : splitChild? row17503Orientation.signs box17503_15_gram408_run0 0 0 1 10 (66030530111298) true = box17503_15_gram408_right := by decide +kernel

private def box17503_15_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram408_left.bind (run row17503Orientation.signs 5 0x518353a8a381a371a041))).map Grid.toRows)
private def box17503_15_gram409_run0 : Option (Grid 11) := box17503_15_gram409_run0Rows.map Grid.ofRows
private theorem box17503_15_gram409_run0_eq : (box17503_15_gram408_left.bind (run row17503Orientation.signs 5 0x518353a8a381a371a041)) = box17503_15_gram409_run0 := by decide +kernel

private theorem box17503_15_gram409_run : box17503_15_gram408_left.bind (run row17503Orientation.signs 5 0x518353a8a381a371a041) = box17503_15_gram409_run0 :=
  box17503_15_gram409_run0_eq

private def box17503_15_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram409_run0 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram409_left : Option (Grid 11) := box17503_15_gram409_leftRows.map Grid.ofRows
private theorem box17503_15_gram409_left_eq : splitChild? row17503Orientation.signs box17503_15_gram409_run0 0 0 8 10 (-115145091884018) false = box17503_15_gram409_left := by decide +kernel

private def box17503_15_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram409_run0 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram409_right : Option (Grid 11) := box17503_15_gram409_rightRows.map Grid.ofRows
private theorem box17503_15_gram409_right_eq : splitChild? row17503Orientation.signs box17503_15_gram409_run0 0 0 8 10 (-115145091884018) true = box17503_15_gram409_right := by decide +kernel

private def box17503_15_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram409_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285976297a192a172a142a1a94182a021a0a28591a2a94182a021a09276a28591a272a182a021a09276a28572a1425182a021a0a28582a0a28582a0a28582a0a28574a19781748182a082a587a154a1a25151a8a984918487a384a1a381a081))).map Grid.toRows)
private def box17503_15_gram410_run0 : Option (Grid 11) := box17503_15_gram410_run0Rows.map Grid.ofRows
private theorem box17503_15_gram410_run0_eq : (box17503_15_gram409_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285976297a192a172a142a1a94182a021a0a28591a2a94182a021a09276a28591a272a182a021a09276a28572a1425182a021a0a28582a0a28582a0a28582a0a28574a19781748182a082a587a154a1a25151a8a984918487a384a1a381a081)) = box17503_15_gram410_run0 := by decide +kernel

private def box17503_15_gram410_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram410_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285976297a192a172a142a1a94182a021a0a28591a2a94182a021a09276a28591a272a182a021a09276a28572a1425182a021a0a28582a0a28582a0a28582a0a28574a19781748182a082a587a154a1))).map Grid.toRows)
private def box17503_15_gram410_run8 : Option (Grid 11) := box17503_15_gram410_run8Rows.map Grid.ofRows
private theorem box17503_15_gram410_run8_eq : (box17503_15_gram410_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285976297a192a172a142a1a94182a021a0a28591a2a94182a021a09276a28591a272a182a021a09276a28572a1425182a021a0a28582a0a28582a0a28582a0a28574a19781748182a082a587a154a1)) = box17503_15_gram410_run8 := by decide +kernel

private def box17503_15_gram410_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram410_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285976297a192a172a142a1a94182a021a0a28591a2a94182a021a09276a28591a272a182a021a09276a28572a1425182a021a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram410_run16 : Option (Grid 11) := box17503_15_gram410_run16Rows.map Grid.ofRows
private theorem box17503_15_gram410_run16_eq : (box17503_15_gram410_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285976297a192a172a142a1a94182a021a0a28591a2a94182a021a09276a28591a272a182a021a09276a28572a1425182a021a0a28582a0a28582a0a28582a0)) = box17503_15_gram410_run16 := by decide +kernel

private def box17503_15_gram410_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram410_run16.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285976297a192a172a142a1a94182a021a0a28591a2a94182a021a09276a28591a272a182a021a09276a28572a14251))).map Grid.toRows)
private def box17503_15_gram410_run24 : Option (Grid 11) := box17503_15_gram410_run24Rows.map Grid.ofRows
private theorem box17503_15_gram410_run24_eq : (box17503_15_gram410_run16.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285976297a192a172a142a1a94182a021a0a28591a2a94182a021a09276a28591a272a182a021a09276a28572a14251)) = box17503_15_gram410_run24 := by decide +kernel

private def box17503_15_gram410_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram410_run24.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285976297a192a172a142a1a94182a021a0a28591a2a94182a021a09276a285))).map Grid.toRows)
private def box17503_15_gram410_run32 : Option (Grid 11) := box17503_15_gram410_run32Rows.map Grid.ofRows
private theorem box17503_15_gram410_run32_eq : (box17503_15_gram410_run24.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285976297a192a172a142a1a94182a021a0a28591a2a94182a021a09276a285)) = box17503_15_gram410_run32 := by decide +kernel

private def box17503_15_gram410_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram410_run32.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285976297a192a172a142a1a94182a0))).map Grid.toRows)
private def box17503_15_gram410_run40 : Option (Grid 11) := box17503_15_gram410_run40Rows.map Grid.ofRows
private theorem box17503_15_gram410_run40_eq : (box17503_15_gram410_run32.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285976297a192a172a142a1a94182a0)) = box17503_15_gram410_run40 := by decide +kernel

private def box17503_15_gram410_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram410_run40.bind (run row17503Orientation.signs 5 0x429882a742a772969276))).map Grid.toRows)
private def box17503_15_gram410_run48 : Option (Grid 11) := box17503_15_gram410_run48Rows.map Grid.ofRows
private theorem box17503_15_gram410_run48_eq : (box17503_15_gram410_run40.bind (run row17503Orientation.signs 5 0x429882a742a772969276)) = box17503_15_gram410_run48 := by decide +kernel

private theorem box17503_15_gram410_run : box17503_15_gram409_left.bind (run row17503Orientation.signs 53 0x429882a742a772969276a285976297a192a172a142a1a94182a021a0a28591a2a94182a021a09276a28591a272a182a021a09276a28572a1425182a021a0a28582a0a28582a0a28582a0a28574a19781748182a082a587a154a1a25151a8a984918487a384a1a381a081) = box17503_15_gram410_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x429882a742a772969276a285976297a192a172a142a1a94182a021a0a28591a2a94182a021a09276a28591a272a182a021a09276a28572a1425182a021a0a28582a0a28582a0a28582a0a28574a19781748182a082a587a154a1a25151a8a984918487a384a1a381a081 box17503_15_gram410_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x429882a742a772969276a285976297a192a172a142a1a94182a021a0a28591a2a94182a021a09276a28591a272a182a021a09276a28572a1425182a021a0a28582a0a28582a0a28582a0a28574a19781748182a082a587a154a1 box17503_15_gram410_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x429882a742a772969276a285976297a192a172a142a1a94182a021a0a28591a2a94182a021a09276a28591a272a182a021a09276a28572a1425182a021a0a28582a0a28582a0a28582a0 box17503_15_gram410_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x429882a742a772969276a285976297a192a172a142a1a94182a021a0a28591a2a94182a021a09276a28591a272a182a021a09276a28572a14251 box17503_15_gram410_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x429882a742a772969276a285976297a192a172a142a1a94182a021a0a28591a2a94182a021a09276a285 box17503_15_gram410_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x429882a742a772969276a285976297a192a172a142a1a94182a0 box17503_15_gram410_run40_eq (box17503_15_gram410_run48_eq))))))

def box17503_15_gram410 : Tree 11 := .close 53 0x429882a742a772969276a285976297a192a172a142a1a94182a021a0a28591a2a94182a021a09276a28591a272a182a021a09276a28572a1425182a021a0a28582a0a28582a0a28582a0a28574a19781748182a082a587a154a1a25151a8a984918487a384a1a381a081
private theorem box17503_15_gram410_checked : box17503_15_gram410.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram409_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram410_run (by decide +kernel)

private def box17503_15_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram409_right.bind (run row17503Orientation.signs 8 0xa941a92121a09276a285728591a282a021a09276a2859781725182a021a05187a08787a175a1a25151a870a8a984918487a384a1a381a081))).map Grid.toRows)
private def box17503_15_gram411_run0 : Option (Grid 11) := box17503_15_gram411_run0Rows.map Grid.ofRows
private theorem box17503_15_gram411_run0_eq : (box17503_15_gram409_right.bind (run row17503Orientation.signs 8 0xa941a92121a09276a285728591a282a021a09276a2859781725182a021a05187a08787a175a1a25151a870a8a984918487a384a1a381a081)) = box17503_15_gram411_run0 := by decide +kernel

private def box17503_15_gram411_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram411_run0.bind (run row17503Orientation.signs 8 0xa941a92121a09276a285728591a282a021a09276a2859781725182a021a05187a08787a175a1a251))).map Grid.toRows)
private def box17503_15_gram411_run8 : Option (Grid 11) := box17503_15_gram411_run8Rows.map Grid.ofRows
private theorem box17503_15_gram411_run8_eq : (box17503_15_gram411_run0.bind (run row17503Orientation.signs 8 0xa941a92121a09276a285728591a282a021a09276a2859781725182a021a05187a08787a175a1a251)) = box17503_15_gram411_run8 := by decide +kernel

private def box17503_15_gram411_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram411_run8.bind (run row17503Orientation.signs 8 0xa941a92121a09276a285728591a282a021a09276a2859781))).map Grid.toRows)
private def box17503_15_gram411_run16 : Option (Grid 11) := box17503_15_gram411_run16Rows.map Grid.ofRows
private theorem box17503_15_gram411_run16_eq : (box17503_15_gram411_run8.bind (run row17503Orientation.signs 8 0xa941a92121a09276a285728591a282a021a09276a2859781)) = box17503_15_gram411_run16 := by decide +kernel

private def box17503_15_gram411_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram411_run16.bind (run row17503Orientation.signs 4 0xa941a92121a09276))).map Grid.toRows)
private def box17503_15_gram411_run24 : Option (Grid 11) := box17503_15_gram411_run24Rows.map Grid.ofRows
private theorem box17503_15_gram411_run24_eq : (box17503_15_gram411_run16.bind (run row17503Orientation.signs 4 0xa941a92121a09276)) = box17503_15_gram411_run24 := by decide +kernel

private theorem box17503_15_gram411_run : box17503_15_gram409_right.bind (run row17503Orientation.signs 28 0xa941a92121a09276a285728591a282a021a09276a2859781725182a021a05187a08787a175a1a25151a870a8a984918487a384a1a381a081) = box17503_15_gram411_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa941a92121a09276a285728591a282a021a09276a2859781725182a021a05187a08787a175a1a25151a870a8a984918487a384a1a381a081 box17503_15_gram411_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa941a92121a09276a285728591a282a021a09276a2859781725182a021a05187a08787a175a1a251 box17503_15_gram411_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa941a92121a09276a285728591a282a021a09276a2859781 box17503_15_gram411_run16_eq (box17503_15_gram411_run24_eq)))

def box17503_15_gram411 : Tree 11 := .close 28 0xa941a92121a09276a285728591a282a021a09276a2859781725182a021a05187a08787a175a1a25151a870a8a984918487a384a1a381a081
private theorem box17503_15_gram411_checked : box17503_15_gram411.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram409_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram411_run (by decide +kernel)

def box17503_15_gram409 : Tree 11 := .split 5 0x518353a8a381a371a041 8 10 (-115145091884018) box17503_15_gram410 box17503_15_gram411
private theorem box17503_15_gram409_checked : box17503_15_gram409.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram408_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram409_run box17503_15_gram409_left_eq box17503_15_gram409_right_eq box17503_15_gram410_checked box17503_15_gram411_checked

private theorem box17503_15_gram412_run : box17503_15_gram408_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram408_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram408_right

private def box17503_15_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram408_right 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram412_left : Option (Grid 11) := box17503_15_gram412_leftRows.map Grid.ofRows
private theorem box17503_15_gram412_left_eq : splitChild? row17503Orientation.signs box17503_15_gram408_right 0 0 8 10 (-115145091884018) false = box17503_15_gram412_left := by decide +kernel

private def box17503_15_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram408_right 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram412_right : Option (Grid 11) := box17503_15_gram412_rightRows.map Grid.ofRows
private theorem box17503_15_gram412_right_eq : splitChild? row17503Orientation.signs box17503_15_gram408_right 0 0 8 10 (-115145091884018) true = box17503_15_gram412_right := by decide +kernel

private def box17503_15_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram412_left.bind (run row17503Orientation.signs 7 0x87a575a1a25151a8518353a8a381))).map Grid.toRows)
private def box17503_15_gram413_run0 : Option (Grid 11) := box17503_15_gram413_run0Rows.map Grid.ofRows
private theorem box17503_15_gram413_run0_eq : (box17503_15_gram412_left.bind (run row17503Orientation.signs 7 0x87a575a1a25151a8518353a8a381)) = box17503_15_gram413_run0 := by decide +kernel

private theorem box17503_15_gram413_run : box17503_15_gram412_left.bind (run row17503Orientation.signs 7 0x87a575a1a25151a8518353a8a381) = box17503_15_gram413_run0 :=
  box17503_15_gram413_run0_eq

private def box17503_15_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram413_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram413_left : Option (Grid 11) := box17503_15_gram413_leftRows.map Grid.ofRows
private theorem box17503_15_gram413_left_eq : splitChild? row17503Orientation.signs box17503_15_gram413_run0 0 0 1 8 (165292165390749) false = box17503_15_gram413_left := by decide +kernel

private def box17503_15_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram413_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram413_right : Option (Grid 11) := box17503_15_gram413_rightRows.map Grid.ofRows
private theorem box17503_15_gram413_right_eq : splitChild? row17503Orientation.signs box17503_15_gram413_run0 0 0 1 8 (165292165390749) true = box17503_15_gram413_right := by decide +kernel

private def box17503_15_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram413_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285a9819781725182a021a051a8918487a184a1a0818031))).map Grid.toRows)
private def box17503_15_gram414_run0 : Option (Grid 11) := box17503_15_gram414_run0Rows.map Grid.ofRows
private theorem box17503_15_gram414_run0_eq : (box17503_15_gram413_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285a9819781725182a021a051a8918487a184a1a0818031)) = box17503_15_gram414_run0 := by decide +kernel

private def box17503_15_gram414_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram414_run0.bind (run row17503Orientation.signs 7 0xa21021a99276a285a98197817251))).map Grid.toRows)
private def box17503_15_gram414_run8 : Option (Grid 11) := box17503_15_gram414_run8Rows.map Grid.ofRows
private theorem box17503_15_gram414_run8_eq : (box17503_15_gram414_run0.bind (run row17503Orientation.signs 7 0xa21021a99276a285a98197817251)) = box17503_15_gram414_run8 := by decide +kernel

private theorem box17503_15_gram414_run : box17503_15_gram413_left.bind (run row17503Orientation.signs 15 0xa21021a99276a285a9819781725182a021a051a8918487a184a1a0818031) = box17503_15_gram414_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa21021a99276a285a9819781725182a021a051a8918487a184a1a0818031 box17503_15_gram414_run0_eq (box17503_15_gram414_run8_eq)

def box17503_15_gram414 : Tree 11 := .close 15 0xa21021a99276a285a9819781725182a021a051a8918487a184a1a0818031
private theorem box17503_15_gram414_checked : box17503_15_gram414.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram413_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram414_run (by decide +kernel)

private def box17503_15_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram413_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a0a9809276908497a190a1a2517251a941904121a051a850a8918484a140a1a0818031))).map Grid.toRows)
private def box17503_15_gram415_run0 : Option (Grid 11) := box17503_15_gram415_run0Rows.map Grid.ofRows
private theorem box17503_15_gram415_run0_eq : (box17503_15_gram413_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a0a9809276908497a190a1a2517251a941904121a051a850a8918484a140a1a0818031)) = box17503_15_gram415_run0 := by decide +kernel

private def box17503_15_gram415_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram415_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a0a9809276908497a190a1a2517251a9419041))).map Grid.toRows)
private def box17503_15_gram415_run8 : Option (Grid 11) := box17503_15_gram415_run8Rows.map Grid.ofRows
private theorem box17503_15_gram415_run8_eq : (box17503_15_gram415_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a25121a0a9809276908497a190a1a2517251a9419041)) = box17503_15_gram415_run8 := by decide +kernel

private def box17503_15_gram415_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram415_run8.bind (run row17503Orientation.signs 7 0x809490a2905292a1a25121a0a980))).map Grid.toRows)
private def box17503_15_gram415_run16 : Option (Grid 11) := box17503_15_gram415_run16Rows.map Grid.ofRows
private theorem box17503_15_gram415_run16_eq : (box17503_15_gram415_run8.bind (run row17503Orientation.signs 7 0x809490a2905292a1a25121a0a980)) = box17503_15_gram415_run16 := by decide +kernel

private theorem box17503_15_gram415_run : box17503_15_gram413_right.bind (run row17503Orientation.signs 23 0x809490a2905292a1a25121a0a9809276908497a190a1a2517251a941904121a051a850a8918484a140a1a0818031) = box17503_15_gram415_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490a2905292a1a25121a0a9809276908497a190a1a2517251a941904121a051a850a8918484a140a1a0818031 box17503_15_gram415_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a1a25121a0a9809276908497a190a1a2517251a9419041 box17503_15_gram415_run8_eq (box17503_15_gram415_run16_eq))

def box17503_15_gram415 : Tree 11 := .close 23 0x809490a2905292a1a25121a0a9809276908497a190a1a2517251a941904121a051a850a8918484a140a1a0818031
private theorem box17503_15_gram415_checked : box17503_15_gram415.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram413_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram415_run (by decide +kernel)

def box17503_15_gram413 : Tree 11 := .split 7 0x87a575a1a25151a8518353a8a381 1 8 (165292165390749) box17503_15_gram414 box17503_15_gram415
private theorem box17503_15_gram413_checked : box17503_15_gram413.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram412_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram413_run box17503_15_gram413_left_eq box17503_15_gram413_right_eq box17503_15_gram414_checked box17503_15_gram415_checked

private def box17503_15_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram412_right.bind (run row17503Orientation.signs 7 0x875375a1a25151a8518353a8a381))).map Grid.toRows)
private def box17503_15_gram416_run0 : Option (Grid 11) := box17503_15_gram416_run0Rows.map Grid.ofRows
private theorem box17503_15_gram416_run0_eq : (box17503_15_gram412_right.bind (run row17503Orientation.signs 7 0x875375a1a25151a8518353a8a381)) = box17503_15_gram416_run0 := by decide +kernel

private theorem box17503_15_gram416_run : box17503_15_gram412_right.bind (run row17503Orientation.signs 7 0x875375a1a25151a8518353a8a381) = box17503_15_gram416_run0 :=
  box17503_15_gram416_run0_eq

private def box17503_15_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram416_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram416_left : Option (Grid 11) := box17503_15_gram416_leftRows.map Grid.ofRows
private theorem box17503_15_gram416_left_eq : splitChild? row17503Orientation.signs box17503_15_gram416_run0 0 0 1 8 (165292165390749) false = box17503_15_gram416_left := by decide +kernel

private def box17503_15_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram416_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram416_right : Option (Grid 11) := box17503_15_gram416_rightRows.map Grid.ofRows
private theorem box17503_15_gram416_right_eq : splitChild? row17503Orientation.signs box17503_15_gram416_run0 0 0 1 8 (165292165390749) true = box17503_15_gram416_right := by decide +kernel

private def box17503_15_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram416_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a9819781a25182a021a051a8918487a184a1a0818031))).map Grid.toRows)
private def box17503_15_gram417_run0 : Option (Grid 11) := box17503_15_gram417_run0Rows.map Grid.ofRows
private theorem box17503_15_gram417_run0_eq : (box17503_15_gram416_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a9819781a25182a021a051a8918487a184a1a0818031)) = box17503_15_gram417_run0 := by decide +kernel

private def box17503_15_gram417_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram417_run0.bind (run row17503Orientation.signs 7 0x21a77296a28592a1a9819781a251))).map Grid.toRows)
private def box17503_15_gram417_run8 : Option (Grid 11) := box17503_15_gram417_run8Rows.map Grid.ofRows
private theorem box17503_15_gram417_run8_eq : (box17503_15_gram417_run0.bind (run row17503Orientation.signs 7 0x21a77296a28592a1a9819781a251)) = box17503_15_gram417_run8 := by decide +kernel

private theorem box17503_15_gram417_run : box17503_15_gram416_left.bind (run row17503Orientation.signs 15 0x21a77296a28592a1a9819781a25182a021a051a8918487a184a1a0818031) = box17503_15_gram417_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a77296a28592a1a9819781a25182a021a051a8918487a184a1a0818031 box17503_15_gram417_run0_eq (box17503_15_gram417_run8_eq)

def box17503_15_gram417 : Tree 11 := .close 15 0x21a77296a28592a1a9819781a25182a021a051a8918487a184a1a0818031
private theorem box17503_15_gram417_checked : box17503_15_gram417.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram416_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram417_run (by decide +kernel)

private def box17503_15_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram416_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28597a1a981725182a021a051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_15_gram418_run0 : Option (Grid 11) := box17503_15_gram418_run0Rows.map Grid.ofRows
private theorem box17503_15_gram418_run0_eq : (box17503_15_gram416_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28597a1a981725182a021a051a850a8918484a1a0818031)) = box17503_15_gram418_run0 := by decide +kernel

private def box17503_15_gram418_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram418_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28597a1a9817251))).map Grid.toRows)
private def box17503_15_gram418_run8 : Option (Grid 11) := box17503_15_gram418_run8Rows.map Grid.ofRows
private theorem box17503_15_gram418_run8_eq : (box17503_15_gram418_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28597a1a9817251)) = box17503_15_gram418_run8 := by decide +kernel

private def box17503_15_gram418_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram418_run8.bind (run row17503Orientation.signs 2 0xa52121a0))).map Grid.toRows)
private def box17503_15_gram418_run16 : Option (Grid 11) := box17503_15_gram418_run16Rows.map Grid.ofRows
private theorem box17503_15_gram418_run16_eq : (box17503_15_gram418_run8.bind (run row17503Orientation.signs 2 0xa52121a0)) = box17503_15_gram418_run16 := by decide +kernel

private theorem box17503_15_gram418_run : box17503_15_gram416_right.bind (run row17503Orientation.signs 18 0xa52121a05120a21021a99276a28597a1a981725182a021a051a850a8918484a1a0818031) = box17503_15_gram418_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa52121a05120a21021a99276a28597a1a981725182a021a051a850a8918484a1a0818031 box17503_15_gram418_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa52121a05120a21021a99276a28597a1a9817251 box17503_15_gram418_run8_eq (box17503_15_gram418_run16_eq))

def box17503_15_gram418 : Tree 11 := .close 18 0xa52121a05120a21021a99276a28597a1a981725182a021a051a850a8918484a1a0818031
private theorem box17503_15_gram418_checked : box17503_15_gram418.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram416_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram418_run (by decide +kernel)

def box17503_15_gram416 : Tree 11 := .split 7 0x875375a1a25151a8518353a8a381 1 8 (165292165390749) box17503_15_gram417 box17503_15_gram418
private theorem box17503_15_gram416_checked : box17503_15_gram416.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram412_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram416_run box17503_15_gram416_left_eq box17503_15_gram416_right_eq box17503_15_gram417_checked box17503_15_gram418_checked

def box17503_15_gram412 : Tree 11 := .split 0 0x0 8 10 (-115145091884018) box17503_15_gram413 box17503_15_gram416
private theorem box17503_15_gram412_checked : box17503_15_gram412.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram408_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram412_run box17503_15_gram412_left_eq box17503_15_gram412_right_eq box17503_15_gram413_checked box17503_15_gram416_checked

def box17503_15_gram408 : Tree 11 := .split 4 0xa041403143818031 1 10 (66030530111298) box17503_15_gram409 box17503_15_gram412
private theorem box17503_15_gram408_checked : box17503_15_gram408.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram407_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram408_run box17503_15_gram408_left_eq box17503_15_gram408_right_eq box17503_15_gram409_checked box17503_15_gram412_checked

private theorem box17503_15_gram419_run : box17503_15_gram407_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram407_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram407_right

private def box17503_15_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram407_right 0 0 1 10 (66030530111298) false).map Grid.toRows)
private def box17503_15_gram419_left : Option (Grid 11) := box17503_15_gram419_leftRows.map Grid.ofRows
private theorem box17503_15_gram419_left_eq : splitChild? row17503Orientation.signs box17503_15_gram407_right 0 0 1 10 (66030530111298) false = box17503_15_gram419_left := by decide +kernel

private def box17503_15_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram407_right 0 0 1 10 (66030530111298) true).map Grid.toRows)
private def box17503_15_gram419_right : Option (Grid 11) := box17503_15_gram419_rightRows.map Grid.ofRows
private theorem box17503_15_gram419_right_eq : splitChild? row17503Orientation.signs box17503_15_gram407_right 0 0 1 10 (66030530111298) true = box17503_15_gram419_right := by decide +kernel

private theorem box17503_15_gram420_run : box17503_15_gram419_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram419_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram419_left

private def box17503_15_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram419_left 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram420_left : Option (Grid 11) := box17503_15_gram420_leftRows.map Grid.ofRows
private theorem box17503_15_gram420_left_eq : splitChild? row17503Orientation.signs box17503_15_gram419_left 0 0 8 10 (-115145091884018) false = box17503_15_gram420_left := by decide +kernel

private def box17503_15_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram419_left 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram420_right : Option (Grid 11) := box17503_15_gram420_rightRows.map Grid.ofRows
private theorem box17503_15_gram420_right_eq : splitChild? row17503Orientation.signs box17503_15_gram419_left 0 0 8 10 (-115145091884018) true = box17503_15_gram420_right := by decide +kernel

private def box17503_15_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram420_left.bind (run row17503Orientation.signs 4 0xa041904140314381))).map Grid.toRows)
private def box17503_15_gram421_run0 : Option (Grid 11) := box17503_15_gram421_run0Rows.map Grid.ofRows
private theorem box17503_15_gram421_run0_eq : (box17503_15_gram420_left.bind (run row17503Orientation.signs 4 0xa041904140314381)) = box17503_15_gram421_run0 := by decide +kernel

private theorem box17503_15_gram421_run : box17503_15_gram420_left.bind (run row17503Orientation.signs 4 0xa041904140314381) = box17503_15_gram421_run0 :=
  box17503_15_gram421_run0_eq

private def box17503_15_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram421_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram421_left : Option (Grid 11) := box17503_15_gram421_leftRows.map Grid.ofRows
private theorem box17503_15_gram421_left_eq : splitChild? row17503Orientation.signs box17503_15_gram421_run0 0 0 1 8 (189161105121101) false = box17503_15_gram421_left := by decide +kernel

private def box17503_15_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram421_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram421_right : Option (Grid 11) := box17503_15_gram421_rightRows.map Grid.ofRows
private theorem box17503_15_gram421_right_eq : splitChild? row17503Orientation.signs box17503_15_gram421_run0 0 0 1 8 (189161105121101) true = box17503_15_gram421_right := by decide +kernel

private def box17503_15_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram421_left.bind (run row17503Orientation.signs 8 0xa0929052a94292a142a1a25121a04298927697a192a1a2517251425182a021a0a98082a5908475a154a1a25151a890a19041512050a8918484a140a1a981a0818031))).map Grid.toRows)
private def box17503_15_gram422_run0 : Option (Grid 11) := box17503_15_gram422_run0Rows.map Grid.ofRows
private theorem box17503_15_gram422_run0_eq : (box17503_15_gram421_left.bind (run row17503Orientation.signs 8 0xa0929052a94292a142a1a25121a04298927697a192a1a2517251425182a021a0a98082a5908475a154a1a25151a890a19041512050a8918484a140a1a981a0818031)) = box17503_15_gram422_run0 := by decide +kernel

private def box17503_15_gram422_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram422_run0.bind (run row17503Orientation.signs 8 0xa0929052a94292a142a1a25121a04298927697a192a1a2517251425182a021a0a98082a5908475a154a1a25151a890a19041))).map Grid.toRows)
private def box17503_15_gram422_run8 : Option (Grid 11) := box17503_15_gram422_run8Rows.map Grid.ofRows
private theorem box17503_15_gram422_run8_eq : (box17503_15_gram422_run0.bind (run row17503Orientation.signs 8 0xa0929052a94292a142a1a25121a04298927697a192a1a2517251425182a021a0a98082a5908475a154a1a25151a890a19041)) = box17503_15_gram422_run8 := by decide +kernel

private def box17503_15_gram422_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram422_run8.bind (run row17503Orientation.signs 8 0xa0929052a94292a142a1a25121a04298927697a192a1a2517251425182a021a0a980))).map Grid.toRows)
private def box17503_15_gram422_run16 : Option (Grid 11) := box17503_15_gram422_run16Rows.map Grid.ofRows
private theorem box17503_15_gram422_run16_eq : (box17503_15_gram422_run8.bind (run row17503Orientation.signs 8 0xa0929052a94292a142a1a25121a04298927697a192a1a2517251425182a021a0a980)) = box17503_15_gram422_run16 := by decide +kernel

private def box17503_15_gram422_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram422_run16.bind (run row17503Orientation.signs 8 0xa0929052a94292a142a1a25121a042989276))).map Grid.toRows)
private def box17503_15_gram422_run24 : Option (Grid 11) := box17503_15_gram422_run24Rows.map Grid.ofRows
private theorem box17503_15_gram422_run24_eq : (box17503_15_gram422_run16.bind (run row17503Orientation.signs 8 0xa0929052a94292a142a1a25121a042989276)) = box17503_15_gram422_run24 := by decide +kernel

private def box17503_15_gram422_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram422_run24.bind (run row17503Orientation.signs 1 0xa092))).map Grid.toRows)
private def box17503_15_gram422_run32 : Option (Grid 11) := box17503_15_gram422_run32Rows.map Grid.ofRows
private theorem box17503_15_gram422_run32_eq : (box17503_15_gram422_run24.bind (run row17503Orientation.signs 1 0xa092)) = box17503_15_gram422_run32 := by decide +kernel

private theorem box17503_15_gram422_run : box17503_15_gram421_left.bind (run row17503Orientation.signs 33 0xa0929052a94292a142a1a25121a04298927697a192a1a2517251425182a021a0a98082a5908475a154a1a25151a890a19041512050a8918484a140a1a981a0818031) = box17503_15_gram422_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa0929052a94292a142a1a25121a04298927697a192a1a2517251425182a021a0a98082a5908475a154a1a25151a890a19041512050a8918484a140a1a981a0818031 box17503_15_gram422_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa0929052a94292a142a1a25121a04298927697a192a1a2517251425182a021a0a98082a5908475a154a1a25151a890a19041 box17503_15_gram422_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa0929052a94292a142a1a25121a04298927697a192a1a2517251425182a021a0a980 box17503_15_gram422_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa0929052a94292a142a1a25121a042989276 box17503_15_gram422_run24_eq (box17503_15_gram422_run32_eq))))

def box17503_15_gram422 : Tree 11 := .close 33 0xa0929052a94292a142a1a25121a04298927697a192a1a2517251425182a021a0a98082a5908475a154a1a25151a890a19041512050a8918484a140a1a981a0818031
private theorem box17503_15_gram422_checked : box17503_15_gram422.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram421_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram422_run (by decide +kernel)

private def box17503_15_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram421_right.bind (run row17503Orientation.signs 8 0x409890a2905292a1a25121a0927697a1a251725121a0a980908475a190a1a251a0414031215051a84381512050a8a984918484a1a08184318031))).map Grid.toRows)
private def box17503_15_gram423_run0 : Option (Grid 11) := box17503_15_gram423_run0Rows.map Grid.ofRows
private theorem box17503_15_gram423_run0_eq : (box17503_15_gram421_right.bind (run row17503Orientation.signs 8 0x409890a2905292a1a25121a0927697a1a251725121a0a980908475a190a1a251a0414031215051a84381512050a8a984918484a1a08184318031)) = box17503_15_gram423_run0 := by decide +kernel

private def box17503_15_gram423_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram423_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a1a25121a0927697a1a251725121a0a980908475a190a1a251a0414031215051a84381))).map Grid.toRows)
private def box17503_15_gram423_run8 : Option (Grid 11) := box17503_15_gram423_run8Rows.map Grid.ofRows
private theorem box17503_15_gram423_run8_eq : (box17503_15_gram423_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a1a25121a0927697a1a251725121a0a980908475a190a1a251a0414031215051a84381)) = box17503_15_gram423_run8 := by decide +kernel

private def box17503_15_gram423_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram423_run8.bind (run row17503Orientation.signs 8 0x409890a2905292a1a25121a0927697a1a251725121a0a9809084))).map Grid.toRows)
private def box17503_15_gram423_run16 : Option (Grid 11) := box17503_15_gram423_run16Rows.map Grid.ofRows
private theorem box17503_15_gram423_run16_eq : (box17503_15_gram423_run8.bind (run row17503Orientation.signs 8 0x409890a2905292a1a25121a0927697a1a251725121a0a9809084)) = box17503_15_gram423_run16 := by decide +kernel

private def box17503_15_gram423_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram423_run16.bind (run row17503Orientation.signs 5 0x409890a2905292a1a251))).map Grid.toRows)
private def box17503_15_gram423_run24 : Option (Grid 11) := box17503_15_gram423_run24Rows.map Grid.ofRows
private theorem box17503_15_gram423_run24_eq : (box17503_15_gram423_run16.bind (run row17503Orientation.signs 5 0x409890a2905292a1a251)) = box17503_15_gram423_run24 := by decide +kernel

private theorem box17503_15_gram423_run : box17503_15_gram421_right.bind (run row17503Orientation.signs 29 0x409890a2905292a1a25121a0927697a1a251725121a0a980908475a190a1a251a0414031215051a84381512050a8a984918484a1a08184318031) = box17503_15_gram423_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x409890a2905292a1a25121a0927697a1a251725121a0a980908475a190a1a251a0414031215051a84381512050a8a984918484a1a08184318031 box17503_15_gram423_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x409890a2905292a1a25121a0927697a1a251725121a0a980908475a190a1a251a0414031215051a84381 box17503_15_gram423_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x409890a2905292a1a25121a0927697a1a251725121a0a9809084 box17503_15_gram423_run16_eq (box17503_15_gram423_run24_eq)))

def box17503_15_gram423 : Tree 11 := .close 29 0x409890a2905292a1a25121a0927697a1a251725121a0a980908475a190a1a251a0414031215051a84381512050a8a984918484a1a08184318031
private theorem box17503_15_gram423_checked : box17503_15_gram423.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram421_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram423_run (by decide +kernel)

def box17503_15_gram421 : Tree 11 := .split 4 0xa041904140314381 1 8 (189161105121101) box17503_15_gram422 box17503_15_gram423
private theorem box17503_15_gram421_checked : box17503_15_gram421.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram420_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram421_run box17503_15_gram421_left_eq box17503_15_gram421_right_eq box17503_15_gram422_checked box17503_15_gram423_checked

private def box17503_15_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram420_right.bind (run row17503Orientation.signs 6 0xa0414031438153a891a8a381))).map Grid.toRows)
private def box17503_15_gram424_run0 : Option (Grid 11) := box17503_15_gram424_run0Rows.map Grid.ofRows
private theorem box17503_15_gram424_run0_eq : (box17503_15_gram420_right.bind (run row17503Orientation.signs 6 0xa0414031438153a891a8a381)) = box17503_15_gram424_run0 := by decide +kernel

private theorem box17503_15_gram424_run : box17503_15_gram420_right.bind (run row17503Orientation.signs 6 0xa0414031438153a891a8a381) = box17503_15_gram424_run0 :=
  box17503_15_gram424_run0_eq

private def box17503_15_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram424_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram424_left : Option (Grid 11) := box17503_15_gram424_leftRows.map Grid.ofRows
private theorem box17503_15_gram424_left_eq : splitChild? row17503Orientation.signs box17503_15_gram424_run0 0 0 1 8 (189161105121101) false = box17503_15_gram424_left := by decide +kernel

private def box17503_15_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram424_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram424_right : Option (Grid 11) := box17503_15_gram424_rightRows.map Grid.ofRows
private theorem box17503_15_gram424_right_eq : splitChild? row17503Orientation.signs box17503_15_gram424_run0 0 0 1 8 (189161105121101) true = box17503_15_gram424_right := by decide +kernel

private def box17503_15_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram424_left.bind (run row17503Orientation.signs 8 0x943242a121a0321021a942989276a28597a192a1a2517251425182a021a0a98093849084904375a154a190a1a98143814081a251903151a89184518384a19381a0818031))).map Grid.toRows)
private def box17503_15_gram425_run0 : Option (Grid 11) := box17503_15_gram425_run0Rows.map Grid.ofRows
private theorem box17503_15_gram425_run0_eq : (box17503_15_gram424_left.bind (run row17503Orientation.signs 8 0x943242a121a0321021a942989276a28597a192a1a2517251425182a021a0a98093849084904375a154a190a1a98143814081a251903151a89184518384a19381a0818031)) = box17503_15_gram425_run0 := by decide +kernel

private def box17503_15_gram425_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram425_run0.bind (run row17503Orientation.signs 8 0x943242a121a0321021a942989276a28597a192a1a2517251425182a021a0a98093849084904375a154a190a1a98143814081a251))).map Grid.toRows)
private def box17503_15_gram425_run8 : Option (Grid 11) := box17503_15_gram425_run8Rows.map Grid.ofRows
private theorem box17503_15_gram425_run8_eq : (box17503_15_gram425_run0.bind (run row17503Orientation.signs 8 0x943242a121a0321021a942989276a28597a192a1a2517251425182a021a0a98093849084904375a154a190a1a98143814081a251)) = box17503_15_gram425_run8 := by decide +kernel

private def box17503_15_gram425_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram425_run8.bind (run row17503Orientation.signs 8 0x943242a121a0321021a942989276a28597a192a1a2517251425182a021a0a98093849084))).map Grid.toRows)
private def box17503_15_gram425_run16 : Option (Grid 11) := box17503_15_gram425_run16Rows.map Grid.ofRows
private theorem box17503_15_gram425_run16_eq : (box17503_15_gram425_run8.bind (run row17503Orientation.signs 8 0x943242a121a0321021a942989276a28597a192a1a2517251425182a021a0a98093849084)) = box17503_15_gram425_run16 := by decide +kernel

private def box17503_15_gram425_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram425_run16.bind (run row17503Orientation.signs 8 0x943242a121a0321021a942989276a28597a192a1))).map Grid.toRows)
private def box17503_15_gram425_run24 : Option (Grid 11) := box17503_15_gram425_run24Rows.map Grid.ofRows
private theorem box17503_15_gram425_run24_eq : (box17503_15_gram425_run16.bind (run row17503Orientation.signs 8 0x943242a121a0321021a942989276a28597a192a1)) = box17503_15_gram425_run24 := by decide +kernel

private def box17503_15_gram425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram425_run24.bind (run row17503Orientation.signs 2 0x943242a1))).map Grid.toRows)
private def box17503_15_gram425_run32 : Option (Grid 11) := box17503_15_gram425_run32Rows.map Grid.ofRows
private theorem box17503_15_gram425_run32_eq : (box17503_15_gram425_run24.bind (run row17503Orientation.signs 2 0x943242a1)) = box17503_15_gram425_run32 := by decide +kernel

private theorem box17503_15_gram425_run : box17503_15_gram424_left.bind (run row17503Orientation.signs 34 0x943242a121a0321021a942989276a28597a192a1a2517251425182a021a0a98093849084904375a154a190a1a98143814081a251903151a89184518384a19381a0818031) = box17503_15_gram425_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x943242a121a0321021a942989276a28597a192a1a2517251425182a021a0a98093849084904375a154a190a1a98143814081a251903151a89184518384a19381a0818031 box17503_15_gram425_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x943242a121a0321021a942989276a28597a192a1a2517251425182a021a0a98093849084904375a154a190a1a98143814081a251 box17503_15_gram425_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x943242a121a0321021a942989276a28597a192a1a2517251425182a021a0a98093849084 box17503_15_gram425_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x943242a121a0321021a942989276a28597a192a1 box17503_15_gram425_run24_eq (box17503_15_gram425_run32_eq))))

def box17503_15_gram425 : Tree 11 := .close 34 0x943242a121a0321021a942989276a28597a192a1a2517251425182a021a0a98093849084904375a154a190a1a98143814081a251903151a89184518384a19381a0818031
private theorem box17503_15_gram425_checked : box17503_15_gram425.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram424_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram425_run (by decide +kernel)

private def box17503_15_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram424_right.bind (run row17503Orientation.signs 8 0xa941a92191402130321021a940989276329491a290a2905292a142a1a25172514251502121a0927697a1a251725121a0a9809084954375a154a1a251403151a89384438190412150512051a850a8918484a140a1a08184318031))).map Grid.toRows)
private def box17503_15_gram426_run0 : Option (Grid 11) := box17503_15_gram426_run0Rows.map Grid.ofRows
private theorem box17503_15_gram426_run0_eq : (box17503_15_gram424_right.bind (run row17503Orientation.signs 8 0xa941a92191402130321021a940989276329491a290a2905292a142a1a25172514251502121a0927697a1a251725121a0a9809084954375a154a1a251403151a89384438190412150512051a850a8918484a140a1a08184318031)) = box17503_15_gram426_run0 := by decide +kernel

private def box17503_15_gram426_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram426_run0.bind (run row17503Orientation.signs 8 0xa941a92191402130321021a940989276329491a290a2905292a142a1a25172514251502121a0927697a1a251725121a0a9809084954375a154a1a251403151a893844381904121505120))).map Grid.toRows)
private def box17503_15_gram426_run8 : Option (Grid 11) := box17503_15_gram426_run8Rows.map Grid.ofRows
private theorem box17503_15_gram426_run8_eq : (box17503_15_gram426_run0.bind (run row17503Orientation.signs 8 0xa941a92191402130321021a940989276329491a290a2905292a142a1a25172514251502121a0927697a1a251725121a0a9809084954375a154a1a251403151a893844381904121505120)) = box17503_15_gram426_run8 := by decide +kernel

private def box17503_15_gram426_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram426_run8.bind (run row17503Orientation.signs 8 0xa941a92191402130321021a940989276329491a290a2905292a142a1a25172514251502121a0927697a1a251725121a0a9809084954375a154a1))).map Grid.toRows)
private def box17503_15_gram426_run16 : Option (Grid 11) := box17503_15_gram426_run16Rows.map Grid.ofRows
private theorem box17503_15_gram426_run16_eq : (box17503_15_gram426_run8.bind (run row17503Orientation.signs 8 0xa941a92191402130321021a940989276329491a290a2905292a142a1a25172514251502121a0927697a1a251725121a0a9809084954375a154a1)) = box17503_15_gram426_run16 := by decide +kernel

private def box17503_15_gram426_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram426_run16.bind (run row17503Orientation.signs 8 0xa941a92191402130321021a940989276329491a290a2905292a142a1a25172514251502121a0927697a1))).map Grid.toRows)
private def box17503_15_gram426_run24 : Option (Grid 11) := box17503_15_gram426_run24Rows.map Grid.ofRows
private theorem box17503_15_gram426_run24_eq : (box17503_15_gram426_run16.bind (run row17503Orientation.signs 8 0xa941a92191402130321021a940989276329491a290a2905292a142a1a25172514251502121a0927697a1)) = box17503_15_gram426_run24 := by decide +kernel

private def box17503_15_gram426_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram426_run24.bind (run row17503Orientation.signs 8 0xa941a92191402130321021a940989276329491a290a2905292a1))).map Grid.toRows)
private def box17503_15_gram426_run32 : Option (Grid 11) := box17503_15_gram426_run32Rows.map Grid.ofRows
private theorem box17503_15_gram426_run32_eq : (box17503_15_gram426_run24.bind (run row17503Orientation.signs 8 0xa941a92191402130321021a940989276329491a290a2905292a1)) = box17503_15_gram426_run32 := by decide +kernel

private def box17503_15_gram426_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram426_run32.bind (run row17503Orientation.signs 5 0xa941a921914021303210))).map Grid.toRows)
private def box17503_15_gram426_run40 : Option (Grid 11) := box17503_15_gram426_run40Rows.map Grid.ofRows
private theorem box17503_15_gram426_run40_eq : (box17503_15_gram426_run32.bind (run row17503Orientation.signs 5 0xa941a921914021303210)) = box17503_15_gram426_run40 := by decide +kernel

private theorem box17503_15_gram426_run : box17503_15_gram424_right.bind (run row17503Orientation.signs 45 0xa941a92191402130321021a940989276329491a290a2905292a142a1a25172514251502121a0927697a1a251725121a0a9809084954375a154a1a251403151a89384438190412150512051a850a8918484a140a1a08184318031) = box17503_15_gram426_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0xa941a92191402130321021a940989276329491a290a2905292a142a1a25172514251502121a0927697a1a251725121a0a9809084954375a154a1a251403151a89384438190412150512051a850a8918484a140a1a08184318031 box17503_15_gram426_run0_eq (run_from_eq row17503Orientation.signs 8 29 0xa941a92191402130321021a940989276329491a290a2905292a142a1a25172514251502121a0927697a1a251725121a0a9809084954375a154a1a251403151a893844381904121505120 box17503_15_gram426_run8_eq (run_from_eq row17503Orientation.signs 8 21 0xa941a92191402130321021a940989276329491a290a2905292a142a1a25172514251502121a0927697a1a251725121a0a9809084954375a154a1 box17503_15_gram426_run16_eq (run_from_eq row17503Orientation.signs 8 13 0xa941a92191402130321021a940989276329491a290a2905292a142a1a25172514251502121a0927697a1 box17503_15_gram426_run24_eq (run_from_eq row17503Orientation.signs 8 5 0xa941a92191402130321021a940989276329491a290a2905292a1 box17503_15_gram426_run32_eq (box17503_15_gram426_run40_eq)))))

def box17503_15_gram426 : Tree 11 := .close 45 0xa941a92191402130321021a940989276329491a290a2905292a142a1a25172514251502121a0927697a1a251725121a0a9809084954375a154a1a251403151a89384438190412150512051a850a8918484a140a1a08184318031
private theorem box17503_15_gram426_checked : box17503_15_gram426.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram424_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram426_run (by decide +kernel)

def box17503_15_gram424 : Tree 11 := .split 6 0xa0414031438153a891a8a381 1 8 (189161105121101) box17503_15_gram425 box17503_15_gram426
private theorem box17503_15_gram424_checked : box17503_15_gram424.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram420_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram424_run box17503_15_gram424_left_eq box17503_15_gram424_right_eq box17503_15_gram425_checked box17503_15_gram426_checked

def box17503_15_gram420 : Tree 11 := .split 0 0x0 8 10 (-115145091884018) box17503_15_gram421 box17503_15_gram424
private theorem box17503_15_gram420_checked : box17503_15_gram420.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram419_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram420_run box17503_15_gram420_left_eq box17503_15_gram420_right_eq box17503_15_gram421_checked box17503_15_gram424_checked

private theorem box17503_15_gram427_run : box17503_15_gram419_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram419_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram419_right

private def box17503_15_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram419_right 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram427_left : Option (Grid 11) := box17503_15_gram427_leftRows.map Grid.ofRows
private theorem box17503_15_gram427_left_eq : splitChild? row17503Orientation.signs box17503_15_gram419_right 0 0 8 10 (-115145091884018) false = box17503_15_gram427_left := by decide +kernel

private def box17503_15_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram419_right 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram427_right : Option (Grid 11) := box17503_15_gram427_rightRows.map Grid.ofRows
private theorem box17503_15_gram427_right_eq : splitChild? row17503Orientation.signs box17503_15_gram419_right 0 0 8 10 (-115145091884018) true = box17503_15_gram427_right := by decide +kernel

private def box17503_15_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram427_left.bind (run row17503Orientation.signs 8 0xa04140314381a941904191a8a28584a140a1a081))).map Grid.toRows)
private def box17503_15_gram428_run0 : Option (Grid 11) := box17503_15_gram428_run0Rows.map Grid.ofRows
private theorem box17503_15_gram428_run0_eq : (box17503_15_gram427_left.bind (run row17503Orientation.signs 8 0xa04140314381a941904191a8a28584a140a1a081)) = box17503_15_gram428_run0 := by decide +kernel

private def box17503_15_gram428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram428_run0.bind (run row17503Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box17503_15_gram428_run8 : Option (Grid 11) := box17503_15_gram428_run8Rows.map Grid.ofRows
private theorem box17503_15_gram428_run8_eq : (box17503_15_gram428_run0.bind (run row17503Orientation.signs 2 0xa0414031)) = box17503_15_gram428_run8 := by decide +kernel

private theorem box17503_15_gram428_run : box17503_15_gram427_left.bind (run row17503Orientation.signs 10 0xa04140314381a941904191a8a28584a140a1a081) = box17503_15_gram428_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa04140314381a941904191a8a28584a140a1a081 box17503_15_gram428_run0_eq (box17503_15_gram428_run8_eq)

private def box17503_15_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram428_run8 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram428_left : Option (Grid 11) := box17503_15_gram428_leftRows.map Grid.ofRows
private theorem box17503_15_gram428_left_eq : splitChild? row17503Orientation.signs box17503_15_gram428_run8 0 0 1 8 (189161105121101) false = box17503_15_gram428_left := by decide +kernel

private def box17503_15_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram428_run8 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram428_right : Option (Grid 11) := box17503_15_gram428_rightRows.map Grid.ofRows
private theorem box17503_15_gram428_right_eq : splitChild? row17503Orientation.signs box17503_15_gram428_run8 0 0 1 8 (189161105121101) true = box17503_15_gram428_right := by decide +kernel

private def box17503_15_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram428_left.bind (run row17503Orientation.signs 8 0x321021a921a772969276329497a192a142a19381a2517251a94121a0927691a2a251725121a07296927692a1a251725121a0a251425121a0a980908497a175a154a1a251403151a843812150512051a850a884a190a140a1a0818031))).map Grid.toRows)
private def box17503_15_gram429_run0 : Option (Grid 11) := box17503_15_gram429_run0Rows.map Grid.ofRows
private theorem box17503_15_gram429_run0_eq : (box17503_15_gram428_left.bind (run row17503Orientation.signs 8 0x321021a921a772969276329497a192a142a19381a2517251a94121a0927691a2a251725121a07296927692a1a251725121a0a251425121a0a980908497a175a154a1a251403151a843812150512051a850a884a190a140a1a0818031)) = box17503_15_gram429_run0 := by decide +kernel

private def box17503_15_gram429_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram429_run0.bind (run row17503Orientation.signs 8 0x321021a921a772969276329497a192a142a19381a2517251a94121a0927691a2a251725121a07296927692a1a251725121a0a251425121a0a980908497a175a154a1a251403151a843812150))).map Grid.toRows)
private def box17503_15_gram429_run8 : Option (Grid 11) := box17503_15_gram429_run8Rows.map Grid.ofRows
private theorem box17503_15_gram429_run8_eq : (box17503_15_gram429_run0.bind (run row17503Orientation.signs 8 0x321021a921a772969276329497a192a142a19381a2517251a94121a0927691a2a251725121a07296927692a1a251725121a0a251425121a0a980908497a175a154a1a251403151a843812150)) = box17503_15_gram429_run8 := by decide +kernel

private def box17503_15_gram429_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram429_run8.bind (run row17503Orientation.signs 8 0x321021a921a772969276329497a192a142a19381a2517251a94121a0927691a2a251725121a07296927692a1a251725121a0a251425121a0a9809084))).map Grid.toRows)
private def box17503_15_gram429_run16 : Option (Grid 11) := box17503_15_gram429_run16Rows.map Grid.ofRows
private theorem box17503_15_gram429_run16_eq : (box17503_15_gram429_run8.bind (run row17503Orientation.signs 8 0x321021a921a772969276329497a192a142a19381a2517251a94121a0927691a2a251725121a07296927692a1a251725121a0a251425121a0a9809084)) = box17503_15_gram429_run16 := by decide +kernel

private def box17503_15_gram429_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram429_run16.bind (run row17503Orientation.signs 8 0x321021a921a772969276329497a192a142a19381a2517251a94121a0927691a2a251725121a07296927692a1))).map Grid.toRows)
private def box17503_15_gram429_run24 : Option (Grid 11) := box17503_15_gram429_run24Rows.map Grid.ofRows
private theorem box17503_15_gram429_run24_eq : (box17503_15_gram429_run16.bind (run row17503Orientation.signs 8 0x321021a921a772969276329497a192a142a19381a2517251a94121a0927691a2a251725121a07296927692a1)) = box17503_15_gram429_run24 := by decide +kernel

private def box17503_15_gram429_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram429_run24.bind (run row17503Orientation.signs 8 0x321021a921a772969276329497a192a142a19381a2517251a94121a0))).map Grid.toRows)
private def box17503_15_gram429_run32 : Option (Grid 11) := box17503_15_gram429_run32Rows.map Grid.ofRows
private theorem box17503_15_gram429_run32_eq : (box17503_15_gram429_run24.bind (run row17503Orientation.signs 8 0x321021a921a772969276329497a192a142a19381a2517251a94121a0)) = box17503_15_gram429_run32 := by decide +kernel

private def box17503_15_gram429_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram429_run32.bind (run row17503Orientation.signs 6 0x321021a921a7729692763294))).map Grid.toRows)
private def box17503_15_gram429_run40 : Option (Grid 11) := box17503_15_gram429_run40Rows.map Grid.ofRows
private theorem box17503_15_gram429_run40_eq : (box17503_15_gram429_run32.bind (run row17503Orientation.signs 6 0x321021a921a7729692763294)) = box17503_15_gram429_run40 := by decide +kernel

private theorem box17503_15_gram429_run : box17503_15_gram428_left.bind (run row17503Orientation.signs 46 0x321021a921a772969276329497a192a142a19381a2517251a94121a0927691a2a251725121a07296927692a1a251725121a0a251425121a0a980908497a175a154a1a251403151a843812150512051a850a884a190a140a1a0818031) = box17503_15_gram429_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x321021a921a772969276329497a192a142a19381a2517251a94121a0927691a2a251725121a07296927692a1a251725121a0a251425121a0a980908497a175a154a1a251403151a843812150512051a850a884a190a140a1a0818031 box17503_15_gram429_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x321021a921a772969276329497a192a142a19381a2517251a94121a0927691a2a251725121a07296927692a1a251725121a0a251425121a0a980908497a175a154a1a251403151a843812150 box17503_15_gram429_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x321021a921a772969276329497a192a142a19381a2517251a94121a0927691a2a251725121a07296927692a1a251725121a0a251425121a0a9809084 box17503_15_gram429_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x321021a921a772969276329497a192a142a19381a2517251a94121a0927691a2a251725121a07296927692a1 box17503_15_gram429_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x321021a921a772969276329497a192a142a19381a2517251a94121a0 box17503_15_gram429_run32_eq (box17503_15_gram429_run40_eq)))))

def box17503_15_gram429 : Tree 11 := .close 46 0x321021a921a772969276329497a192a142a19381a2517251a94121a0927691a2a251725121a07296927692a1a251725121a0a251425121a0a980908497a175a154a1a251403151a843812150512051a850a884a190a140a1a0818031
private theorem box17503_15_gram429_checked : box17503_15_gram429.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram428_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram429_run (by decide +kernel)

private def box17503_15_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram428_right.bind (run row17503Orientation.signs 8 0x512050a8a0414031438191a884a1a08184318031))).map Grid.toRows)
private def box17503_15_gram430_run0 : Option (Grid 11) := box17503_15_gram430_run0Rows.map Grid.ofRows
private theorem box17503_15_gram430_run0_eq : (box17503_15_gram428_right.bind (run row17503Orientation.signs 8 0x512050a8a0414031438191a884a1a08184318031)) = box17503_15_gram430_run0 := by decide +kernel

private def box17503_15_gram430_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram430_run0.bind (run row17503Orientation.signs 2 0x512050a8))).map Grid.toRows)
private def box17503_15_gram430_run8 : Option (Grid 11) := box17503_15_gram430_run8Rows.map Grid.ofRows
private theorem box17503_15_gram430_run8_eq : (box17503_15_gram430_run0.bind (run row17503Orientation.signs 2 0x512050a8)) = box17503_15_gram430_run8 := by decide +kernel

private theorem box17503_15_gram430_run : box17503_15_gram428_right.bind (run row17503Orientation.signs 10 0x512050a8a0414031438191a884a1a08184318031) = box17503_15_gram430_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x512050a8a0414031438191a884a1a08184318031 box17503_15_gram430_run0_eq (box17503_15_gram430_run8_eq)

private def box17503_15_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram430_run8 0 0 1 10 (72169850332888) false).map Grid.toRows)
private def box17503_15_gram430_left : Option (Grid 11) := box17503_15_gram430_leftRows.map Grid.ofRows
private theorem box17503_15_gram430_left_eq : splitChild? row17503Orientation.signs box17503_15_gram430_run8 0 0 1 10 (72169850332888) false = box17503_15_gram430_left := by decide +kernel

private def box17503_15_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram430_run8 0 0 1 10 (72169850332888) true).map Grid.toRows)
private def box17503_15_gram430_right : Option (Grid 11) := box17503_15_gram430_rightRows.map Grid.ofRows
private theorem box17503_15_gram430_right_eq : splitChild? row17503Orientation.signs box17503_15_gram430_run8 0 0 1 10 (72169850332888) true = box17503_15_gram430_right := by decide +kernel

private def box17503_15_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram430_left.bind (run row17503Orientation.signs 8 0x21a921a77296927692a1a251725121a075a1a25121a051a897a1a941a041))).map Grid.toRows)
private def box17503_15_gram431_run0 : Option (Grid 11) := box17503_15_gram431_run0Rows.map Grid.ofRows
private theorem box17503_15_gram431_run0_eq : (box17503_15_gram430_left.bind (run row17503Orientation.signs 8 0x21a921a77296927692a1a251725121a075a1a25121a051a897a1a941a041)) = box17503_15_gram431_run0 := by decide +kernel

private def box17503_15_gram431_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram431_run0.bind (run row17503Orientation.signs 7 0x21a921a77296927692a1a2517251))).map Grid.toRows)
private def box17503_15_gram431_run8 : Option (Grid 11) := box17503_15_gram431_run8Rows.map Grid.ofRows
private theorem box17503_15_gram431_run8_eq : (box17503_15_gram431_run0.bind (run row17503Orientation.signs 7 0x21a921a77296927692a1a2517251)) = box17503_15_gram431_run8 := by decide +kernel

private theorem box17503_15_gram431_run : box17503_15_gram430_left.bind (run row17503Orientation.signs 15 0x21a921a77296927692a1a251725121a075a1a25121a051a897a1a941a041) = box17503_15_gram431_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a921a77296927692a1a251725121a075a1a25121a051a897a1a941a041 box17503_15_gram431_run0_eq (box17503_15_gram431_run8_eq)

def box17503_15_gram431 : Tree 11 := .close 15 0x21a921a77296927692a1a251725121a075a1a25121a051a897a1a941a041
private theorem box17503_15_gram431_checked : box17503_15_gram431.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram430_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram431_run (by decide +kernel)

private def box17503_15_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram430_right.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1a271a2517251823121a03210729675a192a1a25121a051a897a1a251a94121a0512091a851a850a8918484a1a381a081))).map Grid.toRows)
private def box17503_15_gram432_run0 : Option (Grid 11) := box17503_15_gram432_run0Rows.map Grid.ofRows
private theorem box17503_15_gram432_run0_eq : (box17503_15_gram430_right.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1a271a2517251823121a03210729675a192a1a25121a051a897a1a251a94121a0512091a851a850a8918484a1a381a081)) = box17503_15_gram432_run0 := by decide +kernel

private def box17503_15_gram432_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram432_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1a271a2517251823121a03210729675a192a1a25121a051a897a1a251a94121a0))).map Grid.toRows)
private def box17503_15_gram432_run8 : Option (Grid 11) := box17503_15_gram432_run8Rows.map Grid.ofRows
private theorem box17503_15_gram432_run8_eq : (box17503_15_gram432_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1a271a2517251823121a03210729675a192a1a25121a051a897a1a251a94121a0)) = box17503_15_gram432_run8 := by decide +kernel

private def box17503_15_gram432_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram432_run8.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1a271a2517251823121a03210729675a1))).map Grid.toRows)
private def box17503_15_gram432_run16 : Option (Grid 11) := box17503_15_gram432_run16Rows.map Grid.ofRows
private theorem box17503_15_gram432_run16_eq : (box17503_15_gram432_run8.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1a271a2517251823121a03210729675a1)) = box17503_15_gram432_run16 := by decide +kernel

private def box17503_15_gram432_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram432_run16.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1))).map Grid.toRows)
private def box17503_15_gram432_run24 : Option (Grid 11) := box17503_15_gram432_run24Rows.map Grid.ofRows
private theorem box17503_15_gram432_run24_eq : (box17503_15_gram432_run16.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1)) = box17503_15_gram432_run24 := by decide +kernel

private def box17503_15_gram432_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram432_run24.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_15_gram432_run32 : Option (Grid 11) := box17503_15_gram432_run32Rows.map Grid.ofRows
private theorem box17503_15_gram432_run32_eq : (box17503_15_gram432_run24.bind (run row17503Orientation.signs 1 0x3210)) = box17503_15_gram432_run32 := by decide +kernel

private theorem box17503_15_gram432_run : box17503_15_gram430_right.bind (run row17503Orientation.signs 33 0x321021a932a821a77296927682a5a28592a1a271a2517251823121a03210729675a192a1a25121a051a897a1a251a94121a0512091a851a850a8918484a1a381a081) = box17503_15_gram432_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x321021a932a821a77296927682a5a28592a1a271a2517251823121a03210729675a192a1a25121a051a897a1a251a94121a0512091a851a850a8918484a1a381a081 box17503_15_gram432_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x321021a932a821a77296927682a5a28592a1a271a2517251823121a03210729675a192a1a25121a051a897a1a251a94121a0 box17503_15_gram432_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x321021a932a821a77296927682a5a28592a1a271a2517251823121a03210729675a1 box17503_15_gram432_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x321021a932a821a77296927682a5a28592a1 box17503_15_gram432_run24_eq (box17503_15_gram432_run32_eq))))

def box17503_15_gram432 : Tree 11 := .close 33 0x321021a932a821a77296927682a5a28592a1a271a2517251823121a03210729675a192a1a25121a051a897a1a251a94121a0512091a851a850a8918484a1a381a081
private theorem box17503_15_gram432_checked : box17503_15_gram432.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram430_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram432_run (by decide +kernel)

def box17503_15_gram430 : Tree 11 := .split 10 0x512050a8a0414031438191a884a1a08184318031 1 10 (72169850332888) box17503_15_gram431 box17503_15_gram432
private theorem box17503_15_gram430_checked : box17503_15_gram430.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram428_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram430_run box17503_15_gram430_left_eq box17503_15_gram430_right_eq box17503_15_gram431_checked box17503_15_gram432_checked

def box17503_15_gram428 : Tree 11 := .split 10 0xa04140314381a941904191a8a28584a140a1a081 1 8 (189161105121101) box17503_15_gram429 box17503_15_gram430
private theorem box17503_15_gram428_checked : box17503_15_gram428.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram427_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram428_run box17503_15_gram428_left_eq box17503_15_gram428_right_eq box17503_15_gram429_checked box17503_15_gram430_checked

private def box17503_15_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram427_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_15_gram433_run0 : Option (Grid 11) := box17503_15_gram433_run0Rows.map Grid.ofRows
private theorem box17503_15_gram433_run0_eq : (box17503_15_gram427_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_15_gram433_run0 := by decide +kernel

private theorem box17503_15_gram433_run : box17503_15_gram427_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_15_gram433_run0 :=
  box17503_15_gram433_run0_eq

private def box17503_15_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram433_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram433_left : Option (Grid 11) := box17503_15_gram433_leftRows.map Grid.ofRows
private theorem box17503_15_gram433_left_eq : splitChild? row17503Orientation.signs box17503_15_gram433_run0 0 0 1 8 (189161105121101) false = box17503_15_gram433_left := by decide +kernel

private def box17503_15_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram433_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram433_right : Option (Grid 11) := box17503_15_gram433_rightRows.map Grid.ofRows
private theorem box17503_15_gram433_right_eq : splitChild? row17503Orientation.signs box17503_15_gram433_run0 0 0 1 8 (189161105121101) true = box17503_15_gram433_right := by decide +kernel

private def box17503_15_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram433_left.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a072969276a28591a292a1a251725182a021a09276a251725121a097a175a1a251a98051a89084904390a14381a94190412150512051a850a8918484a140a1a0818031))).map Grid.toRows)
private def box17503_15_gram434_run0 : Option (Grid 11) := box17503_15_gram434_run0Rows.map Grid.ofRows
private theorem box17503_15_gram434_run0_eq : (box17503_15_gram433_left.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a072969276a28591a292a1a251725182a021a09276a251725121a097a175a1a251a98051a89084904390a14381a94190412150512051a850a8918484a140a1a0818031)) = box17503_15_gram434_run0 := by decide +kernel

private def box17503_15_gram434_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram434_run0.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a072969276a28591a292a1a251725182a021a09276a251725121a097a175a1a251a98051a89084904390a14381a94190412150))).map Grid.toRows)
private def box17503_15_gram434_run8 : Option (Grid 11) := box17503_15_gram434_run8Rows.map Grid.ofRows
private theorem box17503_15_gram434_run8_eq : (box17503_15_gram434_run0.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a072969276a28591a292a1a251725182a021a09276a251725121a097a175a1a251a98051a89084904390a14381a94190412150)) = box17503_15_gram434_run8 := by decide +kernel

private def box17503_15_gram434_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram434_run8.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a072969276a28591a292a1a251725182a021a09276a251725121a097a175a1a251a980))).map Grid.toRows)
private def box17503_15_gram434_run16 : Option (Grid 11) := box17503_15_gram434_run16Rows.map Grid.ofRows
private theorem box17503_15_gram434_run16_eq : (box17503_15_gram434_run8.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a072969276a28591a292a1a251725182a021a09276a251725121a097a175a1a251a980)) = box17503_15_gram434_run16 := by decide +kernel

private def box17503_15_gram434_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram434_run16.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a072969276a28591a292a1a251725182a021a0))).map Grid.toRows)
private def box17503_15_gram434_run24 : Option (Grid 11) := box17503_15_gram434_run24Rows.map Grid.ofRows
private theorem box17503_15_gram434_run24_eq : (box17503_15_gram434_run16.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a072969276a28591a292a1a251725182a021a0)) = box17503_15_gram434_run24 := by decide +kernel

private def box17503_15_gram434_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram434_run24.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a07296))).map Grid.toRows)
private def box17503_15_gram434_run32 : Option (Grid 11) := box17503_15_gram434_run32Rows.map Grid.ofRows
private theorem box17503_15_gram434_run32_eq : (box17503_15_gram434_run24.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a07296)) = box17503_15_gram434_run32 := by decide +kernel

private theorem box17503_15_gram434_run : box17503_15_gram433_left.bind (run row17503Orientation.signs 40 0x976297a192a17251a941a92121a072969276a28591a292a1a251725182a021a09276a251725121a097a175a1a251a98051a89084904390a14381a94190412150512051a850a8918484a140a1a0818031) = box17503_15_gram434_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x976297a192a17251a941a92121a072969276a28591a292a1a251725182a021a09276a251725121a097a175a1a251a98051a89084904390a14381a94190412150512051a850a8918484a140a1a0818031 box17503_15_gram434_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x976297a192a17251a941a92121a072969276a28591a292a1a251725182a021a09276a251725121a097a175a1a251a98051a89084904390a14381a94190412150 box17503_15_gram434_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x976297a192a17251a941a92121a072969276a28591a292a1a251725182a021a09276a251725121a097a175a1a251a980 box17503_15_gram434_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x976297a192a17251a941a92121a072969276a28591a292a1a251725182a021a0 box17503_15_gram434_run24_eq (box17503_15_gram434_run32_eq))))

def box17503_15_gram434 : Tree 11 := .close 40 0x976297a192a17251a941a92121a072969276a28591a292a1a251725182a021a09276a251725121a097a175a1a251a98051a89084904390a14381a94190412150512051a850a8918484a140a1a0818031
private theorem box17503_15_gram434_checked : box17503_15_gram434.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram433_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram434_run (by decide +kernel)

private def box17503_15_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram433_right.bind (run row17503Orientation.signs 5 0x512050a8a08184318031))).map Grid.toRows)
private def box17503_15_gram435_run0 : Option (Grid 11) := box17503_15_gram435_run0Rows.map Grid.ofRows
private theorem box17503_15_gram435_run0_eq : (box17503_15_gram433_right.bind (run row17503Orientation.signs 5 0x512050a8a08184318031)) = box17503_15_gram435_run0 := by decide +kernel

private theorem box17503_15_gram435_run : box17503_15_gram433_right.bind (run row17503Orientation.signs 5 0x512050a8a08184318031) = box17503_15_gram435_run0 :=
  box17503_15_gram435_run0_eq

private def box17503_15_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram435_run0 0 0 1 10 (72169850332888) false).map Grid.toRows)
private def box17503_15_gram435_left : Option (Grid 11) := box17503_15_gram435_leftRows.map Grid.ofRows
private theorem box17503_15_gram435_left_eq : splitChild? row17503Orientation.signs box17503_15_gram435_run0 0 0 1 10 (72169850332888) false = box17503_15_gram435_left := by decide +kernel

private def box17503_15_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram435_run0 0 0 1 10 (72169850332888) true).map Grid.toRows)
private def box17503_15_gram435_right : Option (Grid 11) := box17503_15_gram435_rightRows.map Grid.ofRows
private theorem box17503_15_gram435_right_eq : splitChild? row17503Orientation.signs box17503_15_gram435_run0 0 0 1 10 (72169850332888) true = box17503_15_gram435_right := by decide +kernel

private def box17503_15_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram435_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a251725121a097a175a1a251a941215051a8918484a1a081))).map Grid.toRows)
private def box17503_15_gram436_run0 : Option (Grid 11) := box17503_15_gram436_run0Rows.map Grid.ofRows
private theorem box17503_15_gram436_run0_eq : (box17503_15_gram435_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a251725121a097a175a1a251a941215051a8918484a1a081)) = box17503_15_gram436_run0 := by decide +kernel

private def box17503_15_gram436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram436_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a251725121a097a1))).map Grid.toRows)
private def box17503_15_gram436_run8 : Option (Grid 11) := box17503_15_gram436_run8Rows.map Grid.ofRows
private theorem box17503_15_gram436_run8_eq : (box17503_15_gram436_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a251725121a097a1)) = box17503_15_gram436_run8 := by decide +kernel

private def box17503_15_gram436_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram436_run8.bind (run row17503Orientation.signs 2 0xa52121a0))).map Grid.toRows)
private def box17503_15_gram436_run16 : Option (Grid 11) := box17503_15_gram436_run16Rows.map Grid.ofRows
private theorem box17503_15_gram436_run16_eq : (box17503_15_gram436_run8.bind (run row17503Orientation.signs 2 0xa52121a0)) = box17503_15_gram436_run16 := by decide +kernel

private theorem box17503_15_gram436_run : box17503_15_gram435_left.bind (run row17503Orientation.signs 18 0xa52121a05120a21021a99276a251725121a097a175a1a251a941215051a8918484a1a081) = box17503_15_gram436_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa52121a05120a21021a99276a251725121a097a175a1a251a941215051a8918484a1a081 box17503_15_gram436_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa52121a05120a21021a99276a251725121a097a1 box17503_15_gram436_run8_eq (box17503_15_gram436_run16_eq))

def box17503_15_gram436 : Tree 11 := .close 18 0xa52121a05120a21021a99276a251725121a097a175a1a251a941215051a8918484a1a081
private theorem box17503_15_gram436_checked : box17503_15_gram436.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram435_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram436_run (by decide +kernel)

private def box17503_15_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram435_right.bind (run row17503Orientation.signs 8 0x312021a99276329492a142a1a251725121a09276a2517251425121a075a154a1a25151a8938497a14381a9412150512091a851a850a884a1a081))).map Grid.toRows)
private def box17503_15_gram437_run0 : Option (Grid 11) := box17503_15_gram437_run0Rows.map Grid.ofRows
private theorem box17503_15_gram437_run0_eq : (box17503_15_gram435_right.bind (run row17503Orientation.signs 8 0x312021a99276329492a142a1a251725121a09276a2517251425121a075a154a1a25151a8938497a14381a9412150512091a851a850a884a1a081)) = box17503_15_gram437_run0 := by decide +kernel

private def box17503_15_gram437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram437_run0.bind (run row17503Orientation.signs 8 0x312021a99276329492a142a1a251725121a09276a2517251425121a075a154a1a25151a8938497a14381))).map Grid.toRows)
private def box17503_15_gram437_run8 : Option (Grid 11) := box17503_15_gram437_run8Rows.map Grid.ofRows
private theorem box17503_15_gram437_run8_eq : (box17503_15_gram437_run0.bind (run row17503Orientation.signs 8 0x312021a99276329492a142a1a251725121a09276a2517251425121a075a154a1a25151a8938497a14381)) = box17503_15_gram437_run8 := by decide +kernel

private def box17503_15_gram437_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram437_run8.bind (run row17503Orientation.signs 8 0x312021a99276329492a142a1a251725121a09276a25172514251))).map Grid.toRows)
private def box17503_15_gram437_run16 : Option (Grid 11) := box17503_15_gram437_run16Rows.map Grid.ofRows
private theorem box17503_15_gram437_run16_eq : (box17503_15_gram437_run8.bind (run row17503Orientation.signs 8 0x312021a99276329492a142a1a251725121a09276a25172514251)) = box17503_15_gram437_run16 := by decide +kernel

private def box17503_15_gram437_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram437_run16.bind (run row17503Orientation.signs 5 0x312021a99276329492a1))).map Grid.toRows)
private def box17503_15_gram437_run24 : Option (Grid 11) := box17503_15_gram437_run24Rows.map Grid.ofRows
private theorem box17503_15_gram437_run24_eq : (box17503_15_gram437_run16.bind (run row17503Orientation.signs 5 0x312021a99276329492a1)) = box17503_15_gram437_run24 := by decide +kernel

private theorem box17503_15_gram437_run : box17503_15_gram435_right.bind (run row17503Orientation.signs 29 0x312021a99276329492a142a1a251725121a09276a2517251425121a075a154a1a25151a8938497a14381a9412150512091a851a850a884a1a081) = box17503_15_gram437_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x312021a99276329492a142a1a251725121a09276a2517251425121a075a154a1a25151a8938497a14381a9412150512091a851a850a884a1a081 box17503_15_gram437_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x312021a99276329492a142a1a251725121a09276a2517251425121a075a154a1a25151a8938497a14381 box17503_15_gram437_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x312021a99276329492a142a1a251725121a09276a25172514251 box17503_15_gram437_run16_eq (box17503_15_gram437_run24_eq)))

def box17503_15_gram437 : Tree 11 := .close 29 0x312021a99276329492a142a1a251725121a09276a2517251425121a075a154a1a25151a8938497a14381a9412150512091a851a850a884a1a081
private theorem box17503_15_gram437_checked : box17503_15_gram437.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram435_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram437_run (by decide +kernel)

def box17503_15_gram435 : Tree 11 := .split 5 0x512050a8a08184318031 1 10 (72169850332888) box17503_15_gram436 box17503_15_gram437
private theorem box17503_15_gram435_checked : box17503_15_gram435.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram433_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram435_run box17503_15_gram435_left_eq box17503_15_gram435_right_eq box17503_15_gram436_checked box17503_15_gram437_checked

def box17503_15_gram433 : Tree 11 := .split 4 0xa0414031438184a1 1 8 (189161105121101) box17503_15_gram434 box17503_15_gram435
private theorem box17503_15_gram433_checked : box17503_15_gram433.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram427_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram433_run box17503_15_gram433_left_eq box17503_15_gram433_right_eq box17503_15_gram434_checked box17503_15_gram435_checked

def box17503_15_gram427 : Tree 11 := .split 0 0x0 8 10 (-115145091884018) box17503_15_gram428 box17503_15_gram433
private theorem box17503_15_gram427_checked : box17503_15_gram427.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram419_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram427_run box17503_15_gram427_left_eq box17503_15_gram427_right_eq box17503_15_gram428_checked box17503_15_gram433_checked

def box17503_15_gram419 : Tree 11 := .split 0 0x0 1 10 (66030530111298) box17503_15_gram420 box17503_15_gram427
private theorem box17503_15_gram419_checked : box17503_15_gram419.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram407_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram419_run box17503_15_gram419_left_eq box17503_15_gram419_right_eq box17503_15_gram420_checked box17503_15_gram427_checked

def box17503_15_gram407 : Tree 11 := .split 0 0x0 1 8 (177226635255925) box17503_15_gram408 box17503_15_gram419
theorem box17503_15_gram407_checked : box17503_15_gram407.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram371_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram407_run box17503_15_gram407_left_eq box17503_15_gram407_right_eq box17503_15_gram408_checked box17503_15_gram419_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

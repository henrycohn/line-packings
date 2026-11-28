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
private theorem box17503_15_gram789_run : box17503_15_gram788_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram788_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram788_left

private def box17503_15_gram789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram788_left 0 0 8 10 (-41473249224938) false).map Grid.toRows)
private def box17503_15_gram789_left : Option (Grid 11) := box17503_15_gram789_leftRows.map Grid.ofRows
private theorem box17503_15_gram789_left_eq : splitChild? row17503Orientation.signs box17503_15_gram788_left 0 0 8 10 (-41473249224938) false = box17503_15_gram789_left := by decide +kernel

private def box17503_15_gram789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram788_left 0 0 8 10 (-41473249224938) true).map Grid.toRows)
private def box17503_15_gram789_right : Option (Grid 11) := box17503_15_gram789_rightRows.map Grid.ofRows
private theorem box17503_15_gram789_right_eq : splitChild? row17503Orientation.signs box17503_15_gram788_left 0 0 8 10 (-41473249224938) true = box17503_15_gram789_right := by decide +kernel

private def box17503_15_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram789_left.bind (run row17503Orientation.signs 8 0x74519041a087708387a154a151a8918487a3918384a1a381a081))).map Grid.toRows)
private def box17503_15_gram790_run0 : Option (Grid 11) := box17503_15_gram790_run0Rows.map Grid.ofRows
private theorem box17503_15_gram790_run0_eq : (box17503_15_gram789_left.bind (run row17503Orientation.signs 8 0x74519041a087708387a154a151a8918487a3918384a1a381a081)) = box17503_15_gram790_run0 := by decide +kernel

private def box17503_15_gram790_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram790_run0.bind (run row17503Orientation.signs 5 0x74519041a087708387a1))).map Grid.toRows)
private def box17503_15_gram790_run8 : Option (Grid 11) := box17503_15_gram790_run8Rows.map Grid.ofRows
private theorem box17503_15_gram790_run8_eq : (box17503_15_gram790_run0.bind (run row17503Orientation.signs 5 0x74519041a087708387a1)) = box17503_15_gram790_run8 := by decide +kernel

private theorem box17503_15_gram790_run : box17503_15_gram789_left.bind (run row17503Orientation.signs 13 0x74519041a087708387a154a151a8918487a3918384a1a381a081) = box17503_15_gram790_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x74519041a087708387a154a151a8918487a3918384a1a381a081 box17503_15_gram790_run0_eq (box17503_15_gram790_run8_eq)

private def box17503_15_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram790_run8 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram790_left : Option (Grid 11) := box17503_15_gram790_leftRows.map Grid.ofRows
private theorem box17503_15_gram790_left_eq : splitChild? row17503Orientation.signs box17503_15_gram790_run8 0 0 1 8 (189161105121101) false = box17503_15_gram790_left := by decide +kernel

private def box17503_15_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram790_run8 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram790_right : Option (Grid 11) := box17503_15_gram790_rightRows.map Grid.ofRows
private theorem box17503_15_gram790_right_eq : splitChild? row17503Orientation.signs box17503_15_gram790_run8 0 0 1 8 (189161105121101) true = box17503_15_gram790_right := by decide +kernel

private def box17503_15_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram790_left.bind (run row17503Orientation.signs 8 0x439242a193814381a2514251923121a0321021a992769184a974918374a197819381a251725184a0215075a871a851a850a8a08791849183708387a184a140a19381a0818031))).map Grid.toRows)
private def box17503_15_gram791_run0 : Option (Grid 11) := box17503_15_gram791_run0Rows.map Grid.ofRows
private theorem box17503_15_gram791_run0_eq : (box17503_15_gram790_left.bind (run row17503Orientation.signs 8 0x439242a193814381a2514251923121a0321021a992769184a974918374a197819381a251725184a0215075a871a851a850a8a08791849183708387a184a140a19381a0818031)) = box17503_15_gram791_run0 := by decide +kernel

private def box17503_15_gram791_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram791_run0.bind (run row17503Orientation.signs 8 0x439242a193814381a2514251923121a0321021a992769184a974918374a197819381a251725184a0215075a871a851a850a8a0879184))).map Grid.toRows)
private def box17503_15_gram791_run8 : Option (Grid 11) := box17503_15_gram791_run8Rows.map Grid.ofRows
private theorem box17503_15_gram791_run8_eq : (box17503_15_gram791_run0.bind (run row17503Orientation.signs 8 0x439242a193814381a2514251923121a0321021a992769184a974918374a197819381a251725184a0215075a871a851a850a8a0879184)) = box17503_15_gram791_run8 := by decide +kernel

private def box17503_15_gram791_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram791_run8.bind (run row17503Orientation.signs 8 0x439242a193814381a2514251923121a0321021a992769184a974918374a197819381a2517251))).map Grid.toRows)
private def box17503_15_gram791_run16 : Option (Grid 11) := box17503_15_gram791_run16Rows.map Grid.ofRows
private theorem box17503_15_gram791_run16_eq : (box17503_15_gram791_run8.bind (run row17503Orientation.signs 8 0x439242a193814381a2514251923121a0321021a992769184a974918374a197819381a2517251)) = box17503_15_gram791_run16 := by decide +kernel

private def box17503_15_gram791_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram791_run16.bind (run row17503Orientation.signs 8 0x439242a193814381a2514251923121a0321021a99276))).map Grid.toRows)
private def box17503_15_gram791_run24 : Option (Grid 11) := box17503_15_gram791_run24Rows.map Grid.ofRows
private theorem box17503_15_gram791_run24_eq : (box17503_15_gram791_run16.bind (run row17503Orientation.signs 8 0x439242a193814381a2514251923121a0321021a99276)) = box17503_15_gram791_run24 := by decide +kernel

private def box17503_15_gram791_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram791_run24.bind (run row17503Orientation.signs 3 0x439242a19381))).map Grid.toRows)
private def box17503_15_gram791_run32 : Option (Grid 11) := box17503_15_gram791_run32Rows.map Grid.ofRows
private theorem box17503_15_gram791_run32_eq : (box17503_15_gram791_run24.bind (run row17503Orientation.signs 3 0x439242a19381)) = box17503_15_gram791_run32 := by decide +kernel

private theorem box17503_15_gram791_run : box17503_15_gram790_left.bind (run row17503Orientation.signs 35 0x439242a193814381a2514251923121a0321021a992769184a974918374a197819381a251725184a0215075a871a851a850a8a08791849183708387a184a140a19381a0818031) = box17503_15_gram791_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x439242a193814381a2514251923121a0321021a992769184a974918374a197819381a251725184a0215075a871a851a850a8a08791849183708387a184a140a19381a0818031 box17503_15_gram791_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x439242a193814381a2514251923121a0321021a992769184a974918374a197819381a251725184a0215075a871a851a850a8a0879184 box17503_15_gram791_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x439242a193814381a2514251923121a0321021a992769184a974918374a197819381a2517251 box17503_15_gram791_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x439242a193814381a2514251923121a0321021a99276 box17503_15_gram791_run24_eq (box17503_15_gram791_run32_eq))))

def box17503_15_gram791 : Tree 11 := .close 35 0x439242a193814381a2514251923121a0321021a992769184a974918374a197819381a251725184a0215075a871a851a850a8a08791849183708387a184a140a19381a0818031
private theorem box17503_15_gram791_checked : box17503_15_gram791.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram790_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram791_run (by decide +kernel)

private def box17503_15_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram790_right.bind (run row17503Orientation.signs 8 0x9183938151a870a850a89184918384a19381a0818031))).map Grid.toRows)
private def box17503_15_gram792_run0 : Option (Grid 11) := box17503_15_gram792_run0Rows.map Grid.ofRows
private theorem box17503_15_gram792_run0_eq : (box17503_15_gram790_right.bind (run row17503Orientation.signs 8 0x9183938151a870a850a89184918384a19381a0818031)) = box17503_15_gram792_run0 := by decide +kernel

private def box17503_15_gram792_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram792_run0.bind (run row17503Orientation.signs 3 0x9183938151a8))).map Grid.toRows)
private def box17503_15_gram792_run8 : Option (Grid 11) := box17503_15_gram792_run8Rows.map Grid.ofRows
private theorem box17503_15_gram792_run8_eq : (box17503_15_gram792_run0.bind (run row17503Orientation.signs 3 0x9183938151a8)) = box17503_15_gram792_run8 := by decide +kernel

private theorem box17503_15_gram792_run : box17503_15_gram790_right.bind (run row17503Orientation.signs 11 0x9183938151a870a850a89184918384a19381a0818031) = box17503_15_gram792_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x9183938151a870a850a89184918384a19381a0818031 box17503_15_gram792_run0_eq (box17503_15_gram792_run8_eq)

private def box17503_15_gram792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram792_run8 0 0 1 10 (84448490776068) false).map Grid.toRows)
private def box17503_15_gram792_left : Option (Grid 11) := box17503_15_gram792_leftRows.map Grid.ofRows
private theorem box17503_15_gram792_left_eq : splitChild? row17503Orientation.signs box17503_15_gram792_run8 0 0 1 10 (84448490776068) false = box17503_15_gram792_left := by decide +kernel

private def box17503_15_gram792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram792_run8 0 0 1 10 (84448490776068) true).map Grid.toRows)
private def box17503_15_gram792_right : Option (Grid 11) := box17503_15_gram792_rightRows.map Grid.ofRows
private theorem box17503_15_gram792_right_eq : splitChild? row17503Orientation.signs box17503_15_gram792_run8 0 0 1 10 (84448490776068) true = box17503_15_gram792_right := by decide +kernel

private def box17503_15_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram792_left.bind (run row17503Orientation.signs 8 0x4098905292a140a1a94121a092769183954397a154a193814381a2517251a941215053a871a851a850a8a0879184918387a175a184a1a3819381a081))).map Grid.toRows)
private def box17503_15_gram793_run0 : Option (Grid 11) := box17503_15_gram793_run0Rows.map Grid.ofRows
private theorem box17503_15_gram793_run0_eq : (box17503_15_gram792_left.bind (run row17503Orientation.signs 8 0x4098905292a140a1a94121a092769183954397a154a193814381a2517251a941215053a871a851a850a8a0879184918387a175a184a1a3819381a081)) = box17503_15_gram793_run0 := by decide +kernel

private def box17503_15_gram793_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram793_run0.bind (run row17503Orientation.signs 8 0x4098905292a140a1a94121a092769183954397a154a193814381a2517251a941215053a871a851a850a8a087))).map Grid.toRows)
private def box17503_15_gram793_run8 : Option (Grid 11) := box17503_15_gram793_run8Rows.map Grid.ofRows
private theorem box17503_15_gram793_run8_eq : (box17503_15_gram793_run0.bind (run row17503Orientation.signs 8 0x4098905292a140a1a94121a092769183954397a154a193814381a2517251a941215053a871a851a850a8a087)) = box17503_15_gram793_run8 := by decide +kernel

private def box17503_15_gram793_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram793_run8.bind (run row17503Orientation.signs 8 0x4098905292a140a1a94121a092769183954397a154a193814381a251))).map Grid.toRows)
private def box17503_15_gram793_run16 : Option (Grid 11) := box17503_15_gram793_run16Rows.map Grid.ofRows
private theorem box17503_15_gram793_run16_eq : (box17503_15_gram793_run8.bind (run row17503Orientation.signs 8 0x4098905292a140a1a94121a092769183954397a154a193814381a251)) = box17503_15_gram793_run16 := by decide +kernel

private def box17503_15_gram793_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram793_run16.bind (run row17503Orientation.signs 6 0x4098905292a140a1a94121a0))).map Grid.toRows)
private def box17503_15_gram793_run24 : Option (Grid 11) := box17503_15_gram793_run24Rows.map Grid.ofRows
private theorem box17503_15_gram793_run24_eq : (box17503_15_gram793_run16.bind (run row17503Orientation.signs 6 0x4098905292a140a1a94121a0)) = box17503_15_gram793_run24 := by decide +kernel

private theorem box17503_15_gram793_run : box17503_15_gram792_left.bind (run row17503Orientation.signs 30 0x4098905292a140a1a94121a092769183954397a154a193814381a2517251a941215053a871a851a850a8a0879184918387a175a184a1a3819381a081) = box17503_15_gram793_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x4098905292a140a1a94121a092769183954397a154a193814381a2517251a941215053a871a851a850a8a0879184918387a175a184a1a3819381a081 box17503_15_gram793_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x4098905292a140a1a94121a092769183954397a154a193814381a2517251a941215053a871a851a850a8a087 box17503_15_gram793_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x4098905292a140a1a94121a092769183954397a154a193814381a251 box17503_15_gram793_run16_eq (box17503_15_gram793_run24_eq)))

def box17503_15_gram793 : Tree 11 := .close 30 0x4098905292a140a1a94121a092769183954397a154a193814381a2517251a941215053a871a851a850a8a0879184918387a175a184a1a3819381a081
private theorem box17503_15_gram793_checked : box17503_15_gram793.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram792_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram793_run (by decide +kernel)

private def box17503_15_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram792_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a87251a941918375a19381215051a89184918384a1a3819381))).map Grid.toRows)
private def box17503_15_gram794_run0 : Option (Grid 11) := box17503_15_gram794_run0Rows.map Grid.ofRows
private theorem box17503_15_gram794_run0_eq : (box17503_15_gram792_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a87251a941918375a19381215051a89184918384a1a3819381)) = box17503_15_gram794_run0 := by decide +kernel

private def box17503_15_gram794_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram794_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a87251a941918375a1))).map Grid.toRows)
private def box17503_15_gram794_run8 : Option (Grid 11) := box17503_15_gram794_run8Rows.map Grid.ofRows
private theorem box17503_15_gram794_run8_eq : (box17503_15_gram794_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a87251a941918375a1)) = box17503_15_gram794_run8 := by decide +kernel

private def box17503_15_gram794_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram794_run8.bind (run row17503Orientation.signs 3 0x93a8a9419183))).map Grid.toRows)
private def box17503_15_gram794_run16 : Option (Grid 11) := box17503_15_gram794_run16Rows.map Grid.ofRows
private theorem box17503_15_gram794_run16_eq : (box17503_15_gram794_run8.bind (run row17503Orientation.signs 3 0x93a8a9419183)) = box17503_15_gram794_run16 := by decide +kernel

private theorem box17503_15_gram794_run : box17503_15_gram792_right.bind (run row17503Orientation.signs 19 0x93a8a941918393a8a941918393a87251a941918375a19381215051a89184918384a1a3819381) = box17503_15_gram794_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x93a8a941918393a8a941918393a87251a941918375a19381215051a89184918384a1a3819381 box17503_15_gram794_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x93a8a941918393a8a941918393a87251a941918375a1 box17503_15_gram794_run8_eq (box17503_15_gram794_run16_eq))

private def box17503_15_gram794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram794_run16 0 0 8 10 (-47612569446528) false).map Grid.toRows)
private def box17503_15_gram794_left : Option (Grid 11) := box17503_15_gram794_leftRows.map Grid.ofRows
private theorem box17503_15_gram794_left_eq : splitChild? row17503Orientation.signs box17503_15_gram794_run16 0 0 8 10 (-47612569446528) false = box17503_15_gram794_left := by decide +kernel

private def box17503_15_gram794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram794_run16 0 0 8 10 (-47612569446528) true).map Grid.toRows)
private def box17503_15_gram794_right : Option (Grid 11) := box17503_15_gram794_rightRows.map Grid.ofRows
private theorem box17503_15_gram794_right_eq : splitChild? row17503Orientation.signs box17503_15_gram794_run16 0 0 8 10 (-47612569446528) true = box17503_15_gram794_right := by decide +kernel

private def box17503_15_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram794_left.bind (run row17503Orientation.signs 8 0x21a9a29882a721a7a2877296927697a192a1a2517251a941215075a871a851a850a89184918384a1a081))).map Grid.toRows)
private def box17503_15_gram795_run0 : Option (Grid 11) := box17503_15_gram795_run0Rows.map Grid.ofRows
private theorem box17503_15_gram795_run0_eq : (box17503_15_gram794_left.bind (run row17503Orientation.signs 8 0x21a9a29882a721a7a2877296927697a192a1a2517251a941215075a871a851a850a89184918384a1a081)) = box17503_15_gram795_run0 := by decide +kernel

private def box17503_15_gram795_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram795_run0.bind (run row17503Orientation.signs 8 0x21a9a29882a721a7a2877296927697a192a1a2517251a9412150))).map Grid.toRows)
private def box17503_15_gram795_run8 : Option (Grid 11) := box17503_15_gram795_run8Rows.map Grid.ofRows
private theorem box17503_15_gram795_run8_eq : (box17503_15_gram795_run0.bind (run row17503Orientation.signs 8 0x21a9a29882a721a7a2877296927697a192a1a2517251a9412150)) = box17503_15_gram795_run8 := by decide +kernel

private def box17503_15_gram795_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram795_run8.bind (run row17503Orientation.signs 5 0x21a9a29882a721a7a287))).map Grid.toRows)
private def box17503_15_gram795_run16 : Option (Grid 11) := box17503_15_gram795_run16Rows.map Grid.ofRows
private theorem box17503_15_gram795_run16_eq : (box17503_15_gram795_run8.bind (run row17503Orientation.signs 5 0x21a9a29882a721a7a287)) = box17503_15_gram795_run16 := by decide +kernel

private theorem box17503_15_gram795_run : box17503_15_gram794_left.bind (run row17503Orientation.signs 21 0x21a9a29882a721a7a2877296927697a192a1a2517251a941215075a871a851a850a89184918384a1a081) = box17503_15_gram795_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a9a29882a721a7a2877296927697a192a1a2517251a941215075a871a851a850a89184918384a1a081 box17503_15_gram795_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a9a29882a721a7a2877296927697a192a1a2517251a9412150 box17503_15_gram795_run8_eq (box17503_15_gram795_run16_eq))

def box17503_15_gram795 : Tree 11 := .close 21 0x21a9a29882a721a7a2877296927697a192a1a2517251a941215075a871a851a850a89184918384a1a081
private theorem box17503_15_gram795_checked : box17503_15_gram795.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram794_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram795_run (by decide +kernel)

private def box17503_15_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram794_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a2517251a941215097a875a851a850a8a0879276918497a187a184a1a081))).map Grid.toRows)
private def box17503_15_gram796_run0 : Option (Grid 11) := box17503_15_gram796_run0Rows.map Grid.ofRows
private theorem box17503_15_gram796_run0_eq : (box17503_15_gram794_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a2517251a941215097a875a851a850a8a0879276918497a187a184a1a081)) = box17503_15_gram796_run0 := by decide +kernel

private def box17503_15_gram796_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram796_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a2517251a941215097a875a851a8))).map Grid.toRows)
private def box17503_15_gram796_run8 : Option (Grid 11) := box17503_15_gram796_run8Rows.map Grid.ofRows
private theorem box17503_15_gram796_run8_eq : (box17503_15_gram796_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a2517251a941215097a875a851a8)) = box17503_15_gram796_run8 := by decide +kernel

private def box17503_15_gram796_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram796_run8.bind (run row17503Orientation.signs 5 0x21a72197729692769762))).map Grid.toRows)
private def box17503_15_gram796_run16 : Option (Grid 11) := box17503_15_gram796_run16Rows.map Grid.ofRows
private theorem box17503_15_gram796_run16_eq : (box17503_15_gram796_run8.bind (run row17503Orientation.signs 5 0x21a72197729692769762)) = box17503_15_gram796_run16 := by decide +kernel

private theorem box17503_15_gram796_run : box17503_15_gram794_right.bind (run row17503Orientation.signs 21 0x21a7219772969276976292a1a2517251a941215097a875a851a850a8a0879276918497a187a184a1a081) = box17503_15_gram796_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276976292a1a2517251a941215097a875a851a850a8a0879276918497a187a184a1a081 box17503_15_gram796_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276976292a1a2517251a941215097a875a851a8 box17503_15_gram796_run8_eq (box17503_15_gram796_run16_eq))

def box17503_15_gram796 : Tree 11 := .close 21 0x21a7219772969276976292a1a2517251a941215097a875a851a850a8a0879276918497a187a184a1a081
private theorem box17503_15_gram796_checked : box17503_15_gram796.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram794_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram796_run (by decide +kernel)

def box17503_15_gram794 : Tree 11 := .split 19 0x93a8a941918393a8a941918393a87251a941918375a19381215051a89184918384a1a3819381 8 10 (-47612569446528) box17503_15_gram795 box17503_15_gram796
private theorem box17503_15_gram794_checked : box17503_15_gram794.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram792_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram794_run box17503_15_gram794_left_eq box17503_15_gram794_right_eq box17503_15_gram795_checked box17503_15_gram796_checked

def box17503_15_gram792 : Tree 11 := .split 11 0x9183938151a870a850a89184918384a19381a0818031 1 10 (84448490776068) box17503_15_gram793 box17503_15_gram794
private theorem box17503_15_gram792_checked : box17503_15_gram792.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram790_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram792_run box17503_15_gram792_left_eq box17503_15_gram792_right_eq box17503_15_gram793_checked box17503_15_gram794_checked

def box17503_15_gram790 : Tree 11 := .split 13 0x74519041a087708387a154a151a8918487a3918384a1a381a081 1 8 (189161105121101) box17503_15_gram791 box17503_15_gram792
private theorem box17503_15_gram790_checked : box17503_15_gram790.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram789_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram790_run box17503_15_gram790_left_eq box17503_15_gram790_right_eq box17503_15_gram791_checked box17503_15_gram792_checked

private def box17503_15_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram789_right.bind (run row17503Orientation.signs 8 0x904174a8a387a087708387a1918487a384a1a381))).map Grid.toRows)
private def box17503_15_gram797_run0 : Option (Grid 11) := box17503_15_gram797_run0Rows.map Grid.ofRows
private theorem box17503_15_gram797_run0_eq : (box17503_15_gram789_right.bind (run row17503Orientation.signs 8 0x904174a8a387a087708387a1918487a384a1a381)) = box17503_15_gram797_run0 := by decide +kernel

private def box17503_15_gram797_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram797_run0.bind (run row17503Orientation.signs 2 0x904174a8))).map Grid.toRows)
private def box17503_15_gram797_run8 : Option (Grid 11) := box17503_15_gram797_run8Rows.map Grid.ofRows
private theorem box17503_15_gram797_run8_eq : (box17503_15_gram797_run0.bind (run row17503Orientation.signs 2 0x904174a8)) = box17503_15_gram797_run8 := by decide +kernel

private theorem box17503_15_gram797_run : box17503_15_gram789_right.bind (run row17503Orientation.signs 10 0x904174a8a387a087708387a1918487a384a1a381) = box17503_15_gram797_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x904174a8a387a087708387a1918487a384a1a381 box17503_15_gram797_run0_eq (box17503_15_gram797_run8_eq)

private def box17503_15_gram797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram797_run8 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram797_left : Option (Grid 11) := box17503_15_gram797_leftRows.map Grid.ofRows
private theorem box17503_15_gram797_left_eq : splitChild? row17503Orientation.signs box17503_15_gram797_run8 0 0 1 8 (189161105121101) false = box17503_15_gram797_left := by decide +kernel

private def box17503_15_gram797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram797_run8 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram797_right : Option (Grid 11) := box17503_15_gram797_rightRows.map Grid.ofRows
private theorem box17503_15_gram797_right_eq : splitChild? row17503Orientation.signs box17503_15_gram797_run8 0 0 1 8 (189161105121101) true = box17503_15_gram797_right := by decide +kernel

private def box17503_15_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram797_left.bind (run row17503Orientation.signs 8 0x93212130321021a9927672859184a97475a174a197819381a25184a082a0a250215071a851a850a8a08791849183708387a184a140a19381a0818031))).map Grid.toRows)
private def box17503_15_gram798_run0 : Option (Grid 11) := box17503_15_gram798_run0Rows.map Grid.ofRows
private theorem box17503_15_gram798_run0_eq : (box17503_15_gram797_left.bind (run row17503Orientation.signs 8 0x93212130321021a9927672859184a97475a174a197819381a25184a082a0a250215071a851a850a8a08791849183708387a184a140a19381a0818031)) = box17503_15_gram798_run0 := by decide +kernel

private def box17503_15_gram798_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram798_run0.bind (run row17503Orientation.signs 8 0x93212130321021a9927672859184a97475a174a197819381a25184a082a0a250215071a851a850a8a0879184))).map Grid.toRows)
private def box17503_15_gram798_run8 : Option (Grid 11) := box17503_15_gram798_run8Rows.map Grid.ofRows
private theorem box17503_15_gram798_run8_eq : (box17503_15_gram798_run0.bind (run row17503Orientation.signs 8 0x93212130321021a9927672859184a97475a174a197819381a25184a082a0a250215071a851a850a8a0879184)) = box17503_15_gram798_run8 := by decide +kernel

private def box17503_15_gram798_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram798_run8.bind (run row17503Orientation.signs 8 0x93212130321021a9927672859184a97475a174a197819381a25184a0))).map Grid.toRows)
private def box17503_15_gram798_run16 : Option (Grid 11) := box17503_15_gram798_run16Rows.map Grid.ofRows
private theorem box17503_15_gram798_run16_eq : (box17503_15_gram798_run8.bind (run row17503Orientation.signs 8 0x93212130321021a9927672859184a97475a174a197819381a25184a0)) = box17503_15_gram798_run16 := by decide +kernel

private def box17503_15_gram798_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram798_run16.bind (run row17503Orientation.signs 6 0x93212130321021a992767285))).map Grid.toRows)
private def box17503_15_gram798_run24 : Option (Grid 11) := box17503_15_gram798_run24Rows.map Grid.ofRows
private theorem box17503_15_gram798_run24_eq : (box17503_15_gram798_run16.bind (run row17503Orientation.signs 6 0x93212130321021a992767285)) = box17503_15_gram798_run24 := by decide +kernel

private theorem box17503_15_gram798_run : box17503_15_gram797_left.bind (run row17503Orientation.signs 30 0x93212130321021a9927672859184a97475a174a197819381a25184a082a0a250215071a851a850a8a08791849183708387a184a140a19381a0818031) = box17503_15_gram798_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x93212130321021a9927672859184a97475a174a197819381a25184a082a0a250215071a851a850a8a08791849183708387a184a140a19381a0818031 box17503_15_gram798_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x93212130321021a9927672859184a97475a174a197819381a25184a082a0a250215071a851a850a8a0879184 box17503_15_gram798_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x93212130321021a9927672859184a97475a174a197819381a25184a0 box17503_15_gram798_run16_eq (box17503_15_gram798_run24_eq)))

def box17503_15_gram798 : Tree 11 := .close 30 0x93212130321021a9927672859184a97475a174a197819381a25184a082a0a250215071a851a850a8a08791849183708387a184a140a19381a0818031
private theorem box17503_15_gram798_checked : box17503_15_gram798.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram797_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram798_run (by decide +kernel)

private def box17503_15_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram797_right.bind (run row17503Orientation.signs 8 0x918393a8a94191839381438142512150723053a850a8918354a19381a371703171a851a89184918384a1a0818031))).map Grid.toRows)
private def box17503_15_gram799_run0 : Option (Grid 11) := box17503_15_gram799_run0Rows.map Grid.ofRows
private theorem box17503_15_gram799_run0_eq : (box17503_15_gram797_right.bind (run row17503Orientation.signs 8 0x918393a8a94191839381438142512150723053a850a8918354a19381a371703171a851a89184918384a1a0818031)) = box17503_15_gram799_run0 := by decide +kernel

private def box17503_15_gram799_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram799_run0.bind (run row17503Orientation.signs 8 0x918393a8a94191839381438142512150723053a850a8918354a19381a371))).map Grid.toRows)
private def box17503_15_gram799_run8 : Option (Grid 11) := box17503_15_gram799_run8Rows.map Grid.ofRows
private theorem box17503_15_gram799_run8_eq : (box17503_15_gram799_run0.bind (run row17503Orientation.signs 8 0x918393a8a94191839381438142512150723053a850a8918354a19381a371)) = box17503_15_gram799_run8 := by decide +kernel

private def box17503_15_gram799_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram799_run8.bind (run row17503Orientation.signs 7 0x918393a8a9419183938143814251))).map Grid.toRows)
private def box17503_15_gram799_run16 : Option (Grid 11) := box17503_15_gram799_run16Rows.map Grid.ofRows
private theorem box17503_15_gram799_run16_eq : (box17503_15_gram799_run8.bind (run row17503Orientation.signs 7 0x918393a8a9419183938143814251)) = box17503_15_gram799_run16 := by decide +kernel

private theorem box17503_15_gram799_run : box17503_15_gram797_right.bind (run row17503Orientation.signs 23 0x918393a8a94191839381438142512150723053a850a8918354a19381a371703171a851a89184918384a1a0818031) = box17503_15_gram799_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x918393a8a94191839381438142512150723053a850a8918354a19381a371703171a851a89184918384a1a0818031 box17503_15_gram799_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x918393a8a94191839381438142512150723053a850a8918354a19381a371 box17503_15_gram799_run8_eq (box17503_15_gram799_run16_eq))

private def box17503_15_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram799_run16 0 0 1 10 (84448490776068) false).map Grid.toRows)
private def box17503_15_gram799_left : Option (Grid 11) := box17503_15_gram799_leftRows.map Grid.ofRows
private theorem box17503_15_gram799_left_eq : splitChild? row17503Orientation.signs box17503_15_gram799_run16 0 0 1 10 (84448490776068) false = box17503_15_gram799_left := by decide +kernel

private def box17503_15_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram799_run16 0 0 1 10 (84448490776068) true).map Grid.toRows)
private def box17503_15_gram799_right : Option (Grid 11) := box17503_15_gram799_rightRows.map Grid.ofRows
private theorem box17503_15_gram799_right_eq : splitChild? row17503Orientation.signs box17503_15_gram799_run16 0 0 1 10 (84448490776068) true = box17503_15_gram799_right := by decide +kernel

private def box17503_15_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram799_left.bind (run row17503Orientation.signs 8 0x4098905240a192313270723095a872969276954354a192a197814381a251a94170312150723093a853a871a851a870a850a84398a387a087918487a184a1a081a941))).map Grid.toRows)
private def box17503_15_gram800_run0 : Option (Grid 11) := box17503_15_gram800_run0Rows.map Grid.ofRows
private theorem box17503_15_gram800_run0_eq : (box17503_15_gram799_left.bind (run row17503Orientation.signs 8 0x4098905240a192313270723095a872969276954354a192a197814381a251a94170312150723093a853a871a851a870a850a84398a387a087918487a184a1a081a941)) = box17503_15_gram800_run0 := by decide +kernel

private def box17503_15_gram800_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram800_run0.bind (run row17503Orientation.signs 8 0x4098905240a192313270723095a872969276954354a192a197814381a251a94170312150723093a853a871a851a870a850a8))).map Grid.toRows)
private def box17503_15_gram800_run8 : Option (Grid 11) := box17503_15_gram800_run8Rows.map Grid.ofRows
private theorem box17503_15_gram800_run8_eq : (box17503_15_gram800_run0.bind (run row17503Orientation.signs 8 0x4098905240a192313270723095a872969276954354a192a197814381a251a94170312150723093a853a871a851a870a850a8)) = box17503_15_gram800_run8 := by decide +kernel

private def box17503_15_gram800_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram800_run8.bind (run row17503Orientation.signs 8 0x4098905240a192313270723095a872969276954354a192a197814381a251a9417031))).map Grid.toRows)
private def box17503_15_gram800_run16 : Option (Grid 11) := box17503_15_gram800_run16Rows.map Grid.ofRows
private theorem box17503_15_gram800_run16_eq : (box17503_15_gram800_run8.bind (run row17503Orientation.signs 8 0x4098905240a192313270723095a872969276954354a192a197814381a251a9417031)) = box17503_15_gram800_run16 := by decide +kernel

private def box17503_15_gram800_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram800_run16.bind (run row17503Orientation.signs 8 0x4098905240a192313270723095a872969276))).map Grid.toRows)
private def box17503_15_gram800_run24 : Option (Grid 11) := box17503_15_gram800_run24Rows.map Grid.ofRows
private theorem box17503_15_gram800_run24_eq : (box17503_15_gram800_run16.bind (run row17503Orientation.signs 8 0x4098905240a192313270723095a872969276)) = box17503_15_gram800_run24 := by decide +kernel

private def box17503_15_gram800_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram800_run24.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_15_gram800_run32 : Option (Grid 11) := box17503_15_gram800_run32Rows.map Grid.ofRows
private theorem box17503_15_gram800_run32_eq : (box17503_15_gram800_run24.bind (run row17503Orientation.signs 1 0x4098)) = box17503_15_gram800_run32 := by decide +kernel

private theorem box17503_15_gram800_run : box17503_15_gram799_left.bind (run row17503Orientation.signs 33 0x4098905240a192313270723095a872969276954354a192a197814381a251a94170312150723093a853a871a851a870a850a84398a387a087918487a184a1a081a941) = box17503_15_gram800_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x4098905240a192313270723095a872969276954354a192a197814381a251a94170312150723093a853a871a851a870a850a84398a387a087918487a184a1a081a941 box17503_15_gram800_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x4098905240a192313270723095a872969276954354a192a197814381a251a94170312150723093a853a871a851a870a850a8 box17503_15_gram800_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x4098905240a192313270723095a872969276954354a192a197814381a251a9417031 box17503_15_gram800_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x4098905240a192313270723095a872969276 box17503_15_gram800_run24_eq (box17503_15_gram800_run32_eq))))

def box17503_15_gram800 : Tree 11 := .close 33 0x4098905240a192313270723095a872969276954354a192a197814381a251a94170312150723093a853a871a851a870a850a84398a387a087918487a184a1a081a941
private theorem box17503_15_gram800_checked : box17503_15_gram800.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram799_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram800_run (by decide +kernel)

private def box17503_15_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram799_right.bind (run row17503Orientation.signs 8 0x943242a1a25193213240213032109276215442939243725142513240213093a8927642764251a9413240213072964276918397a893a8729692a19781a2514251a94132402130918375a154a143814251324093a851a843989184325484a174a154a140a1a371a941))).map Grid.toRows)
private def box17503_15_gram801_run0 : Option (Grid 11) := box17503_15_gram801_run0Rows.map Grid.ofRows
private theorem box17503_15_gram801_run0_eq : (box17503_15_gram799_right.bind (run row17503Orientation.signs 8 0x943242a1a25193213240213032109276215442939243725142513240213093a8927642764251a9413240213072964276918397a893a8729692a19781a2514251a94132402130918375a154a143814251324093a851a843989184325484a174a154a140a1a371a941)) = box17503_15_gram801_run0 := by decide +kernel

private def box17503_15_gram801_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram801_run0.bind (run row17503Orientation.signs 8 0x943242a1a25193213240213032109276215442939243725142513240213093a8927642764251a9413240213072964276918397a893a8729692a19781a2514251a94132402130918375a154a143814251324093a851a84398))).map Grid.toRows)
private def box17503_15_gram801_run8 : Option (Grid 11) := box17503_15_gram801_run8Rows.map Grid.ofRows
private theorem box17503_15_gram801_run8_eq : (box17503_15_gram801_run0.bind (run row17503Orientation.signs 8 0x943242a1a25193213240213032109276215442939243725142513240213093a8927642764251a9413240213072964276918397a893a8729692a19781a2514251a94132402130918375a154a143814251324093a851a84398)) = box17503_15_gram801_run8 := by decide +kernel

private def box17503_15_gram801_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram801_run8.bind (run row17503Orientation.signs 8 0x943242a1a25193213240213032109276215442939243725142513240213093a8927642764251a9413240213072964276918397a893a8729692a19781a2514251a941324021309183))).map Grid.toRows)
private def box17503_15_gram801_run16 : Option (Grid 11) := box17503_15_gram801_run16Rows.map Grid.ofRows
private theorem box17503_15_gram801_run16_eq : (box17503_15_gram801_run8.bind (run row17503Orientation.signs 8 0x943242a1a25193213240213032109276215442939243725142513240213093a8927642764251a9413240213072964276918397a893a8729692a19781a2514251a941324021309183)) = box17503_15_gram801_run16 := by decide +kernel

private def box17503_15_gram801_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram801_run16.bind (run row17503Orientation.signs 8 0x943242a1a25193213240213032109276215442939243725142513240213093a8927642764251a9413240213072964276918397a893a87296))).map Grid.toRows)
private def box17503_15_gram801_run24 : Option (Grid 11) := box17503_15_gram801_run24Rows.map Grid.ofRows
private theorem box17503_15_gram801_run24_eq : (box17503_15_gram801_run16.bind (run row17503Orientation.signs 8 0x943242a1a25193213240213032109276215442939243725142513240213093a8927642764251a9413240213072964276918397a893a87296)) = box17503_15_gram801_run24 := by decide +kernel

private def box17503_15_gram801_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram801_run24.bind (run row17503Orientation.signs 8 0x943242a1a25193213240213032109276215442939243725142513240213093a8927642764251a941))).map Grid.toRows)
private def box17503_15_gram801_run32 : Option (Grid 11) := box17503_15_gram801_run32Rows.map Grid.ofRows
private theorem box17503_15_gram801_run32_eq : (box17503_15_gram801_run24.bind (run row17503Orientation.signs 8 0x943242a1a25193213240213032109276215442939243725142513240213093a8927642764251a941)) = box17503_15_gram801_run32 := by decide +kernel

private def box17503_15_gram801_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram801_run32.bind (run row17503Orientation.signs 8 0x943242a1a251932132402130321092762154429392437251))).map Grid.toRows)
private def box17503_15_gram801_run40 : Option (Grid 11) := box17503_15_gram801_run40Rows.map Grid.ofRows
private theorem box17503_15_gram801_run40_eq : (box17503_15_gram801_run32.bind (run row17503Orientation.signs 8 0x943242a1a251932132402130321092762154429392437251)) = box17503_15_gram801_run40 := by decide +kernel

private def box17503_15_gram801_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram801_run40.bind (run row17503Orientation.signs 4 0x943242a1a2519321))).map Grid.toRows)
private def box17503_15_gram801_run48 : Option (Grid 11) := box17503_15_gram801_run48Rows.map Grid.ofRows
private theorem box17503_15_gram801_run48_eq : (box17503_15_gram801_run40.bind (run row17503Orientation.signs 4 0x943242a1a2519321)) = box17503_15_gram801_run48 := by decide +kernel

private theorem box17503_15_gram801_run : box17503_15_gram799_right.bind (run row17503Orientation.signs 52 0x943242a1a25193213240213032109276215442939243725142513240213093a8927642764251a9413240213072964276918397a893a8729692a19781a2514251a94132402130918375a154a143814251324093a851a843989184325484a174a154a140a1a371a941) = box17503_15_gram801_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x943242a1a25193213240213032109276215442939243725142513240213093a8927642764251a9413240213072964276918397a893a8729692a19781a2514251a94132402130918375a154a143814251324093a851a843989184325484a174a154a140a1a371a941 box17503_15_gram801_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x943242a1a25193213240213032109276215442939243725142513240213093a8927642764251a9413240213072964276918397a893a8729692a19781a2514251a94132402130918375a154a143814251324093a851a84398 box17503_15_gram801_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x943242a1a25193213240213032109276215442939243725142513240213093a8927642764251a9413240213072964276918397a893a8729692a19781a2514251a941324021309183 box17503_15_gram801_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x943242a1a25193213240213032109276215442939243725142513240213093a8927642764251a9413240213072964276918397a893a87296 box17503_15_gram801_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x943242a1a25193213240213032109276215442939243725142513240213093a8927642764251a941 box17503_15_gram801_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x943242a1a251932132402130321092762154429392437251 box17503_15_gram801_run40_eq (box17503_15_gram801_run48_eq))))))

def box17503_15_gram801 : Tree 11 := .close 52 0x943242a1a25193213240213032109276215442939243725142513240213093a8927642764251a9413240213072964276918397a893a8729692a19781a2514251a94132402130918375a154a143814251324093a851a843989184325484a174a154a140a1a371a941
private theorem box17503_15_gram801_checked : box17503_15_gram801.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram799_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram801_run (by decide +kernel)

def box17503_15_gram799 : Tree 11 := .split 23 0x918393a8a94191839381438142512150723053a850a8918354a19381a371703171a851a89184918384a1a0818031 1 10 (84448490776068) box17503_15_gram800 box17503_15_gram801
private theorem box17503_15_gram799_checked : box17503_15_gram799.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram797_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram799_run box17503_15_gram799_left_eq box17503_15_gram799_right_eq box17503_15_gram800_checked box17503_15_gram801_checked

def box17503_15_gram797 : Tree 11 := .split 10 0x904174a8a387a087708387a1918487a384a1a381 1 8 (189161105121101) box17503_15_gram798 box17503_15_gram799
private theorem box17503_15_gram797_checked : box17503_15_gram797.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram789_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram797_run box17503_15_gram797_left_eq box17503_15_gram797_right_eq box17503_15_gram798_checked box17503_15_gram799_checked

def box17503_15_gram789 : Tree 11 := .split 0 0x0 8 10 (-41473249224938) box17503_15_gram790 box17503_15_gram797
theorem box17503_15_gram789_checked : box17503_15_gram789.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram788_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram789_run box17503_15_gram789_left_eq box17503_15_gram789_right_eq box17503_15_gram790_checked box17503_15_gram797_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

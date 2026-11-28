module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box08.Bounds

/-! # Gram checks for row 27136 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram29_left.bind (run row27136Orientation.signs 4 0xb0a37194a094a974))).map Grid.toRows)
private def box27136_8_gram30_run0 : Option (Grid 12) := box27136_8_gram30_run0Rows.map Grid.ofRows
private theorem box27136_8_gram30_run0_eq : (box27136_8_gram29_left.bind (run row27136Orientation.signs 4 0xb0a37194a094a974)) = box27136_8_gram30_run0 := by decide +kernel

private theorem box27136_8_gram30_run : box27136_8_gram29_left.bind (run row27136Orientation.signs 4 0xb0a37194a094a974) = box27136_8_gram30_run0 :=
  box27136_8_gram30_run0_eq

private def box27136_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram30_run0 0 0 3 7 (139403343787288) false).map Grid.toRows)
private def box27136_8_gram30_left : Option (Grid 12) := box27136_8_gram30_leftRows.map Grid.ofRows
private theorem box27136_8_gram30_left_eq : splitChild? row27136Orientation.signs box27136_8_gram30_run0 0 0 3 7 (139403343787288) false = box27136_8_gram30_left := by decide +kernel

private def box27136_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram30_run0 0 0 3 7 (139403343787288) true).map Grid.toRows)
private def box27136_8_gram30_right : Option (Grid 12) := box27136_8_gram30_rightRows.map Grid.ofRows
private theorem box27136_8_gram30_right_eq : splitChild? row27136Orientation.signs box27136_8_gram30_run0 0 0 3 7 (139403343787288) true = box27136_8_gram30_right := by decide +kernel

private theorem box27136_8_gram31_run : box27136_8_gram30_left.bind (run row27136Orientation.signs 0 0x0) = box27136_8_gram30_left :=
  run_from_zero row27136Orientation.signs 0 box27136_8_gram30_left

private def box27136_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram30_left 0 0 4 7 (-56230444175050) false).map Grid.toRows)
private def box27136_8_gram31_left : Option (Grid 12) := box27136_8_gram31_leftRows.map Grid.ofRows
private theorem box27136_8_gram31_left_eq : splitChild? row27136Orientation.signs box27136_8_gram30_left 0 0 4 7 (-56230444175050) false = box27136_8_gram31_left := by decide +kernel

private def box27136_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram30_left 0 0 4 7 (-56230444175050) true).map Grid.toRows)
private def box27136_8_gram31_right : Option (Grid 12) := box27136_8_gram31_rightRows.map Grid.ofRows
private theorem box27136_8_gram31_right_eq : splitChild? row27136Orientation.signs box27136_8_gram30_left 0 0 4 7 (-56230444175050) true = box27136_8_gram31_right := by decide +kernel

private def box27136_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram31_left.bind (run row27136Orientation.signs 10 0xa0416394a174b9a3649771a4a1947194a9749374))).map Grid.toRows)
private def box27136_8_gram32_run0 : Option (Grid 12) := box27136_8_gram32_run0Rows.map Grid.ofRows
private theorem box27136_8_gram32_run0_eq : (box27136_8_gram31_left.bind (run row27136Orientation.signs 10 0xa0416394a174b9a3649771a4a1947194a9749374)) = box27136_8_gram32_run0 := by decide +kernel

private theorem box27136_8_gram32_run : box27136_8_gram31_left.bind (run row27136Orientation.signs 10 0xa0416394a174b9a3649771a4a1947194a9749374) = box27136_8_gram32_run0 :=
  box27136_8_gram32_run0_eq

private def box27136_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram32_run0 0 0 3 7 (128118433368351) false).map Grid.toRows)
private def box27136_8_gram32_left : Option (Grid 12) := box27136_8_gram32_leftRows.map Grid.ofRows
private theorem box27136_8_gram32_left_eq : splitChild? row27136Orientation.signs box27136_8_gram32_run0 0 0 3 7 (128118433368351) false = box27136_8_gram32_left := by decide +kernel

private def box27136_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram32_run0 0 0 3 7 (128118433368351) true).map Grid.toRows)
private def box27136_8_gram32_right : Option (Grid 12) := box27136_8_gram32_rightRows.map Grid.ofRows
private theorem box27136_8_gram32_right_eq : splitChild? row27136Orientation.signs box27136_8_gram32_run0 0 0 3 7 (128118433368351) true = box27136_8_gram32_right := by decide +kernel

private def box27136_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram32_left.bind (run row27136Orientation.signs 22 0xb2a9a297b2969276a9747692b981978192818271ba5121808270b198b1a570a4a174a0748173807371437043))).map Grid.toRows)
private def box27136_8_gram33_run0 : Option (Grid 12) := box27136_8_gram33_run0Rows.map Grid.ofRows
private theorem box27136_8_gram33_run0_eq : (box27136_8_gram32_left.bind (run row27136Orientation.signs 22 0xb2a9a297b2969276a9747692b981978192818271ba5121808270b198b1a570a4a174a0748173807371437043)) = box27136_8_gram33_run0 := by decide +kernel

private theorem box27136_8_gram33_run : box27136_8_gram32_left.bind (run row27136Orientation.signs 22 0xb2a9a297b2969276a9747692b981978192818271ba5121808270b198b1a570a4a174a0748173807371437043) = box27136_8_gram33_run0 :=
  box27136_8_gram33_run0_eq

def box27136_8_gram33 : Tree 12 := .close 22 0xb2a9a297b2969276a9747692b981978192818271ba5121808270b198b1a570a4a174a0748173807371437043
private theorem box27136_8_gram33_checked : box27136_8_gram33.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box27136_8_gram33_run (by decide +kernel)

private def box27136_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram32_right.bind (run row27136Orientation.signs 7 0x9271218082739043327080737043))).map Grid.toRows)
private def box27136_8_gram34_run0 : Option (Grid 12) := box27136_8_gram34_run0Rows.map Grid.ofRows
private theorem box27136_8_gram34_run0_eq : (box27136_8_gram32_right.bind (run row27136Orientation.signs 7 0x9271218082739043327080737043)) = box27136_8_gram34_run0 := by decide +kernel

private theorem box27136_8_gram34_run : box27136_8_gram32_right.bind (run row27136Orientation.signs 7 0x9271218082739043327080737043) = box27136_8_gram34_run0 :=
  box27136_8_gram34_run0_eq

private def box27136_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram34_run0 0 0 4 7 (-61897012471210) false).map Grid.toRows)
private def box27136_8_gram34_left : Option (Grid 12) := box27136_8_gram34_leftRows.map Grid.ofRows
private theorem box27136_8_gram34_left_eq : splitChild? row27136Orientation.signs box27136_8_gram34_run0 0 0 4 7 (-61897012471210) false = box27136_8_gram34_left := by decide +kernel

private def box27136_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram34_run0 0 0 4 7 (-61897012471210) true).map Grid.toRows)
private def box27136_8_gram34_right : Option (Grid 12) := box27136_8_gram34_rightRows.map Grid.ofRows
private theorem box27136_8_gram34_right_eq : splitChild? row27136Orientation.signs box27136_8_gram34_run0 0 0 4 7 (-61897012471210) true = box27136_8_gram34_right := by decide +kernel

private def box27136_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram34_left.bind (run row27136Orientation.signs 32 0x42a7a274a2b342313240214032ba42a7b296a274a2b342312190324092a742a7b2969276a274a2b3324092a742a7b296a274a2b3769242312190324092a742a7b2969276a274a2b376924231219092a742a7b2969276a2743274a2b376924231219092a742a7b2969276a2743274a2b376924231219092a742a7b296a2743274a2b392714231219042a7b2969276a274a2b3b9a3769292714231219042a7b2969276a974a2b3b9a37692978192712190b2969276a9749174b9a3904376929781927121903270714071a4a97493749174907471437043))).map Grid.toRows)
private def box27136_8_gram35_run0 : Option (Grid 12) := box27136_8_gram35_run0Rows.map Grid.ofRows
private theorem box27136_8_gram35_run0_eq : (box27136_8_gram34_left.bind (run row27136Orientation.signs 32 0x42a7a274a2b342313240214032ba42a7b296a274a2b342312190324092a742a7b2969276a274a2b3324092a742a7b296a274a2b3769242312190324092a742a7b2969276a274a2b376924231219092a742a7b2969276a2743274a2b376924231219092a742a7b2969276a2743274a2b376924231219092a742a7b296a2743274a2b392714231219042a7b2969276a274a2b3b9a3769292714231219042a7b2969276a974a2b3b9a37692978192712190b2969276a9749174b9a3904376929781927121903270714071a4a97493749174907471437043)) = box27136_8_gram35_run0 := by decide +kernel

private def box27136_8_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram35_run0.bind (run row27136Orientation.signs 32 0x42a7a274a2b342313240214032ba42a7b296a274a2b342312190324092a742a7b2969276a274a2b3324092a742a7b296a274a2b3769242312190324092a742a7b2969276a274a2b376924231219092a742a7b2969276a2743274a2b376924231219092a742a7b2969276a2743274a2b376924231219092a742a7b296a2743274a2b392714231219042a7b2969276a274a2b3b9a37692))).map Grid.toRows)
private def box27136_8_gram35_run32 : Option (Grid 12) := box27136_8_gram35_run32Rows.map Grid.ofRows
private theorem box27136_8_gram35_run32_eq : (box27136_8_gram35_run0.bind (run row27136Orientation.signs 32 0x42a7a274a2b342313240214032ba42a7b296a274a2b342312190324092a742a7b2969276a274a2b3324092a742a7b296a274a2b3769242312190324092a742a7b2969276a274a2b376924231219092a742a7b2969276a2743274a2b376924231219092a742a7b2969276a2743274a2b376924231219092a742a7b296a2743274a2b392714231219042a7b2969276a274a2b3b9a37692)) = box27136_8_gram35_run32 := by decide +kernel

private def box27136_8_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram35_run32.bind (run row27136Orientation.signs 32 0x42a7a274a2b342313240214032ba42a7b296a274a2b342312190324092a742a7b2969276a274a2b3324092a742a7b296a274a2b3769242312190324092a742a7b2969276a274a2b376924231219092a742a7b2969276))).map Grid.toRows)
private def box27136_8_gram35_run64 : Option (Grid 12) := box27136_8_gram35_run64Rows.map Grid.ofRows
private theorem box27136_8_gram35_run64_eq : (box27136_8_gram35_run32.bind (run row27136Orientation.signs 32 0x42a7a274a2b342313240214032ba42a7b296a274a2b342312190324092a742a7b2969276a274a2b3324092a742a7b296a274a2b3769242312190324092a742a7b2969276a274a2b376924231219092a742a7b2969276)) = box27136_8_gram35_run64 := by decide +kernel

private def box27136_8_gram35_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram35_run64.bind (run row27136Orientation.signs 11 0x42a7a274a2b342313240214032ba42a7b296a274a2b3))).map Grid.toRows)
private def box27136_8_gram35_run96 : Option (Grid 12) := box27136_8_gram35_run96Rows.map Grid.ofRows
private theorem box27136_8_gram35_run96_eq : (box27136_8_gram35_run64.bind (run row27136Orientation.signs 11 0x42a7a274a2b342313240214032ba42a7b296a274a2b3)) = box27136_8_gram35_run96 := by decide +kernel

private theorem box27136_8_gram35_run : box27136_8_gram34_left.bind (run row27136Orientation.signs 107 0x42a7a274a2b342313240214032ba42a7b296a274a2b342312190324092a742a7b2969276a274a2b3324092a742a7b296a274a2b3769242312190324092a742a7b2969276a274a2b376924231219092a742a7b2969276a2743274a2b376924231219092a742a7b2969276a2743274a2b376924231219092a742a7b296a2743274a2b392714231219042a7b2969276a274a2b3b9a3769292714231219042a7b2969276a974a2b3b9a37692978192712190b2969276a9749174b9a3904376929781927121903270714071a4a97493749174907471437043) = box27136_8_gram35_run96 :=
  run_from_eq row27136Orientation.signs 32 75 0x42a7a274a2b342313240214032ba42a7b296a274a2b342312190324092a742a7b2969276a274a2b3324092a742a7b296a274a2b3769242312190324092a742a7b2969276a274a2b376924231219092a742a7b2969276a2743274a2b376924231219092a742a7b2969276a2743274a2b376924231219092a742a7b296a2743274a2b392714231219042a7b2969276a274a2b3b9a3769292714231219042a7b2969276a974a2b3b9a37692978192712190b2969276a9749174b9a3904376929781927121903270714071a4a97493749174907471437043 box27136_8_gram35_run0_eq (run_from_eq row27136Orientation.signs 32 43 0x42a7a274a2b342313240214032ba42a7b296a274a2b342312190324092a742a7b2969276a274a2b3324092a742a7b296a274a2b3769242312190324092a742a7b2969276a274a2b376924231219092a742a7b2969276a2743274a2b376924231219092a742a7b2969276a2743274a2b376924231219092a742a7b296a2743274a2b392714231219042a7b2969276a274a2b3b9a37692 box27136_8_gram35_run32_eq (run_from_eq row27136Orientation.signs 32 11 0x42a7a274a2b342313240214032ba42a7b296a274a2b342312190324092a742a7b2969276a274a2b3324092a742a7b296a274a2b3769242312190324092a742a7b2969276a274a2b376924231219092a742a7b2969276 box27136_8_gram35_run64_eq (box27136_8_gram35_run96_eq)))

private def box27136_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram35_run96 0 0 3 7 (133760888577819) false).map Grid.toRows)
private def box27136_8_gram35_left : Option (Grid 12) := box27136_8_gram35_leftRows.map Grid.ofRows
private theorem box27136_8_gram35_left_eq : splitChild? row27136Orientation.signs box27136_8_gram35_run96 0 0 3 7 (133760888577819) false = box27136_8_gram35_left := by decide +kernel

private def box27136_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram35_run96 0 0 3 7 (133760888577819) true).map Grid.toRows)
private def box27136_8_gram35_right : Option (Grid 12) := box27136_8_gram35_rightRows.map Grid.ofRows
private theorem box27136_8_gram35_right_eq : splitChild? row27136Orientation.signs box27136_8_gram35_run96 0 0 3 7 (133760888577819) true = box27136_8_gram35_right := by decide +kernel

private def box27136_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram35_left.bind (run row27136Orientation.signs 1 0x4120))).map Grid.toRows)
private def box27136_8_gram36_run0 : Option (Grid 12) := box27136_8_gram36_run0Rows.map Grid.ofRows
private theorem box27136_8_gram36_run0_eq : (box27136_8_gram35_left.bind (run row27136Orientation.signs 1 0x4120)) = box27136_8_gram36_run0 := by decide +kernel

private theorem box27136_8_gram36_run : box27136_8_gram35_left.bind (run row27136Orientation.signs 1 0x4120) = box27136_8_gram36_run0 :=
  box27136_8_gram36_run0_eq

def box27136_8_gram36 : Tree 12 := .close 1 0x4120
private theorem box27136_8_gram36_checked : box27136_8_gram36.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram35_left = true :=
  Tree.checkToFrom_close_eq box27136_8_gram36_run (by decide +kernel)

private def box27136_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram35_right.bind (run row27136Orientation.signs 1 0x4120))).map Grid.toRows)
private def box27136_8_gram37_run0 : Option (Grid 12) := box27136_8_gram37_run0Rows.map Grid.ofRows
private theorem box27136_8_gram37_run0_eq : (box27136_8_gram35_right.bind (run row27136Orientation.signs 1 0x4120)) = box27136_8_gram37_run0 := by decide +kernel

private theorem box27136_8_gram37_run : box27136_8_gram35_right.bind (run row27136Orientation.signs 1 0x4120) = box27136_8_gram37_run0 :=
  box27136_8_gram37_run0_eq

def box27136_8_gram37 : Tree 12 := .close 1 0x4120
private theorem box27136_8_gram37_checked : box27136_8_gram37.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box27136_8_gram37_run (by decide +kernel)

def box27136_8_gram35 : Tree 12 := .split 107 0x42a7a274a2b342313240214032ba42a7b296a274a2b342312190324092a742a7b2969276a274a2b3324092a742a7b296a274a2b3769242312190324092a742a7b2969276a274a2b376924231219092a742a7b2969276a2743274a2b376924231219092a742a7b2969276a2743274a2b376924231219092a742a7b296a2743274a2b392714231219042a7b2969276a274a2b3b9a3769292714231219042a7b2969276a974a2b3b9a37692978192712190b2969276a9749174b9a3904376929781927121903270714071a4a97493749174907471437043 3 7 (133760888577819) box27136_8_gram36 box27136_8_gram37
private theorem box27136_8_gram35_checked : box27136_8_gram35.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram34_left = true :=
  Tree.checkToFrom_split_eq box27136_8_gram35_run box27136_8_gram35_left_eq box27136_8_gram35_right_eq box27136_8_gram36_checked box27136_8_gram37_checked

private def box27136_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram34_right.bind (run row27136Orientation.signs 3 0xb296927171a4))).map Grid.toRows)
private def box27136_8_gram38_run0 : Option (Grid 12) := box27136_8_gram38_run0Rows.map Grid.ofRows
private theorem box27136_8_gram38_run0_eq : (box27136_8_gram34_right.bind (run row27136Orientation.signs 3 0xb296927171a4)) = box27136_8_gram38_run0 := by decide +kernel

private theorem box27136_8_gram38_run : box27136_8_gram34_right.bind (run row27136Orientation.signs 3 0xb296927171a4) = box27136_8_gram38_run0 :=
  box27136_8_gram38_run0_eq

private def box27136_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram38_run0 0 0 3 7 (133760888577819) false).map Grid.toRows)
private def box27136_8_gram38_left : Option (Grid 12) := box27136_8_gram38_leftRows.map Grid.ofRows
private theorem box27136_8_gram38_left_eq : splitChild? row27136Orientation.signs box27136_8_gram38_run0 0 0 3 7 (133760888577819) false = box27136_8_gram38_left := by decide +kernel

private def box27136_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram38_run0 0 0 3 7 (133760888577819) true).map Grid.toRows)
private def box27136_8_gram38_right : Option (Grid 12) := box27136_8_gram38_rightRows.map Grid.ofRows
private theorem box27136_8_gram38_right_eq : splitChild? row27136Orientation.signs box27136_8_gram38_run0 0 0 3 7 (133760888577819) true = box27136_8_gram38_right := by decide +kernel

private def box27136_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram38_left.bind (run row27136Orientation.signs 24 0xb1a5ba74b4a3b781b471ba51b721b7a021808270a340b0a9b498b398b198b1a59374a1749174a0748173807371437043))).map Grid.toRows)
private def box27136_8_gram39_run0 : Option (Grid 12) := box27136_8_gram39_run0Rows.map Grid.ofRows
private theorem box27136_8_gram39_run0_eq : (box27136_8_gram38_left.bind (run row27136Orientation.signs 24 0xb1a5ba74b4a3b781b471ba51b721b7a021808270a340b0a9b498b398b198b1a59374a1749174a0748173807371437043)) = box27136_8_gram39_run0 := by decide +kernel

private theorem box27136_8_gram39_run : box27136_8_gram38_left.bind (run row27136Orientation.signs 24 0xb1a5ba74b4a3b781b471ba51b721b7a021808270a340b0a9b498b398b198b1a59374a1749174a0748173807371437043) = box27136_8_gram39_run0 :=
  box27136_8_gram39_run0_eq

def box27136_8_gram39 : Tree 12 := .close 24 0xb1a5ba74b4a3b781b471ba51b721b7a021808270a340b0a9b498b398b198b1a59374a1749174a0748173807371437043
private theorem box27136_8_gram39_checked : box27136_8_gram39.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram38_left = true :=
  Tree.checkToFrom_close_eq box27136_8_gram39_run (by decide +kernel)

private def box27136_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram38_right.bind (run row27136Orientation.signs 32 0xa29792a6a296a974a274a6b397814231632032ba63a960a942a7a697a297b2969276a974b9a3ba53814371437692607297819281827121803270a34071408430813093749174a074907484738273807371437043))).map Grid.toRows)
private def box27136_8_gram40_run0 : Option (Grid 12) := box27136_8_gram40_run0Rows.map Grid.ofRows
private theorem box27136_8_gram40_run0_eq : (box27136_8_gram38_right.bind (run row27136Orientation.signs 32 0xa29792a6a296a974a274a6b397814231632032ba63a960a942a7a697a297b2969276a974b9a3ba53814371437692607297819281827121803270a34071408430813093749174a074907484738273807371437043)) = box27136_8_gram40_run0 := by decide +kernel

private def box27136_8_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram40_run0.bind (run row27136Orientation.signs 10 0xa29792a6a296a974a274a6b397814231632032ba))).map Grid.toRows)
private def box27136_8_gram40_run32 : Option (Grid 12) := box27136_8_gram40_run32Rows.map Grid.ofRows
private theorem box27136_8_gram40_run32_eq : (box27136_8_gram40_run0.bind (run row27136Orientation.signs 10 0xa29792a6a296a974a274a6b397814231632032ba)) = box27136_8_gram40_run32 := by decide +kernel

private theorem box27136_8_gram40_run : box27136_8_gram38_right.bind (run row27136Orientation.signs 42 0xa29792a6a296a974a274a6b397814231632032ba63a960a942a7a697a297b2969276a974b9a3ba53814371437692607297819281827121803270a34071408430813093749174a074907484738273807371437043) = box27136_8_gram40_run32 :=
  run_from_eq row27136Orientation.signs 32 10 0xa29792a6a296a974a274a6b397814231632032ba63a960a942a7a697a297b2969276a974b9a3ba53814371437692607297819281827121803270a34071408430813093749174a074907484738273807371437043 box27136_8_gram40_run0_eq (box27136_8_gram40_run32_eq)

def box27136_8_gram40 : Tree 12 := .close 42 0xa29792a6a296a974a274a6b397814231632032ba63a960a942a7a697a297b2969276a974b9a3ba53814371437692607297819281827121803270a34071408430813093749174a074907484738273807371437043
private theorem box27136_8_gram40_checked : box27136_8_gram40.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram38_right = true :=
  Tree.checkToFrom_close_eq box27136_8_gram40_run (by decide +kernel)

def box27136_8_gram38 : Tree 12 := .split 3 0xb296927171a4 3 7 (133760888577819) box27136_8_gram39 box27136_8_gram40
private theorem box27136_8_gram38_checked : box27136_8_gram38.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram34_right = true :=
  Tree.checkToFrom_split_eq box27136_8_gram38_run box27136_8_gram38_left_eq box27136_8_gram38_right_eq box27136_8_gram39_checked box27136_8_gram40_checked

def box27136_8_gram34 : Tree 12 := .split 7 0x9271218082739043327080737043 4 7 (-61897012471210) box27136_8_gram35 box27136_8_gram38
private theorem box27136_8_gram34_checked : box27136_8_gram34.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram32_right = true :=
  Tree.checkToFrom_split_eq box27136_8_gram34_run box27136_8_gram34_left_eq box27136_8_gram34_right_eq box27136_8_gram35_checked box27136_8_gram38_checked

def box27136_8_gram32 : Tree 12 := .split 10 0xa0416394a174b9a3649771a4a1947194a9749374 3 7 (128118433368351) box27136_8_gram33 box27136_8_gram34
private theorem box27136_8_gram32_checked : box27136_8_gram32.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram31_left = true :=
  Tree.checkToFrom_split_eq box27136_8_gram32_run box27136_8_gram32_left_eq box27136_8_gram32_right_eq box27136_8_gram33_checked box27136_8_gram34_checked

private def box27136_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram31_right.bind (run row27136Orientation.signs 5 0xb9a371a4a194a9749374))).map Grid.toRows)
private def box27136_8_gram41_run0 : Option (Grid 12) := box27136_8_gram41_run0Rows.map Grid.ofRows
private theorem box27136_8_gram41_run0_eq : (box27136_8_gram31_right.bind (run row27136Orientation.signs 5 0xb9a371a4a194a9749374)) = box27136_8_gram41_run0 := by decide +kernel

private theorem box27136_8_gram41_run : box27136_8_gram31_right.bind (run row27136Orientation.signs 5 0xb9a371a4a194a9749374) = box27136_8_gram41_run0 :=
  box27136_8_gram41_run0_eq

private def box27136_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram41_run0 0 0 3 7 (128118433368351) false).map Grid.toRows)
private def box27136_8_gram41_left : Option (Grid 12) := box27136_8_gram41_leftRows.map Grid.ofRows
private theorem box27136_8_gram41_left_eq : splitChild? row27136Orientation.signs box27136_8_gram41_run0 0 0 3 7 (128118433368351) false = box27136_8_gram41_left := by decide +kernel

private def box27136_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram41_run0 0 0 3 7 (128118433368351) true).map Grid.toRows)
private def box27136_8_gram41_right : Option (Grid 12) := box27136_8_gram41_rightRows.map Grid.ofRows
private theorem box27136_8_gram41_right_eq : splitChild? row27136Orientation.signs box27136_8_gram41_run0 0 0 3 7 (128118433368351) true = box27136_8_gram41_right := by decide +kernel

private def box27136_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram41_left.bind (run row27136Orientation.signs 8 0x41a7a1b5a174b198a197917481737143))).map Grid.toRows)
private def box27136_8_gram42_run0 : Option (Grid 12) := box27136_8_gram42_run0Rows.map Grid.ofRows
private theorem box27136_8_gram42_run0_eq : (box27136_8_gram41_left.bind (run row27136Orientation.signs 8 0x41a7a1b5a174b198a197917481737143)) = box27136_8_gram42_run0 := by decide +kernel

private theorem box27136_8_gram42_run : box27136_8_gram41_left.bind (run row27136Orientation.signs 8 0x41a7a1b5a174b198a197917481737143) = box27136_8_gram42_run0 :=
  box27136_8_gram42_run0_eq

def box27136_8_gram42 : Tree 12 := .close 8 0x41a7a1b5a174b198a197917481737143
private theorem box27136_8_gram42_checked : box27136_8_gram42.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram41_left = true :=
  Tree.checkToFrom_close_eq box27136_8_gram42_run (by decide +kernel)

private def box27136_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram41_right.bind (run row27136Orientation.signs 32 0x42ba42a7a297b2969276a974a2b3b9a3ba53769297819281827121803210b398b29693749174814380439781928182712180b498847381437143804382712180714084308473827380737043))).map Grid.toRows)
private def box27136_8_gram43_run0 : Option (Grid 12) := box27136_8_gram43_run0Rows.map Grid.ofRows
private theorem box27136_8_gram43_run0_eq : (box27136_8_gram41_right.bind (run row27136Orientation.signs 32 0x42ba42a7a297b2969276a974a2b3b9a3ba53769297819281827121803210b398b29693749174814380439781928182712180b498847381437143804382712180714084308473827380737043)) = box27136_8_gram43_run0 := by decide +kernel

private def box27136_8_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram43_run0.bind (run row27136Orientation.signs 6 0x42ba42a7a297b2969276a974))).map Grid.toRows)
private def box27136_8_gram43_run32 : Option (Grid 12) := box27136_8_gram43_run32Rows.map Grid.ofRows
private theorem box27136_8_gram43_run32_eq : (box27136_8_gram43_run0.bind (run row27136Orientation.signs 6 0x42ba42a7a297b2969276a974)) = box27136_8_gram43_run32 := by decide +kernel

private theorem box27136_8_gram43_run : box27136_8_gram41_right.bind (run row27136Orientation.signs 38 0x42ba42a7a297b2969276a974a2b3b9a3ba53769297819281827121803210b398b29693749174814380439781928182712180b498847381437143804382712180714084308473827380737043) = box27136_8_gram43_run32 :=
  run_from_eq row27136Orientation.signs 32 6 0x42ba42a7a297b2969276a974a2b3b9a3ba53769297819281827121803210b398b29693749174814380439781928182712180b498847381437143804382712180714084308473827380737043 box27136_8_gram43_run0_eq (box27136_8_gram43_run32_eq)

def box27136_8_gram43 : Tree 12 := .close 38 0x42ba42a7a297b2969276a974a2b3b9a3ba53769297819281827121803210b398b29693749174814380439781928182712180b498847381437143804382712180714084308473827380737043
private theorem box27136_8_gram43_checked : box27136_8_gram43.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram41_right = true :=
  Tree.checkToFrom_close_eq box27136_8_gram43_run (by decide +kernel)

def box27136_8_gram41 : Tree 12 := .split 5 0xb9a371a4a194a9749374 3 7 (128118433368351) box27136_8_gram42 box27136_8_gram43
private theorem box27136_8_gram41_checked : box27136_8_gram41.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram31_right = true :=
  Tree.checkToFrom_split_eq box27136_8_gram41_run box27136_8_gram41_left_eq box27136_8_gram41_right_eq box27136_8_gram42_checked box27136_8_gram43_checked

def box27136_8_gram31 : Tree 12 := .split 0 0x0 4 7 (-56230444175050) box27136_8_gram32 box27136_8_gram41
private theorem box27136_8_gram31_checked : box27136_8_gram31.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram30_left = true :=
  Tree.checkToFrom_split_eq box27136_8_gram31_run box27136_8_gram31_left_eq box27136_8_gram31_right_eq box27136_8_gram32_checked box27136_8_gram41_checked

private def box27136_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram30_right.bind (run row27136Orientation.signs 3 0x607280737043))).map Grid.toRows)
private def box27136_8_gram44_run0 : Option (Grid 12) := box27136_8_gram44_run0Rows.map Grid.ofRows
private theorem box27136_8_gram44_run0_eq : (box27136_8_gram30_right.bind (run row27136Orientation.signs 3 0x607280737043)) = box27136_8_gram44_run0 := by decide +kernel

private theorem box27136_8_gram44_run : box27136_8_gram30_right.bind (run row27136Orientation.signs 3 0x607280737043) = box27136_8_gram44_run0 :=
  box27136_8_gram44_run0_eq

private def box27136_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram44_run0 0 0 4 7 (-56230444175050) false).map Grid.toRows)
private def box27136_8_gram44_left : Option (Grid 12) := box27136_8_gram44_leftRows.map Grid.ofRows
private theorem box27136_8_gram44_left_eq : splitChild? row27136Orientation.signs box27136_8_gram44_run0 0 0 4 7 (-56230444175050) false = box27136_8_gram44_left := by decide +kernel

private def box27136_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram44_run0 0 0 4 7 (-56230444175050) true).map Grid.toRows)
private def box27136_8_gram44_right : Option (Grid 12) := box27136_8_gram44_rightRows.map Grid.ofRows
private theorem box27136_8_gram44_right_eq : splitChild? row27136Orientation.signs box27136_8_gram44_run0 0 0 4 7 (-56230444175050) true = box27136_8_gram44_right := by decide +kernel

private def box27136_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram44_left.bind (run row27136Orientation.signs 32 0x706276a960a9a697a6b37692906292712190637063a960a9a69792766394a974a074ba5376926072978192712190218071406497a094a974a37493749074827371437043))).map Grid.toRows)
private def box27136_8_gram45_run0 : Option (Grid 12) := box27136_8_gram45_run0Rows.map Grid.ofRows
private theorem box27136_8_gram45_run0_eq : (box27136_8_gram44_left.bind (run row27136Orientation.signs 32 0x706276a960a9a697a6b37692906292712190637063a960a9a69792766394a974a074ba5376926072978192712190218071406497a094a974a37493749074827371437043)) = box27136_8_gram45_run0 := by decide +kernel

private def box27136_8_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram45_run0.bind (run row27136Orientation.signs 2 0x706276a9))).map Grid.toRows)
private def box27136_8_gram45_run32 : Option (Grid 12) := box27136_8_gram45_run32Rows.map Grid.ofRows
private theorem box27136_8_gram45_run32_eq : (box27136_8_gram45_run0.bind (run row27136Orientation.signs 2 0x706276a9)) = box27136_8_gram45_run32 := by decide +kernel

private theorem box27136_8_gram45_run : box27136_8_gram44_left.bind (run row27136Orientation.signs 34 0x706276a960a9a697a6b37692906292712190637063a960a9a69792766394a974a074ba5376926072978192712190218071406497a094a974a37493749074827371437043) = box27136_8_gram45_run32 :=
  run_from_eq row27136Orientation.signs 32 2 0x706276a960a9a697a6b37692906292712190637063a960a9a69792766394a974a074ba5376926072978192712190218071406497a094a974a37493749074827371437043 box27136_8_gram45_run0_eq (box27136_8_gram45_run32_eq)

def box27136_8_gram45 : Tree 12 := .close 34 0x706276a960a9a697a6b37692906292712190637063a960a9a69792766394a974a074ba5376926072978192712190218071406497a094a974a37493749074827371437043
private theorem box27136_8_gram45_checked : box27136_8_gram45.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram44_left = true :=
  Tree.checkToFrom_close_eq box27136_8_gram45_run (by decide +kernel)

private def box27136_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram44_right.bind (run row27136Orientation.signs 4 0xb9a3a97493747140))).map Grid.toRows)
private def box27136_8_gram46_run0 : Option (Grid 12) := box27136_8_gram46_run0Rows.map Grid.ofRows
private theorem box27136_8_gram46_run0_eq : (box27136_8_gram44_right.bind (run row27136Orientation.signs 4 0xb9a3a97493747140)) = box27136_8_gram46_run0 := by decide +kernel

private theorem box27136_8_gram46_run : box27136_8_gram44_right.bind (run row27136Orientation.signs 4 0xb9a3a97493747140) = box27136_8_gram46_run0 :=
  box27136_8_gram46_run0_eq

private def box27136_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram46_run0 0 0 3 7 (150688254206224) false).map Grid.toRows)
private def box27136_8_gram46_left : Option (Grid 12) := box27136_8_gram46_leftRows.map Grid.ofRows
private theorem box27136_8_gram46_left_eq : splitChild? row27136Orientation.signs box27136_8_gram46_run0 0 0 3 7 (150688254206224) false = box27136_8_gram46_left := by decide +kernel

private def box27136_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram46_run0 0 0 3 7 (150688254206224) true).map Grid.toRows)
private def box27136_8_gram46_right : Option (Grid 12) := box27136_8_gram46_rightRows.map Grid.ofRows
private theorem box27136_8_gram46_right_eq : splitChild? row27136Orientation.signs box27136_8_gram46_run0 0 0 3 7 (150688254206224) true = box27136_8_gram46_right := by decide +kernel

private def box27136_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram46_left.bind (run row27136Orientation.signs 13 0xa672a2b321803210b29680439271827121808473827380737143))).map Grid.toRows)
private def box27136_8_gram47_run0 : Option (Grid 12) := box27136_8_gram47_run0Rows.map Grid.ofRows
private theorem box27136_8_gram47_run0_eq : (box27136_8_gram46_left.bind (run row27136Orientation.signs 13 0xa672a2b321803210b29680439271827121808473827380737143)) = box27136_8_gram47_run0 := by decide +kernel

private theorem box27136_8_gram47_run : box27136_8_gram46_left.bind (run row27136Orientation.signs 13 0xa672a2b321803210b29680439271827121808473827380737143) = box27136_8_gram47_run0 :=
  box27136_8_gram47_run0_eq

private def box27136_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram47_run0 0 0 4 7 (-50563875878891) false).map Grid.toRows)
private def box27136_8_gram47_left : Option (Grid 12) := box27136_8_gram47_leftRows.map Grid.ofRows
private theorem box27136_8_gram47_left_eq : splitChild? row27136Orientation.signs box27136_8_gram47_run0 0 0 4 7 (-50563875878891) false = box27136_8_gram47_left := by decide +kernel

private def box27136_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram47_run0 0 0 4 7 (-50563875878891) true).map Grid.toRows)
private def box27136_8_gram47_right : Option (Grid 12) := box27136_8_gram47_rightRows.map Grid.ofRows
private theorem box27136_8_gram47_right_eq : splitChild? row27136Orientation.signs box27136_8_gram47_run0 0 0 4 7 (-50563875878891) true = box27136_8_gram47_right := by decide +kernel

private def box27136_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram47_left.bind (run row27136Orientation.signs 32 0x706276a960a9a69776206094a6b3906264a063a0a69063a9a6976497a6b360b27692906263a9b2969276639460b27692927121806370b0a960a9a6976497b2969276a974a074b9a38043769263726072978192717140a094a974a374937491749074847371437043))).map Grid.toRows)
private def box27136_8_gram48_run0 : Option (Grid 12) := box27136_8_gram48_run0Rows.map Grid.ofRows
private theorem box27136_8_gram48_run0_eq : (box27136_8_gram47_left.bind (run row27136Orientation.signs 32 0x706276a960a9a69776206094a6b3906264a063a0a69063a9a6976497a6b360b27692906263a9b2969276639460b27692927121806370b0a960a9a6976497b2969276a974a074b9a38043769263726072978192717140a094a974a374937491749074847371437043)) = box27136_8_gram48_run0 := by decide +kernel

private def box27136_8_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram48_run0.bind (run row27136Orientation.signs 20 0x706276a960a9a69776206094a6b3906264a063a0a69063a9a6976497a6b360b27692906263a9b296))).map Grid.toRows)
private def box27136_8_gram48_run32 : Option (Grid 12) := box27136_8_gram48_run32Rows.map Grid.ofRows
private theorem box27136_8_gram48_run32_eq : (box27136_8_gram48_run0.bind (run row27136Orientation.signs 20 0x706276a960a9a69776206094a6b3906264a063a0a69063a9a6976497a6b360b27692906263a9b296)) = box27136_8_gram48_run32 := by decide +kernel

private theorem box27136_8_gram48_run : box27136_8_gram47_left.bind (run row27136Orientation.signs 52 0x706276a960a9a69776206094a6b3906264a063a0a69063a9a6976497a6b360b27692906263a9b2969276639460b27692927121806370b0a960a9a6976497b2969276a974a074b9a38043769263726072978192717140a094a974a374937491749074847371437043) = box27136_8_gram48_run32 :=
  run_from_eq row27136Orientation.signs 32 20 0x706276a960a9a69776206094a6b3906264a063a0a69063a9a6976497a6b360b27692906263a9b2969276639460b27692927121806370b0a960a9a6976497b2969276a974a074b9a38043769263726072978192717140a094a974a374937491749074847371437043 box27136_8_gram48_run0_eq (box27136_8_gram48_run32_eq)

def box27136_8_gram48 : Tree 12 := .close 52 0x706276a960a9a69776206094a6b3906264a063a0a69063a9a6976497a6b360b27692906263a9b2969276639460b27692927121806370b0a960a9a6976497b2969276a974a074b9a38043769263726072978192717140a094a974a374937491749074847371437043
private theorem box27136_8_gram48_checked : box27136_8_gram48.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram47_left = true :=
  Tree.checkToFrom_close_eq box27136_8_gram48_run (by decide +kernel)

private def box27136_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram47_right.bind (run row27136Orientation.signs 11 0x92766394a0416497a17476929271a194a97471437140))).map Grid.toRows)
private def box27136_8_gram49_run0 : Option (Grid 12) := box27136_8_gram49_run0Rows.map Grid.ofRows
private theorem box27136_8_gram49_run0_eq : (box27136_8_gram47_right.bind (run row27136Orientation.signs 11 0x92766394a0416497a17476929271a194a97471437140)) = box27136_8_gram49_run0 := by decide +kernel

private theorem box27136_8_gram49_run : box27136_8_gram47_right.bind (run row27136Orientation.signs 11 0x92766394a0416497a17476929271a194a97471437140) = box27136_8_gram49_run0 :=
  box27136_8_gram49_run0_eq

private def box27136_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram49_run0 0 0 3 7 (145045798996756) false).map Grid.toRows)
private def box27136_8_gram49_left : Option (Grid 12) := box27136_8_gram49_leftRows.map Grid.ofRows
private theorem box27136_8_gram49_left_eq : splitChild? row27136Orientation.signs box27136_8_gram49_run0 0 0 3 7 (145045798996756) false = box27136_8_gram49_left := by decide +kernel

private def box27136_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram49_run0 0 0 3 7 (145045798996756) true).map Grid.toRows)
private def box27136_8_gram49_right : Option (Grid 12) := box27136_8_gram49_rightRows.map Grid.ofRows
private theorem box27136_8_gram49_right_eq : splitChild? row27136Orientation.signs box27136_8_gram49_run0 0 0 3 7 (145045798996756) true = box27136_8_gram49_right := by decide +kernel

private def box27136_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram49_left.bind (run row27136Orientation.signs 32 0x60a9a9b8a6979076a974a87490746074a6b38473ba53769263729062978192818471827121808270a840b398639493749174a074607484738173807371437043))).map Grid.toRows)
private def box27136_8_gram50_run0 : Option (Grid 12) := box27136_8_gram50_run0Rows.map Grid.ofRows
private theorem box27136_8_gram50_run0_eq : (box27136_8_gram49_left.bind (run row27136Orientation.signs 32 0x60a9a9b8a6979076a974a87490746074a6b38473ba53769263729062978192818471827121808270a840b398639493749174a074607484738173807371437043)) = box27136_8_gram50_run0 := by decide +kernel

private theorem box27136_8_gram50_run : box27136_8_gram49_left.bind (run row27136Orientation.signs 32 0x60a9a9b8a6979076a974a87490746074a6b38473ba53769263729062978192818471827121808270a840b398639493749174a074607484738173807371437043) = box27136_8_gram50_run0 :=
  box27136_8_gram50_run0_eq

def box27136_8_gram50 : Tree 12 := .close 32 0x60a9a9b8a6979076a974a87490746074a6b38473ba53769263729062978192818471827121808270a840b398639493749174a074607484738173807371437043
private theorem box27136_8_gram50_checked : box27136_8_gram50.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram49_left = true :=
  Tree.checkToFrom_close_eq box27136_8_gram50_run (by decide +kernel)

private def box27136_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram49_right.bind (run row27136Orientation.signs 32 0x2096927676a460a4a0749074a6b360729062706297819281827164a063a0762063a960a9a6976497a974a6b3ba53814376926072978192818271218071408430a3749174a0749074847381738073714370436372))).map Grid.toRows)
private def box27136_8_gram51_run0 : Option (Grid 12) := box27136_8_gram51_run0Rows.map Grid.ofRows
private theorem box27136_8_gram51_run0_eq : (box27136_8_gram49_right.bind (run row27136Orientation.signs 32 0x2096927676a460a4a0749074a6b360729062706297819281827164a063a0762063a960a9a6976497a974a6b3ba53814376926072978192818271218071408430a3749174a0749074847381738073714370436372)) = box27136_8_gram51_run0 := by decide +kernel

private def box27136_8_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram51_run0.bind (run row27136Orientation.signs 10 0x2096927676a460a4a0749074a6b3607290627062))).map Grid.toRows)
private def box27136_8_gram51_run32 : Option (Grid 12) := box27136_8_gram51_run32Rows.map Grid.ofRows
private theorem box27136_8_gram51_run32_eq : (box27136_8_gram51_run0.bind (run row27136Orientation.signs 10 0x2096927676a460a4a0749074a6b3607290627062)) = box27136_8_gram51_run32 := by decide +kernel

private theorem box27136_8_gram51_run : box27136_8_gram49_right.bind (run row27136Orientation.signs 42 0x2096927676a460a4a0749074a6b360729062706297819281827164a063a0762063a960a9a6976497a974a6b3ba53814376926072978192818271218071408430a3749174a0749074847381738073714370436372) = box27136_8_gram51_run32 :=
  run_from_eq row27136Orientation.signs 32 10 0x2096927676a460a4a0749074a6b360729062706297819281827164a063a0762063a960a9a6976497a974a6b3ba53814376926072978192818271218071408430a3749174a0749074847381738073714370436372 box27136_8_gram51_run0_eq (box27136_8_gram51_run32_eq)

def box27136_8_gram51 : Tree 12 := .close 42 0x2096927676a460a4a0749074a6b360729062706297819281827164a063a0762063a960a9a6976497a974a6b3ba53814376926072978192818271218071408430a3749174a0749074847381738073714370436372
private theorem box27136_8_gram51_checked : box27136_8_gram51.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram49_right = true :=
  Tree.checkToFrom_close_eq box27136_8_gram51_run (by decide +kernel)

def box27136_8_gram49 : Tree 12 := .split 11 0x92766394a0416497a17476929271a194a97471437140 3 7 (145045798996756) box27136_8_gram50 box27136_8_gram51
private theorem box27136_8_gram49_checked : box27136_8_gram49.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram47_right = true :=
  Tree.checkToFrom_split_eq box27136_8_gram49_run box27136_8_gram49_left_eq box27136_8_gram49_right_eq box27136_8_gram50_checked box27136_8_gram51_checked

def box27136_8_gram47 : Tree 12 := .split 13 0xa672a2b321803210b29680439271827121808473827380737143 4 7 (-50563875878891) box27136_8_gram48 box27136_8_gram49
private theorem box27136_8_gram47_checked : box27136_8_gram47.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram46_left = true :=
  Tree.checkToFrom_split_eq box27136_8_gram47_run box27136_8_gram47_left_eq box27136_8_gram47_right_eq box27136_8_gram48_checked box27136_8_gram49_checked

private def box27136_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram46_right.bind (run row27136Orientation.signs 20 0x312032baa2972197b2969276a97476929781928182712180827081407140a3748473807371437043))).map Grid.toRows)
private def box27136_8_gram52_run0 : Option (Grid 12) := box27136_8_gram52_run0Rows.map Grid.ofRows
private theorem box27136_8_gram52_run0_eq : (box27136_8_gram46_right.bind (run row27136Orientation.signs 20 0x312032baa2972197b2969276a97476929781928182712180827081407140a3748473807371437043)) = box27136_8_gram52_run0 := by decide +kernel

private theorem box27136_8_gram52_run : box27136_8_gram46_right.bind (run row27136Orientation.signs 20 0x312032baa2972197b2969276a97476929781928182712180827081407140a3748473807371437043) = box27136_8_gram52_run0 :=
  box27136_8_gram52_run0_eq

def box27136_8_gram52 : Tree 12 := .close 20 0x312032baa2972197b2969276a97476929781928182712180827081407140a3748473807371437043
private theorem box27136_8_gram52_checked : box27136_8_gram52.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram46_right = true :=
  Tree.checkToFrom_close_eq box27136_8_gram52_run (by decide +kernel)

def box27136_8_gram46 : Tree 12 := .split 4 0xb9a3a97493747140 3 7 (150688254206224) box27136_8_gram47 box27136_8_gram52
private theorem box27136_8_gram46_checked : box27136_8_gram46.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram44_right = true :=
  Tree.checkToFrom_split_eq box27136_8_gram46_run box27136_8_gram46_left_eq box27136_8_gram46_right_eq box27136_8_gram47_checked box27136_8_gram52_checked

def box27136_8_gram44 : Tree 12 := .split 3 0x607280737043 4 7 (-56230444175050) box27136_8_gram45 box27136_8_gram46
private theorem box27136_8_gram44_checked : box27136_8_gram44.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram30_right = true :=
  Tree.checkToFrom_split_eq box27136_8_gram44_run box27136_8_gram44_left_eq box27136_8_gram44_right_eq box27136_8_gram45_checked box27136_8_gram46_checked

def box27136_8_gram30 : Tree 12 := .split 4 0xb0a37194a094a974 3 7 (139403343787288) box27136_8_gram31 box27136_8_gram44
theorem box27136_8_gram30_checked : box27136_8_gram30.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram29_left = true :=
  Tree.checkToFrom_split_eq box27136_8_gram30_run box27136_8_gram30_left_eq box27136_8_gram30_right_eq box27136_8_gram31_checked box27136_8_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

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
private def box17503_14_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1079_right.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
private def box17503_14_gram1093_run0 : Option (Grid 11) := box17503_14_gram1093_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1093_run0_eq : (box17503_14_gram1079_right.bind (run row17503Orientation.signs 1 0x9381)) = box17503_14_gram1093_run0 := by decide +kernel

private theorem box17503_14_gram1093_run : box17503_14_gram1079_right.bind (run row17503Orientation.signs 1 0x9381) = box17503_14_gram1093_run0 :=
  box17503_14_gram1093_run0_eq

private def box17503_14_gram1093_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1093_run0 0 0 1 10 (139024183135517) false).map Grid.toRows)
private def box17503_14_gram1093_left : Option (Grid 11) := box17503_14_gram1093_leftRows.map Grid.ofRows
private theorem box17503_14_gram1093_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1093_run0 0 0 1 10 (139024183135517) false = box17503_14_gram1093_left := by decide +kernel

private def box17503_14_gram1093_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1093_run0 0 0 1 10 (139024183135517) true).map Grid.toRows)
private def box17503_14_gram1093_right : Option (Grid 11) := box17503_14_gram1093_rightRows.map Grid.ofRows
private theorem box17503_14_gram1093_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1093_run0 0 0 1 10 (139024183135517) true = box17503_14_gram1093_right := by decide +kernel

private theorem box17503_14_gram1094_run : box17503_14_gram1093_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1093_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1093_left

private def box17503_14_gram1094_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1093_left 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram1094_left : Option (Grid 11) := box17503_14_gram1094_leftRows.map Grid.ofRows
private theorem box17503_14_gram1094_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1093_left 0 0 8 10 (-114367572421611) false = box17503_14_gram1094_left := by decide +kernel

private def box17503_14_gram1094_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1093_left 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram1094_right : Option (Grid 11) := box17503_14_gram1094_rightRows.map Grid.ofRows
private theorem box17503_14_gram1094_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1093_left 0 0 8 10 (-114367572421611) true = box17503_14_gram1094_right := by decide +kernel

private def box17503_14_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1094_left.bind (run row17503Orientation.signs 4 0x903191a8718387a1))).map Grid.toRows)
private def box17503_14_gram1095_run0 : Option (Grid 11) := box17503_14_gram1095_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1095_run0_eq : (box17503_14_gram1094_left.bind (run row17503Orientation.signs 4 0x903191a8718387a1)) = box17503_14_gram1095_run0 := by decide +kernel

private theorem box17503_14_gram1095_run : box17503_14_gram1094_left.bind (run row17503Orientation.signs 4 0x903191a8718387a1) = box17503_14_gram1095_run0 :=
  box17503_14_gram1095_run0_eq

private def box17503_14_gram1095_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1095_run0 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1095_left : Option (Grid 11) := box17503_14_gram1095_leftRows.map Grid.ofRows
private theorem box17503_14_gram1095_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1095_run0 0 0 1 8 (140773561118213) false = box17503_14_gram1095_left := by decide +kernel

private def box17503_14_gram1095_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1095_run0 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1095_right : Option (Grid 11) := box17503_14_gram1095_rightRows.map Grid.ofRows
private theorem box17503_14_gram1095_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1095_run0 0 0 1 8 (140773561118213) true = box17503_14_gram1095_right := by decide +kernel

private def box17503_14_gram1096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1095_left.bind (run row17503Orientation.signs 8 0x9543905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a121a0a28582a0a28582a054a174814381a081a251a980958053a851a850a8a08384a1a381a08190818031))).map Grid.toRows)
private def box17503_14_gram1096_run0 : Option (Grid 11) := box17503_14_gram1096_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1096_run0_eq : (box17503_14_gram1095_left.bind (run row17503Orientation.signs 8 0x9543905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a121a0a28582a0a28582a054a174814381a081a251a980958053a851a850a8a08384a1a381a08190818031)) = box17503_14_gram1096_run0 := by decide +kernel

private def box17503_14_gram1096_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1096_run0.bind (run row17503Orientation.signs 8 0x9543905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a121a0a28582a0a28582a054a174814381a081a251a980958053a8))).map Grid.toRows)
private def box17503_14_gram1096_run8 : Option (Grid 11) := box17503_14_gram1096_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1096_run8_eq : (box17503_14_gram1096_run0.bind (run row17503Orientation.signs 8 0x9543905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a121a0a28582a0a28582a054a174814381a081a251a980958053a8)) = box17503_14_gram1096_run8 := by decide +kernel

private def box17503_14_gram1096_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1096_run8.bind (run row17503Orientation.signs 8 0x9543905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a121a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_14_gram1096_run16 : Option (Grid 11) := box17503_14_gram1096_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1096_run16_eq : (box17503_14_gram1096_run8.bind (run row17503Orientation.signs 8 0x9543905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a121a0a28582a0a28582a0)) = box17503_14_gram1096_run16 := by decide +kernel

private def box17503_14_gram1096_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1096_run16.bind (run row17503Orientation.signs 8 0x9543905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a1a941))).map Grid.toRows)
private def box17503_14_gram1096_run24 : Option (Grid 11) := box17503_14_gram1096_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1096_run24_eq : (box17503_14_gram1096_run16.bind (run row17503Orientation.signs 8 0x9543905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a1a941)) = box17503_14_gram1096_run24 := by decide +kernel

private def box17503_14_gram1096_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1096_run24.bind (run row17503Orientation.signs 8 0x9543905292a1a9419180905292a1a9419180905292a1a941))).map Grid.toRows)
private def box17503_14_gram1096_run32 : Option (Grid 11) := box17503_14_gram1096_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1096_run32_eq : (box17503_14_gram1096_run24.bind (run row17503Orientation.signs 8 0x9543905292a1a9419180905292a1a9419180905292a1a941)) = box17503_14_gram1096_run32 := by decide +kernel

private def box17503_14_gram1096_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1096_run32.bind (run row17503Orientation.signs 4 0x9543905292a1a941))).map Grid.toRows)
private def box17503_14_gram1096_run40 : Option (Grid 11) := box17503_14_gram1096_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1096_run40_eq : (box17503_14_gram1096_run32.bind (run row17503Orientation.signs 4 0x9543905292a1a941)) = box17503_14_gram1096_run40 := by decide +kernel

private theorem box17503_14_gram1096_run : box17503_14_gram1095_left.bind (run row17503Orientation.signs 44 0x9543905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a121a0a28582a0a28582a054a174814381a081a251a980958053a851a850a8a08384a1a381a08190818031) = box17503_14_gram1096_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x9543905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a121a0a28582a0a28582a054a174814381a081a251a980958053a851a850a8a08384a1a381a08190818031 box17503_14_gram1096_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x9543905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a121a0a28582a0a28582a054a174814381a081a251a980958053a8 box17503_14_gram1096_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x9543905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a121a0a28582a0a28582a0 box17503_14_gram1096_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x9543905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a1a941 box17503_14_gram1096_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x9543905292a1a9419180905292a1a9419180905292a1a941 box17503_14_gram1096_run32_eq (box17503_14_gram1096_run40_eq)))))

private def box17503_14_gram1096_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1096_run40 0 0 1 10 (132860030457040) false).map Grid.toRows)
private def box17503_14_gram1096_left : Option (Grid 11) := box17503_14_gram1096_leftRows.map Grid.ofRows
private theorem box17503_14_gram1096_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1096_run40 0 0 1 10 (132860030457040) false = box17503_14_gram1096_left := by decide +kernel

private def box17503_14_gram1096_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1096_run40 0 0 1 10 (132860030457040) true).map Grid.toRows)
private def box17503_14_gram1096_right : Option (Grid 11) := box17503_14_gram1096_rightRows.map Grid.ofRows
private theorem box17503_14_gram1096_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1096_run40 0 0 1 10 (132860030457040) true = box17503_14_gram1096_right := by decide +kernel

private def box17503_14_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1096_left.bind (run row17503Orientation.signs 8 0x908490a2a94184909180409890a284a140a1a081a941))).map Grid.toRows)
private def box17503_14_gram1097_run0 : Option (Grid 11) := box17503_14_gram1097_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1097_run0_eq : (box17503_14_gram1096_left.bind (run row17503Orientation.signs 8 0x908490a2a94184909180409890a284a140a1a081a941)) = box17503_14_gram1097_run0 := by decide +kernel

private def box17503_14_gram1097_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1097_run0.bind (run row17503Orientation.signs 3 0x908490a2a941))).map Grid.toRows)
private def box17503_14_gram1097_run8 : Option (Grid 11) := box17503_14_gram1097_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1097_run8_eq : (box17503_14_gram1097_run0.bind (run row17503Orientation.signs 3 0x908490a2a941)) = box17503_14_gram1097_run8 := by decide +kernel

private theorem box17503_14_gram1097_run : box17503_14_gram1096_left.bind (run row17503Orientation.signs 11 0x908490a2a94184909180409890a284a140a1a081a941) = box17503_14_gram1097_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x908490a2a94184909180409890a284a140a1a081a941 box17503_14_gram1097_run0_eq (box17503_14_gram1097_run8_eq)

def box17503_14_gram1097 : Tree 11 := .close 11 0x908490a2a94184909180409890a284a140a1a081a941
private theorem box17503_14_gram1097_checked : box17503_14_gram1097.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1096_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1097_run (by decide +kernel)

private def box17503_14_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1096_right.bind (run row17503Orientation.signs 8 0x321032a993a821766194615272a1a94121a0918064a791a4718390a2a692905287a174a192a1a081a9419180))).map Grid.toRows)
private def box17503_14_gram1098_run0 : Option (Grid 11) := box17503_14_gram1098_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1098_run0_eq : (box17503_14_gram1096_right.bind (run row17503Orientation.signs 8 0x321032a993a821766194615272a1a94121a0918064a791a4718390a2a692905287a174a192a1a081a9419180)) = box17503_14_gram1098_run0 := by decide +kernel

private def box17503_14_gram1098_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1098_run0.bind (run row17503Orientation.signs 8 0x321032a993a821766194615272a1a94121a0918064a791a4718390a2))).map Grid.toRows)
private def box17503_14_gram1098_run8 : Option (Grid 11) := box17503_14_gram1098_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1098_run8_eq : (box17503_14_gram1098_run0.bind (run row17503Orientation.signs 8 0x321032a993a821766194615272a1a94121a0918064a791a4718390a2)) = box17503_14_gram1098_run8 := by decide +kernel

private def box17503_14_gram1098_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1098_run8.bind (run row17503Orientation.signs 6 0x321032a993a8217661946152))).map Grid.toRows)
private def box17503_14_gram1098_run16 : Option (Grid 11) := box17503_14_gram1098_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1098_run16_eq : (box17503_14_gram1098_run8.bind (run row17503Orientation.signs 6 0x321032a993a8217661946152)) = box17503_14_gram1098_run16 := by decide +kernel

private theorem box17503_14_gram1098_run : box17503_14_gram1096_right.bind (run row17503Orientation.signs 22 0x321032a993a821766194615272a1a94121a0918064a791a4718390a2a692905287a174a192a1a081a9419180) = box17503_14_gram1098_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032a993a821766194615272a1a94121a0918064a791a4718390a2a692905287a174a192a1a081a9419180 box17503_14_gram1098_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a993a821766194615272a1a94121a0918064a791a4718390a2 box17503_14_gram1098_run8_eq (box17503_14_gram1098_run16_eq))

def box17503_14_gram1098 : Tree 11 := .close 22 0x321032a993a821766194615272a1a94121a0918064a791a4718390a2a692905287a174a192a1a081a9419180
private theorem box17503_14_gram1098_checked : box17503_14_gram1098.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1096_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1098_run (by decide +kernel)

def box17503_14_gram1096 : Tree 11 := .split 44 0x9543905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a121a0a28582a0a28582a054a174814381a081a251a980958053a851a850a8a08384a1a381a08190818031 1 10 (132860030457040) box17503_14_gram1097 box17503_14_gram1098
private theorem box17503_14_gram1096_checked : box17503_14_gram1096.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1095_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1096_run box17503_14_gram1096_left_eq box17503_14_gram1096_right_eq box17503_14_gram1097_checked box17503_14_gram1098_checked

private def box17503_14_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1095_right.bind (run row17503Orientation.signs 8 0x95a8954354a15198954354a193814381a94153a891a851a8718387a184a1a3818031))).map Grid.toRows)
private def box17503_14_gram1099_run0 : Option (Grid 11) := box17503_14_gram1099_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1099_run0_eq : (box17503_14_gram1095_right.bind (run row17503Orientation.signs 8 0x95a8954354a15198954354a193814381a94153a891a851a8718387a184a1a3818031)) = box17503_14_gram1099_run0 := by decide +kernel

private def box17503_14_gram1099_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1099_run0.bind (run row17503Orientation.signs 8 0x95a8954354a15198954354a193814381a941))).map Grid.toRows)
private def box17503_14_gram1099_run8 : Option (Grid 11) := box17503_14_gram1099_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1099_run8_eq : (box17503_14_gram1099_run0.bind (run row17503Orientation.signs 8 0x95a8954354a15198954354a193814381a941)) = box17503_14_gram1099_run8 := by decide +kernel

private def box17503_14_gram1099_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1099_run8.bind (run row17503Orientation.signs 1 0x95a8))).map Grid.toRows)
private def box17503_14_gram1099_run16 : Option (Grid 11) := box17503_14_gram1099_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1099_run16_eq : (box17503_14_gram1099_run8.bind (run row17503Orientation.signs 1 0x95a8)) = box17503_14_gram1099_run16 := by decide +kernel

private theorem box17503_14_gram1099_run : box17503_14_gram1095_right.bind (run row17503Orientation.signs 17 0x95a8954354a15198954354a193814381a94153a891a851a8718387a184a1a3818031) = box17503_14_gram1099_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x95a8954354a15198954354a193814381a94153a891a851a8718387a184a1a3818031 box17503_14_gram1099_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x95a8954354a15198954354a193814381a941 box17503_14_gram1099_run8_eq (box17503_14_gram1099_run16_eq))

private def box17503_14_gram1099_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1099_run16 0 0 1 10 (132860030457040) false).map Grid.toRows)
private def box17503_14_gram1099_left : Option (Grid 11) := box17503_14_gram1099_leftRows.map Grid.ofRows
private theorem box17503_14_gram1099_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1099_run16 0 0 1 10 (132860030457040) false = box17503_14_gram1099_left := by decide +kernel

private def box17503_14_gram1099_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1099_run16 0 0 1 10 (132860030457040) true).map Grid.toRows)
private def box17503_14_gram1099_right : Option (Grid 11) := box17503_14_gram1099_rightRows.map Grid.ofRows
private theorem box17503_14_gram1099_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1099_run16 0 0 1 10 (132860030457040) true = box17503_14_gram1099_right := by decide +kernel

private def box17503_14_gram1100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1099_left.bind (run row17503Orientation.signs 8 0x21a77296a28521a44293a253824392a142a1a25121a0321021a942969276a28597a192a17251425182a021a075a14381a081a251a03164a953a851a884a1a381a941))).map Grid.toRows)
private def box17503_14_gram1100_run0 : Option (Grid 11) := box17503_14_gram1100_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1100_run0_eq : (box17503_14_gram1099_left.bind (run row17503Orientation.signs 8 0x21a77296a28521a44293a253824392a142a1a25121a0321021a942969276a28597a192a17251425182a021a075a14381a081a251a03164a953a851a884a1a381a941)) = box17503_14_gram1100_run0 := by decide +kernel

private def box17503_14_gram1100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1100_run0.bind (run row17503Orientation.signs 8 0x21a77296a28521a44293a253824392a142a1a25121a0321021a942969276a28597a192a17251425182a021a075a14381a081))).map Grid.toRows)
private def box17503_14_gram1100_run8 : Option (Grid 11) := box17503_14_gram1100_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1100_run8_eq : (box17503_14_gram1100_run0.bind (run row17503Orientation.signs 8 0x21a77296a28521a44293a253824392a142a1a25121a0321021a942969276a28597a192a17251425182a021a075a14381a081)) = box17503_14_gram1100_run8 := by decide +kernel

private def box17503_14_gram1100_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1100_run8.bind (run row17503Orientation.signs 8 0x21a77296a28521a44293a253824392a142a1a25121a0321021a942969276a28597a1))).map Grid.toRows)
private def box17503_14_gram1100_run16 : Option (Grid 11) := box17503_14_gram1100_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1100_run16_eq : (box17503_14_gram1100_run8.bind (run row17503Orientation.signs 8 0x21a77296a28521a44293a253824392a142a1a25121a0321021a942969276a28597a1)) = box17503_14_gram1100_run16 := by decide +kernel

private def box17503_14_gram1100_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1100_run16.bind (run row17503Orientation.signs 8 0x21a77296a28521a44293a253824392a142a1))).map Grid.toRows)
private def box17503_14_gram1100_run24 : Option (Grid 11) := box17503_14_gram1100_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1100_run24_eq : (box17503_14_gram1100_run16.bind (run row17503Orientation.signs 8 0x21a77296a28521a44293a253824392a142a1)) = box17503_14_gram1100_run24 := by decide +kernel

private def box17503_14_gram1100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1100_run24.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_14_gram1100_run32 : Option (Grid 11) := box17503_14_gram1100_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1100_run32_eq : (box17503_14_gram1100_run24.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_14_gram1100_run32 := by decide +kernel

private theorem box17503_14_gram1100_run : box17503_14_gram1099_left.bind (run row17503Orientation.signs 33 0x21a77296a28521a44293a253824392a142a1a25121a0321021a942969276a28597a192a17251425182a021a075a14381a081a251a03164a953a851a884a1a381a941) = box17503_14_gram1100_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x21a77296a28521a44293a253824392a142a1a25121a0321021a942969276a28597a192a17251425182a021a075a14381a081a251a03164a953a851a884a1a381a941 box17503_14_gram1100_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x21a77296a28521a44293a253824392a142a1a25121a0321021a942969276a28597a192a17251425182a021a075a14381a081 box17503_14_gram1100_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x21a77296a28521a44293a253824392a142a1a25121a0321021a942969276a28597a1 box17503_14_gram1100_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a28521a44293a253824392a142a1 box17503_14_gram1100_run24_eq (box17503_14_gram1100_run32_eq))))

def box17503_14_gram1100 : Tree 11 := .close 33 0x21a77296a28521a44293a253824392a142a1a25121a0321021a942969276a28597a192a17251425182a021a075a14381a081a251a03164a953a851a884a1a381a941
private theorem box17503_14_gram1100_checked : box17503_14_gram1100.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1099_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1100_run (by decide +kernel)

private def box17503_14_gram1101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1099_right.bind (run row17503Orientation.signs 8 0x512050982176907661946152605297a16571725170316480215061205198619460528671657164a995a86194504375a154a1438190814081a94164a991a861a851a8519891a4718387a184a1a941))).map Grid.toRows)
private def box17503_14_gram1101_run0 : Option (Grid 11) := box17503_14_gram1101_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1101_run0_eq : (box17503_14_gram1099_right.bind (run row17503Orientation.signs 8 0x512050982176907661946152605297a16571725170316480215061205198619460528671657164a995a86194504375a154a1438190814081a94164a991a861a851a8519891a4718387a184a1a941)) = box17503_14_gram1101_run0 := by decide +kernel

private def box17503_14_gram1101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1101_run0.bind (run row17503Orientation.signs 8 0x512050982176907661946152605297a16571725170316480215061205198619460528671657164a995a86194504375a154a1438190814081a94164a991a8))).map Grid.toRows)
private def box17503_14_gram1101_run8 : Option (Grid 11) := box17503_14_gram1101_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1101_run8_eq : (box17503_14_gram1101_run0.bind (run row17503Orientation.signs 8 0x512050982176907661946152605297a16571725170316480215061205198619460528671657164a995a86194504375a154a1438190814081a94164a991a8)) = box17503_14_gram1101_run8 := by decide +kernel

private def box17503_14_gram1101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1101_run8.bind (run row17503Orientation.signs 8 0x512050982176907661946152605297a16571725170316480215061205198619460528671657164a995a861945043))).map Grid.toRows)
private def box17503_14_gram1101_run16 : Option (Grid 11) := box17503_14_gram1101_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1101_run16_eq : (box17503_14_gram1101_run8.bind (run row17503Orientation.signs 8 0x512050982176907661946152605297a16571725170316480215061205198619460528671657164a995a861945043)) = box17503_14_gram1101_run16 := by decide +kernel

private def box17503_14_gram1101_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1101_run16.bind (run row17503Orientation.signs 8 0x512050982176907661946152605297a16571725170316480215061205198))).map Grid.toRows)
private def box17503_14_gram1101_run24 : Option (Grid 11) := box17503_14_gram1101_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1101_run24_eq : (box17503_14_gram1101_run16.bind (run row17503Orientation.signs 8 0x512050982176907661946152605297a16571725170316480215061205198)) = box17503_14_gram1101_run24 := by decide +kernel

private def box17503_14_gram1101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1101_run24.bind (run row17503Orientation.signs 7 0x5120509821769076619461526052))).map Grid.toRows)
private def box17503_14_gram1101_run32 : Option (Grid 11) := box17503_14_gram1101_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1101_run32_eq : (box17503_14_gram1101_run24.bind (run row17503Orientation.signs 7 0x5120509821769076619461526052)) = box17503_14_gram1101_run32 := by decide +kernel

private theorem box17503_14_gram1101_run : box17503_14_gram1099_right.bind (run row17503Orientation.signs 39 0x512050982176907661946152605297a16571725170316480215061205198619460528671657164a995a86194504375a154a1438190814081a94164a991a861a851a8519891a4718387a184a1a941) = box17503_14_gram1101_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x512050982176907661946152605297a16571725170316480215061205198619460528671657164a995a86194504375a154a1438190814081a94164a991a861a851a8519891a4718387a184a1a941 box17503_14_gram1101_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x512050982176907661946152605297a16571725170316480215061205198619460528671657164a995a86194504375a154a1438190814081a94164a991a8 box17503_14_gram1101_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x512050982176907661946152605297a16571725170316480215061205198619460528671657164a995a861945043 box17503_14_gram1101_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x512050982176907661946152605297a16571725170316480215061205198 box17503_14_gram1101_run24_eq (box17503_14_gram1101_run32_eq))))

def box17503_14_gram1101 : Tree 11 := .close 39 0x512050982176907661946152605297a16571725170316480215061205198619460528671657164a995a86194504375a154a1438190814081a94164a991a861a851a8519891a4718387a184a1a941
private theorem box17503_14_gram1101_checked : box17503_14_gram1101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1099_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1101_run (by decide +kernel)

def box17503_14_gram1099 : Tree 11 := .split 17 0x95a8954354a15198954354a193814381a94153a891a851a8718387a184a1a3818031 1 10 (132860030457040) box17503_14_gram1100 box17503_14_gram1101
private theorem box17503_14_gram1099_checked : box17503_14_gram1099.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1095_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1099_run box17503_14_gram1099_left_eq box17503_14_gram1099_right_eq box17503_14_gram1100_checked box17503_14_gram1101_checked

def box17503_14_gram1095 : Tree 11 := .split 4 0x903191a8718387a1 1 8 (140773561118213) box17503_14_gram1096 box17503_14_gram1099
private theorem box17503_14_gram1095_checked : box17503_14_gram1095.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1094_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1095_run box17503_14_gram1095_left_eq box17503_14_gram1095_right_eq box17503_14_gram1096_checked box17503_14_gram1099_checked

private def box17503_14_gram1102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1094_right.bind (run row17503Orientation.signs 5 0xa251a031903191a851a8))).map Grid.toRows)
private def box17503_14_gram1102_run0 : Option (Grid 11) := box17503_14_gram1102_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1102_run0_eq : (box17503_14_gram1094_right.bind (run row17503Orientation.signs 5 0xa251a031903191a851a8)) = box17503_14_gram1102_run0 := by decide +kernel

private theorem box17503_14_gram1102_run : box17503_14_gram1094_right.bind (run row17503Orientation.signs 5 0xa251a031903191a851a8) = box17503_14_gram1102_run0 :=
  box17503_14_gram1102_run0_eq

private def box17503_14_gram1102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1102_run0 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1102_left : Option (Grid 11) := box17503_14_gram1102_leftRows.map Grid.ofRows
private theorem box17503_14_gram1102_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1102_run0 0 0 1 8 (140773561118213) false = box17503_14_gram1102_left := by decide +kernel

private def box17503_14_gram1102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1102_run0 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1102_right : Option (Grid 11) := box17503_14_gram1102_rightRows.map Grid.ofRows
private theorem box17503_14_gram1102_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1102_run0 0 0 1 8 (140773561118213) true = box17503_14_gram1102_right := by decide +kernel

private def box17503_14_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1102_left.bind (run row17503Orientation.signs 8 0x409890a2905292a121a0a28582a0a285a943954354a14381408182a0a98053a850a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_14_gram1103_run0 : Option (Grid 11) := box17503_14_gram1103_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1103_run0_eq : (box17503_14_gram1102_left.bind (run row17503Orientation.signs 8 0x409890a2905292a121a0a28582a0a285a943954354a14381408182a0a98053a850a884a1a3819381a0818031)) = box17503_14_gram1103_run0 := by decide +kernel

private def box17503_14_gram1103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1103_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a121a0a28582a0a285a943954354a14381408182a0))).map Grid.toRows)
private def box17503_14_gram1103_run8 : Option (Grid 11) := box17503_14_gram1103_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1103_run8_eq : (box17503_14_gram1103_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a121a0a28582a0a285a943954354a14381408182a0)) = box17503_14_gram1103_run8 := by decide +kernel

private def box17503_14_gram1103_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1103_run8.bind (run row17503Orientation.signs 6 0x409890a2905292a121a0a285))).map Grid.toRows)
private def box17503_14_gram1103_run16 : Option (Grid 11) := box17503_14_gram1103_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1103_run16_eq : (box17503_14_gram1103_run8.bind (run row17503Orientation.signs 6 0x409890a2905292a121a0a285)) = box17503_14_gram1103_run16 := by decide +kernel

private theorem box17503_14_gram1103_run : box17503_14_gram1102_left.bind (run row17503Orientation.signs 22 0x409890a2905292a121a0a28582a0a285a943954354a14381408182a0a98053a850a884a1a3819381a0818031) = box17503_14_gram1103_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x409890a2905292a121a0a28582a0a285a943954354a14381408182a0a98053a850a884a1a3819381a0818031 box17503_14_gram1103_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x409890a2905292a121a0a28582a0a285a943954354a14381408182a0 box17503_14_gram1103_run8_eq (box17503_14_gram1103_run16_eq))

def box17503_14_gram1103 : Tree 11 := .close 22 0x409890a2905292a121a0a28582a0a285a943954354a14381408182a0a98053a850a884a1a3819381a0818031
private theorem box17503_14_gram1103_checked : box17503_14_gram1103.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1102_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1103_run (by decide +kernel)

private def box17503_14_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1102_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28593814381908182a053a891a884a190a1a981a0818031))).map Grid.toRows)
private def box17503_14_gram1104_run0 : Option (Grid 11) := box17503_14_gram1104_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1104_run0_eq : (box17503_14_gram1102_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28593814381908182a053a891a884a190a1a981a0818031)) = box17503_14_gram1104_run0 := by decide +kernel

private def box17503_14_gram1104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1104_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285938143819081))).map Grid.toRows)
private def box17503_14_gram1104_run8 : Option (Grid 11) := box17503_14_gram1104_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1104_run8_eq : (box17503_14_gram1104_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285938143819081)) = box17503_14_gram1104_run8 := by decide +kernel

private theorem box17503_14_gram1104_run : box17503_14_gram1102_right.bind (run row17503Orientation.signs 16 0xa28582a0a28582a0a28593814381908182a053a891a884a190a1a981a0818031) = box17503_14_gram1104_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa28582a0a28582a0a28593814381908182a053a891a884a190a1a981a0818031 box17503_14_gram1104_run0_eq (box17503_14_gram1104_run8_eq)

private def box17503_14_gram1104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1104_run8 0 0 1 10 (132860030457040) false).map Grid.toRows)
private def box17503_14_gram1104_left : Option (Grid 11) := box17503_14_gram1104_leftRows.map Grid.ofRows
private theorem box17503_14_gram1104_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1104_run8 0 0 1 10 (132860030457040) false = box17503_14_gram1104_left := by decide +kernel

private def box17503_14_gram1104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1104_run8 0 0 1 10 (132860030457040) true).map Grid.toRows)
private def box17503_14_gram1104_right : Option (Grid 11) := box17503_14_gram1104_rightRows.map Grid.ofRows
private theorem box17503_14_gram1104_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1104_run8 0 0 1 10 (132860030457040) true = box17503_14_gram1104_right := by decide +kernel

private def box17503_14_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1104_left.bind (run row17503Orientation.signs 8 0xa041409890a292a1a9419180a285905292a182a021a050a8a943954384a154a1a381a081))).map Grid.toRows)
private def box17503_14_gram1105_run0 : Option (Grid 11) := box17503_14_gram1105_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1105_run0_eq : (box17503_14_gram1104_left.bind (run row17503Orientation.signs 8 0xa041409890a292a1a9419180a285905292a182a021a050a8a943954384a154a1a381a081)) = box17503_14_gram1105_run0 := by decide +kernel

private def box17503_14_gram1105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1105_run0.bind (run row17503Orientation.signs 8 0xa041409890a292a1a9419180a285905292a182a0))).map Grid.toRows)
private def box17503_14_gram1105_run8 : Option (Grid 11) := box17503_14_gram1105_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1105_run8_eq : (box17503_14_gram1105_run0.bind (run row17503Orientation.signs 8 0xa041409890a292a1a9419180a285905292a182a0)) = box17503_14_gram1105_run8 := by decide +kernel

private def box17503_14_gram1105_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1105_run8.bind (run row17503Orientation.signs 2 0xa0414098))).map Grid.toRows)
private def box17503_14_gram1105_run16 : Option (Grid 11) := box17503_14_gram1105_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1105_run16_eq : (box17503_14_gram1105_run8.bind (run row17503Orientation.signs 2 0xa0414098)) = box17503_14_gram1105_run16 := by decide +kernel

private theorem box17503_14_gram1105_run : box17503_14_gram1104_left.bind (run row17503Orientation.signs 18 0xa041409890a292a1a9419180a285905292a182a021a050a8a943954384a154a1a381a081) = box17503_14_gram1105_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa041409890a292a1a9419180a285905292a182a021a050a8a943954384a154a1a381a081 box17503_14_gram1105_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa041409890a292a1a9419180a285905292a182a0 box17503_14_gram1105_run8_eq (box17503_14_gram1105_run16_eq))

def box17503_14_gram1105 : Tree 11 := .close 18 0xa041409890a292a1a9419180a285905292a182a021a050a8a943954384a154a1a381a081
private theorem box17503_14_gram1105_checked : box17503_14_gram1105.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1104_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1105_run (by decide +kernel)

private def box17503_14_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1104_right.bind (run row17503Orientation.signs 8 0x312032a9219772969276976297a193817251a941918051987296927671839762905287a192a17251a94121a0918087a5a2859543905297a175a154a192a19381a94182a021a053a891a851a850a891a47183954387a154a1a381a081))).map Grid.toRows)
private def box17503_14_gram1106_run0 : Option (Grid 11) := box17503_14_gram1106_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1106_run0_eq : (box17503_14_gram1104_right.bind (run row17503Orientation.signs 8 0x312032a9219772969276976297a193817251a941918051987296927671839762905287a192a17251a94121a0918087a5a2859543905297a175a154a192a19381a94182a021a053a891a851a850a891a47183954387a154a1a381a081)) = box17503_14_gram1106_run0 := by decide +kernel

private def box17503_14_gram1106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1106_run0.bind (run row17503Orientation.signs 8 0x312032a9219772969276976297a193817251a941918051987296927671839762905287a192a17251a94121a0918087a5a2859543905297a175a154a192a19381a94182a021a053a891a851a8))).map Grid.toRows)
private def box17503_14_gram1106_run8 : Option (Grid 11) := box17503_14_gram1106_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1106_run8_eq : (box17503_14_gram1106_run0.bind (run row17503Orientation.signs 8 0x312032a9219772969276976297a193817251a941918051987296927671839762905287a192a17251a94121a0918087a5a2859543905297a175a154a192a19381a94182a021a053a891a851a8)) = box17503_14_gram1106_run8 := by decide +kernel

private def box17503_14_gram1106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1106_run8.bind (run row17503Orientation.signs 8 0x312032a9219772969276976297a193817251a941918051987296927671839762905287a192a17251a94121a0918087a5a2859543905297a175a154a1))).map Grid.toRows)
private def box17503_14_gram1106_run16 : Option (Grid 11) := box17503_14_gram1106_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1106_run16_eq : (box17503_14_gram1106_run8.bind (run row17503Orientation.signs 8 0x312032a9219772969276976297a193817251a941918051987296927671839762905287a192a17251a94121a0918087a5a2859543905297a175a154a1)) = box17503_14_gram1106_run16 := by decide +kernel

private def box17503_14_gram1106_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1106_run16.bind (run row17503Orientation.signs 8 0x312032a9219772969276976297a193817251a941918051987296927671839762905287a192a17251a94121a0))).map Grid.toRows)
private def box17503_14_gram1106_run24 : Option (Grid 11) := box17503_14_gram1106_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1106_run24_eq : (box17503_14_gram1106_run16.bind (run row17503Orientation.signs 8 0x312032a9219772969276976297a193817251a941918051987296927671839762905287a192a17251a94121a0)) = box17503_14_gram1106_run24 := by decide +kernel

private def box17503_14_gram1106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1106_run24.bind (run row17503Orientation.signs 8 0x312032a9219772969276976297a193817251a9419180519872969276))).map Grid.toRows)
private def box17503_14_gram1106_run32 : Option (Grid 11) := box17503_14_gram1106_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1106_run32_eq : (box17503_14_gram1106_run24.bind (run row17503Orientation.signs 8 0x312032a9219772969276976297a193817251a9419180519872969276)) = box17503_14_gram1106_run32 := by decide +kernel

private def box17503_14_gram1106_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1106_run32.bind (run row17503Orientation.signs 6 0x312032a92197729692769762))).map Grid.toRows)
private def box17503_14_gram1106_run40 : Option (Grid 11) := box17503_14_gram1106_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1106_run40_eq : (box17503_14_gram1106_run32.bind (run row17503Orientation.signs 6 0x312032a92197729692769762)) = box17503_14_gram1106_run40 := by decide +kernel

private theorem box17503_14_gram1106_run : box17503_14_gram1104_right.bind (run row17503Orientation.signs 46 0x312032a9219772969276976297a193817251a941918051987296927671839762905287a192a17251a94121a0918087a5a2859543905297a175a154a192a19381a94182a021a053a891a851a850a891a47183954387a154a1a381a081) = box17503_14_gram1106_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x312032a9219772969276976297a193817251a941918051987296927671839762905287a192a17251a94121a0918087a5a2859543905297a175a154a192a19381a94182a021a053a891a851a850a891a47183954387a154a1a381a081 box17503_14_gram1106_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x312032a9219772969276976297a193817251a941918051987296927671839762905287a192a17251a94121a0918087a5a2859543905297a175a154a192a19381a94182a021a053a891a851a8 box17503_14_gram1106_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x312032a9219772969276976297a193817251a941918051987296927671839762905287a192a17251a94121a0918087a5a2859543905297a175a154a1 box17503_14_gram1106_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x312032a9219772969276976297a193817251a941918051987296927671839762905287a192a17251a94121a0 box17503_14_gram1106_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a9219772969276976297a193817251a9419180519872969276 box17503_14_gram1106_run32_eq (box17503_14_gram1106_run40_eq)))))

def box17503_14_gram1106 : Tree 11 := .close 46 0x312032a9219772969276976297a193817251a941918051987296927671839762905287a192a17251a94121a0918087a5a2859543905297a175a154a192a19381a94182a021a053a891a851a850a891a47183954387a154a1a381a081
private theorem box17503_14_gram1106_checked : box17503_14_gram1106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1104_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1106_run (by decide +kernel)

def box17503_14_gram1104 : Tree 11 := .split 16 0xa28582a0a28582a0a28593814381908182a053a891a884a190a1a981a0818031 1 10 (132860030457040) box17503_14_gram1105 box17503_14_gram1106
private theorem box17503_14_gram1104_checked : box17503_14_gram1104.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1102_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1104_run box17503_14_gram1104_left_eq box17503_14_gram1104_right_eq box17503_14_gram1105_checked box17503_14_gram1106_checked

def box17503_14_gram1102 : Tree 11 := .split 5 0xa251a031903191a851a8 1 8 (140773561118213) box17503_14_gram1103 box17503_14_gram1104
private theorem box17503_14_gram1102_checked : box17503_14_gram1102.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1094_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1102_run box17503_14_gram1102_left_eq box17503_14_gram1102_right_eq box17503_14_gram1103_checked box17503_14_gram1104_checked

def box17503_14_gram1094 : Tree 11 := .split 0 0x0 8 10 (-114367572421611) box17503_14_gram1095 box17503_14_gram1102
private theorem box17503_14_gram1094_checked : box17503_14_gram1094.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1093_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1094_run box17503_14_gram1094_left_eq box17503_14_gram1094_right_eq box17503_14_gram1095_checked box17503_14_gram1102_checked

private def box17503_14_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1093_right.bind (run row17503Orientation.signs 8 0x5043438153a854a1a371903191a851a891a451a4718387a184a140a1a081a031))).map Grid.toRows)
private def box17503_14_gram1107_run0 : Option (Grid 11) := box17503_14_gram1107_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1107_run0_eq : (box17503_14_gram1093_right.bind (run row17503Orientation.signs 8 0x5043438153a854a1a371903191a851a891a451a4718387a184a140a1a081a031)) = box17503_14_gram1107_run0 := by decide +kernel

private def box17503_14_gram1107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1107_run0.bind (run row17503Orientation.signs 8 0x5043438153a854a1a371903191a851a8))).map Grid.toRows)
private def box17503_14_gram1107_run8 : Option (Grid 11) := box17503_14_gram1107_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1107_run8_eq : (box17503_14_gram1107_run0.bind (run row17503Orientation.signs 8 0x5043438153a854a1a371903191a851a8)) = box17503_14_gram1107_run8 := by decide +kernel

private theorem box17503_14_gram1107_run : box17503_14_gram1093_right.bind (run row17503Orientation.signs 16 0x5043438153a854a1a371903191a851a891a451a4718387a184a140a1a081a031) = box17503_14_gram1107_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x5043438153a854a1a371903191a851a891a451a4718387a184a140a1a081a031 box17503_14_gram1107_run0_eq (box17503_14_gram1107_run8_eq)

private def box17503_14_gram1107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1107_run8 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram1107_left : Option (Grid 11) := box17503_14_gram1107_leftRows.map Grid.ofRows
private theorem box17503_14_gram1107_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1107_run8 0 0 8 10 (-114367572421611) false = box17503_14_gram1107_left := by decide +kernel

private def box17503_14_gram1107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1107_run8 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram1107_right : Option (Grid 11) := box17503_14_gram1107_rightRows.map Grid.ofRows
private theorem box17503_14_gram1107_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1107_run8 0 0 8 10 (-114367572421611) true = box17503_14_gram1107_right := by decide +kernel

private def box17503_14_gram1108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1107_left.bind (run row17503Orientation.signs 8 0x619464a995a895a39381a371a94191a8718387a1))).map Grid.toRows)
private def box17503_14_gram1108_run0 : Option (Grid 11) := box17503_14_gram1108_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1108_run0_eq : (box17503_14_gram1107_left.bind (run row17503Orientation.signs 8 0x619464a995a895a39381a371a94191a8718387a1)) = box17503_14_gram1108_run0 := by decide +kernel

private def box17503_14_gram1108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1108_run0.bind (run row17503Orientation.signs 2 0x619464a9))).map Grid.toRows)
private def box17503_14_gram1108_run8 : Option (Grid 11) := box17503_14_gram1108_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1108_run8_eq : (box17503_14_gram1108_run0.bind (run row17503Orientation.signs 2 0x619464a9)) = box17503_14_gram1108_run8 := by decide +kernel

private theorem box17503_14_gram1108_run : box17503_14_gram1107_left.bind (run row17503Orientation.signs 10 0x619464a995a895a39381a371a94191a8718387a1) = box17503_14_gram1108_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x619464a995a895a39381a371a94191a8718387a1 box17503_14_gram1108_run0_eq (box17503_14_gram1108_run8_eq)

private def box17503_14_gram1108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1108_run8 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1108_left : Option (Grid 11) := box17503_14_gram1108_leftRows.map Grid.ofRows
private theorem box17503_14_gram1108_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1108_run8 0 0 1 8 (140773561118213) false = box17503_14_gram1108_left := by decide +kernel

private def box17503_14_gram1108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1108_run8 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1108_right : Option (Grid 11) := box17503_14_gram1108_rightRows.map Grid.ofRows
private theorem box17503_14_gram1108_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1108_run8 0 0 1 8 (140773561118213) true = box17503_14_gram1108_right := by decide +kernel

private def box17503_14_gram1109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1108_left.bind (run row17503Orientation.signs 8 0x86716194648086716194648086716194648086716194648086716194648061206052408150a8519884a19381a081908186718031))).map Grid.toRows)
private def box17503_14_gram1109_run0 : Option (Grid 11) := box17503_14_gram1109_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1109_run0_eq : (box17503_14_gram1108_left.bind (run row17503Orientation.signs 8 0x86716194648086716194648086716194648086716194648086716194648061206052408150a8519884a19381a081908186718031)) = box17503_14_gram1109_run0 := by decide +kernel

private def box17503_14_gram1109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1109_run0.bind (run row17503Orientation.signs 8 0x867161946480867161946480867161946480867161946480867161946480612060524081))).map Grid.toRows)
private def box17503_14_gram1109_run8 : Option (Grid 11) := box17503_14_gram1109_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1109_run8_eq : (box17503_14_gram1109_run0.bind (run row17503Orientation.signs 8 0x867161946480867161946480867161946480867161946480867161946480612060524081)) = box17503_14_gram1109_run8 := by decide +kernel

private def box17503_14_gram1109_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1109_run8.bind (run row17503Orientation.signs 8 0x8671619464808671619464808671619464808671))).map Grid.toRows)
private def box17503_14_gram1109_run16 : Option (Grid 11) := box17503_14_gram1109_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1109_run16_eq : (box17503_14_gram1109_run8.bind (run row17503Orientation.signs 8 0x8671619464808671619464808671619464808671)) = box17503_14_gram1109_run16 := by decide +kernel

private def box17503_14_gram1109_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1109_run16.bind (run row17503Orientation.signs 2 0x86716194))).map Grid.toRows)
private def box17503_14_gram1109_run24 : Option (Grid 11) := box17503_14_gram1109_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1109_run24_eq : (box17503_14_gram1109_run16.bind (run row17503Orientation.signs 2 0x86716194)) = box17503_14_gram1109_run24 := by decide +kernel

private theorem box17503_14_gram1109_run : box17503_14_gram1108_left.bind (run row17503Orientation.signs 26 0x86716194648086716194648086716194648086716194648086716194648061206052408150a8519884a19381a081908186718031) = box17503_14_gram1109_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x86716194648086716194648086716194648086716194648086716194648061206052408150a8519884a19381a081908186718031 box17503_14_gram1109_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x867161946480867161946480867161946480867161946480867161946480612060524081 box17503_14_gram1109_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x8671619464808671619464808671619464808671 box17503_14_gram1109_run16_eq (box17503_14_gram1109_run24_eq)))

private def box17503_14_gram1109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1109_run24 0 0 1 10 (145188335813993) false).map Grid.toRows)
private def box17503_14_gram1109_left : Option (Grid 11) := box17503_14_gram1109_leftRows.map Grid.ofRows
private theorem box17503_14_gram1109_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1109_run24 0 0 1 10 (145188335813993) false = box17503_14_gram1109_left := by decide +kernel

private def box17503_14_gram1109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1109_run24 0 0 1 10 (145188335813993) true).map Grid.toRows)
private def box17503_14_gram1109_right : Option (Grid 11) := box17503_14_gram1109_rightRows.map Grid.ofRows
private theorem box17503_14_gram1109_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1109_run24 0 0 1 10 (145188335813993) true = box17503_14_gram1109_right := by decide +kernel

private def box17503_14_gram1110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1109_left.bind (run row17503Orientation.signs 8 0x91404096609440939062605292a143816571a25121a064806520612051a850a861946084718387a175a184a140a1a081a2516480))).map Grid.toRows)
private def box17503_14_gram1110_run0 : Option (Grid 11) := box17503_14_gram1110_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1110_run0_eq : (box17503_14_gram1109_left.bind (run row17503Orientation.signs 8 0x91404096609440939062605292a143816571a25121a064806520612051a850a861946084718387a175a184a140a1a081a2516480)) = box17503_14_gram1110_run0 := by decide +kernel

private def box17503_14_gram1110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1110_run0.bind (run row17503Orientation.signs 8 0x91404096609440939062605292a143816571a25121a064806520612051a850a861946084))).map Grid.toRows)
private def box17503_14_gram1110_run8 : Option (Grid 11) := box17503_14_gram1110_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1110_run8_eq : (box17503_14_gram1110_run0.bind (run row17503Orientation.signs 8 0x91404096609440939062605292a143816571a25121a064806520612051a850a861946084)) = box17503_14_gram1110_run8 := by decide +kernel

private def box17503_14_gram1110_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1110_run8.bind (run row17503Orientation.signs 8 0x91404096609440939062605292a143816571a251))).map Grid.toRows)
private def box17503_14_gram1110_run16 : Option (Grid 11) := box17503_14_gram1110_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1110_run16_eq : (box17503_14_gram1110_run8.bind (run row17503Orientation.signs 8 0x91404096609440939062605292a143816571a251)) = box17503_14_gram1110_run16 := by decide +kernel

private def box17503_14_gram1110_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1110_run16.bind (run row17503Orientation.signs 2 0x91404096))).map Grid.toRows)
private def box17503_14_gram1110_run24 : Option (Grid 11) := box17503_14_gram1110_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1110_run24_eq : (box17503_14_gram1110_run16.bind (run row17503Orientation.signs 2 0x91404096)) = box17503_14_gram1110_run24 := by decide +kernel

private theorem box17503_14_gram1110_run : box17503_14_gram1109_left.bind (run row17503Orientation.signs 26 0x91404096609440939062605292a143816571a25121a064806520612051a850a861946084718387a175a184a140a1a081a2516480) = box17503_14_gram1110_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x91404096609440939062605292a143816571a25121a064806520612051a850a861946084718387a175a184a140a1a081a2516480 box17503_14_gram1110_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x91404096609440939062605292a143816571a25121a064806520612051a850a861946084 box17503_14_gram1110_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x91404096609440939062605292a143816571a251 box17503_14_gram1110_run16_eq (box17503_14_gram1110_run24_eq)))

def box17503_14_gram1110 : Tree 11 := .close 26 0x91404096609440939062605292a143816571a25121a064806520612051a850a861946084718387a175a184a140a1a081a2516480
private theorem box17503_14_gram1110_checked : box17503_14_gram1110.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1109_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1110_run (by decide +kernel)

private def box17503_14_gram1111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1109_right.bind (run row17503Orientation.signs 8 0x913093109062605292a1938190816571a25121506120519891a4619460845043605275a154a1438140818671a9416480215053a891a861a851a850a8519891a4718387a184a140a1a381a081a941a031))).map Grid.toRows)
private def box17503_14_gram1111_run0 : Option (Grid 11) := box17503_14_gram1111_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1111_run0_eq : (box17503_14_gram1109_right.bind (run row17503Orientation.signs 8 0x913093109062605292a1938190816571a25121506120519891a4619460845043605275a154a1438140818671a9416480215053a891a861a851a850a8519891a4718387a184a140a1a381a081a941a031)) = box17503_14_gram1111_run0 := by decide +kernel

private def box17503_14_gram1111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1111_run0.bind (run row17503Orientation.signs 8 0x913093109062605292a1938190816571a25121506120519891a4619460845043605275a154a1438140818671a9416480215053a891a861a851a850a8519891a4))).map Grid.toRows)
private def box17503_14_gram1111_run8 : Option (Grid 11) := box17503_14_gram1111_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1111_run8_eq : (box17503_14_gram1111_run0.bind (run row17503Orientation.signs 8 0x913093109062605292a1938190816571a25121506120519891a4619460845043605275a154a1438140818671a9416480215053a891a861a851a850a8519891a4)) = box17503_14_gram1111_run8 := by decide +kernel

private def box17503_14_gram1111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1111_run8.bind (run row17503Orientation.signs 8 0x913093109062605292a1938190816571a25121506120519891a4619460845043605275a154a1438140818671a9416480))).map Grid.toRows)
private def box17503_14_gram1111_run16 : Option (Grid 11) := box17503_14_gram1111_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1111_run16_eq : (box17503_14_gram1111_run8.bind (run row17503Orientation.signs 8 0x913093109062605292a1938190816571a25121506120519891a4619460845043605275a154a1438140818671a9416480)) = box17503_14_gram1111_run16 := by decide +kernel

private def box17503_14_gram1111_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1111_run16.bind (run row17503Orientation.signs 8 0x913093109062605292a1938190816571a25121506120519891a4619460845043))).map Grid.toRows)
private def box17503_14_gram1111_run24 : Option (Grid 11) := box17503_14_gram1111_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1111_run24_eq : (box17503_14_gram1111_run16.bind (run row17503Orientation.signs 8 0x913093109062605292a1938190816571a25121506120519891a4619460845043)) = box17503_14_gram1111_run24 := by decide +kernel

private def box17503_14_gram1111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1111_run24.bind (run row17503Orientation.signs 8 0x913093109062605292a1938190816571))).map Grid.toRows)
private def box17503_14_gram1111_run32 : Option (Grid 11) := box17503_14_gram1111_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1111_run32_eq : (box17503_14_gram1111_run24.bind (run row17503Orientation.signs 8 0x913093109062605292a1938190816571)) = box17503_14_gram1111_run32 := by decide +kernel

private theorem box17503_14_gram1111_run : box17503_14_gram1109_right.bind (run row17503Orientation.signs 40 0x913093109062605292a1938190816571a25121506120519891a4619460845043605275a154a1438140818671a9416480215053a891a861a851a850a8519891a4718387a184a140a1a381a081a941a031) = box17503_14_gram1111_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x913093109062605292a1938190816571a25121506120519891a4619460845043605275a154a1438140818671a9416480215053a891a861a851a850a8519891a4718387a184a140a1a381a081a941a031 box17503_14_gram1111_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x913093109062605292a1938190816571a25121506120519891a4619460845043605275a154a1438140818671a9416480215053a891a861a851a850a8519891a4 box17503_14_gram1111_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x913093109062605292a1938190816571a25121506120519891a4619460845043605275a154a1438140818671a9416480 box17503_14_gram1111_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x913093109062605292a1938190816571a25121506120519891a4619460845043 box17503_14_gram1111_run24_eq (box17503_14_gram1111_run32_eq))))

def box17503_14_gram1111 : Tree 11 := .close 40 0x913093109062605292a1938190816571a25121506120519891a4619460845043605275a154a1438140818671a9416480215053a891a861a851a850a8519891a4718387a184a140a1a381a081a941a031
private theorem box17503_14_gram1111_checked : box17503_14_gram1111.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1109_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1111_run (by decide +kernel)

def box17503_14_gram1109 : Tree 11 := .split 26 0x86716194648086716194648086716194648086716194648086716194648061206052408150a8519884a19381a081908186718031 1 10 (145188335813993) box17503_14_gram1110 box17503_14_gram1111
private theorem box17503_14_gram1109_checked : box17503_14_gram1109.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1108_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1109_run box17503_14_gram1109_left_eq box17503_14_gram1109_right_eq box17503_14_gram1110_checked box17503_14_gram1111_checked

private def box17503_14_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1108_right.bind (run row17503Orientation.signs 8 0x61808630613086106310619460846052867165716480612051986194605286716571215064a961a995a85198619475a1a94164a995a891a850a85198a098718387a184a140a1a981a08190818031))).map Grid.toRows)
private def box17503_14_gram1112_run0 : Option (Grid 11) := box17503_14_gram1112_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1112_run0_eq : (box17503_14_gram1108_right.bind (run row17503Orientation.signs 8 0x61808630613086106310619460846052867165716480612051986194605286716571215064a961a995a85198619475a1a94164a995a891a850a85198a098718387a184a140a1a981a08190818031)) = box17503_14_gram1112_run0 := by decide +kernel

private def box17503_14_gram1112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1112_run0.bind (run row17503Orientation.signs 8 0x61808630613086106310619460846052867165716480612051986194605286716571215064a961a995a85198619475a1a94164a995a891a850a85198a098))).map Grid.toRows)
private def box17503_14_gram1112_run8 : Option (Grid 11) := box17503_14_gram1112_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1112_run8_eq : (box17503_14_gram1112_run0.bind (run row17503Orientation.signs 8 0x61808630613086106310619460846052867165716480612051986194605286716571215064a961a995a85198619475a1a94164a995a891a850a85198a098)) = box17503_14_gram1112_run8 := by decide +kernel

private def box17503_14_gram1112_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1112_run8.bind (run row17503Orientation.signs 8 0x61808630613086106310619460846052867165716480612051986194605286716571215064a961a995a851986194))).map Grid.toRows)
private def box17503_14_gram1112_run16 : Option (Grid 11) := box17503_14_gram1112_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1112_run16_eq : (box17503_14_gram1112_run8.bind (run row17503Orientation.signs 8 0x61808630613086106310619460846052867165716480612051986194605286716571215064a961a995a851986194)) = box17503_14_gram1112_run16 := by decide +kernel

private def box17503_14_gram1112_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1112_run16.bind (run row17503Orientation.signs 8 0x618086306130861063106194608460528671657164806120519861946052))).map Grid.toRows)
private def box17503_14_gram1112_run24 : Option (Grid 11) := box17503_14_gram1112_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1112_run24_eq : (box17503_14_gram1112_run16.bind (run row17503Orientation.signs 8 0x618086306130861063106194608460528671657164806120519861946052)) = box17503_14_gram1112_run24 := by decide +kernel

private def box17503_14_gram1112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1112_run24.bind (run row17503Orientation.signs 7 0x6180863061308610631061946084))).map Grid.toRows)
private def box17503_14_gram1112_run32 : Option (Grid 11) := box17503_14_gram1112_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1112_run32_eq : (box17503_14_gram1112_run24.bind (run row17503Orientation.signs 7 0x6180863061308610631061946084)) = box17503_14_gram1112_run32 := by decide +kernel

private theorem box17503_14_gram1112_run : box17503_14_gram1108_right.bind (run row17503Orientation.signs 39 0x61808630613086106310619460846052867165716480612051986194605286716571215064a961a995a85198619475a1a94164a995a891a850a85198a098718387a184a140a1a981a08190818031) = box17503_14_gram1112_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x61808630613086106310619460846052867165716480612051986194605286716571215064a961a995a85198619475a1a94164a995a891a850a85198a098718387a184a140a1a981a08190818031 box17503_14_gram1112_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x61808630613086106310619460846052867165716480612051986194605286716571215064a961a995a85198619475a1a94164a995a891a850a85198a098 box17503_14_gram1112_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x61808630613086106310619460846052867165716480612051986194605286716571215064a961a995a851986194 box17503_14_gram1112_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x618086306130861063106194608460528671657164806120519861946052 box17503_14_gram1112_run24_eq (box17503_14_gram1112_run32_eq))))

def box17503_14_gram1112 : Tree 11 := .close 39 0x61808630613086106310619460846052867165716480612051986194605286716571215064a961a995a85198619475a1a94164a995a891a850a85198a098718387a184a140a1a981a08190818031
private theorem box17503_14_gram1112_checked : box17503_14_gram1112.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1108_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1112_run (by decide +kernel)

def box17503_14_gram1108 : Tree 11 := .split 10 0x619464a995a895a39381a371a94191a8718387a1 1 8 (140773561118213) box17503_14_gram1109 box17503_14_gram1112
private theorem box17503_14_gram1108_checked : box17503_14_gram1108.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1107_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1108_run box17503_14_gram1108_left_eq box17503_14_gram1108_right_eq box17503_14_gram1109_checked box17503_14_gram1112_checked

private def box17503_14_gram1113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1107_right.bind (run row17503Orientation.signs 1 0xa941))).map Grid.toRows)
private def box17503_14_gram1113_run0 : Option (Grid 11) := box17503_14_gram1113_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1113_run0_eq : (box17503_14_gram1107_right.bind (run row17503Orientation.signs 1 0xa941)) = box17503_14_gram1113_run0 := by decide +kernel

private theorem box17503_14_gram1113_run : box17503_14_gram1107_right.bind (run row17503Orientation.signs 1 0xa941) = box17503_14_gram1113_run0 :=
  box17503_14_gram1113_run0_eq

private def box17503_14_gram1113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1113_run0 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1113_left : Option (Grid 11) := box17503_14_gram1113_leftRows.map Grid.ofRows
private theorem box17503_14_gram1113_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1113_run0 0 0 1 8 (140773561118213) false = box17503_14_gram1113_left := by decide +kernel

private def box17503_14_gram1113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1113_run0 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1113_right : Option (Grid 11) := box17503_14_gram1113_rightRows.map Grid.ofRows
private theorem box17503_14_gram1113_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1113_run0 0 0 1 8 (140773561118213) true = box17503_14_gram1113_right := by decide +kernel

private def box17503_14_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1113_left.bind (run row17503Orientation.signs 8 0x905292a121a0a28582a042a0a28582a0a943954360524381a25151a850a884a1a3819381a08190818031))).map Grid.toRows)
private def box17503_14_gram1114_run0 : Option (Grid 11) := box17503_14_gram1114_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1114_run0_eq : (box17503_14_gram1113_left.bind (run row17503Orientation.signs 8 0x905292a121a0a28582a042a0a28582a0a943954360524381a25151a850a884a1a3819381a08190818031)) = box17503_14_gram1114_run0 := by decide +kernel

private def box17503_14_gram1114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1114_run0.bind (run row17503Orientation.signs 8 0x905292a121a0a28582a042a0a28582a0a943954360524381a251))).map Grid.toRows)
private def box17503_14_gram1114_run8 : Option (Grid 11) := box17503_14_gram1114_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1114_run8_eq : (box17503_14_gram1114_run0.bind (run row17503Orientation.signs 8 0x905292a121a0a28582a042a0a28582a0a943954360524381a251)) = box17503_14_gram1114_run8 := by decide +kernel

private def box17503_14_gram1114_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1114_run8.bind (run row17503Orientation.signs 5 0x905292a121a0a28582a0))).map Grid.toRows)
private def box17503_14_gram1114_run16 : Option (Grid 11) := box17503_14_gram1114_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1114_run16_eq : (box17503_14_gram1114_run8.bind (run row17503Orientation.signs 5 0x905292a121a0a28582a0)) = box17503_14_gram1114_run16 := by decide +kernel

private theorem box17503_14_gram1114_run : box17503_14_gram1113_left.bind (run row17503Orientation.signs 21 0x905292a121a0a28582a042a0a28582a0a943954360524381a25151a850a884a1a3819381a08190818031) = box17503_14_gram1114_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x905292a121a0a28582a042a0a28582a0a943954360524381a25151a850a884a1a3819381a08190818031 box17503_14_gram1114_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x905292a121a0a28582a042a0a28582a0a943954360524381a251 box17503_14_gram1114_run8_eq (box17503_14_gram1114_run16_eq))

private def box17503_14_gram1114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1114_run16 0 0 1 10 (145188335813993) false).map Grid.toRows)
private def box17503_14_gram1114_left : Option (Grid 11) := box17503_14_gram1114_leftRows.map Grid.ofRows
private theorem box17503_14_gram1114_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1114_run16 0 0 1 10 (145188335813993) false = box17503_14_gram1114_left := by decide +kernel

private def box17503_14_gram1114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1114_run16 0 0 1 10 (145188335813993) true).map Grid.toRows)
private def box17503_14_gram1114_right : Option (Grid 11) := box17503_14_gram1114_rightRows.map Grid.ofRows
private theorem box17503_14_gram1114_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1114_run16 0 0 1 10 (145188335813993) true = box17503_14_gram1114_right := by decide +kernel

private def box17503_14_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1114_left.bind (run row17503Orientation.signs 8 0xa9419140a9204098a28590a2905292a14081a94182a021a09180905284a192a1a081))).map Grid.toRows)
private def box17503_14_gram1115_run0 : Option (Grid 11) := box17503_14_gram1115_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1115_run0_eq : (box17503_14_gram1114_left.bind (run row17503Orientation.signs 8 0xa9419140a9204098a28590a2905292a14081a94182a021a09180905284a192a1a081)) = box17503_14_gram1115_run0 := by decide +kernel

private def box17503_14_gram1115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1115_run0.bind (run row17503Orientation.signs 8 0xa9419140a9204098a28590a2905292a14081))).map Grid.toRows)
private def box17503_14_gram1115_run8 : Option (Grid 11) := box17503_14_gram1115_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1115_run8_eq : (box17503_14_gram1115_run0.bind (run row17503Orientation.signs 8 0xa9419140a9204098a28590a2905292a14081)) = box17503_14_gram1115_run8 := by decide +kernel

private def box17503_14_gram1115_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1115_run8.bind (run row17503Orientation.signs 1 0xa941))).map Grid.toRows)
private def box17503_14_gram1115_run16 : Option (Grid 11) := box17503_14_gram1115_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1115_run16_eq : (box17503_14_gram1115_run8.bind (run row17503Orientation.signs 1 0xa941)) = box17503_14_gram1115_run16 := by decide +kernel

private theorem box17503_14_gram1115_run : box17503_14_gram1114_left.bind (run row17503Orientation.signs 17 0xa9419140a9204098a28590a2905292a14081a94182a021a09180905284a192a1a081) = box17503_14_gram1115_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa9419140a9204098a28590a2905292a14081a94182a021a09180905284a192a1a081 box17503_14_gram1115_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa9419140a9204098a28590a2905292a14081 box17503_14_gram1115_run8_eq (box17503_14_gram1115_run16_eq))

def box17503_14_gram1115 : Tree 11 := .close 17 0xa9419140a9204098a28590a2905292a14081a94182a021a09180905284a192a1a081
private theorem box17503_14_gram1115_checked : box17503_14_gram1115.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1114_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1115_run (by decide +kernel)

private def box17503_14_gram1116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1114_right.bind (run row17503Orientation.signs 8 0x806464538692609263728652905260524052504254a192a140a143816571a27172617251a941652121a08490918082403240612032a94296a28591a46194a9436592a09250929052605275a192a142a1938143819081a94182a021a06480918095a853a851a850a886a791a47183a9439543905287a184a154a192a140a1a381a0819180))).map Grid.toRows)
private def box17503_14_gram1116_run0 : Option (Grid 11) := box17503_14_gram1116_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1116_run0_eq : (box17503_14_gram1114_right.bind (run row17503Orientation.signs 8 0x806464538692609263728652905260524052504254a192a140a143816571a27172617251a941652121a08490918082403240612032a94296a28591a46194a9436592a09250929052605275a192a142a1938143819081a94182a021a06480918095a853a851a850a886a791a47183a9439543905287a184a154a192a140a1a381a0819180)) = box17503_14_gram1116_run0 := by decide +kernel

private def box17503_14_gram1116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1116_run0.bind (run row17503Orientation.signs 8 0x806464538692609263728652905260524052504254a192a140a143816571a27172617251a941652121a08490918082403240612032a94296a28591a46194a9436592a09250929052605275a192a142a1938143819081a94182a021a06480918095a853a851a850a886a791a47183a94395439052))).map Grid.toRows)
private def box17503_14_gram1116_run8 : Option (Grid 11) := box17503_14_gram1116_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1116_run8_eq : (box17503_14_gram1116_run0.bind (run row17503Orientation.signs 8 0x806464538692609263728652905260524052504254a192a140a143816571a27172617251a941652121a08490918082403240612032a94296a28591a46194a9436592a09250929052605275a192a142a1938143819081a94182a021a06480918095a853a851a850a886a791a47183a94395439052)) = box17503_14_gram1116_run8 := by decide +kernel

private def box17503_14_gram1116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1116_run8.bind (run row17503Orientation.signs 8 0x806464538692609263728652905260524052504254a192a140a143816571a27172617251a941652121a08490918082403240612032a94296a28591a46194a9436592a09250929052605275a192a142a1938143819081a94182a021a06480918095a853a8))).map Grid.toRows)
private def box17503_14_gram1116_run16 : Option (Grid 11) := box17503_14_gram1116_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1116_run16_eq : (box17503_14_gram1116_run8.bind (run row17503Orientation.signs 8 0x806464538692609263728652905260524052504254a192a140a143816571a27172617251a941652121a08490918082403240612032a94296a28591a46194a9436592a09250929052605275a192a142a1938143819081a94182a021a06480918095a853a8)) = box17503_14_gram1116_run16 := by decide +kernel

private def box17503_14_gram1116_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1116_run16.bind (run row17503Orientation.signs 8 0x806464538692609263728652905260524052504254a192a140a143816571a27172617251a941652121a08490918082403240612032a94296a28591a46194a9436592a09250929052605275a192a142a193814381))).map Grid.toRows)
private def box17503_14_gram1116_run24 : Option (Grid 11) := box17503_14_gram1116_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1116_run24_eq : (box17503_14_gram1116_run16.bind (run row17503Orientation.signs 8 0x806464538692609263728652905260524052504254a192a140a143816571a27172617251a941652121a08490918082403240612032a94296a28591a46194a9436592a09250929052605275a192a142a193814381)) = box17503_14_gram1116_run24 := by decide +kernel

private def box17503_14_gram1116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1116_run24.bind (run row17503Orientation.signs 8 0x806464538692609263728652905260524052504254a192a140a143816571a27172617251a941652121a08490918082403240612032a94296a28591a46194a9436592a092))).map Grid.toRows)
private def box17503_14_gram1116_run32 : Option (Grid 11) := box17503_14_gram1116_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1116_run32_eq : (box17503_14_gram1116_run24.bind (run row17503Orientation.signs 8 0x806464538692609263728652905260524052504254a192a140a143816571a27172617251a941652121a08490918082403240612032a94296a28591a46194a9436592a092)) = box17503_14_gram1116_run32 := by decide +kernel

private def box17503_14_gram1116_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1116_run32.bind (run row17503Orientation.signs 8 0x806464538692609263728652905260524052504254a192a140a143816571a27172617251a941652121a084909180824032406120))).map Grid.toRows)
private def box17503_14_gram1116_run40 : Option (Grid 11) := box17503_14_gram1116_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1116_run40_eq : (box17503_14_gram1116_run32.bind (run row17503Orientation.signs 8 0x806464538692609263728652905260524052504254a192a140a143816571a27172617251a941652121a084909180824032406120)) = box17503_14_gram1116_run40 := by decide +kernel

private def box17503_14_gram1116_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1116_run40.bind (run row17503Orientation.signs 8 0x806464538692609263728652905260524052504254a192a140a143816571a27172617251))).map Grid.toRows)
private def box17503_14_gram1116_run48 : Option (Grid 11) := box17503_14_gram1116_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1116_run48_eq : (box17503_14_gram1116_run40.bind (run row17503Orientation.signs 8 0x806464538692609263728652905260524052504254a192a140a143816571a27172617251)) = box17503_14_gram1116_run48 := by decide +kernel

private def box17503_14_gram1116_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1116_run48.bind (run row17503Orientation.signs 8 0x8064645386926092637286529052605240525042))).map Grid.toRows)
private def box17503_14_gram1116_run56 : Option (Grid 11) := box17503_14_gram1116_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1116_run56_eq : (box17503_14_gram1116_run48.bind (run row17503Orientation.signs 8 0x8064645386926092637286529052605240525042)) = box17503_14_gram1116_run56 := by decide +kernel

private def box17503_14_gram1116_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1116_run56.bind (run row17503Orientation.signs 2 0x80646453))).map Grid.toRows)
private def box17503_14_gram1116_run64 : Option (Grid 11) := box17503_14_gram1116_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1116_run64_eq : (box17503_14_gram1116_run56.bind (run row17503Orientation.signs 2 0x80646453)) = box17503_14_gram1116_run64 := by decide +kernel

private theorem box17503_14_gram1116_run : box17503_14_gram1114_right.bind (run row17503Orientation.signs 66 0x806464538692609263728652905260524052504254a192a140a143816571a27172617251a941652121a08490918082403240612032a94296a28591a46194a9436592a09250929052605275a192a142a1938143819081a94182a021a06480918095a853a851a850a886a791a47183a9439543905287a184a154a192a140a1a381a0819180) = box17503_14_gram1116_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0x806464538692609263728652905260524052504254a192a140a143816571a27172617251a941652121a08490918082403240612032a94296a28591a46194a9436592a09250929052605275a192a142a1938143819081a94182a021a06480918095a853a851a850a886a791a47183a9439543905287a184a154a192a140a1a381a0819180 box17503_14_gram1116_run0_eq (run_from_eq row17503Orientation.signs 8 50 0x806464538692609263728652905260524052504254a192a140a143816571a27172617251a941652121a08490918082403240612032a94296a28591a46194a9436592a09250929052605275a192a142a1938143819081a94182a021a06480918095a853a851a850a886a791a47183a94395439052 box17503_14_gram1116_run8_eq (run_from_eq row17503Orientation.signs 8 42 0x806464538692609263728652905260524052504254a192a140a143816571a27172617251a941652121a08490918082403240612032a94296a28591a46194a9436592a09250929052605275a192a142a1938143819081a94182a021a06480918095a853a8 box17503_14_gram1116_run16_eq (run_from_eq row17503Orientation.signs 8 34 0x806464538692609263728652905260524052504254a192a140a143816571a27172617251a941652121a08490918082403240612032a94296a28591a46194a9436592a09250929052605275a192a142a193814381 box17503_14_gram1116_run24_eq (run_from_eq row17503Orientation.signs 8 26 0x806464538692609263728652905260524052504254a192a140a143816571a27172617251a941652121a08490918082403240612032a94296a28591a46194a9436592a092 box17503_14_gram1116_run32_eq (run_from_eq row17503Orientation.signs 8 18 0x806464538692609263728652905260524052504254a192a140a143816571a27172617251a941652121a084909180824032406120 box17503_14_gram1116_run40_eq (run_from_eq row17503Orientation.signs 8 10 0x806464538692609263728652905260524052504254a192a140a143816571a27172617251 box17503_14_gram1116_run48_eq (run_from_eq row17503Orientation.signs 8 2 0x8064645386926092637286529052605240525042 box17503_14_gram1116_run56_eq (box17503_14_gram1116_run64_eq))))))))

def box17503_14_gram1116 : Tree 11 := .close 66 0x806464538692609263728652905260524052504254a192a140a143816571a27172617251a941652121a08490918082403240612032a94296a28591a46194a9436592a09250929052605275a192a142a1938143819081a94182a021a06480918095a853a851a850a886a791a47183a9439543905287a184a154a192a140a1a381a0819180
private theorem box17503_14_gram1116_checked : box17503_14_gram1116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1114_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1116_run (by decide +kernel)

def box17503_14_gram1114 : Tree 11 := .split 21 0x905292a121a0a28582a042a0a28582a0a943954360524381a25151a850a884a1a3819381a08190818031 1 10 (145188335813993) box17503_14_gram1115 box17503_14_gram1116
private theorem box17503_14_gram1114_checked : box17503_14_gram1114.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1113_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1114_run box17503_14_gram1114_left_eq box17503_14_gram1114_right_eq box17503_14_gram1115_checked box17503_14_gram1116_checked

private def box17503_14_gram1117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1113_right.bind (run row17503Orientation.signs 8 0x519895a895a360527451a941849075a891a850a8519886a795a3718387a1a3819381a08190818031))).map Grid.toRows)
private def box17503_14_gram1117_run0 : Option (Grid 11) := box17503_14_gram1117_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1117_run0_eq : (box17503_14_gram1113_right.bind (run row17503Orientation.signs 8 0x519895a895a360527451a941849075a891a850a8519886a795a3718387a1a3819381a08190818031)) = box17503_14_gram1117_run0 := by decide +kernel

private def box17503_14_gram1117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1117_run0.bind (run row17503Orientation.signs 8 0x519895a895a360527451a941849075a891a850a8519886a7))).map Grid.toRows)
private def box17503_14_gram1117_run8 : Option (Grid 11) := box17503_14_gram1117_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1117_run8_eq : (box17503_14_gram1117_run0.bind (run row17503Orientation.signs 8 0x519895a895a360527451a941849075a891a850a8519886a7)) = box17503_14_gram1117_run8 := by decide +kernel

private def box17503_14_gram1117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1117_run8.bind (run row17503Orientation.signs 4 0x519895a895a36052))).map Grid.toRows)
private def box17503_14_gram1117_run16 : Option (Grid 11) := box17503_14_gram1117_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1117_run16_eq : (box17503_14_gram1117_run8.bind (run row17503Orientation.signs 4 0x519895a895a36052)) = box17503_14_gram1117_run16 := by decide +kernel

private theorem box17503_14_gram1117_run : box17503_14_gram1113_right.bind (run row17503Orientation.signs 20 0x519895a895a360527451a941849075a891a850a8519886a795a3718387a1a3819381a08190818031) = box17503_14_gram1117_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x519895a895a360527451a941849075a891a850a8519886a795a3718387a1a3819381a08190818031 box17503_14_gram1117_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x519895a895a360527451a941849075a891a850a8519886a7 box17503_14_gram1117_run8_eq (box17503_14_gram1117_run16_eq))

private def box17503_14_gram1117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1117_run16 0 0 1 10 (145188335813993) false).map Grid.toRows)
private def box17503_14_gram1117_left : Option (Grid 11) := box17503_14_gram1117_leftRows.map Grid.ofRows
private theorem box17503_14_gram1117_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1117_run16 0 0 1 10 (145188335813993) false = box17503_14_gram1117_left := by decide +kernel

private def box17503_14_gram1117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1117_run16 0 0 1 10 (145188335813993) true).map Grid.toRows)
private def box17503_14_gram1117_right : Option (Grid 11) := box17503_14_gram1117_rightRows.map Grid.ofRows
private theorem box17503_14_gram1117_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1117_run16 0 0 1 10 (145188335813993) true = box17503_14_gram1117_right := by decide +kernel

private def box17503_14_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1117_left.bind (run row17503Orientation.signs 8 0x4096907660846052405250428671657142516480612042766194605297a19781867165717251703121a0648061207296a28561947183605292a1a25182a021a064a950a887a597a175a184a174a154a170a140a1a081a251a941))).map Grid.toRows)
private def box17503_14_gram1118_run0 : Option (Grid 11) := box17503_14_gram1118_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1118_run0_eq : (box17503_14_gram1117_left.bind (run row17503Orientation.signs 8 0x4096907660846052405250428671657142516480612042766194605297a19781867165717251703121a0648061207296a28561947183605292a1a25182a021a064a950a887a597a175a184a174a154a170a140a1a081a251a941)) = box17503_14_gram1118_run0 := by decide +kernel

private def box17503_14_gram1118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1118_run0.bind (run row17503Orientation.signs 8 0x4096907660846052405250428671657142516480612042766194605297a19781867165717251703121a0648061207296a28561947183605292a1a25182a021a064a950a887a597a175a1))).map Grid.toRows)
private def box17503_14_gram1118_run8 : Option (Grid 11) := box17503_14_gram1118_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1118_run8_eq : (box17503_14_gram1118_run0.bind (run row17503Orientation.signs 8 0x4096907660846052405250428671657142516480612042766194605297a19781867165717251703121a0648061207296a28561947183605292a1a25182a021a064a950a887a597a175a1)) = box17503_14_gram1118_run8 := by decide +kernel

private def box17503_14_gram1118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1118_run8.bind (run row17503Orientation.signs 8 0x4096907660846052405250428671657142516480612042766194605297a19781867165717251703121a0648061207296a28561947183605292a1))).map Grid.toRows)
private def box17503_14_gram1118_run16 : Option (Grid 11) := box17503_14_gram1118_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1118_run16_eq : (box17503_14_gram1118_run8.bind (run row17503Orientation.signs 8 0x4096907660846052405250428671657142516480612042766194605297a19781867165717251703121a0648061207296a28561947183605292a1)) = box17503_14_gram1118_run16 := by decide +kernel

private def box17503_14_gram1118_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1118_run16.bind (run row17503Orientation.signs 8 0x4096907660846052405250428671657142516480612042766194605297a19781867165717251703121a0))).map Grid.toRows)
private def box17503_14_gram1118_run24 : Option (Grid 11) := box17503_14_gram1118_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1118_run24_eq : (box17503_14_gram1118_run16.bind (run row17503Orientation.signs 8 0x4096907660846052405250428671657142516480612042766194605297a19781867165717251703121a0)) = box17503_14_gram1118_run24 := by decide +kernel

private def box17503_14_gram1118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1118_run24.bind (run row17503Orientation.signs 8 0x4096907660846052405250428671657142516480612042766194))).map Grid.toRows)
private def box17503_14_gram1118_run32 : Option (Grid 11) := box17503_14_gram1118_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1118_run32_eq : (box17503_14_gram1118_run24.bind (run row17503Orientation.signs 8 0x4096907660846052405250428671657142516480612042766194)) = box17503_14_gram1118_run32 := by decide +kernel

private def box17503_14_gram1118_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1118_run32.bind (run row17503Orientation.signs 5 0x40969076608460524052))).map Grid.toRows)
private def box17503_14_gram1118_run40 : Option (Grid 11) := box17503_14_gram1118_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1118_run40_eq : (box17503_14_gram1118_run32.bind (run row17503Orientation.signs 5 0x40969076608460524052)) = box17503_14_gram1118_run40 := by decide +kernel

private theorem box17503_14_gram1118_run : box17503_14_gram1117_left.bind (run row17503Orientation.signs 45 0x4096907660846052405250428671657142516480612042766194605297a19781867165717251703121a0648061207296a28561947183605292a1a25182a021a064a950a887a597a175a184a174a154a170a140a1a081a251a941) = box17503_14_gram1118_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x4096907660846052405250428671657142516480612042766194605297a19781867165717251703121a0648061207296a28561947183605292a1a25182a021a064a950a887a597a175a184a174a154a170a140a1a081a251a941 box17503_14_gram1118_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x4096907660846052405250428671657142516480612042766194605297a19781867165717251703121a0648061207296a28561947183605292a1a25182a021a064a950a887a597a175a1 box17503_14_gram1118_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x4096907660846052405250428671657142516480612042766194605297a19781867165717251703121a0648061207296a28561947183605292a1 box17503_14_gram1118_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x4096907660846052405250428671657142516480612042766194605297a19781867165717251703121a0 box17503_14_gram1118_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x4096907660846052405250428671657142516480612042766194 box17503_14_gram1118_run32_eq (box17503_14_gram1118_run40_eq)))))

def box17503_14_gram1118 : Tree 11 := .close 45 0x4096907660846052405250428671657142516480612042766194605297a19781867165717251703121a0648061207296a28561947183605292a1a25182a021a064a950a887a597a175a184a174a154a170a140a1a081a251a941
private theorem box17503_14_gram1118_checked : box17503_14_gram1118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1117_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1118_run (by decide +kernel)

private def box17503_14_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1117_right.bind (run row17503Orientation.signs 8 0x9062605290816081657186906120619460849062605292a186716571a25164802150519861946084605275a1648091a861a850a8519886a791a4718387a184a140a1a081a031))).map Grid.toRows)
private def box17503_14_gram1119_run0 : Option (Grid 11) := box17503_14_gram1119_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1119_run0_eq : (box17503_14_gram1117_right.bind (run row17503Orientation.signs 8 0x9062605290816081657186906120619460849062605292a186716571a25164802150519861946084605275a1648091a861a850a8519886a791a4718387a184a140a1a081a031)) = box17503_14_gram1119_run0 := by decide +kernel

private def box17503_14_gram1119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1119_run0.bind (run row17503Orientation.signs 8 0x9062605290816081657186906120619460849062605292a186716571a25164802150519861946084605275a1648091a861a850a85198))).map Grid.toRows)
private def box17503_14_gram1119_run8 : Option (Grid 11) := box17503_14_gram1119_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1119_run8_eq : (box17503_14_gram1119_run0.bind (run row17503Orientation.signs 8 0x9062605290816081657186906120619460849062605292a186716571a25164802150519861946084605275a1648091a861a850a85198)) = box17503_14_gram1119_run8 := by decide +kernel

private def box17503_14_gram1119_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1119_run8.bind (run row17503Orientation.signs 8 0x9062605290816081657186906120619460849062605292a186716571a2516480215051986194))).map Grid.toRows)
private def box17503_14_gram1119_run16 : Option (Grid 11) := box17503_14_gram1119_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1119_run16_eq : (box17503_14_gram1119_run8.bind (run row17503Orientation.signs 8 0x9062605290816081657186906120619460849062605292a186716571a2516480215051986194)) = box17503_14_gram1119_run16 := by decide +kernel

private def box17503_14_gram1119_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1119_run16.bind (run row17503Orientation.signs 8 0x90626052908160816571869061206194608490626052))).map Grid.toRows)
private def box17503_14_gram1119_run24 : Option (Grid 11) := box17503_14_gram1119_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1119_run24_eq : (box17503_14_gram1119_run16.bind (run row17503Orientation.signs 8 0x90626052908160816571869061206194608490626052)) = box17503_14_gram1119_run24 := by decide +kernel

private def box17503_14_gram1119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1119_run24.bind (run row17503Orientation.signs 3 0x906260529081))).map Grid.toRows)
private def box17503_14_gram1119_run32 : Option (Grid 11) := box17503_14_gram1119_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1119_run32_eq : (box17503_14_gram1119_run24.bind (run row17503Orientation.signs 3 0x906260529081)) = box17503_14_gram1119_run32 := by decide +kernel

private theorem box17503_14_gram1119_run : box17503_14_gram1117_right.bind (run row17503Orientation.signs 35 0x9062605290816081657186906120619460849062605292a186716571a25164802150519861946084605275a1648091a861a850a8519886a791a4718387a184a140a1a081a031) = box17503_14_gram1119_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x9062605290816081657186906120619460849062605292a186716571a25164802150519861946084605275a1648091a861a850a8519886a791a4718387a184a140a1a081a031 box17503_14_gram1119_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x9062605290816081657186906120619460849062605292a186716571a25164802150519861946084605275a1648091a861a850a85198 box17503_14_gram1119_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x9062605290816081657186906120619460849062605292a186716571a2516480215051986194 box17503_14_gram1119_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x90626052908160816571869061206194608490626052 box17503_14_gram1119_run24_eq (box17503_14_gram1119_run32_eq))))

def box17503_14_gram1119 : Tree 11 := .close 35 0x9062605290816081657186906120619460849062605292a186716571a25164802150519861946084605275a1648091a861a850a8519886a791a4718387a184a140a1a081a031
private theorem box17503_14_gram1119_checked : box17503_14_gram1119.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1117_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1119_run (by decide +kernel)

def box17503_14_gram1117 : Tree 11 := .split 20 0x519895a895a360527451a941849075a891a850a8519886a795a3718387a1a3819381a08190818031 1 10 (145188335813993) box17503_14_gram1118 box17503_14_gram1119
private theorem box17503_14_gram1117_checked : box17503_14_gram1117.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1113_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1117_run box17503_14_gram1117_left_eq box17503_14_gram1117_right_eq box17503_14_gram1118_checked box17503_14_gram1119_checked

def box17503_14_gram1113 : Tree 11 := .split 1 0xa941 1 8 (140773561118213) box17503_14_gram1114 box17503_14_gram1117
private theorem box17503_14_gram1113_checked : box17503_14_gram1113.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1107_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1113_run box17503_14_gram1113_left_eq box17503_14_gram1113_right_eq box17503_14_gram1114_checked box17503_14_gram1117_checked

def box17503_14_gram1107 : Tree 11 := .split 16 0x5043438153a854a1a371903191a851a891a451a4718387a184a140a1a081a031 8 10 (-114367572421611) box17503_14_gram1108 box17503_14_gram1113
private theorem box17503_14_gram1107_checked : box17503_14_gram1107.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1093_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1107_run box17503_14_gram1107_left_eq box17503_14_gram1107_right_eq box17503_14_gram1108_checked box17503_14_gram1113_checked

def box17503_14_gram1093 : Tree 11 := .split 1 0x9381 1 10 (139024183135517) box17503_14_gram1094 box17503_14_gram1107
theorem box17503_14_gram1093_checked : box17503_14_gram1093.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1079_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1093_run box17503_14_gram1093_left_eq box17503_14_gram1093_right_eq box17503_14_gram1094_checked box17503_14_gram1107_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1123_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_10_gram1124_run0 : Option (Grid 11) := box17503_10_gram1124_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1124_run0_eq : (box17503_10_gram1123_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_10_gram1124_run0 := by decide +kernel

private theorem box17503_10_gram1124_run : box17503_10_gram1123_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_10_gram1124_run0 :=
  box17503_10_gram1124_run0_eq

private def box17503_10_gram1124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1124_run0 0 0 8 10 (-73693011649734) false).map Grid.toRows)
private def box17503_10_gram1124_left : Option (Grid 11) := box17503_10_gram1124_leftRows.map Grid.ofRows
private theorem box17503_10_gram1124_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1124_run0 0 0 8 10 (-73693011649734) false = box17503_10_gram1124_left := by decide +kernel

private def box17503_10_gram1124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1124_run0 0 0 8 10 (-73693011649734) true).map Grid.toRows)
private def box17503_10_gram1124_right : Option (Grid 11) := box17503_10_gram1124_rightRows.map Grid.ofRows
private theorem box17503_10_gram1124_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1124_run0 0 0 8 10 (-73693011649734) true = box17503_10_gram1124_right := by decide +kernel

private theorem box17503_10_gram1125_run : box17503_10_gram1124_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1124_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1124_left

private def box17503_10_gram1125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1124_left 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram1125_left : Option (Grid 11) := box17503_10_gram1125_leftRows.map Grid.ofRows
private theorem box17503_10_gram1125_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1124_left 0 0 1 8 (126034387028458) false = box17503_10_gram1125_left := by decide +kernel

private def box17503_10_gram1125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1124_left 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram1125_right : Option (Grid 11) := box17503_10_gram1125_rightRows.map Grid.ofRows
private theorem box17503_10_gram1125_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1124_left 0 0 1 8 (126034387028458) true = box17503_10_gram1125_right := by decide +kernel

private def box17503_10_gram1126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1125_left.bind (run row17503Orientation.signs 8 0x51a85183a08153a8a083a38187318031))).map Grid.toRows)
private def box17503_10_gram1126_run0 : Option (Grid 11) := box17503_10_gram1126_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1126_run0_eq : (box17503_10_gram1125_left.bind (run row17503Orientation.signs 8 0x51a85183a08153a8a083a38187318031)) = box17503_10_gram1126_run0 := by decide +kernel

private theorem box17503_10_gram1126_run : box17503_10_gram1125_left.bind (run row17503Orientation.signs 8 0x51a85183a08153a8a083a38187318031) = box17503_10_gram1126_run0 :=
  box17503_10_gram1126_run0_eq

private def box17503_10_gram1126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1126_run0 0 0 1 10 (111268983051703) false).map Grid.toRows)
private def box17503_10_gram1126_left : Option (Grid 11) := box17503_10_gram1126_leftRows.map Grid.ofRows
private theorem box17503_10_gram1126_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1126_run0 0 0 1 10 (111268983051703) false = box17503_10_gram1126_left := by decide +kernel

private def box17503_10_gram1126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1126_run0 0 0 1 10 (111268983051703) true).map Grid.toRows)
private def box17503_10_gram1126_right : Option (Grid 11) := box17503_10_gram1126_rightRows.map Grid.ofRows
private theorem box17503_10_gram1126_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1126_run0 0 0 1 10 (111268983051703) true = box17503_10_gram1126_right := by decide +kernel

private def box17503_10_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1126_left.bind (run row17503Orientation.signs 8 0x9276728592a1978182a021a0a98075a8a087a28587a182a0a285918487a384a182a1a381a081a251))).map Grid.toRows)
private def box17503_10_gram1127_run0 : Option (Grid 11) := box17503_10_gram1127_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1127_run0_eq : (box17503_10_gram1126_left.bind (run row17503Orientation.signs 8 0x9276728592a1978182a021a0a98075a8a087a28587a182a0a285918487a384a182a1a381a081a251)) = box17503_10_gram1127_run0 := by decide +kernel

private def box17503_10_gram1127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1127_run0.bind (run row17503Orientation.signs 8 0x9276728592a1978182a021a0a98075a8a087a28587a182a0))).map Grid.toRows)
private def box17503_10_gram1127_run8 : Option (Grid 11) := box17503_10_gram1127_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1127_run8_eq : (box17503_10_gram1127_run0.bind (run row17503Orientation.signs 8 0x9276728592a1978182a021a0a98075a8a087a28587a182a0)) = box17503_10_gram1127_run8 := by decide +kernel

private def box17503_10_gram1127_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1127_run8.bind (run row17503Orientation.signs 4 0x9276728592a19781))).map Grid.toRows)
private def box17503_10_gram1127_run16 : Option (Grid 11) := box17503_10_gram1127_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1127_run16_eq : (box17503_10_gram1127_run8.bind (run row17503Orientation.signs 4 0x9276728592a19781)) = box17503_10_gram1127_run16 := by decide +kernel

private theorem box17503_10_gram1127_run : box17503_10_gram1126_left.bind (run row17503Orientation.signs 20 0x9276728592a1978182a021a0a98075a8a087a28587a182a0a285918487a384a182a1a381a081a251) = box17503_10_gram1127_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x9276728592a1978182a021a0a98075a8a087a28587a182a0a285918487a384a182a1a381a081a251 box17503_10_gram1127_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x9276728592a1978182a021a0a98075a8a087a28587a182a0 box17503_10_gram1127_run8_eq (box17503_10_gram1127_run16_eq))

def box17503_10_gram1127 : Tree 11 := .close 20 0x9276728592a1978182a021a0a98075a8a087a28587a182a0a285918487a384a182a1a381a081a251
private theorem box17503_10_gram1127_checked : box17503_10_gram1127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1126_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1127_run (by decide +kernel)

private def box17503_10_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1126_right.bind (run row17503Orientation.signs 8 0x93212130321021a99276a2857285918475a1a98197819381873184a082a075a8a0879184718387a14081a25184a051a887a384a1a3814081))).map Grid.toRows)
private def box17503_10_gram1128_run0 : Option (Grid 11) := box17503_10_gram1128_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1128_run0_eq : (box17503_10_gram1126_right.bind (run row17503Orientation.signs 8 0x93212130321021a99276a2857285918475a1a98197819381873184a082a075a8a0879184718387a14081a25184a051a887a384a1a3814081)) = box17503_10_gram1128_run0 := by decide +kernel

private def box17503_10_gram1128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1128_run0.bind (run row17503Orientation.signs 8 0x93212130321021a99276a2857285918475a1a98197819381873184a082a075a8a0879184718387a1))).map Grid.toRows)
private def box17503_10_gram1128_run8 : Option (Grid 11) := box17503_10_gram1128_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1128_run8_eq : (box17503_10_gram1128_run0.bind (run row17503Orientation.signs 8 0x93212130321021a99276a2857285918475a1a98197819381873184a082a075a8a0879184718387a1)) = box17503_10_gram1128_run8 := by decide +kernel

private def box17503_10_gram1128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1128_run8.bind (run row17503Orientation.signs 8 0x93212130321021a99276a2857285918475a1a98197819381))).map Grid.toRows)
private def box17503_10_gram1128_run16 : Option (Grid 11) := box17503_10_gram1128_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1128_run16_eq : (box17503_10_gram1128_run8.bind (run row17503Orientation.signs 8 0x93212130321021a99276a2857285918475a1a98197819381)) = box17503_10_gram1128_run16 := by decide +kernel

private def box17503_10_gram1128_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1128_run16.bind (run row17503Orientation.signs 4 0x93212130321021a9))).map Grid.toRows)
private def box17503_10_gram1128_run24 : Option (Grid 11) := box17503_10_gram1128_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1128_run24_eq : (box17503_10_gram1128_run16.bind (run row17503Orientation.signs 4 0x93212130321021a9)) = box17503_10_gram1128_run24 := by decide +kernel

private theorem box17503_10_gram1128_run : box17503_10_gram1126_right.bind (run row17503Orientation.signs 28 0x93212130321021a99276a2857285918475a1a98197819381873184a082a075a8a0879184718387a14081a25184a051a887a384a1a3814081) = box17503_10_gram1128_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x93212130321021a99276a2857285918475a1a98197819381873184a082a075a8a0879184718387a14081a25184a051a887a384a1a3814081 box17503_10_gram1128_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x93212130321021a99276a2857285918475a1a98197819381873184a082a075a8a0879184718387a1 box17503_10_gram1128_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x93212130321021a99276a2857285918475a1a98197819381 box17503_10_gram1128_run16_eq (box17503_10_gram1128_run24_eq)))

def box17503_10_gram1128 : Tree 11 := .close 28 0x93212130321021a99276a2857285918475a1a98197819381873184a082a075a8a0879184718387a14081a25184a051a887a384a1a3814081
private theorem box17503_10_gram1128_checked : box17503_10_gram1128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1126_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1128_run (by decide +kernel)

def box17503_10_gram1126 : Tree 11 := .split 8 0x51a85183a08153a8a083a38187318031 1 10 (111268983051703) box17503_10_gram1127 box17503_10_gram1128
private theorem box17503_10_gram1126_checked : box17503_10_gram1126.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1125_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1126_run box17503_10_gram1126_left_eq box17503_10_gram1126_right_eq box17503_10_gram1127_checked box17503_10_gram1128_checked

private def box17503_10_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1125_right.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_10_gram1129_run0 : Option (Grid 11) := box17503_10_gram1129_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1129_run0_eq : (box17503_10_gram1125_right.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_10_gram1129_run0 := by decide +kernel

private theorem box17503_10_gram1129_run : box17503_10_gram1125_right.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_10_gram1129_run0 :=
  box17503_10_gram1129_run0_eq

private def box17503_10_gram1129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1129_run0 0 0 1 10 (111268983051703) false).map Grid.toRows)
private def box17503_10_gram1129_left : Option (Grid 11) := box17503_10_gram1129_leftRows.map Grid.ofRows
private theorem box17503_10_gram1129_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1129_run0 0 0 1 10 (111268983051703) false = box17503_10_gram1129_left := by decide +kernel

private def box17503_10_gram1129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1129_run0 0 0 1 10 (111268983051703) true).map Grid.toRows)
private def box17503_10_gram1129_right : Option (Grid 11) := box17503_10_gram1129_rightRows.map Grid.ofRows
private theorem box17503_10_gram1129_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1129_run0 0 0 1 10 (111268983051703) true = box17503_10_gram1129_right := by decide +kernel

private def box17503_10_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1129_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9819041a92121a09276a2857285918450a2978184a082a050a8a28582a0a0879184708387a175a14081a25175a851a887a384a1a381a081))).map Grid.toRows)
private def box17503_10_gram1130_run0 : Option (Grid 11) := box17503_10_gram1130_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1130_run0_eq : (box17503_10_gram1129_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9819041a92121a09276a2857285918450a2978184a082a050a8a28582a0a0879184708387a175a14081a25175a851a887a384a1a381a081)) = box17503_10_gram1130_run0 := by decide +kernel

private def box17503_10_gram1130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1130_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9819041a92121a09276a2857285918450a2978184a082a050a8a28582a0a0879184708387a175a1))).map Grid.toRows)
private def box17503_10_gram1130_run8 : Option (Grid 11) := box17503_10_gram1130_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1130_run8_eq : (box17503_10_gram1130_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9819041a92121a09276a2857285918450a2978184a082a050a8a28582a0a0879184708387a175a1)) = box17503_10_gram1130_run8 := by decide +kernel

private def box17503_10_gram1130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1130_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9819041a92121a09276a2857285918450a2978184a082a0))).map Grid.toRows)
private def box17503_10_gram1130_run16 : Option (Grid 11) := box17503_10_gram1130_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1130_run16_eq : (box17503_10_gram1130_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9819041a92121a09276a2857285918450a2978184a082a0)) = box17503_10_gram1130_run16 := by decide +kernel

private def box17503_10_gram1130_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1130_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9819041a92121a0))).map Grid.toRows)
private def box17503_10_gram1130_run24 : Option (Grid 11) := box17503_10_gram1130_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1130_run24_eq : (box17503_10_gram1130_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9819041a92121a0)) = box17503_10_gram1130_run24 := by decide +kernel

private theorem box17503_10_gram1130_run : box17503_10_gram1129_left.bind (run row17503Orientation.signs 32 0x809490a2905292a1a9819041a92121a09276a2857285918450a2978184a082a050a8a28582a0a0879184708387a175a14081a25175a851a887a384a1a381a081) = box17503_10_gram1130_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x809490a2905292a1a9819041a92121a09276a2857285918450a2978184a082a050a8a28582a0a0879184708387a175a14081a25175a851a887a384a1a381a081 box17503_10_gram1130_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x809490a2905292a1a9819041a92121a09276a2857285918450a2978184a082a050a8a28582a0a0879184708387a175a1 box17503_10_gram1130_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a1a9819041a92121a09276a2857285918450a2978184a082a0 box17503_10_gram1130_run16_eq (box17503_10_gram1130_run24_eq)))

def box17503_10_gram1130 : Tree 11 := .close 32 0x809490a2905292a1a9819041a92121a09276a2857285918450a2978184a082a050a8a28582a0a0879184708387a175a14081a25175a851a887a384a1a381a081
private theorem box17503_10_gram1130_checked : box17503_10_gram1130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1129_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1130_run (by decide +kernel)

private def box17503_10_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1129_right.bind (run row17503Orientation.signs 4 0x408151a484a1a041))).map Grid.toRows)
private def box17503_10_gram1131_run0 : Option (Grid 11) := box17503_10_gram1131_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1131_run0_eq : (box17503_10_gram1129_right.bind (run row17503Orientation.signs 4 0x408151a484a1a041)) = box17503_10_gram1131_run0 := by decide +kernel

private theorem box17503_10_gram1131_run : box17503_10_gram1129_right.bind (run row17503Orientation.signs 4 0x408151a484a1a041) = box17503_10_gram1131_run0 :=
  box17503_10_gram1131_run0_eq

private def box17503_10_gram1131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1131_run0 0 0 8 10 (-86218335450391) false).map Grid.toRows)
private def box17503_10_gram1131_left : Option (Grid 11) := box17503_10_gram1131_leftRows.map Grid.ofRows
private theorem box17503_10_gram1131_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1131_run0 0 0 8 10 (-86218335450391) false = box17503_10_gram1131_left := by decide +kernel

private def box17503_10_gram1131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1131_run0 0 0 8 10 (-86218335450391) true).map Grid.toRows)
private def box17503_10_gram1131_right : Option (Grid 11) := box17503_10_gram1131_rightRows.map Grid.ofRows
private theorem box17503_10_gram1131_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1131_run0 0 0 8 10 (-86218335450391) true = box17503_10_gram1131_right := by decide +kernel

private def box17503_10_gram1132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1131_left.bind (run row17503Orientation.signs 8 0x72a121a0a285918484a082a042a0a285408184a082a0a28587a182a087a582a575a154a1a25175a853a851a887a3a381a081))).map Grid.toRows)
private def box17503_10_gram1132_run0 : Option (Grid 11) := box17503_10_gram1132_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1132_run0_eq : (box17503_10_gram1131_left.bind (run row17503Orientation.signs 8 0x72a121a0a285918484a082a042a0a285408184a082a0a28587a182a087a582a575a154a1a25175a853a851a887a3a381a081)) = box17503_10_gram1132_run0 := by decide +kernel

private def box17503_10_gram1132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1132_run0.bind (run row17503Orientation.signs 8 0x72a121a0a285918484a082a042a0a285408184a082a0a28587a182a087a582a575a1))).map Grid.toRows)
private def box17503_10_gram1132_run8 : Option (Grid 11) := box17503_10_gram1132_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1132_run8_eq : (box17503_10_gram1132_run0.bind (run row17503Orientation.signs 8 0x72a121a0a285918484a082a042a0a285408184a082a0a28587a182a087a582a575a1)) = box17503_10_gram1132_run8 := by decide +kernel

private def box17503_10_gram1132_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1132_run8.bind (run row17503Orientation.signs 8 0x72a121a0a285918484a082a042a0a2854081))).map Grid.toRows)
private def box17503_10_gram1132_run16 : Option (Grid 11) := box17503_10_gram1132_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1132_run16_eq : (box17503_10_gram1132_run8.bind (run row17503Orientation.signs 8 0x72a121a0a285918484a082a042a0a2854081)) = box17503_10_gram1132_run16 := by decide +kernel

private def box17503_10_gram1132_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1132_run16.bind (run row17503Orientation.signs 1 0x72a1))).map Grid.toRows)
private def box17503_10_gram1132_run24 : Option (Grid 11) := box17503_10_gram1132_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1132_run24_eq : (box17503_10_gram1132_run16.bind (run row17503Orientation.signs 1 0x72a1)) = box17503_10_gram1132_run24 := by decide +kernel

private theorem box17503_10_gram1132_run : box17503_10_gram1131_left.bind (run row17503Orientation.signs 25 0x72a121a0a285918484a082a042a0a285408184a082a0a28587a182a087a582a575a154a1a25175a853a851a887a3a381a081) = box17503_10_gram1132_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x72a121a0a285918484a082a042a0a285408184a082a0a28587a182a087a582a575a154a1a25175a853a851a887a3a381a081 box17503_10_gram1132_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x72a121a0a285918484a082a042a0a285408184a082a0a28587a182a087a582a575a1 box17503_10_gram1132_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x72a121a0a285918484a082a042a0a2854081 box17503_10_gram1132_run16_eq (box17503_10_gram1132_run24_eq)))

private def box17503_10_gram1132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1132_run24 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1132_left : Option (Grid 11) := box17503_10_gram1132_leftRows.map Grid.ofRows
private theorem box17503_10_gram1132_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1132_run24 0 0 1 8 (138186364133098) false = box17503_10_gram1132_left := by decide +kernel

private def box17503_10_gram1132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1132_run24 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1132_right : Option (Grid 11) := box17503_10_gram1132_rightRows.map Grid.ofRows
private theorem box17503_10_gram1132_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1132_run24 0 0 1 8 (138186364133098) true = box17503_10_gram1132_right := by decide +kernel

private def box17503_10_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1132_left.bind (run row17503Orientation.signs 8 0x542050a84298927650a284a192a1a9819781a08140818031))).map Grid.toRows)
private def box17503_10_gram1133_run0 : Option (Grid 11) := box17503_10_gram1133_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1133_run0_eq : (box17503_10_gram1132_left.bind (run row17503Orientation.signs 8 0x542050a84298927650a284a192a1a9819781a08140818031)) = box17503_10_gram1133_run0 := by decide +kernel

private def box17503_10_gram1133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1133_run0.bind (run row17503Orientation.signs 4 0x542050a842989276))).map Grid.toRows)
private def box17503_10_gram1133_run8 : Option (Grid 11) := box17503_10_gram1133_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1133_run8_eq : (box17503_10_gram1133_run0.bind (run row17503Orientation.signs 4 0x542050a842989276)) = box17503_10_gram1133_run8 := by decide +kernel

private theorem box17503_10_gram1133_run : box17503_10_gram1132_left.bind (run row17503Orientation.signs 12 0x542050a84298927650a284a192a1a9819781a08140818031) = box17503_10_gram1133_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x542050a84298927650a284a192a1a9819781a08140818031 box17503_10_gram1133_run0_eq (box17503_10_gram1133_run8_eq)

def box17503_10_gram1133 : Tree 11 := .close 12 0x542050a84298927650a284a192a1a9819781a08140818031
private theorem box17503_10_gram1133_checked : box17503_10_gram1133.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1132_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1133_run (by decide +kernel)

private def box17503_10_gram1134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1132_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a050a89184954384a1a98193814381a08140818031))).map Grid.toRows)
private def box17503_10_gram1134_run0 : Option (Grid 11) := box17503_10_gram1134_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1134_run0_eq : (box17503_10_gram1132_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a050a89184954384a1a98193814381a08140818031)) = box17503_10_gram1134_run0 := by decide +kernel

private def box17503_10_gram1134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1134_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a121a050a89184))).map Grid.toRows)
private def box17503_10_gram1134_run8 : Option (Grid 11) := box17503_10_gram1134_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1134_run8_eq : (box17503_10_gram1134_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a121a050a89184)) = box17503_10_gram1134_run8 := by decide +kernel

private theorem box17503_10_gram1134_run : box17503_10_gram1132_right.bind (run row17503Orientation.signs 15 0x809490a2905292a121a050a89184954384a1a98193814381a08140818031) = box17503_10_gram1134_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a121a050a89184954384a1a98193814381a08140818031 box17503_10_gram1134_run0_eq (box17503_10_gram1134_run8_eq)

def box17503_10_gram1134 : Tree 11 := .close 15 0x809490a2905292a121a050a89184954384a1a98193814381a08140818031
private theorem box17503_10_gram1134_checked : box17503_10_gram1134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1132_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1134_run (by decide +kernel)

def box17503_10_gram1132 : Tree 11 := .split 25 0x72a121a0a285918484a082a042a0a285408184a082a0a28587a182a087a582a575a154a1a25175a853a851a887a3a381a081 1 8 (138186364133098) box17503_10_gram1133 box17503_10_gram1134
private theorem box17503_10_gram1132_checked : box17503_10_gram1132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1131_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1132_run box17503_10_gram1132_left_eq box17503_10_gram1132_right_eq box17503_10_gram1133_checked box17503_10_gram1134_checked

private def box17503_10_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1131_right.bind (run row17503Orientation.signs 8 0x429842a772969276a2858294924372a142a121a0324042989276a285928595439781938143814081725182a042a021a0a285918474a1748184a082a087a175a154a14081a25184a075a853a851a887a384a1a381a081))).map Grid.toRows)
private def box17503_10_gram1135_run0 : Option (Grid 11) := box17503_10_gram1135_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1135_run0_eq : (box17503_10_gram1131_right.bind (run row17503Orientation.signs 8 0x429842a772969276a2858294924372a142a121a0324042989276a285928595439781938143814081725182a042a021a0a285918474a1748184a082a087a175a154a14081a25184a075a853a851a887a384a1a381a081)) = box17503_10_gram1135_run0 := by decide +kernel

private def box17503_10_gram1135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1135_run0.bind (run row17503Orientation.signs 8 0x429842a772969276a2858294924372a142a121a0324042989276a285928595439781938143814081725182a042a021a0a285918474a1748184a082a087a175a154a14081a251))).map Grid.toRows)
private def box17503_10_gram1135_run8 : Option (Grid 11) := box17503_10_gram1135_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1135_run8_eq : (box17503_10_gram1135_run0.bind (run row17503Orientation.signs 8 0x429842a772969276a2858294924372a142a121a0324042989276a285928595439781938143814081725182a042a021a0a285918474a1748184a082a087a175a154a14081a251)) = box17503_10_gram1135_run8 := by decide +kernel

private def box17503_10_gram1135_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1135_run8.bind (run row17503Orientation.signs 8 0x429842a772969276a2858294924372a142a121a0324042989276a285928595439781938143814081725182a042a021a0a285918474a1))).map Grid.toRows)
private def box17503_10_gram1135_run16 : Option (Grid 11) := box17503_10_gram1135_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1135_run16_eq : (box17503_10_gram1135_run8.bind (run row17503Orientation.signs 8 0x429842a772969276a2858294924372a142a121a0324042989276a285928595439781938143814081725182a042a021a0a285918474a1)) = box17503_10_gram1135_run16 := by decide +kernel

private def box17503_10_gram1135_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1135_run16.bind (run row17503Orientation.signs 8 0x429842a772969276a2858294924372a142a121a0324042989276a28592859543978193814381))).map Grid.toRows)
private def box17503_10_gram1135_run24 : Option (Grid 11) := box17503_10_gram1135_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1135_run24_eq : (box17503_10_gram1135_run16.bind (run row17503Orientation.signs 8 0x429842a772969276a2858294924372a142a121a0324042989276a28592859543978193814381)) = box17503_10_gram1135_run24 := by decide +kernel

private def box17503_10_gram1135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1135_run24.bind (run row17503Orientation.signs 8 0x429842a772969276a2858294924372a142a121a03240))).map Grid.toRows)
private def box17503_10_gram1135_run32 : Option (Grid 11) := box17503_10_gram1135_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1135_run32_eq : (box17503_10_gram1135_run24.bind (run row17503Orientation.signs 8 0x429842a772969276a2858294924372a142a121a03240)) = box17503_10_gram1135_run32 := by decide +kernel

private def box17503_10_gram1135_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1135_run32.bind (run row17503Orientation.signs 3 0x429842a77296))).map Grid.toRows)
private def box17503_10_gram1135_run40 : Option (Grid 11) := box17503_10_gram1135_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1135_run40_eq : (box17503_10_gram1135_run32.bind (run row17503Orientation.signs 3 0x429842a77296)) = box17503_10_gram1135_run40 := by decide +kernel

private theorem box17503_10_gram1135_run : box17503_10_gram1131_right.bind (run row17503Orientation.signs 43 0x429842a772969276a2858294924372a142a121a0324042989276a285928595439781938143814081725182a042a021a0a285918474a1748184a082a087a175a154a14081a25184a075a853a851a887a384a1a381a081) = box17503_10_gram1135_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x429842a772969276a2858294924372a142a121a0324042989276a285928595439781938143814081725182a042a021a0a285918474a1748184a082a087a175a154a14081a25184a075a853a851a887a384a1a381a081 box17503_10_gram1135_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x429842a772969276a2858294924372a142a121a0324042989276a285928595439781938143814081725182a042a021a0a285918474a1748184a082a087a175a154a14081a251 box17503_10_gram1135_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x429842a772969276a2858294924372a142a121a0324042989276a285928595439781938143814081725182a042a021a0a285918474a1 box17503_10_gram1135_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x429842a772969276a2858294924372a142a121a0324042989276a28592859543978193814381 box17503_10_gram1135_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x429842a772969276a2858294924372a142a121a03240 box17503_10_gram1135_run32_eq (box17503_10_gram1135_run40_eq)))))

def box17503_10_gram1135 : Tree 11 := .close 43 0x429842a772969276a2858294924372a142a121a0324042989276a285928595439781938143814081725182a042a021a0a285918474a1748184a082a087a175a154a14081a25184a075a853a851a887a384a1a381a081
private theorem box17503_10_gram1135_checked : box17503_10_gram1135.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1131_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1135_run (by decide +kernel)

def box17503_10_gram1131 : Tree 11 := .split 4 0x408151a484a1a041 8 10 (-86218335450391) box17503_10_gram1132 box17503_10_gram1135
private theorem box17503_10_gram1131_checked : box17503_10_gram1131.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1129_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1131_run box17503_10_gram1131_left_eq box17503_10_gram1131_right_eq box17503_10_gram1132_checked box17503_10_gram1135_checked

def box17503_10_gram1129 : Tree 11 := .split 3 0xa083a3818031 1 10 (111268983051703) box17503_10_gram1130 box17503_10_gram1131
private theorem box17503_10_gram1129_checked : box17503_10_gram1129.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1125_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1129_run box17503_10_gram1129_left_eq box17503_10_gram1129_right_eq box17503_10_gram1130_checked box17503_10_gram1131_checked

def box17503_10_gram1125 : Tree 11 := .split 0 0x0 1 8 (126034387028458) box17503_10_gram1126 box17503_10_gram1129
private theorem box17503_10_gram1125_checked : box17503_10_gram1125.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1124_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1125_run box17503_10_gram1125_left_eq box17503_10_gram1125_right_eq box17503_10_gram1126_checked box17503_10_gram1129_checked

private def box17503_10_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1124_right.bind (run row17503Orientation.signs 3 0x53a8a083a381))).map Grid.toRows)
private def box17503_10_gram1136_run0 : Option (Grid 11) := box17503_10_gram1136_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1136_run0_eq : (box17503_10_gram1124_right.bind (run row17503Orientation.signs 3 0x53a8a083a381)) = box17503_10_gram1136_run0 := by decide +kernel

private theorem box17503_10_gram1136_run : box17503_10_gram1124_right.bind (run row17503Orientation.signs 3 0x53a8a083a381) = box17503_10_gram1136_run0 :=
  box17503_10_gram1136_run0_eq

private def box17503_10_gram1136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1136_run0 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram1136_left : Option (Grid 11) := box17503_10_gram1136_leftRows.map Grid.ofRows
private theorem box17503_10_gram1136_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1136_run0 0 0 1 8 (126034387028458) false = box17503_10_gram1136_left := by decide +kernel

private def box17503_10_gram1136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1136_run0 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram1136_right : Option (Grid 11) := box17503_10_gram1136_rightRows.map Grid.ofRows
private theorem box17503_10_gram1136_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1136_run0 0 0 1 8 (126034387028458) true = box17503_10_gram1136_right := by decide +kernel

private def box17503_10_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1136_left.bind (run row17503Orientation.signs 8 0x84a04081904151a89184518384a1a081408187318031))).map Grid.toRows)
private def box17503_10_gram1137_run0 : Option (Grid 11) := box17503_10_gram1137_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1137_run0_eq : (box17503_10_gram1136_left.bind (run row17503Orientation.signs 8 0x84a04081904151a89184518384a1a081408187318031)) = box17503_10_gram1137_run0 := by decide +kernel

private def box17503_10_gram1137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1137_run0.bind (run row17503Orientation.signs 3 0x84a040819041))).map Grid.toRows)
private def box17503_10_gram1137_run8 : Option (Grid 11) := box17503_10_gram1137_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1137_run8_eq : (box17503_10_gram1137_run0.bind (run row17503Orientation.signs 3 0x84a040819041)) = box17503_10_gram1137_run8 := by decide +kernel

private theorem box17503_10_gram1137_run : box17503_10_gram1136_left.bind (run row17503Orientation.signs 11 0x84a04081904151a89184518384a1a081408187318031) = box17503_10_gram1137_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x84a04081904151a89184518384a1a081408187318031 box17503_10_gram1137_run0_eq (box17503_10_gram1137_run8_eq)

private def box17503_10_gram1137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1137_run8 0 0 1 10 (111268983051703) false).map Grid.toRows)
private def box17503_10_gram1137_left : Option (Grid 11) := box17503_10_gram1137_leftRows.map Grid.ofRows
private theorem box17503_10_gram1137_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1137_run8 0 0 1 10 (111268983051703) false = box17503_10_gram1137_left := by decide +kernel

private def box17503_10_gram1137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1137_run8 0 0 1 10 (111268983051703) true).map Grid.toRows)
private def box17503_10_gram1137_right : Option (Grid 11) := box17503_10_gram1137_rightRows.map Grid.ofRows
private theorem box17503_10_gram1137_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1137_run8 0 0 1 10 (111268983051703) true = box17503_10_gram1137_right := by decide +kernel

private def box17503_10_gram1138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1137_left.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381))).map Grid.toRows)
private def box17503_10_gram1138_run0 : Option (Grid 11) := box17503_10_gram1138_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1138_run0_eq : (box17503_10_gram1137_left.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381)) = box17503_10_gram1138_run0 := by decide +kernel

private theorem box17503_10_gram1138_run : box17503_10_gram1137_left.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381) = box17503_10_gram1138_run0 :=
  box17503_10_gram1138_run0_eq

def box17503_10_gram1138 : Tree 11 := .close 5 0x87a1873171a887a3a381
private theorem box17503_10_gram1138_checked : box17503_10_gram1138.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1137_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1138_run (by decide +kernel)

private def box17503_10_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1137_right.bind (run row17503Orientation.signs 8 0x9084905240819231803184a032a021a0958050a8a387a0879276a2857285918490849783817387a175a19381873184a082a075a871a851a870a8918487a384a140a1a381a251a04121a0))).map Grid.toRows)
private def box17503_10_gram1139_run0 : Option (Grid 11) := box17503_10_gram1139_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1139_run0_eq : (box17503_10_gram1137_right.bind (run row17503Orientation.signs 8 0x9084905240819231803184a032a021a0958050a8a387a0879276a2857285918490849783817387a175a19381873184a082a075a871a851a870a8918487a384a140a1a381a251a04121a0)) = box17503_10_gram1139_run0 := by decide +kernel

private def box17503_10_gram1139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1139_run0.bind (run row17503Orientation.signs 8 0x9084905240819231803184a032a021a0958050a8a387a0879276a2857285918490849783817387a175a19381873184a082a075a871a851a870a8))).map Grid.toRows)
private def box17503_10_gram1139_run8 : Option (Grid 11) := box17503_10_gram1139_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1139_run8_eq : (box17503_10_gram1139_run0.bind (run row17503Orientation.signs 8 0x9084905240819231803184a032a021a0958050a8a387a0879276a2857285918490849783817387a175a19381873184a082a075a871a851a870a8)) = box17503_10_gram1139_run8 := by decide +kernel

private def box17503_10_gram1139_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1139_run8.bind (run row17503Orientation.signs 8 0x9084905240819231803184a032a021a0958050a8a387a0879276a2857285918490849783817387a175a1))).map Grid.toRows)
private def box17503_10_gram1139_run16 : Option (Grid 11) := box17503_10_gram1139_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1139_run16_eq : (box17503_10_gram1139_run8.bind (run row17503Orientation.signs 8 0x9084905240819231803184a032a021a0958050a8a387a0879276a2857285918490849783817387a175a1)) = box17503_10_gram1139_run16 := by decide +kernel

private def box17503_10_gram1139_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1139_run16.bind (run row17503Orientation.signs 8 0x9084905240819231803184a032a021a0958050a8a387a0879276))).map Grid.toRows)
private def box17503_10_gram1139_run24 : Option (Grid 11) := box17503_10_gram1139_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1139_run24_eq : (box17503_10_gram1139_run16.bind (run row17503Orientation.signs 8 0x9084905240819231803184a032a021a0958050a8a387a0879276)) = box17503_10_gram1139_run24 := by decide +kernel

private def box17503_10_gram1139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1139_run24.bind (run row17503Orientation.signs 5 0x90849052408192318031))).map Grid.toRows)
private def box17503_10_gram1139_run32 : Option (Grid 11) := box17503_10_gram1139_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1139_run32_eq : (box17503_10_gram1139_run24.bind (run row17503Orientation.signs 5 0x90849052408192318031)) = box17503_10_gram1139_run32 := by decide +kernel

private theorem box17503_10_gram1139_run : box17503_10_gram1137_right.bind (run row17503Orientation.signs 37 0x9084905240819231803184a032a021a0958050a8a387a0879276a2857285918490849783817387a175a19381873184a082a075a871a851a870a8918487a384a140a1a381a251a04121a0) = box17503_10_gram1139_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x9084905240819231803184a032a021a0958050a8a387a0879276a2857285918490849783817387a175a19381873184a082a075a871a851a870a8918487a384a140a1a381a251a04121a0 box17503_10_gram1139_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x9084905240819231803184a032a021a0958050a8a387a0879276a2857285918490849783817387a175a19381873184a082a075a871a851a870a8 box17503_10_gram1139_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x9084905240819231803184a032a021a0958050a8a387a0879276a2857285918490849783817387a175a1 box17503_10_gram1139_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x9084905240819231803184a032a021a0958050a8a387a0879276 box17503_10_gram1139_run24_eq (box17503_10_gram1139_run32_eq))))

def box17503_10_gram1139 : Tree 11 := .close 37 0x9084905240819231803184a032a021a0958050a8a387a0879276a2857285918490849783817387a175a19381873184a082a075a871a851a870a8918487a384a140a1a381a251a04121a0
private theorem box17503_10_gram1139_checked : box17503_10_gram1139.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1137_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1139_run (by decide +kernel)

def box17503_10_gram1137 : Tree 11 := .split 11 0x84a04081904151a89184518384a1a081408187318031 1 10 (111268983051703) box17503_10_gram1138 box17503_10_gram1139
private theorem box17503_10_gram1137_checked : box17503_10_gram1137.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1136_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1137_run box17503_10_gram1137_left_eq box17503_10_gram1137_right_eq box17503_10_gram1138_checked box17503_10_gram1139_checked

private def box17503_10_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1136_right.bind (run row17503Orientation.signs 5 0x518353a8a381a0818031))).map Grid.toRows)
private def box17503_10_gram1140_run0 : Option (Grid 11) := box17503_10_gram1140_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1140_run0_eq : (box17503_10_gram1136_right.bind (run row17503Orientation.signs 5 0x518353a8a381a0818031)) = box17503_10_gram1140_run0 := by decide +kernel

private theorem box17503_10_gram1140_run : box17503_10_gram1136_right.bind (run row17503Orientation.signs 5 0x518353a8a381a0818031) = box17503_10_gram1140_run0 :=
  box17503_10_gram1140_run0_eq

private def box17503_10_gram1140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1140_run0 0 0 1 10 (111268983051703) false).map Grid.toRows)
private def box17503_10_gram1140_left : Option (Grid 11) := box17503_10_gram1140_leftRows.map Grid.ofRows
private theorem box17503_10_gram1140_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1140_run0 0 0 1 10 (111268983051703) false = box17503_10_gram1140_left := by decide +kernel

private def box17503_10_gram1140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1140_run0 0 0 1 10 (111268983051703) true).map Grid.toRows)
private def box17503_10_gram1140_right : Option (Grid 11) := box17503_10_gram1140_rightRows.map Grid.ofRows
private theorem box17503_10_gram1140_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1140_run0 0 0 1 10 (111268983051703) true = box17503_10_gram1140_right := by decide +kernel

private def box17503_10_gram1141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1140_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781748182a0a087718387a1a25151a887a384a1a381))).map Grid.toRows)
private def box17503_10_gram1141_run0 : Option (Grid 11) := box17503_10_gram1141_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1141_run0_eq : (box17503_10_gram1140_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781748182a0a087718387a1a25151a887a384a1a381)) = box17503_10_gram1141_run0 := by decide +kernel

private def box17503_10_gram1141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1141_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781748182a0))).map Grid.toRows)
private def box17503_10_gram1141_run8 : Option (Grid 11) := box17503_10_gram1141_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1141_run8_eq : (box17503_10_gram1141_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781748182a0)) = box17503_10_gram1141_run8 := by decide +kernel

private def box17503_10_gram1141_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1141_run8.bind (run row17503Orientation.signs 4 0xa21021a99276a285))).map Grid.toRows)
private def box17503_10_gram1141_run16 : Option (Grid 11) := box17503_10_gram1141_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1141_run16_eq : (box17503_10_gram1141_run8.bind (run row17503Orientation.signs 4 0xa21021a99276a285)) = box17503_10_gram1141_run16 := by decide +kernel

private theorem box17503_10_gram1141_run : box17503_10_gram1140_left.bind (run row17503Orientation.signs 20 0xa21021a99276a28572859184a97475a174a19781748182a0a087718387a1a25151a887a384a1a381) = box17503_10_gram1141_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa21021a99276a28572859184a97475a174a19781748182a0a087718387a1a25151a887a384a1a381 box17503_10_gram1141_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa21021a99276a28572859184a97475a174a19781748182a0 box17503_10_gram1141_run8_eq (box17503_10_gram1141_run16_eq))

def box17503_10_gram1141 : Tree 11 := .close 20 0xa21021a99276a28572859184a97475a174a19781748182a0a087718387a1a25151a887a384a1a381
private theorem box17503_10_gram1141_checked : box17503_10_gram1141.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1140_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1141_run (by decide +kernel)

private def box17503_10_gram1142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1140_right.bind (run row17503Orientation.signs 8 0xa28592a182a021a0a28582a0a285a981408182a0a285918484a082a042a04081a25151a887a384a1a381a371a041))).map Grid.toRows)
private def box17503_10_gram1142_run0 : Option (Grid 11) := box17503_10_gram1142_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1142_run0_eq : (box17503_10_gram1140_right.bind (run row17503Orientation.signs 8 0xa28592a182a021a0a28582a0a285a981408182a0a285918484a082a042a04081a25151a887a384a1a381a371a041)) = box17503_10_gram1142_run0 := by decide +kernel

private def box17503_10_gram1142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1142_run0.bind (run row17503Orientation.signs 8 0xa28592a182a021a0a28582a0a285a981408182a0a285918484a082a042a0))).map Grid.toRows)
private def box17503_10_gram1142_run8 : Option (Grid 11) := box17503_10_gram1142_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1142_run8_eq : (box17503_10_gram1142_run0.bind (run row17503Orientation.signs 8 0xa28592a182a021a0a28582a0a285a981408182a0a285918484a082a042a0)) = box17503_10_gram1142_run8 := by decide +kernel

private def box17503_10_gram1142_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1142_run8.bind (run row17503Orientation.signs 7 0xa28592a182a021a0a28582a0a285))).map Grid.toRows)
private def box17503_10_gram1142_run16 : Option (Grid 11) := box17503_10_gram1142_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1142_run16_eq : (box17503_10_gram1142_run8.bind (run row17503Orientation.signs 7 0xa28592a182a021a0a28582a0a285)) = box17503_10_gram1142_run16 := by decide +kernel

private theorem box17503_10_gram1142_run : box17503_10_gram1140_right.bind (run row17503Orientation.signs 23 0xa28592a182a021a0a28582a0a285a981408182a0a285918484a082a042a04081a25151a887a384a1a381a371a041) = box17503_10_gram1142_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa28592a182a021a0a28582a0a285a981408182a0a285918484a082a042a04081a25151a887a384a1a381a371a041 box17503_10_gram1142_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa28592a182a021a0a28582a0a285a981408182a0a285918484a082a042a0 box17503_10_gram1142_run8_eq (box17503_10_gram1142_run16_eq))

private def box17503_10_gram1142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1142_run16 0 0 8 10 (-61167687849078) false).map Grid.toRows)
private def box17503_10_gram1142_left : Option (Grid 11) := box17503_10_gram1142_leftRows.map Grid.ofRows
private theorem box17503_10_gram1142_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1142_run16 0 0 8 10 (-61167687849078) false = box17503_10_gram1142_left := by decide +kernel

private def box17503_10_gram1142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1142_run16 0 0 8 10 (-61167687849078) true).map Grid.toRows)
private def box17503_10_gram1142_right : Option (Grid 11) := box17503_10_gram1142_rightRows.map Grid.ofRows
private theorem box17503_10_gram1142_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1142_run16 0 0 8 10 (-61167687849078) true = box17503_10_gram1142_right := by decide +kernel

private def box17503_10_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1142_left.bind (run row17503Orientation.signs 8 0x927692a172a1a981978121a0a087a285918487a184a0))).map Grid.toRows)
private def box17503_10_gram1143_run0 : Option (Grid 11) := box17503_10_gram1143_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1143_run0_eq : (box17503_10_gram1142_left.bind (run row17503Orientation.signs 8 0x927692a172a1a981978121a0a087a285918487a184a0)) = box17503_10_gram1143_run0 := by decide +kernel

private def box17503_10_gram1143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1143_run0.bind (run row17503Orientation.signs 3 0x927692a172a1))).map Grid.toRows)
private def box17503_10_gram1143_run8 : Option (Grid 11) := box17503_10_gram1143_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1143_run8_eq : (box17503_10_gram1143_run0.bind (run row17503Orientation.signs 3 0x927692a172a1)) = box17503_10_gram1143_run8 := by decide +kernel

private theorem box17503_10_gram1143_run : box17503_10_gram1142_left.bind (run row17503Orientation.signs 11 0x927692a172a1a981978121a0a087a285918487a184a0) = box17503_10_gram1143_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x927692a172a1a981978121a0a087a285918487a184a0 box17503_10_gram1143_run0_eq (box17503_10_gram1143_run8_eq)

def box17503_10_gram1143 : Tree 11 := .close 11 0x927692a172a1a981978121a0a087a285918487a184a0
private theorem box17503_10_gram1143_checked : box17503_10_gram1143.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1142_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1143_run (by decide +kernel)

private def box17503_10_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1142_right.bind (run row17503Orientation.signs 8 0x9183934292a142a1a9814381a921432184a021a032104298a087a28591a421a4a98287a192a1a98184a082a021a070a84298a285918487a384a14381a081408184a082a0))).map Grid.toRows)
private def box17503_10_gram1144_run0 : Option (Grid 11) := box17503_10_gram1144_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1144_run0_eq : (box17503_10_gram1142_right.bind (run row17503Orientation.signs 8 0x9183934292a142a1a9814381a921432184a021a032104298a087a28591a421a4a98287a192a1a98184a082a021a070a84298a285918487a384a14381a081408184a082a0)) = box17503_10_gram1144_run0 := by decide +kernel

private def box17503_10_gram1144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1144_run0.bind (run row17503Orientation.signs 8 0x9183934292a142a1a9814381a921432184a021a032104298a087a28591a421a4a98287a192a1a98184a082a021a070a84298a285))).map Grid.toRows)
private def box17503_10_gram1144_run8 : Option (Grid 11) := box17503_10_gram1144_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1144_run8_eq : (box17503_10_gram1144_run0.bind (run row17503Orientation.signs 8 0x9183934292a142a1a9814381a921432184a021a032104298a087a28591a421a4a98287a192a1a98184a082a021a070a84298a285)) = box17503_10_gram1144_run8 := by decide +kernel

private def box17503_10_gram1144_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1144_run8.bind (run row17503Orientation.signs 8 0x9183934292a142a1a9814381a921432184a021a032104298a087a28591a421a4a98287a1))).map Grid.toRows)
private def box17503_10_gram1144_run16 : Option (Grid 11) := box17503_10_gram1144_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1144_run16_eq : (box17503_10_gram1144_run8.bind (run row17503Orientation.signs 8 0x9183934292a142a1a9814381a921432184a021a032104298a087a28591a421a4a98287a1)) = box17503_10_gram1144_run16 := by decide +kernel

private def box17503_10_gram1144_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1144_run16.bind (run row17503Orientation.signs 8 0x9183934292a142a1a9814381a921432184a021a0))).map Grid.toRows)
private def box17503_10_gram1144_run24 : Option (Grid 11) := box17503_10_gram1144_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1144_run24_eq : (box17503_10_gram1144_run16.bind (run row17503Orientation.signs 8 0x9183934292a142a1a9814381a921432184a021a0)) = box17503_10_gram1144_run24 := by decide +kernel

private def box17503_10_gram1144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1144_run24.bind (run row17503Orientation.signs 2 0x91839342))).map Grid.toRows)
private def box17503_10_gram1144_run32 : Option (Grid 11) := box17503_10_gram1144_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1144_run32_eq : (box17503_10_gram1144_run24.bind (run row17503Orientation.signs 2 0x91839342)) = box17503_10_gram1144_run32 := by decide +kernel

private theorem box17503_10_gram1144_run : box17503_10_gram1142_right.bind (run row17503Orientation.signs 34 0x9183934292a142a1a9814381a921432184a021a032104298a087a28591a421a4a98287a192a1a98184a082a021a070a84298a285918487a384a14381a081408184a082a0) = box17503_10_gram1144_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x9183934292a142a1a9814381a921432184a021a032104298a087a28591a421a4a98287a192a1a98184a082a021a070a84298a285918487a384a14381a081408184a082a0 box17503_10_gram1144_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x9183934292a142a1a9814381a921432184a021a032104298a087a28591a421a4a98287a192a1a98184a082a021a070a84298a285 box17503_10_gram1144_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x9183934292a142a1a9814381a921432184a021a032104298a087a28591a421a4a98287a1 box17503_10_gram1144_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x9183934292a142a1a9814381a921432184a021a0 box17503_10_gram1144_run24_eq (box17503_10_gram1144_run32_eq))))

def box17503_10_gram1144 : Tree 11 := .close 34 0x9183934292a142a1a9814381a921432184a021a032104298a087a28591a421a4a98287a192a1a98184a082a021a070a84298a285918487a384a14381a081408184a082a0
private theorem box17503_10_gram1144_checked : box17503_10_gram1144.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1142_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1144_run (by decide +kernel)

def box17503_10_gram1142 : Tree 11 := .split 23 0xa28592a182a021a0a28582a0a285a981408182a0a285918484a082a042a04081a25151a887a384a1a381a371a041 8 10 (-61167687849078) box17503_10_gram1143 box17503_10_gram1144
private theorem box17503_10_gram1142_checked : box17503_10_gram1142.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1140_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1142_run box17503_10_gram1142_left_eq box17503_10_gram1142_right_eq box17503_10_gram1143_checked box17503_10_gram1144_checked

def box17503_10_gram1140 : Tree 11 := .split 5 0x518353a8a381a0818031 1 10 (111268983051703) box17503_10_gram1141 box17503_10_gram1142
private theorem box17503_10_gram1140_checked : box17503_10_gram1140.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1136_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1140_run box17503_10_gram1140_left_eq box17503_10_gram1140_right_eq box17503_10_gram1141_checked box17503_10_gram1142_checked

def box17503_10_gram1136 : Tree 11 := .split 3 0x53a8a083a381 1 8 (126034387028458) box17503_10_gram1137 box17503_10_gram1140
private theorem box17503_10_gram1136_checked : box17503_10_gram1136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1124_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1136_run box17503_10_gram1136_left_eq box17503_10_gram1136_right_eq box17503_10_gram1137_checked box17503_10_gram1140_checked

def box17503_10_gram1124 : Tree 11 := .split 1 0xa371 8 10 (-73693011649734) box17503_10_gram1125 box17503_10_gram1136
theorem box17503_10_gram1124_checked : box17503_10_gram1124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1123_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1124_run box17503_10_gram1124_left_eq box17503_10_gram1124_right_eq box17503_10_gram1125_checked box17503_10_gram1136_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

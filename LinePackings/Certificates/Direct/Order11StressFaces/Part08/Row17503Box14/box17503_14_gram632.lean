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
private theorem box17503_14_gram632_run : box17503_14_gram631_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram631_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram631_left

private def box17503_14_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram631_left 0 0 8 10 (-89710961707705) false).map Grid.toRows)
private def box17503_14_gram632_left : Option (Grid 11) := box17503_14_gram632_leftRows.map Grid.ofRows
private theorem box17503_14_gram632_left_eq : splitChild? row17503Orientation.signs box17503_14_gram631_left 0 0 8 10 (-89710961707705) false = box17503_14_gram632_left := by decide +kernel

private def box17503_14_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram631_left 0 0 8 10 (-89710961707705) true).map Grid.toRows)
private def box17503_14_gram632_right : Option (Grid 11) := box17503_14_gram632_rightRows.map Grid.ofRows
private theorem box17503_14_gram632_right_eq : splitChild? row17503Orientation.signs box17503_14_gram631_left 0 0 8 10 (-89710961707705) true = box17503_14_gram632_right := by decide +kernel

private def box17503_14_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram632_left.bind (run row17503Orientation.signs 3 0xa04140314381))).map Grid.toRows)
private def box17503_14_gram633_run0 : Option (Grid 11) := box17503_14_gram633_run0Rows.map Grid.ofRows
private theorem box17503_14_gram633_run0_eq : (box17503_14_gram632_left.bind (run row17503Orientation.signs 3 0xa04140314381)) = box17503_14_gram633_run0 := by decide +kernel

private theorem box17503_14_gram633_run : box17503_14_gram632_left.bind (run row17503Orientation.signs 3 0xa04140314381) = box17503_14_gram633_run0 :=
  box17503_14_gram633_run0_eq

private def box17503_14_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram633_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram633_left : Option (Grid 11) := box17503_14_gram633_leftRows.map Grid.ofRows
private theorem box17503_14_gram633_left_eq : splitChild? row17503Orientation.signs box17503_14_gram633_run0 0 0 1 8 (188687280159868) false = box17503_14_gram633_left := by decide +kernel

private def box17503_14_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram633_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram633_right : Option (Grid 11) := box17503_14_gram633_rightRows.map Grid.ofRows
private theorem box17503_14_gram633_right_eq : splitChild? row17503Orientation.signs box17503_14_gram633_run0 0 0 1 8 (188687280159868) true = box17503_14_gram633_right := by decide +kernel

private def box17503_14_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram633_left.bind (run row17503Orientation.signs 8 0x92a1a971a251a9219721512021a921a77296927691a2976297a192a1725121a0a9807296a28591a2905292a1502182a021a0a9809276a285725182a021a0a28582a0a28582a0a285954382a09084904375a154a190a14381a251a941903153a851a850a89384918484a140a14381a0818031))).map Grid.toRows)
private def box17503_14_gram634_run0 : Option (Grid 11) := box17503_14_gram634_run0Rows.map Grid.ofRows
private theorem box17503_14_gram634_run0_eq : (box17503_14_gram633_left.bind (run row17503Orientation.signs 8 0x92a1a971a251a9219721512021a921a77296927691a2976297a192a1725121a0a9807296a28591a2905292a1502182a021a0a9809276a285725182a021a0a28582a0a28582a0a285954382a09084904375a154a190a14381a251a941903153a851a850a89384918484a140a14381a0818031)) = box17503_14_gram634_run0 := by decide +kernel

private def box17503_14_gram634_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram634_run0.bind (run row17503Orientation.signs 8 0x92a1a971a251a9219721512021a921a77296927691a2976297a192a1725121a0a9807296a28591a2905292a1502182a021a0a9809276a285725182a021a0a28582a0a28582a0a285954382a09084904375a154a190a14381a251a941903153a851a8))).map Grid.toRows)
private def box17503_14_gram634_run8 : Option (Grid 11) := box17503_14_gram634_run8Rows.map Grid.ofRows
private theorem box17503_14_gram634_run8_eq : (box17503_14_gram634_run0.bind (run row17503Orientation.signs 8 0x92a1a971a251a9219721512021a921a77296927691a2976297a192a1725121a0a9807296a28591a2905292a1502182a021a0a9809276a285725182a021a0a28582a0a28582a0a285954382a09084904375a154a190a14381a251a941903153a851a8)) = box17503_14_gram634_run8 := by decide +kernel

private def box17503_14_gram634_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram634_run8.bind (run row17503Orientation.signs 8 0x92a1a971a251a9219721512021a921a77296927691a2976297a192a1725121a0a9807296a28591a2905292a1502182a021a0a9809276a285725182a021a0a28582a0a28582a0a285954382a09084904375a1))).map Grid.toRows)
private def box17503_14_gram634_run16 : Option (Grid 11) := box17503_14_gram634_run16Rows.map Grid.ofRows
private theorem box17503_14_gram634_run16_eq : (box17503_14_gram634_run8.bind (run row17503Orientation.signs 8 0x92a1a971a251a9219721512021a921a77296927691a2976297a192a1725121a0a9807296a28591a2905292a1502182a021a0a9809276a285725182a021a0a28582a0a28582a0a285954382a09084904375a1)) = box17503_14_gram634_run16 := by decide +kernel

private def box17503_14_gram634_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram634_run16.bind (run row17503Orientation.signs 8 0x92a1a971a251a9219721512021a921a77296927691a2976297a192a1725121a0a9807296a28591a2905292a1502182a021a0a9809276a285725182a021a0a28582a0))).map Grid.toRows)
private def box17503_14_gram634_run24 : Option (Grid 11) := box17503_14_gram634_run24Rows.map Grid.ofRows
private theorem box17503_14_gram634_run24_eq : (box17503_14_gram634_run16.bind (run row17503Orientation.signs 8 0x92a1a971a251a9219721512021a921a77296927691a2976297a192a1725121a0a9807296a28591a2905292a1502182a021a0a9809276a285725182a021a0a28582a0)) = box17503_14_gram634_run24 := by decide +kernel

private def box17503_14_gram634_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram634_run24.bind (run row17503Orientation.signs 8 0x92a1a971a251a9219721512021a921a77296927691a2976297a192a1725121a0a9807296a28591a2905292a1502182a021a0))).map Grid.toRows)
private def box17503_14_gram634_run32 : Option (Grid 11) := box17503_14_gram634_run32Rows.map Grid.ofRows
private theorem box17503_14_gram634_run32_eq : (box17503_14_gram634_run24.bind (run row17503Orientation.signs 8 0x92a1a971a251a9219721512021a921a77296927691a2976297a192a1725121a0a9807296a28591a2905292a1502182a021a0)) = box17503_14_gram634_run32 := by decide +kernel

private def box17503_14_gram634_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram634_run32.bind (run row17503Orientation.signs 8 0x92a1a971a251a9219721512021a921a77296927691a2976297a192a1725121a0a980))).map Grid.toRows)
private def box17503_14_gram634_run40 : Option (Grid 11) := box17503_14_gram634_run40Rows.map Grid.ofRows
private theorem box17503_14_gram634_run40_eq : (box17503_14_gram634_run32.bind (run row17503Orientation.signs 8 0x92a1a971a251a9219721512021a921a77296927691a2976297a192a1725121a0a980)) = box17503_14_gram634_run40 := by decide +kernel

private def box17503_14_gram634_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram634_run40.bind (run row17503Orientation.signs 8 0x92a1a971a251a9219721512021a921a77296))).map Grid.toRows)
private def box17503_14_gram634_run48 : Option (Grid 11) := box17503_14_gram634_run48Rows.map Grid.ofRows
private theorem box17503_14_gram634_run48_eq : (box17503_14_gram634_run40.bind (run row17503Orientation.signs 8 0x92a1a971a251a9219721512021a921a77296)) = box17503_14_gram634_run48 := by decide +kernel

private def box17503_14_gram634_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram634_run48.bind (run row17503Orientation.signs 1 0x92a1))).map Grid.toRows)
private def box17503_14_gram634_run56 : Option (Grid 11) := box17503_14_gram634_run56Rows.map Grid.ofRows
private theorem box17503_14_gram634_run56_eq : (box17503_14_gram634_run48.bind (run row17503Orientation.signs 1 0x92a1)) = box17503_14_gram634_run56 := by decide +kernel

private theorem box17503_14_gram634_run : box17503_14_gram633_left.bind (run row17503Orientation.signs 57 0x92a1a971a251a9219721512021a921a77296927691a2976297a192a1725121a0a9807296a28591a2905292a1502182a021a0a9809276a285725182a021a0a28582a0a28582a0a285954382a09084904375a154a190a14381a251a941903153a851a850a89384918484a140a14381a0818031) = box17503_14_gram634_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x92a1a971a251a9219721512021a921a77296927691a2976297a192a1725121a0a9807296a28591a2905292a1502182a021a0a9809276a285725182a021a0a28582a0a28582a0a285954382a09084904375a154a190a14381a251a941903153a851a850a89384918484a140a14381a0818031 box17503_14_gram634_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x92a1a971a251a9219721512021a921a77296927691a2976297a192a1725121a0a9807296a28591a2905292a1502182a021a0a9809276a285725182a021a0a28582a0a28582a0a285954382a09084904375a154a190a14381a251a941903153a851a8 box17503_14_gram634_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x92a1a971a251a9219721512021a921a77296927691a2976297a192a1725121a0a9807296a28591a2905292a1502182a021a0a9809276a285725182a021a0a28582a0a28582a0a285954382a09084904375a1 box17503_14_gram634_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x92a1a971a251a9219721512021a921a77296927691a2976297a192a1725121a0a9807296a28591a2905292a1502182a021a0a9809276a285725182a021a0a28582a0 box17503_14_gram634_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x92a1a971a251a9219721512021a921a77296927691a2976297a192a1725121a0a9807296a28591a2905292a1502182a021a0 box17503_14_gram634_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x92a1a971a251a9219721512021a921a77296927691a2976297a192a1725121a0a980 box17503_14_gram634_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x92a1a971a251a9219721512021a921a77296 box17503_14_gram634_run48_eq (box17503_14_gram634_run56_eq)))))))

def box17503_14_gram634 : Tree 11 := .close 57 0x92a1a971a251a9219721512021a921a77296927691a2976297a192a1725121a0a9807296a28591a2905292a1502182a021a0a9809276a285725182a021a0a28582a0a28582a0a285954382a09084904375a154a190a14381a251a941903153a851a850a89384918484a140a14381a0818031
private theorem box17503_14_gram634_checked : box17503_14_gram634.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram633_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram634_run (by decide +kernel)

private def box17503_14_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram633_right.bind (run row17503Orientation.signs 3 0x904191a88031))).map Grid.toRows)
private def box17503_14_gram635_run0 : Option (Grid 11) := box17503_14_gram635_run0Rows.map Grid.ofRows
private theorem box17503_14_gram635_run0_eq : (box17503_14_gram633_right.bind (run row17503Orientation.signs 3 0x904191a88031)) = box17503_14_gram635_run0 := by decide +kernel

private theorem box17503_14_gram635_run : box17503_14_gram633_right.bind (run row17503Orientation.signs 3 0x904191a88031) = box17503_14_gram635_run0 :=
  box17503_14_gram635_run0_eq

private def box17503_14_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram635_run0 0 0 1 10 (83546809029228) false).map Grid.toRows)
private def box17503_14_gram635_left : Option (Grid 11) := box17503_14_gram635_leftRows.map Grid.ofRows
private theorem box17503_14_gram635_left_eq : splitChild? row17503Orientation.signs box17503_14_gram635_run0 0 0 1 10 (83546809029228) false = box17503_14_gram635_left := by decide +kernel

private def box17503_14_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram635_run0 0 0 1 10 (83546809029228) true).map Grid.toRows)
private def box17503_14_gram635_right : Option (Grid 11) := box17503_14_gram635_rightRows.map Grid.ofRows
private theorem box17503_14_gram635_right_eq : splitChild? row17503Orientation.signs box17503_14_gram635_run0 0 0 1 10 (83546809029228) true = box17503_14_gram635_right := by decide +kernel

private def box17503_14_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram635_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a251725121a097a175a1a251a941215051a850a8918484a1a081))).map Grid.toRows)
private def box17503_14_gram636_run0 : Option (Grid 11) := box17503_14_gram636_run0Rows.map Grid.ofRows
private theorem box17503_14_gram636_run0_eq : (box17503_14_gram635_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a251725121a097a175a1a251a941215051a850a8918484a1a081)) = box17503_14_gram636_run0 := by decide +kernel

private def box17503_14_gram636_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram636_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a251725121a097a175a1))).map Grid.toRows)
private def box17503_14_gram636_run8 : Option (Grid 11) := box17503_14_gram636_run8Rows.map Grid.ofRows
private theorem box17503_14_gram636_run8_eq : (box17503_14_gram636_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a251725121a097a175a1)) = box17503_14_gram636_run8 := by decide +kernel

private def box17503_14_gram636_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram636_run8.bind (run row17503Orientation.signs 3 0xa52121a05120))).map Grid.toRows)
private def box17503_14_gram636_run16 : Option (Grid 11) := box17503_14_gram636_run16Rows.map Grid.ofRows
private theorem box17503_14_gram636_run16_eq : (box17503_14_gram636_run8.bind (run row17503Orientation.signs 3 0xa52121a05120)) = box17503_14_gram636_run16 := by decide +kernel

private theorem box17503_14_gram636_run : box17503_14_gram635_left.bind (run row17503Orientation.signs 19 0xa52121a05120a21021a99276a251725121a097a175a1a251a941215051a850a8918484a1a081) = box17503_14_gram636_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa52121a05120a21021a99276a251725121a097a175a1a251a941215051a850a8918484a1a081 box17503_14_gram636_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa52121a05120a21021a99276a251725121a097a175a1 box17503_14_gram636_run8_eq (box17503_14_gram636_run16_eq))

def box17503_14_gram636 : Tree 11 := .close 19 0xa52121a05120a21021a99276a251725121a097a175a1a251a941215051a850a8918484a1a081
private theorem box17503_14_gram636_checked : box17503_14_gram636.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram635_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram636_run (by decide +kernel)

private def box17503_14_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram635_right.bind (run row17503Orientation.signs 8 0x924121304210321021a940989276329491a290a2905292a142a1a25172514251502121a092769543a251725121a0938497a175a154a14381a251a941215053a891a851a850a851a4918484a1a381a081))).map Grid.toRows)
private def box17503_14_gram637_run0 : Option (Grid 11) := box17503_14_gram637_run0Rows.map Grid.ofRows
private theorem box17503_14_gram637_run0_eq : (box17503_14_gram635_right.bind (run row17503Orientation.signs 8 0x924121304210321021a940989276329491a290a2905292a142a1a25172514251502121a092769543a251725121a0938497a175a154a14381a251a941215053a891a851a850a851a4918484a1a381a081)) = box17503_14_gram637_run0 := by decide +kernel

private def box17503_14_gram637_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram637_run0.bind (run row17503Orientation.signs 8 0x924121304210321021a940989276329491a290a2905292a142a1a25172514251502121a092769543a251725121a0938497a175a154a14381a251a941215053a8))).map Grid.toRows)
private def box17503_14_gram637_run8 : Option (Grid 11) := box17503_14_gram637_run8Rows.map Grid.ofRows
private theorem box17503_14_gram637_run8_eq : (box17503_14_gram637_run0.bind (run row17503Orientation.signs 8 0x924121304210321021a940989276329491a290a2905292a142a1a25172514251502121a092769543a251725121a0938497a175a154a14381a251a941215053a8)) = box17503_14_gram637_run8 := by decide +kernel

private def box17503_14_gram637_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram637_run8.bind (run row17503Orientation.signs 8 0x924121304210321021a940989276329491a290a2905292a142a1a25172514251502121a092769543a251725121a09384))).map Grid.toRows)
private def box17503_14_gram637_run16 : Option (Grid 11) := box17503_14_gram637_run16Rows.map Grid.ofRows
private theorem box17503_14_gram637_run16_eq : (box17503_14_gram637_run8.bind (run row17503Orientation.signs 8 0x924121304210321021a940989276329491a290a2905292a142a1a25172514251502121a092769543a251725121a09384)) = box17503_14_gram637_run16 := by decide +kernel

private def box17503_14_gram637_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram637_run16.bind (run row17503Orientation.signs 8 0x924121304210321021a940989276329491a290a2905292a142a1a25172514251))).map Grid.toRows)
private def box17503_14_gram637_run24 : Option (Grid 11) := box17503_14_gram637_run24Rows.map Grid.ofRows
private theorem box17503_14_gram637_run24_eq : (box17503_14_gram637_run16.bind (run row17503Orientation.signs 8 0x924121304210321021a940989276329491a290a2905292a142a1a25172514251)) = box17503_14_gram637_run24 := by decide +kernel

private def box17503_14_gram637_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram637_run24.bind (run row17503Orientation.signs 8 0x924121304210321021a9409892763294))).map Grid.toRows)
private def box17503_14_gram637_run32 : Option (Grid 11) := box17503_14_gram637_run32Rows.map Grid.ofRows
private theorem box17503_14_gram637_run32_eq : (box17503_14_gram637_run24.bind (run row17503Orientation.signs 8 0x924121304210321021a9409892763294)) = box17503_14_gram637_run32 := by decide +kernel

private theorem box17503_14_gram637_run : box17503_14_gram635_right.bind (run row17503Orientation.signs 40 0x924121304210321021a940989276329491a290a2905292a142a1a25172514251502121a092769543a251725121a0938497a175a154a14381a251a941215053a891a851a850a851a4918484a1a381a081) = box17503_14_gram637_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x924121304210321021a940989276329491a290a2905292a142a1a25172514251502121a092769543a251725121a0938497a175a154a14381a251a941215053a891a851a850a851a4918484a1a381a081 box17503_14_gram637_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x924121304210321021a940989276329491a290a2905292a142a1a25172514251502121a092769543a251725121a0938497a175a154a14381a251a941215053a8 box17503_14_gram637_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x924121304210321021a940989276329491a290a2905292a142a1a25172514251502121a092769543a251725121a09384 box17503_14_gram637_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x924121304210321021a940989276329491a290a2905292a142a1a25172514251 box17503_14_gram637_run24_eq (box17503_14_gram637_run32_eq))))

def box17503_14_gram637 : Tree 11 := .close 40 0x924121304210321021a940989276329491a290a2905292a142a1a25172514251502121a092769543a251725121a0938497a175a154a14381a251a941215053a891a851a850a851a4918484a1a381a081
private theorem box17503_14_gram637_checked : box17503_14_gram637.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram635_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram637_run (by decide +kernel)

def box17503_14_gram635 : Tree 11 := .split 3 0x904191a88031 1 10 (83546809029228) box17503_14_gram636 box17503_14_gram637
private theorem box17503_14_gram635_checked : box17503_14_gram635.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram633_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram635_run box17503_14_gram635_left_eq box17503_14_gram635_right_eq box17503_14_gram636_checked box17503_14_gram637_checked

def box17503_14_gram633 : Tree 11 := .split 3 0xa04140314381 1 8 (188687280159868) box17503_14_gram634 box17503_14_gram635
private theorem box17503_14_gram633_checked : box17503_14_gram633.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram632_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram633_run box17503_14_gram633_left_eq box17503_14_gram633_right_eq box17503_14_gram634_checked box17503_14_gram635_checked

private def box17503_14_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram632_right.bind (run row17503Orientation.signs 4 0x54a151a8a083a381))).map Grid.toRows)
private def box17503_14_gram638_run0 : Option (Grid 11) := box17503_14_gram638_run0Rows.map Grid.ofRows
private theorem box17503_14_gram638_run0_eq : (box17503_14_gram632_right.bind (run row17503Orientation.signs 4 0x54a151a8a083a381)) = box17503_14_gram638_run0 := by decide +kernel

private theorem box17503_14_gram638_run : box17503_14_gram632_right.bind (run row17503Orientation.signs 4 0x54a151a8a083a381) = box17503_14_gram638_run0 :=
  box17503_14_gram638_run0_eq

private def box17503_14_gram638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram638_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram638_left : Option (Grid 11) := box17503_14_gram638_leftRows.map Grid.ofRows
private theorem box17503_14_gram638_left_eq : splitChild? row17503Orientation.signs box17503_14_gram638_run0 0 0 1 8 (188687280159868) false = box17503_14_gram638_left := by decide +kernel

private def box17503_14_gram638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram638_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram638_right : Option (Grid 11) := box17503_14_gram638_rightRows.map Grid.ofRows
private theorem box17503_14_gram638_right_eq : splitChild? row17503Orientation.signs box17503_14_gram638_run0 0 0 1 8 (188687280159868) true = box17503_14_gram638_right := by decide +kernel

private def box17503_14_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram638_left.bind (run row17503Orientation.signs 8 0x972121a72197729692769785928597629571729692859762957172969276928597629571725182a021a07296a285928595439762725182a021a053a872969276a285928595437251a32182a021a0321053a8a285a32182a021a03210a28582a0a28582a0a28582a021a0938487a175a154a14381a251215051a850a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram639_run0 : Option (Grid 11) := box17503_14_gram639_run0Rows.map Grid.ofRows
private theorem box17503_14_gram639_run0_eq : (box17503_14_gram638_left.bind (run row17503Orientation.signs 8 0x972121a72197729692769785928597629571729692859762957172969276928597629571725182a021a07296a285928595439762725182a021a053a872969276a285928595437251a32182a021a0321053a8a285a32182a021a03210a28582a0a28582a0a28582a021a0938487a175a154a14381a251215051a850a8918487a384a1a381a0818031)) = box17503_14_gram639_run0 := by decide +kernel

private def box17503_14_gram639_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram639_run0.bind (run row17503Orientation.signs 8 0x972121a72197729692769785928597629571729692859762957172969276928597629571725182a021a07296a285928595439762725182a021a053a872969276a285928595437251a32182a021a0321053a8a285a32182a021a03210a28582a0a28582a0a28582a021a0938487a175a154a14381a2512150))).map Grid.toRows)
private def box17503_14_gram639_run8 : Option (Grid 11) := box17503_14_gram639_run8Rows.map Grid.ofRows
private theorem box17503_14_gram639_run8_eq : (box17503_14_gram639_run0.bind (run row17503Orientation.signs 8 0x972121a72197729692769785928597629571729692859762957172969276928597629571725182a021a07296a285928595439762725182a021a053a872969276a285928595437251a32182a021a0321053a8a285a32182a021a03210a28582a0a28582a0a28582a021a0938487a175a154a14381a2512150)) = box17503_14_gram639_run8 := by decide +kernel

private def box17503_14_gram639_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram639_run8.bind (run row17503Orientation.signs 8 0x972121a72197729692769785928597629571729692859762957172969276928597629571725182a021a07296a285928595439762725182a021a053a872969276a285928595437251a32182a021a0321053a8a285a32182a021a03210a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_14_gram639_run16 : Option (Grid 11) := box17503_14_gram639_run16Rows.map Grid.ofRows
private theorem box17503_14_gram639_run16_eq : (box17503_14_gram639_run8.bind (run row17503Orientation.signs 8 0x972121a72197729692769785928597629571729692859762957172969276928597629571725182a021a07296a285928595439762725182a021a053a872969276a285928595437251a32182a021a0321053a8a285a32182a021a03210a28582a0a28582a0a28582a0)) = box17503_14_gram639_run16 := by decide +kernel

private def box17503_14_gram639_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram639_run16.bind (run row17503Orientation.signs 8 0x972121a72197729692769785928597629571729692859762957172969276928597629571725182a021a07296a285928595439762725182a021a053a872969276a285928595437251a32182a021a0321053a8a285a32182a0))).map Grid.toRows)
private def box17503_14_gram639_run24 : Option (Grid 11) := box17503_14_gram639_run24Rows.map Grid.ofRows
private theorem box17503_14_gram639_run24_eq : (box17503_14_gram639_run16.bind (run row17503Orientation.signs 8 0x972121a72197729692769785928597629571729692859762957172969276928597629571725182a021a07296a285928595439762725182a021a053a872969276a285928595437251a32182a021a0321053a8a285a32182a0)) = box17503_14_gram639_run24 := by decide +kernel

private def box17503_14_gram639_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram639_run24.bind (run row17503Orientation.signs 8 0x972121a72197729692769785928597629571729692859762957172969276928597629571725182a021a07296a285928595439762725182a021a053a872969276a285928595437251))).map Grid.toRows)
private def box17503_14_gram639_run32 : Option (Grid 11) := box17503_14_gram639_run32Rows.map Grid.ofRows
private theorem box17503_14_gram639_run32_eq : (box17503_14_gram639_run24.bind (run row17503Orientation.signs 8 0x972121a72197729692769785928597629571729692859762957172969276928597629571725182a021a07296a285928595439762725182a021a053a872969276a285928595437251)) = box17503_14_gram639_run32 := by decide +kernel

private def box17503_14_gram639_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram639_run32.bind (run row17503Orientation.signs 8 0x972121a72197729692769785928597629571729692859762957172969276928597629571725182a021a07296a285928595439762725182a0))).map Grid.toRows)
private def box17503_14_gram639_run40 : Option (Grid 11) := box17503_14_gram639_run40Rows.map Grid.ofRows
private theorem box17503_14_gram639_run40_eq : (box17503_14_gram639_run32.bind (run row17503Orientation.signs 8 0x972121a72197729692769785928597629571729692859762957172969276928597629571725182a021a07296a285928595439762725182a0)) = box17503_14_gram639_run40 := by decide +kernel

private def box17503_14_gram639_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram639_run40.bind (run row17503Orientation.signs 8 0x972121a72197729692769785928597629571729692859762957172969276928597629571725182a0))).map Grid.toRows)
private def box17503_14_gram639_run48 : Option (Grid 11) := box17503_14_gram639_run48Rows.map Grid.ofRows
private theorem box17503_14_gram639_run48_eq : (box17503_14_gram639_run40.bind (run row17503Orientation.signs 8 0x972121a72197729692769785928597629571729692859762957172969276928597629571725182a0)) = box17503_14_gram639_run48 := by decide +kernel

private def box17503_14_gram639_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram639_run48.bind (run row17503Orientation.signs 8 0x972121a72197729692769785928597629571729692859762))).map Grid.toRows)
private def box17503_14_gram639_run56 : Option (Grid 11) := box17503_14_gram639_run56Rows.map Grid.ofRows
private theorem box17503_14_gram639_run56_eq : (box17503_14_gram639_run48.bind (run row17503Orientation.signs 8 0x972121a72197729692769785928597629571729692859762)) = box17503_14_gram639_run56 := by decide +kernel

private def box17503_14_gram639_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram639_run56.bind (run row17503Orientation.signs 4 0x972121a721977296))).map Grid.toRows)
private def box17503_14_gram639_run64 : Option (Grid 11) := box17503_14_gram639_run64Rows.map Grid.ofRows
private theorem box17503_14_gram639_run64_eq : (box17503_14_gram639_run56.bind (run row17503Orientation.signs 4 0x972121a721977296)) = box17503_14_gram639_run64 := by decide +kernel

private theorem box17503_14_gram639_run : box17503_14_gram638_left.bind (run row17503Orientation.signs 68 0x972121a72197729692769785928597629571729692859762957172969276928597629571725182a021a07296a285928595439762725182a021a053a872969276a285928595437251a32182a021a0321053a8a285a32182a021a03210a28582a0a28582a0a28582a021a0938487a175a154a14381a251215051a850a8918487a384a1a381a0818031) = box17503_14_gram639_run64 :=
  run_from_eq row17503Orientation.signs 8 60 0x972121a72197729692769785928597629571729692859762957172969276928597629571725182a021a07296a285928595439762725182a021a053a872969276a285928595437251a32182a021a0321053a8a285a32182a021a03210a28582a0a28582a0a28582a021a0938487a175a154a14381a251215051a850a8918487a384a1a381a0818031 box17503_14_gram639_run0_eq (run_from_eq row17503Orientation.signs 8 52 0x972121a72197729692769785928597629571729692859762957172969276928597629571725182a021a07296a285928595439762725182a021a053a872969276a285928595437251a32182a021a0321053a8a285a32182a021a03210a28582a0a28582a0a28582a021a0938487a175a154a14381a2512150 box17503_14_gram639_run8_eq (run_from_eq row17503Orientation.signs 8 44 0x972121a72197729692769785928597629571729692859762957172969276928597629571725182a021a07296a285928595439762725182a021a053a872969276a285928595437251a32182a021a0321053a8a285a32182a021a03210a28582a0a28582a0a28582a0 box17503_14_gram639_run16_eq (run_from_eq row17503Orientation.signs 8 36 0x972121a72197729692769785928597629571729692859762957172969276928597629571725182a021a07296a285928595439762725182a021a053a872969276a285928595437251a32182a021a0321053a8a285a32182a0 box17503_14_gram639_run24_eq (run_from_eq row17503Orientation.signs 8 28 0x972121a72197729692769785928597629571729692859762957172969276928597629571725182a021a07296a285928595439762725182a021a053a872969276a285928595437251 box17503_14_gram639_run32_eq (run_from_eq row17503Orientation.signs 8 20 0x972121a72197729692769785928597629571729692859762957172969276928597629571725182a021a07296a285928595439762725182a0 box17503_14_gram639_run40_eq (run_from_eq row17503Orientation.signs 8 12 0x972121a72197729692769785928597629571729692859762957172969276928597629571725182a0 box17503_14_gram639_run48_eq (run_from_eq row17503Orientation.signs 8 4 0x972121a72197729692769785928597629571729692859762 box17503_14_gram639_run56_eq (box17503_14_gram639_run64_eq))))))))

def box17503_14_gram639 : Tree 11 := .close 68 0x972121a72197729692769785928597629571729692859762957172969276928597629571725182a021a07296a285928595439762725182a021a053a872969276a285928595437251a32182a021a0321053a8a285a32182a021a03210a28582a0a28582a0a28582a021a0938487a175a154a14381a251215051a850a8918487a384a1a381a0818031
private theorem box17503_14_gram639_checked : box17503_14_gram639.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram638_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram639_run (by decide +kernel)

private def box17503_14_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram638_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25121a0a28582a0a28582a0a251425121a075a154a143817451a251215075a891a851a850a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram640_run0 : Option (Grid 11) := box17503_14_gram640_run0Rows.map Grid.ofRows
private theorem box17503_14_gram640_run0_eq : (box17503_14_gram638_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25121a0a28582a0a28582a0a251425121a075a154a143817451a251215075a891a851a850a8918487a384a1a381a0818031)) = box17503_14_gram640_run0 := by decide +kernel

private def box17503_14_gram640_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram640_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25121a0a28582a0a28582a0a251425121a075a154a143817451a251215075a891a8))).map Grid.toRows)
private def box17503_14_gram640_run8 : Option (Grid 11) := box17503_14_gram640_run8Rows.map Grid.ofRows
private theorem box17503_14_gram640_run8_eq : (box17503_14_gram640_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25121a0a28582a0a28582a0a251425121a075a154a143817451a251215075a891a8)) = box17503_14_gram640_run8 := by decide +kernel

private def box17503_14_gram640_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram640_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25121a0a28582a0a28582a0a251425121a0))).map Grid.toRows)
private def box17503_14_gram640_run16 : Option (Grid 11) := box17503_14_gram640_run16Rows.map Grid.ofRows
private theorem box17503_14_gram640_run16_eq : (box17503_14_gram640_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25121a0a28582a0a28582a0a251425121a0)) = box17503_14_gram640_run16 := by decide +kernel

private def box17503_14_gram640_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram640_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a251))).map Grid.toRows)
private def box17503_14_gram640_run24 : Option (Grid 11) := box17503_14_gram640_run24Rows.map Grid.ofRows
private theorem box17503_14_gram640_run24_eq : (box17503_14_gram640_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a251)) = box17503_14_gram640_run24 := by decide +kernel

private def box17503_14_gram640_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram640_run24.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_14_gram640_run32 : Option (Grid 11) := box17503_14_gram640_run32Rows.map Grid.ofRows
private theorem box17503_14_gram640_run32_eq : (box17503_14_gram640_run24.bind (run row17503Orientation.signs 1 0xa285)) = box17503_14_gram640_run32 := by decide +kernel

private theorem box17503_14_gram640_run : box17503_14_gram638_right.bind (run row17503Orientation.signs 33 0xa28582a0a28582a0a28582a0a28582a0a25121a0a28582a0a28582a0a251425121a075a154a143817451a251215075a891a851a850a8918487a384a1a381a0818031) = box17503_14_gram640_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa28582a0a28582a0a28582a0a28582a0a25121a0a28582a0a28582a0a251425121a075a154a143817451a251215075a891a851a850a8918487a384a1a381a0818031 box17503_14_gram640_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa28582a0a28582a0a28582a0a28582a0a25121a0a28582a0a28582a0a251425121a075a154a143817451a251215075a891a8 box17503_14_gram640_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a28582a0a28582a0a25121a0a28582a0a28582a0a251425121a0 box17503_14_gram640_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a0a28582a0a251 box17503_14_gram640_run24_eq (box17503_14_gram640_run32_eq))))

private def box17503_14_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram640_run32 0 0 1 10 (83546809029228) false).map Grid.toRows)
private def box17503_14_gram640_left : Option (Grid 11) := box17503_14_gram640_leftRows.map Grid.ofRows
private theorem box17503_14_gram640_left_eq : splitChild? row17503Orientation.signs box17503_14_gram640_run32 0 0 1 10 (83546809029228) false = box17503_14_gram640_left := by decide +kernel

private def box17503_14_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram640_run32 0 0 1 10 (83546809029228) true).map Grid.toRows)
private def box17503_14_gram640_right : Option (Grid 11) := box17503_14_gram640_rightRows.map Grid.ofRows
private theorem box17503_14_gram640_right_eq : splitChild? row17503Orientation.signs box17503_14_gram640_run32 0 0 1 10 (83546809029228) true = box17503_14_gram640_right := by decide +kernel

private def box17503_14_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram640_left.bind (run row17503Orientation.signs 8 0x943292a142a1932121a0321021a9429892769384918497a184a192a1a081a2517251a94121a0))).map Grid.toRows)
private def box17503_14_gram641_run0 : Option (Grid 11) := box17503_14_gram641_run0Rows.map Grid.ofRows
private theorem box17503_14_gram641_run0_eq : (box17503_14_gram640_left.bind (run row17503Orientation.signs 8 0x943292a142a1932121a0321021a9429892769384918497a184a192a1a081a2517251a94121a0)) = box17503_14_gram641_run0 := by decide +kernel

private def box17503_14_gram641_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram641_run0.bind (run row17503Orientation.signs 8 0x943292a142a1932121a0321021a94298927693849184))).map Grid.toRows)
private def box17503_14_gram641_run8 : Option (Grid 11) := box17503_14_gram641_run8Rows.map Grid.ofRows
private theorem box17503_14_gram641_run8_eq : (box17503_14_gram641_run0.bind (run row17503Orientation.signs 8 0x943292a142a1932121a0321021a94298927693849184)) = box17503_14_gram641_run8 := by decide +kernel

private def box17503_14_gram641_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram641_run8.bind (run row17503Orientation.signs 3 0x943292a142a1))).map Grid.toRows)
private def box17503_14_gram641_run16 : Option (Grid 11) := box17503_14_gram641_run16Rows.map Grid.ofRows
private theorem box17503_14_gram641_run16_eq : (box17503_14_gram641_run8.bind (run row17503Orientation.signs 3 0x943292a142a1)) = box17503_14_gram641_run16 := by decide +kernel

private theorem box17503_14_gram641_run : box17503_14_gram640_left.bind (run row17503Orientation.signs 19 0x943292a142a1932121a0321021a9429892769384918497a184a192a1a081a2517251a94121a0) = box17503_14_gram641_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x943292a142a1932121a0321021a9429892769384918497a184a192a1a081a2517251a94121a0 box17503_14_gram641_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x943292a142a1932121a0321021a94298927693849184 box17503_14_gram641_run8_eq (box17503_14_gram641_run16_eq))

def box17503_14_gram641 : Tree 11 := .close 19 0x943292a142a1932121a0321021a9429892769384918497a184a192a1a081a2517251a94121a0
private theorem box17503_14_gram641_checked : box17503_14_gram641.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram640_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram641_run (by decide +kernel)

private def box17503_14_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram640_right.bind (run row17503Orientation.signs 8 0x97a4976292a1a2517251a941a92121a091a851a872969276a285918497a184a174a192a1a0817251a94182a021a0))).map Grid.toRows)
private def box17503_14_gram642_run0 : Option (Grid 11) := box17503_14_gram642_run0Rows.map Grid.ofRows
private theorem box17503_14_gram642_run0_eq : (box17503_14_gram640_right.bind (run row17503Orientation.signs 8 0x97a4976292a1a2517251a941a92121a091a851a872969276a285918497a184a174a192a1a0817251a94182a021a0)) = box17503_14_gram642_run0 := by decide +kernel

private def box17503_14_gram642_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram642_run0.bind (run row17503Orientation.signs 8 0x97a4976292a1a2517251a941a92121a091a851a872969276a285918497a1))).map Grid.toRows)
private def box17503_14_gram642_run8 : Option (Grid 11) := box17503_14_gram642_run8Rows.map Grid.ofRows
private theorem box17503_14_gram642_run8_eq : (box17503_14_gram642_run0.bind (run row17503Orientation.signs 8 0x97a4976292a1a2517251a941a92121a091a851a872969276a285918497a1)) = box17503_14_gram642_run8 := by decide +kernel

private def box17503_14_gram642_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram642_run8.bind (run row17503Orientation.signs 7 0x97a4976292a1a2517251a941a921))).map Grid.toRows)
private def box17503_14_gram642_run16 : Option (Grid 11) := box17503_14_gram642_run16Rows.map Grid.ofRows
private theorem box17503_14_gram642_run16_eq : (box17503_14_gram642_run8.bind (run row17503Orientation.signs 7 0x97a4976292a1a2517251a941a921)) = box17503_14_gram642_run16 := by decide +kernel

private theorem box17503_14_gram642_run : box17503_14_gram640_right.bind (run row17503Orientation.signs 23 0x97a4976292a1a2517251a941a92121a091a851a872969276a285918497a184a174a192a1a0817251a94182a021a0) = box17503_14_gram642_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x97a4976292a1a2517251a941a92121a091a851a872969276a285918497a184a174a192a1a0817251a94182a021a0 box17503_14_gram642_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x97a4976292a1a2517251a941a92121a091a851a872969276a285918497a1 box17503_14_gram642_run8_eq (box17503_14_gram642_run16_eq))

def box17503_14_gram642 : Tree 11 := .close 23 0x97a4976292a1a2517251a941a92121a091a851a872969276a285918497a184a174a192a1a0817251a94182a021a0
private theorem box17503_14_gram642_checked : box17503_14_gram642.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram640_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram642_run (by decide +kernel)

def box17503_14_gram640 : Tree 11 := .split 33 0xa28582a0a28582a0a28582a0a28582a0a25121a0a28582a0a28582a0a251425121a075a154a143817451a251215075a891a851a850a8918487a384a1a381a0818031 1 10 (83546809029228) box17503_14_gram641 box17503_14_gram642
private theorem box17503_14_gram640_checked : box17503_14_gram640.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram638_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram640_run box17503_14_gram640_left_eq box17503_14_gram640_right_eq box17503_14_gram641_checked box17503_14_gram642_checked

def box17503_14_gram638 : Tree 11 := .split 4 0x54a151a8a083a381 1 8 (188687280159868) box17503_14_gram639 box17503_14_gram640
private theorem box17503_14_gram638_checked : box17503_14_gram638.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram632_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram638_run box17503_14_gram638_left_eq box17503_14_gram638_right_eq box17503_14_gram639_checked box17503_14_gram640_checked

def box17503_14_gram632 : Tree 11 := .split 0 0x0 8 10 (-89710961707705) box17503_14_gram633 box17503_14_gram638
theorem box17503_14_gram632_checked : box17503_14_gram632.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram631_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram632_run box17503_14_gram632_left_eq box17503_14_gram632_right_eq box17503_14_gram633_checked box17503_14_gram638_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

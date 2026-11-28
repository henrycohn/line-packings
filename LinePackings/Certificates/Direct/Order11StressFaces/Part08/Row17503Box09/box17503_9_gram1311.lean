module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_9_gram1311_run : box17503_9_gram1310_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1310_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1310_left

private def box17503_9_gram1311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1310_left 0 0 1 8 (174126806918569) false).map Grid.toRows)
private def box17503_9_gram1311_left : Option (Grid 11) := box17503_9_gram1311_leftRows.map Grid.ofRows
private theorem box17503_9_gram1311_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1310_left 0 0 1 8 (174126806918569) false = box17503_9_gram1311_left := by decide +kernel

private def box17503_9_gram1311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1310_left 0 0 1 8 (174126806918569) true).map Grid.toRows)
private def box17503_9_gram1311_right : Option (Grid 11) := box17503_9_gram1311_rightRows.map Grid.ofRows
private theorem box17503_9_gram1311_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1310_left 0 0 1 8 (174126806918569) true = box17503_9_gram1311_right := by decide +kernel

private def box17503_9_gram1312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1311_left.bind (run row17503Orientation.signs 4 0xa081a083a3818031))).map Grid.toRows)
private def box17503_9_gram1312_run0 : Option (Grid 11) := box17503_9_gram1312_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1312_run0_eq : (box17503_9_gram1311_left.bind (run row17503Orientation.signs 4 0xa081a083a3818031)) = box17503_9_gram1312_run0 := by decide +kernel

private theorem box17503_9_gram1312_run : box17503_9_gram1311_left.bind (run row17503Orientation.signs 4 0xa081a083a3818031) = box17503_9_gram1312_run0 :=
  box17503_9_gram1312_run0_eq

private def box17503_9_gram1312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1312_run0 0 0 1 10 (110497207829156) false).map Grid.toRows)
private def box17503_9_gram1312_left : Option (Grid 11) := box17503_9_gram1312_leftRows.map Grid.ofRows
private theorem box17503_9_gram1312_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1312_run0 0 0 1 10 (110497207829156) false = box17503_9_gram1312_left := by decide +kernel

private def box17503_9_gram1312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1312_run0 0 0 1 10 (110497207829156) true).map Grid.toRows)
private def box17503_9_gram1312_right : Option (Grid 11) := box17503_9_gram1312_rightRows.map Grid.ofRows
private theorem box17503_9_gram1312_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1312_run0 0 0 1 10 (110497207829156) true = box17503_9_gram1312_right := by decide +kernel

private def box17503_9_gram1313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1312_left.bind (run row17503Orientation.signs 8 0x93212130321021a99276a2857285918475a1978184a082a05187a974918375a174a140a1978174819381a25171a851a85187a08787a175a175a851a8918487a384a1a381a081a371))).map Grid.toRows)
private def box17503_9_gram1313_run0 : Option (Grid 11) := box17503_9_gram1313_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1313_run0_eq : (box17503_9_gram1312_left.bind (run row17503Orientation.signs 8 0x93212130321021a99276a2857285918475a1978184a082a05187a974918375a174a140a1978174819381a25171a851a85187a08787a175a175a851a8918487a384a1a381a081a371)) = box17503_9_gram1313_run0 := by decide +kernel

private def box17503_9_gram1313_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1313_run0.bind (run row17503Orientation.signs 8 0x93212130321021a99276a2857285918475a1978184a082a05187a974918375a174a140a1978174819381a25171a851a85187a08787a175a1))).map Grid.toRows)
private def box17503_9_gram1313_run8 : Option (Grid 11) := box17503_9_gram1313_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1313_run8_eq : (box17503_9_gram1313_run0.bind (run row17503Orientation.signs 8 0x93212130321021a99276a2857285918475a1978184a082a05187a974918375a174a140a1978174819381a25171a851a85187a08787a175a1)) = box17503_9_gram1313_run8 := by decide +kernel

private def box17503_9_gram1313_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1313_run8.bind (run row17503Orientation.signs 8 0x93212130321021a99276a2857285918475a1978184a082a05187a974918375a174a140a197817481))).map Grid.toRows)
private def box17503_9_gram1313_run16 : Option (Grid 11) := box17503_9_gram1313_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1313_run16_eq : (box17503_9_gram1313_run8.bind (run row17503Orientation.signs 8 0x93212130321021a99276a2857285918475a1978184a082a05187a974918375a174a140a197817481)) = box17503_9_gram1313_run16 := by decide +kernel

private def box17503_9_gram1313_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1313_run16.bind (run row17503Orientation.signs 8 0x93212130321021a99276a2857285918475a1978184a082a0))).map Grid.toRows)
private def box17503_9_gram1313_run24 : Option (Grid 11) := box17503_9_gram1313_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1313_run24_eq : (box17503_9_gram1313_run16.bind (run row17503Orientation.signs 8 0x93212130321021a99276a2857285918475a1978184a082a0)) = box17503_9_gram1313_run24 := by decide +kernel

private def box17503_9_gram1313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1313_run24.bind (run row17503Orientation.signs 4 0x93212130321021a9))).map Grid.toRows)
private def box17503_9_gram1313_run32 : Option (Grid 11) := box17503_9_gram1313_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1313_run32_eq : (box17503_9_gram1313_run24.bind (run row17503Orientation.signs 4 0x93212130321021a9)) = box17503_9_gram1313_run32 := by decide +kernel

private theorem box17503_9_gram1313_run : box17503_9_gram1312_left.bind (run row17503Orientation.signs 36 0x93212130321021a99276a2857285918475a1978184a082a05187a974918375a174a140a1978174819381a25171a851a85187a08787a175a175a851a8918487a384a1a381a081a371) = box17503_9_gram1313_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x93212130321021a99276a2857285918475a1978184a082a05187a974918375a174a140a1978174819381a25171a851a85187a08787a175a175a851a8918487a384a1a381a081a371 box17503_9_gram1313_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x93212130321021a99276a2857285918475a1978184a082a05187a974918375a174a140a1978174819381a25171a851a85187a08787a175a1 box17503_9_gram1313_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x93212130321021a99276a2857285918475a1978184a082a05187a974918375a174a140a197817481 box17503_9_gram1313_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x93212130321021a99276a2857285918475a1978184a082a0 box17503_9_gram1313_run24_eq (box17503_9_gram1313_run32_eq))))

def box17503_9_gram1313 : Tree 11 := .close 36 0x93212130321021a99276a2857285918475a1978184a082a05187a974918375a174a140a1978174819381a25171a851a85187a08787a175a175a851a8918487a384a1a381a081a371
private theorem box17503_9_gram1313_checked : box17503_9_gram1313.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1312_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1313_run (by decide +kernel)

private def box17503_9_gram1314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1312_right.bind (run row17503Orientation.signs 8 0x918354a19381904151a851a4918484a1a371))).map Grid.toRows)
private def box17503_9_gram1314_run0 : Option (Grid 11) := box17503_9_gram1314_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1314_run0_eq : (box17503_9_gram1312_right.bind (run row17503Orientation.signs 8 0x918354a19381904151a851a4918484a1a371)) = box17503_9_gram1314_run0 := by decide +kernel

private def box17503_9_gram1314_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1314_run0.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_9_gram1314_run8 : Option (Grid 11) := box17503_9_gram1314_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1314_run8_eq : (box17503_9_gram1314_run0.bind (run row17503Orientation.signs 1 0x9183)) = box17503_9_gram1314_run8 := by decide +kernel

private theorem box17503_9_gram1314_run : box17503_9_gram1312_right.bind (run row17503Orientation.signs 9 0x918354a19381904151a851a4918484a1a371) = box17503_9_gram1314_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x918354a19381904151a851a4918484a1a371 box17503_9_gram1314_run0_eq (box17503_9_gram1314_run8_eq)

private def box17503_9_gram1314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1314_run8 0 0 8 10 (-35052199176745) false).map Grid.toRows)
private def box17503_9_gram1314_left : Option (Grid 11) := box17503_9_gram1314_leftRows.map Grid.ofRows
private theorem box17503_9_gram1314_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1314_run8 0 0 8 10 (-35052199176745) false = box17503_9_gram1314_left := by decide +kernel

private def box17503_9_gram1314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1314_run8 0 0 8 10 (-35052199176745) true).map Grid.toRows)
private def box17503_9_gram1314_right : Option (Grid 11) := box17503_9_gram1314_rightRows.map Grid.ofRows
private theorem box17503_9_gram1314_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1314_run8 0 0 8 10 (-35052199176745) true = box17503_9_gram1314_right := by decide +kernel

private def box17503_9_gram1315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1314_left.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a09276a285728582a0a285a974978182a075a871a8a08787a175a174a17451a25175a851a887a3a381))).map Grid.toRows)
private def box17503_9_gram1315_run0 : Option (Grid 11) := box17503_9_gram1315_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1315_run0_eq : (box17503_9_gram1314_left.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a09276a285728582a0a285a974978182a075a871a8a08787a175a174a17451a25175a851a887a3a381)) = box17503_9_gram1315_run0 := by decide +kernel

private def box17503_9_gram1315_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1315_run0.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a09276a285728582a0a285a974978182a075a871a8a08787a1))).map Grid.toRows)
private def box17503_9_gram1315_run8 : Option (Grid 11) := box17503_9_gram1315_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1315_run8_eq : (box17503_9_gram1315_run0.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a09276a285728582a0a285a974978182a075a871a8a08787a1)) = box17503_9_gram1315_run8 := by decide +kernel

private def box17503_9_gram1315_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1315_run8.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a09276a285728582a0))).map Grid.toRows)
private def box17503_9_gram1315_run16 : Option (Grid 11) := box17503_9_gram1315_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1315_run16_eq : (box17503_9_gram1315_run8.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a09276a285728582a0)) = box17503_9_gram1315_run16 := by decide +kernel

private def box17503_9_gram1315_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1315_run16.bind (run row17503Orientation.signs 1 0x7296))).map Grid.toRows)
private def box17503_9_gram1315_run24 : Option (Grid 11) := box17503_9_gram1315_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1315_run24_eq : (box17503_9_gram1315_run16.bind (run row17503Orientation.signs 1 0x7296)) = box17503_9_gram1315_run24 := by decide +kernel

private theorem box17503_9_gram1315_run : box17503_9_gram1314_left.bind (run row17503Orientation.signs 25 0x729697a492a1a92121a09276a285728582a0a285a974978182a075a871a8a08787a175a174a17451a25175a851a887a3a381) = box17503_9_gram1315_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x729697a492a1a92121a09276a285728582a0a285a974978182a075a871a8a08787a175a174a17451a25175a851a887a3a381 box17503_9_gram1315_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x729697a492a1a92121a09276a285728582a0a285a974978182a075a871a8a08787a1 box17503_9_gram1315_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x729697a492a1a92121a09276a285728582a0 box17503_9_gram1315_run16_eq (box17503_9_gram1315_run24_eq)))

def box17503_9_gram1315 : Tree 11 := .close 25 0x729697a492a1a92121a09276a285728582a0a285a974978182a075a871a8a08787a175a174a17451a25175a851a887a3a381
private theorem box17503_9_gram1315_checked : box17503_9_gram1315.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1314_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1315_run (by decide +kernel)

private def box17503_9_gram1316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1314_right.bind (run row17503Orientation.signs 8 0x8094905292a140a1a92121a09276a28572859781a94182a071a850a8a08787a175a1a25151a8918487a384a1a081))).map Grid.toRows)
private def box17503_9_gram1316_run0 : Option (Grid 11) := box17503_9_gram1316_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1316_run0_eq : (box17503_9_gram1314_right.bind (run row17503Orientation.signs 8 0x8094905292a140a1a92121a09276a28572859781a94182a071a850a8a08787a175a1a25151a8918487a384a1a081)) = box17503_9_gram1316_run0 := by decide +kernel

private def box17503_9_gram1316_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1316_run0.bind (run row17503Orientation.signs 8 0x8094905292a140a1a92121a09276a28572859781a94182a071a850a8a087))).map Grid.toRows)
private def box17503_9_gram1316_run8 : Option (Grid 11) := box17503_9_gram1316_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1316_run8_eq : (box17503_9_gram1316_run0.bind (run row17503Orientation.signs 8 0x8094905292a140a1a92121a09276a28572859781a94182a071a850a8a087)) = box17503_9_gram1316_run8 := by decide +kernel

private def box17503_9_gram1316_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1316_run8.bind (run row17503Orientation.signs 7 0x8094905292a140a1a92121a09276))).map Grid.toRows)
private def box17503_9_gram1316_run16 : Option (Grid 11) := box17503_9_gram1316_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1316_run16_eq : (box17503_9_gram1316_run8.bind (run row17503Orientation.signs 7 0x8094905292a140a1a92121a09276)) = box17503_9_gram1316_run16 := by decide +kernel

private theorem box17503_9_gram1316_run : box17503_9_gram1314_right.bind (run row17503Orientation.signs 23 0x8094905292a140a1a92121a09276a28572859781a94182a071a850a8a08787a175a1a25151a8918487a384a1a081) = box17503_9_gram1316_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x8094905292a140a1a92121a09276a28572859781a94182a071a850a8a08787a175a1a25151a8918487a384a1a081 box17503_9_gram1316_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x8094905292a140a1a92121a09276a28572859781a94182a071a850a8a087 box17503_9_gram1316_run8_eq (box17503_9_gram1316_run16_eq))

def box17503_9_gram1316 : Tree 11 := .close 23 0x8094905292a140a1a92121a09276a28572859781a94182a071a850a8a08787a175a1a25151a8918487a384a1a081
private theorem box17503_9_gram1316_checked : box17503_9_gram1316.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1314_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1316_run (by decide +kernel)

def box17503_9_gram1314 : Tree 11 := .split 9 0x918354a19381904151a851a4918484a1a371 8 10 (-35052199176745) box17503_9_gram1315 box17503_9_gram1316
private theorem box17503_9_gram1314_checked : box17503_9_gram1314.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1312_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1314_run box17503_9_gram1314_left_eq box17503_9_gram1314_right_eq box17503_9_gram1315_checked box17503_9_gram1316_checked

def box17503_9_gram1312 : Tree 11 := .split 4 0xa081a083a3818031 1 10 (110497207829156) box17503_9_gram1313 box17503_9_gram1314
private theorem box17503_9_gram1312_checked : box17503_9_gram1312.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1311_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1312_run box17503_9_gram1312_left_eq box17503_9_gram1312_right_eq box17503_9_gram1313_checked box17503_9_gram1314_checked

private def box17503_9_gram1317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1311_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_9_gram1317_run0 : Option (Grid 11) := box17503_9_gram1317_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1317_run0_eq : (box17503_9_gram1311_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_9_gram1317_run0 := by decide +kernel

private theorem box17503_9_gram1317_run : box17503_9_gram1311_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_9_gram1317_run0 :=
  box17503_9_gram1317_run0_eq

private def box17503_9_gram1317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1317_run0 0 0 1 10 (110497207829156) false).map Grid.toRows)
private def box17503_9_gram1317_left : Option (Grid 11) := box17503_9_gram1317_leftRows.map Grid.ofRows
private theorem box17503_9_gram1317_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1317_run0 0 0 1 10 (110497207829156) false = box17503_9_gram1317_left := by decide +kernel

private def box17503_9_gram1317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1317_run0 0 0 1 10 (110497207829156) true).map Grid.toRows)
private def box17503_9_gram1317_right : Option (Grid 11) := box17503_9_gram1317_rightRows.map Grid.ofRows
private theorem box17503_9_gram1317_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1317_run0 0 0 1 10 (110497207829156) true = box17503_9_gram1317_right := by decide +kernel

private def box17503_9_gram1318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1317_left.bind (run row17503Orientation.signs 7 0x918387a187a575a151a8918484a1))).map Grid.toRows)
private def box17503_9_gram1318_run0 : Option (Grid 11) := box17503_9_gram1318_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1318_run0_eq : (box17503_9_gram1317_left.bind (run row17503Orientation.signs 7 0x918387a187a575a151a8918484a1)) = box17503_9_gram1318_run0 := by decide +kernel

private theorem box17503_9_gram1318_run : box17503_9_gram1317_left.bind (run row17503Orientation.signs 7 0x918387a187a575a151a8918484a1) = box17503_9_gram1318_run0 :=
  box17503_9_gram1318_run0_eq

private def box17503_9_gram1318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1318_run0 0 0 8 10 (-35052199176745) false).map Grid.toRows)
private def box17503_9_gram1318_left : Option (Grid 11) := box17503_9_gram1318_leftRows.map Grid.ofRows
private theorem box17503_9_gram1318_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1318_run0 0 0 8 10 (-35052199176745) false = box17503_9_gram1318_left := by decide +kernel

private def box17503_9_gram1318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1318_run0 0 0 8 10 (-35052199176745) true).map Grid.toRows)
private def box17503_9_gram1318_right : Option (Grid 11) := box17503_9_gram1318_rightRows.map Grid.ofRows
private theorem box17503_9_gram1318_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1318_run0 0 0 8 10 (-35052199176745) true = box17503_9_gram1318_right := by decide +kernel

private def box17503_9_gram1319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1318_left.bind (run row17503Orientation.signs 2 0x91839381))).map Grid.toRows)
private def box17503_9_gram1319_run0 : Option (Grid 11) := box17503_9_gram1319_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1319_run0_eq : (box17503_9_gram1318_left.bind (run row17503Orientation.signs 2 0x91839381)) = box17503_9_gram1319_run0 := by decide +kernel

private theorem box17503_9_gram1319_run : box17503_9_gram1318_left.bind (run row17503Orientation.signs 2 0x91839381) = box17503_9_gram1319_run0 :=
  box17503_9_gram1319_run0_eq

private def box17503_9_gram1319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1319_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram1319_left : Option (Grid 11) := box17503_9_gram1319_leftRows.map Grid.ofRows
private theorem box17503_9_gram1319_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1319_run0 0 0 1 8 (186321595754437) false = box17503_9_gram1319_left := by decide +kernel

private def box17503_9_gram1319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1319_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram1319_right : Option (Grid 11) := box17503_9_gram1319_rightRows.map Grid.ofRows
private theorem box17503_9_gram1319_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1319_run0 0 0 1 8 (186321595754437) true = box17503_9_gram1319_right := by decide +kernel

private def box17503_9_gram1320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1319_left.bind (run row17503Orientation.signs 8 0x8051502121305120321021a9927692a19781a2517251a941215075a871a851a850a8a08791849183708387a184a19381a0818031))).map Grid.toRows)
private def box17503_9_gram1320_run0 : Option (Grid 11) := box17503_9_gram1320_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1320_run0_eq : (box17503_9_gram1319_left.bind (run row17503Orientation.signs 8 0x8051502121305120321021a9927692a19781a2517251a941215075a871a851a850a8a08791849183708387a184a19381a0818031)) = box17503_9_gram1320_run0 := by decide +kernel

private def box17503_9_gram1320_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1320_run0.bind (run row17503Orientation.signs 8 0x8051502121305120321021a9927692a19781a2517251a941215075a871a851a850a8a087))).map Grid.toRows)
private def box17503_9_gram1320_run8 : Option (Grid 11) := box17503_9_gram1320_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1320_run8_eq : (box17503_9_gram1320_run0.bind (run row17503Orientation.signs 8 0x8051502121305120321021a9927692a19781a2517251a941215075a871a851a850a8a087)) = box17503_9_gram1320_run8 := by decide +kernel

private def box17503_9_gram1320_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1320_run8.bind (run row17503Orientation.signs 8 0x8051502121305120321021a9927692a19781a251))).map Grid.toRows)
private def box17503_9_gram1320_run16 : Option (Grid 11) := box17503_9_gram1320_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1320_run16_eq : (box17503_9_gram1320_run8.bind (run row17503Orientation.signs 8 0x8051502121305120321021a9927692a19781a251)) = box17503_9_gram1320_run16 := by decide +kernel

private def box17503_9_gram1320_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1320_run16.bind (run row17503Orientation.signs 2 0x80515021))).map Grid.toRows)
private def box17503_9_gram1320_run24 : Option (Grid 11) := box17503_9_gram1320_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1320_run24_eq : (box17503_9_gram1320_run16.bind (run row17503Orientation.signs 2 0x80515021)) = box17503_9_gram1320_run24 := by decide +kernel

private theorem box17503_9_gram1320_run : box17503_9_gram1319_left.bind (run row17503Orientation.signs 26 0x8051502121305120321021a9927692a19781a2517251a941215075a871a851a850a8a08791849183708387a184a19381a0818031) = box17503_9_gram1320_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x8051502121305120321021a9927692a19781a2517251a941215075a871a851a850a8a08791849183708387a184a19381a0818031 box17503_9_gram1320_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x8051502121305120321021a9927692a19781a2517251a941215075a871a851a850a8a087 box17503_9_gram1320_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x8051502121305120321021a9927692a19781a251 box17503_9_gram1320_run16_eq (box17503_9_gram1320_run24_eq)))

def box17503_9_gram1320 : Tree 11 := .close 26 0x8051502121305120321021a9927692a19781a2517251a941215075a871a851a850a8a08791849183708387a184a19381a0818031
private theorem box17503_9_gram1320_checked : box17503_9_gram1320.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1319_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1320_run (by decide +kernel)

private def box17503_9_gram1321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1319_right.bind (run row17503Orientation.signs 8 0x4098905292a1a9419276a2859183954382a097a893a897a17251a941918375a154a193814381a251903153a851a850a89184918384a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram1321_run0 : Option (Grid 11) := box17503_9_gram1321_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1321_run0_eq : (box17503_9_gram1319_right.bind (run row17503Orientation.signs 8 0x4098905292a1a9419276a2859183954382a097a893a897a17251a941918375a154a193814381a251903153a851a850a89184918384a140a1a3819381a0818031)) = box17503_9_gram1321_run0 := by decide +kernel

private def box17503_9_gram1321_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1321_run0.bind (run row17503Orientation.signs 8 0x4098905292a1a9419276a2859183954382a097a893a897a17251a941918375a154a193814381a251903153a851a850a8))).map Grid.toRows)
private def box17503_9_gram1321_run8 : Option (Grid 11) := box17503_9_gram1321_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1321_run8_eq : (box17503_9_gram1321_run0.bind (run row17503Orientation.signs 8 0x4098905292a1a9419276a2859183954382a097a893a897a17251a941918375a154a193814381a251903153a851a850a8)) = box17503_9_gram1321_run8 := by decide +kernel

private def box17503_9_gram1321_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1321_run8.bind (run row17503Orientation.signs 8 0x4098905292a1a9419276a2859183954382a097a893a897a17251a941918375a1))).map Grid.toRows)
private def box17503_9_gram1321_run16 : Option (Grid 11) := box17503_9_gram1321_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1321_run16_eq : (box17503_9_gram1321_run8.bind (run row17503Orientation.signs 8 0x4098905292a1a9419276a2859183954382a097a893a897a17251a941918375a1)) = box17503_9_gram1321_run16 := by decide +kernel

private def box17503_9_gram1321_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1321_run16.bind (run row17503Orientation.signs 8 0x4098905292a1a9419276a28591839543))).map Grid.toRows)
private def box17503_9_gram1321_run24 : Option (Grid 11) := box17503_9_gram1321_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1321_run24_eq : (box17503_9_gram1321_run16.bind (run row17503Orientation.signs 8 0x4098905292a1a9419276a28591839543)) = box17503_9_gram1321_run24 := by decide +kernel

private theorem box17503_9_gram1321_run : box17503_9_gram1319_right.bind (run row17503Orientation.signs 32 0x4098905292a1a9419276a2859183954382a097a893a897a17251a941918375a154a193814381a251903153a851a850a89184918384a140a1a3819381a0818031) = box17503_9_gram1321_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x4098905292a1a9419276a2859183954382a097a893a897a17251a941918375a154a193814381a251903153a851a850a89184918384a140a1a3819381a0818031 box17503_9_gram1321_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x4098905292a1a9419276a2859183954382a097a893a897a17251a941918375a154a193814381a251903153a851a850a8 box17503_9_gram1321_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x4098905292a1a9419276a2859183954382a097a893a897a17251a941918375a1 box17503_9_gram1321_run16_eq (box17503_9_gram1321_run24_eq)))

def box17503_9_gram1321 : Tree 11 := .close 32 0x4098905292a1a9419276a2859183954382a097a893a897a17251a941918375a154a193814381a251903153a851a850a89184918384a140a1a3819381a0818031
private theorem box17503_9_gram1321_checked : box17503_9_gram1321.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1319_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1321_run (by decide +kernel)

def box17503_9_gram1319 : Tree 11 := .split 2 0x91839381 1 8 (186321595754437) box17503_9_gram1320 box17503_9_gram1321
private theorem box17503_9_gram1319_checked : box17503_9_gram1319.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1318_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1319_run box17503_9_gram1319_left_eq box17503_9_gram1319_right_eq box17503_9_gram1320_checked box17503_9_gram1321_checked

private def box17503_9_gram1322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1318_right.bind (run row17503Orientation.signs 6 0xa0879184918387a184a19381))).map Grid.toRows)
private def box17503_9_gram1322_run0 : Option (Grid 11) := box17503_9_gram1322_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1322_run0_eq : (box17503_9_gram1318_right.bind (run row17503Orientation.signs 6 0xa0879184918387a184a19381)) = box17503_9_gram1322_run0 := by decide +kernel

private theorem box17503_9_gram1322_run : box17503_9_gram1318_right.bind (run row17503Orientation.signs 6 0xa0879184918387a184a19381) = box17503_9_gram1322_run0 :=
  box17503_9_gram1322_run0_eq

private def box17503_9_gram1322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1322_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram1322_left : Option (Grid 11) := box17503_9_gram1322_leftRows.map Grid.ofRows
private theorem box17503_9_gram1322_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1322_run0 0 0 1 8 (186321595754437) false = box17503_9_gram1322_left := by decide +kernel

private def box17503_9_gram1322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1322_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram1322_right : Option (Grid 11) := box17503_9_gram1322_rightRows.map Grid.ofRows
private theorem box17503_9_gram1322_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1322_run0 0 0 1 8 (186321595754437) true = box17503_9_gram1322_right := by decide +kernel

private def box17503_9_gram1323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1322_left.bind (run row17503Orientation.signs 8 0x927692a19781a2517251a941215075a871a851a850a8a0879184918387a184a19381a0818031))).map Grid.toRows)
private def box17503_9_gram1323_run0 : Option (Grid 11) := box17503_9_gram1323_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1323_run0_eq : (box17503_9_gram1322_left.bind (run row17503Orientation.signs 8 0x927692a19781a2517251a941215075a871a851a850a8a0879184918387a184a19381a0818031)) = box17503_9_gram1323_run0 := by decide +kernel

private def box17503_9_gram1323_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1323_run0.bind (run row17503Orientation.signs 8 0x927692a19781a2517251a941215075a871a851a850a8))).map Grid.toRows)
private def box17503_9_gram1323_run8 : Option (Grid 11) := box17503_9_gram1323_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1323_run8_eq : (box17503_9_gram1323_run0.bind (run row17503Orientation.signs 8 0x927692a19781a2517251a941215075a871a851a850a8)) = box17503_9_gram1323_run8 := by decide +kernel

private def box17503_9_gram1323_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1323_run8.bind (run row17503Orientation.signs 3 0x927692a19781))).map Grid.toRows)
private def box17503_9_gram1323_run16 : Option (Grid 11) := box17503_9_gram1323_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1323_run16_eq : (box17503_9_gram1323_run8.bind (run row17503Orientation.signs 3 0x927692a19781)) = box17503_9_gram1323_run16 := by decide +kernel

private theorem box17503_9_gram1323_run : box17503_9_gram1322_left.bind (run row17503Orientation.signs 19 0x927692a19781a2517251a941215075a871a851a850a8a0879184918387a184a19381a0818031) = box17503_9_gram1323_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x927692a19781a2517251a941215075a871a851a850a8a0879184918387a184a19381a0818031 box17503_9_gram1323_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x927692a19781a2517251a941215075a871a851a850a8 box17503_9_gram1323_run8_eq (box17503_9_gram1323_run16_eq))

def box17503_9_gram1323 : Tree 11 := .close 19 0x927692a19781a2517251a941215075a871a851a850a8a0879184918387a184a19381a0818031
private theorem box17503_9_gram1323_checked : box17503_9_gram1323.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1322_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1323_run (by decide +kernel)

private def box17503_9_gram1324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1322_right.bind (run row17503Orientation.signs 8 0x934242a1a291a25193212130321021a99276a28572514251a94182a0215097a893a850a8a087918375a154a197819381a251a941a380215071a851a870a850a843989184918384a193814381a0818031))).map Grid.toRows)
private def box17503_9_gram1324_run0 : Option (Grid 11) := box17503_9_gram1324_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1324_run0_eq : (box17503_9_gram1322_right.bind (run row17503Orientation.signs 8 0x934242a1a291a25193212130321021a99276a28572514251a94182a0215097a893a850a8a087918375a154a197819381a251a941a380215071a851a870a850a843989184918384a193814381a0818031)) = box17503_9_gram1324_run0 := by decide +kernel

private def box17503_9_gram1324_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1324_run0.bind (run row17503Orientation.signs 8 0x934242a1a291a25193212130321021a99276a28572514251a94182a0215097a893a850a8a087918375a154a197819381a251a941a380215071a851a870a850a8))).map Grid.toRows)
private def box17503_9_gram1324_run8 : Option (Grid 11) := box17503_9_gram1324_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1324_run8_eq : (box17503_9_gram1324_run0.bind (run row17503Orientation.signs 8 0x934242a1a291a25193212130321021a99276a28572514251a94182a0215097a893a850a8a087918375a154a197819381a251a941a380215071a851a870a850a8)) = box17503_9_gram1324_run8 := by decide +kernel

private def box17503_9_gram1324_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1324_run8.bind (run row17503Orientation.signs 8 0x934242a1a291a25193212130321021a99276a28572514251a94182a0215097a893a850a8a087918375a154a197819381))).map Grid.toRows)
private def box17503_9_gram1324_run16 : Option (Grid 11) := box17503_9_gram1324_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1324_run16_eq : (box17503_9_gram1324_run8.bind (run row17503Orientation.signs 8 0x934242a1a291a25193212130321021a99276a28572514251a94182a0215097a893a850a8a087918375a154a197819381)) = box17503_9_gram1324_run16 := by decide +kernel

private def box17503_9_gram1324_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1324_run16.bind (run row17503Orientation.signs 8 0x934242a1a291a25193212130321021a99276a28572514251a94182a0215097a8))).map Grid.toRows)
private def box17503_9_gram1324_run24 : Option (Grid 11) := box17503_9_gram1324_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1324_run24_eq : (box17503_9_gram1324_run16.bind (run row17503Orientation.signs 8 0x934242a1a291a25193212130321021a99276a28572514251a94182a0215097a8)) = box17503_9_gram1324_run24 := by decide +kernel

private def box17503_9_gram1324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1324_run24.bind (run row17503Orientation.signs 8 0x934242a1a291a25193212130321021a9))).map Grid.toRows)
private def box17503_9_gram1324_run32 : Option (Grid 11) := box17503_9_gram1324_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1324_run32_eq : (box17503_9_gram1324_run24.bind (run row17503Orientation.signs 8 0x934242a1a291a25193212130321021a9)) = box17503_9_gram1324_run32 := by decide +kernel

private theorem box17503_9_gram1324_run : box17503_9_gram1322_right.bind (run row17503Orientation.signs 40 0x934242a1a291a25193212130321021a99276a28572514251a94182a0215097a893a850a8a087918375a154a197819381a251a941a380215071a851a870a850a843989184918384a193814381a0818031) = box17503_9_gram1324_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x934242a1a291a25193212130321021a99276a28572514251a94182a0215097a893a850a8a087918375a154a197819381a251a941a380215071a851a870a850a843989184918384a193814381a0818031 box17503_9_gram1324_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x934242a1a291a25193212130321021a99276a28572514251a94182a0215097a893a850a8a087918375a154a197819381a251a941a380215071a851a870a850a8 box17503_9_gram1324_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x934242a1a291a25193212130321021a99276a28572514251a94182a0215097a893a850a8a087918375a154a197819381 box17503_9_gram1324_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x934242a1a291a25193212130321021a99276a28572514251a94182a0215097a8 box17503_9_gram1324_run24_eq (box17503_9_gram1324_run32_eq))))

def box17503_9_gram1324 : Tree 11 := .close 40 0x934242a1a291a25193212130321021a99276a28572514251a94182a0215097a893a850a8a087918375a154a197819381a251a941a380215071a851a870a850a843989184918384a193814381a0818031
private theorem box17503_9_gram1324_checked : box17503_9_gram1324.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1322_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1324_run (by decide +kernel)

def box17503_9_gram1322 : Tree 11 := .split 6 0xa0879184918387a184a19381 1 8 (186321595754437) box17503_9_gram1323 box17503_9_gram1324
private theorem box17503_9_gram1322_checked : box17503_9_gram1322.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1318_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1322_run box17503_9_gram1322_left_eq box17503_9_gram1322_right_eq box17503_9_gram1323_checked box17503_9_gram1324_checked

def box17503_9_gram1318 : Tree 11 := .split 7 0x918387a187a575a151a8918484a1 8 10 (-35052199176745) box17503_9_gram1319 box17503_9_gram1322
private theorem box17503_9_gram1318_checked : box17503_9_gram1318.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1317_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1318_run box17503_9_gram1318_left_eq box17503_9_gram1318_right_eq box17503_9_gram1319_checked box17503_9_gram1322_checked

private def box17503_9_gram1325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1317_right.bind (run row17503Orientation.signs 5 0x918375a151a891a451a4))).map Grid.toRows)
private def box17503_9_gram1325_run0 : Option (Grid 11) := box17503_9_gram1325_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1325_run0_eq : (box17503_9_gram1317_right.bind (run row17503Orientation.signs 5 0x918375a151a891a451a4)) = box17503_9_gram1325_run0 := by decide +kernel

private theorem box17503_9_gram1325_run : box17503_9_gram1317_right.bind (run row17503Orientation.signs 5 0x918375a151a891a451a4) = box17503_9_gram1325_run0 :=
  box17503_9_gram1325_run0_eq

private def box17503_9_gram1325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1325_run0 0 0 8 10 (-35052199176745) false).map Grid.toRows)
private def box17503_9_gram1325_left : Option (Grid 11) := box17503_9_gram1325_leftRows.map Grid.ofRows
private theorem box17503_9_gram1325_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1325_run0 0 0 8 10 (-35052199176745) false = box17503_9_gram1325_left := by decide +kernel

private def box17503_9_gram1325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1325_run0 0 0 8 10 (-35052199176745) true).map Grid.toRows)
private def box17503_9_gram1325_right : Option (Grid 11) := box17503_9_gram1325_rightRows.map Grid.ofRows
private theorem box17503_9_gram1325_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1325_run0 0 0 8 10 (-35052199176745) true = box17503_9_gram1325_right := by decide +kernel

private def box17503_9_gram1326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1325_left.bind (run row17503Orientation.signs 6 0x87a187a575a151a891839381))).map Grid.toRows)
private def box17503_9_gram1326_run0 : Option (Grid 11) := box17503_9_gram1326_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1326_run0_eq : (box17503_9_gram1325_left.bind (run row17503Orientation.signs 6 0x87a187a575a151a891839381)) = box17503_9_gram1326_run0 := by decide +kernel

private theorem box17503_9_gram1326_run : box17503_9_gram1325_left.bind (run row17503Orientation.signs 6 0x87a187a575a151a891839381) = box17503_9_gram1326_run0 :=
  box17503_9_gram1326_run0_eq

private def box17503_9_gram1326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1326_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram1326_left : Option (Grid 11) := box17503_9_gram1326_leftRows.map Grid.ofRows
private theorem box17503_9_gram1326_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1326_run0 0 0 1 8 (186321595754437) false = box17503_9_gram1326_left := by decide +kernel

private def box17503_9_gram1326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1326_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram1326_right : Option (Grid 11) := box17503_9_gram1326_rightRows.map Grid.ofRows
private theorem box17503_9_gram1326_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1326_run0 0 0 1 8 (186321595754437) true = box17503_9_gram1326_right := by decide +kernel

private def box17503_9_gram1327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1326_left.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a2859285976282a097a892a87296a2859285728597a1a94182a0a2859183954382a093a875a154a1978193814381a251a94153a851a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram1327_run0 : Option (Grid 11) := box17503_9_gram1327_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1327_run0_eq : (box17503_9_gram1326_left.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a2859285976282a097a892a87296a2859285728597a1a94182a0a2859183954382a093a875a154a1978193814381a251a94153a851a89184918387a184a1a3819381a0818031)) = box17503_9_gram1327_run0 := by decide +kernel

private def box17503_9_gram1327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1327_run0.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a2859285976282a097a892a87296a2859285728597a1a94182a0a2859183954382a093a875a154a1978193814381a251a94153a851a8))).map Grid.toRows)
private def box17503_9_gram1327_run8 : Option (Grid 11) := box17503_9_gram1327_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1327_run8_eq : (box17503_9_gram1327_run0.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a2859285976282a097a892a87296a2859285728597a1a94182a0a2859183954382a093a875a154a1978193814381a251a94153a851a8)) = box17503_9_gram1327_run8 := by decide +kernel

private def box17503_9_gram1327_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1327_run8.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a2859285976282a097a892a87296a2859285728597a1a94182a0a2859183954382a093a875a1))).map Grid.toRows)
private def box17503_9_gram1327_run16 : Option (Grid 11) := box17503_9_gram1327_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1327_run16_eq : (box17503_9_gram1327_run8.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a2859285976282a097a892a87296a2859285728597a1a94182a0a2859183954382a093a875a1)) = box17503_9_gram1327_run16 := by decide +kernel

private def box17503_9_gram1327_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1327_run16.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a2859285976282a097a892a87296a2859285728597a1))).map Grid.toRows)
private def box17503_9_gram1327_run24 : Option (Grid 11) := box17503_9_gram1327_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1327_run24_eq : (box17503_9_gram1327_run16.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a2859285976282a097a892a87296a2859285728597a1)) = box17503_9_gram1327_run24 := by decide +kernel

private def box17503_9_gram1327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1327_run24.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28592859762))).map Grid.toRows)
private def box17503_9_gram1327_run32 : Option (Grid 11) := box17503_9_gram1327_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1327_run32_eq : (box17503_9_gram1327_run24.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28592859762)) = box17503_9_gram1327_run32 := by decide +kernel

private theorem box17503_9_gram1327_run : box17503_9_gram1326_left.bind (run row17503Orientation.signs 40 0x21a72197a28772969276a2859285976282a097a892a87296a2859285728597a1a94182a0a2859183954382a093a875a154a1978193814381a251a94153a851a89184918387a184a1a3819381a0818031) = box17503_9_gram1327_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x21a72197a28772969276a2859285976282a097a892a87296a2859285728597a1a94182a0a2859183954382a093a875a154a1978193814381a251a94153a851a89184918387a184a1a3819381a0818031 box17503_9_gram1327_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x21a72197a28772969276a2859285976282a097a892a87296a2859285728597a1a94182a0a2859183954382a093a875a154a1978193814381a251a94153a851a8 box17503_9_gram1327_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x21a72197a28772969276a2859285976282a097a892a87296a2859285728597a1a94182a0a2859183954382a093a875a1 box17503_9_gram1327_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x21a72197a28772969276a2859285976282a097a892a87296a2859285728597a1 box17503_9_gram1327_run24_eq (box17503_9_gram1327_run32_eq))))

def box17503_9_gram1327 : Tree 11 := .close 40 0x21a72197a28772969276a2859285976282a097a892a87296a2859285728597a1a94182a0a2859183954382a093a875a154a1978193814381a251a94153a851a89184918387a184a1a3819381a0818031
private theorem box17503_9_gram1327_checked : box17503_9_gram1327.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1326_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1327_run (by decide +kernel)

private def box17503_9_gram1328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1326_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a893814381a941903153a851a89184918384a1a38193818031))).map Grid.toRows)
private def box17503_9_gram1328_run0 : Option (Grid 11) := box17503_9_gram1328_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1328_run0_eq : (box17503_9_gram1326_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a893814381a941903153a851a89184918384a1a38193818031)) = box17503_9_gram1328_run0 := by decide +kernel

private def box17503_9_gram1328_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1328_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a893814381a9419031))).map Grid.toRows)
private def box17503_9_gram1328_run8 : Option (Grid 11) := box17503_9_gram1328_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1328_run8_eq : (box17503_9_gram1328_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a893814381a9419031)) = box17503_9_gram1328_run8 := by decide +kernel

private def box17503_9_gram1328_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1328_run8.bind (run row17503Orientation.signs 3 0x93a8a9419183))).map Grid.toRows)
private def box17503_9_gram1328_run16 : Option (Grid 11) := box17503_9_gram1328_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1328_run16_eq : (box17503_9_gram1328_run8.bind (run row17503Orientation.signs 3 0x93a8a9419183)) = box17503_9_gram1328_run16 := by decide +kernel

private theorem box17503_9_gram1328_run : box17503_9_gram1326_right.bind (run row17503Orientation.signs 19 0x93a8a941918393a8a941918393a893814381a941903153a851a89184918384a1a38193818031) = box17503_9_gram1328_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x93a8a941918393a8a941918393a893814381a941903153a851a89184918384a1a38193818031 box17503_9_gram1328_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x93a8a941918393a8a941918393a893814381a9419031 box17503_9_gram1328_run8_eq (box17503_9_gram1328_run16_eq))

private def box17503_9_gram1328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1328_run16 0 0 1 10 (116784291883524) false).map Grid.toRows)
private def box17503_9_gram1328_left : Option (Grid 11) := box17503_9_gram1328_leftRows.map Grid.ofRows
private theorem box17503_9_gram1328_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1328_run16 0 0 1 10 (116784291883524) false = box17503_9_gram1328_left := by decide +kernel

private def box17503_9_gram1328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1328_run16 0 0 1 10 (116784291883524) true).map Grid.toRows)
private def box17503_9_gram1328_right : Option (Grid 11) := box17503_9_gram1328_rightRows.map Grid.ofRows
private theorem box17503_9_gram1328_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1328_run16 0 0 1 10 (116784291883524) true = box17503_9_gram1328_right := by decide +kernel

private def box17503_9_gram1329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1328_left.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a2517251a941215097a851a850a8918487a175a184a1a381a081))).map Grid.toRows)
private def box17503_9_gram1329_run0 : Option (Grid 11) := box17503_9_gram1329_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1329_run0_eq : (box17503_9_gram1328_left.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a2517251a941215097a851a850a8918487a175a184a1a381a081)) = box17503_9_gram1329_run0 := by decide +kernel

private def box17503_9_gram1329_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1329_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a2517251a941215097a8))).map Grid.toRows)
private def box17503_9_gram1329_run8 : Option (Grid 11) := box17503_9_gram1329_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1329_run8_eq : (box17503_9_gram1329_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a2517251a941215097a8)) = box17503_9_gram1329_run8 := by decide +kernel

private def box17503_9_gram1329_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1329_run8.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_9_gram1329_run16 : Option (Grid 11) := box17503_9_gram1329_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1329_run16_eq : (box17503_9_gram1329_run8.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_9_gram1329_run16 := by decide +kernel

private theorem box17503_9_gram1329_run : box17503_9_gram1328_left.bind (run row17503Orientation.signs 18 0x312032a921a993a89276a2517251a941215097a851a850a8918487a175a184a1a381a081) = box17503_9_gram1329_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x312032a921a993a89276a2517251a941215097a851a850a8918487a175a184a1a381a081 box17503_9_gram1329_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a921a993a89276a2517251a941215097a8 box17503_9_gram1329_run8_eq (box17503_9_gram1329_run16_eq))

def box17503_9_gram1329 : Tree 11 := .close 18 0x312032a921a993a89276a2517251a941215097a851a850a8918487a175a184a1a381a081
private theorem box17503_9_gram1329_checked : box17503_9_gram1329.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1328_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1329_run (by decide +kernel)

private def box17503_9_gram1330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1328_right.bind (run row17503Orientation.signs 8 0x905290a150a1a04140989276905292a1a2517251215097a895a851a850a89184954384a154a1a081a941))).map Grid.toRows)
private def box17503_9_gram1330_run0 : Option (Grid 11) := box17503_9_gram1330_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1330_run0_eq : (box17503_9_gram1328_right.bind (run row17503Orientation.signs 8 0x905290a150a1a04140989276905292a1a2517251215097a895a851a850a89184954384a154a1a081a941)) = box17503_9_gram1330_run0 := by decide +kernel

private def box17503_9_gram1330_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1330_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a04140989276905292a1a2517251215097a895a8))).map Grid.toRows)
private def box17503_9_gram1330_run8 : Option (Grid 11) := box17503_9_gram1330_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1330_run8_eq : (box17503_9_gram1330_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a04140989276905292a1a2517251215097a895a8)) = box17503_9_gram1330_run8 := by decide +kernel

private def box17503_9_gram1330_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1330_run8.bind (run row17503Orientation.signs 5 0x905290a150a1a0414098))).map Grid.toRows)
private def box17503_9_gram1330_run16 : Option (Grid 11) := box17503_9_gram1330_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1330_run16_eq : (box17503_9_gram1330_run8.bind (run row17503Orientation.signs 5 0x905290a150a1a0414098)) = box17503_9_gram1330_run16 := by decide +kernel

private theorem box17503_9_gram1330_run : box17503_9_gram1328_right.bind (run row17503Orientation.signs 21 0x905290a150a1a04140989276905292a1a2517251215097a895a851a850a89184954384a154a1a081a941) = box17503_9_gram1330_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x905290a150a1a04140989276905292a1a2517251215097a895a851a850a89184954384a154a1a081a941 box17503_9_gram1330_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x905290a150a1a04140989276905292a1a2517251215097a895a8 box17503_9_gram1330_run8_eq (box17503_9_gram1330_run16_eq))

def box17503_9_gram1330 : Tree 11 := .close 21 0x905290a150a1a04140989276905292a1a2517251215097a895a851a850a89184954384a154a1a081a941
private theorem box17503_9_gram1330_checked : box17503_9_gram1330.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1328_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1330_run (by decide +kernel)

def box17503_9_gram1328 : Tree 11 := .split 19 0x93a8a941918393a8a941918393a893814381a941903153a851a89184918384a1a38193818031 1 10 (116784291883524) box17503_9_gram1329 box17503_9_gram1330
private theorem box17503_9_gram1328_checked : box17503_9_gram1328.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1326_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1328_run box17503_9_gram1328_left_eq box17503_9_gram1328_right_eq box17503_9_gram1329_checked box17503_9_gram1330_checked

def box17503_9_gram1326 : Tree 11 := .split 6 0x87a187a575a151a891839381 1 8 (186321595754437) box17503_9_gram1327 box17503_9_gram1328
private theorem box17503_9_gram1326_checked : box17503_9_gram1326.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1325_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1326_run box17503_9_gram1326_left_eq box17503_9_gram1326_right_eq box17503_9_gram1327_checked box17503_9_gram1328_checked

private def box17503_9_gram1331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1325_right.bind (run row17503Orientation.signs 6 0x918387a1938187a5918484a1))).map Grid.toRows)
private def box17503_9_gram1331_run0 : Option (Grid 11) := box17503_9_gram1331_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1331_run0_eq : (box17503_9_gram1325_right.bind (run row17503Orientation.signs 6 0x918387a1938187a5918484a1)) = box17503_9_gram1331_run0 := by decide +kernel

private theorem box17503_9_gram1331_run : box17503_9_gram1325_right.bind (run row17503Orientation.signs 6 0x918387a1938187a5918484a1) = box17503_9_gram1331_run0 :=
  box17503_9_gram1331_run0_eq

private def box17503_9_gram1331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1331_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram1331_left : Option (Grid 11) := box17503_9_gram1331_leftRows.map Grid.ofRows
private theorem box17503_9_gram1331_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1331_run0 0 0 1 8 (186321595754437) false = box17503_9_gram1331_left := by decide +kernel

private def box17503_9_gram1331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1331_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram1331_right : Option (Grid 11) := box17503_9_gram1331_rightRows.map Grid.ofRows
private theorem box17503_9_gram1331_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1331_run0 0 0 1 8 (186321595754437) true = box17503_9_gram1331_right := by decide +kernel

private def box17503_9_gram1332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1331_left.bind (run row17503Orientation.signs 8 0x21a7a287729682a5a285728521a4a2544293924382a042a0324042989276a2859285954340a17251425182a097a893a875a154a19781a251a941215053a871a851a850a84398a08791849183708387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_9_gram1332_run0 : Option (Grid 11) := box17503_9_gram1332_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1332_run0_eq : (box17503_9_gram1331_left.bind (run row17503Orientation.signs 8 0x21a7a287729682a5a285728521a4a2544293924382a042a0324042989276a2859285954340a17251425182a097a893a875a154a19781a251a941215053a871a851a850a84398a08791849183708387a184a1a38193814381a0818031)) = box17503_9_gram1332_run0 := by decide +kernel

private def box17503_9_gram1332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1332_run0.bind (run row17503Orientation.signs 8 0x21a7a287729682a5a285728521a4a2544293924382a042a0324042989276a2859285954340a17251425182a097a893a875a154a19781a251a941215053a871a851a850a84398a08791849183))).map Grid.toRows)
private def box17503_9_gram1332_run8 : Option (Grid 11) := box17503_9_gram1332_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1332_run8_eq : (box17503_9_gram1332_run0.bind (run row17503Orientation.signs 8 0x21a7a287729682a5a285728521a4a2544293924382a042a0324042989276a2859285954340a17251425182a097a893a875a154a19781a251a941215053a871a851a850a84398a08791849183)) = box17503_9_gram1332_run8 := by decide +kernel

private def box17503_9_gram1332_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1332_run8.bind (run row17503Orientation.signs 8 0x21a7a287729682a5a285728521a4a2544293924382a042a0324042989276a2859285954340a17251425182a097a893a875a154a19781a251a9412150))).map Grid.toRows)
private def box17503_9_gram1332_run16 : Option (Grid 11) := box17503_9_gram1332_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1332_run16_eq : (box17503_9_gram1332_run8.bind (run row17503Orientation.signs 8 0x21a7a287729682a5a285728521a4a2544293924382a042a0324042989276a2859285954340a17251425182a097a893a875a154a19781a251a9412150)) = box17503_9_gram1332_run16 := by decide +kernel

private def box17503_9_gram1332_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1332_run16.bind (run row17503Orientation.signs 8 0x21a7a287729682a5a285728521a4a2544293924382a042a0324042989276a2859285954340a17251425182a0))).map Grid.toRows)
private def box17503_9_gram1332_run24 : Option (Grid 11) := box17503_9_gram1332_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1332_run24_eq : (box17503_9_gram1332_run16.bind (run row17503Orientation.signs 8 0x21a7a287729682a5a285728521a4a2544293924382a042a0324042989276a2859285954340a17251425182a0)) = box17503_9_gram1332_run24 := by decide +kernel

private def box17503_9_gram1332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1332_run24.bind (run row17503Orientation.signs 8 0x21a7a287729682a5a285728521a4a2544293924382a042a032404298))).map Grid.toRows)
private def box17503_9_gram1332_run32 : Option (Grid 11) := box17503_9_gram1332_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1332_run32_eq : (box17503_9_gram1332_run24.bind (run row17503Orientation.signs 8 0x21a7a287729682a5a285728521a4a2544293924382a042a032404298)) = box17503_9_gram1332_run32 := by decide +kernel

private def box17503_9_gram1332_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1332_run32.bind (run row17503Orientation.signs 6 0x21a7a287729682a5a2857285))).map Grid.toRows)
private def box17503_9_gram1332_run40 : Option (Grid 11) := box17503_9_gram1332_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1332_run40_eq : (box17503_9_gram1332_run32.bind (run row17503Orientation.signs 6 0x21a7a287729682a5a2857285)) = box17503_9_gram1332_run40 := by decide +kernel

private theorem box17503_9_gram1332_run : box17503_9_gram1331_left.bind (run row17503Orientation.signs 46 0x21a7a287729682a5a285728521a4a2544293924382a042a0324042989276a2859285954340a17251425182a097a893a875a154a19781a251a941215053a871a851a850a84398a08791849183708387a184a1a38193814381a0818031) = box17503_9_gram1332_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x21a7a287729682a5a285728521a4a2544293924382a042a0324042989276a2859285954340a17251425182a097a893a875a154a19781a251a941215053a871a851a850a84398a08791849183708387a184a1a38193814381a0818031 box17503_9_gram1332_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x21a7a287729682a5a285728521a4a2544293924382a042a0324042989276a2859285954340a17251425182a097a893a875a154a19781a251a941215053a871a851a850a84398a08791849183 box17503_9_gram1332_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x21a7a287729682a5a285728521a4a2544293924382a042a0324042989276a2859285954340a17251425182a097a893a875a154a19781a251a9412150 box17503_9_gram1332_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x21a7a287729682a5a285728521a4a2544293924382a042a0324042989276a2859285954340a17251425182a0 box17503_9_gram1332_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x21a7a287729682a5a285728521a4a2544293924382a042a032404298 box17503_9_gram1332_run32_eq (box17503_9_gram1332_run40_eq)))))

def box17503_9_gram1332 : Tree 11 := .close 46 0x21a7a287729682a5a285728521a4a2544293924382a042a0324042989276a2859285954340a17251425182a097a893a875a154a19781a251a941215053a871a851a850a84398a08791849183708387a184a1a38193814381a0818031
private theorem box17503_9_gram1332_checked : box17503_9_gram1332.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1331_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1332_run (by decide +kernel)

private def box17503_9_gram1333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1331_right.bind (run row17503Orientation.signs 8 0x97a891a872968493918392a14381a271a94197a893a891a872968493918392a1a94197a893a891a8a94191a89183a941903193a891a84381a94191a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a875a1a251a94151a870a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram1333_run0 : Option (Grid 11) := box17503_9_gram1333_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1333_run0_eq : (box17503_9_gram1331_right.bind (run row17503Orientation.signs 8 0x97a891a872968493918392a14381a271a94197a893a891a872968493918392a1a94197a893a891a8a94191a89183a941903193a891a84381a94191a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a875a1a251a94151a870a89184918384a1a3819381a0818031)) = box17503_9_gram1333_run0 := by decide +kernel

private def box17503_9_gram1333_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1333_run0.bind (run row17503Orientation.signs 8 0x97a891a872968493918392a14381a271a94197a893a891a872968493918392a1a94197a893a891a8a94191a89183a941903193a891a84381a94191a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a875a1a251a94151a8))).map Grid.toRows)
private def box17503_9_gram1333_run8 : Option (Grid 11) := box17503_9_gram1333_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1333_run8_eq : (box17503_9_gram1333_run0.bind (run row17503Orientation.signs 8 0x97a891a872968493918392a14381a271a94197a893a891a872968493918392a1a94197a893a891a8a94191a89183a941903193a891a84381a94191a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a875a1a251a94151a8)) = box17503_9_gram1333_run8 := by decide +kernel

private def box17503_9_gram1333_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1333_run8.bind (run row17503Orientation.signs 8 0x97a891a872968493918392a14381a271a94197a893a891a872968493918392a1a94197a893a891a8a94191a89183a941903193a891a84381a94191a89183a94193a891a89183a94193a891a89183a94193a8))).map Grid.toRows)
private def box17503_9_gram1333_run16 : Option (Grid 11) := box17503_9_gram1333_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1333_run16_eq : (box17503_9_gram1333_run8.bind (run row17503Orientation.signs 8 0x97a891a872968493918392a14381a271a94197a893a891a872968493918392a1a94197a893a891a8a94191a89183a941903193a891a84381a94191a89183a94193a891a89183a94193a891a89183a94193a8)) = box17503_9_gram1333_run16 := by decide +kernel

private def box17503_9_gram1333_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1333_run16.bind (run row17503Orientation.signs 8 0x97a891a872968493918392a14381a271a94197a893a891a872968493918392a1a94197a893a891a8a94191a89183a941903193a891a84381a94191a89183a94193a8))).map Grid.toRows)
private def box17503_9_gram1333_run24 : Option (Grid 11) := box17503_9_gram1333_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1333_run24_eq : (box17503_9_gram1333_run16.bind (run row17503Orientation.signs 8 0x97a891a872968493918392a14381a271a94197a893a891a872968493918392a1a94197a893a891a8a94191a89183a941903193a891a84381a94191a89183a94193a8)) = box17503_9_gram1333_run24 := by decide +kernel

private def box17503_9_gram1333_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1333_run24.bind (run row17503Orientation.signs 8 0x97a891a872968493918392a14381a271a94197a893a891a872968493918392a1a94197a893a891a8a94191a89183a9419031))).map Grid.toRows)
private def box17503_9_gram1333_run32 : Option (Grid 11) := box17503_9_gram1333_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1333_run32_eq : (box17503_9_gram1333_run24.bind (run row17503Orientation.signs 8 0x97a891a872968493918392a14381a271a94197a893a891a872968493918392a1a94197a893a891a8a94191a89183a9419031)) = box17503_9_gram1333_run32 := by decide +kernel

private def box17503_9_gram1333_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1333_run32.bind (run row17503Orientation.signs 8 0x97a891a872968493918392a14381a271a94197a893a891a872968493918392a1a941))).map Grid.toRows)
private def box17503_9_gram1333_run40 : Option (Grid 11) := box17503_9_gram1333_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1333_run40_eq : (box17503_9_gram1333_run32.bind (run row17503Orientation.signs 8 0x97a891a872968493918392a14381a271a94197a893a891a872968493918392a1a941)) = box17503_9_gram1333_run40 := by decide +kernel

private def box17503_9_gram1333_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1333_run40.bind (run row17503Orientation.signs 8 0x97a891a872968493918392a14381a271a941))).map Grid.toRows)
private def box17503_9_gram1333_run48 : Option (Grid 11) := box17503_9_gram1333_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1333_run48_eq : (box17503_9_gram1333_run40.bind (run row17503Orientation.signs 8 0x97a891a872968493918392a14381a271a941)) = box17503_9_gram1333_run48 := by decide +kernel

private def box17503_9_gram1333_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1333_run48.bind (run row17503Orientation.signs 1 0x97a8))).map Grid.toRows)
private def box17503_9_gram1333_run56 : Option (Grid 11) := box17503_9_gram1333_run56Rows.map Grid.ofRows
private theorem box17503_9_gram1333_run56_eq : (box17503_9_gram1333_run48.bind (run row17503Orientation.signs 1 0x97a8)) = box17503_9_gram1333_run56 := by decide +kernel

private theorem box17503_9_gram1333_run : box17503_9_gram1331_right.bind (run row17503Orientation.signs 57 0x97a891a872968493918392a14381a271a94197a893a891a872968493918392a1a94197a893a891a8a94191a89183a941903193a891a84381a94191a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a875a1a251a94151a870a89184918384a1a3819381a0818031) = box17503_9_gram1333_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x97a891a872968493918392a14381a271a94197a893a891a872968493918392a1a94197a893a891a8a94191a89183a941903193a891a84381a94191a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a875a1a251a94151a870a89184918384a1a3819381a0818031 box17503_9_gram1333_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x97a891a872968493918392a14381a271a94197a893a891a872968493918392a1a94197a893a891a8a94191a89183a941903193a891a84381a94191a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a875a1a251a94151a8 box17503_9_gram1333_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x97a891a872968493918392a14381a271a94197a893a891a872968493918392a1a94197a893a891a8a94191a89183a941903193a891a84381a94191a89183a94193a891a89183a94193a891a89183a94193a8 box17503_9_gram1333_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x97a891a872968493918392a14381a271a94197a893a891a872968493918392a1a94197a893a891a8a94191a89183a941903193a891a84381a94191a89183a94193a8 box17503_9_gram1333_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x97a891a872968493918392a14381a271a94197a893a891a872968493918392a1a94197a893a891a8a94191a89183a9419031 box17503_9_gram1333_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x97a891a872968493918392a14381a271a94197a893a891a872968493918392a1a941 box17503_9_gram1333_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x97a891a872968493918392a14381a271a941 box17503_9_gram1333_run48_eq (box17503_9_gram1333_run56_eq)))))))

private def box17503_9_gram1333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1333_run56 0 0 1 10 (116784291883524) false).map Grid.toRows)
private def box17503_9_gram1333_left : Option (Grid 11) := box17503_9_gram1333_leftRows.map Grid.ofRows
private theorem box17503_9_gram1333_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1333_run56 0 0 1 10 (116784291883524) false = box17503_9_gram1333_left := by decide +kernel

private def box17503_9_gram1333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1333_run56 0 0 1 10 (116784291883524) true).map Grid.toRows)
private def box17503_9_gram1333_right : Option (Grid 11) := box17503_9_gram1333_rightRows.map Grid.ofRows
private theorem box17503_9_gram1333_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1333_run56 0 0 1 10 (116784291883524) true = box17503_9_gram1333_right := by decide +kernel

private def box17503_9_gram1334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1333_left.bind (run row17503Orientation.signs 8 0x752121305120321021a991a8a2877296927692a1a271a2517251a941215097a891a851a850a8729687a175a192a1a081a271a251a941))).map Grid.toRows)
private def box17503_9_gram1334_run0 : Option (Grid 11) := box17503_9_gram1334_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1334_run0_eq : (box17503_9_gram1333_left.bind (run row17503Orientation.signs 8 0x752121305120321021a991a8a2877296927692a1a271a2517251a941215097a891a851a850a8729687a175a192a1a081a271a251a941)) = box17503_9_gram1334_run0 := by decide +kernel

private def box17503_9_gram1334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1334_run0.bind (run row17503Orientation.signs 8 0x752121305120321021a991a8a2877296927692a1a271a2517251a941215097a891a851a850a8))).map Grid.toRows)
private def box17503_9_gram1334_run8 : Option (Grid 11) := box17503_9_gram1334_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1334_run8_eq : (box17503_9_gram1334_run0.bind (run row17503Orientation.signs 8 0x752121305120321021a991a8a2877296927692a1a271a2517251a941215097a891a851a850a8)) = box17503_9_gram1334_run8 := by decide +kernel

private def box17503_9_gram1334_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1334_run8.bind (run row17503Orientation.signs 8 0x752121305120321021a991a8a2877296927692a1a271))).map Grid.toRows)
private def box17503_9_gram1334_run16 : Option (Grid 11) := box17503_9_gram1334_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1334_run16_eq : (box17503_9_gram1334_run8.bind (run row17503Orientation.signs 8 0x752121305120321021a991a8a2877296927692a1a271)) = box17503_9_gram1334_run16 := by decide +kernel

private def box17503_9_gram1334_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1334_run16.bind (run row17503Orientation.signs 3 0x752121305120))).map Grid.toRows)
private def box17503_9_gram1334_run24 : Option (Grid 11) := box17503_9_gram1334_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1334_run24_eq : (box17503_9_gram1334_run16.bind (run row17503Orientation.signs 3 0x752121305120)) = box17503_9_gram1334_run24 := by decide +kernel

private theorem box17503_9_gram1334_run : box17503_9_gram1333_left.bind (run row17503Orientation.signs 27 0x752121305120321021a991a8a2877296927692a1a271a2517251a941215097a891a851a850a8729687a175a192a1a081a271a251a941) = box17503_9_gram1334_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x752121305120321021a991a8a2877296927692a1a271a2517251a941215097a891a851a850a8729687a175a192a1a081a271a251a941 box17503_9_gram1334_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x752121305120321021a991a8a2877296927692a1a271a2517251a941215097a891a851a850a8 box17503_9_gram1334_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x752121305120321021a991a8a2877296927692a1a271 box17503_9_gram1334_run16_eq (box17503_9_gram1334_run24_eq)))

def box17503_9_gram1334 : Tree 11 := .close 27 0x752121305120321021a991a8a2877296927692a1a271a2517251a941215097a891a851a850a8729687a175a192a1a081a271a251a941
private theorem box17503_9_gram1334_checked : box17503_9_gram1334.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1333_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1334_run (by decide +kernel)

private def box17503_9_gram1335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1333_right.bind (run row17503Orientation.signs 8 0x841040988493906292a14381a271a94193a891a87296927684939183607292a14381a271a2517251a941215097a893a891a851a850a87296849384a192a140a1a3814381a081a271a941))).map Grid.toRows)
private def box17503_9_gram1335_run0 : Option (Grid 11) := box17503_9_gram1335_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1335_run0_eq : (box17503_9_gram1333_right.bind (run row17503Orientation.signs 8 0x841040988493906292a14381a271a94193a891a87296927684939183607292a14381a271a2517251a941215097a893a891a851a850a87296849384a192a140a1a3814381a081a271a941)) = box17503_9_gram1335_run0 := by decide +kernel

private def box17503_9_gram1335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1335_run0.bind (run row17503Orientation.signs 8 0x841040988493906292a14381a271a94193a891a87296927684939183607292a14381a271a2517251a941215097a893a891a851a850a872968493))).map Grid.toRows)
private def box17503_9_gram1335_run8 : Option (Grid 11) := box17503_9_gram1335_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1335_run8_eq : (box17503_9_gram1335_run0.bind (run row17503Orientation.signs 8 0x841040988493906292a14381a271a94193a891a87296927684939183607292a14381a271a2517251a941215097a893a891a851a850a872968493)) = box17503_9_gram1335_run8 := by decide +kernel

private def box17503_9_gram1335_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1335_run8.bind (run row17503Orientation.signs 8 0x841040988493906292a14381a271a94193a891a87296927684939183607292a14381a271a2517251a941))).map Grid.toRows)
private def box17503_9_gram1335_run16 : Option (Grid 11) := box17503_9_gram1335_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1335_run16_eq : (box17503_9_gram1335_run8.bind (run row17503Orientation.signs 8 0x841040988493906292a14381a271a94193a891a87296927684939183607292a14381a271a2517251a941)) = box17503_9_gram1335_run16 := by decide +kernel

private def box17503_9_gram1335_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1335_run16.bind (run row17503Orientation.signs 8 0x841040988493906292a14381a271a94193a891a8729692768493))).map Grid.toRows)
private def box17503_9_gram1335_run24 : Option (Grid 11) := box17503_9_gram1335_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1335_run24_eq : (box17503_9_gram1335_run16.bind (run row17503Orientation.signs 8 0x841040988493906292a14381a271a94193a891a8729692768493)) = box17503_9_gram1335_run24 := by decide +kernel

private def box17503_9_gram1335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1335_run24.bind (run row17503Orientation.signs 5 0x841040988493906292a1))).map Grid.toRows)
private def box17503_9_gram1335_run32 : Option (Grid 11) := box17503_9_gram1335_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1335_run32_eq : (box17503_9_gram1335_run24.bind (run row17503Orientation.signs 5 0x841040988493906292a1)) = box17503_9_gram1335_run32 := by decide +kernel

private theorem box17503_9_gram1335_run : box17503_9_gram1333_right.bind (run row17503Orientation.signs 37 0x841040988493906292a14381a271a94193a891a87296927684939183607292a14381a271a2517251a941215097a893a891a851a850a87296849384a192a140a1a3814381a081a271a941) = box17503_9_gram1335_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x841040988493906292a14381a271a94193a891a87296927684939183607292a14381a271a2517251a941215097a893a891a851a850a87296849384a192a140a1a3814381a081a271a941 box17503_9_gram1335_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x841040988493906292a14381a271a94193a891a87296927684939183607292a14381a271a2517251a941215097a893a891a851a850a872968493 box17503_9_gram1335_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x841040988493906292a14381a271a94193a891a87296927684939183607292a14381a271a2517251a941 box17503_9_gram1335_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x841040988493906292a14381a271a94193a891a8729692768493 box17503_9_gram1335_run24_eq (box17503_9_gram1335_run32_eq))))

def box17503_9_gram1335 : Tree 11 := .close 37 0x841040988493906292a14381a271a94193a891a87296927684939183607292a14381a271a2517251a941215097a893a891a851a850a87296849384a192a140a1a3814381a081a271a941
private theorem box17503_9_gram1335_checked : box17503_9_gram1335.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1333_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1335_run (by decide +kernel)

def box17503_9_gram1333 : Tree 11 := .split 57 0x97a891a872968493918392a14381a271a94197a893a891a872968493918392a1a94197a893a891a8a94191a89183a941903193a891a84381a94191a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a875a1a251a94151a870a89184918384a1a3819381a0818031 1 10 (116784291883524) box17503_9_gram1334 box17503_9_gram1335
private theorem box17503_9_gram1333_checked : box17503_9_gram1333.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1331_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1333_run box17503_9_gram1333_left_eq box17503_9_gram1333_right_eq box17503_9_gram1334_checked box17503_9_gram1335_checked

def box17503_9_gram1331 : Tree 11 := .split 6 0x918387a1938187a5918484a1 1 8 (186321595754437) box17503_9_gram1332 box17503_9_gram1333
private theorem box17503_9_gram1331_checked : box17503_9_gram1331.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1325_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1331_run box17503_9_gram1331_left_eq box17503_9_gram1331_right_eq box17503_9_gram1332_checked box17503_9_gram1333_checked

def box17503_9_gram1325 : Tree 11 := .split 5 0x918375a151a891a451a4 8 10 (-35052199176745) box17503_9_gram1326 box17503_9_gram1331
private theorem box17503_9_gram1325_checked : box17503_9_gram1325.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1317_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1325_run box17503_9_gram1325_left_eq box17503_9_gram1325_right_eq box17503_9_gram1326_checked box17503_9_gram1331_checked

def box17503_9_gram1317 : Tree 11 := .split 1 0x8431 1 10 (110497207829156) box17503_9_gram1318 box17503_9_gram1325
private theorem box17503_9_gram1317_checked : box17503_9_gram1317.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1311_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1317_run box17503_9_gram1317_left_eq box17503_9_gram1317_right_eq box17503_9_gram1318_checked box17503_9_gram1325_checked

def box17503_9_gram1311 : Tree 11 := .split 0 0x0 1 8 (174126806918569) box17503_9_gram1312 box17503_9_gram1317
theorem box17503_9_gram1311_checked : box17503_9_gram1311.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1310_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1311_run box17503_9_gram1311_left_eq box17503_9_gram1311_right_eq box17503_9_gram1312_checked box17503_9_gram1317_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

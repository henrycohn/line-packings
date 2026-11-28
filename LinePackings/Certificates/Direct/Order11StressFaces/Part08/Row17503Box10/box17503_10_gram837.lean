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
private def box17503_10_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram817_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_10_gram837_run0 : Option (Grid 11) := box17503_10_gram837_run0Rows.map Grid.ofRows
private theorem box17503_10_gram837_run0_eq : (box17503_10_gram817_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_10_gram837_run0 := by decide +kernel

private theorem box17503_10_gram837_run : box17503_10_gram817_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_10_gram837_run0 :=
  box17503_10_gram837_run0_eq

private def box17503_10_gram837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram837_run0 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram837_left : Option (Grid 11) := box17503_10_gram837_leftRows.map Grid.ofRows
private theorem box17503_10_gram837_left_eq : splitChild? row17503Orientation.signs box17503_10_gram837_run0 0 0 1 8 (126034387028458) false = box17503_10_gram837_left := by decide +kernel

private def box17503_10_gram837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram837_run0 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram837_right : Option (Grid 11) := box17503_10_gram837_rightRows.map Grid.ofRows
private theorem box17503_10_gram837_right_eq : splitChild? row17503Orientation.signs box17503_10_gram837_run0 0 0 1 8 (126034387028458) true = box17503_10_gram837_right := by decide +kernel

private def box17503_10_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram837_left.bind (run row17503Orientation.signs 4 0xa041408184a18031))).map Grid.toRows)
private def box17503_10_gram838_run0 : Option (Grid 11) := box17503_10_gram838_run0Rows.map Grid.ofRows
private theorem box17503_10_gram838_run0_eq : (box17503_10_gram837_left.bind (run row17503Orientation.signs 4 0xa041408184a18031)) = box17503_10_gram838_run0 := by decide +kernel

private theorem box17503_10_gram838_run : box17503_10_gram837_left.bind (run row17503Orientation.signs 4 0xa041408184a18031) = box17503_10_gram838_run0 :=
  box17503_10_gram838_run0_eq

private def box17503_10_gram838_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram838_run0 0 0 8 10 (-111268983051704) false).map Grid.toRows)
private def box17503_10_gram838_left : Option (Grid 11) := box17503_10_gram838_leftRows.map Grid.ofRows
private theorem box17503_10_gram838_left_eq : splitChild? row17503Orientation.signs box17503_10_gram838_run0 0 0 8 10 (-111268983051704) false = box17503_10_gram838_left := by decide +kernel

private def box17503_10_gram838_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram838_run0 0 0 8 10 (-111268983051704) true).map Grid.toRows)
private def box17503_10_gram838_right : Option (Grid 11) := box17503_10_gram838_rightRows.map Grid.ofRows
private theorem box17503_10_gram838_right_eq : splitChild? row17503Orientation.signs box17503_10_gram838_run0 0 0 8 10 (-111268983051704) true = box17503_10_gram838_right := by decide +kernel

private theorem box17503_10_gram839_run : box17503_10_gram838_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram838_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram838_left

private def box17503_10_gram839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram838_left 0 0 1 10 (136319630653016) false).map Grid.toRows)
private def box17503_10_gram839_left : Option (Grid 11) := box17503_10_gram839_leftRows.map Grid.ofRows
private theorem box17503_10_gram839_left_eq : splitChild? row17503Orientation.signs box17503_10_gram838_left 0 0 1 10 (136319630653016) false = box17503_10_gram839_left := by decide +kernel

private def box17503_10_gram839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram838_left 0 0 1 10 (136319630653016) true).map Grid.toRows)
private def box17503_10_gram839_right : Option (Grid 11) := box17503_10_gram839_rightRows.map Grid.ofRows
private theorem box17503_10_gram839_right_eq : splitChild? row17503Orientation.signs box17503_10_gram838_left 0 0 1 10 (136319630653016) true = box17503_10_gram839_right := by decide +kernel

private def box17503_10_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram839_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941954391a293814381408121a0a980a285904184a082a0a28582a054a1a25153a851a850a8a381a081))).map Grid.toRows)
private def box17503_10_gram840_run0 : Option (Grid 11) := box17503_10_gram840_run0Rows.map Grid.ofRows
private theorem box17503_10_gram840_run0_eq : (box17503_10_gram839_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941954391a293814381408121a0a980a285904184a082a0a28582a054a1a25153a851a850a8a381a081)) = box17503_10_gram840_run0 := by decide +kernel

private def box17503_10_gram840_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram840_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941954391a293814381408121a0a980a285904184a082a0a285))).map Grid.toRows)
private def box17503_10_gram840_run8 : Option (Grid 11) := box17503_10_gram840_run8Rows.map Grid.ofRows
private theorem box17503_10_gram840_run8_eq : (box17503_10_gram840_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941954391a293814381408121a0a980a285904184a082a0a285)) = box17503_10_gram840_run8 := by decide +kernel

private def box17503_10_gram840_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram840_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941954391a293814381))).map Grid.toRows)
private def box17503_10_gram840_run16 : Option (Grid 11) := box17503_10_gram840_run16Rows.map Grid.ofRows
private theorem box17503_10_gram840_run16_eq : (box17503_10_gram840_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941954391a293814381)) = box17503_10_gram840_run16 := by decide +kernel

private def box17503_10_gram840_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram840_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_10_gram840_run24 : Option (Grid 11) := box17503_10_gram840_run24Rows.map Grid.ofRows
private theorem box17503_10_gram840_run24_eq : (box17503_10_gram840_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_10_gram840_run24 := by decide +kernel

private theorem box17503_10_gram840_run : box17503_10_gram839_left.bind (run row17503Orientation.signs 25 0x809490a2905292a1a941954391a293814381408121a0a980a285904184a082a0a28582a054a1a25153a851a850a8a381a081) = box17503_10_gram840_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x809490a2905292a1a941954391a293814381408121a0a980a285904184a082a0a28582a054a1a25153a851a850a8a381a081 box17503_10_gram840_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x809490a2905292a1a941954391a293814381408121a0a980a285904184a082a0a285 box17503_10_gram840_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2905292a1a941954391a293814381 box17503_10_gram840_run16_eq (box17503_10_gram840_run24_eq)))

def box17503_10_gram840 : Tree 11 := .close 25 0x809490a2905292a1a941954391a293814381408121a0a980a285904184a082a0a28582a054a1a25153a851a850a8a381a081
private theorem box17503_10_gram840_checked : box17503_10_gram840.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram839_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram840_run (by decide +kernel)

private def box17503_10_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram839_right.bind (run row17503Orientation.signs 7 0xa251904191a851a891a451a484a1))).map Grid.toRows)
private def box17503_10_gram841_run0 : Option (Grid 11) := box17503_10_gram841_run0Rows.map Grid.ofRows
private theorem box17503_10_gram841_run0_eq : (box17503_10_gram839_right.bind (run row17503Orientation.signs 7 0xa251904191a851a891a451a484a1)) = box17503_10_gram841_run0 := by decide +kernel

private theorem box17503_10_gram841_run : box17503_10_gram839_right.bind (run row17503Orientation.signs 7 0xa251904191a851a891a451a484a1) = box17503_10_gram841_run0 :=
  box17503_10_gram841_run0_eq

private def box17503_10_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram841_run0 0 0 1 8 (113882409923818) false).map Grid.toRows)
private def box17503_10_gram841_left : Option (Grid 11) := box17503_10_gram841_leftRows.map Grid.ofRows
private theorem box17503_10_gram841_left_eq : splitChild? row17503Orientation.signs box17503_10_gram841_run0 0 0 1 8 (113882409923818) false = box17503_10_gram841_left := by decide +kernel

private def box17503_10_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram841_run0 0 0 1 8 (113882409923818) true).map Grid.toRows)
private def box17503_10_gram841_right : Option (Grid 11) := box17503_10_gram841_rightRows.map Grid.ofRows
private theorem box17503_10_gram841_right_eq : splitChild? row17503Orientation.signs box17503_10_gram841_run0 0 0 1 8 (113882409923818) true = box17503_10_gram841_right := by decide +kernel

private def box17503_10_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram841_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a980a2859184954354a193814381908184a082a0215053a851a850a8918484a1a08140818031))).map Grid.toRows)
private def box17503_10_gram842_run0 : Option (Grid 11) := box17503_10_gram842_run0Rows.map Grid.ofRows
private theorem box17503_10_gram842_run0_eq : (box17503_10_gram841_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a980a2859184954354a193814381908184a082a0215053a851a850a8918484a1a08140818031)) = box17503_10_gram842_run0 := by decide +kernel

private def box17503_10_gram842_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram842_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a980a2859184954354a193814381908184a082a02150))).map Grid.toRows)
private def box17503_10_gram842_run8 : Option (Grid 11) := box17503_10_gram842_run8Rows.map Grid.ofRows
private theorem box17503_10_gram842_run8_eq : (box17503_10_gram842_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a980a2859184954354a193814381908184a082a02150)) = box17503_10_gram842_run8 := by decide +kernel

private def box17503_10_gram842_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram842_run8.bind (run row17503Orientation.signs 7 0x90a2a092905292a1a980a2859184))).map Grid.toRows)
private def box17503_10_gram842_run16 : Option (Grid 11) := box17503_10_gram842_run16Rows.map Grid.ofRows
private theorem box17503_10_gram842_run16_eq : (box17503_10_gram842_run8.bind (run row17503Orientation.signs 7 0x90a2a092905292a1a980a2859184)) = box17503_10_gram842_run16 := by decide +kernel

private theorem box17503_10_gram842_run : box17503_10_gram841_left.bind (run row17503Orientation.signs 23 0x90a2a092905292a1a980a2859184954354a193814381908184a082a0215053a851a850a8918484a1a08140818031) = box17503_10_gram842_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x90a2a092905292a1a980a2859184954354a193814381908184a082a0215053a851a850a8918484a1a08140818031 box17503_10_gram842_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x90a2a092905292a1a980a2859184954354a193814381908184a082a02150 box17503_10_gram842_run8_eq (box17503_10_gram842_run16_eq))

def box17503_10_gram842 : Tree 11 := .close 23 0x90a2a092905292a1a980a2859184954354a193814381908184a082a0215053a851a850a8918484a1a08140818031
private theorem box17503_10_gram842_checked : box17503_10_gram842.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram841_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram842_run (by decide +kernel)

private def box17503_10_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram841_right.bind (run row17503Orientation.signs 8 0x409890a2905292a121a0a285a943954354a193814381408182a0a98053a891a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram843_run0 : Option (Grid 11) := box17503_10_gram843_run0Rows.map Grid.ofRows
private theorem box17503_10_gram843_run0_eq : (box17503_10_gram841_right.bind (run row17503Orientation.signs 8 0x409890a2905292a121a0a285a943954354a193814381408182a0a98053a891a850a884a1a381a0818031)) = box17503_10_gram843_run0 := by decide +kernel

private def box17503_10_gram843_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram843_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a121a0a285a943954354a193814381408182a0))).map Grid.toRows)
private def box17503_10_gram843_run8 : Option (Grid 11) := box17503_10_gram843_run8Rows.map Grid.ofRows
private theorem box17503_10_gram843_run8_eq : (box17503_10_gram843_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a121a0a285a943954354a193814381408182a0)) = box17503_10_gram843_run8 := by decide +kernel

private def box17503_10_gram843_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram843_run8.bind (run row17503Orientation.signs 5 0x409890a2905292a121a0))).map Grid.toRows)
private def box17503_10_gram843_run16 : Option (Grid 11) := box17503_10_gram843_run16Rows.map Grid.ofRows
private theorem box17503_10_gram843_run16_eq : (box17503_10_gram843_run8.bind (run row17503Orientation.signs 5 0x409890a2905292a121a0)) = box17503_10_gram843_run16 := by decide +kernel

private theorem box17503_10_gram843_run : box17503_10_gram841_right.bind (run row17503Orientation.signs 21 0x409890a2905292a121a0a285a943954354a193814381408182a0a98053a891a850a884a1a381a0818031) = box17503_10_gram843_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x409890a2905292a121a0a285a943954354a193814381408182a0a98053a891a850a884a1a381a0818031 box17503_10_gram843_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x409890a2905292a121a0a285a943954354a193814381408182a0 box17503_10_gram843_run8_eq (box17503_10_gram843_run16_eq))

def box17503_10_gram843 : Tree 11 := .close 21 0x409890a2905292a121a0a285a943954354a193814381408182a0a98053a891a850a884a1a381a0818031
private theorem box17503_10_gram843_checked : box17503_10_gram843.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram841_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram843_run (by decide +kernel)

def box17503_10_gram841 : Tree 11 := .split 7 0xa251904191a851a891a451a484a1 1 8 (113882409923818) box17503_10_gram842 box17503_10_gram843
private theorem box17503_10_gram841_checked : box17503_10_gram841.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram839_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram841_run box17503_10_gram841_left_eq box17503_10_gram841_right_eq box17503_10_gram842_checked box17503_10_gram843_checked

def box17503_10_gram839 : Tree 11 := .split 0 0x0 1 10 (136319630653016) box17503_10_gram840 box17503_10_gram841
private theorem box17503_10_gram839_checked : box17503_10_gram839.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram838_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram839_run box17503_10_gram839_left_eq box17503_10_gram839_right_eq box17503_10_gram840_checked box17503_10_gram841_checked

private def box17503_10_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram838_right.bind (run row17503Orientation.signs 2 0x9041a081))).map Grid.toRows)
private def box17503_10_gram844_run0 : Option (Grid 11) := box17503_10_gram844_run0Rows.map Grid.ofRows
private theorem box17503_10_gram844_run0_eq : (box17503_10_gram838_right.bind (run row17503Orientation.signs 2 0x9041a081)) = box17503_10_gram844_run0 := by decide +kernel

private theorem box17503_10_gram844_run : box17503_10_gram838_right.bind (run row17503Orientation.signs 2 0x9041a081) = box17503_10_gram844_run0 :=
  box17503_10_gram844_run0_eq

private def box17503_10_gram844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram844_run0 0 0 1 10 (136319630653016) false).map Grid.toRows)
private def box17503_10_gram844_left : Option (Grid 11) := box17503_10_gram844_leftRows.map Grid.ofRows
private theorem box17503_10_gram844_left_eq : splitChild? row17503Orientation.signs box17503_10_gram844_run0 0 0 1 10 (136319630653016) false = box17503_10_gram844_left := by decide +kernel

private def box17503_10_gram844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram844_run0 0 0 1 10 (136319630653016) true).map Grid.toRows)
private def box17503_10_gram844_right : Option (Grid 11) := box17503_10_gram844_rightRows.map Grid.ofRows
private theorem box17503_10_gram844_right_eq : splitChild? row17503Orientation.signs box17503_10_gram844_run0 0 0 1 10 (136319630653016) true = box17503_10_gram844_right := by decide +kernel

private def box17503_10_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram844_left.bind (run row17503Orientation.signs 8 0xa0929052a94292a142a142a021a09180a940a92021a94298a285905292a1a98182a021a0a28591849084954393814381408184a082a054a14081a25184a053a851a850a8a381a081))).map Grid.toRows)
private def box17503_10_gram845_run0 : Option (Grid 11) := box17503_10_gram845_run0Rows.map Grid.ofRows
private theorem box17503_10_gram845_run0_eq : (box17503_10_gram844_left.bind (run row17503Orientation.signs 8 0xa0929052a94292a142a142a021a09180a940a92021a94298a285905292a1a98182a021a0a28591849084954393814381408184a082a054a14081a25184a053a851a850a8a381a081)) = box17503_10_gram845_run0 := by decide +kernel

private def box17503_10_gram845_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram845_run0.bind (run row17503Orientation.signs 8 0xa0929052a94292a142a142a021a09180a940a92021a94298a285905292a1a98182a021a0a28591849084954393814381408184a082a054a1))).map Grid.toRows)
private def box17503_10_gram845_run8 : Option (Grid 11) := box17503_10_gram845_run8Rows.map Grid.ofRows
private theorem box17503_10_gram845_run8_eq : (box17503_10_gram845_run0.bind (run row17503Orientation.signs 8 0xa0929052a94292a142a142a021a09180a940a92021a94298a285905292a1a98182a021a0a28591849084954393814381408184a082a054a1)) = box17503_10_gram845_run8 := by decide +kernel

private def box17503_10_gram845_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram845_run8.bind (run row17503Orientation.signs 8 0xa0929052a94292a142a142a021a09180a940a92021a94298a285905292a1a98182a021a0a2859184))).map Grid.toRows)
private def box17503_10_gram845_run16 : Option (Grid 11) := box17503_10_gram845_run16Rows.map Grid.ofRows
private theorem box17503_10_gram845_run16_eq : (box17503_10_gram845_run8.bind (run row17503Orientation.signs 8 0xa0929052a94292a142a142a021a09180a940a92021a94298a285905292a1a98182a021a0a2859184)) = box17503_10_gram845_run16 := by decide +kernel

private def box17503_10_gram845_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram845_run16.bind (run row17503Orientation.signs 8 0xa0929052a94292a142a142a021a09180a940a92021a94298))).map Grid.toRows)
private def box17503_10_gram845_run24 : Option (Grid 11) := box17503_10_gram845_run24Rows.map Grid.ofRows
private theorem box17503_10_gram845_run24_eq : (box17503_10_gram845_run16.bind (run row17503Orientation.signs 8 0xa0929052a94292a142a142a021a09180a940a92021a94298)) = box17503_10_gram845_run24 := by decide +kernel

private def box17503_10_gram845_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram845_run24.bind (run row17503Orientation.signs 4 0xa0929052a94292a1))).map Grid.toRows)
private def box17503_10_gram845_run32 : Option (Grid 11) := box17503_10_gram845_run32Rows.map Grid.ofRows
private theorem box17503_10_gram845_run32_eq : (box17503_10_gram845_run24.bind (run row17503Orientation.signs 4 0xa0929052a94292a1)) = box17503_10_gram845_run32 := by decide +kernel

private theorem box17503_10_gram845_run : box17503_10_gram844_left.bind (run row17503Orientation.signs 36 0xa0929052a94292a142a142a021a09180a940a92021a94298a285905292a1a98182a021a0a28591849084954393814381408184a082a054a14081a25184a053a851a850a8a381a081) = box17503_10_gram845_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa0929052a94292a142a142a021a09180a940a92021a94298a285905292a1a98182a021a0a28591849084954393814381408184a082a054a14081a25184a053a851a850a8a381a081 box17503_10_gram845_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa0929052a94292a142a142a021a09180a940a92021a94298a285905292a1a98182a021a0a28591849084954393814381408184a082a054a1 box17503_10_gram845_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa0929052a94292a142a142a021a09180a940a92021a94298a285905292a1a98182a021a0a2859184 box17503_10_gram845_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa0929052a94292a142a142a021a09180a940a92021a94298 box17503_10_gram845_run24_eq (box17503_10_gram845_run32_eq))))

def box17503_10_gram845 : Tree 11 := .close 36 0xa0929052a94292a142a142a021a09180a940a92021a94298a285905292a1a98182a021a0a28591849084954393814381408184a082a054a14081a25184a053a851a850a8a381a081
private theorem box17503_10_gram845_checked : box17503_10_gram845.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram844_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram845_run (by decide +kernel)

private def box17503_10_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram844_right.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a941954391a221a0a28582a0a28584a082a054a1a98193814381a25153a851a850a891a4a381a041))).map Grid.toRows)
private def box17503_10_gram846_run0 : Option (Grid 11) := box17503_10_gram846_run0Rows.map Grid.ofRows
private theorem box17503_10_gram846_run0_eq : (box17503_10_gram844_right.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a941954391a221a0a28582a0a28584a082a054a1a98193814381a25153a851a850a891a4a381a041)) = box17503_10_gram846_run0 := by decide +kernel

private def box17503_10_gram846_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram846_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a941954391a221a0a28582a0a28584a082a054a1a9819381))).map Grid.toRows)
private def box17503_10_gram846_run8 : Option (Grid 11) := box17503_10_gram846_run8Rows.map Grid.ofRows
private theorem box17503_10_gram846_run8_eq : (box17503_10_gram846_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a941954391a221a0a28582a0a28584a082a054a1a9819381)) = box17503_10_gram846_run8 := by decide +kernel

private def box17503_10_gram846_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram846_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a941954391a221a0))).map Grid.toRows)
private def box17503_10_gram846_run16 : Option (Grid 11) := box17503_10_gram846_run16Rows.map Grid.ofRows
private theorem box17503_10_gram846_run16_eq : (box17503_10_gram846_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a941954391a221a0)) = box17503_10_gram846_run16 := by decide +kernel

private def box17503_10_gram846_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram846_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_10_gram846_run24 : Option (Grid 11) := box17503_10_gram846_run24Rows.map Grid.ofRows
private theorem box17503_10_gram846_run24_eq : (box17503_10_gram846_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_10_gram846_run24 := by decide +kernel

private theorem box17503_10_gram846_run : box17503_10_gram844_right.bind (run row17503Orientation.signs 25 0x809490a2905292a14081a941954391a221a0a28582a0a28584a082a054a1a98193814381a25153a851a850a891a4a381a041) = box17503_10_gram846_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x809490a2905292a14081a941954391a221a0a28582a0a28584a082a054a1a98193814381a25153a851a850a891a4a381a041 box17503_10_gram846_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x809490a2905292a14081a941954391a221a0a28582a0a28584a082a054a1a9819381 box17503_10_gram846_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2905292a14081a941954391a221a0 box17503_10_gram846_run16_eq (box17503_10_gram846_run24_eq)))

def box17503_10_gram846 : Tree 11 := .close 25 0x809490a2905292a14081a941954391a221a0a28582a0a28584a082a054a1a98193814381a25153a851a850a891a4a381a041
private theorem box17503_10_gram846_checked : box17503_10_gram846.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram844_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram846_run (by decide +kernel)

def box17503_10_gram844 : Tree 11 := .split 2 0x9041a081 1 10 (136319630653016) box17503_10_gram845 box17503_10_gram846
private theorem box17503_10_gram844_checked : box17503_10_gram844.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram838_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram844_run box17503_10_gram844_left_eq box17503_10_gram844_right_eq box17503_10_gram845_checked box17503_10_gram846_checked

def box17503_10_gram838 : Tree 11 := .split 4 0xa041408184a18031 8 10 (-111268983051704) box17503_10_gram839 box17503_10_gram844
private theorem box17503_10_gram838_checked : box17503_10_gram838.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram837_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram838_run box17503_10_gram838_left_eq box17503_10_gram838_right_eq box17503_10_gram839_checked box17503_10_gram844_checked

private theorem box17503_10_gram847_run : box17503_10_gram837_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram837_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram837_right

private def box17503_10_gram847_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram837_right 0 0 8 10 (-111268983051704) false).map Grid.toRows)
private def box17503_10_gram847_left : Option (Grid 11) := box17503_10_gram847_leftRows.map Grid.ofRows
private theorem box17503_10_gram847_left_eq : splitChild? row17503Orientation.signs box17503_10_gram837_right 0 0 8 10 (-111268983051704) false = box17503_10_gram847_left := by decide +kernel

private def box17503_10_gram847_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram837_right 0 0 8 10 (-111268983051704) true).map Grid.toRows)
private def box17503_10_gram847_right : Option (Grid 11) := box17503_10_gram847_rightRows.map Grid.ofRows
private theorem box17503_10_gram847_right_eq : splitChild? row17503Orientation.signs box17503_10_gram837_right 0 0 8 10 (-111268983051704) true = box17503_10_gram847_right := by decide +kernel

private def box17503_10_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram847_left.bind (run row17503Orientation.signs 3 0x9031938182a5))).map Grid.toRows)
private def box17503_10_gram848_run0 : Option (Grid 11) := box17503_10_gram848_run0Rows.map Grid.ofRows
private theorem box17503_10_gram848_run0_eq : (box17503_10_gram847_left.bind (run row17503Orientation.signs 3 0x9031938182a5)) = box17503_10_gram848_run0 := by decide +kernel

private theorem box17503_10_gram848_run : box17503_10_gram847_left.bind (run row17503Orientation.signs 3 0x9031938182a5) = box17503_10_gram848_run0 :=
  box17503_10_gram848_run0_eq

private def box17503_10_gram848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram848_run0 0 0 1 10 (136319630653016) false).map Grid.toRows)
private def box17503_10_gram848_left : Option (Grid 11) := box17503_10_gram848_leftRows.map Grid.ofRows
private theorem box17503_10_gram848_left_eq : splitChild? row17503Orientation.signs box17503_10_gram848_run0 0 0 1 10 (136319630653016) false = box17503_10_gram848_left := by decide +kernel

private def box17503_10_gram848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram848_run0 0 0 1 10 (136319630653016) true).map Grid.toRows)
private def box17503_10_gram848_right : Option (Grid 11) := box17503_10_gram848_rightRows.map Grid.ofRows
private theorem box17503_10_gram848_right_eq : splitChild? row17503Orientation.signs box17503_10_gram848_run0 0 0 1 10 (136319630653016) true = box17503_10_gram848_right := by decide +kernel

private theorem box17503_10_gram849_run : box17503_10_gram848_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram848_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram848_left

private def box17503_10_gram849_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram848_left 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram849_left : Option (Grid 11) := box17503_10_gram849_leftRows.map Grid.ofRows
private theorem box17503_10_gram849_left_eq : splitChild? row17503Orientation.signs box17503_10_gram848_left 0 0 1 8 (138186364133098) false = box17503_10_gram849_left := by decide +kernel

private def box17503_10_gram849_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram848_left 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram849_right : Option (Grid 11) := box17503_10_gram849_rightRows.map Grid.ofRows
private theorem box17503_10_gram849_right_eq : splitChild? row17503Orientation.signs box17503_10_gram848_left 0 0 1 8 (138186364133098) true = box17503_10_gram849_right := by decide +kernel

private def box17503_10_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram849_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a943954354a143814081a251215053a851a850a884a1a981a381a0818031))).map Grid.toRows)
private def box17503_10_gram850_run0 : Option (Grid 11) := box17503_10_gram850_run0Rows.map Grid.ofRows
private theorem box17503_10_gram850_run0_eq : (box17503_10_gram849_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a943954354a143814081a251215053a851a850a884a1a981a381a0818031)) = box17503_10_gram850_run0 := by decide +kernel

private def box17503_10_gram850_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram850_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a943954354a143814081a2512150))).map Grid.toRows)
private def box17503_10_gram850_run8 : Option (Grid 11) := box17503_10_gram850_run8Rows.map Grid.ofRows
private theorem box17503_10_gram850_run8_eq : (box17503_10_gram850_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a943954354a143814081a2512150)) = box17503_10_gram850_run8 := by decide +kernel

private def box17503_10_gram850_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram850_run8.bind (run row17503Orientation.signs 6 0x809490a2905292a121a0a285))).map Grid.toRows)
private def box17503_10_gram850_run16 : Option (Grid 11) := box17503_10_gram850_run16Rows.map Grid.ofRows
private theorem box17503_10_gram850_run16_eq : (box17503_10_gram850_run8.bind (run row17503Orientation.signs 6 0x809490a2905292a121a0a285)) = box17503_10_gram850_run16 := by decide +kernel

private theorem box17503_10_gram850_run : box17503_10_gram849_left.bind (run row17503Orientation.signs 22 0x809490a2905292a121a0a28582a0a943954354a143814081a251215053a851a850a884a1a981a381a0818031) = box17503_10_gram850_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490a2905292a121a0a28582a0a943954354a143814081a251215053a851a850a884a1a981a381a0818031 box17503_10_gram850_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a121a0a28582a0a943954354a143814081a2512150 box17503_10_gram850_run8_eq (box17503_10_gram850_run16_eq))

def box17503_10_gram850 : Tree 11 := .close 22 0x809490a2905292a121a0a28582a0a943954354a143814081a251215053a851a850a884a1a981a381a0818031
private theorem box17503_10_gram850_checked : box17503_10_gram850.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram849_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram850_run (by decide +kernel)

private def box17503_10_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram849_right.bind (run row17503Orientation.signs 8 0xa28582a097a175a193814381a081a251a941a03175a891a851a8718387a184a1a3818031))).map Grid.toRows)
private def box17503_10_gram851_run0 : Option (Grid 11) := box17503_10_gram851_run0Rows.map Grid.ofRows
private theorem box17503_10_gram851_run0_eq : (box17503_10_gram849_right.bind (run row17503Orientation.signs 8 0xa28582a097a175a193814381a081a251a941a03175a891a851a8718387a184a1a3818031)) = box17503_10_gram851_run0 := by decide +kernel

private def box17503_10_gram851_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram851_run0.bind (run row17503Orientation.signs 8 0xa28582a097a175a193814381a081a251a941a031))).map Grid.toRows)
private def box17503_10_gram851_run8 : Option (Grid 11) := box17503_10_gram851_run8Rows.map Grid.ofRows
private theorem box17503_10_gram851_run8_eq : (box17503_10_gram851_run0.bind (run row17503Orientation.signs 8 0xa28582a097a175a193814381a081a251a941a031)) = box17503_10_gram851_run8 := by decide +kernel

private def box17503_10_gram851_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram851_run8.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_10_gram851_run16 : Option (Grid 11) := box17503_10_gram851_run16Rows.map Grid.ofRows
private theorem box17503_10_gram851_run16_eq : (box17503_10_gram851_run8.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_10_gram851_run16 := by decide +kernel

private theorem box17503_10_gram851_run : box17503_10_gram849_right.bind (run row17503Orientation.signs 18 0xa28582a097a175a193814381a081a251a941a03175a891a851a8718387a184a1a3818031) = box17503_10_gram851_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa28582a097a175a193814381a081a251a941a03175a891a851a8718387a184a1a3818031 box17503_10_gram851_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa28582a097a175a193814381a081a251a941a031 box17503_10_gram851_run8_eq (box17503_10_gram851_run16_eq))

private def box17503_10_gram851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram851_run16 0 0 8 10 (-117531644952033) false).map Grid.toRows)
private def box17503_10_gram851_left : Option (Grid 11) := box17503_10_gram851_leftRows.map Grid.ofRows
private theorem box17503_10_gram851_left_eq : splitChild? row17503Orientation.signs box17503_10_gram851_run16 0 0 8 10 (-117531644952033) false = box17503_10_gram851_left := by decide +kernel

private def box17503_10_gram851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram851_run16 0 0 8 10 (-117531644952033) true).map Grid.toRows)
private def box17503_10_gram851_right : Option (Grid 11) := box17503_10_gram851_rightRows.map Grid.ofRows
private theorem box17503_10_gram851_right_eq : splitChild? row17503Orientation.signs box17503_10_gram851_run16 0 0 8 10 (-117531644952033) true = box17503_10_gram851_right := by decide +kernel

private def box17503_10_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram851_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a28597a193817251a94182a021a091a851a8a285718387a1a381a081))).map Grid.toRows)
private def box17503_10_gram852_run0 : Option (Grid 11) := box17503_10_gram852_run0Rows.map Grid.ofRows
private theorem box17503_10_gram852_run0_eq : (box17503_10_gram851_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a28597a193817251a94182a021a091a851a8a285718387a1a381a081)) = box17503_10_gram852_run0 := by decide +kernel

private def box17503_10_gram852_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram852_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a28597a193817251a94182a0))).map Grid.toRows)
private def box17503_10_gram852_run8 : Option (Grid 11) := box17503_10_gram852_run8Rows.map Grid.ofRows
private theorem box17503_10_gram852_run8_eq : (box17503_10_gram852_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a28597a193817251a94182a0)) = box17503_10_gram852_run8 := by decide +kernel

private def box17503_10_gram852_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram852_run8.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_10_gram852_run16 : Option (Grid 11) := box17503_10_gram852_run16Rows.map Grid.ofRows
private theorem box17503_10_gram852_run16_eq : (box17503_10_gram852_run8.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_10_gram852_run16 := by decide +kernel

private theorem box17503_10_gram852_run : box17503_10_gram851_left.bind (run row17503Orientation.signs 18 0x321032a921a99276a28597a193817251a94182a021a091a851a8a285718387a1a381a081) = box17503_10_gram852_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x321032a921a99276a28597a193817251a94182a021a091a851a8a285718387a1a381a081 box17503_10_gram852_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a99276a28597a193817251a94182a0 box17503_10_gram852_run8_eq (box17503_10_gram852_run16_eq))

def box17503_10_gram852 : Tree 11 := .close 18 0x321032a921a99276a28597a193817251a94182a021a091a851a8a285718387a1a381a081
private theorem box17503_10_gram852_checked : box17503_10_gram852.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram851_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram852_run (by decide +kernel)

private def box17503_10_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram851_right.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1725121a0321032a972969276a2857183a9439543976287a175a154a192a14381725182a021a053a851a8a28587a3a94384a1a381a08182a0))).map Grid.toRows)
private def box17503_10_gram853_run0 : Option (Grid 11) := box17503_10_gram853_run0Rows.map Grid.ofRows
private theorem box17503_10_gram853_run0_eq : (box17503_10_gram851_right.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1725121a0321032a972969276a2857183a9439543976287a175a154a192a14381725182a021a053a851a8a28587a3a94384a1a381a08182a0)) = box17503_10_gram853_run0 := by decide +kernel

private def box17503_10_gram853_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram853_run0.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1725121a0321032a972969276a2857183a9439543976287a175a154a192a14381725182a021a053a8))).map Grid.toRows)
private def box17503_10_gram853_run8 : Option (Grid 11) := box17503_10_gram853_run8Rows.map Grid.ofRows
private theorem box17503_10_gram853_run8_eq : (box17503_10_gram853_run0.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1725121a0321032a972969276a2857183a9439543976287a175a154a192a14381725182a021a053a8)) = box17503_10_gram853_run8 := by decide +kernel

private def box17503_10_gram853_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram853_run8.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1725121a0321032a972969276a2857183a9439543976287a1))).map Grid.toRows)
private def box17503_10_gram853_run16 : Option (Grid 11) := box17503_10_gram853_run16Rows.map Grid.ofRows
private theorem box17503_10_gram853_run16_eq : (box17503_10_gram853_run8.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1725121a0321032a972969276a2857183a9439543976287a1)) = box17503_10_gram853_run16 := by decide +kernel

private def box17503_10_gram853_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram853_run16.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1725121a0321032a9))).map Grid.toRows)
private def box17503_10_gram853_run24 : Option (Grid 11) := box17503_10_gram853_run24Rows.map Grid.ofRows
private theorem box17503_10_gram853_run24_eq : (box17503_10_gram853_run16.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1725121a0321032a9)) = box17503_10_gram853_run24 := by decide +kernel

private def box17503_10_gram853_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram853_run24.bind (run row17503Orientation.signs 4 0x21766194645391a2))).map Grid.toRows)
private def box17503_10_gram853_run32 : Option (Grid 11) := box17503_10_gram853_run32Rows.map Grid.ofRows
private theorem box17503_10_gram853_run32_eq : (box17503_10_gram853_run24.bind (run row17503Orientation.signs 4 0x21766194645391a2)) = box17503_10_gram853_run32 := by decide +kernel

private theorem box17503_10_gram853_run : box17503_10_gram851_right.bind (run row17503Orientation.signs 36 0x21766194645391a265926372615292a1725121a0321032a972969276a2857183a9439543976287a175a154a192a14381725182a021a053a851a8a28587a3a94384a1a381a08182a0) = box17503_10_gram853_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x21766194645391a265926372615292a1725121a0321032a972969276a2857183a9439543976287a175a154a192a14381725182a021a053a851a8a28587a3a94384a1a381a08182a0 box17503_10_gram853_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x21766194645391a265926372615292a1725121a0321032a972969276a2857183a9439543976287a175a154a192a14381725182a021a053a8 box17503_10_gram853_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x21766194645391a265926372615292a1725121a0321032a972969276a2857183a9439543976287a1 box17503_10_gram853_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x21766194645391a265926372615292a1725121a0321032a9 box17503_10_gram853_run24_eq (box17503_10_gram853_run32_eq))))

def box17503_10_gram853 : Tree 11 := .close 36 0x21766194645391a265926372615292a1725121a0321032a972969276a2857183a9439543976287a175a154a192a14381725182a021a053a851a8a28587a3a94384a1a381a08182a0
private theorem box17503_10_gram853_checked : box17503_10_gram853.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram851_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram853_run (by decide +kernel)

def box17503_10_gram851 : Tree 11 := .split 18 0xa28582a097a175a193814381a081a251a941a03175a891a851a8718387a184a1a3818031 8 10 (-117531644952033) box17503_10_gram852 box17503_10_gram853
private theorem box17503_10_gram851_checked : box17503_10_gram851.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram849_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram851_run box17503_10_gram851_left_eq box17503_10_gram851_right_eq box17503_10_gram852_checked box17503_10_gram853_checked

def box17503_10_gram849 : Tree 11 := .split 0 0x0 1 8 (138186364133098) box17503_10_gram850 box17503_10_gram851
private theorem box17503_10_gram849_checked : box17503_10_gram849.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram848_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram849_run box17503_10_gram849_left_eq box17503_10_gram849_right_eq box17503_10_gram850_checked box17503_10_gram851_checked

private def box17503_10_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram848_right.bind (run row17503Orientation.signs 8 0x504354a14381a941903175a853a891a851a891a451a484a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram854_run0 : Option (Grid 11) := box17503_10_gram854_run0Rows.map Grid.ofRows
private theorem box17503_10_gram854_run0_eq : (box17503_10_gram848_right.bind (run row17503Orientation.signs 8 0x504354a14381a941903175a853a891a851a891a451a484a140a1a381a081)) = box17503_10_gram854_run0 := by decide +kernel

private def box17503_10_gram854_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram854_run0.bind (run row17503Orientation.signs 7 0x504354a14381a941903175a853a8))).map Grid.toRows)
private def box17503_10_gram854_run8 : Option (Grid 11) := box17503_10_gram854_run8Rows.map Grid.ofRows
private theorem box17503_10_gram854_run8_eq : (box17503_10_gram854_run0.bind (run row17503Orientation.signs 7 0x504354a14381a941903175a853a8)) = box17503_10_gram854_run8 := by decide +kernel

private theorem box17503_10_gram854_run : box17503_10_gram848_right.bind (run row17503Orientation.signs 15 0x504354a14381a941903175a853a891a851a891a451a484a140a1a381a081) = box17503_10_gram854_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x504354a14381a941903175a853a891a851a891a451a484a140a1a381a081 box17503_10_gram854_run0_eq (box17503_10_gram854_run8_eq)

private def box17503_10_gram854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram854_run8 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram854_left : Option (Grid 11) := box17503_10_gram854_leftRows.map Grid.ofRows
private theorem box17503_10_gram854_left_eq : splitChild? row17503Orientation.signs box17503_10_gram854_run8 0 0 1 8 (138186364133098) false = box17503_10_gram854_left := by decide +kernel

private def box17503_10_gram854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram854_run8 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram854_right : Option (Grid 11) := box17503_10_gram854_rightRows.map Grid.ofRows
private theorem box17503_10_gram854_right_eq : splitChild? row17503Orientation.signs box17503_10_gram854_run8 0 0 1 8 (138186364133098) true = box17503_10_gram854_right := by decide +kernel

private def box17503_10_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram854_left.bind (run row17503Orientation.signs 8 0x9072976270626052504254a192a16571a27172617251218082406120519842766194659292a142a172516480213064a932a995a85198954360529381a9419180321072966592905292a121a0a285425182a0a251215050a8a94375a174a154a174814381a0814081a03153a851a87183954387a184a1a381938190818031))).map Grid.toRows)
private def box17503_10_gram855_run0 : Option (Grid 11) := box17503_10_gram855_run0Rows.map Grid.ofRows
private theorem box17503_10_gram855_run0_eq : (box17503_10_gram854_left.bind (run row17503Orientation.signs 8 0x9072976270626052504254a192a16571a27172617251218082406120519842766194659292a142a172516480213064a932a995a85198954360529381a9419180321072966592905292a121a0a285425182a0a251215050a8a94375a174a154a174814381a0814081a03153a851a87183954387a184a1a381938190818031)) = box17503_10_gram855_run0 := by decide +kernel

private def box17503_10_gram855_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram855_run0.bind (run row17503Orientation.signs 8 0x9072976270626052504254a192a16571a27172617251218082406120519842766194659292a142a172516480213064a932a995a85198954360529381a9419180321072966592905292a121a0a285425182a0a251215050a8a94375a174a154a174814381a0814081a03153a851a8))).map Grid.toRows)
private def box17503_10_gram855_run8 : Option (Grid 11) := box17503_10_gram855_run8Rows.map Grid.ofRows
private theorem box17503_10_gram855_run8_eq : (box17503_10_gram855_run0.bind (run row17503Orientation.signs 8 0x9072976270626052504254a192a16571a27172617251218082406120519842766194659292a142a172516480213064a932a995a85198954360529381a9419180321072966592905292a121a0a285425182a0a251215050a8a94375a174a154a174814381a0814081a03153a851a8)) = box17503_10_gram855_run8 := by decide +kernel

private def box17503_10_gram855_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram855_run8.bind (run row17503Orientation.signs 8 0x9072976270626052504254a192a16571a27172617251218082406120519842766194659292a142a172516480213064a932a995a85198954360529381a9419180321072966592905292a121a0a285425182a0a251215050a8a94375a174a1))).map Grid.toRows)
private def box17503_10_gram855_run16 : Option (Grid 11) := box17503_10_gram855_run16Rows.map Grid.ofRows
private theorem box17503_10_gram855_run16_eq : (box17503_10_gram855_run8.bind (run row17503Orientation.signs 8 0x9072976270626052504254a192a16571a27172617251218082406120519842766194659292a142a172516480213064a932a995a85198954360529381a9419180321072966592905292a121a0a285425182a0a251215050a8a94375a174a1)) = box17503_10_gram855_run16 := by decide +kernel

private def box17503_10_gram855_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram855_run16.bind (run row17503Orientation.signs 8 0x9072976270626052504254a192a16571a27172617251218082406120519842766194659292a142a172516480213064a932a995a85198954360529381a9419180321072966592905292a121a0a285))).map Grid.toRows)
private def box17503_10_gram855_run24 : Option (Grid 11) := box17503_10_gram855_run24Rows.map Grid.ofRows
private theorem box17503_10_gram855_run24_eq : (box17503_10_gram855_run16.bind (run row17503Orientation.signs 8 0x9072976270626052504254a192a16571a27172617251218082406120519842766194659292a142a172516480213064a932a995a85198954360529381a9419180321072966592905292a121a0a285)) = box17503_10_gram855_run24 := by decide +kernel

private def box17503_10_gram855_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram855_run24.bind (run row17503Orientation.signs 8 0x9072976270626052504254a192a16571a27172617251218082406120519842766194659292a142a172516480213064a932a995a85198954360529381a941))).map Grid.toRows)
private def box17503_10_gram855_run32 : Option (Grid 11) := box17503_10_gram855_run32Rows.map Grid.ofRows
private theorem box17503_10_gram855_run32_eq : (box17503_10_gram855_run24.bind (run row17503Orientation.signs 8 0x9072976270626052504254a192a16571a27172617251218082406120519842766194659292a142a172516480213064a932a995a85198954360529381a941)) = box17503_10_gram855_run32 := by decide +kernel

private def box17503_10_gram855_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram855_run32.bind (run row17503Orientation.signs 8 0x9072976270626052504254a192a16571a27172617251218082406120519842766194659292a142a1725164802130))).map Grid.toRows)
private def box17503_10_gram855_run40 : Option (Grid 11) := box17503_10_gram855_run40Rows.map Grid.ofRows
private theorem box17503_10_gram855_run40_eq : (box17503_10_gram855_run32.bind (run row17503Orientation.signs 8 0x9072976270626052504254a192a16571a27172617251218082406120519842766194659292a142a1725164802130)) = box17503_10_gram855_run40 := by decide +kernel

private def box17503_10_gram855_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram855_run40.bind (run row17503Orientation.signs 8 0x9072976270626052504254a192a16571a271726172512180824061205198))).map Grid.toRows)
private def box17503_10_gram855_run48 : Option (Grid 11) := box17503_10_gram855_run48Rows.map Grid.ofRows
private theorem box17503_10_gram855_run48_eq : (box17503_10_gram855_run40.bind (run row17503Orientation.signs 8 0x9072976270626052504254a192a16571a271726172512180824061205198)) = box17503_10_gram855_run48 := by decide +kernel

private def box17503_10_gram855_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram855_run48.bind (run row17503Orientation.signs 7 0x9072976270626052504254a192a1))).map Grid.toRows)
private def box17503_10_gram855_run56 : Option (Grid 11) := box17503_10_gram855_run56Rows.map Grid.ofRows
private theorem box17503_10_gram855_run56_eq : (box17503_10_gram855_run48.bind (run row17503Orientation.signs 7 0x9072976270626052504254a192a1)) = box17503_10_gram855_run56 := by decide +kernel

private theorem box17503_10_gram855_run : box17503_10_gram854_left.bind (run row17503Orientation.signs 63 0x9072976270626052504254a192a16571a27172617251218082406120519842766194659292a142a172516480213064a932a995a85198954360529381a9419180321072966592905292a121a0a285425182a0a251215050a8a94375a174a154a174814381a0814081a03153a851a87183954387a184a1a381938190818031) = box17503_10_gram855_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x9072976270626052504254a192a16571a27172617251218082406120519842766194659292a142a172516480213064a932a995a85198954360529381a9419180321072966592905292a121a0a285425182a0a251215050a8a94375a174a154a174814381a0814081a03153a851a87183954387a184a1a381938190818031 box17503_10_gram855_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x9072976270626052504254a192a16571a27172617251218082406120519842766194659292a142a172516480213064a932a995a85198954360529381a9419180321072966592905292a121a0a285425182a0a251215050a8a94375a174a154a174814381a0814081a03153a851a8 box17503_10_gram855_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x9072976270626052504254a192a16571a27172617251218082406120519842766194659292a142a172516480213064a932a995a85198954360529381a9419180321072966592905292a121a0a285425182a0a251215050a8a94375a174a1 box17503_10_gram855_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x9072976270626052504254a192a16571a27172617251218082406120519842766194659292a142a172516480213064a932a995a85198954360529381a9419180321072966592905292a121a0a285 box17503_10_gram855_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x9072976270626052504254a192a16571a27172617251218082406120519842766194659292a142a172516480213064a932a995a85198954360529381a941 box17503_10_gram855_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x9072976270626052504254a192a16571a27172617251218082406120519842766194659292a142a1725164802130 box17503_10_gram855_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x9072976270626052504254a192a16571a271726172512180824061205198 box17503_10_gram855_run48_eq (box17503_10_gram855_run56_eq)))))))

def box17503_10_gram855 : Tree 11 := .close 63 0x9072976270626052504254a192a16571a27172617251218082406120519842766194659292a142a172516480213064a932a995a85198954360529381a9419180321072966592905292a121a0a285425182a0a251215050a8a94375a174a154a174814381a0814081a03153a851a87183954387a184a1a381938190818031
private theorem box17503_10_gram855_checked : box17503_10_gram855.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram854_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram855_run (by decide +kernel)

private def box17503_10_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram854_right.bind (run row17503Orientation.signs 8 0x9062605292a160816571a251869021506120509890766052867165716120619475a1215064a995a85198605297a1a941703195a891a850a895a3718387a1a981a3819381a08190818031))).map Grid.toRows)
private def box17503_10_gram856_run0 : Option (Grid 11) := box17503_10_gram856_run0Rows.map Grid.ofRows
private theorem box17503_10_gram856_run0_eq : (box17503_10_gram854_right.bind (run row17503Orientation.signs 8 0x9062605292a160816571a251869021506120509890766052867165716120619475a1215064a995a85198605297a1a941703195a891a850a895a3718387a1a981a3819381a08190818031)) = box17503_10_gram856_run0 := by decide +kernel

private def box17503_10_gram856_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram856_run0.bind (run row17503Orientation.signs 8 0x9062605292a160816571a251869021506120509890766052867165716120619475a1215064a995a85198605297a1a941703195a891a850a895a3))).map Grid.toRows)
private def box17503_10_gram856_run8 : Option (Grid 11) := box17503_10_gram856_run8Rows.map Grid.ofRows
private theorem box17503_10_gram856_run8_eq : (box17503_10_gram856_run0.bind (run row17503Orientation.signs 8 0x9062605292a160816571a251869021506120509890766052867165716120619475a1215064a995a85198605297a1a941703195a891a850a895a3)) = box17503_10_gram856_run8 := by decide +kernel

private def box17503_10_gram856_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram856_run8.bind (run row17503Orientation.signs 8 0x9062605292a160816571a251869021506120509890766052867165716120619475a1215064a995a85198))).map Grid.toRows)
private def box17503_10_gram856_run16 : Option (Grid 11) := box17503_10_gram856_run16Rows.map Grid.ofRows
private theorem box17503_10_gram856_run16_eq : (box17503_10_gram856_run8.bind (run row17503Orientation.signs 8 0x9062605292a160816571a251869021506120509890766052867165716120619475a1215064a995a85198)) = box17503_10_gram856_run16 := by decide +kernel

private def box17503_10_gram856_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram856_run16.bind (run row17503Orientation.signs 8 0x9062605292a160816571a2518690215061205098907660528671))).map Grid.toRows)
private def box17503_10_gram856_run24 : Option (Grid 11) := box17503_10_gram856_run24Rows.map Grid.ofRows
private theorem box17503_10_gram856_run24_eq : (box17503_10_gram856_run16.bind (run row17503Orientation.signs 8 0x9062605292a160816571a2518690215061205098907660528671)) = box17503_10_gram856_run24 := by decide +kernel

private def box17503_10_gram856_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram856_run24.bind (run row17503Orientation.signs 5 0x9062605292a160816571))).map Grid.toRows)
private def box17503_10_gram856_run32 : Option (Grid 11) := box17503_10_gram856_run32Rows.map Grid.ofRows
private theorem box17503_10_gram856_run32_eq : (box17503_10_gram856_run24.bind (run row17503Orientation.signs 5 0x9062605292a160816571)) = box17503_10_gram856_run32 := by decide +kernel

private theorem box17503_10_gram856_run : box17503_10_gram854_right.bind (run row17503Orientation.signs 37 0x9062605292a160816571a251869021506120509890766052867165716120619475a1215064a995a85198605297a1a941703195a891a850a895a3718387a1a981a3819381a08190818031) = box17503_10_gram856_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x9062605292a160816571a251869021506120509890766052867165716120619475a1215064a995a85198605297a1a941703195a891a850a895a3718387a1a981a3819381a08190818031 box17503_10_gram856_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x9062605292a160816571a251869021506120509890766052867165716120619475a1215064a995a85198605297a1a941703195a891a850a895a3 box17503_10_gram856_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x9062605292a160816571a251869021506120509890766052867165716120619475a1215064a995a85198 box17503_10_gram856_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x9062605292a160816571a2518690215061205098907660528671 box17503_10_gram856_run24_eq (box17503_10_gram856_run32_eq))))

def box17503_10_gram856 : Tree 11 := .close 37 0x9062605292a160816571a251869021506120509890766052867165716120619475a1215064a995a85198605297a1a941703195a891a850a895a3718387a1a981a3819381a08190818031
private theorem box17503_10_gram856_checked : box17503_10_gram856.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram854_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram856_run (by decide +kernel)

def box17503_10_gram854 : Tree 11 := .split 15 0x504354a14381a941903175a853a891a851a891a451a484a140a1a381a081 1 8 (138186364133098) box17503_10_gram855 box17503_10_gram856
private theorem box17503_10_gram854_checked : box17503_10_gram854.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram848_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram854_run box17503_10_gram854_left_eq box17503_10_gram854_right_eq box17503_10_gram855_checked box17503_10_gram856_checked

def box17503_10_gram848 : Tree 11 := .split 3 0x9031938182a5 1 10 (136319630653016) box17503_10_gram849 box17503_10_gram854
private theorem box17503_10_gram848_checked : box17503_10_gram848.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram847_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram848_run box17503_10_gram848_left_eq box17503_10_gram848_right_eq box17503_10_gram849_checked box17503_10_gram854_checked

private def box17503_10_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram847_right.bind (run row17503Orientation.signs 2 0x90319381))).map Grid.toRows)
private def box17503_10_gram857_run0 : Option (Grid 11) := box17503_10_gram857_run0Rows.map Grid.ofRows
private theorem box17503_10_gram857_run0_eq : (box17503_10_gram847_right.bind (run row17503Orientation.signs 2 0x90319381)) = box17503_10_gram857_run0 := by decide +kernel

private theorem box17503_10_gram857_run : box17503_10_gram847_right.bind (run row17503Orientation.signs 2 0x90319381) = box17503_10_gram857_run0 :=
  box17503_10_gram857_run0_eq

private def box17503_10_gram857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram857_run0 0 0 1 10 (136319630653016) false).map Grid.toRows)
private def box17503_10_gram857_left : Option (Grid 11) := box17503_10_gram857_leftRows.map Grid.ofRows
private theorem box17503_10_gram857_left_eq : splitChild? row17503Orientation.signs box17503_10_gram857_run0 0 0 1 10 (136319630653016) false = box17503_10_gram857_left := by decide +kernel

private def box17503_10_gram857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram857_run0 0 0 1 10 (136319630653016) true).map Grid.toRows)
private def box17503_10_gram857_right : Option (Grid 11) := box17503_10_gram857_rightRows.map Grid.ofRows
private theorem box17503_10_gram857_right_eq : splitChild? row17503Orientation.signs box17503_10_gram857_run0 0 0 1 10 (136319630653016) true = box17503_10_gram857_right := by decide +kernel

private def box17503_10_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram857_left.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_10_gram858_run0 : Option (Grid 11) := box17503_10_gram858_run0Rows.map Grid.ofRows
private theorem box17503_10_gram858_run0_eq : (box17503_10_gram857_left.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_10_gram858_run0 := by decide +kernel

private theorem box17503_10_gram858_run : box17503_10_gram857_left.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_10_gram858_run0 :=
  box17503_10_gram858_run0_eq

private def box17503_10_gram858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram858_run0 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram858_left : Option (Grid 11) := box17503_10_gram858_leftRows.map Grid.ofRows
private theorem box17503_10_gram858_left_eq : splitChild? row17503Orientation.signs box17503_10_gram858_run0 0 0 1 8 (138186364133098) false = box17503_10_gram858_left := by decide +kernel

private def box17503_10_gram858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram858_run0 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram858_right : Option (Grid 11) := box17503_10_gram858_rightRows.map Grid.ofRows
private theorem box17503_10_gram858_right_eq : splitChild? row17503Orientation.signs box17503_10_gram858_run0 0 0 1 8 (138186364133098) true = box17503_10_gram858_right := by decide +kernel

private def box17503_10_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram858_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285954354a1a98193814381408182a053a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_10_gram859_run0 : Option (Grid 11) := box17503_10_gram859_run0Rows.map Grid.ofRows
private theorem box17503_10_gram859_run0_eq : (box17503_10_gram858_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285954354a1a98193814381408182a053a850a8918484a1a0818031)) = box17503_10_gram859_run0 := by decide +kernel

private def box17503_10_gram859_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram859_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285954354a1a98193814381))).map Grid.toRows)
private def box17503_10_gram859_run8 : Option (Grid 11) := box17503_10_gram859_run8Rows.map Grid.ofRows
private theorem box17503_10_gram859_run8_eq : (box17503_10_gram859_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285954354a1a98193814381)) = box17503_10_gram859_run8 := by decide +kernel

private def box17503_10_gram859_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram859_run8.bind (run row17503Orientation.signs 3 0x809490a29052))).map Grid.toRows)
private def box17503_10_gram859_run16 : Option (Grid 11) := box17503_10_gram859_run16Rows.map Grid.ofRows
private theorem box17503_10_gram859_run16_eq : (box17503_10_gram859_run8.bind (run row17503Orientation.signs 3 0x809490a29052)) = box17503_10_gram859_run16 := by decide +kernel

private theorem box17503_10_gram859_run : box17503_10_gram858_left.bind (run row17503Orientation.signs 19 0x809490a2905292a121a0a285954354a1a98193814381408182a053a850a8918484a1a0818031) = box17503_10_gram859_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x809490a2905292a121a0a285954354a1a98193814381408182a053a850a8918484a1a0818031 box17503_10_gram859_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a2905292a121a0a285954354a1a98193814381 box17503_10_gram859_run8_eq (box17503_10_gram859_run16_eq))

def box17503_10_gram859 : Tree 11 := .close 19 0x809490a2905292a121a0a285954354a1a98193814381408182a053a850a8918484a1a0818031
private theorem box17503_10_gram859_checked : box17503_10_gram859.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram858_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram859_run (by decide +kernel)

private def box17503_10_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram858_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a28582a021a0a285a943954354a193814381408182a053a891a850a884a1a981a381a0818031))).map Grid.toRows)
private def box17503_10_gram860_run0 : Option (Grid 11) := box17503_10_gram860_run0Rows.map Grid.ofRows
private theorem box17503_10_gram860_run0_eq : (box17503_10_gram858_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a28582a021a0a285a943954354a193814381408182a053a891a850a884a1a981a381a0818031)) = box17503_10_gram860_run0 := by decide +kernel

private def box17503_10_gram860_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram860_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a28582a021a0a285a943954354a193814381408182a0))).map Grid.toRows)
private def box17503_10_gram860_run8 : Option (Grid 11) := box17503_10_gram860_run8Rows.map Grid.ofRows
private theorem box17503_10_gram860_run8_eq : (box17503_10_gram860_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a28582a021a0a285a943954354a193814381408182a0)) = box17503_10_gram860_run8 := by decide +kernel

private def box17503_10_gram860_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram860_run8.bind (run row17503Orientation.signs 7 0x809490a2905292a1a28582a021a0))).map Grid.toRows)
private def box17503_10_gram860_run16 : Option (Grid 11) := box17503_10_gram860_run16Rows.map Grid.ofRows
private theorem box17503_10_gram860_run16_eq : (box17503_10_gram860_run8.bind (run row17503Orientation.signs 7 0x809490a2905292a1a28582a021a0)) = box17503_10_gram860_run16 := by decide +kernel

private theorem box17503_10_gram860_run : box17503_10_gram858_right.bind (run row17503Orientation.signs 23 0x809490a2905292a1a28582a021a0a285a943954354a193814381408182a053a891a850a884a1a981a381a0818031) = box17503_10_gram860_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490a2905292a1a28582a021a0a285a943954354a193814381408182a053a891a850a884a1a981a381a0818031 box17503_10_gram860_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a1a28582a021a0a285a943954354a193814381408182a0 box17503_10_gram860_run8_eq (box17503_10_gram860_run16_eq))

def box17503_10_gram860 : Tree 11 := .close 23 0x809490a2905292a1a28582a021a0a285a943954354a193814381408182a053a891a850a884a1a981a381a0818031
private theorem box17503_10_gram860_checked : box17503_10_gram860.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram858_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram860_run (by decide +kernel)

def box17503_10_gram858 : Tree 11 := .split 2 0xa25151a8 1 8 (138186364133098) box17503_10_gram859 box17503_10_gram860
private theorem box17503_10_gram858_checked : box17503_10_gram858.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram857_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram858_run box17503_10_gram858_left_eq box17503_10_gram858_right_eq box17503_10_gram859_checked box17503_10_gram860_checked

private def box17503_10_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram857_right.bind (run row17503Orientation.signs 4 0x903191a891a451a4))).map Grid.toRows)
private def box17503_10_gram861_run0 : Option (Grid 11) := box17503_10_gram861_run0Rows.map Grid.ofRows
private theorem box17503_10_gram861_run0_eq : (box17503_10_gram857_right.bind (run row17503Orientation.signs 4 0x903191a891a451a4)) = box17503_10_gram861_run0 := by decide +kernel

private theorem box17503_10_gram861_run : box17503_10_gram857_right.bind (run row17503Orientation.signs 4 0x903191a891a451a4) = box17503_10_gram861_run0 :=
  box17503_10_gram861_run0_eq

private def box17503_10_gram861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram861_run0 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram861_left : Option (Grid 11) := box17503_10_gram861_leftRows.map Grid.ofRows
private theorem box17503_10_gram861_left_eq : splitChild? row17503Orientation.signs box17503_10_gram861_run0 0 0 1 8 (138186364133098) false = box17503_10_gram861_left := by decide +kernel

private def box17503_10_gram861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram861_run0 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram861_right : Option (Grid 11) := box17503_10_gram861_rightRows.map Grid.ofRows
private theorem box17503_10_gram861_right_eq : splitChild? row17503Orientation.signs box17503_10_gram861_run0 0 0 1 8 (138186364133098) true = box17503_10_gram861_right := by decide +kernel

private def box17503_10_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram861_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0954354a143814081a251215053a851a850a884a1a981a381a0818031))).map Grid.toRows)
private def box17503_10_gram862_run0 : Option (Grid 11) := box17503_10_gram862_run0Rows.map Grid.ofRows
private theorem box17503_10_gram862_run0_eq : (box17503_10_gram861_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0954354a143814081a251215053a851a850a884a1a981a381a0818031)) = box17503_10_gram862_run0 := by decide +kernel

private def box17503_10_gram862_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram862_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0954354a143814081a2512150))).map Grid.toRows)
private def box17503_10_gram862_run8 : Option (Grid 11) := box17503_10_gram862_run8Rows.map Grid.ofRows
private theorem box17503_10_gram862_run8_eq : (box17503_10_gram862_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0954354a143814081a2512150)) = box17503_10_gram862_run8 := by decide +kernel

private def box17503_10_gram862_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram862_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a121a0))).map Grid.toRows)
private def box17503_10_gram862_run16 : Option (Grid 11) := box17503_10_gram862_run16Rows.map Grid.ofRows
private theorem box17503_10_gram862_run16_eq : (box17503_10_gram862_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a121a0)) = box17503_10_gram862_run16 := by decide +kernel

private theorem box17503_10_gram862_run : box17503_10_gram861_left.bind (run row17503Orientation.signs 21 0x809490a2905292a121a0a28582a0954354a143814081a251215053a851a850a884a1a981a381a0818031) = box17503_10_gram862_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490a2905292a121a0a28582a0954354a143814081a251215053a851a850a884a1a981a381a0818031 box17503_10_gram862_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2905292a121a0a28582a0954354a143814081a2512150 box17503_10_gram862_run8_eq (box17503_10_gram862_run16_eq))

def box17503_10_gram862 : Tree 11 := .close 21 0x809490a2905292a121a0a28582a0954354a143814081a251215053a851a850a884a1a981a381a0818031
private theorem box17503_10_gram862_checked : box17503_10_gram862.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram861_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram862_run (by decide +kernel)

private def box17503_10_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram861_right.bind (run row17503Orientation.signs 8 0x51989052918095a8a94390529381918095a8a943905292a1938121a09180a285905292a182a021a0a28582a095a850a8a943954354a193814381a0819081a251a941a03175a853a891a851a8718387a184a1a3818031))).map Grid.toRows)
private def box17503_10_gram863_run0 : Option (Grid 11) := box17503_10_gram863_run0Rows.map Grid.ofRows
private theorem box17503_10_gram863_run0_eq : (box17503_10_gram861_right.bind (run row17503Orientation.signs 8 0x51989052918095a8a94390529381918095a8a943905292a1938121a09180a285905292a182a021a0a28582a095a850a8a943954354a193814381a0819081a251a941a03175a853a891a851a8718387a184a1a3818031)) = box17503_10_gram863_run0 := by decide +kernel

private def box17503_10_gram863_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram863_run0.bind (run row17503Orientation.signs 8 0x51989052918095a8a94390529381918095a8a943905292a1938121a09180a285905292a182a021a0a28582a095a850a8a943954354a193814381a0819081a251a941a03175a8))).map Grid.toRows)
private def box17503_10_gram863_run8 : Option (Grid 11) := box17503_10_gram863_run8Rows.map Grid.ofRows
private theorem box17503_10_gram863_run8_eq : (box17503_10_gram863_run0.bind (run row17503Orientation.signs 8 0x51989052918095a8a94390529381918095a8a943905292a1938121a09180a285905292a182a021a0a28582a095a850a8a943954354a193814381a0819081a251a941a03175a8)) = box17503_10_gram863_run8 := by decide +kernel

private def box17503_10_gram863_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram863_run8.bind (run row17503Orientation.signs 8 0x51989052918095a8a94390529381918095a8a943905292a1938121a09180a285905292a182a021a0a28582a095a850a8a943954354a1))).map Grid.toRows)
private def box17503_10_gram863_run16 : Option (Grid 11) := box17503_10_gram863_run16Rows.map Grid.ofRows
private theorem box17503_10_gram863_run16_eq : (box17503_10_gram863_run8.bind (run row17503Orientation.signs 8 0x51989052918095a8a94390529381918095a8a943905292a1938121a09180a285905292a182a021a0a28582a095a850a8a943954354a1)) = box17503_10_gram863_run16 := by decide +kernel

private def box17503_10_gram863_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram863_run16.bind (run row17503Orientation.signs 8 0x51989052918095a8a94390529381918095a8a943905292a1938121a09180a285905292a182a0))).map Grid.toRows)
private def box17503_10_gram863_run24 : Option (Grid 11) := box17503_10_gram863_run24Rows.map Grid.ofRows
private theorem box17503_10_gram863_run24_eq : (box17503_10_gram863_run16.bind (run row17503Orientation.signs 8 0x51989052918095a8a94390529381918095a8a943905292a1938121a09180a285905292a182a0)) = box17503_10_gram863_run24 := by decide +kernel

private def box17503_10_gram863_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram863_run24.bind (run row17503Orientation.signs 8 0x51989052918095a8a94390529381918095a8a9439052))).map Grid.toRows)
private def box17503_10_gram863_run32 : Option (Grid 11) := box17503_10_gram863_run32Rows.map Grid.ofRows
private theorem box17503_10_gram863_run32_eq : (box17503_10_gram863_run24.bind (run row17503Orientation.signs 8 0x51989052918095a8a94390529381918095a8a9439052)) = box17503_10_gram863_run32 := by decide +kernel

private def box17503_10_gram863_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram863_run32.bind (run row17503Orientation.signs 3 0x519890529180))).map Grid.toRows)
private def box17503_10_gram863_run40 : Option (Grid 11) := box17503_10_gram863_run40Rows.map Grid.ofRows
private theorem box17503_10_gram863_run40_eq : (box17503_10_gram863_run32.bind (run row17503Orientation.signs 3 0x519890529180)) = box17503_10_gram863_run40 := by decide +kernel

private theorem box17503_10_gram863_run : box17503_10_gram861_right.bind (run row17503Orientation.signs 43 0x51989052918095a8a94390529381918095a8a943905292a1938121a09180a285905292a182a021a0a28582a095a850a8a943954354a193814381a0819081a251a941a03175a853a891a851a8718387a184a1a3818031) = box17503_10_gram863_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x51989052918095a8a94390529381918095a8a943905292a1938121a09180a285905292a182a021a0a28582a095a850a8a943954354a193814381a0819081a251a941a03175a853a891a851a8718387a184a1a3818031 box17503_10_gram863_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x51989052918095a8a94390529381918095a8a943905292a1938121a09180a285905292a182a021a0a28582a095a850a8a943954354a193814381a0819081a251a941a03175a8 box17503_10_gram863_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x51989052918095a8a94390529381918095a8a943905292a1938121a09180a285905292a182a021a0a28582a095a850a8a943954354a1 box17503_10_gram863_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x51989052918095a8a94390529381918095a8a943905292a1938121a09180a285905292a182a0 box17503_10_gram863_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x51989052918095a8a94390529381918095a8a9439052 box17503_10_gram863_run32_eq (box17503_10_gram863_run40_eq)))))

private def box17503_10_gram863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram863_run40 0 0 1 10 (142582292553344) false).map Grid.toRows)
private def box17503_10_gram863_left : Option (Grid 11) := box17503_10_gram863_leftRows.map Grid.ofRows
private theorem box17503_10_gram863_left_eq : splitChild? row17503Orientation.signs box17503_10_gram863_run40 0 0 1 10 (142582292553344) false = box17503_10_gram863_left := by decide +kernel

private def box17503_10_gram863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram863_run40 0 0 1 10 (142582292553344) true).map Grid.toRows)
private def box17503_10_gram863_right : Option (Grid 11) := box17503_10_gram863_rightRows.map Grid.ofRows
private theorem box17503_10_gram863_right_eq : splitChild? row17503Orientation.signs box17503_10_gram863_run40 0 0 1 10 (142582292553344) true = box17503_10_gram863_right := by decide +kernel

private def box17503_10_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram863_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a285a94397a14381725182a021a075a184a1a381a081))).map Grid.toRows)
private def box17503_10_gram864_run0 : Option (Grid 11) := box17503_10_gram864_run0Rows.map Grid.ofRows
private theorem box17503_10_gram864_run0_eq : (box17503_10_gram863_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a285a94397a14381725182a021a075a184a1a381a081)) = box17503_10_gram864_run0 := by decide +kernel

private def box17503_10_gram864_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram864_run0.bind (run row17503Orientation.signs 7 0x312032a921a99276a285a94397a1))).map Grid.toRows)
private def box17503_10_gram864_run8 : Option (Grid 11) := box17503_10_gram864_run8Rows.map Grid.ofRows
private theorem box17503_10_gram864_run8_eq : (box17503_10_gram864_run0.bind (run row17503Orientation.signs 7 0x312032a921a99276a285a94397a1)) = box17503_10_gram864_run8 := by decide +kernel

private theorem box17503_10_gram864_run : box17503_10_gram863_left.bind (run row17503Orientation.signs 15 0x312032a921a99276a285a94397a14381725182a021a075a184a1a381a081) = box17503_10_gram864_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x312032a921a99276a285a94397a14381725182a021a075a184a1a381a081 box17503_10_gram864_run0_eq (box17503_10_gram864_run8_eq)

def box17503_10_gram864 : Tree 11 := .close 15 0x312032a921a99276a285a94397a14381725182a021a075a184a1a381a081
private theorem box17503_10_gram864_checked : box17503_10_gram864.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram863_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram864_run (by decide +kernel)

private def box17503_10_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram863_right.bind (run row17503Orientation.signs 8 0xa92191802130321032a921a99276a28591a4a943905297a193814381725182a021a0918095a851a8519891a47183a943905287a175a184a192a1a381a0819180))).map Grid.toRows)
private def box17503_10_gram865_run0 : Option (Grid 11) := box17503_10_gram865_run0Rows.map Grid.ofRows
private theorem box17503_10_gram865_run0_eq : (box17503_10_gram863_right.bind (run row17503Orientation.signs 8 0xa92191802130321032a921a99276a28591a4a943905297a193814381725182a021a0918095a851a8519891a47183a943905287a175a184a192a1a381a0819180)) = box17503_10_gram865_run0 := by decide +kernel

private def box17503_10_gram865_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram865_run0.bind (run row17503Orientation.signs 8 0xa92191802130321032a921a99276a28591a4a943905297a193814381725182a021a0918095a851a8519891a47183a943))).map Grid.toRows)
private def box17503_10_gram865_run8 : Option (Grid 11) := box17503_10_gram865_run8Rows.map Grid.ofRows
private theorem box17503_10_gram865_run8_eq : (box17503_10_gram865_run0.bind (run row17503Orientation.signs 8 0xa92191802130321032a921a99276a28591a4a943905297a193814381725182a021a0918095a851a8519891a47183a943)) = box17503_10_gram865_run8 := by decide +kernel

private def box17503_10_gram865_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram865_run8.bind (run row17503Orientation.signs 8 0xa92191802130321032a921a99276a28591a4a943905297a193814381725182a0))).map Grid.toRows)
private def box17503_10_gram865_run16 : Option (Grid 11) := box17503_10_gram865_run16Rows.map Grid.ofRows
private theorem box17503_10_gram865_run16_eq : (box17503_10_gram865_run8.bind (run row17503Orientation.signs 8 0xa92191802130321032a921a99276a28591a4a943905297a193814381725182a0)) = box17503_10_gram865_run16 := by decide +kernel

private def box17503_10_gram865_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram865_run16.bind (run row17503Orientation.signs 8 0xa92191802130321032a921a99276a285))).map Grid.toRows)
private def box17503_10_gram865_run24 : Option (Grid 11) := box17503_10_gram865_run24Rows.map Grid.ofRows
private theorem box17503_10_gram865_run24_eq : (box17503_10_gram865_run16.bind (run row17503Orientation.signs 8 0xa92191802130321032a921a99276a285)) = box17503_10_gram865_run24 := by decide +kernel

private theorem box17503_10_gram865_run : box17503_10_gram863_right.bind (run row17503Orientation.signs 32 0xa92191802130321032a921a99276a28591a4a943905297a193814381725182a021a0918095a851a8519891a47183a943905287a175a184a192a1a381a0819180) = box17503_10_gram865_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa92191802130321032a921a99276a28591a4a943905297a193814381725182a021a0918095a851a8519891a47183a943905287a175a184a192a1a381a0819180 box17503_10_gram865_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa92191802130321032a921a99276a28591a4a943905297a193814381725182a021a0918095a851a8519891a47183a943 box17503_10_gram865_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa92191802130321032a921a99276a28591a4a943905297a193814381725182a0 box17503_10_gram865_run16_eq (box17503_10_gram865_run24_eq)))

def box17503_10_gram865 : Tree 11 := .close 32 0xa92191802130321032a921a99276a28591a4a943905297a193814381725182a021a0918095a851a8519891a47183a943905287a175a184a192a1a381a0819180
private theorem box17503_10_gram865_checked : box17503_10_gram865.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram863_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram865_run (by decide +kernel)

def box17503_10_gram863 : Tree 11 := .split 43 0x51989052918095a8a94390529381918095a8a943905292a1938121a09180a285905292a182a021a0a28582a095a850a8a943954354a193814381a0819081a251a941a03175a853a891a851a8718387a184a1a3818031 1 10 (142582292553344) box17503_10_gram864 box17503_10_gram865
private theorem box17503_10_gram863_checked : box17503_10_gram863.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram861_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram863_run box17503_10_gram863_left_eq box17503_10_gram863_right_eq box17503_10_gram864_checked box17503_10_gram865_checked

def box17503_10_gram861 : Tree 11 := .split 4 0x903191a891a451a4 1 8 (138186364133098) box17503_10_gram862 box17503_10_gram863
private theorem box17503_10_gram861_checked : box17503_10_gram861.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram857_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram861_run box17503_10_gram861_left_eq box17503_10_gram861_right_eq box17503_10_gram862_checked box17503_10_gram863_checked

def box17503_10_gram857 : Tree 11 := .split 2 0x90319381 1 10 (136319630653016) box17503_10_gram858 box17503_10_gram861
private theorem box17503_10_gram857_checked : box17503_10_gram857.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram847_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram857_run box17503_10_gram857_left_eq box17503_10_gram857_right_eq box17503_10_gram858_checked box17503_10_gram861_checked

def box17503_10_gram847 : Tree 11 := .split 0 0x0 8 10 (-111268983051704) box17503_10_gram848 box17503_10_gram857
private theorem box17503_10_gram847_checked : box17503_10_gram847.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram837_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram847_run box17503_10_gram847_left_eq box17503_10_gram847_right_eq box17503_10_gram848_checked box17503_10_gram857_checked

def box17503_10_gram837 : Tree 11 := .split 2 0x91a451a4 1 8 (126034387028458) box17503_10_gram838 box17503_10_gram847
theorem box17503_10_gram837_checked : box17503_10_gram837.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram817_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram837_run box17503_10_gram837_left_eq box17503_10_gram837_right_eq box17503_10_gram838_checked box17503_10_gram847_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

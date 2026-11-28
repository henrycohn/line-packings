module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram1526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1525_left.bind (run row17503Orientation.signs 7 0x84a0a0814031a083a38143818031))).map Grid.toRows)
private def box17503_11_gram1526_run0 : Option (Grid 11) := box17503_11_gram1526_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1526_run0_eq : (box17503_11_gram1525_left.bind (run row17503Orientation.signs 7 0x84a0a0814031a083a38143818031)) = box17503_11_gram1526_run0 := by decide +kernel

private theorem box17503_11_gram1526_run : box17503_11_gram1525_left.bind (run row17503Orientation.signs 7 0x84a0a0814031a083a38143818031) = box17503_11_gram1526_run0 :=
  box17503_11_gram1526_run0_eq

private def box17503_11_gram1526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1526_run0 0 0 1 10 (112041907122222) false).map Grid.toRows)
private def box17503_11_gram1526_left : Option (Grid 11) := box17503_11_gram1526_leftRows.map Grid.ofRows
private theorem box17503_11_gram1526_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1526_run0 0 0 1 10 (112041907122222) false = box17503_11_gram1526_left := by decide +kernel

private def box17503_11_gram1526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1526_run0 0 0 1 10 (112041907122222) true).map Grid.toRows)
private def box17503_11_gram1526_right : Option (Grid 11) := box17503_11_gram1526_rightRows.map Grid.ofRows
private theorem box17503_11_gram1526_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1526_run0 0 0 1 10 (112041907122222) true = box17503_11_gram1526_right := by decide +kernel

private def box17503_11_gram1527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1526_left.bind (run row17503Orientation.signs 8 0x918393819041918487a384a140a1a381a081a371))).map Grid.toRows)
private def box17503_11_gram1527_run0 : Option (Grid 11) := box17503_11_gram1527_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1527_run0_eq : (box17503_11_gram1526_left.bind (run row17503Orientation.signs 8 0x918393819041918487a384a140a1a381a081a371)) = box17503_11_gram1527_run0 := by decide +kernel

private def box17503_11_gram1527_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1527_run0.bind (run row17503Orientation.signs 2 0x91839381))).map Grid.toRows)
private def box17503_11_gram1527_run8 : Option (Grid 11) := box17503_11_gram1527_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1527_run8_eq : (box17503_11_gram1527_run0.bind (run row17503Orientation.signs 2 0x91839381)) = box17503_11_gram1527_run8 := by decide +kernel

private theorem box17503_11_gram1527_run : box17503_11_gram1526_left.bind (run row17503Orientation.signs 10 0x918393819041918487a384a140a1a381a081a371) = box17503_11_gram1527_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x918393819041918487a384a140a1a381a081a371 box17503_11_gram1527_run0_eq (box17503_11_gram1527_run8_eq)

private def box17503_11_gram1527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1527_run8 0 0 8 10 (-37184014893588) false).map Grid.toRows)
private def box17503_11_gram1527_left : Option (Grid 11) := box17503_11_gram1527_leftRows.map Grid.ofRows
private theorem box17503_11_gram1527_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1527_run8 0 0 8 10 (-37184014893588) false = box17503_11_gram1527_left := by decide +kernel

private def box17503_11_gram1527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1527_run8 0 0 8 10 (-37184014893588) true).map Grid.toRows)
private def box17503_11_gram1527_right : Option (Grid 11) := box17503_11_gram1527_rightRows.map Grid.ofRows
private theorem box17503_11_gram1527_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1527_run8 0 0 8 10 (-37184014893588) true = box17503_11_gram1527_right := by decide +kernel

private def box17503_11_gram1528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1527_left.bind (run row17503Orientation.signs 8 0x905295a192a1a9212130321021a99276a28572859184908484a082a0a97475a174a140a197817451a25175a854a871a851a850a8a08787a1))).map Grid.toRows)
private def box17503_11_gram1528_run0 : Option (Grid 11) := box17503_11_gram1528_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1528_run0_eq : (box17503_11_gram1527_left.bind (run row17503Orientation.signs 8 0x905295a192a1a9212130321021a99276a28572859184908484a082a0a97475a174a140a197817451a25175a854a871a851a850a8a08787a1)) = box17503_11_gram1528_run0 := by decide +kernel

private def box17503_11_gram1528_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1528_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a9212130321021a99276a28572859184908484a082a0a97475a174a140a197817451))).map Grid.toRows)
private def box17503_11_gram1528_run8 : Option (Grid 11) := box17503_11_gram1528_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1528_run8_eq : (box17503_11_gram1528_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a9212130321021a99276a28572859184908484a082a0a97475a174a140a197817451)) = box17503_11_gram1528_run8 := by decide +kernel

private def box17503_11_gram1528_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1528_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a9212130321021a99276a285728591849084))).map Grid.toRows)
private def box17503_11_gram1528_run16 : Option (Grid 11) := box17503_11_gram1528_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1528_run16_eq : (box17503_11_gram1528_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a9212130321021a99276a285728591849084)) = box17503_11_gram1528_run16 := by decide +kernel

private def box17503_11_gram1528_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1528_run16.bind (run row17503Orientation.signs 4 0x905295a192a1a921))).map Grid.toRows)
private def box17503_11_gram1528_run24 : Option (Grid 11) := box17503_11_gram1528_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1528_run24_eq : (box17503_11_gram1528_run16.bind (run row17503Orientation.signs 4 0x905295a192a1a921)) = box17503_11_gram1528_run24 := by decide +kernel

private theorem box17503_11_gram1528_run : box17503_11_gram1527_left.bind (run row17503Orientation.signs 28 0x905295a192a1a9212130321021a99276a28572859184908484a082a0a97475a174a140a197817451a25175a854a871a851a850a8a08787a1) = box17503_11_gram1528_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x905295a192a1a9212130321021a99276a28572859184908484a082a0a97475a174a140a197817451a25175a854a871a851a850a8a08787a1 box17503_11_gram1528_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x905295a192a1a9212130321021a99276a28572859184908484a082a0a97475a174a140a197817451 box17503_11_gram1528_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x905295a192a1a9212130321021a99276a285728591849084 box17503_11_gram1528_run16_eq (box17503_11_gram1528_run24_eq)))

def box17503_11_gram1528 : Tree 11 := .close 28 0x905295a192a1a9212130321021a99276a28572859184908484a082a0a97475a174a140a197817451a25175a854a871a851a850a8a08787a1
private theorem box17503_11_gram1528_checked : box17503_11_gram1528.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1527_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1528_run (by decide +kernel)

private def box17503_11_gram1529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1527_right.bind (run row17503Orientation.signs 8 0x5420421021a940989276a28572859184905292a19781a25184a082a042a021a0958092769084a974918375a174a154a140a197819381a251725175a874a871a851a850a8a087918487a184a1a081))).map Grid.toRows)
private def box17503_11_gram1529_run0 : Option (Grid 11) := box17503_11_gram1529_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1529_run0_eq : (box17503_11_gram1527_right.bind (run row17503Orientation.signs 8 0x5420421021a940989276a28572859184905292a19781a25184a082a042a021a0958092769084a974918375a174a154a140a197819381a251725175a874a871a851a850a8a087918487a184a1a081)) = box17503_11_gram1529_run0 := by decide +kernel

private def box17503_11_gram1529_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1529_run0.bind (run row17503Orientation.signs 8 0x5420421021a940989276a28572859184905292a19781a25184a082a042a021a0958092769084a974918375a174a154a140a197819381a251725175a874a8))).map Grid.toRows)
private def box17503_11_gram1529_run8 : Option (Grid 11) := box17503_11_gram1529_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1529_run8_eq : (box17503_11_gram1529_run0.bind (run row17503Orientation.signs 8 0x5420421021a940989276a28572859184905292a19781a25184a082a042a021a0958092769084a974918375a174a154a140a197819381a251725175a874a8)) = box17503_11_gram1529_run8 := by decide +kernel

private def box17503_11_gram1529_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1529_run8.bind (run row17503Orientation.signs 8 0x5420421021a940989276a28572859184905292a19781a25184a082a042a021a0958092769084a974918375a174a1))).map Grid.toRows)
private def box17503_11_gram1529_run16 : Option (Grid 11) := box17503_11_gram1529_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1529_run16_eq : (box17503_11_gram1529_run8.bind (run row17503Orientation.signs 8 0x5420421021a940989276a28572859184905292a19781a25184a082a042a021a0958092769084a974918375a174a1)) = box17503_11_gram1529_run16 := by decide +kernel

private def box17503_11_gram1529_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1529_run16.bind (run row17503Orientation.signs 8 0x5420421021a940989276a28572859184905292a19781a25184a082a042a0))).map Grid.toRows)
private def box17503_11_gram1529_run24 : Option (Grid 11) := box17503_11_gram1529_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1529_run24_eq : (box17503_11_gram1529_run16.bind (run row17503Orientation.signs 8 0x5420421021a940989276a28572859184905292a19781a25184a082a042a0)) = box17503_11_gram1529_run24 := by decide +kernel

private def box17503_11_gram1529_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1529_run24.bind (run row17503Orientation.signs 7 0x5420421021a940989276a2857285))).map Grid.toRows)
private def box17503_11_gram1529_run32 : Option (Grid 11) := box17503_11_gram1529_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1529_run32_eq : (box17503_11_gram1529_run24.bind (run row17503Orientation.signs 7 0x5420421021a940989276a2857285)) = box17503_11_gram1529_run32 := by decide +kernel

private theorem box17503_11_gram1529_run : box17503_11_gram1527_right.bind (run row17503Orientation.signs 39 0x5420421021a940989276a28572859184905292a19781a25184a082a042a021a0958092769084a974918375a174a154a140a197819381a251725175a874a871a851a850a8a087918487a184a1a081) = box17503_11_gram1529_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x5420421021a940989276a28572859184905292a19781a25184a082a042a021a0958092769084a974918375a174a154a140a197819381a251725175a874a871a851a850a8a087918487a184a1a081 box17503_11_gram1529_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x5420421021a940989276a28572859184905292a19781a25184a082a042a021a0958092769084a974918375a174a154a140a197819381a251725175a874a8 box17503_11_gram1529_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x5420421021a940989276a28572859184905292a19781a25184a082a042a021a0958092769084a974918375a174a1 box17503_11_gram1529_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x5420421021a940989276a28572859184905292a19781a25184a082a042a0 box17503_11_gram1529_run24_eq (box17503_11_gram1529_run32_eq))))

def box17503_11_gram1529 : Tree 11 := .close 39 0x5420421021a940989276a28572859184905292a19781a25184a082a042a021a0958092769084a974918375a174a154a140a197819381a251725175a874a871a851a850a8a087918487a184a1a081
private theorem box17503_11_gram1529_checked : box17503_11_gram1529.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1527_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1529_run (by decide +kernel)

def box17503_11_gram1527 : Tree 11 := .split 10 0x918393819041918487a384a140a1a381a081a371 8 10 (-37184014893588) box17503_11_gram1528 box17503_11_gram1529
private theorem box17503_11_gram1527_checked : box17503_11_gram1527.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1526_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1527_run box17503_11_gram1527_left_eq box17503_11_gram1527_right_eq box17503_11_gram1528_checked box17503_11_gram1529_checked

private def box17503_11_gram1530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1526_right.bind (run row17503Orientation.signs 7 0x91839381904151a4918484a140a1))).map Grid.toRows)
private def box17503_11_gram1530_run0 : Option (Grid 11) := box17503_11_gram1530_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1530_run0_eq : (box17503_11_gram1526_right.bind (run row17503Orientation.signs 7 0x91839381904151a4918484a140a1)) = box17503_11_gram1530_run0 := by decide +kernel

private theorem box17503_11_gram1530_run : box17503_11_gram1526_right.bind (run row17503Orientation.signs 7 0x91839381904151a4918484a140a1) = box17503_11_gram1530_run0 :=
  box17503_11_gram1530_run0_eq

private def box17503_11_gram1530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1530_run0 0 0 8 10 (-37184014893588) false).map Grid.toRows)
private def box17503_11_gram1530_left : Option (Grid 11) := box17503_11_gram1530_leftRows.map Grid.ofRows
private theorem box17503_11_gram1530_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1530_run0 0 0 8 10 (-37184014893588) false = box17503_11_gram1530_left := by decide +kernel

private def box17503_11_gram1530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1530_run0 0 0 8 10 (-37184014893588) true).map Grid.toRows)
private def box17503_11_gram1530_right : Option (Grid 11) := box17503_11_gram1530_rightRows.map Grid.ofRows
private theorem box17503_11_gram1530_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1530_run0 0 0 8 10 (-37184014893588) true = box17503_11_gram1530_right := by decide +kernel

private def box17503_11_gram1531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1530_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a08787a175a870a887a575a1a25151a8))).map Grid.toRows)
private def box17503_11_gram1531_run0 : Option (Grid 11) := box17503_11_gram1531_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1531_run0_eq : (box17503_11_gram1530_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a08787a175a870a887a575a1a25151a8)) = box17503_11_gram1531_run0 := by decide +kernel

private def box17503_11_gram1531_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1531_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_11_gram1531_run8 : Option (Grid 11) := box17503_11_gram1531_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1531_run8_eq : (box17503_11_gram1531_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_11_gram1531_run8 := by decide +kernel

private def box17503_11_gram1531_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1531_run8.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_11_gram1531_run16 : Option (Grid 11) := box17503_11_gram1531_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1531_run16_eq : (box17503_11_gram1531_run8.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_11_gram1531_run16 := by decide +kernel

private theorem box17503_11_gram1531_run : box17503_11_gram1530_left.bind (run row17503Orientation.signs 22 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a08787a175a870a887a575a1a25151a8) = box17503_11_gram1531_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a08787a175a870a887a575a1a25151a8 box17503_11_gram1531_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0 box17503_11_gram1531_run8_eq (box17503_11_gram1531_run16_eq))

private def box17503_11_gram1531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1531_run16 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1531_left : Option (Grid 11) := box17503_11_gram1531_leftRows.map Grid.ofRows
private theorem box17503_11_gram1531_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1531_run16 0 0 1 8 (163049309957412) false = box17503_11_gram1531_left := by decide +kernel

private def box17503_11_gram1531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1531_run16 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1531_right : Option (Grid 11) := box17503_11_gram1531_rightRows.map Grid.ofRows
private theorem box17503_11_gram1531_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1531_run16 0 0 1 8 (163049309957412) true = box17503_11_gram1531_right := by decide +kernel

private def box17503_11_gram1532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1531_left.bind (run row17503Orientation.signs 8 0x509450929582905295a154a192a1a981a92182a021a0958051a850a8a0879276a285728591849084918387a184a197819381a0814081803182a0))).map Grid.toRows)
private def box17503_11_gram1532_run0 : Option (Grid 11) := box17503_11_gram1532_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1532_run0_eq : (box17503_11_gram1531_left.bind (run row17503Orientation.signs 8 0x509450929582905295a154a192a1a981a92182a021a0958051a850a8a0879276a285728591849084918387a184a197819381a0814081803182a0)) = box17503_11_gram1532_run0 := by decide +kernel

private def box17503_11_gram1532_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1532_run0.bind (run row17503Orientation.signs 8 0x509450929582905295a154a192a1a981a92182a021a0958051a850a8a0879276a2857285918490849183))).map Grid.toRows)
private def box17503_11_gram1532_run8 : Option (Grid 11) := box17503_11_gram1532_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1532_run8_eq : (box17503_11_gram1532_run0.bind (run row17503Orientation.signs 8 0x509450929582905295a154a192a1a981a92182a021a0958051a850a8a0879276a2857285918490849183)) = box17503_11_gram1532_run8 := by decide +kernel

private def box17503_11_gram1532_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1532_run8.bind (run row17503Orientation.signs 8 0x509450929582905295a154a192a1a981a92182a021a0958051a8))).map Grid.toRows)
private def box17503_11_gram1532_run16 : Option (Grid 11) := box17503_11_gram1532_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1532_run16_eq : (box17503_11_gram1532_run8.bind (run row17503Orientation.signs 8 0x509450929582905295a154a192a1a981a92182a021a0958051a8)) = box17503_11_gram1532_run16 := by decide +kernel

private def box17503_11_gram1532_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1532_run16.bind (run row17503Orientation.signs 5 0x509450929582905295a1))).map Grid.toRows)
private def box17503_11_gram1532_run24 : Option (Grid 11) := box17503_11_gram1532_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1532_run24_eq : (box17503_11_gram1532_run16.bind (run row17503Orientation.signs 5 0x509450929582905295a1)) = box17503_11_gram1532_run24 := by decide +kernel

private theorem box17503_11_gram1532_run : box17503_11_gram1531_left.bind (run row17503Orientation.signs 29 0x509450929582905295a154a192a1a981a92182a021a0958051a850a8a0879276a285728591849084918387a184a197819381a0814081803182a0) = box17503_11_gram1532_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x509450929582905295a154a192a1a981a92182a021a0958051a850a8a0879276a285728591849084918387a184a197819381a0814081803182a0 box17503_11_gram1532_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x509450929582905295a154a192a1a981a92182a021a0958051a850a8a0879276a2857285918490849183 box17503_11_gram1532_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x509450929582905295a154a192a1a981a92182a021a0958051a8 box17503_11_gram1532_run16_eq (box17503_11_gram1532_run24_eq)))

def box17503_11_gram1532 : Tree 11 := .close 29 0x509450929582905295a154a192a1a981a92182a021a0958051a850a8a0879276a285728591849084918387a184a197819381a0814081803182a0
private theorem box17503_11_gram1532_checked : box17503_11_gram1532.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1531_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1532_run (by decide +kernel)

private def box17503_11_gram1533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1531_right.bind (run row17503Orientation.signs 8 0x9142913242a19381a2714251923121a9429832a721a772969276a285928532859183954354a19781938143817251a94182a021a053a851a8a087a2859184918384a1a3819381a081803182a0))).map Grid.toRows)
private def box17503_11_gram1533_run0 : Option (Grid 11) := box17503_11_gram1533_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1533_run0_eq : (box17503_11_gram1531_right.bind (run row17503Orientation.signs 8 0x9142913242a19381a2714251923121a9429832a721a772969276a285928532859183954354a19781938143817251a94182a021a053a851a8a087a2859184918384a1a3819381a081803182a0)) = box17503_11_gram1533_run0 := by decide +kernel

private def box17503_11_gram1533_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1533_run0.bind (run row17503Orientation.signs 8 0x9142913242a19381a2714251923121a9429832a721a772969276a285928532859183954354a19781938143817251a94182a021a053a851a8a087a285))).map Grid.toRows)
private def box17503_11_gram1533_run8 : Option (Grid 11) := box17503_11_gram1533_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1533_run8_eq : (box17503_11_gram1533_run0.bind (run row17503Orientation.signs 8 0x9142913242a19381a2714251923121a9429832a721a772969276a285928532859183954354a19781938143817251a94182a021a053a851a8a087a285)) = box17503_11_gram1533_run8 := by decide +kernel

private def box17503_11_gram1533_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1533_run8.bind (run row17503Orientation.signs 8 0x9142913242a19381a2714251923121a9429832a721a772969276a285928532859183954354a1978193814381))).map Grid.toRows)
private def box17503_11_gram1533_run16 : Option (Grid 11) := box17503_11_gram1533_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1533_run16_eq : (box17503_11_gram1533_run8.bind (run row17503Orientation.signs 8 0x9142913242a19381a2714251923121a9429832a721a772969276a285928532859183954354a1978193814381)) = box17503_11_gram1533_run16 := by decide +kernel

private def box17503_11_gram1533_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1533_run16.bind (run row17503Orientation.signs 8 0x9142913242a19381a2714251923121a9429832a721a772969276a285))).map Grid.toRows)
private def box17503_11_gram1533_run24 : Option (Grid 11) := box17503_11_gram1533_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1533_run24_eq : (box17503_11_gram1533_run16.bind (run row17503Orientation.signs 8 0x9142913242a19381a2714251923121a9429832a721a772969276a285)) = box17503_11_gram1533_run24 := by decide +kernel

private def box17503_11_gram1533_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1533_run24.bind (run row17503Orientation.signs 6 0x9142913242a19381a2714251))).map Grid.toRows)
private def box17503_11_gram1533_run32 : Option (Grid 11) := box17503_11_gram1533_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1533_run32_eq : (box17503_11_gram1533_run24.bind (run row17503Orientation.signs 6 0x9142913242a19381a2714251)) = box17503_11_gram1533_run32 := by decide +kernel

private theorem box17503_11_gram1533_run : box17503_11_gram1531_right.bind (run row17503Orientation.signs 38 0x9142913242a19381a2714251923121a9429832a721a772969276a285928532859183954354a19781938143817251a94182a021a053a851a8a087a2859184918384a1a3819381a081803182a0) = box17503_11_gram1533_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x9142913242a19381a2714251923121a9429832a721a772969276a285928532859183954354a19781938143817251a94182a021a053a851a8a087a2859184918384a1a3819381a081803182a0 box17503_11_gram1533_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x9142913242a19381a2714251923121a9429832a721a772969276a285928532859183954354a19781938143817251a94182a021a053a851a8a087a285 box17503_11_gram1533_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x9142913242a19381a2714251923121a9429832a721a772969276a285928532859183954354a1978193814381 box17503_11_gram1533_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x9142913242a19381a2714251923121a9429832a721a772969276a285 box17503_11_gram1533_run24_eq (box17503_11_gram1533_run32_eq))))

def box17503_11_gram1533 : Tree 11 := .close 38 0x9142913242a19381a2714251923121a9429832a721a772969276a285928532859183954354a19781938143817251a94182a021a053a851a8a087a2859184918384a1a3819381a081803182a0
private theorem box17503_11_gram1533_checked : box17503_11_gram1533.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1531_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1533_run (by decide +kernel)

def box17503_11_gram1531 : Tree 11 := .split 22 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a08787a175a870a887a575a1a25151a8 1 8 (163049309957412) box17503_11_gram1532 box17503_11_gram1533
private theorem box17503_11_gram1531_checked : box17503_11_gram1531.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1530_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1531_run box17503_11_gram1531_left_eq box17503_11_gram1531_right_eq box17503_11_gram1532_checked box17503_11_gram1533_checked

private def box17503_11_gram1534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1530_right.bind (run row17503Orientation.signs 8 0x42989276a2857285328592a182a021a0a28582a0a28582a0a28582a0a28582a0a285a94182a042a0a28591839781938182a0a087a28582a075a871a870a8a087918387a175a19381a25153a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_11_gram1534_run0 : Option (Grid 11) := box17503_11_gram1534_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1534_run0_eq : (box17503_11_gram1530_right.bind (run row17503Orientation.signs 8 0x42989276a2857285328592a182a021a0a28582a0a28582a0a28582a0a28582a0a285a94182a042a0a28591839781938182a0a087a28582a075a871a870a8a087918387a175a19381a25153a851a8918487a384a1a381a081)) = box17503_11_gram1534_run0 := by decide +kernel

private def box17503_11_gram1534_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1534_run0.bind (run row17503Orientation.signs 8 0x42989276a2857285328592a182a021a0a28582a0a28582a0a28582a0a28582a0a285a94182a042a0a28591839781938182a0a087a28582a075a871a870a8a087918387a175a19381))).map Grid.toRows)
private def box17503_11_gram1534_run8 : Option (Grid 11) := box17503_11_gram1534_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1534_run8_eq : (box17503_11_gram1534_run0.bind (run row17503Orientation.signs 8 0x42989276a2857285328592a182a021a0a28582a0a28582a0a28582a0a28582a0a285a94182a042a0a28591839781938182a0a087a28582a075a871a870a8a087918387a175a19381)) = box17503_11_gram1534_run8 := by decide +kernel

private def box17503_11_gram1534_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1534_run8.bind (run row17503Orientation.signs 8 0x42989276a2857285328592a182a021a0a28582a0a28582a0a28582a0a28582a0a285a94182a042a0a28591839781938182a0a087a28582a0))).map Grid.toRows)
private def box17503_11_gram1534_run16 : Option (Grid 11) := box17503_11_gram1534_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1534_run16_eq : (box17503_11_gram1534_run8.bind (run row17503Orientation.signs 8 0x42989276a2857285328592a182a021a0a28582a0a28582a0a28582a0a28582a0a285a94182a042a0a28591839781938182a0a087a28582a0)) = box17503_11_gram1534_run16 := by decide +kernel

private def box17503_11_gram1534_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1534_run16.bind (run row17503Orientation.signs 8 0x42989276a2857285328592a182a021a0a28582a0a28582a0a28582a0a28582a0a285a94182a042a0))).map Grid.toRows)
private def box17503_11_gram1534_run24 : Option (Grid 11) := box17503_11_gram1534_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1534_run24_eq : (box17503_11_gram1534_run16.bind (run row17503Orientation.signs 8 0x42989276a2857285328592a182a021a0a28582a0a28582a0a28582a0a28582a0a285a94182a042a0)) = box17503_11_gram1534_run24 := by decide +kernel

private def box17503_11_gram1534_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1534_run24.bind (run row17503Orientation.signs 8 0x42989276a2857285328592a182a021a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_11_gram1534_run32 : Option (Grid 11) := box17503_11_gram1534_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1534_run32_eq : (box17503_11_gram1534_run24.bind (run row17503Orientation.signs 8 0x42989276a2857285328592a182a021a0a28582a0a28582a0)) = box17503_11_gram1534_run32 := by decide +kernel

private def box17503_11_gram1534_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1534_run32.bind (run row17503Orientation.signs 4 0x42989276a2857285))).map Grid.toRows)
private def box17503_11_gram1534_run40 : Option (Grid 11) := box17503_11_gram1534_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1534_run40_eq : (box17503_11_gram1534_run32.bind (run row17503Orientation.signs 4 0x42989276a2857285)) = box17503_11_gram1534_run40 := by decide +kernel

private theorem box17503_11_gram1534_run : box17503_11_gram1530_right.bind (run row17503Orientation.signs 44 0x42989276a2857285328592a182a021a0a28582a0a28582a0a28582a0a28582a0a285a94182a042a0a28591839781938182a0a087a28582a075a871a870a8a087918387a175a19381a25153a851a8918487a384a1a381a081) = box17503_11_gram1534_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x42989276a2857285328592a182a021a0a28582a0a28582a0a28582a0a28582a0a285a94182a042a0a28591839781938182a0a087a28582a075a871a870a8a087918387a175a19381a25153a851a8918487a384a1a381a081 box17503_11_gram1534_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x42989276a2857285328592a182a021a0a28582a0a28582a0a28582a0a28582a0a285a94182a042a0a28591839781938182a0a087a28582a075a871a870a8a087918387a175a19381 box17503_11_gram1534_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x42989276a2857285328592a182a021a0a28582a0a28582a0a28582a0a28582a0a285a94182a042a0a28591839781938182a0a087a28582a0 box17503_11_gram1534_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x42989276a2857285328592a182a021a0a28582a0a28582a0a28582a0a28582a0a285a94182a042a0 box17503_11_gram1534_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x42989276a2857285328592a182a021a0a28582a0a28582a0 box17503_11_gram1534_run32_eq (box17503_11_gram1534_run40_eq)))))

private def box17503_11_gram1534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1534_run40 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1534_left : Option (Grid 11) := box17503_11_gram1534_leftRows.map Grid.ofRows
private theorem box17503_11_gram1534_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1534_run40 0 0 1 8 (163049309957412) false = box17503_11_gram1534_left := by decide +kernel

private def box17503_11_gram1534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1534_run40 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1534_right : Option (Grid 11) := box17503_11_gram1534_rightRows.map Grid.ofRows
private theorem box17503_11_gram1534_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1534_run40 0 0 1 8 (163049309957412) true = box17503_11_gram1534_right := by decide +kernel

private def box17503_11_gram1535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1534_left.bind (run row17503Orientation.signs 8 0x9231932121a03240a08742969276918487a184a142a140a1978193814381a0818031))).map Grid.toRows)
private def box17503_11_gram1535_run0 : Option (Grid 11) := box17503_11_gram1535_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1535_run0_eq : (box17503_11_gram1534_left.bind (run row17503Orientation.signs 8 0x9231932121a03240a08742969276918487a184a142a140a1978193814381a0818031)) = box17503_11_gram1535_run0 := by decide +kernel

private def box17503_11_gram1535_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1535_run0.bind (run row17503Orientation.signs 8 0x9231932121a03240a08742969276918487a1))).map Grid.toRows)
private def box17503_11_gram1535_run8 : Option (Grid 11) := box17503_11_gram1535_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1535_run8_eq : (box17503_11_gram1535_run0.bind (run row17503Orientation.signs 8 0x9231932121a03240a08742969276918487a1)) = box17503_11_gram1535_run8 := by decide +kernel

private def box17503_11_gram1535_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1535_run8.bind (run row17503Orientation.signs 1 0x9231))).map Grid.toRows)
private def box17503_11_gram1535_run16 : Option (Grid 11) := box17503_11_gram1535_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1535_run16_eq : (box17503_11_gram1535_run8.bind (run row17503Orientation.signs 1 0x9231)) = box17503_11_gram1535_run16 := by decide +kernel

private theorem box17503_11_gram1535_run : box17503_11_gram1534_left.bind (run row17503Orientation.signs 17 0x9231932121a03240a08742969276918487a184a142a140a1978193814381a0818031) = box17503_11_gram1535_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x9231932121a03240a08742969276918487a184a142a140a1978193814381a0818031 box17503_11_gram1535_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x9231932121a03240a08742969276918487a1 box17503_11_gram1535_run8_eq (box17503_11_gram1535_run16_eq))

def box17503_11_gram1535 : Tree 11 := .close 17 0x9231932121a03240a08742969276918487a184a142a140a1978193814381a0818031
private theorem box17503_11_gram1535_checked : box17503_11_gram1535.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1534_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1535_run (by decide +kernel)

private def box17503_11_gram1536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1534_right.bind (run row17503Orientation.signs 8 0x93429381438184a042a032404298a0879276a285728591849183924384a192a142a140a1a981978193814381a081803182a021a0))).map Grid.toRows)
private def box17503_11_gram1536_run0 : Option (Grid 11) := box17503_11_gram1536_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1536_run0_eq : (box17503_11_gram1534_right.bind (run row17503Orientation.signs 8 0x93429381438184a042a032404298a0879276a285728591849183924384a192a142a140a1a981978193814381a081803182a021a0)) = box17503_11_gram1536_run0 := by decide +kernel

private def box17503_11_gram1536_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1536_run0.bind (run row17503Orientation.signs 8 0x93429381438184a042a032404298a0879276a285728591849183924384a192a142a140a1))).map Grid.toRows)
private def box17503_11_gram1536_run8 : Option (Grid 11) := box17503_11_gram1536_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1536_run8_eq : (box17503_11_gram1536_run0.bind (run row17503Orientation.signs 8 0x93429381438184a042a032404298a0879276a285728591849183924384a192a142a140a1)) = box17503_11_gram1536_run8 := by decide +kernel

private def box17503_11_gram1536_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1536_run8.bind (run row17503Orientation.signs 8 0x93429381438184a042a032404298a0879276a285))).map Grid.toRows)
private def box17503_11_gram1536_run16 : Option (Grid 11) := box17503_11_gram1536_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1536_run16_eq : (box17503_11_gram1536_run8.bind (run row17503Orientation.signs 8 0x93429381438184a042a032404298a0879276a285)) = box17503_11_gram1536_run16 := by decide +kernel

private def box17503_11_gram1536_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1536_run16.bind (run row17503Orientation.signs 2 0x93429381))).map Grid.toRows)
private def box17503_11_gram1536_run24 : Option (Grid 11) := box17503_11_gram1536_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1536_run24_eq : (box17503_11_gram1536_run16.bind (run row17503Orientation.signs 2 0x93429381)) = box17503_11_gram1536_run24 := by decide +kernel

private theorem box17503_11_gram1536_run : box17503_11_gram1534_right.bind (run row17503Orientation.signs 26 0x93429381438184a042a032404298a0879276a285728591849183924384a192a142a140a1a981978193814381a081803182a021a0) = box17503_11_gram1536_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x93429381438184a042a032404298a0879276a285728591849183924384a192a142a140a1a981978193814381a081803182a021a0 box17503_11_gram1536_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x93429381438184a042a032404298a0879276a285728591849183924384a192a142a140a1 box17503_11_gram1536_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x93429381438184a042a032404298a0879276a285 box17503_11_gram1536_run16_eq (box17503_11_gram1536_run24_eq)))

def box17503_11_gram1536 : Tree 11 := .close 26 0x93429381438184a042a032404298a0879276a285728591849183924384a192a142a140a1a981978193814381a081803182a021a0
private theorem box17503_11_gram1536_checked : box17503_11_gram1536.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1534_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1536_run (by decide +kernel)

def box17503_11_gram1534 : Tree 11 := .split 44 0x42989276a2857285328592a182a021a0a28582a0a28582a0a28582a0a28582a0a285a94182a042a0a28591839781938182a0a087a28582a075a871a870a8a087918387a175a19381a25153a851a8918487a384a1a381a081 1 8 (163049309957412) box17503_11_gram1535 box17503_11_gram1536
private theorem box17503_11_gram1534_checked : box17503_11_gram1534.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1530_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1534_run box17503_11_gram1534_left_eq box17503_11_gram1534_right_eq box17503_11_gram1535_checked box17503_11_gram1536_checked

def box17503_11_gram1530 : Tree 11 := .split 7 0x91839381904151a4918484a140a1 8 10 (-37184014893588) box17503_11_gram1531 box17503_11_gram1534
private theorem box17503_11_gram1530_checked : box17503_11_gram1530.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1526_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1530_run box17503_11_gram1530_left_eq box17503_11_gram1530_right_eq box17503_11_gram1531_checked box17503_11_gram1534_checked

def box17503_11_gram1526 : Tree 11 := .split 7 0x84a0a0814031a083a38143818031 1 10 (112041907122222) box17503_11_gram1527 box17503_11_gram1530
theorem box17503_11_gram1526_checked : box17503_11_gram1526.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1525_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1526_run box17503_11_gram1526_left_eq box17503_11_gram1526_right_eq box17503_11_gram1527_checked box17503_11_gram1530_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box05.Bounds

/-! # Gram checks for row 36653 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_5_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram128_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_5_gram129_run0 : Option (Grid 11) := box36653_5_gram129_run0Rows.map Grid.ofRows
private theorem box36653_5_gram129_run0_eq : (box36653_5_gram128_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_5_gram129_run0 := by decide +kernel

private theorem box36653_5_gram129_run : box36653_5_gram128_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_5_gram129_run0 :=
  box36653_5_gram129_run0_eq

private def box36653_5_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram129_run0 0 0 0 8 (43582074770383) false).map Grid.toRows)
private def box36653_5_gram129_left : Option (Grid 11) := box36653_5_gram129_leftRows.map Grid.ofRows
private theorem box36653_5_gram129_left_eq : splitChild? row36653Orientation.signs box36653_5_gram129_run0 0 0 0 8 (43582074770383) false = box36653_5_gram129_left := by decide +kernel

private def box36653_5_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram129_run0 0 0 0 8 (43582074770383) true).map Grid.toRows)
private def box36653_5_gram129_right : Option (Grid 11) := box36653_5_gram129_rightRows.map Grid.ofRows
private theorem box36653_5_gram129_right_eq : splitChild? row36653Orientation.signs box36653_5_gram129_run0 0 0 0 8 (43582074770383) true = box36653_5_gram129_right := by decide +kernel

private def box36653_5_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram129_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_5_gram130_run0 : Option (Grid 11) := box36653_5_gram130_run0Rows.map Grid.ofRows
private theorem box36653_5_gram130_run0_eq : (box36653_5_gram129_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_5_gram130_run0 := by decide +kernel

private theorem box36653_5_gram130_run : box36653_5_gram129_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_5_gram130_run0 :=
  box36653_5_gram130_run0_eq

private def box36653_5_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram130_run0 0 0 5 8 (-145725307807677) false).map Grid.toRows)
private def box36653_5_gram130_left : Option (Grid 11) := box36653_5_gram130_leftRows.map Grid.ofRows
private theorem box36653_5_gram130_left_eq : splitChild? row36653Orientation.signs box36653_5_gram130_run0 0 0 5 8 (-145725307807677) false = box36653_5_gram130_left := by decide +kernel

private def box36653_5_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram130_run0 0 0 5 8 (-145725307807677) true).map Grid.toRows)
private def box36653_5_gram130_right : Option (Grid 11) := box36653_5_gram130_rightRows.map Grid.ofRows
private theorem box36653_5_gram130_right_eq : splitChild? row36653Orientation.signs box36653_5_gram130_run0 0 0 5 8 (-145725307807677) true = box36653_5_gram130_right := by decide +kernel

private def box36653_5_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram130_left.bind (run row36653Orientation.signs 8 0x5042405154a042a050a842a680a5a254a051a12042a6a254a154a063541042a6a3864286408664a0a680a052a28560524251821065a854a881a5))).map Grid.toRows)
private def box36653_5_gram131_run0 : Option (Grid 11) := box36653_5_gram131_run0Rows.map Grid.ofRows
private theorem box36653_5_gram131_run0_eq : (box36653_5_gram130_left.bind (run row36653Orientation.signs 8 0x5042405154a042a050a842a680a5a254a051a12042a6a254a154a063541042a6a3864286408664a0a680a052a28560524251821065a854a881a5)) = box36653_5_gram131_run0 := by decide +kernel

private def box36653_5_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram131_run0.bind (run row36653Orientation.signs 8 0x5042405154a042a050a842a680a5a254a051a12042a6a254a154a063541042a6a3864286408664a0a680))).map Grid.toRows)
private def box36653_5_gram131_run8 : Option (Grid 11) := box36653_5_gram131_run8Rows.map Grid.ofRows
private theorem box36653_5_gram131_run8_eq : (box36653_5_gram131_run0.bind (run row36653Orientation.signs 8 0x5042405154a042a050a842a680a5a254a051a12042a6a254a154a063541042a6a3864286408664a0a680)) = box36653_5_gram131_run8 := by decide +kernel

private def box36653_5_gram131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram131_run8.bind (run row36653Orientation.signs 8 0x5042405154a042a050a842a680a5a254a051a12042a6a254a154))).map Grid.toRows)
private def box36653_5_gram131_run16 : Option (Grid 11) := box36653_5_gram131_run16Rows.map Grid.ofRows
private theorem box36653_5_gram131_run16_eq : (box36653_5_gram131_run8.bind (run row36653Orientation.signs 8 0x5042405154a042a050a842a680a5a254a051a12042a6a254a154)) = box36653_5_gram131_run16 := by decide +kernel

private def box36653_5_gram131_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram131_run16.bind (run row36653Orientation.signs 5 0x5042405154a042a050a8))).map Grid.toRows)
private def box36653_5_gram131_run24 : Option (Grid 11) := box36653_5_gram131_run24Rows.map Grid.ofRows
private theorem box36653_5_gram131_run24_eq : (box36653_5_gram131_run16.bind (run row36653Orientation.signs 5 0x5042405154a042a050a8)) = box36653_5_gram131_run24 := by decide +kernel

private theorem box36653_5_gram131_run : box36653_5_gram130_left.bind (run row36653Orientation.signs 29 0x5042405154a042a050a842a680a5a254a051a12042a6a254a154a063541042a6a3864286408664a0a680a052a28560524251821065a854a881a5) = box36653_5_gram131_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x5042405154a042a050a842a680a5a254a051a12042a6a254a154a063541042a6a3864286408664a0a680a052a28560524251821065a854a881a5 box36653_5_gram131_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x5042405154a042a050a842a680a5a254a051a12042a6a254a154a063541042a6a3864286408664a0a680 box36653_5_gram131_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x5042405154a042a050a842a680a5a254a051a12042a6a254a154 box36653_5_gram131_run16_eq (box36653_5_gram131_run24_eq)))

def box36653_5_gram131 : Tree 11 := .close 29 0x5042405154a042a050a842a680a5a254a051a12042a6a254a154a063541042a6a3864286408664a0a680a052a28560524251821065a854a881a5
private theorem box36653_5_gram131_checked : box36653_5_gram131.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram130_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram131_run (by decide +kernel)

private def box36653_5_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram130_right.bind (run row36653Orientation.signs 2 0xa052a285))).map Grid.toRows)
private def box36653_5_gram132_run0 : Option (Grid 11) := box36653_5_gram132_run0Rows.map Grid.ofRows
private theorem box36653_5_gram132_run0_eq : (box36653_5_gram130_right.bind (run row36653Orientation.signs 2 0xa052a285)) = box36653_5_gram132_run0 := by decide +kernel

private theorem box36653_5_gram132_run : box36653_5_gram130_right.bind (run row36653Orientation.signs 2 0xa052a285) = box36653_5_gram132_run0 :=
  box36653_5_gram132_run0_eq

private def box36653_5_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram132_run0 0 0 0 5 (120189499548353) false).map Grid.toRows)
private def box36653_5_gram132_left : Option (Grid 11) := box36653_5_gram132_leftRows.map Grid.ofRows
private theorem box36653_5_gram132_left_eq : splitChild? row36653Orientation.signs box36653_5_gram132_run0 0 0 0 5 (120189499548353) false = box36653_5_gram132_left := by decide +kernel

private def box36653_5_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram132_run0 0 0 0 5 (120189499548353) true).map Grid.toRows)
private def box36653_5_gram132_right : Option (Grid 11) := box36653_5_gram132_rightRows.map Grid.ofRows
private theorem box36653_5_gram132_right_eq : splitChild? row36653Orientation.signs box36653_5_gram132_run0 0 0 0 5 (120189499548353) true = box36653_5_gram132_right := by decide +kernel

private def box36653_5_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram132_left.bind (run row36653Orientation.signs 8 0xa685658260328250532082103210a052318081502150))).map Grid.toRows)
private def box36653_5_gram133_run0 : Option (Grid 11) := box36653_5_gram133_run0Rows.map Grid.ofRows
private theorem box36653_5_gram133_run0_eq : (box36653_5_gram132_left.bind (run row36653Orientation.signs 8 0xa685658260328250532082103210a052318081502150)) = box36653_5_gram133_run0 := by decide +kernel

private def box36653_5_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram133_run0.bind (run row36653Orientation.signs 3 0xa68565826032))).map Grid.toRows)
private def box36653_5_gram133_run8 : Option (Grid 11) := box36653_5_gram133_run8Rows.map Grid.ofRows
private theorem box36653_5_gram133_run8_eq : (box36653_5_gram133_run0.bind (run row36653Orientation.signs 3 0xa68565826032)) = box36653_5_gram133_run8 := by decide +kernel

private theorem box36653_5_gram133_run : box36653_5_gram132_left.bind (run row36653Orientation.signs 11 0xa685658260328250532082103210a052318081502150) = box36653_5_gram133_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa685658260328250532082103210a052318081502150 box36653_5_gram133_run0_eq (box36653_5_gram133_run8_eq)

private def box36653_5_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram133_run8 0 0 0 8 (18046266511059) false).map Grid.toRows)
private def box36653_5_gram133_left : Option (Grid 11) := box36653_5_gram133_leftRows.map Grid.ofRows
private theorem box36653_5_gram133_left_eq : splitChild? row36653Orientation.signs box36653_5_gram133_run8 0 0 0 8 (18046266511059) false = box36653_5_gram133_left := by decide +kernel

private def box36653_5_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram133_run8 0 0 0 8 (18046266511059) true).map Grid.toRows)
private def box36653_5_gram133_right : Option (Grid 11) := box36653_5_gram133_rightRows.map Grid.ofRows
private theorem box36653_5_gram133_right_eq : splitChild? row36653Orientation.signs box36653_5_gram133_run8 0 0 0 8 (18046266511059) true = box36653_5_gram133_right := by decide +kernel

private def box36653_5_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram133_left.bind (run row36653Orientation.signs 8 0x504154a6408664a560536532603254a1a680a180321053a8a085a365a0836083a6806580538031808150))).map Grid.toRows)
private def box36653_5_gram134_run0 : Option (Grid 11) := box36653_5_gram134_run0Rows.map Grid.ofRows
private theorem box36653_5_gram134_run0_eq : (box36653_5_gram133_left.bind (run row36653Orientation.signs 8 0x504154a6408664a560536532603254a1a680a180321053a8a085a365a0836083a6806580538031808150)) = box36653_5_gram134_run0 := by decide +kernel

private def box36653_5_gram134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram134_run0.bind (run row36653Orientation.signs 8 0x504154a6408664a560536532603254a1a680a180321053a8a085))).map Grid.toRows)
private def box36653_5_gram134_run8 : Option (Grid 11) := box36653_5_gram134_run8Rows.map Grid.ofRows
private theorem box36653_5_gram134_run8_eq : (box36653_5_gram134_run0.bind (run row36653Orientation.signs 8 0x504154a6408664a560536532603254a1a680a180321053a8a085)) = box36653_5_gram134_run8 := by decide +kernel

private def box36653_5_gram134_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram134_run8.bind (run row36653Orientation.signs 5 0x504154a6408664a56053))).map Grid.toRows)
private def box36653_5_gram134_run16 : Option (Grid 11) := box36653_5_gram134_run16Rows.map Grid.ofRows
private theorem box36653_5_gram134_run16_eq : (box36653_5_gram134_run8.bind (run row36653Orientation.signs 5 0x504154a6408664a56053)) = box36653_5_gram134_run16 := by decide +kernel

private theorem box36653_5_gram134_run : box36653_5_gram133_left.bind (run row36653Orientation.signs 21 0x504154a6408664a560536532603254a1a680a180321053a8a085a365a0836083a6806580538031808150) = box36653_5_gram134_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x504154a6408664a560536532603254a1a680a180321053a8a085a365a0836083a6806580538031808150 box36653_5_gram134_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x504154a6408664a560536532603254a1a680a180321053a8a085 box36653_5_gram134_run8_eq (box36653_5_gram134_run16_eq))

def box36653_5_gram134 : Tree 11 := .close 21 0x504154a6408664a560536532603254a1a680a180321053a8a085a365a0836083a6806580538031808150
private theorem box36653_5_gram134_checked : box36653_5_gram134.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram133_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram134_run (by decide +kernel)

private def box36653_5_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram133_right.bind (run row36653Orientation.signs 8 0xa085a08385a0a380a085a052a286a0838250))).map Grid.toRows)
private def box36653_5_gram135_run0 : Option (Grid 11) := box36653_5_gram135_run0Rows.map Grid.ofRows
private theorem box36653_5_gram135_run0_eq : (box36653_5_gram133_right.bind (run row36653Orientation.signs 8 0xa085a08385a0a380a085a052a286a0838250)) = box36653_5_gram135_run0 := by decide +kernel

private def box36653_5_gram135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram135_run0.bind (run row36653Orientation.signs 1 0xa085))).map Grid.toRows)
private def box36653_5_gram135_run8 : Option (Grid 11) := box36653_5_gram135_run8Rows.map Grid.ofRows
private theorem box36653_5_gram135_run8_eq : (box36653_5_gram135_run0.bind (run row36653Orientation.signs 1 0xa085)) = box36653_5_gram135_run8 := by decide +kernel

private theorem box36653_5_gram135_run : box36653_5_gram133_right.bind (run row36653Orientation.signs 9 0xa085a08385a0a380a085a052a286a0838250) = box36653_5_gram135_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa085a08385a0a380a085a052a286a0838250 box36653_5_gram135_run0_eq (box36653_5_gram135_run8_eq)

def box36653_5_gram135 : Tree 11 := .close 9 0xa085a08385a0a380a085a052a286a0838250
private theorem box36653_5_gram135_checked : box36653_5_gram135.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram133_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram135_run (by decide +kernel)

def box36653_5_gram133 : Tree 11 := .split 11 0xa685658260328250532082103210a052318081502150 0 8 (18046266511059) box36653_5_gram134 box36653_5_gram135
private theorem box36653_5_gram133_checked : box36653_5_gram133.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram132_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram133_run box36653_5_gram133_left_eq box36653_5_gram133_right_eq box36653_5_gram134_checked box36653_5_gram135_checked

private def box36653_5_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram132_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_5_gram136_run0 : Option (Grid 11) := box36653_5_gram136_run0Rows.map Grid.ofRows
private theorem box36653_5_gram136_run0_eq : (box36653_5_gram132_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_5_gram136_run0 := by decide +kernel

private theorem box36653_5_gram136_run : box36653_5_gram132_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_5_gram136_run0 :=
  box36653_5_gram136_run0_eq

private def box36653_5_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram136_run0 0 0 0 8 (18046266511059) false).map Grid.toRows)
private def box36653_5_gram136_left : Option (Grid 11) := box36653_5_gram136_leftRows.map Grid.ofRows
private theorem box36653_5_gram136_left_eq : splitChild? row36653Orientation.signs box36653_5_gram136_run0 0 0 0 8 (18046266511059) false = box36653_5_gram136_left := by decide +kernel

private def box36653_5_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram136_run0 0 0 0 8 (18046266511059) true).map Grid.toRows)
private def box36653_5_gram136_right : Option (Grid 11) := box36653_5_gram136_rightRows.map Grid.ofRows
private theorem box36653_5_gram136_right_eq : splitChild? row36653Orientation.signs box36653_5_gram136_run0 0 0 0 8 (18046266511059) true = box36653_5_gram136_right := by decide +kernel

private def box36653_5_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram136_left.bind (run row36653Orientation.signs 8 0xa641a6806120a1656184645360536532603254a1a680a180325053a8a085a365a0526532612053103210a286a685a08360836582318082508150))).map Grid.toRows)
private def box36653_5_gram137_run0 : Option (Grid 11) := box36653_5_gram137_run0Rows.map Grid.ofRows
private theorem box36653_5_gram137_run0_eq : (box36653_5_gram136_left.bind (run row36653Orientation.signs 8 0xa641a6806120a1656184645360536532603254a1a680a180325053a8a085a365a0526532612053103210a286a685a08360836582318082508150)) = box36653_5_gram137_run0 := by decide +kernel

private def box36653_5_gram137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram137_run0.bind (run row36653Orientation.signs 8 0xa641a6806120a1656184645360536532603254a1a680a180325053a8a085a365a0526532612053103210))).map Grid.toRows)
private def box36653_5_gram137_run8 : Option (Grid 11) := box36653_5_gram137_run8Rows.map Grid.ofRows
private theorem box36653_5_gram137_run8_eq : (box36653_5_gram137_run0.bind (run row36653Orientation.signs 8 0xa641a6806120a1656184645360536532603254a1a680a180325053a8a085a365a0526532612053103210)) = box36653_5_gram137_run8 := by decide +kernel

private def box36653_5_gram137_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram137_run8.bind (run row36653Orientation.signs 8 0xa641a6806120a1656184645360536532603254a1a680a1803250))).map Grid.toRows)
private def box36653_5_gram137_run16 : Option (Grid 11) := box36653_5_gram137_run16Rows.map Grid.ofRows
private theorem box36653_5_gram137_run16_eq : (box36653_5_gram137_run8.bind (run row36653Orientation.signs 8 0xa641a6806120a1656184645360536532603254a1a680a1803250)) = box36653_5_gram137_run16 := by decide +kernel

private def box36653_5_gram137_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram137_run16.bind (run row36653Orientation.signs 5 0xa641a6806120a1656184))).map Grid.toRows)
private def box36653_5_gram137_run24 : Option (Grid 11) := box36653_5_gram137_run24Rows.map Grid.ofRows
private theorem box36653_5_gram137_run24_eq : (box36653_5_gram137_run16.bind (run row36653Orientation.signs 5 0xa641a6806120a1656184)) = box36653_5_gram137_run24 := by decide +kernel

private theorem box36653_5_gram137_run : box36653_5_gram136_left.bind (run row36653Orientation.signs 29 0xa641a6806120a1656184645360536532603254a1a680a180325053a8a085a365a0526532612053103210a286a685a08360836582318082508150) = box36653_5_gram137_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0xa641a6806120a1656184645360536532603254a1a680a180325053a8a085a365a0526532612053103210a286a685a08360836582318082508150 box36653_5_gram137_run0_eq (run_from_eq row36653Orientation.signs 8 13 0xa641a6806120a1656184645360536532603254a1a680a180325053a8a085a365a0526532612053103210 box36653_5_gram137_run8_eq (run_from_eq row36653Orientation.signs 8 5 0xa641a6806120a1656184645360536532603254a1a680a1803250 box36653_5_gram137_run16_eq (box36653_5_gram137_run24_eq)))

def box36653_5_gram137 : Tree 11 := .close 29 0xa641a6806120a1656184645360536532603254a1a680a180325053a8a085a365a0526532612053103210a286a685a08360836582318082508150
private theorem box36653_5_gram137_checked : box36653_5_gram137.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram136_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram137_run (by decide +kernel)

private def box36653_5_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram136_right.bind (run row36653Orientation.signs 3 0x321031808150))).map Grid.toRows)
private def box36653_5_gram138_run0 : Option (Grid 11) := box36653_5_gram138_run0Rows.map Grid.ofRows
private theorem box36653_5_gram138_run0_eq : (box36653_5_gram136_right.bind (run row36653Orientation.signs 3 0x321031808150)) = box36653_5_gram138_run0 := by decide +kernel

private theorem box36653_5_gram138_run : box36653_5_gram136_right.bind (run row36653Orientation.signs 3 0x321031808150) = box36653_5_gram138_run0 :=
  box36653_5_gram138_run0_eq

private def box36653_5_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram138_run0 0 0 5 8 (-120189499548354) false).map Grid.toRows)
private def box36653_5_gram138_left : Option (Grid 11) := box36653_5_gram138_leftRows.map Grid.ofRows
private theorem box36653_5_gram138_left_eq : splitChild? row36653Orientation.signs box36653_5_gram138_run0 0 0 5 8 (-120189499548354) false = box36653_5_gram138_left := by decide +kernel

private def box36653_5_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram138_run0 0 0 5 8 (-120189499548354) true).map Grid.toRows)
private def box36653_5_gram138_right : Option (Grid 11) := box36653_5_gram138_rightRows.map Grid.ofRows
private theorem box36653_5_gram138_right_eq : splitChild? row36653Orientation.signs box36653_5_gram138_run0 0 0 5 8 (-120189499548354) true = box36653_5_gram138_right := by decide +kernel

private def box36653_5_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram138_left.bind (run row36653Orientation.signs 8 0x60a5a685a083a362605265323250531065a853a8a386a685a28565828250))).map Grid.toRows)
private def box36653_5_gram139_run0 : Option (Grid 11) := box36653_5_gram139_run0Rows.map Grid.ofRows
private theorem box36653_5_gram139_run0_eq : (box36653_5_gram138_left.bind (run row36653Orientation.signs 8 0x60a5a685a083a362605265323250531065a853a8a386a685a28565828250)) = box36653_5_gram139_run0 := by decide +kernel

private def box36653_5_gram139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram139_run0.bind (run row36653Orientation.signs 7 0x60a5a685a083a362605265323250))).map Grid.toRows)
private def box36653_5_gram139_run8 : Option (Grid 11) := box36653_5_gram139_run8Rows.map Grid.ofRows
private theorem box36653_5_gram139_run8_eq : (box36653_5_gram139_run0.bind (run row36653Orientation.signs 7 0x60a5a685a083a362605265323250)) = box36653_5_gram139_run8 := by decide +kernel

private theorem box36653_5_gram139_run : box36653_5_gram138_left.bind (run row36653Orientation.signs 15 0x60a5a685a083a362605265323250531065a853a8a386a685a28565828250) = box36653_5_gram139_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x60a5a685a083a362605265323250531065a853a8a386a685a28565828250 box36653_5_gram139_run0_eq (box36653_5_gram139_run8_eq)

def box36653_5_gram139 : Tree 11 := .close 15 0x60a5a685a083a362605265323250531065a853a8a386a685a28565828250
private theorem box36653_5_gram139_checked : box36653_5_gram139.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram138_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram139_run (by decide +kernel)

private def box36653_5_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram138_right.bind (run row36653Orientation.signs 4 0x80a5a083a380a085))).map Grid.toRows)
private def box36653_5_gram140_run0 : Option (Grid 11) := box36653_5_gram140_run0Rows.map Grid.ofRows
private theorem box36653_5_gram140_run0_eq : (box36653_5_gram138_right.bind (run row36653Orientation.signs 4 0x80a5a083a380a085)) = box36653_5_gram140_run0 := by decide +kernel

private theorem box36653_5_gram140_run : box36653_5_gram138_right.bind (run row36653Orientation.signs 4 0x80a5a083a380a085) = box36653_5_gram140_run0 :=
  box36653_5_gram140_run0_eq

def box36653_5_gram140 : Tree 11 := .close 4 0x80a5a083a380a085
private theorem box36653_5_gram140_checked : box36653_5_gram140.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram138_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram140_run (by decide +kernel)

def box36653_5_gram138 : Tree 11 := .split 3 0x321031808150 5 8 (-120189499548354) box36653_5_gram139 box36653_5_gram140
private theorem box36653_5_gram138_checked : box36653_5_gram138.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram136_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram138_run box36653_5_gram138_left_eq box36653_5_gram138_right_eq box36653_5_gram139_checked box36653_5_gram140_checked

def box36653_5_gram136 : Tree 11 := .split 1 0x2150 0 8 (18046266511059) box36653_5_gram137 box36653_5_gram138
private theorem box36653_5_gram136_checked : box36653_5_gram136.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram132_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram136_run box36653_5_gram136_left_eq box36653_5_gram136_right_eq box36653_5_gram137_checked box36653_5_gram138_checked

def box36653_5_gram132 : Tree 11 := .split 2 0xa052a285 0 5 (120189499548353) box36653_5_gram133 box36653_5_gram136
private theorem box36653_5_gram132_checked : box36653_5_gram132.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram130_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram132_run box36653_5_gram132_left_eq box36653_5_gram132_right_eq box36653_5_gram133_checked box36653_5_gram136_checked

def box36653_5_gram130 : Tree 11 := .split 1 0xa083 5 8 (-145725307807677) box36653_5_gram131 box36653_5_gram132
private theorem box36653_5_gram130_checked : box36653_5_gram130.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram129_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram130_run box36653_5_gram130_left_eq box36653_5_gram130_right_eq box36653_5_gram131_checked box36653_5_gram132_checked

private def box36653_5_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram129_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_5_gram141_run0 : Option (Grid 11) := box36653_5_gram141_run0Rows.map Grid.ofRows
private theorem box36653_5_gram141_run0_eq : (box36653_5_gram129_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_5_gram141_run0 := by decide +kernel

private theorem box36653_5_gram141_run : box36653_5_gram129_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_5_gram141_run0 :=
  box36653_5_gram141_run0_eq

private def box36653_5_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram141_run0 0 0 5 8 (-145725307807677) false).map Grid.toRows)
private def box36653_5_gram141_left : Option (Grid 11) := box36653_5_gram141_leftRows.map Grid.ofRows
private theorem box36653_5_gram141_left_eq : splitChild? row36653Orientation.signs box36653_5_gram141_run0 0 0 5 8 (-145725307807677) false = box36653_5_gram141_left := by decide +kernel

private def box36653_5_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram141_run0 0 0 5 8 (-145725307807677) true).map Grid.toRows)
private def box36653_5_gram141_right : Option (Grid 11) := box36653_5_gram141_rightRows.map Grid.ofRows
private theorem box36653_5_gram141_right_eq : splitChild? row36653Orientation.signs box36653_5_gram141_run0 0 0 5 8 (-145725307807677) true = box36653_5_gram141_right := by decide +kernel

private def box36653_5_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram141_left.bind (run row36653Orientation.signs 6 0xa051a685a154605265a854a8))).map Grid.toRows)
private def box36653_5_gram142_run0 : Option (Grid 11) := box36653_5_gram142_run0Rows.map Grid.ofRows
private theorem box36653_5_gram142_run0_eq : (box36653_5_gram141_left.bind (run row36653Orientation.signs 6 0xa051a685a154605265a854a8)) = box36653_5_gram142_run0 := by decide +kernel

private theorem box36653_5_gram142_run : box36653_5_gram141_left.bind (run row36653Orientation.signs 6 0xa051a685a154605265a854a8) = box36653_5_gram142_run0 :=
  box36653_5_gram142_run0_eq

private def box36653_5_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram142_run0 0 0 0 5 (120189499548353) false).map Grid.toRows)
private def box36653_5_gram142_left : Option (Grid 11) := box36653_5_gram142_leftRows.map Grid.ofRows
private theorem box36653_5_gram142_left_eq : splitChild? row36653Orientation.signs box36653_5_gram142_run0 0 0 0 5 (120189499548353) false = box36653_5_gram142_left := by decide +kernel

private def box36653_5_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram142_run0 0 0 0 5 (120189499548353) true).map Grid.toRows)
private def box36653_5_gram142_right : Option (Grid 11) := box36653_5_gram142_rightRows.map Grid.ofRows
private theorem box36653_5_gram142_right_eq : splitChild? row36653Orientation.signs box36653_5_gram142_run0 0 0 0 5 (120189499548353) true = box36653_5_gram142_right := by decide +kernel

private def box36653_5_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram142_left.bind (run row36653Orientation.signs 5 0xa052a285821081502150))).map Grid.toRows)
private def box36653_5_gram143_run0 : Option (Grid 11) := box36653_5_gram143_run0Rows.map Grid.ofRows
private theorem box36653_5_gram143_run0_eq : (box36653_5_gram142_left.bind (run row36653Orientation.signs 5 0xa052a285821081502150)) = box36653_5_gram143_run0 := by decide +kernel

private theorem box36653_5_gram143_run : box36653_5_gram142_left.bind (run row36653Orientation.signs 5 0xa052a285821081502150) = box36653_5_gram143_run0 :=
  box36653_5_gram143_run0_eq

private def box36653_5_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram143_run0 0 0 0 8 (69117883029706) false).map Grid.toRows)
private def box36653_5_gram143_left : Option (Grid 11) := box36653_5_gram143_leftRows.map Grid.ofRows
private theorem box36653_5_gram143_left_eq : splitChild? row36653Orientation.signs box36653_5_gram143_run0 0 0 0 8 (69117883029706) false = box36653_5_gram143_left := by decide +kernel

private def box36653_5_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram143_run0 0 0 0 8 (69117883029706) true).map Grid.toRows)
private def box36653_5_gram143_right : Option (Grid 11) := box36653_5_gram143_rightRows.map Grid.ofRows
private theorem box36653_5_gram143_right_eq : splitChild? row36653Orientation.signs box36653_5_gram143_run0 0 0 0 8 (69117883029706) true = box36653_5_gram143_right := by decide +kernel

private def box36653_5_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram143_left.bind (run row36653Orientation.signs 7 0xa054a083a3605410408664a0a680))).map Grid.toRows)
private def box36653_5_gram144_run0 : Option (Grid 11) := box36653_5_gram144_run0Rows.map Grid.ofRows
private theorem box36653_5_gram144_run0_eq : (box36653_5_gram143_left.bind (run row36653Orientation.signs 7 0xa054a083a3605410408664a0a680)) = box36653_5_gram144_run0 := by decide +kernel

private theorem box36653_5_gram144_run : box36653_5_gram143_left.bind (run row36653Orientation.signs 7 0xa054a083a3605410408664a0a680) = box36653_5_gram144_run0 :=
  box36653_5_gram144_run0_eq

def box36653_5_gram144 : Tree 11 := .close 7 0xa054a083a3605410408664a0a680
private theorem box36653_5_gram144_checked : box36653_5_gram144.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram143_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram144_run (by decide +kernel)

private def box36653_5_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram143_right.bind (run row36653Orientation.signs 7 0xa450541040a5a083a360a680a083))).map Grid.toRows)
private def box36653_5_gram145_run0 : Option (Grid 11) := box36653_5_gram145_run0Rows.map Grid.ofRows
private theorem box36653_5_gram145_run0_eq : (box36653_5_gram143_right.bind (run row36653Orientation.signs 7 0xa450541040a5a083a360a680a083)) = box36653_5_gram145_run0 := by decide +kernel

private theorem box36653_5_gram145_run : box36653_5_gram143_right.bind (run row36653Orientation.signs 7 0xa450541040a5a083a360a680a083) = box36653_5_gram145_run0 :=
  box36653_5_gram145_run0_eq

def box36653_5_gram145 : Tree 11 := .close 7 0xa450541040a5a083a360a680a083
private theorem box36653_5_gram145_checked : box36653_5_gram145.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram143_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram145_run (by decide +kernel)

def box36653_5_gram143 : Tree 11 := .split 5 0xa052a285821081502150 0 8 (69117883029706) box36653_5_gram144 box36653_5_gram145
private theorem box36653_5_gram143_checked : box36653_5_gram143.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram142_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram143_run box36653_5_gram143_left_eq box36653_5_gram143_right_eq box36653_5_gram144_checked box36653_5_gram145_checked

private def box36653_5_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram142_right.bind (run row36653Orientation.signs 8 0x6520651061949184608498646480645081405410408664a040a6a685a083a3606520a685605240516520))).map Grid.toRows)
private def box36653_5_gram146_run0 : Option (Grid 11) := box36653_5_gram146_run0Rows.map Grid.ofRows
private theorem box36653_5_gram146_run0_eq : (box36653_5_gram142_right.bind (run row36653Orientation.signs 8 0x6520651061949184608498646480645081405410408664a040a6a685a083a3606520a685605240516520)) = box36653_5_gram146_run0 := by decide +kernel

private def box36653_5_gram146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram146_run0.bind (run row36653Orientation.signs 8 0x6520651061949184608498646480645081405410408664a040a6))).map Grid.toRows)
private def box36653_5_gram146_run8 : Option (Grid 11) := box36653_5_gram146_run8Rows.map Grid.ofRows
private theorem box36653_5_gram146_run8_eq : (box36653_5_gram146_run0.bind (run row36653Orientation.signs 8 0x6520651061949184608498646480645081405410408664a040a6)) = box36653_5_gram146_run8 := by decide +kernel

private def box36653_5_gram146_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram146_run8.bind (run row36653Orientation.signs 5 0x65206510619491846084))).map Grid.toRows)
private def box36653_5_gram146_run16 : Option (Grid 11) := box36653_5_gram146_run16Rows.map Grid.ofRows
private theorem box36653_5_gram146_run16_eq : (box36653_5_gram146_run8.bind (run row36653Orientation.signs 5 0x65206510619491846084)) = box36653_5_gram146_run16 := by decide +kernel

private theorem box36653_5_gram146_run : box36653_5_gram142_right.bind (run row36653Orientation.signs 21 0x6520651061949184608498646480645081405410408664a040a6a685a083a3606520a685605240516520) = box36653_5_gram146_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x6520651061949184608498646480645081405410408664a040a6a685a083a3606520a685605240516520 box36653_5_gram146_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x6520651061949184608498646480645081405410408664a040a6 box36653_5_gram146_run8_eq (box36653_5_gram146_run16_eq))

def box36653_5_gram146 : Tree 11 := .close 21 0x6520651061949184608498646480645081405410408664a040a6a685a083a3606520a685605240516520
private theorem box36653_5_gram146_checked : box36653_5_gram146.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram142_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram146_run (by decide +kernel)

def box36653_5_gram142 : Tree 11 := .split 6 0xa051a685a154605265a854a8 0 5 (120189499548353) box36653_5_gram143 box36653_5_gram146
private theorem box36653_5_gram142_checked : box36653_5_gram142.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram141_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram142_run box36653_5_gram142_left_eq box36653_5_gram142_right_eq box36653_5_gram143_checked box36653_5_gram146_checked

private theorem box36653_5_gram147_run : box36653_5_gram141_right.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram141_right :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram141_right

private def box36653_5_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram141_right 0 0 0 5 (120189499548353) false).map Grid.toRows)
private def box36653_5_gram147_left : Option (Grid 11) := box36653_5_gram147_leftRows.map Grid.ofRows
private theorem box36653_5_gram147_left_eq : splitChild? row36653Orientation.signs box36653_5_gram141_right 0 0 0 5 (120189499548353) false = box36653_5_gram147_left := by decide +kernel

private def box36653_5_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram141_right 0 0 0 5 (120189499548353) true).map Grid.toRows)
private def box36653_5_gram147_right : Option (Grid 11) := box36653_5_gram147_rightRows.map Grid.ofRows
private theorem box36653_5_gram147_right_eq : splitChild? row36653Orientation.signs box36653_5_gram141_right 0 0 0 5 (120189499548353) true = box36653_5_gram147_right := by decide +kernel

private def box36653_5_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram147_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_5_gram148_run0 : Option (Grid 11) := box36653_5_gram148_run0Rows.map Grid.ofRows
private theorem box36653_5_gram148_run0_eq : (box36653_5_gram147_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_5_gram148_run0 := by decide +kernel

private theorem box36653_5_gram148_run : box36653_5_gram147_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_5_gram148_run0 :=
  box36653_5_gram148_run0_eq

private def box36653_5_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram148_run0 0 0 0 8 (69117883029706) false).map Grid.toRows)
private def box36653_5_gram148_left : Option (Grid 11) := box36653_5_gram148_leftRows.map Grid.ofRows
private theorem box36653_5_gram148_left_eq : splitChild? row36653Orientation.signs box36653_5_gram148_run0 0 0 0 8 (69117883029706) false = box36653_5_gram148_left := by decide +kernel

private def box36653_5_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram148_run0 0 0 0 8 (69117883029706) true).map Grid.toRows)
private def box36653_5_gram148_right : Option (Grid 11) := box36653_5_gram148_rightRows.map Grid.ofRows
private theorem box36653_5_gram148_right_eq : splitChild? row36653Orientation.signs box36653_5_gram148_run0 0 0 0 8 (69117883029706) true = box36653_5_gram148_right := by decide +kernel

private def box36653_5_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram148_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_5_gram149_run0 : Option (Grid 11) := box36653_5_gram149_run0Rows.map Grid.ofRows
private theorem box36653_5_gram149_run0_eq : (box36653_5_gram148_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_5_gram149_run0 := by decide +kernel

private theorem box36653_5_gram149_run : box36653_5_gram148_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_5_gram149_run0 :=
  box36653_5_gram149_run0_eq

private def box36653_5_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram149_run0 0 0 5 8 (-120189499548354) false).map Grid.toRows)
private def box36653_5_gram149_left : Option (Grid 11) := box36653_5_gram149_leftRows.map Grid.ofRows
private theorem box36653_5_gram149_left_eq : splitChild? row36653Orientation.signs box36653_5_gram149_run0 0 0 5 8 (-120189499548354) false = box36653_5_gram149_left := by decide +kernel

private def box36653_5_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram149_run0 0 0 5 8 (-120189499548354) true).map Grid.toRows)
private def box36653_5_gram149_right : Option (Grid 11) := box36653_5_gram149_rightRows.map Grid.ofRows
private theorem box36653_5_gram149_right_eq : splitChild? row36653Orientation.signs box36653_5_gram149_run0 0 0 5 8 (-120189499548354) true = box36653_5_gram149_right := by decide +kernel

private def box36653_5_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram149_left.bind (run row36653Orientation.signs 8 0xa085a083a052853053a8a386a685a285658253808250))).map Grid.toRows)
private def box36653_5_gram150_run0 : Option (Grid 11) := box36653_5_gram150_run0Rows.map Grid.ofRows
private theorem box36653_5_gram150_run0_eq : (box36653_5_gram149_left.bind (run row36653Orientation.signs 8 0xa085a083a052853053a8a386a685a285658253808250)) = box36653_5_gram150_run0 := by decide +kernel

private def box36653_5_gram150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram150_run0.bind (run row36653Orientation.signs 3 0xa085a083a052))).map Grid.toRows)
private def box36653_5_gram150_run8 : Option (Grid 11) := box36653_5_gram150_run8Rows.map Grid.ofRows
private theorem box36653_5_gram150_run8_eq : (box36653_5_gram150_run0.bind (run row36653Orientation.signs 3 0xa085a083a052)) = box36653_5_gram150_run8 := by decide +kernel

private theorem box36653_5_gram150_run : box36653_5_gram149_left.bind (run row36653Orientation.signs 11 0xa085a083a052853053a8a386a685a285658253808250) = box36653_5_gram150_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa085a083a052853053a8a386a685a285658253808250 box36653_5_gram150_run0_eq (box36653_5_gram150_run8_eq)

def box36653_5_gram150 : Tree 11 := .close 11 0xa085a083a052853053a8a386a685a285658253808250
private theorem box36653_5_gram150_checked : box36653_5_gram150.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram149_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram150_run (by decide +kernel)

private def box36653_5_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram149_right.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250))).map Grid.toRows)
private def box36653_5_gram151_run0 : Option (Grid 11) := box36653_5_gram151_run0Rows.map Grid.ofRows
private theorem box36653_5_gram151_run0_eq : (box36653_5_gram149_right.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250)) = box36653_5_gram151_run0 := by decide +kernel

private theorem box36653_5_gram151_run : box36653_5_gram149_right.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250) = box36653_5_gram151_run0 :=
  box36653_5_gram151_run0_eq

def box36653_5_gram151 : Tree 11 := .close 7 0x853053a8a386a685658253808250
private theorem box36653_5_gram151_checked : box36653_5_gram151.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram149_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram151_run (by decide +kernel)

def box36653_5_gram149 : Tree 11 := .split 3 0x531031808150 5 8 (-120189499548354) box36653_5_gram150 box36653_5_gram151
private theorem box36653_5_gram149_checked : box36653_5_gram149.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram148_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram149_run box36653_5_gram149_left_eq box36653_5_gram149_right_eq box36653_5_gram150_checked box36653_5_gram151_checked

private def box36653_5_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram148_right.bind (run row36653Orientation.signs 5 0x53108210a08331808150))).map Grid.toRows)
private def box36653_5_gram152_run0 : Option (Grid 11) := box36653_5_gram152_run0Rows.map Grid.ofRows
private theorem box36653_5_gram152_run0_eq : (box36653_5_gram148_right.bind (run row36653Orientation.signs 5 0x53108210a08331808150)) = box36653_5_gram152_run0 := by decide +kernel

private theorem box36653_5_gram152_run : box36653_5_gram148_right.bind (run row36653Orientation.signs 5 0x53108210a08331808150) = box36653_5_gram152_run0 :=
  box36653_5_gram152_run0_eq

private def box36653_5_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram152_run0 0 0 5 8 (-120189499548354) false).map Grid.toRows)
private def box36653_5_gram152_left : Option (Grid 11) := box36653_5_gram152_leftRows.map Grid.ofRows
private theorem box36653_5_gram152_left_eq : splitChild? row36653Orientation.signs box36653_5_gram152_run0 0 0 5 8 (-120189499548354) false = box36653_5_gram152_left := by decide +kernel

private def box36653_5_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram152_run0 0 0 5 8 (-120189499548354) true).map Grid.toRows)
private def box36653_5_gram152_right : Option (Grid 11) := box36653_5_gram152_rightRows.map Grid.ofRows
private theorem box36653_5_gram152_right_eq : splitChild? row36653Orientation.signs box36653_5_gram152_run0 0 0 5 8 (-120189499548354) true = box36653_5_gram152_right := by decide +kernel

private def box36653_5_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram152_left.bind (run row36653Orientation.signs 8 0xa32132a0a380a18031808150215050a880a5a285a085a0528210a2858150))).map Grid.toRows)
private def box36653_5_gram153_run0 : Option (Grid 11) := box36653_5_gram153_run0Rows.map Grid.ofRows
private theorem box36653_5_gram153_run0_eq : (box36653_5_gram152_left.bind (run row36653Orientation.signs 8 0xa32132a0a380a18031808150215050a880a5a285a085a0528210a2858150)) = box36653_5_gram153_run0 := by decide +kernel

private def box36653_5_gram153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram153_run0.bind (run row36653Orientation.signs 7 0xa32132a0a380a180318081502150))).map Grid.toRows)
private def box36653_5_gram153_run8 : Option (Grid 11) := box36653_5_gram153_run8Rows.map Grid.ofRows
private theorem box36653_5_gram153_run8_eq : (box36653_5_gram153_run0.bind (run row36653Orientation.signs 7 0xa32132a0a380a180318081502150)) = box36653_5_gram153_run8 := by decide +kernel

private theorem box36653_5_gram153_run : box36653_5_gram152_left.bind (run row36653Orientation.signs 15 0xa32132a0a380a18031808150215050a880a5a285a085a0528210a2858150) = box36653_5_gram153_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa32132a0a380a18031808150215050a880a5a285a085a0528210a2858150 box36653_5_gram153_run0_eq (box36653_5_gram153_run8_eq)

def box36653_5_gram153 : Tree 11 := .close 15 0xa32132a0a380a18031808150215050a880a5a285a085a0528210a2858150
private theorem box36653_5_gram153_checked : box36653_5_gram153.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram152_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram153_run (by decide +kernel)

private def box36653_5_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram152_right.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250))).map Grid.toRows)
private def box36653_5_gram154_run0 : Option (Grid 11) := box36653_5_gram154_run0Rows.map Grid.ofRows
private theorem box36653_5_gram154_run0_eq : (box36653_5_gram152_right.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250)) = box36653_5_gram154_run0 := by decide +kernel

private theorem box36653_5_gram154_run : box36653_5_gram152_right.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250) = box36653_5_gram154_run0 :=
  box36653_5_gram154_run0_eq

def box36653_5_gram154 : Tree 11 := .close 7 0x853053a8a386a685658253808250
private theorem box36653_5_gram154_checked : box36653_5_gram154.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram152_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram154_run (by decide +kernel)

def box36653_5_gram152 : Tree 11 := .split 5 0x53108210a08331808150 5 8 (-120189499548354) box36653_5_gram153 box36653_5_gram154
private theorem box36653_5_gram152_checked : box36653_5_gram152.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram148_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram152_run box36653_5_gram152_left_eq box36653_5_gram152_right_eq box36653_5_gram153_checked box36653_5_gram154_checked

def box36653_5_gram148 : Tree 11 := .split 1 0x2150 0 8 (69117883029706) box36653_5_gram149 box36653_5_gram152
private theorem box36653_5_gram148_checked : box36653_5_gram148.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram147_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram148_run box36653_5_gram148_left_eq box36653_5_gram148_right_eq box36653_5_gram149_checked box36653_5_gram152_checked

private theorem box36653_5_gram155_run : box36653_5_gram147_right.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram147_right :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram147_right

private def box36653_5_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram147_right 0 0 0 8 (69117883029706) false).map Grid.toRows)
private def box36653_5_gram155_left : Option (Grid 11) := box36653_5_gram155_leftRows.map Grid.ofRows
private theorem box36653_5_gram155_left_eq : splitChild? row36653Orientation.signs box36653_5_gram147_right 0 0 0 8 (69117883029706) false = box36653_5_gram155_left := by decide +kernel

private def box36653_5_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram147_right 0 0 0 8 (69117883029706) true).map Grid.toRows)
private def box36653_5_gram155_right : Option (Grid 11) := box36653_5_gram155_rightRows.map Grid.ofRows
private theorem box36653_5_gram155_right_eq : splitChild? row36653Orientation.signs box36653_5_gram147_right 0 0 0 8 (69117883029706) true = box36653_5_gram155_right := by decide +kernel

private theorem box36653_5_gram156_run : box36653_5_gram155_left.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram155_left :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram155_left

private def box36653_5_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram155_left 0 0 5 8 (-120189499548354) false).map Grid.toRows)
private def box36653_5_gram156_left : Option (Grid 11) := box36653_5_gram156_leftRows.map Grid.ofRows
private theorem box36653_5_gram156_left_eq : splitChild? row36653Orientation.signs box36653_5_gram155_left 0 0 5 8 (-120189499548354) false = box36653_5_gram156_left := by decide +kernel

private def box36653_5_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram155_left 0 0 5 8 (-120189499548354) true).map Grid.toRows)
private def box36653_5_gram156_right : Option (Grid 11) := box36653_5_gram156_rightRows.map Grid.ofRows
private theorem box36653_5_gram156_right_eq : splitChild? row36653Orientation.signs box36653_5_gram155_left 0 0 5 8 (-120189499548354) true = box36653_5_gram156_right := by decide +kernel

private def box36653_5_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram156_left.bind (run row36653Orientation.signs 8 0x80a5a085a065a083a360a386a685a052605265a8a28565828250))).map Grid.toRows)
private def box36653_5_gram157_run0 : Option (Grid 11) := box36653_5_gram157_run0Rows.map Grid.ofRows
private theorem box36653_5_gram157_run0_eq : (box36653_5_gram156_left.bind (run row36653Orientation.signs 8 0x80a5a085a065a083a360a386a685a052605265a8a28565828250)) = box36653_5_gram157_run0 := by decide +kernel

private def box36653_5_gram157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram157_run0.bind (run row36653Orientation.signs 5 0x80a5a085a065a083a360))).map Grid.toRows)
private def box36653_5_gram157_run8 : Option (Grid 11) := box36653_5_gram157_run8Rows.map Grid.ofRows
private theorem box36653_5_gram157_run8_eq : (box36653_5_gram157_run0.bind (run row36653Orientation.signs 5 0x80a5a085a065a083a360)) = box36653_5_gram157_run8 := by decide +kernel

private theorem box36653_5_gram157_run : box36653_5_gram156_left.bind (run row36653Orientation.signs 13 0x80a5a085a065a083a360a386a685a052605265a8a28565828250) = box36653_5_gram157_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x80a5a085a065a083a360a386a685a052605265a8a28565828250 box36653_5_gram157_run0_eq (box36653_5_gram157_run8_eq)

def box36653_5_gram157 : Tree 11 := .close 13 0x80a5a085a065a083a360a386a685a052605265a8a28565828250
private theorem box36653_5_gram157_checked : box36653_5_gram157.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram156_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram157_run (by decide +kernel)

private def box36653_5_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram156_right.bind (run row36653Orientation.signs 8 0x80a5a085a083a052a386a685a28565828250))).map Grid.toRows)
private def box36653_5_gram158_run0 : Option (Grid 11) := box36653_5_gram158_run0Rows.map Grid.ofRows
private theorem box36653_5_gram158_run0_eq : (box36653_5_gram156_right.bind (run row36653Orientation.signs 8 0x80a5a085a083a052a386a685a28565828250)) = box36653_5_gram158_run0 := by decide +kernel

private def box36653_5_gram158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram158_run0.bind (run row36653Orientation.signs 1 0x80a5))).map Grid.toRows)
private def box36653_5_gram158_run8 : Option (Grid 11) := box36653_5_gram158_run8Rows.map Grid.ofRows
private theorem box36653_5_gram158_run8_eq : (box36653_5_gram158_run0.bind (run row36653Orientation.signs 1 0x80a5)) = box36653_5_gram158_run8 := by decide +kernel

private theorem box36653_5_gram158_run : box36653_5_gram156_right.bind (run row36653Orientation.signs 9 0x80a5a085a083a052a386a685a28565828250) = box36653_5_gram158_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x80a5a085a083a052a386a685a28565828250 box36653_5_gram158_run0_eq (box36653_5_gram158_run8_eq)

def box36653_5_gram158 : Tree 11 := .close 9 0x80a5a085a083a052a386a685a28565828250
private theorem box36653_5_gram158_checked : box36653_5_gram158.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram156_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram158_run (by decide +kernel)

def box36653_5_gram156 : Tree 11 := .split 0 0x0 5 8 (-120189499548354) box36653_5_gram157 box36653_5_gram158
private theorem box36653_5_gram156_checked : box36653_5_gram156.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram155_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram156_run box36653_5_gram156_left_eq box36653_5_gram156_right_eq box36653_5_gram157_checked box36653_5_gram158_checked

private def box36653_5_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram155_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_5_gram159_run0 : Option (Grid 11) := box36653_5_gram159_run0Rows.map Grid.ofRows
private theorem box36653_5_gram159_run0_eq : (box36653_5_gram155_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_5_gram159_run0 := by decide +kernel

private theorem box36653_5_gram159_run : box36653_5_gram155_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_5_gram159_run0 :=
  box36653_5_gram159_run0_eq

private def box36653_5_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram159_run0 0 0 5 8 (-120189499548354) false).map Grid.toRows)
private def box36653_5_gram159_left : Option (Grid 11) := box36653_5_gram159_leftRows.map Grid.ofRows
private theorem box36653_5_gram159_left_eq : splitChild? row36653Orientation.signs box36653_5_gram159_run0 0 0 5 8 (-120189499548354) false = box36653_5_gram159_left := by decide +kernel

private def box36653_5_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram159_run0 0 0 5 8 (-120189499548354) true).map Grid.toRows)
private def box36653_5_gram159_right : Option (Grid 11) := box36653_5_gram159_rightRows.map Grid.ofRows
private theorem box36653_5_gram159_right_eq : splitChild? row36653Orientation.signs box36653_5_gram159_run0 0 0 5 8 (-120189499548354) true = box36653_5_gram159_right := by decide +kernel

private def box36653_5_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram159_left.bind (run row36653Orientation.signs 4 0xa052605265a8a285))).map Grid.toRows)
private def box36653_5_gram160_run0 : Option (Grid 11) := box36653_5_gram160_run0Rows.map Grid.ofRows
private theorem box36653_5_gram160_run0_eq : (box36653_5_gram159_left.bind (run row36653Orientation.signs 4 0xa052605265a8a285)) = box36653_5_gram160_run0 := by decide +kernel

private theorem box36653_5_gram160_run : box36653_5_gram159_left.bind (run row36653Orientation.signs 4 0xa052605265a8a285) = box36653_5_gram160_run0 :=
  box36653_5_gram160_run0_eq

private def box36653_5_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram160_run0 0 0 0 5 (132957403678015) false).map Grid.toRows)
private def box36653_5_gram160_left : Option (Grid 11) := box36653_5_gram160_leftRows.map Grid.ofRows
private theorem box36653_5_gram160_left_eq : splitChild? row36653Orientation.signs box36653_5_gram160_run0 0 0 0 5 (132957403678015) false = box36653_5_gram160_left := by decide +kernel

private def box36653_5_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram160_run0 0 0 0 5 (132957403678015) true).map Grid.toRows)
private def box36653_5_gram160_right : Option (Grid 11) := box36653_5_gram160_rightRows.map Grid.ofRows
private theorem box36653_5_gram160_right_eq : splitChild? row36653Orientation.signs box36653_5_gram160_run0 0 0 0 5 (132957403678015) true = box36653_5_gram160_right := by decide +kernel

private def box36653_5_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram160_left.bind (run row36653Orientation.signs 7 0xa085a065a083a360a68565828250))).map Grid.toRows)
private def box36653_5_gram161_run0 : Option (Grid 11) := box36653_5_gram161_run0Rows.map Grid.ofRows
private theorem box36653_5_gram161_run0_eq : (box36653_5_gram160_left.bind (run row36653Orientation.signs 7 0xa085a065a083a360a68565828250)) = box36653_5_gram161_run0 := by decide +kernel

private theorem box36653_5_gram161_run : box36653_5_gram160_left.bind (run row36653Orientation.signs 7 0xa085a065a083a360a68565828250) = box36653_5_gram161_run0 :=
  box36653_5_gram161_run0_eq

def box36653_5_gram161 : Tree 11 := .close 7 0xa085a065a083a360a68565828250
private theorem box36653_5_gram161_checked : box36653_5_gram161.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram160_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram161_run (by decide +kernel)

private def box36653_5_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram160_right.bind (run row36653Orientation.signs 8 0x80a5a085a054a083a0525480a360a685a2856052405182506520))).map Grid.toRows)
private def box36653_5_gram162_run0 : Option (Grid 11) := box36653_5_gram162_run0Rows.map Grid.ofRows
private theorem box36653_5_gram162_run0_eq : (box36653_5_gram160_right.bind (run row36653Orientation.signs 8 0x80a5a085a054a083a0525480a360a685a2856052405182506520)) = box36653_5_gram162_run0 := by decide +kernel

private def box36653_5_gram162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram162_run0.bind (run row36653Orientation.signs 5 0x80a5a085a054a083a052))).map Grid.toRows)
private def box36653_5_gram162_run8 : Option (Grid 11) := box36653_5_gram162_run8Rows.map Grid.ofRows
private theorem box36653_5_gram162_run8_eq : (box36653_5_gram162_run0.bind (run row36653Orientation.signs 5 0x80a5a085a054a083a052)) = box36653_5_gram162_run8 := by decide +kernel

private theorem box36653_5_gram162_run : box36653_5_gram160_right.bind (run row36653Orientation.signs 13 0x80a5a085a054a083a0525480a360a685a2856052405182506520) = box36653_5_gram162_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x80a5a085a054a083a0525480a360a685a2856052405182506520 box36653_5_gram162_run0_eq (box36653_5_gram162_run8_eq)

def box36653_5_gram162 : Tree 11 := .close 13 0x80a5a085a054a083a0525480a360a685a2856052405182506520
private theorem box36653_5_gram162_checked : box36653_5_gram162.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram160_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram162_run (by decide +kernel)

def box36653_5_gram160 : Tree 11 := .split 4 0xa052605265a8a285 0 5 (132957403678015) box36653_5_gram161 box36653_5_gram162
private theorem box36653_5_gram160_checked : box36653_5_gram160.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram159_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram160_run box36653_5_gram160_left_eq box36653_5_gram160_right_eq box36653_5_gram161_checked box36653_5_gram162_checked

private def box36653_5_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram159_right.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a05253805310a285318082508150))).map Grid.toRows)
private def box36653_5_gram163_run0 : Option (Grid 11) := box36653_5_gram163_run0Rows.map Grid.ofRows
private theorem box36653_5_gram163_run0_eq : (box36653_5_gram159_right.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a05253805310a285318082508150)) = box36653_5_gram163_run0 := by decide +kernel

private def box36653_5_gram163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram163_run0.bind (run row36653Orientation.signs 3 0x80a5a083a350))).map Grid.toRows)
private def box36653_5_gram163_run8 : Option (Grid 11) := box36653_5_gram163_run8Rows.map Grid.ofRows
private theorem box36653_5_gram163_run8_eq : (box36653_5_gram163_run0.bind (run row36653Orientation.signs 3 0x80a5a083a350)) = box36653_5_gram163_run8 := by decide +kernel

private theorem box36653_5_gram163_run : box36653_5_gram159_right.bind (run row36653Orientation.signs 11 0x80a5a083a350a085a05253805310a285318082508150) = box36653_5_gram163_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80a5a083a350a085a05253805310a285318082508150 box36653_5_gram163_run0_eq (box36653_5_gram163_run8_eq)

def box36653_5_gram163 : Tree 11 := .close 11 0x80a5a083a350a085a05253805310a285318082508150
private theorem box36653_5_gram163_checked : box36653_5_gram163.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram159_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram163_run (by decide +kernel)

def box36653_5_gram159 : Tree 11 := .split 1 0xa083 5 8 (-120189499548354) box36653_5_gram160 box36653_5_gram163
private theorem box36653_5_gram159_checked : box36653_5_gram159.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram155_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram159_run box36653_5_gram159_left_eq box36653_5_gram159_right_eq box36653_5_gram160_checked box36653_5_gram163_checked

def box36653_5_gram155 : Tree 11 := .split 0 0x0 0 8 (69117883029706) box36653_5_gram156 box36653_5_gram159
private theorem box36653_5_gram155_checked : box36653_5_gram155.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram147_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram155_run box36653_5_gram155_left_eq box36653_5_gram155_right_eq box36653_5_gram156_checked box36653_5_gram159_checked

def box36653_5_gram147 : Tree 11 := .split 0 0x0 0 5 (120189499548353) box36653_5_gram148 box36653_5_gram155
private theorem box36653_5_gram147_checked : box36653_5_gram147.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram141_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram147_run box36653_5_gram147_left_eq box36653_5_gram147_right_eq box36653_5_gram148_checked box36653_5_gram155_checked

def box36653_5_gram141 : Tree 11 := .split 1 0xa083 5 8 (-145725307807677) box36653_5_gram142 box36653_5_gram147
private theorem box36653_5_gram141_checked : box36653_5_gram141.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram129_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram141_run box36653_5_gram141_left_eq box36653_5_gram141_right_eq box36653_5_gram142_checked box36653_5_gram147_checked

def box36653_5_gram129 : Tree 11 := .split 1 0x2150 0 8 (43582074770383) box36653_5_gram130 box36653_5_gram141
theorem box36653_5_gram129_checked : box36653_5_gram129.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram128_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram129_run box36653_5_gram129_left_eq box36653_5_gram129_right_eq box36653_5_gram130_checked box36653_5_gram141_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

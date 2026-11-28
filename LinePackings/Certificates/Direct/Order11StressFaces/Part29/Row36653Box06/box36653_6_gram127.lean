module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.Bounds

/-! # Gram checks for row 36653 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_6_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram126_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_6_gram127_run0 : Option (Grid 11) := box36653_6_gram127_run0Rows.map Grid.ofRows
private theorem box36653_6_gram127_run0_eq : (box36653_6_gram126_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_6_gram127_run0 := by decide +kernel

private theorem box36653_6_gram127_run : box36653_6_gram126_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_6_gram127_run0 :=
  box36653_6_gram127_run0_eq

private def box36653_6_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram127_run0 0 0 0 8 (44590193718657) false).map Grid.toRows)
private def box36653_6_gram127_left : Option (Grid 11) := box36653_6_gram127_leftRows.map Grid.ofRows
private theorem box36653_6_gram127_left_eq : splitChild? row36653Orientation.signs box36653_6_gram127_run0 0 0 0 8 (44590193718657) false = box36653_6_gram127_left := by decide +kernel

private def box36653_6_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram127_run0 0 0 0 8 (44590193718657) true).map Grid.toRows)
private def box36653_6_gram127_right : Option (Grid 11) := box36653_6_gram127_rightRows.map Grid.ofRows
private theorem box36653_6_gram127_right_eq : splitChild? row36653Orientation.signs box36653_6_gram127_run0 0 0 0 8 (44590193718657) true = box36653_6_gram127_right := by decide +kernel

private def box36653_6_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram127_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_6_gram128_run0 : Option (Grid 11) := box36653_6_gram128_run0Rows.map Grid.ofRows
private theorem box36653_6_gram128_run0_eq : (box36653_6_gram127_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_6_gram128_run0 := by decide +kernel

private theorem box36653_6_gram128_run : box36653_6_gram127_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_6_gram128_run0 :=
  box36653_6_gram128_run0_eq

private def box36653_6_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram128_run0 0 0 5 8 (-146347924167766) false).map Grid.toRows)
private def box36653_6_gram128_left : Option (Grid 11) := box36653_6_gram128_leftRows.map Grid.ofRows
private theorem box36653_6_gram128_left_eq : splitChild? row36653Orientation.signs box36653_6_gram128_run0 0 0 5 8 (-146347924167766) false = box36653_6_gram128_left := by decide +kernel

private def box36653_6_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram128_run0 0 0 5 8 (-146347924167766) true).map Grid.toRows)
private def box36653_6_gram128_right : Option (Grid 11) := box36653_6_gram128_rightRows.map Grid.ofRows
private theorem box36653_6_gram128_right_eq : splitChild? row36653Orientation.signs box36653_6_gram128_run0 0 0 5 8 (-146347924167766) true = box36653_6_gram128_right := by decide +kernel

private def box36653_6_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram128_left.bind (run row36653Orientation.signs 8 0xa064a0546052405165a064a0a68050a8a054a052a254a063a3605410421042a64286408664a0a680a052a685a2856052821065a881a5))).map Grid.toRows)
private def box36653_6_gram129_run0 : Option (Grid 11) := box36653_6_gram129_run0Rows.map Grid.ofRows
private theorem box36653_6_gram129_run0_eq : (box36653_6_gram128_left.bind (run row36653Orientation.signs 8 0xa064a0546052405165a064a0a68050a8a054a052a254a063a3605410421042a64286408664a0a680a052a685a2856052821065a881a5)) = box36653_6_gram129_run0 := by decide +kernel

private def box36653_6_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram129_run0.bind (run row36653Orientation.signs 8 0xa064a0546052405165a064a0a68050a8a054a052a254a063a3605410421042a64286408664a0))).map Grid.toRows)
private def box36653_6_gram129_run8 : Option (Grid 11) := box36653_6_gram129_run8Rows.map Grid.ofRows
private theorem box36653_6_gram129_run8_eq : (box36653_6_gram129_run0.bind (run row36653Orientation.signs 8 0xa064a0546052405165a064a0a68050a8a054a052a254a063a3605410421042a64286408664a0)) = box36653_6_gram129_run8 := by decide +kernel

private def box36653_6_gram129_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram129_run8.bind (run row36653Orientation.signs 8 0xa064a0546052405165a064a0a68050a8a054a052a254))).map Grid.toRows)
private def box36653_6_gram129_run16 : Option (Grid 11) := box36653_6_gram129_run16Rows.map Grid.ofRows
private theorem box36653_6_gram129_run16_eq : (box36653_6_gram129_run8.bind (run row36653Orientation.signs 8 0xa064a0546052405165a064a0a68050a8a054a052a254)) = box36653_6_gram129_run16 := by decide +kernel

private def box36653_6_gram129_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram129_run16.bind (run row36653Orientation.signs 3 0xa064a0546052))).map Grid.toRows)
private def box36653_6_gram129_run24 : Option (Grid 11) := box36653_6_gram129_run24Rows.map Grid.ofRows
private theorem box36653_6_gram129_run24_eq : (box36653_6_gram129_run16.bind (run row36653Orientation.signs 3 0xa064a0546052)) = box36653_6_gram129_run24 := by decide +kernel

private theorem box36653_6_gram129_run : box36653_6_gram128_left.bind (run row36653Orientation.signs 27 0xa064a0546052405165a064a0a68050a8a054a052a254a063a3605410421042a64286408664a0a680a052a685a2856052821065a881a5) = box36653_6_gram129_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0xa064a0546052405165a064a0a68050a8a054a052a254a063a3605410421042a64286408664a0a680a052a685a2856052821065a881a5 box36653_6_gram129_run0_eq (run_from_eq row36653Orientation.signs 8 11 0xa064a0546052405165a064a0a68050a8a054a052a254a063a3605410421042a64286408664a0 box36653_6_gram129_run8_eq (run_from_eq row36653Orientation.signs 8 3 0xa064a0546052405165a064a0a68050a8a054a052a254 box36653_6_gram129_run16_eq (box36653_6_gram129_run24_eq)))

def box36653_6_gram129 : Tree 11 := .close 27 0xa064a0546052405165a064a0a68050a8a054a052a254a063a3605410421042a64286408664a0a680a052a685a2856052821065a881a5
private theorem box36653_6_gram129_checked : box36653_6_gram129.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram128_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram129_run (by decide +kernel)

private def box36653_6_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram128_right.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_6_gram130_run0 : Option (Grid 11) := box36653_6_gram130_run0Rows.map Grid.ofRows
private theorem box36653_6_gram130_run0_eq : (box36653_6_gram128_right.bind (run row36653Orientation.signs 1 0xa285)) = box36653_6_gram130_run0 := by decide +kernel

private theorem box36653_6_gram130_run : box36653_6_gram128_right.bind (run row36653Orientation.signs 1 0xa285) = box36653_6_gram130_run0 :=
  box36653_6_gram130_run0_eq

private def box36653_6_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram130_run0 0 0 0 5 (120908491555488) false).map Grid.toRows)
private def box36653_6_gram130_left : Option (Grid 11) := box36653_6_gram130_leftRows.map Grid.ofRows
private theorem box36653_6_gram130_left_eq : splitChild? row36653Orientation.signs box36653_6_gram130_run0 0 0 0 5 (120908491555488) false = box36653_6_gram130_left := by decide +kernel

private def box36653_6_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram130_run0 0 0 0 5 (120908491555488) true).map Grid.toRows)
private def box36653_6_gram130_right : Option (Grid 11) := box36653_6_gram130_rightRows.map Grid.ofRows
private theorem box36653_6_gram130_right_eq : splitChild? row36653Orientation.signs box36653_6_gram130_run0 0 0 0 5 (120908491555488) true = box36653_6_gram130_right := by decide +kernel

private def box36653_6_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram130_left.bind (run row36653Orientation.signs 7 0x312053108210a052318081502150))).map Grid.toRows)
private def box36653_6_gram131_run0 : Option (Grid 11) := box36653_6_gram131_run0Rows.map Grid.ofRows
private theorem box36653_6_gram131_run0_eq : (box36653_6_gram130_left.bind (run row36653Orientation.signs 7 0x312053108210a052318081502150)) = box36653_6_gram131_run0 := by decide +kernel

private theorem box36653_6_gram131_run : box36653_6_gram130_left.bind (run row36653Orientation.signs 7 0x312053108210a052318081502150) = box36653_6_gram131_run0 :=
  box36653_6_gram131_run0_eq

private def box36653_6_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram131_run0 0 0 5 8 (-120908491555489) false).map Grid.toRows)
private def box36653_6_gram131_left : Option (Grid 11) := box36653_6_gram131_leftRows.map Grid.ofRows
private theorem box36653_6_gram131_left_eq : splitChild? row36653Orientation.signs box36653_6_gram131_run0 0 0 5 8 (-120908491555489) false = box36653_6_gram131_left := by decide +kernel

private def box36653_6_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram131_run0 0 0 5 8 (-120908491555489) true).map Grid.toRows)
private def box36653_6_gram131_right : Option (Grid 11) := box36653_6_gram131_rightRows.map Grid.ofRows
private theorem box36653_6_gram131_right_eq : splitChild? row36653Orientation.signs box36653_6_gram131_run0 0 0 5 8 (-120908491555489) true = box36653_6_gram131_right := by decide +kernel

private def box36653_6_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram131_left.bind (run row36653Orientation.signs 8 0x653053a8a365605265a853a8a68565828250))).map Grid.toRows)
private def box36653_6_gram132_run0 : Option (Grid 11) := box36653_6_gram132_run0Rows.map Grid.ofRows
private theorem box36653_6_gram132_run0_eq : (box36653_6_gram131_left.bind (run row36653Orientation.signs 8 0x653053a8a365605265a853a8a68565828250)) = box36653_6_gram132_run0 := by decide +kernel

private def box36653_6_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram132_run0.bind (run row36653Orientation.signs 1 0x6530))).map Grid.toRows)
private def box36653_6_gram132_run8 : Option (Grid 11) := box36653_6_gram132_run8Rows.map Grid.ofRows
private theorem box36653_6_gram132_run8_eq : (box36653_6_gram132_run0.bind (run row36653Orientation.signs 1 0x6530)) = box36653_6_gram132_run8 := by decide +kernel

private theorem box36653_6_gram132_run : box36653_6_gram131_left.bind (run row36653Orientation.signs 9 0x653053a8a365605265a853a8a68565828250) = box36653_6_gram132_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x653053a8a365605265a853a8a68565828250 box36653_6_gram132_run0_eq (box36653_6_gram132_run8_eq)

def box36653_6_gram132 : Tree 11 := .close 9 0x653053a8a365605265a853a8a68565828250
private theorem box36653_6_gram132_checked : box36653_6_gram132.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram131_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram132_run (by decide +kernel)

private def box36653_6_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram131_right.bind (run row36653Orientation.signs 8 0xa6536532a641532061203210a685a1653165618460536532a180325061205310321064a853a8a386a685a08560856582318082508150))).map Grid.toRows)
private def box36653_6_gram133_run0 : Option (Grid 11) := box36653_6_gram133_run0Rows.map Grid.ofRows
private theorem box36653_6_gram133_run0_eq : (box36653_6_gram131_right.bind (run row36653Orientation.signs 8 0xa6536532a641532061203210a685a1653165618460536532a180325061205310321064a853a8a386a685a08560856582318082508150)) = box36653_6_gram133_run0 := by decide +kernel

private def box36653_6_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram133_run0.bind (run row36653Orientation.signs 8 0xa6536532a641532061203210a685a1653165618460536532a180325061205310321064a853a8))).map Grid.toRows)
private def box36653_6_gram133_run8 : Option (Grid 11) := box36653_6_gram133_run8Rows.map Grid.ofRows
private theorem box36653_6_gram133_run8_eq : (box36653_6_gram133_run0.bind (run row36653Orientation.signs 8 0xa6536532a641532061203210a685a1653165618460536532a180325061205310321064a853a8)) = box36653_6_gram133_run8 := by decide +kernel

private def box36653_6_gram133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram133_run8.bind (run row36653Orientation.signs 8 0xa6536532a641532061203210a685a165316561846053))).map Grid.toRows)
private def box36653_6_gram133_run16 : Option (Grid 11) := box36653_6_gram133_run16Rows.map Grid.ofRows
private theorem box36653_6_gram133_run16_eq : (box36653_6_gram133_run8.bind (run row36653Orientation.signs 8 0xa6536532a641532061203210a685a165316561846053)) = box36653_6_gram133_run16 := by decide +kernel

private def box36653_6_gram133_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram133_run16.bind (run row36653Orientation.signs 3 0xa6536532a641))).map Grid.toRows)
private def box36653_6_gram133_run24 : Option (Grid 11) := box36653_6_gram133_run24Rows.map Grid.ofRows
private theorem box36653_6_gram133_run24_eq : (box36653_6_gram133_run16.bind (run row36653Orientation.signs 3 0xa6536532a641)) = box36653_6_gram133_run24 := by decide +kernel

private theorem box36653_6_gram133_run : box36653_6_gram131_right.bind (run row36653Orientation.signs 27 0xa6536532a641532061203210a685a1653165618460536532a180325061205310321064a853a8a386a685a08560856582318082508150) = box36653_6_gram133_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0xa6536532a641532061203210a685a1653165618460536532a180325061205310321064a853a8a386a685a08560856582318082508150 box36653_6_gram133_run0_eq (run_from_eq row36653Orientation.signs 8 11 0xa6536532a641532061203210a685a1653165618460536532a180325061205310321064a853a8 box36653_6_gram133_run8_eq (run_from_eq row36653Orientation.signs 8 3 0xa6536532a641532061203210a685a165316561846053 box36653_6_gram133_run16_eq (box36653_6_gram133_run24_eq)))

def box36653_6_gram133 : Tree 11 := .close 27 0xa6536532a641532061203210a685a1653165618460536532a180325061205310321064a853a8a386a685a08560856582318082508150
private theorem box36653_6_gram133_checked : box36653_6_gram133.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram131_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram133_run (by decide +kernel)

def box36653_6_gram131 : Tree 11 := .split 7 0x312053108210a052318081502150 5 8 (-120908491555489) box36653_6_gram132 box36653_6_gram133
private theorem box36653_6_gram131_checked : box36653_6_gram131.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram130_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram131_run box36653_6_gram131_left_eq box36653_6_gram131_right_eq box36653_6_gram132_checked box36653_6_gram133_checked

private def box36653_6_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram130_right.bind (run row36653Orientation.signs 4 0x5310821031808150))).map Grid.toRows)
private def box36653_6_gram134_run0 : Option (Grid 11) := box36653_6_gram134_run0Rows.map Grid.ofRows
private theorem box36653_6_gram134_run0_eq : (box36653_6_gram130_right.bind (run row36653Orientation.signs 4 0x5310821031808150)) = box36653_6_gram134_run0 := by decide +kernel

private theorem box36653_6_gram134_run : box36653_6_gram130_right.bind (run row36653Orientation.signs 4 0x5310821031808150) = box36653_6_gram134_run0 :=
  box36653_6_gram134_run0_eq

private def box36653_6_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram134_run0 0 0 5 8 (-120908491555489) false).map Grid.toRows)
private def box36653_6_gram134_left : Option (Grid 11) := box36653_6_gram134_leftRows.map Grid.ofRows
private theorem box36653_6_gram134_left_eq : splitChild? row36653Orientation.signs box36653_6_gram134_run0 0 0 5 8 (-120908491555489) false = box36653_6_gram134_left := by decide +kernel

private def box36653_6_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram134_run0 0 0 5 8 (-120908491555489) true).map Grid.toRows)
private def box36653_6_gram134_right : Option (Grid 11) := box36653_6_gram134_rightRows.map Grid.ofRows
private theorem box36653_6_gram134_right_eq : splitChild? row36653Orientation.signs box36653_6_gram134_run0 0 0 5 8 (-120908491555489) true = box36653_6_gram134_right := by decide +kernel

private def box36653_6_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram134_left.bind (run row36653Orientation.signs 8 0x635131606350615065306520612053a86085a3656184605265a864a853a8a386a685658282508150))).map Grid.toRows)
private def box36653_6_gram135_run0 : Option (Grid 11) := box36653_6_gram135_run0Rows.map Grid.ofRows
private theorem box36653_6_gram135_run0_eq : (box36653_6_gram134_left.bind (run row36653Orientation.signs 8 0x635131606350615065306520612053a86085a3656184605265a864a853a8a386a685658282508150)) = box36653_6_gram135_run0 := by decide +kernel

private def box36653_6_gram135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram135_run0.bind (run row36653Orientation.signs 8 0x635131606350615065306520612053a86085a36561846052))).map Grid.toRows)
private def box36653_6_gram135_run8 : Option (Grid 11) := box36653_6_gram135_run8Rows.map Grid.ofRows
private theorem box36653_6_gram135_run8_eq : (box36653_6_gram135_run0.bind (run row36653Orientation.signs 8 0x635131606350615065306520612053a86085a36561846052)) = box36653_6_gram135_run8 := by decide +kernel

private def box36653_6_gram135_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram135_run8.bind (run row36653Orientation.signs 4 0x6351316063506150))).map Grid.toRows)
private def box36653_6_gram135_run16 : Option (Grid 11) := box36653_6_gram135_run16Rows.map Grid.ofRows
private theorem box36653_6_gram135_run16_eq : (box36653_6_gram135_run8.bind (run row36653Orientation.signs 4 0x6351316063506150)) = box36653_6_gram135_run16 := by decide +kernel

private theorem box36653_6_gram135_run : box36653_6_gram134_left.bind (run row36653Orientation.signs 20 0x635131606350615065306520612053a86085a3656184605265a864a853a8a386a685658282508150) = box36653_6_gram135_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x635131606350615065306520612053a86085a3656184605265a864a853a8a386a685658282508150 box36653_6_gram135_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x635131606350615065306520612053a86085a36561846052 box36653_6_gram135_run8_eq (box36653_6_gram135_run16_eq))

def box36653_6_gram135 : Tree 11 := .close 20 0x635131606350615065306520612053a86085a3656184605265a864a853a8a386a685658282508150
private theorem box36653_6_gram135_checked : box36653_6_gram135.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram134_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram135_run (by decide +kernel)

private def box36653_6_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram134_right.bind (run row36653Orientation.signs 8 0x541054a640a6a685a0656532603240513250531053a854a6a685a365316561846532325061205310321064a853a8a386a6856582318082508150))).map Grid.toRows)
private def box36653_6_gram136_run0 : Option (Grid 11) := box36653_6_gram136_run0Rows.map Grid.ofRows
private theorem box36653_6_gram136_run0_eq : (box36653_6_gram134_right.bind (run row36653Orientation.signs 8 0x541054a640a6a685a0656532603240513250531053a854a6a685a365316561846532325061205310321064a853a8a386a6856582318082508150)) = box36653_6_gram136_run0 := by decide +kernel

private def box36653_6_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram136_run0.bind (run row36653Orientation.signs 8 0x541054a640a6a685a0656532603240513250531053a854a6a685a3653165618465323250612053103210))).map Grid.toRows)
private def box36653_6_gram136_run8 : Option (Grid 11) := box36653_6_gram136_run8Rows.map Grid.ofRows
private theorem box36653_6_gram136_run8_eq : (box36653_6_gram136_run0.bind (run row36653Orientation.signs 8 0x541054a640a6a685a0656532603240513250531053a854a6a685a3653165618465323250612053103210)) = box36653_6_gram136_run8 := by decide +kernel

private def box36653_6_gram136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram136_run8.bind (run row36653Orientation.signs 8 0x541054a640a6a685a0656532603240513250531053a854a6a685))).map Grid.toRows)
private def box36653_6_gram136_run16 : Option (Grid 11) := box36653_6_gram136_run16Rows.map Grid.ofRows
private theorem box36653_6_gram136_run16_eq : (box36653_6_gram136_run8.bind (run row36653Orientation.signs 8 0x541054a640a6a685a0656532603240513250531053a854a6a685)) = box36653_6_gram136_run16 := by decide +kernel

private def box36653_6_gram136_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram136_run16.bind (run row36653Orientation.signs 5 0x541054a640a6a685a065))).map Grid.toRows)
private def box36653_6_gram136_run24 : Option (Grid 11) := box36653_6_gram136_run24Rows.map Grid.ofRows
private theorem box36653_6_gram136_run24_eq : (box36653_6_gram136_run16.bind (run row36653Orientation.signs 5 0x541054a640a6a685a065)) = box36653_6_gram136_run24 := by decide +kernel

private theorem box36653_6_gram136_run : box36653_6_gram134_right.bind (run row36653Orientation.signs 29 0x541054a640a6a685a0656532603240513250531053a854a6a685a365316561846532325061205310321064a853a8a386a6856582318082508150) = box36653_6_gram136_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x541054a640a6a685a0656532603240513250531053a854a6a685a365316561846532325061205310321064a853a8a386a6856582318082508150 box36653_6_gram136_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x541054a640a6a685a0656532603240513250531053a854a6a685a3653165618465323250612053103210 box36653_6_gram136_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x541054a640a6a685a0656532603240513250531053a854a6a685 box36653_6_gram136_run16_eq (box36653_6_gram136_run24_eq)))

def box36653_6_gram136 : Tree 11 := .close 29 0x541054a640a6a685a0656532603240513250531053a854a6a685a365316561846532325061205310321064a853a8a386a6856582318082508150
private theorem box36653_6_gram136_checked : box36653_6_gram136.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram134_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram136_run (by decide +kernel)

def box36653_6_gram134 : Tree 11 := .split 4 0x5310821031808150 5 8 (-120908491555489) box36653_6_gram135 box36653_6_gram136
private theorem box36653_6_gram134_checked : box36653_6_gram134.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram130_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram134_run box36653_6_gram134_left_eq box36653_6_gram134_right_eq box36653_6_gram135_checked box36653_6_gram136_checked

def box36653_6_gram130 : Tree 11 := .split 1 0xa285 0 5 (120908491555488) box36653_6_gram131 box36653_6_gram134
private theorem box36653_6_gram130_checked : box36653_6_gram130.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram128_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram130_run box36653_6_gram130_left_eq box36653_6_gram130_right_eq box36653_6_gram131_checked box36653_6_gram134_checked

def box36653_6_gram128 : Tree 11 := .split 1 0xa083 5 8 (-146347924167766) box36653_6_gram129 box36653_6_gram130
private theorem box36653_6_gram128_checked : box36653_6_gram128.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram127_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram128_run box36653_6_gram128_left_eq box36653_6_gram128_right_eq box36653_6_gram129_checked box36653_6_gram130_checked

private def box36653_6_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram127_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_6_gram137_run0 : Option (Grid 11) := box36653_6_gram137_run0Rows.map Grid.ofRows
private theorem box36653_6_gram137_run0_eq : (box36653_6_gram127_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_6_gram137_run0 := by decide +kernel

private theorem box36653_6_gram137_run : box36653_6_gram127_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_6_gram137_run0 :=
  box36653_6_gram137_run0_eq

private def box36653_6_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram137_run0 0 0 5 8 (-146347924167766) false).map Grid.toRows)
private def box36653_6_gram137_left : Option (Grid 11) := box36653_6_gram137_leftRows.map Grid.ofRows
private theorem box36653_6_gram137_left_eq : splitChild? row36653Orientation.signs box36653_6_gram137_run0 0 0 5 8 (-146347924167766) false = box36653_6_gram137_left := by decide +kernel

private def box36653_6_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram137_run0 0 0 5 8 (-146347924167766) true).map Grid.toRows)
private def box36653_6_gram137_right : Option (Grid 11) := box36653_6_gram137_rightRows.map Grid.ofRows
private theorem box36653_6_gram137_right_eq : splitChild? row36653Orientation.signs box36653_6_gram137_run0 0 0 5 8 (-146347924167766) true = box36653_6_gram137_right := by decide +kernel

private def box36653_6_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram137_left.bind (run row36653Orientation.signs 7 0xa052a685a285605265a854a882a5))).map Grid.toRows)
private def box36653_6_gram138_run0 : Option (Grid 11) := box36653_6_gram138_run0Rows.map Grid.ofRows
private theorem box36653_6_gram138_run0_eq : (box36653_6_gram137_left.bind (run row36653Orientation.signs 7 0xa052a685a285605265a854a882a5)) = box36653_6_gram138_run0 := by decide +kernel

private theorem box36653_6_gram138_run : box36653_6_gram137_left.bind (run row36653Orientation.signs 7 0xa052a685a285605265a854a882a5) = box36653_6_gram138_run0 :=
  box36653_6_gram138_run0_eq

private def box36653_6_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram138_run0 0 0 0 5 (120908491555488) false).map Grid.toRows)
private def box36653_6_gram138_left : Option (Grid 11) := box36653_6_gram138_leftRows.map Grid.ofRows
private theorem box36653_6_gram138_left_eq : splitChild? row36653Orientation.signs box36653_6_gram138_run0 0 0 0 5 (120908491555488) false = box36653_6_gram138_left := by decide +kernel

private def box36653_6_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram138_run0 0 0 0 5 (120908491555488) true).map Grid.toRows)
private def box36653_6_gram138_right : Option (Grid 11) := box36653_6_gram138_rightRows.map Grid.ofRows
private theorem box36653_6_gram138_right_eq : splitChild? row36653Orientation.signs box36653_6_gram138_run0 0 0 0 5 (120908491555488) true = box36653_6_gram138_right := by decide +kernel

private def box36653_6_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram138_left.bind (run row36653Orientation.signs 6 0xa052a2858210405181502150))).map Grid.toRows)
private def box36653_6_gram139_run0 : Option (Grid 11) := box36653_6_gram139_run0Rows.map Grid.ofRows
private theorem box36653_6_gram139_run0_eq : (box36653_6_gram138_left.bind (run row36653Orientation.signs 6 0xa052a2858210405181502150)) = box36653_6_gram139_run0 := by decide +kernel

private theorem box36653_6_gram139_run : box36653_6_gram138_left.bind (run row36653Orientation.signs 6 0xa052a2858210405181502150) = box36653_6_gram139_run0 :=
  box36653_6_gram139_run0_eq

private def box36653_6_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram139_run0 0 0 0 8 (70029626330934) false).map Grid.toRows)
private def box36653_6_gram139_left : Option (Grid 11) := box36653_6_gram139_leftRows.map Grid.ofRows
private theorem box36653_6_gram139_left_eq : splitChild? row36653Orientation.signs box36653_6_gram139_run0 0 0 0 8 (70029626330934) false = box36653_6_gram139_left := by decide +kernel

private def box36653_6_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram139_run0 0 0 0 8 (70029626330934) true).map Grid.toRows)
private def box36653_6_gram139_right : Option (Grid 11) := box36653_6_gram139_rightRows.map Grid.ofRows
private theorem box36653_6_gram139_right_eq : splitChild? row36653Orientation.signs box36653_6_gram139_run0 0 0 0 8 (70029626330934) true = box36653_6_gram139_right := by decide +kernel

private def box36653_6_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram139_left.bind (run row36653Orientation.signs 7 0xa054a083a3605410408664a0a680))).map Grid.toRows)
private def box36653_6_gram140_run0 : Option (Grid 11) := box36653_6_gram140_run0Rows.map Grid.ofRows
private theorem box36653_6_gram140_run0_eq : (box36653_6_gram139_left.bind (run row36653Orientation.signs 7 0xa054a083a3605410408664a0a680)) = box36653_6_gram140_run0 := by decide +kernel

private theorem box36653_6_gram140_run : box36653_6_gram139_left.bind (run row36653Orientation.signs 7 0xa054a083a3605410408664a0a680) = box36653_6_gram140_run0 :=
  box36653_6_gram140_run0_eq

def box36653_6_gram140 : Tree 11 := .close 7 0xa054a083a3605410408664a0a680
private theorem box36653_6_gram140_checked : box36653_6_gram140.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram139_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram140_run (by decide +kernel)

private def box36653_6_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram139_right.bind (run row36653Orientation.signs 8 0xa054a083a3605410408664a0a680a054a052a285a0838210))).map Grid.toRows)
private def box36653_6_gram141_run0 : Option (Grid 11) := box36653_6_gram141_run0Rows.map Grid.ofRows
private theorem box36653_6_gram141_run0_eq : (box36653_6_gram139_right.bind (run row36653Orientation.signs 8 0xa054a083a3605410408664a0a680a054a052a285a0838210)) = box36653_6_gram141_run0 := by decide +kernel

private def box36653_6_gram141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram141_run0.bind (run row36653Orientation.signs 4 0xa054a083a3605410))).map Grid.toRows)
private def box36653_6_gram141_run8 : Option (Grid 11) := box36653_6_gram141_run8Rows.map Grid.ofRows
private theorem box36653_6_gram141_run8_eq : (box36653_6_gram141_run0.bind (run row36653Orientation.signs 4 0xa054a083a3605410)) = box36653_6_gram141_run8 := by decide +kernel

private theorem box36653_6_gram141_run : box36653_6_gram139_right.bind (run row36653Orientation.signs 12 0xa054a083a3605410408664a0a680a054a052a285a0838210) = box36653_6_gram141_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa054a083a3605410408664a0a680a054a052a285a0838210 box36653_6_gram141_run0_eq (box36653_6_gram141_run8_eq)

def box36653_6_gram141 : Tree 11 := .close 12 0xa054a083a3605410408664a0a680a054a052a285a0838210
private theorem box36653_6_gram141_checked : box36653_6_gram141.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram139_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram141_run (by decide +kernel)

def box36653_6_gram139 : Tree 11 := .split 6 0xa052a2858210405181502150 0 8 (70029626330934) box36653_6_gram140 box36653_6_gram141
private theorem box36653_6_gram139_checked : box36653_6_gram139.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram138_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram139_run box36653_6_gram139_left_eq box36653_6_gram139_right_eq box36653_6_gram140_checked box36653_6_gram141_checked

private def box36653_6_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram138_right.bind (run row36653Orientation.signs 8 0x65206510619491846084986464808140408664a0a685a083a360652060524051))).map Grid.toRows)
private def box36653_6_gram142_run0 : Option (Grid 11) := box36653_6_gram142_run0Rows.map Grid.ofRows
private theorem box36653_6_gram142_run0_eq : (box36653_6_gram138_right.bind (run row36653Orientation.signs 8 0x65206510619491846084986464808140408664a0a685a083a360652060524051)) = box36653_6_gram142_run0 := by decide +kernel

private def box36653_6_gram142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram142_run0.bind (run row36653Orientation.signs 8 0x65206510619491846084986464808140))).map Grid.toRows)
private def box36653_6_gram142_run8 : Option (Grid 11) := box36653_6_gram142_run8Rows.map Grid.ofRows
private theorem box36653_6_gram142_run8_eq : (box36653_6_gram142_run0.bind (run row36653Orientation.signs 8 0x65206510619491846084986464808140)) = box36653_6_gram142_run8 := by decide +kernel

private theorem box36653_6_gram142_run : box36653_6_gram138_right.bind (run row36653Orientation.signs 16 0x65206510619491846084986464808140408664a0a685a083a360652060524051) = box36653_6_gram142_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x65206510619491846084986464808140408664a0a685a083a360652060524051 box36653_6_gram142_run0_eq (box36653_6_gram142_run8_eq)

def box36653_6_gram142 : Tree 11 := .close 16 0x65206510619491846084986464808140408664a0a685a083a360652060524051
private theorem box36653_6_gram142_checked : box36653_6_gram142.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram138_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram142_run (by decide +kernel)

def box36653_6_gram138 : Tree 11 := .split 7 0xa052a685a285605265a854a882a5 0 5 (120908491555488) box36653_6_gram139 box36653_6_gram142
private theorem box36653_6_gram138_checked : box36653_6_gram138.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram137_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram138_run box36653_6_gram138_left_eq box36653_6_gram138_right_eq box36653_6_gram139_checked box36653_6_gram142_checked

private theorem box36653_6_gram143_run : box36653_6_gram137_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram137_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram137_right

private def box36653_6_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram137_right 0 0 0 5 (120908491555488) false).map Grid.toRows)
private def box36653_6_gram143_left : Option (Grid 11) := box36653_6_gram143_leftRows.map Grid.ofRows
private theorem box36653_6_gram143_left_eq : splitChild? row36653Orientation.signs box36653_6_gram137_right 0 0 0 5 (120908491555488) false = box36653_6_gram143_left := by decide +kernel

private def box36653_6_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram137_right 0 0 0 5 (120908491555488) true).map Grid.toRows)
private def box36653_6_gram143_right : Option (Grid 11) := box36653_6_gram143_rightRows.map Grid.ofRows
private theorem box36653_6_gram143_right_eq : splitChild? row36653Orientation.signs box36653_6_gram137_right 0 0 0 5 (120908491555488) true = box36653_6_gram143_right := by decide +kernel

private def box36653_6_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram143_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_6_gram144_run0 : Option (Grid 11) := box36653_6_gram144_run0Rows.map Grid.ofRows
private theorem box36653_6_gram144_run0_eq : (box36653_6_gram143_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_6_gram144_run0 := by decide +kernel

private theorem box36653_6_gram144_run : box36653_6_gram143_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_6_gram144_run0 :=
  box36653_6_gram144_run0_eq

private def box36653_6_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram144_run0 0 0 0 8 (70029626330934) false).map Grid.toRows)
private def box36653_6_gram144_left : Option (Grid 11) := box36653_6_gram144_leftRows.map Grid.ofRows
private theorem box36653_6_gram144_left_eq : splitChild? row36653Orientation.signs box36653_6_gram144_run0 0 0 0 8 (70029626330934) false = box36653_6_gram144_left := by decide +kernel

private def box36653_6_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram144_run0 0 0 0 8 (70029626330934) true).map Grid.toRows)
private def box36653_6_gram144_right : Option (Grid 11) := box36653_6_gram144_rightRows.map Grid.ofRows
private theorem box36653_6_gram144_right_eq : splitChild? row36653Orientation.signs box36653_6_gram144_run0 0 0 0 8 (70029626330934) true = box36653_6_gram144_right := by decide +kernel

private def box36653_6_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram144_left.bind (run row36653Orientation.signs 4 0x5310321031808150))).map Grid.toRows)
private def box36653_6_gram145_run0 : Option (Grid 11) := box36653_6_gram145_run0Rows.map Grid.ofRows
private theorem box36653_6_gram145_run0_eq : (box36653_6_gram144_left.bind (run row36653Orientation.signs 4 0x5310321031808150)) = box36653_6_gram145_run0 := by decide +kernel

private theorem box36653_6_gram145_run : box36653_6_gram144_left.bind (run row36653Orientation.signs 4 0x5310321031808150) = box36653_6_gram145_run0 :=
  box36653_6_gram145_run0_eq

private def box36653_6_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram145_run0 0 0 5 8 (-120908491555489) false).map Grid.toRows)
private def box36653_6_gram145_left : Option (Grid 11) := box36653_6_gram145_leftRows.map Grid.ofRows
private theorem box36653_6_gram145_left_eq : splitChild? row36653Orientation.signs box36653_6_gram145_run0 0 0 5 8 (-120908491555489) false = box36653_6_gram145_left := by decide +kernel

private def box36653_6_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram145_run0 0 0 5 8 (-120908491555489) true).map Grid.toRows)
private def box36653_6_gram145_right : Option (Grid 11) := box36653_6_gram145_rightRows.map Grid.ofRows
private theorem box36653_6_gram145_right_eq : splitChild? row36653Orientation.signs box36653_6_gram145_run0 0 0 5 8 (-120908491555489) true = box36653_6_gram145_right := by decide +kernel

private def box36653_6_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram145_left.bind (run row36653Orientation.signs 8 0xa085a083a362a052a685a28565828250))).map Grid.toRows)
private def box36653_6_gram146_run0 : Option (Grid 11) := box36653_6_gram146_run0Rows.map Grid.ofRows
private theorem box36653_6_gram146_run0_eq : (box36653_6_gram145_left.bind (run row36653Orientation.signs 8 0xa085a083a362a052a685a28565828250)) = box36653_6_gram146_run0 := by decide +kernel

private theorem box36653_6_gram146_run : box36653_6_gram145_left.bind (run row36653Orientation.signs 8 0xa085a083a362a052a685a28565828250) = box36653_6_gram146_run0 :=
  box36653_6_gram146_run0_eq

def box36653_6_gram146 : Tree 11 := .close 8 0xa085a083a362a052a685a28565828250
private theorem box36653_6_gram146_checked : box36653_6_gram146.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram145_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram146_run (by decide +kernel)

private def box36653_6_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram145_right.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250))).map Grid.toRows)
private def box36653_6_gram147_run0 : Option (Grid 11) := box36653_6_gram147_run0Rows.map Grid.ofRows
private theorem box36653_6_gram147_run0_eq : (box36653_6_gram145_right.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250)) = box36653_6_gram147_run0 := by decide +kernel

private theorem box36653_6_gram147_run : box36653_6_gram145_right.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250) = box36653_6_gram147_run0 :=
  box36653_6_gram147_run0_eq

def box36653_6_gram147 : Tree 11 := .close 7 0x853053a8a386a685658253808250
private theorem box36653_6_gram147_checked : box36653_6_gram147.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram145_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram147_run (by decide +kernel)

def box36653_6_gram145 : Tree 11 := .split 4 0x5310321031808150 5 8 (-120908491555489) box36653_6_gram146 box36653_6_gram147
private theorem box36653_6_gram145_checked : box36653_6_gram145.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram144_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram145_run box36653_6_gram145_left_eq box36653_6_gram145_right_eq box36653_6_gram146_checked box36653_6_gram147_checked

private def box36653_6_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram144_right.bind (run row36653Orientation.signs 2 0x82108150))).map Grid.toRows)
private def box36653_6_gram148_run0 : Option (Grid 11) := box36653_6_gram148_run0Rows.map Grid.ofRows
private theorem box36653_6_gram148_run0_eq : (box36653_6_gram144_right.bind (run row36653Orientation.signs 2 0x82108150)) = box36653_6_gram148_run0 := by decide +kernel

private theorem box36653_6_gram148_run : box36653_6_gram144_right.bind (run row36653Orientation.signs 2 0x82108150) = box36653_6_gram148_run0 :=
  box36653_6_gram148_run0_eq

private def box36653_6_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram148_run0 0 0 5 8 (-120908491555489) false).map Grid.toRows)
private def box36653_6_gram148_left : Option (Grid 11) := box36653_6_gram148_leftRows.map Grid.ofRows
private theorem box36653_6_gram148_left_eq : splitChild? row36653Orientation.signs box36653_6_gram148_run0 0 0 5 8 (-120908491555489) false = box36653_6_gram148_left := by decide +kernel

private def box36653_6_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram148_run0 0 0 5 8 (-120908491555489) true).map Grid.toRows)
private def box36653_6_gram148_right : Option (Grid 11) := box36653_6_gram148_rightRows.map Grid.ofRows
private theorem box36653_6_gram148_right_eq : splitChild? row36653Orientation.signs box36653_6_gram148_run0 0 0 5 8 (-120908491555489) true = box36653_6_gram148_right := by decide +kernel

private def box36653_6_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram148_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a386a6856582a052821065a8a2858150))).map Grid.toRows)
private def box36653_6_gram149_run0 : Option (Grid 11) := box36653_6_gram149_run0Rows.map Grid.ofRows
private theorem box36653_6_gram149_run0_eq : (box36653_6_gram148_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a386a6856582a052821065a8a2858150)) = box36653_6_gram149_run0 := by decide +kernel

private def box36653_6_gram149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram149_run0.bind (run row36653Orientation.signs 3 0x80a5a085a083))).map Grid.toRows)
private def box36653_6_gram149_run8 : Option (Grid 11) := box36653_6_gram149_run8Rows.map Grid.ofRows
private theorem box36653_6_gram149_run8_eq : (box36653_6_gram149_run0.bind (run row36653Orientation.signs 3 0x80a5a085a083)) = box36653_6_gram149_run8 := by decide +kernel

private theorem box36653_6_gram149_run : box36653_6_gram148_left.bind (run row36653Orientation.signs 11 0x80a5a085a083a386a6856582a052821065a8a2858150) = box36653_6_gram149_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80a5a085a083a386a6856582a052821065a8a2858150 box36653_6_gram149_run0_eq (box36653_6_gram149_run8_eq)

def box36653_6_gram149 : Tree 11 := .close 11 0x80a5a085a083a386a6856582a052821065a8a2858150
private theorem box36653_6_gram149_checked : box36653_6_gram149.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram148_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram149_run (by decide +kernel)

private def box36653_6_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram148_right.bind (run row36653Orientation.signs 8 0x80a5a085a083a052a386a685a28565828250))).map Grid.toRows)
private def box36653_6_gram150_run0 : Option (Grid 11) := box36653_6_gram150_run0Rows.map Grid.ofRows
private theorem box36653_6_gram150_run0_eq : (box36653_6_gram148_right.bind (run row36653Orientation.signs 8 0x80a5a085a083a052a386a685a28565828250)) = box36653_6_gram150_run0 := by decide +kernel

private def box36653_6_gram150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram150_run0.bind (run row36653Orientation.signs 1 0x80a5))).map Grid.toRows)
private def box36653_6_gram150_run8 : Option (Grid 11) := box36653_6_gram150_run8Rows.map Grid.ofRows
private theorem box36653_6_gram150_run8_eq : (box36653_6_gram150_run0.bind (run row36653Orientation.signs 1 0x80a5)) = box36653_6_gram150_run8 := by decide +kernel

private theorem box36653_6_gram150_run : box36653_6_gram148_right.bind (run row36653Orientation.signs 9 0x80a5a085a083a052a386a685a28565828250) = box36653_6_gram150_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x80a5a085a083a052a386a685a28565828250 box36653_6_gram150_run0_eq (box36653_6_gram150_run8_eq)

def box36653_6_gram150 : Tree 11 := .close 9 0x80a5a085a083a052a386a685a28565828250
private theorem box36653_6_gram150_checked : box36653_6_gram150.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram148_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram150_run (by decide +kernel)

def box36653_6_gram148 : Tree 11 := .split 2 0x82108150 5 8 (-120908491555489) box36653_6_gram149 box36653_6_gram150
private theorem box36653_6_gram148_checked : box36653_6_gram148.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram144_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram148_run box36653_6_gram148_left_eq box36653_6_gram148_right_eq box36653_6_gram149_checked box36653_6_gram150_checked

def box36653_6_gram144 : Tree 11 := .split 1 0x2150 0 8 (70029626330934) box36653_6_gram145 box36653_6_gram148
private theorem box36653_6_gram144_checked : box36653_6_gram144.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram143_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram144_run box36653_6_gram144_left_eq box36653_6_gram144_right_eq box36653_6_gram145_checked box36653_6_gram148_checked

private def box36653_6_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram143_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_6_gram151_run0 : Option (Grid 11) := box36653_6_gram151_run0Rows.map Grid.ofRows
private theorem box36653_6_gram151_run0_eq : (box36653_6_gram143_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_6_gram151_run0 := by decide +kernel

private theorem box36653_6_gram151_run : box36653_6_gram143_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_6_gram151_run0 :=
  box36653_6_gram151_run0_eq

private def box36653_6_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram151_run0 0 0 0 8 (70029626330934) false).map Grid.toRows)
private def box36653_6_gram151_left : Option (Grid 11) := box36653_6_gram151_leftRows.map Grid.ofRows
private theorem box36653_6_gram151_left_eq : splitChild? row36653Orientation.signs box36653_6_gram151_run0 0 0 0 8 (70029626330934) false = box36653_6_gram151_left := by decide +kernel

private def box36653_6_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram151_run0 0 0 0 8 (70029626330934) true).map Grid.toRows)
private def box36653_6_gram151_right : Option (Grid 11) := box36653_6_gram151_rightRows.map Grid.ofRows
private theorem box36653_6_gram151_right_eq : splitChild? row36653Orientation.signs box36653_6_gram151_run0 0 0 0 8 (70029626330934) true = box36653_6_gram151_right := by decide +kernel

private def box36653_6_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram151_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_6_gram152_run0 : Option (Grid 11) := box36653_6_gram152_run0Rows.map Grid.ofRows
private theorem box36653_6_gram152_run0_eq : (box36653_6_gram151_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_6_gram152_run0 := by decide +kernel

private theorem box36653_6_gram152_run : box36653_6_gram151_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_6_gram152_run0 :=
  box36653_6_gram152_run0_eq

private def box36653_6_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram152_run0 0 0 5 8 (-120908491555489) false).map Grid.toRows)
private def box36653_6_gram152_left : Option (Grid 11) := box36653_6_gram152_leftRows.map Grid.ofRows
private theorem box36653_6_gram152_left_eq : splitChild? row36653Orientation.signs box36653_6_gram152_run0 0 0 5 8 (-120908491555489) false = box36653_6_gram152_left := by decide +kernel

private def box36653_6_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram152_run0 0 0 5 8 (-120908491555489) true).map Grid.toRows)
private def box36653_6_gram152_right : Option (Grid 11) := box36653_6_gram152_rightRows.map Grid.ofRows
private theorem box36653_6_gram152_right_eq : splitChild? row36653Orientation.signs box36653_6_gram152_run0 0 0 5 8 (-120908491555489) true = box36653_6_gram152_right := by decide +kernel

private def box36653_6_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram152_left.bind (run row36653Orientation.signs 8 0x608580536052653153803160531053a8618464a0a36031606120a6856184a052605265a864a8a685a2856582318082508150))).map Grid.toRows)
private def box36653_6_gram153_run0 : Option (Grid 11) := box36653_6_gram153_run0Rows.map Grid.ofRows
private theorem box36653_6_gram153_run0_eq : (box36653_6_gram152_left.bind (run row36653Orientation.signs 8 0x608580536052653153803160531053a8618464a0a36031606120a6856184a052605265a864a8a685a2856582318082508150)) = box36653_6_gram153_run0 := by decide +kernel

private def box36653_6_gram153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram153_run0.bind (run row36653Orientation.signs 8 0x608580536052653153803160531053a8618464a0a36031606120a6856184a0526052))).map Grid.toRows)
private def box36653_6_gram153_run8 : Option (Grid 11) := box36653_6_gram153_run8Rows.map Grid.ofRows
private theorem box36653_6_gram153_run8_eq : (box36653_6_gram153_run0.bind (run row36653Orientation.signs 8 0x608580536052653153803160531053a8618464a0a36031606120a6856184a0526052)) = box36653_6_gram153_run8 := by decide +kernel

private def box36653_6_gram153_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram153_run8.bind (run row36653Orientation.signs 8 0x608580536052653153803160531053a86184))).map Grid.toRows)
private def box36653_6_gram153_run16 : Option (Grid 11) := box36653_6_gram153_run16Rows.map Grid.ofRows
private theorem box36653_6_gram153_run16_eq : (box36653_6_gram153_run8.bind (run row36653Orientation.signs 8 0x608580536052653153803160531053a86184)) = box36653_6_gram153_run16 := by decide +kernel

private def box36653_6_gram153_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram153_run16.bind (run row36653Orientation.signs 1 0x6085))).map Grid.toRows)
private def box36653_6_gram153_run24 : Option (Grid 11) := box36653_6_gram153_run24Rows.map Grid.ofRows
private theorem box36653_6_gram153_run24_eq : (box36653_6_gram153_run16.bind (run row36653Orientation.signs 1 0x6085)) = box36653_6_gram153_run24 := by decide +kernel

private theorem box36653_6_gram153_run : box36653_6_gram152_left.bind (run row36653Orientation.signs 25 0x608580536052653153803160531053a8618464a0a36031606120a6856184a052605265a864a8a685a2856582318082508150) = box36653_6_gram153_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x608580536052653153803160531053a8618464a0a36031606120a6856184a052605265a864a8a685a2856582318082508150 box36653_6_gram153_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x608580536052653153803160531053a8618464a0a36031606120a6856184a0526052 box36653_6_gram153_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x608580536052653153803160531053a86184 box36653_6_gram153_run16_eq (box36653_6_gram153_run24_eq)))

def box36653_6_gram153 : Tree 11 := .close 25 0x608580536052653153803160531053a8618464a0a36031606120a6856184a052605265a864a8a685a2856582318082508150
private theorem box36653_6_gram153_checked : box36653_6_gram153.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram152_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram153_run (by decide +kernel)

private def box36653_6_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram152_right.bind (run row36653Orientation.signs 8 0x80a5a085a083a052a386a685a28565828250))).map Grid.toRows)
private def box36653_6_gram154_run0 : Option (Grid 11) := box36653_6_gram154_run0Rows.map Grid.ofRows
private theorem box36653_6_gram154_run0_eq : (box36653_6_gram152_right.bind (run row36653Orientation.signs 8 0x80a5a085a083a052a386a685a28565828250)) = box36653_6_gram154_run0 := by decide +kernel

private def box36653_6_gram154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram154_run0.bind (run row36653Orientation.signs 1 0x80a5))).map Grid.toRows)
private def box36653_6_gram154_run8 : Option (Grid 11) := box36653_6_gram154_run8Rows.map Grid.ofRows
private theorem box36653_6_gram154_run8_eq : (box36653_6_gram154_run0.bind (run row36653Orientation.signs 1 0x80a5)) = box36653_6_gram154_run8 := by decide +kernel

private theorem box36653_6_gram154_run : box36653_6_gram152_right.bind (run row36653Orientation.signs 9 0x80a5a085a083a052a386a685a28565828250) = box36653_6_gram154_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x80a5a085a083a052a386a685a28565828250 box36653_6_gram154_run0_eq (box36653_6_gram154_run8_eq)

def box36653_6_gram154 : Tree 11 := .close 9 0x80a5a085a083a052a386a685a28565828250
private theorem box36653_6_gram154_checked : box36653_6_gram154.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram152_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram154_run (by decide +kernel)

def box36653_6_gram152 : Tree 11 := .split 1 0xa083 5 8 (-120908491555489) box36653_6_gram153 box36653_6_gram154
private theorem box36653_6_gram152_checked : box36653_6_gram152.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram151_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram152_run box36653_6_gram152_left_eq box36653_6_gram152_right_eq box36653_6_gram153_checked box36653_6_gram154_checked

private theorem box36653_6_gram155_run : box36653_6_gram151_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram151_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram151_right

private def box36653_6_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram151_right 0 0 5 8 (-120908491555489) false).map Grid.toRows)
private def box36653_6_gram155_left : Option (Grid 11) := box36653_6_gram155_leftRows.map Grid.ofRows
private theorem box36653_6_gram155_left_eq : splitChild? row36653Orientation.signs box36653_6_gram151_right 0 0 5 8 (-120908491555489) false = box36653_6_gram155_left := by decide +kernel

private def box36653_6_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram151_right 0 0 5 8 (-120908491555489) true).map Grid.toRows)
private def box36653_6_gram155_right : Option (Grid 11) := box36653_6_gram155_rightRows.map Grid.ofRows
private theorem box36653_6_gram155_right_eq : splitChild? row36653Orientation.signs box36653_6_gram151_right 0 0 5 8 (-120908491555489) true = box36653_6_gram155_right := by decide +kernel

private def box36653_6_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram155_left.bind (run row36653Orientation.signs 8 0x64a0a052a685a2856152605265a831808150))).map Grid.toRows)
private def box36653_6_gram156_run0 : Option (Grid 11) := box36653_6_gram156_run0Rows.map Grid.ofRows
private theorem box36653_6_gram156_run0_eq : (box36653_6_gram155_left.bind (run row36653Orientation.signs 8 0x64a0a052a685a2856152605265a831808150)) = box36653_6_gram156_run0 := by decide +kernel

private def box36653_6_gram156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram156_run0.bind (run row36653Orientation.signs 1 0x64a0))).map Grid.toRows)
private def box36653_6_gram156_run8 : Option (Grid 11) := box36653_6_gram156_run8Rows.map Grid.ofRows
private theorem box36653_6_gram156_run8_eq : (box36653_6_gram156_run0.bind (run row36653Orientation.signs 1 0x64a0)) = box36653_6_gram156_run8 := by decide +kernel

private theorem box36653_6_gram156_run : box36653_6_gram155_left.bind (run row36653Orientation.signs 9 0x64a0a052a685a2856152605265a831808150) = box36653_6_gram156_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x64a0a052a685a2856152605265a831808150 box36653_6_gram156_run0_eq (box36653_6_gram156_run8_eq)

private def box36653_6_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram156_run8 0 0 0 5 (133628207861626) false).map Grid.toRows)
private def box36653_6_gram156_left : Option (Grid 11) := box36653_6_gram156_leftRows.map Grid.ofRows
private theorem box36653_6_gram156_left_eq : splitChild? row36653Orientation.signs box36653_6_gram156_run8 0 0 0 5 (133628207861626) false = box36653_6_gram156_left := by decide +kernel

private def box36653_6_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram156_run8 0 0 0 5 (133628207861626) true).map Grid.toRows)
private def box36653_6_gram156_right : Option (Grid 11) := box36653_6_gram156_rightRows.map Grid.ofRows
private theorem box36653_6_gram156_right_eq : splitChild? row36653Orientation.signs box36653_6_gram156_run8 0 0 0 5 (133628207861626) true = box36653_6_gram156_right := by decide +kernel

private def box36653_6_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram156_left.bind (run row36653Orientation.signs 8 0x30a8a085a365a06565826510821053a8a386a68561846582538053608250815021505310))).map Grid.toRows)
private def box36653_6_gram157_run0 : Option (Grid 11) := box36653_6_gram157_run0Rows.map Grid.ofRows
private theorem box36653_6_gram157_run0_eq : (box36653_6_gram156_left.bind (run row36653Orientation.signs 8 0x30a8a085a365a06565826510821053a8a386a68561846582538053608250815021505310)) = box36653_6_gram157_run0 := by decide +kernel

private def box36653_6_gram157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram157_run0.bind (run row36653Orientation.signs 8 0x30a8a085a365a06565826510821053a8a386a685))).map Grid.toRows)
private def box36653_6_gram157_run8 : Option (Grid 11) := box36653_6_gram157_run8Rows.map Grid.ofRows
private theorem box36653_6_gram157_run8_eq : (box36653_6_gram157_run0.bind (run row36653Orientation.signs 8 0x30a8a085a365a06565826510821053a8a386a685)) = box36653_6_gram157_run8 := by decide +kernel

private def box36653_6_gram157_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram157_run8.bind (run row36653Orientation.signs 2 0x30a8a085))).map Grid.toRows)
private def box36653_6_gram157_run16 : Option (Grid 11) := box36653_6_gram157_run16Rows.map Grid.ofRows
private theorem box36653_6_gram157_run16_eq : (box36653_6_gram157_run8.bind (run row36653Orientation.signs 2 0x30a8a085)) = box36653_6_gram157_run16 := by decide +kernel

private theorem box36653_6_gram157_run : box36653_6_gram156_left.bind (run row36653Orientation.signs 18 0x30a8a085a365a06565826510821053a8a386a68561846582538053608250815021505310) = box36653_6_gram157_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x30a8a085a365a06565826510821053a8a386a68561846582538053608250815021505310 box36653_6_gram157_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x30a8a085a365a06565826510821053a8a386a685 box36653_6_gram157_run8_eq (box36653_6_gram157_run16_eq))

def box36653_6_gram157 : Tree 11 := .close 18 0x30a8a085a365a06565826510821053a8a386a68561846582538053608250815021505310
private theorem box36653_6_gram157_checked : box36653_6_gram157.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram156_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram157_run (by decide +kernel)

private def box36653_6_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram156_right.bind (run row36653Orientation.signs 8 0x4086605264a065106184605240518150))).map Grid.toRows)
private def box36653_6_gram158_run0 : Option (Grid 11) := box36653_6_gram158_run0Rows.map Grid.ofRows
private theorem box36653_6_gram158_run0_eq : (box36653_6_gram156_right.bind (run row36653Orientation.signs 8 0x4086605264a065106184605240518150)) = box36653_6_gram158_run0 := by decide +kernel

private theorem box36653_6_gram158_run : box36653_6_gram156_right.bind (run row36653Orientation.signs 8 0x4086605264a065106184605240518150) = box36653_6_gram158_run0 :=
  box36653_6_gram158_run0_eq

def box36653_6_gram158 : Tree 11 := .close 8 0x4086605264a065106184605240518150
private theorem box36653_6_gram158_checked : box36653_6_gram158.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram156_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram158_run (by decide +kernel)

def box36653_6_gram156 : Tree 11 := .split 9 0x64a0a052a685a2856152605265a831808150 0 5 (133628207861626) box36653_6_gram157 box36653_6_gram158
private theorem box36653_6_gram156_checked : box36653_6_gram156.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram155_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram156_run box36653_6_gram156_left_eq box36653_6_gram156_right_eq box36653_6_gram157_checked box36653_6_gram158_checked

private def box36653_6_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram155_right.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a05253805310a285318082508150))).map Grid.toRows)
private def box36653_6_gram159_run0 : Option (Grid 11) := box36653_6_gram159_run0Rows.map Grid.ofRows
private theorem box36653_6_gram159_run0_eq : (box36653_6_gram155_right.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a05253805310a285318082508150)) = box36653_6_gram159_run0 := by decide +kernel

private def box36653_6_gram159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram159_run0.bind (run row36653Orientation.signs 3 0x80a5a083a350))).map Grid.toRows)
private def box36653_6_gram159_run8 : Option (Grid 11) := box36653_6_gram159_run8Rows.map Grid.ofRows
private theorem box36653_6_gram159_run8_eq : (box36653_6_gram159_run0.bind (run row36653Orientation.signs 3 0x80a5a083a350)) = box36653_6_gram159_run8 := by decide +kernel

private theorem box36653_6_gram159_run : box36653_6_gram155_right.bind (run row36653Orientation.signs 11 0x80a5a083a350a085a05253805310a285318082508150) = box36653_6_gram159_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80a5a083a350a085a05253805310a285318082508150 box36653_6_gram159_run0_eq (box36653_6_gram159_run8_eq)

def box36653_6_gram159 : Tree 11 := .close 11 0x80a5a083a350a085a05253805310a285318082508150
private theorem box36653_6_gram159_checked : box36653_6_gram159.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram155_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram159_run (by decide +kernel)

def box36653_6_gram155 : Tree 11 := .split 0 0x0 5 8 (-120908491555489) box36653_6_gram156 box36653_6_gram159
private theorem box36653_6_gram155_checked : box36653_6_gram155.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram151_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram155_run box36653_6_gram155_left_eq box36653_6_gram155_right_eq box36653_6_gram156_checked box36653_6_gram159_checked

def box36653_6_gram151 : Tree 11 := .split 2 0x40512150 0 8 (70029626330934) box36653_6_gram152 box36653_6_gram155
private theorem box36653_6_gram151_checked : box36653_6_gram151.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram143_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram151_run box36653_6_gram151_left_eq box36653_6_gram151_right_eq box36653_6_gram152_checked box36653_6_gram155_checked

def box36653_6_gram143 : Tree 11 := .split 0 0x0 0 5 (120908491555488) box36653_6_gram144 box36653_6_gram151
private theorem box36653_6_gram143_checked : box36653_6_gram143.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram137_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram143_run box36653_6_gram143_left_eq box36653_6_gram143_right_eq box36653_6_gram144_checked box36653_6_gram151_checked

def box36653_6_gram137 : Tree 11 := .split 1 0xa083 5 8 (-146347924167766) box36653_6_gram138 box36653_6_gram143
private theorem box36653_6_gram137_checked : box36653_6_gram137.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram127_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram137_run box36653_6_gram137_left_eq box36653_6_gram137_right_eq box36653_6_gram138_checked box36653_6_gram143_checked

def box36653_6_gram127 : Tree 11 := .split 1 0x2150 0 8 (44590193718657) box36653_6_gram128 box36653_6_gram137
theorem box36653_6_gram127_checked : box36653_6_gram127.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram126_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram127_run box36653_6_gram127_left_eq box36653_6_gram127_right_eq box36653_6_gram128_checked box36653_6_gram137_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

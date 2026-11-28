module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box02.Bounds

/-! # Gram checks for row 36653 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_2_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram104_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_2_gram130_run0 : Option (Grid 11) := box36653_2_gram130_run0Rows.map Grid.ofRows
private theorem box36653_2_gram130_run0_eq : (box36653_2_gram104_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_2_gram130_run0 := by decide +kernel

private theorem box36653_2_gram130_run : box36653_2_gram104_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_2_gram130_run0 :=
  box36653_2_gram130_run0_eq

private def box36653_2_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram130_run0 0 0 0 8 (40569534647557) false).map Grid.toRows)
private def box36653_2_gram130_left : Option (Grid 11) := box36653_2_gram130_leftRows.map Grid.ofRows
private theorem box36653_2_gram130_left_eq : splitChild? row36653Orientation.signs box36653_2_gram130_run0 0 0 0 8 (40569534647557) false = box36653_2_gram130_left := by decide +kernel

private def box36653_2_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram130_run0 0 0 0 8 (40569534647557) true).map Grid.toRows)
private def box36653_2_gram130_right : Option (Grid 11) := box36653_2_gram130_rightRows.map Grid.ofRows
private theorem box36653_2_gram130_right_eq : splitChild? row36653Orientation.signs box36653_2_gram130_run0 0 0 0 8 (40569534647557) true = box36653_2_gram130_right := by decide +kernel

private def box36653_2_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram130_left.bind (run row36653Orientation.signs 1 0x6083))).map Grid.toRows)
private def box36653_2_gram131_run0 : Option (Grid 11) := box36653_2_gram131_run0Rows.map Grid.ofRows
private theorem box36653_2_gram131_run0_eq : (box36653_2_gram130_left.bind (run row36653Orientation.signs 1 0x6083)) = box36653_2_gram131_run0 := by decide +kernel

private theorem box36653_2_gram131_run : box36653_2_gram130_left.bind (run row36653Orientation.signs 1 0x6083) = box36653_2_gram131_run0 :=
  box36653_2_gram131_run0_eq

private def box36653_2_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram131_run0 0 0 5 8 (-143861397634744) false).map Grid.toRows)
private def box36653_2_gram131_left : Option (Grid 11) := box36653_2_gram131_leftRows.map Grid.ofRows
private theorem box36653_2_gram131_left_eq : splitChild? row36653Orientation.signs box36653_2_gram131_run0 0 0 5 8 (-143861397634744) false = box36653_2_gram131_left := by decide +kernel

private def box36653_2_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram131_run0 0 0 5 8 (-143861397634744) true).map Grid.toRows)
private def box36653_2_gram131_right : Option (Grid 11) := box36653_2_gram131_rightRows.map Grid.ofRows
private theorem box36653_2_gram131_right_eq : splitChild? row36653Orientation.signs box36653_2_gram131_run0 0 0 5 8 (-143861397634744) true = box36653_2_gram131_right := by decide +kernel

private def box36653_2_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram131_left.bind (run row36653Orientation.signs 8 0x6540643065205410408664a5a68580636052652050626052405165a854a8))).map Grid.toRows)
private def box36653_2_gram132_run0 : Option (Grid 11) := box36653_2_gram132_run0Rows.map Grid.ofRows
private theorem box36653_2_gram132_run0_eq : (box36653_2_gram131_left.bind (run row36653Orientation.signs 8 0x6540643065205410408664a5a68580636052652050626052405165a854a8)) = box36653_2_gram132_run0 := by decide +kernel

private def box36653_2_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram132_run0.bind (run row36653Orientation.signs 7 0x6540643065205410408664a5a685))).map Grid.toRows)
private def box36653_2_gram132_run8 : Option (Grid 11) := box36653_2_gram132_run8Rows.map Grid.ofRows
private theorem box36653_2_gram132_run8_eq : (box36653_2_gram132_run0.bind (run row36653Orientation.signs 7 0x6540643065205410408664a5a685)) = box36653_2_gram132_run8 := by decide +kernel

private theorem box36653_2_gram132_run : box36653_2_gram131_left.bind (run row36653Orientation.signs 15 0x6540643065205410408664a5a68580636052652050626052405165a854a8) = box36653_2_gram132_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x6540643065205410408664a5a68580636052652050626052405165a854a8 box36653_2_gram132_run0_eq (box36653_2_gram132_run8_eq)

def box36653_2_gram132 : Tree 11 := .close 15 0x6540643065205410408664a5a68580636052652050626052405165a854a8
private theorem box36653_2_gram132_checked : box36653_2_gram132.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram131_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram132_run (by decide +kernel)

private def box36653_2_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram131_right.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_2_gram133_run0 : Option (Grid 11) := box36653_2_gram133_run0Rows.map Grid.ofRows
private theorem box36653_2_gram133_run0_eq : (box36653_2_gram131_right.bind (run row36653Orientation.signs 1 0xa285)) = box36653_2_gram133_run0 := by decide +kernel

private theorem box36653_2_gram133_run : box36653_2_gram131_right.bind (run row36653Orientation.signs 1 0xa285) = box36653_2_gram133_run0 :=
  box36653_2_gram133_run0_eq

private def box36653_2_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram133_run0 0 0 0 5 (169684363381540) false).map Grid.toRows)
private def box36653_2_gram133_left : Option (Grid 11) := box36653_2_gram133_leftRows.map Grid.ofRows
private theorem box36653_2_gram133_left_eq : splitChild? row36653Orientation.signs box36653_2_gram133_run0 0 0 0 5 (169684363381540) false = box36653_2_gram133_left := by decide +kernel

private def box36653_2_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram133_run0 0 0 0 5 (169684363381540) true).map Grid.toRows)
private def box36653_2_gram133_right : Option (Grid 11) := box36653_2_gram133_rightRows.map Grid.ofRows
private theorem box36653_2_gram133_right_eq : splitChild? row36653Orientation.signs box36653_2_gram133_run0 0 0 0 5 (169684363381540) true = box36653_2_gram133_right := by decide +kernel

private def box36653_2_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram133_left.bind (run row36653Orientation.signs 2 0x60522150))).map Grid.toRows)
private def box36653_2_gram134_run0 : Option (Grid 11) := box36653_2_gram134_run0Rows.map Grid.ofRows
private theorem box36653_2_gram134_run0_eq : (box36653_2_gram133_left.bind (run row36653Orientation.signs 2 0x60522150)) = box36653_2_gram134_run0 := by decide +kernel

private theorem box36653_2_gram134_run : box36653_2_gram133_left.bind (run row36653Orientation.signs 2 0x60522150) = box36653_2_gram134_run0 :=
  box36653_2_gram134_run0_eq

private def box36653_2_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram134_run0 0 0 0 8 (14746568900760) false).map Grid.toRows)
private def box36653_2_gram134_left : Option (Grid 11) := box36653_2_gram134_leftRows.map Grid.ofRows
private theorem box36653_2_gram134_left_eq : splitChild? row36653Orientation.signs box36653_2_gram134_run0 0 0 0 8 (14746568900760) false = box36653_2_gram134_left := by decide +kernel

private def box36653_2_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram134_run0 0 0 0 8 (14746568900760) true).map Grid.toRows)
private def box36653_2_gram134_right : Option (Grid 11) := box36653_2_gram134_rightRows.map Grid.ofRows
private theorem box36653_2_gram134_right_eq : splitChild? row36653Orientation.signs box36653_2_gram134_run0 0 0 0 8 (14746568900760) true = box36653_2_gram134_right := by decide +kernel

private def box36653_2_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram134_left.bind (run row36653Orientation.signs 8 0x421042862186408681a561a5a16560a46184a164605265326132405164a0a680325053a854a6a685a085a3656184a0526052652061205310321064a8a286a685a08360836582318082508150))).map Grid.toRows)
private def box36653_2_gram135_run0 : Option (Grid 11) := box36653_2_gram135_run0Rows.map Grid.ofRows
private theorem box36653_2_gram135_run0_eq : (box36653_2_gram134_left.bind (run row36653Orientation.signs 8 0x421042862186408681a561a5a16560a46184a164605265326132405164a0a680325053a854a6a685a085a3656184a0526052652061205310321064a8a286a685a08360836582318082508150)) = box36653_2_gram135_run0 := by decide +kernel

private def box36653_2_gram135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram135_run0.bind (run row36653Orientation.signs 8 0x421042862186408681a561a5a16560a46184a164605265326132405164a0a680325053a854a6a685a085a3656184a0526052652061205310321064a8))).map Grid.toRows)
private def box36653_2_gram135_run8 : Option (Grid 11) := box36653_2_gram135_run8Rows.map Grid.ofRows
private theorem box36653_2_gram135_run8_eq : (box36653_2_gram135_run0.bind (run row36653Orientation.signs 8 0x421042862186408681a561a5a16560a46184a164605265326132405164a0a680325053a854a6a685a085a3656184a0526052652061205310321064a8)) = box36653_2_gram135_run8 := by decide +kernel

private def box36653_2_gram135_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram135_run8.bind (run row36653Orientation.signs 8 0x421042862186408681a561a5a16560a46184a164605265326132405164a0a680325053a854a6a685a085a365))).map Grid.toRows)
private def box36653_2_gram135_run16 : Option (Grid 11) := box36653_2_gram135_run16Rows.map Grid.ofRows
private theorem box36653_2_gram135_run16_eq : (box36653_2_gram135_run8.bind (run row36653Orientation.signs 8 0x421042862186408681a561a5a16560a46184a164605265326132405164a0a680325053a854a6a685a085a365)) = box36653_2_gram135_run16 := by decide +kernel

private def box36653_2_gram135_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram135_run16.bind (run row36653Orientation.signs 8 0x421042862186408681a561a5a16560a46184a1646052653261324051))).map Grid.toRows)
private def box36653_2_gram135_run24 : Option (Grid 11) := box36653_2_gram135_run24Rows.map Grid.ofRows
private theorem box36653_2_gram135_run24_eq : (box36653_2_gram135_run16.bind (run row36653Orientation.signs 8 0x421042862186408681a561a5a16560a46184a1646052653261324051)) = box36653_2_gram135_run24 := by decide +kernel

private def box36653_2_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram135_run24.bind (run row36653Orientation.signs 6 0x421042862186408681a561a5))).map Grid.toRows)
private def box36653_2_gram135_run32 : Option (Grid 11) := box36653_2_gram135_run32Rows.map Grid.ofRows
private theorem box36653_2_gram135_run32_eq : (box36653_2_gram135_run24.bind (run row36653Orientation.signs 6 0x421042862186408681a561a5)) = box36653_2_gram135_run32 := by decide +kernel

private theorem box36653_2_gram135_run : box36653_2_gram134_left.bind (run row36653Orientation.signs 38 0x421042862186408681a561a5a16560a46184a164605265326132405164a0a680325053a854a6a685a085a3656184a0526052652061205310321064a8a286a685a08360836582318082508150) = box36653_2_gram135_run32 :=
  run_from_eq row36653Orientation.signs 8 30 0x421042862186408681a561a5a16560a46184a164605265326132405164a0a680325053a854a6a685a085a3656184a0526052652061205310321064a8a286a685a08360836582318082508150 box36653_2_gram135_run0_eq (run_from_eq row36653Orientation.signs 8 22 0x421042862186408681a561a5a16560a46184a164605265326132405164a0a680325053a854a6a685a085a3656184a0526052652061205310321064a8 box36653_2_gram135_run8_eq (run_from_eq row36653Orientation.signs 8 14 0x421042862186408681a561a5a16560a46184a164605265326132405164a0a680325053a854a6a685a085a365 box36653_2_gram135_run16_eq (run_from_eq row36653Orientation.signs 8 6 0x421042862186408681a561a5a16560a46184a1646052653261324051 box36653_2_gram135_run24_eq (box36653_2_gram135_run32_eq))))

def box36653_2_gram135 : Tree 11 := .close 38 0x421042862186408681a561a5a16560a46184a164605265326132405164a0a680325053a854a6a685a085a3656184a0526052652061205310321064a8a286a685a08360836582318082508150
private theorem box36653_2_gram135_checked : box36653_2_gram135.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram134_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram135_run (by decide +kernel)

private def box36653_2_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram134_right.bind (run row36653Orientation.signs 8 0x531064a8a685a0836582318082508150))).map Grid.toRows)
private def box36653_2_gram136_run0 : Option (Grid 11) := box36653_2_gram136_run0Rows.map Grid.ofRows
private theorem box36653_2_gram136_run0_eq : (box36653_2_gram134_right.bind (run row36653Orientation.signs 8 0x531064a8a685a0836582318082508150)) = box36653_2_gram136_run0 := by decide +kernel

private theorem box36653_2_gram136_run : box36653_2_gram134_right.bind (run row36653Orientation.signs 8 0x531064a8a685a0836582318082508150) = box36653_2_gram136_run0 :=
  box36653_2_gram136_run0_eq

private def box36653_2_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram136_run0 0 0 5 8 (-118038431887948) false).map Grid.toRows)
private def box36653_2_gram136_left : Option (Grid 11) := box36653_2_gram136_leftRows.map Grid.ofRows
private theorem box36653_2_gram136_left_eq : splitChild? row36653Orientation.signs box36653_2_gram136_run0 0 0 5 8 (-118038431887948) false = box36653_2_gram136_left := by decide +kernel

private def box36653_2_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram136_run0 0 0 5 8 (-118038431887948) true).map Grid.toRows)
private def box36653_2_gram136_right : Option (Grid 11) := box36653_2_gram136_rightRows.map Grid.ofRows
private theorem box36653_2_gram136_right_eq : splitChild? row36653Orientation.signs box36653_2_gram136_run0 0 0 5 8 (-118038431887948) true = box36653_2_gram136_right := by decide +kernel

private def box36653_2_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram136_left.bind (run row36653Orientation.signs 8 0x6530652053a8a36560a4a063a0526052405165a8a386a685a28565828250))).map Grid.toRows)
private def box36653_2_gram137_run0 : Option (Grid 11) := box36653_2_gram137_run0Rows.map Grid.ofRows
private theorem box36653_2_gram137_run0_eq : (box36653_2_gram136_left.bind (run row36653Orientation.signs 8 0x6530652053a8a36560a4a063a0526052405165a8a386a685a28565828250)) = box36653_2_gram137_run0 := by decide +kernel

private def box36653_2_gram137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram137_run0.bind (run row36653Orientation.signs 7 0x6530652053a8a36560a4a063a052))).map Grid.toRows)
private def box36653_2_gram137_run8 : Option (Grid 11) := box36653_2_gram137_run8Rows.map Grid.ofRows
private theorem box36653_2_gram137_run8_eq : (box36653_2_gram137_run0.bind (run row36653Orientation.signs 7 0x6530652053a8a36560a4a063a052)) = box36653_2_gram137_run8 := by decide +kernel

private theorem box36653_2_gram137_run : box36653_2_gram136_left.bind (run row36653Orientation.signs 15 0x6530652053a8a36560a4a063a0526052405165a8a386a685a28565828250) = box36653_2_gram137_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x6530652053a8a36560a4a063a0526052405165a8a386a685a28565828250 box36653_2_gram137_run0_eq (box36653_2_gram137_run8_eq)

def box36653_2_gram137 : Tree 11 := .close 15 0x6530652053a8a36560a4a063a0526052405165a8a386a685a28565828250
private theorem box36653_2_gram137_checked : box36653_2_gram137.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram136_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram137_run (by decide +kernel)

private def box36653_2_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram136_right.bind (run row36653Orientation.signs 8 0x10a5a085a1656184a164a0836453a362a0526532613254a1438032506120321053a8a685a285a185a365618465824081538082508150))).map Grid.toRows)
private def box36653_2_gram138_run0 : Option (Grid 11) := box36653_2_gram138_run0Rows.map Grid.ofRows
private theorem box36653_2_gram138_run0_eq : (box36653_2_gram136_right.bind (run row36653Orientation.signs 8 0x10a5a085a1656184a164a0836453a362a0526532613254a1438032506120321053a8a685a285a185a365618465824081538082508150)) = box36653_2_gram138_run0 := by decide +kernel

private def box36653_2_gram138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram138_run0.bind (run row36653Orientation.signs 8 0x10a5a085a1656184a164a0836453a362a0526532613254a1438032506120321053a8a685a285))).map Grid.toRows)
private def box36653_2_gram138_run8 : Option (Grid 11) := box36653_2_gram138_run8Rows.map Grid.ofRows
private theorem box36653_2_gram138_run8_eq : (box36653_2_gram138_run0.bind (run row36653Orientation.signs 8 0x10a5a085a1656184a164a0836453a362a0526532613254a1438032506120321053a8a685a285)) = box36653_2_gram138_run8 := by decide +kernel

private def box36653_2_gram138_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram138_run8.bind (run row36653Orientation.signs 8 0x10a5a085a1656184a164a0836453a362a05265326132))).map Grid.toRows)
private def box36653_2_gram138_run16 : Option (Grid 11) := box36653_2_gram138_run16Rows.map Grid.ofRows
private theorem box36653_2_gram138_run16_eq : (box36653_2_gram138_run8.bind (run row36653Orientation.signs 8 0x10a5a085a1656184a164a0836453a362a05265326132)) = box36653_2_gram138_run16 := by decide +kernel

private def box36653_2_gram138_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram138_run16.bind (run row36653Orientation.signs 3 0x10a5a085a165))).map Grid.toRows)
private def box36653_2_gram138_run24 : Option (Grid 11) := box36653_2_gram138_run24Rows.map Grid.ofRows
private theorem box36653_2_gram138_run24_eq : (box36653_2_gram138_run16.bind (run row36653Orientation.signs 3 0x10a5a085a165)) = box36653_2_gram138_run24 := by decide +kernel

private theorem box36653_2_gram138_run : box36653_2_gram136_right.bind (run row36653Orientation.signs 27 0x10a5a085a1656184a164a0836453a362a0526532613254a1438032506120321053a8a685a285a185a365618465824081538082508150) = box36653_2_gram138_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x10a5a085a1656184a164a0836453a362a0526532613254a1438032506120321053a8a685a285a185a365618465824081538082508150 box36653_2_gram138_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x10a5a085a1656184a164a0836453a362a0526532613254a1438032506120321053a8a685a285 box36653_2_gram138_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x10a5a085a1656184a164a0836453a362a05265326132 box36653_2_gram138_run16_eq (box36653_2_gram138_run24_eq)))

def box36653_2_gram138 : Tree 11 := .close 27 0x10a5a085a1656184a164a0836453a362a0526532613254a1438032506120321053a8a685a285a185a365618465824081538082508150
private theorem box36653_2_gram138_checked : box36653_2_gram138.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram136_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram138_run (by decide +kernel)

def box36653_2_gram136 : Tree 11 := .split 8 0x531064a8a685a0836582318082508150 5 8 (-118038431887948) box36653_2_gram137 box36653_2_gram138
private theorem box36653_2_gram136_checked : box36653_2_gram136.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram134_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram136_run box36653_2_gram136_left_eq box36653_2_gram136_right_eq box36653_2_gram137_checked box36653_2_gram138_checked

def box36653_2_gram134 : Tree 11 := .split 2 0x60522150 0 8 (14746568900760) box36653_2_gram135 box36653_2_gram136
private theorem box36653_2_gram134_checked : box36653_2_gram134.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram133_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram134_run box36653_2_gram134_left_eq box36653_2_gram134_right_eq box36653_2_gram135_checked box36653_2_gram136_checked

private def box36653_2_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram133_right.bind (run row36653Orientation.signs 6 0x605265206052652060522150))).map Grid.toRows)
private def box36653_2_gram139_run0 : Option (Grid 11) := box36653_2_gram139_run0Rows.map Grid.ofRows
private theorem box36653_2_gram139_run0_eq : (box36653_2_gram133_right.bind (run row36653Orientation.signs 6 0x605265206052652060522150)) = box36653_2_gram139_run0 := by decide +kernel

private theorem box36653_2_gram139_run : box36653_2_gram133_right.bind (run row36653Orientation.signs 6 0x605265206052652060522150) = box36653_2_gram139_run0 :=
  box36653_2_gram139_run0_eq

private def box36653_2_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram139_run0 0 0 0 8 (14746568900760) false).map Grid.toRows)
private def box36653_2_gram139_left : Option (Grid 11) := box36653_2_gram139_leftRows.map Grid.ofRows
private theorem box36653_2_gram139_left_eq : splitChild? row36653Orientation.signs box36653_2_gram139_run0 0 0 0 8 (14746568900760) false = box36653_2_gram139_left := by decide +kernel

private def box36653_2_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram139_run0 0 0 0 8 (14746568900760) true).map Grid.toRows)
private def box36653_2_gram139_right : Option (Grid 11) := box36653_2_gram139_rightRows.map Grid.ofRows
private theorem box36653_2_gram139_right_eq : splitChild? row36653Orientation.signs box36653_2_gram139_run0 0 0 0 8 (14746568900760) true = box36653_2_gram139_right := by decide +kernel

private def box36653_2_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram139_left.bind (run row36653Orientation.signs 8 0x541054a6408660a4405164a0a68054a6a685a085a06260526520a685a083608365828250))).map Grid.toRows)
private def box36653_2_gram140_run0 : Option (Grid 11) := box36653_2_gram140_run0Rows.map Grid.ofRows
private theorem box36653_2_gram140_run0_eq : (box36653_2_gram139_left.bind (run row36653Orientation.signs 8 0x541054a6408660a4405164a0a68054a6a685a085a06260526520a685a083608365828250)) = box36653_2_gram140_run0 := by decide +kernel

private def box36653_2_gram140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram140_run0.bind (run row36653Orientation.signs 8 0x541054a6408660a4405164a0a68054a6a685a085))).map Grid.toRows)
private def box36653_2_gram140_run8 : Option (Grid 11) := box36653_2_gram140_run8Rows.map Grid.ofRows
private theorem box36653_2_gram140_run8_eq : (box36653_2_gram140_run0.bind (run row36653Orientation.signs 8 0x541054a6408660a4405164a0a68054a6a685a085)) = box36653_2_gram140_run8 := by decide +kernel

private def box36653_2_gram140_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram140_run8.bind (run row36653Orientation.signs 2 0x541054a6))).map Grid.toRows)
private def box36653_2_gram140_run16 : Option (Grid 11) := box36653_2_gram140_run16Rows.map Grid.ofRows
private theorem box36653_2_gram140_run16_eq : (box36653_2_gram140_run8.bind (run row36653Orientation.signs 2 0x541054a6)) = box36653_2_gram140_run16 := by decide +kernel

private theorem box36653_2_gram140_run : box36653_2_gram139_left.bind (run row36653Orientation.signs 18 0x541054a6408660a4405164a0a68054a6a685a085a06260526520a685a083608365828250) = box36653_2_gram140_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x541054a6408660a4405164a0a68054a6a685a085a06260526520a685a083608365828250 box36653_2_gram140_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x541054a6408660a4405164a0a68054a6a685a085 box36653_2_gram140_run8_eq (box36653_2_gram140_run16_eq))

def box36653_2_gram140 : Tree 11 := .close 18 0x541054a6408660a4405164a0a68054a6a685a085a06260526520a685a083608365828250
private theorem box36653_2_gram140_checked : box36653_2_gram140.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram139_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram140_run (by decide +kernel)

private def box36653_2_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram139_right.bind (run row36653Orientation.signs 2 0xa0836520))).map Grid.toRows)
private def box36653_2_gram141_run0 : Option (Grid 11) := box36653_2_gram141_run0Rows.map Grid.ofRows
private theorem box36653_2_gram141_run0_eq : (box36653_2_gram139_right.bind (run row36653Orientation.signs 2 0xa0836520)) = box36653_2_gram141_run0 := by decide +kernel

private theorem box36653_2_gram141_run : box36653_2_gram139_right.bind (run row36653Orientation.signs 2 0xa0836520) = box36653_2_gram141_run0 :=
  box36653_2_gram141_run0_eq

private def box36653_2_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram141_run0 0 0 5 8 (-118038431887948) false).map Grid.toRows)
private def box36653_2_gram141_left : Option (Grid 11) := box36653_2_gram141_leftRows.map Grid.ofRows
private theorem box36653_2_gram141_left_eq : splitChild? row36653Orientation.signs box36653_2_gram141_run0 0 0 5 8 (-118038431887948) false = box36653_2_gram141_left := by decide +kernel

private def box36653_2_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram141_run0 0 0 5 8 (-118038431887948) true).map Grid.toRows)
private def box36653_2_gram141_right : Option (Grid 11) := box36653_2_gram141_rightRows.map Grid.ofRows
private theorem box36653_2_gram141_right_eq : splitChild? row36653Orientation.signs box36653_2_gram141_run0 0 0 5 8 (-118038431887948) true = box36653_2_gram141_right := by decide +kernel

private def box36653_2_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram141_left.bind (run row36653Orientation.signs 8 0x408660846052405164a0a6806520541040a6a685a0626052405165a854a8a685a285))).map Grid.toRows)
private def box36653_2_gram142_run0 : Option (Grid 11) := box36653_2_gram142_run0Rows.map Grid.ofRows
private theorem box36653_2_gram142_run0_eq : (box36653_2_gram141_left.bind (run row36653Orientation.signs 8 0x408660846052405164a0a6806520541040a6a685a0626052405165a854a8a685a285)) = box36653_2_gram142_run0 := by decide +kernel

private def box36653_2_gram142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram142_run0.bind (run row36653Orientation.signs 8 0x408660846052405164a0a6806520541040a6))).map Grid.toRows)
private def box36653_2_gram142_run8 : Option (Grid 11) := box36653_2_gram142_run8Rows.map Grid.ofRows
private theorem box36653_2_gram142_run8_eq : (box36653_2_gram142_run0.bind (run row36653Orientation.signs 8 0x408660846052405164a0a6806520541040a6)) = box36653_2_gram142_run8 := by decide +kernel

private def box36653_2_gram142_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram142_run8.bind (run row36653Orientation.signs 1 0x4086))).map Grid.toRows)
private def box36653_2_gram142_run16 : Option (Grid 11) := box36653_2_gram142_run16Rows.map Grid.ofRows
private theorem box36653_2_gram142_run16_eq : (box36653_2_gram142_run8.bind (run row36653Orientation.signs 1 0x4086)) = box36653_2_gram142_run16 := by decide +kernel

private theorem box36653_2_gram142_run : box36653_2_gram141_left.bind (run row36653Orientation.signs 17 0x408660846052405164a0a6806520541040a6a685a0626052405165a854a8a685a285) = box36653_2_gram142_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x408660846052405164a0a6806520541040a6a685a0626052405165a854a8a685a285 box36653_2_gram142_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x408660846052405164a0a6806520541040a6 box36653_2_gram142_run8_eq (box36653_2_gram142_run16_eq))

def box36653_2_gram142 : Tree 11 := .close 17 0x408660846052405164a0a6806520541040a6a685a0626052405165a854a8a685a285
private theorem box36653_2_gram142_checked : box36653_2_gram142.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram141_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram142_run (by decide +kernel)

private def box36653_2_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram141_right.bind (run row36653Orientation.signs 8 0xa16565a461848162a14242a06480a1808140652061205410421040a6428660a46184a083405164a0a680a085a365a083a052605254a153805310a386a685a285a1856582318082508150))).map Grid.toRows)
private def box36653_2_gram143_run0 : Option (Grid 11) := box36653_2_gram143_run0Rows.map Grid.ofRows
private theorem box36653_2_gram143_run0_eq : (box36653_2_gram141_right.bind (run row36653Orientation.signs 8 0xa16565a461848162a14242a06480a1808140652061205410421040a6428660a46184a083405164a0a680a085a365a083a052605254a153805310a386a685a285a1856582318082508150)) = box36653_2_gram143_run0 := by decide +kernel

private def box36653_2_gram143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram143_run0.bind (run row36653Orientation.signs 8 0xa16565a461848162a14242a06480a1808140652061205410421040a6428660a46184a083405164a0a680a085a365a083a052605254a153805310))).map Grid.toRows)
private def box36653_2_gram143_run8 : Option (Grid 11) := box36653_2_gram143_run8Rows.map Grid.ofRows
private theorem box36653_2_gram143_run8_eq : (box36653_2_gram143_run0.bind (run row36653Orientation.signs 8 0xa16565a461848162a14242a06480a1808140652061205410421040a6428660a46184a083405164a0a680a085a365a083a052605254a153805310)) = box36653_2_gram143_run8 := by decide +kernel

private def box36653_2_gram143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram143_run8.bind (run row36653Orientation.signs 8 0xa16565a461848162a14242a06480a1808140652061205410421040a6428660a46184a083405164a0a680))).map Grid.toRows)
private def box36653_2_gram143_run16 : Option (Grid 11) := box36653_2_gram143_run16Rows.map Grid.ofRows
private theorem box36653_2_gram143_run16_eq : (box36653_2_gram143_run8.bind (run row36653Orientation.signs 8 0xa16565a461848162a14242a06480a1808140652061205410421040a6428660a46184a083405164a0a680)) = box36653_2_gram143_run16 := by decide +kernel

private def box36653_2_gram143_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram143_run16.bind (run row36653Orientation.signs 8 0xa16565a461848162a14242a06480a18081406520612054104210))).map Grid.toRows)
private def box36653_2_gram143_run24 : Option (Grid 11) := box36653_2_gram143_run24Rows.map Grid.ofRows
private theorem box36653_2_gram143_run24_eq : (box36653_2_gram143_run16.bind (run row36653Orientation.signs 8 0xa16565a461848162a14242a06480a18081406520612054104210)) = box36653_2_gram143_run24 := by decide +kernel

private def box36653_2_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram143_run24.bind (run row36653Orientation.signs 5 0xa16565a461848162a142))).map Grid.toRows)
private def box36653_2_gram143_run32 : Option (Grid 11) := box36653_2_gram143_run32Rows.map Grid.ofRows
private theorem box36653_2_gram143_run32_eq : (box36653_2_gram143_run24.bind (run row36653Orientation.signs 5 0xa16565a461848162a142)) = box36653_2_gram143_run32 := by decide +kernel

private theorem box36653_2_gram143_run : box36653_2_gram141_right.bind (run row36653Orientation.signs 37 0xa16565a461848162a14242a06480a1808140652061205410421040a6428660a46184a083405164a0a680a085a365a083a052605254a153805310a386a685a285a1856582318082508150) = box36653_2_gram143_run32 :=
  run_from_eq row36653Orientation.signs 8 29 0xa16565a461848162a14242a06480a1808140652061205410421040a6428660a46184a083405164a0a680a085a365a083a052605254a153805310a386a685a285a1856582318082508150 box36653_2_gram143_run0_eq (run_from_eq row36653Orientation.signs 8 21 0xa16565a461848162a14242a06480a1808140652061205410421040a6428660a46184a083405164a0a680a085a365a083a052605254a153805310 box36653_2_gram143_run8_eq (run_from_eq row36653Orientation.signs 8 13 0xa16565a461848162a14242a06480a1808140652061205410421040a6428660a46184a083405164a0a680 box36653_2_gram143_run16_eq (run_from_eq row36653Orientation.signs 8 5 0xa16565a461848162a14242a06480a18081406520612054104210 box36653_2_gram143_run24_eq (box36653_2_gram143_run32_eq))))

def box36653_2_gram143 : Tree 11 := .close 37 0xa16565a461848162a14242a06480a1808140652061205410421040a6428660a46184a083405164a0a680a085a365a083a052605254a153805310a386a685a285a1856582318082508150
private theorem box36653_2_gram143_checked : box36653_2_gram143.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram141_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram143_run (by decide +kernel)

def box36653_2_gram141 : Tree 11 := .split 2 0xa0836520 5 8 (-118038431887948) box36653_2_gram142 box36653_2_gram143
private theorem box36653_2_gram141_checked : box36653_2_gram141.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram139_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram141_run box36653_2_gram141_left_eq box36653_2_gram141_right_eq box36653_2_gram142_checked box36653_2_gram143_checked

def box36653_2_gram139 : Tree 11 := .split 6 0x605265206052652060522150 0 8 (14746568900760) box36653_2_gram140 box36653_2_gram141
private theorem box36653_2_gram139_checked : box36653_2_gram139.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram133_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram139_run box36653_2_gram139_left_eq box36653_2_gram139_right_eq box36653_2_gram140_checked box36653_2_gram141_checked

def box36653_2_gram133 : Tree 11 := .split 1 0xa285 0 5 (169684363381540) box36653_2_gram134 box36653_2_gram139
private theorem box36653_2_gram133_checked : box36653_2_gram133.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram131_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram133_run box36653_2_gram133_left_eq box36653_2_gram133_right_eq box36653_2_gram134_checked box36653_2_gram139_checked

def box36653_2_gram131 : Tree 11 := .split 1 0x6083 5 8 (-143861397634744) box36653_2_gram132 box36653_2_gram133
private theorem box36653_2_gram131_checked : box36653_2_gram131.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram130_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram131_run box36653_2_gram131_left_eq box36653_2_gram131_right_eq box36653_2_gram132_checked box36653_2_gram133_checked

private def box36653_2_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram130_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_2_gram144_run0 : Option (Grid 11) := box36653_2_gram144_run0Rows.map Grid.ofRows
private theorem box36653_2_gram144_run0_eq : (box36653_2_gram130_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_2_gram144_run0 := by decide +kernel

private theorem box36653_2_gram144_run : box36653_2_gram130_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_2_gram144_run0 :=
  box36653_2_gram144_run0_eq

private def box36653_2_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram144_run0 0 0 5 8 (-143861397634744) false).map Grid.toRows)
private def box36653_2_gram144_left : Option (Grid 11) := box36653_2_gram144_leftRows.map Grid.ofRows
private theorem box36653_2_gram144_left_eq : splitChild? row36653Orientation.signs box36653_2_gram144_run0 0 0 5 8 (-143861397634744) false = box36653_2_gram144_left := by decide +kernel

private def box36653_2_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram144_run0 0 0 5 8 (-143861397634744) true).map Grid.toRows)
private def box36653_2_gram144_right : Option (Grid 11) := box36653_2_gram144_rightRows.map Grid.ofRows
private theorem box36653_2_gram144_right_eq : splitChild? row36653Orientation.signs box36653_2_gram144_run0 0 0 5 8 (-143861397634744) true = box36653_2_gram144_right := by decide +kernel

private def box36653_2_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram144_left.bind (run row36653Orientation.signs 8 0x60526520a052605243806520a2856052405165a854a882a5))).map Grid.toRows)
private def box36653_2_gram145_run0 : Option (Grid 11) := box36653_2_gram145_run0Rows.map Grid.ofRows
private theorem box36653_2_gram145_run0_eq : (box36653_2_gram144_left.bind (run row36653Orientation.signs 8 0x60526520a052605243806520a2856052405165a854a882a5)) = box36653_2_gram145_run0 := by decide +kernel

private def box36653_2_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram145_run0.bind (run row36653Orientation.signs 4 0x60526520a0526052))).map Grid.toRows)
private def box36653_2_gram145_run8 : Option (Grid 11) := box36653_2_gram145_run8Rows.map Grid.ofRows
private theorem box36653_2_gram145_run8_eq : (box36653_2_gram145_run0.bind (run row36653Orientation.signs 4 0x60526520a0526052)) = box36653_2_gram145_run8 := by decide +kernel

private theorem box36653_2_gram145_run : box36653_2_gram144_left.bind (run row36653Orientation.signs 12 0x60526520a052605243806520a2856052405165a854a882a5) = box36653_2_gram145_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x60526520a052605243806520a2856052405165a854a882a5 box36653_2_gram145_run0_eq (box36653_2_gram145_run8_eq)

private def box36653_2_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram145_run8 0 0 0 5 (169684363381540) false).map Grid.toRows)
private def box36653_2_gram145_left : Option (Grid 11) := box36653_2_gram145_leftRows.map Grid.ofRows
private theorem box36653_2_gram145_left_eq : splitChild? row36653Orientation.signs box36653_2_gram145_run8 0 0 0 5 (169684363381540) false = box36653_2_gram145_left := by decide +kernel

private def box36653_2_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram145_run8 0 0 0 5 (169684363381540) true).map Grid.toRows)
private def box36653_2_gram145_right : Option (Grid 11) := box36653_2_gram145_rightRows.map Grid.ofRows
private theorem box36653_2_gram145_right_eq : splitChild? row36653Orientation.signs box36653_2_gram145_run8 0 0 0 5 (169684363381540) true = box36653_2_gram145_right := by decide +kernel

private def box36653_2_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram145_left.bind (run row36653Orientation.signs 7 0x4086643040a6a685a05260526520))).map Grid.toRows)
private def box36653_2_gram146_run0 : Option (Grid 11) := box36653_2_gram146_run0Rows.map Grid.ofRows
private theorem box36653_2_gram146_run0_eq : (box36653_2_gram145_left.bind (run row36653Orientation.signs 7 0x4086643040a6a685a05260526520)) = box36653_2_gram146_run0 := by decide +kernel

private theorem box36653_2_gram146_run : box36653_2_gram145_left.bind (run row36653Orientation.signs 7 0x4086643040a6a685a05260526520) = box36653_2_gram146_run0 :=
  box36653_2_gram146_run0_eq

def box36653_2_gram146 : Tree 11 := .close 7 0x4086643040a6a685a05260526520
private theorem box36653_2_gram146_checked : box36653_2_gram146.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram145_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram146_run (by decide +kernel)

private def box36653_2_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram145_right.bind (run row36653Orientation.signs 8 0x60848064605264806430652040a6a6854085605240516520))).map Grid.toRows)
private def box36653_2_gram147_run0 : Option (Grid 11) := box36653_2_gram147_run0Rows.map Grid.ofRows
private theorem box36653_2_gram147_run0_eq : (box36653_2_gram145_right.bind (run row36653Orientation.signs 8 0x60848064605264806430652040a6a6854085605240516520)) = box36653_2_gram147_run0 := by decide +kernel

private def box36653_2_gram147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram147_run0.bind (run row36653Orientation.signs 4 0x6084806460526480))).map Grid.toRows)
private def box36653_2_gram147_run8 : Option (Grid 11) := box36653_2_gram147_run8Rows.map Grid.ofRows
private theorem box36653_2_gram147_run8_eq : (box36653_2_gram147_run0.bind (run row36653Orientation.signs 4 0x6084806460526480)) = box36653_2_gram147_run8 := by decide +kernel

private theorem box36653_2_gram147_run : box36653_2_gram145_right.bind (run row36653Orientation.signs 12 0x60848064605264806430652040a6a6854085605240516520) = box36653_2_gram147_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x60848064605264806430652040a6a6854085605240516520 box36653_2_gram147_run0_eq (box36653_2_gram147_run8_eq)

def box36653_2_gram147 : Tree 11 := .close 12 0x60848064605264806430652040a6a6854085605240516520
private theorem box36653_2_gram147_checked : box36653_2_gram147.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram145_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram147_run (by decide +kernel)

def box36653_2_gram145 : Tree 11 := .split 12 0x60526520a052605243806520a2856052405165a854a882a5 0 5 (169684363381540) box36653_2_gram146 box36653_2_gram147
private theorem box36653_2_gram145_checked : box36653_2_gram145.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram144_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram145_run box36653_2_gram145_left_eq box36653_2_gram145_right_eq box36653_2_gram146_checked box36653_2_gram147_checked

private theorem box36653_2_gram148_run : box36653_2_gram144_right.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram144_right :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram144_right

private def box36653_2_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram144_right 0 0 0 5 (169684363381540) false).map Grid.toRows)
private def box36653_2_gram148_left : Option (Grid 11) := box36653_2_gram148_leftRows.map Grid.ofRows
private theorem box36653_2_gram148_left_eq : splitChild? row36653Orientation.signs box36653_2_gram144_right 0 0 0 5 (169684363381540) false = box36653_2_gram148_left := by decide +kernel

private def box36653_2_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram144_right 0 0 0 5 (169684363381540) true).map Grid.toRows)
private def box36653_2_gram148_right : Option (Grid 11) := box36653_2_gram148_rightRows.map Grid.ofRows
private theorem box36653_2_gram148_right_eq : splitChild? row36653Orientation.signs box36653_2_gram144_right 0 0 0 5 (169684363381540) true = box36653_2_gram148_right := by decide +kernel

private def box36653_2_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram148_left.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_2_gram149_run0 : Option (Grid 11) := box36653_2_gram149_run0Rows.map Grid.ofRows
private theorem box36653_2_gram149_run0_eq : (box36653_2_gram148_left.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_2_gram149_run0 := by decide +kernel

private theorem box36653_2_gram149_run : box36653_2_gram148_left.bind (run row36653Orientation.signs 2 0x40512150) = box36653_2_gram149_run0 :=
  box36653_2_gram149_run0_eq

private def box36653_2_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram149_run0 0 0 0 8 (66392500394353) false).map Grid.toRows)
private def box36653_2_gram149_left : Option (Grid 11) := box36653_2_gram149_leftRows.map Grid.ofRows
private theorem box36653_2_gram149_left_eq : splitChild? row36653Orientation.signs box36653_2_gram149_run0 0 0 0 8 (66392500394353) false = box36653_2_gram149_left := by decide +kernel

private def box36653_2_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram149_run0 0 0 0 8 (66392500394353) true).map Grid.toRows)
private def box36653_2_gram149_right : Option (Grid 11) := box36653_2_gram149_rightRows.map Grid.ofRows
private theorem box36653_2_gram149_right_eq : splitChild? row36653Orientation.signs box36653_2_gram149_run0 0 0 0 8 (66392500394353) true = box36653_2_gram149_right := by decide +kernel

private def box36653_2_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram149_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_2_gram150_run0 : Option (Grid 11) := box36653_2_gram150_run0Rows.map Grid.ofRows
private theorem box36653_2_gram150_run0_eq : (box36653_2_gram149_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_2_gram150_run0 := by decide +kernel

private theorem box36653_2_gram150_run : box36653_2_gram149_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_2_gram150_run0 :=
  box36653_2_gram150_run0_eq

private def box36653_2_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram150_run0 0 0 5 8 (-118038431887948) false).map Grid.toRows)
private def box36653_2_gram150_left : Option (Grid 11) := box36653_2_gram150_leftRows.map Grid.ofRows
private theorem box36653_2_gram150_left_eq : splitChild? row36653Orientation.signs box36653_2_gram150_run0 0 0 5 8 (-118038431887948) false = box36653_2_gram150_left := by decide +kernel

private def box36653_2_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram150_run0 0 0 5 8 (-118038431887948) true).map Grid.toRows)
private def box36653_2_gram150_right : Option (Grid 11) := box36653_2_gram150_rightRows.map Grid.ofRows
private theorem box36653_2_gram150_right_eq : splitChild? row36653Orientation.signs box36653_2_gram150_run0 0 0 5 8 (-118038431887948) true = box36653_2_gram150_right := by decide +kernel

private def box36653_2_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram150_left.bind (run row36653Orientation.signs 8 0x4086608460526431438031606120651040a6a6856184605264a065206120a685a0526052405165a854a8a2856582318082508150))).map Grid.toRows)
private def box36653_2_gram151_run0 : Option (Grid 11) := box36653_2_gram151_run0Rows.map Grid.ofRows
private theorem box36653_2_gram151_run0_eq : (box36653_2_gram150_left.bind (run row36653Orientation.signs 8 0x4086608460526431438031606120651040a6a6856184605264a065206120a685a0526052405165a854a8a2856582318082508150)) = box36653_2_gram151_run0 := by decide +kernel

private def box36653_2_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram151_run0.bind (run row36653Orientation.signs 8 0x4086608460526431438031606120651040a6a6856184605264a065206120a685a0526052))).map Grid.toRows)
private def box36653_2_gram151_run8 : Option (Grid 11) := box36653_2_gram151_run8Rows.map Grid.ofRows
private theorem box36653_2_gram151_run8_eq : (box36653_2_gram151_run0.bind (run row36653Orientation.signs 8 0x4086608460526431438031606120651040a6a6856184605264a065206120a685a0526052)) = box36653_2_gram151_run8 := by decide +kernel

private def box36653_2_gram151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram151_run8.bind (run row36653Orientation.signs 8 0x4086608460526431438031606120651040a6a685))).map Grid.toRows)
private def box36653_2_gram151_run16 : Option (Grid 11) := box36653_2_gram151_run16Rows.map Grid.ofRows
private theorem box36653_2_gram151_run16_eq : (box36653_2_gram151_run8.bind (run row36653Orientation.signs 8 0x4086608460526431438031606120651040a6a685)) = box36653_2_gram151_run16 := by decide +kernel

private def box36653_2_gram151_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram151_run16.bind (run row36653Orientation.signs 2 0x40866084))).map Grid.toRows)
private def box36653_2_gram151_run24 : Option (Grid 11) := box36653_2_gram151_run24Rows.map Grid.ofRows
private theorem box36653_2_gram151_run24_eq : (box36653_2_gram151_run16.bind (run row36653Orientation.signs 2 0x40866084)) = box36653_2_gram151_run24 := by decide +kernel

private theorem box36653_2_gram151_run : box36653_2_gram150_left.bind (run row36653Orientation.signs 26 0x4086608460526431438031606120651040a6a6856184605264a065206120a685a0526052405165a854a8a2856582318082508150) = box36653_2_gram151_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x4086608460526431438031606120651040a6a6856184605264a065206120a685a0526052405165a854a8a2856582318082508150 box36653_2_gram151_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x4086608460526431438031606120651040a6a6856184605264a065206120a685a0526052 box36653_2_gram151_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x4086608460526431438031606120651040a6a685 box36653_2_gram151_run16_eq (box36653_2_gram151_run24_eq)))

def box36653_2_gram151 : Tree 11 := .close 26 0x4086608460526431438031606120651040a6a6856184605264a065206120a685a0526052405165a854a8a2856582318082508150
private theorem box36653_2_gram151_checked : box36653_2_gram151.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram150_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram151_run (by decide +kernel)

private def box36653_2_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram150_right.bind (run row36653Orientation.signs 8 0x853053a8a3655380531053a8a6856582318082508150))).map Grid.toRows)
private def box36653_2_gram152_run0 : Option (Grid 11) := box36653_2_gram152_run0Rows.map Grid.ofRows
private theorem box36653_2_gram152_run0_eq : (box36653_2_gram150_right.bind (run row36653Orientation.signs 8 0x853053a8a3655380531053a8a6856582318082508150)) = box36653_2_gram152_run0 := by decide +kernel

private def box36653_2_gram152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram152_run0.bind (run row36653Orientation.signs 3 0x853053a8a365))).map Grid.toRows)
private def box36653_2_gram152_run8 : Option (Grid 11) := box36653_2_gram152_run8Rows.map Grid.ofRows
private theorem box36653_2_gram152_run8_eq : (box36653_2_gram152_run0.bind (run row36653Orientation.signs 3 0x853053a8a365)) = box36653_2_gram152_run8 := by decide +kernel

private theorem box36653_2_gram152_run : box36653_2_gram150_right.bind (run row36653Orientation.signs 11 0x853053a8a3655380531053a8a6856582318082508150) = box36653_2_gram152_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x853053a8a3655380531053a8a6856582318082508150 box36653_2_gram152_run0_eq (box36653_2_gram152_run8_eq)

def box36653_2_gram152 : Tree 11 := .close 11 0x853053a8a3655380531053a8a6856582318082508150
private theorem box36653_2_gram152_checked : box36653_2_gram152.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram150_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram152_run (by decide +kernel)

def box36653_2_gram150 : Tree 11 := .split 1 0xa083 5 8 (-118038431887948) box36653_2_gram151 box36653_2_gram152
private theorem box36653_2_gram150_checked : box36653_2_gram150.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram149_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram150_run box36653_2_gram150_left_eq box36653_2_gram150_right_eq box36653_2_gram151_checked box36653_2_gram152_checked

private def box36653_2_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram149_right.bind (run row36653Orientation.signs 3 0xa083a3844380))).map Grid.toRows)
private def box36653_2_gram153_run0 : Option (Grid 11) := box36653_2_gram153_run0Rows.map Grid.ofRows
private theorem box36653_2_gram153_run0_eq : (box36653_2_gram149_right.bind (run row36653Orientation.signs 3 0xa083a3844380)) = box36653_2_gram153_run0 := by decide +kernel

private theorem box36653_2_gram153_run : box36653_2_gram149_right.bind (run row36653Orientation.signs 3 0xa083a3844380) = box36653_2_gram153_run0 :=
  box36653_2_gram153_run0_eq

private def box36653_2_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram153_run0 0 0 5 8 (-118038431887948) false).map Grid.toRows)
private def box36653_2_gram153_left : Option (Grid 11) := box36653_2_gram153_leftRows.map Grid.ofRows
private theorem box36653_2_gram153_left_eq : splitChild? row36653Orientation.signs box36653_2_gram153_run0 0 0 5 8 (-118038431887948) false = box36653_2_gram153_left := by decide +kernel

private def box36653_2_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram153_run0 0 0 5 8 (-118038431887948) true).map Grid.toRows)
private def box36653_2_gram153_right : Option (Grid 11) := box36653_2_gram153_rightRows.map Grid.ofRows
private theorem box36653_2_gram153_right_eq : splitChild? row36653Orientation.signs box36653_2_gram153_run0 0 0 5 8 (-118038431887948) true = box36653_2_gram153_right := by decide +kernel

private def box36653_2_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram153_left.bind (run row36653Orientation.signs 8 0x4086608440636052405164a0541065a840a6a685a083a6434380a360652040a6a685a0836052a3606520a685a384a052605240515480438065a8a28540515480))).map Grid.toRows)
private def box36653_2_gram154_run0 : Option (Grid 11) := box36653_2_gram154_run0Rows.map Grid.ofRows
private theorem box36653_2_gram154_run0_eq : (box36653_2_gram153_left.bind (run row36653Orientation.signs 8 0x4086608440636052405164a0541065a840a6a685a083a6434380a360652040a6a685a0836052a3606520a685a384a052605240515480438065a8a28540515480)) = box36653_2_gram154_run0 := by decide +kernel

private def box36653_2_gram154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram154_run0.bind (run row36653Orientation.signs 8 0x4086608440636052405164a0541065a840a6a685a083a6434380a360652040a6a685a0836052a3606520a685a384a052))).map Grid.toRows)
private def box36653_2_gram154_run8 : Option (Grid 11) := box36653_2_gram154_run8Rows.map Grid.ofRows
private theorem box36653_2_gram154_run8_eq : (box36653_2_gram154_run0.bind (run row36653Orientation.signs 8 0x4086608440636052405164a0541065a840a6a685a083a6434380a360652040a6a685a0836052a3606520a685a384a052)) = box36653_2_gram154_run8 := by decide +kernel

private def box36653_2_gram154_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram154_run8.bind (run row36653Orientation.signs 8 0x4086608440636052405164a0541065a840a6a685a083a6434380a360652040a6))).map Grid.toRows)
private def box36653_2_gram154_run16 : Option (Grid 11) := box36653_2_gram154_run16Rows.map Grid.ofRows
private theorem box36653_2_gram154_run16_eq : (box36653_2_gram154_run8.bind (run row36653Orientation.signs 8 0x4086608440636052405164a0541065a840a6a685a083a6434380a360652040a6)) = box36653_2_gram154_run16 := by decide +kernel

private def box36653_2_gram154_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram154_run16.bind (run row36653Orientation.signs 8 0x4086608440636052405164a0541065a8))).map Grid.toRows)
private def box36653_2_gram154_run24 : Option (Grid 11) := box36653_2_gram154_run24Rows.map Grid.ofRows
private theorem box36653_2_gram154_run24_eq : (box36653_2_gram154_run16.bind (run row36653Orientation.signs 8 0x4086608440636052405164a0541065a8)) = box36653_2_gram154_run24 := by decide +kernel

private theorem box36653_2_gram154_run : box36653_2_gram153_left.bind (run row36653Orientation.signs 32 0x4086608440636052405164a0541065a840a6a685a083a6434380a360652040a6a685a0836052a3606520a685a384a052605240515480438065a8a28540515480) = box36653_2_gram154_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x4086608440636052405164a0541065a840a6a685a083a6434380a360652040a6a685a0836052a3606520a685a384a052605240515480438065a8a28540515480 box36653_2_gram154_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x4086608440636052405164a0541065a840a6a685a083a6434380a360652040a6a685a0836052a3606520a685a384a052 box36653_2_gram154_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x4086608440636052405164a0541065a840a6a685a083a6434380a360652040a6 box36653_2_gram154_run16_eq (box36653_2_gram154_run24_eq)))

def box36653_2_gram154 : Tree 11 := .close 32 0x4086608440636052405164a0541065a840a6a685a083a6434380a360652040a6a685a0836052a3606520a685a384a052605240515480438065a8a28540515480
private theorem box36653_2_gram154_checked : box36653_2_gram154.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram153_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram154_run (by decide +kernel)

private def box36653_2_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram153_right.bind (run row36653Orientation.signs 2 0x31808150))).map Grid.toRows)
private def box36653_2_gram155_run0 : Option (Grid 11) := box36653_2_gram155_run0Rows.map Grid.ofRows
private theorem box36653_2_gram155_run0_eq : (box36653_2_gram153_right.bind (run row36653Orientation.signs 2 0x31808150)) = box36653_2_gram155_run0 := by decide +kernel

private theorem box36653_2_gram155_run : box36653_2_gram153_right.bind (run row36653Orientation.signs 2 0x31808150) = box36653_2_gram155_run0 :=
  box36653_2_gram155_run0_eq

private def box36653_2_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram155_run0 0 0 0 5 (156772880508141) false).map Grid.toRows)
private def box36653_2_gram155_left : Option (Grid 11) := box36653_2_gram155_leftRows.map Grid.ofRows
private theorem box36653_2_gram155_left_eq : splitChild? row36653Orientation.signs box36653_2_gram155_run0 0 0 0 5 (156772880508141) false = box36653_2_gram155_left := by decide +kernel

private def box36653_2_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram155_run0 0 0 0 5 (156772880508141) true).map Grid.toRows)
private def box36653_2_gram155_right : Option (Grid 11) := box36653_2_gram155_rightRows.map Grid.ofRows
private theorem box36653_2_gram155_right_eq : splitChild? row36653Orientation.signs box36653_2_gram155_run0 0 0 0 5 (156772880508141) true = box36653_2_gram155_right := by decide +kernel

private def box36653_2_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram155_left.bind (run row36653Orientation.signs 8 0x53a8a36553a8a386a6856582538082505310))).map Grid.toRows)
private def box36653_2_gram156_run0 : Option (Grid 11) := box36653_2_gram156_run0Rows.map Grid.ofRows
private theorem box36653_2_gram156_run0_eq : (box36653_2_gram155_left.bind (run row36653Orientation.signs 8 0x53a8a36553a8a386a6856582538082505310)) = box36653_2_gram156_run0 := by decide +kernel

private def box36653_2_gram156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram156_run0.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_2_gram156_run8 : Option (Grid 11) := box36653_2_gram156_run8Rows.map Grid.ofRows
private theorem box36653_2_gram156_run8_eq : (box36653_2_gram156_run0.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_2_gram156_run8 := by decide +kernel

private theorem box36653_2_gram156_run : box36653_2_gram155_left.bind (run row36653Orientation.signs 9 0x53a8a36553a8a386a6856582538082505310) = box36653_2_gram156_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x53a8a36553a8a386a6856582538082505310 box36653_2_gram156_run0_eq (box36653_2_gram156_run8_eq)

def box36653_2_gram156 : Tree 11 := .close 9 0x53a8a36553a8a386a6856582538082505310
private theorem box36653_2_gram156_checked : box36653_2_gram156.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram155_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram156_run (by decide +kernel)

private def box36653_2_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram155_right.bind (run row36653Orientation.signs 8 0x6184648343806120603240515480421032103180815021505310))).map Grid.toRows)
private def box36653_2_gram157_run0 : Option (Grid 11) := box36653_2_gram157_run0Rows.map Grid.ofRows
private theorem box36653_2_gram157_run0_eq : (box36653_2_gram155_right.bind (run row36653Orientation.signs 8 0x6184648343806120603240515480421032103180815021505310)) = box36653_2_gram157_run0 := by decide +kernel

private def box36653_2_gram157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram157_run0.bind (run row36653Orientation.signs 5 0x61846483438061206032))).map Grid.toRows)
private def box36653_2_gram157_run8 : Option (Grid 11) := box36653_2_gram157_run8Rows.map Grid.ofRows
private theorem box36653_2_gram157_run8_eq : (box36653_2_gram157_run0.bind (run row36653Orientation.signs 5 0x61846483438061206032)) = box36653_2_gram157_run8 := by decide +kernel

private theorem box36653_2_gram157_run : box36653_2_gram155_right.bind (run row36653Orientation.signs 13 0x6184648343806120603240515480421032103180815021505310) = box36653_2_gram157_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x6184648343806120603240515480421032103180815021505310 box36653_2_gram157_run0_eq (box36653_2_gram157_run8_eq)

private def box36653_2_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram157_run8 0 0 0 8 (79303983267751) false).map Grid.toRows)
private def box36653_2_gram157_left : Option (Grid 11) := box36653_2_gram157_leftRows.map Grid.ofRows
private theorem box36653_2_gram157_left_eq : splitChild? row36653Orientation.signs box36653_2_gram157_run8 0 0 0 8 (79303983267751) false = box36653_2_gram157_left := by decide +kernel

private def box36653_2_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram157_run8 0 0 0 8 (79303983267751) true).map Grid.toRows)
private def box36653_2_gram157_right : Option (Grid 11) := box36653_2_gram157_rightRows.map Grid.ofRows
private theorem box36653_2_gram157_right_eq : splitChild? row36653Orientation.signs box36653_2_gram157_run8 0 0 0 8 (79303983267751) true = box36653_2_gram157_right := by decide +kernel

private def box36653_2_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram157_left.bind (run row36653Orientation.signs 8 0x316261323261321061846453658253804380318082508150))).map Grid.toRows)
private def box36653_2_gram158_run0 : Option (Grid 11) := box36653_2_gram158_run0Rows.map Grid.ofRows
private theorem box36653_2_gram158_run0_eq : (box36653_2_gram157_left.bind (run row36653Orientation.signs 8 0x316261323261321061846453658253804380318082508150)) = box36653_2_gram158_run0 := by decide +kernel

private def box36653_2_gram158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram158_run0.bind (run row36653Orientation.signs 4 0x3162613232613210))).map Grid.toRows)
private def box36653_2_gram158_run8 : Option (Grid 11) := box36653_2_gram158_run8Rows.map Grid.ofRows
private theorem box36653_2_gram158_run8_eq : (box36653_2_gram158_run0.bind (run row36653Orientation.signs 4 0x3162613232613210)) = box36653_2_gram158_run8 := by decide +kernel

private theorem box36653_2_gram158_run : box36653_2_gram157_left.bind (run row36653Orientation.signs 12 0x316261323261321061846453658253804380318082508150) = box36653_2_gram158_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x316261323261321061846453658253804380318082508150 box36653_2_gram158_run0_eq (box36653_2_gram158_run8_eq)

def box36653_2_gram158 : Tree 11 := .close 12 0x316261323261321061846453658253804380318082508150
private theorem box36653_2_gram158_checked : box36653_2_gram158.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram157_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram158_run (by decide +kernel)

private def box36653_2_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram157_right.bind (run row36653Orientation.signs 8 0x80328241324142314321438032104286408164314380318082508150))).map Grid.toRows)
private def box36653_2_gram159_run0 : Option (Grid 11) := box36653_2_gram159_run0Rows.map Grid.ofRows
private theorem box36653_2_gram159_run0_eq : (box36653_2_gram157_right.bind (run row36653Orientation.signs 8 0x80328241324142314321438032104286408164314380318082508150)) = box36653_2_gram159_run0 := by decide +kernel

private def box36653_2_gram159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram159_run0.bind (run row36653Orientation.signs 6 0x803282413241423143214380))).map Grid.toRows)
private def box36653_2_gram159_run8 : Option (Grid 11) := box36653_2_gram159_run8Rows.map Grid.ofRows
private theorem box36653_2_gram159_run8_eq : (box36653_2_gram159_run0.bind (run row36653Orientation.signs 6 0x803282413241423143214380)) = box36653_2_gram159_run8 := by decide +kernel

private theorem box36653_2_gram159_run : box36653_2_gram157_right.bind (run row36653Orientation.signs 14 0x80328241324142314321438032104286408164314380318082508150) = box36653_2_gram159_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x80328241324142314321438032104286408164314380318082508150 box36653_2_gram159_run0_eq (box36653_2_gram159_run8_eq)

def box36653_2_gram159 : Tree 11 := .close 14 0x80328241324142314321438032104286408164314380318082508150
private theorem box36653_2_gram159_checked : box36653_2_gram159.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram157_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram159_run (by decide +kernel)

def box36653_2_gram157 : Tree 11 := .split 13 0x6184648343806120603240515480421032103180815021505310 0 8 (79303983267751) box36653_2_gram158 box36653_2_gram159
private theorem box36653_2_gram157_checked : box36653_2_gram157.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram155_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram157_run box36653_2_gram157_left_eq box36653_2_gram157_right_eq box36653_2_gram158_checked box36653_2_gram159_checked

def box36653_2_gram155 : Tree 11 := .split 2 0x31808150 0 5 (156772880508141) box36653_2_gram156 box36653_2_gram157
private theorem box36653_2_gram155_checked : box36653_2_gram155.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram153_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram155_run box36653_2_gram155_left_eq box36653_2_gram155_right_eq box36653_2_gram156_checked box36653_2_gram157_checked

def box36653_2_gram153 : Tree 11 := .split 3 0xa083a3844380 5 8 (-118038431887948) box36653_2_gram154 box36653_2_gram155
private theorem box36653_2_gram153_checked : box36653_2_gram153.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram149_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram153_run box36653_2_gram153_left_eq box36653_2_gram153_right_eq box36653_2_gram154_checked box36653_2_gram155_checked

def box36653_2_gram149 : Tree 11 := .split 2 0x40512150 0 8 (66392500394353) box36653_2_gram150 box36653_2_gram153
private theorem box36653_2_gram149_checked : box36653_2_gram149.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram148_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram149_run box36653_2_gram149_left_eq box36653_2_gram149_right_eq box36653_2_gram150_checked box36653_2_gram153_checked

private theorem box36653_2_gram160_run : box36653_2_gram148_right.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram148_right :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram148_right

private def box36653_2_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram148_right 0 0 0 8 (66392500394353) false).map Grid.toRows)
private def box36653_2_gram160_left : Option (Grid 11) := box36653_2_gram160_leftRows.map Grid.ofRows
private theorem box36653_2_gram160_left_eq : splitChild? row36653Orientation.signs box36653_2_gram148_right 0 0 0 8 (66392500394353) false = box36653_2_gram160_left := by decide +kernel

private def box36653_2_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram148_right 0 0 0 8 (66392500394353) true).map Grid.toRows)
private def box36653_2_gram160_right : Option (Grid 11) := box36653_2_gram160_rightRows.map Grid.ofRows
private theorem box36653_2_gram160_right_eq : splitChild? row36653Orientation.signs box36653_2_gram148_right 0 0 0 8 (66392500394353) true = box36653_2_gram160_right := by decide +kernel

private theorem box36653_2_gram161_run : box36653_2_gram160_left.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram160_left :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram160_left

private def box36653_2_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram160_left 0 0 5 8 (-118038431887948) false).map Grid.toRows)
private def box36653_2_gram161_left : Option (Grid 11) := box36653_2_gram161_leftRows.map Grid.ofRows
private theorem box36653_2_gram161_left_eq : splitChild? row36653Orientation.signs box36653_2_gram160_left 0 0 5 8 (-118038431887948) false = box36653_2_gram161_left := by decide +kernel

private def box36653_2_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram160_left 0 0 5 8 (-118038431887948) true).map Grid.toRows)
private def box36653_2_gram161_right : Option (Grid 11) := box36653_2_gram161_rightRows.map Grid.ofRows
private theorem box36653_2_gram161_right_eq : splitChild? row36653Orientation.signs box36653_2_gram160_left 0 0 5 8 (-118038431887948) true = box36653_2_gram161_right := by decide +kernel

private def box36653_2_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram161_left.bind (run row36653Orientation.signs 8 0x6084605240515041643054104086643043a640a6a685a0836052405143806520541040a6a386a685a083605240516520541040a6a386a685a0836052405154806520a386a68560526520a052605265a8a285))).map Grid.toRows)
private def box36653_2_gram162_run0 : Option (Grid 11) := box36653_2_gram162_run0Rows.map Grid.ofRows
private theorem box36653_2_gram162_run0_eq : (box36653_2_gram161_left.bind (run row36653Orientation.signs 8 0x6084605240515041643054104086643043a640a6a685a0836052405143806520541040a6a386a685a083605240516520541040a6a386a685a0836052405154806520a386a68560526520a052605265a8a285)) = box36653_2_gram162_run0 := by decide +kernel

private def box36653_2_gram162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram162_run0.bind (run row36653Orientation.signs 8 0x6084605240515041643054104086643043a640a6a685a0836052405143806520541040a6a386a685a083605240516520541040a6a386a685a0836052405154806520))).map Grid.toRows)
private def box36653_2_gram162_run8 : Option (Grid 11) := box36653_2_gram162_run8Rows.map Grid.ofRows
private theorem box36653_2_gram162_run8_eq : (box36653_2_gram162_run0.bind (run row36653Orientation.signs 8 0x6084605240515041643054104086643043a640a6a685a0836052405143806520541040a6a386a685a083605240516520541040a6a386a685a0836052405154806520)) = box36653_2_gram162_run8 := by decide +kernel

private def box36653_2_gram162_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram162_run8.bind (run row36653Orientation.signs 8 0x6084605240515041643054104086643043a640a6a685a0836052405143806520541040a6a386a685a0836052405165205410))).map Grid.toRows)
private def box36653_2_gram162_run16 : Option (Grid 11) := box36653_2_gram162_run16Rows.map Grid.ofRows
private theorem box36653_2_gram162_run16_eq : (box36653_2_gram162_run8.bind (run row36653Orientation.signs 8 0x6084605240515041643054104086643043a640a6a685a0836052405143806520541040a6a386a685a0836052405165205410)) = box36653_2_gram162_run16 := by decide +kernel

private def box36653_2_gram162_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram162_run16.bind (run row36653Orientation.signs 8 0x6084605240515041643054104086643043a640a6a685a08360524051438065205410))).map Grid.toRows)
private def box36653_2_gram162_run24 : Option (Grid 11) := box36653_2_gram162_run24Rows.map Grid.ofRows
private theorem box36653_2_gram162_run24_eq : (box36653_2_gram162_run16.bind (run row36653Orientation.signs 8 0x6084605240515041643054104086643043a640a6a685a08360524051438065205410)) = box36653_2_gram162_run24 := by decide +kernel

private def box36653_2_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram162_run24.bind (run row36653Orientation.signs 8 0x6084605240515041643054104086643043a6))).map Grid.toRows)
private def box36653_2_gram162_run32 : Option (Grid 11) := box36653_2_gram162_run32Rows.map Grid.ofRows
private theorem box36653_2_gram162_run32_eq : (box36653_2_gram162_run24.bind (run row36653Orientation.signs 8 0x6084605240515041643054104086643043a6)) = box36653_2_gram162_run32 := by decide +kernel

private def box36653_2_gram162_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram162_run32.bind (run row36653Orientation.signs 1 0x6084))).map Grid.toRows)
private def box36653_2_gram162_run40 : Option (Grid 11) := box36653_2_gram162_run40Rows.map Grid.ofRows
private theorem box36653_2_gram162_run40_eq : (box36653_2_gram162_run32.bind (run row36653Orientation.signs 1 0x6084)) = box36653_2_gram162_run40 := by decide +kernel

private theorem box36653_2_gram162_run : box36653_2_gram161_left.bind (run row36653Orientation.signs 41 0x6084605240515041643054104086643043a640a6a685a0836052405143806520541040a6a386a685a083605240516520541040a6a386a685a0836052405154806520a386a68560526520a052605265a8a285) = box36653_2_gram162_run40 :=
  run_from_eq row36653Orientation.signs 8 33 0x6084605240515041643054104086643043a640a6a685a0836052405143806520541040a6a386a685a083605240516520541040a6a386a685a0836052405154806520a386a68560526520a052605265a8a285 box36653_2_gram162_run0_eq (run_from_eq row36653Orientation.signs 8 25 0x6084605240515041643054104086643043a640a6a685a0836052405143806520541040a6a386a685a083605240516520541040a6a386a685a0836052405154806520 box36653_2_gram162_run8_eq (run_from_eq row36653Orientation.signs 8 17 0x6084605240515041643054104086643043a640a6a685a0836052405143806520541040a6a386a685a0836052405165205410 box36653_2_gram162_run16_eq (run_from_eq row36653Orientation.signs 8 9 0x6084605240515041643054104086643043a640a6a685a08360524051438065205410 box36653_2_gram162_run24_eq (run_from_eq row36653Orientation.signs 8 1 0x6084605240515041643054104086643043a6 box36653_2_gram162_run32_eq (box36653_2_gram162_run40_eq)))))

def box36653_2_gram162 : Tree 11 := .close 41 0x6084605240515041643054104086643043a640a6a685a0836052405143806520541040a6a386a685a083605240516520541040a6a386a685a0836052405154806520a386a68560526520a052605265a8a285
private theorem box36653_2_gram162_checked : box36653_2_gram162.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram161_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram162_run (by decide +kernel)

private theorem box36653_2_gram163_run : box36653_2_gram161_right.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram161_right :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram161_right

private def box36653_2_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram161_right 0 0 0 5 (182595846254938) false).map Grid.toRows)
private def box36653_2_gram163_left : Option (Grid 11) := box36653_2_gram163_leftRows.map Grid.ofRows
private theorem box36653_2_gram163_left_eq : splitChild? row36653Orientation.signs box36653_2_gram161_right 0 0 0 5 (182595846254938) false = box36653_2_gram163_left := by decide +kernel

private def box36653_2_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram161_right 0 0 0 5 (182595846254938) true).map Grid.toRows)
private def box36653_2_gram163_right : Option (Grid 11) := box36653_2_gram163_rightRows.map Grid.ofRows
private theorem box36653_2_gram163_right_eq : splitChild? row36653Orientation.signs box36653_2_gram161_right 0 0 0 5 (182595846254938) true = box36653_2_gram163_right := by decide +kernel

private def box36653_2_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram163_left.bind (run row36653Orientation.signs 8 0x6032326160513180815085306520612053a8a36560a46184a083a052605253805310321064a8a386a685a285658240813180825081502150))).map Grid.toRows)
private def box36653_2_gram164_run0 : Option (Grid 11) := box36653_2_gram164_run0Rows.map Grid.ofRows
private theorem box36653_2_gram164_run0_eq : (box36653_2_gram163_left.bind (run row36653Orientation.signs 8 0x6032326160513180815085306520612053a8a36560a46184a083a052605253805310321064a8a386a685a285658240813180825081502150)) = box36653_2_gram164_run0 := by decide +kernel

private def box36653_2_gram164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram164_run0.bind (run row36653Orientation.signs 8 0x6032326160513180815085306520612053a8a36560a46184a083a052605253805310321064a8a386))).map Grid.toRows)
private def box36653_2_gram164_run8 : Option (Grid 11) := box36653_2_gram164_run8Rows.map Grid.ofRows
private theorem box36653_2_gram164_run8_eq : (box36653_2_gram164_run0.bind (run row36653Orientation.signs 8 0x6032326160513180815085306520612053a8a36560a46184a083a052605253805310321064a8a386)) = box36653_2_gram164_run8 := by decide +kernel

private def box36653_2_gram164_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram164_run8.bind (run row36653Orientation.signs 8 0x6032326160513180815085306520612053a8a36560a46184))).map Grid.toRows)
private def box36653_2_gram164_run16 : Option (Grid 11) := box36653_2_gram164_run16Rows.map Grid.ofRows
private theorem box36653_2_gram164_run16_eq : (box36653_2_gram164_run8.bind (run row36653Orientation.signs 8 0x6032326160513180815085306520612053a8a36560a46184)) = box36653_2_gram164_run16 := by decide +kernel

private def box36653_2_gram164_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram164_run16.bind (run row36653Orientation.signs 4 0x6032326160513180))).map Grid.toRows)
private def box36653_2_gram164_run24 : Option (Grid 11) := box36653_2_gram164_run24Rows.map Grid.ofRows
private theorem box36653_2_gram164_run24_eq : (box36653_2_gram164_run16.bind (run row36653Orientation.signs 4 0x6032326160513180)) = box36653_2_gram164_run24 := by decide +kernel

private theorem box36653_2_gram164_run : box36653_2_gram163_left.bind (run row36653Orientation.signs 28 0x6032326160513180815085306520612053a8a36560a46184a083a052605253805310321064a8a386a685a285658240813180825081502150) = box36653_2_gram164_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x6032326160513180815085306520612053a8a36560a46184a083a052605253805310321064a8a386a685a285658240813180825081502150 box36653_2_gram164_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x6032326160513180815085306520612053a8a36560a46184a083a052605253805310321064a8a386 box36653_2_gram164_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x6032326160513180815085306520612053a8a36560a46184 box36653_2_gram164_run16_eq (box36653_2_gram164_run24_eq)))

def box36653_2_gram164 : Tree 11 := .close 28 0x6032326160513180815085306520612053a8a36560a46184a083a052605253805310321064a8a386a685a285658240813180825081502150
private theorem box36653_2_gram164_checked : box36653_2_gram164.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram163_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram164_run (by decide +kernel)

private def box36653_2_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram163_right.bind (run row36653Orientation.signs 8 0xa083438053a8a365a052605253805310a685a28565823180825081502150))).map Grid.toRows)
private def box36653_2_gram165_run0 : Option (Grid 11) := box36653_2_gram165_run0Rows.map Grid.ofRows
private theorem box36653_2_gram165_run0_eq : (box36653_2_gram163_right.bind (run row36653Orientation.signs 8 0xa083438053a8a365a052605253805310a685a28565823180825081502150)) = box36653_2_gram165_run0 := by decide +kernel

private def box36653_2_gram165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram165_run0.bind (run row36653Orientation.signs 7 0xa083438053a8a365a05260525380))).map Grid.toRows)
private def box36653_2_gram165_run8 : Option (Grid 11) := box36653_2_gram165_run8Rows.map Grid.ofRows
private theorem box36653_2_gram165_run8_eq : (box36653_2_gram165_run0.bind (run row36653Orientation.signs 7 0xa083438053a8a365a05260525380)) = box36653_2_gram165_run8 := by decide +kernel

private theorem box36653_2_gram165_run : box36653_2_gram163_right.bind (run row36653Orientation.signs 15 0xa083438053a8a365a052605253805310a685a28565823180825081502150) = box36653_2_gram165_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa083438053a8a365a052605253805310a685a28565823180825081502150 box36653_2_gram165_run0_eq (box36653_2_gram165_run8_eq)

private def box36653_2_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram165_run8 0 0 5 8 (-105126949014550) false).map Grid.toRows)
private def box36653_2_gram165_left : Option (Grid 11) := box36653_2_gram165_leftRows.map Grid.ofRows
private theorem box36653_2_gram165_left_eq : splitChild? row36653Orientation.signs box36653_2_gram165_run8 0 0 5 8 (-105126949014550) false = box36653_2_gram165_left := by decide +kernel

private def box36653_2_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram165_run8 0 0 5 8 (-105126949014550) true).map Grid.toRows)
private def box36653_2_gram165_right : Option (Grid 11) := box36653_2_gram165_rightRows.map Grid.ofRows
private theorem box36653_2_gram165_right_eq : splitChild? row36653Orientation.signs box36653_2_gram165_run8 0 0 5 8 (-105126949014550) true = box36653_2_gram165_right := by decide +kernel

private def box36653_2_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram165_left.bind (run row36653Orientation.signs 8 0x108681a5a18560a46184a16281626152a05260526531612064a853a8a685a385a285a36561846453658254805380318082508150))).map Grid.toRows)
private def box36653_2_gram166_run0 : Option (Grid 11) := box36653_2_gram166_run0Rows.map Grid.ofRows
private theorem box36653_2_gram166_run0_eq : (box36653_2_gram165_left.bind (run row36653Orientation.signs 8 0x108681a5a18560a46184a16281626152a05260526531612064a853a8a685a385a285a36561846453658254805380318082508150)) = box36653_2_gram166_run0 := by decide +kernel

private def box36653_2_gram166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram166_run0.bind (run row36653Orientation.signs 8 0x108681a5a18560a46184a16281626152a05260526531612064a853a8a685a385a285a365))).map Grid.toRows)
private def box36653_2_gram166_run8 : Option (Grid 11) := box36653_2_gram166_run8Rows.map Grid.ofRows
private theorem box36653_2_gram166_run8_eq : (box36653_2_gram166_run0.bind (run row36653Orientation.signs 8 0x108681a5a18560a46184a16281626152a05260526531612064a853a8a685a385a285a365)) = box36653_2_gram166_run8 := by decide +kernel

private def box36653_2_gram166_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram166_run8.bind (run row36653Orientation.signs 8 0x108681a5a18560a46184a16281626152a0526052))).map Grid.toRows)
private def box36653_2_gram166_run16 : Option (Grid 11) := box36653_2_gram166_run16Rows.map Grid.ofRows
private theorem box36653_2_gram166_run16_eq : (box36653_2_gram166_run8.bind (run row36653Orientation.signs 8 0x108681a5a18560a46184a16281626152a0526052)) = box36653_2_gram166_run16 := by decide +kernel

private def box36653_2_gram166_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram166_run16.bind (run row36653Orientation.signs 2 0x108681a5))).map Grid.toRows)
private def box36653_2_gram166_run24 : Option (Grid 11) := box36653_2_gram166_run24Rows.map Grid.ofRows
private theorem box36653_2_gram166_run24_eq : (box36653_2_gram166_run16.bind (run row36653Orientation.signs 2 0x108681a5)) = box36653_2_gram166_run24 := by decide +kernel

private theorem box36653_2_gram166_run : box36653_2_gram165_left.bind (run row36653Orientation.signs 26 0x108681a5a18560a46184a16281626152a05260526531612064a853a8a685a385a285a36561846453658254805380318082508150) = box36653_2_gram166_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x108681a5a18560a46184a16281626152a05260526531612064a853a8a685a385a285a36561846453658254805380318082508150 box36653_2_gram166_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x108681a5a18560a46184a16281626152a05260526531612064a853a8a685a385a285a365 box36653_2_gram166_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x108681a5a18560a46184a16281626152a0526052 box36653_2_gram166_run16_eq (box36653_2_gram166_run24_eq)))

def box36653_2_gram166 : Tree 11 := .close 26 0x108681a5a18560a46184a16281626152a05260526531612064a853a8a685a385a285a36561846453658254805380318082508150
private theorem box36653_2_gram166_checked : box36653_2_gram166.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram165_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram166_run (by decide +kernel)

private def box36653_2_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram165_right.bind (run row36653Orientation.signs 8 0x106560a4618481646453654361a28162603232614380a18032606120541053a843a640a6a685a285a085a36560a461846453658240815380318082508150))).map Grid.toRows)
private def box36653_2_gram167_run0 : Option (Grid 11) := box36653_2_gram167_run0Rows.map Grid.ofRows
private theorem box36653_2_gram167_run0_eq : (box36653_2_gram165_right.bind (run row36653Orientation.signs 8 0x106560a4618481646453654361a28162603232614380a18032606120541053a843a640a6a685a285a085a36560a461846453658240815380318082508150)) = box36653_2_gram167_run0 := by decide +kernel

private def box36653_2_gram167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram167_run0.bind (run row36653Orientation.signs 8 0x106560a4618481646453654361a28162603232614380a18032606120541053a843a640a6a685a285a085a36560a4))).map Grid.toRows)
private def box36653_2_gram167_run8 : Option (Grid 11) := box36653_2_gram167_run8Rows.map Grid.ofRows
private theorem box36653_2_gram167_run8_eq : (box36653_2_gram167_run0.bind (run row36653Orientation.signs 8 0x106560a4618481646453654361a28162603232614380a18032606120541053a843a640a6a685a285a085a36560a4)) = box36653_2_gram167_run8 := by decide +kernel

private def box36653_2_gram167_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram167_run8.bind (run row36653Orientation.signs 8 0x106560a4618481646453654361a28162603232614380a180326061205410))).map Grid.toRows)
private def box36653_2_gram167_run16 : Option (Grid 11) := box36653_2_gram167_run16Rows.map Grid.ofRows
private theorem box36653_2_gram167_run16_eq : (box36653_2_gram167_run8.bind (run row36653Orientation.signs 8 0x106560a4618481646453654361a28162603232614380a180326061205410)) = box36653_2_gram167_run16 := by decide +kernel

private def box36653_2_gram167_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram167_run16.bind (run row36653Orientation.signs 7 0x106560a4618481646453654361a2))).map Grid.toRows)
private def box36653_2_gram167_run24 : Option (Grid 11) := box36653_2_gram167_run24Rows.map Grid.ofRows
private theorem box36653_2_gram167_run24_eq : (box36653_2_gram167_run16.bind (run row36653Orientation.signs 7 0x106560a4618481646453654361a2)) = box36653_2_gram167_run24 := by decide +kernel

private theorem box36653_2_gram167_run : box36653_2_gram165_right.bind (run row36653Orientation.signs 31 0x106560a4618481646453654361a28162603232614380a18032606120541053a843a640a6a685a285a085a36560a461846453658240815380318082508150) = box36653_2_gram167_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x106560a4618481646453654361a28162603232614380a18032606120541053a843a640a6a685a285a085a36560a461846453658240815380318082508150 box36653_2_gram167_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x106560a4618481646453654361a28162603232614380a18032606120541053a843a640a6a685a285a085a36560a4 box36653_2_gram167_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x106560a4618481646453654361a28162603232614380a180326061205410 box36653_2_gram167_run16_eq (box36653_2_gram167_run24_eq)))

def box36653_2_gram167 : Tree 11 := .close 31 0x106560a4618481646453654361a28162603232614380a18032606120541053a843a640a6a685a285a085a36560a461846453658240815380318082508150
private theorem box36653_2_gram167_checked : box36653_2_gram167.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram165_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram167_run (by decide +kernel)

def box36653_2_gram165 : Tree 11 := .split 15 0xa083438053a8a365a052605253805310a685a28565823180825081502150 5 8 (-105126949014550) box36653_2_gram166 box36653_2_gram167
private theorem box36653_2_gram165_checked : box36653_2_gram165.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram163_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram165_run box36653_2_gram165_left_eq box36653_2_gram165_right_eq box36653_2_gram166_checked box36653_2_gram167_checked

def box36653_2_gram163 : Tree 11 := .split 0 0x0 0 5 (182595846254938) box36653_2_gram164 box36653_2_gram165
private theorem box36653_2_gram163_checked : box36653_2_gram163.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram161_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram163_run box36653_2_gram163_left_eq box36653_2_gram163_right_eq box36653_2_gram164_checked box36653_2_gram165_checked

def box36653_2_gram161 : Tree 11 := .split 0 0x0 5 8 (-118038431887948) box36653_2_gram162 box36653_2_gram163
private theorem box36653_2_gram161_checked : box36653_2_gram161.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram160_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram161_run box36653_2_gram161_left_eq box36653_2_gram161_right_eq box36653_2_gram162_checked box36653_2_gram163_checked

private theorem box36653_2_gram168_run : box36653_2_gram160_right.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram160_right :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram160_right

private def box36653_2_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram160_right 0 0 5 8 (-118038431887948) false).map Grid.toRows)
private def box36653_2_gram168_left : Option (Grid 11) := box36653_2_gram168_leftRows.map Grid.ofRows
private theorem box36653_2_gram168_left_eq : splitChild? row36653Orientation.signs box36653_2_gram160_right 0 0 5 8 (-118038431887948) false = box36653_2_gram168_left := by decide +kernel

private def box36653_2_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram160_right 0 0 5 8 (-118038431887948) true).map Grid.toRows)
private def box36653_2_gram168_right : Option (Grid 11) := box36653_2_gram168_rightRows.map Grid.ofRows
private theorem box36653_2_gram168_right_eq : splitChild? row36653Orientation.signs box36653_2_gram160_right 0 0 5 8 (-118038431887948) true = box36653_2_gram168_right := by decide +kernel

private def box36653_2_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram168_left.bind (run row36653Orientation.signs 8 0x40866084406360526430652065a843a640a6a685a643a06260524380652065a8a643605240515480438065a8a285408540515480))).map Grid.toRows)
private def box36653_2_gram169_run0 : Option (Grid 11) := box36653_2_gram169_run0Rows.map Grid.ofRows
private theorem box36653_2_gram169_run0_eq : (box36653_2_gram168_left.bind (run row36653Orientation.signs 8 0x40866084406360526430652065a843a640a6a685a643a06260524380652065a8a643605240515480438065a8a285408540515480)) = box36653_2_gram169_run0 := by decide +kernel

private def box36653_2_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram169_run0.bind (run row36653Orientation.signs 8 0x40866084406360526430652065a843a640a6a685a643a06260524380652065a8a6436052))).map Grid.toRows)
private def box36653_2_gram169_run8 : Option (Grid 11) := box36653_2_gram169_run8Rows.map Grid.ofRows
private theorem box36653_2_gram169_run8_eq : (box36653_2_gram169_run0.bind (run row36653Orientation.signs 8 0x40866084406360526430652065a843a640a6a685a643a06260524380652065a8a6436052)) = box36653_2_gram169_run8 := by decide +kernel

private def box36653_2_gram169_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram169_run8.bind (run row36653Orientation.signs 8 0x40866084406360526430652065a843a640a6a685))).map Grid.toRows)
private def box36653_2_gram169_run16 : Option (Grid 11) := box36653_2_gram169_run16Rows.map Grid.ofRows
private theorem box36653_2_gram169_run16_eq : (box36653_2_gram169_run8.bind (run row36653Orientation.signs 8 0x40866084406360526430652065a843a640a6a685)) = box36653_2_gram169_run16 := by decide +kernel

private def box36653_2_gram169_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram169_run16.bind (run row36653Orientation.signs 2 0x40866084))).map Grid.toRows)
private def box36653_2_gram169_run24 : Option (Grid 11) := box36653_2_gram169_run24Rows.map Grid.ofRows
private theorem box36653_2_gram169_run24_eq : (box36653_2_gram169_run16.bind (run row36653Orientation.signs 2 0x40866084)) = box36653_2_gram169_run24 := by decide +kernel

private theorem box36653_2_gram169_run : box36653_2_gram168_left.bind (run row36653Orientation.signs 26 0x40866084406360526430652065a843a640a6a685a643a06260524380652065a8a643605240515480438065a8a285408540515480) = box36653_2_gram169_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x40866084406360526430652065a843a640a6a685a643a06260524380652065a8a643605240515480438065a8a285408540515480 box36653_2_gram169_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x40866084406360526430652065a843a640a6a685a643a06260524380652065a8a6436052 box36653_2_gram169_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x40866084406360526430652065a843a640a6a685 box36653_2_gram169_run16_eq (box36653_2_gram169_run24_eq)))

def box36653_2_gram169 : Tree 11 := .close 26 0x40866084406360526430652065a843a640a6a685a643a06260524380652065a8a643605240515480438065a8a285408540515480
private theorem box36653_2_gram169_checked : box36653_2_gram169.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram168_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram169_run (by decide +kernel)

private theorem box36653_2_gram170_run : box36653_2_gram168_right.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram168_right :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram168_right

private def box36653_2_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram168_right 0 0 0 5 (182595846254938) false).map Grid.toRows)
private def box36653_2_gram170_left : Option (Grid 11) := box36653_2_gram170_leftRows.map Grid.ofRows
private theorem box36653_2_gram170_left_eq : splitChild? row36653Orientation.signs box36653_2_gram168_right 0 0 0 5 (182595846254938) false = box36653_2_gram170_left := by decide +kernel

private def box36653_2_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram168_right 0 0 0 5 (182595846254938) true).map Grid.toRows)
private def box36653_2_gram170_right : Option (Grid 11) := box36653_2_gram170_rightRows.map Grid.ofRows
private theorem box36653_2_gram170_right_eq : splitChild? row36653Orientation.signs box36653_2_gram168_right 0 0 0 5 (182595846254938) true = box36653_2_gram170_right := by decide +kernel

private def box36653_2_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram170_left.bind (run row36653Orientation.signs 8 0x4051548032606120405154806032405154805310321040515480318081502150))).map Grid.toRows)
private def box36653_2_gram171_run0 : Option (Grid 11) := box36653_2_gram171_run0Rows.map Grid.ofRows
private theorem box36653_2_gram171_run0_eq : (box36653_2_gram170_left.bind (run row36653Orientation.signs 8 0x4051548032606120405154806032405154805310321040515480318081502150)) = box36653_2_gram171_run0 := by decide +kernel

private def box36653_2_gram171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram171_run0.bind (run row36653Orientation.signs 8 0x40515480326061204051548060324051))).map Grid.toRows)
private def box36653_2_gram171_run8 : Option (Grid 11) := box36653_2_gram171_run8Rows.map Grid.ofRows
private theorem box36653_2_gram171_run8_eq : (box36653_2_gram171_run0.bind (run row36653Orientation.signs 8 0x40515480326061204051548060324051)) = box36653_2_gram171_run8 := by decide +kernel

private theorem box36653_2_gram171_run : box36653_2_gram170_left.bind (run row36653Orientation.signs 16 0x4051548032606120405154806032405154805310321040515480318081502150) = box36653_2_gram171_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x4051548032606120405154806032405154805310321040515480318081502150 box36653_2_gram171_run0_eq (box36653_2_gram171_run8_eq)

private def box36653_2_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram171_run8 0 0 0 8 (79303983267751) false).map Grid.toRows)
private def box36653_2_gram171_left : Option (Grid 11) := box36653_2_gram171_leftRows.map Grid.ofRows
private theorem box36653_2_gram171_left_eq : splitChild? row36653Orientation.signs box36653_2_gram171_run8 0 0 0 8 (79303983267751) false = box36653_2_gram171_left := by decide +kernel

private def box36653_2_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram171_run8 0 0 0 8 (79303983267751) true).map Grid.toRows)
private def box36653_2_gram171_right : Option (Grid 11) := box36653_2_gram171_rightRows.map Grid.ofRows
private theorem box36653_2_gram171_right_eq : splitChild? row36653Orientation.signs box36653_2_gram171_run8 0 0 0 8 (79303983267751) true = box36653_2_gram171_right := by decide +kernel

private def box36653_2_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram171_left.bind (run row36653Orientation.signs 8 0x40866084406360323261643143806120321043a6a685618464536582603240815480538043803280318082508150))).map Grid.toRows)
private def box36653_2_gram172_run0 : Option (Grid 11) := box36653_2_gram172_run0Rows.map Grid.ofRows
private theorem box36653_2_gram172_run0_eq : (box36653_2_gram171_left.bind (run row36653Orientation.signs 8 0x40866084406360323261643143806120321043a6a685618464536582603240815480538043803280318082508150)) = box36653_2_gram172_run0 := by decide +kernel

private def box36653_2_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram172_run0.bind (run row36653Orientation.signs 8 0x40866084406360323261643143806120321043a6a6856184645365826032))).map Grid.toRows)
private def box36653_2_gram172_run8 : Option (Grid 11) := box36653_2_gram172_run8Rows.map Grid.ofRows
private theorem box36653_2_gram172_run8_eq : (box36653_2_gram172_run0.bind (run row36653Orientation.signs 8 0x40866084406360323261643143806120321043a6a6856184645365826032)) = box36653_2_gram172_run8 := by decide +kernel

private def box36653_2_gram172_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram172_run8.bind (run row36653Orientation.signs 7 0x4086608440636032326164314380))).map Grid.toRows)
private def box36653_2_gram172_run16 : Option (Grid 11) := box36653_2_gram172_run16Rows.map Grid.ofRows
private theorem box36653_2_gram172_run16_eq : (box36653_2_gram172_run8.bind (run row36653Orientation.signs 7 0x4086608440636032326164314380)) = box36653_2_gram172_run16 := by decide +kernel

private theorem box36653_2_gram172_run : box36653_2_gram171_left.bind (run row36653Orientation.signs 23 0x40866084406360323261643143806120321043a6a685618464536582603240815480538043803280318082508150) = box36653_2_gram172_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x40866084406360323261643143806120321043a6a685618464536582603240815480538043803280318082508150 box36653_2_gram172_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x40866084406360323261643143806120321043a6a6856184645365826032 box36653_2_gram172_run8_eq (box36653_2_gram172_run16_eq))

def box36653_2_gram172 : Tree 11 := .close 23 0x40866084406360323261643143806120321043a6a685618464536582603240815480538043803280318082508150
private theorem box36653_2_gram172_checked : box36653_2_gram172.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram171_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram172_run (by decide +kernel)

private def box36653_2_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram171_right.bind (run row36653Orientation.signs 8 0x61536143658231626152314232618241653142314321438053a84286a384618464536582405154315480538043803180825081504210))).map Grid.toRows)
private def box36653_2_gram173_run0 : Option (Grid 11) := box36653_2_gram173_run0Rows.map Grid.ofRows
private theorem box36653_2_gram173_run0_eq : (box36653_2_gram171_right.bind (run row36653Orientation.signs 8 0x61536143658231626152314232618241653142314321438053a84286a384618464536582405154315480538043803180825081504210)) = box36653_2_gram173_run0 := by decide +kernel

private def box36653_2_gram173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram173_run0.bind (run row36653Orientation.signs 8 0x61536143658231626152314232618241653142314321438053a84286a3846184645365824051))).map Grid.toRows)
private def box36653_2_gram173_run8 : Option (Grid 11) := box36653_2_gram173_run8Rows.map Grid.ofRows
private theorem box36653_2_gram173_run8_eq : (box36653_2_gram173_run0.bind (run row36653Orientation.signs 8 0x61536143658231626152314232618241653142314321438053a84286a3846184645365824051)) = box36653_2_gram173_run8 := by decide +kernel

private def box36653_2_gram173_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram173_run8.bind (run row36653Orientation.signs 8 0x61536143658231626152314232618241653142314321))).map Grid.toRows)
private def box36653_2_gram173_run16 : Option (Grid 11) := box36653_2_gram173_run16Rows.map Grid.ofRows
private theorem box36653_2_gram173_run16_eq : (box36653_2_gram173_run8.bind (run row36653Orientation.signs 8 0x61536143658231626152314232618241653142314321)) = box36653_2_gram173_run16 := by decide +kernel

private def box36653_2_gram173_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram173_run16.bind (run row36653Orientation.signs 3 0x615361436582))).map Grid.toRows)
private def box36653_2_gram173_run24 : Option (Grid 11) := box36653_2_gram173_run24Rows.map Grid.ofRows
private theorem box36653_2_gram173_run24_eq : (box36653_2_gram173_run16.bind (run row36653Orientation.signs 3 0x615361436582)) = box36653_2_gram173_run24 := by decide +kernel

private theorem box36653_2_gram173_run : box36653_2_gram171_right.bind (run row36653Orientation.signs 27 0x61536143658231626152314232618241653142314321438053a84286a384618464536582405154315480538043803180825081504210) = box36653_2_gram173_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x61536143658231626152314232618241653142314321438053a84286a384618464536582405154315480538043803180825081504210 box36653_2_gram173_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x61536143658231626152314232618241653142314321438053a84286a3846184645365824051 box36653_2_gram173_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x61536143658231626152314232618241653142314321 box36653_2_gram173_run16_eq (box36653_2_gram173_run24_eq)))

def box36653_2_gram173 : Tree 11 := .close 27 0x61536143658231626152314232618241653142314321438053a84286a384618464536582405154315480538043803180825081504210
private theorem box36653_2_gram173_checked : box36653_2_gram173.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram171_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram173_run (by decide +kernel)

def box36653_2_gram171 : Tree 11 := .split 16 0x4051548032606120405154806032405154805310321040515480318081502150 0 8 (79303983267751) box36653_2_gram172 box36653_2_gram173
private theorem box36653_2_gram171_checked : box36653_2_gram171.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram170_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram171_run box36653_2_gram171_left_eq box36653_2_gram171_right_eq box36653_2_gram172_checked box36653_2_gram173_checked

private def box36653_2_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram170_right.bind (run row36653Orientation.signs 8 0x40516120603254805320321040515480318081502150))).map Grid.toRows)
private def box36653_2_gram174_run0 : Option (Grid 11) := box36653_2_gram174_run0Rows.map Grid.ofRows
private theorem box36653_2_gram174_run0_eq : (box36653_2_gram170_right.bind (run row36653Orientation.signs 8 0x40516120603254805320321040515480318081502150)) = box36653_2_gram174_run0 := by decide +kernel

private def box36653_2_gram174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram174_run0.bind (run row36653Orientation.signs 3 0x405161206032))).map Grid.toRows)
private def box36653_2_gram174_run8 : Option (Grid 11) := box36653_2_gram174_run8Rows.map Grid.ofRows
private theorem box36653_2_gram174_run8_eq : (box36653_2_gram174_run0.bind (run row36653Orientation.signs 3 0x405161206032)) = box36653_2_gram174_run8 := by decide +kernel

private theorem box36653_2_gram174_run : box36653_2_gram170_right.bind (run row36653Orientation.signs 11 0x40516120603254805320321040515480318081502150) = box36653_2_gram174_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x40516120603254805320321040515480318081502150 box36653_2_gram174_run0_eq (box36653_2_gram174_run8_eq)

private def box36653_2_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram174_run8 0 0 0 8 (79303983267751) false).map Grid.toRows)
private def box36653_2_gram174_left : Option (Grid 11) := box36653_2_gram174_leftRows.map Grid.ofRows
private theorem box36653_2_gram174_left_eq : splitChild? row36653Orientation.signs box36653_2_gram174_run8 0 0 0 8 (79303983267751) false = box36653_2_gram174_left := by decide +kernel

private def box36653_2_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram174_run8 0 0 0 8 (79303983267751) true).map Grid.toRows)
private def box36653_2_gram174_right : Option (Grid 11) := box36653_2_gram174_rightRows.map Grid.ofRows
private theorem box36653_2_gram174_right_eq : splitChild? row36653Orientation.signs box36653_2_gram174_run8 0 0 0 8 (79303983267751) true = box36653_2_gram174_right := by decide +kernel

private def box36653_2_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram174_left.bind (run row36653Orientation.signs 8 0x856282416531423153a842866184a35464315431538043805310a38461846483405154315480538043803180825081504210))).map Grid.toRows)
private def box36653_2_gram175_run0 : Option (Grid 11) := box36653_2_gram175_run0Rows.map Grid.ofRows
private theorem box36653_2_gram175_run0_eq : (box36653_2_gram174_left.bind (run row36653Orientation.signs 8 0x856282416531423153a842866184a35464315431538043805310a38461846483405154315480538043803180825081504210)) = box36653_2_gram175_run0 := by decide +kernel

private def box36653_2_gram175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram175_run0.bind (run row36653Orientation.signs 8 0x856282416531423153a842866184a35464315431538043805310a384618464834051))).map Grid.toRows)
private def box36653_2_gram175_run8 : Option (Grid 11) := box36653_2_gram175_run8Rows.map Grid.ofRows
private theorem box36653_2_gram175_run8_eq : (box36653_2_gram175_run0.bind (run row36653Orientation.signs 8 0x856282416531423153a842866184a35464315431538043805310a384618464834051)) = box36653_2_gram175_run8 := by decide +kernel

private def box36653_2_gram175_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram175_run8.bind (run row36653Orientation.signs 8 0x856282416531423153a842866184a3546431))).map Grid.toRows)
private def box36653_2_gram175_run16 : Option (Grid 11) := box36653_2_gram175_run16Rows.map Grid.ofRows
private theorem box36653_2_gram175_run16_eq : (box36653_2_gram175_run8.bind (run row36653Orientation.signs 8 0x856282416531423153a842866184a3546431)) = box36653_2_gram175_run16 := by decide +kernel

private def box36653_2_gram175_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram175_run16.bind (run row36653Orientation.signs 1 0x8562))).map Grid.toRows)
private def box36653_2_gram175_run24 : Option (Grid 11) := box36653_2_gram175_run24Rows.map Grid.ofRows
private theorem box36653_2_gram175_run24_eq : (box36653_2_gram175_run16.bind (run row36653Orientation.signs 1 0x8562)) = box36653_2_gram175_run24 := by decide +kernel

private theorem box36653_2_gram175_run : box36653_2_gram174_left.bind (run row36653Orientation.signs 25 0x856282416531423153a842866184a35464315431538043805310a38461846483405154315480538043803180825081504210) = box36653_2_gram175_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x856282416531423153a842866184a35464315431538043805310a38461846483405154315480538043803180825081504210 box36653_2_gram175_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x856282416531423153a842866184a35464315431538043805310a384618464834051 box36653_2_gram175_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x856282416531423153a842866184a3546431 box36653_2_gram175_run16_eq (box36653_2_gram175_run24_eq)))

def box36653_2_gram175 : Tree 11 := .close 25 0x856282416531423153a842866184a35464315431538043805310a38461846483405154315480538043803180825081504210
private theorem box36653_2_gram175_checked : box36653_2_gram175.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram174_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram175_run (by decide +kernel)

private def box36653_2_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram174_right.bind (run row36653Orientation.signs 8 0x40864063605265316431438053a86184a3546453405154315380438031808150))).map Grid.toRows)
private def box36653_2_gram176_run0 : Option (Grid 11) := box36653_2_gram176_run0Rows.map Grid.ofRows
private theorem box36653_2_gram176_run0_eq : (box36653_2_gram174_right.bind (run row36653Orientation.signs 8 0x40864063605265316431438053a86184a3546453405154315380438031808150)) = box36653_2_gram176_run0 := by decide +kernel

private def box36653_2_gram176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram176_run0.bind (run row36653Orientation.signs 8 0x40864063605265316431438053a86184))).map Grid.toRows)
private def box36653_2_gram176_run8 : Option (Grid 11) := box36653_2_gram176_run8Rows.map Grid.ofRows
private theorem box36653_2_gram176_run8_eq : (box36653_2_gram176_run0.bind (run row36653Orientation.signs 8 0x40864063605265316431438053a86184)) = box36653_2_gram176_run8 := by decide +kernel

private theorem box36653_2_gram176_run : box36653_2_gram174_right.bind (run row36653Orientation.signs 16 0x40864063605265316431438053a86184a3546453405154315380438031808150) = box36653_2_gram176_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x40864063605265316431438053a86184a3546453405154315380438031808150 box36653_2_gram176_run0_eq (box36653_2_gram176_run8_eq)

def box36653_2_gram176 : Tree 11 := .close 16 0x40864063605265316431438053a86184a3546453405154315380438031808150
private theorem box36653_2_gram176_checked : box36653_2_gram176.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram174_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram176_run (by decide +kernel)

def box36653_2_gram174 : Tree 11 := .split 11 0x40516120603254805320321040515480318081502150 0 8 (79303983267751) box36653_2_gram175 box36653_2_gram176
private theorem box36653_2_gram174_checked : box36653_2_gram174.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram170_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram174_run box36653_2_gram174_left_eq box36653_2_gram174_right_eq box36653_2_gram175_checked box36653_2_gram176_checked

def box36653_2_gram170 : Tree 11 := .split 0 0x0 0 5 (182595846254938) box36653_2_gram171 box36653_2_gram174
private theorem box36653_2_gram170_checked : box36653_2_gram170.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram168_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram170_run box36653_2_gram170_left_eq box36653_2_gram170_right_eq box36653_2_gram171_checked box36653_2_gram174_checked

def box36653_2_gram168 : Tree 11 := .split 0 0x0 5 8 (-118038431887948) box36653_2_gram169 box36653_2_gram170
private theorem box36653_2_gram168_checked : box36653_2_gram168.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram160_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram168_run box36653_2_gram168_left_eq box36653_2_gram168_right_eq box36653_2_gram169_checked box36653_2_gram170_checked

def box36653_2_gram160 : Tree 11 := .split 0 0x0 0 8 (66392500394353) box36653_2_gram161 box36653_2_gram168
private theorem box36653_2_gram160_checked : box36653_2_gram160.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram148_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram160_run box36653_2_gram160_left_eq box36653_2_gram160_right_eq box36653_2_gram161_checked box36653_2_gram168_checked

def box36653_2_gram148 : Tree 11 := .split 0 0x0 0 5 (169684363381540) box36653_2_gram149 box36653_2_gram160
private theorem box36653_2_gram148_checked : box36653_2_gram148.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram144_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram148_run box36653_2_gram148_left_eq box36653_2_gram148_right_eq box36653_2_gram149_checked box36653_2_gram160_checked

def box36653_2_gram144 : Tree 11 := .split 1 0xa083 5 8 (-143861397634744) box36653_2_gram145 box36653_2_gram148
private theorem box36653_2_gram144_checked : box36653_2_gram144.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram130_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram144_run box36653_2_gram144_left_eq box36653_2_gram144_right_eq box36653_2_gram145_checked box36653_2_gram148_checked

def box36653_2_gram130 : Tree 11 := .split 1 0x4051 0 8 (40569534647557) box36653_2_gram131 box36653_2_gram144
theorem box36653_2_gram130_checked : box36653_2_gram130.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram104_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram130_run box36653_2_gram130_left_eq box36653_2_gram130_right_eq box36653_2_gram131_checked box36653_2_gram144_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.Bounds

/-! # Gram checks for row 36653 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_7_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram120_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_7_gram121_run0 : Option (Grid 11) := box36653_7_gram121_run0Rows.map Grid.ofRows
private theorem box36653_7_gram121_run0_eq : (box36653_7_gram120_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_7_gram121_run0 := by decide +kernel

private theorem box36653_7_gram121_run : box36653_7_gram120_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_7_gram121_run0 :=
  box36653_7_gram121_run0_eq

private def box36653_7_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram121_run0 0 0 0 8 (45600282120599) false).map Grid.toRows)
private def box36653_7_gram121_left : Option (Grid 11) := box36653_7_gram121_leftRows.map Grid.ofRows
private theorem box36653_7_gram121_left_eq : splitChild? row36653Orientation.signs box36653_7_gram121_run0 0 0 0 8 (45600282120599) false = box36653_7_gram121_left := by decide +kernel

private def box36653_7_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram121_run0 0 0 0 8 (45600282120599) true).map Grid.toRows)
private def box36653_7_gram121_right : Option (Grid 11) := box36653_7_gram121_rightRows.map Grid.ofRows
private theorem box36653_7_gram121_right_eq : splitChild? row36653Orientation.signs box36653_7_gram121_run0 0 0 0 8 (45600282120599) true = box36653_7_gram121_right := by decide +kernel

private def box36653_7_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram121_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_7_gram122_run0 : Option (Grid 11) := box36653_7_gram122_run0Rows.map Grid.ofRows
private theorem box36653_7_gram122_run0_eq : (box36653_7_gram121_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_7_gram122_run0 := by decide +kernel

private theorem box36653_7_gram122_run : box36653_7_gram121_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_7_gram122_run0 :=
  box36653_7_gram122_run0_eq

private def box36653_7_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram122_run0 0 0 5 8 (-146971197012410) false).map Grid.toRows)
private def box36653_7_gram122_left : Option (Grid 11) := box36653_7_gram122_leftRows.map Grid.ofRows
private theorem box36653_7_gram122_left_eq : splitChild? row36653Orientation.signs box36653_7_gram122_run0 0 0 5 8 (-146971197012410) false = box36653_7_gram122_left := by decide +kernel

private def box36653_7_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram122_run0 0 0 5 8 (-146971197012410) true).map Grid.toRows)
private def box36653_7_gram122_right : Option (Grid 11) := box36653_7_gram122_rightRows.map Grid.ofRows
private theorem box36653_7_gram122_right_eq : splitChild? row36653Orientation.signs box36653_7_gram122_run0 0 0 5 8 (-146971197012410) true = box36653_7_gram122_right := by decide +kernel

private def box36653_7_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram122_left.bind (run row36653Orientation.signs 8 0xa064a054a06364a26052405165a042a0a680541050a8a254a054a063a051a680a120541042a64086a254a05264a042a6a254a0635410421042a6a3864286408664a0a680a052a685a2856052821065a881a5))).map Grid.toRows)
private def box36653_7_gram123_run0 : Option (Grid 11) := box36653_7_gram123_run0Rows.map Grid.ofRows
private theorem box36653_7_gram123_run0_eq : (box36653_7_gram122_left.bind (run row36653Orientation.signs 8 0xa064a054a06364a26052405165a042a0a680541050a8a254a054a063a051a680a120541042a64086a254a05264a042a6a254a0635410421042a6a3864286408664a0a680a052a685a2856052821065a881a5)) = box36653_7_gram123_run0 := by decide +kernel

private def box36653_7_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram123_run0.bind (run row36653Orientation.signs 8 0xa064a054a06364a26052405165a042a0a680541050a8a254a054a063a051a680a120541042a64086a254a05264a042a6a254a0635410421042a6a3864286408664a0))).map Grid.toRows)
private def box36653_7_gram123_run8 : Option (Grid 11) := box36653_7_gram123_run8Rows.map Grid.ofRows
private theorem box36653_7_gram123_run8_eq : (box36653_7_gram123_run0.bind (run row36653Orientation.signs 8 0xa064a054a06364a26052405165a042a0a680541050a8a254a054a063a051a680a120541042a64086a254a05264a042a6a254a0635410421042a6a3864286408664a0)) = box36653_7_gram123_run8 := by decide +kernel

private def box36653_7_gram123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram123_run8.bind (run row36653Orientation.signs 8 0xa064a054a06364a26052405165a042a0a680541050a8a254a054a063a051a680a120541042a64086a254a05264a042a6a254))).map Grid.toRows)
private def box36653_7_gram123_run16 : Option (Grid 11) := box36653_7_gram123_run16Rows.map Grid.ofRows
private theorem box36653_7_gram123_run16_eq : (box36653_7_gram123_run8.bind (run row36653Orientation.signs 8 0xa064a054a06364a26052405165a042a0a680541050a8a254a054a063a051a680a120541042a64086a254a05264a042a6a254)) = box36653_7_gram123_run16 := by decide +kernel

private def box36653_7_gram123_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram123_run16.bind (run row36653Orientation.signs 8 0xa064a054a06364a26052405165a042a0a680541050a8a254a054a063a051a680a120))).map Grid.toRows)
private def box36653_7_gram123_run24 : Option (Grid 11) := box36653_7_gram123_run24Rows.map Grid.ofRows
private theorem box36653_7_gram123_run24_eq : (box36653_7_gram123_run16.bind (run row36653Orientation.signs 8 0xa064a054a06364a26052405165a042a0a680541050a8a254a054a063a051a680a120)) = box36653_7_gram123_run24 := by decide +kernel

private def box36653_7_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram123_run24.bind (run row36653Orientation.signs 8 0xa064a054a06364a26052405165a042a0a680))).map Grid.toRows)
private def box36653_7_gram123_run32 : Option (Grid 11) := box36653_7_gram123_run32Rows.map Grid.ofRows
private theorem box36653_7_gram123_run32_eq : (box36653_7_gram123_run24.bind (run row36653Orientation.signs 8 0xa064a054a06364a26052405165a042a0a680)) = box36653_7_gram123_run32 := by decide +kernel

private def box36653_7_gram123_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram123_run32.bind (run row36653Orientation.signs 1 0xa064))).map Grid.toRows)
private def box36653_7_gram123_run40 : Option (Grid 11) := box36653_7_gram123_run40Rows.map Grid.ofRows
private theorem box36653_7_gram123_run40_eq : (box36653_7_gram123_run32.bind (run row36653Orientation.signs 1 0xa064)) = box36653_7_gram123_run40 := by decide +kernel

private theorem box36653_7_gram123_run : box36653_7_gram122_left.bind (run row36653Orientation.signs 41 0xa064a054a06364a26052405165a042a0a680541050a8a254a054a063a051a680a120541042a64086a254a05264a042a6a254a0635410421042a6a3864286408664a0a680a052a685a2856052821065a881a5) = box36653_7_gram123_run40 :=
  run_from_eq row36653Orientation.signs 8 33 0xa064a054a06364a26052405165a042a0a680541050a8a254a054a063a051a680a120541042a64086a254a05264a042a6a254a0635410421042a6a3864286408664a0a680a052a685a2856052821065a881a5 box36653_7_gram123_run0_eq (run_from_eq row36653Orientation.signs 8 25 0xa064a054a06364a26052405165a042a0a680541050a8a254a054a063a051a680a120541042a64086a254a05264a042a6a254a0635410421042a6a3864286408664a0 box36653_7_gram123_run8_eq (run_from_eq row36653Orientation.signs 8 17 0xa064a054a06364a26052405165a042a0a680541050a8a254a054a063a051a680a120541042a64086a254a05264a042a6a254 box36653_7_gram123_run16_eq (run_from_eq row36653Orientation.signs 8 9 0xa064a054a06364a26052405165a042a0a680541050a8a254a054a063a051a680a120 box36653_7_gram123_run24_eq (run_from_eq row36653Orientation.signs 8 1 0xa064a054a06364a26052405165a042a0a680 box36653_7_gram123_run32_eq (box36653_7_gram123_run40_eq)))))

def box36653_7_gram123 : Tree 11 := .close 41 0xa064a054a06364a26052405165a042a0a680541050a8a254a054a063a051a680a120541042a64086a254a05264a042a6a254a0635410421042a6a3864286408664a0a680a052a685a2856052821065a881a5
private theorem box36653_7_gram123_checked : box36653_7_gram123.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram122_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram123_run (by decide +kernel)

private def box36653_7_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram122_right.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_7_gram124_run0 : Option (Grid 11) := box36653_7_gram124_run0Rows.map Grid.ofRows
private theorem box36653_7_gram124_run0_eq : (box36653_7_gram122_right.bind (run row36653Orientation.signs 1 0xa285)) = box36653_7_gram124_run0 := by decide +kernel

private theorem box36653_7_gram124_run : box36653_7_gram122_right.bind (run row36653Orientation.signs 1 0xa285) = box36653_7_gram124_run0 :=
  box36653_7_gram124_run0_eq

private def box36653_7_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram124_run0 0 0 0 5 (121628468289456) false).map Grid.toRows)
private def box36653_7_gram124_left : Option (Grid 11) := box36653_7_gram124_leftRows.map Grid.ofRows
private theorem box36653_7_gram124_left_eq : splitChild? row36653Orientation.signs box36653_7_gram124_run0 0 0 0 5 (121628468289456) false = box36653_7_gram124_left := by decide +kernel

private def box36653_7_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram124_run0 0 0 0 5 (121628468289456) true).map Grid.toRows)
private def box36653_7_gram124_right : Option (Grid 11) := box36653_7_gram124_rightRows.map Grid.ofRows
private theorem box36653_7_gram124_right_eq : splitChild? row36653Orientation.signs box36653_7_gram124_run0 0 0 0 5 (121628468289456) true = box36653_7_gram124_right := by decide +kernel

private def box36653_7_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram124_left.bind (run row36653Orientation.signs 8 0x65826032825031208210a05281502150))).map Grid.toRows)
private def box36653_7_gram125_run0 : Option (Grid 11) := box36653_7_gram125_run0Rows.map Grid.ofRows
private theorem box36653_7_gram125_run0_eq : (box36653_7_gram124_left.bind (run row36653Orientation.signs 8 0x65826032825031208210a05281502150)) = box36653_7_gram125_run0 := by decide +kernel

private theorem box36653_7_gram125_run : box36653_7_gram124_left.bind (run row36653Orientation.signs 8 0x65826032825031208210a05281502150) = box36653_7_gram125_run0 :=
  box36653_7_gram125_run0_eq

private def box36653_7_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram125_run0 0 0 0 8 (20257553397646) false).map Grid.toRows)
private def box36653_7_gram125_left : Option (Grid 11) := box36653_7_gram125_leftRows.map Grid.ofRows
private theorem box36653_7_gram125_left_eq : splitChild? row36653Orientation.signs box36653_7_gram125_run0 0 0 0 8 (20257553397646) false = box36653_7_gram125_left := by decide +kernel

private def box36653_7_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram125_run0 0 0 0 8 (20257553397646) true).map Grid.toRows)
private def box36653_7_gram125_right : Option (Grid 11) := box36653_7_gram125_rightRows.map Grid.ofRows
private theorem box36653_7_gram125_right_eq : splitChild? row36653Orientation.signs box36653_7_gram125_run0 0 0 0 8 (20257553397646) true = box36653_7_gram125_right := by decide +kernel

private def box36653_7_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram125_left.bind (run row36653Orientation.signs 8 0xa18661a5a165816561a4a65365325320321053a631a6a1656184653264a0a68061205310321053a8a386a685a085a08360834081658031808150))).map Grid.toRows)
private def box36653_7_gram126_run0 : Option (Grid 11) := box36653_7_gram126_run0Rows.map Grid.ofRows
private theorem box36653_7_gram126_run0_eq : (box36653_7_gram125_left.bind (run row36653Orientation.signs 8 0xa18661a5a165816561a4a65365325320321053a631a6a1656184653264a0a68061205310321053a8a386a685a085a08360834081658031808150)) = box36653_7_gram126_run0 := by decide +kernel

private def box36653_7_gram126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram126_run0.bind (run row36653Orientation.signs 8 0xa18661a5a165816561a4a65365325320321053a631a6a1656184653264a0a68061205310321053a8a386))).map Grid.toRows)
private def box36653_7_gram126_run8 : Option (Grid 11) := box36653_7_gram126_run8Rows.map Grid.ofRows
private theorem box36653_7_gram126_run8_eq : (box36653_7_gram126_run0.bind (run row36653Orientation.signs 8 0xa18661a5a165816561a4a65365325320321053a631a6a1656184653264a0a68061205310321053a8a386)) = box36653_7_gram126_run8 := by decide +kernel

private def box36653_7_gram126_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram126_run8.bind (run row36653Orientation.signs 8 0xa18661a5a165816561a4a65365325320321053a631a6a1656184))).map Grid.toRows)
private def box36653_7_gram126_run16 : Option (Grid 11) := box36653_7_gram126_run16Rows.map Grid.ofRows
private theorem box36653_7_gram126_run16_eq : (box36653_7_gram126_run8.bind (run row36653Orientation.signs 8 0xa18661a5a165816561a4a65365325320321053a631a6a1656184)) = box36653_7_gram126_run16 := by decide +kernel

private def box36653_7_gram126_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram126_run16.bind (run row36653Orientation.signs 5 0xa18661a5a165816561a4))).map Grid.toRows)
private def box36653_7_gram126_run24 : Option (Grid 11) := box36653_7_gram126_run24Rows.map Grid.ofRows
private theorem box36653_7_gram126_run24_eq : (box36653_7_gram126_run16.bind (run row36653Orientation.signs 5 0xa18661a5a165816561a4)) = box36653_7_gram126_run24 := by decide +kernel

private theorem box36653_7_gram126_run : box36653_7_gram125_left.bind (run row36653Orientation.signs 29 0xa18661a5a165816561a4a65365325320321053a631a6a1656184653264a0a68061205310321053a8a386a685a085a08360834081658031808150) = box36653_7_gram126_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0xa18661a5a165816561a4a65365325320321053a631a6a1656184653264a0a68061205310321053a8a386a685a085a08360834081658031808150 box36653_7_gram126_run0_eq (run_from_eq row36653Orientation.signs 8 13 0xa18661a5a165816561a4a65365325320321053a631a6a1656184653264a0a68061205310321053a8a386 box36653_7_gram126_run8_eq (run_from_eq row36653Orientation.signs 8 5 0xa18661a5a165816561a4a65365325320321053a631a6a1656184 box36653_7_gram126_run16_eq (box36653_7_gram126_run24_eq)))

def box36653_7_gram126 : Tree 11 := .close 29 0xa18661a5a165816561a4a65365325320321053a631a6a1656184653264a0a68061205310321053a8a386a685a085a08360834081658031808150
private theorem box36653_7_gram126_checked : box36653_7_gram126.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram125_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram126_run (by decide +kernel)

private def box36653_7_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram125_right.bind (run row36653Orientation.signs 4 0x5310a08331808150))).map Grid.toRows)
private def box36653_7_gram127_run0 : Option (Grid 11) := box36653_7_gram127_run0Rows.map Grid.ofRows
private theorem box36653_7_gram127_run0_eq : (box36653_7_gram125_right.bind (run row36653Orientation.signs 4 0x5310a08331808150)) = box36653_7_gram127_run0 := by decide +kernel

private theorem box36653_7_gram127_run : box36653_7_gram125_right.bind (run row36653Orientation.signs 4 0x5310a08331808150) = box36653_7_gram127_run0 :=
  box36653_7_gram127_run0_eq

private def box36653_7_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram127_run0 0 0 5 8 (-121628468289458) false).map Grid.toRows)
private def box36653_7_gram127_left : Option (Grid 11) := box36653_7_gram127_leftRows.map Grid.ofRows
private theorem box36653_7_gram127_left_eq : splitChild? row36653Orientation.signs box36653_7_gram127_run0 0 0 5 8 (-121628468289458) false = box36653_7_gram127_left := by decide +kernel

private def box36653_7_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram127_run0 0 0 5 8 (-121628468289458) true).map Grid.toRows)
private def box36653_7_gram127_right : Option (Grid 11) := box36653_7_gram127_rightRows.map Grid.ofRows
private theorem box36653_7_gram127_right_eq : splitChild? row36653Orientation.signs box36653_7_gram127_run0 0 0 5 8 (-121628468289458) true = box36653_7_gram127_right := by decide +kernel

private def box36653_7_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram127_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_7_gram128_run0 : Option (Grid 11) := box36653_7_gram128_run0Rows.map Grid.ofRows
private theorem box36653_7_gram128_run0_eq : (box36653_7_gram127_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_7_gram128_run0 := by decide +kernel

private theorem box36653_7_gram128_run : box36653_7_gram127_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_7_gram128_run0 :=
  box36653_7_gram128_run0_eq

def box36653_7_gram128 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_7_gram128_checked : box36653_7_gram128.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram127_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram128_run (by decide +kernel)

private def box36653_7_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram127_right.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250))).map Grid.toRows)
private def box36653_7_gram129_run0 : Option (Grid 11) := box36653_7_gram129_run0Rows.map Grid.ofRows
private theorem box36653_7_gram129_run0_eq : (box36653_7_gram127_right.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250)) = box36653_7_gram129_run0 := by decide +kernel

private theorem box36653_7_gram129_run : box36653_7_gram127_right.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250) = box36653_7_gram129_run0 :=
  box36653_7_gram129_run0_eq

def box36653_7_gram129 : Tree 11 := .close 7 0x853053a8a386a685658253808250
private theorem box36653_7_gram129_checked : box36653_7_gram129.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram127_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram129_run (by decide +kernel)

def box36653_7_gram127 : Tree 11 := .split 4 0x5310a08331808150 5 8 (-121628468289458) box36653_7_gram128 box36653_7_gram129
private theorem box36653_7_gram127_checked : box36653_7_gram127.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram125_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram127_run box36653_7_gram127_left_eq box36653_7_gram127_right_eq box36653_7_gram128_checked box36653_7_gram129_checked

def box36653_7_gram125 : Tree 11 := .split 8 0x65826032825031208210a05281502150 0 8 (20257553397646) box36653_7_gram126 box36653_7_gram127
private theorem box36653_7_gram125_checked : box36653_7_gram125.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram124_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram125_run box36653_7_gram125_left_eq box36653_7_gram125_right_eq box36653_7_gram126_checked box36653_7_gram127_checked

private def box36653_7_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram124_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_7_gram130_run0 : Option (Grid 11) := box36653_7_gram130_run0Rows.map Grid.ofRows
private theorem box36653_7_gram130_run0_eq : (box36653_7_gram124_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_7_gram130_run0 := by decide +kernel

private theorem box36653_7_gram130_run : box36653_7_gram124_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_7_gram130_run0 :=
  box36653_7_gram130_run0_eq

private def box36653_7_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram130_run0 0 0 0 8 (20257553397646) false).map Grid.toRows)
private def box36653_7_gram130_left : Option (Grid 11) := box36653_7_gram130_leftRows.map Grid.ofRows
private theorem box36653_7_gram130_left_eq : splitChild? row36653Orientation.signs box36653_7_gram130_run0 0 0 0 8 (20257553397646) false = box36653_7_gram130_left := by decide +kernel

private def box36653_7_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram130_run0 0 0 0 8 (20257553397646) true).map Grid.toRows)
private def box36653_7_gram130_right : Option (Grid 11) := box36653_7_gram130_rightRows.map Grid.ofRows
private theorem box36653_7_gram130_right_eq : splitChild? row36653Orientation.signs box36653_7_gram130_run0 0 0 0 8 (20257553397646) true = box36653_7_gram130_right := by decide +kernel

private def box36653_7_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram130_left.bind (run row36653Orientation.signs 8 0x60844062603264a142a1605140516120321054a64286a1656184a26364536053653254a1a680a1803250315053a8a085a365a05265326032612053103210a685a285608365825380318082508150))).map Grid.toRows)
private def box36653_7_gram131_run0 : Option (Grid 11) := box36653_7_gram131_run0Rows.map Grid.ofRows
private theorem box36653_7_gram131_run0_eq : (box36653_7_gram130_left.bind (run row36653Orientation.signs 8 0x60844062603264a142a1605140516120321054a64286a1656184a26364536053653254a1a680a1803250315053a8a085a365a05265326032612053103210a685a285608365825380318082508150)) = box36653_7_gram131_run0 := by decide +kernel

private def box36653_7_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram131_run0.bind (run row36653Orientation.signs 8 0x60844062603264a142a1605140516120321054a64286a1656184a26364536053653254a1a680a1803250315053a8a085a365a05265326032612053103210))).map Grid.toRows)
private def box36653_7_gram131_run8 : Option (Grid 11) := box36653_7_gram131_run8Rows.map Grid.ofRows
private theorem box36653_7_gram131_run8_eq : (box36653_7_gram131_run0.bind (run row36653Orientation.signs 8 0x60844062603264a142a1605140516120321054a64286a1656184a26364536053653254a1a680a1803250315053a8a085a365a05265326032612053103210)) = box36653_7_gram131_run8 := by decide +kernel

private def box36653_7_gram131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram131_run8.bind (run row36653Orientation.signs 8 0x60844062603264a142a1605140516120321054a64286a1656184a26364536053653254a1a680a1803250315053a8))).map Grid.toRows)
private def box36653_7_gram131_run16 : Option (Grid 11) := box36653_7_gram131_run16Rows.map Grid.ofRows
private theorem box36653_7_gram131_run16_eq : (box36653_7_gram131_run8.bind (run row36653Orientation.signs 8 0x60844062603264a142a1605140516120321054a64286a1656184a26364536053653254a1a680a1803250315053a8)) = box36653_7_gram131_run16 := by decide +kernel

private def box36653_7_gram131_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram131_run16.bind (run row36653Orientation.signs 8 0x60844062603264a142a1605140516120321054a64286a1656184a2636453))).map Grid.toRows)
private def box36653_7_gram131_run24 : Option (Grid 11) := box36653_7_gram131_run24Rows.map Grid.ofRows
private theorem box36653_7_gram131_run24_eq : (box36653_7_gram131_run16.bind (run row36653Orientation.signs 8 0x60844062603264a142a1605140516120321054a64286a1656184a2636453)) = box36653_7_gram131_run24 := by decide +kernel

private def box36653_7_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram131_run24.bind (run row36653Orientation.signs 7 0x60844062603264a142a160514051))).map Grid.toRows)
private def box36653_7_gram131_run32 : Option (Grid 11) := box36653_7_gram131_run32Rows.map Grid.ofRows
private theorem box36653_7_gram131_run32_eq : (box36653_7_gram131_run24.bind (run row36653Orientation.signs 7 0x60844062603264a142a160514051)) = box36653_7_gram131_run32 := by decide +kernel

private theorem box36653_7_gram131_run : box36653_7_gram130_left.bind (run row36653Orientation.signs 39 0x60844062603264a142a1605140516120321054a64286a1656184a26364536053653254a1a680a1803250315053a8a085a365a05265326032612053103210a685a285608365825380318082508150) = box36653_7_gram131_run32 :=
  run_from_eq row36653Orientation.signs 8 31 0x60844062603264a142a1605140516120321054a64286a1656184a26364536053653254a1a680a1803250315053a8a085a365a05265326032612053103210a685a285608365825380318082508150 box36653_7_gram131_run0_eq (run_from_eq row36653Orientation.signs 8 23 0x60844062603264a142a1605140516120321054a64286a1656184a26364536053653254a1a680a1803250315053a8a085a365a05265326032612053103210 box36653_7_gram131_run8_eq (run_from_eq row36653Orientation.signs 8 15 0x60844062603264a142a1605140516120321054a64286a1656184a26364536053653254a1a680a1803250315053a8 box36653_7_gram131_run16_eq (run_from_eq row36653Orientation.signs 8 7 0x60844062603264a142a1605140516120321054a64286a1656184a2636453 box36653_7_gram131_run24_eq (box36653_7_gram131_run32_eq))))

def box36653_7_gram131 : Tree 11 := .close 39 0x60844062603264a142a1605140516120321054a64286a1656184a26364536053653254a1a680a1803250315053a8a085a365a05265326032612053103210a685a285608365825380318082508150
private theorem box36653_7_gram131_checked : box36653_7_gram131.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram130_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram131_run (by decide +kernel)

private theorem box36653_7_gram132_run : box36653_7_gram130_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram130_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram130_right

private def box36653_7_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram130_right 0 0 5 8 (-121628468289458) false).map Grid.toRows)
private def box36653_7_gram132_left : Option (Grid 11) := box36653_7_gram132_leftRows.map Grid.ofRows
private theorem box36653_7_gram132_left_eq : splitChild? row36653Orientation.signs box36653_7_gram130_right 0 0 5 8 (-121628468289458) false = box36653_7_gram132_left := by decide +kernel

private def box36653_7_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram130_right 0 0 5 8 (-121628468289458) true).map Grid.toRows)
private def box36653_7_gram132_right : Option (Grid 11) := box36653_7_gram132_rightRows.map Grid.ofRows
private theorem box36653_7_gram132_right_eq : splitChild? row36653Orientation.signs box36653_7_gram130_right 0 0 5 8 (-121628468289458) true = box36653_7_gram132_right := by decide +kernel

private def box36653_7_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram132_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a052a386a685a28565828250))).map Grid.toRows)
private def box36653_7_gram133_run0 : Option (Grid 11) := box36653_7_gram133_run0Rows.map Grid.ofRows
private theorem box36653_7_gram133_run0_eq : (box36653_7_gram132_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a052a386a685a28565828250)) = box36653_7_gram133_run0 := by decide +kernel

private def box36653_7_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram133_run0.bind (run row36653Orientation.signs 1 0x80a5))).map Grid.toRows)
private def box36653_7_gram133_run8 : Option (Grid 11) := box36653_7_gram133_run8Rows.map Grid.ofRows
private theorem box36653_7_gram133_run8_eq : (box36653_7_gram133_run0.bind (run row36653Orientation.signs 1 0x80a5)) = box36653_7_gram133_run8 := by decide +kernel

private theorem box36653_7_gram133_run : box36653_7_gram132_left.bind (run row36653Orientation.signs 9 0x80a5a085a083a052a386a685a28565828250) = box36653_7_gram133_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x80a5a085a083a052a386a685a28565828250 box36653_7_gram133_run0_eq (box36653_7_gram133_run8_eq)

def box36653_7_gram133 : Tree 11 := .close 9 0x80a5a085a083a052a386a685a28565828250
private theorem box36653_7_gram133_checked : box36653_7_gram133.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram132_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram133_run (by decide +kernel)

private def box36653_7_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram132_right.bind (run row36653Orientation.signs 8 0x80a5a083a052a386a685a28565828250))).map Grid.toRows)
private def box36653_7_gram134_run0 : Option (Grid 11) := box36653_7_gram134_run0Rows.map Grid.ofRows
private theorem box36653_7_gram134_run0_eq : (box36653_7_gram132_right.bind (run row36653Orientation.signs 8 0x80a5a083a052a386a685a28565828250)) = box36653_7_gram134_run0 := by decide +kernel

private theorem box36653_7_gram134_run : box36653_7_gram132_right.bind (run row36653Orientation.signs 8 0x80a5a083a052a386a685a28565828250) = box36653_7_gram134_run0 :=
  box36653_7_gram134_run0_eq

def box36653_7_gram134 : Tree 11 := .close 8 0x80a5a083a052a386a685a28565828250
private theorem box36653_7_gram134_checked : box36653_7_gram134.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram132_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram134_run (by decide +kernel)

def box36653_7_gram132 : Tree 11 := .split 0 0x0 5 8 (-121628468289458) box36653_7_gram133 box36653_7_gram134
private theorem box36653_7_gram132_checked : box36653_7_gram132.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram130_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram132_run box36653_7_gram132_left_eq box36653_7_gram132_right_eq box36653_7_gram133_checked box36653_7_gram134_checked

def box36653_7_gram130 : Tree 11 := .split 1 0x2150 0 8 (20257553397646) box36653_7_gram131 box36653_7_gram132
private theorem box36653_7_gram130_checked : box36653_7_gram130.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram124_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram130_run box36653_7_gram130_left_eq box36653_7_gram130_right_eq box36653_7_gram131_checked box36653_7_gram132_checked

def box36653_7_gram124 : Tree 11 := .split 1 0xa285 0 5 (121628468289456) box36653_7_gram125 box36653_7_gram130
private theorem box36653_7_gram124_checked : box36653_7_gram124.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram122_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram124_run box36653_7_gram124_left_eq box36653_7_gram124_right_eq box36653_7_gram125_checked box36653_7_gram130_checked

def box36653_7_gram122 : Tree 11 := .split 1 0xa083 5 8 (-146971197012410) box36653_7_gram123 box36653_7_gram124
private theorem box36653_7_gram122_checked : box36653_7_gram122.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram121_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram122_run box36653_7_gram122_left_eq box36653_7_gram122_right_eq box36653_7_gram123_checked box36653_7_gram124_checked

private def box36653_7_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram121_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_7_gram135_run0 : Option (Grid 11) := box36653_7_gram135_run0Rows.map Grid.ofRows
private theorem box36653_7_gram135_run0_eq : (box36653_7_gram121_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_7_gram135_run0 := by decide +kernel

private theorem box36653_7_gram135_run : box36653_7_gram121_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_7_gram135_run0 :=
  box36653_7_gram135_run0_eq

private def box36653_7_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram135_run0 0 0 5 8 (-146971197012410) false).map Grid.toRows)
private def box36653_7_gram135_left : Option (Grid 11) := box36653_7_gram135_leftRows.map Grid.ofRows
private theorem box36653_7_gram135_left_eq : splitChild? row36653Orientation.signs box36653_7_gram135_run0 0 0 5 8 (-146971197012410) false = box36653_7_gram135_left := by decide +kernel

private def box36653_7_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram135_run0 0 0 5 8 (-146971197012410) true).map Grid.toRows)
private def box36653_7_gram135_right : Option (Grid 11) := box36653_7_gram135_rightRows.map Grid.ofRows
private theorem box36653_7_gram135_right_eq : splitChild? row36653Orientation.signs box36653_7_gram135_run0 0 0 5 8 (-146971197012410) true = box36653_7_gram135_right := by decide +kernel

private def box36653_7_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram135_left.bind (run row36653Orientation.signs 7 0xa052a685a285605265a854a882a5))).map Grid.toRows)
private def box36653_7_gram136_run0 : Option (Grid 11) := box36653_7_gram136_run0Rows.map Grid.ofRows
private theorem box36653_7_gram136_run0_eq : (box36653_7_gram135_left.bind (run row36653Orientation.signs 7 0xa052a685a285605265a854a882a5)) = box36653_7_gram136_run0 := by decide +kernel

private theorem box36653_7_gram136_run : box36653_7_gram135_left.bind (run row36653Orientation.signs 7 0xa052a685a285605265a854a882a5) = box36653_7_gram136_run0 :=
  box36653_7_gram136_run0_eq

private def box36653_7_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram136_run0 0 0 0 5 (121628468289456) false).map Grid.toRows)
private def box36653_7_gram136_left : Option (Grid 11) := box36653_7_gram136_leftRows.map Grid.ofRows
private theorem box36653_7_gram136_left_eq : splitChild? row36653Orientation.signs box36653_7_gram136_run0 0 0 0 5 (121628468289456) false = box36653_7_gram136_left := by decide +kernel

private def box36653_7_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram136_run0 0 0 0 5 (121628468289456) true).map Grid.toRows)
private def box36653_7_gram136_right : Option (Grid 11) := box36653_7_gram136_rightRows.map Grid.ofRows
private theorem box36653_7_gram136_right_eq : splitChild? row36653Orientation.signs box36653_7_gram136_run0 0 0 0 5 (121628468289456) true = box36653_7_gram136_right := by decide +kernel

private def box36653_7_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram136_left.bind (run row36653Orientation.signs 5 0xa052a285821081502150))).map Grid.toRows)
private def box36653_7_gram137_run0 : Option (Grid 11) := box36653_7_gram137_run0Rows.map Grid.ofRows
private theorem box36653_7_gram137_run0_eq : (box36653_7_gram136_left.bind (run row36653Orientation.signs 5 0xa052a285821081502150)) = box36653_7_gram137_run0 := by decide +kernel

private theorem box36653_7_gram137_run : box36653_7_gram136_left.bind (run row36653Orientation.signs 5 0xa052a285821081502150) = box36653_7_gram137_run0 :=
  box36653_7_gram137_run0_eq

private def box36653_7_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram137_run0 0 0 0 8 (70943010843551) false).map Grid.toRows)
private def box36653_7_gram137_left : Option (Grid 11) := box36653_7_gram137_leftRows.map Grid.ofRows
private theorem box36653_7_gram137_left_eq : splitChild? row36653Orientation.signs box36653_7_gram137_run0 0 0 0 8 (70943010843551) false = box36653_7_gram137_left := by decide +kernel

private def box36653_7_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram137_run0 0 0 0 8 (70943010843551) true).map Grid.toRows)
private def box36653_7_gram137_right : Option (Grid 11) := box36653_7_gram137_rightRows.map Grid.ofRows
private theorem box36653_7_gram137_right_eq : splitChild? row36653Orientation.signs box36653_7_gram137_run0 0 0 0 8 (70943010843551) true = box36653_7_gram137_right := by decide +kernel

private def box36653_7_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram137_left.bind (run row36653Orientation.signs 8 0x80a5a054a083a3605410408664a0a680))).map Grid.toRows)
private def box36653_7_gram138_run0 : Option (Grid 11) := box36653_7_gram138_run0Rows.map Grid.ofRows
private theorem box36653_7_gram138_run0_eq : (box36653_7_gram137_left.bind (run row36653Orientation.signs 8 0x80a5a054a083a3605410408664a0a680)) = box36653_7_gram138_run0 := by decide +kernel

private theorem box36653_7_gram138_run : box36653_7_gram137_left.bind (run row36653Orientation.signs 8 0x80a5a054a083a3605410408664a0a680) = box36653_7_gram138_run0 :=
  box36653_7_gram138_run0_eq

def box36653_7_gram138 : Tree 11 := .close 8 0x80a5a054a083a3605410408664a0a680
private theorem box36653_7_gram138_checked : box36653_7_gram138.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram137_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram138_run (by decide +kernel)

private def box36653_7_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram137_right.bind (run row36653Orientation.signs 8 0xa450a083a360541040a6a680a054a052a285a0838210))).map Grid.toRows)
private def box36653_7_gram139_run0 : Option (Grid 11) := box36653_7_gram139_run0Rows.map Grid.ofRows
private theorem box36653_7_gram139_run0_eq : (box36653_7_gram137_right.bind (run row36653Orientation.signs 8 0xa450a083a360541040a6a680a054a052a285a0838210)) = box36653_7_gram139_run0 := by decide +kernel

private def box36653_7_gram139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram139_run0.bind (run row36653Orientation.signs 3 0xa450a083a360))).map Grid.toRows)
private def box36653_7_gram139_run8 : Option (Grid 11) := box36653_7_gram139_run8Rows.map Grid.ofRows
private theorem box36653_7_gram139_run8_eq : (box36653_7_gram139_run0.bind (run row36653Orientation.signs 3 0xa450a083a360)) = box36653_7_gram139_run8 := by decide +kernel

private theorem box36653_7_gram139_run : box36653_7_gram137_right.bind (run row36653Orientation.signs 11 0xa450a083a360541040a6a680a054a052a285a0838210) = box36653_7_gram139_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa450a083a360541040a6a680a054a052a285a0838210 box36653_7_gram139_run0_eq (box36653_7_gram139_run8_eq)

def box36653_7_gram139 : Tree 11 := .close 11 0xa450a083a360541040a6a680a054a052a285a0838210
private theorem box36653_7_gram139_checked : box36653_7_gram139.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram137_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram139_run (by decide +kernel)

def box36653_7_gram137 : Tree 11 := .split 5 0xa052a285821081502150 0 8 (70943010843551) box36653_7_gram138 box36653_7_gram139
private theorem box36653_7_gram137_checked : box36653_7_gram137.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram136_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram137_run box36653_7_gram137_left_eq box36653_7_gram137_right_eq box36653_7_gram138_checked box36653_7_gram139_checked

private def box36653_7_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram136_right.bind (run row36653Orientation.signs 8 0x65406520651054104086619491846084986464808140408664a040a6a685a083a360652060524051))).map Grid.toRows)
private def box36653_7_gram140_run0 : Option (Grid 11) := box36653_7_gram140_run0Rows.map Grid.ofRows
private theorem box36653_7_gram140_run0_eq : (box36653_7_gram136_right.bind (run row36653Orientation.signs 8 0x65406520651054104086619491846084986464808140408664a040a6a685a083a360652060524051)) = box36653_7_gram140_run0 := by decide +kernel

private def box36653_7_gram140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram140_run0.bind (run row36653Orientation.signs 8 0x654065206510541040866194918460849864648081404086))).map Grid.toRows)
private def box36653_7_gram140_run8 : Option (Grid 11) := box36653_7_gram140_run8Rows.map Grid.ofRows
private theorem box36653_7_gram140_run8_eq : (box36653_7_gram140_run0.bind (run row36653Orientation.signs 8 0x654065206510541040866194918460849864648081404086)) = box36653_7_gram140_run8 := by decide +kernel

private def box36653_7_gram140_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram140_run8.bind (run row36653Orientation.signs 4 0x6540652065105410))).map Grid.toRows)
private def box36653_7_gram140_run16 : Option (Grid 11) := box36653_7_gram140_run16Rows.map Grid.ofRows
private theorem box36653_7_gram140_run16_eq : (box36653_7_gram140_run8.bind (run row36653Orientation.signs 4 0x6540652065105410)) = box36653_7_gram140_run16 := by decide +kernel

private theorem box36653_7_gram140_run : box36653_7_gram136_right.bind (run row36653Orientation.signs 20 0x65406520651054104086619491846084986464808140408664a040a6a685a083a360652060524051) = box36653_7_gram140_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x65406520651054104086619491846084986464808140408664a040a6a685a083a360652060524051 box36653_7_gram140_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x654065206510541040866194918460849864648081404086 box36653_7_gram140_run8_eq (box36653_7_gram140_run16_eq))

def box36653_7_gram140 : Tree 11 := .close 20 0x65406520651054104086619491846084986464808140408664a040a6a685a083a360652060524051
private theorem box36653_7_gram140_checked : box36653_7_gram140.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram136_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram140_run (by decide +kernel)

def box36653_7_gram136 : Tree 11 := .split 7 0xa052a685a285605265a854a882a5 0 5 (121628468289456) box36653_7_gram137 box36653_7_gram140
private theorem box36653_7_gram136_checked : box36653_7_gram136.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram135_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram136_run box36653_7_gram136_left_eq box36653_7_gram136_right_eq box36653_7_gram137_checked box36653_7_gram140_checked

private theorem box36653_7_gram141_run : box36653_7_gram135_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram135_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram135_right

private def box36653_7_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram135_right 0 0 0 5 (121628468289456) false).map Grid.toRows)
private def box36653_7_gram141_left : Option (Grid 11) := box36653_7_gram141_leftRows.map Grid.ofRows
private theorem box36653_7_gram141_left_eq : splitChild? row36653Orientation.signs box36653_7_gram135_right 0 0 0 5 (121628468289456) false = box36653_7_gram141_left := by decide +kernel

private def box36653_7_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram135_right 0 0 0 5 (121628468289456) true).map Grid.toRows)
private def box36653_7_gram141_right : Option (Grid 11) := box36653_7_gram141_rightRows.map Grid.ofRows
private theorem box36653_7_gram141_right_eq : splitChild? row36653Orientation.signs box36653_7_gram135_right 0 0 0 5 (121628468289456) true = box36653_7_gram141_right := by decide +kernel

private def box36653_7_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram141_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_7_gram142_run0 : Option (Grid 11) := box36653_7_gram142_run0Rows.map Grid.ofRows
private theorem box36653_7_gram142_run0_eq : (box36653_7_gram141_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_7_gram142_run0 := by decide +kernel

private theorem box36653_7_gram142_run : box36653_7_gram141_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_7_gram142_run0 :=
  box36653_7_gram142_run0_eq

private def box36653_7_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram142_run0 0 0 0 8 (70943010843551) false).map Grid.toRows)
private def box36653_7_gram142_left : Option (Grid 11) := box36653_7_gram142_leftRows.map Grid.ofRows
private theorem box36653_7_gram142_left_eq : splitChild? row36653Orientation.signs box36653_7_gram142_run0 0 0 0 8 (70943010843551) false = box36653_7_gram142_left := by decide +kernel

private def box36653_7_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram142_run0 0 0 0 8 (70943010843551) true).map Grid.toRows)
private def box36653_7_gram142_right : Option (Grid 11) := box36653_7_gram142_rightRows.map Grid.ofRows
private theorem box36653_7_gram142_right_eq : splitChild? row36653Orientation.signs box36653_7_gram142_run0 0 0 0 8 (70943010843551) true = box36653_7_gram142_right := by decide +kernel

private def box36653_7_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram142_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_7_gram143_run0 : Option (Grid 11) := box36653_7_gram143_run0Rows.map Grid.ofRows
private theorem box36653_7_gram143_run0_eq : (box36653_7_gram142_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_7_gram143_run0 := by decide +kernel

private theorem box36653_7_gram143_run : box36653_7_gram142_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_7_gram143_run0 :=
  box36653_7_gram143_run0_eq

private def box36653_7_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram143_run0 0 0 5 8 (-121628468289458) false).map Grid.toRows)
private def box36653_7_gram143_left : Option (Grid 11) := box36653_7_gram143_leftRows.map Grid.ofRows
private theorem box36653_7_gram143_left_eq : splitChild? row36653Orientation.signs box36653_7_gram143_run0 0 0 5 8 (-121628468289458) false = box36653_7_gram143_left := by decide +kernel

private def box36653_7_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram143_run0 0 0 5 8 (-121628468289458) true).map Grid.toRows)
private def box36653_7_gram143_right : Option (Grid 11) := box36653_7_gram143_rightRows.map Grid.ofRows
private theorem box36653_7_gram143_right_eq : splitChild? row36653Orientation.signs box36653_7_gram143_run0 0 0 5 8 (-121628468289458) true = box36653_7_gram143_right := by decide +kernel

private def box36653_7_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram143_left.bind (run row36653Orientation.signs 5 0x80a5a085a083a052a285))).map Grid.toRows)
private def box36653_7_gram144_run0 : Option (Grid 11) := box36653_7_gram144_run0Rows.map Grid.ofRows
private theorem box36653_7_gram144_run0_eq : (box36653_7_gram143_left.bind (run row36653Orientation.signs 5 0x80a5a085a083a052a285)) = box36653_7_gram144_run0 := by decide +kernel

private theorem box36653_7_gram144_run : box36653_7_gram143_left.bind (run row36653Orientation.signs 5 0x80a5a085a083a052a285) = box36653_7_gram144_run0 :=
  box36653_7_gram144_run0_eq

def box36653_7_gram144 : Tree 11 := .close 5 0x80a5a085a083a052a285
private theorem box36653_7_gram144_checked : box36653_7_gram144.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram143_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram144_run (by decide +kernel)

private def box36653_7_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram143_right.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250))).map Grid.toRows)
private def box36653_7_gram145_run0 : Option (Grid 11) := box36653_7_gram145_run0Rows.map Grid.ofRows
private theorem box36653_7_gram145_run0_eq : (box36653_7_gram143_right.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250)) = box36653_7_gram145_run0 := by decide +kernel

private theorem box36653_7_gram145_run : box36653_7_gram143_right.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250) = box36653_7_gram145_run0 :=
  box36653_7_gram145_run0_eq

def box36653_7_gram145 : Tree 11 := .close 7 0x853053a8a386a685658253808250
private theorem box36653_7_gram145_checked : box36653_7_gram145.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram143_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram145_run (by decide +kernel)

def box36653_7_gram143 : Tree 11 := .split 3 0x531031808150 5 8 (-121628468289458) box36653_7_gram144 box36653_7_gram145
private theorem box36653_7_gram143_checked : box36653_7_gram143.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram142_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram143_run box36653_7_gram143_left_eq box36653_7_gram143_right_eq box36653_7_gram144_checked box36653_7_gram145_checked

private def box36653_7_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram142_right.bind (run row36653Orientation.signs 3 0x8210a0838150))).map Grid.toRows)
private def box36653_7_gram146_run0 : Option (Grid 11) := box36653_7_gram146_run0Rows.map Grid.ofRows
private theorem box36653_7_gram146_run0_eq : (box36653_7_gram142_right.bind (run row36653Orientation.signs 3 0x8210a0838150)) = box36653_7_gram146_run0 := by decide +kernel

private theorem box36653_7_gram146_run : box36653_7_gram142_right.bind (run row36653Orientation.signs 3 0x8210a0838150) = box36653_7_gram146_run0 :=
  box36653_7_gram146_run0_eq

private def box36653_7_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram146_run0 0 0 5 8 (-121628468289458) false).map Grid.toRows)
private def box36653_7_gram146_left : Option (Grid 11) := box36653_7_gram146_leftRows.map Grid.ofRows
private theorem box36653_7_gram146_left_eq : splitChild? row36653Orientation.signs box36653_7_gram146_run0 0 0 5 8 (-121628468289458) false = box36653_7_gram146_left := by decide +kernel

private def box36653_7_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram146_run0 0 0 5 8 (-121628468289458) true).map Grid.toRows)
private def box36653_7_gram146_right : Option (Grid 11) := box36653_7_gram146_rightRows.map Grid.ofRows
private theorem box36653_7_gram146_right_eq : splitChild? row36653Orientation.signs box36653_7_gram146_run0 0 0 5 8 (-121628468289458) true = box36653_7_gram146_right := by decide +kernel

private def box36653_7_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram146_left.bind (run row36653Orientation.signs 8 0x80a5a08350a8a386a685a0856582a052821065a8a2858150))).map Grid.toRows)
private def box36653_7_gram147_run0 : Option (Grid 11) := box36653_7_gram147_run0Rows.map Grid.ofRows
private theorem box36653_7_gram147_run0_eq : (box36653_7_gram146_left.bind (run row36653Orientation.signs 8 0x80a5a08350a8a386a685a0856582a052821065a8a2858150)) = box36653_7_gram147_run0 := by decide +kernel

private def box36653_7_gram147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram147_run0.bind (run row36653Orientation.signs 4 0x80a5a08350a8a386))).map Grid.toRows)
private def box36653_7_gram147_run8 : Option (Grid 11) := box36653_7_gram147_run8Rows.map Grid.ofRows
private theorem box36653_7_gram147_run8_eq : (box36653_7_gram147_run0.bind (run row36653Orientation.signs 4 0x80a5a08350a8a386)) = box36653_7_gram147_run8 := by decide +kernel

private theorem box36653_7_gram147_run : box36653_7_gram146_left.bind (run row36653Orientation.signs 12 0x80a5a08350a8a386a685a0856582a052821065a8a2858150) = box36653_7_gram147_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x80a5a08350a8a386a685a0856582a052821065a8a2858150 box36653_7_gram147_run0_eq (box36653_7_gram147_run8_eq)

def box36653_7_gram147 : Tree 11 := .close 12 0x80a5a08350a8a386a685a0856582a052821065a8a2858150
private theorem box36653_7_gram147_checked : box36653_7_gram147.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram146_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram147_run (by decide +kernel)

private def box36653_7_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram146_right.bind (run row36653Orientation.signs 8 0xa380a35050a880a5a085a083a05253805310a386a685a2856582318082508150))).map Grid.toRows)
private def box36653_7_gram148_run0 : Option (Grid 11) := box36653_7_gram148_run0Rows.map Grid.ofRows
private theorem box36653_7_gram148_run0_eq : (box36653_7_gram146_right.bind (run row36653Orientation.signs 8 0xa380a35050a880a5a085a083a05253805310a386a685a2856582318082508150)) = box36653_7_gram148_run0 := by decide +kernel

private def box36653_7_gram148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram148_run0.bind (run row36653Orientation.signs 8 0xa380a35050a880a5a085a083a0525380))).map Grid.toRows)
private def box36653_7_gram148_run8 : Option (Grid 11) := box36653_7_gram148_run8Rows.map Grid.ofRows
private theorem box36653_7_gram148_run8_eq : (box36653_7_gram148_run0.bind (run row36653Orientation.signs 8 0xa380a35050a880a5a085a083a0525380)) = box36653_7_gram148_run8 := by decide +kernel

private theorem box36653_7_gram148_run : box36653_7_gram146_right.bind (run row36653Orientation.signs 16 0xa380a35050a880a5a085a083a05253805310a386a685a2856582318082508150) = box36653_7_gram148_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa380a35050a880a5a085a083a05253805310a386a685a2856582318082508150 box36653_7_gram148_run0_eq (box36653_7_gram148_run8_eq)

def box36653_7_gram148 : Tree 11 := .close 16 0xa380a35050a880a5a085a083a05253805310a386a685a2856582318082508150
private theorem box36653_7_gram148_checked : box36653_7_gram148.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram146_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram148_run (by decide +kernel)

def box36653_7_gram146 : Tree 11 := .split 3 0x8210a0838150 5 8 (-121628468289458) box36653_7_gram147 box36653_7_gram148
private theorem box36653_7_gram146_checked : box36653_7_gram146.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram142_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram146_run box36653_7_gram146_left_eq box36653_7_gram146_right_eq box36653_7_gram147_checked box36653_7_gram148_checked

def box36653_7_gram142 : Tree 11 := .split 1 0x2150 0 8 (70943010843551) box36653_7_gram143 box36653_7_gram146
private theorem box36653_7_gram142_checked : box36653_7_gram142.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram141_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram142_run box36653_7_gram142_left_eq box36653_7_gram142_right_eq box36653_7_gram143_checked box36653_7_gram146_checked

private def box36653_7_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram141_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_7_gram149_run0 : Option (Grid 11) := box36653_7_gram149_run0Rows.map Grid.ofRows
private theorem box36653_7_gram149_run0_eq : (box36653_7_gram141_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_7_gram149_run0 := by decide +kernel

private theorem box36653_7_gram149_run : box36653_7_gram141_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_7_gram149_run0 :=
  box36653_7_gram149_run0_eq

private def box36653_7_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram149_run0 0 0 0 8 (70943010843551) false).map Grid.toRows)
private def box36653_7_gram149_left : Option (Grid 11) := box36653_7_gram149_leftRows.map Grid.ofRows
private theorem box36653_7_gram149_left_eq : splitChild? row36653Orientation.signs box36653_7_gram149_run0 0 0 0 8 (70943010843551) false = box36653_7_gram149_left := by decide +kernel

private def box36653_7_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram149_run0 0 0 0 8 (70943010843551) true).map Grid.toRows)
private def box36653_7_gram149_right : Option (Grid 11) := box36653_7_gram149_rightRows.map Grid.ofRows
private theorem box36653_7_gram149_right_eq : splitChild? row36653Orientation.signs box36653_7_gram149_run0 0 0 0 8 (70943010843551) true = box36653_7_gram149_right := by decide +kernel

private def box36653_7_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram149_left.bind (run row36653Orientation.signs 4 0x5310a08331808150))).map Grid.toRows)
private def box36653_7_gram150_run0 : Option (Grid 11) := box36653_7_gram150_run0Rows.map Grid.ofRows
private theorem box36653_7_gram150_run0_eq : (box36653_7_gram149_left.bind (run row36653Orientation.signs 4 0x5310a08331808150)) = box36653_7_gram150_run0 := by decide +kernel

private theorem box36653_7_gram150_run : box36653_7_gram149_left.bind (run row36653Orientation.signs 4 0x5310a08331808150) = box36653_7_gram150_run0 :=
  box36653_7_gram150_run0_eq

private def box36653_7_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram150_run0 0 0 5 8 (-121628468289458) false).map Grid.toRows)
private def box36653_7_gram150_left : Option (Grid 11) := box36653_7_gram150_leftRows.map Grid.ofRows
private theorem box36653_7_gram150_left_eq : splitChild? row36653Orientation.signs box36653_7_gram150_run0 0 0 5 8 (-121628468289458) false = box36653_7_gram150_left := by decide +kernel

private def box36653_7_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram150_run0 0 0 5 8 (-121628468289458) true).map Grid.toRows)
private def box36653_7_gram150_right : Option (Grid 11) := box36653_7_gram150_rightRows.map Grid.ofRows
private theorem box36653_7_gram150_right_eq : splitChild? row36653Orientation.signs box36653_7_gram150_run0 0 0 5 8 (-121628468289458) true = box36653_7_gram150_right := by decide +kernel

private def box36653_7_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram150_left.bind (run row36653Orientation.signs 8 0x54305410431053a84086605264a0a6804380a36065106184605264a0a68065106184605264a0651060526510618464a0a6806120a685a052605265a8a2858150))).map Grid.toRows)
private def box36653_7_gram151_run0 : Option (Grid 11) := box36653_7_gram151_run0Rows.map Grid.ofRows
private theorem box36653_7_gram151_run0_eq : (box36653_7_gram150_left.bind (run row36653Orientation.signs 8 0x54305410431053a84086605264a0a6804380a36065106184605264a0a68065106184605264a0651060526510618464a0a6806120a685a052605265a8a2858150)) = box36653_7_gram151_run0 := by decide +kernel

private def box36653_7_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram151_run0.bind (run row36653Orientation.signs 8 0x54305410431053a84086605264a0a6804380a36065106184605264a0a68065106184605264a0651060526510618464a0))).map Grid.toRows)
private def box36653_7_gram151_run8 : Option (Grid 11) := box36653_7_gram151_run8Rows.map Grid.ofRows
private theorem box36653_7_gram151_run8_eq : (box36653_7_gram151_run0.bind (run row36653Orientation.signs 8 0x54305410431053a84086605264a0a6804380a36065106184605264a0a68065106184605264a0651060526510618464a0)) = box36653_7_gram151_run8 := by decide +kernel

private def box36653_7_gram151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram151_run8.bind (run row36653Orientation.signs 8 0x54305410431053a84086605264a0a6804380a36065106184605264a0a6806510))).map Grid.toRows)
private def box36653_7_gram151_run16 : Option (Grid 11) := box36653_7_gram151_run16Rows.map Grid.ofRows
private theorem box36653_7_gram151_run16_eq : (box36653_7_gram151_run8.bind (run row36653Orientation.signs 8 0x54305410431053a84086605264a0a6804380a36065106184605264a0a6806510)) = box36653_7_gram151_run16 := by decide +kernel

private def box36653_7_gram151_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram151_run16.bind (run row36653Orientation.signs 8 0x54305410431053a84086605264a0a680))).map Grid.toRows)
private def box36653_7_gram151_run24 : Option (Grid 11) := box36653_7_gram151_run24Rows.map Grid.ofRows
private theorem box36653_7_gram151_run24_eq : (box36653_7_gram151_run16.bind (run row36653Orientation.signs 8 0x54305410431053a84086605264a0a680)) = box36653_7_gram151_run24 := by decide +kernel

private theorem box36653_7_gram151_run : box36653_7_gram150_left.bind (run row36653Orientation.signs 32 0x54305410431053a84086605264a0a6804380a36065106184605264a0a68065106184605264a0651060526510618464a0a6806120a685a052605265a8a2858150) = box36653_7_gram151_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x54305410431053a84086605264a0a6804380a36065106184605264a0a68065106184605264a0651060526510618464a0a6806120a685a052605265a8a2858150 box36653_7_gram151_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x54305410431053a84086605264a0a6804380a36065106184605264a0a68065106184605264a0651060526510618464a0 box36653_7_gram151_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x54305410431053a84086605264a0a6804380a36065106184605264a0a6806510 box36653_7_gram151_run16_eq (box36653_7_gram151_run24_eq)))

def box36653_7_gram151 : Tree 11 := .close 32 0x54305410431053a84086605264a0a6804380a36065106184605264a0a68065106184605264a0651060526510618464a0a6806120a685a052605265a8a2858150
private theorem box36653_7_gram151_checked : box36653_7_gram151.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram150_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram151_run (by decide +kernel)

private def box36653_7_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram150_right.bind (run row36653Orientation.signs 8 0x53a8a36553a8a386a685658253808250))).map Grid.toRows)
private def box36653_7_gram152_run0 : Option (Grid 11) := box36653_7_gram152_run0Rows.map Grid.ofRows
private theorem box36653_7_gram152_run0_eq : (box36653_7_gram150_right.bind (run row36653Orientation.signs 8 0x53a8a36553a8a386a685658253808250)) = box36653_7_gram152_run0 := by decide +kernel

private theorem box36653_7_gram152_run : box36653_7_gram150_right.bind (run row36653Orientation.signs 8 0x53a8a36553a8a386a685658253808250) = box36653_7_gram152_run0 :=
  box36653_7_gram152_run0_eq

def box36653_7_gram152 : Tree 11 := .close 8 0x53a8a36553a8a386a685658253808250
private theorem box36653_7_gram152_checked : box36653_7_gram152.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram150_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram152_run (by decide +kernel)

def box36653_7_gram150 : Tree 11 := .split 4 0x5310a08331808150 5 8 (-121628468289458) box36653_7_gram151 box36653_7_gram152
private theorem box36653_7_gram150_checked : box36653_7_gram150.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram149_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram150_run box36653_7_gram150_left_eq box36653_7_gram150_right_eq box36653_7_gram151_checked box36653_7_gram152_checked

private def box36653_7_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram149_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_7_gram153_run0 : Option (Grid 11) := box36653_7_gram153_run0Rows.map Grid.ofRows
private theorem box36653_7_gram153_run0_eq : (box36653_7_gram149_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_7_gram153_run0 := by decide +kernel

private theorem box36653_7_gram153_run : box36653_7_gram149_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_7_gram153_run0 :=
  box36653_7_gram153_run0_eq

private def box36653_7_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram153_run0 0 0 5 8 (-121628468289458) false).map Grid.toRows)
private def box36653_7_gram153_left : Option (Grid 11) := box36653_7_gram153_leftRows.map Grid.ofRows
private theorem box36653_7_gram153_left_eq : splitChild? row36653Orientation.signs box36653_7_gram153_run0 0 0 5 8 (-121628468289458) false = box36653_7_gram153_left := by decide +kernel

private def box36653_7_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram153_run0 0 0 5 8 (-121628468289458) true).map Grid.toRows)
private def box36653_7_gram153_right : Option (Grid 11) := box36653_7_gram153_rightRows.map Grid.ofRows
private theorem box36653_7_gram153_right_eq : splitChild? row36653Orientation.signs box36653_7_gram153_run0 0 0 5 8 (-121628468289458) true = box36653_7_gram153_right := by decide +kernel

private def box36653_7_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram153_left.bind (run row36653Orientation.signs 8 0x64a0a052a685a28561526052821065a88150))).map Grid.toRows)
private def box36653_7_gram154_run0 : Option (Grid 11) := box36653_7_gram154_run0Rows.map Grid.ofRows
private theorem box36653_7_gram154_run0_eq : (box36653_7_gram153_left.bind (run row36653Orientation.signs 8 0x64a0a052a685a28561526052821065a88150)) = box36653_7_gram154_run0 := by decide +kernel

private def box36653_7_gram154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram154_run0.bind (run row36653Orientation.signs 1 0x64a0))).map Grid.toRows)
private def box36653_7_gram154_run8 : Option (Grid 11) := box36653_7_gram154_run8Rows.map Grid.ofRows
private theorem box36653_7_gram154_run8_eq : (box36653_7_gram154_run0.bind (run row36653Orientation.signs 1 0x64a0)) = box36653_7_gram154_run8 := by decide +kernel

private theorem box36653_7_gram154_run : box36653_7_gram153_left.bind (run row36653Orientation.signs 9 0x64a0a052a685a28561526052821065a88150) = box36653_7_gram154_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x64a0a052a685a28561526052821065a88150 box36653_7_gram154_run0_eq (box36653_7_gram154_run8_eq)

private def box36653_7_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram154_run8 0 0 0 5 (134299832650932) false).map Grid.toRows)
private def box36653_7_gram154_left : Option (Grid 11) := box36653_7_gram154_leftRows.map Grid.ofRows
private theorem box36653_7_gram154_left_eq : splitChild? row36653Orientation.signs box36653_7_gram154_run8 0 0 0 5 (134299832650932) false = box36653_7_gram154_left := by decide +kernel

private def box36653_7_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram154_run8 0 0 0 5 (134299832650932) true).map Grid.toRows)
private def box36653_7_gram154_right : Option (Grid 11) := box36653_7_gram154_rightRows.map Grid.ofRows
private theorem box36653_7_gram154_right_eq : splitChild? row36653Orientation.signs box36653_7_gram154_run8 0 0 0 5 (134299832650932) true = box36653_7_gram154_right := by decide +kernel

private def box36653_7_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram154_left.bind (run row36653Orientation.signs 8 0xa680a630a386a685a085a06565826052651082106184825081502150))).map Grid.toRows)
private def box36653_7_gram155_run0 : Option (Grid 11) := box36653_7_gram155_run0Rows.map Grid.ofRows
private theorem box36653_7_gram155_run0_eq : (box36653_7_gram154_left.bind (run row36653Orientation.signs 8 0xa680a630a386a685a085a06565826052651082106184825081502150)) = box36653_7_gram155_run0 := by decide +kernel

private def box36653_7_gram155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram155_run0.bind (run row36653Orientation.signs 6 0xa680a630a386a685a085a065))).map Grid.toRows)
private def box36653_7_gram155_run8 : Option (Grid 11) := box36653_7_gram155_run8Rows.map Grid.ofRows
private theorem box36653_7_gram155_run8_eq : (box36653_7_gram155_run0.bind (run row36653Orientation.signs 6 0xa680a630a386a685a085a065)) = box36653_7_gram155_run8 := by decide +kernel

private theorem box36653_7_gram155_run : box36653_7_gram154_left.bind (run row36653Orientation.signs 14 0xa680a630a386a685a085a06565826052651082106184825081502150) = box36653_7_gram155_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa680a630a386a685a085a06565826052651082106184825081502150 box36653_7_gram155_run0_eq (box36653_7_gram155_run8_eq)

def box36653_7_gram155 : Tree 11 := .close 14 0xa680a630a386a685a085a06565826052651082106184825081502150
private theorem box36653_7_gram155_checked : box36653_7_gram155.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram154_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram155_run (by decide +kernel)

private def box36653_7_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram154_right.bind (run row36653Orientation.signs 8 0x4086605264314380316061206510618460524051318081502150))).map Grid.toRows)
private def box36653_7_gram156_run0 : Option (Grid 11) := box36653_7_gram156_run0Rows.map Grid.ofRows
private theorem box36653_7_gram156_run0_eq : (box36653_7_gram154_right.bind (run row36653Orientation.signs 8 0x4086605264314380316061206510618460524051318081502150)) = box36653_7_gram156_run0 := by decide +kernel

private def box36653_7_gram156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram156_run0.bind (run row36653Orientation.signs 5 0x40866052643143803160))).map Grid.toRows)
private def box36653_7_gram156_run8 : Option (Grid 11) := box36653_7_gram156_run8Rows.map Grid.ofRows
private theorem box36653_7_gram156_run8_eq : (box36653_7_gram156_run0.bind (run row36653Orientation.signs 5 0x40866052643143803160)) = box36653_7_gram156_run8 := by decide +kernel

private theorem box36653_7_gram156_run : box36653_7_gram154_right.bind (run row36653Orientation.signs 13 0x4086605264314380316061206510618460524051318081502150) = box36653_7_gram156_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x4086605264314380316061206510618460524051318081502150 box36653_7_gram156_run0_eq (box36653_7_gram156_run8_eq)

def box36653_7_gram156 : Tree 11 := .close 13 0x4086605264314380316061206510618460524051318081502150
private theorem box36653_7_gram156_checked : box36653_7_gram156.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram154_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram156_run (by decide +kernel)

def box36653_7_gram154 : Tree 11 := .split 9 0x64a0a052a685a28561526052821065a88150 0 5 (134299832650932) box36653_7_gram155 box36653_7_gram156
private theorem box36653_7_gram154_checked : box36653_7_gram154.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram153_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram154_run box36653_7_gram154_left_eq box36653_7_gram154_right_eq box36653_7_gram155_checked box36653_7_gram156_checked

private def box36653_7_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram153_right.bind (run row36653Orientation.signs 8 0xa380a35050a880a5a083a350a085a05253805310a285318082508150))).map Grid.toRows)
private def box36653_7_gram157_run0 : Option (Grid 11) := box36653_7_gram157_run0Rows.map Grid.ofRows
private theorem box36653_7_gram157_run0_eq : (box36653_7_gram153_right.bind (run row36653Orientation.signs 8 0xa380a35050a880a5a083a350a085a05253805310a285318082508150)) = box36653_7_gram157_run0 := by decide +kernel

private def box36653_7_gram157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram157_run0.bind (run row36653Orientation.signs 6 0xa380a35050a880a5a083a350))).map Grid.toRows)
private def box36653_7_gram157_run8 : Option (Grid 11) := box36653_7_gram157_run8Rows.map Grid.ofRows
private theorem box36653_7_gram157_run8_eq : (box36653_7_gram157_run0.bind (run row36653Orientation.signs 6 0xa380a35050a880a5a083a350)) = box36653_7_gram157_run8 := by decide +kernel

private theorem box36653_7_gram157_run : box36653_7_gram153_right.bind (run row36653Orientation.signs 14 0xa380a35050a880a5a083a350a085a05253805310a285318082508150) = box36653_7_gram157_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa380a35050a880a5a083a350a085a05253805310a285318082508150 box36653_7_gram157_run0_eq (box36653_7_gram157_run8_eq)

def box36653_7_gram157 : Tree 11 := .close 14 0xa380a35050a880a5a083a350a085a05253805310a285318082508150
private theorem box36653_7_gram157_checked : box36653_7_gram157.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram153_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram157_run (by decide +kernel)

def box36653_7_gram153 : Tree 11 := .split 1 0xa083 5 8 (-121628468289458) box36653_7_gram154 box36653_7_gram157
private theorem box36653_7_gram153_checked : box36653_7_gram153.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram149_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram153_run box36653_7_gram153_left_eq box36653_7_gram153_right_eq box36653_7_gram154_checked box36653_7_gram157_checked

def box36653_7_gram149 : Tree 11 := .split 2 0x40512150 0 8 (70943010843551) box36653_7_gram150 box36653_7_gram153
private theorem box36653_7_gram149_checked : box36653_7_gram149.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram141_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram149_run box36653_7_gram149_left_eq box36653_7_gram149_right_eq box36653_7_gram150_checked box36653_7_gram153_checked

def box36653_7_gram141 : Tree 11 := .split 0 0x0 0 5 (121628468289456) box36653_7_gram142 box36653_7_gram149
private theorem box36653_7_gram141_checked : box36653_7_gram141.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram135_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram141_run box36653_7_gram141_left_eq box36653_7_gram141_right_eq box36653_7_gram142_checked box36653_7_gram149_checked

def box36653_7_gram135 : Tree 11 := .split 1 0xa083 5 8 (-146971197012410) box36653_7_gram136 box36653_7_gram141
private theorem box36653_7_gram135_checked : box36653_7_gram135.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram121_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram135_run box36653_7_gram135_left_eq box36653_7_gram135_right_eq box36653_7_gram136_checked box36653_7_gram141_checked

def box36653_7_gram121 : Tree 11 := .split 1 0x2150 0 8 (45600282120599) box36653_7_gram122 box36653_7_gram135
theorem box36653_7_gram121_checked : box36653_7_gram121.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram120_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram121_run box36653_7_gram121_left_eq box36653_7_gram121_right_eq box36653_7_gram122_checked box36653_7_gram135_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

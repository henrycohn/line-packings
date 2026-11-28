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
private def box36653_2_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram268_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_2_gram269_run0 : Option (Grid 11) := box36653_2_gram269_run0Rows.map Grid.ofRows
private theorem box36653_2_gram269_run0_eq : (box36653_2_gram268_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_2_gram269_run0 := by decide +kernel

private theorem box36653_2_gram269_run : box36653_2_gram268_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_2_gram269_run0 :=
  box36653_2_gram269_run0_eq

private def box36653_2_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram269_run0 0 0 0 8 (143861397634743) false).map Grid.toRows)
private def box36653_2_gram269_left : Option (Grid 11) := box36653_2_gram269_leftRows.map Grid.ofRows
private theorem box36653_2_gram269_left_eq : splitChild? row36653Orientation.signs box36653_2_gram269_run0 0 0 0 8 (143861397634743) false = box36653_2_gram269_left := by decide +kernel

private def box36653_2_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram269_run0 0 0 0 8 (143861397634743) true).map Grid.toRows)
private def box36653_2_gram269_right : Option (Grid 11) := box36653_2_gram269_rightRows.map Grid.ofRows
private theorem box36653_2_gram269_right_eq : splitChild? row36653Orientation.signs box36653_2_gram269_run0 0 0 0 8 (143861397634743) true = box36653_2_gram269_right := by decide +kernel

private def box36653_2_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram269_left.bind (run row36653Orientation.signs 1 0x3180))).map Grid.toRows)
private def box36653_2_gram270_run0 : Option (Grid 11) := box36653_2_gram270_run0Rows.map Grid.ofRows
private theorem box36653_2_gram270_run0_eq : (box36653_2_gram269_left.bind (run row36653Orientation.signs 1 0x3180)) = box36653_2_gram270_run0 := by decide +kernel

private theorem box36653_2_gram270_run : box36653_2_gram269_left.bind (run row36653Orientation.signs 1 0x3180) = box36653_2_gram270_run0 :=
  box36653_2_gram270_run0_eq

private def box36653_2_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram270_run0 0 0 5 8 (-40569534647558) false).map Grid.toRows)
private def box36653_2_gram270_left : Option (Grid 11) := box36653_2_gram270_leftRows.map Grid.ofRows
private theorem box36653_2_gram270_left_eq : splitChild? row36653Orientation.signs box36653_2_gram270_run0 0 0 5 8 (-40569534647558) false = box36653_2_gram270_left := by decide +kernel

private def box36653_2_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram270_run0 0 0 5 8 (-40569534647558) true).map Grid.toRows)
private def box36653_2_gram270_right : Option (Grid 11) := box36653_2_gram270_rightRows.map Grid.ofRows
private theorem box36653_2_gram270_right_eq : splitChild? row36653Orientation.signs box36653_2_gram270_run0 0 0 5 8 (-40569534647558) true = box36653_2_gram270_right := by decide +kernel

private def box36653_2_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram270_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_2_gram271_run0 : Option (Grid 11) := box36653_2_gram271_run0Rows.map Grid.ofRows
private theorem box36653_2_gram271_run0_eq : (box36653_2_gram270_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_2_gram271_run0 := by decide +kernel

private theorem box36653_2_gram271_run : box36653_2_gram270_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_2_gram271_run0 :=
  box36653_2_gram271_run0_eq

private def box36653_2_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram271_run0 0 0 0 5 (118038431887946) false).map Grid.toRows)
private def box36653_2_gram271_left : Option (Grid 11) := box36653_2_gram271_leftRows.map Grid.ofRows
private theorem box36653_2_gram271_left_eq : splitChild? row36653Orientation.signs box36653_2_gram271_run0 0 0 0 5 (118038431887946) false = box36653_2_gram271_left := by decide +kernel

private def box36653_2_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram271_run0 0 0 0 5 (118038431887946) true).map Grid.toRows)
private def box36653_2_gram271_right : Option (Grid 11) := box36653_2_gram271_rightRows.map Grid.ofRows
private theorem box36653_2_gram271_right_eq : splitChild? row36653Orientation.signs box36653_2_gram271_run0 0 0 0 5 (118038431887946) true = box36653_2_gram271_right := by decide +kernel

private theorem box36653_2_gram272_run : box36653_2_gram271_left.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram271_left :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram271_left

private def box36653_2_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram271_left 0 0 0 8 (118038431887946) false).map Grid.toRows)
private def box36653_2_gram272_left : Option (Grid 11) := box36653_2_gram272_leftRows.map Grid.ofRows
private theorem box36653_2_gram272_left_eq : splitChild? row36653Orientation.signs box36653_2_gram271_left 0 0 0 8 (118038431887946) false = box36653_2_gram272_left := by decide +kernel

private def box36653_2_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram271_left 0 0 0 8 (118038431887946) true).map Grid.toRows)
private def box36653_2_gram272_right : Option (Grid 11) := box36653_2_gram272_rightRows.map Grid.ofRows
private theorem box36653_2_gram272_right_eq : splitChild? row36653Orientation.signs box36653_2_gram271_left 0 0 0 8 (118038431887946) true = box36653_2_gram272_right := by decide +kernel

private def box36653_2_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram272_left.bind (run row36653Orientation.signs 8 0x8053853053a8a384538043805310408131808150))).map Grid.toRows)
private def box36653_2_gram273_run0 : Option (Grid 11) := box36653_2_gram273_run0Rows.map Grid.ofRows
private theorem box36653_2_gram273_run0_eq : (box36653_2_gram272_left.bind (run row36653Orientation.signs 8 0x8053853053a8a384538043805310408131808150)) = box36653_2_gram273_run0 := by decide +kernel

private def box36653_2_gram273_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram273_run0.bind (run row36653Orientation.signs 2 0x80538530))).map Grid.toRows)
private def box36653_2_gram273_run8 : Option (Grid 11) := box36653_2_gram273_run8Rows.map Grid.ofRows
private theorem box36653_2_gram273_run8_eq : (box36653_2_gram273_run0.bind (run row36653Orientation.signs 2 0x80538530)) = box36653_2_gram273_run8 := by decide +kernel

private theorem box36653_2_gram273_run : box36653_2_gram272_left.bind (run row36653Orientation.signs 10 0x8053853053a8a384538043805310408131808150) = box36653_2_gram273_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x8053853053a8a384538043805310408131808150 box36653_2_gram273_run0_eq (box36653_2_gram273_run8_eq)

def box36653_2_gram273 : Tree 11 := .close 10 0x8053853053a8a384538043805310408131808150
private theorem box36653_2_gram273_checked : box36653_2_gram273.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram272_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram273_run (by decide +kernel)

private def box36653_2_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram272_right.bind (run row36653Orientation.signs 8 0x853053a8a38443804081815050835380531040833180))).map Grid.toRows)
private def box36653_2_gram274_run0 : Option (Grid 11) := box36653_2_gram274_run0Rows.map Grid.ofRows
private theorem box36653_2_gram274_run0_eq : (box36653_2_gram272_right.bind (run row36653Orientation.signs 8 0x853053a8a38443804081815050835380531040833180)) = box36653_2_gram274_run0 := by decide +kernel

private def box36653_2_gram274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram274_run0.bind (run row36653Orientation.signs 3 0x853053a8a384))).map Grid.toRows)
private def box36653_2_gram274_run8 : Option (Grid 11) := box36653_2_gram274_run8Rows.map Grid.ofRows
private theorem box36653_2_gram274_run8_eq : (box36653_2_gram274_run0.bind (run row36653Orientation.signs 3 0x853053a8a384)) = box36653_2_gram274_run8 := by decide +kernel

private theorem box36653_2_gram274_run : box36653_2_gram272_right.bind (run row36653Orientation.signs 11 0x853053a8a38443804081815050835380531040833180) = box36653_2_gram274_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x853053a8a38443804081815050835380531040833180 box36653_2_gram274_run0_eq (box36653_2_gram274_run8_eq)

def box36653_2_gram274 : Tree 11 := .close 11 0x853053a8a38443804081815050835380531040833180
private theorem box36653_2_gram274_checked : box36653_2_gram274.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram272_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram274_run (by decide +kernel)

def box36653_2_gram272 : Tree 11 := .split 0 0x0 0 8 (118038431887946) box36653_2_gram273 box36653_2_gram274
private theorem box36653_2_gram272_checked : box36653_2_gram272.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram271_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram272_run box36653_2_gram272_left_eq box36653_2_gram272_right_eq box36653_2_gram273_checked box36653_2_gram274_checked

private def box36653_2_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram271_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_2_gram275_run0 : Option (Grid 11) := box36653_2_gram275_run0Rows.map Grid.ofRows
private theorem box36653_2_gram275_run0_eq : (box36653_2_gram271_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_2_gram275_run0 := by decide +kernel

private theorem box36653_2_gram275_run : box36653_2_gram271_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_2_gram275_run0 :=
  box36653_2_gram275_run0_eq

private def box36653_2_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram275_run0 0 0 0 8 (118038431887946) false).map Grid.toRows)
private def box36653_2_gram275_left : Option (Grid 11) := box36653_2_gram275_leftRows.map Grid.ofRows
private theorem box36653_2_gram275_left_eq : splitChild? row36653Orientation.signs box36653_2_gram275_run0 0 0 0 8 (118038431887946) false = box36653_2_gram275_left := by decide +kernel

private def box36653_2_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram275_run0 0 0 0 8 (118038431887946) true).map Grid.toRows)
private def box36653_2_gram275_right : Option (Grid 11) := box36653_2_gram275_rightRows.map Grid.ofRows
private theorem box36653_2_gram275_right_eq : splitChild? row36653Orientation.signs box36653_2_gram275_run0 0 0 0 8 (118038431887946) true = box36653_2_gram275_right := by decide +kernel

private def box36653_2_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram275_left.bind (run row36653Orientation.signs 5 0xa0835310a38443803180))).map Grid.toRows)
private def box36653_2_gram276_run0 : Option (Grid 11) := box36653_2_gram276_run0Rows.map Grid.ofRows
private theorem box36653_2_gram276_run0_eq : (box36653_2_gram275_left.bind (run row36653Orientation.signs 5 0xa0835310a38443803180)) = box36653_2_gram276_run0 := by decide +kernel

private theorem box36653_2_gram276_run : box36653_2_gram275_left.bind (run row36653Orientation.signs 5 0xa0835310a38443803180) = box36653_2_gram276_run0 :=
  box36653_2_gram276_run0_eq

private def box36653_2_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram276_run0 0 0 5 8 (-66392500394355) false).map Grid.toRows)
private def box36653_2_gram276_left : Option (Grid 11) := box36653_2_gram276_leftRows.map Grid.ofRows
private theorem box36653_2_gram276_left_eq : splitChild? row36653Orientation.signs box36653_2_gram276_run0 0 0 5 8 (-66392500394355) false = box36653_2_gram276_left := by decide +kernel

private def box36653_2_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram276_run0 0 0 5 8 (-66392500394355) true).map Grid.toRows)
private def box36653_2_gram276_right : Option (Grid 11) := box36653_2_gram276_rightRows.map Grid.ofRows
private theorem box36653_2_gram276_right_eq : splitChild? row36653Orientation.signs box36653_2_gram276_run0 0 0 5 8 (-66392500394355) true = box36653_2_gram276_right := by decide +kernel

private def box36653_2_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram276_left.bind (run row36653Orientation.signs 7 0x83a0a380a340a085a052a2858250))).map Grid.toRows)
private def box36653_2_gram277_run0 : Option (Grid 11) := box36653_2_gram277_run0Rows.map Grid.ofRows
private theorem box36653_2_gram277_run0_eq : (box36653_2_gram276_left.bind (run row36653Orientation.signs 7 0x83a0a380a340a085a052a2858250)) = box36653_2_gram277_run0 := by decide +kernel

private theorem box36653_2_gram277_run : box36653_2_gram276_left.bind (run row36653Orientation.signs 7 0x83a0a380a340a085a052a2858250) = box36653_2_gram277_run0 :=
  box36653_2_gram277_run0_eq

def box36653_2_gram277 : Tree 11 := .close 7 0x83a0a380a340a085a052a2858250
private theorem box36653_2_gram277_checked : box36653_2_gram277.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram276_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram277_run (by decide +kernel)

private def box36653_2_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram276_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_2_gram278_run0 : Option (Grid 11) := box36653_2_gram278_run0Rows.map Grid.ofRows
private theorem box36653_2_gram278_run0_eq : (box36653_2_gram276_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_2_gram278_run0 := by decide +kernel

private theorem box36653_2_gram278_run : box36653_2_gram276_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_2_gram278_run0 :=
  box36653_2_gram278_run0_eq

def box36653_2_gram278 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_2_gram278_checked : box36653_2_gram278.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram276_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram278_run (by decide +kernel)

def box36653_2_gram276 : Tree 11 := .split 5 0xa0835310a38443803180 5 8 (-66392500394355) box36653_2_gram277 box36653_2_gram278
private theorem box36653_2_gram276_checked : box36653_2_gram276.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram275_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram276_run box36653_2_gram276_left_eq box36653_2_gram276_right_eq box36653_2_gram277_checked box36653_2_gram278_checked

private def box36653_2_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram275_right.bind (run row36653Orientation.signs 8 0xa3846483a64343805310421040833180))).map Grid.toRows)
private def box36653_2_gram279_run0 : Option (Grid 11) := box36653_2_gram279_run0Rows.map Grid.ofRows
private theorem box36653_2_gram279_run0_eq : (box36653_2_gram275_right.bind (run row36653Orientation.signs 8 0xa3846483a64343805310421040833180)) = box36653_2_gram279_run0 := by decide +kernel

private theorem box36653_2_gram279_run : box36653_2_gram275_right.bind (run row36653Orientation.signs 8 0xa3846483a64343805310421040833180) = box36653_2_gram279_run0 :=
  box36653_2_gram279_run0_eq

private def box36653_2_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram279_run0 0 0 5 8 (-66392500394355) false).map Grid.toRows)
private def box36653_2_gram279_left : Option (Grid 11) := box36653_2_gram279_leftRows.map Grid.ofRows
private theorem box36653_2_gram279_left_eq : splitChild? row36653Orientation.signs box36653_2_gram279_run0 0 0 5 8 (-66392500394355) false = box36653_2_gram279_left := by decide +kernel

private def box36653_2_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram279_run0 0 0 5 8 (-66392500394355) true).map Grid.toRows)
private def box36653_2_gram279_right : Option (Grid 11) := box36653_2_gram279_rightRows.map Grid.ofRows
private theorem box36653_2_gram279_right_eq : splitChild? row36653Orientation.signs box36653_2_gram279_run0 0 0 5 8 (-66392500394355) true = box36653_2_gram279_right := by decide +kernel

private def box36653_2_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram279_left.bind (run row36653Orientation.signs 8 0x80535380536053a86052a34265314286618464316184643132606120605265a853a8a285618482508150))).map Grid.toRows)
private def box36653_2_gram280_run0 : Option (Grid 11) := box36653_2_gram280_run0Rows.map Grid.ofRows
private theorem box36653_2_gram280_run0_eq : (box36653_2_gram279_left.bind (run row36653Orientation.signs 8 0x80535380536053a86052a34265314286618464316184643132606120605265a853a8a285618482508150)) = box36653_2_gram280_run0 := by decide +kernel

private def box36653_2_gram280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram280_run0.bind (run row36653Orientation.signs 8 0x80535380536053a86052a3426531428661846431618464313260))).map Grid.toRows)
private def box36653_2_gram280_run8 : Option (Grid 11) := box36653_2_gram280_run8Rows.map Grid.ofRows
private theorem box36653_2_gram280_run8_eq : (box36653_2_gram280_run0.bind (run row36653Orientation.signs 8 0x80535380536053a86052a3426531428661846431618464313260)) = box36653_2_gram280_run8 := by decide +kernel

private def box36653_2_gram280_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram280_run8.bind (run row36653Orientation.signs 5 0x80535380536053a86052))).map Grid.toRows)
private def box36653_2_gram280_run16 : Option (Grid 11) := box36653_2_gram280_run16Rows.map Grid.ofRows
private theorem box36653_2_gram280_run16_eq : (box36653_2_gram280_run8.bind (run row36653Orientation.signs 5 0x80535380536053a86052)) = box36653_2_gram280_run16 := by decide +kernel

private theorem box36653_2_gram280_run : box36653_2_gram279_left.bind (run row36653Orientation.signs 21 0x80535380536053a86052a34265314286618464316184643132606120605265a853a8a285618482508150) = box36653_2_gram280_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x80535380536053a86052a34265314286618464316184643132606120605265a853a8a285618482508150 box36653_2_gram280_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x80535380536053a86052a3426531428661846431618464313260 box36653_2_gram280_run8_eq (box36653_2_gram280_run16_eq))

def box36653_2_gram280 : Tree 11 := .close 21 0x80535380536053a86052a34265314286618464316184643132606120605265a853a8a285618482508150
private theorem box36653_2_gram280_checked : box36653_2_gram280.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram279_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram280_run (by decide +kernel)

private def box36653_2_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram279_right.bind (run row36653Orientation.signs 3 0x853053a85380))).map Grid.toRows)
private def box36653_2_gram281_run0 : Option (Grid 11) := box36653_2_gram281_run0Rows.map Grid.ofRows
private theorem box36653_2_gram281_run0_eq : (box36653_2_gram279_right.bind (run row36653Orientation.signs 3 0x853053a85380)) = box36653_2_gram281_run0 := by decide +kernel

private theorem box36653_2_gram281_run : box36653_2_gram279_right.bind (run row36653Orientation.signs 3 0x853053a85380) = box36653_2_gram281_run0 :=
  box36653_2_gram281_run0_eq

def box36653_2_gram281 : Tree 11 := .close 3 0x853053a85380
private theorem box36653_2_gram281_checked : box36653_2_gram281.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram279_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram281_run (by decide +kernel)

def box36653_2_gram279 : Tree 11 := .split 8 0xa3846483a64343805310421040833180 5 8 (-66392500394355) box36653_2_gram280 box36653_2_gram281
private theorem box36653_2_gram279_checked : box36653_2_gram279.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram275_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram279_run box36653_2_gram279_left_eq box36653_2_gram279_right_eq box36653_2_gram280_checked box36653_2_gram281_checked

def box36653_2_gram275 : Tree 11 := .split 2 0x40512150 0 8 (118038431887946) box36653_2_gram276 box36653_2_gram279
private theorem box36653_2_gram275_checked : box36653_2_gram275.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram271_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram275_run box36653_2_gram275_left_eq box36653_2_gram275_right_eq box36653_2_gram276_checked box36653_2_gram279_checked

def box36653_2_gram271 : Tree 11 := .split 1 0x53a8 0 5 (118038431887946) box36653_2_gram272 box36653_2_gram275
private theorem box36653_2_gram271_checked : box36653_2_gram271.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram270_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram271_run box36653_2_gram271_left_eq box36653_2_gram271_right_eq box36653_2_gram272_checked box36653_2_gram275_checked

private theorem box36653_2_gram282_run : box36653_2_gram270_right.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram270_right :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram270_right

private def box36653_2_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram270_right 0 0 5 8 (-14746568900761) false).map Grid.toRows)
private def box36653_2_gram282_left : Option (Grid 11) := box36653_2_gram282_leftRows.map Grid.ofRows
private theorem box36653_2_gram282_left_eq : splitChild? row36653Orientation.signs box36653_2_gram270_right 0 0 5 8 (-14746568900761) false = box36653_2_gram282_left := by decide +kernel

private def box36653_2_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram270_right 0 0 5 8 (-14746568900761) true).map Grid.toRows)
private def box36653_2_gram282_right : Option (Grid 11) := box36653_2_gram282_rightRows.map Grid.ofRows
private theorem box36653_2_gram282_right_eq : splitChild? row36653Orientation.signs box36653_2_gram270_right 0 0 5 8 (-14746568900761) true = box36653_2_gram282_right := by decide +kernel

private def box36653_2_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram282_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_2_gram283_run0 : Option (Grid 11) := box36653_2_gram283_run0Rows.map Grid.ofRows
private theorem box36653_2_gram283_run0_eq : (box36653_2_gram282_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_2_gram283_run0 := by decide +kernel

private theorem box36653_2_gram283_run : box36653_2_gram282_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_2_gram283_run0 :=
  box36653_2_gram283_run0_eq

private def box36653_2_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram283_run0 0 0 0 5 (118038431887946) false).map Grid.toRows)
private def box36653_2_gram283_left : Option (Grid 11) := box36653_2_gram283_leftRows.map Grid.ofRows
private theorem box36653_2_gram283_left_eq : splitChild? row36653Orientation.signs box36653_2_gram283_run0 0 0 0 5 (118038431887946) false = box36653_2_gram283_left := by decide +kernel

private def box36653_2_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram283_run0 0 0 0 5 (118038431887946) true).map Grid.toRows)
private def box36653_2_gram283_right : Option (Grid 11) := box36653_2_gram283_rightRows.map Grid.ofRows
private theorem box36653_2_gram283_right_eq : splitChild? row36653Orientation.signs box36653_2_gram283_run0 0 0 0 5 (118038431887946) true = box36653_2_gram283_right := by decide +kernel

private def box36653_2_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram283_left.bind (run row36653Orientation.signs 7 0x853053a8a3855380531031848150))).map Grid.toRows)
private def box36653_2_gram284_run0 : Option (Grid 11) := box36653_2_gram284_run0Rows.map Grid.ofRows
private theorem box36653_2_gram284_run0_eq : (box36653_2_gram283_left.bind (run row36653Orientation.signs 7 0x853053a8a3855380531031848150)) = box36653_2_gram284_run0 := by decide +kernel

private theorem box36653_2_gram284_run : box36653_2_gram283_left.bind (run row36653Orientation.signs 7 0x853053a8a3855380531031848150) = box36653_2_gram284_run0 :=
  box36653_2_gram284_run0_eq

def box36653_2_gram284 : Tree 11 := .close 7 0x853053a8a3855380531031848150
private theorem box36653_2_gram284_checked : box36653_2_gram284.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram283_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram284_run (by decide +kernel)

private def box36653_2_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram283_right.bind (run row36653Orientation.signs 7 0x805353a8a3855380531031848150))).map Grid.toRows)
private def box36653_2_gram285_run0 : Option (Grid 11) := box36653_2_gram285_run0Rows.map Grid.ofRows
private theorem box36653_2_gram285_run0_eq : (box36653_2_gram283_right.bind (run row36653Orientation.signs 7 0x805353a8a3855380531031848150)) = box36653_2_gram285_run0 := by decide +kernel

private theorem box36653_2_gram285_run : box36653_2_gram283_right.bind (run row36653Orientation.signs 7 0x805353a8a3855380531031848150) = box36653_2_gram285_run0 :=
  box36653_2_gram285_run0_eq

def box36653_2_gram285 : Tree 11 := .close 7 0x805353a8a3855380531031848150
private theorem box36653_2_gram285_checked : box36653_2_gram285.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram283_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram285_run (by decide +kernel)

def box36653_2_gram283 : Tree 11 := .split 1 0x53a8 0 5 (118038431887946) box36653_2_gram284 box36653_2_gram285
private theorem box36653_2_gram283_checked : box36653_2_gram283.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram282_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram283_run box36653_2_gram283_left_eq box36653_2_gram283_right_eq box36653_2_gram284_checked box36653_2_gram285_checked

private def box36653_2_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram282_right.bind (run row36653Orientation.signs 8 0x60436052405154a0438065846453405154a065204385a0836043603254a153804380a340a185a0524051534143808150814054a853a8a285405154808250))).map Grid.toRows)
private def box36653_2_gram286_run0 : Option (Grid 11) := box36653_2_gram286_run0Rows.map Grid.ofRows
private theorem box36653_2_gram286_run0_eq : (box36653_2_gram282_right.bind (run row36653Orientation.signs 8 0x60436052405154a0438065846453405154a065204385a0836043603254a153804380a340a185a0524051534143808150814054a853a8a285405154808250)) = box36653_2_gram286_run0 := by decide +kernel

private def box36653_2_gram286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram286_run0.bind (run row36653Orientation.signs 8 0x60436052405154a0438065846453405154a065204385a0836043603254a153804380a340a185a052405153414380))).map Grid.toRows)
private def box36653_2_gram286_run8 : Option (Grid 11) := box36653_2_gram286_run8Rows.map Grid.ofRows
private theorem box36653_2_gram286_run8_eq : (box36653_2_gram286_run0.bind (run row36653Orientation.signs 8 0x60436052405154a0438065846453405154a065204385a0836043603254a153804380a340a185a052405153414380)) = box36653_2_gram286_run8 := by decide +kernel

private def box36653_2_gram286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram286_run8.bind (run row36653Orientation.signs 8 0x60436052405154a0438065846453405154a065204385a0836043603254a1))).map Grid.toRows)
private def box36653_2_gram286_run16 : Option (Grid 11) := box36653_2_gram286_run16Rows.map Grid.ofRows
private theorem box36653_2_gram286_run16_eq : (box36653_2_gram286_run8.bind (run row36653Orientation.signs 8 0x60436052405154a0438065846453405154a065204385a0836043603254a1)) = box36653_2_gram286_run16 := by decide +kernel

private def box36653_2_gram286_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram286_run16.bind (run row36653Orientation.signs 7 0x60436052405154a0438065846453))).map Grid.toRows)
private def box36653_2_gram286_run24 : Option (Grid 11) := box36653_2_gram286_run24Rows.map Grid.ofRows
private theorem box36653_2_gram286_run24_eq : (box36653_2_gram286_run16.bind (run row36653Orientation.signs 7 0x60436052405154a0438065846453)) = box36653_2_gram286_run24 := by decide +kernel

private theorem box36653_2_gram286_run : box36653_2_gram282_right.bind (run row36653Orientation.signs 31 0x60436052405154a0438065846453405154a065204385a0836043603254a153804380a340a185a0524051534143808150814054a853a8a285405154808250) = box36653_2_gram286_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x60436052405154a0438065846453405154a065204385a0836043603254a153804380a340a185a0524051534143808150814054a853a8a285405154808250 box36653_2_gram286_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x60436052405154a0438065846453405154a065204385a0836043603254a153804380a340a185a052405153414380 box36653_2_gram286_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x60436052405154a0438065846453405154a065204385a0836043603254a1 box36653_2_gram286_run16_eq (box36653_2_gram286_run24_eq)))

def box36653_2_gram286 : Tree 11 := .close 31 0x60436052405154a0438065846453405154a065204385a0836043603254a153804380a340a185a0524051534143808150814054a853a8a285405154808250
private theorem box36653_2_gram286_checked : box36653_2_gram286.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram282_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram286_run (by decide +kernel)

def box36653_2_gram282 : Tree 11 := .split 0 0x0 5 8 (-14746568900761) box36653_2_gram283 box36653_2_gram286
private theorem box36653_2_gram282_checked : box36653_2_gram282.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram270_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram282_run box36653_2_gram282_left_eq box36653_2_gram282_right_eq box36653_2_gram283_checked box36653_2_gram286_checked

def box36653_2_gram270 : Tree 11 := .split 1 0x3180 5 8 (-40569534647558) box36653_2_gram271 box36653_2_gram282
private theorem box36653_2_gram270_checked : box36653_2_gram270.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram269_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram270_run box36653_2_gram270_left_eq box36653_2_gram270_right_eq box36653_2_gram271_checked box36653_2_gram282_checked

private def box36653_2_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram269_right.bind (run row36653Orientation.signs 7 0x4083438053104083318081308210))).map Grid.toRows)
private def box36653_2_gram287_run0 : Option (Grid 11) := box36653_2_gram287_run0Rows.map Grid.ofRows
private theorem box36653_2_gram287_run0_eq : (box36653_2_gram269_right.bind (run row36653Orientation.signs 7 0x4083438053104083318081308210)) = box36653_2_gram287_run0 := by decide +kernel

private theorem box36653_2_gram287_run : box36653_2_gram269_right.bind (run row36653Orientation.signs 7 0x4083438053104083318081308210) = box36653_2_gram287_run0 :=
  box36653_2_gram287_run0_eq

private def box36653_2_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram287_run0 0 0 5 8 (-40569534647558) false).map Grid.toRows)
private def box36653_2_gram287_left : Option (Grid 11) := box36653_2_gram287_leftRows.map Grid.ofRows
private theorem box36653_2_gram287_left_eq : splitChild? row36653Orientation.signs box36653_2_gram287_run0 0 0 5 8 (-40569534647558) false = box36653_2_gram287_left := by decide +kernel

private def box36653_2_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram287_run0 0 0 5 8 (-40569534647558) true).map Grid.toRows)
private def box36653_2_gram287_right : Option (Grid 11) := box36653_2_gram287_rightRows.map Grid.ofRows
private theorem box36653_2_gram287_right_eq : splitChild? row36653Orientation.signs box36653_2_gram287_run0 0 0 5 8 (-40569534647558) true = box36653_2_gram287_right := by decide +kernel

private theorem box36653_2_gram288_run : box36653_2_gram287_left.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram287_left :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram287_left

private def box36653_2_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram287_left 0 0 0 8 (169684363381540) false).map Grid.toRows)
private def box36653_2_gram288_left : Option (Grid 11) := box36653_2_gram288_leftRows.map Grid.ofRows
private theorem box36653_2_gram288_left_eq : splitChild? row36653Orientation.signs box36653_2_gram287_left 0 0 0 8 (169684363381540) false = box36653_2_gram288_left := by decide +kernel

private def box36653_2_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram287_left 0 0 0 8 (169684363381540) true).map Grid.toRows)
private def box36653_2_gram288_right : Option (Grid 11) := box36653_2_gram288_rightRows.map Grid.ofRows
private theorem box36653_2_gram288_right_eq : splitChild? row36653Orientation.signs box36653_2_gram287_left 0 0 0 8 (169684363381540) true = box36653_2_gram288_right := by decide +kernel

private def box36653_2_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram288_left.bind (run row36653Orientation.signs 7 0x53a8a38443805310408343803180))).map Grid.toRows)
private def box36653_2_gram289_run0 : Option (Grid 11) := box36653_2_gram289_run0Rows.map Grid.ofRows
private theorem box36653_2_gram289_run0_eq : (box36653_2_gram288_left.bind (run row36653Orientation.signs 7 0x53a8a38443805310408343803180)) = box36653_2_gram289_run0 := by decide +kernel

private theorem box36653_2_gram289_run : box36653_2_gram288_left.bind (run row36653Orientation.signs 7 0x53a8a38443805310408343803180) = box36653_2_gram289_run0 :=
  box36653_2_gram289_run0_eq

private def box36653_2_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram289_run0 0 0 0 5 (118038431887946) false).map Grid.toRows)
private def box36653_2_gram289_left : Option (Grid 11) := box36653_2_gram289_leftRows.map Grid.ofRows
private theorem box36653_2_gram289_left_eq : splitChild? row36653Orientation.signs box36653_2_gram289_run0 0 0 0 5 (118038431887946) false = box36653_2_gram289_left := by decide +kernel

private def box36653_2_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram289_run0 0 0 0 5 (118038431887946) true).map Grid.toRows)
private def box36653_2_gram289_right : Option (Grid 11) := box36653_2_gram289_rightRows.map Grid.ofRows
private theorem box36653_2_gram289_right_eq : splitChild? row36653Orientation.signs box36653_2_gram289_run0 0 0 0 5 (118038431887946) true = box36653_2_gram289_right := by decide +kernel

private def box36653_2_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram289_left.bind (run row36653Orientation.signs 6 0x853053a8a354538054105310))).map Grid.toRows)
private def box36653_2_gram290_run0 : Option (Grid 11) := box36653_2_gram290_run0Rows.map Grid.ofRows
private theorem box36653_2_gram290_run0_eq : (box36653_2_gram289_left.bind (run row36653Orientation.signs 6 0x853053a8a354538054105310)) = box36653_2_gram290_run0 := by decide +kernel

private theorem box36653_2_gram290_run : box36653_2_gram289_left.bind (run row36653Orientation.signs 6 0x853053a8a354538054105310) = box36653_2_gram290_run0 :=
  box36653_2_gram290_run0_eq

def box36653_2_gram290 : Tree 11 := .close 6 0x853053a8a354538054105310
private theorem box36653_2_gram290_checked : box36653_2_gram290.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram289_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram290_run (by decide +kernel)

private def box36653_2_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram289_right.bind (run row36653Orientation.signs 8 0xa650a6406520651040a5a054a083614361526052643154314380536031506530612053a86184a354408364536543605243805340541053a8a3546543405121505410))).map Grid.toRows)
private def box36653_2_gram291_run0 : Option (Grid 11) := box36653_2_gram291_run0Rows.map Grid.ofRows
private theorem box36653_2_gram291_run0_eq : (box36653_2_gram289_right.bind (run row36653Orientation.signs 8 0xa650a6406520651040a5a054a083614361526052643154314380536031506530612053a86184a354408364536543605243805340541053a8a3546543405121505410)) = box36653_2_gram291_run0 := by decide +kernel

private def box36653_2_gram291_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram291_run0.bind (run row36653Orientation.signs 8 0xa650a6406520651040a5a054a083614361526052643154314380536031506530612053a86184a35440836453654360524380))).map Grid.toRows)
private def box36653_2_gram291_run8 : Option (Grid 11) := box36653_2_gram291_run8Rows.map Grid.ofRows
private theorem box36653_2_gram291_run8_eq : (box36653_2_gram291_run0.bind (run row36653Orientation.signs 8 0xa650a6406520651040a5a054a083614361526052643154314380536031506530612053a86184a35440836453654360524380)) = box36653_2_gram291_run8 := by decide +kernel

private def box36653_2_gram291_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram291_run8.bind (run row36653Orientation.signs 8 0xa650a6406520651040a5a054a0836143615260526431543143805360315065306120))).map Grid.toRows)
private def box36653_2_gram291_run16 : Option (Grid 11) := box36653_2_gram291_run16Rows.map Grid.ofRows
private theorem box36653_2_gram291_run16_eq : (box36653_2_gram291_run8.bind (run row36653Orientation.signs 8 0xa650a6406520651040a5a054a0836143615260526431543143805360315065306120)) = box36653_2_gram291_run16 := by decide +kernel

private def box36653_2_gram291_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram291_run16.bind (run row36653Orientation.signs 8 0xa650a6406520651040a5a054a08361436152))).map Grid.toRows)
private def box36653_2_gram291_run24 : Option (Grid 11) := box36653_2_gram291_run24Rows.map Grid.ofRows
private theorem box36653_2_gram291_run24_eq : (box36653_2_gram291_run16.bind (run row36653Orientation.signs 8 0xa650a6406520651040a5a054a08361436152)) = box36653_2_gram291_run24 := by decide +kernel

private def box36653_2_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram291_run24.bind (run row36653Orientation.signs 1 0xa650))).map Grid.toRows)
private def box36653_2_gram291_run32 : Option (Grid 11) := box36653_2_gram291_run32Rows.map Grid.ofRows
private theorem box36653_2_gram291_run32_eq : (box36653_2_gram291_run24.bind (run row36653Orientation.signs 1 0xa650)) = box36653_2_gram291_run32 := by decide +kernel

private theorem box36653_2_gram291_run : box36653_2_gram289_right.bind (run row36653Orientation.signs 33 0xa650a6406520651040a5a054a083614361526052643154314380536031506530612053a86184a354408364536543605243805340541053a8a3546543405121505410) = box36653_2_gram291_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0xa650a6406520651040a5a054a083614361526052643154314380536031506530612053a86184a354408364536543605243805340541053a8a3546543405121505410 box36653_2_gram291_run0_eq (run_from_eq row36653Orientation.signs 8 17 0xa650a6406520651040a5a054a083614361526052643154314380536031506530612053a86184a35440836453654360524380 box36653_2_gram291_run8_eq (run_from_eq row36653Orientation.signs 8 9 0xa650a6406520651040a5a054a0836143615260526431543143805360315065306120 box36653_2_gram291_run16_eq (run_from_eq row36653Orientation.signs 8 1 0xa650a6406520651040a5a054a08361436152 box36653_2_gram291_run24_eq (box36653_2_gram291_run32_eq))))

def box36653_2_gram291 : Tree 11 := .close 33 0xa650a6406520651040a5a054a083614361526052643154314380536031506530612053a86184a354408364536543605243805340541053a8a3546543405121505410
private theorem box36653_2_gram291_checked : box36653_2_gram291.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram289_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram291_run (by decide +kernel)

def box36653_2_gram289 : Tree 11 := .split 7 0x53a8a38443805310408343803180 0 5 (118038431887946) box36653_2_gram290 box36653_2_gram291
private theorem box36653_2_gram289_checked : box36653_2_gram289.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram288_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram289_run box36653_2_gram289_left_eq box36653_2_gram289_right_eq box36653_2_gram290_checked box36653_2_gram291_checked

private def box36653_2_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram288_right.bind (run row36653Orientation.signs 8 0x205350625032325165313260316021505320612032a8a25450636143605254313150653082305320421053a832a843856184a3546453543153603150532053a832a8a35465435431438032605410531053a84286a285a384608340834380318081308210))).map Grid.toRows)
private def box36653_2_gram292_run0 : Option (Grid 11) := box36653_2_gram292_run0Rows.map Grid.ofRows
private theorem box36653_2_gram292_run0_eq : (box36653_2_gram288_right.bind (run row36653Orientation.signs 8 0x205350625032325165313260316021505320612032a8a25450636143605254313150653082305320421053a832a843856184a3546453543153603150532053a832a8a35465435431438032605410531053a84286a285a384608340834380318081308210)) = box36653_2_gram292_run0 := by decide +kernel

private def box36653_2_gram292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram292_run0.bind (run row36653Orientation.signs 8 0x205350625032325165313260316021505320612032a8a25450636143605254313150653082305320421053a832a843856184a3546453543153603150532053a832a8a35465435431438032605410531053a84286))).map Grid.toRows)
private def box36653_2_gram292_run8 : Option (Grid 11) := box36653_2_gram292_run8Rows.map Grid.ofRows
private theorem box36653_2_gram292_run8_eq : (box36653_2_gram292_run0.bind (run row36653Orientation.signs 8 0x205350625032325165313260316021505320612032a8a25450636143605254313150653082305320421053a832a843856184a3546453543153603150532053a832a8a35465435431438032605410531053a84286)) = box36653_2_gram292_run8 := by decide +kernel

private def box36653_2_gram292_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram292_run8.bind (run row36653Orientation.signs 8 0x205350625032325165313260316021505320612032a8a25450636143605254313150653082305320421053a832a843856184a3546453543153603150532053a832a8a354))).map Grid.toRows)
private def box36653_2_gram292_run16 : Option (Grid 11) := box36653_2_gram292_run16Rows.map Grid.ofRows
private theorem box36653_2_gram292_run16_eq : (box36653_2_gram292_run8.bind (run row36653Orientation.signs 8 0x205350625032325165313260316021505320612032a8a25450636143605254313150653082305320421053a832a843856184a3546453543153603150532053a832a8a354)) = box36653_2_gram292_run16 := by decide +kernel

private def box36653_2_gram292_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram292_run16.bind (run row36653Orientation.signs 8 0x205350625032325165313260316021505320612032a8a25450636143605254313150653082305320421053a832a843856184a354))).map Grid.toRows)
private def box36653_2_gram292_run24 : Option (Grid 11) := box36653_2_gram292_run24Rows.map Grid.ofRows
private theorem box36653_2_gram292_run24_eq : (box36653_2_gram292_run16.bind (run row36653Orientation.signs 8 0x205350625032325165313260316021505320612032a8a25450636143605254313150653082305320421053a832a843856184a354)) = box36653_2_gram292_run24 := by decide +kernel

private def box36653_2_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram292_run24.bind (run row36653Orientation.signs 8 0x205350625032325165313260316021505320612032a8a254506361436052543131506530))).map Grid.toRows)
private def box36653_2_gram292_run32 : Option (Grid 11) := box36653_2_gram292_run32Rows.map Grid.ofRows
private theorem box36653_2_gram292_run32_eq : (box36653_2_gram292_run24.bind (run row36653Orientation.signs 8 0x205350625032325165313260316021505320612032a8a254506361436052543131506530)) = box36653_2_gram292_run32 := by decide +kernel

private def box36653_2_gram292_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram292_run32.bind (run row36653Orientation.signs 8 0x2053506250323251653132603160215053206120))).map Grid.toRows)
private def box36653_2_gram292_run40 : Option (Grid 11) := box36653_2_gram292_run40Rows.map Grid.ofRows
private theorem box36653_2_gram292_run40_eq : (box36653_2_gram292_run32.bind (run row36653Orientation.signs 8 0x2053506250323251653132603160215053206120)) = box36653_2_gram292_run40 := by decide +kernel

private def box36653_2_gram292_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram292_run40.bind (run row36653Orientation.signs 2 0x20535062))).map Grid.toRows)
private def box36653_2_gram292_run48 : Option (Grid 11) := box36653_2_gram292_run48Rows.map Grid.ofRows
private theorem box36653_2_gram292_run48_eq : (box36653_2_gram292_run40.bind (run row36653Orientation.signs 2 0x20535062)) = box36653_2_gram292_run48 := by decide +kernel

private theorem box36653_2_gram292_run : box36653_2_gram288_right.bind (run row36653Orientation.signs 50 0x205350625032325165313260316021505320612032a8a25450636143605254313150653082305320421053a832a843856184a3546453543153603150532053a832a8a35465435431438032605410531053a84286a285a384608340834380318081308210) = box36653_2_gram292_run48 :=
  run_from_eq row36653Orientation.signs 8 42 0x205350625032325165313260316021505320612032a8a25450636143605254313150653082305320421053a832a843856184a3546453543153603150532053a832a8a35465435431438032605410531053a84286a285a384608340834380318081308210 box36653_2_gram292_run0_eq (run_from_eq row36653Orientation.signs 8 34 0x205350625032325165313260316021505320612032a8a25450636143605254313150653082305320421053a832a843856184a3546453543153603150532053a832a8a35465435431438032605410531053a84286 box36653_2_gram292_run8_eq (run_from_eq row36653Orientation.signs 8 26 0x205350625032325165313260316021505320612032a8a25450636143605254313150653082305320421053a832a843856184a3546453543153603150532053a832a8a354 box36653_2_gram292_run16_eq (run_from_eq row36653Orientation.signs 8 18 0x205350625032325165313260316021505320612032a8a25450636143605254313150653082305320421053a832a843856184a354 box36653_2_gram292_run24_eq (run_from_eq row36653Orientation.signs 8 10 0x205350625032325165313260316021505320612032a8a254506361436052543131506530 box36653_2_gram292_run32_eq (run_from_eq row36653Orientation.signs 8 2 0x2053506250323251653132603160215053206120 box36653_2_gram292_run40_eq (box36653_2_gram292_run48_eq))))))

def box36653_2_gram292 : Tree 11 := .close 50 0x205350625032325165313260316021505320612032a8a25450636143605254313150653082305320421053a832a843856184a3546453543153603150532053a832a8a35465435431438032605410531053a84286a285a384608340834380318081308210
private theorem box36653_2_gram292_checked : box36653_2_gram292.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram288_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram292_run (by decide +kernel)

def box36653_2_gram288 : Tree 11 := .split 0 0x0 0 8 (169684363381540) box36653_2_gram289 box36653_2_gram292
private theorem box36653_2_gram288_checked : box36653_2_gram288.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram287_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram288_run box36653_2_gram288_left_eq box36653_2_gram288_right_eq box36653_2_gram289_checked box36653_2_gram292_checked

private def box36653_2_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram287_right.bind (run row36653Orientation.signs 8 0x438553a4508340636143605254315340314065305410438553a46584406360525360a34054104385658461844063a0436052a3406430541043856584a0544083605253406430541043856584408360526430541043856584648340836052534054104385a08340836543534054104385a38440835340438553805340541040834380a052405154a853a8a2856582))).map Grid.toRows)
private def box36653_2_gram293_run0 : Option (Grid 11) := box36653_2_gram293_run0Rows.map Grid.ofRows
private theorem box36653_2_gram293_run0_eq : (box36653_2_gram287_right.bind (run row36653Orientation.signs 8 0x438553a4508340636143605254315340314065305410438553a46584406360525360a34054104385658461844063a0436052a3406430541043856584a0544083605253406430541043856584408360526430541043856584648340836052534054104385a08340836543534054104385a38440835340438553805340541040834380a052405154a853a8a2856582)) = box36653_2_gram293_run0 := by decide +kernel

private def box36653_2_gram293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram293_run0.bind (run row36653Orientation.signs 8 0x438553a4508340636143605254315340314065305410438553a46584406360525360a34054104385658461844063a0436052a3406430541043856584a0544083605253406430541043856584408360526430541043856584648340836052534054104385a08340836543534054104385a384408353404385538053405410))).map Grid.toRows)
private def box36653_2_gram293_run8 : Option (Grid 11) := box36653_2_gram293_run8Rows.map Grid.ofRows
private theorem box36653_2_gram293_run8_eq : (box36653_2_gram293_run0.bind (run row36653Orientation.signs 8 0x438553a4508340636143605254315340314065305410438553a46584406360525360a34054104385658461844063a0436052a3406430541043856584a0544083605253406430541043856584408360526430541043856584648340836052534054104385a08340836543534054104385a384408353404385538053405410)) = box36653_2_gram293_run8 := by decide +kernel

private def box36653_2_gram293_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram293_run8.bind (run row36653Orientation.signs 8 0x438553a4508340636143605254315340314065305410438553a46584406360525360a34054104385658461844063a0436052a3406430541043856584a0544083605253406430541043856584408360526430541043856584648340836052534054104385a0834083654353405410))).map Grid.toRows)
private def box36653_2_gram293_run16 : Option (Grid 11) := box36653_2_gram293_run16Rows.map Grid.ofRows
private theorem box36653_2_gram293_run16_eq : (box36653_2_gram293_run8.bind (run row36653Orientation.signs 8 0x438553a4508340636143605254315340314065305410438553a46584406360525360a34054104385658461844063a0436052a3406430541043856584a0544083605253406430541043856584408360526430541043856584648340836052534054104385a0834083654353405410)) = box36653_2_gram293_run16 := by decide +kernel

private def box36653_2_gram293_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram293_run16.bind (run row36653Orientation.signs 8 0x438553a4508340636143605254315340314065305410438553a46584406360525360a34054104385658461844063a0436052a3406430541043856584a0544083605253406430541043856584408360526430541043856584648340836052))).map Grid.toRows)
private def box36653_2_gram293_run24 : Option (Grid 11) := box36653_2_gram293_run24Rows.map Grid.ofRows
private theorem box36653_2_gram293_run24_eq : (box36653_2_gram293_run16.bind (run row36653Orientation.signs 8 0x438553a4508340636143605254315340314065305410438553a46584406360525360a34054104385658461844063a0436052a3406430541043856584a0544083605253406430541043856584408360526430541043856584648340836052)) = box36653_2_gram293_run24 := by decide +kernel

private def box36653_2_gram293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram293_run24.bind (run row36653Orientation.signs 8 0x438553a4508340636143605254315340314065305410438553a46584406360525360a34054104385658461844063a0436052a3406430541043856584a05440836052534064305410438565844083))).map Grid.toRows)
private def box36653_2_gram293_run32 : Option (Grid 11) := box36653_2_gram293_run32Rows.map Grid.ofRows
private theorem box36653_2_gram293_run32_eq : (box36653_2_gram293_run24.bind (run row36653Orientation.signs 8 0x438553a4508340636143605254315340314065305410438553a46584406360525360a34054104385658461844063a0436052a3406430541043856584a05440836052534064305410438565844083)) = box36653_2_gram293_run32 := by decide +kernel

private def box36653_2_gram293_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram293_run32.bind (run row36653Orientation.signs 8 0x438553a4508340636143605254315340314065305410438553a46584406360525360a34054104385658461844063a0436052a3406430541043856584a054))).map Grid.toRows)
private def box36653_2_gram293_run40 : Option (Grid 11) := box36653_2_gram293_run40Rows.map Grid.ofRows
private theorem box36653_2_gram293_run40_eq : (box36653_2_gram293_run32.bind (run row36653Orientation.signs 8 0x438553a4508340636143605254315340314065305410438553a46584406360525360a34054104385658461844063a0436052a3406430541043856584a054)) = box36653_2_gram293_run40 := by decide +kernel

private def box36653_2_gram293_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram293_run40.bind (run row36653Orientation.signs 8 0x438553a4508340636143605254315340314065305410438553a46584406360525360a34054104385658461844063))).map Grid.toRows)
private def box36653_2_gram293_run48 : Option (Grid 11) := box36653_2_gram293_run48Rows.map Grid.ofRows
private theorem box36653_2_gram293_run48_eq : (box36653_2_gram293_run40.bind (run row36653Orientation.signs 8 0x438553a4508340636143605254315340314065305410438553a46584406360525360a34054104385658461844063)) = box36653_2_gram293_run48 := by decide +kernel

private def box36653_2_gram293_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram293_run48.bind (run row36653Orientation.signs 8 0x438553a4508340636143605254315340314065305410438553a465844063))).map Grid.toRows)
private def box36653_2_gram293_run56 : Option (Grid 11) := box36653_2_gram293_run56Rows.map Grid.ofRows
private theorem box36653_2_gram293_run56_eq : (box36653_2_gram293_run48.bind (run row36653Orientation.signs 8 0x438553a4508340636143605254315340314065305410438553a465844063)) = box36653_2_gram293_run56 := by decide +kernel

private def box36653_2_gram293_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram293_run56.bind (run row36653Orientation.signs 7 0x438553a450834063614360525431))).map Grid.toRows)
private def box36653_2_gram293_run64 : Option (Grid 11) := box36653_2_gram293_run64Rows.map Grid.ofRows
private theorem box36653_2_gram293_run64_eq : (box36653_2_gram293_run56.bind (run row36653Orientation.signs 7 0x438553a450834063614360525431)) = box36653_2_gram293_run64 := by decide +kernel

private theorem box36653_2_gram293_run : box36653_2_gram287_right.bind (run row36653Orientation.signs 71 0x438553a4508340636143605254315340314065305410438553a46584406360525360a34054104385658461844063a0436052a3406430541043856584a0544083605253406430541043856584408360526430541043856584648340836052534054104385a08340836543534054104385a38440835340438553805340541040834380a052405154a853a8a2856582) = box36653_2_gram293_run64 :=
  run_from_eq row36653Orientation.signs 8 63 0x438553a4508340636143605254315340314065305410438553a46584406360525360a34054104385658461844063a0436052a3406430541043856584a0544083605253406430541043856584408360526430541043856584648340836052534054104385a08340836543534054104385a38440835340438553805340541040834380a052405154a853a8a2856582 box36653_2_gram293_run0_eq (run_from_eq row36653Orientation.signs 8 55 0x438553a4508340636143605254315340314065305410438553a46584406360525360a34054104385658461844063a0436052a3406430541043856584a0544083605253406430541043856584408360526430541043856584648340836052534054104385a08340836543534054104385a384408353404385538053405410 box36653_2_gram293_run8_eq (run_from_eq row36653Orientation.signs 8 47 0x438553a4508340636143605254315340314065305410438553a46584406360525360a34054104385658461844063a0436052a3406430541043856584a0544083605253406430541043856584408360526430541043856584648340836052534054104385a0834083654353405410 box36653_2_gram293_run16_eq (run_from_eq row36653Orientation.signs 8 39 0x438553a4508340636143605254315340314065305410438553a46584406360525360a34054104385658461844063a0436052a3406430541043856584a0544083605253406430541043856584408360526430541043856584648340836052 box36653_2_gram293_run24_eq (run_from_eq row36653Orientation.signs 8 31 0x438553a4508340636143605254315340314065305410438553a46584406360525360a34054104385658461844063a0436052a3406430541043856584a05440836052534064305410438565844083 box36653_2_gram293_run32_eq (run_from_eq row36653Orientation.signs 8 23 0x438553a4508340636143605254315340314065305410438553a46584406360525360a34054104385658461844063a0436052a3406430541043856584a054 box36653_2_gram293_run40_eq (run_from_eq row36653Orientation.signs 8 15 0x438553a4508340636143605254315340314065305410438553a46584406360525360a34054104385658461844063 box36653_2_gram293_run48_eq (run_from_eq row36653Orientation.signs 8 7 0x438553a4508340636143605254315340314065305410438553a465844063 box36653_2_gram293_run56_eq (box36653_2_gram293_run64_eq))))))))

private def box36653_2_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram293_run64 0 0 5 8 (-14746568900761) false).map Grid.toRows)
private def box36653_2_gram293_left : Option (Grid 11) := box36653_2_gram293_leftRows.map Grid.ofRows
private theorem box36653_2_gram293_left_eq : splitChild? row36653Orientation.signs box36653_2_gram293_run64 0 0 5 8 (-14746568900761) false = box36653_2_gram293_left := by decide +kernel

private def box36653_2_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram293_run64 0 0 5 8 (-14746568900761) true).map Grid.toRows)
private def box36653_2_gram293_right : Option (Grid 11) := box36653_2_gram293_rightRows.map Grid.ofRows
private theorem box36653_2_gram293_right_eq : splitChild? row36653Orientation.signs box36653_2_gram293_run64 0 0 5 8 (-14746568900761) true = box36653_2_gram293_right := by decide +kernel

private def box36653_2_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram293_left.bind (run row36653Orientation.signs 8 0x604360524351405153416531543131606120))).map Grid.toRows)
private def box36653_2_gram294_run0 : Option (Grid 11) := box36653_2_gram294_run0Rows.map Grid.ofRows
private theorem box36653_2_gram294_run0_eq : (box36653_2_gram293_left.bind (run row36653Orientation.signs 8 0x604360524351405153416531543131606120)) = box36653_2_gram294_run0 := by decide +kernel

private def box36653_2_gram294_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram294_run0.bind (run row36653Orientation.signs 1 0x6043))).map Grid.toRows)
private def box36653_2_gram294_run8 : Option (Grid 11) := box36653_2_gram294_run8Rows.map Grid.ofRows
private theorem box36653_2_gram294_run8_eq : (box36653_2_gram294_run0.bind (run row36653Orientation.signs 1 0x6043)) = box36653_2_gram294_run8 := by decide +kernel

private theorem box36653_2_gram294_run : box36653_2_gram293_left.bind (run row36653Orientation.signs 9 0x604360524351405153416531543131606120) = box36653_2_gram294_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x604360524351405153416531543131606120 box36653_2_gram294_run0_eq (box36653_2_gram294_run8_eq)

def box36653_2_gram294 : Tree 11 := .close 9 0x604360524351405153416531543131606120
private theorem box36653_2_gram294_checked : box36653_2_gram294.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram293_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram294_run (by decide +kernel)

private def box36653_2_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram293_right.bind (run row36653Orientation.signs 4 0x5431548031606120))).map Grid.toRows)
private def box36653_2_gram295_run0 : Option (Grid 11) := box36653_2_gram295_run0Rows.map Grid.ofRows
private theorem box36653_2_gram295_run0_eq : (box36653_2_gram293_right.bind (run row36653Orientation.signs 4 0x5431548031606120)) = box36653_2_gram295_run0 := by decide +kernel

private theorem box36653_2_gram295_run : box36653_2_gram293_right.bind (run row36653Orientation.signs 4 0x5431548031606120) = box36653_2_gram295_run0 :=
  box36653_2_gram295_run0_eq

def box36653_2_gram295 : Tree 11 := .close 4 0x5431548031606120
private theorem box36653_2_gram295_checked : box36653_2_gram295.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram293_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram295_run (by decide +kernel)

def box36653_2_gram293 : Tree 11 := .split 71 0x438553a4508340636143605254315340314065305410438553a46584406360525360a34054104385658461844063a0436052a3406430541043856584a0544083605253406430541043856584408360526430541043856584648340836052534054104385a08340836543534054104385a38440835340438553805340541040834380a052405154a853a8a2856582 5 8 (-14746568900761) box36653_2_gram294 box36653_2_gram295
private theorem box36653_2_gram293_checked : box36653_2_gram293.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram287_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram293_run box36653_2_gram293_left_eq box36653_2_gram293_right_eq box36653_2_gram294_checked box36653_2_gram295_checked

def box36653_2_gram287 : Tree 11 := .split 7 0x4083438053104083318081308210 5 8 (-40569534647558) box36653_2_gram288 box36653_2_gram293
private theorem box36653_2_gram287_checked : box36653_2_gram287.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram269_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram287_run box36653_2_gram287_left_eq box36653_2_gram287_right_eq box36653_2_gram288_checked box36653_2_gram293_checked

def box36653_2_gram269 : Tree 11 := .split 1 0x2150 0 8 (143861397634743) box36653_2_gram270 box36653_2_gram287
theorem box36653_2_gram269_checked : box36653_2_gram269.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram268_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram269_run box36653_2_gram269_left_eq box36653_2_gram269_right_eq box36653_2_gram270_checked box36653_2_gram287_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box00.Bounds

/-! # Gram checks for row 36653 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_0_gram98_run : box36653_0_gram97_left.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram97_left :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram97_left

private def box36653_0_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram97_left 0 0 0 5 (142622073275567) false).map Grid.toRows)
private def box36653_0_gram98_left : Option (Grid 11) := box36653_0_gram98_leftRows.map Grid.ofRows
private theorem box36653_0_gram98_left_eq : splitChild? row36653Orientation.signs box36653_0_gram97_left 0 0 0 5 (142622073275567) false = box36653_0_gram98_left := by decide +kernel

private def box36653_0_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram97_left 0 0 0 5 (142622073275567) true).map Grid.toRows)
private def box36653_0_gram98_right : Option (Grid 11) := box36653_0_gram98_rightRows.map Grid.ofRows
private theorem box36653_0_gram98_right_eq : splitChild? row36653Orientation.signs box36653_0_gram97_left 0 0 0 5 (142622073275567) true = box36653_0_gram98_right := by decide +kernel

private def box36653_0_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram98_left.bind (run row36653Orientation.signs 2 0xa0512150))).map Grid.toRows)
private def box36653_0_gram99_run0 : Option (Grid 11) := box36653_0_gram99_run0Rows.map Grid.ofRows
private theorem box36653_0_gram99_run0_eq : (box36653_0_gram98_left.bind (run row36653Orientation.signs 2 0xa0512150)) = box36653_0_gram99_run0 := by decide +kernel

private theorem box36653_0_gram99_run : box36653_0_gram98_left.bind (run row36653Orientation.signs 2 0xa0512150) = box36653_0_gram99_run0 :=
  box36653_0_gram99_run0_eq

private def box36653_0_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram99_run0 0 0 0 8 (38571021834007) false).map Grid.toRows)
private def box36653_0_gram99_left : Option (Grid 11) := box36653_0_gram99_leftRows.map Grid.ofRows
private theorem box36653_0_gram99_left_eq : splitChild? row36653Orientation.signs box36653_0_gram99_run0 0 0 0 8 (38571021834007) false = box36653_0_gram99_left := by decide +kernel

private def box36653_0_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram99_run0 0 0 0 8 (38571021834007) true).map Grid.toRows)
private def box36653_0_gram99_right : Option (Grid 11) := box36653_0_gram99_rightRows.map Grid.ofRows
private theorem box36653_0_gram99_right_eq : splitChild? row36653Orientation.signs box36653_0_gram99_run0 0 0 0 8 (38571021834007) true = box36653_0_gram99_right := by decide +kernel

private def box36653_0_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram99_left.bind (run row36653Orientation.signs 1 0x6083))).map Grid.toRows)
private def box36653_0_gram100_run0 : Option (Grid 11) := box36653_0_gram100_run0Rows.map Grid.ofRows
private theorem box36653_0_gram100_run0_eq : (box36653_0_gram99_left.bind (run row36653Orientation.signs 1 0x6083)) = box36653_0_gram100_run0 := by decide +kernel

private theorem box36653_0_gram100_run : box36653_0_gram99_left.bind (run row36653Orientation.signs 1 0x6083) = box36653_0_gram100_run0 :=
  box36653_0_gram100_run0_eq

private def box36653_0_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram100_run0 0 0 5 8 (-142622073275568) false).map Grid.toRows)
private def box36653_0_gram100_left : Option (Grid 11) := box36653_0_gram100_leftRows.map Grid.ofRows
private theorem box36653_0_gram100_left_eq : splitChild? row36653Orientation.signs box36653_0_gram100_run0 0 0 5 8 (-142622073275568) false = box36653_0_gram100_left := by decide +kernel

private def box36653_0_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram100_run0 0 0 5 8 (-142622073275568) true).map Grid.toRows)
private def box36653_0_gram100_right : Option (Grid 11) := box36653_0_gram100_rightRows.map Grid.ofRows
private theorem box36653_0_gram100_right_eq : splitChild? row36653Orientation.signs box36653_0_gram100_run0 0 0 5 8 (-142622073275568) true = box36653_0_gram100_right := by decide +kernel

private def box36653_0_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram100_left.bind (run row36653Orientation.signs 8 0x635053a8a365a6806580638053606520a685a083605265a853a8))).map Grid.toRows)
private def box36653_0_gram101_run0 : Option (Grid 11) := box36653_0_gram101_run0Rows.map Grid.ofRows
private theorem box36653_0_gram101_run0_eq : (box36653_0_gram100_left.bind (run row36653Orientation.signs 8 0x635053a8a365a6806580638053606520a685a083605265a853a8)) = box36653_0_gram101_run0 := by decide +kernel

private def box36653_0_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram101_run0.bind (run row36653Orientation.signs 5 0x635053a8a365a6806580))).map Grid.toRows)
private def box36653_0_gram101_run8 : Option (Grid 11) := box36653_0_gram101_run8Rows.map Grid.ofRows
private theorem box36653_0_gram101_run8_eq : (box36653_0_gram101_run0.bind (run row36653Orientation.signs 5 0x635053a8a365a6806580)) = box36653_0_gram101_run8 := by decide +kernel

private theorem box36653_0_gram101_run : box36653_0_gram100_left.bind (run row36653Orientation.signs 13 0x635053a8a365a6806580638053606520a685a083605265a853a8) = box36653_0_gram101_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x635053a8a365a6806580638053606520a685a083605265a853a8 box36653_0_gram101_run0_eq (box36653_0_gram101_run8_eq)

def box36653_0_gram101 : Tree 11 := .close 13 0x635053a8a365a6806580638053606520a685a083605265a853a8
private theorem box36653_0_gram101_checked : box36653_0_gram101.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram100_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram101_run (by decide +kernel)

private def box36653_0_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram100_right.bind (run row36653Orientation.signs 2 0x53a8a285))).map Grid.toRows)
private def box36653_0_gram102_run0 : Option (Grid 11) := box36653_0_gram102_run0Rows.map Grid.ofRows
private theorem box36653_0_gram102_run0_eq : (box36653_0_gram100_right.bind (run row36653Orientation.signs 2 0x53a8a285)) = box36653_0_gram102_run0 := by decide +kernel

private theorem box36653_0_gram102_run : box36653_0_gram100_right.bind (run row36653Orientation.signs 2 0x53a8a285) = box36653_0_gram102_run0 :=
  box36653_0_gram102_run0_eq

private def box36653_0_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram102_run0 0 0 0 5 (116609310415177) false).map Grid.toRows)
private def box36653_0_gram102_left : Option (Grid 11) := box36653_0_gram102_leftRows.map Grid.ofRows
private theorem box36653_0_gram102_left_eq : splitChild? row36653Orientation.signs box36653_0_gram102_run0 0 0 0 5 (116609310415177) false = box36653_0_gram102_left := by decide +kernel

private def box36653_0_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram102_run0 0 0 0 5 (116609310415177) true).map Grid.toRows)
private def box36653_0_gram102_right : Option (Grid 11) := box36653_0_gram102_rightRows.map Grid.ofRows
private theorem box36653_0_gram102_right_eq : splitChild? row36653Orientation.signs box36653_0_gram102_run0 0 0 0 5 (116609310415177) true = box36653_0_gram102_right := by decide +kernel

private def box36653_0_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram102_left.bind (run row36653Orientation.signs 8 0xa263a653a2535320321053a8a685a3653165618465323250531064a853a8a6856532a3806120312053103210a085a052318081502150))).map Grid.toRows)
private def box36653_0_gram103_run0 : Option (Grid 11) := box36653_0_gram103_run0Rows.map Grid.ofRows
private theorem box36653_0_gram103_run0_eq : (box36653_0_gram102_left.bind (run row36653Orientation.signs 8 0xa263a653a2535320321053a8a685a3653165618465323250531064a853a8a6856532a3806120312053103210a085a052318081502150)) = box36653_0_gram103_run0 := by decide +kernel

private def box36653_0_gram103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram103_run0.bind (run row36653Orientation.signs 8 0xa263a653a2535320321053a8a685a3653165618465323250531064a853a8a6856532a3806120))).map Grid.toRows)
private def box36653_0_gram103_run8 : Option (Grid 11) := box36653_0_gram103_run8Rows.map Grid.ofRows
private theorem box36653_0_gram103_run8_eq : (box36653_0_gram103_run0.bind (run row36653Orientation.signs 8 0xa263a653a2535320321053a8a685a3653165618465323250531064a853a8a6856532a3806120)) = box36653_0_gram103_run8 := by decide +kernel

private def box36653_0_gram103_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram103_run8.bind (run row36653Orientation.signs 8 0xa263a653a2535320321053a8a685a365316561846532))).map Grid.toRows)
private def box36653_0_gram103_run16 : Option (Grid 11) := box36653_0_gram103_run16Rows.map Grid.ofRows
private theorem box36653_0_gram103_run16_eq : (box36653_0_gram103_run8.bind (run row36653Orientation.signs 8 0xa263a653a2535320321053a8a685a365316561846532)) = box36653_0_gram103_run16 := by decide +kernel

private def box36653_0_gram103_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram103_run16.bind (run row36653Orientation.signs 3 0xa263a653a253))).map Grid.toRows)
private def box36653_0_gram103_run24 : Option (Grid 11) := box36653_0_gram103_run24Rows.map Grid.ofRows
private theorem box36653_0_gram103_run24_eq : (box36653_0_gram103_run16.bind (run row36653Orientation.signs 3 0xa263a653a253)) = box36653_0_gram103_run24 := by decide +kernel

private theorem box36653_0_gram103_run : box36653_0_gram102_left.bind (run row36653Orientation.signs 27 0xa263a653a2535320321053a8a685a3653165618465323250531064a853a8a6856532a3806120312053103210a085a052318081502150) = box36653_0_gram103_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0xa263a653a2535320321053a8a685a3653165618465323250531064a853a8a6856532a3806120312053103210a085a052318081502150 box36653_0_gram103_run0_eq (run_from_eq row36653Orientation.signs 8 11 0xa263a653a2535320321053a8a685a3653165618465323250531064a853a8a6856532a3806120 box36653_0_gram103_run8_eq (run_from_eq row36653Orientation.signs 8 3 0xa263a653a2535320321053a8a685a365316561846532 box36653_0_gram103_run16_eq (box36653_0_gram103_run24_eq)))

def box36653_0_gram103 : Tree 11 := .close 27 0xa263a653a2535320321053a8a685a3653165618465323250531064a853a8a6856532a3806120312053103210a085a052318081502150
private theorem box36653_0_gram103_checked : box36653_0_gram103.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram102_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram103_run (by decide +kernel)

private def box36653_0_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram102_right.bind (run row36653Orientation.signs 8 0x541054a640a6a685a08380526532603240513250531053a854a6a685a365316561846532325064a853a8a3656582a380825081505310321053a8a386a685a0856582a052a286805282506120821031808150))).map Grid.toRows)
private def box36653_0_gram104_run0 : Option (Grid 11) := box36653_0_gram104_run0Rows.map Grid.ofRows
private theorem box36653_0_gram104_run0_eq : (box36653_0_gram102_right.bind (run row36653Orientation.signs 8 0x541054a640a6a685a08380526532603240513250531053a854a6a685a365316561846532325064a853a8a3656582a380825081505310321053a8a386a685a0856582a052a286805282506120821031808150)) = box36653_0_gram104_run0 := by decide +kernel

private def box36653_0_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram104_run0.bind (run row36653Orientation.signs 8 0x541054a640a6a685a08380526532603240513250531053a854a6a685a365316561846532325064a853a8a3656582a380825081505310321053a8a386a685a0856582))).map Grid.toRows)
private def box36653_0_gram104_run8 : Option (Grid 11) := box36653_0_gram104_run8Rows.map Grid.ofRows
private theorem box36653_0_gram104_run8_eq : (box36653_0_gram104_run0.bind (run row36653Orientation.signs 8 0x541054a640a6a685a08380526532603240513250531053a854a6a685a365316561846532325064a853a8a3656582a380825081505310321053a8a386a685a0856582)) = box36653_0_gram104_run8 := by decide +kernel

private def box36653_0_gram104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram104_run8.bind (run row36653Orientation.signs 8 0x541054a640a6a685a08380526532603240513250531053a854a6a685a365316561846532325064a853a8a3656582a3808250))).map Grid.toRows)
private def box36653_0_gram104_run16 : Option (Grid 11) := box36653_0_gram104_run16Rows.map Grid.ofRows
private theorem box36653_0_gram104_run16_eq : (box36653_0_gram104_run8.bind (run row36653Orientation.signs 8 0x541054a640a6a685a08380526532603240513250531053a854a6a685a365316561846532325064a853a8a3656582a3808250)) = box36653_0_gram104_run16 := by decide +kernel

private def box36653_0_gram104_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram104_run16.bind (run row36653Orientation.signs 8 0x541054a640a6a685a08380526532603240513250531053a854a6a685a36531656184))).map Grid.toRows)
private def box36653_0_gram104_run24 : Option (Grid 11) := box36653_0_gram104_run24Rows.map Grid.ofRows
private theorem box36653_0_gram104_run24_eq : (box36653_0_gram104_run16.bind (run row36653Orientation.signs 8 0x541054a640a6a685a08380526532603240513250531053a854a6a685a36531656184)) = box36653_0_gram104_run24 := by decide +kernel

private def box36653_0_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram104_run24.bind (run row36653Orientation.signs 8 0x541054a640a6a685a0838052653260324051))).map Grid.toRows)
private def box36653_0_gram104_run32 : Option (Grid 11) := box36653_0_gram104_run32Rows.map Grid.ofRows
private theorem box36653_0_gram104_run32_eq : (box36653_0_gram104_run24.bind (run row36653Orientation.signs 8 0x541054a640a6a685a0838052653260324051)) = box36653_0_gram104_run32 := by decide +kernel

private def box36653_0_gram104_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram104_run32.bind (run row36653Orientation.signs 1 0x5410))).map Grid.toRows)
private def box36653_0_gram104_run40 : Option (Grid 11) := box36653_0_gram104_run40Rows.map Grid.ofRows
private theorem box36653_0_gram104_run40_eq : (box36653_0_gram104_run32.bind (run row36653Orientation.signs 1 0x5410)) = box36653_0_gram104_run40 := by decide +kernel

private theorem box36653_0_gram104_run : box36653_0_gram102_right.bind (run row36653Orientation.signs 41 0x541054a640a6a685a08380526532603240513250531053a854a6a685a365316561846532325064a853a8a3656582a380825081505310321053a8a386a685a0856582a052a286805282506120821031808150) = box36653_0_gram104_run40 :=
  run_from_eq row36653Orientation.signs 8 33 0x541054a640a6a685a08380526532603240513250531053a854a6a685a365316561846532325064a853a8a3656582a380825081505310321053a8a386a685a0856582a052a286805282506120821031808150 box36653_0_gram104_run0_eq (run_from_eq row36653Orientation.signs 8 25 0x541054a640a6a685a08380526532603240513250531053a854a6a685a365316561846532325064a853a8a3656582a380825081505310321053a8a386a685a0856582 box36653_0_gram104_run8_eq (run_from_eq row36653Orientation.signs 8 17 0x541054a640a6a685a08380526532603240513250531053a854a6a685a365316561846532325064a853a8a3656582a3808250 box36653_0_gram104_run16_eq (run_from_eq row36653Orientation.signs 8 9 0x541054a640a6a685a08380526532603240513250531053a854a6a685a36531656184 box36653_0_gram104_run24_eq (run_from_eq row36653Orientation.signs 8 1 0x541054a640a6a685a0838052653260324051 box36653_0_gram104_run32_eq (box36653_0_gram104_run40_eq)))))

def box36653_0_gram104 : Tree 11 := .close 41 0x541054a640a6a685a08380526532603240513250531053a854a6a685a365316561846532325064a853a8a3656582a380825081505310321053a8a386a685a0856582a052a286805282506120821031808150
private theorem box36653_0_gram104_checked : box36653_0_gram104.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram102_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram104_run (by decide +kernel)

def box36653_0_gram102 : Tree 11 := .split 2 0x53a8a285 0 5 (116609310415177) box36653_0_gram103 box36653_0_gram104
private theorem box36653_0_gram102_checked : box36653_0_gram102.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram100_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram102_run box36653_0_gram102_left_eq box36653_0_gram102_right_eq box36653_0_gram103_checked box36653_0_gram104_checked

def box36653_0_gram100 : Tree 11 := .split 1 0x6083 5 8 (-142622073275568) box36653_0_gram101 box36653_0_gram102
private theorem box36653_0_gram100_checked : box36653_0_gram100.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram99_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram100_run box36653_0_gram100_left_eq box36653_0_gram100_right_eq box36653_0_gram101_checked box36653_0_gram102_checked

private def box36653_0_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram99_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_0_gram105_run0 : Option (Grid 11) := box36653_0_gram105_run0Rows.map Grid.ofRows
private theorem box36653_0_gram105_run0_eq : (box36653_0_gram99_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_0_gram105_run0 := by decide +kernel

private theorem box36653_0_gram105_run : box36653_0_gram99_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_0_gram105_run0 :=
  box36653_0_gram105_run0_eq

private def box36653_0_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram105_run0 0 0 5 8 (-142622073275568) false).map Grid.toRows)
private def box36653_0_gram105_left : Option (Grid 11) := box36653_0_gram105_leftRows.map Grid.ofRows
private theorem box36653_0_gram105_left_eq : splitChild? row36653Orientation.signs box36653_0_gram105_run0 0 0 5 8 (-142622073275568) false = box36653_0_gram105_left := by decide +kernel

private def box36653_0_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram105_run0 0 0 5 8 (-142622073275568) true).map Grid.toRows)
private def box36653_0_gram105_right : Option (Grid 11) := box36653_0_gram105_rightRows.map Grid.ofRows
private theorem box36653_0_gram105_right_eq : splitChild? row36653Orientation.signs box36653_0_gram105_run0 0 0 5 8 (-142622073275568) true = box36653_0_gram105_right := by decide +kernel

private def box36653_0_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram105_left.bind (run row36653Orientation.signs 8 0xa064a0636052405165a064a0a68050a4a054a041a1545410408640a664a0a680a083a360a052a685a2856052821065a881a5))).map Grid.toRows)
private def box36653_0_gram106_run0 : Option (Grid 11) := box36653_0_gram106_run0Rows.map Grid.ofRows
private theorem box36653_0_gram106_run0_eq : (box36653_0_gram105_left.bind (run row36653Orientation.signs 8 0xa064a0636052405165a064a0a68050a4a054a041a1545410408640a664a0a680a083a360a052a685a2856052821065a881a5)) = box36653_0_gram106_run0 := by decide +kernel

private def box36653_0_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram106_run0.bind (run row36653Orientation.signs 8 0xa064a0636052405165a064a0a68050a4a054a041a1545410408640a664a0a680a083))).map Grid.toRows)
private def box36653_0_gram106_run8 : Option (Grid 11) := box36653_0_gram106_run8Rows.map Grid.ofRows
private theorem box36653_0_gram106_run8_eq : (box36653_0_gram106_run0.bind (run row36653Orientation.signs 8 0xa064a0636052405165a064a0a68050a4a054a041a1545410408640a664a0a680a083)) = box36653_0_gram106_run8 := by decide +kernel

private def box36653_0_gram106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram106_run8.bind (run row36653Orientation.signs 8 0xa064a0636052405165a064a0a68050a4a054))).map Grid.toRows)
private def box36653_0_gram106_run16 : Option (Grid 11) := box36653_0_gram106_run16Rows.map Grid.ofRows
private theorem box36653_0_gram106_run16_eq : (box36653_0_gram106_run8.bind (run row36653Orientation.signs 8 0xa064a0636052405165a064a0a68050a4a054)) = box36653_0_gram106_run16 := by decide +kernel

private def box36653_0_gram106_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram106_run16.bind (run row36653Orientation.signs 1 0xa064))).map Grid.toRows)
private def box36653_0_gram106_run24 : Option (Grid 11) := box36653_0_gram106_run24Rows.map Grid.ofRows
private theorem box36653_0_gram106_run24_eq : (box36653_0_gram106_run16.bind (run row36653Orientation.signs 1 0xa064)) = box36653_0_gram106_run24 := by decide +kernel

private theorem box36653_0_gram106_run : box36653_0_gram105_left.bind (run row36653Orientation.signs 25 0xa064a0636052405165a064a0a68050a4a054a041a1545410408640a664a0a680a083a360a052a685a2856052821065a881a5) = box36653_0_gram106_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0xa064a0636052405165a064a0a68050a4a054a041a1545410408640a664a0a680a083a360a052a685a2856052821065a881a5 box36653_0_gram106_run0_eq (run_from_eq row36653Orientation.signs 8 9 0xa064a0636052405165a064a0a68050a4a054a041a1545410408640a664a0a680a083 box36653_0_gram106_run8_eq (run_from_eq row36653Orientation.signs 8 1 0xa064a0636052405165a064a0a68050a4a054 box36653_0_gram106_run16_eq (box36653_0_gram106_run24_eq)))

def box36653_0_gram106 : Tree 11 := .close 25 0xa064a0636052405165a064a0a68050a4a054a041a1545410408640a664a0a680a083a360a052a685a2856052821065a881a5
private theorem box36653_0_gram106_checked : box36653_0_gram106.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram105_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram106_run (by decide +kernel)

private def box36653_0_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram105_right.bind (run row36653Orientation.signs 2 0x53a8a285))).map Grid.toRows)
private def box36653_0_gram107_run0 : Option (Grid 11) := box36653_0_gram107_run0Rows.map Grid.ofRows
private theorem box36653_0_gram107_run0_eq : (box36653_0_gram105_right.bind (run row36653Orientation.signs 2 0x53a8a285)) = box36653_0_gram107_run0 := by decide +kernel

private theorem box36653_0_gram107_run : box36653_0_gram105_right.bind (run row36653Orientation.signs 2 0x53a8a285) = box36653_0_gram107_run0 :=
  box36653_0_gram107_run0_eq

private def box36653_0_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram107_run0 0 0 0 5 (116609310415177) false).map Grid.toRows)
private def box36653_0_gram107_left : Option (Grid 11) := box36653_0_gram107_leftRows.map Grid.ofRows
private theorem box36653_0_gram107_left_eq : splitChild? row36653Orientation.signs box36653_0_gram107_run0 0 0 0 5 (116609310415177) false = box36653_0_gram107_left := by decide +kernel

private def box36653_0_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram107_run0 0 0 0 5 (116609310415177) true).map Grid.toRows)
private def box36653_0_gram107_right : Option (Grid 11) := box36653_0_gram107_rightRows.map Grid.ofRows
private theorem box36653_0_gram107_right_eq : splitChild? row36653Orientation.signs box36653_0_gram107_run0 0 0 0 5 (116609310415177) true = box36653_0_gram107_right := by decide +kernel

private def box36653_0_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram107_left.bind (run row36653Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36653_0_gram108_run0 : Option (Grid 11) := box36653_0_gram108_run0Rows.map Grid.ofRows
private theorem box36653_0_gram108_run0_eq : (box36653_0_gram107_left.bind (run row36653Orientation.signs 1 0xa052)) = box36653_0_gram108_run0 := by decide +kernel

private theorem box36653_0_gram108_run : box36653_0_gram107_left.bind (run row36653Orientation.signs 1 0xa052) = box36653_0_gram108_run0 :=
  box36653_0_gram108_run0_eq

private def box36653_0_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram108_run0 0 0 0 8 (64583784694397) false).map Grid.toRows)
private def box36653_0_gram108_left : Option (Grid 11) := box36653_0_gram108_leftRows.map Grid.ofRows
private theorem box36653_0_gram108_left_eq : splitChild? row36653Orientation.signs box36653_0_gram108_run0 0 0 0 8 (64583784694397) false = box36653_0_gram108_left := by decide +kernel

private def box36653_0_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram108_run0 0 0 0 8 (64583784694397) true).map Grid.toRows)
private def box36653_0_gram108_right : Option (Grid 11) := box36653_0_gram108_rightRows.map Grid.ofRows
private theorem box36653_0_gram108_right_eq : splitChild? row36653Orientation.signs box36653_0_gram108_run0 0 0 0 8 (64583784694397) true = box36653_0_gram108_right := by decide +kernel

private def box36653_0_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram108_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_0_gram109_run0 : Option (Grid 11) := box36653_0_gram109_run0Rows.map Grid.ofRows
private theorem box36653_0_gram109_run0_eq : (box36653_0_gram108_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_0_gram109_run0 := by decide +kernel

private theorem box36653_0_gram109_run : box36653_0_gram108_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_0_gram109_run0 :=
  box36653_0_gram109_run0_eq

private def box36653_0_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram109_run0 0 0 5 8 (-116609310415178) false).map Grid.toRows)
private def box36653_0_gram109_left : Option (Grid 11) := box36653_0_gram109_leftRows.map Grid.ofRows
private theorem box36653_0_gram109_left_eq : splitChild? row36653Orientation.signs box36653_0_gram109_run0 0 0 5 8 (-116609310415178) false = box36653_0_gram109_left := by decide +kernel

private def box36653_0_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram109_run0 0 0 5 8 (-116609310415178) true).map Grid.toRows)
private def box36653_0_gram109_right : Option (Grid 11) := box36653_0_gram109_rightRows.map Grid.ofRows
private theorem box36653_0_gram109_right_eq : splitChild? row36653Orientation.signs box36653_0_gram109_run0 0 0 5 8 (-116609310415178) true = box36653_0_gram109_right := by decide +kernel

private def box36653_0_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram109_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_0_gram110_run0 : Option (Grid 11) := box36653_0_gram110_run0Rows.map Grid.ofRows
private theorem box36653_0_gram110_run0_eq : (box36653_0_gram109_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_0_gram110_run0 := by decide +kernel

private theorem box36653_0_gram110_run : box36653_0_gram109_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_0_gram110_run0 :=
  box36653_0_gram110_run0_eq

def box36653_0_gram110 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_0_gram110_checked : box36653_0_gram110.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram109_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram110_run (by decide +kernel)

private def box36653_0_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram109_right.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_0_gram111_run0 : Option (Grid 11) := box36653_0_gram111_run0Rows.map Grid.ofRows
private theorem box36653_0_gram111_run0_eq : (box36653_0_gram109_right.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_0_gram111_run0 := by decide +kernel

private theorem box36653_0_gram111_run : box36653_0_gram109_right.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_0_gram111_run0 :=
  box36653_0_gram111_run0_eq

def box36653_0_gram111 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_0_gram111_checked : box36653_0_gram111.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram109_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram111_run (by decide +kernel)

def box36653_0_gram109 : Tree 11 := .split 1 0xa083 5 8 (-116609310415178) box36653_0_gram110 box36653_0_gram111
private theorem box36653_0_gram109_checked : box36653_0_gram109.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram108_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram109_run box36653_0_gram109_left_eq box36653_0_gram109_right_eq box36653_0_gram110_checked box36653_0_gram111_checked

private def box36653_0_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram108_right.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_0_gram112_run0 : Option (Grid 11) := box36653_0_gram112_run0Rows.map Grid.ofRows
private theorem box36653_0_gram112_run0_eq : (box36653_0_gram108_right.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_0_gram112_run0 := by decide +kernel

private theorem box36653_0_gram112_run : box36653_0_gram108_right.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_0_gram112_run0 :=
  box36653_0_gram112_run0_eq

private def box36653_0_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram112_run0 0 0 5 8 (-116609310415178) false).map Grid.toRows)
private def box36653_0_gram112_left : Option (Grid 11) := box36653_0_gram112_leftRows.map Grid.ofRows
private theorem box36653_0_gram112_left_eq : splitChild? row36653Orientation.signs box36653_0_gram112_run0 0 0 5 8 (-116609310415178) false = box36653_0_gram112_left := by decide +kernel

private def box36653_0_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram112_run0 0 0 5 8 (-116609310415178) true).map Grid.toRows)
private def box36653_0_gram112_right : Option (Grid 11) := box36653_0_gram112_rightRows.map Grid.ofRows
private theorem box36653_0_gram112_right_eq : splitChild? row36653Orientation.signs box36653_0_gram112_run0 0 0 5 8 (-116609310415178) true = box36653_0_gram112_right := by decide +kernel

private def box36653_0_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram112_left.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_0_gram113_run0 : Option (Grid 11) := box36653_0_gram113_run0Rows.map Grid.ofRows
private theorem box36653_0_gram113_run0_eq : (box36653_0_gram112_left.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_0_gram113_run0 := by decide +kernel

private theorem box36653_0_gram113_run : box36653_0_gram112_left.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_0_gram113_run0 :=
  box36653_0_gram113_run0_eq

def box36653_0_gram113 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_0_gram113_checked : box36653_0_gram113.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram112_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram113_run (by decide +kernel)

private def box36653_0_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram112_right.bind (run row36653Orientation.signs 6 0x63a5a685a385658253808250))).map Grid.toRows)
private def box36653_0_gram114_run0 : Option (Grid 11) := box36653_0_gram114_run0Rows.map Grid.ofRows
private theorem box36653_0_gram114_run0_eq : (box36653_0_gram112_right.bind (run row36653Orientation.signs 6 0x63a5a685a385658253808250)) = box36653_0_gram114_run0 := by decide +kernel

private theorem box36653_0_gram114_run : box36653_0_gram112_right.bind (run row36653Orientation.signs 6 0x63a5a685a385658253808250) = box36653_0_gram114_run0 :=
  box36653_0_gram114_run0_eq

def box36653_0_gram114 : Tree 11 := .close 6 0x63a5a685a385658253808250
private theorem box36653_0_gram114_checked : box36653_0_gram114.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram112_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram114_run (by decide +kernel)

def box36653_0_gram112 : Tree 11 := .split 3 0x531031808150 5 8 (-116609310415178) box36653_0_gram113 box36653_0_gram114
private theorem box36653_0_gram112_checked : box36653_0_gram112.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram108_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram112_run box36653_0_gram112_left_eq box36653_0_gram112_right_eq box36653_0_gram113_checked box36653_0_gram114_checked

def box36653_0_gram108 : Tree 11 := .split 1 0xa052 0 8 (64583784694397) box36653_0_gram109 box36653_0_gram112
private theorem box36653_0_gram108_checked : box36653_0_gram108.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram107_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram108_run box36653_0_gram108_left_eq box36653_0_gram108_right_eq box36653_0_gram109_checked box36653_0_gram112_checked

private def box36653_0_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram107_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_0_gram115_run0 : Option (Grid 11) := box36653_0_gram115_run0Rows.map Grid.ofRows
private theorem box36653_0_gram115_run0_eq : (box36653_0_gram107_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_0_gram115_run0 := by decide +kernel

private theorem box36653_0_gram115_run : box36653_0_gram107_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_0_gram115_run0 :=
  box36653_0_gram115_run0_eq

private def box36653_0_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram115_run0 0 0 0 8 (64583784694397) false).map Grid.toRows)
private def box36653_0_gram115_left : Option (Grid 11) := box36653_0_gram115_leftRows.map Grid.ofRows
private theorem box36653_0_gram115_left_eq : splitChild? row36653Orientation.signs box36653_0_gram115_run0 0 0 0 8 (64583784694397) false = box36653_0_gram115_left := by decide +kernel

private def box36653_0_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram115_run0 0 0 0 8 (64583784694397) true).map Grid.toRows)
private def box36653_0_gram115_right : Option (Grid 11) := box36653_0_gram115_rightRows.map Grid.ofRows
private theorem box36653_0_gram115_right_eq : splitChild? row36653Orientation.signs box36653_0_gram115_run0 0 0 0 8 (64583784694397) true = box36653_0_gram115_right := by decide +kernel

private def box36653_0_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram115_left.bind (run row36653Orientation.signs 4 0x5310321031808150))).map Grid.toRows)
private def box36653_0_gram116_run0 : Option (Grid 11) := box36653_0_gram116_run0Rows.map Grid.ofRows
private theorem box36653_0_gram116_run0_eq : (box36653_0_gram115_left.bind (run row36653Orientation.signs 4 0x5310321031808150)) = box36653_0_gram116_run0 := by decide +kernel

private theorem box36653_0_gram116_run : box36653_0_gram115_left.bind (run row36653Orientation.signs 4 0x5310321031808150) = box36653_0_gram116_run0 :=
  box36653_0_gram116_run0_eq

private def box36653_0_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram116_run0 0 0 5 8 (-116609310415178) false).map Grid.toRows)
private def box36653_0_gram116_left : Option (Grid 11) := box36653_0_gram116_leftRows.map Grid.ofRows
private theorem box36653_0_gram116_left_eq : splitChild? row36653Orientation.signs box36653_0_gram116_run0 0 0 5 8 (-116609310415178) false = box36653_0_gram116_left := by decide +kernel

private def box36653_0_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram116_run0 0 0 5 8 (-116609310415178) true).map Grid.toRows)
private def box36653_0_gram116_right : Option (Grid 11) := box36653_0_gram116_rightRows.map Grid.ofRows
private theorem box36653_0_gram116_right_eq : splitChild? row36653Orientation.signs box36653_0_gram116_run0 0 0 5 8 (-116609310415178) true = box36653_0_gram116_right := by decide +kernel

private def box36653_0_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram116_left.bind (run row36653Orientation.signs 8 0xa085a0838053a362a0525380531053a8a386a685a2856582318082508150))).map Grid.toRows)
private def box36653_0_gram117_run0 : Option (Grid 11) := box36653_0_gram117_run0Rows.map Grid.ofRows
private theorem box36653_0_gram117_run0_eq : (box36653_0_gram116_left.bind (run row36653Orientation.signs 8 0xa085a0838053a362a0525380531053a8a386a685a2856582318082508150)) = box36653_0_gram117_run0 := by decide +kernel

private def box36653_0_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram117_run0.bind (run row36653Orientation.signs 7 0xa085a0838053a362a05253805310))).map Grid.toRows)
private def box36653_0_gram117_run8 : Option (Grid 11) := box36653_0_gram117_run8Rows.map Grid.ofRows
private theorem box36653_0_gram117_run8_eq : (box36653_0_gram117_run0.bind (run row36653Orientation.signs 7 0xa085a0838053a362a05253805310)) = box36653_0_gram117_run8 := by decide +kernel

private theorem box36653_0_gram117_run : box36653_0_gram116_left.bind (run row36653Orientation.signs 15 0xa085a0838053a362a0525380531053a8a386a685a2856582318082508150) = box36653_0_gram117_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa085a0838053a362a0525380531053a8a386a685a2856582318082508150 box36653_0_gram117_run0_eq (box36653_0_gram117_run8_eq)

def box36653_0_gram117 : Tree 11 := .close 15 0xa085a0838053a362a0525380531053a8a386a685a2856582318082508150
private theorem box36653_0_gram117_checked : box36653_0_gram117.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram116_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram117_run (by decide +kernel)

private def box36653_0_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram116_right.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250))).map Grid.toRows)
private def box36653_0_gram118_run0 : Option (Grid 11) := box36653_0_gram118_run0Rows.map Grid.ofRows
private theorem box36653_0_gram118_run0_eq : (box36653_0_gram116_right.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250)) = box36653_0_gram118_run0 := by decide +kernel

private theorem box36653_0_gram118_run : box36653_0_gram116_right.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250) = box36653_0_gram118_run0 :=
  box36653_0_gram118_run0_eq

def box36653_0_gram118 : Tree 11 := .close 7 0x853053a8a386a685658253808250
private theorem box36653_0_gram118_checked : box36653_0_gram118.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram116_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram118_run (by decide +kernel)

def box36653_0_gram116 : Tree 11 := .split 4 0x5310321031808150 5 8 (-116609310415178) box36653_0_gram117 box36653_0_gram118
private theorem box36653_0_gram116_checked : box36653_0_gram116.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram115_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram116_run box36653_0_gram116_left_eq box36653_0_gram116_right_eq box36653_0_gram117_checked box36653_0_gram118_checked

private theorem box36653_0_gram119_run : box36653_0_gram115_right.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram115_right :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram115_right

private def box36653_0_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram115_right 0 0 5 8 (-116609310415178) false).map Grid.toRows)
private def box36653_0_gram119_left : Option (Grid 11) := box36653_0_gram119_leftRows.map Grid.ofRows
private theorem box36653_0_gram119_left_eq : splitChild? row36653Orientation.signs box36653_0_gram115_right 0 0 5 8 (-116609310415178) false = box36653_0_gram119_left := by decide +kernel

private def box36653_0_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram115_right 0 0 5 8 (-116609310415178) true).map Grid.toRows)
private def box36653_0_gram119_right : Option (Grid 11) := box36653_0_gram119_rightRows.map Grid.ofRows
private theorem box36653_0_gram119_right_eq : splitChild? row36653Orientation.signs box36653_0_gram115_right 0 0 5 8 (-116609310415178) true = box36653_0_gram119_right := by decide +kernel

private def box36653_0_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram119_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a360a685a052605265a8a285))).map Grid.toRows)
private def box36653_0_gram120_run0 : Option (Grid 11) := box36653_0_gram120_run0Rows.map Grid.ofRows
private theorem box36653_0_gram120_run0_eq : (box36653_0_gram119_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a360a685a052605265a8a285)) = box36653_0_gram120_run0 := by decide +kernel

private def box36653_0_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram120_run0.bind (run row36653Orientation.signs 1 0x80a5))).map Grid.toRows)
private def box36653_0_gram120_run8 : Option (Grid 11) := box36653_0_gram120_run8Rows.map Grid.ofRows
private theorem box36653_0_gram120_run8_eq : (box36653_0_gram120_run0.bind (run row36653Orientation.signs 1 0x80a5)) = box36653_0_gram120_run8 := by decide +kernel

private theorem box36653_0_gram120_run : box36653_0_gram119_left.bind (run row36653Orientation.signs 9 0x80a5a085a083a360a685a052605265a8a285) = box36653_0_gram120_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x80a5a085a083a360a685a052605265a8a285 box36653_0_gram120_run0_eq (box36653_0_gram120_run8_eq)

def box36653_0_gram120 : Tree 11 := .close 9 0x80a5a085a083a360a685a052605265a8a285
private theorem box36653_0_gram120_checked : box36653_0_gram120.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram119_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram120_run (by decide +kernel)

private def box36653_0_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram119_right.bind (run row36653Orientation.signs 8 0xa380a35050a880a5a085a083a05253805310a386a685a2856582318082508150))).map Grid.toRows)
private def box36653_0_gram121_run0 : Option (Grid 11) := box36653_0_gram121_run0Rows.map Grid.ofRows
private theorem box36653_0_gram121_run0_eq : (box36653_0_gram119_right.bind (run row36653Orientation.signs 8 0xa380a35050a880a5a085a083a05253805310a386a685a2856582318082508150)) = box36653_0_gram121_run0 := by decide +kernel

private def box36653_0_gram121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram121_run0.bind (run row36653Orientation.signs 8 0xa380a35050a880a5a085a083a0525380))).map Grid.toRows)
private def box36653_0_gram121_run8 : Option (Grid 11) := box36653_0_gram121_run8Rows.map Grid.ofRows
private theorem box36653_0_gram121_run8_eq : (box36653_0_gram121_run0.bind (run row36653Orientation.signs 8 0xa380a35050a880a5a085a083a0525380)) = box36653_0_gram121_run8 := by decide +kernel

private theorem box36653_0_gram121_run : box36653_0_gram119_right.bind (run row36653Orientation.signs 16 0xa380a35050a880a5a085a083a05253805310a386a685a2856582318082508150) = box36653_0_gram121_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa380a35050a880a5a085a083a05253805310a386a685a2856582318082508150 box36653_0_gram121_run0_eq (box36653_0_gram121_run8_eq)

def box36653_0_gram121 : Tree 11 := .close 16 0xa380a35050a880a5a085a083a05253805310a386a685a2856582318082508150
private theorem box36653_0_gram121_checked : box36653_0_gram121.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram119_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram121_run (by decide +kernel)

def box36653_0_gram119 : Tree 11 := .split 0 0x0 5 8 (-116609310415178) box36653_0_gram120 box36653_0_gram121
private theorem box36653_0_gram119_checked : box36653_0_gram119.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram115_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram119_run box36653_0_gram119_left_eq box36653_0_gram119_right_eq box36653_0_gram120_checked box36653_0_gram121_checked

def box36653_0_gram115 : Tree 11 := .split 1 0x2150 0 8 (64583784694397) box36653_0_gram116 box36653_0_gram119
private theorem box36653_0_gram115_checked : box36653_0_gram115.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram107_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram115_run box36653_0_gram115_left_eq box36653_0_gram115_right_eq box36653_0_gram116_checked box36653_0_gram119_checked

def box36653_0_gram107 : Tree 11 := .split 2 0x53a8a285 0 5 (116609310415177) box36653_0_gram108 box36653_0_gram115
private theorem box36653_0_gram107_checked : box36653_0_gram107.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram105_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram107_run box36653_0_gram107_left_eq box36653_0_gram107_right_eq box36653_0_gram108_checked box36653_0_gram115_checked

def box36653_0_gram105 : Tree 11 := .split 1 0xa083 5 8 (-142622073275568) box36653_0_gram106 box36653_0_gram107
private theorem box36653_0_gram105_checked : box36653_0_gram105.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram99_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram105_run box36653_0_gram105_left_eq box36653_0_gram105_right_eq box36653_0_gram106_checked box36653_0_gram107_checked

def box36653_0_gram99 : Tree 11 := .split 2 0xa0512150 0 8 (38571021834007) box36653_0_gram100 box36653_0_gram105
private theorem box36653_0_gram99_checked : box36653_0_gram99.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram98_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram99_run box36653_0_gram99_left_eq box36653_0_gram99_right_eq box36653_0_gram100_checked box36653_0_gram105_checked

private def box36653_0_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram98_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_0_gram122_run0 : Option (Grid 11) := box36653_0_gram122_run0Rows.map Grid.ofRows
private theorem box36653_0_gram122_run0_eq : (box36653_0_gram98_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_0_gram122_run0 := by decide +kernel

private theorem box36653_0_gram122_run : box36653_0_gram98_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_0_gram122_run0 :=
  box36653_0_gram122_run0_eq

private def box36653_0_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram122_run0 0 0 0 8 (38571021834007) false).map Grid.toRows)
private def box36653_0_gram122_left : Option (Grid 11) := box36653_0_gram122_leftRows.map Grid.ofRows
private theorem box36653_0_gram122_left_eq : splitChild? row36653Orientation.signs box36653_0_gram122_run0 0 0 0 8 (38571021834007) false = box36653_0_gram122_left := by decide +kernel

private def box36653_0_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram122_run0 0 0 0 8 (38571021834007) true).map Grid.toRows)
private def box36653_0_gram122_right : Option (Grid 11) := box36653_0_gram122_rightRows.map Grid.ofRows
private theorem box36653_0_gram122_right_eq : splitChild? row36653Orientation.signs box36653_0_gram122_run0 0 0 0 8 (38571021834007) true = box36653_0_gram122_right := by decide +kernel

private def box36653_0_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram122_left.bind (run row36653Orientation.signs 1 0x6083))).map Grid.toRows)
private def box36653_0_gram123_run0 : Option (Grid 11) := box36653_0_gram123_run0Rows.map Grid.ofRows
private theorem box36653_0_gram123_run0_eq : (box36653_0_gram122_left.bind (run row36653Orientation.signs 1 0x6083)) = box36653_0_gram123_run0 := by decide +kernel

private theorem box36653_0_gram123_run : box36653_0_gram122_left.bind (run row36653Orientation.signs 1 0x6083) = box36653_0_gram123_run0 :=
  box36653_0_gram123_run0_eq

private def box36653_0_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram123_run0 0 0 5 8 (-142622073275568) false).map Grid.toRows)
private def box36653_0_gram123_left : Option (Grid 11) := box36653_0_gram123_leftRows.map Grid.ofRows
private theorem box36653_0_gram123_left_eq : splitChild? row36653Orientation.signs box36653_0_gram123_run0 0 0 5 8 (-142622073275568) false = box36653_0_gram123_left := by decide +kernel

private def box36653_0_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram123_run0 0 0 5 8 (-142622073275568) true).map Grid.toRows)
private def box36653_0_gram123_right : Option (Grid 11) := box36653_0_gram123_rightRows.map Grid.ofRows
private theorem box36653_0_gram123_right_eq : splitChild? row36653Orientation.signs box36653_0_gram123_run0 0 0 5 8 (-142622073275568) true = box36653_0_gram123_right := by decide +kernel

private def box36653_0_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram123_left.bind (run row36653Orientation.signs 8 0x8064605264806450652050626052405165a854a8))).map Grid.toRows)
private def box36653_0_gram124_run0 : Option (Grid 11) := box36653_0_gram124_run0Rows.map Grid.ofRows
private theorem box36653_0_gram124_run0_eq : (box36653_0_gram123_left.bind (run row36653Orientation.signs 8 0x8064605264806450652050626052405165a854a8)) = box36653_0_gram124_run0 := by decide +kernel

private def box36653_0_gram124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram124_run0.bind (run row36653Orientation.signs 2 0x80646052))).map Grid.toRows)
private def box36653_0_gram124_run8 : Option (Grid 11) := box36653_0_gram124_run8Rows.map Grid.ofRows
private theorem box36653_0_gram124_run8_eq : (box36653_0_gram124_run0.bind (run row36653Orientation.signs 2 0x80646052)) = box36653_0_gram124_run8 := by decide +kernel

private theorem box36653_0_gram124_run : box36653_0_gram123_left.bind (run row36653Orientation.signs 10 0x8064605264806450652050626052405165a854a8) = box36653_0_gram124_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x8064605264806450652050626052405165a854a8 box36653_0_gram124_run0_eq (box36653_0_gram124_run8_eq)

def box36653_0_gram124 : Tree 11 := .close 10 0x8064605264806450652050626052405165a854a8
private theorem box36653_0_gram124_checked : box36653_0_gram124.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram123_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram124_run (by decide +kernel)

private theorem box36653_0_gram125_run : box36653_0_gram123_right.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram123_right :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram123_right

private def box36653_0_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram123_right 0 0 0 5 (168634836135957) false).map Grid.toRows)
private def box36653_0_gram125_left : Option (Grid 11) := box36653_0_gram125_leftRows.map Grid.ofRows
private theorem box36653_0_gram125_left_eq : splitChild? row36653Orientation.signs box36653_0_gram123_right 0 0 0 5 (168634836135957) false = box36653_0_gram125_left := by decide +kernel

private def box36653_0_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram123_right 0 0 0 5 (168634836135957) true).map Grid.toRows)
private def box36653_0_gram125_right : Option (Grid 11) := box36653_0_gram125_rightRows.map Grid.ofRows
private theorem box36653_0_gram125_right_eq : splitChild? row36653Orientation.signs box36653_0_gram123_right 0 0 0 5 (168634836135957) true = box36653_0_gram125_right := by decide +kernel

private def box36653_0_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram125_left.bind (run row36653Orientation.signs 8 0x65206052652053106052318081502150))).map Grid.toRows)
private def box36653_0_gram126_run0 : Option (Grid 11) := box36653_0_gram126_run0Rows.map Grid.ofRows
private theorem box36653_0_gram126_run0_eq : (box36653_0_gram125_left.bind (run row36653Orientation.signs 8 0x65206052652053106052318081502150)) = box36653_0_gram126_run0 := by decide +kernel

private theorem box36653_0_gram126_run : box36653_0_gram125_left.bind (run row36653Orientation.signs 8 0x65206052652053106052318081502150) = box36653_0_gram126_run0 :=
  box36653_0_gram126_run0_eq

private def box36653_0_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram126_run0 0 0 5 8 (-116609310415178) false).map Grid.toRows)
private def box36653_0_gram126_left : Option (Grid 11) := box36653_0_gram126_leftRows.map Grid.ofRows
private theorem box36653_0_gram126_left_eq : splitChild? row36653Orientation.signs box36653_0_gram126_run0 0 0 5 8 (-116609310415178) false = box36653_0_gram126_left := by decide +kernel

private def box36653_0_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram126_run0 0 0 5 8 (-116609310415178) true).map Grid.toRows)
private def box36653_0_gram126_right : Option (Grid 11) := box36653_0_gram126_rightRows.map Grid.ofRows
private theorem box36653_0_gram126_right_eq : splitChild? row36653Orientation.signs box36653_0_gram126_run0 0 0 5 8 (-116609310415178) true = box36653_0_gram126_right := by decide +kernel

private def box36653_0_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram126_left.bind (run row36653Orientation.signs 8 0x605360526580536053a8a365658260528250821065a853a8a386a6858150))).map Grid.toRows)
private def box36653_0_gram127_run0 : Option (Grid 11) := box36653_0_gram127_run0Rows.map Grid.ofRows
private theorem box36653_0_gram127_run0_eq : (box36653_0_gram126_left.bind (run row36653Orientation.signs 8 0x605360526580536053a8a365658260528250821065a853a8a386a6858150)) = box36653_0_gram127_run0 := by decide +kernel

private def box36653_0_gram127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram127_run0.bind (run row36653Orientation.signs 7 0x605360526580536053a8a3656582))).map Grid.toRows)
private def box36653_0_gram127_run8 : Option (Grid 11) := box36653_0_gram127_run8Rows.map Grid.ofRows
private theorem box36653_0_gram127_run8_eq : (box36653_0_gram127_run0.bind (run row36653Orientation.signs 7 0x605360526580536053a8a3656582)) = box36653_0_gram127_run8 := by decide +kernel

private theorem box36653_0_gram127_run : box36653_0_gram126_left.bind (run row36653Orientation.signs 15 0x605360526580536053a8a365658260528250821065a853a8a386a6858150) = box36653_0_gram127_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x605360526580536053a8a365658260528250821065a853a8a386a6858150 box36653_0_gram127_run0_eq (box36653_0_gram127_run8_eq)

def box36653_0_gram127 : Tree 11 := .close 15 0x605360526580536053a8a365658260528250821065a853a8a386a6858150
private theorem box36653_0_gram127_checked : box36653_0_gram127.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram126_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram127_run (by decide +kernel)

private def box36653_0_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram126_right.bind (run row36653Orientation.signs 8 0x504242514051541054a640a64286a685a083a0528052605265324051321064a853a854a6a386a685a2856582318082508150))).map Grid.toRows)
private def box36653_0_gram128_run0 : Option (Grid 11) := box36653_0_gram128_run0Rows.map Grid.ofRows
private theorem box36653_0_gram128_run0_eq : (box36653_0_gram126_right.bind (run row36653Orientation.signs 8 0x504242514051541054a640a64286a685a083a0528052605265324051321064a853a854a6a386a685a2856582318082508150)) = box36653_0_gram128_run0 := by decide +kernel

private def box36653_0_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram128_run0.bind (run row36653Orientation.signs 8 0x504242514051541054a640a64286a685a083a0528052605265324051321064a853a8))).map Grid.toRows)
private def box36653_0_gram128_run8 : Option (Grid 11) := box36653_0_gram128_run8Rows.map Grid.ofRows
private theorem box36653_0_gram128_run8_eq : (box36653_0_gram128_run0.bind (run row36653Orientation.signs 8 0x504242514051541054a640a64286a685a083a0528052605265324051321064a853a8)) = box36653_0_gram128_run8 := by decide +kernel

private def box36653_0_gram128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram128_run8.bind (run row36653Orientation.signs 8 0x504242514051541054a640a64286a685a083))).map Grid.toRows)
private def box36653_0_gram128_run16 : Option (Grid 11) := box36653_0_gram128_run16Rows.map Grid.ofRows
private theorem box36653_0_gram128_run16_eq : (box36653_0_gram128_run8.bind (run row36653Orientation.signs 8 0x504242514051541054a640a64286a685a083)) = box36653_0_gram128_run16 := by decide +kernel

private def box36653_0_gram128_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram128_run16.bind (run row36653Orientation.signs 1 0x5042))).map Grid.toRows)
private def box36653_0_gram128_run24 : Option (Grid 11) := box36653_0_gram128_run24Rows.map Grid.ofRows
private theorem box36653_0_gram128_run24_eq : (box36653_0_gram128_run16.bind (run row36653Orientation.signs 1 0x5042)) = box36653_0_gram128_run24 := by decide +kernel

private theorem box36653_0_gram128_run : box36653_0_gram126_right.bind (run row36653Orientation.signs 25 0x504242514051541054a640a64286a685a083a0528052605265324051321064a853a854a6a386a685a2856582318082508150) = box36653_0_gram128_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x504242514051541054a640a64286a685a083a0528052605265324051321064a853a854a6a386a685a2856582318082508150 box36653_0_gram128_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x504242514051541054a640a64286a685a083a0528052605265324051321064a853a8 box36653_0_gram128_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x504242514051541054a640a64286a685a083 box36653_0_gram128_run16_eq (box36653_0_gram128_run24_eq)))

def box36653_0_gram128 : Tree 11 := .close 25 0x504242514051541054a640a64286a685a083a0528052605265324051321064a853a854a6a386a685a2856582318082508150
private theorem box36653_0_gram128_checked : box36653_0_gram128.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram126_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram128_run (by decide +kernel)

def box36653_0_gram126 : Tree 11 := .split 8 0x65206052652053106052318081502150 5 8 (-116609310415178) box36653_0_gram127 box36653_0_gram128
private theorem box36653_0_gram126_checked : box36653_0_gram126.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram125_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram126_run box36653_0_gram126_left_eq box36653_0_gram126_right_eq box36653_0_gram127_checked box36653_0_gram128_checked

private def box36653_0_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram125_right.bind (run row36653Orientation.signs 5 0x60526520605221506520))).map Grid.toRows)
private def box36653_0_gram129_run0 : Option (Grid 11) := box36653_0_gram129_run0Rows.map Grid.ofRows
private theorem box36653_0_gram129_run0_eq : (box36653_0_gram125_right.bind (run row36653Orientation.signs 5 0x60526520605221506520)) = box36653_0_gram129_run0 := by decide +kernel

private theorem box36653_0_gram129_run : box36653_0_gram125_right.bind (run row36653Orientation.signs 5 0x60526520605221506520) = box36653_0_gram129_run0 :=
  box36653_0_gram129_run0_eq

private def box36653_0_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram129_run0 0 0 5 8 (-116609310415178) false).map Grid.toRows)
private def box36653_0_gram129_left : Option (Grid 11) := box36653_0_gram129_leftRows.map Grid.ofRows
private theorem box36653_0_gram129_left_eq : splitChild? row36653Orientation.signs box36653_0_gram129_run0 0 0 5 8 (-116609310415178) false = box36653_0_gram129_left := by decide +kernel

private def box36653_0_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram129_run0 0 0 5 8 (-116609310415178) true).map Grid.toRows)
private def box36653_0_gram129_right : Option (Grid 11) := box36653_0_gram129_rightRows.map Grid.ofRows
private theorem box36653_0_gram129_right_eq : splitChild? row36653Orientation.signs box36653_0_gram129_run0 0 0 5 8 (-116609310415178) true = box36653_0_gram129_right := by decide +kernel

private def box36653_0_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram129_left.bind (run row36653Orientation.signs 8 0x806460524051648064506520541040866052405165a864a854a8a6856520))).map Grid.toRows)
private def box36653_0_gram130_run0 : Option (Grid 11) := box36653_0_gram130_run0Rows.map Grid.ofRows
private theorem box36653_0_gram130_run0_eq : (box36653_0_gram129_left.bind (run row36653Orientation.signs 8 0x806460524051648064506520541040866052405165a864a854a8a6856520)) = box36653_0_gram130_run0 := by decide +kernel

private def box36653_0_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram130_run0.bind (run row36653Orientation.signs 7 0x8064605240516480645065205410))).map Grid.toRows)
private def box36653_0_gram130_run8 : Option (Grid 11) := box36653_0_gram130_run8Rows.map Grid.ofRows
private theorem box36653_0_gram130_run8_eq : (box36653_0_gram130_run0.bind (run row36653Orientation.signs 7 0x8064605240516480645065205410)) = box36653_0_gram130_run8 := by decide +kernel

private theorem box36653_0_gram130_run : box36653_0_gram129_left.bind (run row36653Orientation.signs 15 0x806460524051648064506520541040866052405165a864a854a8a6856520) = box36653_0_gram130_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x806460524051648064506520541040866052405165a864a854a8a6856520 box36653_0_gram130_run0_eq (box36653_0_gram130_run8_eq)

def box36653_0_gram130 : Tree 11 := .close 15 0x806460524051648064506520541040866052405165a864a854a8a6856520
private theorem box36653_0_gram130_checked : box36653_0_gram130.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram129_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram130_run (by decide +kernel)

private def box36653_0_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram129_right.bind (run row36653Orientation.signs 8 0xa65165216520218681a561a560a46184a142405164a0541042a640a681a5a142405164a0a6805410421040a64286a06364a8a385a365a68053a8a085a365a05260525310a685a2856582318082508150))).map Grid.toRows)
private def box36653_0_gram131_run0 : Option (Grid 11) := box36653_0_gram131_run0Rows.map Grid.ofRows
private theorem box36653_0_gram131_run0_eq : (box36653_0_gram129_right.bind (run row36653Orientation.signs 8 0xa65165216520218681a561a560a46184a142405164a0541042a640a681a5a142405164a0a6805410421040a64286a06364a8a385a365a68053a8a085a365a05260525310a685a2856582318082508150)) = box36653_0_gram131_run0 := by decide +kernel

private def box36653_0_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram131_run0.bind (run row36653Orientation.signs 8 0xa65165216520218681a561a560a46184a142405164a0541042a640a681a5a142405164a0a6805410421040a64286a06364a8a385a365a68053a8a085a365a052))).map Grid.toRows)
private def box36653_0_gram131_run8 : Option (Grid 11) := box36653_0_gram131_run8Rows.map Grid.ofRows
private theorem box36653_0_gram131_run8_eq : (box36653_0_gram131_run0.bind (run row36653Orientation.signs 8 0xa65165216520218681a561a560a46184a142405164a0541042a640a681a5a142405164a0a6805410421040a64286a06364a8a385a365a68053a8a085a365a052)) = box36653_0_gram131_run8 := by decide +kernel

private def box36653_0_gram131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram131_run8.bind (run row36653Orientation.signs 8 0xa65165216520218681a561a560a46184a142405164a0541042a640a681a5a142405164a0a6805410421040a64286a063))).map Grid.toRows)
private def box36653_0_gram131_run16 : Option (Grid 11) := box36653_0_gram131_run16Rows.map Grid.ofRows
private theorem box36653_0_gram131_run16_eq : (box36653_0_gram131_run8.bind (run row36653Orientation.signs 8 0xa65165216520218681a561a560a46184a142405164a0541042a640a681a5a142405164a0a6805410421040a64286a063)) = box36653_0_gram131_run16 := by decide +kernel

private def box36653_0_gram131_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram131_run16.bind (run row36653Orientation.signs 8 0xa65165216520218681a561a560a46184a142405164a0541042a640a681a5a142))).map Grid.toRows)
private def box36653_0_gram131_run24 : Option (Grid 11) := box36653_0_gram131_run24Rows.map Grid.ofRows
private theorem box36653_0_gram131_run24_eq : (box36653_0_gram131_run16.bind (run row36653Orientation.signs 8 0xa65165216520218681a561a560a46184a142405164a0541042a640a681a5a142)) = box36653_0_gram131_run24 := by decide +kernel

private def box36653_0_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram131_run24.bind (run row36653Orientation.signs 8 0xa65165216520218681a561a560a46184))).map Grid.toRows)
private def box36653_0_gram131_run32 : Option (Grid 11) := box36653_0_gram131_run32Rows.map Grid.ofRows
private theorem box36653_0_gram131_run32_eq : (box36653_0_gram131_run24.bind (run row36653Orientation.signs 8 0xa65165216520218681a561a560a46184)) = box36653_0_gram131_run32 := by decide +kernel

private theorem box36653_0_gram131_run : box36653_0_gram129_right.bind (run row36653Orientation.signs 40 0xa65165216520218681a561a560a46184a142405164a0541042a640a681a5a142405164a0a6805410421040a64286a06364a8a385a365a68053a8a085a365a05260525310a685a2856582318082508150) = box36653_0_gram131_run32 :=
  run_from_eq row36653Orientation.signs 8 32 0xa65165216520218681a561a560a46184a142405164a0541042a640a681a5a142405164a0a6805410421040a64286a06364a8a385a365a68053a8a085a365a05260525310a685a2856582318082508150 box36653_0_gram131_run0_eq (run_from_eq row36653Orientation.signs 8 24 0xa65165216520218681a561a560a46184a142405164a0541042a640a681a5a142405164a0a6805410421040a64286a06364a8a385a365a68053a8a085a365a052 box36653_0_gram131_run8_eq (run_from_eq row36653Orientation.signs 8 16 0xa65165216520218681a561a560a46184a142405164a0541042a640a681a5a142405164a0a6805410421040a64286a063 box36653_0_gram131_run16_eq (run_from_eq row36653Orientation.signs 8 8 0xa65165216520218681a561a560a46184a142405164a0541042a640a681a5a142 box36653_0_gram131_run24_eq (box36653_0_gram131_run32_eq))))

def box36653_0_gram131 : Tree 11 := .close 40 0xa65165216520218681a561a560a46184a142405164a0541042a640a681a5a142405164a0a6805410421040a64286a06364a8a385a365a68053a8a085a365a05260525310a685a2856582318082508150
private theorem box36653_0_gram131_checked : box36653_0_gram131.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram129_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram131_run (by decide +kernel)

def box36653_0_gram129 : Tree 11 := .split 5 0x60526520605221506520 5 8 (-116609310415178) box36653_0_gram130 box36653_0_gram131
private theorem box36653_0_gram129_checked : box36653_0_gram129.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram125_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram129_run box36653_0_gram129_left_eq box36653_0_gram129_right_eq box36653_0_gram130_checked box36653_0_gram131_checked

def box36653_0_gram125 : Tree 11 := .split 0 0x0 0 5 (168634836135957) box36653_0_gram126 box36653_0_gram129
private theorem box36653_0_gram125_checked : box36653_0_gram125.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram123_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram125_run box36653_0_gram125_left_eq box36653_0_gram125_right_eq box36653_0_gram126_checked box36653_0_gram129_checked

def box36653_0_gram123 : Tree 11 := .split 1 0x6083 5 8 (-142622073275568) box36653_0_gram124 box36653_0_gram125
private theorem box36653_0_gram123_checked : box36653_0_gram123.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram122_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram123_run box36653_0_gram123_left_eq box36653_0_gram123_right_eq box36653_0_gram124_checked box36653_0_gram125_checked

private theorem box36653_0_gram132_run : box36653_0_gram122_right.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram122_right :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram122_right

private def box36653_0_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram122_right 0 0 5 8 (-142622073275568) false).map Grid.toRows)
private def box36653_0_gram132_left : Option (Grid 11) := box36653_0_gram132_leftRows.map Grid.ofRows
private theorem box36653_0_gram132_left_eq : splitChild? row36653Orientation.signs box36653_0_gram122_right 0 0 5 8 (-142622073275568) false = box36653_0_gram132_left := by decide +kernel

private def box36653_0_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram122_right 0 0 5 8 (-142622073275568) true).map Grid.toRows)
private def box36653_0_gram132_right : Option (Grid 11) := box36653_0_gram132_rightRows.map Grid.ofRows
private theorem box36653_0_gram132_right_eq : splitChild? row36653Orientation.signs box36653_0_gram122_right 0 0 5 8 (-142622073275568) true = box36653_0_gram132_right := by decide +kernel

private def box36653_0_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram132_left.bind (run row36653Orientation.signs 8 0xa386a6856520605265206052652060526520a05260526520a28560524051438065a854a882a5))).map Grid.toRows)
private def box36653_0_gram133_run0 : Option (Grid 11) := box36653_0_gram133_run0Rows.map Grid.ofRows
private theorem box36653_0_gram133_run0_eq : (box36653_0_gram132_left.bind (run row36653Orientation.signs 8 0xa386a6856520605265206052652060526520a05260526520a28560524051438065a854a882a5)) = box36653_0_gram133_run0 := by decide +kernel

private def box36653_0_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram133_run0.bind (run row36653Orientation.signs 8 0xa386a6856520605265206052652060526520a0526052))).map Grid.toRows)
private def box36653_0_gram133_run8 : Option (Grid 11) := box36653_0_gram133_run8Rows.map Grid.ofRows
private theorem box36653_0_gram133_run8_eq : (box36653_0_gram133_run0.bind (run row36653Orientation.signs 8 0xa386a6856520605265206052652060526520a0526052)) = box36653_0_gram133_run8 := by decide +kernel

private def box36653_0_gram133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram133_run8.bind (run row36653Orientation.signs 3 0xa386a6856520))).map Grid.toRows)
private def box36653_0_gram133_run16 : Option (Grid 11) := box36653_0_gram133_run16Rows.map Grid.ofRows
private theorem box36653_0_gram133_run16_eq : (box36653_0_gram133_run8.bind (run row36653Orientation.signs 3 0xa386a6856520)) = box36653_0_gram133_run16 := by decide +kernel

private theorem box36653_0_gram133_run : box36653_0_gram132_left.bind (run row36653Orientation.signs 19 0xa386a6856520605265206052652060526520a05260526520a28560524051438065a854a882a5) = box36653_0_gram133_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0xa386a6856520605265206052652060526520a05260526520a28560524051438065a854a882a5 box36653_0_gram133_run0_eq (run_from_eq row36653Orientation.signs 8 3 0xa386a6856520605265206052652060526520a0526052 box36653_0_gram133_run8_eq (box36653_0_gram133_run16_eq))

private def box36653_0_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram133_run16 0 0 0 5 (168634836135957) false).map Grid.toRows)
private def box36653_0_gram133_left : Option (Grid 11) := box36653_0_gram133_leftRows.map Grid.ofRows
private theorem box36653_0_gram133_left_eq : splitChild? row36653Orientation.signs box36653_0_gram133_run16 0 0 0 5 (168634836135957) false = box36653_0_gram133_left := by decide +kernel

private def box36653_0_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram133_run16 0 0 0 5 (168634836135957) true).map Grid.toRows)
private def box36653_0_gram133_right : Option (Grid 11) := box36653_0_gram133_rightRows.map Grid.ofRows
private theorem box36653_0_gram133_right_eq : splitChild? row36653Orientation.signs box36653_0_gram133_run16 0 0 0 5 (168634836135957) true = box36653_0_gram133_right := by decide +kernel

private def box36653_0_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram133_left.bind (run row36653Orientation.signs 8 0x806460524051648064306520541040a6a685a083a05260526520))).map Grid.toRows)
private def box36653_0_gram134_run0 : Option (Grid 11) := box36653_0_gram134_run0Rows.map Grid.ofRows
private theorem box36653_0_gram134_run0_eq : (box36653_0_gram133_left.bind (run row36653Orientation.signs 8 0x806460524051648064306520541040a6a685a083a05260526520)) = box36653_0_gram134_run0 := by decide +kernel

private def box36653_0_gram134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram134_run0.bind (run row36653Orientation.signs 5 0x80646052405164806430))).map Grid.toRows)
private def box36653_0_gram134_run8 : Option (Grid 11) := box36653_0_gram134_run8Rows.map Grid.ofRows
private theorem box36653_0_gram134_run8_eq : (box36653_0_gram134_run0.bind (run row36653Orientation.signs 5 0x80646052405164806430)) = box36653_0_gram134_run8 := by decide +kernel

private theorem box36653_0_gram134_run : box36653_0_gram133_left.bind (run row36653Orientation.signs 13 0x806460524051648064306520541040a6a685a083a05260526520) = box36653_0_gram134_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x806460524051648064306520541040a6a685a083a05260526520 box36653_0_gram134_run0_eq (box36653_0_gram134_run8_eq)

def box36653_0_gram134 : Tree 11 := .close 13 0x806460524051648064306520541040a6a685a083a05260526520
private theorem box36653_0_gram134_checked : box36653_0_gram134.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram133_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram134_run (by decide +kernel)

private def box36653_0_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram133_right.bind (run row36653Orientation.signs 8 0x806460524051648064306520541040a6a6854085a08360526520))).map Grid.toRows)
private def box36653_0_gram135_run0 : Option (Grid 11) := box36653_0_gram135_run0Rows.map Grid.ofRows
private theorem box36653_0_gram135_run0_eq : (box36653_0_gram133_right.bind (run row36653Orientation.signs 8 0x806460524051648064306520541040a6a6854085a08360526520)) = box36653_0_gram135_run0 := by decide +kernel

private def box36653_0_gram135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram135_run0.bind (run row36653Orientation.signs 5 0x80646052405164806430))).map Grid.toRows)
private def box36653_0_gram135_run8 : Option (Grid 11) := box36653_0_gram135_run8Rows.map Grid.ofRows
private theorem box36653_0_gram135_run8_eq : (box36653_0_gram135_run0.bind (run row36653Orientation.signs 5 0x80646052405164806430)) = box36653_0_gram135_run8 := by decide +kernel

private theorem box36653_0_gram135_run : box36653_0_gram133_right.bind (run row36653Orientation.signs 13 0x806460524051648064306520541040a6a6854085a08360526520) = box36653_0_gram135_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x806460524051648064306520541040a6a6854085a08360526520 box36653_0_gram135_run0_eq (box36653_0_gram135_run8_eq)

def box36653_0_gram135 : Tree 11 := .close 13 0x806460524051648064306520541040a6a6854085a08360526520
private theorem box36653_0_gram135_checked : box36653_0_gram135.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram133_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram135_run (by decide +kernel)

def box36653_0_gram133 : Tree 11 := .split 19 0xa386a6856520605265206052652060526520a05260526520a28560524051438065a854a882a5 0 5 (168634836135957) box36653_0_gram134 box36653_0_gram135
private theorem box36653_0_gram133_checked : box36653_0_gram133.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram132_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram133_run box36653_0_gram133_left_eq box36653_0_gram133_right_eq box36653_0_gram134_checked box36653_0_gram135_checked

private theorem box36653_0_gram136_run : box36653_0_gram132_right.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram132_right :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram132_right

private def box36653_0_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram132_right 0 0 0 5 (168634836135957) false).map Grid.toRows)
private def box36653_0_gram136_left : Option (Grid 11) := box36653_0_gram136_leftRows.map Grid.ofRows
private theorem box36653_0_gram136_left_eq : splitChild? row36653Orientation.signs box36653_0_gram132_right 0 0 0 5 (168634836135957) false = box36653_0_gram136_left := by decide +kernel

private def box36653_0_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram132_right 0 0 0 5 (168634836135957) true).map Grid.toRows)
private def box36653_0_gram136_right : Option (Grid 11) := box36653_0_gram136_rightRows.map Grid.ofRows
private theorem box36653_0_gram136_right_eq : splitChild? row36653Orientation.signs box36653_0_gram132_right 0 0 0 5 (168634836135957) true = box36653_0_gram136_right := by decide +kernel

private def box36653_0_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram136_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_0_gram137_run0 : Option (Grid 11) := box36653_0_gram137_run0Rows.map Grid.ofRows
private theorem box36653_0_gram137_run0_eq : (box36653_0_gram136_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_0_gram137_run0 := by decide +kernel

private theorem box36653_0_gram137_run : box36653_0_gram136_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_0_gram137_run0 :=
  box36653_0_gram137_run0_eq

private def box36653_0_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram137_run0 0 0 0 8 (64583784694397) false).map Grid.toRows)
private def box36653_0_gram137_left : Option (Grid 11) := box36653_0_gram137_leftRows.map Grid.ofRows
private theorem box36653_0_gram137_left_eq : splitChild? row36653Orientation.signs box36653_0_gram137_run0 0 0 0 8 (64583784694397) false = box36653_0_gram137_left := by decide +kernel

private def box36653_0_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram137_run0 0 0 0 8 (64583784694397) true).map Grid.toRows)
private def box36653_0_gram137_right : Option (Grid 11) := box36653_0_gram137_rightRows.map Grid.ofRows
private theorem box36653_0_gram137_right_eq : splitChild? row36653Orientation.signs box36653_0_gram137_run0 0 0 0 8 (64583784694397) true = box36653_0_gram137_right := by decide +kernel

private def box36653_0_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram137_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_0_gram138_run0 : Option (Grid 11) := box36653_0_gram138_run0Rows.map Grid.ofRows
private theorem box36653_0_gram138_run0_eq : (box36653_0_gram137_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_0_gram138_run0 := by decide +kernel

private theorem box36653_0_gram138_run : box36653_0_gram137_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_0_gram138_run0 :=
  box36653_0_gram138_run0_eq

private def box36653_0_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram138_run0 0 0 5 8 (-116609310415178) false).map Grid.toRows)
private def box36653_0_gram138_left : Option (Grid 11) := box36653_0_gram138_leftRows.map Grid.ofRows
private theorem box36653_0_gram138_left_eq : splitChild? row36653Orientation.signs box36653_0_gram138_run0 0 0 5 8 (-116609310415178) false = box36653_0_gram138_left := by decide +kernel

private def box36653_0_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram138_run0 0 0 5 8 (-116609310415178) true).map Grid.toRows)
private def box36653_0_gram138_right : Option (Grid 11) := box36653_0_gram138_rightRows.map Grid.ofRows
private theorem box36653_0_gram138_right_eq : splitChild? row36653Orientation.signs box36653_0_gram138_run0 0 0 5 8 (-116609310415178) true = box36653_0_gram138_right := by decide +kernel

private def box36653_0_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram138_left.bind (run row36653Orientation.signs 8 0x54205410421042864086608464a040a6a685a0526052405165a854a8a28565828250))).map Grid.toRows)
private def box36653_0_gram139_run0 : Option (Grid 11) := box36653_0_gram139_run0Rows.map Grid.ofRows
private theorem box36653_0_gram139_run0_eq : (box36653_0_gram138_left.bind (run row36653Orientation.signs 8 0x54205410421042864086608464a040a6a685a0526052405165a854a8a28565828250)) = box36653_0_gram139_run0 := by decide +kernel

private def box36653_0_gram139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram139_run0.bind (run row36653Orientation.signs 8 0x54205410421042864086608464a040a6a685))).map Grid.toRows)
private def box36653_0_gram139_run8 : Option (Grid 11) := box36653_0_gram139_run8Rows.map Grid.ofRows
private theorem box36653_0_gram139_run8_eq : (box36653_0_gram139_run0.bind (run row36653Orientation.signs 8 0x54205410421042864086608464a040a6a685)) = box36653_0_gram139_run8 := by decide +kernel

private def box36653_0_gram139_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram139_run8.bind (run row36653Orientation.signs 1 0x5420))).map Grid.toRows)
private def box36653_0_gram139_run16 : Option (Grid 11) := box36653_0_gram139_run16Rows.map Grid.ofRows
private theorem box36653_0_gram139_run16_eq : (box36653_0_gram139_run8.bind (run row36653Orientation.signs 1 0x5420)) = box36653_0_gram139_run16 := by decide +kernel

private theorem box36653_0_gram139_run : box36653_0_gram138_left.bind (run row36653Orientation.signs 17 0x54205410421042864086608464a040a6a685a0526052405165a854a8a28565828250) = box36653_0_gram139_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x54205410421042864086608464a040a6a685a0526052405165a854a8a28565828250 box36653_0_gram139_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x54205410421042864086608464a040a6a685 box36653_0_gram139_run8_eq (box36653_0_gram139_run16_eq))

def box36653_0_gram139 : Tree 11 := .close 17 0x54205410421042864086608464a040a6a685a0526052405165a854a8a28565828250
private theorem box36653_0_gram139_checked : box36653_0_gram139.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram138_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram139_run (by decide +kernel)

private def box36653_0_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram138_right.bind (run row36653Orientation.signs 8 0x853053a8a36553805310a6856582318082508150))).map Grid.toRows)
private def box36653_0_gram140_run0 : Option (Grid 11) := box36653_0_gram140_run0Rows.map Grid.ofRows
private theorem box36653_0_gram140_run0_eq : (box36653_0_gram138_right.bind (run row36653Orientation.signs 8 0x853053a8a36553805310a6856582318082508150)) = box36653_0_gram140_run0 := by decide +kernel

private def box36653_0_gram140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram140_run0.bind (run row36653Orientation.signs 2 0x853053a8))).map Grid.toRows)
private def box36653_0_gram140_run8 : Option (Grid 11) := box36653_0_gram140_run8Rows.map Grid.ofRows
private theorem box36653_0_gram140_run8_eq : (box36653_0_gram140_run0.bind (run row36653Orientation.signs 2 0x853053a8)) = box36653_0_gram140_run8 := by decide +kernel

private theorem box36653_0_gram140_run : box36653_0_gram138_right.bind (run row36653Orientation.signs 10 0x853053a8a36553805310a6856582318082508150) = box36653_0_gram140_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x853053a8a36553805310a6856582318082508150 box36653_0_gram140_run0_eq (box36653_0_gram140_run8_eq)

def box36653_0_gram140 : Tree 11 := .close 10 0x853053a8a36553805310a6856582318082508150
private theorem box36653_0_gram140_checked : box36653_0_gram140.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram138_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram140_run (by decide +kernel)

def box36653_0_gram138 : Tree 11 := .split 1 0xa083 5 8 (-116609310415178) box36653_0_gram139 box36653_0_gram140
private theorem box36653_0_gram138_checked : box36653_0_gram138.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram137_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram138_run box36653_0_gram138_left_eq box36653_0_gram138_right_eq box36653_0_gram139_checked box36653_0_gram140_checked

private theorem box36653_0_gram141_run : box36653_0_gram137_right.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram137_right :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram137_right

private def box36653_0_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram137_right 0 0 5 8 (-116609310415178) false).map Grid.toRows)
private def box36653_0_gram141_left : Option (Grid 11) := box36653_0_gram141_leftRows.map Grid.ofRows
private theorem box36653_0_gram141_left_eq : splitChild? row36653Orientation.signs box36653_0_gram137_right 0 0 5 8 (-116609310415178) false = box36653_0_gram141_left := by decide +kernel

private def box36653_0_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram137_right 0 0 5 8 (-116609310415178) true).map Grid.toRows)
private def box36653_0_gram141_right : Option (Grid 11) := box36653_0_gram141_rightRows.map Grid.ofRows
private theorem box36653_0_gram141_right_eq : splitChild? row36653Orientation.signs box36653_0_gram137_right 0 0 5 8 (-116609310415178) true = box36653_0_gram141_right := by decide +kernel

private def box36653_0_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram141_left.bind (run row36653Orientation.signs 8 0x542054104210428640866480643040a6a685a083605243806520a384a05260524051548043808250821065a8a285405154808150))).map Grid.toRows)
private def box36653_0_gram142_run0 : Option (Grid 11) := box36653_0_gram142_run0Rows.map Grid.ofRows
private theorem box36653_0_gram142_run0_eq : (box36653_0_gram141_left.bind (run row36653Orientation.signs 8 0x542054104210428640866480643040a6a685a083605243806520a384a05260524051548043808250821065a8a285405154808150)) = box36653_0_gram142_run0 := by decide +kernel

private def box36653_0_gram142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram142_run0.bind (run row36653Orientation.signs 8 0x542054104210428640866480643040a6a685a083605243806520a384a052605240515480))).map Grid.toRows)
private def box36653_0_gram142_run8 : Option (Grid 11) := box36653_0_gram142_run8Rows.map Grid.ofRows
private theorem box36653_0_gram142_run8_eq : (box36653_0_gram142_run0.bind (run row36653Orientation.signs 8 0x542054104210428640866480643040a6a685a083605243806520a384a052605240515480)) = box36653_0_gram142_run8 := by decide +kernel

private def box36653_0_gram142_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram142_run8.bind (run row36653Orientation.signs 8 0x542054104210428640866480643040a6a685a083))).map Grid.toRows)
private def box36653_0_gram142_run16 : Option (Grid 11) := box36653_0_gram142_run16Rows.map Grid.ofRows
private theorem box36653_0_gram142_run16_eq : (box36653_0_gram142_run8.bind (run row36653Orientation.signs 8 0x542054104210428640866480643040a6a685a083)) = box36653_0_gram142_run16 := by decide +kernel

private def box36653_0_gram142_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram142_run16.bind (run row36653Orientation.signs 2 0x54205410))).map Grid.toRows)
private def box36653_0_gram142_run24 : Option (Grid 11) := box36653_0_gram142_run24Rows.map Grid.ofRows
private theorem box36653_0_gram142_run24_eq : (box36653_0_gram142_run16.bind (run row36653Orientation.signs 2 0x54205410)) = box36653_0_gram142_run24 := by decide +kernel

private theorem box36653_0_gram142_run : box36653_0_gram141_left.bind (run row36653Orientation.signs 26 0x542054104210428640866480643040a6a685a083605243806520a384a05260524051548043808250821065a8a285405154808150) = box36653_0_gram142_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x542054104210428640866480643040a6a685a083605243806520a384a05260524051548043808250821065a8a285405154808150 box36653_0_gram142_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x542054104210428640866480643040a6a685a083605243806520a384a052605240515480 box36653_0_gram142_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x542054104210428640866480643040a6a685a083 box36653_0_gram142_run16_eq (box36653_0_gram142_run24_eq)))

def box36653_0_gram142 : Tree 11 := .close 26 0x542054104210428640866480643040a6a685a083605243806520a384a05260524051548043808250821065a8a285405154808150
private theorem box36653_0_gram142_checked : box36653_0_gram142.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram141_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram142_run (by decide +kernel)

private def box36653_0_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram141_right.bind (run row36653Orientation.signs 7 0xa08343804051a285318082508150))).map Grid.toRows)
private def box36653_0_gram143_run0 : Option (Grid 11) := box36653_0_gram143_run0Rows.map Grid.ofRows
private theorem box36653_0_gram143_run0_eq : (box36653_0_gram141_right.bind (run row36653Orientation.signs 7 0xa08343804051a285318082508150)) = box36653_0_gram143_run0 := by decide +kernel

private theorem box36653_0_gram143_run : box36653_0_gram141_right.bind (run row36653Orientation.signs 7 0xa08343804051a285318082508150) = box36653_0_gram143_run0 :=
  box36653_0_gram143_run0_eq

private def box36653_0_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram143_run0 0 0 0 5 (155628454705762) false).map Grid.toRows)
private def box36653_0_gram143_left : Option (Grid 11) := box36653_0_gram143_leftRows.map Grid.ofRows
private theorem box36653_0_gram143_left_eq : splitChild? row36653Orientation.signs box36653_0_gram143_run0 0 0 0 5 (155628454705762) false = box36653_0_gram143_left := by decide +kernel

private def box36653_0_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram143_run0 0 0 0 5 (155628454705762) true).map Grid.toRows)
private def box36653_0_gram143_right : Option (Grid 11) := box36653_0_gram143_rightRows.map Grid.ofRows
private theorem box36653_0_gram143_right_eq : splitChild? row36653Orientation.signs box36653_0_gram143_run0 0 0 0 5 (155628454705762) true = box36653_0_gram143_right := by decide +kernel

private def box36653_0_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram143_left.bind (run row36653Orientation.signs 8 0xa853a380a34053a8a386a685a0856582a05240815380825081505310))).map Grid.toRows)
private def box36653_0_gram144_run0 : Option (Grid 11) := box36653_0_gram144_run0Rows.map Grid.ofRows
private theorem box36653_0_gram144_run0_eq : (box36653_0_gram143_left.bind (run row36653Orientation.signs 8 0xa853a380a34053a8a386a685a0856582a05240815380825081505310)) = box36653_0_gram144_run0 := by decide +kernel

private def box36653_0_gram144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram144_run0.bind (run row36653Orientation.signs 6 0xa853a380a34053a8a386a685))).map Grid.toRows)
private def box36653_0_gram144_run8 : Option (Grid 11) := box36653_0_gram144_run8Rows.map Grid.ofRows
private theorem box36653_0_gram144_run8_eq : (box36653_0_gram144_run0.bind (run row36653Orientation.signs 6 0xa853a380a34053a8a386a685)) = box36653_0_gram144_run8 := by decide +kernel

private theorem box36653_0_gram144_run : box36653_0_gram143_left.bind (run row36653Orientation.signs 14 0xa853a380a34053a8a386a685a0856582a05240815380825081505310) = box36653_0_gram144_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa853a380a34053a8a386a685a0856582a05240815380825081505310 box36653_0_gram144_run0_eq (box36653_0_gram144_run8_eq)

def box36653_0_gram144 : Tree 11 := .close 14 0xa853a380a34053a8a386a685a0856582a05240815380825081505310
private theorem box36653_0_gram144_checked : box36653_0_gram144.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram143_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram144_run (by decide +kernel)

private def box36653_0_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram143_right.bind (run row36653Orientation.signs 8 0xa083a340a085a083a0524380a386a685a2856582408182508150))).map Grid.toRows)
private def box36653_0_gram145_run0 : Option (Grid 11) := box36653_0_gram145_run0Rows.map Grid.ofRows
private theorem box36653_0_gram145_run0_eq : (box36653_0_gram143_right.bind (run row36653Orientation.signs 8 0xa083a340a085a083a0524380a386a685a2856582408182508150)) = box36653_0_gram145_run0 := by decide +kernel

private def box36653_0_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram145_run0.bind (run row36653Orientation.signs 5 0xa083a340a085a083a052))).map Grid.toRows)
private def box36653_0_gram145_run8 : Option (Grid 11) := box36653_0_gram145_run8Rows.map Grid.ofRows
private theorem box36653_0_gram145_run8_eq : (box36653_0_gram145_run0.bind (run row36653Orientation.signs 5 0xa083a340a085a083a052)) = box36653_0_gram145_run8 := by decide +kernel

private theorem box36653_0_gram145_run : box36653_0_gram143_right.bind (run row36653Orientation.signs 13 0xa083a340a085a083a0524380a386a685a2856582408182508150) = box36653_0_gram145_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa083a340a085a083a0524380a386a685a2856582408182508150 box36653_0_gram145_run0_eq (box36653_0_gram145_run8_eq)

def box36653_0_gram145 : Tree 11 := .close 13 0xa083a340a085a083a0524380a386a685a2856582408182508150
private theorem box36653_0_gram145_checked : box36653_0_gram145.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram143_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram145_run (by decide +kernel)

def box36653_0_gram143 : Tree 11 := .split 7 0xa08343804051a285318082508150 0 5 (155628454705762) box36653_0_gram144 box36653_0_gram145
private theorem box36653_0_gram143_checked : box36653_0_gram143.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram141_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram143_run box36653_0_gram143_left_eq box36653_0_gram143_right_eq box36653_0_gram144_checked box36653_0_gram145_checked

def box36653_0_gram141 : Tree 11 := .split 0 0x0 5 8 (-116609310415178) box36653_0_gram142 box36653_0_gram143
private theorem box36653_0_gram141_checked : box36653_0_gram141.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram137_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram141_run box36653_0_gram141_left_eq box36653_0_gram141_right_eq box36653_0_gram142_checked box36653_0_gram143_checked

def box36653_0_gram137 : Tree 11 := .split 1 0x2150 0 8 (64583784694397) box36653_0_gram138 box36653_0_gram141
private theorem box36653_0_gram137_checked : box36653_0_gram137.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram136_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram137_run box36653_0_gram137_left_eq box36653_0_gram137_right_eq box36653_0_gram138_checked box36653_0_gram141_checked

private theorem box36653_0_gram146_run : box36653_0_gram136_right.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram136_right :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram136_right

private def box36653_0_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram136_right 0 0 0 8 (64583784694397) false).map Grid.toRows)
private def box36653_0_gram146_left : Option (Grid 11) := box36653_0_gram146_leftRows.map Grid.ofRows
private theorem box36653_0_gram146_left_eq : splitChild? row36653Orientation.signs box36653_0_gram136_right 0 0 0 8 (64583784694397) false = box36653_0_gram146_left := by decide +kernel

private def box36653_0_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram136_right 0 0 0 8 (64583784694397) true).map Grid.toRows)
private def box36653_0_gram146_right : Option (Grid 11) := box36653_0_gram146_rightRows.map Grid.ofRows
private theorem box36653_0_gram146_right_eq : splitChild? row36653Orientation.signs box36653_0_gram136_right 0 0 0 8 (64583784694397) true = box36653_0_gram146_right := by decide +kernel

private def box36653_0_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram146_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_0_gram147_run0 : Option (Grid 11) := box36653_0_gram147_run0Rows.map Grid.ofRows
private theorem box36653_0_gram147_run0_eq : (box36653_0_gram146_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_0_gram147_run0 := by decide +kernel

private theorem box36653_0_gram147_run : box36653_0_gram146_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_0_gram147_run0 :=
  box36653_0_gram147_run0_eq

private def box36653_0_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram147_run0 0 0 5 8 (-116609310415178) false).map Grid.toRows)
private def box36653_0_gram147_left : Option (Grid 11) := box36653_0_gram147_leftRows.map Grid.ofRows
private theorem box36653_0_gram147_left_eq : splitChild? row36653Orientation.signs box36653_0_gram147_run0 0 0 5 8 (-116609310415178) false = box36653_0_gram147_left := by decide +kernel

private def box36653_0_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram147_run0 0 0 5 8 (-116609310415178) true).map Grid.toRows)
private def box36653_0_gram147_right : Option (Grid 11) := box36653_0_gram147_rightRows.map Grid.ofRows
private theorem box36653_0_gram147_right_eq : splitChild? row36653Orientation.signs box36653_0_gram147_run0 0 0 5 8 (-116609310415178) true = box36653_0_gram147_right := by decide +kernel

private def box36653_0_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram147_left.bind (run row36653Orientation.signs 8 0x6453438053606520541053a840866084a354405164a0438053606520541053a840a6a386a685a083605240516520541040a6a386a6856052405154806520a052605240515480531065a8a2853180))).map Grid.toRows)
private def box36653_0_gram148_run0 : Option (Grid 11) := box36653_0_gram148_run0Rows.map Grid.ofRows
private theorem box36653_0_gram148_run0_eq : (box36653_0_gram147_left.bind (run row36653Orientation.signs 8 0x6453438053606520541053a840866084a354405164a0438053606520541053a840a6a386a685a083605240516520541040a6a386a6856052405154806520a052605240515480531065a8a2853180)) = box36653_0_gram148_run0 := by decide +kernel

private def box36653_0_gram148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram148_run0.bind (run row36653Orientation.signs 8 0x6453438053606520541053a840866084a354405164a0438053606520541053a840a6a386a685a083605240516520541040a6a386a6856052405154806520))).map Grid.toRows)
private def box36653_0_gram148_run8 : Option (Grid 11) := box36653_0_gram148_run8Rows.map Grid.ofRows
private theorem box36653_0_gram148_run8_eq : (box36653_0_gram148_run0.bind (run row36653Orientation.signs 8 0x6453438053606520541053a840866084a354405164a0438053606520541053a840a6a386a685a083605240516520541040a6a386a6856052405154806520)) = box36653_0_gram148_run8 := by decide +kernel

private def box36653_0_gram148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram148_run8.bind (run row36653Orientation.signs 8 0x6453438053606520541053a840866084a354405164a0438053606520541053a840a6a386a685a083605240516520))).map Grid.toRows)
private def box36653_0_gram148_run16 : Option (Grid 11) := box36653_0_gram148_run16Rows.map Grid.ofRows
private theorem box36653_0_gram148_run16_eq : (box36653_0_gram148_run8.bind (run row36653Orientation.signs 8 0x6453438053606520541053a840866084a354405164a0438053606520541053a840a6a386a685a083605240516520)) = box36653_0_gram148_run16 := by decide +kernel

private def box36653_0_gram148_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram148_run16.bind (run row36653Orientation.signs 8 0x6453438053606520541053a840866084a354405164a04380536065205410))).map Grid.toRows)
private def box36653_0_gram148_run24 : Option (Grid 11) := box36653_0_gram148_run24Rows.map Grid.ofRows
private theorem box36653_0_gram148_run24_eq : (box36653_0_gram148_run16.bind (run row36653Orientation.signs 8 0x6453438053606520541053a840866084a354405164a04380536065205410)) = box36653_0_gram148_run24 := by decide +kernel

private def box36653_0_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram148_run24.bind (run row36653Orientation.signs 7 0x6453438053606520541053a84086))).map Grid.toRows)
private def box36653_0_gram148_run32 : Option (Grid 11) := box36653_0_gram148_run32Rows.map Grid.ofRows
private theorem box36653_0_gram148_run32_eq : (box36653_0_gram148_run24.bind (run row36653Orientation.signs 7 0x6453438053606520541053a84086)) = box36653_0_gram148_run32 := by decide +kernel

private theorem box36653_0_gram148_run : box36653_0_gram147_left.bind (run row36653Orientation.signs 39 0x6453438053606520541053a840866084a354405164a0438053606520541053a840a6a386a685a083605240516520541040a6a386a6856052405154806520a052605240515480531065a8a2853180) = box36653_0_gram148_run32 :=
  run_from_eq row36653Orientation.signs 8 31 0x6453438053606520541053a840866084a354405164a0438053606520541053a840a6a386a685a083605240516520541040a6a386a6856052405154806520a052605240515480531065a8a2853180 box36653_0_gram148_run0_eq (run_from_eq row36653Orientation.signs 8 23 0x6453438053606520541053a840866084a354405164a0438053606520541053a840a6a386a685a083605240516520541040a6a386a6856052405154806520 box36653_0_gram148_run8_eq (run_from_eq row36653Orientation.signs 8 15 0x6453438053606520541053a840866084a354405164a0438053606520541053a840a6a386a685a083605240516520 box36653_0_gram148_run16_eq (run_from_eq row36653Orientation.signs 8 7 0x6453438053606520541053a840866084a354405164a04380536065205410 box36653_0_gram148_run24_eq (box36653_0_gram148_run32_eq))))

def box36653_0_gram148 : Tree 11 := .close 39 0x6453438053606520541053a840866084a354405164a0438053606520541053a840a6a386a685a083605240516520541040a6a386a6856052405154806520a052605240515480531065a8a2853180
private theorem box36653_0_gram148_checked : box36653_0_gram148.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram147_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram148_run (by decide +kernel)

private def box36653_0_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram147_right.bind (run row36653Orientation.signs 2 0x31808150))).map Grid.toRows)
private def box36653_0_gram149_run0 : Option (Grid 11) := box36653_0_gram149_run0Rows.map Grid.ofRows
private theorem box36653_0_gram149_run0_eq : (box36653_0_gram147_right.bind (run row36653Orientation.signs 2 0x31808150)) = box36653_0_gram149_run0 := by decide +kernel

private theorem box36653_0_gram149_run : box36653_0_gram147_right.bind (run row36653Orientation.signs 2 0x31808150) = box36653_0_gram149_run0 :=
  box36653_0_gram149_run0_eq

private def box36653_0_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram149_run0 0 0 0 5 (181641217566152) false).map Grid.toRows)
private def box36653_0_gram149_left : Option (Grid 11) := box36653_0_gram149_leftRows.map Grid.ofRows
private theorem box36653_0_gram149_left_eq : splitChild? row36653Orientation.signs box36653_0_gram149_run0 0 0 0 5 (181641217566152) false = box36653_0_gram149_left := by decide +kernel

private def box36653_0_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram149_run0 0 0 0 5 (181641217566152) true).map Grid.toRows)
private def box36653_0_gram149_right : Option (Grid 11) := box36653_0_gram149_rightRows.map Grid.ofRows
private theorem box36653_0_gram149_right_eq : splitChild? row36653Orientation.signs box36653_0_gram149_run0 0 0 0 5 (181641217566152) true = box36653_0_gram149_right := by decide +kernel

private def box36653_0_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram149_left.bind (run row36653Orientation.signs 8 0x853053a8a365a6856582538082505310))).map Grid.toRows)
private def box36653_0_gram150_run0 : Option (Grid 11) := box36653_0_gram150_run0Rows.map Grid.ofRows
private theorem box36653_0_gram150_run0_eq : (box36653_0_gram149_left.bind (run row36653Orientation.signs 8 0x853053a8a365a6856582538082505310)) = box36653_0_gram150_run0 := by decide +kernel

private theorem box36653_0_gram150_run : box36653_0_gram149_left.bind (run row36653Orientation.signs 8 0x853053a8a365a6856582538082505310) = box36653_0_gram150_run0 :=
  box36653_0_gram150_run0_eq

def box36653_0_gram150 : Tree 11 := .close 8 0x853053a8a365a6856582538082505310
private theorem box36653_0_gram150_checked : box36653_0_gram150.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram149_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram150_run (by decide +kernel)

private def box36653_0_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram149_right.bind (run row36653Orientation.signs 8 0x6321316061203210316560a46184816264a0612053a8a085a36560a46184a083a0526052531064a8a386a685a28565823180825081502150))).map Grid.toRows)
private def box36653_0_gram151_run0 : Option (Grid 11) := box36653_0_gram151_run0Rows.map Grid.ofRows
private theorem box36653_0_gram151_run0_eq : (box36653_0_gram149_right.bind (run row36653Orientation.signs 8 0x6321316061203210316560a46184816264a0612053a8a085a36560a46184a083a0526052531064a8a386a685a28565823180825081502150)) = box36653_0_gram151_run0 := by decide +kernel

private def box36653_0_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram151_run0.bind (run row36653Orientation.signs 8 0x6321316061203210316560a46184816264a0612053a8a085a36560a46184a083a0526052531064a8))).map Grid.toRows)
private def box36653_0_gram151_run8 : Option (Grid 11) := box36653_0_gram151_run8Rows.map Grid.ofRows
private theorem box36653_0_gram151_run8_eq : (box36653_0_gram151_run0.bind (run row36653Orientation.signs 8 0x6321316061203210316560a46184816264a0612053a8a085a36560a46184a083a0526052531064a8)) = box36653_0_gram151_run8 := by decide +kernel

private def box36653_0_gram151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram151_run8.bind (run row36653Orientation.signs 8 0x6321316061203210316560a46184816264a0612053a8a085))).map Grid.toRows)
private def box36653_0_gram151_run16 : Option (Grid 11) := box36653_0_gram151_run16Rows.map Grid.ofRows
private theorem box36653_0_gram151_run16_eq : (box36653_0_gram151_run8.bind (run row36653Orientation.signs 8 0x6321316061203210316560a46184816264a0612053a8a085)) = box36653_0_gram151_run16 := by decide +kernel

private def box36653_0_gram151_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram151_run16.bind (run row36653Orientation.signs 4 0x6321316061203210))).map Grid.toRows)
private def box36653_0_gram151_run24 : Option (Grid 11) := box36653_0_gram151_run24Rows.map Grid.ofRows
private theorem box36653_0_gram151_run24_eq : (box36653_0_gram151_run16.bind (run row36653Orientation.signs 4 0x6321316061203210)) = box36653_0_gram151_run24 := by decide +kernel

private theorem box36653_0_gram151_run : box36653_0_gram149_right.bind (run row36653Orientation.signs 28 0x6321316061203210316560a46184816264a0612053a8a085a36560a46184a083a0526052531064a8a386a685a28565823180825081502150) = box36653_0_gram151_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x6321316061203210316560a46184816264a0612053a8a085a36560a46184a083a0526052531064a8a386a685a28565823180825081502150 box36653_0_gram151_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x6321316061203210316560a46184816264a0612053a8a085a36560a46184a083a0526052531064a8 box36653_0_gram151_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x6321316061203210316560a46184816264a0612053a8a085 box36653_0_gram151_run16_eq (box36653_0_gram151_run24_eq)))

def box36653_0_gram151 : Tree 11 := .close 28 0x6321316061203210316560a46184816264a0612053a8a085a36560a46184a083a0526052531064a8a386a685a28565823180825081502150
private theorem box36653_0_gram151_checked : box36653_0_gram151.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram149_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram151_run (by decide +kernel)

def box36653_0_gram149 : Tree 11 := .split 2 0x31808150 0 5 (181641217566152) box36653_0_gram150 box36653_0_gram151
private theorem box36653_0_gram149_checked : box36653_0_gram149.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram147_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram149_run box36653_0_gram149_left_eq box36653_0_gram149_right_eq box36653_0_gram150_checked box36653_0_gram151_checked

def box36653_0_gram147 : Tree 11 := .split 1 0xa083 5 8 (-116609310415178) box36653_0_gram148 box36653_0_gram149
private theorem box36653_0_gram147_checked : box36653_0_gram147.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram146_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram147_run box36653_0_gram147_left_eq box36653_0_gram147_right_eq box36653_0_gram148_checked box36653_0_gram149_checked

private theorem box36653_0_gram152_run : box36653_0_gram146_right.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram146_right :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram146_right

private def box36653_0_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram146_right 0 0 5 8 (-116609310415178) false).map Grid.toRows)
private def box36653_0_gram152_left : Option (Grid 11) := box36653_0_gram152_leftRows.map Grid.ofRows
private theorem box36653_0_gram152_left_eq : splitChild? row36653Orientation.signs box36653_0_gram146_right 0 0 5 8 (-116609310415178) false = box36653_0_gram152_left := by decide +kernel

private def box36653_0_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram146_right 0 0 5 8 (-116609310415178) true).map Grid.toRows)
private def box36653_0_gram152_right : Option (Grid 11) := box36653_0_gram152_rightRows.map Grid.ofRows
private theorem box36653_0_gram152_right_eq : splitChild? row36653Orientation.signs box36653_0_gram146_right 0 0 5 8 (-116609310415178) true = box36653_0_gram152_right := by decide +kernel

private def box36653_0_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram152_left.bind (run row36653Orientation.signs 8 0x408660844063605243806430652065a843a640a6a685a083a6436052405154804380652065a8a643a052605240515480438065a8a28540515480))).map Grid.toRows)
private def box36653_0_gram153_run0 : Option (Grid 11) := box36653_0_gram153_run0Rows.map Grid.ofRows
private theorem box36653_0_gram153_run0_eq : (box36653_0_gram152_left.bind (run row36653Orientation.signs 8 0x408660844063605243806430652065a843a640a6a685a083a6436052405154804380652065a8a643a052605240515480438065a8a28540515480)) = box36653_0_gram153_run0 := by decide +kernel

private def box36653_0_gram153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram153_run0.bind (run row36653Orientation.signs 8 0x408660844063605243806430652065a843a640a6a685a083a6436052405154804380652065a8a643a052))).map Grid.toRows)
private def box36653_0_gram153_run8 : Option (Grid 11) := box36653_0_gram153_run8Rows.map Grid.ofRows
private theorem box36653_0_gram153_run8_eq : (box36653_0_gram153_run0.bind (run row36653Orientation.signs 8 0x408660844063605243806430652065a843a640a6a685a083a6436052405154804380652065a8a643a052)) = box36653_0_gram153_run8 := by decide +kernel

private def box36653_0_gram153_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram153_run8.bind (run row36653Orientation.signs 8 0x408660844063605243806430652065a843a640a6a685a083a643))).map Grid.toRows)
private def box36653_0_gram153_run16 : Option (Grid 11) := box36653_0_gram153_run16Rows.map Grid.ofRows
private theorem box36653_0_gram153_run16_eq : (box36653_0_gram153_run8.bind (run row36653Orientation.signs 8 0x408660844063605243806430652065a843a640a6a685a083a643)) = box36653_0_gram153_run16 := by decide +kernel

private def box36653_0_gram153_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram153_run16.bind (run row36653Orientation.signs 5 0x40866084406360524380))).map Grid.toRows)
private def box36653_0_gram153_run24 : Option (Grid 11) := box36653_0_gram153_run24Rows.map Grid.ofRows
private theorem box36653_0_gram153_run24_eq : (box36653_0_gram153_run16.bind (run row36653Orientation.signs 5 0x40866084406360524380)) = box36653_0_gram153_run24 := by decide +kernel

private theorem box36653_0_gram153_run : box36653_0_gram152_left.bind (run row36653Orientation.signs 29 0x408660844063605243806430652065a843a640a6a685a083a6436052405154804380652065a8a643a052605240515480438065a8a28540515480) = box36653_0_gram153_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x408660844063605243806430652065a843a640a6a685a083a6436052405154804380652065a8a643a052605240515480438065a8a28540515480 box36653_0_gram153_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x408660844063605243806430652065a843a640a6a685a083a6436052405154804380652065a8a643a052 box36653_0_gram153_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x408660844063605243806430652065a843a640a6a685a083a643 box36653_0_gram153_run16_eq (box36653_0_gram153_run24_eq)))

def box36653_0_gram153 : Tree 11 := .close 29 0x408660844063605243806430652065a843a640a6a685a083a6436052405154804380652065a8a643a052605240515480438065a8a28540515480
private theorem box36653_0_gram153_checked : box36653_0_gram153.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram152_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram153_run (by decide +kernel)

private theorem box36653_0_gram154_run : box36653_0_gram152_right.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram152_right :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram152_right

private def box36653_0_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram152_right 0 0 0 5 (181641217566152) false).map Grid.toRows)
private def box36653_0_gram154_left : Option (Grid 11) := box36653_0_gram154_leftRows.map Grid.ofRows
private theorem box36653_0_gram154_left_eq : splitChild? row36653Orientation.signs box36653_0_gram152_right 0 0 0 5 (181641217566152) false = box36653_0_gram154_left := by decide +kernel

private def box36653_0_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram152_right 0 0 0 5 (181641217566152) true).map Grid.toRows)
private def box36653_0_gram154_right : Option (Grid 11) := box36653_0_gram154_rightRows.map Grid.ofRows
private theorem box36653_0_gram154_right_eq : splitChild? row36653Orientation.signs box36653_0_gram152_right 0 0 0 5 (181641217566152) true = box36653_0_gram154_right := by decide +kernel

private def box36653_0_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram154_left.bind (run row36653Orientation.signs 8 0x61204051548053103210318081502150))).map Grid.toRows)
private def box36653_0_gram155_run0 : Option (Grid 11) := box36653_0_gram155_run0Rows.map Grid.ofRows
private theorem box36653_0_gram155_run0_eq : (box36653_0_gram154_left.bind (run row36653Orientation.signs 8 0x61204051548053103210318081502150)) = box36653_0_gram155_run0 := by decide +kernel

private theorem box36653_0_gram155_run : box36653_0_gram154_left.bind (run row36653Orientation.signs 8 0x61204051548053103210318081502150) = box36653_0_gram155_run0 :=
  box36653_0_gram155_run0_eq

private def box36653_0_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram155_run0 0 0 0 8 (77590166124592) false).map Grid.toRows)
private def box36653_0_gram155_left : Option (Grid 11) := box36653_0_gram155_leftRows.map Grid.ofRows
private theorem box36653_0_gram155_left_eq : splitChild? row36653Orientation.signs box36653_0_gram155_run0 0 0 0 8 (77590166124592) false = box36653_0_gram155_left := by decide +kernel

private def box36653_0_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram155_run0 0 0 0 8 (77590166124592) true).map Grid.toRows)
private def box36653_0_gram155_right : Option (Grid 11) := box36653_0_gram155_rightRows.map Grid.ofRows
private theorem box36653_0_gram155_right_eq : splitChild? row36653Orientation.signs box36653_0_gram155_run0 0 0 0 8 (77590166124592) true = box36653_0_gram155_right := by decide +kernel

private def box36653_0_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram155_left.bind (run row36653Orientation.signs 8 0x316261323261612032106184645365826032548053804380318082508150))).map Grid.toRows)
private def box36653_0_gram156_run0 : Option (Grid 11) := box36653_0_gram156_run0Rows.map Grid.ofRows
private theorem box36653_0_gram156_run0_eq : (box36653_0_gram155_left.bind (run row36653Orientation.signs 8 0x316261323261612032106184645365826032548053804380318082508150)) = box36653_0_gram156_run0 := by decide +kernel

private def box36653_0_gram156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram156_run0.bind (run row36653Orientation.signs 7 0x3162613232616120321061846453))).map Grid.toRows)
private def box36653_0_gram156_run8 : Option (Grid 11) := box36653_0_gram156_run8Rows.map Grid.ofRows
private theorem box36653_0_gram156_run8_eq : (box36653_0_gram156_run0.bind (run row36653Orientation.signs 7 0x3162613232616120321061846453)) = box36653_0_gram156_run8 := by decide +kernel

private theorem box36653_0_gram156_run : box36653_0_gram155_left.bind (run row36653Orientation.signs 15 0x316261323261612032106184645365826032548053804380318082508150) = box36653_0_gram156_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x316261323261612032106184645365826032548053804380318082508150 box36653_0_gram156_run0_eq (box36653_0_gram156_run8_eq)

def box36653_0_gram156 : Tree 11 := .close 15 0x316261323261612032106184645365826032548053804380318082508150
private theorem box36653_0_gram156_checked : box36653_0_gram156.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram155_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram156_run (by decide +kernel)

private def box36653_0_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram155_right.bind (run row36653Orientation.signs 8 0x1084406381626152605282416531438053a84286a384618464536582408142315480538043803180825081504210))).map Grid.toRows)
private def box36653_0_gram157_run0 : Option (Grid 11) := box36653_0_gram157_run0Rows.map Grid.ofRows
private theorem box36653_0_gram157_run0_eq : (box36653_0_gram155_right.bind (run row36653Orientation.signs 8 0x1084406381626152605282416531438053a84286a384618464536582408142315480538043803180825081504210)) = box36653_0_gram157_run0 := by decide +kernel

private def box36653_0_gram157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram157_run0.bind (run row36653Orientation.signs 8 0x1084406381626152605282416531438053a84286a3846184645365824081))).map Grid.toRows)
private def box36653_0_gram157_run8 : Option (Grid 11) := box36653_0_gram157_run8Rows.map Grid.ofRows
private theorem box36653_0_gram157_run8_eq : (box36653_0_gram157_run0.bind (run row36653Orientation.signs 8 0x1084406381626152605282416531438053a84286a3846184645365824081)) = box36653_0_gram157_run8 := by decide +kernel

private def box36653_0_gram157_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram157_run8.bind (run row36653Orientation.signs 7 0x1084406381626152605282416531))).map Grid.toRows)
private def box36653_0_gram157_run16 : Option (Grid 11) := box36653_0_gram157_run16Rows.map Grid.ofRows
private theorem box36653_0_gram157_run16_eq : (box36653_0_gram157_run8.bind (run row36653Orientation.signs 7 0x1084406381626152605282416531)) = box36653_0_gram157_run16 := by decide +kernel

private theorem box36653_0_gram157_run : box36653_0_gram155_right.bind (run row36653Orientation.signs 23 0x1084406381626152605282416531438053a84286a384618464536582408142315480538043803180825081504210) = box36653_0_gram157_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x1084406381626152605282416531438053a84286a384618464536582408142315480538043803180825081504210 box36653_0_gram157_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x1084406381626152605282416531438053a84286a3846184645365824081 box36653_0_gram157_run8_eq (box36653_0_gram157_run16_eq))

def box36653_0_gram157 : Tree 11 := .close 23 0x1084406381626152605282416531438053a84286a384618464536582408142315480538043803180825081504210
private theorem box36653_0_gram157_checked : box36653_0_gram157.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram155_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram157_run (by decide +kernel)

def box36653_0_gram155 : Tree 11 := .split 8 0x61204051548053103210318081502150 0 8 (77590166124592) box36653_0_gram156 box36653_0_gram157
private theorem box36653_0_gram155_checked : box36653_0_gram155.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram154_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram155_run box36653_0_gram155_left_eq box36653_0_gram155_right_eq box36653_0_gram156_checked box36653_0_gram157_checked

private def box36653_0_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram154_right.bind (run row36653Orientation.signs 8 0x40515480326053206120603240515480321040515480318081502150))).map Grid.toRows)
private def box36653_0_gram158_run0 : Option (Grid 11) := box36653_0_gram158_run0Rows.map Grid.ofRows
private theorem box36653_0_gram158_run0_eq : (box36653_0_gram154_right.bind (run row36653Orientation.signs 8 0x40515480326053206120603240515480321040515480318081502150)) = box36653_0_gram158_run0 := by decide +kernel

private def box36653_0_gram158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram158_run0.bind (run row36653Orientation.signs 6 0x405154803260532061206032))).map Grid.toRows)
private def box36653_0_gram158_run8 : Option (Grid 11) := box36653_0_gram158_run8Rows.map Grid.ofRows
private theorem box36653_0_gram158_run8_eq : (box36653_0_gram158_run0.bind (run row36653Orientation.signs 6 0x405154803260532061206032)) = box36653_0_gram158_run8 := by decide +kernel

private theorem box36653_0_gram158_run : box36653_0_gram154_right.bind (run row36653Orientation.signs 14 0x40515480326053206120603240515480321040515480318081502150) = box36653_0_gram158_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x40515480326053206120603240515480321040515480318081502150 box36653_0_gram158_run0_eq (box36653_0_gram158_run8_eq)

private def box36653_0_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram158_run8 0 0 0 8 (77590166124592) false).map Grid.toRows)
private def box36653_0_gram158_left : Option (Grid 11) := box36653_0_gram158_leftRows.map Grid.ofRows
private theorem box36653_0_gram158_left_eq : splitChild? row36653Orientation.signs box36653_0_gram158_run8 0 0 0 8 (77590166124592) false = box36653_0_gram158_left := by decide +kernel

private def box36653_0_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram158_run8 0 0 0 8 (77590166124592) true).map Grid.toRows)
private def box36653_0_gram158_right : Option (Grid 11) := box36653_0_gram158_rightRows.map Grid.ofRows
private theorem box36653_0_gram158_right_eq : splitChild? row36653Orientation.signs box36653_0_gram158_run8 0 0 0 8 (77590166124592) true = box36653_0_gram158_right := by decide +kernel

private def box36653_0_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram158_left.bind (run row36653Orientation.signs 8 0x803282613261824142313260612042866184603232616431438061846483408143803180825081504210))).map Grid.toRows)
private def box36653_0_gram159_run0 : Option (Grid 11) := box36653_0_gram159_run0Rows.map Grid.ofRows
private theorem box36653_0_gram159_run0_eq : (box36653_0_gram158_left.bind (run row36653Orientation.signs 8 0x803282613261824142313260612042866184603232616431438061846483408143803180825081504210)) = box36653_0_gram159_run0 := by decide +kernel

private def box36653_0_gram159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram159_run0.bind (run row36653Orientation.signs 8 0x8032826132618241423132606120428661846032326164314380))).map Grid.toRows)
private def box36653_0_gram159_run8 : Option (Grid 11) := box36653_0_gram159_run8Rows.map Grid.ofRows
private theorem box36653_0_gram159_run8_eq : (box36653_0_gram159_run0.bind (run row36653Orientation.signs 8 0x8032826132618241423132606120428661846032326164314380)) = box36653_0_gram159_run8 := by decide +kernel

private def box36653_0_gram159_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram159_run8.bind (run row36653Orientation.signs 5 0x80328261326182414231))).map Grid.toRows)
private def box36653_0_gram159_run16 : Option (Grid 11) := box36653_0_gram159_run16Rows.map Grid.ofRows
private theorem box36653_0_gram159_run16_eq : (box36653_0_gram159_run8.bind (run row36653Orientation.signs 5 0x80328261326182414231)) = box36653_0_gram159_run16 := by decide +kernel

private theorem box36653_0_gram159_run : box36653_0_gram158_left.bind (run row36653Orientation.signs 21 0x803282613261824142313260612042866184603232616431438061846483408143803180825081504210) = box36653_0_gram159_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x803282613261824142313260612042866184603232616431438061846483408143803180825081504210 box36653_0_gram159_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x8032826132618241423132606120428661846032326164314380 box36653_0_gram159_run8_eq (box36653_0_gram159_run16_eq))

def box36653_0_gram159 : Tree 11 := .close 21 0x803282613261824142313260612042866184603232616431438061846483408143803180825081504210
private theorem box36653_0_gram159_checked : box36653_0_gram159.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram158_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram159_run (by decide +kernel)

private def box36653_0_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram158_right.bind (run row36653Orientation.signs 8 0x40864063605265316431438053a86184a3546453405154315380438031808150))).map Grid.toRows)
private def box36653_0_gram160_run0 : Option (Grid 11) := box36653_0_gram160_run0Rows.map Grid.ofRows
private theorem box36653_0_gram160_run0_eq : (box36653_0_gram158_right.bind (run row36653Orientation.signs 8 0x40864063605265316431438053a86184a3546453405154315380438031808150)) = box36653_0_gram160_run0 := by decide +kernel

private def box36653_0_gram160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram160_run0.bind (run row36653Orientation.signs 8 0x40864063605265316431438053a86184))).map Grid.toRows)
private def box36653_0_gram160_run8 : Option (Grid 11) := box36653_0_gram160_run8Rows.map Grid.ofRows
private theorem box36653_0_gram160_run8_eq : (box36653_0_gram160_run0.bind (run row36653Orientation.signs 8 0x40864063605265316431438053a86184)) = box36653_0_gram160_run8 := by decide +kernel

private theorem box36653_0_gram160_run : box36653_0_gram158_right.bind (run row36653Orientation.signs 16 0x40864063605265316431438053a86184a3546453405154315380438031808150) = box36653_0_gram160_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x40864063605265316431438053a86184a3546453405154315380438031808150 box36653_0_gram160_run0_eq (box36653_0_gram160_run8_eq)

def box36653_0_gram160 : Tree 11 := .close 16 0x40864063605265316431438053a86184a3546453405154315380438031808150
private theorem box36653_0_gram160_checked : box36653_0_gram160.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram158_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram160_run (by decide +kernel)

def box36653_0_gram158 : Tree 11 := .split 14 0x40515480326053206120603240515480321040515480318081502150 0 8 (77590166124592) box36653_0_gram159 box36653_0_gram160
private theorem box36653_0_gram158_checked : box36653_0_gram158.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram154_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram158_run box36653_0_gram158_left_eq box36653_0_gram158_right_eq box36653_0_gram159_checked box36653_0_gram160_checked

def box36653_0_gram154 : Tree 11 := .split 0 0x0 0 5 (181641217566152) box36653_0_gram155 box36653_0_gram158
private theorem box36653_0_gram154_checked : box36653_0_gram154.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram152_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram154_run box36653_0_gram154_left_eq box36653_0_gram154_right_eq box36653_0_gram155_checked box36653_0_gram158_checked

def box36653_0_gram152 : Tree 11 := .split 0 0x0 5 8 (-116609310415178) box36653_0_gram153 box36653_0_gram154
private theorem box36653_0_gram152_checked : box36653_0_gram152.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram146_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram152_run box36653_0_gram152_left_eq box36653_0_gram152_right_eq box36653_0_gram153_checked box36653_0_gram154_checked

def box36653_0_gram146 : Tree 11 := .split 0 0x0 0 8 (64583784694397) box36653_0_gram147 box36653_0_gram152
private theorem box36653_0_gram146_checked : box36653_0_gram146.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram136_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram146_run box36653_0_gram146_left_eq box36653_0_gram146_right_eq box36653_0_gram147_checked box36653_0_gram152_checked

def box36653_0_gram136 : Tree 11 := .split 0 0x0 0 5 (168634836135957) box36653_0_gram137 box36653_0_gram146
private theorem box36653_0_gram136_checked : box36653_0_gram136.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram132_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram136_run box36653_0_gram136_left_eq box36653_0_gram136_right_eq box36653_0_gram137_checked box36653_0_gram146_checked

def box36653_0_gram132 : Tree 11 := .split 0 0x0 5 8 (-142622073275568) box36653_0_gram133 box36653_0_gram136
private theorem box36653_0_gram132_checked : box36653_0_gram132.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram122_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram132_run box36653_0_gram132_left_eq box36653_0_gram132_right_eq box36653_0_gram133_checked box36653_0_gram136_checked

def box36653_0_gram122 : Tree 11 := .split 1 0x4051 0 8 (38571021834007) box36653_0_gram123 box36653_0_gram132
private theorem box36653_0_gram122_checked : box36653_0_gram122.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram98_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram122_run box36653_0_gram122_left_eq box36653_0_gram122_right_eq box36653_0_gram123_checked box36653_0_gram132_checked

def box36653_0_gram98 : Tree 11 := .split 0 0x0 0 5 (142622073275567) box36653_0_gram99 box36653_0_gram122
theorem box36653_0_gram98_checked : box36653_0_gram98.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram97_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram98_run box36653_0_gram98_left_eq box36653_0_gram98_right_eq box36653_0_gram99_checked box36653_0_gram122_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

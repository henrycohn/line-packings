module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box03.Bounds

/-! # Gram checks for row 36653 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_3_gram235_run : box36653_3_gram234_left.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram234_left :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram234_left

private def box36653_3_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram234_left 0 0 0 5 (144482044541165) false).map Grid.toRows)
private def box36653_3_gram235_left : Option (Grid 11) := box36653_3_gram235_leftRows.map Grid.ofRows
private theorem box36653_3_gram235_left_eq : splitChild? row36653Orientation.signs box36653_3_gram234_left 0 0 0 5 (144482044541165) false = box36653_3_gram235_left := by decide +kernel

private def box36653_3_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram234_left 0 0 0 5 (144482044541165) true).map Grid.toRows)
private def box36653_3_gram235_right : Option (Grid 11) := box36653_3_gram235_rightRows.map Grid.ofRows
private theorem box36653_3_gram235_right_eq : splitChild? row36653Orientation.signs box36653_3_gram234_left 0 0 0 5 (144482044541165) true = box36653_3_gram235_right := by decide +kernel

private def box36653_3_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram235_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_3_gram236_run0 : Option (Grid 11) := box36653_3_gram236_run0Rows.map Grid.ofRows
private theorem box36653_3_gram236_run0_eq : (box36653_3_gram235_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_3_gram236_run0 := by decide +kernel

private theorem box36653_3_gram236_run : box36653_3_gram235_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_3_gram236_run0 :=
  box36653_3_gram236_run0_eq

private def box36653_3_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram236_run0 0 0 0 8 (144482044541165) false).map Grid.toRows)
private def box36653_3_gram236_left : Option (Grid 11) := box36653_3_gram236_leftRows.map Grid.ofRows
private theorem box36653_3_gram236_left_eq : splitChild? row36653Orientation.signs box36653_3_gram236_run0 0 0 0 8 (144482044541165) false = box36653_3_gram236_left := by decide +kernel

private def box36653_3_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram236_run0 0 0 0 8 (144482044541165) true).map Grid.toRows)
private def box36653_3_gram236_right : Option (Grid 11) := box36653_3_gram236_rightRows.map Grid.ofRows
private theorem box36653_3_gram236_right_eq : splitChild? row36653Orientation.signs box36653_3_gram236_run0 0 0 0 8 (144482044541165) true = box36653_3_gram236_right := by decide +kernel

private def box36653_3_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram236_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_3_gram237_run0 : Option (Grid 11) := box36653_3_gram237_run0Rows.map Grid.ofRows
private theorem box36653_3_gram237_run0_eq : (box36653_3_gram236_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_3_gram237_run0 := by decide +kernel

private theorem box36653_3_gram237_run : box36653_3_gram236_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_3_gram237_run0 :=
  box36653_3_gram237_run0_eq

private def box36653_3_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram237_run0 0 0 5 8 (-144482044541166) false).map Grid.toRows)
private def box36653_3_gram237_left : Option (Grid 11) := box36653_3_gram237_leftRows.map Grid.ofRows
private theorem box36653_3_gram237_left_eq : splitChild? row36653Orientation.signs box36653_3_gram237_run0 0 0 5 8 (-144482044541166) false = box36653_3_gram237_left := by decide +kernel

private def box36653_3_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram237_run0 0 0 5 8 (-144482044541166) true).map Grid.toRows)
private def box36653_3_gram237_right : Option (Grid 11) := box36653_3_gram237_rightRows.map Grid.ofRows
private theorem box36653_3_gram237_right_eq : splitChild? row36653Orientation.signs box36653_3_gram237_run0 0 0 5 8 (-144482044541166) true = box36653_3_gram237_right := by decide +kernel

private def box36653_3_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram237_left.bind (run row36653Orientation.signs 8 0xa0523260a685a285a154605265a854a853a882a5))).map Grid.toRows)
private def box36653_3_gram238_run0 : Option (Grid 11) := box36653_3_gram238_run0Rows.map Grid.ofRows
private theorem box36653_3_gram238_run0_eq : (box36653_3_gram237_left.bind (run row36653Orientation.signs 8 0xa0523260a685a285a154605265a854a853a882a5)) = box36653_3_gram238_run0 := by decide +kernel

private def box36653_3_gram238_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram238_run0.bind (run row36653Orientation.signs 2 0xa0523260))).map Grid.toRows)
private def box36653_3_gram238_run8 : Option (Grid 11) := box36653_3_gram238_run8Rows.map Grid.ofRows
private theorem box36653_3_gram238_run8_eq : (box36653_3_gram238_run0.bind (run row36653Orientation.signs 2 0xa0523260)) = box36653_3_gram238_run8 := by decide +kernel

private theorem box36653_3_gram238_run : box36653_3_gram237_left.bind (run row36653Orientation.signs 10 0xa0523260a685a285a154605265a854a853a882a5) = box36653_3_gram238_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa0523260a685a285a154605265a854a853a882a5 box36653_3_gram238_run0_eq (box36653_3_gram238_run8_eq)

private def box36653_3_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram238_run8 0 0 0 5 (118754469714581) false).map Grid.toRows)
private def box36653_3_gram238_left : Option (Grid 11) := box36653_3_gram238_leftRows.map Grid.ofRows
private theorem box36653_3_gram238_left_eq : splitChild? row36653Orientation.signs box36653_3_gram238_run8 0 0 0 5 (118754469714581) false = box36653_3_gram238_left := by decide +kernel

private def box36653_3_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram238_run8 0 0 0 5 (118754469714581) true).map Grid.toRows)
private def box36653_3_gram238_right : Option (Grid 11) := box36653_3_gram238_rightRows.map Grid.ofRows
private theorem box36653_3_gram238_right_eq : splitChild? row36653Orientation.signs box36653_3_gram238_run8 0 0 0 5 (118754469714581) true = box36653_3_gram238_right := by decide +kernel

private def box36653_3_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram238_left.bind (run row36653Orientation.signs 8 0x64a0a052a28582104251405181502150))).map Grid.toRows)
private def box36653_3_gram239_run0 : Option (Grid 11) := box36653_3_gram239_run0Rows.map Grid.ofRows
private theorem box36653_3_gram239_run0_eq : (box36653_3_gram238_left.bind (run row36653Orientation.signs 8 0x64a0a052a28582104251405181502150)) = box36653_3_gram239_run0 := by decide +kernel

private theorem box36653_3_gram239_run : box36653_3_gram238_left.bind (run row36653Orientation.signs 8 0x64a0a052a28582104251405181502150) = box36653_3_gram239_run0 :=
  box36653_3_gram239_run0_eq

private def box36653_3_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram239_run0 0 0 0 8 (118754469714581) false).map Grid.toRows)
private def box36653_3_gram239_left : Option (Grid 11) := box36653_3_gram239_leftRows.map Grid.ofRows
private theorem box36653_3_gram239_left_eq : splitChild? row36653Orientation.signs box36653_3_gram239_run0 0 0 0 8 (118754469714581) false = box36653_3_gram239_left := by decide +kernel

private def box36653_3_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram239_run0 0 0 0 8 (118754469714581) true).map Grid.toRows)
private def box36653_3_gram239_right : Option (Grid 11) := box36653_3_gram239_rightRows.map Grid.ofRows
private theorem box36653_3_gram239_right_eq : splitChild? row36653Orientation.signs box36653_3_gram239_run0 0 0 0 8 (118754469714581) true = box36653_3_gram239_right := by decide +kernel

private def box36653_3_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram239_left.bind (run row36653Orientation.signs 8 0xa083a051a360a150a120a083a3424286a285a054a05264a08210a285a083438081508210))).map Grid.toRows)
private def box36653_3_gram240_run0 : Option (Grid 11) := box36653_3_gram240_run0Rows.map Grid.ofRows
private theorem box36653_3_gram240_run0_eq : (box36653_3_gram239_left.bind (run row36653Orientation.signs 8 0xa083a051a360a150a120a083a3424286a285a054a05264a08210a285a083438081508210)) = box36653_3_gram240_run0 := by decide +kernel

private def box36653_3_gram240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram240_run0.bind (run row36653Orientation.signs 8 0xa083a051a360a150a120a083a3424286a285a054))).map Grid.toRows)
private def box36653_3_gram240_run8 : Option (Grid 11) := box36653_3_gram240_run8Rows.map Grid.ofRows
private theorem box36653_3_gram240_run8_eq : (box36653_3_gram240_run0.bind (run row36653Orientation.signs 8 0xa083a051a360a150a120a083a3424286a285a054)) = box36653_3_gram240_run8 := by decide +kernel

private def box36653_3_gram240_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram240_run8.bind (run row36653Orientation.signs 2 0xa083a051))).map Grid.toRows)
private def box36653_3_gram240_run16 : Option (Grid 11) := box36653_3_gram240_run16Rows.map Grid.ofRows
private theorem box36653_3_gram240_run16_eq : (box36653_3_gram240_run8.bind (run row36653Orientation.signs 2 0xa083a051)) = box36653_3_gram240_run16 := by decide +kernel

private theorem box36653_3_gram240_run : box36653_3_gram239_left.bind (run row36653Orientation.signs 18 0xa083a051a360a150a120a083a3424286a285a054a05264a08210a285a083438081508210) = box36653_3_gram240_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0xa083a051a360a150a120a083a3424286a285a054a05264a08210a285a083438081508210 box36653_3_gram240_run0_eq (run_from_eq row36653Orientation.signs 8 2 0xa083a051a360a150a120a083a3424286a285a054 box36653_3_gram240_run8_eq (box36653_3_gram240_run16_eq))

def box36653_3_gram240 : Tree 11 := .close 18 0xa083a051a360a150a120a083a3424286a285a054a05264a08210a285a083438081508210
private theorem box36653_3_gram240_checked : box36653_3_gram240.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram239_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram240_run (by decide +kernel)

private def box36653_3_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram239_right.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a083a34243804286a28540858210))).map Grid.toRows)
private def box36653_3_gram241_run0 : Option (Grid 11) := box36653_3_gram241_run0Rows.map Grid.ofRows
private theorem box36653_3_gram241_run0_eq : (box36653_3_gram239_right.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a083a34243804286a28540858210)) = box36653_3_gram241_run0 := by decide +kernel

private def box36653_3_gram241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram241_run0.bind (run row36653Orientation.signs 4 0xa450541040a5a083))).map Grid.toRows)
private def box36653_3_gram241_run8 : Option (Grid 11) := box36653_3_gram241_run8Rows.map Grid.ofRows
private theorem box36653_3_gram241_run8_eq : (box36653_3_gram241_run0.bind (run row36653Orientation.signs 4 0xa450541040a5a083)) = box36653_3_gram241_run8 := by decide +kernel

private theorem box36653_3_gram241_run : box36653_3_gram239_right.bind (run row36653Orientation.signs 12 0xa450541040a5a083a360a083a34243804286a28540858210) = box36653_3_gram241_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa450541040a5a083a360a083a34243804286a28540858210 box36653_3_gram241_run0_eq (box36653_3_gram241_run8_eq)

def box36653_3_gram241 : Tree 11 := .close 12 0xa450541040a5a083a360a083a34243804286a28540858210
private theorem box36653_3_gram241_checked : box36653_3_gram241.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram239_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram241_run (by decide +kernel)

def box36653_3_gram239 : Tree 11 := .split 8 0x64a0a052a28582104251405181502150 0 8 (118754469714581) box36653_3_gram240 box36653_3_gram241
private theorem box36653_3_gram239_checked : box36653_3_gram239.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram238_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram239_run box36653_3_gram239_left_eq box36653_3_gram239_right_eq box36653_3_gram240_checked box36653_3_gram241_checked

private def box36653_3_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram238_right.bind (run row36653Orientation.signs 8 0xa650a640654054104086a054a0836052543164a03150653053a8a3544380a36053a840a6a685a083a3605360316065206120a68561846052405181506520))).map Grid.toRows)
private def box36653_3_gram242_run0 : Option (Grid 11) := box36653_3_gram242_run0Rows.map Grid.ofRows
private theorem box36653_3_gram242_run0_eq : (box36653_3_gram238_right.bind (run row36653Orientation.signs 8 0xa650a640654054104086a054a0836052543164a03150653053a8a3544380a36053a840a6a685a083a3605360316065206120a68561846052405181506520)) = box36653_3_gram242_run0 := by decide +kernel

private def box36653_3_gram242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram242_run0.bind (run row36653Orientation.signs 8 0xa650a640654054104086a054a0836052543164a03150653053a8a3544380a36053a840a6a685a083a36053603160))).map Grid.toRows)
private def box36653_3_gram242_run8 : Option (Grid 11) := box36653_3_gram242_run8Rows.map Grid.ofRows
private theorem box36653_3_gram242_run8_eq : (box36653_3_gram242_run0.bind (run row36653Orientation.signs 8 0xa650a640654054104086a054a0836052543164a03150653053a8a3544380a36053a840a6a685a083a36053603160)) = box36653_3_gram242_run8 := by decide +kernel

private def box36653_3_gram242_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram242_run8.bind (run row36653Orientation.signs 8 0xa650a640654054104086a054a0836052543164a03150653053a8a3544380))).map Grid.toRows)
private def box36653_3_gram242_run16 : Option (Grid 11) := box36653_3_gram242_run16Rows.map Grid.ofRows
private theorem box36653_3_gram242_run16_eq : (box36653_3_gram242_run8.bind (run row36653Orientation.signs 8 0xa650a640654054104086a054a0836052543164a03150653053a8a3544380)) = box36653_3_gram242_run16 := by decide +kernel

private def box36653_3_gram242_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram242_run16.bind (run row36653Orientation.signs 7 0xa650a640654054104086a054a083))).map Grid.toRows)
private def box36653_3_gram242_run24 : Option (Grid 11) := box36653_3_gram242_run24Rows.map Grid.ofRows
private theorem box36653_3_gram242_run24_eq : (box36653_3_gram242_run16.bind (run row36653Orientation.signs 7 0xa650a640654054104086a054a083)) = box36653_3_gram242_run24 := by decide +kernel

private theorem box36653_3_gram242_run : box36653_3_gram238_right.bind (run row36653Orientation.signs 31 0xa650a640654054104086a054a0836052543164a03150653053a8a3544380a36053a840a6a685a083a3605360316065206120a68561846052405181506520) = box36653_3_gram242_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0xa650a640654054104086a054a0836052543164a03150653053a8a3544380a36053a840a6a685a083a3605360316065206120a68561846052405181506520 box36653_3_gram242_run0_eq (run_from_eq row36653Orientation.signs 8 15 0xa650a640654054104086a054a0836052543164a03150653053a8a3544380a36053a840a6a685a083a36053603160 box36653_3_gram242_run8_eq (run_from_eq row36653Orientation.signs 8 7 0xa650a640654054104086a054a0836052543164a03150653053a8a3544380 box36653_3_gram242_run16_eq (box36653_3_gram242_run24_eq)))

def box36653_3_gram242 : Tree 11 := .close 31 0xa650a640654054104086a054a0836052543164a03150653053a8a3544380a36053a840a6a685a083a3605360316065206120a68561846052405181506520
private theorem box36653_3_gram242_checked : box36653_3_gram242.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram238_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram242_run (by decide +kernel)

def box36653_3_gram238 : Tree 11 := .split 10 0xa0523260a685a285a154605265a854a853a882a5 0 5 (118754469714581) box36653_3_gram239 box36653_3_gram242
private theorem box36653_3_gram238_checked : box36653_3_gram238.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram237_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram238_run box36653_3_gram238_left_eq box36653_3_gram238_right_eq box36653_3_gram239_checked box36653_3_gram242_checked

private theorem box36653_3_gram243_run : box36653_3_gram237_right.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram237_right :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram237_right

private def box36653_3_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram237_right 0 0 0 5 (118754469714581) false).map Grid.toRows)
private def box36653_3_gram243_left : Option (Grid 11) := box36653_3_gram243_leftRows.map Grid.ofRows
private theorem box36653_3_gram243_left_eq : splitChild? row36653Orientation.signs box36653_3_gram237_right 0 0 0 5 (118754469714581) false = box36653_3_gram243_left := by decide +kernel

private def box36653_3_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram237_right 0 0 0 5 (118754469714581) true).map Grid.toRows)
private def box36653_3_gram243_right : Option (Grid 11) := box36653_3_gram243_rightRows.map Grid.ofRows
private theorem box36653_3_gram243_right_eq : splitChild? row36653Orientation.signs box36653_3_gram237_right 0 0 0 5 (118754469714581) true = box36653_3_gram243_right := by decide +kernel

private def box36653_3_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram243_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_3_gram244_run0 : Option (Grid 11) := box36653_3_gram244_run0Rows.map Grid.ofRows
private theorem box36653_3_gram244_run0_eq : (box36653_3_gram243_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_3_gram244_run0 := by decide +kernel

private theorem box36653_3_gram244_run : box36653_3_gram243_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_3_gram244_run0 :=
  box36653_3_gram244_run0_eq

private def box36653_3_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram244_run0 0 0 0 8 (118754469714581) false).map Grid.toRows)
private def box36653_3_gram244_left : Option (Grid 11) := box36653_3_gram244_leftRows.map Grid.ofRows
private theorem box36653_3_gram244_left_eq : splitChild? row36653Orientation.signs box36653_3_gram244_run0 0 0 0 8 (118754469714581) false = box36653_3_gram244_left := by decide +kernel

private def box36653_3_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram244_run0 0 0 0 8 (118754469714581) true).map Grid.toRows)
private def box36653_3_gram244_right : Option (Grid 11) := box36653_3_gram244_rightRows.map Grid.ofRows
private theorem box36653_3_gram244_right_eq : splitChild? row36653Orientation.signs box36653_3_gram244_run0 0 0 0 8 (118754469714581) true = box36653_3_gram244_right := by decide +kernel

private def box36653_3_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram244_left.bind (run row36653Orientation.signs 3 0x8210a0838150))).map Grid.toRows)
private def box36653_3_gram245_run0 : Option (Grid 11) := box36653_3_gram245_run0Rows.map Grid.ofRows
private theorem box36653_3_gram245_run0_eq : (box36653_3_gram244_left.bind (run row36653Orientation.signs 3 0x8210a0838150)) = box36653_3_gram245_run0 := by decide +kernel

private theorem box36653_3_gram245_run : box36653_3_gram244_left.bind (run row36653Orientation.signs 3 0x8210a0838150) = box36653_3_gram245_run0 :=
  box36653_3_gram245_run0_eq

private def box36653_3_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram245_run0 0 0 5 8 (-118754469714583) false).map Grid.toRows)
private def box36653_3_gram245_left : Option (Grid 11) := box36653_3_gram245_leftRows.map Grid.ofRows
private theorem box36653_3_gram245_left_eq : splitChild? row36653Orientation.signs box36653_3_gram245_run0 0 0 5 8 (-118754469714583) false = box36653_3_gram245_left := by decide +kernel

private def box36653_3_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram245_run0 0 0 5 8 (-118754469714583) true).map Grid.toRows)
private def box36653_3_gram245_right : Option (Grid 11) := box36653_3_gram245_rightRows.map Grid.ofRows
private theorem box36653_3_gram245_right_eq : splitChild? row36653Orientation.signs box36653_3_gram245_run0 0 0 5 8 (-118754469714583) true = box36653_3_gram245_right := by decide +kernel

private def box36653_3_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram245_left.bind (run row36653Orientation.signs 8 0x80a5a083a321a180318032608150215050a8a085a052605265a8a285))).map Grid.toRows)
private def box36653_3_gram246_run0 : Option (Grid 11) := box36653_3_gram246_run0Rows.map Grid.ofRows
private theorem box36653_3_gram246_run0_eq : (box36653_3_gram245_left.bind (run row36653Orientation.signs 8 0x80a5a083a321a180318032608150215050a8a085a052605265a8a285)) = box36653_3_gram246_run0 := by decide +kernel

private def box36653_3_gram246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram246_run0.bind (run row36653Orientation.signs 6 0x80a5a083a321a18031803260))).map Grid.toRows)
private def box36653_3_gram246_run8 : Option (Grid 11) := box36653_3_gram246_run8Rows.map Grid.ofRows
private theorem box36653_3_gram246_run8_eq : (box36653_3_gram246_run0.bind (run row36653Orientation.signs 6 0x80a5a083a321a18031803260)) = box36653_3_gram246_run8 := by decide +kernel

private theorem box36653_3_gram246_run : box36653_3_gram245_left.bind (run row36653Orientation.signs 14 0x80a5a083a321a180318032608150215050a8a085a052605265a8a285) = box36653_3_gram246_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x80a5a083a321a180318032608150215050a8a085a052605265a8a285 box36653_3_gram246_run0_eq (box36653_3_gram246_run8_eq)

def box36653_3_gram246 : Tree 11 := .close 14 0x80a5a083a321a180318032608150215050a8a085a052605265a8a285
private theorem box36653_3_gram246_checked : box36653_3_gram246.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram245_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram246_run (by decide +kernel)

private def box36653_3_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram245_right.bind (run row36653Orientation.signs 7 0x53a8a3855380531053a831808150))).map Grid.toRows)
private def box36653_3_gram247_run0 : Option (Grid 11) := box36653_3_gram247_run0Rows.map Grid.ofRows
private theorem box36653_3_gram247_run0_eq : (box36653_3_gram245_right.bind (run row36653Orientation.signs 7 0x53a8a3855380531053a831808150)) = box36653_3_gram247_run0 := by decide +kernel

private theorem box36653_3_gram247_run : box36653_3_gram245_right.bind (run row36653Orientation.signs 7 0x53a8a3855380531053a831808150) = box36653_3_gram247_run0 :=
  box36653_3_gram247_run0_eq

def box36653_3_gram247 : Tree 11 := .close 7 0x53a8a3855380531053a831808150
private theorem box36653_3_gram247_checked : box36653_3_gram247.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram245_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram247_run (by decide +kernel)

def box36653_3_gram245 : Tree 11 := .split 3 0x8210a0838150 5 8 (-118754469714583) box36653_3_gram246 box36653_3_gram247
private theorem box36653_3_gram245_checked : box36653_3_gram245.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram244_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram245_run box36653_3_gram245_left_eq box36653_3_gram245_right_eq box36653_3_gram246_checked box36653_3_gram247_checked

private def box36653_3_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram244_right.bind (run row36653Orientation.signs 8 0x64834380326082104210608340838150))).map Grid.toRows)
private def box36653_3_gram248_run0 : Option (Grid 11) := box36653_3_gram248_run0Rows.map Grid.ofRows
private theorem box36653_3_gram248_run0_eq : (box36653_3_gram244_right.bind (run row36653Orientation.signs 8 0x64834380326082104210608340838150)) = box36653_3_gram248_run0 := by decide +kernel

private theorem box36653_3_gram248_run : box36653_3_gram244_right.bind (run row36653Orientation.signs 8 0x64834380326082104210608340838150) = box36653_3_gram248_run0 :=
  box36653_3_gram248_run0_eq

private def box36653_3_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram248_run0 0 0 5 8 (-118754469714583) false).map Grid.toRows)
private def box36653_3_gram248_left : Option (Grid 11) := box36653_3_gram248_leftRows.map Grid.ofRows
private theorem box36653_3_gram248_left_eq : splitChild? row36653Orientation.signs box36653_3_gram248_run0 0 0 5 8 (-118754469714583) false = box36653_3_gram248_left := by decide +kernel

private def box36653_3_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram248_run0 0 0 5 8 (-118754469714583) true).map Grid.toRows)
private def box36653_3_gram248_right : Option (Grid 11) := box36653_3_gram248_rightRows.map Grid.ofRows
private theorem box36653_3_gram248_right_eq : splitChild? row36653Orientation.signs box36653_3_gram248_run0 0 0 5 8 (-118754469714583) true = box36653_3_gram248_right := by decide +kernel

private def box36653_3_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram248_left.bind (run row36653Orientation.signs 8 0xa05253603260a2856052531065a831808150))).map Grid.toRows)
private def box36653_3_gram249_run0 : Option (Grid 11) := box36653_3_gram249_run0Rows.map Grid.ofRows
private theorem box36653_3_gram249_run0_eq : (box36653_3_gram248_left.bind (run row36653Orientation.signs 8 0xa05253603260a2856052531065a831808150)) = box36653_3_gram249_run0 := by decide +kernel

private def box36653_3_gram249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram249_run0.bind (run row36653Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36653_3_gram249_run8 : Option (Grid 11) := box36653_3_gram249_run8Rows.map Grid.ofRows
private theorem box36653_3_gram249_run8_eq : (box36653_3_gram249_run0.bind (run row36653Orientation.signs 1 0xa052)) = box36653_3_gram249_run8 := by decide +kernel

private theorem box36653_3_gram249_run : box36653_3_gram248_left.bind (run row36653Orientation.signs 9 0xa05253603260a2856052531065a831808150) = box36653_3_gram249_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa05253603260a2856052531065a831808150 box36653_3_gram249_run0_eq (box36653_3_gram249_run8_eq)

private def box36653_3_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram249_run8 0 0 0 8 (131618257127873) false).map Grid.toRows)
private def box36653_3_gram249_left : Option (Grid 11) := box36653_3_gram249_leftRows.map Grid.ofRows
private theorem box36653_3_gram249_left_eq : splitChild? row36653Orientation.signs box36653_3_gram249_run8 0 0 0 8 (131618257127873) false = box36653_3_gram249_left := by decide +kernel

private def box36653_3_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram249_run8 0 0 0 8 (131618257127873) true).map Grid.toRows)
private def box36653_3_gram249_right : Option (Grid 11) := box36653_3_gram249_rightRows.map Grid.ofRows
private theorem box36653_3_gram249_right_eq : splitChild? row36653Orientation.signs box36653_3_gram249_run8 0 0 0 8 (131618257127873) true = box36653_3_gram249_right := by decide +kernel

private def box36653_3_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram249_left.bind (run row36653Orientation.signs 8 0xa583a3513150a12053a8a285a384a083a321538043803180825081508210))).map Grid.toRows)
private def box36653_3_gram250_run0 : Option (Grid 11) := box36653_3_gram250_run0Rows.map Grid.ofRows
private theorem box36653_3_gram250_run0_eq : (box36653_3_gram249_left.bind (run row36653Orientation.signs 8 0xa583a3513150a12053a8a285a384a083a321538043803180825081508210)) = box36653_3_gram250_run0 := by decide +kernel

private def box36653_3_gram250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram250_run0.bind (run row36653Orientation.signs 7 0xa583a3513150a12053a8a285a384))).map Grid.toRows)
private def box36653_3_gram250_run8 : Option (Grid 11) := box36653_3_gram250_run8Rows.map Grid.ofRows
private theorem box36653_3_gram250_run8_eq : (box36653_3_gram250_run0.bind (run row36653Orientation.signs 7 0xa583a3513150a12053a8a285a384)) = box36653_3_gram250_run8 := by decide +kernel

private theorem box36653_3_gram250_run : box36653_3_gram249_left.bind (run row36653Orientation.signs 15 0xa583a3513150a12053a8a285a384a083a321538043803180825081508210) = box36653_3_gram250_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa583a3513150a12053a8a285a384a083a321538043803180825081508210 box36653_3_gram250_run0_eq (box36653_3_gram250_run8_eq)

def box36653_3_gram250 : Tree 11 := .close 15 0xa583a3513150a12053a8a285a384a083a321538043803180825081508210
private theorem box36653_3_gram250_checked : box36653_3_gram250.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram249_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram250_run (by decide +kernel)

private def box36653_3_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram249_right.bind (run row36653Orientation.signs 8 0xa08550a4a054a083a342543153a84286a285a38454804380318082508210))).map Grid.toRows)
private def box36653_3_gram251_run0 : Option (Grid 11) := box36653_3_gram251_run0Rows.map Grid.ofRows
private theorem box36653_3_gram251_run0_eq : (box36653_3_gram249_right.bind (run row36653Orientation.signs 8 0xa08550a4a054a083a342543153a84286a285a38454804380318082508210)) = box36653_3_gram251_run0 := by decide +kernel

private def box36653_3_gram251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram251_run0.bind (run row36653Orientation.signs 7 0xa08550a4a054a083a342543153a8))).map Grid.toRows)
private def box36653_3_gram251_run8 : Option (Grid 11) := box36653_3_gram251_run8Rows.map Grid.ofRows
private theorem box36653_3_gram251_run8_eq : (box36653_3_gram251_run0.bind (run row36653Orientation.signs 7 0xa08550a4a054a083a342543153a8)) = box36653_3_gram251_run8 := by decide +kernel

private theorem box36653_3_gram251_run : box36653_3_gram249_right.bind (run row36653Orientation.signs 15 0xa08550a4a054a083a342543153a84286a285a38454804380318082508210) = box36653_3_gram251_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa08550a4a054a083a342543153a84286a285a38454804380318082508210 box36653_3_gram251_run0_eq (box36653_3_gram251_run8_eq)

def box36653_3_gram251 : Tree 11 := .close 15 0xa08550a4a054a083a342543153a84286a285a38454804380318082508210
private theorem box36653_3_gram251_checked : box36653_3_gram251.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram249_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram251_run (by decide +kernel)

def box36653_3_gram249 : Tree 11 := .split 9 0xa05253603260a2856052531065a831808150 0 8 (131618257127873) box36653_3_gram250 box36653_3_gram251
private theorem box36653_3_gram249_checked : box36653_3_gram249.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram248_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram249_run box36653_3_gram249_left_eq box36653_3_gram249_right_eq box36653_3_gram250_checked box36653_3_gram251_checked

private def box36653_3_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram248_right.bind (run row36653Orientation.signs 8 0x80535380531053a8a3213150a12053a8a083a052a34253104286a285a185318082508150))).map Grid.toRows)
private def box36653_3_gram252_run0 : Option (Grid 11) := box36653_3_gram252_run0Rows.map Grid.ofRows
private theorem box36653_3_gram252_run0_eq : (box36653_3_gram248_right.bind (run row36653Orientation.signs 8 0x80535380531053a8a3213150a12053a8a083a052a34253104286a285a185318082508150)) = box36653_3_gram252_run0 := by decide +kernel

private def box36653_3_gram252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram252_run0.bind (run row36653Orientation.signs 8 0x80535380531053a8a3213150a12053a8a083a052))).map Grid.toRows)
private def box36653_3_gram252_run8 : Option (Grid 11) := box36653_3_gram252_run8Rows.map Grid.ofRows
private theorem box36653_3_gram252_run8_eq : (box36653_3_gram252_run0.bind (run row36653Orientation.signs 8 0x80535380531053a8a3213150a12053a8a083a052)) = box36653_3_gram252_run8 := by decide +kernel

private def box36653_3_gram252_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram252_run8.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_3_gram252_run16 : Option (Grid 11) := box36653_3_gram252_run16Rows.map Grid.ofRows
private theorem box36653_3_gram252_run16_eq : (box36653_3_gram252_run8.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_3_gram252_run16 := by decide +kernel

private theorem box36653_3_gram252_run : box36653_3_gram248_right.bind (run row36653Orientation.signs 18 0x80535380531053a8a3213150a12053a8a083a052a34253104286a285a185318082508150) = box36653_3_gram252_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x80535380531053a8a3213150a12053a8a083a052a34253104286a285a185318082508150 box36653_3_gram252_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x80535380531053a8a3213150a12053a8a083a052 box36653_3_gram252_run8_eq (box36653_3_gram252_run16_eq))

def box36653_3_gram252 : Tree 11 := .close 18 0x80535380531053a8a3213150a12053a8a083a052a34253104286a285a185318082508150
private theorem box36653_3_gram252_checked : box36653_3_gram252.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram248_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram252_run (by decide +kernel)

def box36653_3_gram248 : Tree 11 := .split 8 0x64834380326082104210608340838150 5 8 (-118754469714583) box36653_3_gram249 box36653_3_gram252
private theorem box36653_3_gram248_checked : box36653_3_gram248.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram244_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram248_run box36653_3_gram248_left_eq box36653_3_gram248_right_eq box36653_3_gram249_checked box36653_3_gram252_checked

def box36653_3_gram244 : Tree 11 := .split 1 0x2150 0 8 (118754469714581) box36653_3_gram245 box36653_3_gram248
private theorem box36653_3_gram244_checked : box36653_3_gram244.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram243_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram244_run box36653_3_gram244_left_eq box36653_3_gram244_right_eq box36653_3_gram245_checked box36653_3_gram248_checked

private def box36653_3_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram243_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_3_gram253_run0 : Option (Grid 11) := box36653_3_gram253_run0Rows.map Grid.ofRows
private theorem box36653_3_gram253_run0_eq : (box36653_3_gram243_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_3_gram253_run0 := by decide +kernel

private theorem box36653_3_gram253_run : box36653_3_gram243_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_3_gram253_run0 :=
  box36653_3_gram253_run0_eq

private def box36653_3_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram253_run0 0 0 0 8 (118754469714581) false).map Grid.toRows)
private def box36653_3_gram253_left : Option (Grid 11) := box36653_3_gram253_leftRows.map Grid.ofRows
private theorem box36653_3_gram253_left_eq : splitChild? row36653Orientation.signs box36653_3_gram253_run0 0 0 0 8 (118754469714581) false = box36653_3_gram253_left := by decide +kernel

private def box36653_3_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram253_run0 0 0 0 8 (118754469714581) true).map Grid.toRows)
private def box36653_3_gram253_right : Option (Grid 11) := box36653_3_gram253_rightRows.map Grid.ofRows
private theorem box36653_3_gram253_right_eq : splitChild? row36653Orientation.signs box36653_3_gram253_run0 0 0 0 8 (118754469714581) true = box36653_3_gram253_right := by decide +kernel

private def box36653_3_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram253_left.bind (run row36653Orientation.signs 6 0xa0838210a384648343808150))).map Grid.toRows)
private def box36653_3_gram254_run0 : Option (Grid 11) := box36653_3_gram254_run0Rows.map Grid.ofRows
private theorem box36653_3_gram254_run0_eq : (box36653_3_gram253_left.bind (run row36653Orientation.signs 6 0xa0838210a384648343808150)) = box36653_3_gram254_run0 := by decide +kernel

private theorem box36653_3_gram254_run : box36653_3_gram253_left.bind (run row36653Orientation.signs 6 0xa0838210a384648343808150) = box36653_3_gram254_run0 :=
  box36653_3_gram254_run0_eq

private def box36653_3_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram254_run0 0 0 5 8 (-118754469714583) false).map Grid.toRows)
private def box36653_3_gram254_left : Option (Grid 11) := box36653_3_gram254_leftRows.map Grid.ofRows
private theorem box36653_3_gram254_left_eq : splitChild? row36653Orientation.signs box36653_3_gram254_run0 0 0 5 8 (-118754469714583) false = box36653_3_gram254_left := by decide +kernel

private def box36653_3_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram254_run0 0 0 5 8 (-118754469714583) true).map Grid.toRows)
private def box36653_3_gram254_right : Option (Grid 11) := box36653_3_gram254_rightRows.map Grid.ofRows
private theorem box36653_3_gram254_right_eq : splitChild? row36653Orientation.signs box36653_3_gram254_run0 0 0 5 8 (-118754469714583) true = box36653_3_gram254_right := by decide +kernel

private def box36653_3_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram254_left.bind (run row36653Orientation.signs 8 0x80a5a08550a4a054a083a35154313150a12053a8a083a3605360a685a285a05260525310821065a8a28531808150))).map Grid.toRows)
private def box36653_3_gram255_run0 : Option (Grid 11) := box36653_3_gram255_run0Rows.map Grid.ofRows
private theorem box36653_3_gram255_run0_eq : (box36653_3_gram254_left.bind (run row36653Orientation.signs 8 0x80a5a08550a4a054a083a35154313150a12053a8a083a3605360a685a285a05260525310821065a8a28531808150)) = box36653_3_gram255_run0 := by decide +kernel

private def box36653_3_gram255_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram255_run0.bind (run row36653Orientation.signs 8 0x80a5a08550a4a054a083a35154313150a12053a8a083a3605360a685a285))).map Grid.toRows)
private def box36653_3_gram255_run8 : Option (Grid 11) := box36653_3_gram255_run8Rows.map Grid.ofRows
private theorem box36653_3_gram255_run8_eq : (box36653_3_gram255_run0.bind (run row36653Orientation.signs 8 0x80a5a08550a4a054a083a35154313150a12053a8a083a3605360a685a285)) = box36653_3_gram255_run8 := by decide +kernel

private def box36653_3_gram255_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram255_run8.bind (run row36653Orientation.signs 7 0x80a5a08550a4a054a083a3515431))).map Grid.toRows)
private def box36653_3_gram255_run16 : Option (Grid 11) := box36653_3_gram255_run16Rows.map Grid.ofRows
private theorem box36653_3_gram255_run16_eq : (box36653_3_gram255_run8.bind (run row36653Orientation.signs 7 0x80a5a08550a4a054a083a3515431)) = box36653_3_gram255_run16 := by decide +kernel

private theorem box36653_3_gram255_run : box36653_3_gram254_left.bind (run row36653Orientation.signs 23 0x80a5a08550a4a054a083a35154313150a12053a8a083a3605360a685a285a05260525310821065a8a28531808150) = box36653_3_gram255_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x80a5a08550a4a054a083a35154313150a12053a8a083a3605360a685a285a05260525310821065a8a28531808150 box36653_3_gram255_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x80a5a08550a4a054a083a35154313150a12053a8a083a3605360a685a285 box36653_3_gram255_run8_eq (box36653_3_gram255_run16_eq))

def box36653_3_gram255 : Tree 11 := .close 23 0x80a5a08550a4a054a083a35154313150a12053a8a083a3605360a685a285a05260525310821065a8a28531808150
private theorem box36653_3_gram255_checked : box36653_3_gram255.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram254_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram255_run (by decide +kernel)

private theorem box36653_3_gram256_run : box36653_3_gram254_right.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram254_right :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram254_right

private def box36653_3_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram254_right 0 0 0 5 (131618257127873) false).map Grid.toRows)
private def box36653_3_gram256_left : Option (Grid 11) := box36653_3_gram256_leftRows.map Grid.ofRows
private theorem box36653_3_gram256_left_eq : splitChild? row36653Orientation.signs box36653_3_gram254_right 0 0 0 5 (131618257127873) false = box36653_3_gram256_left := by decide +kernel

private def box36653_3_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram254_right 0 0 0 5 (131618257127873) true).map Grid.toRows)
private def box36653_3_gram256_right : Option (Grid 11) := box36653_3_gram256_rightRows.map Grid.ofRows
private theorem box36653_3_gram256_right_eq : splitChild? row36653Orientation.signs box36653_3_gram254_right 0 0 0 5 (131618257127873) true = box36653_3_gram256_right := by decide +kernel

private def box36653_3_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram256_left.bind (run row36653Orientation.signs 8 0x80a5a085a0838053a0525380531053a8a386a685a2856582318082508150))).map Grid.toRows)
private def box36653_3_gram257_run0 : Option (Grid 11) := box36653_3_gram257_run0Rows.map Grid.ofRows
private theorem box36653_3_gram257_run0_eq : (box36653_3_gram256_left.bind (run row36653Orientation.signs 8 0x80a5a085a0838053a0525380531053a8a386a685a2856582318082508150)) = box36653_3_gram257_run0 := by decide +kernel

private def box36653_3_gram257_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram257_run0.bind (run row36653Orientation.signs 7 0x80a5a085a0838053a05253805310))).map Grid.toRows)
private def box36653_3_gram257_run8 : Option (Grid 11) := box36653_3_gram257_run8Rows.map Grid.ofRows
private theorem box36653_3_gram257_run8_eq : (box36653_3_gram257_run0.bind (run row36653Orientation.signs 7 0x80a5a085a0838053a05253805310)) = box36653_3_gram257_run8 := by decide +kernel

private theorem box36653_3_gram257_run : box36653_3_gram256_left.bind (run row36653Orientation.signs 15 0x80a5a085a0838053a0525380531053a8a386a685a2856582318082508150) = box36653_3_gram257_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x80a5a085a0838053a0525380531053a8a386a685a2856582318082508150 box36653_3_gram257_run0_eq (box36653_3_gram257_run8_eq)

def box36653_3_gram257 : Tree 11 := .close 15 0x80a5a085a0838053a0525380531053a8a386a685a2856582318082508150
private theorem box36653_3_gram257_checked : box36653_3_gram257.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram256_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram257_run (by decide +kernel)

private def box36653_3_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram256_right.bind (run row36653Orientation.signs 8 0x83a5a385a365653153a8a38461846431538043806120531064a8a68561846582605240513180825081502150))).map Grid.toRows)
private def box36653_3_gram258_run0 : Option (Grid 11) := box36653_3_gram258_run0Rows.map Grid.ofRows
private theorem box36653_3_gram258_run0_eq : (box36653_3_gram256_right.bind (run row36653Orientation.signs 8 0x83a5a385a365653153a8a38461846431538043806120531064a8a68561846582605240513180825081502150)) = box36653_3_gram258_run0 := by decide +kernel

private def box36653_3_gram258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram258_run0.bind (run row36653Orientation.signs 8 0x83a5a385a365653153a8a38461846431538043806120531064a8a685))).map Grid.toRows)
private def box36653_3_gram258_run8 : Option (Grid 11) := box36653_3_gram258_run8Rows.map Grid.ofRows
private theorem box36653_3_gram258_run8_eq : (box36653_3_gram258_run0.bind (run row36653Orientation.signs 8 0x83a5a385a365653153a8a38461846431538043806120531064a8a685)) = box36653_3_gram258_run8 := by decide +kernel

private def box36653_3_gram258_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram258_run8.bind (run row36653Orientation.signs 6 0x83a5a385a365653153a8a384))).map Grid.toRows)
private def box36653_3_gram258_run16 : Option (Grid 11) := box36653_3_gram258_run16Rows.map Grid.ofRows
private theorem box36653_3_gram258_run16_eq : (box36653_3_gram258_run8.bind (run row36653Orientation.signs 6 0x83a5a385a365653153a8a384)) = box36653_3_gram258_run16 := by decide +kernel

private theorem box36653_3_gram258_run : box36653_3_gram256_right.bind (run row36653Orientation.signs 22 0x83a5a385a365653153a8a38461846431538043806120531064a8a68561846582605240513180825081502150) = box36653_3_gram258_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x83a5a385a365653153a8a38461846431538043806120531064a8a68561846582605240513180825081502150 box36653_3_gram258_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x83a5a385a365653153a8a38461846431538043806120531064a8a685 box36653_3_gram258_run8_eq (box36653_3_gram258_run16_eq))

def box36653_3_gram258 : Tree 11 := .close 22 0x83a5a385a365653153a8a38461846431538043806120531064a8a68561846582605240513180825081502150
private theorem box36653_3_gram258_checked : box36653_3_gram258.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram256_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram258_run (by decide +kernel)

def box36653_3_gram256 : Tree 11 := .split 0 0x0 0 5 (131618257127873) box36653_3_gram257 box36653_3_gram258
private theorem box36653_3_gram256_checked : box36653_3_gram256.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram254_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram256_run box36653_3_gram256_left_eq box36653_3_gram256_right_eq box36653_3_gram257_checked box36653_3_gram258_checked

def box36653_3_gram254 : Tree 11 := .split 6 0xa0838210a384648343808150 5 8 (-118754469714583) box36653_3_gram255 box36653_3_gram256
private theorem box36653_3_gram254_checked : box36653_3_gram254.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram253_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram254_run box36653_3_gram254_left_eq box36653_3_gram254_right_eq box36653_3_gram255_checked box36653_3_gram256_checked

private def box36653_3_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram253_right.bind (run row36653Orientation.signs 8 0x105454635063406360526532325154316350435031503140653053a840a5a354a0834380a3605360326065205410a0834063a0526052532065a853a8a285a384a643438040838210))).map Grid.toRows)
private def box36653_3_gram259_run0 : Option (Grid 11) := box36653_3_gram259_run0Rows.map Grid.ofRows
private theorem box36653_3_gram259_run0_eq : (box36653_3_gram253_right.bind (run row36653Orientation.signs 8 0x105454635063406360526532325154316350435031503140653053a840a5a354a0834380a3605360326065205410a0834063a0526052532065a853a8a285a384a643438040838210)) = box36653_3_gram259_run0 := by decide +kernel

private def box36653_3_gram259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram259_run0.bind (run row36653Orientation.signs 8 0x105454635063406360526532325154316350435031503140653053a840a5a354a0834380a3605360326065205410a0834063a05260525320))).map Grid.toRows)
private def box36653_3_gram259_run8 : Option (Grid 11) := box36653_3_gram259_run8Rows.map Grid.ofRows
private theorem box36653_3_gram259_run8_eq : (box36653_3_gram259_run0.bind (run row36653Orientation.signs 8 0x105454635063406360526532325154316350435031503140653053a840a5a354a0834380a3605360326065205410a0834063a05260525320)) = box36653_3_gram259_run8 := by decide +kernel

private def box36653_3_gram259_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram259_run8.bind (run row36653Orientation.signs 8 0x105454635063406360526532325154316350435031503140653053a840a5a354a0834380a3605360))).map Grid.toRows)
private def box36653_3_gram259_run16 : Option (Grid 11) := box36653_3_gram259_run16Rows.map Grid.ofRows
private theorem box36653_3_gram259_run16_eq : (box36653_3_gram259_run8.bind (run row36653Orientation.signs 8 0x105454635063406360526532325154316350435031503140653053a840a5a354a0834380a3605360)) = box36653_3_gram259_run16 := by decide +kernel

private def box36653_3_gram259_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram259_run16.bind (run row36653Orientation.signs 8 0x105454635063406360526532325154316350435031503140))).map Grid.toRows)
private def box36653_3_gram259_run24 : Option (Grid 11) := box36653_3_gram259_run24Rows.map Grid.ofRows
private theorem box36653_3_gram259_run24_eq : (box36653_3_gram259_run16.bind (run row36653Orientation.signs 8 0x105454635063406360526532325154316350435031503140)) = box36653_3_gram259_run24 := by decide +kernel

private def box36653_3_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram259_run24.bind (run row36653Orientation.signs 4 0x1054546350634063))).map Grid.toRows)
private def box36653_3_gram259_run32 : Option (Grid 11) := box36653_3_gram259_run32Rows.map Grid.ofRows
private theorem box36653_3_gram259_run32_eq : (box36653_3_gram259_run24.bind (run row36653Orientation.signs 4 0x1054546350634063)) = box36653_3_gram259_run32 := by decide +kernel

private theorem box36653_3_gram259_run : box36653_3_gram253_right.bind (run row36653Orientation.signs 36 0x105454635063406360526532325154316350435031503140653053a840a5a354a0834380a3605360326065205410a0834063a0526052532065a853a8a285a384a643438040838210) = box36653_3_gram259_run32 :=
  run_from_eq row36653Orientation.signs 8 28 0x105454635063406360526532325154316350435031503140653053a840a5a354a0834380a3605360326065205410a0834063a0526052532065a853a8a285a384a643438040838210 box36653_3_gram259_run0_eq (run_from_eq row36653Orientation.signs 8 20 0x105454635063406360526532325154316350435031503140653053a840a5a354a0834380a3605360326065205410a0834063a05260525320 box36653_3_gram259_run8_eq (run_from_eq row36653Orientation.signs 8 12 0x105454635063406360526532325154316350435031503140653053a840a5a354a0834380a3605360 box36653_3_gram259_run16_eq (run_from_eq row36653Orientation.signs 8 4 0x105454635063406360526532325154316350435031503140 box36653_3_gram259_run24_eq (box36653_3_gram259_run32_eq))))

def box36653_3_gram259 : Tree 11 := .close 36 0x105454635063406360526532325154316350435031503140653053a840a5a354a0834380a3605360326065205410a0834063a0526052532065a853a8a285a384a643438040838210
private theorem box36653_3_gram259_checked : box36653_3_gram259.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram253_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram259_run (by decide +kernel)

def box36653_3_gram253 : Tree 11 := .split 2 0x40512150 0 8 (118754469714581) box36653_3_gram254 box36653_3_gram259
private theorem box36653_3_gram253_checked : box36653_3_gram253.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram243_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram253_run box36653_3_gram253_left_eq box36653_3_gram253_right_eq box36653_3_gram254_checked box36653_3_gram259_checked

def box36653_3_gram243 : Tree 11 := .split 0 0x0 0 5 (118754469714581) box36653_3_gram244 box36653_3_gram253
private theorem box36653_3_gram243_checked : box36653_3_gram243.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram237_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram243_run box36653_3_gram243_left_eq box36653_3_gram243_right_eq box36653_3_gram244_checked box36653_3_gram253_checked

def box36653_3_gram237 : Tree 11 := .split 1 0xa083 5 8 (-144482044541166) box36653_3_gram238 box36653_3_gram243
private theorem box36653_3_gram237_checked : box36653_3_gram237.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram236_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram237_run box36653_3_gram237_left_eq box36653_3_gram237_right_eq box36653_3_gram238_checked box36653_3_gram243_checked

private def box36653_3_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram236_right.bind (run row36653Orientation.signs 4 0x4083438040838130))).map Grid.toRows)
private def box36653_3_gram260_run0 : Option (Grid 11) := box36653_3_gram260_run0Rows.map Grid.ofRows
private theorem box36653_3_gram260_run0_eq : (box36653_3_gram236_right.bind (run row36653Orientation.signs 4 0x4083438040838130)) = box36653_3_gram260_run0 := by decide +kernel

private theorem box36653_3_gram260_run : box36653_3_gram236_right.bind (run row36653Orientation.signs 4 0x4083438040838130) = box36653_3_gram260_run0 :=
  box36653_3_gram260_run0_eq

private def box36653_3_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram260_run0 0 0 5 8 (-144482044541166) false).map Grid.toRows)
private def box36653_3_gram260_left : Option (Grid 11) := box36653_3_gram260_leftRows.map Grid.ofRows
private theorem box36653_3_gram260_left_eq : splitChild? row36653Orientation.signs box36653_3_gram260_run0 0 0 5 8 (-144482044541166) false = box36653_3_gram260_left := by decide +kernel

private def box36653_3_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram260_run0 0 0 5 8 (-144482044541166) true).map Grid.toRows)
private def box36653_3_gram260_right : Option (Grid 11) := box36653_3_gram260_rightRows.map Grid.ofRows
private theorem box36653_3_gram260_right_eq : splitChild? row36653Orientation.signs box36653_3_gram260_run0 0 0 5 8 (-144482044541166) true = box36653_3_gram260_right := by decide +kernel

private def box36653_3_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram260_left.bind (run row36653Orientation.signs 8 0x85313160813031a56184a154a18381536052a35165315431a16031606520532053a832a8a685438553a46184a354a254a0638153605265315431a360316053a842866184a083a342641082104286a2856184a15481526431438053603260316064306120541082104210a08682a581a5a685408561845362605265808150))).map Grid.toRows)
private def box36653_3_gram261_run0 : Option (Grid 11) := box36653_3_gram261_run0Rows.map Grid.ofRows
private theorem box36653_3_gram261_run0_eq : (box36653_3_gram260_left.bind (run row36653Orientation.signs 8 0x85313160813031a56184a154a18381536052a35165315431a16031606520532053a832a8a685438553a46184a354a254a0638153605265315431a360316053a842866184a083a342641082104286a2856184a15481526431438053603260316064306120541082104210a08682a581a5a685408561845362605265808150)) = box36653_3_gram261_run0 := by decide +kernel

private def box36653_3_gram261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram261_run0.bind (run row36653Orientation.signs 8 0x85313160813031a56184a154a18381536052a35165315431a16031606520532053a832a8a685438553a46184a354a254a0638153605265315431a360316053a842866184a083a342641082104286a2856184a15481526431438053603260316064306120541082104210a08682a5))).map Grid.toRows)
private def box36653_3_gram261_run8 : Option (Grid 11) := box36653_3_gram261_run8Rows.map Grid.ofRows
private theorem box36653_3_gram261_run8_eq : (box36653_3_gram261_run0.bind (run row36653Orientation.signs 8 0x85313160813031a56184a154a18381536052a35165315431a16031606520532053a832a8a685438553a46184a354a254a0638153605265315431a360316053a842866184a083a342641082104286a2856184a15481526431438053603260316064306120541082104210a08682a5)) = box36653_3_gram261_run8 := by decide +kernel

private def box36653_3_gram261_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram261_run8.bind (run row36653Orientation.signs 8 0x85313160813031a56184a154a18381536052a35165315431a16031606520532053a832a8a685438553a46184a354a254a0638153605265315431a360316053a842866184a083a342641082104286a2856184a15481526431438053603260))).map Grid.toRows)
private def box36653_3_gram261_run16 : Option (Grid 11) := box36653_3_gram261_run16Rows.map Grid.ofRows
private theorem box36653_3_gram261_run16_eq : (box36653_3_gram261_run8.bind (run row36653Orientation.signs 8 0x85313160813031a56184a154a18381536052a35165315431a16031606520532053a832a8a685438553a46184a354a254a0638153605265315431a360316053a842866184a083a342641082104286a2856184a15481526431438053603260)) = box36653_3_gram261_run16 := by decide +kernel

private def box36653_3_gram261_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram261_run16.bind (run row36653Orientation.signs 8 0x85313160813031a56184a154a18381536052a35165315431a16031606520532053a832a8a685438553a46184a354a254a0638153605265315431a360316053a842866184a083a342641082104286))).map Grid.toRows)
private def box36653_3_gram261_run24 : Option (Grid 11) := box36653_3_gram261_run24Rows.map Grid.ofRows
private theorem box36653_3_gram261_run24_eq : (box36653_3_gram261_run16.bind (run row36653Orientation.signs 8 0x85313160813031a56184a154a18381536052a35165315431a16031606520532053a832a8a685438553a46184a354a254a0638153605265315431a360316053a842866184a083a342641082104286)) = box36653_3_gram261_run24 := by decide +kernel

private def box36653_3_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram261_run24.bind (run row36653Orientation.signs 8 0x85313160813031a56184a154a18381536052a35165315431a16031606520532053a832a8a685438553a46184a354a254a0638153605265315431a3603160))).map Grid.toRows)
private def box36653_3_gram261_run32 : Option (Grid 11) := box36653_3_gram261_run32Rows.map Grid.ofRows
private theorem box36653_3_gram261_run32_eq : (box36653_3_gram261_run24.bind (run row36653Orientation.signs 8 0x85313160813031a56184a154a18381536052a35165315431a16031606520532053a832a8a685438553a46184a354a254a0638153605265315431a3603160)) = box36653_3_gram261_run32 := by decide +kernel

private def box36653_3_gram261_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram261_run32.bind (run row36653Orientation.signs 8 0x85313160813031a56184a154a18381536052a35165315431a16031606520532053a832a8a685438553a46184a354))).map Grid.toRows)
private def box36653_3_gram261_run40 : Option (Grid 11) := box36653_3_gram261_run40Rows.map Grid.ofRows
private theorem box36653_3_gram261_run40_eq : (box36653_3_gram261_run32.bind (run row36653Orientation.signs 8 0x85313160813031a56184a154a18381536052a35165315431a16031606520532053a832a8a685438553a46184a354)) = box36653_3_gram261_run40 := by decide +kernel

private def box36653_3_gram261_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram261_run40.bind (run row36653Orientation.signs 8 0x85313160813031a56184a154a18381536052a35165315431a16031606520))).map Grid.toRows)
private def box36653_3_gram261_run48 : Option (Grid 11) := box36653_3_gram261_run48Rows.map Grid.ofRows
private theorem box36653_3_gram261_run48_eq : (box36653_3_gram261_run40.bind (run row36653Orientation.signs 8 0x85313160813031a56184a154a18381536052a35165315431a16031606520)) = box36653_3_gram261_run48 := by decide +kernel

private def box36653_3_gram261_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram261_run48.bind (run row36653Orientation.signs 7 0x85313160813031a56184a154a183))).map Grid.toRows)
private def box36653_3_gram261_run56 : Option (Grid 11) := box36653_3_gram261_run56Rows.map Grid.ofRows
private theorem box36653_3_gram261_run56_eq : (box36653_3_gram261_run48.bind (run row36653Orientation.signs 7 0x85313160813031a56184a154a183)) = box36653_3_gram261_run56 := by decide +kernel

private theorem box36653_3_gram261_run : box36653_3_gram260_left.bind (run row36653Orientation.signs 63 0x85313160813031a56184a154a18381536052a35165315431a16031606520532053a832a8a685438553a46184a354a254a0638153605265315431a360316053a842866184a083a342641082104286a2856184a15481526431438053603260316064306120541082104210a08682a581a5a685408561845362605265808150) = box36653_3_gram261_run56 :=
  run_from_eq row36653Orientation.signs 8 55 0x85313160813031a56184a154a18381536052a35165315431a16031606520532053a832a8a685438553a46184a354a254a0638153605265315431a360316053a842866184a083a342641082104286a2856184a15481526431438053603260316064306120541082104210a08682a581a5a685408561845362605265808150 box36653_3_gram261_run0_eq (run_from_eq row36653Orientation.signs 8 47 0x85313160813031a56184a154a18381536052a35165315431a16031606520532053a832a8a685438553a46184a354a254a0638153605265315431a360316053a842866184a083a342641082104286a2856184a15481526431438053603260316064306120541082104210a08682a5 box36653_3_gram261_run8_eq (run_from_eq row36653Orientation.signs 8 39 0x85313160813031a56184a154a18381536052a35165315431a16031606520532053a832a8a685438553a46184a354a254a0638153605265315431a360316053a842866184a083a342641082104286a2856184a15481526431438053603260 box36653_3_gram261_run16_eq (run_from_eq row36653Orientation.signs 8 31 0x85313160813031a56184a154a18381536052a35165315431a16031606520532053a832a8a685438553a46184a354a254a0638153605265315431a360316053a842866184a083a342641082104286 box36653_3_gram261_run24_eq (run_from_eq row36653Orientation.signs 8 23 0x85313160813031a56184a154a18381536052a35165315431a16031606520532053a832a8a685438553a46184a354a254a0638153605265315431a3603160 box36653_3_gram261_run32_eq (run_from_eq row36653Orientation.signs 8 15 0x85313160813031a56184a154a18381536052a35165315431a16031606520532053a832a8a685438553a46184a354 box36653_3_gram261_run40_eq (run_from_eq row36653Orientation.signs 8 7 0x85313160813031a56184a154a18381536052a35165315431a16031606520 box36653_3_gram261_run48_eq (box36653_3_gram261_run56_eq)))))))

def box36653_3_gram261 : Tree 11 := .close 63 0x85313160813031a56184a154a18381536052a35165315431a16031606520532053a832a8a685438553a46184a354a254a0638153605265315431a360316053a842866184a083a342641082104286a2856184a15481526431438053603260316064306120541082104210a08682a581a5a685408561845362605265808150
private theorem box36653_3_gram261_checked : box36653_3_gram261.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram260_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram261_run (by decide +kernel)

private theorem box36653_3_gram262_run : box36653_3_gram260_right.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram260_right :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram260_right

private def box36653_3_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram260_right 0 0 0 8 (170209619367749) false).map Grid.toRows)
private def box36653_3_gram262_left : Option (Grid 11) := box36653_3_gram262_leftRows.map Grid.ofRows
private theorem box36653_3_gram262_left_eq : splitChild? row36653Orientation.signs box36653_3_gram260_right 0 0 0 8 (170209619367749) false = box36653_3_gram262_left := by decide +kernel

private def box36653_3_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram260_right 0 0 0 8 (170209619367749) true).map Grid.toRows)
private def box36653_3_gram262_right : Option (Grid 11) := box36653_3_gram262_rightRows.map Grid.ofRows
private theorem box36653_3_gram262_right_eq : splitChild? row36653Orientation.signs box36653_3_gram260_right 0 0 0 8 (170209619367749) true = box36653_3_gram262_right := by decide +kernel

private def box36653_3_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram262_left.bind (run row36653Orientation.signs 8 0x326053a8a3846052531065a8a64343803180))).map Grid.toRows)
private def box36653_3_gram263_run0 : Option (Grid 11) := box36653_3_gram263_run0Rows.map Grid.ofRows
private theorem box36653_3_gram263_run0_eq : (box36653_3_gram262_left.bind (run row36653Orientation.signs 8 0x326053a8a3846052531065a8a64343803180)) = box36653_3_gram263_run0 := by decide +kernel

private def box36653_3_gram263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram263_run0.bind (run row36653Orientation.signs 1 0x3260))).map Grid.toRows)
private def box36653_3_gram263_run8 : Option (Grid 11) := box36653_3_gram263_run8Rows.map Grid.ofRows
private theorem box36653_3_gram263_run8_eq : (box36653_3_gram263_run0.bind (run row36653Orientation.signs 1 0x3260)) = box36653_3_gram263_run8 := by decide +kernel

private theorem box36653_3_gram263_run : box36653_3_gram262_left.bind (run row36653Orientation.signs 9 0x326053a8a3846052531065a8a64343803180) = box36653_3_gram263_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x326053a8a3846052531065a8a64343803180 box36653_3_gram263_run0_eq (box36653_3_gram263_run8_eq)

private def box36653_3_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram263_run8 0 0 0 5 (118754469714581) false).map Grid.toRows)
private def box36653_3_gram263_left : Option (Grid 11) := box36653_3_gram263_leftRows.map Grid.ofRows
private theorem box36653_3_gram263_left_eq : splitChild? row36653Orientation.signs box36653_3_gram263_run8 0 0 0 5 (118754469714581) false = box36653_3_gram263_left := by decide +kernel

private def box36653_3_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram263_run8 0 0 0 5 (118754469714581) true).map Grid.toRows)
private def box36653_3_gram263_right : Option (Grid 11) := box36653_3_gram263_rightRows.map Grid.ofRows
private theorem box36653_3_gram263_right_eq : splitChild? row36653Orientation.signs box36653_3_gram263_run8 0 0 0 5 (118754469714581) true = box36653_3_gram263_right := by decide +kernel

private def box36653_3_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram263_left.bind (run row36653Orientation.signs 8 0x32606350325053a8a3546052543131805360815065305410))).map Grid.toRows)
private def box36653_3_gram264_run0 : Option (Grid 11) := box36653_3_gram264_run0Rows.map Grid.ofRows
private theorem box36653_3_gram264_run0_eq : (box36653_3_gram263_left.bind (run row36653Orientation.signs 8 0x32606350325053a8a3546052543131805360815065305410)) = box36653_3_gram264_run0 := by decide +kernel

private def box36653_3_gram264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram264_run0.bind (run row36653Orientation.signs 4 0x32606350325053a8))).map Grid.toRows)
private def box36653_3_gram264_run8 : Option (Grid 11) := box36653_3_gram264_run8Rows.map Grid.ofRows
private theorem box36653_3_gram264_run8_eq : (box36653_3_gram264_run0.bind (run row36653Orientation.signs 4 0x32606350325053a8)) = box36653_3_gram264_run8 := by decide +kernel

private theorem box36653_3_gram264_run : box36653_3_gram263_left.bind (run row36653Orientation.signs 12 0x32606350325053a8a3546052543131805360815065305410) = box36653_3_gram264_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x32606350325053a8a3546052543131805360815065305410 box36653_3_gram264_run0_eq (box36653_3_gram264_run8_eq)

def box36653_3_gram264 : Tree 11 := .close 12 0x32606350325053a8a3546052543131805360815065305410
private theorem box36653_3_gram264_checked : box36653_3_gram264.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram263_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram264_run (by decide +kernel)

private def box36653_3_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram263_right.bind (run row36653Orientation.signs 8 0x61406120641040864063645361536052543165306520612053a8a35460524051543131805360815021505410))).map Grid.toRows)
private def box36653_3_gram265_run0 : Option (Grid 11) := box36653_3_gram265_run0Rows.map Grid.ofRows
private theorem box36653_3_gram265_run0_eq : (box36653_3_gram263_right.bind (run row36653Orientation.signs 8 0x61406120641040864063645361536052543165306520612053a8a35460524051543131805360815021505410)) = box36653_3_gram265_run0 := by decide +kernel

private def box36653_3_gram265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram265_run0.bind (run row36653Orientation.signs 8 0x61406120641040864063645361536052543165306520612053a8a354))).map Grid.toRows)
private def box36653_3_gram265_run8 : Option (Grid 11) := box36653_3_gram265_run8Rows.map Grid.ofRows
private theorem box36653_3_gram265_run8_eq : (box36653_3_gram265_run0.bind (run row36653Orientation.signs 8 0x61406120641040864063645361536052543165306520612053a8a354)) = box36653_3_gram265_run8 := by decide +kernel

private def box36653_3_gram265_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram265_run8.bind (run row36653Orientation.signs 6 0x614061206410408640636453))).map Grid.toRows)
private def box36653_3_gram265_run16 : Option (Grid 11) := box36653_3_gram265_run16Rows.map Grid.ofRows
private theorem box36653_3_gram265_run16_eq : (box36653_3_gram265_run8.bind (run row36653Orientation.signs 6 0x614061206410408640636453)) = box36653_3_gram265_run16 := by decide +kernel

private theorem box36653_3_gram265_run : box36653_3_gram263_right.bind (run row36653Orientation.signs 22 0x61406120641040864063645361536052543165306520612053a8a35460524051543131805360815021505410) = box36653_3_gram265_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x61406120641040864063645361536052543165306520612053a8a35460524051543131805360815021505410 box36653_3_gram265_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x61406120641040864063645361536052543165306520612053a8a354 box36653_3_gram265_run8_eq (box36653_3_gram265_run16_eq))

def box36653_3_gram265 : Tree 11 := .close 22 0x61406120641040864063645361536052543165306520612053a8a35460524051543131805360815021505410
private theorem box36653_3_gram265_checked : box36653_3_gram265.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram263_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram265_run (by decide +kernel)

def box36653_3_gram263 : Tree 11 := .split 9 0x326053a8a3846052531065a8a64343803180 0 5 (118754469714581) box36653_3_gram264 box36653_3_gram265
private theorem box36653_3_gram263_checked : box36653_3_gram263.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram262_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram263_run box36653_3_gram263_left_eq box36653_3_gram263_right_eq box36653_3_gram264_checked box36653_3_gram265_checked

private def box36653_3_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram262_right.bind (run row36653Orientation.signs 8 0x6532634165314380326031606520612061845063645381532153405360525431438031506530532053a832a8a285a3544083a34254314380318053603260541053108210421053a84286a285a38440838152605265804380318081308210))).map Grid.toRows)
private def box36653_3_gram266_run0 : Option (Grid 11) := box36653_3_gram266_run0Rows.map Grid.ofRows
private theorem box36653_3_gram266_run0_eq : (box36653_3_gram262_right.bind (run row36653Orientation.signs 8 0x6532634165314380326031606520612061845063645381532153405360525431438031506530532053a832a8a285a3544083a34254314380318053603260541053108210421053a84286a285a38440838152605265804380318081308210)) = box36653_3_gram266_run0 := by decide +kernel

private def box36653_3_gram266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram266_run0.bind (run row36653Orientation.signs 8 0x6532634165314380326031606520612061845063645381532153405360525431438031506530532053a832a8a285a3544083a34254314380318053603260541053108210421053a84286a285a384))).map Grid.toRows)
private def box36653_3_gram266_run8 : Option (Grid 11) := box36653_3_gram266_run8Rows.map Grid.ofRows
private theorem box36653_3_gram266_run8_eq : (box36653_3_gram266_run0.bind (run row36653Orientation.signs 8 0x6532634165314380326031606520612061845063645381532153405360525431438031506530532053a832a8a285a3544083a34254314380318053603260541053108210421053a84286a285a384)) = box36653_3_gram266_run8 := by decide +kernel

private def box36653_3_gram266_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram266_run8.bind (run row36653Orientation.signs 8 0x6532634165314380326031606520612061845063645381532153405360525431438031506530532053a832a8a285a3544083a34254314380318053603260))).map Grid.toRows)
private def box36653_3_gram266_run16 : Option (Grid 11) := box36653_3_gram266_run16Rows.map Grid.ofRows
private theorem box36653_3_gram266_run16_eq : (box36653_3_gram266_run8.bind (run row36653Orientation.signs 8 0x6532634165314380326031606520612061845063645381532153405360525431438031506530532053a832a8a285a3544083a34254314380318053603260)) = box36653_3_gram266_run16 := by decide +kernel

private def box36653_3_gram266_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram266_run16.bind (run row36653Orientation.signs 8 0x6532634165314380326031606520612061845063645381532153405360525431438031506530532053a832a8a285))).map Grid.toRows)
private def box36653_3_gram266_run24 : Option (Grid 11) := box36653_3_gram266_run24Rows.map Grid.ofRows
private theorem box36653_3_gram266_run24_eq : (box36653_3_gram266_run16.bind (run row36653Orientation.signs 8 0x6532634165314380326031606520612061845063645381532153405360525431438031506530532053a832a8a285)) = box36653_3_gram266_run24 := by decide +kernel

private def box36653_3_gram266_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram266_run24.bind (run row36653Orientation.signs 8 0x653263416531438032603160652061206184506364538153215340536052))).map Grid.toRows)
private def box36653_3_gram266_run32 : Option (Grid 11) := box36653_3_gram266_run32Rows.map Grid.ofRows
private theorem box36653_3_gram266_run32_eq : (box36653_3_gram266_run24.bind (run row36653Orientation.signs 8 0x653263416531438032603160652061206184506364538153215340536052)) = box36653_3_gram266_run32 := by decide +kernel

private def box36653_3_gram266_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram266_run32.bind (run row36653Orientation.signs 7 0x6532634165314380326031606520))).map Grid.toRows)
private def box36653_3_gram266_run40 : Option (Grid 11) := box36653_3_gram266_run40Rows.map Grid.ofRows
private theorem box36653_3_gram266_run40_eq : (box36653_3_gram266_run32.bind (run row36653Orientation.signs 7 0x6532634165314380326031606520)) = box36653_3_gram266_run40 := by decide +kernel

private theorem box36653_3_gram266_run : box36653_3_gram262_right.bind (run row36653Orientation.signs 47 0x6532634165314380326031606520612061845063645381532153405360525431438031506530532053a832a8a285a3544083a34254314380318053603260541053108210421053a84286a285a38440838152605265804380318081308210) = box36653_3_gram266_run40 :=
  run_from_eq row36653Orientation.signs 8 39 0x6532634165314380326031606520612061845063645381532153405360525431438031506530532053a832a8a285a3544083a34254314380318053603260541053108210421053a84286a285a38440838152605265804380318081308210 box36653_3_gram266_run0_eq (run_from_eq row36653Orientation.signs 8 31 0x6532634165314380326031606520612061845063645381532153405360525431438031506530532053a832a8a285a3544083a34254314380318053603260541053108210421053a84286a285a384 box36653_3_gram266_run8_eq (run_from_eq row36653Orientation.signs 8 23 0x6532634165314380326031606520612061845063645381532153405360525431438031506530532053a832a8a285a3544083a34254314380318053603260 box36653_3_gram266_run16_eq (run_from_eq row36653Orientation.signs 8 15 0x6532634165314380326031606520612061845063645381532153405360525431438031506530532053a832a8a285 box36653_3_gram266_run24_eq (run_from_eq row36653Orientation.signs 8 7 0x653263416531438032603160652061206184506364538153215340536052 box36653_3_gram266_run32_eq (box36653_3_gram266_run40_eq)))))

def box36653_3_gram266 : Tree 11 := .close 47 0x6532634165314380326031606520612061845063645381532153405360525431438031506530532053a832a8a285a3544083a34254314380318053603260541053108210421053a84286a285a38440838152605265804380318081308210
private theorem box36653_3_gram266_checked : box36653_3_gram266.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram262_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram266_run (by decide +kernel)

def box36653_3_gram262 : Tree 11 := .split 0 0x0 0 8 (170209619367749) box36653_3_gram263 box36653_3_gram266
private theorem box36653_3_gram262_checked : box36653_3_gram262.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram260_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram262_run box36653_3_gram262_left_eq box36653_3_gram262_right_eq box36653_3_gram263_checked box36653_3_gram266_checked

def box36653_3_gram260 : Tree 11 := .split 4 0x4083438040838130 5 8 (-144482044541166) box36653_3_gram261 box36653_3_gram262
private theorem box36653_3_gram260_checked : box36653_3_gram260.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram236_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram260_run box36653_3_gram260_left_eq box36653_3_gram260_right_eq box36653_3_gram261_checked box36653_3_gram262_checked

def box36653_3_gram236 : Tree 11 := .split 1 0x2150 0 8 (144482044541165) box36653_3_gram237 box36653_3_gram260
private theorem box36653_3_gram236_checked : box36653_3_gram236.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram235_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram236_run box36653_3_gram236_left_eq box36653_3_gram236_right_eq box36653_3_gram237_checked box36653_3_gram260_checked

private def box36653_3_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram235_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_3_gram267_run0 : Option (Grid 11) := box36653_3_gram267_run0Rows.map Grid.ofRows
private theorem box36653_3_gram267_run0_eq : (box36653_3_gram235_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_3_gram267_run0 := by decide +kernel

private theorem box36653_3_gram267_run : box36653_3_gram235_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_3_gram267_run0 :=
  box36653_3_gram267_run0_eq

private def box36653_3_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram267_run0 0 0 0 8 (144482044541165) false).map Grid.toRows)
private def box36653_3_gram267_left : Option (Grid 11) := box36653_3_gram267_leftRows.map Grid.ofRows
private theorem box36653_3_gram267_left_eq : splitChild? row36653Orientation.signs box36653_3_gram267_run0 0 0 0 8 (144482044541165) false = box36653_3_gram267_left := by decide +kernel

private def box36653_3_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram267_run0 0 0 0 8 (144482044541165) true).map Grid.toRows)
private def box36653_3_gram267_right : Option (Grid 11) := box36653_3_gram267_rightRows.map Grid.ofRows
private theorem box36653_3_gram267_right_eq : splitChild? row36653Orientation.signs box36653_3_gram267_run0 0 0 0 8 (144482044541165) true = box36653_3_gram267_right := by decide +kernel

private theorem box36653_3_gram268_run : box36653_3_gram267_left.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram267_left :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram267_left

private def box36653_3_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram267_left 0 0 5 8 (-144482044541166) false).map Grid.toRows)
private def box36653_3_gram268_left : Option (Grid 11) := box36653_3_gram268_leftRows.map Grid.ofRows
private theorem box36653_3_gram268_left_eq : splitChild? row36653Orientation.signs box36653_3_gram267_left 0 0 5 8 (-144482044541166) false = box36653_3_gram268_left := by decide +kernel

private def box36653_3_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram267_left 0 0 5 8 (-144482044541166) true).map Grid.toRows)
private def box36653_3_gram268_right : Option (Grid 11) := box36653_3_gram268_rightRows.map Grid.ofRows
private theorem box36653_3_gram268_right_eq : splitChild? row36653Orientation.signs box36653_3_gram267_left 0 0 5 8 (-144482044541166) true = box36653_3_gram268_right := by decide +kernel

private def box36653_3_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram268_left.bind (run row36653Orientation.signs 8 0x5460652054104086506260526430652065a8a64360524380652040856052405165805480))).map Grid.toRows)
private def box36653_3_gram269_run0 : Option (Grid 11) := box36653_3_gram269_run0Rows.map Grid.ofRows
private theorem box36653_3_gram269_run0_eq : (box36653_3_gram268_left.bind (run row36653Orientation.signs 8 0x5460652054104086506260526430652065a8a64360524380652040856052405165805480)) = box36653_3_gram269_run0 := by decide +kernel

private def box36653_3_gram269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram269_run0.bind (run row36653Orientation.signs 8 0x5460652054104086506260526430652065a8a643))).map Grid.toRows)
private def box36653_3_gram269_run8 : Option (Grid 11) := box36653_3_gram269_run8Rows.map Grid.ofRows
private theorem box36653_3_gram269_run8_eq : (box36653_3_gram269_run0.bind (run row36653Orientation.signs 8 0x5460652054104086506260526430652065a8a643)) = box36653_3_gram269_run8 := by decide +kernel

private def box36653_3_gram269_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram269_run8.bind (run row36653Orientation.signs 2 0x54606520))).map Grid.toRows)
private def box36653_3_gram269_run16 : Option (Grid 11) := box36653_3_gram269_run16Rows.map Grid.ofRows
private theorem box36653_3_gram269_run16_eq : (box36653_3_gram269_run8.bind (run row36653Orientation.signs 2 0x54606520)) = box36653_3_gram269_run16 := by decide +kernel

private theorem box36653_3_gram269_run : box36653_3_gram268_left.bind (run row36653Orientation.signs 18 0x5460652054104086506260526430652065a8a64360524380652040856052405165805480) = box36653_3_gram269_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x5460652054104086506260526430652065a8a64360524380652040856052405165805480 box36653_3_gram269_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x5460652054104086506260526430652065a8a643 box36653_3_gram269_run8_eq (box36653_3_gram269_run16_eq))

def box36653_3_gram269 : Tree 11 := .close 18 0x5460652054104086506260526430652065a8a64360524380652040856052405165805480
private theorem box36653_3_gram269_checked : box36653_3_gram269.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram268_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram269_run (by decide +kernel)

private theorem box36653_3_gram270_run : box36653_3_gram268_right.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram268_right :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram268_right

private def box36653_3_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram268_right 0 0 0 5 (170209619367749) false).map Grid.toRows)
private def box36653_3_gram270_left : Option (Grid 11) := box36653_3_gram270_leftRows.map Grid.ofRows
private theorem box36653_3_gram270_left_eq : splitChild? row36653Orientation.signs box36653_3_gram268_right 0 0 0 5 (170209619367749) false = box36653_3_gram270_left := by decide +kernel

private def box36653_3_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram268_right 0 0 0 5 (170209619367749) true).map Grid.toRows)
private def box36653_3_gram270_right : Option (Grid 11) := box36653_3_gram270_rightRows.map Grid.ofRows
private theorem box36653_3_gram270_right_eq : splitChild? row36653Orientation.signs box36653_3_gram268_right 0 0 0 5 (170209619367749) true = box36653_3_gram270_right := by decide +kernel

private def box36653_3_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram270_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_3_gram271_run0 : Option (Grid 11) := box36653_3_gram271_run0Rows.map Grid.ofRows
private theorem box36653_3_gram271_run0_eq : (box36653_3_gram270_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_3_gram271_run0 := by decide +kernel

private theorem box36653_3_gram271_run : box36653_3_gram270_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_3_gram271_run0 :=
  box36653_3_gram271_run0_eq

private def box36653_3_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram271_run0 0 0 0 8 (118754469714581) false).map Grid.toRows)
private def box36653_3_gram271_left : Option (Grid 11) := box36653_3_gram271_leftRows.map Grid.ofRows
private theorem box36653_3_gram271_left_eq : splitChild? row36653Orientation.signs box36653_3_gram271_run0 0 0 0 8 (118754469714581) false = box36653_3_gram271_left := by decide +kernel

private def box36653_3_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram271_run0 0 0 0 8 (118754469714581) true).map Grid.toRows)
private def box36653_3_gram271_right : Option (Grid 11) := box36653_3_gram271_rightRows.map Grid.ofRows
private theorem box36653_3_gram271_right_eq : splitChild? row36653Orientation.signs box36653_3_gram271_run0 0 0 0 8 (118754469714581) true = box36653_3_gram271_right := by decide +kernel

private def box36653_3_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram271_left.bind (run row36653Orientation.signs 8 0x60526520a0836052652065a8a384a64360524380652065a8a084a64360524051548043804051548065a8a6434051548043805310405154803180))).map Grid.toRows)
private def box36653_3_gram272_run0 : Option (Grid 11) := box36653_3_gram272_run0Rows.map Grid.ofRows
private theorem box36653_3_gram272_run0_eq : (box36653_3_gram271_left.bind (run row36653Orientation.signs 8 0x60526520a0836052652065a8a384a64360524380652065a8a084a64360524051548043804051548065a8a6434051548043805310405154803180)) = box36653_3_gram272_run0 := by decide +kernel

private def box36653_3_gram272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram272_run0.bind (run row36653Orientation.signs 8 0x60526520a0836052652065a8a384a64360524380652065a8a084a64360524051548043804051548065a8))).map Grid.toRows)
private def box36653_3_gram272_run8 : Option (Grid 11) := box36653_3_gram272_run8Rows.map Grid.ofRows
private theorem box36653_3_gram272_run8_eq : (box36653_3_gram272_run0.bind (run row36653Orientation.signs 8 0x60526520a0836052652065a8a384a64360524380652065a8a084a64360524051548043804051548065a8)) = box36653_3_gram272_run8 := by decide +kernel

private def box36653_3_gram272_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram272_run8.bind (run row36653Orientation.signs 8 0x60526520a0836052652065a8a384a64360524380652065a8a084))).map Grid.toRows)
private def box36653_3_gram272_run16 : Option (Grid 11) := box36653_3_gram272_run16Rows.map Grid.ofRows
private theorem box36653_3_gram272_run16_eq : (box36653_3_gram272_run8.bind (run row36653Orientation.signs 8 0x60526520a0836052652065a8a384a64360524380652065a8a084)) = box36653_3_gram272_run16 := by decide +kernel

private def box36653_3_gram272_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram272_run16.bind (run row36653Orientation.signs 5 0x60526520a08360526520))).map Grid.toRows)
private def box36653_3_gram272_run24 : Option (Grid 11) := box36653_3_gram272_run24Rows.map Grid.ofRows
private theorem box36653_3_gram272_run24_eq : (box36653_3_gram272_run16.bind (run row36653Orientation.signs 5 0x60526520a08360526520)) = box36653_3_gram272_run24 := by decide +kernel

private theorem box36653_3_gram272_run : box36653_3_gram271_left.bind (run row36653Orientation.signs 29 0x60526520a0836052652065a8a384a64360524380652065a8a084a64360524051548043804051548065a8a6434051548043805310405154803180) = box36653_3_gram272_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x60526520a0836052652065a8a384a64360524380652065a8a084a64360524051548043804051548065a8a6434051548043805310405154803180 box36653_3_gram272_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x60526520a0836052652065a8a384a64360524380652065a8a084a64360524051548043804051548065a8 box36653_3_gram272_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x60526520a0836052652065a8a384a64360524380652065a8a084 box36653_3_gram272_run16_eq (box36653_3_gram272_run24_eq)))

private def box36653_3_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram272_run24 0 0 5 8 (-118754469714583) false).map Grid.toRows)
private def box36653_3_gram272_left : Option (Grid 11) := box36653_3_gram272_leftRows.map Grid.ofRows
private theorem box36653_3_gram272_left_eq : splitChild? row36653Orientation.signs box36653_3_gram272_run24 0 0 5 8 (-118754469714583) false = box36653_3_gram272_left := by decide +kernel

private def box36653_3_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram272_run24 0 0 5 8 (-118754469714583) true).map Grid.toRows)
private def box36653_3_gram272_right : Option (Grid 11) := box36653_3_gram272_rightRows.map Grid.ofRows
private theorem box36653_3_gram272_right_eq : splitChild? row36653Orientation.signs box36653_3_gram272_run24 0 0 5 8 (-118754469714583) true = box36653_3_gram272_right := by decide +kernel

private def box36653_3_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram272_left.bind (run row36653Orientation.signs 6 0x40866052643065a840a6a685))).map Grid.toRows)
private def box36653_3_gram273_run0 : Option (Grid 11) := box36653_3_gram273_run0Rows.map Grid.ofRows
private theorem box36653_3_gram273_run0_eq : (box36653_3_gram272_left.bind (run row36653Orientation.signs 6 0x40866052643065a840a6a685)) = box36653_3_gram273_run0 := by decide +kernel

private theorem box36653_3_gram273_run : box36653_3_gram272_left.bind (run row36653Orientation.signs 6 0x40866052643065a840a6a685) = box36653_3_gram273_run0 :=
  box36653_3_gram273_run0_eq

def box36653_3_gram273 : Tree 11 := .close 6 0x40866052643065a840a6a685
private theorem box36653_3_gram273_checked : box36653_3_gram273.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram272_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram273_run (by decide +kernel)

private def box36653_3_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram272_right.bind (run row36653Orientation.signs 8 0x653263813281826165313260316081406140641053a84086a3544063614360524051643143803160541065a853a861844063a64364314380316040a6a685618453608150643065206120))).map Grid.toRows)
private def box36653_3_gram274_run0 : Option (Grid 11) := box36653_3_gram274_run0Rows.map Grid.ofRows
private theorem box36653_3_gram274_run0_eq : (box36653_3_gram272_right.bind (run row36653Orientation.signs 8 0x653263813281826165313260316081406140641053a84086a3544063614360524051643143803160541065a853a861844063a64364314380316040a6a685618453608150643065206120)) = box36653_3_gram274_run0 := by decide +kernel

private def box36653_3_gram274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram274_run0.bind (run row36653Orientation.signs 8 0x653263813281826165313260316081406140641053a84086a3544063614360524051643143803160541065a853a861844063a643643143803160))).map Grid.toRows)
private def box36653_3_gram274_run8 : Option (Grid 11) := box36653_3_gram274_run8Rows.map Grid.ofRows
private theorem box36653_3_gram274_run8_eq : (box36653_3_gram274_run0.bind (run row36653Orientation.signs 8 0x653263813281826165313260316081406140641053a84086a3544063614360524051643143803160541065a853a861844063a643643143803160)) = box36653_3_gram274_run8 := by decide +kernel

private def box36653_3_gram274_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram274_run8.bind (run row36653Orientation.signs 8 0x653263813281826165313260316081406140641053a84086a35440636143605240516431438031605410))).map Grid.toRows)
private def box36653_3_gram274_run16 : Option (Grid 11) := box36653_3_gram274_run16Rows.map Grid.ofRows
private theorem box36653_3_gram274_run16_eq : (box36653_3_gram274_run8.bind (run row36653Orientation.signs 8 0x653263813281826165313260316081406140641053a84086a35440636143605240516431438031605410)) = box36653_3_gram274_run16 := by decide +kernel

private def box36653_3_gram274_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram274_run16.bind (run row36653Orientation.signs 8 0x653263813281826165313260316081406140641053a84086a354))).map Grid.toRows)
private def box36653_3_gram274_run24 : Option (Grid 11) := box36653_3_gram274_run24Rows.map Grid.ofRows
private theorem box36653_3_gram274_run24_eq : (box36653_3_gram274_run16.bind (run row36653Orientation.signs 8 0x653263813281826165313260316081406140641053a84086a354)) = box36653_3_gram274_run24 := by decide +kernel

private def box36653_3_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram274_run24.bind (run row36653Orientation.signs 5 0x65326381328182616531))).map Grid.toRows)
private def box36653_3_gram274_run32 : Option (Grid 11) := box36653_3_gram274_run32Rows.map Grid.ofRows
private theorem box36653_3_gram274_run32_eq : (box36653_3_gram274_run24.bind (run row36653Orientation.signs 5 0x65326381328182616531)) = box36653_3_gram274_run32 := by decide +kernel

private theorem box36653_3_gram274_run : box36653_3_gram272_right.bind (run row36653Orientation.signs 37 0x653263813281826165313260316081406140641053a84086a3544063614360524051643143803160541065a853a861844063a64364314380316040a6a685618453608150643065206120) = box36653_3_gram274_run32 :=
  run_from_eq row36653Orientation.signs 8 29 0x653263813281826165313260316081406140641053a84086a3544063614360524051643143803160541065a853a861844063a64364314380316040a6a685618453608150643065206120 box36653_3_gram274_run0_eq (run_from_eq row36653Orientation.signs 8 21 0x653263813281826165313260316081406140641053a84086a3544063614360524051643143803160541065a853a861844063a643643143803160 box36653_3_gram274_run8_eq (run_from_eq row36653Orientation.signs 8 13 0x653263813281826165313260316081406140641053a84086a35440636143605240516431438031605410 box36653_3_gram274_run16_eq (run_from_eq row36653Orientation.signs 8 5 0x653263813281826165313260316081406140641053a84086a354 box36653_3_gram274_run24_eq (box36653_3_gram274_run32_eq))))

def box36653_3_gram274 : Tree 11 := .close 37 0x653263813281826165313260316081406140641053a84086a3544063614360524051643143803160541065a853a861844063a64364314380316040a6a685618453608150643065206120
private theorem box36653_3_gram274_checked : box36653_3_gram274.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram272_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram274_run (by decide +kernel)

def box36653_3_gram272 : Tree 11 := .split 29 0x60526520a0836052652065a8a384a64360524380652065a8a084a64360524051548043804051548065a8a6434051548043805310405154803180 5 8 (-118754469714583) box36653_3_gram273 box36653_3_gram274
private theorem box36653_3_gram272_checked : box36653_3_gram272.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram271_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram272_run box36653_3_gram272_left_eq box36653_3_gram272_right_eq box36653_3_gram273_checked box36653_3_gram274_checked

private def box36653_3_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram271_right.bind (run row36653Orientation.signs 8 0x40864063645360524051543143806520532065a853a8a3844063a64360524051548043803260652032104083605240516580548031808150))).map Grid.toRows)
private def box36653_3_gram275_run0 : Option (Grid 11) := box36653_3_gram275_run0Rows.map Grid.ofRows
private theorem box36653_3_gram275_run0_eq : (box36653_3_gram271_right.bind (run row36653Orientation.signs 8 0x40864063645360524051543143806520532065a853a8a3844063a64360524051548043803260652032104083605240516580548031808150)) = box36653_3_gram275_run0 := by decide +kernel

private def box36653_3_gram275_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram275_run0.bind (run row36653Orientation.signs 8 0x40864063645360524051543143806520532065a853a8a3844063a643605240515480438032606520))).map Grid.toRows)
private def box36653_3_gram275_run8 : Option (Grid 11) := box36653_3_gram275_run8Rows.map Grid.ofRows
private theorem box36653_3_gram275_run8_eq : (box36653_3_gram275_run0.bind (run row36653Orientation.signs 8 0x40864063645360524051543143806520532065a853a8a3844063a643605240515480438032606520)) = box36653_3_gram275_run8 := by decide +kernel

private def box36653_3_gram275_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram275_run8.bind (run row36653Orientation.signs 8 0x40864063645360524051543143806520532065a853a8a384))).map Grid.toRows)
private def box36653_3_gram275_run16 : Option (Grid 11) := box36653_3_gram275_run16Rows.map Grid.ofRows
private theorem box36653_3_gram275_run16_eq : (box36653_3_gram275_run8.bind (run row36653Orientation.signs 8 0x40864063645360524051543143806520532065a853a8a384)) = box36653_3_gram275_run16 := by decide +kernel

private def box36653_3_gram275_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram275_run16.bind (run row36653Orientation.signs 4 0x4086406364536052))).map Grid.toRows)
private def box36653_3_gram275_run24 : Option (Grid 11) := box36653_3_gram275_run24Rows.map Grid.ofRows
private theorem box36653_3_gram275_run24_eq : (box36653_3_gram275_run16.bind (run row36653Orientation.signs 4 0x4086406364536052)) = box36653_3_gram275_run24 := by decide +kernel

private theorem box36653_3_gram275_run : box36653_3_gram271_right.bind (run row36653Orientation.signs 28 0x40864063645360524051543143806520532065a853a8a3844063a64360524051548043803260652032104083605240516580548031808150) = box36653_3_gram275_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x40864063645360524051543143806520532065a853a8a3844063a64360524051548043803260652032104083605240516580548031808150 box36653_3_gram275_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x40864063645360524051543143806520532065a853a8a3844063a643605240515480438032606520 box36653_3_gram275_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x40864063645360524051543143806520532065a853a8a384 box36653_3_gram275_run16_eq (box36653_3_gram275_run24_eq)))

def box36653_3_gram275 : Tree 11 := .close 28 0x40864063645360524051543143806520532065a853a8a3844063a64360524051548043803260652032104083605240516580548031808150
private theorem box36653_3_gram275_checked : box36653_3_gram275.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram271_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram275_run (by decide +kernel)

def box36653_3_gram271 : Tree 11 := .split 1 0x2150 0 8 (118754469714581) box36653_3_gram272 box36653_3_gram275
private theorem box36653_3_gram271_checked : box36653_3_gram271.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram270_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram271_run box36653_3_gram271_left_eq box36653_3_gram271_right_eq box36653_3_gram272_checked box36653_3_gram275_checked

private def box36653_3_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram270_right.bind (run row36653Orientation.signs 3 0x408540515480))).map Grid.toRows)
private def box36653_3_gram276_run0 : Option (Grid 11) := box36653_3_gram276_run0Rows.map Grid.ofRows
private theorem box36653_3_gram276_run0_eq : (box36653_3_gram270_right.bind (run row36653Orientation.signs 3 0x408540515480)) = box36653_3_gram276_run0 := by decide +kernel

private theorem box36653_3_gram276_run : box36653_3_gram270_right.bind (run row36653Orientation.signs 3 0x408540515480) = box36653_3_gram276_run0 :=
  box36653_3_gram276_run0_eq

private def box36653_3_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram276_run0 0 0 0 8 (118754469714581) false).map Grid.toRows)
private def box36653_3_gram276_left : Option (Grid 11) := box36653_3_gram276_leftRows.map Grid.ofRows
private theorem box36653_3_gram276_left_eq : splitChild? row36653Orientation.signs box36653_3_gram276_run0 0 0 0 8 (118754469714581) false = box36653_3_gram276_left := by decide +kernel

private def box36653_3_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram276_run0 0 0 0 8 (118754469714581) true).map Grid.toRows)
private def box36653_3_gram276_right : Option (Grid 11) := box36653_3_gram276_rightRows.map Grid.ofRows
private theorem box36653_3_gram276_right_eq : splitChild? row36653Orientation.signs box36653_3_gram276_run0 0 0 0 8 (118754469714581) true = box36653_3_gram276_right := by decide +kernel

private def box36653_3_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram276_left.bind (run row36653Orientation.signs 8 0x4086608440636052405164306520541040636052652065a8a6436052438065a8a643405154804380))).map Grid.toRows)
private def box36653_3_gram277_run0 : Option (Grid 11) := box36653_3_gram277_run0Rows.map Grid.ofRows
private theorem box36653_3_gram277_run0_eq : (box36653_3_gram276_left.bind (run row36653Orientation.signs 8 0x4086608440636052405164306520541040636052652065a8a6436052438065a8a643405154804380)) = box36653_3_gram277_run0 := by decide +kernel

private def box36653_3_gram277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram277_run0.bind (run row36653Orientation.signs 8 0x4086608440636052405164306520541040636052652065a8))).map Grid.toRows)
private def box36653_3_gram277_run8 : Option (Grid 11) := box36653_3_gram277_run8Rows.map Grid.ofRows
private theorem box36653_3_gram277_run8_eq : (box36653_3_gram277_run0.bind (run row36653Orientation.signs 8 0x4086608440636052405164306520541040636052652065a8)) = box36653_3_gram277_run8 := by decide +kernel

private def box36653_3_gram277_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram277_run8.bind (run row36653Orientation.signs 4 0x4086608440636052))).map Grid.toRows)
private def box36653_3_gram277_run16 : Option (Grid 11) := box36653_3_gram277_run16Rows.map Grid.ofRows
private theorem box36653_3_gram277_run16_eq : (box36653_3_gram277_run8.bind (run row36653Orientation.signs 4 0x4086608440636052)) = box36653_3_gram277_run16 := by decide +kernel

private theorem box36653_3_gram277_run : box36653_3_gram276_left.bind (run row36653Orientation.signs 20 0x4086608440636052405164306520541040636052652065a8a6436052438065a8a643405154804380) = box36653_3_gram277_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x4086608440636052405164306520541040636052652065a8a6436052438065a8a643405154804380 box36653_3_gram277_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x4086608440636052405164306520541040636052652065a8 box36653_3_gram277_run8_eq (box36653_3_gram277_run16_eq))

def box36653_3_gram277 : Tree 11 := .close 20 0x4086608440636052405164306520541040636052652065a8a6436052438065a8a643405154804380
private theorem box36653_3_gram277_checked : box36653_3_gram277.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram276_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram277_run (by decide +kernel)

private def box36653_3_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram276_right.bind (run row36653Orientation.signs 8 0x5041408640636052438064306520408560524051658054804380))).map Grid.toRows)
private def box36653_3_gram278_run0 : Option (Grid 11) := box36653_3_gram278_run0Rows.map Grid.ofRows
private theorem box36653_3_gram278_run0_eq : (box36653_3_gram276_right.bind (run row36653Orientation.signs 8 0x5041408640636052438064306520408560524051658054804380)) = box36653_3_gram278_run0 := by decide +kernel

private def box36653_3_gram278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram278_run0.bind (run row36653Orientation.signs 5 0x50414086406360524380))).map Grid.toRows)
private def box36653_3_gram278_run8 : Option (Grid 11) := box36653_3_gram278_run8Rows.map Grid.ofRows
private theorem box36653_3_gram278_run8_eq : (box36653_3_gram278_run0.bind (run row36653Orientation.signs 5 0x50414086406360524380)) = box36653_3_gram278_run8 := by decide +kernel

private theorem box36653_3_gram278_run : box36653_3_gram276_right.bind (run row36653Orientation.signs 13 0x5041408640636052438064306520408560524051658054804380) = box36653_3_gram278_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x5041408640636052438064306520408560524051658054804380 box36653_3_gram278_run0_eq (box36653_3_gram278_run8_eq)

def box36653_3_gram278 : Tree 11 := .close 13 0x5041408640636052438064306520408560524051658054804380
private theorem box36653_3_gram278_checked : box36653_3_gram278.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram276_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram278_run (by decide +kernel)

def box36653_3_gram276 : Tree 11 := .split 3 0x408540515480 0 8 (118754469714581) box36653_3_gram277 box36653_3_gram278
private theorem box36653_3_gram276_checked : box36653_3_gram276.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram270_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram276_run box36653_3_gram276_left_eq box36653_3_gram276_right_eq box36653_3_gram277_checked box36653_3_gram278_checked

def box36653_3_gram270 : Tree 11 := .split 0 0x0 0 5 (170209619367749) box36653_3_gram271 box36653_3_gram276
private theorem box36653_3_gram270_checked : box36653_3_gram270.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram268_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram270_run box36653_3_gram270_left_eq box36653_3_gram270_right_eq box36653_3_gram271_checked box36653_3_gram276_checked

def box36653_3_gram268 : Tree 11 := .split 0 0x0 5 8 (-144482044541166) box36653_3_gram269 box36653_3_gram270
private theorem box36653_3_gram268_checked : box36653_3_gram268.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram267_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram268_run box36653_3_gram268_left_eq box36653_3_gram268_right_eq box36653_3_gram269_checked box36653_3_gram270_checked

private def box36653_3_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram267_right.bind (run row36653Orientation.signs 8 0x105454634063536250626052653154315360436032603160652053a8a354406361436052405143805360316065206120541053a8a38461844063605243806430652040635362605240514380652085105410408560524051658054808130))).map Grid.toRows)
private def box36653_3_gram279_run0 : Option (Grid 11) := box36653_3_gram279_run0Rows.map Grid.ofRows
private theorem box36653_3_gram279_run0_eq : (box36653_3_gram267_right.bind (run row36653Orientation.signs 8 0x105454634063536250626052653154315360436032603160652053a8a354406361436052405143805360316065206120541053a8a38461844063605243806430652040635362605240514380652085105410408560524051658054808130)) = box36653_3_gram279_run0 := by decide +kernel

private def box36653_3_gram279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram279_run0.bind (run row36653Orientation.signs 8 0x105454634063536250626052653154315360436032603160652053a8a354406361436052405143805360316065206120541053a8a384618440636052438064306520406353626052405143806520))).map Grid.toRows)
private def box36653_3_gram279_run8 : Option (Grid 11) := box36653_3_gram279_run8Rows.map Grid.ofRows
private theorem box36653_3_gram279_run8_eq : (box36653_3_gram279_run0.bind (run row36653Orientation.signs 8 0x105454634063536250626052653154315360436032603160652053a8a354406361436052405143805360316065206120541053a8a384618440636052438064306520406353626052405143806520)) = box36653_3_gram279_run8 := by decide +kernel

private def box36653_3_gram279_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram279_run8.bind (run row36653Orientation.signs 8 0x105454634063536250626052653154315360436032603160652053a8a354406361436052405143805360316065206120541053a8a3846184406360524380))).map Grid.toRows)
private def box36653_3_gram279_run16 : Option (Grid 11) := box36653_3_gram279_run16Rows.map Grid.ofRows
private theorem box36653_3_gram279_run16_eq : (box36653_3_gram279_run8.bind (run row36653Orientation.signs 8 0x105454634063536250626052653154315360436032603160652053a8a354406361436052405143805360316065206120541053a8a3846184406360524380)) = box36653_3_gram279_run16 := by decide +kernel

private def box36653_3_gram279_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram279_run16.bind (run row36653Orientation.signs 8 0x105454634063536250626052653154315360436032603160652053a8a35440636143605240514380536031606520))).map Grid.toRows)
private def box36653_3_gram279_run24 : Option (Grid 11) := box36653_3_gram279_run24Rows.map Grid.ofRows
private theorem box36653_3_gram279_run24_eq : (box36653_3_gram279_run16.bind (run row36653Orientation.signs 8 0x105454634063536250626052653154315360436032603160652053a8a35440636143605240514380536031606520)) = box36653_3_gram279_run24 := by decide +kernel

private def box36653_3_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram279_run24.bind (run row36653Orientation.signs 8 0x105454634063536250626052653154315360436032603160652053a8a354))).map Grid.toRows)
private def box36653_3_gram279_run32 : Option (Grid 11) := box36653_3_gram279_run32Rows.map Grid.ofRows
private theorem box36653_3_gram279_run32_eq : (box36653_3_gram279_run24.bind (run row36653Orientation.signs 8 0x105454634063536250626052653154315360436032603160652053a8a354)) = box36653_3_gram279_run32 := by decide +kernel

private def box36653_3_gram279_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram279_run32.bind (run row36653Orientation.signs 7 0x1054546340635362506260526531))).map Grid.toRows)
private def box36653_3_gram279_run40 : Option (Grid 11) := box36653_3_gram279_run40Rows.map Grid.ofRows
private theorem box36653_3_gram279_run40_eq : (box36653_3_gram279_run32.bind (run row36653Orientation.signs 7 0x1054546340635362506260526531)) = box36653_3_gram279_run40 := by decide +kernel

private theorem box36653_3_gram279_run : box36653_3_gram267_right.bind (run row36653Orientation.signs 47 0x105454634063536250626052653154315360436032603160652053a8a354406361436052405143805360316065206120541053a8a38461844063605243806430652040635362605240514380652085105410408560524051658054808130) = box36653_3_gram279_run40 :=
  run_from_eq row36653Orientation.signs 8 39 0x105454634063536250626052653154315360436032603160652053a8a354406361436052405143805360316065206120541053a8a38461844063605243806430652040635362605240514380652085105410408560524051658054808130 box36653_3_gram279_run0_eq (run_from_eq row36653Orientation.signs 8 31 0x105454634063536250626052653154315360436032603160652053a8a354406361436052405143805360316065206120541053a8a384618440636052438064306520406353626052405143806520 box36653_3_gram279_run8_eq (run_from_eq row36653Orientation.signs 8 23 0x105454634063536250626052653154315360436032603160652053a8a354406361436052405143805360316065206120541053a8a3846184406360524380 box36653_3_gram279_run16_eq (run_from_eq row36653Orientation.signs 8 15 0x105454634063536250626052653154315360436032603160652053a8a35440636143605240514380536031606520 box36653_3_gram279_run24_eq (run_from_eq row36653Orientation.signs 8 7 0x105454634063536250626052653154315360436032603160652053a8a354 box36653_3_gram279_run32_eq (box36653_3_gram279_run40_eq)))))

def box36653_3_gram279 : Tree 11 := .close 47 0x105454634063536250626052653154315360436032603160652053a8a354406361436052405143805360316065206120541053a8a38461844063605243806430652040635362605240514380652085105410408560524051658054808130
private theorem box36653_3_gram279_checked : box36653_3_gram279.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram267_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram279_run (by decide +kernel)

def box36653_3_gram267 : Tree 11 := .split 2 0x40512150 0 8 (144482044541165) box36653_3_gram268 box36653_3_gram279
private theorem box36653_3_gram267_checked : box36653_3_gram267.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram235_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram267_run box36653_3_gram267_left_eq box36653_3_gram267_right_eq box36653_3_gram268_checked box36653_3_gram279_checked

def box36653_3_gram235 : Tree 11 := .split 0 0x0 0 5 (144482044541165) box36653_3_gram236 box36653_3_gram267
theorem box36653_3_gram235_checked : box36653_3_gram235.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram234_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram235_run box36653_3_gram235_left_eq box36653_3_gram235_right_eq box36653_3_gram236_checked box36653_3_gram267_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

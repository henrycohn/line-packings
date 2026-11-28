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
private theorem box36653_0_gram199_run : box36653_0_gram198_left.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram198_left :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram198_left

private def box36653_0_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram198_left 0 0 0 5 (142622073275567) false).map Grid.toRows)
private def box36653_0_gram199_left : Option (Grid 11) := box36653_0_gram199_leftRows.map Grid.ofRows
private theorem box36653_0_gram199_left_eq : splitChild? row36653Orientation.signs box36653_0_gram198_left 0 0 0 5 (142622073275567) false = box36653_0_gram199_left := by decide +kernel

private def box36653_0_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram198_left 0 0 0 5 (142622073275567) true).map Grid.toRows)
private def box36653_0_gram199_right : Option (Grid 11) := box36653_0_gram199_rightRows.map Grid.ofRows
private theorem box36653_0_gram199_right_eq : splitChild? row36653Orientation.signs box36653_0_gram198_left 0 0 0 5 (142622073275567) true = box36653_0_gram199_right := by decide +kernel

private def box36653_0_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram199_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_0_gram200_run0 : Option (Grid 11) := box36653_0_gram200_run0Rows.map Grid.ofRows
private theorem box36653_0_gram200_run0_eq : (box36653_0_gram199_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_0_gram200_run0 := by decide +kernel

private theorem box36653_0_gram200_run : box36653_0_gram199_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_0_gram200_run0 :=
  box36653_0_gram200_run0_eq

private def box36653_0_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram200_run0 0 0 0 8 (142622073275567) false).map Grid.toRows)
private def box36653_0_gram200_left : Option (Grid 11) := box36653_0_gram200_leftRows.map Grid.ofRows
private theorem box36653_0_gram200_left_eq : splitChild? row36653Orientation.signs box36653_0_gram200_run0 0 0 0 8 (142622073275567) false = box36653_0_gram200_left := by decide +kernel

private def box36653_0_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram200_run0 0 0 0 8 (142622073275567) true).map Grid.toRows)
private def box36653_0_gram200_right : Option (Grid 11) := box36653_0_gram200_rightRows.map Grid.ofRows
private theorem box36653_0_gram200_right_eq : splitChild? row36653Orientation.signs box36653_0_gram200_run0 0 0 0 8 (142622073275567) true = box36653_0_gram200_right := by decide +kernel

private def box36653_0_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram200_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_0_gram201_run0 : Option (Grid 11) := box36653_0_gram201_run0Rows.map Grid.ofRows
private theorem box36653_0_gram201_run0_eq : (box36653_0_gram200_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_0_gram201_run0 := by decide +kernel

private theorem box36653_0_gram201_run : box36653_0_gram200_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_0_gram201_run0 :=
  box36653_0_gram201_run0_eq

private def box36653_0_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram201_run0 0 0 5 8 (-142622073275568) false).map Grid.toRows)
private def box36653_0_gram201_left : Option (Grid 11) := box36653_0_gram201_leftRows.map Grid.ofRows
private theorem box36653_0_gram201_left_eq : splitChild? row36653Orientation.signs box36653_0_gram201_run0 0 0 5 8 (-142622073275568) false = box36653_0_gram201_left := by decide +kernel

private def box36653_0_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram201_run0 0 0 5 8 (-142622073275568) true).map Grid.toRows)
private def box36653_0_gram201_right : Option (Grid 11) := box36653_0_gram201_rightRows.map Grid.ofRows
private theorem box36653_0_gram201_right_eq : splitChild? row36653Orientation.signs box36653_0_gram201_run0 0 0 5 8 (-142622073275568) true = box36653_0_gram201_right := by decide +kernel

private def box36653_0_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram201_left.bind (run row36653Orientation.signs 8 0xa052a685a2856052821065a854a882a581a5))).map Grid.toRows)
private def box36653_0_gram202_run0 : Option (Grid 11) := box36653_0_gram202_run0Rows.map Grid.ofRows
private theorem box36653_0_gram202_run0_eq : (box36653_0_gram201_left.bind (run row36653Orientation.signs 8 0xa052a685a2856052821065a854a882a581a5)) = box36653_0_gram202_run0 := by decide +kernel

private def box36653_0_gram202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram202_run0.bind (run row36653Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36653_0_gram202_run8 : Option (Grid 11) := box36653_0_gram202_run8Rows.map Grid.ofRows
private theorem box36653_0_gram202_run8_eq : (box36653_0_gram202_run0.bind (run row36653Orientation.signs 1 0xa052)) = box36653_0_gram202_run8 := by decide +kernel

private theorem box36653_0_gram202_run : box36653_0_gram201_left.bind (run row36653Orientation.signs 9 0xa052a685a2856052821065a854a882a581a5) = box36653_0_gram202_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa052a685a2856052821065a854a882a581a5 box36653_0_gram202_run0_eq (box36653_0_gram202_run8_eq)

private def box36653_0_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram202_run8 0 0 0 5 (116609310415177) false).map Grid.toRows)
private def box36653_0_gram202_left : Option (Grid 11) := box36653_0_gram202_leftRows.map Grid.ofRows
private theorem box36653_0_gram202_left_eq : splitChild? row36653Orientation.signs box36653_0_gram202_run8 0 0 0 5 (116609310415177) false = box36653_0_gram202_left := by decide +kernel

private def box36653_0_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram202_run8 0 0 0 5 (116609310415177) true).map Grid.toRows)
private def box36653_0_gram202_right : Option (Grid 11) := box36653_0_gram202_rightRows.map Grid.ofRows
private theorem box36653_0_gram202_right_eq : splitChild? row36653Orientation.signs box36653_0_gram202_run8 0 0 0 5 (116609310415177) true = box36653_0_gram202_right := by decide +kernel

private def box36653_0_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram202_left.bind (run row36653Orientation.signs 7 0x618464a0a0526120405181502150))).map Grid.toRows)
private def box36653_0_gram203_run0 : Option (Grid 11) := box36653_0_gram203_run0Rows.map Grid.ofRows
private theorem box36653_0_gram203_run0_eq : (box36653_0_gram202_left.bind (run row36653Orientation.signs 7 0x618464a0a0526120405181502150)) = box36653_0_gram203_run0 := by decide +kernel

private theorem box36653_0_gram203_run : box36653_0_gram202_left.bind (run row36653Orientation.signs 7 0x618464a0a0526120405181502150) = box36653_0_gram203_run0 :=
  box36653_0_gram203_run0_eq

private def box36653_0_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram203_run0 0 0 0 8 (116609310415177) false).map Grid.toRows)
private def box36653_0_gram203_left : Option (Grid 11) := box36653_0_gram203_leftRows.map Grid.ofRows
private theorem box36653_0_gram203_left_eq : splitChild? row36653Orientation.signs box36653_0_gram203_run0 0 0 0 8 (116609310415177) false = box36653_0_gram203_left := by decide +kernel

private def box36653_0_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram203_run0 0 0 0 8 (116609310415177) true).map Grid.toRows)
private def box36653_0_gram203_right : Option (Grid 11) := box36653_0_gram203_rightRows.map Grid.ofRows
private theorem box36653_0_gram203_right_eq : splitChild? row36653Orientation.signs box36653_0_gram203_run0 0 0 0 8 (116609310415177) true = box36653_0_gram203_right := by decide +kernel

private def box36653_0_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram203_left.bind (run row36653Orientation.signs 6 0xa450541040a5a083a360a083))).map Grid.toRows)
private def box36653_0_gram204_run0 : Option (Grid 11) := box36653_0_gram204_run0Rows.map Grid.ofRows
private theorem box36653_0_gram204_run0_eq : (box36653_0_gram203_left.bind (run row36653Orientation.signs 6 0xa450541040a5a083a360a083)) = box36653_0_gram204_run0 := by decide +kernel

private theorem box36653_0_gram204_run : box36653_0_gram203_left.bind (run row36653Orientation.signs 6 0xa450541040a5a083a360a083) = box36653_0_gram204_run0 :=
  box36653_0_gram204_run0_eq

def box36653_0_gram204 : Tree 11 := .close 6 0xa450541040a5a083a360a083
private theorem box36653_0_gram204_checked : box36653_0_gram204.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram203_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram204_run (by decide +kernel)

private def box36653_0_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram203_right.bind (run row36653Orientation.signs 8 0xa054a083a360541040a5a0834063a052a342438042104286a285408564314380318081508210))).map Grid.toRows)
private def box36653_0_gram205_run0 : Option (Grid 11) := box36653_0_gram205_run0Rows.map Grid.ofRows
private theorem box36653_0_gram205_run0_eq : (box36653_0_gram203_right.bind (run row36653Orientation.signs 8 0xa054a083a360541040a5a0834063a052a342438042104286a285408564314380318081508210)) = box36653_0_gram205_run0 := by decide +kernel

private def box36653_0_gram205_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram205_run0.bind (run row36653Orientation.signs 8 0xa054a083a360541040a5a0834063a052a34243804210))).map Grid.toRows)
private def box36653_0_gram205_run8 : Option (Grid 11) := box36653_0_gram205_run8Rows.map Grid.ofRows
private theorem box36653_0_gram205_run8_eq : (box36653_0_gram205_run0.bind (run row36653Orientation.signs 8 0xa054a083a360541040a5a0834063a052a34243804210)) = box36653_0_gram205_run8 := by decide +kernel

private def box36653_0_gram205_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram205_run8.bind (run row36653Orientation.signs 3 0xa054a083a360))).map Grid.toRows)
private def box36653_0_gram205_run16 : Option (Grid 11) := box36653_0_gram205_run16Rows.map Grid.ofRows
private theorem box36653_0_gram205_run16_eq : (box36653_0_gram205_run8.bind (run row36653Orientation.signs 3 0xa054a083a360)) = box36653_0_gram205_run16 := by decide +kernel

private theorem box36653_0_gram205_run : box36653_0_gram203_right.bind (run row36653Orientation.signs 19 0xa054a083a360541040a5a0834063a052a342438042104286a285408564314380318081508210) = box36653_0_gram205_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0xa054a083a360541040a5a0834063a052a342438042104286a285408564314380318081508210 box36653_0_gram205_run0_eq (run_from_eq row36653Orientation.signs 8 3 0xa054a083a360541040a5a0834063a052a34243804210 box36653_0_gram205_run8_eq (box36653_0_gram205_run16_eq))

def box36653_0_gram205 : Tree 11 := .close 19 0xa054a083a360541040a5a0834063a052a342438042104286a285408564314380318081508210
private theorem box36653_0_gram205_checked : box36653_0_gram205.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram203_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram205_run (by decide +kernel)

def box36653_0_gram203 : Tree 11 := .split 7 0x618464a0a0526120405181502150 0 8 (116609310415177) box36653_0_gram204 box36653_0_gram205
private theorem box36653_0_gram203_checked : box36653_0_gram203.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram202_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram203_run box36653_0_gram203_left_eq box36653_0_gram203_right_eq box36653_0_gram204_checked box36653_0_gram205_checked

private def box36653_0_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram202_right.bind (run row36653Orientation.signs 8 0x50626052654265a054a042a0a2504286a254a054a0836480a36064305410421040a64286a685a08364a04380a36082606520a6854085605240516520))).map Grid.toRows)
private def box36653_0_gram206_run0 : Option (Grid 11) := box36653_0_gram206_run0Rows.map Grid.ofRows
private theorem box36653_0_gram206_run0_eq : (box36653_0_gram202_right.bind (run row36653Orientation.signs 8 0x50626052654265a054a042a0a2504286a254a054a0836480a36064305410421040a64286a685a08364a04380a36082606520a6854085605240516520)) = box36653_0_gram206_run0 := by decide +kernel

private def box36653_0_gram206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram206_run0.bind (run row36653Orientation.signs 8 0x50626052654265a054a042a0a2504286a254a054a0836480a36064305410421040a64286a685a08364a04380))).map Grid.toRows)
private def box36653_0_gram206_run8 : Option (Grid 11) := box36653_0_gram206_run8Rows.map Grid.ofRows
private theorem box36653_0_gram206_run8_eq : (box36653_0_gram206_run0.bind (run row36653Orientation.signs 8 0x50626052654265a054a042a0a2504286a254a054a0836480a36064305410421040a64286a685a08364a04380)) = box36653_0_gram206_run8 := by decide +kernel

private def box36653_0_gram206_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram206_run8.bind (run row36653Orientation.signs 8 0x50626052654265a054a042a0a2504286a254a054a0836480a3606430))).map Grid.toRows)
private def box36653_0_gram206_run16 : Option (Grid 11) := box36653_0_gram206_run16Rows.map Grid.ofRows
private theorem box36653_0_gram206_run16_eq : (box36653_0_gram206_run8.bind (run row36653Orientation.signs 8 0x50626052654265a054a042a0a2504286a254a054a0836480a3606430)) = box36653_0_gram206_run16 := by decide +kernel

private def box36653_0_gram206_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram206_run16.bind (run row36653Orientation.signs 6 0x50626052654265a054a042a0))).map Grid.toRows)
private def box36653_0_gram206_run24 : Option (Grid 11) := box36653_0_gram206_run24Rows.map Grid.ofRows
private theorem box36653_0_gram206_run24_eq : (box36653_0_gram206_run16.bind (run row36653Orientation.signs 6 0x50626052654265a054a042a0)) = box36653_0_gram206_run24 := by decide +kernel

private theorem box36653_0_gram206_run : box36653_0_gram202_right.bind (run row36653Orientation.signs 30 0x50626052654265a054a042a0a2504286a254a054a0836480a36064305410421040a64286a685a08364a04380a36082606520a6854085605240516520) = box36653_0_gram206_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x50626052654265a054a042a0a2504286a254a054a0836480a36064305410421040a64286a685a08364a04380a36082606520a6854085605240516520 box36653_0_gram206_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x50626052654265a054a042a0a2504286a254a054a0836480a36064305410421040a64286a685a08364a04380 box36653_0_gram206_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x50626052654265a054a042a0a2504286a254a054a0836480a3606430 box36653_0_gram206_run16_eq (box36653_0_gram206_run24_eq)))

def box36653_0_gram206 : Tree 11 := .close 30 0x50626052654265a054a042a0a2504286a254a054a0836480a36064305410421040a64286a685a08364a04380a36082606520a6854085605240516520
private theorem box36653_0_gram206_checked : box36653_0_gram206.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram202_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram206_run (by decide +kernel)

def box36653_0_gram202 : Tree 11 := .split 9 0xa052a685a2856052821065a854a882a581a5 0 5 (116609310415177) box36653_0_gram203 box36653_0_gram206
private theorem box36653_0_gram202_checked : box36653_0_gram202.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram201_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram202_run box36653_0_gram202_left_eq box36653_0_gram202_right_eq box36653_0_gram203_checked box36653_0_gram206_checked

private theorem box36653_0_gram207_run : box36653_0_gram201_right.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram201_right :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram201_right

private def box36653_0_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram201_right 0 0 0 5 (116609310415177) false).map Grid.toRows)
private def box36653_0_gram207_left : Option (Grid 11) := box36653_0_gram207_leftRows.map Grid.ofRows
private theorem box36653_0_gram207_left_eq : splitChild? row36653Orientation.signs box36653_0_gram201_right 0 0 0 5 (116609310415177) false = box36653_0_gram207_left := by decide +kernel

private def box36653_0_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram201_right 0 0 0 5 (116609310415177) true).map Grid.toRows)
private def box36653_0_gram207_right : Option (Grid 11) := box36653_0_gram207_rightRows.map Grid.ofRows
private theorem box36653_0_gram207_right_eq : splitChild? row36653Orientation.signs box36653_0_gram201_right 0 0 0 5 (116609310415177) true = box36653_0_gram207_right := by decide +kernel

private def box36653_0_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram207_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_0_gram208_run0 : Option (Grid 11) := box36653_0_gram208_run0Rows.map Grid.ofRows
private theorem box36653_0_gram208_run0_eq : (box36653_0_gram207_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_0_gram208_run0 := by decide +kernel

private theorem box36653_0_gram208_run : box36653_0_gram207_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_0_gram208_run0 :=
  box36653_0_gram208_run0_eq

private def box36653_0_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram208_run0 0 0 0 8 (116609310415177) false).map Grid.toRows)
private def box36653_0_gram208_left : Option (Grid 11) := box36653_0_gram208_leftRows.map Grid.ofRows
private theorem box36653_0_gram208_left_eq : splitChild? row36653Orientation.signs box36653_0_gram208_run0 0 0 0 8 (116609310415177) false = box36653_0_gram208_left := by decide +kernel

private def box36653_0_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram208_run0 0 0 0 8 (116609310415177) true).map Grid.toRows)
private def box36653_0_gram208_right : Option (Grid 11) := box36653_0_gram208_rightRows.map Grid.ofRows
private theorem box36653_0_gram208_right_eq : splitChild? row36653Orientation.signs box36653_0_gram208_run0 0 0 0 8 (116609310415177) true = box36653_0_gram208_right := by decide +kernel

private def box36653_0_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram208_left.bind (run row36653Orientation.signs 3 0x8210a0838150))).map Grid.toRows)
private def box36653_0_gram209_run0 : Option (Grid 11) := box36653_0_gram209_run0Rows.map Grid.ofRows
private theorem box36653_0_gram209_run0_eq : (box36653_0_gram208_left.bind (run row36653Orientation.signs 3 0x8210a0838150)) = box36653_0_gram209_run0 := by decide +kernel

private theorem box36653_0_gram209_run : box36653_0_gram208_left.bind (run row36653Orientation.signs 3 0x8210a0838150) = box36653_0_gram209_run0 :=
  box36653_0_gram209_run0_eq

private def box36653_0_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram209_run0 0 0 5 8 (-116609310415178) false).map Grid.toRows)
private def box36653_0_gram209_left : Option (Grid 11) := box36653_0_gram209_leftRows.map Grid.ofRows
private theorem box36653_0_gram209_left_eq : splitChild? row36653Orientation.signs box36653_0_gram209_run0 0 0 5 8 (-116609310415178) false = box36653_0_gram209_left := by decide +kernel

private def box36653_0_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram209_run0 0 0 5 8 (-116609310415178) true).map Grid.toRows)
private def box36653_0_gram209_right : Option (Grid 11) := box36653_0_gram209_rightRows.map Grid.ofRows
private theorem box36653_0_gram209_right_eq : splitChild? row36653Orientation.signs box36653_0_gram209_run0 0 0 5 8 (-116609310415178) true = box36653_0_gram209_right := by decide +kernel

private def box36653_0_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram209_left.bind (run row36653Orientation.signs 8 0xa32132a0a380a1803180815050a8a085a052a285))).map Grid.toRows)
private def box36653_0_gram210_run0 : Option (Grid 11) := box36653_0_gram210_run0Rows.map Grid.ofRows
private theorem box36653_0_gram210_run0_eq : (box36653_0_gram209_left.bind (run row36653Orientation.signs 8 0xa32132a0a380a1803180815050a8a085a052a285)) = box36653_0_gram210_run0 := by decide +kernel

private def box36653_0_gram210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram210_run0.bind (run row36653Orientation.signs 2 0xa32132a0))).map Grid.toRows)
private def box36653_0_gram210_run8 : Option (Grid 11) := box36653_0_gram210_run8Rows.map Grid.ofRows
private theorem box36653_0_gram210_run8_eq : (box36653_0_gram210_run0.bind (run row36653Orientation.signs 2 0xa32132a0)) = box36653_0_gram210_run8 := by decide +kernel

private theorem box36653_0_gram210_run : box36653_0_gram209_left.bind (run row36653Orientation.signs 10 0xa32132a0a380a1803180815050a8a085a052a285) = box36653_0_gram210_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa32132a0a380a1803180815050a8a085a052a285 box36653_0_gram210_run0_eq (box36653_0_gram210_run8_eq)

def box36653_0_gram210 : Tree 11 := .close 10 0xa32132a0a380a1803180815050a8a085a052a285
private theorem box36653_0_gram210_checked : box36653_0_gram210.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram209_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram210_run (by decide +kernel)

private def box36653_0_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram209_right.bind (run row36653Orientation.signs 8 0x80535380531053a8a386a6856582318082508150))).map Grid.toRows)
private def box36653_0_gram211_run0 : Option (Grid 11) := box36653_0_gram211_run0Rows.map Grid.ofRows
private theorem box36653_0_gram211_run0_eq : (box36653_0_gram209_right.bind (run row36653Orientation.signs 8 0x80535380531053a8a386a6856582318082508150)) = box36653_0_gram211_run0 := by decide +kernel

private def box36653_0_gram211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram211_run0.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_0_gram211_run8 : Option (Grid 11) := box36653_0_gram211_run8Rows.map Grid.ofRows
private theorem box36653_0_gram211_run8_eq : (box36653_0_gram211_run0.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_0_gram211_run8 := by decide +kernel

private theorem box36653_0_gram211_run : box36653_0_gram209_right.bind (run row36653Orientation.signs 10 0x80535380531053a8a386a6856582318082508150) = box36653_0_gram211_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x80535380531053a8a386a6856582318082508150 box36653_0_gram211_run0_eq (box36653_0_gram211_run8_eq)

def box36653_0_gram211 : Tree 11 := .close 10 0x80535380531053a8a386a6856582318082508150
private theorem box36653_0_gram211_checked : box36653_0_gram211.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram209_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram211_run (by decide +kernel)

def box36653_0_gram209 : Tree 11 := .split 3 0x8210a0838150 5 8 (-116609310415178) box36653_0_gram210 box36653_0_gram211
private theorem box36653_0_gram209_checked : box36653_0_gram209.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram208_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram209_run box36653_0_gram209_left_eq box36653_0_gram209_right_eq box36653_0_gram210_checked box36653_0_gram211_checked

private def box36653_0_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram208_right.bind (run row36653Orientation.signs 7 0xa384648343808210421040838150))).map Grid.toRows)
private def box36653_0_gram212_run0 : Option (Grid 11) := box36653_0_gram212_run0Rows.map Grid.ofRows
private theorem box36653_0_gram212_run0_eq : (box36653_0_gram208_right.bind (run row36653Orientation.signs 7 0xa384648343808210421040838150)) = box36653_0_gram212_run0 := by decide +kernel

private theorem box36653_0_gram212_run : box36653_0_gram208_right.bind (run row36653Orientation.signs 7 0xa384648343808210421040838150) = box36653_0_gram212_run0 :=
  box36653_0_gram212_run0_eq

private def box36653_0_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram212_run0 0 0 5 8 (-116609310415178) false).map Grid.toRows)
private def box36653_0_gram212_left : Option (Grid 11) := box36653_0_gram212_leftRows.map Grid.ofRows
private theorem box36653_0_gram212_left_eq : splitChild? row36653Orientation.signs box36653_0_gram212_run0 0 0 5 8 (-116609310415178) false = box36653_0_gram212_left := by decide +kernel

private def box36653_0_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram212_run0 0 0 5 8 (-116609310415178) true).map Grid.toRows)
private def box36653_0_gram212_right : Option (Grid 11) := box36653_0_gram212_rightRows.map Grid.ofRows
private theorem box36653_0_gram212_right_eq : splitChild? row36653Orientation.signs box36653_0_gram212_run0 0 0 5 8 (-116609310415178) true = box36653_0_gram212_right := by decide +kernel

private def box36653_0_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram212_left.bind (run row36653Orientation.signs 8 0xa085a054a083a351543131505320a12053a832a4a083a052a342326054a860a84286a685a28531808250))).map Grid.toRows)
private def box36653_0_gram213_run0 : Option (Grid 11) := box36653_0_gram213_run0Rows.map Grid.ofRows
private theorem box36653_0_gram213_run0_eq : (box36653_0_gram212_left.bind (run row36653Orientation.signs 8 0xa085a054a083a351543131505320a12053a832a4a083a052a342326054a860a84286a685a28531808250)) = box36653_0_gram213_run0 := by decide +kernel

private def box36653_0_gram213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram213_run0.bind (run row36653Orientation.signs 8 0xa085a054a083a351543131505320a12053a832a4a083a052a342))).map Grid.toRows)
private def box36653_0_gram213_run8 : Option (Grid 11) := box36653_0_gram213_run8Rows.map Grid.ofRows
private theorem box36653_0_gram213_run8_eq : (box36653_0_gram213_run0.bind (run row36653Orientation.signs 8 0xa085a054a083a351543131505320a12053a832a4a083a052a342)) = box36653_0_gram213_run8 := by decide +kernel

private def box36653_0_gram213_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram213_run8.bind (run row36653Orientation.signs 5 0xa085a054a083a3515431))).map Grid.toRows)
private def box36653_0_gram213_run16 : Option (Grid 11) := box36653_0_gram213_run16Rows.map Grid.ofRows
private theorem box36653_0_gram213_run16_eq : (box36653_0_gram213_run8.bind (run row36653Orientation.signs 5 0xa085a054a083a3515431)) = box36653_0_gram213_run16 := by decide +kernel

private theorem box36653_0_gram213_run : box36653_0_gram212_left.bind (run row36653Orientation.signs 21 0xa085a054a083a351543131505320a12053a832a4a083a052a342326054a860a84286a685a28531808250) = box36653_0_gram213_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0xa085a054a083a351543131505320a12053a832a4a083a052a342326054a860a84286a685a28531808250 box36653_0_gram213_run0_eq (run_from_eq row36653Orientation.signs 8 5 0xa085a054a083a351543131505320a12053a832a4a083a052a342 box36653_0_gram213_run8_eq (box36653_0_gram213_run16_eq))

def box36653_0_gram213 : Tree 11 := .close 21 0xa085a054a083a351543131505320a12053a832a4a083a052a342326054a860a84286a685a28531808250
private theorem box36653_0_gram213_checked : box36653_0_gram213.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram212_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram213_run (by decide +kernel)

private def box36653_0_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram212_right.bind (run row36653Orientation.signs 6 0x50835380531053a831808150))).map Grid.toRows)
private def box36653_0_gram214_run0 : Option (Grid 11) := box36653_0_gram214_run0Rows.map Grid.ofRows
private theorem box36653_0_gram214_run0_eq : (box36653_0_gram212_right.bind (run row36653Orientation.signs 6 0x50835380531053a831808150)) = box36653_0_gram214_run0 := by decide +kernel

private theorem box36653_0_gram214_run : box36653_0_gram212_right.bind (run row36653Orientation.signs 6 0x50835380531053a831808150) = box36653_0_gram214_run0 :=
  box36653_0_gram214_run0_eq

def box36653_0_gram214 : Tree 11 := .close 6 0x50835380531053a831808150
private theorem box36653_0_gram214_checked : box36653_0_gram214.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram212_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram214_run (by decide +kernel)

def box36653_0_gram212 : Tree 11 := .split 7 0xa384648343808210421040838150 5 8 (-116609310415178) box36653_0_gram213 box36653_0_gram214
private theorem box36653_0_gram212_checked : box36653_0_gram212.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram208_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram212_run box36653_0_gram212_left_eq box36653_0_gram212_right_eq box36653_0_gram213_checked box36653_0_gram214_checked

def box36653_0_gram208 : Tree 11 := .split 1 0x2150 0 8 (116609310415177) box36653_0_gram209 box36653_0_gram212
private theorem box36653_0_gram208_checked : box36653_0_gram208.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram207_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram208_run box36653_0_gram208_left_eq box36653_0_gram208_right_eq box36653_0_gram209_checked box36653_0_gram212_checked

private def box36653_0_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram207_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_0_gram215_run0 : Option (Grid 11) := box36653_0_gram215_run0Rows.map Grid.ofRows
private theorem box36653_0_gram215_run0_eq : (box36653_0_gram207_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_0_gram215_run0 := by decide +kernel

private theorem box36653_0_gram215_run : box36653_0_gram207_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_0_gram215_run0 :=
  box36653_0_gram215_run0_eq

private def box36653_0_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram215_run0 0 0 0 8 (116609310415177) false).map Grid.toRows)
private def box36653_0_gram215_left : Option (Grid 11) := box36653_0_gram215_leftRows.map Grid.ofRows
private theorem box36653_0_gram215_left_eq : splitChild? row36653Orientation.signs box36653_0_gram215_run0 0 0 0 8 (116609310415177) false = box36653_0_gram215_left := by decide +kernel

private def box36653_0_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram215_run0 0 0 0 8 (116609310415177) true).map Grid.toRows)
private def box36653_0_gram215_right : Option (Grid 11) := box36653_0_gram215_rightRows.map Grid.ofRows
private theorem box36653_0_gram215_right_eq : splitChild? row36653Orientation.signs box36653_0_gram215_run0 0 0 0 8 (116609310415177) true = box36653_0_gram215_right := by decide +kernel

private def box36653_0_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram215_left.bind (run row36653Orientation.signs 3 0xa083a3844380))).map Grid.toRows)
private def box36653_0_gram216_run0 : Option (Grid 11) := box36653_0_gram216_run0Rows.map Grid.ofRows
private theorem box36653_0_gram216_run0_eq : (box36653_0_gram215_left.bind (run row36653Orientation.signs 3 0xa083a3844380)) = box36653_0_gram216_run0 := by decide +kernel

private theorem box36653_0_gram216_run : box36653_0_gram215_left.bind (run row36653Orientation.signs 3 0xa083a3844380) = box36653_0_gram216_run0 :=
  box36653_0_gram216_run0_eq

private def box36653_0_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram216_run0 0 0 5 8 (-116609310415178) false).map Grid.toRows)
private def box36653_0_gram216_left : Option (Grid 11) := box36653_0_gram216_leftRows.map Grid.ofRows
private theorem box36653_0_gram216_left_eq : splitChild? row36653Orientation.signs box36653_0_gram216_run0 0 0 5 8 (-116609310415178) false = box36653_0_gram216_left := by decide +kernel

private def box36653_0_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram216_run0 0 0 5 8 (-116609310415178) true).map Grid.toRows)
private def box36653_0_gram216_right : Option (Grid 11) := box36653_0_gram216_rightRows.map Grid.ofRows
private theorem box36653_0_gram216_right_eq : splitChild? row36653Orientation.signs box36653_0_gram216_run0 0 0 5 8 (-116609310415178) true = box36653_0_gram216_right := by decide +kernel

private def box36653_0_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram216_left.bind (run row36653Orientation.signs 8 0xa054a083a351543143803150a12053a840a6a083a052a3605360a685a285a05260525310821065a8a285318082508150))).map Grid.toRows)
private def box36653_0_gram217_run0 : Option (Grid 11) := box36653_0_gram217_run0Rows.map Grid.ofRows
private theorem box36653_0_gram217_run0_eq : (box36653_0_gram216_left.bind (run row36653Orientation.signs 8 0xa054a083a351543143803150a12053a840a6a083a052a3605360a685a285a05260525310821065a8a285318082508150)) = box36653_0_gram217_run0 := by decide +kernel

private def box36653_0_gram217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram217_run0.bind (run row36653Orientation.signs 8 0xa054a083a351543143803150a12053a840a6a083a052a3605360a685a285a052))).map Grid.toRows)
private def box36653_0_gram217_run8 : Option (Grid 11) := box36653_0_gram217_run8Rows.map Grid.ofRows
private theorem box36653_0_gram217_run8_eq : (box36653_0_gram217_run0.bind (run row36653Orientation.signs 8 0xa054a083a351543143803150a12053a840a6a083a052a3605360a685a285a052)) = box36653_0_gram217_run8 := by decide +kernel

private def box36653_0_gram217_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram217_run8.bind (run row36653Orientation.signs 8 0xa054a083a351543143803150a12053a8))).map Grid.toRows)
private def box36653_0_gram217_run16 : Option (Grid 11) := box36653_0_gram217_run16Rows.map Grid.ofRows
private theorem box36653_0_gram217_run16_eq : (box36653_0_gram217_run8.bind (run row36653Orientation.signs 8 0xa054a083a351543143803150a12053a8)) = box36653_0_gram217_run16 := by decide +kernel

private theorem box36653_0_gram217_run : box36653_0_gram216_left.bind (run row36653Orientation.signs 24 0xa054a083a351543143803150a12053a840a6a083a052a3605360a685a285a05260525310821065a8a285318082508150) = box36653_0_gram217_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0xa054a083a351543143803150a12053a840a6a083a052a3605360a685a285a05260525310821065a8a285318082508150 box36653_0_gram217_run0_eq (run_from_eq row36653Orientation.signs 8 8 0xa054a083a351543143803150a12053a840a6a083a052a3605360a685a285a052 box36653_0_gram217_run8_eq (box36653_0_gram217_run16_eq))

def box36653_0_gram217 : Tree 11 := .close 24 0xa054a083a351543143803150a12053a840a6a083a052a3605360a685a285a05260525310821065a8a285318082508150
private theorem box36653_0_gram217_checked : box36653_0_gram217.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram216_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram217_run (by decide +kernel)

private def box36653_0_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram216_right.bind (run row36653Orientation.signs 3 0x53a831808150))).map Grid.toRows)
private def box36653_0_gram218_run0 : Option (Grid 11) := box36653_0_gram218_run0Rows.map Grid.ofRows
private theorem box36653_0_gram218_run0_eq : (box36653_0_gram216_right.bind (run row36653Orientation.signs 3 0x53a831808150)) = box36653_0_gram218_run0 := by decide +kernel

private theorem box36653_0_gram218_run : box36653_0_gram216_right.bind (run row36653Orientation.signs 3 0x53a831808150) = box36653_0_gram218_run0 :=
  box36653_0_gram218_run0_eq

private def box36653_0_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram218_run0 0 0 0 5 (129615691845372) false).map Grid.toRows)
private def box36653_0_gram218_left : Option (Grid 11) := box36653_0_gram218_leftRows.map Grid.ofRows
private theorem box36653_0_gram218_left_eq : splitChild? row36653Orientation.signs box36653_0_gram218_run0 0 0 0 5 (129615691845372) false = box36653_0_gram218_left := by decide +kernel

private def box36653_0_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram218_run0 0 0 0 5 (129615691845372) true).map Grid.toRows)
private def box36653_0_gram218_right : Option (Grid 11) := box36653_0_gram218_rightRows.map Grid.ofRows
private theorem box36653_0_gram218_right_eq : splitChild? row36653Orientation.signs box36653_0_gram218_run0 0 0 0 5 (129615691845372) true = box36653_0_gram218_right := by decide +kernel

private def box36653_0_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram218_left.bind (run row36653Orientation.signs 3 0x805353805310))).map Grid.toRows)
private def box36653_0_gram219_run0 : Option (Grid 11) := box36653_0_gram219_run0Rows.map Grid.ofRows
private theorem box36653_0_gram219_run0_eq : (box36653_0_gram218_left.bind (run row36653Orientation.signs 3 0x805353805310)) = box36653_0_gram219_run0 := by decide +kernel

private theorem box36653_0_gram219_run : box36653_0_gram218_left.bind (run row36653Orientation.signs 3 0x805353805310) = box36653_0_gram219_run0 :=
  box36653_0_gram219_run0_eq

def box36653_0_gram219 : Tree 11 := .close 3 0x805353805310
private theorem box36653_0_gram219_checked : box36653_0_gram219.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram218_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram219_run (by decide +kernel)

private def box36653_0_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram218_right.bind (run row36653Orientation.signs 8 0x83a5a385a36553805310a6856582318082508150))).map Grid.toRows)
private def box36653_0_gram220_run0 : Option (Grid 11) := box36653_0_gram220_run0Rows.map Grid.ofRows
private theorem box36653_0_gram220_run0_eq : (box36653_0_gram218_right.bind (run row36653Orientation.signs 8 0x83a5a385a36553805310a6856582318082508150)) = box36653_0_gram220_run0 := by decide +kernel

private def box36653_0_gram220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram220_run0.bind (run row36653Orientation.signs 2 0x83a5a385))).map Grid.toRows)
private def box36653_0_gram220_run8 : Option (Grid 11) := box36653_0_gram220_run8Rows.map Grid.ofRows
private theorem box36653_0_gram220_run8_eq : (box36653_0_gram220_run0.bind (run row36653Orientation.signs 2 0x83a5a385)) = box36653_0_gram220_run8 := by decide +kernel

private theorem box36653_0_gram220_run : box36653_0_gram218_right.bind (run row36653Orientation.signs 10 0x83a5a385a36553805310a6856582318082508150) = box36653_0_gram220_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x83a5a385a36553805310a6856582318082508150 box36653_0_gram220_run0_eq (box36653_0_gram220_run8_eq)

def box36653_0_gram220 : Tree 11 := .close 10 0x83a5a385a36553805310a6856582318082508150
private theorem box36653_0_gram220_checked : box36653_0_gram220.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram218_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram220_run (by decide +kernel)

def box36653_0_gram218 : Tree 11 := .split 3 0x53a831808150 0 5 (129615691845372) box36653_0_gram219 box36653_0_gram220
private theorem box36653_0_gram218_checked : box36653_0_gram218.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram216_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram218_run box36653_0_gram218_left_eq box36653_0_gram218_right_eq box36653_0_gram219_checked box36653_0_gram220_checked

def box36653_0_gram216 : Tree 11 := .split 3 0xa083a3844380 5 8 (-116609310415178) box36653_0_gram217 box36653_0_gram218
private theorem box36653_0_gram216_checked : box36653_0_gram216.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram215_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram216_run box36653_0_gram216_left_eq box36653_0_gram216_right_eq box36653_0_gram217_checked box36653_0_gram218_checked

private def box36653_0_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram215_right.bind (run row36653Orientation.signs 8 0x84604086648064304063605265a8a64343804083))).map Grid.toRows)
private def box36653_0_gram221_run0 : Option (Grid 11) := box36653_0_gram221_run0Rows.map Grid.ofRows
private theorem box36653_0_gram221_run0_eq : (box36653_0_gram215_right.bind (run row36653Orientation.signs 8 0x84604086648064304063605265a8a64343804083)) = box36653_0_gram221_run0 := by decide +kernel

private def box36653_0_gram221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram221_run0.bind (run row36653Orientation.signs 2 0x84604086))).map Grid.toRows)
private def box36653_0_gram221_run8 : Option (Grid 11) := box36653_0_gram221_run8Rows.map Grid.ofRows
private theorem box36653_0_gram221_run8_eq : (box36653_0_gram221_run0.bind (run row36653Orientation.signs 2 0x84604086)) = box36653_0_gram221_run8 := by decide +kernel

private theorem box36653_0_gram221_run : box36653_0_gram215_right.bind (run row36653Orientation.signs 10 0x84604086648064304063605265a8a64343804083) = box36653_0_gram221_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x84604086648064304063605265a8a64343804083 box36653_0_gram221_run0_eq (box36653_0_gram221_run8_eq)

def box36653_0_gram221 : Tree 11 := .close 10 0x84604086648064304063605265a8a64343804083
private theorem box36653_0_gram221_checked : box36653_0_gram221.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram215_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram221_run (by decide +kernel)

def box36653_0_gram215 : Tree 11 := .split 1 0x4051 0 8 (116609310415177) box36653_0_gram216 box36653_0_gram221
private theorem box36653_0_gram215_checked : box36653_0_gram215.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram207_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram215_run box36653_0_gram215_left_eq box36653_0_gram215_right_eq box36653_0_gram216_checked box36653_0_gram221_checked

def box36653_0_gram207 : Tree 11 := .split 0 0x0 0 5 (116609310415177) box36653_0_gram208 box36653_0_gram215
private theorem box36653_0_gram207_checked : box36653_0_gram207.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram201_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram207_run box36653_0_gram207_left_eq box36653_0_gram207_right_eq box36653_0_gram208_checked box36653_0_gram215_checked

def box36653_0_gram201 : Tree 11 := .split 1 0xa083 5 8 (-142622073275568) box36653_0_gram202 box36653_0_gram207
private theorem box36653_0_gram201_checked : box36653_0_gram201.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram200_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram201_run box36653_0_gram201_left_eq box36653_0_gram201_right_eq box36653_0_gram202_checked box36653_0_gram207_checked

private def box36653_0_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram200_right.bind (run row36653Orientation.signs 7 0x4380408343803260608340838130))).map Grid.toRows)
private def box36653_0_gram222_run0 : Option (Grid 11) := box36653_0_gram222_run0Rows.map Grid.ofRows
private theorem box36653_0_gram222_run0_eq : (box36653_0_gram200_right.bind (run row36653Orientation.signs 7 0x4380408343803260608340838130)) = box36653_0_gram222_run0 := by decide +kernel

private theorem box36653_0_gram222_run : box36653_0_gram200_right.bind (run row36653Orientation.signs 7 0x4380408343803260608340838130) = box36653_0_gram222_run0 :=
  box36653_0_gram222_run0_eq

private def box36653_0_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram222_run0 0 0 5 8 (-142622073275568) false).map Grid.toRows)
private def box36653_0_gram222_left : Option (Grid 11) := box36653_0_gram222_leftRows.map Grid.ofRows
private theorem box36653_0_gram222_left_eq : splitChild? row36653Orientation.signs box36653_0_gram222_run0 0 0 5 8 (-142622073275568) false = box36653_0_gram222_left := by decide +kernel

private def box36653_0_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram222_run0 0 0 5 8 (-142622073275568) true).map Grid.toRows)
private def box36653_0_gram222_right : Option (Grid 11) := box36653_0_gram222_rightRows.map Grid.ofRows
private theorem box36653_0_gram222_right_eq : splitChild? row36653Orientation.signs box36653_0_gram222_run0 0 0 5 8 (-142622073275568) true = box36653_0_gram222_right := by decide +kernel

private def box36653_0_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram222_left.bind (run row36653Orientation.signs 8 0x531053a831a5a154a183815350628531653154313160532053a832a86184a354a25481536052653154313160821053a881a56184a163a342643131604286a28561848152438053603260643061208210421082a581a5a6854085536260526580))).map Grid.toRows)
private def box36653_0_gram223_run0 : Option (Grid 11) := box36653_0_gram223_run0Rows.map Grid.ofRows
private theorem box36653_0_gram223_run0_eq : (box36653_0_gram222_left.bind (run row36653Orientation.signs 8 0x531053a831a5a154a183815350628531653154313160532053a832a86184a354a25481536052653154313160821053a881a56184a163a342643131604286a28561848152438053603260643061208210421082a581a5a6854085536260526580)) = box36653_0_gram223_run0 := by decide +kernel

private def box36653_0_gram223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram223_run0.bind (run row36653Orientation.signs 8 0x531053a831a5a154a183815350628531653154313160532053a832a86184a354a25481536052653154313160821053a881a56184a163a342643131604286a28561848152438053603260643061208210))).map Grid.toRows)
private def box36653_0_gram223_run8 : Option (Grid 11) := box36653_0_gram223_run8Rows.map Grid.ofRows
private theorem box36653_0_gram223_run8_eq : (box36653_0_gram223_run0.bind (run row36653Orientation.signs 8 0x531053a831a5a154a183815350628531653154313160532053a832a86184a354a25481536052653154313160821053a881a56184a163a342643131604286a28561848152438053603260643061208210)) = box36653_0_gram223_run8 := by decide +kernel

private def box36653_0_gram223_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram223_run8.bind (run row36653Orientation.signs 8 0x531053a831a5a154a183815350628531653154313160532053a832a86184a354a25481536052653154313160821053a881a56184a163a342643131604286a285))).map Grid.toRows)
private def box36653_0_gram223_run16 : Option (Grid 11) := box36653_0_gram223_run16Rows.map Grid.ofRows
private theorem box36653_0_gram223_run16_eq : (box36653_0_gram223_run8.bind (run row36653Orientation.signs 8 0x531053a831a5a154a183815350628531653154313160532053a832a86184a354a25481536052653154313160821053a881a56184a163a342643131604286a285)) = box36653_0_gram223_run16 := by decide +kernel

private def box36653_0_gram223_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram223_run16.bind (run row36653Orientation.signs 8 0x531053a831a5a154a183815350628531653154313160532053a832a86184a354a25481536052653154313160821053a8))).map Grid.toRows)
private def box36653_0_gram223_run24 : Option (Grid 11) := box36653_0_gram223_run24Rows.map Grid.ofRows
private theorem box36653_0_gram223_run24_eq : (box36653_0_gram223_run16.bind (run row36653Orientation.signs 8 0x531053a831a5a154a183815350628531653154313160532053a832a86184a354a25481536052653154313160821053a8)) = box36653_0_gram223_run24 := by decide +kernel

private def box36653_0_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram223_run24.bind (run row36653Orientation.signs 8 0x531053a831a5a154a183815350628531653154313160532053a832a86184a354))).map Grid.toRows)
private def box36653_0_gram223_run32 : Option (Grid 11) := box36653_0_gram223_run32Rows.map Grid.ofRows
private theorem box36653_0_gram223_run32_eq : (box36653_0_gram223_run24.bind (run row36653Orientation.signs 8 0x531053a831a5a154a183815350628531653154313160532053a832a86184a354)) = box36653_0_gram223_run32 := by decide +kernel

private def box36653_0_gram223_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram223_run32.bind (run row36653Orientation.signs 8 0x531053a831a5a154a183815350628531))).map Grid.toRows)
private def box36653_0_gram223_run40 : Option (Grid 11) := box36653_0_gram223_run40Rows.map Grid.ofRows
private theorem box36653_0_gram223_run40_eq : (box36653_0_gram223_run32.bind (run row36653Orientation.signs 8 0x531053a831a5a154a183815350628531)) = box36653_0_gram223_run40 := by decide +kernel

private theorem box36653_0_gram223_run : box36653_0_gram222_left.bind (run row36653Orientation.signs 48 0x531053a831a5a154a183815350628531653154313160532053a832a86184a354a25481536052653154313160821053a881a56184a163a342643131604286a28561848152438053603260643061208210421082a581a5a6854085536260526580) = box36653_0_gram223_run40 :=
  run_from_eq row36653Orientation.signs 8 40 0x531053a831a5a154a183815350628531653154313160532053a832a86184a354a25481536052653154313160821053a881a56184a163a342643131604286a28561848152438053603260643061208210421082a581a5a6854085536260526580 box36653_0_gram223_run0_eq (run_from_eq row36653Orientation.signs 8 32 0x531053a831a5a154a183815350628531653154313160532053a832a86184a354a25481536052653154313160821053a881a56184a163a342643131604286a28561848152438053603260643061208210 box36653_0_gram223_run8_eq (run_from_eq row36653Orientation.signs 8 24 0x531053a831a5a154a183815350628531653154313160532053a832a86184a354a25481536052653154313160821053a881a56184a163a342643131604286a285 box36653_0_gram223_run16_eq (run_from_eq row36653Orientation.signs 8 16 0x531053a831a5a154a183815350628531653154313160532053a832a86184a354a25481536052653154313160821053a8 box36653_0_gram223_run24_eq (run_from_eq row36653Orientation.signs 8 8 0x531053a831a5a154a183815350628531653154313160532053a832a86184a354 box36653_0_gram223_run32_eq (box36653_0_gram223_run40_eq)))))

def box36653_0_gram223 : Tree 11 := .close 48 0x531053a831a5a154a183815350628531653154313160532053a832a86184a354a25481536052653154313160821053a881a56184a163a342643131604286a28561848152438053603260643061208210421082a581a5a6854085536260526580
private theorem box36653_0_gram223_checked : box36653_0_gram223.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram222_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram223_run (by decide +kernel)

private theorem box36653_0_gram224_run : box36653_0_gram222_right.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram222_right :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram222_right

private def box36653_0_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram222_right 0 0 0 5 (116609310415177) false).map Grid.toRows)
private def box36653_0_gram224_left : Option (Grid 11) := box36653_0_gram224_leftRows.map Grid.ofRows
private theorem box36653_0_gram224_left_eq : splitChild? row36653Orientation.signs box36653_0_gram222_right 0 0 0 5 (116609310415177) false = box36653_0_gram224_left := by decide +kernel

private def box36653_0_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram222_right 0 0 0 5 (116609310415177) true).map Grid.toRows)
private def box36653_0_gram224_right : Option (Grid 11) := box36653_0_gram224_rightRows.map Grid.ofRows
private theorem box36653_0_gram224_right_eq : splitChild? row36653Orientation.signs box36653_0_gram222_right 0 0 0 5 (116609310415177) true = box36653_0_gram224_right := by decide +kernel

private def box36653_0_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram224_left.bind (run row36653Orientation.signs 6 0x4286a2858210421081502150))).map Grid.toRows)
private def box36653_0_gram225_run0 : Option (Grid 11) := box36653_0_gram225_run0Rows.map Grid.ofRows
private theorem box36653_0_gram225_run0_eq : (box36653_0_gram224_left.bind (run row36653Orientation.signs 6 0x4286a2858210421081502150)) = box36653_0_gram225_run0 := by decide +kernel

private theorem box36653_0_gram225_run : box36653_0_gram224_left.bind (run row36653Orientation.signs 6 0x4286a2858210421081502150) = box36653_0_gram225_run0 :=
  box36653_0_gram225_run0_eq

private def box36653_0_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram225_run0 0 0 0 8 (168634836135957) false).map Grid.toRows)
private def box36653_0_gram225_left : Option (Grid 11) := box36653_0_gram225_leftRows.map Grid.ofRows
private theorem box36653_0_gram225_left_eq : splitChild? row36653Orientation.signs box36653_0_gram225_run0 0 0 0 8 (168634836135957) false = box36653_0_gram225_left := by decide +kernel

private def box36653_0_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram225_run0 0 0 0 8 (168634836135957) true).map Grid.toRows)
private def box36653_0_gram225_right : Option (Grid 11) := box36653_0_gram225_rightRows.map Grid.ofRows
private theorem box36653_0_gram225_right_eq : splitChild? row36653Orientation.signs box36653_0_gram225_run0 0 0 0 8 (168634836135957) true = box36653_0_gram225_right := by decide +kernel

private def box36653_0_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram225_left.bind (run row36653Orientation.signs 8 0x3250532053a8a3543251543131505320541053a832a4a38443803180))).map Grid.toRows)
private def box36653_0_gram226_run0 : Option (Grid 11) := box36653_0_gram226_run0Rows.map Grid.ofRows
private theorem box36653_0_gram226_run0_eq : (box36653_0_gram225_left.bind (run row36653Orientation.signs 8 0x3250532053a8a3543251543131505320541053a832a4a38443803180)) = box36653_0_gram226_run0 := by decide +kernel

private def box36653_0_gram226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram226_run0.bind (run row36653Orientation.signs 6 0x3250532053a8a35432515431))).map Grid.toRows)
private def box36653_0_gram226_run8 : Option (Grid 11) := box36653_0_gram226_run8Rows.map Grid.ofRows
private theorem box36653_0_gram226_run8_eq : (box36653_0_gram226_run0.bind (run row36653Orientation.signs 6 0x3250532053a8a35432515431)) = box36653_0_gram226_run8 := by decide +kernel

private theorem box36653_0_gram226_run : box36653_0_gram225_left.bind (run row36653Orientation.signs 14 0x3250532053a8a3543251543131505320541053a832a4a38443803180) = box36653_0_gram226_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x3250532053a8a3543251543131505320541053a832a4a38443803180 box36653_0_gram226_run0_eq (box36653_0_gram226_run8_eq)

def box36653_0_gram226 : Tree 11 := .close 14 0x3250532053a8a3543251543131505320541053a832a4a38443803180
private theorem box36653_0_gram226_checked : box36653_0_gram226.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram225_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram226_run (by decide +kernel)

private def box36653_0_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram225_right.bind (run row36653Orientation.signs 8 0x532053a832a8a354a342438053605410531053a84286a2854083318081308210))).map Grid.toRows)
private def box36653_0_gram227_run0 : Option (Grid 11) := box36653_0_gram227_run0Rows.map Grid.ofRows
private theorem box36653_0_gram227_run0_eq : (box36653_0_gram225_right.bind (run row36653Orientation.signs 8 0x532053a832a8a354a342438053605410531053a84286a2854083318081308210)) = box36653_0_gram227_run0 := by decide +kernel

private def box36653_0_gram227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram227_run0.bind (run row36653Orientation.signs 8 0x532053a832a8a354a342438053605410))).map Grid.toRows)
private def box36653_0_gram227_run8 : Option (Grid 11) := box36653_0_gram227_run8Rows.map Grid.ofRows
private theorem box36653_0_gram227_run8_eq : (box36653_0_gram227_run0.bind (run row36653Orientation.signs 8 0x532053a832a8a354a342438053605410)) = box36653_0_gram227_run8 := by decide +kernel

private theorem box36653_0_gram227_run : box36653_0_gram225_right.bind (run row36653Orientation.signs 16 0x532053a832a8a354a342438053605410531053a84286a2854083318081308210) = box36653_0_gram227_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x532053a832a8a354a342438053605410531053a84286a2854083318081308210 box36653_0_gram227_run0_eq (box36653_0_gram227_run8_eq)

def box36653_0_gram227 : Tree 11 := .close 16 0x532053a832a8a354a342438053605410531053a84286a2854083318081308210
private theorem box36653_0_gram227_checked : box36653_0_gram227.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram225_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram227_run (by decide +kernel)

def box36653_0_gram225 : Tree 11 := .split 6 0x4286a2858210421081502150 0 8 (168634836135957) box36653_0_gram226 box36653_0_gram227
private theorem box36653_0_gram225_checked : box36653_0_gram225.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram224_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram225_run box36653_0_gram225_left_eq box36653_0_gram225_right_eq box36653_0_gram226_checked box36653_0_gram227_checked

private def box36653_0_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram224_right.bind (run row36653Orientation.signs 8 0x53a8a384a15443805410421064304286a28540834380536032605340541053108210605240516580318081502150))).map Grid.toRows)
private def box36653_0_gram228_run0 : Option (Grid 11) := box36653_0_gram228_run0Rows.map Grid.ofRows
private theorem box36653_0_gram228_run0_eq : (box36653_0_gram224_right.bind (run row36653Orientation.signs 8 0x53a8a384a15443805410421064304286a28540834380536032605340541053108210605240516580318081502150)) = box36653_0_gram228_run0 := by decide +kernel

private def box36653_0_gram228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram228_run0.bind (run row36653Orientation.signs 8 0x53a8a384a15443805410421064304286a285408343805360326053405410))).map Grid.toRows)
private def box36653_0_gram228_run8 : Option (Grid 11) := box36653_0_gram228_run8Rows.map Grid.ofRows
private theorem box36653_0_gram228_run8_eq : (box36653_0_gram228_run0.bind (run row36653Orientation.signs 8 0x53a8a384a15443805410421064304286a285408343805360326053405410)) = box36653_0_gram228_run8 := by decide +kernel

private def box36653_0_gram228_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram228_run8.bind (run row36653Orientation.signs 7 0x53a8a384a1544380541042106430))).map Grid.toRows)
private def box36653_0_gram228_run16 : Option (Grid 11) := box36653_0_gram228_run16Rows.map Grid.ofRows
private theorem box36653_0_gram228_run16_eq : (box36653_0_gram228_run8.bind (run row36653Orientation.signs 7 0x53a8a384a1544380541042106430)) = box36653_0_gram228_run16 := by decide +kernel

private theorem box36653_0_gram228_run : box36653_0_gram224_right.bind (run row36653Orientation.signs 23 0x53a8a384a15443805410421064304286a28540834380536032605340541053108210605240516580318081502150) = box36653_0_gram228_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x53a8a384a15443805410421064304286a28540834380536032605340541053108210605240516580318081502150 box36653_0_gram228_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x53a8a384a15443805410421064304286a285408343805360326053405410 box36653_0_gram228_run8_eq (box36653_0_gram228_run16_eq))

private def box36653_0_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram228_run16 0 0 0 8 (168634836135957) false).map Grid.toRows)
private def box36653_0_gram228_left : Option (Grid 11) := box36653_0_gram228_leftRows.map Grid.ofRows
private theorem box36653_0_gram228_left_eq : splitChild? row36653Orientation.signs box36653_0_gram228_run16 0 0 0 8 (168634836135957) false = box36653_0_gram228_left := by decide +kernel

private def box36653_0_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram228_run16 0 0 0 8 (168634836135957) true).map Grid.toRows)
private def box36653_0_gram228_right : Option (Grid 11) := box36653_0_gram228_rightRows.map Grid.ofRows
private theorem box36653_0_gram228_right_eq : splitChild? row36653Orientation.signs box36653_0_gram228_run16 0 0 0 8 (168634836135957) true = box36653_0_gram228_right := by decide +kernel

private def box36653_0_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram228_left.bind (run row36653Orientation.signs 8 0x53203251315053a8a354a34243803180))).map Grid.toRows)
private def box36653_0_gram229_run0 : Option (Grid 11) := box36653_0_gram229_run0Rows.map Grid.ofRows
private theorem box36653_0_gram229_run0_eq : (box36653_0_gram228_left.bind (run row36653Orientation.signs 8 0x53203251315053a8a354a34243803180)) = box36653_0_gram229_run0 := by decide +kernel

private theorem box36653_0_gram229_run : box36653_0_gram228_left.bind (run row36653Orientation.signs 8 0x53203251315053a8a354a34243803180) = box36653_0_gram229_run0 :=
  box36653_0_gram229_run0_eq

def box36653_0_gram229 : Tree 11 := .close 8 0x53203251315053a8a354a34243803180
private theorem box36653_0_gram229_checked : box36653_0_gram229.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram228_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram229_run (by decide +kernel)

private def box36653_0_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram228_right.bind (run row36653Orientation.signs 8 0x64314360316063506520612053a86184a35440636052a32165804380318081508130))).map Grid.toRows)
private def box36653_0_gram230_run0 : Option (Grid 11) := box36653_0_gram230_run0Rows.map Grid.ofRows
private theorem box36653_0_gram230_run0_eq : (box36653_0_gram228_right.bind (run row36653Orientation.signs 8 0x64314360316063506520612053a86184a35440636052a32165804380318081508130)) = box36653_0_gram230_run0 := by decide +kernel

private def box36653_0_gram230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram230_run0.bind (run row36653Orientation.signs 8 0x64314360316063506520612053a86184a354))).map Grid.toRows)
private def box36653_0_gram230_run8 : Option (Grid 11) := box36653_0_gram230_run8Rows.map Grid.ofRows
private theorem box36653_0_gram230_run8_eq : (box36653_0_gram230_run0.bind (run row36653Orientation.signs 8 0x64314360316063506520612053a86184a354)) = box36653_0_gram230_run8 := by decide +kernel

private def box36653_0_gram230_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram230_run8.bind (run row36653Orientation.signs 1 0x6431))).map Grid.toRows)
private def box36653_0_gram230_run16 : Option (Grid 11) := box36653_0_gram230_run16Rows.map Grid.ofRows
private theorem box36653_0_gram230_run16_eq : (box36653_0_gram230_run8.bind (run row36653Orientation.signs 1 0x6431)) = box36653_0_gram230_run16 := by decide +kernel

private theorem box36653_0_gram230_run : box36653_0_gram228_right.bind (run row36653Orientation.signs 17 0x64314360316063506520612053a86184a35440636052a32165804380318081508130) = box36653_0_gram230_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x64314360316063506520612053a86184a35440636052a32165804380318081508130 box36653_0_gram230_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x64314360316063506520612053a86184a354 box36653_0_gram230_run8_eq (box36653_0_gram230_run16_eq))

def box36653_0_gram230 : Tree 11 := .close 17 0x64314360316063506520612053a86184a35440636052a32165804380318081508130
private theorem box36653_0_gram230_checked : box36653_0_gram230.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram228_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram230_run (by decide +kernel)

def box36653_0_gram228 : Tree 11 := .split 23 0x53a8a384a15443805410421064304286a28540834380536032605340541053108210605240516580318081502150 0 8 (168634836135957) box36653_0_gram229 box36653_0_gram230
private theorem box36653_0_gram228_checked : box36653_0_gram228.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram224_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram228_run box36653_0_gram228_left_eq box36653_0_gram228_right_eq box36653_0_gram229_checked box36653_0_gram230_checked

def box36653_0_gram224 : Tree 11 := .split 0 0x0 0 5 (116609310415177) box36653_0_gram225 box36653_0_gram228
private theorem box36653_0_gram224_checked : box36653_0_gram224.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram222_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram224_run box36653_0_gram224_left_eq box36653_0_gram224_right_eq box36653_0_gram225_checked box36653_0_gram228_checked

def box36653_0_gram222 : Tree 11 := .split 7 0x4380408343803260608340838130 5 8 (-142622073275568) box36653_0_gram223 box36653_0_gram224
private theorem box36653_0_gram222_checked : box36653_0_gram222.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram200_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram222_run box36653_0_gram222_left_eq box36653_0_gram222_right_eq box36653_0_gram223_checked box36653_0_gram224_checked

def box36653_0_gram200 : Tree 11 := .split 1 0x2150 0 8 (142622073275567) box36653_0_gram201 box36653_0_gram222
private theorem box36653_0_gram200_checked : box36653_0_gram200.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram199_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram200_run box36653_0_gram200_left_eq box36653_0_gram200_right_eq box36653_0_gram201_checked box36653_0_gram222_checked

private def box36653_0_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram199_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_0_gram231_run0 : Option (Grid 11) := box36653_0_gram231_run0Rows.map Grid.ofRows
private theorem box36653_0_gram231_run0_eq : (box36653_0_gram199_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_0_gram231_run0 := by decide +kernel

private theorem box36653_0_gram231_run : box36653_0_gram199_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_0_gram231_run0 :=
  box36653_0_gram231_run0_eq

private def box36653_0_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram231_run0 0 0 0 8 (142622073275567) false).map Grid.toRows)
private def box36653_0_gram231_left : Option (Grid 11) := box36653_0_gram231_leftRows.map Grid.ofRows
private theorem box36653_0_gram231_left_eq : splitChild? row36653Orientation.signs box36653_0_gram231_run0 0 0 0 8 (142622073275567) false = box36653_0_gram231_left := by decide +kernel

private def box36653_0_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram231_run0 0 0 0 8 (142622073275567) true).map Grid.toRows)
private def box36653_0_gram231_right : Option (Grid 11) := box36653_0_gram231_rightRows.map Grid.ofRows
private theorem box36653_0_gram231_right_eq : splitChild? row36653Orientation.signs box36653_0_gram231_run0 0 0 0 8 (142622073275567) true = box36653_0_gram231_right := by decide +kernel

private theorem box36653_0_gram232_run : box36653_0_gram231_left.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram231_left :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram231_left

private def box36653_0_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram231_left 0 0 5 8 (-142622073275568) false).map Grid.toRows)
private def box36653_0_gram232_left : Option (Grid 11) := box36653_0_gram232_leftRows.map Grid.ofRows
private theorem box36653_0_gram232_left_eq : splitChild? row36653Orientation.signs box36653_0_gram231_left 0 0 5 8 (-142622073275568) false = box36653_0_gram232_left := by decide +kernel

private def box36653_0_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram231_left 0 0 5 8 (-142622073275568) true).map Grid.toRows)
private def box36653_0_gram232_right : Option (Grid 11) := box36653_0_gram232_rightRows.map Grid.ofRows
private theorem box36653_0_gram232_right_eq : splitChild? row36653Orientation.signs box36653_0_gram231_left 0 0 5 8 (-142622073275568) true = box36653_0_gram232_right := by decide +kernel

private def box36653_0_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram232_left.bind (run row36653Orientation.signs 8 0x40866052405164306520541065a8a64360524380652065a840856052405165805480))).map Grid.toRows)
private def box36653_0_gram233_run0 : Option (Grid 11) := box36653_0_gram233_run0Rows.map Grid.ofRows
private theorem box36653_0_gram233_run0_eq : (box36653_0_gram232_left.bind (run row36653Orientation.signs 8 0x40866052405164306520541065a8a64360524380652065a840856052405165805480)) = box36653_0_gram233_run0 := by decide +kernel

private def box36653_0_gram233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram233_run0.bind (run row36653Orientation.signs 8 0x40866052405164306520541065a8a6436052))).map Grid.toRows)
private def box36653_0_gram233_run8 : Option (Grid 11) := box36653_0_gram233_run8Rows.map Grid.ofRows
private theorem box36653_0_gram233_run8_eq : (box36653_0_gram233_run0.bind (run row36653Orientation.signs 8 0x40866052405164306520541065a8a6436052)) = box36653_0_gram233_run8 := by decide +kernel

private def box36653_0_gram233_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram233_run8.bind (run row36653Orientation.signs 1 0x4086))).map Grid.toRows)
private def box36653_0_gram233_run16 : Option (Grid 11) := box36653_0_gram233_run16Rows.map Grid.ofRows
private theorem box36653_0_gram233_run16_eq : (box36653_0_gram233_run8.bind (run row36653Orientation.signs 1 0x4086)) = box36653_0_gram233_run16 := by decide +kernel

private theorem box36653_0_gram233_run : box36653_0_gram232_left.bind (run row36653Orientation.signs 17 0x40866052405164306520541065a8a64360524380652065a840856052405165805480) = box36653_0_gram233_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x40866052405164306520541065a8a64360524380652065a840856052405165805480 box36653_0_gram233_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x40866052405164306520541065a8a6436052 box36653_0_gram233_run8_eq (box36653_0_gram233_run16_eq))

def box36653_0_gram233 : Tree 11 := .close 17 0x40866052405164306520541065a8a64360524380652065a840856052405165805480
private theorem box36653_0_gram233_checked : box36653_0_gram233.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram232_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram233_run (by decide +kernel)

private theorem box36653_0_gram234_run : box36653_0_gram232_right.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram232_right :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram232_right

private def box36653_0_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram232_right 0 0 0 5 (168634836135957) false).map Grid.toRows)
private def box36653_0_gram234_left : Option (Grid 11) := box36653_0_gram234_leftRows.map Grid.ofRows
private theorem box36653_0_gram234_left_eq : splitChild? row36653Orientation.signs box36653_0_gram232_right 0 0 0 5 (168634836135957) false = box36653_0_gram234_left := by decide +kernel

private def box36653_0_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram232_right 0 0 0 5 (168634836135957) true).map Grid.toRows)
private def box36653_0_gram234_right : Option (Grid 11) := box36653_0_gram234_rightRows.map Grid.ofRows
private theorem box36653_0_gram234_right_eq : splitChild? row36653Orientation.signs box36653_0_gram232_right 0 0 0 5 (168634836135957) true = box36653_0_gram234_right := by decide +kernel

private def box36653_0_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram234_left.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_0_gram235_run0 : Option (Grid 11) := box36653_0_gram235_run0Rows.map Grid.ofRows
private theorem box36653_0_gram235_run0_eq : (box36653_0_gram234_left.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_0_gram235_run0 := by decide +kernel

private theorem box36653_0_gram235_run : box36653_0_gram234_left.bind (run row36653Orientation.signs 2 0x40512150) = box36653_0_gram235_run0 :=
  box36653_0_gram235_run0_eq

private def box36653_0_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram235_run0 0 0 0 8 (116609310415177) false).map Grid.toRows)
private def box36653_0_gram235_left : Option (Grid 11) := box36653_0_gram235_leftRows.map Grid.ofRows
private theorem box36653_0_gram235_left_eq : splitChild? row36653Orientation.signs box36653_0_gram235_run0 0 0 0 8 (116609310415177) false = box36653_0_gram235_left := by decide +kernel

private def box36653_0_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram235_run0 0 0 0 8 (116609310415177) true).map Grid.toRows)
private def box36653_0_gram235_right : Option (Grid 11) := box36653_0_gram235_rightRows.map Grid.ofRows
private theorem box36653_0_gram235_right_eq : splitChild? row36653Orientation.signs box36653_0_gram235_run0 0 0 0 8 (116609310415177) true = box36653_0_gram235_right := by decide +kernel

private def box36653_0_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram235_left.bind (run row36653Orientation.signs 8 0x6052652065a8a384a083a64360524380652065a840515480a6436052405154804380532065a8a643405154804380))).map Grid.toRows)
private def box36653_0_gram236_run0 : Option (Grid 11) := box36653_0_gram236_run0Rows.map Grid.ofRows
private theorem box36653_0_gram236_run0_eq : (box36653_0_gram235_left.bind (run row36653Orientation.signs 8 0x6052652065a8a384a083a64360524380652065a840515480a6436052405154804380532065a8a643405154804380)) = box36653_0_gram236_run0 := by decide +kernel

private def box36653_0_gram236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram236_run0.bind (run row36653Orientation.signs 8 0x6052652065a8a384a083a64360524380652065a840515480a64360524051))).map Grid.toRows)
private def box36653_0_gram236_run8 : Option (Grid 11) := box36653_0_gram236_run8Rows.map Grid.ofRows
private theorem box36653_0_gram236_run8_eq : (box36653_0_gram236_run0.bind (run row36653Orientation.signs 8 0x6052652065a8a384a083a64360524380652065a840515480a64360524051)) = box36653_0_gram236_run8 := by decide +kernel

private def box36653_0_gram236_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram236_run8.bind (run row36653Orientation.signs 7 0x6052652065a8a384a083a6436052))).map Grid.toRows)
private def box36653_0_gram236_run16 : Option (Grid 11) := box36653_0_gram236_run16Rows.map Grid.ofRows
private theorem box36653_0_gram236_run16_eq : (box36653_0_gram236_run8.bind (run row36653Orientation.signs 7 0x6052652065a8a384a083a6436052)) = box36653_0_gram236_run16 := by decide +kernel

private theorem box36653_0_gram236_run : box36653_0_gram235_left.bind (run row36653Orientation.signs 23 0x6052652065a8a384a083a64360524380652065a840515480a6436052405154804380532065a8a643405154804380) = box36653_0_gram236_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x6052652065a8a384a083a64360524380652065a840515480a6436052405154804380532065a8a643405154804380 box36653_0_gram236_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x6052652065a8a384a083a64360524380652065a840515480a64360524051 box36653_0_gram236_run8_eq (box36653_0_gram236_run16_eq))

private def box36653_0_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram236_run16 0 0 5 8 (-116609310415178) false).map Grid.toRows)
private def box36653_0_gram236_left : Option (Grid 11) := box36653_0_gram236_leftRows.map Grid.ofRows
private theorem box36653_0_gram236_left_eq : splitChild? row36653Orientation.signs box36653_0_gram236_run16 0 0 5 8 (-116609310415178) false = box36653_0_gram236_left := by decide +kernel

private def box36653_0_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram236_run16 0 0 5 8 (-116609310415178) true).map Grid.toRows)
private def box36653_0_gram236_right : Option (Grid 11) := box36653_0_gram236_rightRows.map Grid.ofRows
private theorem box36653_0_gram236_right_eq : splitChild? row36653Orientation.signs box36653_0_gram236_run16 0 0 5 8 (-116609310415178) true = box36653_0_gram236_right := by decide +kernel

private def box36653_0_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram236_left.bind (run row36653Orientation.signs 8 0x60844063605264804380643065a843a640a6a086a68540515480))).map Grid.toRows)
private def box36653_0_gram237_run0 : Option (Grid 11) := box36653_0_gram237_run0Rows.map Grid.ofRows
private theorem box36653_0_gram237_run0_eq : (box36653_0_gram236_left.bind (run row36653Orientation.signs 8 0x60844063605264804380643065a843a640a6a086a68540515480)) = box36653_0_gram237_run0 := by decide +kernel

private def box36653_0_gram237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram237_run0.bind (run row36653Orientation.signs 5 0x60844063605264804380))).map Grid.toRows)
private def box36653_0_gram237_run8 : Option (Grid 11) := box36653_0_gram237_run8Rows.map Grid.ofRows
private theorem box36653_0_gram237_run8_eq : (box36653_0_gram237_run0.bind (run row36653Orientation.signs 5 0x60844063605264804380)) = box36653_0_gram237_run8 := by decide +kernel

private theorem box36653_0_gram237_run : box36653_0_gram236_left.bind (run row36653Orientation.signs 13 0x60844063605264804380643065a843a640a6a086a68540515480) = box36653_0_gram237_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x60844063605264804380643065a843a640a6a086a68540515480 box36653_0_gram237_run0_eq (box36653_0_gram237_run8_eq)

def box36653_0_gram237 : Tree 11 := .close 13 0x60844063605264804380643065a843a640a6a086a68540515480
private theorem box36653_0_gram237_checked : box36653_0_gram237.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram236_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram237_run (by decide +kernel)

private def box36653_0_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram236_right.bind (run row36653Orientation.signs 8 0x4086605265316431316053a8618453608150643065206120))).map Grid.toRows)
private def box36653_0_gram238_run0 : Option (Grid 11) := box36653_0_gram238_run0Rows.map Grid.ofRows
private theorem box36653_0_gram238_run0_eq : (box36653_0_gram236_right.bind (run row36653Orientation.signs 8 0x4086605265316431316053a8618453608150643065206120)) = box36653_0_gram238_run0 := by decide +kernel

private def box36653_0_gram238_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram238_run0.bind (run row36653Orientation.signs 4 0x4086605265316431))).map Grid.toRows)
private def box36653_0_gram238_run8 : Option (Grid 11) := box36653_0_gram238_run8Rows.map Grid.ofRows
private theorem box36653_0_gram238_run8_eq : (box36653_0_gram238_run0.bind (run row36653Orientation.signs 4 0x4086605265316431)) = box36653_0_gram238_run8 := by decide +kernel

private theorem box36653_0_gram238_run : box36653_0_gram236_right.bind (run row36653Orientation.signs 12 0x4086605265316431316053a8618453608150643065206120) = box36653_0_gram238_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x4086605265316431316053a8618453608150643065206120 box36653_0_gram238_run0_eq (box36653_0_gram238_run8_eq)

def box36653_0_gram238 : Tree 11 := .close 12 0x4086605265316431316053a8618453608150643065206120
private theorem box36653_0_gram238_checked : box36653_0_gram238.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram236_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram238_run (by decide +kernel)

def box36653_0_gram236 : Tree 11 := .split 23 0x6052652065a8a384a083a64360524380652065a840515480a6436052405154804380532065a8a643405154804380 5 8 (-116609310415178) box36653_0_gram237 box36653_0_gram238
private theorem box36653_0_gram236_checked : box36653_0_gram236.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram235_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram236_run box36653_0_gram236_left_eq box36653_0_gram236_right_eq box36653_0_gram237_checked box36653_0_gram238_checked

private def box36653_0_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram235_right.bind (run row36653Orientation.signs 8 0x40864063645360524051543165a853a8a354a6435431438053205410321053a8a3844083438031808150))).map Grid.toRows)
private def box36653_0_gram239_run0 : Option (Grid 11) := box36653_0_gram239_run0Rows.map Grid.ofRows
private theorem box36653_0_gram239_run0_eq : (box36653_0_gram235_right.bind (run row36653Orientation.signs 8 0x40864063645360524051543165a853a8a354a6435431438053205410321053a8a3844083438031808150)) = box36653_0_gram239_run0 := by decide +kernel

private def box36653_0_gram239_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram239_run0.bind (run row36653Orientation.signs 8 0x40864063645360524051543165a853a8a354a643543143805320))).map Grid.toRows)
private def box36653_0_gram239_run8 : Option (Grid 11) := box36653_0_gram239_run8Rows.map Grid.ofRows
private theorem box36653_0_gram239_run8_eq : (box36653_0_gram239_run0.bind (run row36653Orientation.signs 8 0x40864063645360524051543165a853a8a354a643543143805320)) = box36653_0_gram239_run8 := by decide +kernel

private def box36653_0_gram239_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram239_run8.bind (run row36653Orientation.signs 5 0x40864063645360524051))).map Grid.toRows)
private def box36653_0_gram239_run16 : Option (Grid 11) := box36653_0_gram239_run16Rows.map Grid.ofRows
private theorem box36653_0_gram239_run16_eq : (box36653_0_gram239_run8.bind (run row36653Orientation.signs 5 0x40864063645360524051)) = box36653_0_gram239_run16 := by decide +kernel

private theorem box36653_0_gram239_run : box36653_0_gram235_right.bind (run row36653Orientation.signs 21 0x40864063645360524051543165a853a8a354a6435431438053205410321053a8a3844083438031808150) = box36653_0_gram239_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x40864063645360524051543165a853a8a354a6435431438053205410321053a8a3844083438031808150 box36653_0_gram239_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x40864063645360524051543165a853a8a354a643543143805320 box36653_0_gram239_run8_eq (box36653_0_gram239_run16_eq))

def box36653_0_gram239 : Tree 11 := .close 21 0x40864063645360524051543165a853a8a354a6435431438053205410321053a8a3844083438031808150
private theorem box36653_0_gram239_checked : box36653_0_gram239.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram235_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram239_run (by decide +kernel)

def box36653_0_gram235 : Tree 11 := .split 2 0x40512150 0 8 (116609310415177) box36653_0_gram236 box36653_0_gram239
private theorem box36653_0_gram235_checked : box36653_0_gram235.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram234_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram235_run box36653_0_gram235_left_eq box36653_0_gram235_right_eq box36653_0_gram236_checked box36653_0_gram239_checked

private def box36653_0_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram234_right.bind (run row36653Orientation.signs 2 0x40515480))).map Grid.toRows)
private def box36653_0_gram240_run0 : Option (Grid 11) := box36653_0_gram240_run0Rows.map Grid.ofRows
private theorem box36653_0_gram240_run0_eq : (box36653_0_gram234_right.bind (run row36653Orientation.signs 2 0x40515480)) = box36653_0_gram240_run0 := by decide +kernel

private theorem box36653_0_gram240_run : box36653_0_gram234_right.bind (run row36653Orientation.signs 2 0x40515480) = box36653_0_gram240_run0 :=
  box36653_0_gram240_run0_eq

private def box36653_0_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram240_run0 0 0 0 8 (116609310415177) false).map Grid.toRows)
private def box36653_0_gram240_left : Option (Grid 11) := box36653_0_gram240_leftRows.map Grid.ofRows
private theorem box36653_0_gram240_left_eq : splitChild? row36653Orientation.signs box36653_0_gram240_run0 0 0 0 8 (116609310415177) false = box36653_0_gram240_left := by decide +kernel

private def box36653_0_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram240_run0 0 0 0 8 (116609310415177) true).map Grid.toRows)
private def box36653_0_gram240_right : Option (Grid 11) := box36653_0_gram240_rightRows.map Grid.ofRows
private theorem box36653_0_gram240_right_eq : splitChild? row36653Orientation.signs box36653_0_gram240_run0 0 0 0 8 (116609310415177) true = box36653_0_gram240_right := by decide +kernel

private def box36653_0_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram240_left.bind (run row36653Orientation.signs 8 0x652065a860844063a6434051648043806430541040a6a685a084a0836052652065a8a384a6436052405154804380652065a8a643605240515480438065a8a64340515480438040515480))).map Grid.toRows)
private def box36653_0_gram241_run0 : Option (Grid 11) := box36653_0_gram241_run0Rows.map Grid.ofRows
private theorem box36653_0_gram241_run0_eq : (box36653_0_gram240_left.bind (run row36653Orientation.signs 8 0x652065a860844063a6434051648043806430541040a6a685a084a0836052652065a8a384a6436052405154804380652065a8a643605240515480438065a8a64340515480438040515480)) = box36653_0_gram241_run0 := by decide +kernel

private def box36653_0_gram241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram241_run0.bind (run row36653Orientation.signs 8 0x652065a860844063a6434051648043806430541040a6a685a084a0836052652065a8a384a6436052405154804380652065a8a643605240515480))).map Grid.toRows)
private def box36653_0_gram241_run8 : Option (Grid 11) := box36653_0_gram241_run8Rows.map Grid.ofRows
private theorem box36653_0_gram241_run8_eq : (box36653_0_gram241_run0.bind (run row36653Orientation.signs 8 0x652065a860844063a6434051648043806430541040a6a685a084a0836052652065a8a384a6436052405154804380652065a8a643605240515480)) = box36653_0_gram241_run8 := by decide +kernel

private def box36653_0_gram241_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram241_run8.bind (run row36653Orientation.signs 8 0x652065a860844063a6434051648043806430541040a6a685a084a0836052652065a8a384a64360524051))).map Grid.toRows)
private def box36653_0_gram241_run16 : Option (Grid 11) := box36653_0_gram241_run16Rows.map Grid.ofRows
private theorem box36653_0_gram241_run16_eq : (box36653_0_gram241_run8.bind (run row36653Orientation.signs 8 0x652065a860844063a6434051648043806430541040a6a685a084a0836052652065a8a384a64360524051)) = box36653_0_gram241_run16 := by decide +kernel

private def box36653_0_gram241_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram241_run16.bind (run row36653Orientation.signs 8 0x652065a860844063a6434051648043806430541040a6a685a084))).map Grid.toRows)
private def box36653_0_gram241_run24 : Option (Grid 11) := box36653_0_gram241_run24Rows.map Grid.ofRows
private theorem box36653_0_gram241_run24_eq : (box36653_0_gram241_run16.bind (run row36653Orientation.signs 8 0x652065a860844063a6434051648043806430541040a6a685a084)) = box36653_0_gram241_run24 := by decide +kernel

private def box36653_0_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram241_run24.bind (run row36653Orientation.signs 5 0x652065a860844063a643))).map Grid.toRows)
private def box36653_0_gram241_run32 : Option (Grid 11) := box36653_0_gram241_run32Rows.map Grid.ofRows
private theorem box36653_0_gram241_run32_eq : (box36653_0_gram241_run24.bind (run row36653Orientation.signs 5 0x652065a860844063a643)) = box36653_0_gram241_run32 := by decide +kernel

private theorem box36653_0_gram241_run : box36653_0_gram240_left.bind (run row36653Orientation.signs 37 0x652065a860844063a6434051648043806430541040a6a685a084a0836052652065a8a384a6436052405154804380652065a8a643605240515480438065a8a64340515480438040515480) = box36653_0_gram241_run32 :=
  run_from_eq row36653Orientation.signs 8 29 0x652065a860844063a6434051648043806430541040a6a685a084a0836052652065a8a384a6436052405154804380652065a8a643605240515480438065a8a64340515480438040515480 box36653_0_gram241_run0_eq (run_from_eq row36653Orientation.signs 8 21 0x652065a860844063a6434051648043806430541040a6a685a084a0836052652065a8a384a6436052405154804380652065a8a643605240515480 box36653_0_gram241_run8_eq (run_from_eq row36653Orientation.signs 8 13 0x652065a860844063a6434051648043806430541040a6a685a084a0836052652065a8a384a64360524051 box36653_0_gram241_run16_eq (run_from_eq row36653Orientation.signs 8 5 0x652065a860844063a6434051648043806430541040a6a685a084 box36653_0_gram241_run24_eq (box36653_0_gram241_run32_eq))))

def box36653_0_gram241 : Tree 11 := .close 37 0x652065a860844063a6434051648043806430541040a6a685a084a0836052652065a8a384a6436052405154804380652065a8a643605240515480438065a8a64340515480438040515480
private theorem box36653_0_gram241_checked : box36653_0_gram241.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram240_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram241_run (by decide +kernel)

private def box36653_0_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram240_right.bind (run row36653Orientation.signs 8 0x10545463406353625062605243806520541065a853a8a3544063a64360524051438032606520541053104085a384605240516580548043803180))).map Grid.toRows)
private def box36653_0_gram242_run0 : Option (Grid 11) := box36653_0_gram242_run0Rows.map Grid.ofRows
private theorem box36653_0_gram242_run0_eq : (box36653_0_gram240_right.bind (run row36653Orientation.signs 8 0x10545463406353625062605243806520541065a853a8a3544063a64360524051438032606520541053104085a384605240516580548043803180)) = box36653_0_gram242_run0 := by decide +kernel

private def box36653_0_gram242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram242_run0.bind (run row36653Orientation.signs 8 0x10545463406353625062605243806520541065a853a8a3544063a6436052405143803260652054105310))).map Grid.toRows)
private def box36653_0_gram242_run8 : Option (Grid 11) := box36653_0_gram242_run8Rows.map Grid.ofRows
private theorem box36653_0_gram242_run8_eq : (box36653_0_gram242_run0.bind (run row36653Orientation.signs 8 0x10545463406353625062605243806520541065a853a8a3544063a6436052405143803260652054105310)) = box36653_0_gram242_run8 := by decide +kernel

private def box36653_0_gram242_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram242_run8.bind (run row36653Orientation.signs 8 0x10545463406353625062605243806520541065a853a8a3544063))).map Grid.toRows)
private def box36653_0_gram242_run16 : Option (Grid 11) := box36653_0_gram242_run16Rows.map Grid.ofRows
private theorem box36653_0_gram242_run16_eq : (box36653_0_gram242_run8.bind (run row36653Orientation.signs 8 0x10545463406353625062605243806520541065a853a8a3544063)) = box36653_0_gram242_run16 := by decide +kernel

private def box36653_0_gram242_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram242_run16.bind (run row36653Orientation.signs 5 0x10545463406353625062))).map Grid.toRows)
private def box36653_0_gram242_run24 : Option (Grid 11) := box36653_0_gram242_run24Rows.map Grid.ofRows
private theorem box36653_0_gram242_run24_eq : (box36653_0_gram242_run16.bind (run row36653Orientation.signs 5 0x10545463406353625062)) = box36653_0_gram242_run24 := by decide +kernel

private theorem box36653_0_gram242_run : box36653_0_gram240_right.bind (run row36653Orientation.signs 29 0x10545463406353625062605243806520541065a853a8a3544063a64360524051438032606520541053104085a384605240516580548043803180) = box36653_0_gram242_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x10545463406353625062605243806520541065a853a8a3544063a64360524051438032606520541053104085a384605240516580548043803180 box36653_0_gram242_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x10545463406353625062605243806520541065a853a8a3544063a6436052405143803260652054105310 box36653_0_gram242_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x10545463406353625062605243806520541065a853a8a3544063 box36653_0_gram242_run16_eq (box36653_0_gram242_run24_eq)))

def box36653_0_gram242 : Tree 11 := .close 29 0x10545463406353625062605243806520541065a853a8a3544063a64360524051438032606520541053104085a384605240516580548043803180
private theorem box36653_0_gram242_checked : box36653_0_gram242.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram240_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram242_run (by decide +kernel)

def box36653_0_gram240 : Tree 11 := .split 2 0x40515480 0 8 (116609310415177) box36653_0_gram241 box36653_0_gram242
private theorem box36653_0_gram240_checked : box36653_0_gram240.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram234_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram240_run box36653_0_gram240_left_eq box36653_0_gram240_right_eq box36653_0_gram241_checked box36653_0_gram242_checked

def box36653_0_gram234 : Tree 11 := .split 0 0x0 0 5 (168634836135957) box36653_0_gram235 box36653_0_gram240
private theorem box36653_0_gram234_checked : box36653_0_gram234.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram232_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram234_run box36653_0_gram234_left_eq box36653_0_gram234_right_eq box36653_0_gram235_checked box36653_0_gram240_checked

def box36653_0_gram232 : Tree 11 := .split 0 0x0 5 8 (-142622073275568) box36653_0_gram233 box36653_0_gram234
private theorem box36653_0_gram232_checked : box36653_0_gram232.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram231_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram232_run box36653_0_gram232_left_eq box36653_0_gram232_right_eq box36653_0_gram233_checked box36653_0_gram234_checked

private def box36653_0_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram231_right.bind (run row36653Orientation.signs 8 0x65435362653154314360326031606520532053a8a354406361436052326140515341438031606510541053a8a384406361434380316061844063605243806430652040836052405143806520612085105410408360524051658054808130))).map Grid.toRows)
private def box36653_0_gram243_run0 : Option (Grid 11) := box36653_0_gram243_run0Rows.map Grid.ofRows
private theorem box36653_0_gram243_run0_eq : (box36653_0_gram231_right.bind (run row36653Orientation.signs 8 0x65435362653154314360326031606520532053a8a354406361436052326140515341438031606510541053a8a384406361434380316061844063605243806430652040836052405143806520612085105410408360524051658054808130)) = box36653_0_gram243_run0 := by decide +kernel

private def box36653_0_gram243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram243_run0.bind (run row36653Orientation.signs 8 0x65435362653154314360326031606520532053a8a354406361436052326140515341438031606510541053a8a3844063614343803160618440636052438064306520408360524051438065206120))).map Grid.toRows)
private def box36653_0_gram243_run8 : Option (Grid 11) := box36653_0_gram243_run8Rows.map Grid.ofRows
private theorem box36653_0_gram243_run8_eq : (box36653_0_gram243_run0.bind (run row36653Orientation.signs 8 0x65435362653154314360326031606520532053a8a354406361436052326140515341438031606510541053a8a3844063614343803160618440636052438064306520408360524051438065206120)) = box36653_0_gram243_run8 := by decide +kernel

private def box36653_0_gram243_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram243_run8.bind (run row36653Orientation.signs 8 0x65435362653154314360326031606520532053a8a354406361436052326140515341438031606510541053a8a38440636143438031606184406360524380))).map Grid.toRows)
private def box36653_0_gram243_run16 : Option (Grid 11) := box36653_0_gram243_run16Rows.map Grid.ofRows
private theorem box36653_0_gram243_run16_eq : (box36653_0_gram243_run8.bind (run row36653Orientation.signs 8 0x65435362653154314360326031606520532053a8a354406361436052326140515341438031606510541053a8a38440636143438031606184406360524380)) = box36653_0_gram243_run16 := by decide +kernel

private def box36653_0_gram243_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram243_run16.bind (run row36653Orientation.signs 8 0x65435362653154314360326031606520532053a8a354406361436052326140515341438031606510541053a8a384))).map Grid.toRows)
private def box36653_0_gram243_run24 : Option (Grid 11) := box36653_0_gram243_run24Rows.map Grid.ofRows
private theorem box36653_0_gram243_run24_eq : (box36653_0_gram243_run16.bind (run row36653Orientation.signs 8 0x65435362653154314360326031606520532053a8a354406361436052326140515341438031606510541053a8a384)) = box36653_0_gram243_run24 := by decide +kernel

private def box36653_0_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram243_run24.bind (run row36653Orientation.signs 8 0x65435362653154314360326031606520532053a8a3544063614360523261))).map Grid.toRows)
private def box36653_0_gram243_run32 : Option (Grid 11) := box36653_0_gram243_run32Rows.map Grid.ofRows
private theorem box36653_0_gram243_run32_eq : (box36653_0_gram243_run24.bind (run row36653Orientation.signs 8 0x65435362653154314360326031606520532053a8a3544063614360523261)) = box36653_0_gram243_run32 := by decide +kernel

private def box36653_0_gram243_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram243_run32.bind (run row36653Orientation.signs 7 0x6543536265315431436032603160))).map Grid.toRows)
private def box36653_0_gram243_run40 : Option (Grid 11) := box36653_0_gram243_run40Rows.map Grid.ofRows
private theorem box36653_0_gram243_run40_eq : (box36653_0_gram243_run32.bind (run row36653Orientation.signs 7 0x6543536265315431436032603160)) = box36653_0_gram243_run40 := by decide +kernel

private theorem box36653_0_gram243_run : box36653_0_gram231_right.bind (run row36653Orientation.signs 47 0x65435362653154314360326031606520532053a8a354406361436052326140515341438031606510541053a8a384406361434380316061844063605243806430652040836052405143806520612085105410408360524051658054808130) = box36653_0_gram243_run40 :=
  run_from_eq row36653Orientation.signs 8 39 0x65435362653154314360326031606520532053a8a354406361436052326140515341438031606510541053a8a384406361434380316061844063605243806430652040836052405143806520612085105410408360524051658054808130 box36653_0_gram243_run0_eq (run_from_eq row36653Orientation.signs 8 31 0x65435362653154314360326031606520532053a8a354406361436052326140515341438031606510541053a8a3844063614343803160618440636052438064306520408360524051438065206120 box36653_0_gram243_run8_eq (run_from_eq row36653Orientation.signs 8 23 0x65435362653154314360326031606520532053a8a354406361436052326140515341438031606510541053a8a38440636143438031606184406360524380 box36653_0_gram243_run16_eq (run_from_eq row36653Orientation.signs 8 15 0x65435362653154314360326031606520532053a8a354406361436052326140515341438031606510541053a8a384 box36653_0_gram243_run24_eq (run_from_eq row36653Orientation.signs 8 7 0x65435362653154314360326031606520532053a8a3544063614360523261 box36653_0_gram243_run32_eq (box36653_0_gram243_run40_eq)))))

def box36653_0_gram243 : Tree 11 := .close 47 0x65435362653154314360326031606520532053a8a354406361436052326140515341438031606510541053a8a384406361434380316061844063605243806430652040836052405143806520612085105410408360524051658054808130
private theorem box36653_0_gram243_checked : box36653_0_gram243.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram231_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram243_run (by decide +kernel)

def box36653_0_gram231 : Tree 11 := .split 2 0x40512150 0 8 (142622073275567) box36653_0_gram232 box36653_0_gram243
private theorem box36653_0_gram231_checked : box36653_0_gram231.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram199_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram231_run box36653_0_gram231_left_eq box36653_0_gram231_right_eq box36653_0_gram232_checked box36653_0_gram243_checked

def box36653_0_gram199 : Tree 11 := .split 0 0x0 0 5 (142622073275567) box36653_0_gram200 box36653_0_gram231
theorem box36653_0_gram199_checked : box36653_0_gram199.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram198_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram199_run box36653_0_gram199_left_eq box36653_0_gram199_right_eq box36653_0_gram200_checked box36653_0_gram231_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

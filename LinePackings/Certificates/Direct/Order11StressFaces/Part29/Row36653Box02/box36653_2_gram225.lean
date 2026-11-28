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
private theorem box36653_2_gram225_run : box36653_2_gram224_left.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram224_left :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram224_left

private def box36653_2_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram224_left 0 0 0 5 (143861397634743) false).map Grid.toRows)
private def box36653_2_gram225_left : Option (Grid 11) := box36653_2_gram225_leftRows.map Grid.ofRows
private theorem box36653_2_gram225_left_eq : splitChild? row36653Orientation.signs box36653_2_gram224_left 0 0 0 5 (143861397634743) false = box36653_2_gram225_left := by decide +kernel

private def box36653_2_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram224_left 0 0 0 5 (143861397634743) true).map Grid.toRows)
private def box36653_2_gram225_right : Option (Grid 11) := box36653_2_gram225_rightRows.map Grid.ofRows
private theorem box36653_2_gram225_right_eq : splitChild? row36653Orientation.signs box36653_2_gram224_left 0 0 0 5 (143861397634743) true = box36653_2_gram225_right := by decide +kernel

private def box36653_2_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram225_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_2_gram226_run0 : Option (Grid 11) := box36653_2_gram226_run0Rows.map Grid.ofRows
private theorem box36653_2_gram226_run0_eq : (box36653_2_gram225_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_2_gram226_run0 := by decide +kernel

private theorem box36653_2_gram226_run : box36653_2_gram225_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_2_gram226_run0 :=
  box36653_2_gram226_run0_eq

private def box36653_2_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram226_run0 0 0 0 8 (143861397634743) false).map Grid.toRows)
private def box36653_2_gram226_left : Option (Grid 11) := box36653_2_gram226_leftRows.map Grid.ofRows
private theorem box36653_2_gram226_left_eq : splitChild? row36653Orientation.signs box36653_2_gram226_run0 0 0 0 8 (143861397634743) false = box36653_2_gram226_left := by decide +kernel

private def box36653_2_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram226_run0 0 0 0 8 (143861397634743) true).map Grid.toRows)
private def box36653_2_gram226_right : Option (Grid 11) := box36653_2_gram226_rightRows.map Grid.ofRows
private theorem box36653_2_gram226_right_eq : splitChild? row36653Orientation.signs box36653_2_gram226_run0 0 0 0 8 (143861397634743) true = box36653_2_gram226_right := by decide +kernel

private def box36653_2_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram226_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_2_gram227_run0 : Option (Grid 11) := box36653_2_gram227_run0Rows.map Grid.ofRows
private theorem box36653_2_gram227_run0_eq : (box36653_2_gram226_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_2_gram227_run0 := by decide +kernel

private theorem box36653_2_gram227_run : box36653_2_gram226_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_2_gram227_run0 :=
  box36653_2_gram227_run0_eq

private def box36653_2_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram227_run0 0 0 5 8 (-143861397634744) false).map Grid.toRows)
private def box36653_2_gram227_left : Option (Grid 11) := box36653_2_gram227_leftRows.map Grid.ofRows
private theorem box36653_2_gram227_left_eq : splitChild? row36653Orientation.signs box36653_2_gram227_run0 0 0 5 8 (-143861397634744) false = box36653_2_gram227_left := by decide +kernel

private def box36653_2_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram227_run0 0 0 5 8 (-143861397634744) true).map Grid.toRows)
private def box36653_2_gram227_right : Option (Grid 11) := box36653_2_gram227_rightRows.map Grid.ofRows
private theorem box36653_2_gram227_right_eq : splitChild? row36653Orientation.signs box36653_2_gram227_run0 0 0 5 8 (-143861397634744) true = box36653_2_gram227_right := by decide +kernel

private def box36653_2_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram227_left.bind (run row36653Orientation.signs 8 0xa0523260a685a2856052821065a854a853a882a581a5))).map Grid.toRows)
private def box36653_2_gram228_run0 : Option (Grid 11) := box36653_2_gram228_run0Rows.map Grid.ofRows
private theorem box36653_2_gram228_run0_eq : (box36653_2_gram227_left.bind (run row36653Orientation.signs 8 0xa0523260a685a2856052821065a854a853a882a581a5)) = box36653_2_gram228_run0 := by decide +kernel

private def box36653_2_gram228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram228_run0.bind (run row36653Orientation.signs 3 0xa0523260a685))).map Grid.toRows)
private def box36653_2_gram228_run8 : Option (Grid 11) := box36653_2_gram228_run8Rows.map Grid.ofRows
private theorem box36653_2_gram228_run8_eq : (box36653_2_gram228_run0.bind (run row36653Orientation.signs 3 0xa0523260a685)) = box36653_2_gram228_run8 := by decide +kernel

private theorem box36653_2_gram228_run : box36653_2_gram227_left.bind (run row36653Orientation.signs 11 0xa0523260a685a2856052821065a854a853a882a581a5) = box36653_2_gram228_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa0523260a685a2856052821065a854a853a882a581a5 box36653_2_gram228_run0_eq (box36653_2_gram228_run8_eq)

private def box36653_2_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram228_run8 0 0 0 5 (118038431887946) false).map Grid.toRows)
private def box36653_2_gram228_left : Option (Grid 11) := box36653_2_gram228_leftRows.map Grid.ofRows
private theorem box36653_2_gram228_left_eq : splitChild? row36653Orientation.signs box36653_2_gram228_run8 0 0 0 5 (118038431887946) false = box36653_2_gram228_left := by decide +kernel

private def box36653_2_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram228_run8 0 0 0 5 (118038431887946) true).map Grid.toRows)
private def box36653_2_gram228_right : Option (Grid 11) := box36653_2_gram228_rightRows.map Grid.ofRows
private theorem box36653_2_gram228_right_eq : splitChild? row36653Orientation.signs box36653_2_gram228_run8 0 0 0 5 (118038431887946) true = box36653_2_gram228_right := by decide +kernel

private def box36653_2_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram228_left.bind (run row36653Orientation.signs 3 0x64a0a0522150))).map Grid.toRows)
private def box36653_2_gram229_run0 : Option (Grid 11) := box36653_2_gram229_run0Rows.map Grid.ofRows
private theorem box36653_2_gram229_run0_eq : (box36653_2_gram228_left.bind (run row36653Orientation.signs 3 0x64a0a0522150)) = box36653_2_gram229_run0 := by decide +kernel

private theorem box36653_2_gram229_run : box36653_2_gram228_left.bind (run row36653Orientation.signs 3 0x64a0a0522150) = box36653_2_gram229_run0 :=
  box36653_2_gram229_run0_eq

private def box36653_2_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram229_run0 0 0 0 8 (118038431887946) false).map Grid.toRows)
private def box36653_2_gram229_left : Option (Grid 11) := box36653_2_gram229_leftRows.map Grid.ofRows
private theorem box36653_2_gram229_left_eq : splitChild? row36653Orientation.signs box36653_2_gram229_run0 0 0 0 8 (118038431887946) false = box36653_2_gram229_left := by decide +kernel

private def box36653_2_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram229_run0 0 0 0 8 (118038431887946) true).map Grid.toRows)
private def box36653_2_gram229_right : Option (Grid 11) := box36653_2_gram229_rightRows.map Grid.ofRows
private theorem box36653_2_gram229_right_eq : splitChild? row36653Orientation.signs box36653_2_gram229_run0 0 0 0 8 (118038431887946) true = box36653_2_gram229_right := by decide +kernel

private def box36653_2_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram229_left.bind (run row36653Orientation.signs 6 0xa450541040a5a083a360a083))).map Grid.toRows)
private def box36653_2_gram230_run0 : Option (Grid 11) := box36653_2_gram230_run0Rows.map Grid.ofRows
private theorem box36653_2_gram230_run0_eq : (box36653_2_gram229_left.bind (run row36653Orientation.signs 6 0xa450541040a5a083a360a083)) = box36653_2_gram230_run0 := by decide +kernel

private theorem box36653_2_gram230_run : box36653_2_gram229_left.bind (run row36653Orientation.signs 6 0xa450541040a5a083a360a083) = box36653_2_gram230_run0 :=
  box36653_2_gram230_run0_eq

def box36653_2_gram230 : Tree 11 := .close 6 0xa450541040a5a083a360a083
private theorem box36653_2_gram230_checked : box36653_2_gram230.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram229_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram230_run (by decide +kernel)

private def box36653_2_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram229_right.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a083a342438042104286a28540858210))).map Grid.toRows)
private def box36653_2_gram231_run0 : Option (Grid 11) := box36653_2_gram231_run0Rows.map Grid.ofRows
private theorem box36653_2_gram231_run0_eq : (box36653_2_gram229_right.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a083a342438042104286a28540858210)) = box36653_2_gram231_run0 := by decide +kernel

private def box36653_2_gram231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram231_run0.bind (run row36653Orientation.signs 5 0xa450541040a5a083a360))).map Grid.toRows)
private def box36653_2_gram231_run8 : Option (Grid 11) := box36653_2_gram231_run8Rows.map Grid.ofRows
private theorem box36653_2_gram231_run8_eq : (box36653_2_gram231_run0.bind (run row36653Orientation.signs 5 0xa450541040a5a083a360)) = box36653_2_gram231_run8 := by decide +kernel

private theorem box36653_2_gram231_run : box36653_2_gram229_right.bind (run row36653Orientation.signs 13 0xa450541040a5a083a360a083a342438042104286a28540858210) = box36653_2_gram231_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa450541040a5a083a360a083a342438042104286a28540858210 box36653_2_gram231_run0_eq (box36653_2_gram231_run8_eq)

def box36653_2_gram231 : Tree 11 := .close 13 0xa450541040a5a083a360a083a342438042104286a28540858210
private theorem box36653_2_gram231_checked : box36653_2_gram231.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram229_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram231_run (by decide +kernel)

def box36653_2_gram229 : Tree 11 := .split 3 0x64a0a0522150 0 8 (118038431887946) box36653_2_gram230 box36653_2_gram231
private theorem box36653_2_gram229_checked : box36653_2_gram229.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram228_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram229_run box36653_2_gram229_left_eq box36653_2_gram229_right_eq box36653_2_gram230_checked box36653_2_gram231_checked

private def box36653_2_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram228_right.bind (run row36653Orientation.signs 8 0x605464536543605265a054a043604350a640541053a8408640a5a354a054a08364a04380a360541053a840a6a685a083a3605360652060524051))).map Grid.toRows)
private def box36653_2_gram232_run0 : Option (Grid 11) := box36653_2_gram232_run0Rows.map Grid.ofRows
private theorem box36653_2_gram232_run0_eq : (box36653_2_gram228_right.bind (run row36653Orientation.signs 8 0x605464536543605265a054a043604350a640541053a8408640a5a354a054a08364a04380a360541053a840a6a685a083a3605360652060524051)) = box36653_2_gram232_run0 := by decide +kernel

private def box36653_2_gram232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram232_run0.bind (run row36653Orientation.signs 8 0x605464536543605265a054a043604350a640541053a8408640a5a354a054a08364a04380a360541053a8))).map Grid.toRows)
private def box36653_2_gram232_run8 : Option (Grid 11) := box36653_2_gram232_run8Rows.map Grid.ofRows
private theorem box36653_2_gram232_run8_eq : (box36653_2_gram232_run0.bind (run row36653Orientation.signs 8 0x605464536543605265a054a043604350a640541053a8408640a5a354a054a08364a04380a360541053a8)) = box36653_2_gram232_run8 := by decide +kernel

private def box36653_2_gram232_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram232_run8.bind (run row36653Orientation.signs 8 0x605464536543605265a054a043604350a640541053a8408640a5))).map Grid.toRows)
private def box36653_2_gram232_run16 : Option (Grid 11) := box36653_2_gram232_run16Rows.map Grid.ofRows
private theorem box36653_2_gram232_run16_eq : (box36653_2_gram232_run8.bind (run row36653Orientation.signs 8 0x605464536543605265a054a043604350a640541053a8408640a5)) = box36653_2_gram232_run16 := by decide +kernel

private def box36653_2_gram232_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram232_run16.bind (run row36653Orientation.signs 5 0x605464536543605265a0))).map Grid.toRows)
private def box36653_2_gram232_run24 : Option (Grid 11) := box36653_2_gram232_run24Rows.map Grid.ofRows
private theorem box36653_2_gram232_run24_eq : (box36653_2_gram232_run16.bind (run row36653Orientation.signs 5 0x605464536543605265a0)) = box36653_2_gram232_run24 := by decide +kernel

private theorem box36653_2_gram232_run : box36653_2_gram228_right.bind (run row36653Orientation.signs 29 0x605464536543605265a054a043604350a640541053a8408640a5a354a054a08364a04380a360541053a840a6a685a083a3605360652060524051) = box36653_2_gram232_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x605464536543605265a054a043604350a640541053a8408640a5a354a054a08364a04380a360541053a840a6a685a083a3605360652060524051 box36653_2_gram232_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x605464536543605265a054a043604350a640541053a8408640a5a354a054a08364a04380a360541053a8 box36653_2_gram232_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x605464536543605265a054a043604350a640541053a8408640a5 box36653_2_gram232_run16_eq (box36653_2_gram232_run24_eq)))

def box36653_2_gram232 : Tree 11 := .close 29 0x605464536543605265a054a043604350a640541053a8408640a5a354a054a08364a04380a360541053a840a6a685a083a3605360652060524051
private theorem box36653_2_gram232_checked : box36653_2_gram232.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram228_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram232_run (by decide +kernel)

def box36653_2_gram228 : Tree 11 := .split 11 0xa0523260a685a2856052821065a854a853a882a581a5 0 5 (118038431887946) box36653_2_gram229 box36653_2_gram232
private theorem box36653_2_gram228_checked : box36653_2_gram228.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram227_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram228_run box36653_2_gram228_left_eq box36653_2_gram228_right_eq box36653_2_gram229_checked box36653_2_gram232_checked

private theorem box36653_2_gram233_run : box36653_2_gram227_right.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram227_right :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram227_right

private def box36653_2_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram227_right 0 0 0 5 (118038431887946) false).map Grid.toRows)
private def box36653_2_gram233_left : Option (Grid 11) := box36653_2_gram233_leftRows.map Grid.ofRows
private theorem box36653_2_gram233_left_eq : splitChild? row36653Orientation.signs box36653_2_gram227_right 0 0 0 5 (118038431887946) false = box36653_2_gram233_left := by decide +kernel

private def box36653_2_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram227_right 0 0 0 5 (118038431887946) true).map Grid.toRows)
private def box36653_2_gram233_right : Option (Grid 11) := box36653_2_gram233_rightRows.map Grid.ofRows
private theorem box36653_2_gram233_right_eq : splitChild? row36653Orientation.signs box36653_2_gram227_right 0 0 0 5 (118038431887946) true = box36653_2_gram233_right := by decide +kernel

private def box36653_2_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram233_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_2_gram234_run0 : Option (Grid 11) := box36653_2_gram234_run0Rows.map Grid.ofRows
private theorem box36653_2_gram234_run0_eq : (box36653_2_gram233_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_2_gram234_run0 := by decide +kernel

private theorem box36653_2_gram234_run : box36653_2_gram233_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_2_gram234_run0 :=
  box36653_2_gram234_run0_eq

private def box36653_2_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram234_run0 0 0 0 8 (118038431887946) false).map Grid.toRows)
private def box36653_2_gram234_left : Option (Grid 11) := box36653_2_gram234_leftRows.map Grid.ofRows
private theorem box36653_2_gram234_left_eq : splitChild? row36653Orientation.signs box36653_2_gram234_run0 0 0 0 8 (118038431887946) false = box36653_2_gram234_left := by decide +kernel

private def box36653_2_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram234_run0 0 0 0 8 (118038431887946) true).map Grid.toRows)
private def box36653_2_gram234_right : Option (Grid 11) := box36653_2_gram234_rightRows.map Grid.ofRows
private theorem box36653_2_gram234_right_eq : splitChild? row36653Orientation.signs box36653_2_gram234_run0 0 0 0 8 (118038431887946) true = box36653_2_gram234_right := by decide +kernel

private def box36653_2_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram234_left.bind (run row36653Orientation.signs 3 0x8210a0838150))).map Grid.toRows)
private def box36653_2_gram235_run0 : Option (Grid 11) := box36653_2_gram235_run0Rows.map Grid.ofRows
private theorem box36653_2_gram235_run0_eq : (box36653_2_gram234_left.bind (run row36653Orientation.signs 3 0x8210a0838150)) = box36653_2_gram235_run0 := by decide +kernel

private theorem box36653_2_gram235_run : box36653_2_gram234_left.bind (run row36653Orientation.signs 3 0x8210a0838150) = box36653_2_gram235_run0 :=
  box36653_2_gram235_run0_eq

private def box36653_2_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram235_run0 0 0 5 8 (-118038431887948) false).map Grid.toRows)
private def box36653_2_gram235_left : Option (Grid 11) := box36653_2_gram235_leftRows.map Grid.ofRows
private theorem box36653_2_gram235_left_eq : splitChild? row36653Orientation.signs box36653_2_gram235_run0 0 0 5 8 (-118038431887948) false = box36653_2_gram235_left := by decide +kernel

private def box36653_2_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram235_run0 0 0 5 8 (-118038431887948) true).map Grid.toRows)
private def box36653_2_gram235_right : Option (Grid 11) := box36653_2_gram235_rightRows.map Grid.ofRows
private theorem box36653_2_gram235_right_eq : splitChild? row36653Orientation.signs box36653_2_gram235_run0 0 0 5 8 (-118038431887948) true = box36653_2_gram235_right := by decide +kernel

private def box36653_2_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram235_left.bind (run row36653Orientation.signs 8 0xa083a321a180318032608150215050a8a085a052605265a8a285))).map Grid.toRows)
private def box36653_2_gram236_run0 : Option (Grid 11) := box36653_2_gram236_run0Rows.map Grid.ofRows
private theorem box36653_2_gram236_run0_eq : (box36653_2_gram235_left.bind (run row36653Orientation.signs 8 0xa083a321a180318032608150215050a8a085a052605265a8a285)) = box36653_2_gram236_run0 := by decide +kernel

private def box36653_2_gram236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram236_run0.bind (run row36653Orientation.signs 5 0xa083a321a18031803260))).map Grid.toRows)
private def box36653_2_gram236_run8 : Option (Grid 11) := box36653_2_gram236_run8Rows.map Grid.ofRows
private theorem box36653_2_gram236_run8_eq : (box36653_2_gram236_run0.bind (run row36653Orientation.signs 5 0xa083a321a18031803260)) = box36653_2_gram236_run8 := by decide +kernel

private theorem box36653_2_gram236_run : box36653_2_gram235_left.bind (run row36653Orientation.signs 13 0xa083a321a180318032608150215050a8a085a052605265a8a285) = box36653_2_gram236_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa083a321a180318032608150215050a8a085a052605265a8a285 box36653_2_gram236_run0_eq (box36653_2_gram236_run8_eq)

def box36653_2_gram236 : Tree 11 := .close 13 0xa083a321a180318032608150215050a8a085a052605265a8a285
private theorem box36653_2_gram236_checked : box36653_2_gram236.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram235_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram236_run (by decide +kernel)

private def box36653_2_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram235_right.bind (run row36653Orientation.signs 7 0x53a8a3855380531053a831808150))).map Grid.toRows)
private def box36653_2_gram237_run0 : Option (Grid 11) := box36653_2_gram237_run0Rows.map Grid.ofRows
private theorem box36653_2_gram237_run0_eq : (box36653_2_gram235_right.bind (run row36653Orientation.signs 7 0x53a8a3855380531053a831808150)) = box36653_2_gram237_run0 := by decide +kernel

private theorem box36653_2_gram237_run : box36653_2_gram235_right.bind (run row36653Orientation.signs 7 0x53a8a3855380531053a831808150) = box36653_2_gram237_run0 :=
  box36653_2_gram237_run0_eq

def box36653_2_gram237 : Tree 11 := .close 7 0x53a8a3855380531053a831808150
private theorem box36653_2_gram237_checked : box36653_2_gram237.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram235_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram237_run (by decide +kernel)

def box36653_2_gram235 : Tree 11 := .split 3 0x8210a0838150 5 8 (-118038431887948) box36653_2_gram236 box36653_2_gram237
private theorem box36653_2_gram235_checked : box36653_2_gram235.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram234_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram235_run box36653_2_gram235_left_eq box36653_2_gram235_right_eq box36653_2_gram236_checked box36653_2_gram237_checked

private def box36653_2_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram234_right.bind (run row36653Orientation.signs 8 0x64834380326082104210608340838150))).map Grid.toRows)
private def box36653_2_gram238_run0 : Option (Grid 11) := box36653_2_gram238_run0Rows.map Grid.ofRows
private theorem box36653_2_gram238_run0_eq : (box36653_2_gram234_right.bind (run row36653Orientation.signs 8 0x64834380326082104210608340838150)) = box36653_2_gram238_run0 := by decide +kernel

private theorem box36653_2_gram238_run : box36653_2_gram234_right.bind (run row36653Orientation.signs 8 0x64834380326082104210608340838150) = box36653_2_gram238_run0 :=
  box36653_2_gram238_run0_eq

private def box36653_2_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram238_run0 0 0 5 8 (-118038431887948) false).map Grid.toRows)
private def box36653_2_gram238_left : Option (Grid 11) := box36653_2_gram238_leftRows.map Grid.ofRows
private theorem box36653_2_gram238_left_eq : splitChild? row36653Orientation.signs box36653_2_gram238_run0 0 0 5 8 (-118038431887948) false = box36653_2_gram238_left := by decide +kernel

private def box36653_2_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram238_run0 0 0 5 8 (-118038431887948) true).map Grid.toRows)
private def box36653_2_gram238_right : Option (Grid 11) := box36653_2_gram238_rightRows.map Grid.ofRows
private theorem box36653_2_gram238_right_eq : splitChild? row36653Orientation.signs box36653_2_gram238_run0 0 0 5 8 (-118038431887948) true = box36653_2_gram238_right := by decide +kernel

private def box36653_2_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram238_left.bind (run row36653Orientation.signs 8 0xa085a054a083a35154313150a12053a8a083a052a3424286a28582505310821054a831808150))).map Grid.toRows)
private def box36653_2_gram239_run0 : Option (Grid 11) := box36653_2_gram239_run0Rows.map Grid.ofRows
private theorem box36653_2_gram239_run0_eq : (box36653_2_gram238_left.bind (run row36653Orientation.signs 8 0xa085a054a083a35154313150a12053a8a083a052a3424286a28582505310821054a831808150)) = box36653_2_gram239_run0 := by decide +kernel

private def box36653_2_gram239_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram239_run0.bind (run row36653Orientation.signs 8 0xa085a054a083a35154313150a12053a8a083a052a342))).map Grid.toRows)
private def box36653_2_gram239_run8 : Option (Grid 11) := box36653_2_gram239_run8Rows.map Grid.ofRows
private theorem box36653_2_gram239_run8_eq : (box36653_2_gram239_run0.bind (run row36653Orientation.signs 8 0xa085a054a083a35154313150a12053a8a083a052a342)) = box36653_2_gram239_run8 := by decide +kernel

private def box36653_2_gram239_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram239_run8.bind (run row36653Orientation.signs 3 0xa085a054a083))).map Grid.toRows)
private def box36653_2_gram239_run16 : Option (Grid 11) := box36653_2_gram239_run16Rows.map Grid.ofRows
private theorem box36653_2_gram239_run16_eq : (box36653_2_gram239_run8.bind (run row36653Orientation.signs 3 0xa085a054a083)) = box36653_2_gram239_run16 := by decide +kernel

private theorem box36653_2_gram239_run : box36653_2_gram238_left.bind (run row36653Orientation.signs 19 0xa085a054a083a35154313150a12053a8a083a052a3424286a28582505310821054a831808150) = box36653_2_gram239_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0xa085a054a083a35154313150a12053a8a083a052a3424286a28582505310821054a831808150 box36653_2_gram239_run0_eq (run_from_eq row36653Orientation.signs 8 3 0xa085a054a083a35154313150a12053a8a083a052a342 box36653_2_gram239_run8_eq (box36653_2_gram239_run16_eq))

def box36653_2_gram239 : Tree 11 := .close 19 0xa085a054a083a35154313150a12053a8a083a052a3424286a28582505310821054a831808150
private theorem box36653_2_gram239_checked : box36653_2_gram239.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram238_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram239_run (by decide +kernel)

private def box36653_2_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram238_right.bind (run row36653Orientation.signs 8 0x80535380532053a832a4a3424286a2858250))).map Grid.toRows)
private def box36653_2_gram240_run0 : Option (Grid 11) := box36653_2_gram240_run0Rows.map Grid.ofRows
private theorem box36653_2_gram240_run0_eq : (box36653_2_gram238_right.bind (run row36653Orientation.signs 8 0x80535380532053a832a4a3424286a2858250)) = box36653_2_gram240_run0 := by decide +kernel

private def box36653_2_gram240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram240_run0.bind (run row36653Orientation.signs 1 0x8053))).map Grid.toRows)
private def box36653_2_gram240_run8 : Option (Grid 11) := box36653_2_gram240_run8Rows.map Grid.ofRows
private theorem box36653_2_gram240_run8_eq : (box36653_2_gram240_run0.bind (run row36653Orientation.signs 1 0x8053)) = box36653_2_gram240_run8 := by decide +kernel

private theorem box36653_2_gram240_run : box36653_2_gram238_right.bind (run row36653Orientation.signs 9 0x80535380532053a832a4a3424286a2858250) = box36653_2_gram240_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x80535380532053a832a4a3424286a2858250 box36653_2_gram240_run0_eq (box36653_2_gram240_run8_eq)

def box36653_2_gram240 : Tree 11 := .close 9 0x80535380532053a832a4a3424286a2858250
private theorem box36653_2_gram240_checked : box36653_2_gram240.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram238_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram240_run (by decide +kernel)

def box36653_2_gram238 : Tree 11 := .split 8 0x64834380326082104210608340838150 5 8 (-118038431887948) box36653_2_gram239 box36653_2_gram240
private theorem box36653_2_gram238_checked : box36653_2_gram238.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram234_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram238_run box36653_2_gram238_left_eq box36653_2_gram238_right_eq box36653_2_gram239_checked box36653_2_gram240_checked

def box36653_2_gram234 : Tree 11 := .split 1 0x2150 0 8 (118038431887946) box36653_2_gram235 box36653_2_gram238
private theorem box36653_2_gram234_checked : box36653_2_gram234.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram233_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram234_run box36653_2_gram234_left_eq box36653_2_gram234_right_eq box36653_2_gram235_checked box36653_2_gram238_checked

private def box36653_2_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram233_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_2_gram241_run0 : Option (Grid 11) := box36653_2_gram241_run0Rows.map Grid.ofRows
private theorem box36653_2_gram241_run0_eq : (box36653_2_gram233_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_2_gram241_run0 := by decide +kernel

private theorem box36653_2_gram241_run : box36653_2_gram233_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_2_gram241_run0 :=
  box36653_2_gram241_run0_eq

private def box36653_2_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram241_run0 0 0 0 8 (118038431887946) false).map Grid.toRows)
private def box36653_2_gram241_left : Option (Grid 11) := box36653_2_gram241_leftRows.map Grid.ofRows
private theorem box36653_2_gram241_left_eq : splitChild? row36653Orientation.signs box36653_2_gram241_run0 0 0 0 8 (118038431887946) false = box36653_2_gram241_left := by decide +kernel

private def box36653_2_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram241_run0 0 0 0 8 (118038431887946) true).map Grid.toRows)
private def box36653_2_gram241_right : Option (Grid 11) := box36653_2_gram241_rightRows.map Grid.ofRows
private theorem box36653_2_gram241_right_eq : splitChild? row36653Orientation.signs box36653_2_gram241_run0 0 0 0 8 (118038431887946) true = box36653_2_gram241_right := by decide +kernel

private def box36653_2_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram241_left.bind (run row36653Orientation.signs 3 0xa083a3844380))).map Grid.toRows)
private def box36653_2_gram242_run0 : Option (Grid 11) := box36653_2_gram242_run0Rows.map Grid.ofRows
private theorem box36653_2_gram242_run0_eq : (box36653_2_gram241_left.bind (run row36653Orientation.signs 3 0xa083a3844380)) = box36653_2_gram242_run0 := by decide +kernel

private theorem box36653_2_gram242_run : box36653_2_gram241_left.bind (run row36653Orientation.signs 3 0xa083a3844380) = box36653_2_gram242_run0 :=
  box36653_2_gram242_run0_eq

private def box36653_2_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram242_run0 0 0 5 8 (-118038431887948) false).map Grid.toRows)
private def box36653_2_gram242_left : Option (Grid 11) := box36653_2_gram242_leftRows.map Grid.ofRows
private theorem box36653_2_gram242_left_eq : splitChild? row36653Orientation.signs box36653_2_gram242_run0 0 0 5 8 (-118038431887948) false = box36653_2_gram242_left := by decide +kernel

private def box36653_2_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram242_run0 0 0 5 8 (-118038431887948) true).map Grid.toRows)
private def box36653_2_gram242_right : Option (Grid 11) := box36653_2_gram242_rightRows.map Grid.ofRows
private theorem box36653_2_gram242_right_eq : splitChild? row36653Orientation.signs box36653_2_gram242_run0 0 0 5 8 (-118038431887948) true = box36653_2_gram242_right := by decide +kernel

private def box36653_2_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram242_left.bind (run row36653Orientation.signs 8 0xa085a083a351a0513150a12053a8a083a3605360a685a285a05260525310821065a8a28531808150))).map Grid.toRows)
private def box36653_2_gram243_run0 : Option (Grid 11) := box36653_2_gram243_run0Rows.map Grid.ofRows
private theorem box36653_2_gram243_run0_eq : (box36653_2_gram242_left.bind (run row36653Orientation.signs 8 0xa085a083a351a0513150a12053a8a083a3605360a685a285a05260525310821065a8a28531808150)) = box36653_2_gram243_run0 := by decide +kernel

private def box36653_2_gram243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram243_run0.bind (run row36653Orientation.signs 8 0xa085a083a351a0513150a12053a8a083a3605360a685a285))).map Grid.toRows)
private def box36653_2_gram243_run8 : Option (Grid 11) := box36653_2_gram243_run8Rows.map Grid.ofRows
private theorem box36653_2_gram243_run8_eq : (box36653_2_gram243_run0.bind (run row36653Orientation.signs 8 0xa085a083a351a0513150a12053a8a083a3605360a685a285)) = box36653_2_gram243_run8 := by decide +kernel

private def box36653_2_gram243_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram243_run8.bind (run row36653Orientation.signs 4 0xa085a083a351a051))).map Grid.toRows)
private def box36653_2_gram243_run16 : Option (Grid 11) := box36653_2_gram243_run16Rows.map Grid.ofRows
private theorem box36653_2_gram243_run16_eq : (box36653_2_gram243_run8.bind (run row36653Orientation.signs 4 0xa085a083a351a051)) = box36653_2_gram243_run16 := by decide +kernel

private theorem box36653_2_gram243_run : box36653_2_gram242_left.bind (run row36653Orientation.signs 20 0xa085a083a351a0513150a12053a8a083a3605360a685a285a05260525310821065a8a28531808150) = box36653_2_gram243_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0xa085a083a351a0513150a12053a8a083a3605360a685a285a05260525310821065a8a28531808150 box36653_2_gram243_run0_eq (run_from_eq row36653Orientation.signs 8 4 0xa085a083a351a0513150a12053a8a083a3605360a685a285 box36653_2_gram243_run8_eq (box36653_2_gram243_run16_eq))

def box36653_2_gram243 : Tree 11 := .close 20 0xa085a083a351a0513150a12053a8a083a3605360a685a285a05260525310821065a8a28531808150
private theorem box36653_2_gram243_checked : box36653_2_gram243.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram242_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram243_run (by decide +kernel)

private theorem box36653_2_gram244_run : box36653_2_gram242_right.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram242_right :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram242_right

private def box36653_2_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram242_right 0 0 0 5 (130949914761344) false).map Grid.toRows)
private def box36653_2_gram244_left : Option (Grid 11) := box36653_2_gram244_leftRows.map Grid.ofRows
private theorem box36653_2_gram244_left_eq : splitChild? row36653Orientation.signs box36653_2_gram242_right 0 0 0 5 (130949914761344) false = box36653_2_gram244_left := by decide +kernel

private def box36653_2_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram242_right 0 0 0 5 (130949914761344) true).map Grid.toRows)
private def box36653_2_gram244_right : Option (Grid 11) := box36653_2_gram244_rightRows.map Grid.ofRows
private theorem box36653_2_gram244_right_eq : splitChild? row36653Orientation.signs box36653_2_gram242_right 0 0 0 5 (130949914761344) true = box36653_2_gram244_right := by decide +kernel

private def box36653_2_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram244_left.bind (run row36653Orientation.signs 8 0x80535380531053a8a386a6856582318082508150))).map Grid.toRows)
private def box36653_2_gram245_run0 : Option (Grid 11) := box36653_2_gram245_run0Rows.map Grid.ofRows
private theorem box36653_2_gram245_run0_eq : (box36653_2_gram244_left.bind (run row36653Orientation.signs 8 0x80535380531053a8a386a6856582318082508150)) = box36653_2_gram245_run0 := by decide +kernel

private def box36653_2_gram245_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram245_run0.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_2_gram245_run8 : Option (Grid 11) := box36653_2_gram245_run8Rows.map Grid.ofRows
private theorem box36653_2_gram245_run8_eq : (box36653_2_gram245_run0.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_2_gram245_run8 := by decide +kernel

private theorem box36653_2_gram245_run : box36653_2_gram244_left.bind (run row36653Orientation.signs 10 0x80535380531053a8a386a6856582318082508150) = box36653_2_gram245_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x80535380531053a8a386a6856582318082508150 box36653_2_gram245_run0_eq (box36653_2_gram245_run8_eq)

def box36653_2_gram245 : Tree 11 := .close 10 0x80535380531053a8a386a6856582318082508150
private theorem box36653_2_gram245_checked : box36653_2_gram245.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram244_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram245_run (by decide +kernel)

private def box36653_2_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram244_right.bind (run row36653Orientation.signs 8 0xa853a3805380a34053a8a085a364a0525310a685a2856582318082508150))).map Grid.toRows)
private def box36653_2_gram246_run0 : Option (Grid 11) := box36653_2_gram246_run0Rows.map Grid.ofRows
private theorem box36653_2_gram246_run0_eq : (box36653_2_gram244_right.bind (run row36653Orientation.signs 8 0xa853a3805380a34053a8a085a364a0525310a685a2856582318082508150)) = box36653_2_gram246_run0 := by decide +kernel

private def box36653_2_gram246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram246_run0.bind (run row36653Orientation.signs 7 0xa853a3805380a34053a8a085a364))).map Grid.toRows)
private def box36653_2_gram246_run8 : Option (Grid 11) := box36653_2_gram246_run8Rows.map Grid.ofRows
private theorem box36653_2_gram246_run8_eq : (box36653_2_gram246_run0.bind (run row36653Orientation.signs 7 0xa853a3805380a34053a8a085a364)) = box36653_2_gram246_run8 := by decide +kernel

private theorem box36653_2_gram246_run : box36653_2_gram244_right.bind (run row36653Orientation.signs 15 0xa853a3805380a34053a8a085a364a0525310a685a2856582318082508150) = box36653_2_gram246_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa853a3805380a34053a8a085a364a0525310a685a2856582318082508150 box36653_2_gram246_run0_eq (box36653_2_gram246_run8_eq)

def box36653_2_gram246 : Tree 11 := .close 15 0xa853a3805380a34053a8a085a364a0525310a685a2856582318082508150
private theorem box36653_2_gram246_checked : box36653_2_gram246.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram244_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram246_run (by decide +kernel)

def box36653_2_gram244 : Tree 11 := .split 0 0x0 0 5 (130949914761344) box36653_2_gram245 box36653_2_gram246
private theorem box36653_2_gram244_checked : box36653_2_gram244.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram242_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram244_run box36653_2_gram244_left_eq box36653_2_gram244_right_eq box36653_2_gram245_checked box36653_2_gram246_checked

def box36653_2_gram242 : Tree 11 := .split 3 0xa083a3844380 5 8 (-118038431887948) box36653_2_gram243 box36653_2_gram244
private theorem box36653_2_gram242_checked : box36653_2_gram242.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram241_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram242_run box36653_2_gram242_left_eq box36653_2_gram242_right_eq box36653_2_gram243_checked box36653_2_gram244_checked

private def box36653_2_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram241_right.bind (run row36653Orientation.signs 8 0x65436532325154a03260635043503150314053a840a5a354a054a083a360536065205410a685a0834063a0526052532065a853a8a285a384a6434380821040838150))).map Grid.toRows)
private def box36653_2_gram247_run0 : Option (Grid 11) := box36653_2_gram247_run0Rows.map Grid.ofRows
private theorem box36653_2_gram247_run0_eq : (box36653_2_gram241_right.bind (run row36653Orientation.signs 8 0x65436532325154a03260635043503150314053a840a5a354a054a083a360536065205410a685a0834063a0526052532065a853a8a285a384a6434380821040838150)) = box36653_2_gram247_run0 := by decide +kernel

private def box36653_2_gram247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram247_run0.bind (run row36653Orientation.signs 8 0x65436532325154a03260635043503150314053a840a5a354a054a083a360536065205410a685a0834063a0526052532065a8))).map Grid.toRows)
private def box36653_2_gram247_run8 : Option (Grid 11) := box36653_2_gram247_run8Rows.map Grid.ofRows
private theorem box36653_2_gram247_run8_eq : (box36653_2_gram247_run0.bind (run row36653Orientation.signs 8 0x65436532325154a03260635043503150314053a840a5a354a054a083a360536065205410a685a0834063a0526052532065a8)) = box36653_2_gram247_run8 := by decide +kernel

private def box36653_2_gram247_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram247_run8.bind (run row36653Orientation.signs 8 0x65436532325154a03260635043503150314053a840a5a354a054a083a36053606520))).map Grid.toRows)
private def box36653_2_gram247_run16 : Option (Grid 11) := box36653_2_gram247_run16Rows.map Grid.ofRows
private theorem box36653_2_gram247_run16_eq : (box36653_2_gram247_run8.bind (run row36653Orientation.signs 8 0x65436532325154a03260635043503150314053a840a5a354a054a083a36053606520)) = box36653_2_gram247_run16 := by decide +kernel

private def box36653_2_gram247_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram247_run16.bind (run row36653Orientation.signs 8 0x65436532325154a032606350435031503140))).map Grid.toRows)
private def box36653_2_gram247_run24 : Option (Grid 11) := box36653_2_gram247_run24Rows.map Grid.ofRows
private theorem box36653_2_gram247_run24_eq : (box36653_2_gram247_run16.bind (run row36653Orientation.signs 8 0x65436532325154a032606350435031503140)) = box36653_2_gram247_run24 := by decide +kernel

private def box36653_2_gram247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram247_run24.bind (run row36653Orientation.signs 1 0x6543))).map Grid.toRows)
private def box36653_2_gram247_run32 : Option (Grid 11) := box36653_2_gram247_run32Rows.map Grid.ofRows
private theorem box36653_2_gram247_run32_eq : (box36653_2_gram247_run24.bind (run row36653Orientation.signs 1 0x6543)) = box36653_2_gram247_run32 := by decide +kernel

private theorem box36653_2_gram247_run : box36653_2_gram241_right.bind (run row36653Orientation.signs 33 0x65436532325154a03260635043503150314053a840a5a354a054a083a360536065205410a685a0834063a0526052532065a853a8a285a384a6434380821040838150) = box36653_2_gram247_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x65436532325154a03260635043503150314053a840a5a354a054a083a360536065205410a685a0834063a0526052532065a853a8a285a384a6434380821040838150 box36653_2_gram247_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x65436532325154a03260635043503150314053a840a5a354a054a083a360536065205410a685a0834063a0526052532065a8 box36653_2_gram247_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x65436532325154a03260635043503150314053a840a5a354a054a083a36053606520 box36653_2_gram247_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x65436532325154a032606350435031503140 box36653_2_gram247_run24_eq (box36653_2_gram247_run32_eq))))

def box36653_2_gram247 : Tree 11 := .close 33 0x65436532325154a03260635043503150314053a840a5a354a054a083a360536065205410a685a0834063a0526052532065a853a8a285a384a6434380821040838150
private theorem box36653_2_gram247_checked : box36653_2_gram247.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram241_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram247_run (by decide +kernel)

def box36653_2_gram241 : Tree 11 := .split 2 0x40512150 0 8 (118038431887946) box36653_2_gram242 box36653_2_gram247
private theorem box36653_2_gram241_checked : box36653_2_gram241.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram233_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram241_run box36653_2_gram241_left_eq box36653_2_gram241_right_eq box36653_2_gram242_checked box36653_2_gram247_checked

def box36653_2_gram233 : Tree 11 := .split 0 0x0 0 5 (118038431887946) box36653_2_gram234 box36653_2_gram241
private theorem box36653_2_gram233_checked : box36653_2_gram233.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram227_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram233_run box36653_2_gram233_left_eq box36653_2_gram233_right_eq box36653_2_gram234_checked box36653_2_gram241_checked

def box36653_2_gram227 : Tree 11 := .split 1 0xa083 5 8 (-143861397634744) box36653_2_gram228 box36653_2_gram233
private theorem box36653_2_gram227_checked : box36653_2_gram227.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram226_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram227_run box36653_2_gram227_left_eq box36653_2_gram227_right_eq box36653_2_gram228_checked box36653_2_gram233_checked

private def box36653_2_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram226_right.bind (run row36653Orientation.signs 5 0x43804083326060838130))).map Grid.toRows)
private def box36653_2_gram248_run0 : Option (Grid 11) := box36653_2_gram248_run0Rows.map Grid.ofRows
private theorem box36653_2_gram248_run0_eq : (box36653_2_gram226_right.bind (run row36653Orientation.signs 5 0x43804083326060838130)) = box36653_2_gram248_run0 := by decide +kernel

private theorem box36653_2_gram248_run : box36653_2_gram226_right.bind (run row36653Orientation.signs 5 0x43804083326060838130) = box36653_2_gram248_run0 :=
  box36653_2_gram248_run0_eq

private def box36653_2_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram248_run0 0 0 5 8 (-143861397634744) false).map Grid.toRows)
private def box36653_2_gram248_left : Option (Grid 11) := box36653_2_gram248_leftRows.map Grid.ofRows
private theorem box36653_2_gram248_left_eq : splitChild? row36653Orientation.signs box36653_2_gram248_run0 0 0 5 8 (-143861397634744) false = box36653_2_gram248_left := by decide +kernel

private def box36653_2_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram248_run0 0 0 5 8 (-143861397634744) true).map Grid.toRows)
private def box36653_2_gram248_right : Option (Grid 11) := box36653_2_gram248_rightRows.map Grid.ofRows
private theorem box36653_2_gram248_right_eq : splitChild? row36653Orientation.signs box36653_2_gram248_run0 0 0 5 8 (-143861397634744) true = box36653_2_gram248_right := by decide +kernel

private def box36653_2_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram248_left.bind (run row36653Orientation.signs 8 0x813031a5a154a183815354313160532053a832a86184a354a25481536052653154313160821053a8428661848152a342641082104286a28561848152438053603260643061208210421082a581a54085536260526580))).map Grid.toRows)
private def box36653_2_gram249_run0 : Option (Grid 11) := box36653_2_gram249_run0Rows.map Grid.ofRows
private theorem box36653_2_gram249_run0_eq : (box36653_2_gram248_left.bind (run row36653Orientation.signs 8 0x813031a5a154a183815354313160532053a832a86184a354a25481536052653154313160821053a8428661848152a342641082104286a28561848152438053603260643061208210421082a581a54085536260526580)) = box36653_2_gram249_run0 := by decide +kernel

private def box36653_2_gram249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram249_run0.bind (run row36653Orientation.signs 8 0x813031a5a154a183815354313160532053a832a86184a354a25481536052653154313160821053a8428661848152a342641082104286a2856184815243805360326064306120))).map Grid.toRows)
private def box36653_2_gram249_run8 : Option (Grid 11) := box36653_2_gram249_run8Rows.map Grid.ofRows
private theorem box36653_2_gram249_run8_eq : (box36653_2_gram249_run0.bind (run row36653Orientation.signs 8 0x813031a5a154a183815354313160532053a832a86184a354a25481536052653154313160821053a8428661848152a342641082104286a2856184815243805360326064306120)) = box36653_2_gram249_run8 := by decide +kernel

private def box36653_2_gram249_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram249_run8.bind (run row36653Orientation.signs 8 0x813031a5a154a183815354313160532053a832a86184a354a25481536052653154313160821053a8428661848152a342641082104286))).map Grid.toRows)
private def box36653_2_gram249_run16 : Option (Grid 11) := box36653_2_gram249_run16Rows.map Grid.ofRows
private theorem box36653_2_gram249_run16_eq : (box36653_2_gram249_run8.bind (run row36653Orientation.signs 8 0x813031a5a154a183815354313160532053a832a86184a354a25481536052653154313160821053a8428661848152a342641082104286)) = box36653_2_gram249_run16 := by decide +kernel

private def box36653_2_gram249_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram249_run16.bind (run row36653Orientation.signs 8 0x813031a5a154a183815354313160532053a832a86184a354a254815360526531543131608210))).map Grid.toRows)
private def box36653_2_gram249_run24 : Option (Grid 11) := box36653_2_gram249_run24Rows.map Grid.ofRows
private theorem box36653_2_gram249_run24_eq : (box36653_2_gram249_run16.bind (run row36653Orientation.signs 8 0x813031a5a154a183815354313160532053a832a86184a354a254815360526531543131608210)) = box36653_2_gram249_run24 := by decide +kernel

private def box36653_2_gram249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram249_run24.bind (run row36653Orientation.signs 8 0x813031a5a154a183815354313160532053a832a86184))).map Grid.toRows)
private def box36653_2_gram249_run32 : Option (Grid 11) := box36653_2_gram249_run32Rows.map Grid.ofRows
private theorem box36653_2_gram249_run32_eq : (box36653_2_gram249_run24.bind (run row36653Orientation.signs 8 0x813031a5a154a183815354313160532053a832a86184)) = box36653_2_gram249_run32 := by decide +kernel

private def box36653_2_gram249_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram249_run32.bind (run row36653Orientation.signs 3 0x813031a5a154))).map Grid.toRows)
private def box36653_2_gram249_run40 : Option (Grid 11) := box36653_2_gram249_run40Rows.map Grid.ofRows
private theorem box36653_2_gram249_run40_eq : (box36653_2_gram249_run32.bind (run row36653Orientation.signs 3 0x813031a5a154)) = box36653_2_gram249_run40 := by decide +kernel

private theorem box36653_2_gram249_run : box36653_2_gram248_left.bind (run row36653Orientation.signs 43 0x813031a5a154a183815354313160532053a832a86184a354a25481536052653154313160821053a8428661848152a342641082104286a28561848152438053603260643061208210421082a581a54085536260526580) = box36653_2_gram249_run40 :=
  run_from_eq row36653Orientation.signs 8 35 0x813031a5a154a183815354313160532053a832a86184a354a25481536052653154313160821053a8428661848152a342641082104286a28561848152438053603260643061208210421082a581a54085536260526580 box36653_2_gram249_run0_eq (run_from_eq row36653Orientation.signs 8 27 0x813031a5a154a183815354313160532053a832a86184a354a25481536052653154313160821053a8428661848152a342641082104286a2856184815243805360326064306120 box36653_2_gram249_run8_eq (run_from_eq row36653Orientation.signs 8 19 0x813031a5a154a183815354313160532053a832a86184a354a25481536052653154313160821053a8428661848152a342641082104286 box36653_2_gram249_run16_eq (run_from_eq row36653Orientation.signs 8 11 0x813031a5a154a183815354313160532053a832a86184a354a254815360526531543131608210 box36653_2_gram249_run24_eq (run_from_eq row36653Orientation.signs 8 3 0x813031a5a154a183815354313160532053a832a86184 box36653_2_gram249_run32_eq (box36653_2_gram249_run40_eq)))))

def box36653_2_gram249 : Tree 11 := .close 43 0x813031a5a154a183815354313160532053a832a86184a354a25481536052653154313160821053a8428661848152a342641082104286a28561848152438053603260643061208210421082a581a54085536260526580
private theorem box36653_2_gram249_checked : box36653_2_gram249.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram248_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram249_run (by decide +kernel)

private theorem box36653_2_gram250_run : box36653_2_gram248_right.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram248_right :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram248_right

private def box36653_2_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram248_right 0 0 0 8 (169684363381540) false).map Grid.toRows)
private def box36653_2_gram250_left : Option (Grid 11) := box36653_2_gram250_leftRows.map Grid.ofRows
private theorem box36653_2_gram250_left_eq : splitChild? row36653Orientation.signs box36653_2_gram248_right 0 0 0 8 (169684363381540) false = box36653_2_gram250_left := by decide +kernel

private def box36653_2_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram248_right 0 0 0 8 (169684363381540) true).map Grid.toRows)
private def box36653_2_gram250_right : Option (Grid 11) := box36653_2_gram250_rightRows.map Grid.ofRows
private theorem box36653_2_gram250_right_eq : splitChild? row36653Orientation.signs box36653_2_gram248_right 0 0 0 8 (169684363381540) true = box36653_2_gram250_right := by decide +kernel

private def box36653_2_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram250_left.bind (run row36653Orientation.signs 8 0x605265a853a8a384a64343805310408343803180))).map Grid.toRows)
private def box36653_2_gram251_run0 : Option (Grid 11) := box36653_2_gram251_run0Rows.map Grid.ofRows
private theorem box36653_2_gram251_run0_eq : (box36653_2_gram250_left.bind (run row36653Orientation.signs 8 0x605265a853a8a384a64343805310408343803180)) = box36653_2_gram251_run0 := by decide +kernel

private def box36653_2_gram251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram251_run0.bind (run row36653Orientation.signs 2 0x605265a8))).map Grid.toRows)
private def box36653_2_gram251_run8 : Option (Grid 11) := box36653_2_gram251_run8Rows.map Grid.ofRows
private theorem box36653_2_gram251_run8_eq : (box36653_2_gram251_run0.bind (run row36653Orientation.signs 2 0x605265a8)) = box36653_2_gram251_run8 := by decide +kernel

private theorem box36653_2_gram251_run : box36653_2_gram250_left.bind (run row36653Orientation.signs 10 0x605265a853a8a384a64343805310408343803180) = box36653_2_gram251_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x605265a853a8a384a64343805310408343803180 box36653_2_gram251_run0_eq (box36653_2_gram251_run8_eq)

private def box36653_2_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram251_run8 0 0 0 5 (118038431887946) false).map Grid.toRows)
private def box36653_2_gram251_left : Option (Grid 11) := box36653_2_gram251_leftRows.map Grid.ofRows
private theorem box36653_2_gram251_left_eq : splitChild? row36653Orientation.signs box36653_2_gram251_run8 0 0 0 5 (118038431887946) false = box36653_2_gram251_left := by decide +kernel

private def box36653_2_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram251_run8 0 0 0 5 (118038431887946) true).map Grid.toRows)
private def box36653_2_gram251_right : Option (Grid 11) := box36653_2_gram251_rightRows.map Grid.ofRows
private theorem box36653_2_gram251_right_eq : splitChild? row36653Orientation.signs box36653_2_gram251_run8 0 0 0 5 (118038431887946) true = box36653_2_gram251_right := by decide +kernel

private def box36653_2_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram251_left.bind (run row36653Orientation.signs 8 0x32606350325053a8a3546052536065305410))).map Grid.toRows)
private def box36653_2_gram252_run0 : Option (Grid 11) := box36653_2_gram252_run0Rows.map Grid.ofRows
private theorem box36653_2_gram252_run0_eq : (box36653_2_gram251_left.bind (run row36653Orientation.signs 8 0x32606350325053a8a3546052536065305410)) = box36653_2_gram252_run0 := by decide +kernel

private def box36653_2_gram252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram252_run0.bind (run row36653Orientation.signs 1 0x3260))).map Grid.toRows)
private def box36653_2_gram252_run8 : Option (Grid 11) := box36653_2_gram252_run8Rows.map Grid.ofRows
private theorem box36653_2_gram252_run8_eq : (box36653_2_gram252_run0.bind (run row36653Orientation.signs 1 0x3260)) = box36653_2_gram252_run8 := by decide +kernel

private theorem box36653_2_gram252_run : box36653_2_gram251_left.bind (run row36653Orientation.signs 9 0x32606350325053a8a3546052536065305410) = box36653_2_gram252_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x32606350325053a8a3546052536065305410 box36653_2_gram252_run0_eq (box36653_2_gram252_run8_eq)

def box36653_2_gram252 : Tree 11 := .close 9 0x32606350325053a8a3546052536065305410
private theorem box36653_2_gram252_checked : box36653_2_gram252.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram251_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram252_run (by decide +kernel)

private def box36653_2_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram251_right.bind (run row36653Orientation.signs 8 0x10a5a1858164a154a054a0835463506340636453815361536143635261526532325154314380536032606350315065306430652053a8a35440636052405154313180536081505410))).map Grid.toRows)
private def box36653_2_gram253_run0 : Option (Grid 11) := box36653_2_gram253_run0Rows.map Grid.ofRows
private theorem box36653_2_gram253_run0_eq : (box36653_2_gram251_right.bind (run row36653Orientation.signs 8 0x10a5a1858164a154a054a0835463506340636453815361536143635261526532325154314380536032606350315065306430652053a8a35440636052405154313180536081505410)) = box36653_2_gram253_run0 := by decide +kernel

private def box36653_2_gram253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram253_run0.bind (run row36653Orientation.signs 8 0x10a5a1858164a154a054a0835463506340636453815361536143635261526532325154314380536032606350315065306430652053a8a354))).map Grid.toRows)
private def box36653_2_gram253_run8 : Option (Grid 11) := box36653_2_gram253_run8Rows.map Grid.ofRows
private theorem box36653_2_gram253_run8_eq : (box36653_2_gram253_run0.bind (run row36653Orientation.signs 8 0x10a5a1858164a154a054a0835463506340636453815361536143635261526532325154314380536032606350315065306430652053a8a354)) = box36653_2_gram253_run8 := by decide +kernel

private def box36653_2_gram253_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram253_run8.bind (run row36653Orientation.signs 8 0x10a5a1858164a154a054a08354635063406364538153615361436352615265323251543143805360))).map Grid.toRows)
private def box36653_2_gram253_run16 : Option (Grid 11) := box36653_2_gram253_run16Rows.map Grid.ofRows
private theorem box36653_2_gram253_run16_eq : (box36653_2_gram253_run8.bind (run row36653Orientation.signs 8 0x10a5a1858164a154a054a08354635063406364538153615361436352615265323251543143805360)) = box36653_2_gram253_run16 := by decide +kernel

private def box36653_2_gram253_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram253_run16.bind (run row36653Orientation.signs 8 0x10a5a1858164a154a054a083546350634063645381536153))).map Grid.toRows)
private def box36653_2_gram253_run24 : Option (Grid 11) := box36653_2_gram253_run24Rows.map Grid.ofRows
private theorem box36653_2_gram253_run24_eq : (box36653_2_gram253_run16.bind (run row36653Orientation.signs 8 0x10a5a1858164a154a054a083546350634063645381536153)) = box36653_2_gram253_run24 := by decide +kernel

private def box36653_2_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram253_run24.bind (run row36653Orientation.signs 4 0x10a5a1858164a154))).map Grid.toRows)
private def box36653_2_gram253_run32 : Option (Grid 11) := box36653_2_gram253_run32Rows.map Grid.ofRows
private theorem box36653_2_gram253_run32_eq : (box36653_2_gram253_run24.bind (run row36653Orientation.signs 4 0x10a5a1858164a154)) = box36653_2_gram253_run32 := by decide +kernel

private theorem box36653_2_gram253_run : box36653_2_gram251_right.bind (run row36653Orientation.signs 36 0x10a5a1858164a154a054a0835463506340636453815361536143635261526532325154314380536032606350315065306430652053a8a35440636052405154313180536081505410) = box36653_2_gram253_run32 :=
  run_from_eq row36653Orientation.signs 8 28 0x10a5a1858164a154a054a0835463506340636453815361536143635261526532325154314380536032606350315065306430652053a8a35440636052405154313180536081505410 box36653_2_gram253_run0_eq (run_from_eq row36653Orientation.signs 8 20 0x10a5a1858164a154a054a0835463506340636453815361536143635261526532325154314380536032606350315065306430652053a8a354 box36653_2_gram253_run8_eq (run_from_eq row36653Orientation.signs 8 12 0x10a5a1858164a154a054a08354635063406364538153615361436352615265323251543143805360 box36653_2_gram253_run16_eq (run_from_eq row36653Orientation.signs 8 4 0x10a5a1858164a154a054a083546350634063645381536153 box36653_2_gram253_run24_eq (box36653_2_gram253_run32_eq))))

def box36653_2_gram253 : Tree 11 := .close 36 0x10a5a1858164a154a054a0835463506340636453815361536143635261526532325154314380536032606350315065306430652053a8a35440636052405154313180536081505410
private theorem box36653_2_gram253_checked : box36653_2_gram253.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram251_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram253_run (by decide +kernel)

def box36653_2_gram251 : Tree 11 := .split 10 0x605265a853a8a384a64343805310408343803180 0 5 (118038431887946) box36653_2_gram252 box36653_2_gram253
private theorem box36653_2_gram251_checked : box36653_2_gram251.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram250_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram251_run box36653_2_gram251_left_eq box36653_2_gram251_right_eq box36653_2_gram252_checked box36653_2_gram253_checked

private def box36653_2_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram250_right.bind (run row36653Orientation.signs 8 0x406140516120618450636453815321534053605231506530532053a832a8a354a3425431438031805360541053108210421053a84286a285a38440838152605265804380318081308210))).map Grid.toRows)
private def box36653_2_gram254_run0 : Option (Grid 11) := box36653_2_gram254_run0Rows.map Grid.ofRows
private theorem box36653_2_gram254_run0_eq : (box36653_2_gram250_right.bind (run row36653Orientation.signs 8 0x406140516120618450636453815321534053605231506530532053a832a8a354a3425431438031805360541053108210421053a84286a285a38440838152605265804380318081308210)) = box36653_2_gram254_run0 := by decide +kernel

private def box36653_2_gram254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram254_run0.bind (run row36653Orientation.signs 8 0x406140516120618450636453815321534053605231506530532053a832a8a354a3425431438031805360541053108210421053a84286a285a384))).map Grid.toRows)
private def box36653_2_gram254_run8 : Option (Grid 11) := box36653_2_gram254_run8Rows.map Grid.ofRows
private theorem box36653_2_gram254_run8_eq : (box36653_2_gram254_run0.bind (run row36653Orientation.signs 8 0x406140516120618450636453815321534053605231506530532053a832a8a354a3425431438031805360541053108210421053a84286a285a384)) = box36653_2_gram254_run8 := by decide +kernel

private def box36653_2_gram254_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram254_run8.bind (run row36653Orientation.signs 8 0x406140516120618450636453815321534053605231506530532053a832a8a354a3425431438031805360))).map Grid.toRows)
private def box36653_2_gram254_run16 : Option (Grid 11) := box36653_2_gram254_run16Rows.map Grid.ofRows
private theorem box36653_2_gram254_run16_eq : (box36653_2_gram254_run8.bind (run row36653Orientation.signs 8 0x406140516120618450636453815321534053605231506530532053a832a8a354a3425431438031805360)) = box36653_2_gram254_run16 := by decide +kernel

private def box36653_2_gram254_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram254_run16.bind (run row36653Orientation.signs 8 0x4061405161206184506364538153215340536052315065305320))).map Grid.toRows)
private def box36653_2_gram254_run24 : Option (Grid 11) := box36653_2_gram254_run24Rows.map Grid.ofRows
private theorem box36653_2_gram254_run24_eq : (box36653_2_gram254_run16.bind (run row36653Orientation.signs 8 0x4061405161206184506364538153215340536052315065305320)) = box36653_2_gram254_run24 := by decide +kernel

private def box36653_2_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram254_run24.bind (run row36653Orientation.signs 5 0x40614051612061845063))).map Grid.toRows)
private def box36653_2_gram254_run32 : Option (Grid 11) := box36653_2_gram254_run32Rows.map Grid.ofRows
private theorem box36653_2_gram254_run32_eq : (box36653_2_gram254_run24.bind (run row36653Orientation.signs 5 0x40614051612061845063)) = box36653_2_gram254_run32 := by decide +kernel

private theorem box36653_2_gram254_run : box36653_2_gram250_right.bind (run row36653Orientation.signs 37 0x406140516120618450636453815321534053605231506530532053a832a8a354a3425431438031805360541053108210421053a84286a285a38440838152605265804380318081308210) = box36653_2_gram254_run32 :=
  run_from_eq row36653Orientation.signs 8 29 0x406140516120618450636453815321534053605231506530532053a832a8a354a3425431438031805360541053108210421053a84286a285a38440838152605265804380318081308210 box36653_2_gram254_run0_eq (run_from_eq row36653Orientation.signs 8 21 0x406140516120618450636453815321534053605231506530532053a832a8a354a3425431438031805360541053108210421053a84286a285a384 box36653_2_gram254_run8_eq (run_from_eq row36653Orientation.signs 8 13 0x406140516120618450636453815321534053605231506530532053a832a8a354a3425431438031805360 box36653_2_gram254_run16_eq (run_from_eq row36653Orientation.signs 8 5 0x4061405161206184506364538153215340536052315065305320 box36653_2_gram254_run24_eq (box36653_2_gram254_run32_eq))))

def box36653_2_gram254 : Tree 11 := .close 37 0x406140516120618450636453815321534053605231506530532053a832a8a354a3425431438031805360541053108210421053a84286a285a38440838152605265804380318081308210
private theorem box36653_2_gram254_checked : box36653_2_gram254.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram250_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram254_run (by decide +kernel)

def box36653_2_gram250 : Tree 11 := .split 0 0x0 0 8 (169684363381540) box36653_2_gram251 box36653_2_gram254
private theorem box36653_2_gram250_checked : box36653_2_gram250.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram248_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram250_run box36653_2_gram250_left_eq box36653_2_gram250_right_eq box36653_2_gram251_checked box36653_2_gram254_checked

def box36653_2_gram248 : Tree 11 := .split 5 0x43804083326060838130 5 8 (-143861397634744) box36653_2_gram249 box36653_2_gram250
private theorem box36653_2_gram248_checked : box36653_2_gram248.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram226_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram248_run box36653_2_gram248_left_eq box36653_2_gram248_right_eq box36653_2_gram249_checked box36653_2_gram250_checked

def box36653_2_gram226 : Tree 11 := .split 1 0x2150 0 8 (143861397634743) box36653_2_gram227 box36653_2_gram248
private theorem box36653_2_gram226_checked : box36653_2_gram226.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram225_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram226_run box36653_2_gram226_left_eq box36653_2_gram226_right_eq box36653_2_gram227_checked box36653_2_gram248_checked

private def box36653_2_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram225_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_2_gram255_run0 : Option (Grid 11) := box36653_2_gram255_run0Rows.map Grid.ofRows
private theorem box36653_2_gram255_run0_eq : (box36653_2_gram225_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_2_gram255_run0 := by decide +kernel

private theorem box36653_2_gram255_run : box36653_2_gram225_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_2_gram255_run0 :=
  box36653_2_gram255_run0_eq

private def box36653_2_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram255_run0 0 0 0 8 (143861397634743) false).map Grid.toRows)
private def box36653_2_gram255_left : Option (Grid 11) := box36653_2_gram255_leftRows.map Grid.ofRows
private theorem box36653_2_gram255_left_eq : splitChild? row36653Orientation.signs box36653_2_gram255_run0 0 0 0 8 (143861397634743) false = box36653_2_gram255_left := by decide +kernel

private def box36653_2_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram255_run0 0 0 0 8 (143861397634743) true).map Grid.toRows)
private def box36653_2_gram255_right : Option (Grid 11) := box36653_2_gram255_rightRows.map Grid.ofRows
private theorem box36653_2_gram255_right_eq : splitChild? row36653Orientation.signs box36653_2_gram255_run0 0 0 0 8 (143861397634743) true = box36653_2_gram255_right := by decide +kernel

private theorem box36653_2_gram256_run : box36653_2_gram255_left.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram255_left :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram255_left

private def box36653_2_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram255_left 0 0 5 8 (-143861397634744) false).map Grid.toRows)
private def box36653_2_gram256_left : Option (Grid 11) := box36653_2_gram256_leftRows.map Grid.ofRows
private theorem box36653_2_gram256_left_eq : splitChild? row36653Orientation.signs box36653_2_gram255_left 0 0 5 8 (-143861397634744) false = box36653_2_gram256_left := by decide +kernel

private def box36653_2_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram255_left 0 0 5 8 (-143861397634744) true).map Grid.toRows)
private def box36653_2_gram256_right : Option (Grid 11) := box36653_2_gram256_rightRows.map Grid.ofRows
private theorem box36653_2_gram256_right_eq : splitChild? row36653Orientation.signs box36653_2_gram255_left 0 0 5 8 (-143861397634744) true = box36653_2_gram256_right := by decide +kernel

private def box36653_2_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram256_left.bind (run row36653Orientation.signs 8 0x5460652054104086506260526430652065a8a64360524380652040856052405165805480))).map Grid.toRows)
private def box36653_2_gram257_run0 : Option (Grid 11) := box36653_2_gram257_run0Rows.map Grid.ofRows
private theorem box36653_2_gram257_run0_eq : (box36653_2_gram256_left.bind (run row36653Orientation.signs 8 0x5460652054104086506260526430652065a8a64360524380652040856052405165805480)) = box36653_2_gram257_run0 := by decide +kernel

private def box36653_2_gram257_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram257_run0.bind (run row36653Orientation.signs 8 0x5460652054104086506260526430652065a8a643))).map Grid.toRows)
private def box36653_2_gram257_run8 : Option (Grid 11) := box36653_2_gram257_run8Rows.map Grid.ofRows
private theorem box36653_2_gram257_run8_eq : (box36653_2_gram257_run0.bind (run row36653Orientation.signs 8 0x5460652054104086506260526430652065a8a643)) = box36653_2_gram257_run8 := by decide +kernel

private def box36653_2_gram257_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram257_run8.bind (run row36653Orientation.signs 2 0x54606520))).map Grid.toRows)
private def box36653_2_gram257_run16 : Option (Grid 11) := box36653_2_gram257_run16Rows.map Grid.ofRows
private theorem box36653_2_gram257_run16_eq : (box36653_2_gram257_run8.bind (run row36653Orientation.signs 2 0x54606520)) = box36653_2_gram257_run16 := by decide +kernel

private theorem box36653_2_gram257_run : box36653_2_gram256_left.bind (run row36653Orientation.signs 18 0x5460652054104086506260526430652065a8a64360524380652040856052405165805480) = box36653_2_gram257_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x5460652054104086506260526430652065a8a64360524380652040856052405165805480 box36653_2_gram257_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x5460652054104086506260526430652065a8a643 box36653_2_gram257_run8_eq (box36653_2_gram257_run16_eq))

def box36653_2_gram257 : Tree 11 := .close 18 0x5460652054104086506260526430652065a8a64360524380652040856052405165805480
private theorem box36653_2_gram257_checked : box36653_2_gram257.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram256_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram257_run (by decide +kernel)

private def box36653_2_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram256_right.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_2_gram258_run0 : Option (Grid 11) := box36653_2_gram258_run0Rows.map Grid.ofRows
private theorem box36653_2_gram258_run0_eq : (box36653_2_gram256_right.bind (run row36653Orientation.signs 1 0xa285)) = box36653_2_gram258_run0 := by decide +kernel

private theorem box36653_2_gram258_run : box36653_2_gram256_right.bind (run row36653Orientation.signs 1 0xa285) = box36653_2_gram258_run0 :=
  box36653_2_gram258_run0_eq

private def box36653_2_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram258_run0 0 0 0 5 (169684363381540) false).map Grid.toRows)
private def box36653_2_gram258_left : Option (Grid 11) := box36653_2_gram258_leftRows.map Grid.ofRows
private theorem box36653_2_gram258_left_eq : splitChild? row36653Orientation.signs box36653_2_gram258_run0 0 0 0 5 (169684363381540) false = box36653_2_gram258_left := by decide +kernel

private def box36653_2_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram258_run0 0 0 0 5 (169684363381540) true).map Grid.toRows)
private def box36653_2_gram258_right : Option (Grid 11) := box36653_2_gram258_rightRows.map Grid.ofRows
private theorem box36653_2_gram258_right_eq : splitChild? row36653Orientation.signs box36653_2_gram258_run0 0 0 0 5 (169684363381540) true = box36653_2_gram258_right := by decide +kernel

private def box36653_2_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram258_left.bind (run row36653Orientation.signs 3 0xa05240512150))).map Grid.toRows)
private def box36653_2_gram259_run0 : Option (Grid 11) := box36653_2_gram259_run0Rows.map Grid.ofRows
private theorem box36653_2_gram259_run0_eq : (box36653_2_gram258_left.bind (run row36653Orientation.signs 3 0xa05240512150)) = box36653_2_gram259_run0 := by decide +kernel

private theorem box36653_2_gram259_run : box36653_2_gram258_left.bind (run row36653Orientation.signs 3 0xa05240512150) = box36653_2_gram259_run0 :=
  box36653_2_gram259_run0_eq

private def box36653_2_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram259_run0 0 0 0 8 (118038431887946) false).map Grid.toRows)
private def box36653_2_gram259_left : Option (Grid 11) := box36653_2_gram259_leftRows.map Grid.ofRows
private theorem box36653_2_gram259_left_eq : splitChild? row36653Orientation.signs box36653_2_gram259_run0 0 0 0 8 (118038431887946) false = box36653_2_gram259_left := by decide +kernel

private def box36653_2_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram259_run0 0 0 0 8 (118038431887946) true).map Grid.toRows)
private def box36653_2_gram259_right : Option (Grid 11) := box36653_2_gram259_rightRows.map Grid.ofRows
private theorem box36653_2_gram259_right_eq : splitChild? row36653Orientation.signs box36653_2_gram259_run0 0 0 0 8 (118038431887946) true = box36653_2_gram259_right := by decide +kernel

private def box36653_2_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram259_left.bind (run row36653Orientation.signs 8 0x6052652065a8a083a64360524380652065a8a384a64360524051548043806520605240515480531065a8a6434051548043803180))).map Grid.toRows)
private def box36653_2_gram260_run0 : Option (Grid 11) := box36653_2_gram260_run0Rows.map Grid.ofRows
private theorem box36653_2_gram260_run0_eq : (box36653_2_gram259_left.bind (run row36653Orientation.signs 8 0x6052652065a8a083a64360524380652065a8a384a64360524051548043806520605240515480531065a8a6434051548043803180)) = box36653_2_gram260_run0 := by decide +kernel

private def box36653_2_gram260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram260_run0.bind (run row36653Orientation.signs 8 0x6052652065a8a083a64360524380652065a8a384a6436052405154804380652060524051))).map Grid.toRows)
private def box36653_2_gram260_run8 : Option (Grid 11) := box36653_2_gram260_run8Rows.map Grid.ofRows
private theorem box36653_2_gram260_run8_eq : (box36653_2_gram260_run0.bind (run row36653Orientation.signs 8 0x6052652065a8a083a64360524380652065a8a384a6436052405154804380652060524051)) = box36653_2_gram260_run8 := by decide +kernel

private def box36653_2_gram260_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram260_run8.bind (run row36653Orientation.signs 8 0x6052652065a8a083a64360524380652065a8a384))).map Grid.toRows)
private def box36653_2_gram260_run16 : Option (Grid 11) := box36653_2_gram260_run16Rows.map Grid.ofRows
private theorem box36653_2_gram260_run16_eq : (box36653_2_gram260_run8.bind (run row36653Orientation.signs 8 0x6052652065a8a083a64360524380652065a8a384)) = box36653_2_gram260_run16 := by decide +kernel

private def box36653_2_gram260_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram260_run16.bind (run row36653Orientation.signs 2 0x60526520))).map Grid.toRows)
private def box36653_2_gram260_run24 : Option (Grid 11) := box36653_2_gram260_run24Rows.map Grid.ofRows
private theorem box36653_2_gram260_run24_eq : (box36653_2_gram260_run16.bind (run row36653Orientation.signs 2 0x60526520)) = box36653_2_gram260_run24 := by decide +kernel

private theorem box36653_2_gram260_run : box36653_2_gram259_left.bind (run row36653Orientation.signs 26 0x6052652065a8a083a64360524380652065a8a384a64360524051548043806520605240515480531065a8a6434051548043803180) = box36653_2_gram260_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x6052652065a8a083a64360524380652065a8a384a64360524051548043806520605240515480531065a8a6434051548043803180 box36653_2_gram260_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x6052652065a8a083a64360524380652065a8a384a6436052405154804380652060524051 box36653_2_gram260_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x6052652065a8a083a64360524380652065a8a384 box36653_2_gram260_run16_eq (box36653_2_gram260_run24_eq)))

private def box36653_2_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram260_run24 0 0 5 8 (-118038431887948) false).map Grid.toRows)
private def box36653_2_gram260_left : Option (Grid 11) := box36653_2_gram260_leftRows.map Grid.ofRows
private theorem box36653_2_gram260_left_eq : splitChild? row36653Orientation.signs box36653_2_gram260_run24 0 0 5 8 (-118038431887948) false = box36653_2_gram260_left := by decide +kernel

private def box36653_2_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram260_run24 0 0 5 8 (-118038431887948) true).map Grid.toRows)
private def box36653_2_gram260_right : Option (Grid 11) := box36653_2_gram260_rightRows.map Grid.ofRows
private theorem box36653_2_gram260_right_eq : splitChild? row36653Orientation.signs box36653_2_gram260_run24 0 0 5 8 (-118038431887948) true = box36653_2_gram260_right := by decide +kernel

private def box36653_2_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram260_left.bind (run row36653Orientation.signs 6 0x408640636052643065a84085))).map Grid.toRows)
private def box36653_2_gram261_run0 : Option (Grid 11) := box36653_2_gram261_run0Rows.map Grid.ofRows
private theorem box36653_2_gram261_run0_eq : (box36653_2_gram260_left.bind (run row36653Orientation.signs 6 0x408640636052643065a84085)) = box36653_2_gram261_run0 := by decide +kernel

private theorem box36653_2_gram261_run : box36653_2_gram260_left.bind (run row36653Orientation.signs 6 0x408640636052643065a84085) = box36653_2_gram261_run0 :=
  box36653_2_gram261_run0_eq

def box36653_2_gram261 : Tree 11 := .close 6 0x408640636052643065a84085
private theorem box36653_2_gram261_checked : box36653_2_gram261.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram260_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram261_run (by decide +kernel)

private def box36653_2_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram260_right.bind (run row36653Orientation.signs 8 0x60844063605240516531643154314380316053a8a3644063614364314380316040a6a685618453608150643065206120))).map Grid.toRows)
private def box36653_2_gram262_run0 : Option (Grid 11) := box36653_2_gram262_run0Rows.map Grid.ofRows
private theorem box36653_2_gram262_run0_eq : (box36653_2_gram260_right.bind (run row36653Orientation.signs 8 0x60844063605240516531643154314380316053a8a3644063614364314380316040a6a685618453608150643065206120)) = box36653_2_gram262_run0 := by decide +kernel

private def box36653_2_gram262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram262_run0.bind (run row36653Orientation.signs 8 0x60844063605240516531643154314380316053a8a36440636143643143803160))).map Grid.toRows)
private def box36653_2_gram262_run8 : Option (Grid 11) := box36653_2_gram262_run8Rows.map Grid.ofRows
private theorem box36653_2_gram262_run8_eq : (box36653_2_gram262_run0.bind (run row36653Orientation.signs 8 0x60844063605240516531643154314380316053a8a36440636143643143803160)) = box36653_2_gram262_run8 := by decide +kernel

private def box36653_2_gram262_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram262_run8.bind (run row36653Orientation.signs 8 0x60844063605240516531643154314380))).map Grid.toRows)
private def box36653_2_gram262_run16 : Option (Grid 11) := box36653_2_gram262_run16Rows.map Grid.ofRows
private theorem box36653_2_gram262_run16_eq : (box36653_2_gram262_run8.bind (run row36653Orientation.signs 8 0x60844063605240516531643154314380)) = box36653_2_gram262_run16 := by decide +kernel

private theorem box36653_2_gram262_run : box36653_2_gram260_right.bind (run row36653Orientation.signs 24 0x60844063605240516531643154314380316053a8a3644063614364314380316040a6a685618453608150643065206120) = box36653_2_gram262_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x60844063605240516531643154314380316053a8a3644063614364314380316040a6a685618453608150643065206120 box36653_2_gram262_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x60844063605240516531643154314380316053a8a36440636143643143803160 box36653_2_gram262_run8_eq (box36653_2_gram262_run16_eq))

def box36653_2_gram262 : Tree 11 := .close 24 0x60844063605240516531643154314380316053a8a3644063614364314380316040a6a685618453608150643065206120
private theorem box36653_2_gram262_checked : box36653_2_gram262.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram260_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram262_run (by decide +kernel)

def box36653_2_gram260 : Tree 11 := .split 26 0x6052652065a8a083a64360524380652065a8a384a64360524051548043806520605240515480531065a8a6434051548043803180 5 8 (-118038431887948) box36653_2_gram261 box36653_2_gram262
private theorem box36653_2_gram260_checked : box36653_2_gram260.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram259_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram260_run box36653_2_gram260_left_eq box36653_2_gram260_right_eq box36653_2_gram261_checked box36653_2_gram262_checked

private def box36653_2_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram259_right.bind (run row36653Orientation.signs 8 0x408640636052405164306520541065a8a6436052438065a84083a6434380))).map Grid.toRows)
private def box36653_2_gram263_run0 : Option (Grid 11) := box36653_2_gram263_run0Rows.map Grid.ofRows
private theorem box36653_2_gram263_run0_eq : (box36653_2_gram259_right.bind (run row36653Orientation.signs 8 0x408640636052405164306520541065a8a6436052438065a84083a6434380)) = box36653_2_gram263_run0 := by decide +kernel

private def box36653_2_gram263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram263_run0.bind (run row36653Orientation.signs 7 0x4086406360524051643065205410))).map Grid.toRows)
private def box36653_2_gram263_run8 : Option (Grid 11) := box36653_2_gram263_run8Rows.map Grid.ofRows
private theorem box36653_2_gram263_run8_eq : (box36653_2_gram263_run0.bind (run row36653Orientation.signs 7 0x4086406360524051643065205410)) = box36653_2_gram263_run8 := by decide +kernel

private theorem box36653_2_gram263_run : box36653_2_gram259_right.bind (run row36653Orientation.signs 15 0x408640636052405164306520541065a8a6436052438065a84083a6434380) = box36653_2_gram263_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x408640636052405164306520541065a8a6436052438065a84083a6434380 box36653_2_gram263_run0_eq (box36653_2_gram263_run8_eq)

def box36653_2_gram263 : Tree 11 := .close 15 0x408640636052405164306520541065a8a6436052438065a84083a6434380
private theorem box36653_2_gram263_checked : box36653_2_gram263.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram259_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram263_run (by decide +kernel)

def box36653_2_gram259 : Tree 11 := .split 3 0xa05240512150 0 8 (118038431887946) box36653_2_gram260 box36653_2_gram263
private theorem box36653_2_gram259_checked : box36653_2_gram259.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram258_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram259_run box36653_2_gram259_left_eq box36653_2_gram259_right_eq box36653_2_gram260_checked box36653_2_gram263_checked

private def box36653_2_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram258_right.bind (run row36653Orientation.signs 1 0x4085))).map Grid.toRows)
private def box36653_2_gram264_run0 : Option (Grid 11) := box36653_2_gram264_run0Rows.map Grid.ofRows
private theorem box36653_2_gram264_run0_eq : (box36653_2_gram258_right.bind (run row36653Orientation.signs 1 0x4085)) = box36653_2_gram264_run0 := by decide +kernel

private theorem box36653_2_gram264_run : box36653_2_gram258_right.bind (run row36653Orientation.signs 1 0x4085) = box36653_2_gram264_run0 :=
  box36653_2_gram264_run0_eq

private def box36653_2_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram264_run0 0 0 0 8 (118038431887946) false).map Grid.toRows)
private def box36653_2_gram264_left : Option (Grid 11) := box36653_2_gram264_leftRows.map Grid.ofRows
private theorem box36653_2_gram264_left_eq : splitChild? row36653Orientation.signs box36653_2_gram264_run0 0 0 0 8 (118038431887946) false = box36653_2_gram264_left := by decide +kernel

private def box36653_2_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram264_run0 0 0 0 8 (118038431887946) true).map Grid.toRows)
private def box36653_2_gram264_right : Option (Grid 11) := box36653_2_gram264_rightRows.map Grid.ofRows
private theorem box36653_2_gram264_right_eq : splitChild? row36653Orientation.signs box36653_2_gram264_run0 0 0 0 8 (118038431887946) true = box36653_2_gram264_right := by decide +kernel

private def box36653_2_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram264_left.bind (run row36653Orientation.signs 8 0x408660844063605240516480438064306520541065a840a6a086a685a083a64360524380652065a8a384a6436052405154804380652065a8a643605240515480438065a8a643405154804380))).map Grid.toRows)
private def box36653_2_gram265_run0 : Option (Grid 11) := box36653_2_gram265_run0Rows.map Grid.ofRows
private theorem box36653_2_gram265_run0_eq : (box36653_2_gram264_left.bind (run row36653Orientation.signs 8 0x408660844063605240516480438064306520541065a840a6a086a685a083a64360524380652065a8a384a6436052405154804380652065a8a643605240515480438065a8a643405154804380)) = box36653_2_gram265_run0 := by decide +kernel

private def box36653_2_gram265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram265_run0.bind (run row36653Orientation.signs 8 0x408660844063605240516480438064306520541065a840a6a086a685a083a64360524380652065a8a384a6436052405154804380652065a8a6436052))).map Grid.toRows)
private def box36653_2_gram265_run8 : Option (Grid 11) := box36653_2_gram265_run8Rows.map Grid.ofRows
private theorem box36653_2_gram265_run8_eq : (box36653_2_gram265_run0.bind (run row36653Orientation.signs 8 0x408660844063605240516480438064306520541065a840a6a086a685a083a64360524380652065a8a384a6436052405154804380652065a8a6436052)) = box36653_2_gram265_run8 := by decide +kernel

private def box36653_2_gram265_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram265_run8.bind (run row36653Orientation.signs 8 0x408660844063605240516480438064306520541065a840a6a086a685a083a64360524380652065a8a384a643))).map Grid.toRows)
private def box36653_2_gram265_run16 : Option (Grid 11) := box36653_2_gram265_run16Rows.map Grid.ofRows
private theorem box36653_2_gram265_run16_eq : (box36653_2_gram265_run8.bind (run row36653Orientation.signs 8 0x408660844063605240516480438064306520541065a840a6a086a685a083a64360524380652065a8a384a643)) = box36653_2_gram265_run16 := by decide +kernel

private def box36653_2_gram265_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram265_run16.bind (run row36653Orientation.signs 8 0x408660844063605240516480438064306520541065a840a6a086a685))).map Grid.toRows)
private def box36653_2_gram265_run24 : Option (Grid 11) := box36653_2_gram265_run24Rows.map Grid.ofRows
private theorem box36653_2_gram265_run24_eq : (box36653_2_gram265_run16.bind (run row36653Orientation.signs 8 0x408660844063605240516480438064306520541065a840a6a086a685)) = box36653_2_gram265_run24 := by decide +kernel

private def box36653_2_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram265_run24.bind (run row36653Orientation.signs 6 0x408660844063605240516480))).map Grid.toRows)
private def box36653_2_gram265_run32 : Option (Grid 11) := box36653_2_gram265_run32Rows.map Grid.ofRows
private theorem box36653_2_gram265_run32_eq : (box36653_2_gram265_run24.bind (run row36653Orientation.signs 6 0x408660844063605240516480)) = box36653_2_gram265_run32 := by decide +kernel

private theorem box36653_2_gram265_run : box36653_2_gram264_left.bind (run row36653Orientation.signs 38 0x408660844063605240516480438064306520541065a840a6a086a685a083a64360524380652065a8a384a6436052405154804380652065a8a643605240515480438065a8a643405154804380) = box36653_2_gram265_run32 :=
  run_from_eq row36653Orientation.signs 8 30 0x408660844063605240516480438064306520541065a840a6a086a685a083a64360524380652065a8a384a6436052405154804380652065a8a643605240515480438065a8a643405154804380 box36653_2_gram265_run0_eq (run_from_eq row36653Orientation.signs 8 22 0x408660844063605240516480438064306520541065a840a6a086a685a083a64360524380652065a8a384a6436052405154804380652065a8a6436052 box36653_2_gram265_run8_eq (run_from_eq row36653Orientation.signs 8 14 0x408660844063605240516480438064306520541065a840a6a086a685a083a64360524380652065a8a384a643 box36653_2_gram265_run16_eq (run_from_eq row36653Orientation.signs 8 6 0x408660844063605240516480438064306520541065a840a6a086a685 box36653_2_gram265_run24_eq (box36653_2_gram265_run32_eq))))

def box36653_2_gram265 : Tree 11 := .close 38 0x408660844063605240516480438064306520541065a840a6a086a685a083a64360524380652065a8a384a6436052405154804380652065a8a643605240515480438065a8a643405154804380
private theorem box36653_2_gram265_checked : box36653_2_gram265.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram264_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram265_run (by decide +kernel)

private def box36653_2_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram264_right.bind (run row36653Orientation.signs 7 0x506265a8a6434380408540515480))).map Grid.toRows)
private def box36653_2_gram266_run0 : Option (Grid 11) := box36653_2_gram266_run0Rows.map Grid.ofRows
private theorem box36653_2_gram266_run0_eq : (box36653_2_gram264_right.bind (run row36653Orientation.signs 7 0x506265a8a6434380408540515480)) = box36653_2_gram266_run0 := by decide +kernel

private theorem box36653_2_gram266_run : box36653_2_gram264_right.bind (run row36653Orientation.signs 7 0x506265a8a6434380408540515480) = box36653_2_gram266_run0 :=
  box36653_2_gram266_run0_eq

def box36653_2_gram266 : Tree 11 := .close 7 0x506265a8a6434380408540515480
private theorem box36653_2_gram266_checked : box36653_2_gram266.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram264_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram266_run (by decide +kernel)

def box36653_2_gram264 : Tree 11 := .split 1 0x4085 0 8 (118038431887946) box36653_2_gram265 box36653_2_gram266
private theorem box36653_2_gram264_checked : box36653_2_gram264.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram258_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram264_run box36653_2_gram264_left_eq box36653_2_gram264_right_eq box36653_2_gram265_checked box36653_2_gram266_checked

def box36653_2_gram258 : Tree 11 := .split 1 0xa285 0 5 (169684363381540) box36653_2_gram259 box36653_2_gram264
private theorem box36653_2_gram258_checked : box36653_2_gram258.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram256_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram258_run box36653_2_gram258_left_eq box36653_2_gram258_right_eq box36653_2_gram259_checked box36653_2_gram264_checked

def box36653_2_gram256 : Tree 11 := .split 0 0x0 5 8 (-143861397634744) box36653_2_gram257 box36653_2_gram258
private theorem box36653_2_gram256_checked : box36653_2_gram256.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram255_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram256_run box36653_2_gram256_left_eq box36653_2_gram256_right_eq box36653_2_gram257_checked box36653_2_gram258_checked

private def box36653_2_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram255_right.bind (run row36653Orientation.signs 8 0x54315460536043603160652053a44063614350626052653154314380316053a8a35440636143438053603160541053a8a3846184406360524380643065206120406353626052405143803260652085105410408560524051658054808130))).map Grid.toRows)
private def box36653_2_gram267_run0 : Option (Grid 11) := box36653_2_gram267_run0Rows.map Grid.ofRows
private theorem box36653_2_gram267_run0_eq : (box36653_2_gram255_right.bind (run row36653Orientation.signs 8 0x54315460536043603160652053a44063614350626052653154314380316053a8a35440636143438053603160541053a8a3846184406360524380643065206120406353626052405143803260652085105410408560524051658054808130)) = box36653_2_gram267_run0 := by decide +kernel

private def box36653_2_gram267_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram267_run0.bind (run row36653Orientation.signs 8 0x54315460536043603160652053a44063614350626052653154314380316053a8a35440636143438053603160541053a8a38461844063605243806430652061204063536260524051438032606520))).map Grid.toRows)
private def box36653_2_gram267_run8 : Option (Grid 11) := box36653_2_gram267_run8Rows.map Grid.ofRows
private theorem box36653_2_gram267_run8_eq : (box36653_2_gram267_run0.bind (run row36653Orientation.signs 8 0x54315460536043603160652053a44063614350626052653154314380316053a8a35440636143438053603160541053a8a38461844063605243806430652061204063536260524051438032606520)) = box36653_2_gram267_run8 := by decide +kernel

private def box36653_2_gram267_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram267_run8.bind (run row36653Orientation.signs 8 0x54315460536043603160652053a44063614350626052653154314380316053a8a35440636143438053603160541053a8a384618440636052438064306520))).map Grid.toRows)
private def box36653_2_gram267_run16 : Option (Grid 11) := box36653_2_gram267_run16Rows.map Grid.ofRows
private theorem box36653_2_gram267_run16_eq : (box36653_2_gram267_run8.bind (run row36653Orientation.signs 8 0x54315460536043603160652053a44063614350626052653154314380316053a8a35440636143438053603160541053a8a384618440636052438064306520)) = box36653_2_gram267_run16 := by decide +kernel

private def box36653_2_gram267_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram267_run16.bind (run row36653Orientation.signs 8 0x54315460536043603160652053a44063614350626052653154314380316053a8a354406361434380536031605410))).map Grid.toRows)
private def box36653_2_gram267_run24 : Option (Grid 11) := box36653_2_gram267_run24Rows.map Grid.ofRows
private theorem box36653_2_gram267_run24_eq : (box36653_2_gram267_run16.bind (run row36653Orientation.signs 8 0x54315460536043603160652053a44063614350626052653154314380316053a8a354406361434380536031605410)) = box36653_2_gram267_run24 := by decide +kernel

private def box36653_2_gram267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram267_run24.bind (run row36653Orientation.signs 8 0x54315460536043603160652053a440636143506260526531543143803160))).map Grid.toRows)
private def box36653_2_gram267_run32 : Option (Grid 11) := box36653_2_gram267_run32Rows.map Grid.ofRows
private theorem box36653_2_gram267_run32_eq : (box36653_2_gram267_run24.bind (run row36653Orientation.signs 8 0x54315460536043603160652053a440636143506260526531543143803160)) = box36653_2_gram267_run32 := by decide +kernel

private def box36653_2_gram267_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram267_run32.bind (run row36653Orientation.signs 7 0x54315460536043603160652053a4))).map Grid.toRows)
private def box36653_2_gram267_run40 : Option (Grid 11) := box36653_2_gram267_run40Rows.map Grid.ofRows
private theorem box36653_2_gram267_run40_eq : (box36653_2_gram267_run32.bind (run row36653Orientation.signs 7 0x54315460536043603160652053a4)) = box36653_2_gram267_run40 := by decide +kernel

private theorem box36653_2_gram267_run : box36653_2_gram255_right.bind (run row36653Orientation.signs 47 0x54315460536043603160652053a44063614350626052653154314380316053a8a35440636143438053603160541053a8a3846184406360524380643065206120406353626052405143803260652085105410408560524051658054808130) = box36653_2_gram267_run40 :=
  run_from_eq row36653Orientation.signs 8 39 0x54315460536043603160652053a44063614350626052653154314380316053a8a35440636143438053603160541053a8a3846184406360524380643065206120406353626052405143803260652085105410408560524051658054808130 box36653_2_gram267_run0_eq (run_from_eq row36653Orientation.signs 8 31 0x54315460536043603160652053a44063614350626052653154314380316053a8a35440636143438053603160541053a8a38461844063605243806430652061204063536260524051438032606520 box36653_2_gram267_run8_eq (run_from_eq row36653Orientation.signs 8 23 0x54315460536043603160652053a44063614350626052653154314380316053a8a35440636143438053603160541053a8a384618440636052438064306520 box36653_2_gram267_run16_eq (run_from_eq row36653Orientation.signs 8 15 0x54315460536043603160652053a44063614350626052653154314380316053a8a354406361434380536031605410 box36653_2_gram267_run24_eq (run_from_eq row36653Orientation.signs 8 7 0x54315460536043603160652053a440636143506260526531543143803160 box36653_2_gram267_run32_eq (box36653_2_gram267_run40_eq)))))

def box36653_2_gram267 : Tree 11 := .close 47 0x54315460536043603160652053a44063614350626052653154314380316053a8a35440636143438053603160541053a8a3846184406360524380643065206120406353626052405143803260652085105410408560524051658054808130
private theorem box36653_2_gram267_checked : box36653_2_gram267.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram255_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram267_run (by decide +kernel)

def box36653_2_gram255 : Tree 11 := .split 2 0x40512150 0 8 (143861397634743) box36653_2_gram256 box36653_2_gram267
private theorem box36653_2_gram255_checked : box36653_2_gram255.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram225_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram255_run box36653_2_gram255_left_eq box36653_2_gram255_right_eq box36653_2_gram256_checked box36653_2_gram267_checked

def box36653_2_gram225 : Tree 11 := .split 0 0x0 0 5 (143861397634743) box36653_2_gram226 box36653_2_gram255
theorem box36653_2_gram225_checked : box36653_2_gram225.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram224_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram225_run box36653_2_gram225_left_eq box36653_2_gram225_right_eq box36653_2_gram226_checked box36653_2_gram255_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

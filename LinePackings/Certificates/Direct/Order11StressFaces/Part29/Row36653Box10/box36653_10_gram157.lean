module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.Bounds

/-! # Gram checks for row 36653 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_10_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram156_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_10_gram157_run0 : Option (Grid 11) := box36653_10_gram157_run0Rows.map Grid.ofRows
private theorem box36653_10_gram157_run0_eq : (box36653_10_gram156_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_10_gram157_run0 := by decide +kernel

private theorem box36653_10_gram157_run : box36653_10_gram156_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_10_gram157_run0 :=
  box36653_10_gram157_run0_eq

private def box36653_10_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram157_run0 0 0 0 8 (48642364048420) false).map Grid.toRows)
private def box36653_10_gram157_left : Option (Grid 11) := box36653_10_gram157_leftRows.map Grid.ofRows
private theorem box36653_10_gram157_left_eq : splitChild? row36653Orientation.signs box36653_10_gram157_run0 0 0 0 8 (48642364048420) false = box36653_10_gram157_left := by decide +kernel

private def box36653_10_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram157_run0 0 0 0 8 (48642364048420) true).map Grid.toRows)
private def box36653_10_gram157_right : Option (Grid 11) := box36653_10_gram157_rightRows.map Grid.ofRows
private theorem box36653_10_gram157_right_eq : splitChild? row36653Orientation.signs box36653_10_gram157_run0 0 0 0 8 (48642364048420) true = box36653_10_gram157_right := by decide +kernel

private def box36653_10_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram157_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_10_gram158_run0 : Option (Grid 11) := box36653_10_gram158_run0Rows.map Grid.ofRows
private theorem box36653_10_gram158_run0_eq : (box36653_10_gram157_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_10_gram158_run0 := by decide +kernel

private theorem box36653_10_gram158_run : box36653_10_gram157_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_10_gram158_run0 :=
  box36653_10_gram158_run0_eq

private def box36653_10_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram158_run0 0 0 5 8 (-148844954453674) false).map Grid.toRows)
private def box36653_10_gram158_left : Option (Grid 11) := box36653_10_gram158_leftRows.map Grid.ofRows
private theorem box36653_10_gram158_left_eq : splitChild? row36653Orientation.signs box36653_10_gram158_run0 0 0 5 8 (-148844954453674) false = box36653_10_gram158_left := by decide +kernel

private def box36653_10_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram158_run0 0 0 5 8 (-148844954453674) true).map Grid.toRows)
private def box36653_10_gram158_right : Option (Grid 11) := box36653_10_gram158_rightRows.map Grid.ofRows
private theorem box36653_10_gram158_right_eq : splitChild? row36653Orientation.signs box36653_10_gram158_run0 0 0 5 8 (-148844954453674) true = box36653_10_gram158_right := by decide +kernel

private def box36653_10_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram158_left.bind (run row36653Orientation.signs 8 0x4086a36064a8a680a052a685a2856052821065a881a5))).map Grid.toRows)
private def box36653_10_gram159_run0 : Option (Grid 11) := box36653_10_gram159_run0Rows.map Grid.ofRows
private theorem box36653_10_gram159_run0_eq : (box36653_10_gram158_left.bind (run row36653Orientation.signs 8 0x4086a36064a8a680a052a685a2856052821065a881a5)) = box36653_10_gram159_run0 := by decide +kernel

private def box36653_10_gram159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram159_run0.bind (run row36653Orientation.signs 3 0x4086a36064a8))).map Grid.toRows)
private def box36653_10_gram159_run8 : Option (Grid 11) := box36653_10_gram159_run8Rows.map Grid.ofRows
private theorem box36653_10_gram159_run8_eq : (box36653_10_gram159_run0.bind (run row36653Orientation.signs 3 0x4086a36064a8)) = box36653_10_gram159_run8 := by decide +kernel

private theorem box36653_10_gram159_run : box36653_10_gram158_left.bind (run row36653Orientation.signs 11 0x4086a36064a8a680a052a685a2856052821065a881a5) = box36653_10_gram159_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x4086a36064a8a680a052a685a2856052821065a881a5 box36653_10_gram159_run0_eq (box36653_10_gram159_run8_eq)

private def box36653_10_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram159_run8 0 0 0 5 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram159_left : Option (Grid 11) := box36653_10_gram159_leftRows.map Grid.ofRows
private theorem box36653_10_gram159_left_eq : splitChild? row36653Orientation.signs box36653_10_gram159_run8 0 0 0 5 (123794306852360) false = box36653_10_gram159_left := by decide +kernel

private def box36653_10_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram159_run8 0 0 0 5 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram159_right : Option (Grid 11) := box36653_10_gram159_rightRows.map Grid.ofRows
private theorem box36653_10_gram159_right_eq : splitChild? row36653Orientation.signs box36653_10_gram159_run8 0 0 0 5 (123794306852360) true = box36653_10_gram159_right := by decide +kernel

private def box36653_10_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram159_left.bind (run row36653Orientation.signs 6 0x80a5a063a680a054a0525410))).map Grid.toRows)
private def box36653_10_gram160_run0 : Option (Grid 11) := box36653_10_gram160_run0Rows.map Grid.ofRows
private theorem box36653_10_gram160_run0_eq : (box36653_10_gram159_left.bind (run row36653Orientation.signs 6 0x80a5a063a680a054a0525410)) = box36653_10_gram160_run0 := by decide +kernel

private theorem box36653_10_gram160_run : box36653_10_gram159_left.bind (run row36653Orientation.signs 6 0x80a5a063a680a054a0525410) = box36653_10_gram160_run0 :=
  box36653_10_gram160_run0_eq

def box36653_10_gram160 : Tree 11 := .close 6 0x80a5a063a680a054a0525410
private theorem box36653_10_gram160_checked : box36653_10_gram160.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram159_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram160_run (by decide +kernel)

private def box36653_10_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram159_right.bind (run row36653Orientation.signs 8 0xa064a063605265a0a680a054a063605240515410))).map Grid.toRows)
private def box36653_10_gram161_run0 : Option (Grid 11) := box36653_10_gram161_run0Rows.map Grid.ofRows
private theorem box36653_10_gram161_run0_eq : (box36653_10_gram159_right.bind (run row36653Orientation.signs 8 0xa064a063605265a0a680a054a063605240515410)) = box36653_10_gram161_run0 := by decide +kernel

private def box36653_10_gram161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram161_run0.bind (run row36653Orientation.signs 2 0xa064a063))).map Grid.toRows)
private def box36653_10_gram161_run8 : Option (Grid 11) := box36653_10_gram161_run8Rows.map Grid.ofRows
private theorem box36653_10_gram161_run8_eq : (box36653_10_gram161_run0.bind (run row36653Orientation.signs 2 0xa064a063)) = box36653_10_gram161_run8 := by decide +kernel

private theorem box36653_10_gram161_run : box36653_10_gram159_right.bind (run row36653Orientation.signs 10 0xa064a063605265a0a680a054a063605240515410) = box36653_10_gram161_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa064a063605265a0a680a054a063605240515410 box36653_10_gram161_run0_eq (box36653_10_gram161_run8_eq)

def box36653_10_gram161 : Tree 11 := .close 10 0xa064a063605265a0a680a054a063605240515410
private theorem box36653_10_gram161_checked : box36653_10_gram161.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram159_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram161_run (by decide +kernel)

def box36653_10_gram159 : Tree 11 := .split 11 0x4086a36064a8a680a052a685a2856052821065a881a5 0 5 (123794306852360) box36653_10_gram160 box36653_10_gram161
private theorem box36653_10_gram159_checked : box36653_10_gram159.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram158_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram159_run box36653_10_gram159_left_eq box36653_10_gram159_right_eq box36653_10_gram160_checked box36653_10_gram161_checked

private theorem box36653_10_gram162_run : box36653_10_gram158_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram158_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram158_right

private def box36653_10_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram158_right 0 0 5 8 (-123794306852361) false).map Grid.toRows)
private def box36653_10_gram162_left : Option (Grid 11) := box36653_10_gram162_leftRows.map Grid.ofRows
private theorem box36653_10_gram162_left_eq : splitChild? row36653Orientation.signs box36653_10_gram158_right 0 0 5 8 (-123794306852361) false = box36653_10_gram162_left := by decide +kernel

private def box36653_10_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram158_right 0 0 5 8 (-123794306852361) true).map Grid.toRows)
private def box36653_10_gram162_right : Option (Grid 11) := box36653_10_gram162_rightRows.map Grid.ofRows
private theorem box36653_10_gram162_right_eq : splitChild? row36653Orientation.signs box36653_10_gram158_right 0 0 5 8 (-123794306852361) true = box36653_10_gram162_right := by decide +kernel

private def box36653_10_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram162_left.bind (run row36653Orientation.signs 6 0xa0526052821065a8a2858150))).map Grid.toRows)
private def box36653_10_gram163_run0 : Option (Grid 11) := box36653_10_gram163_run0Rows.map Grid.ofRows
private theorem box36653_10_gram163_run0_eq : (box36653_10_gram162_left.bind (run row36653Orientation.signs 6 0xa0526052821065a8a2858150)) = box36653_10_gram163_run0 := by decide +kernel

private theorem box36653_10_gram163_run : box36653_10_gram162_left.bind (run row36653Orientation.signs 6 0xa0526052821065a8a2858150) = box36653_10_gram163_run0 :=
  box36653_10_gram163_run0_eq

private def box36653_10_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram163_run0 0 0 0 5 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram163_left : Option (Grid 11) := box36653_10_gram163_leftRows.map Grid.ofRows
private theorem box36653_10_gram163_left_eq : splitChild? row36653Orientation.signs box36653_10_gram163_run0 0 0 0 5 (123794306852360) false = box36653_10_gram163_left := by decide +kernel

private def box36653_10_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram163_run0 0 0 0 5 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram163_right : Option (Grid 11) := box36653_10_gram163_rightRows.map Grid.ofRows
private theorem box36653_10_gram163_right_eq : splitChild? row36653Orientation.signs box36653_10_gram163_run0 0 0 0 5 (123794306852360) true = box36653_10_gram163_right := by decide +kernel

private def box36653_10_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram163_left.bind (run row36653Orientation.signs 8 0x80a5a06350636053a362a68063503250653053a8a36560535360532053a8a386a685a085608565828250))).map Grid.toRows)
private def box36653_10_gram164_run0 : Option (Grid 11) := box36653_10_gram164_run0Rows.map Grid.ofRows
private theorem box36653_10_gram164_run0_eq : (box36653_10_gram163_left.bind (run row36653Orientation.signs 8 0x80a5a06350636053a362a68063503250653053a8a36560535360532053a8a386a685a085608565828250)) = box36653_10_gram164_run0 := by decide +kernel

private def box36653_10_gram164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram164_run0.bind (run row36653Orientation.signs 8 0x80a5a06350636053a362a68063503250653053a8a36560535360))).map Grid.toRows)
private def box36653_10_gram164_run8 : Option (Grid 11) := box36653_10_gram164_run8Rows.map Grid.ofRows
private theorem box36653_10_gram164_run8_eq : (box36653_10_gram164_run0.bind (run row36653Orientation.signs 8 0x80a5a06350636053a362a68063503250653053a8a36560535360)) = box36653_10_gram164_run8 := by decide +kernel

private def box36653_10_gram164_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram164_run8.bind (run row36653Orientation.signs 5 0x80a5a06350636053a362))).map Grid.toRows)
private def box36653_10_gram164_run16 : Option (Grid 11) := box36653_10_gram164_run16Rows.map Grid.ofRows
private theorem box36653_10_gram164_run16_eq : (box36653_10_gram164_run8.bind (run row36653Orientation.signs 5 0x80a5a06350636053a362)) = box36653_10_gram164_run16 := by decide +kernel

private theorem box36653_10_gram164_run : box36653_10_gram163_left.bind (run row36653Orientation.signs 21 0x80a5a06350636053a362a68063503250653053a8a36560535360532053a8a386a685a085608565828250) = box36653_10_gram164_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x80a5a06350636053a362a68063503250653053a8a36560535360532053a8a386a685a085608565828250 box36653_10_gram164_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x80a5a06350636053a362a68063503250653053a8a36560535360 box36653_10_gram164_run8_eq (box36653_10_gram164_run16_eq))

def box36653_10_gram164 : Tree 11 := .close 21 0x80a5a06350636053a362a68063503250653053a8a36560535360532053a8a386a685a085608565828250
private theorem box36653_10_gram164_checked : box36653_10_gram164.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram163_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram164_run (by decide +kernel)

private def box36653_10_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram163_right.bind (run row36653Orientation.signs 8 0xa064a654a063405164806530541053a854a64086a36564a0a680658053605310a685a08565826052405131808250))).map Grid.toRows)
private def box36653_10_gram165_run0 : Option (Grid 11) := box36653_10_gram165_run0Rows.map Grid.ofRows
private theorem box36653_10_gram165_run0_eq : (box36653_10_gram163_right.bind (run row36653Orientation.signs 8 0xa064a654a063405164806530541053a854a64086a36564a0a680658053605310a685a08565826052405131808250)) = box36653_10_gram165_run0 := by decide +kernel

private def box36653_10_gram165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram165_run0.bind (run row36653Orientation.signs 8 0xa064a654a063405164806530541053a854a64086a36564a0a68065805360))).map Grid.toRows)
private def box36653_10_gram165_run8 : Option (Grid 11) := box36653_10_gram165_run8Rows.map Grid.ofRows
private theorem box36653_10_gram165_run8_eq : (box36653_10_gram165_run0.bind (run row36653Orientation.signs 8 0xa064a654a063405164806530541053a854a64086a36564a0a68065805360)) = box36653_10_gram165_run8 := by decide +kernel

private def box36653_10_gram165_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram165_run8.bind (run row36653Orientation.signs 7 0xa064a654a0634051648065305410))).map Grid.toRows)
private def box36653_10_gram165_run16 : Option (Grid 11) := box36653_10_gram165_run16Rows.map Grid.ofRows
private theorem box36653_10_gram165_run16_eq : (box36653_10_gram165_run8.bind (run row36653Orientation.signs 7 0xa064a654a0634051648065305410)) = box36653_10_gram165_run16 := by decide +kernel

private theorem box36653_10_gram165_run : box36653_10_gram163_right.bind (run row36653Orientation.signs 23 0xa064a654a063405164806530541053a854a64086a36564a0a680658053605310a685a08565826052405131808250) = box36653_10_gram165_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0xa064a654a063405164806530541053a854a64086a36564a0a680658053605310a685a08565826052405131808250 box36653_10_gram165_run0_eq (run_from_eq row36653Orientation.signs 8 7 0xa064a654a063405164806530541053a854a64086a36564a0a68065805360 box36653_10_gram165_run8_eq (box36653_10_gram165_run16_eq))

def box36653_10_gram165 : Tree 11 := .close 23 0xa064a654a063405164806530541053a854a64086a36564a0a680658053605310a685a08565826052405131808250
private theorem box36653_10_gram165_checked : box36653_10_gram165.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram163_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram165_run (by decide +kernel)

def box36653_10_gram163 : Tree 11 := .split 6 0xa0526052821065a8a2858150 0 5 (123794306852360) box36653_10_gram164 box36653_10_gram165
private theorem box36653_10_gram163_checked : box36653_10_gram163.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram162_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram163_run box36653_10_gram163_left_eq box36653_10_gram163_right_eq box36653_10_gram164_checked box36653_10_gram165_checked

private def box36653_10_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram162_right.bind (run row36653Orientation.signs 2 0xa052a285))).map Grid.toRows)
private def box36653_10_gram166_run0 : Option (Grid 11) := box36653_10_gram166_run0Rows.map Grid.ofRows
private theorem box36653_10_gram166_run0_eq : (box36653_10_gram162_right.bind (run row36653Orientation.signs 2 0xa052a285)) = box36653_10_gram166_run0 := by decide +kernel

private theorem box36653_10_gram166_run : box36653_10_gram162_right.bind (run row36653Orientation.signs 2 0xa052a285) = box36653_10_gram166_run0 :=
  box36653_10_gram166_run0_eq

private def box36653_10_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram166_run0 0 0 0 5 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram166_left : Option (Grid 11) := box36653_10_gram166_leftRows.map Grid.ofRows
private theorem box36653_10_gram166_left_eq : splitChild? row36653Orientation.signs box36653_10_gram166_run0 0 0 0 5 (123794306852360) false = box36653_10_gram166_left := by decide +kernel

private def box36653_10_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram166_run0 0 0 0 5 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram166_right : Option (Grid 11) := box36653_10_gram166_rightRows.map Grid.ofRows
private theorem box36653_10_gram166_right_eq : splitChild? row36653Orientation.signs box36653_10_gram166_run0 0 0 0 5 (123794306852360) true = box36653_10_gram166_right := by decide +kernel

private def box36653_10_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram166_left.bind (run row36653Orientation.signs 8 0xa6416120a685a16561a460536532603264a13250531053a8a685a365a165316561846532a680a180612031205310321064a853a8a386a685a085608565823180825081502150))).map Grid.toRows)
private def box36653_10_gram167_run0 : Option (Grid 11) := box36653_10_gram167_run0Rows.map Grid.ofRows
private theorem box36653_10_gram167_run0_eq : (box36653_10_gram166_left.bind (run row36653Orientation.signs 8 0xa6416120a685a16561a460536532603264a13250531053a8a685a365a165316561846532a680a180612031205310321064a853a8a386a685a085608565823180825081502150)) = box36653_10_gram167_run0 := by decide +kernel

private def box36653_10_gram167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram167_run0.bind (run row36653Orientation.signs 8 0xa6416120a685a16561a460536532603264a13250531053a8a685a365a165316561846532a680a180612031205310321064a853a8a386))).map Grid.toRows)
private def box36653_10_gram167_run8 : Option (Grid 11) := box36653_10_gram167_run8Rows.map Grid.ofRows
private theorem box36653_10_gram167_run8_eq : (box36653_10_gram167_run0.bind (run row36653Orientation.signs 8 0xa6416120a685a16561a460536532603264a13250531053a8a685a365a165316561846532a680a180612031205310321064a853a8a386)) = box36653_10_gram167_run8 := by decide +kernel

private def box36653_10_gram167_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram167_run8.bind (run row36653Orientation.signs 8 0xa6416120a685a16561a460536532603264a13250531053a8a685a365a165316561846532a680))).map Grid.toRows)
private def box36653_10_gram167_run16 : Option (Grid 11) := box36653_10_gram167_run16Rows.map Grid.ofRows
private theorem box36653_10_gram167_run16_eq : (box36653_10_gram167_run8.bind (run row36653Orientation.signs 8 0xa6416120a685a16561a460536532603264a13250531053a8a685a365a165316561846532a680)) = box36653_10_gram167_run16 := by decide +kernel

private def box36653_10_gram167_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram167_run16.bind (run row36653Orientation.signs 8 0xa6416120a685a16561a460536532603264a132505310))).map Grid.toRows)
private def box36653_10_gram167_run24 : Option (Grid 11) := box36653_10_gram167_run24Rows.map Grid.ofRows
private theorem box36653_10_gram167_run24_eq : (box36653_10_gram167_run16.bind (run row36653Orientation.signs 8 0xa6416120a685a16561a460536532603264a132505310)) = box36653_10_gram167_run24 := by decide +kernel

private def box36653_10_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram167_run24.bind (run row36653Orientation.signs 3 0xa6416120a685))).map Grid.toRows)
private def box36653_10_gram167_run32 : Option (Grid 11) := box36653_10_gram167_run32Rows.map Grid.ofRows
private theorem box36653_10_gram167_run32_eq : (box36653_10_gram167_run24.bind (run row36653Orientation.signs 3 0xa6416120a685)) = box36653_10_gram167_run32 := by decide +kernel

private theorem box36653_10_gram167_run : box36653_10_gram166_left.bind (run row36653Orientation.signs 35 0xa6416120a685a16561a460536532603264a13250531053a8a685a365a165316561846532a680a180612031205310321064a853a8a386a685a085608565823180825081502150) = box36653_10_gram167_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0xa6416120a685a16561a460536532603264a13250531053a8a685a365a165316561846532a680a180612031205310321064a853a8a386a685a085608565823180825081502150 box36653_10_gram167_run0_eq (run_from_eq row36653Orientation.signs 8 19 0xa6416120a685a16561a460536532603264a13250531053a8a685a365a165316561846532a680a180612031205310321064a853a8a386 box36653_10_gram167_run8_eq (run_from_eq row36653Orientation.signs 8 11 0xa6416120a685a16561a460536532603264a13250531053a8a685a365a165316561846532a680 box36653_10_gram167_run16_eq (run_from_eq row36653Orientation.signs 8 3 0xa6416120a685a16561a460536532603264a132505310 box36653_10_gram167_run24_eq (box36653_10_gram167_run32_eq))))

def box36653_10_gram167 : Tree 11 := .close 35 0xa6416120a685a16561a460536532603264a13250531053a8a685a365a165316561846532a680a180612031205310321064a853a8a386a685a085608565823180825081502150
private theorem box36653_10_gram167_checked : box36653_10_gram167.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram166_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram167_run (by decide +kernel)

private def box36653_10_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram166_right.bind (run row36653Orientation.signs 8 0x5420541040a64286a685a06560a4653264a140516120321053a854a6a685a365a16531656184645360536532325053a8a3656532a680a18061205310321053a8a386a685a085608565823180825081502150))).map Grid.toRows)
private def box36653_10_gram168_run0 : Option (Grid 11) := box36653_10_gram168_run0Rows.map Grid.ofRows
private theorem box36653_10_gram168_run0_eq : (box36653_10_gram166_right.bind (run row36653Orientation.signs 8 0x5420541040a64286a685a06560a4653264a140516120321053a854a6a685a365a16531656184645360536532325053a8a3656532a680a18061205310321053a8a386a685a085608565823180825081502150)) = box36653_10_gram168_run0 := by decide +kernel

private def box36653_10_gram168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram168_run0.bind (run row36653Orientation.signs 8 0x5420541040a64286a685a06560a4653264a140516120321053a854a6a685a365a16531656184645360536532325053a8a3656532a680a18061205310321053a8a386))).map Grid.toRows)
private def box36653_10_gram168_run8 : Option (Grid 11) := box36653_10_gram168_run8Rows.map Grid.ofRows
private theorem box36653_10_gram168_run8_eq : (box36653_10_gram168_run0.bind (run row36653Orientation.signs 8 0x5420541040a64286a685a06560a4653264a140516120321053a854a6a685a365a16531656184645360536532325053a8a3656532a680a18061205310321053a8a386)) = box36653_10_gram168_run8 := by decide +kernel

private def box36653_10_gram168_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram168_run8.bind (run row36653Orientation.signs 8 0x5420541040a64286a685a06560a4653264a140516120321053a854a6a685a365a16531656184645360536532325053a8a365))).map Grid.toRows)
private def box36653_10_gram168_run16 : Option (Grid 11) := box36653_10_gram168_run16Rows.map Grid.ofRows
private theorem box36653_10_gram168_run16_eq : (box36653_10_gram168_run8.bind (run row36653Orientation.signs 8 0x5420541040a64286a685a06560a4653264a140516120321053a854a6a685a365a16531656184645360536532325053a8a365)) = box36653_10_gram168_run16 := by decide +kernel

private def box36653_10_gram168_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram168_run16.bind (run row36653Orientation.signs 8 0x5420541040a64286a685a06560a4653264a140516120321053a854a6a685a365a165))).map Grid.toRows)
private def box36653_10_gram168_run24 : Option (Grid 11) := box36653_10_gram168_run24Rows.map Grid.ofRows
private theorem box36653_10_gram168_run24_eq : (box36653_10_gram168_run16.bind (run row36653Orientation.signs 8 0x5420541040a64286a685a06560a4653264a140516120321053a854a6a685a365a165)) = box36653_10_gram168_run24 := by decide +kernel

private def box36653_10_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram168_run24.bind (run row36653Orientation.signs 8 0x5420541040a64286a685a06560a4653264a1))).map Grid.toRows)
private def box36653_10_gram168_run32 : Option (Grid 11) := box36653_10_gram168_run32Rows.map Grid.ofRows
private theorem box36653_10_gram168_run32_eq : (box36653_10_gram168_run24.bind (run row36653Orientation.signs 8 0x5420541040a64286a685a06560a4653264a1)) = box36653_10_gram168_run32 := by decide +kernel

private def box36653_10_gram168_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram168_run32.bind (run row36653Orientation.signs 1 0x5420))).map Grid.toRows)
private def box36653_10_gram168_run40 : Option (Grid 11) := box36653_10_gram168_run40Rows.map Grid.ofRows
private theorem box36653_10_gram168_run40_eq : (box36653_10_gram168_run32.bind (run row36653Orientation.signs 1 0x5420)) = box36653_10_gram168_run40 := by decide +kernel

private theorem box36653_10_gram168_run : box36653_10_gram166_right.bind (run row36653Orientation.signs 41 0x5420541040a64286a685a06560a4653264a140516120321053a854a6a685a365a16531656184645360536532325053a8a3656532a680a18061205310321053a8a386a685a085608565823180825081502150) = box36653_10_gram168_run40 :=
  run_from_eq row36653Orientation.signs 8 33 0x5420541040a64286a685a06560a4653264a140516120321053a854a6a685a365a16531656184645360536532325053a8a3656532a680a18061205310321053a8a386a685a085608565823180825081502150 box36653_10_gram168_run0_eq (run_from_eq row36653Orientation.signs 8 25 0x5420541040a64286a685a06560a4653264a140516120321053a854a6a685a365a16531656184645360536532325053a8a3656532a680a18061205310321053a8a386 box36653_10_gram168_run8_eq (run_from_eq row36653Orientation.signs 8 17 0x5420541040a64286a685a06560a4653264a140516120321053a854a6a685a365a16531656184645360536532325053a8a365 box36653_10_gram168_run16_eq (run_from_eq row36653Orientation.signs 8 9 0x5420541040a64286a685a06560a4653264a140516120321053a854a6a685a365a165 box36653_10_gram168_run24_eq (run_from_eq row36653Orientation.signs 8 1 0x5420541040a64286a685a06560a4653264a1 box36653_10_gram168_run32_eq (box36653_10_gram168_run40_eq)))))

def box36653_10_gram168 : Tree 11 := .close 41 0x5420541040a64286a685a06560a4653264a140516120321053a854a6a685a365a16531656184645360536532325053a8a3656532a680a18061205310321053a8a386a685a085608565823180825081502150
private theorem box36653_10_gram168_checked : box36653_10_gram168.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram166_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram168_run (by decide +kernel)

def box36653_10_gram166 : Tree 11 := .split 2 0xa052a285 0 5 (123794306852360) box36653_10_gram167 box36653_10_gram168
private theorem box36653_10_gram166_checked : box36653_10_gram166.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram162_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram166_run box36653_10_gram166_left_eq box36653_10_gram166_right_eq box36653_10_gram167_checked box36653_10_gram168_checked

def box36653_10_gram162 : Tree 11 := .split 0 0x0 5 8 (-123794306852361) box36653_10_gram163 box36653_10_gram166
private theorem box36653_10_gram162_checked : box36653_10_gram162.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram158_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram162_run box36653_10_gram162_left_eq box36653_10_gram162_right_eq box36653_10_gram163_checked box36653_10_gram166_checked

def box36653_10_gram158 : Tree 11 := .split 1 0xa083 5 8 (-148844954453674) box36653_10_gram159 box36653_10_gram162
private theorem box36653_10_gram158_checked : box36653_10_gram158.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram157_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram158_run box36653_10_gram158_left_eq box36653_10_gram158_right_eq box36653_10_gram159_checked box36653_10_gram162_checked

private theorem box36653_10_gram169_run : box36653_10_gram157_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram157_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram157_right

private def box36653_10_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram157_right 0 0 5 8 (-148844954453674) false).map Grid.toRows)
private def box36653_10_gram169_left : Option (Grid 11) := box36653_10_gram169_leftRows.map Grid.ofRows
private theorem box36653_10_gram169_left_eq : splitChild? row36653Orientation.signs box36653_10_gram157_right 0 0 5 8 (-148844954453674) false = box36653_10_gram169_left := by decide +kernel

private def box36653_10_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram157_right 0 0 5 8 (-148844954453674) true).map Grid.toRows)
private def box36653_10_gram169_right : Option (Grid 11) := box36653_10_gram169_rightRows.map Grid.ofRows
private theorem box36653_10_gram169_right_eq : splitChild? row36653Orientation.signs box36653_10_gram157_right 0 0 5 8 (-148844954453674) true = box36653_10_gram169_right := by decide +kernel

private def box36653_10_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram169_left.bind (run row36653Orientation.signs 5 0xa685605265a854a881a5))).map Grid.toRows)
private def box36653_10_gram170_run0 : Option (Grid 11) := box36653_10_gram170_run0Rows.map Grid.ofRows
private theorem box36653_10_gram170_run0_eq : (box36653_10_gram169_left.bind (run row36653Orientation.signs 5 0xa685605265a854a881a5)) = box36653_10_gram170_run0 := by decide +kernel

private theorem box36653_10_gram170_run : box36653_10_gram169_left.bind (run row36653Orientation.signs 5 0xa685605265a854a881a5) = box36653_10_gram170_run0 :=
  box36653_10_gram170_run0_eq

private def box36653_10_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram170_run0 0 0 0 8 (73693011649733) false).map Grid.toRows)
private def box36653_10_gram170_left : Option (Grid 11) := box36653_10_gram170_leftRows.map Grid.ofRows
private theorem box36653_10_gram170_left_eq : splitChild? row36653Orientation.signs box36653_10_gram170_run0 0 0 0 8 (73693011649733) false = box36653_10_gram170_left := by decide +kernel

private def box36653_10_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram170_run0 0 0 0 8 (73693011649733) true).map Grid.toRows)
private def box36653_10_gram170_right : Option (Grid 11) := box36653_10_gram170_rightRows.map Grid.ofRows
private theorem box36653_10_gram170_right_eq : splitChild? row36653Orientation.signs box36653_10_gram170_run0 0 0 0 8 (73693011649733) true = box36653_10_gram170_right := by decide +kernel

private def box36653_10_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram170_left.bind (run row36653Orientation.signs 4 0xa052a285a0838210))).map Grid.toRows)
private def box36653_10_gram171_run0 : Option (Grid 11) := box36653_10_gram171_run0Rows.map Grid.ofRows
private theorem box36653_10_gram171_run0_eq : (box36653_10_gram170_left.bind (run row36653Orientation.signs 4 0xa052a285a0838210)) = box36653_10_gram171_run0 := by decide +kernel

private theorem box36653_10_gram171_run : box36653_10_gram170_left.bind (run row36653Orientation.signs 4 0xa052a285a0838210) = box36653_10_gram171_run0 :=
  box36653_10_gram171_run0_eq

private def box36653_10_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram171_run0 0 0 0 5 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram171_left : Option (Grid 11) := box36653_10_gram171_leftRows.map Grid.ofRows
private theorem box36653_10_gram171_left_eq : splitChild? row36653Orientation.signs box36653_10_gram171_run0 0 0 0 5 (123794306852360) false = box36653_10_gram171_left := by decide +kernel

private def box36653_10_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram171_run0 0 0 0 5 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram171_right : Option (Grid 11) := box36653_10_gram171_rightRows.map Grid.ofRows
private theorem box36653_10_gram171_right_eq : splitChild? row36653Orientation.signs box36653_10_gram171_run0 0 0 0 5 (123794306852360) true = box36653_10_gram171_right := by decide +kernel

private def box36653_10_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram171_left.bind (run row36653Orientation.signs 8 0x50a880a5a054a083a3605410408664a0a680a0524051))).map Grid.toRows)
private def box36653_10_gram172_run0 : Option (Grid 11) := box36653_10_gram172_run0Rows.map Grid.ofRows
private theorem box36653_10_gram172_run0_eq : (box36653_10_gram171_left.bind (run row36653Orientation.signs 8 0x50a880a5a054a083a3605410408664a0a680a0524051)) = box36653_10_gram172_run0 := by decide +kernel

private def box36653_10_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram172_run0.bind (run row36653Orientation.signs 3 0x50a880a5a054))).map Grid.toRows)
private def box36653_10_gram172_run8 : Option (Grid 11) := box36653_10_gram172_run8Rows.map Grid.ofRows
private theorem box36653_10_gram172_run8_eq : (box36653_10_gram172_run0.bind (run row36653Orientation.signs 3 0x50a880a5a054)) = box36653_10_gram172_run8 := by decide +kernel

private theorem box36653_10_gram172_run : box36653_10_gram171_left.bind (run row36653Orientation.signs 11 0x50a880a5a054a083a3605410408664a0a680a0524051) = box36653_10_gram172_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x50a880a5a054a083a3605410408664a0a680a0524051 box36653_10_gram172_run0_eq (box36653_10_gram172_run8_eq)

def box36653_10_gram172 : Tree 11 := .close 11 0x50a880a5a054a083a3605410408664a0a680a0524051
private theorem box36653_10_gram172_checked : box36653_10_gram172.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram171_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram172_run (by decide +kernel)

private def box36653_10_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram171_right.bind (run row36653Orientation.signs 8 0x6120619491846084986464808140408664a0a680605240512150))).map Grid.toRows)
private def box36653_10_gram173_run0 : Option (Grid 11) := box36653_10_gram173_run0Rows.map Grid.ofRows
private theorem box36653_10_gram173_run0_eq : (box36653_10_gram171_right.bind (run row36653Orientation.signs 8 0x6120619491846084986464808140408664a0a680605240512150)) = box36653_10_gram173_run0 := by decide +kernel

private def box36653_10_gram173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram173_run0.bind (run row36653Orientation.signs 5 0x61206194918460849864))).map Grid.toRows)
private def box36653_10_gram173_run8 : Option (Grid 11) := box36653_10_gram173_run8Rows.map Grid.ofRows
private theorem box36653_10_gram173_run8_eq : (box36653_10_gram173_run0.bind (run row36653Orientation.signs 5 0x61206194918460849864)) = box36653_10_gram173_run8 := by decide +kernel

private theorem box36653_10_gram173_run : box36653_10_gram171_right.bind (run row36653Orientation.signs 13 0x6120619491846084986464808140408664a0a680605240512150) = box36653_10_gram173_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x6120619491846084986464808140408664a0a680605240512150 box36653_10_gram173_run0_eq (box36653_10_gram173_run8_eq)

def box36653_10_gram173 : Tree 11 := .close 13 0x6120619491846084986464808140408664a0a680605240512150
private theorem box36653_10_gram173_checked : box36653_10_gram173.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram171_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram173_run (by decide +kernel)

def box36653_10_gram171 : Tree 11 := .split 4 0xa052a285a0838210 0 5 (123794306852360) box36653_10_gram172 box36653_10_gram173
private theorem box36653_10_gram171_checked : box36653_10_gram171.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram170_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram171_run box36653_10_gram171_left_eq box36653_10_gram171_right_eq box36653_10_gram172_checked box36653_10_gram173_checked

private def box36653_10_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram170_right.bind (run row36653Orientation.signs 4 0xa052a285a0838210))).map Grid.toRows)
private def box36653_10_gram174_run0 : Option (Grid 11) := box36653_10_gram174_run0Rows.map Grid.ofRows
private theorem box36653_10_gram174_run0_eq : (box36653_10_gram170_right.bind (run row36653Orientation.signs 4 0xa052a285a0838210)) = box36653_10_gram174_run0 := by decide +kernel

private theorem box36653_10_gram174_run : box36653_10_gram170_right.bind (run row36653Orientation.signs 4 0xa052a285a0838210) = box36653_10_gram174_run0 :=
  box36653_10_gram174_run0_eq

private def box36653_10_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram174_run0 0 0 0 5 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram174_left : Option (Grid 11) := box36653_10_gram174_leftRows.map Grid.ofRows
private theorem box36653_10_gram174_left_eq : splitChild? row36653Orientation.signs box36653_10_gram174_run0 0 0 0 5 (123794306852360) false = box36653_10_gram174_left := by decide +kernel

private def box36653_10_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram174_run0 0 0 0 5 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram174_right : Option (Grid 11) := box36653_10_gram174_rightRows.map Grid.ofRows
private theorem box36653_10_gram174_right_eq : splitChild? row36653Orientation.signs box36653_10_gram174_run0 0 0 0 5 (123794306852360) true = box36653_10_gram174_right := by decide +kernel

private def box36653_10_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram174_left.bind (run row36653Orientation.signs 8 0xa45040a5a083a360a680a054a052a28582102150))).map Grid.toRows)
private def box36653_10_gram175_run0 : Option (Grid 11) := box36653_10_gram175_run0Rows.map Grid.ofRows
private theorem box36653_10_gram175_run0_eq : (box36653_10_gram174_left.bind (run row36653Orientation.signs 8 0xa45040a5a083a360a680a054a052a28582102150)) = box36653_10_gram175_run0 := by decide +kernel

private def box36653_10_gram175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram175_run0.bind (run row36653Orientation.signs 2 0xa45040a5))).map Grid.toRows)
private def box36653_10_gram175_run8 : Option (Grid 11) := box36653_10_gram175_run8Rows.map Grid.ofRows
private theorem box36653_10_gram175_run8_eq : (box36653_10_gram175_run0.bind (run row36653Orientation.signs 2 0xa45040a5)) = box36653_10_gram175_run8 := by decide +kernel

private theorem box36653_10_gram175_run : box36653_10_gram174_left.bind (run row36653Orientation.signs 10 0xa45040a5a083a360a680a054a052a28582102150) = box36653_10_gram175_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa45040a5a083a360a680a054a052a28582102150 box36653_10_gram175_run0_eq (box36653_10_gram175_run8_eq)

def box36653_10_gram175 : Tree 11 := .close 10 0xa45040a5a083a360a680a054a052a28582102150
private theorem box36653_10_gram175_checked : box36653_10_gram175.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram174_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram175_run (by decide +kernel)

private def box36653_10_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram174_right.bind (run row36653Orientation.signs 8 0x654065205410408660a4a083605265a064a0a680a360a054a083a052a360a685a28565208210605240512150))).map Grid.toRows)
private def box36653_10_gram176_run0 : Option (Grid 11) := box36653_10_gram176_run0Rows.map Grid.ofRows
private theorem box36653_10_gram176_run0_eq : (box36653_10_gram174_right.bind (run row36653Orientation.signs 8 0x654065205410408660a4a083605265a064a0a680a360a054a083a052a360a685a28565208210605240512150)) = box36653_10_gram176_run0 := by decide +kernel

private def box36653_10_gram176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram176_run0.bind (run row36653Orientation.signs 8 0x654065205410408660a4a083605265a064a0a680a360a054a083a052))).map Grid.toRows)
private def box36653_10_gram176_run8 : Option (Grid 11) := box36653_10_gram176_run8Rows.map Grid.ofRows
private theorem box36653_10_gram176_run8_eq : (box36653_10_gram176_run0.bind (run row36653Orientation.signs 8 0x654065205410408660a4a083605265a064a0a680a360a054a083a052)) = box36653_10_gram176_run8 := by decide +kernel

private def box36653_10_gram176_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram176_run8.bind (run row36653Orientation.signs 6 0x654065205410408660a4a083))).map Grid.toRows)
private def box36653_10_gram176_run16 : Option (Grid 11) := box36653_10_gram176_run16Rows.map Grid.ofRows
private theorem box36653_10_gram176_run16_eq : (box36653_10_gram176_run8.bind (run row36653Orientation.signs 6 0x654065205410408660a4a083)) = box36653_10_gram176_run16 := by decide +kernel

private theorem box36653_10_gram176_run : box36653_10_gram174_right.bind (run row36653Orientation.signs 22 0x654065205410408660a4a083605265a064a0a680a360a054a083a052a360a685a28565208210605240512150) = box36653_10_gram176_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x654065205410408660a4a083605265a064a0a680a360a054a083a052a360a685a28565208210605240512150 box36653_10_gram176_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x654065205410408660a4a083605265a064a0a680a360a054a083a052 box36653_10_gram176_run8_eq (box36653_10_gram176_run16_eq))

def box36653_10_gram176 : Tree 11 := .close 22 0x654065205410408660a4a083605265a064a0a680a360a054a083a052a360a685a28565208210605240512150
private theorem box36653_10_gram176_checked : box36653_10_gram176.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram174_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram176_run (by decide +kernel)

def box36653_10_gram174 : Tree 11 := .split 4 0xa052a285a0838210 0 5 (123794306852360) box36653_10_gram175 box36653_10_gram176
private theorem box36653_10_gram174_checked : box36653_10_gram174.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram170_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram174_run box36653_10_gram174_left_eq box36653_10_gram174_right_eq box36653_10_gram175_checked box36653_10_gram176_checked

def box36653_10_gram170 : Tree 11 := .split 5 0xa685605265a854a881a5 0 8 (73693011649733) box36653_10_gram171 box36653_10_gram174
private theorem box36653_10_gram170_checked : box36653_10_gram170.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram169_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram170_run box36653_10_gram170_left_eq box36653_10_gram170_right_eq box36653_10_gram171_checked box36653_10_gram174_checked

private theorem box36653_10_gram177_run : box36653_10_gram169_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram169_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram169_right

private def box36653_10_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram169_right 0 0 0 8 (73693011649733) false).map Grid.toRows)
private def box36653_10_gram177_left : Option (Grid 11) := box36653_10_gram177_leftRows.map Grid.ofRows
private theorem box36653_10_gram177_left_eq : splitChild? row36653Orientation.signs box36653_10_gram169_right 0 0 0 8 (73693011649733) false = box36653_10_gram177_left := by decide +kernel

private def box36653_10_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram169_right 0 0 0 8 (73693011649733) true).map Grid.toRows)
private def box36653_10_gram177_right : Option (Grid 11) := box36653_10_gram177_rightRows.map Grid.ofRows
private theorem box36653_10_gram177_right_eq : splitChild? row36653Orientation.signs box36653_10_gram169_right 0 0 0 8 (73693011649733) true = box36653_10_gram177_right := by decide +kernel

private def box36653_10_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram177_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_10_gram178_run0 : Option (Grid 11) := box36653_10_gram178_run0Rows.map Grid.ofRows
private theorem box36653_10_gram178_run0_eq : (box36653_10_gram177_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_10_gram178_run0 := by decide +kernel

private theorem box36653_10_gram178_run : box36653_10_gram177_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_10_gram178_run0 :=
  box36653_10_gram178_run0_eq

private def box36653_10_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram178_run0 0 0 5 8 (-123794306852361) false).map Grid.toRows)
private def box36653_10_gram178_left : Option (Grid 11) := box36653_10_gram178_leftRows.map Grid.ofRows
private theorem box36653_10_gram178_left_eq : splitChild? row36653Orientation.signs box36653_10_gram178_run0 0 0 5 8 (-123794306852361) false = box36653_10_gram178_left := by decide +kernel

private def box36653_10_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram178_run0 0 0 5 8 (-123794306852361) true).map Grid.toRows)
private def box36653_10_gram178_right : Option (Grid 11) := box36653_10_gram178_rightRows.map Grid.ofRows
private theorem box36653_10_gram178_right_eq : splitChild? row36653Orientation.signs box36653_10_gram178_run0 0 0 5 8 (-123794306852361) true = box36653_10_gram178_right := by decide +kernel

private def box36653_10_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram178_left.bind (run row36653Orientation.signs 4 0xa05265a8a685a285))).map Grid.toRows)
private def box36653_10_gram179_run0 : Option (Grid 11) := box36653_10_gram179_run0Rows.map Grid.ofRows
private theorem box36653_10_gram179_run0_eq : (box36653_10_gram178_left.bind (run row36653Orientation.signs 4 0xa05265a8a685a285)) = box36653_10_gram179_run0 := by decide +kernel

private theorem box36653_10_gram179_run : box36653_10_gram178_left.bind (run row36653Orientation.signs 4 0xa05265a8a685a285) = box36653_10_gram179_run0 :=
  box36653_10_gram179_run0_eq

private def box36653_10_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram179_run0 0 0 0 5 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram179_left : Option (Grid 11) := box36653_10_gram179_leftRows.map Grid.ofRows
private theorem box36653_10_gram179_left_eq : splitChild? row36653Orientation.signs box36653_10_gram179_run0 0 0 0 5 (123794306852360) false = box36653_10_gram179_left := by decide +kernel

private def box36653_10_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram179_run0 0 0 0 5 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram179_right : Option (Grid 11) := box36653_10_gram179_rightRows.map Grid.ofRows
private theorem box36653_10_gram179_right_eq : splitChild? row36653Orientation.signs box36653_10_gram179_run0 0 0 0 5 (123794306852360) true = box36653_10_gram179_right := by decide +kernel

private def box36653_10_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram179_left.bind (run row36653Orientation.signs 5 0x80a5a083a380a085a052))).map Grid.toRows)
private def box36653_10_gram180_run0 : Option (Grid 11) := box36653_10_gram180_run0Rows.map Grid.ofRows
private theorem box36653_10_gram180_run0_eq : (box36653_10_gram179_left.bind (run row36653Orientation.signs 5 0x80a5a083a380a085a052)) = box36653_10_gram180_run0 := by decide +kernel

private theorem box36653_10_gram180_run : box36653_10_gram179_left.bind (run row36653Orientation.signs 5 0x80a5a083a380a085a052) = box36653_10_gram180_run0 :=
  box36653_10_gram180_run0_eq

def box36653_10_gram180 : Tree 11 := .close 5 0x80a5a083a380a085a052
private theorem box36653_10_gram180_checked : box36653_10_gram180.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram179_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram180_run (by decide +kernel)

private def box36653_10_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram179_right.bind (run row36653Orientation.signs 4 0x64a0612060524051))).map Grid.toRows)
private def box36653_10_gram181_run0 : Option (Grid 11) := box36653_10_gram181_run0Rows.map Grid.ofRows
private theorem box36653_10_gram181_run0_eq : (box36653_10_gram179_right.bind (run row36653Orientation.signs 4 0x64a0612060524051)) = box36653_10_gram181_run0 := by decide +kernel

private theorem box36653_10_gram181_run : box36653_10_gram179_right.bind (run row36653Orientation.signs 4 0x64a0612060524051) = box36653_10_gram181_run0 :=
  box36653_10_gram181_run0_eq

private def box36653_10_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram181_run0 0 0 0 5 (136319630653016) false).map Grid.toRows)
private def box36653_10_gram181_left : Option (Grid 11) := box36653_10_gram181_leftRows.map Grid.ofRows
private theorem box36653_10_gram181_left_eq : splitChild? row36653Orientation.signs box36653_10_gram181_run0 0 0 0 5 (136319630653016) false = box36653_10_gram181_left := by decide +kernel

private def box36653_10_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram181_run0 0 0 0 5 (136319630653016) true).map Grid.toRows)
private def box36653_10_gram181_right : Option (Grid 11) := box36653_10_gram181_rightRows.map Grid.ofRows
private theorem box36653_10_gram181_right_eq : splitChild? row36653Orientation.signs box36653_10_gram181_run0 0 0 0 5 (136319630653016) true = box36653_10_gram181_right := by decide +kernel

private def box36653_10_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram181_left.bind (run row36653Orientation.signs 8 0xa083a361a680a180a0856184a05231808150))).map Grid.toRows)
private def box36653_10_gram182_run0 : Option (Grid 11) := box36653_10_gram182_run0Rows.map Grid.ofRows
private theorem box36653_10_gram182_run0_eq : (box36653_10_gram181_left.bind (run row36653Orientation.signs 8 0xa083a361a680a180a0856184a05231808150)) = box36653_10_gram182_run0 := by decide +kernel

private def box36653_10_gram182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram182_run0.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_10_gram182_run8 : Option (Grid 11) := box36653_10_gram182_run8Rows.map Grid.ofRows
private theorem box36653_10_gram182_run8_eq : (box36653_10_gram182_run0.bind (run row36653Orientation.signs 1 0xa083)) = box36653_10_gram182_run8 := by decide +kernel

private theorem box36653_10_gram182_run : box36653_10_gram181_left.bind (run row36653Orientation.signs 9 0xa083a361a680a180a0856184a05231808150) = box36653_10_gram182_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa083a361a680a180a0856184a05231808150 box36653_10_gram182_run0_eq (box36653_10_gram182_run8_eq)

def box36653_10_gram182 : Tree 11 := .close 9 0xa083a361a680a180a0856184a05231808150
private theorem box36653_10_gram182_checked : box36653_10_gram182.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram181_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram182_run (by decide +kernel)

private def box36653_10_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram181_right.bind (run row36653Orientation.signs 8 0x80328261326161806184613264a061203210a6856582605240513180825081502150))).map Grid.toRows)
private def box36653_10_gram183_run0 : Option (Grid 11) := box36653_10_gram183_run0Rows.map Grid.ofRows
private theorem box36653_10_gram183_run0_eq : (box36653_10_gram181_right.bind (run row36653Orientation.signs 8 0x80328261326161806184613264a061203210a6856582605240513180825081502150)) = box36653_10_gram183_run0 := by decide +kernel

private def box36653_10_gram183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram183_run0.bind (run row36653Orientation.signs 8 0x80328261326161806184613264a061203210))).map Grid.toRows)
private def box36653_10_gram183_run8 : Option (Grid 11) := box36653_10_gram183_run8Rows.map Grid.ofRows
private theorem box36653_10_gram183_run8_eq : (box36653_10_gram183_run0.bind (run row36653Orientation.signs 8 0x80328261326161806184613264a061203210)) = box36653_10_gram183_run8 := by decide +kernel

private def box36653_10_gram183_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram183_run8.bind (run row36653Orientation.signs 1 0x8032))).map Grid.toRows)
private def box36653_10_gram183_run16 : Option (Grid 11) := box36653_10_gram183_run16Rows.map Grid.ofRows
private theorem box36653_10_gram183_run16_eq : (box36653_10_gram183_run8.bind (run row36653Orientation.signs 1 0x8032)) = box36653_10_gram183_run16 := by decide +kernel

private theorem box36653_10_gram183_run : box36653_10_gram181_right.bind (run row36653Orientation.signs 17 0x80328261326161806184613264a061203210a6856582605240513180825081502150) = box36653_10_gram183_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x80328261326161806184613264a061203210a6856582605240513180825081502150 box36653_10_gram183_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x80328261326161806184613264a061203210 box36653_10_gram183_run8_eq (box36653_10_gram183_run16_eq))

def box36653_10_gram183 : Tree 11 := .close 17 0x80328261326161806184613264a061203210a6856582605240513180825081502150
private theorem box36653_10_gram183_checked : box36653_10_gram183.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram181_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram183_run (by decide +kernel)

def box36653_10_gram181 : Tree 11 := .split 4 0x64a0612060524051 0 5 (136319630653016) box36653_10_gram182 box36653_10_gram183
private theorem box36653_10_gram181_checked : box36653_10_gram181.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram179_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram181_run box36653_10_gram181_left_eq box36653_10_gram181_right_eq box36653_10_gram182_checked box36653_10_gram183_checked

def box36653_10_gram179 : Tree 11 := .split 4 0xa05265a8a685a285 0 5 (123794306852360) box36653_10_gram180 box36653_10_gram181
private theorem box36653_10_gram179_checked : box36653_10_gram179.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram178_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram179_run box36653_10_gram179_left_eq box36653_10_gram179_right_eq box36653_10_gram180_checked box36653_10_gram181_checked

private def box36653_10_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram178_right.bind (run row36653Orientation.signs 2 0xa2858250))).map Grid.toRows)
private def box36653_10_gram184_run0 : Option (Grid 11) := box36653_10_gram184_run0Rows.map Grid.ofRows
private theorem box36653_10_gram184_run0_eq : (box36653_10_gram178_right.bind (run row36653Orientation.signs 2 0xa2858250)) = box36653_10_gram184_run0 := by decide +kernel

private theorem box36653_10_gram184_run : box36653_10_gram178_right.bind (run row36653Orientation.signs 2 0xa2858250) = box36653_10_gram184_run0 :=
  box36653_10_gram184_run0_eq

private def box36653_10_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram184_run0 0 0 0 5 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram184_left : Option (Grid 11) := box36653_10_gram184_leftRows.map Grid.ofRows
private theorem box36653_10_gram184_left_eq : splitChild? row36653Orientation.signs box36653_10_gram184_run0 0 0 0 5 (123794306852360) false = box36653_10_gram184_left := by decide +kernel

private def box36653_10_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram184_run0 0 0 0 5 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram184_right : Option (Grid 11) := box36653_10_gram184_rightRows.map Grid.ofRows
private theorem box36653_10_gram184_right_eq : splitChild? row36653Orientation.signs box36653_10_gram184_run0 0 0 0 5 (123794306852360) true = box36653_10_gram184_right := by decide +kernel

private def box36653_10_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram184_left.bind (run row36653Orientation.signs 5 0x80a5a083a380a085a052))).map Grid.toRows)
private def box36653_10_gram185_run0 : Option (Grid 11) := box36653_10_gram185_run0Rows.map Grid.ofRows
private theorem box36653_10_gram185_run0_eq : (box36653_10_gram184_left.bind (run row36653Orientation.signs 5 0x80a5a083a380a085a052)) = box36653_10_gram185_run0 := by decide +kernel

private theorem box36653_10_gram185_run : box36653_10_gram184_left.bind (run row36653Orientation.signs 5 0x80a5a083a380a085a052) = box36653_10_gram185_run0 :=
  box36653_10_gram185_run0_eq

def box36653_10_gram185 : Tree 11 := .close 5 0x80a5a083a380a085a052
private theorem box36653_10_gram185_checked : box36653_10_gram185.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram184_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram185_run (by decide +kernel)

private def box36653_10_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram184_right.bind (run row36653Orientation.signs 8 0x53a8a083a35053805310a685a0856582a052318082508150))).map Grid.toRows)
private def box36653_10_gram186_run0 : Option (Grid 11) := box36653_10_gram186_run0Rows.map Grid.ofRows
private theorem box36653_10_gram186_run0_eq : (box36653_10_gram184_right.bind (run row36653Orientation.signs 8 0x53a8a083a35053805310a685a0856582a052318082508150)) = box36653_10_gram186_run0 := by decide +kernel

private def box36653_10_gram186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram186_run0.bind (run row36653Orientation.signs 4 0x53a8a083a3505380))).map Grid.toRows)
private def box36653_10_gram186_run8 : Option (Grid 11) := box36653_10_gram186_run8Rows.map Grid.ofRows
private theorem box36653_10_gram186_run8_eq : (box36653_10_gram186_run0.bind (run row36653Orientation.signs 4 0x53a8a083a3505380)) = box36653_10_gram186_run8 := by decide +kernel

private theorem box36653_10_gram186_run : box36653_10_gram184_right.bind (run row36653Orientation.signs 12 0x53a8a083a35053805310a685a0856582a052318082508150) = box36653_10_gram186_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x53a8a083a35053805310a685a0856582a052318082508150 box36653_10_gram186_run0_eq (box36653_10_gram186_run8_eq)

private def box36653_10_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram186_run8 0 0 5 8 (-111268983051704) false).map Grid.toRows)
private def box36653_10_gram186_left : Option (Grid 11) := box36653_10_gram186_leftRows.map Grid.ofRows
private theorem box36653_10_gram186_left_eq : splitChild? row36653Orientation.signs box36653_10_gram186_run8 0 0 5 8 (-111268983051704) false = box36653_10_gram186_left := by decide +kernel

private def box36653_10_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram186_run8 0 0 5 8 (-111268983051704) true).map Grid.toRows)
private def box36653_10_gram186_right : Option (Grid 11) := box36653_10_gram186_rightRows.map Grid.ofRows
private theorem box36653_10_gram186_right_eq : splitChild? row36653Orientation.signs box36653_10_gram186_run8 0 0 5 8 (-111268983051704) true = box36653_10_gram186_right := by decide +kernel

private def box36653_10_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram186_left.bind (run row36653Orientation.signs 5 0xa083a35050a8a0855380))).map Grid.toRows)
private def box36653_10_gram187_run0 : Option (Grid 11) := box36653_10_gram187_run0Rows.map Grid.ofRows
private theorem box36653_10_gram187_run0_eq : (box36653_10_gram186_left.bind (run row36653Orientation.signs 5 0xa083a35050a8a0855380)) = box36653_10_gram187_run0 := by decide +kernel

private theorem box36653_10_gram187_run : box36653_10_gram186_left.bind (run row36653Orientation.signs 5 0xa083a35050a8a0855380) = box36653_10_gram187_run0 :=
  box36653_10_gram187_run0_eq

def box36653_10_gram187 : Tree 11 := .close 5 0xa083a35050a8a0855380
private theorem box36653_10_gram187_checked : box36653_10_gram187.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram186_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram187_run (by decide +kernel)

private def box36653_10_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram186_right.bind (run row36653Orientation.signs 5 0x53a8a365658253808250))).map Grid.toRows)
private def box36653_10_gram188_run0 : Option (Grid 11) := box36653_10_gram188_run0Rows.map Grid.ofRows
private theorem box36653_10_gram188_run0_eq : (box36653_10_gram186_right.bind (run row36653Orientation.signs 5 0x53a8a365658253808250)) = box36653_10_gram188_run0 := by decide +kernel

private theorem box36653_10_gram188_run : box36653_10_gram186_right.bind (run row36653Orientation.signs 5 0x53a8a365658253808250) = box36653_10_gram188_run0 :=
  box36653_10_gram188_run0_eq

def box36653_10_gram188 : Tree 11 := .close 5 0x53a8a365658253808250
private theorem box36653_10_gram188_checked : box36653_10_gram188.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram186_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram188_run (by decide +kernel)

def box36653_10_gram186 : Tree 11 := .split 12 0x53a8a083a35053805310a685a0856582a052318082508150 5 8 (-111268983051704) box36653_10_gram187 box36653_10_gram188
private theorem box36653_10_gram186_checked : box36653_10_gram186.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram184_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram186_run box36653_10_gram186_left_eq box36653_10_gram186_right_eq box36653_10_gram187_checked box36653_10_gram188_checked

def box36653_10_gram184 : Tree 11 := .split 2 0xa2858250 0 5 (123794306852360) box36653_10_gram185 box36653_10_gram186
private theorem box36653_10_gram184_checked : box36653_10_gram184.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram178_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram184_run box36653_10_gram184_left_eq box36653_10_gram184_right_eq box36653_10_gram185_checked box36653_10_gram186_checked

def box36653_10_gram178 : Tree 11 := .split 1 0xa083 5 8 (-123794306852361) box36653_10_gram179 box36653_10_gram184
private theorem box36653_10_gram178_checked : box36653_10_gram178.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram177_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram178_run box36653_10_gram178_left_eq box36653_10_gram178_right_eq box36653_10_gram179_checked box36653_10_gram184_checked

private def box36653_10_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram177_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_10_gram189_run0 : Option (Grid 11) := box36653_10_gram189_run0Rows.map Grid.ofRows
private theorem box36653_10_gram189_run0_eq : (box36653_10_gram177_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_10_gram189_run0 := by decide +kernel

private theorem box36653_10_gram189_run : box36653_10_gram177_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_10_gram189_run0 :=
  box36653_10_gram189_run0_eq

private def box36653_10_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram189_run0 0 0 5 8 (-123794306852361) false).map Grid.toRows)
private def box36653_10_gram189_left : Option (Grid 11) := box36653_10_gram189_leftRows.map Grid.ofRows
private theorem box36653_10_gram189_left_eq : splitChild? row36653Orientation.signs box36653_10_gram189_run0 0 0 5 8 (-123794306852361) false = box36653_10_gram189_left := by decide +kernel

private def box36653_10_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram189_run0 0 0 5 8 (-123794306852361) true).map Grid.toRows)
private def box36653_10_gram189_right : Option (Grid 11) := box36653_10_gram189_rightRows.map Grid.ofRows
private theorem box36653_10_gram189_right_eq : splitChild? row36653Orientation.signs box36653_10_gram189_run0 0 0 5 8 (-123794306852361) true = box36653_10_gram189_right := by decide +kernel

private def box36653_10_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram189_left.bind (run row36653Orientation.signs 2 0xa68565a8))).map Grid.toRows)
private def box36653_10_gram190_run0 : Option (Grid 11) := box36653_10_gram190_run0Rows.map Grid.ofRows
private theorem box36653_10_gram190_run0_eq : (box36653_10_gram189_left.bind (run row36653Orientation.signs 2 0xa68565a8)) = box36653_10_gram190_run0 := by decide +kernel

private theorem box36653_10_gram190_run : box36653_10_gram189_left.bind (run row36653Orientation.signs 2 0xa68565a8) = box36653_10_gram190_run0 :=
  box36653_10_gram190_run0_eq

private def box36653_10_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram190_run0 0 0 0 5 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram190_left : Option (Grid 11) := box36653_10_gram190_leftRows.map Grid.ofRows
private theorem box36653_10_gram190_left_eq : splitChild? row36653Orientation.signs box36653_10_gram190_run0 0 0 0 5 (123794306852360) false = box36653_10_gram190_left := by decide +kernel

private def box36653_10_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram190_run0 0 0 0 5 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram190_right : Option (Grid 11) := box36653_10_gram190_rightRows.map Grid.ofRows
private theorem box36653_10_gram190_right_eq : splitChild? row36653Orientation.signs box36653_10_gram190_run0 0 0 0 5 (123794306852360) true = box36653_10_gram190_right := by decide +kernel

private def box36653_10_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram190_left.bind (run row36653Orientation.signs 6 0xa085a052a285821081502150))).map Grid.toRows)
private def box36653_10_gram191_run0 : Option (Grid 11) := box36653_10_gram191_run0Rows.map Grid.ofRows
private theorem box36653_10_gram191_run0_eq : (box36653_10_gram190_left.bind (run row36653Orientation.signs 6 0xa085a052a285821081502150)) = box36653_10_gram191_run0 := by decide +kernel

private theorem box36653_10_gram191_run : box36653_10_gram190_left.bind (run row36653Orientation.signs 6 0xa085a052a285821081502150) = box36653_10_gram191_run0 :=
  box36653_10_gram191_run0_eq

private def box36653_10_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram191_run0 0 0 0 8 (86218335450390) false).map Grid.toRows)
private def box36653_10_gram191_left : Option (Grid 11) := box36653_10_gram191_leftRows.map Grid.ofRows
private theorem box36653_10_gram191_left_eq : splitChild? row36653Orientation.signs box36653_10_gram191_run0 0 0 0 8 (86218335450390) false = box36653_10_gram191_left := by decide +kernel

private def box36653_10_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram191_run0 0 0 0 8 (86218335450390) true).map Grid.toRows)
private def box36653_10_gram191_right : Option (Grid 11) := box36653_10_gram191_rightRows.map Grid.ofRows
private theorem box36653_10_gram191_right_eq : splitChild? row36653Orientation.signs box36653_10_gram191_run0 0 0 0 8 (86218335450390) true = box36653_10_gram191_right := by decide +kernel

private def box36653_10_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram191_left.bind (run row36653Orientation.signs 8 0xa13232a1a23132a0a380a18031808150))).map Grid.toRows)
private def box36653_10_gram192_run0 : Option (Grid 11) := box36653_10_gram192_run0Rows.map Grid.ofRows
private theorem box36653_10_gram192_run0_eq : (box36653_10_gram191_left.bind (run row36653Orientation.signs 8 0xa13232a1a23132a0a380a18031808150)) = box36653_10_gram192_run0 := by decide +kernel

private theorem box36653_10_gram192_run : box36653_10_gram191_left.bind (run row36653Orientation.signs 8 0xa13232a1a23132a0a380a18031808150) = box36653_10_gram192_run0 :=
  box36653_10_gram192_run0_eq

def box36653_10_gram192 : Tree 11 := .close 8 0xa13232a1a23132a0a380a18031808150
private theorem box36653_10_gram192_checked : box36653_10_gram192.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram191_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram192_run (by decide +kernel)

private def box36653_10_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram191_right.bind (run row36653Orientation.signs 8 0xa13232a1a23132a0a380a18031808150))).map Grid.toRows)
private def box36653_10_gram193_run0 : Option (Grid 11) := box36653_10_gram193_run0Rows.map Grid.ofRows
private theorem box36653_10_gram193_run0_eq : (box36653_10_gram191_right.bind (run row36653Orientation.signs 8 0xa13232a1a23132a0a380a18031808150)) = box36653_10_gram193_run0 := by decide +kernel

private theorem box36653_10_gram193_run : box36653_10_gram191_right.bind (run row36653Orientation.signs 8 0xa13232a1a23132a0a380a18031808150) = box36653_10_gram193_run0 :=
  box36653_10_gram193_run0_eq

def box36653_10_gram193 : Tree 11 := .close 8 0xa13232a1a23132a0a380a18031808150
private theorem box36653_10_gram193_checked : box36653_10_gram193.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram191_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram193_run (by decide +kernel)

def box36653_10_gram191 : Tree 11 := .split 6 0xa085a052a285821081502150 0 8 (86218335450390) box36653_10_gram192 box36653_10_gram193
private theorem box36653_10_gram191_checked : box36653_10_gram191.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram190_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram191_run box36653_10_gram191_left_eq box36653_10_gram191_right_eq box36653_10_gram192_checked box36653_10_gram193_checked

private def box36653_10_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram190_right.bind (run row36653Orientation.signs 8 0x618464a0a052a28532606120821060524251405181502150))).map Grid.toRows)
private def box36653_10_gram194_run0 : Option (Grid 11) := box36653_10_gram194_run0Rows.map Grid.ofRows
private theorem box36653_10_gram194_run0_eq : (box36653_10_gram190_right.bind (run row36653Orientation.signs 8 0x618464a0a052a28532606120821060524251405181502150)) = box36653_10_gram194_run0 := by decide +kernel

private def box36653_10_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram194_run0.bind (run row36653Orientation.signs 4 0x618464a0a052a285))).map Grid.toRows)
private def box36653_10_gram194_run8 : Option (Grid 11) := box36653_10_gram194_run8Rows.map Grid.ofRows
private theorem box36653_10_gram194_run8_eq : (box36653_10_gram194_run0.bind (run row36653Orientation.signs 4 0x618464a0a052a285)) = box36653_10_gram194_run8 := by decide +kernel

private theorem box36653_10_gram194_run : box36653_10_gram190_right.bind (run row36653Orientation.signs 12 0x618464a0a052a28532606120821060524251405181502150) = box36653_10_gram194_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x618464a0a052a28532606120821060524251405181502150 box36653_10_gram194_run0_eq (box36653_10_gram194_run8_eq)

private def box36653_10_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram194_run8 0 0 0 8 (86218335450390) false).map Grid.toRows)
private def box36653_10_gram194_left : Option (Grid 11) := box36653_10_gram194_leftRows.map Grid.ofRows
private theorem box36653_10_gram194_left_eq : splitChild? row36653Orientation.signs box36653_10_gram194_run8 0 0 0 8 (86218335450390) false = box36653_10_gram194_left := by decide +kernel

private def box36653_10_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram194_run8 0 0 0 8 (86218335450390) true).map Grid.toRows)
private def box36653_10_gram194_right : Option (Grid 11) := box36653_10_gram194_rightRows.map Grid.ofRows
private theorem box36653_10_gram194_right_eq : splitChild? row36653Orientation.signs box36653_10_gram194_run8 0 0 0 8 (86218335450390) true = box36653_10_gram194_right := by decide +kernel

private def box36653_10_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram194_left.bind (run row36653Orientation.signs 8 0x42866431a2856184643182106184438031808150))).map Grid.toRows)
private def box36653_10_gram195_run0 : Option (Grid 11) := box36653_10_gram195_run0Rows.map Grid.ofRows
private theorem box36653_10_gram195_run0_eq : (box36653_10_gram194_left.bind (run row36653Orientation.signs 8 0x42866431a2856184643182106184438031808150)) = box36653_10_gram195_run0 := by decide +kernel

private def box36653_10_gram195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram195_run0.bind (run row36653Orientation.signs 2 0x42866431))).map Grid.toRows)
private def box36653_10_gram195_run8 : Option (Grid 11) := box36653_10_gram195_run8Rows.map Grid.ofRows
private theorem box36653_10_gram195_run8_eq : (box36653_10_gram195_run0.bind (run row36653Orientation.signs 2 0x42866431)) = box36653_10_gram195_run8 := by decide +kernel

private theorem box36653_10_gram195_run : box36653_10_gram194_left.bind (run row36653Orientation.signs 10 0x42866431a2856184643182106184438031808150) = box36653_10_gram195_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x42866431a2856184643182106184438031808150 box36653_10_gram195_run0_eq (box36653_10_gram195_run8_eq)

private def box36653_10_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram195_run8 0 0 0 5 (136319630653016) false).map Grid.toRows)
private def box36653_10_gram195_left : Option (Grid 11) := box36653_10_gram195_leftRows.map Grid.ofRows
private theorem box36653_10_gram195_left_eq : splitChild? row36653Orientation.signs box36653_10_gram195_run8 0 0 0 5 (136319630653016) false = box36653_10_gram195_left := by decide +kernel

private def box36653_10_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram195_run8 0 0 0 5 (136319630653016) true).map Grid.toRows)
private def box36653_10_gram195_right : Option (Grid 11) := box36653_10_gram195_rightRows.map Grid.ofRows
private theorem box36653_10_gram195_right_eq : splitChild? row36653Orientation.signs box36653_10_gram195_run8 0 0 0 5 (136319630653016) true = box36653_10_gram195_right := by decide +kernel

private def box36653_10_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram195_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a052a342423132808250))).map Grid.toRows)
private def box36653_10_gram196_run0 : Option (Grid 11) := box36653_10_gram196_run0Rows.map Grid.ofRows
private theorem box36653_10_gram196_run0_eq : (box36653_10_gram195_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a052a342423132808250)) = box36653_10_gram196_run0 := by decide +kernel

private theorem box36653_10_gram196_run : box36653_10_gram195_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a052a342423132808250) = box36653_10_gram196_run0 :=
  box36653_10_gram196_run0_eq

def box36653_10_gram196 : Tree 11 := .close 8 0x80a5a085a083a052a342423132808250
private theorem box36653_10_gram196_checked : box36653_10_gram196.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram195_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram196_run (by decide +kernel)

private def box36653_10_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram195_right.bind (run row36653Orientation.signs 8 0x803282613261618061846052613264313180825081502150))).map Grid.toRows)
private def box36653_10_gram197_run0 : Option (Grid 11) := box36653_10_gram197_run0Rows.map Grid.ofRows
private theorem box36653_10_gram197_run0_eq : (box36653_10_gram195_right.bind (run row36653Orientation.signs 8 0x803282613261618061846052613264313180825081502150)) = box36653_10_gram197_run0 := by decide +kernel

private def box36653_10_gram197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram197_run0.bind (run row36653Orientation.signs 4 0x8032826132616180))).map Grid.toRows)
private def box36653_10_gram197_run8 : Option (Grid 11) := box36653_10_gram197_run8Rows.map Grid.ofRows
private theorem box36653_10_gram197_run8_eq : (box36653_10_gram197_run0.bind (run row36653Orientation.signs 4 0x8032826132616180)) = box36653_10_gram197_run8 := by decide +kernel

private theorem box36653_10_gram197_run : box36653_10_gram195_right.bind (run row36653Orientation.signs 12 0x803282613261618061846052613264313180825081502150) = box36653_10_gram197_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x803282613261618061846052613264313180825081502150 box36653_10_gram197_run0_eq (box36653_10_gram197_run8_eq)

def box36653_10_gram197 : Tree 11 := .close 12 0x803282613261618061846052613264313180825081502150
private theorem box36653_10_gram197_checked : box36653_10_gram197.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram195_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram197_run (by decide +kernel)

def box36653_10_gram195 : Tree 11 := .split 10 0x42866431a2856184643182106184438031808150 0 5 (136319630653016) box36653_10_gram196 box36653_10_gram197
private theorem box36653_10_gram195_checked : box36653_10_gram195.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram194_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram195_run box36653_10_gram195_left_eq box36653_10_gram195_right_eq box36653_10_gram196_checked box36653_10_gram197_checked

private def box36653_10_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram194_right.bind (run row36653Orientation.signs 8 0x805353805360652053a86052a342653153a84286a2856184a3426431531082104286a28561846431423143803180825081508210))).map Grid.toRows)
private def box36653_10_gram198_run0 : Option (Grid 11) := box36653_10_gram198_run0Rows.map Grid.ofRows
private theorem box36653_10_gram198_run0_eq : (box36653_10_gram194_right.bind (run row36653Orientation.signs 8 0x805353805360652053a86052a342653153a84286a2856184a3426431531082104286a28561846431423143803180825081508210)) = box36653_10_gram198_run0 := by decide +kernel

private def box36653_10_gram198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram198_run0.bind (run row36653Orientation.signs 8 0x805353805360652053a86052a342653153a84286a2856184a3426431531082104286a285))).map Grid.toRows)
private def box36653_10_gram198_run8 : Option (Grid 11) := box36653_10_gram198_run8Rows.map Grid.ofRows
private theorem box36653_10_gram198_run8_eq : (box36653_10_gram198_run0.bind (run row36653Orientation.signs 8 0x805353805360652053a86052a342653153a84286a2856184a3426431531082104286a285)) = box36653_10_gram198_run8 := by decide +kernel

private def box36653_10_gram198_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram198_run8.bind (run row36653Orientation.signs 8 0x805353805360652053a86052a342653153a84286))).map Grid.toRows)
private def box36653_10_gram198_run16 : Option (Grid 11) := box36653_10_gram198_run16Rows.map Grid.ofRows
private theorem box36653_10_gram198_run16_eq : (box36653_10_gram198_run8.bind (run row36653Orientation.signs 8 0x805353805360652053a86052a342653153a84286)) = box36653_10_gram198_run16 := by decide +kernel

private def box36653_10_gram198_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram198_run16.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_10_gram198_run24 : Option (Grid 11) := box36653_10_gram198_run24Rows.map Grid.ofRows
private theorem box36653_10_gram198_run24_eq : (box36653_10_gram198_run16.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_10_gram198_run24 := by decide +kernel

private theorem box36653_10_gram198_run : box36653_10_gram194_right.bind (run row36653Orientation.signs 26 0x805353805360652053a86052a342653153a84286a2856184a3426431531082104286a28561846431423143803180825081508210) = box36653_10_gram198_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x805353805360652053a86052a342653153a84286a2856184a3426431531082104286a28561846431423143803180825081508210 box36653_10_gram198_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x805353805360652053a86052a342653153a84286a2856184a3426431531082104286a285 box36653_10_gram198_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x805353805360652053a86052a342653153a84286 box36653_10_gram198_run16_eq (box36653_10_gram198_run24_eq)))

def box36653_10_gram198 : Tree 11 := .close 26 0x805353805360652053a86052a342653153a84286a2856184a3426431531082104286a28561846431423143803180825081508210
private theorem box36653_10_gram198_checked : box36653_10_gram198.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram194_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram198_run (by decide +kernel)

def box36653_10_gram194 : Tree 11 := .split 12 0x618464a0a052a28532606120821060524251405181502150 0 8 (86218335450390) box36653_10_gram195 box36653_10_gram198
private theorem box36653_10_gram194_checked : box36653_10_gram194.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram190_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram194_run box36653_10_gram194_left_eq box36653_10_gram194_right_eq box36653_10_gram195_checked box36653_10_gram198_checked

def box36653_10_gram190 : Tree 11 := .split 2 0xa68565a8 0 5 (123794306852360) box36653_10_gram191 box36653_10_gram194
private theorem box36653_10_gram190_checked : box36653_10_gram190.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram189_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram190_run box36653_10_gram190_left_eq box36653_10_gram190_right_eq box36653_10_gram191_checked box36653_10_gram194_checked

private theorem box36653_10_gram199_run : box36653_10_gram189_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram189_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram189_right

private def box36653_10_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram189_right 0 0 0 5 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram199_left : Option (Grid 11) := box36653_10_gram199_leftRows.map Grid.ofRows
private theorem box36653_10_gram199_left_eq : splitChild? row36653Orientation.signs box36653_10_gram189_right 0 0 0 5 (123794306852360) false = box36653_10_gram199_left := by decide +kernel

private def box36653_10_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram189_right 0 0 0 5 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram199_right : Option (Grid 11) := box36653_10_gram199_rightRows.map Grid.ofRows
private theorem box36653_10_gram199_right_eq : splitChild? row36653Orientation.signs box36653_10_gram189_right 0 0 0 5 (123794306852360) true = box36653_10_gram199_right := by decide +kernel

private def box36653_10_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram199_left.bind (run row36653Orientation.signs 8 0xa083a350a085a05253805310a285318082508150))).map Grid.toRows)
private def box36653_10_gram200_run0 : Option (Grid 11) := box36653_10_gram200_run0Rows.map Grid.ofRows
private theorem box36653_10_gram200_run0_eq : (box36653_10_gram199_left.bind (run row36653Orientation.signs 8 0xa083a350a085a05253805310a285318082508150)) = box36653_10_gram200_run0 := by decide +kernel

private def box36653_10_gram200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram200_run0.bind (run row36653Orientation.signs 2 0xa083a350))).map Grid.toRows)
private def box36653_10_gram200_run8 : Option (Grid 11) := box36653_10_gram200_run8Rows.map Grid.ofRows
private theorem box36653_10_gram200_run8_eq : (box36653_10_gram200_run0.bind (run row36653Orientation.signs 2 0xa083a350)) = box36653_10_gram200_run8 := by decide +kernel

private theorem box36653_10_gram200_run : box36653_10_gram199_left.bind (run row36653Orientation.signs 10 0xa083a350a085a05253805310a285318082508150) = box36653_10_gram200_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa083a350a085a05253805310a285318082508150 box36653_10_gram200_run0_eq (box36653_10_gram200_run8_eq)

def box36653_10_gram200 : Tree 11 := .close 10 0xa083a350a085a05253805310a285318082508150
private theorem box36653_10_gram200_checked : box36653_10_gram200.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram199_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram200_run (by decide +kernel)

private def box36653_10_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram199_right.bind (run row36653Orientation.signs 4 0x5310405131808150))).map Grid.toRows)
private def box36653_10_gram201_run0 : Option (Grid 11) := box36653_10_gram201_run0Rows.map Grid.ofRows
private theorem box36653_10_gram201_run0_eq : (box36653_10_gram199_right.bind (run row36653Orientation.signs 4 0x5310405131808150)) = box36653_10_gram201_run0 := by decide +kernel

private theorem box36653_10_gram201_run : box36653_10_gram199_right.bind (run row36653Orientation.signs 4 0x5310405131808150) = box36653_10_gram201_run0 :=
  box36653_10_gram201_run0_eq

private def box36653_10_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram201_run0 0 0 0 8 (86218335450390) false).map Grid.toRows)
private def box36653_10_gram201_left : Option (Grid 11) := box36653_10_gram201_leftRows.map Grid.ofRows
private theorem box36653_10_gram201_left_eq : splitChild? row36653Orientation.signs box36653_10_gram201_run0 0 0 0 8 (86218335450390) false = box36653_10_gram201_left := by decide +kernel

private def box36653_10_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram201_run0 0 0 0 8 (86218335450390) true).map Grid.toRows)
private def box36653_10_gram201_right : Option (Grid 11) := box36653_10_gram201_rightRows.map Grid.ofRows
private theorem box36653_10_gram201_right_eq : splitChild? row36653Orientation.signs box36653_10_gram201_run0 0 0 0 8 (86218335450390) true = box36653_10_gram201_right := by decide +kernel

private def box36653_10_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram201_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250))).map Grid.toRows)
private def box36653_10_gram202_run0 : Option (Grid 11) := box36653_10_gram202_run0Rows.map Grid.ofRows
private theorem box36653_10_gram202_run0_eq : (box36653_10_gram201_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250)) = box36653_10_gram202_run0 := by decide +kernel

private theorem box36653_10_gram202_run : box36653_10_gram201_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250) = box36653_10_gram202_run0 :=
  box36653_10_gram202_run0_eq

def box36653_10_gram202 : Tree 11 := .close 8 0x80a5a083a350a085a052a28553808250
private theorem box36653_10_gram202_checked : box36653_10_gram202.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram201_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram202_run (by decide +kernel)

private def box36653_10_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram201_right.bind (run row36653Orientation.signs 6 0xa052a285a083a38443808250))).map Grid.toRows)
private def box36653_10_gram203_run0 : Option (Grid 11) := box36653_10_gram203_run0Rows.map Grid.ofRows
private theorem box36653_10_gram203_run0_eq : (box36653_10_gram201_right.bind (run row36653Orientation.signs 6 0xa052a285a083a38443808250)) = box36653_10_gram203_run0 := by decide +kernel

private theorem box36653_10_gram203_run : box36653_10_gram201_right.bind (run row36653Orientation.signs 6 0xa052a285a083a38443808250) = box36653_10_gram203_run0 :=
  box36653_10_gram203_run0_eq

private def box36653_10_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram203_run0 0 0 5 8 (-111268983051704) false).map Grid.toRows)
private def box36653_10_gram203_left : Option (Grid 11) := box36653_10_gram203_leftRows.map Grid.ofRows
private theorem box36653_10_gram203_left_eq : splitChild? row36653Orientation.signs box36653_10_gram203_run0 0 0 5 8 (-111268983051704) false = box36653_10_gram203_left := by decide +kernel

private def box36653_10_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram203_run0 0 0 5 8 (-111268983051704) true).map Grid.toRows)
private def box36653_10_gram203_right : Option (Grid 11) := box36653_10_gram203_rightRows.map Grid.ofRows
private theorem box36653_10_gram203_right_eq : splitChild? row36653Orientation.signs box36653_10_gram203_run0 0 0 5 8 (-111268983051704) true = box36653_10_gram203_right := by decide +kernel

private def box36653_10_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram203_left.bind (run row36653Orientation.signs 8 0x43a0a3804380a350a085408153808150))).map Grid.toRows)
private def box36653_10_gram204_run0 : Option (Grid 11) := box36653_10_gram204_run0Rows.map Grid.ofRows
private theorem box36653_10_gram204_run0_eq : (box36653_10_gram203_left.bind (run row36653Orientation.signs 8 0x43a0a3804380a350a085408153808150)) = box36653_10_gram204_run0 := by decide +kernel

private theorem box36653_10_gram204_run : box36653_10_gram203_left.bind (run row36653Orientation.signs 8 0x43a0a3804380a350a085408153808150) = box36653_10_gram204_run0 :=
  box36653_10_gram204_run0_eq

def box36653_10_gram204 : Tree 11 := .close 8 0x43a0a3804380a350a085408153808150
private theorem box36653_10_gram204_checked : box36653_10_gram204.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram203_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram204_run (by decide +kernel)

private def box36653_10_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram203_right.bind (run row36653Orientation.signs 5 0xa380a340a08540818150))).map Grid.toRows)
private def box36653_10_gram205_run0 : Option (Grid 11) := box36653_10_gram205_run0Rows.map Grid.ofRows
private theorem box36653_10_gram205_run0_eq : (box36653_10_gram203_right.bind (run row36653Orientation.signs 5 0xa380a340a08540818150)) = box36653_10_gram205_run0 := by decide +kernel

private theorem box36653_10_gram205_run : box36653_10_gram203_right.bind (run row36653Orientation.signs 5 0xa380a340a08540818150) = box36653_10_gram205_run0 :=
  box36653_10_gram205_run0_eq

def box36653_10_gram205 : Tree 11 := .close 5 0xa380a340a08540818150
private theorem box36653_10_gram205_checked : box36653_10_gram205.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram203_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram205_run (by decide +kernel)

def box36653_10_gram203 : Tree 11 := .split 6 0xa052a285a083a38443808250 5 8 (-111268983051704) box36653_10_gram204 box36653_10_gram205
private theorem box36653_10_gram203_checked : box36653_10_gram203.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram201_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram203_run box36653_10_gram203_left_eq box36653_10_gram203_right_eq box36653_10_gram204_checked box36653_10_gram205_checked

def box36653_10_gram201 : Tree 11 := .split 4 0x5310405131808150 0 8 (86218335450390) box36653_10_gram202 box36653_10_gram203
private theorem box36653_10_gram201_checked : box36653_10_gram201.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram199_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram201_run box36653_10_gram201_left_eq box36653_10_gram201_right_eq box36653_10_gram202_checked box36653_10_gram203_checked

def box36653_10_gram199 : Tree 11 := .split 0 0x0 0 5 (123794306852360) box36653_10_gram200 box36653_10_gram201
private theorem box36653_10_gram199_checked : box36653_10_gram199.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram189_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram199_run box36653_10_gram199_left_eq box36653_10_gram199_right_eq box36653_10_gram200_checked box36653_10_gram201_checked

def box36653_10_gram189 : Tree 11 := .split 1 0xa083 5 8 (-123794306852361) box36653_10_gram190 box36653_10_gram199
private theorem box36653_10_gram189_checked : box36653_10_gram189.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram177_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram189_run box36653_10_gram189_left_eq box36653_10_gram189_right_eq box36653_10_gram190_checked box36653_10_gram199_checked

def box36653_10_gram177 : Tree 11 := .split 0 0x0 0 8 (73693011649733) box36653_10_gram178 box36653_10_gram189
private theorem box36653_10_gram177_checked : box36653_10_gram177.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram169_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram177_run box36653_10_gram177_left_eq box36653_10_gram177_right_eq box36653_10_gram178_checked box36653_10_gram189_checked

def box36653_10_gram169 : Tree 11 := .split 0 0x0 5 8 (-148844954453674) box36653_10_gram170 box36653_10_gram177
private theorem box36653_10_gram169_checked : box36653_10_gram169.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram157_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram169_run box36653_10_gram169_left_eq box36653_10_gram169_right_eq box36653_10_gram170_checked box36653_10_gram177_checked

def box36653_10_gram157 : Tree 11 := .split 1 0x2150 0 8 (48642364048420) box36653_10_gram158 box36653_10_gram169
theorem box36653_10_gram157_checked : box36653_10_gram157.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram156_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram157_run box36653_10_gram157_left_eq box36653_10_gram157_right_eq box36653_10_gram158_checked box36653_10_gram169_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

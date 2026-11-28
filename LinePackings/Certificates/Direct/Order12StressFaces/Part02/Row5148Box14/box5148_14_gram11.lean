module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box14.Bounds

/-! # Gram checks for row 5148 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5148_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram10_left.bind (run row5148Orientation.signs 5 0xa38787a3a683a387a483))).map Grid.toRows)
private def box5148_14_gram11_run0 : Option (Grid 12) := box5148_14_gram11_run0Rows.map Grid.ofRows
private theorem box5148_14_gram11_run0_eq : (box5148_14_gram10_left.bind (run row5148Orientation.signs 5 0xa38787a3a683a387a483)) = box5148_14_gram11_run0 := by decide +kernel

private theorem box5148_14_gram11_run : box5148_14_gram10_left.bind (run row5148Orientation.signs 5 0xa38787a3a683a387a483) = box5148_14_gram11_run0 :=
  box5148_14_gram11_run0_eq

private def box5148_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram11_run0 0 0 2 10 (164191656871557) false).map Grid.toRows)
private def box5148_14_gram11_left : Option (Grid 12) := box5148_14_gram11_leftRows.map Grid.ofRows
private theorem box5148_14_gram11_left_eq : splitChild? row5148Orientation.signs box5148_14_gram11_run0 0 0 2 10 (164191656871557) false = box5148_14_gram11_left := by decide +kernel

private def box5148_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram11_run0 0 0 2 10 (164191656871557) true).map Grid.toRows)
private def box5148_14_gram11_right : Option (Grid 12) := box5148_14_gram11_rightRows.map Grid.ofRows
private theorem box5148_14_gram11_right_eq : splitChild? row5148Orientation.signs box5148_14_gram11_run0 0 0 2 10 (164191656871557) true = box5148_14_gram11_right := by decide +kernel

private def box5148_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram11_left.bind (run row5148Orientation.signs 1 0xa162))).map Grid.toRows)
private def box5148_14_gram12_run0 : Option (Grid 12) := box5148_14_gram12_run0Rows.map Grid.ofRows
private theorem box5148_14_gram12_run0_eq : (box5148_14_gram11_left.bind (run row5148Orientation.signs 1 0xa162)) = box5148_14_gram12_run0 := by decide +kernel

private theorem box5148_14_gram12_run : box5148_14_gram11_left.bind (run row5148Orientation.signs 1 0xa162) = box5148_14_gram12_run0 :=
  box5148_14_gram12_run0_eq

private def box5148_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram12_run0 0 0 2 3 (87413832796539) false).map Grid.toRows)
private def box5148_14_gram12_left : Option (Grid 12) := box5148_14_gram12_leftRows.map Grid.ofRows
private theorem box5148_14_gram12_left_eq : splitChild? row5148Orientation.signs box5148_14_gram12_run0 0 0 2 3 (87413832796539) false = box5148_14_gram12_left := by decide +kernel

private def box5148_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram12_run0 0 0 2 3 (87413832796539) true).map Grid.toRows)
private def box5148_14_gram12_right : Option (Grid 12) := box5148_14_gram12_rightRows.map Grid.ofRows
private theorem box5148_14_gram12_right_eq : splitChild? row5148Orientation.signs box5148_14_gram12_run0 0 0 2 3 (87413832796539) true = box5148_14_gram12_right := by decide +kernel

private def box5148_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram12_left.bind (run row5148Orientation.signs 8 0x3261ba7061302130b063a062a6326032a031ba73b362a132))).map Grid.toRows)
private def box5148_14_gram13_run0 : Option (Grid 12) := box5148_14_gram13_run0Rows.map Grid.ofRows
private theorem box5148_14_gram13_run0_eq : (box5148_14_gram12_left.bind (run row5148Orientation.signs 8 0x3261ba7061302130b063a062a6326032a031ba73b362a132)) = box5148_14_gram13_run0 := by decide +kernel

private def box5148_14_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram13_run0.bind (run row5148Orientation.signs 4 0x3261ba7061302130))).map Grid.toRows)
private def box5148_14_gram13_run8 : Option (Grid 12) := box5148_14_gram13_run8Rows.map Grid.ofRows
private theorem box5148_14_gram13_run8_eq : (box5148_14_gram13_run0.bind (run row5148Orientation.signs 4 0x3261ba7061302130)) = box5148_14_gram13_run8 := by decide +kernel

private theorem box5148_14_gram13_run : box5148_14_gram12_left.bind (run row5148Orientation.signs 12 0x3261ba7061302130b063a062a6326032a031ba73b362a132) = box5148_14_gram13_run8 :=
  run_from_eq row5148Orientation.signs 8 4 0x3261ba7061302130b063a062a6326032a031ba73b362a132 box5148_14_gram13_run0_eq (box5148_14_gram13_run8_eq)

private def box5148_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram13_run8 0 0 3 10 (-112293668944570) false).map Grid.toRows)
private def box5148_14_gram13_left : Option (Grid 12) := box5148_14_gram13_leftRows.map Grid.ofRows
private theorem box5148_14_gram13_left_eq : splitChild? row5148Orientation.signs box5148_14_gram13_run8 0 0 3 10 (-112293668944570) false = box5148_14_gram13_left := by decide +kernel

private def box5148_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram13_run8 0 0 3 10 (-112293668944570) true).map Grid.toRows)
private def box5148_14_gram13_right : Option (Grid 12) := box5148_14_gram13_rightRows.map Grid.ofRows
private theorem box5148_14_gram13_right_eq : splitChild? row5148Orientation.signs box5148_14_gram13_run8 0 0 3 10 (-112293668944570) true = box5148_14_gram13_right := by decide +kernel

private def box5148_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram13_left.bind (run row5148Orientation.signs 8 0x32a8a38782b687a3b2a3a283ba73b3a2ba70a387b28687a3a283b8738263b063b832a031b3a783a7a38787a3a062a632a132))).map Grid.toRows)
private def box5148_14_gram14_run0 : Option (Grid 12) := box5148_14_gram14_run0Rows.map Grid.ofRows
private theorem box5148_14_gram14_run0_eq : (box5148_14_gram13_left.bind (run row5148Orientation.signs 8 0x32a8a38782b687a3b2a3a283ba73b3a2ba70a387b28687a3a283b8738263b063b832a031b3a783a7a38787a3a062a632a132)) = box5148_14_gram14_run0 := by decide +kernel

private def box5148_14_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram14_run0.bind (run row5148Orientation.signs 8 0x32a8a38782b687a3b2a3a283ba73b3a2ba70a387b28687a3a283b8738263b063b832))).map Grid.toRows)
private def box5148_14_gram14_run8 : Option (Grid 12) := box5148_14_gram14_run8Rows.map Grid.ofRows
private theorem box5148_14_gram14_run8_eq : (box5148_14_gram14_run0.bind (run row5148Orientation.signs 8 0x32a8a38782b687a3b2a3a283ba73b3a2ba70a387b28687a3a283b8738263b063b832)) = box5148_14_gram14_run8 := by decide +kernel

private def box5148_14_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram14_run8.bind (run row5148Orientation.signs 8 0x32a8a38782b687a3b2a3a283ba73b3a2ba70))).map Grid.toRows)
private def box5148_14_gram14_run16 : Option (Grid 12) := box5148_14_gram14_run16Rows.map Grid.ofRows
private theorem box5148_14_gram14_run16_eq : (box5148_14_gram14_run8.bind (run row5148Orientation.signs 8 0x32a8a38782b687a3b2a3a283ba73b3a2ba70)) = box5148_14_gram14_run16 := by decide +kernel

private def box5148_14_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram14_run16.bind (run row5148Orientation.signs 1 0x32a8))).map Grid.toRows)
private def box5148_14_gram14_run24 : Option (Grid 12) := box5148_14_gram14_run24Rows.map Grid.ofRows
private theorem box5148_14_gram14_run24_eq : (box5148_14_gram14_run16.bind (run row5148Orientation.signs 1 0x32a8)) = box5148_14_gram14_run24 := by decide +kernel

private theorem box5148_14_gram14_run : box5148_14_gram13_left.bind (run row5148Orientation.signs 25 0x32a8a38782b687a3b2a3a283ba73b3a2ba70a387b28687a3a283b8738263b063b832a031b3a783a7a38787a3a062a632a132) = box5148_14_gram14_run24 :=
  run_from_eq row5148Orientation.signs 8 17 0x32a8a38782b687a3b2a3a283ba73b3a2ba70a387b28687a3a283b8738263b063b832a031b3a783a7a38787a3a062a632a132 box5148_14_gram14_run0_eq (run_from_eq row5148Orientation.signs 8 9 0x32a8a38782b687a3b2a3a283ba73b3a2ba70a387b28687a3a283b8738263b063b832 box5148_14_gram14_run8_eq (run_from_eq row5148Orientation.signs 8 1 0x32a8a38782b687a3b2a3a283ba73b3a2ba70 box5148_14_gram14_run16_eq (box5148_14_gram14_run24_eq)))

def box5148_14_gram14 : Tree 12 := .close 25 0x32a8a38782b687a3b2a3a283ba73b3a2ba70a387b28687a3a283b8738263b063b832a031b3a783a7a38787a3a062a632a132
private theorem box5148_14_gram14_checked : box5148_14_gram14.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box5148_14_gram14_run (by decide +kernel)

private def box5148_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram13_right.bind (run row5148Orientation.signs 3 0xb3a7b3a2ba32))).map Grid.toRows)
private def box5148_14_gram15_run0 : Option (Grid 12) := box5148_14_gram15_run0Rows.map Grid.ofRows
private theorem box5148_14_gram15_run0_eq : (box5148_14_gram13_right.bind (run row5148Orientation.signs 3 0xb3a7b3a2ba32)) = box5148_14_gram15_run0 := by decide +kernel

private theorem box5148_14_gram15_run : box5148_14_gram13_right.bind (run row5148Orientation.signs 3 0xb3a7b3a2ba32) = box5148_14_gram15_run0 :=
  box5148_14_gram15_run0_eq

def box5148_14_gram15 : Tree 12 := .close 3 0xb3a7b3a2ba32
private theorem box5148_14_gram15_checked : box5148_14_gram15.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box5148_14_gram15_run (by decide +kernel)

def box5148_14_gram13 : Tree 12 := .split 12 0x3261ba7061302130b063a062a6326032a031ba73b362a132 3 10 (-112293668944570) box5148_14_gram14 box5148_14_gram15
private theorem box5148_14_gram13_checked : box5148_14_gram13.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box5148_14_gram13_run box5148_14_gram13_left_eq box5148_14_gram13_right_eq box5148_14_gram14_checked box5148_14_gram15_checked

private def box5148_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram12_right.bind (run row5148Orientation.signs 8 0x213042103210826365a240314321723021304210321042a8826360324031213032102130))).map Grid.toRows)
private def box5148_14_gram16_run0 : Option (Grid 12) := box5148_14_gram16_run0Rows.map Grid.ofRows
private theorem box5148_14_gram16_run0_eq : (box5148_14_gram12_right.bind (run row5148Orientation.signs 8 0x213042103210826365a240314321723021304210321042a8826360324031213032102130)) = box5148_14_gram16_run0 := by decide +kernel

private def box5148_14_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram16_run0.bind (run row5148Orientation.signs 8 0x213042103210826365a240314321723021304210))).map Grid.toRows)
private def box5148_14_gram16_run8 : Option (Grid 12) := box5148_14_gram16_run8Rows.map Grid.ofRows
private theorem box5148_14_gram16_run8_eq : (box5148_14_gram16_run0.bind (run row5148Orientation.signs 8 0x213042103210826365a240314321723021304210)) = box5148_14_gram16_run8 := by decide +kernel

private def box5148_14_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram16_run8.bind (run row5148Orientation.signs 2 0x21304210))).map Grid.toRows)
private def box5148_14_gram16_run16 : Option (Grid 12) := box5148_14_gram16_run16Rows.map Grid.ofRows
private theorem box5148_14_gram16_run16_eq : (box5148_14_gram16_run8.bind (run row5148Orientation.signs 2 0x21304210)) = box5148_14_gram16_run16 := by decide +kernel

private theorem box5148_14_gram16_run : box5148_14_gram12_right.bind (run row5148Orientation.signs 18 0x213042103210826365a240314321723021304210321042a8826360324031213032102130) = box5148_14_gram16_run16 :=
  run_from_eq row5148Orientation.signs 8 10 0x213042103210826365a240314321723021304210321042a8826360324031213032102130 box5148_14_gram16_run0_eq (run_from_eq row5148Orientation.signs 8 2 0x213042103210826365a240314321723021304210 box5148_14_gram16_run8_eq (box5148_14_gram16_run16_eq))

private def box5148_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram16_run16 0 0 3 10 (-112293668944570) false).map Grid.toRows)
private def box5148_14_gram16_left : Option (Grid 12) := box5148_14_gram16_leftRows.map Grid.ofRows
private theorem box5148_14_gram16_left_eq : splitChild? row5148Orientation.signs box5148_14_gram16_run16 0 0 3 10 (-112293668944570) false = box5148_14_gram16_left := by decide +kernel

private def box5148_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram16_run16 0 0 3 10 (-112293668944570) true).map Grid.toRows)
private def box5148_14_gram16_right : Option (Grid 12) := box5148_14_gram16_rightRows.map Grid.ofRows
private theorem box5148_14_gram16_right_eq : splitChild? row5148Orientation.signs box5148_14_gram16_run16 0 0 3 10 (-112293668944570) true = box5148_14_gram16_right := by decide +kernel

private def box5148_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram16_left.bind (run row5148Orientation.signs 8 0x42a3a483324143214230a38787a342a3a483403143214230a38787a34283826340314321423042a883a7a38787a3a483403143214230))).map Grid.toRows)
private def box5148_14_gram17_run0 : Option (Grid 12) := box5148_14_gram17_run0Rows.map Grid.ofRows
private theorem box5148_14_gram17_run0_eq : (box5148_14_gram16_left.bind (run row5148Orientation.signs 8 0x42a3a483324143214230a38787a342a3a483403143214230a38787a34283826340314321423042a883a7a38787a3a483403143214230)) = box5148_14_gram17_run0 := by decide +kernel

private def box5148_14_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram17_run0.bind (run row5148Orientation.signs 8 0x42a3a483324143214230a38787a342a3a483403143214230a38787a342838263403143214230))).map Grid.toRows)
private def box5148_14_gram17_run8 : Option (Grid 12) := box5148_14_gram17_run8Rows.map Grid.ofRows
private theorem box5148_14_gram17_run8_eq : (box5148_14_gram17_run0.bind (run row5148Orientation.signs 8 0x42a3a483324143214230a38787a342a3a483403143214230a38787a342838263403143214230)) = box5148_14_gram17_run8 := by decide +kernel

private def box5148_14_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram17_run8.bind (run row5148Orientation.signs 8 0x42a3a483324143214230a38787a342a3a48340314321))).map Grid.toRows)
private def box5148_14_gram17_run16 : Option (Grid 12) := box5148_14_gram17_run16Rows.map Grid.ofRows
private theorem box5148_14_gram17_run16_eq : (box5148_14_gram17_run8.bind (run row5148Orientation.signs 8 0x42a3a483324143214230a38787a342a3a48340314321)) = box5148_14_gram17_run16 := by decide +kernel

private def box5148_14_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram17_run16.bind (run row5148Orientation.signs 3 0x42a3a4833241))).map Grid.toRows)
private def box5148_14_gram17_run24 : Option (Grid 12) := box5148_14_gram17_run24Rows.map Grid.ofRows
private theorem box5148_14_gram17_run24_eq : (box5148_14_gram17_run16.bind (run row5148Orientation.signs 3 0x42a3a4833241)) = box5148_14_gram17_run24 := by decide +kernel

private theorem box5148_14_gram17_run : box5148_14_gram16_left.bind (run row5148Orientation.signs 27 0x42a3a483324143214230a38787a342a3a483403143214230a38787a34283826340314321423042a883a7a38787a3a483403143214230) = box5148_14_gram17_run24 :=
  run_from_eq row5148Orientation.signs 8 19 0x42a3a483324143214230a38787a342a3a483403143214230a38787a34283826340314321423042a883a7a38787a3a483403143214230 box5148_14_gram17_run0_eq (run_from_eq row5148Orientation.signs 8 11 0x42a3a483324143214230a38787a342a3a483403143214230a38787a342838263403143214230 box5148_14_gram17_run8_eq (run_from_eq row5148Orientation.signs 8 3 0x42a3a483324143214230a38787a342a3a48340314321 box5148_14_gram17_run16_eq (box5148_14_gram17_run24_eq)))

def box5148_14_gram17 : Tree 12 := .close 27 0x42a3a483324143214230a38787a342a3a483403143214230a38787a34283826340314321423042a883a7a38787a3a483403143214230
private theorem box5148_14_gram17_checked : box5148_14_gram17.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box5148_14_gram17_run (by decide +kernel)

private def box5148_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram16_right.bind (run row5148Orientation.signs 8 0x5362652142305120514240314321ba704230ba73b063b37240314321423042a872a3a4317231a03140314321423087a371a3a0625062a632a132))).map Grid.toRows)
private def box5148_14_gram18_run0 : Option (Grid 12) := box5148_14_gram18_run0Rows.map Grid.ofRows
private theorem box5148_14_gram18_run0_eq : (box5148_14_gram16_right.bind (run row5148Orientation.signs 8 0x5362652142305120514240314321ba704230ba73b063b37240314321423042a872a3a4317231a03140314321423087a371a3a0625062a632a132)) = box5148_14_gram18_run0 := by decide +kernel

private def box5148_14_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram18_run0.bind (run row5148Orientation.signs 8 0x5362652142305120514240314321ba704230ba73b063b37240314321423042a872a3a4317231a0314031))).map Grid.toRows)
private def box5148_14_gram18_run8 : Option (Grid 12) := box5148_14_gram18_run8Rows.map Grid.ofRows
private theorem box5148_14_gram18_run8_eq : (box5148_14_gram18_run0.bind (run row5148Orientation.signs 8 0x5362652142305120514240314321ba704230ba73b063b37240314321423042a872a3a4317231a0314031)) = box5148_14_gram18_run8 := by decide +kernel

private def box5148_14_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram18_run8.bind (run row5148Orientation.signs 8 0x5362652142305120514240314321ba704230ba73b063b3724031))).map Grid.toRows)
private def box5148_14_gram18_run16 : Option (Grid 12) := box5148_14_gram18_run16Rows.map Grid.ofRows
private theorem box5148_14_gram18_run16_eq : (box5148_14_gram18_run8.bind (run row5148Orientation.signs 8 0x5362652142305120514240314321ba704230ba73b063b3724031)) = box5148_14_gram18_run16 := by decide +kernel

private def box5148_14_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram18_run16.bind (run row5148Orientation.signs 5 0x53626521423051205142))).map Grid.toRows)
private def box5148_14_gram18_run24 : Option (Grid 12) := box5148_14_gram18_run24Rows.map Grid.ofRows
private theorem box5148_14_gram18_run24_eq : (box5148_14_gram18_run16.bind (run row5148Orientation.signs 5 0x53626521423051205142)) = box5148_14_gram18_run24 := by decide +kernel

private theorem box5148_14_gram18_run : box5148_14_gram16_right.bind (run row5148Orientation.signs 29 0x5362652142305120514240314321ba704230ba73b063b37240314321423042a872a3a4317231a03140314321423087a371a3a0625062a632a132) = box5148_14_gram18_run24 :=
  run_from_eq row5148Orientation.signs 8 21 0x5362652142305120514240314321ba704230ba73b063b37240314321423042a872a3a4317231a03140314321423087a371a3a0625062a632a132 box5148_14_gram18_run0_eq (run_from_eq row5148Orientation.signs 8 13 0x5362652142305120514240314321ba704230ba73b063b37240314321423042a872a3a4317231a0314031 box5148_14_gram18_run8_eq (run_from_eq row5148Orientation.signs 8 5 0x5362652142305120514240314321ba704230ba73b063b3724031 box5148_14_gram18_run16_eq (box5148_14_gram18_run24_eq)))

private def box5148_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram18_run24 0 0 2 10 (141622774436082) false).map Grid.toRows)
private def box5148_14_gram18_left : Option (Grid 12) := box5148_14_gram18_leftRows.map Grid.ofRows
private theorem box5148_14_gram18_left_eq : splitChild? row5148Orientation.signs box5148_14_gram18_run24 0 0 2 10 (141622774436082) false = box5148_14_gram18_left := by decide +kernel

private def box5148_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram18_run24 0 0 2 10 (141622774436082) true).map Grid.toRows)
private def box5148_14_gram18_right : Option (Grid 12) := box5148_14_gram18_rightRows.map Grid.ofRows
private theorem box5148_14_gram18_right_eq : splitChild? row5148Orientation.signs box5148_14_gram18_run24 0 0 2 10 (141622774436082) true = box5148_14_gram18_right := by decide +kernel

private def box5148_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram18_left.bind (run row5148Orientation.signs 4 0xba73b3a2ba32a321))).map Grid.toRows)
private def box5148_14_gram19_run0 : Option (Grid 12) := box5148_14_gram19_run0Rows.map Grid.ofRows
private theorem box5148_14_gram19_run0_eq : (box5148_14_gram18_left.bind (run row5148Orientation.signs 4 0xba73b3a2ba32a321)) = box5148_14_gram19_run0 := by decide +kernel

private theorem box5148_14_gram19_run : box5148_14_gram18_left.bind (run row5148Orientation.signs 4 0xba73b3a2ba32a321) = box5148_14_gram19_run0 :=
  box5148_14_gram19_run0_eq

def box5148_14_gram19 : Tree 12 := .close 4 0xba73b3a2ba32a321
private theorem box5148_14_gram19_checked : box5148_14_gram19.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box5148_14_gram19_run (by decide +kernel)

private def box5148_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram18_right.bind (run row5148Orientation.signs 8 0x312032a772a5754354a2a432432174a0a430423053a742a340a3a48374837532a432a0314031432142a872a353a2a132a032))).map Grid.toRows)
private def box5148_14_gram20_run0 : Option (Grid 12) := box5148_14_gram20_run0Rows.map Grid.ofRows
private theorem box5148_14_gram20_run0_eq : (box5148_14_gram18_right.bind (run row5148Orientation.signs 8 0x312032a772a5754354a2a432432174a0a430423053a742a340a3a48374837532a432a0314031432142a872a353a2a132a032)) = box5148_14_gram20_run0 := by decide +kernel

private def box5148_14_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram20_run0.bind (run row5148Orientation.signs 8 0x312032a772a5754354a2a432432174a0a430423053a742a340a3a48374837532a432))).map Grid.toRows)
private def box5148_14_gram20_run8 : Option (Grid 12) := box5148_14_gram20_run8Rows.map Grid.ofRows
private theorem box5148_14_gram20_run8_eq : (box5148_14_gram20_run0.bind (run row5148Orientation.signs 8 0x312032a772a5754354a2a432432174a0a430423053a742a340a3a48374837532a432)) = box5148_14_gram20_run8 := by decide +kernel

private def box5148_14_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram20_run8.bind (run row5148Orientation.signs 8 0x312032a772a5754354a2a432432174a0a430))).map Grid.toRows)
private def box5148_14_gram20_run16 : Option (Grid 12) := box5148_14_gram20_run16Rows.map Grid.ofRows
private theorem box5148_14_gram20_run16_eq : (box5148_14_gram20_run8.bind (run row5148Orientation.signs 8 0x312032a772a5754354a2a432432174a0a430)) = box5148_14_gram20_run16 := by decide +kernel

private def box5148_14_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram20_run16.bind (run row5148Orientation.signs 1 0x3120))).map Grid.toRows)
private def box5148_14_gram20_run24 : Option (Grid 12) := box5148_14_gram20_run24Rows.map Grid.ofRows
private theorem box5148_14_gram20_run24_eq : (box5148_14_gram20_run16.bind (run row5148Orientation.signs 1 0x3120)) = box5148_14_gram20_run24 := by decide +kernel

private theorem box5148_14_gram20_run : box5148_14_gram18_right.bind (run row5148Orientation.signs 25 0x312032a772a5754354a2a432432174a0a430423053a742a340a3a48374837532a432a0314031432142a872a353a2a132a032) = box5148_14_gram20_run24 :=
  run_from_eq row5148Orientation.signs 8 17 0x312032a772a5754354a2a432432174a0a430423053a742a340a3a48374837532a432a0314031432142a872a353a2a132a032 box5148_14_gram20_run0_eq (run_from_eq row5148Orientation.signs 8 9 0x312032a772a5754354a2a432432174a0a430423053a742a340a3a48374837532a432 box5148_14_gram20_run8_eq (run_from_eq row5148Orientation.signs 8 1 0x312032a772a5754354a2a432432174a0a430 box5148_14_gram20_run16_eq (box5148_14_gram20_run24_eq)))

def box5148_14_gram20 : Tree 12 := .close 25 0x312032a772a5754354a2a432432174a0a430423053a742a340a3a48374837532a432a0314031432142a872a353a2a132a032
private theorem box5148_14_gram20_checked : box5148_14_gram20.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box5148_14_gram20_run (by decide +kernel)

def box5148_14_gram18 : Tree 12 := .split 29 0x5362652142305120514240314321ba704230ba73b063b37240314321423042a872a3a4317231a03140314321423087a371a3a0625062a632a132 2 10 (141622774436082) box5148_14_gram19 box5148_14_gram20
private theorem box5148_14_gram18_checked : box5148_14_gram18.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box5148_14_gram18_run box5148_14_gram18_left_eq box5148_14_gram18_right_eq box5148_14_gram19_checked box5148_14_gram20_checked

def box5148_14_gram16 : Tree 12 := .split 18 0x213042103210826365a240314321723021304210321042a8826360324031213032102130 3 10 (-112293668944570) box5148_14_gram17 box5148_14_gram18
private theorem box5148_14_gram16_checked : box5148_14_gram16.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box5148_14_gram16_run box5148_14_gram16_left_eq box5148_14_gram16_right_eq box5148_14_gram17_checked box5148_14_gram18_checked

def box5148_14_gram12 : Tree 12 := .split 1 0xa162 2 3 (87413832796539) box5148_14_gram13 box5148_14_gram16
private theorem box5148_14_gram12_checked : box5148_14_gram12.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box5148_14_gram12_run box5148_14_gram12_left_eq box5148_14_gram12_right_eq box5148_14_gram13_checked box5148_14_gram16_checked

private def box5148_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram11_right.bind (run row5148Orientation.signs 1 0xa652))).map Grid.toRows)
private def box5148_14_gram21_run0 : Option (Grid 12) := box5148_14_gram21_run0Rows.map Grid.ofRows
private theorem box5148_14_gram21_run0_eq : (box5148_14_gram11_right.bind (run row5148Orientation.signs 1 0xa652)) = box5148_14_gram21_run0 := by decide +kernel

private theorem box5148_14_gram21_run : box5148_14_gram11_right.bind (run row5148Orientation.signs 1 0xa652) = box5148_14_gram21_run0 :=
  box5148_14_gram21_run0_eq

private def box5148_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram21_run0 0 0 2 3 (87413832796539) false).map Grid.toRows)
private def box5148_14_gram21_left : Option (Grid 12) := box5148_14_gram21_leftRows.map Grid.ofRows
private theorem box5148_14_gram21_left_eq : splitChild? row5148Orientation.signs box5148_14_gram21_run0 0 0 2 3 (87413832796539) false = box5148_14_gram21_left := by decide +kernel

private def box5148_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram21_run0 0 0 2 3 (87413832796539) true).map Grid.toRows)
private def box5148_14_gram21_right : Option (Grid 12) := box5148_14_gram21_rightRows.map Grid.ofRows
private theorem box5148_14_gram21_right_eq : splitChild? row5148Orientation.signs box5148_14_gram21_run0 0 0 2 3 (87413832796539) true = box5148_14_gram21_right := by decide +kernel

private def box5148_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram21_left.bind (run row5148Orientation.signs 8 0x60323261613021308263806260323261613021308263603232612130))).map Grid.toRows)
private def box5148_14_gram22_run0 : Option (Grid 12) := box5148_14_gram22_run0Rows.map Grid.ofRows
private theorem box5148_14_gram22_run0_eq : (box5148_14_gram21_left.bind (run row5148Orientation.signs 8 0x60323261613021308263806260323261613021308263603232612130)) = box5148_14_gram22_run0 := by decide +kernel

private def box5148_14_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram22_run0.bind (run row5148Orientation.signs 6 0x603232616130213082638062))).map Grid.toRows)
private def box5148_14_gram22_run8 : Option (Grid 12) := box5148_14_gram22_run8Rows.map Grid.ofRows
private theorem box5148_14_gram22_run8_eq : (box5148_14_gram22_run0.bind (run row5148Orientation.signs 6 0x603232616130213082638062)) = box5148_14_gram22_run8 := by decide +kernel

private theorem box5148_14_gram22_run : box5148_14_gram21_left.bind (run row5148Orientation.signs 14 0x60323261613021308263806260323261613021308263603232612130) = box5148_14_gram22_run8 :=
  run_from_eq row5148Orientation.signs 8 6 0x60323261613021308263806260323261613021308263603232612130 box5148_14_gram22_run0_eq (box5148_14_gram22_run8_eq)

private def box5148_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram22_run8 0 0 3 10 (-112293668944570) false).map Grid.toRows)
private def box5148_14_gram22_left : Option (Grid 12) := box5148_14_gram22_leftRows.map Grid.ofRows
private theorem box5148_14_gram22_left_eq : splitChild? row5148Orientation.signs box5148_14_gram22_run8 0 0 3 10 (-112293668944570) false = box5148_14_gram22_left := by decide +kernel

private def box5148_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram22_run8 0 0 3 10 (-112293668944570) true).map Grid.toRows)
private def box5148_14_gram22_right : Option (Grid 12) := box5148_14_gram22_rightRows.map Grid.ofRows
private theorem box5148_14_gram22_right_eq : splitChild? row5148Orientation.signs box5148_14_gram22_run8 0 0 3 10 (-112293668944570) true = box5148_14_gram22_right := by decide +kernel

private def box5148_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram22_left.bind (run row5148Orientation.signs 8 0x60525032653053a853a7a38787a375835083804353625062853240314321423053a7a387428340834031432175804283708385a265a280625062432142a887a3a683826383a7a38787a3a48365a2a632))).map Grid.toRows)
private def box5148_14_gram23_run0 : Option (Grid 12) := box5148_14_gram23_run0Rows.map Grid.ofRows
private theorem box5148_14_gram23_run0_eq : (box5148_14_gram22_left.bind (run row5148Orientation.signs 8 0x60525032653053a853a7a38787a375835083804353625062853240314321423053a7a387428340834031432175804283708385a265a280625062432142a887a3a683826383a7a38787a3a48365a2a632)) = box5148_14_gram23_run0 := by decide +kernel

private def box5148_14_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram23_run0.bind (run row5148Orientation.signs 8 0x60525032653053a853a7a38787a375835083804353625062853240314321423053a7a387428340834031432175804283708385a265a280625062432142a887a3))).map Grid.toRows)
private def box5148_14_gram23_run8 : Option (Grid 12) := box5148_14_gram23_run8Rows.map Grid.ofRows
private theorem box5148_14_gram23_run8_eq : (box5148_14_gram23_run0.bind (run row5148Orientation.signs 8 0x60525032653053a853a7a38787a375835083804353625062853240314321423053a7a387428340834031432175804283708385a265a280625062432142a887a3)) = box5148_14_gram23_run8 := by decide +kernel

private def box5148_14_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram23_run8.bind (run row5148Orientation.signs 8 0x60525032653053a853a7a38787a375835083804353625062853240314321423053a7a387428340834031432175804283))).map Grid.toRows)
private def box5148_14_gram23_run16 : Option (Grid 12) := box5148_14_gram23_run16Rows.map Grid.ofRows
private theorem box5148_14_gram23_run16_eq : (box5148_14_gram23_run8.bind (run row5148Orientation.signs 8 0x60525032653053a853a7a38787a375835083804353625062853240314321423053a7a387428340834031432175804283)) = box5148_14_gram23_run16 := by decide +kernel

private def box5148_14_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram23_run16.bind (run row5148Orientation.signs 8 0x60525032653053a853a7a38787a3758350838043536250628532403143214230))).map Grid.toRows)
private def box5148_14_gram23_run24 : Option (Grid 12) := box5148_14_gram23_run24Rows.map Grid.ofRows
private theorem box5148_14_gram23_run24_eq : (box5148_14_gram23_run16.bind (run row5148Orientation.signs 8 0x60525032653053a853a7a38787a3758350838043536250628532403143214230)) = box5148_14_gram23_run24 := by decide +kernel

private def box5148_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram23_run24.bind (run row5148Orientation.signs 8 0x60525032653053a853a7a38787a37583))).map Grid.toRows)
private def box5148_14_gram23_run32 : Option (Grid 12) := box5148_14_gram23_run32Rows.map Grid.ofRows
private theorem box5148_14_gram23_run32_eq : (box5148_14_gram23_run24.bind (run row5148Orientation.signs 8 0x60525032653053a853a7a38787a37583)) = box5148_14_gram23_run32 := by decide +kernel

private theorem box5148_14_gram23_run : box5148_14_gram22_left.bind (run row5148Orientation.signs 40 0x60525032653053a853a7a38787a375835083804353625062853240314321423053a7a387428340834031432175804283708385a265a280625062432142a887a3a683826383a7a38787a3a48365a2a632) = box5148_14_gram23_run32 :=
  run_from_eq row5148Orientation.signs 8 32 0x60525032653053a853a7a38787a375835083804353625062853240314321423053a7a387428340834031432175804283708385a265a280625062432142a887a3a683826383a7a38787a3a48365a2a632 box5148_14_gram23_run0_eq (run_from_eq row5148Orientation.signs 8 24 0x60525032653053a853a7a38787a375835083804353625062853240314321423053a7a387428340834031432175804283708385a265a280625062432142a887a3 box5148_14_gram23_run8_eq (run_from_eq row5148Orientation.signs 8 16 0x60525032653053a853a7a38787a375835083804353625062853240314321423053a7a387428340834031432175804283 box5148_14_gram23_run16_eq (run_from_eq row5148Orientation.signs 8 8 0x60525032653053a853a7a38787a3758350838043536250628532403143214230 box5148_14_gram23_run24_eq (box5148_14_gram23_run32_eq))))

def box5148_14_gram23 : Tree 12 := .close 40 0x60525032653053a853a7a38787a375835083804353625062853240314321423053a7a387428340834031432175804283708385a265a280625062432142a887a3a683826383a7a38787a3a48365a2a632
private theorem box5148_14_gram23_checked : box5148_14_gram23.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box5148_14_gram23_run (by decide +kernel)

private def box5148_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram22_right.bind (run row5148Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box5148_14_gram24_run0 : Option (Grid 12) := box5148_14_gram24_run0Rows.map Grid.ofRows
private theorem box5148_14_gram24_run0_eq : (box5148_14_gram22_right.bind (run row5148Orientation.signs 1 0x87a3)) = box5148_14_gram24_run0 := by decide +kernel

private theorem box5148_14_gram24_run : box5148_14_gram22_right.bind (run row5148Orientation.signs 1 0x87a3) = box5148_14_gram24_run0 :=
  box5148_14_gram24_run0_eq

private def box5148_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram24_run0 0 0 2 10 (186760539307031) false).map Grid.toRows)
private def box5148_14_gram24_left : Option (Grid 12) := box5148_14_gram24_leftRows.map Grid.ofRows
private theorem box5148_14_gram24_left_eq : splitChild? row5148Orientation.signs box5148_14_gram24_run0 0 0 2 10 (186760539307031) false = box5148_14_gram24_left := by decide +kernel

private def box5148_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram24_run0 0 0 2 10 (186760539307031) true).map Grid.toRows)
private def box5148_14_gram24_right : Option (Grid 12) := box5148_14_gram24_rightRows.map Grid.ofRows
private theorem box5148_14_gram24_right_eq : splitChild? row5148Orientation.signs box5148_14_gram24_run0 0 0 2 10 (186760539307031) true = box5148_14_gram24_right := by decide +kernel

private def box5148_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram24_left.bind (run row5148Orientation.signs 8 0xa53253a7758085a385a253a253a732a58263758053a785a2806250626032758032a5826365a253a280625062a632603232a553a7758053a25362506285a265a2a632))).map Grid.toRows)
private def box5148_14_gram25_run0 : Option (Grid 12) := box5148_14_gram25_run0Rows.map Grid.ofRows
private theorem box5148_14_gram25_run0_eq : (box5148_14_gram24_left.bind (run row5148Orientation.signs 8 0xa53253a7758085a385a253a253a732a58263758053a785a2806250626032758032a5826365a253a280625062a632603232a553a7758053a25362506285a265a2a632)) = box5148_14_gram25_run0 := by decide +kernel

private def box5148_14_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram25_run0.bind (run row5148Orientation.signs 8 0xa53253a7758085a385a253a253a732a58263758053a785a2806250626032758032a5826365a253a280625062a632603232a5))).map Grid.toRows)
private def box5148_14_gram25_run8 : Option (Grid 12) := box5148_14_gram25_run8Rows.map Grid.ofRows
private theorem box5148_14_gram25_run8_eq : (box5148_14_gram25_run0.bind (run row5148Orientation.signs 8 0xa53253a7758085a385a253a253a732a58263758053a785a2806250626032758032a5826365a253a280625062a632603232a5)) = box5148_14_gram25_run8 := by decide +kernel

private def box5148_14_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram25_run8.bind (run row5148Orientation.signs 8 0xa53253a7758085a385a253a253a732a58263758053a785a2806250626032758032a5))).map Grid.toRows)
private def box5148_14_gram25_run16 : Option (Grid 12) := box5148_14_gram25_run16Rows.map Grid.ofRows
private theorem box5148_14_gram25_run16_eq : (box5148_14_gram25_run8.bind (run row5148Orientation.signs 8 0xa53253a7758085a385a253a253a732a58263758053a785a2806250626032758032a5)) = box5148_14_gram25_run16 := by decide +kernel

private def box5148_14_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram25_run16.bind (run row5148Orientation.signs 8 0xa53253a7758085a385a253a253a732a58263))).map Grid.toRows)
private def box5148_14_gram25_run24 : Option (Grid 12) := box5148_14_gram25_run24Rows.map Grid.ofRows
private theorem box5148_14_gram25_run24_eq : (box5148_14_gram25_run16.bind (run row5148Orientation.signs 8 0xa53253a7758085a385a253a253a732a58263)) = box5148_14_gram25_run24 := by decide +kernel

private def box5148_14_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram25_run24.bind (run row5148Orientation.signs 1 0xa532))).map Grid.toRows)
private def box5148_14_gram25_run32 : Option (Grid 12) := box5148_14_gram25_run32Rows.map Grid.ofRows
private theorem box5148_14_gram25_run32_eq : (box5148_14_gram25_run24.bind (run row5148Orientation.signs 1 0xa532)) = box5148_14_gram25_run32 := by decide +kernel

private theorem box5148_14_gram25_run : box5148_14_gram24_left.bind (run row5148Orientation.signs 33 0xa53253a7758085a385a253a253a732a58263758053a785a2806250626032758032a5826365a253a280625062a632603232a553a7758053a25362506285a265a2a632) = box5148_14_gram25_run32 :=
  run_from_eq row5148Orientation.signs 8 25 0xa53253a7758085a385a253a253a732a58263758053a785a2806250626032758032a5826365a253a280625062a632603232a553a7758053a25362506285a265a2a632 box5148_14_gram25_run0_eq (run_from_eq row5148Orientation.signs 8 17 0xa53253a7758085a385a253a253a732a58263758053a785a2806250626032758032a5826365a253a280625062a632603232a5 box5148_14_gram25_run8_eq (run_from_eq row5148Orientation.signs 8 9 0xa53253a7758085a385a253a253a732a58263758053a785a2806250626032758032a5 box5148_14_gram25_run16_eq (run_from_eq row5148Orientation.signs 8 1 0xa53253a7758085a385a253a253a732a58263 box5148_14_gram25_run24_eq (box5148_14_gram25_run32_eq))))

def box5148_14_gram25 : Tree 12 := .close 33 0xa53253a7758085a385a253a253a732a58263758053a785a2806250626032758032a5826365a253a280625062a632603232a553a7758053a25362506285a265a2a632
private theorem box5148_14_gram25_checked : box5148_14_gram25.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box5148_14_gram25_run (by decide +kernel)

private def box5148_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram24_right.bind (run row5148Orientation.signs 4 0x85a265a2a652a632))).map Grid.toRows)
private def box5148_14_gram26_run0 : Option (Grid 12) := box5148_14_gram26_run0Rows.map Grid.ofRows
private theorem box5148_14_gram26_run0_eq : (box5148_14_gram24_right.bind (run row5148Orientation.signs 4 0x85a265a2a652a632)) = box5148_14_gram26_run0 := by decide +kernel

private theorem box5148_14_gram26_run : box5148_14_gram24_right.bind (run row5148Orientation.signs 4 0x85a265a2a652a632) = box5148_14_gram26_run0 :=
  box5148_14_gram26_run0_eq

private def box5148_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram26_run0 0 0 2 3 (72208355562491) false).map Grid.toRows)
private def box5148_14_gram26_left : Option (Grid 12) := box5148_14_gram26_leftRows.map Grid.ofRows
private theorem box5148_14_gram26_left_eq : splitChild? row5148Orientation.signs box5148_14_gram26_run0 0 0 2 3 (72208355562491) false = box5148_14_gram26_left := by decide +kernel

private def box5148_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram26_run0 0 0 2 3 (72208355562491) true).map Grid.toRows)
private def box5148_14_gram26_right : Option (Grid 12) := box5148_14_gram26_rightRows.map Grid.ofRows
private theorem box5148_14_gram26_right_eq : splitChild? row5148Orientation.signs box5148_14_gram26_run0 0 0 2 3 (72208355562491) true = box5148_14_gram26_right := by decide +kernel

private def box5148_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram26_left.bind (run row5148Orientation.signs 2 0x32102163))).map Grid.toRows)
private def box5148_14_gram27_run0 : Option (Grid 12) := box5148_14_gram27_run0Rows.map Grid.ofRows
private theorem box5148_14_gram27_run0_eq : (box5148_14_gram26_left.bind (run row5148Orientation.signs 2 0x32102163)) = box5148_14_gram27_run0 := by decide +kernel

private theorem box5148_14_gram27_run : box5148_14_gram26_left.bind (run row5148Orientation.signs 2 0x32102163) = box5148_14_gram27_run0 :=
  box5148_14_gram27_run0_eq

def box5148_14_gram27 : Tree 12 := .close 2 0x32102163
private theorem box5148_14_gram27_checked : box5148_14_gram27.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box5148_14_gram27_run (by decide +kernel)

private def box5148_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram26_right.bind (run row5148Orientation.signs 8 0x1063615251325320512053a75063536250626532758053a785a253628062506265327580825353625062653253a753628062758082638063506260322130))).map Grid.toRows)
private def box5148_14_gram28_run0 : Option (Grid 12) := box5148_14_gram28_run0Rows.map Grid.ofRows
private theorem box5148_14_gram28_run0_eq : (box5148_14_gram26_right.bind (run row5148Orientation.signs 8 0x1063615251325320512053a75063536250626532758053a785a253628062506265327580825353625062653253a753628062758082638063506260322130)) = box5148_14_gram28_run0 := by decide +kernel

private def box5148_14_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram28_run0.bind (run row5148Orientation.signs 8 0x1063615251325320512053a75063536250626532758053a785a253628062506265327580825353625062653253a7))).map Grid.toRows)
private def box5148_14_gram28_run8 : Option (Grid 12) := box5148_14_gram28_run8Rows.map Grid.ofRows
private theorem box5148_14_gram28_run8_eq : (box5148_14_gram28_run0.bind (run row5148Orientation.signs 8 0x1063615251325320512053a75063536250626532758053a785a253628062506265327580825353625062653253a7)) = box5148_14_gram28_run8 := by decide +kernel

private def box5148_14_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram28_run8.bind (run row5148Orientation.signs 8 0x1063615251325320512053a75063536250626532758053a785a253628062))).map Grid.toRows)
private def box5148_14_gram28_run16 : Option (Grid 12) := box5148_14_gram28_run16Rows.map Grid.ofRows
private theorem box5148_14_gram28_run16_eq : (box5148_14_gram28_run8.bind (run row5148Orientation.signs 8 0x1063615251325320512053a75063536250626532758053a785a253628062)) = box5148_14_gram28_run16 := by decide +kernel

private def box5148_14_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram28_run16.bind (run row5148Orientation.signs 7 0x1063615251325320512053a75063))).map Grid.toRows)
private def box5148_14_gram28_run24 : Option (Grid 12) := box5148_14_gram28_run24Rows.map Grid.ofRows
private theorem box5148_14_gram28_run24_eq : (box5148_14_gram28_run16.bind (run row5148Orientation.signs 7 0x1063615251325320512053a75063)) = box5148_14_gram28_run24 := by decide +kernel

private theorem box5148_14_gram28_run : box5148_14_gram26_right.bind (run row5148Orientation.signs 31 0x1063615251325320512053a75063536250626532758053a785a253628062506265327580825353625062653253a753628062758082638063506260322130) = box5148_14_gram28_run24 :=
  run_from_eq row5148Orientation.signs 8 23 0x1063615251325320512053a75063536250626532758053a785a253628062506265327580825353625062653253a753628062758082638063506260322130 box5148_14_gram28_run0_eq (run_from_eq row5148Orientation.signs 8 15 0x1063615251325320512053a75063536250626532758053a785a253628062506265327580825353625062653253a7 box5148_14_gram28_run8_eq (run_from_eq row5148Orientation.signs 8 7 0x1063615251325320512053a75063536250626532758053a785a253628062 box5148_14_gram28_run16_eq (box5148_14_gram28_run24_eq)))

def box5148_14_gram28 : Tree 12 := .close 31 0x1063615251325320512053a75063536250626532758053a785a253628062506265327580825353625062653253a753628062758082638063506260322130
private theorem box5148_14_gram28_checked : box5148_14_gram28.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box5148_14_gram28_run (by decide +kernel)

def box5148_14_gram26 : Tree 12 := .split 4 0x85a265a2a652a632 2 3 (72208355562491) box5148_14_gram27 box5148_14_gram28
private theorem box5148_14_gram26_checked : box5148_14_gram26.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box5148_14_gram26_run box5148_14_gram26_left_eq box5148_14_gram26_right_eq box5148_14_gram27_checked box5148_14_gram28_checked

def box5148_14_gram24 : Tree 12 := .split 1 0x87a3 2 10 (186760539307031) box5148_14_gram25 box5148_14_gram26
private theorem box5148_14_gram24_checked : box5148_14_gram24.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box5148_14_gram24_run box5148_14_gram24_left_eq box5148_14_gram24_right_eq box5148_14_gram25_checked box5148_14_gram26_checked

def box5148_14_gram22 : Tree 12 := .split 14 0x60323261613021308263806260323261613021308263603232612130 3 10 (-112293668944570) box5148_14_gram23 box5148_14_gram24
private theorem box5148_14_gram22_checked : box5148_14_gram22.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box5148_14_gram22_run box5148_14_gram22_left_eq box5148_14_gram22_right_eq box5148_14_gram23_checked box5148_14_gram24_checked

private def box5148_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram21_right.bind (run row5148Orientation.signs 8 0x3210603221303210826361322130321021303210213032102130))).map Grid.toRows)
private def box5148_14_gram29_run0 : Option (Grid 12) := box5148_14_gram29_run0Rows.map Grid.ofRows
private theorem box5148_14_gram29_run0_eq : (box5148_14_gram21_right.bind (run row5148Orientation.signs 8 0x3210603221303210826361322130321021303210213032102130)) = box5148_14_gram29_run0 := by decide +kernel

private def box5148_14_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram29_run0.bind (run row5148Orientation.signs 5 0x32106032213032108263))).map Grid.toRows)
private def box5148_14_gram29_run8 : Option (Grid 12) := box5148_14_gram29_run8Rows.map Grid.ofRows
private theorem box5148_14_gram29_run8_eq : (box5148_14_gram29_run0.bind (run row5148Orientation.signs 5 0x32106032213032108263)) = box5148_14_gram29_run8 := by decide +kernel

private theorem box5148_14_gram29_run : box5148_14_gram21_right.bind (run row5148Orientation.signs 13 0x3210603221303210826361322130321021303210213032102130) = box5148_14_gram29_run8 :=
  run_from_eq row5148Orientation.signs 8 5 0x3210603221303210826361322130321021303210213032102130 box5148_14_gram29_run0_eq (box5148_14_gram29_run8_eq)

private def box5148_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram29_run8 0 0 3 10 (-112293668944570) false).map Grid.toRows)
private def box5148_14_gram29_left : Option (Grid 12) := box5148_14_gram29_leftRows.map Grid.ofRows
private theorem box5148_14_gram29_left_eq : splitChild? row5148Orientation.signs box5148_14_gram29_run8 0 0 3 10 (-112293668944570) false = box5148_14_gram29_left := by decide +kernel

private def box5148_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram29_run8 0 0 3 10 (-112293668944570) true).map Grid.toRows)
private def box5148_14_gram29_right : Option (Grid 12) := box5148_14_gram29_rightRows.map Grid.ofRows
private theorem box5148_14_gram29_right_eq : splitChild? row5148Orientation.signs box5148_14_gram29_run8 0 0 3 10 (-112293668944570) true = box5148_14_gram29_right := by decide +kernel

private def box5148_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram29_left.bind (run row5148Orientation.signs 8 0x21862163615381436152513243214230532053a750a7a38787a375834283a08370838543804385625362806240316521432182304230512053a7a38775a487a374a354a3a4837483428380435362506253425142a032403143214230a38787a3428365a2806240314321423042a8a38787a3a683826340314321421042a883a7a38787a382a3a4834031))).map Grid.toRows)
private def box5148_14_gram30_run0 : Option (Grid 12) := box5148_14_gram30_run0Rows.map Grid.ofRows
private theorem box5148_14_gram30_run0_eq : (box5148_14_gram29_left.bind (run row5148Orientation.signs 8 0x21862163615381436152513243214230532053a750a7a38787a375834283a08370838543804385625362806240316521432182304230512053a7a38775a487a374a354a3a4837483428380435362506253425142a032403143214230a38787a3428365a2806240314321423042a8a38787a3a683826340314321421042a883a7a38787a382a3a4834031)) = box5148_14_gram30_run0 := by decide +kernel

private def box5148_14_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram30_run0.bind (run row5148Orientation.signs 8 0x21862163615381436152513243214230532053a750a7a38787a375834283a08370838543804385625362806240316521432182304230512053a7a38775a487a374a354a3a4837483428380435362506253425142a032403143214230a38787a3428365a2806240314321423042a8a38787a3a683826340314321))).map Grid.toRows)
private def box5148_14_gram30_run8 : Option (Grid 12) := box5148_14_gram30_run8Rows.map Grid.ofRows
private theorem box5148_14_gram30_run8_eq : (box5148_14_gram30_run0.bind (run row5148Orientation.signs 8 0x21862163615381436152513243214230532053a750a7a38787a375834283a08370838543804385625362806240316521432182304230512053a7a38775a487a374a354a3a4837483428380435362506253425142a032403143214230a38787a3428365a2806240314321423042a8a38787a3a683826340314321)) = box5148_14_gram30_run8 := by decide +kernel

private def box5148_14_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram30_run8.bind (run row5148Orientation.signs 8 0x21862163615381436152513243214230532053a750a7a38787a375834283a08370838543804385625362806240316521432182304230512053a7a38775a487a374a354a3a4837483428380435362506253425142a032403143214230a38787a3428365a2806240314321))).map Grid.toRows)
private def box5148_14_gram30_run16 : Option (Grid 12) := box5148_14_gram30_run16Rows.map Grid.ofRows
private theorem box5148_14_gram30_run16_eq : (box5148_14_gram30_run8.bind (run row5148Orientation.signs 8 0x21862163615381436152513243214230532053a750a7a38787a375834283a08370838543804385625362806240316521432182304230512053a7a38775a487a374a354a3a4837483428380435362506253425142a032403143214230a38787a3428365a2806240314321)) = box5148_14_gram30_run16 := by decide +kernel

private def box5148_14_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram30_run16.bind (run row5148Orientation.signs 8 0x21862163615381436152513243214230532053a750a7a38787a375834283a08370838543804385625362806240316521432182304230512053a7a38775a487a374a354a3a4837483428380435362506253425142a03240314321))).map Grid.toRows)
private def box5148_14_gram30_run24 : Option (Grid 12) := box5148_14_gram30_run24Rows.map Grid.ofRows
private theorem box5148_14_gram30_run24_eq : (box5148_14_gram30_run16.bind (run row5148Orientation.signs 8 0x21862163615381436152513243214230532053a750a7a38787a375834283a08370838543804385625362806240316521432182304230512053a7a38775a487a374a354a3a4837483428380435362506253425142a03240314321)) = box5148_14_gram30_run24 := by decide +kernel

private def box5148_14_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram30_run24.bind (run row5148Orientation.signs 8 0x21862163615381436152513243214230532053a750a7a38787a375834283a08370838543804385625362806240316521432182304230512053a7a38775a487a374a354a3a48374834283))).map Grid.toRows)
private def box5148_14_gram30_run32 : Option (Grid 12) := box5148_14_gram30_run32Rows.map Grid.ofRows
private theorem box5148_14_gram30_run32_eq : (box5148_14_gram30_run24.bind (run row5148Orientation.signs 8 0x21862163615381436152513243214230532053a750a7a38787a375834283a08370838543804385625362806240316521432182304230512053a7a38775a487a374a354a3a48374834283)) = box5148_14_gram30_run32 := by decide +kernel

private def box5148_14_gram30_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram30_run32.bind (run row5148Orientation.signs 8 0x21862163615381436152513243214230532053a750a7a38787a375834283a08370838543804385625362806240316521432182304230512053a7))).map Grid.toRows)
private def box5148_14_gram30_run40 : Option (Grid 12) := box5148_14_gram30_run40Rows.map Grid.ofRows
private theorem box5148_14_gram30_run40_eq : (box5148_14_gram30_run32.bind (run row5148Orientation.signs 8 0x21862163615381436152513243214230532053a750a7a38787a375834283a08370838543804385625362806240316521432182304230512053a7)) = box5148_14_gram30_run40 := by decide +kernel

private def box5148_14_gram30_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram30_run40.bind (run row5148Orientation.signs 8 0x21862163615381436152513243214230532053a750a7a38787a375834283a08370838543804385625362))).map Grid.toRows)
private def box5148_14_gram30_run48 : Option (Grid 12) := box5148_14_gram30_run48Rows.map Grid.ofRows
private theorem box5148_14_gram30_run48_eq : (box5148_14_gram30_run40.bind (run row5148Orientation.signs 8 0x21862163615381436152513243214230532053a750a7a38787a375834283a08370838543804385625362)) = box5148_14_gram30_run48 := by decide +kernel

private def box5148_14_gram30_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram30_run48.bind (run row5148Orientation.signs 8 0x21862163615381436152513243214230532053a750a7a38787a3))).map Grid.toRows)
private def box5148_14_gram30_run56 : Option (Grid 12) := box5148_14_gram30_run56Rows.map Grid.ofRows
private theorem box5148_14_gram30_run56_eq : (box5148_14_gram30_run48.bind (run row5148Orientation.signs 8 0x21862163615381436152513243214230532053a750a7a38787a3)) = box5148_14_gram30_run56 := by decide +kernel

private def box5148_14_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram30_run56.bind (run row5148Orientation.signs 5 0x21862163615381436152))).map Grid.toRows)
private def box5148_14_gram30_run64 : Option (Grid 12) := box5148_14_gram30_run64Rows.map Grid.ofRows
private theorem box5148_14_gram30_run64_eq : (box5148_14_gram30_run56.bind (run row5148Orientation.signs 5 0x21862163615381436152)) = box5148_14_gram30_run64 := by decide +kernel

private theorem box5148_14_gram30_run : box5148_14_gram29_left.bind (run row5148Orientation.signs 69 0x21862163615381436152513243214230532053a750a7a38787a375834283a08370838543804385625362806240316521432182304230512053a7a38775a487a374a354a3a4837483428380435362506253425142a032403143214230a38787a3428365a2806240314321423042a8a38787a3a683826340314321421042a883a7a38787a382a3a4834031) = box5148_14_gram30_run64 :=
  run_from_eq row5148Orientation.signs 8 61 0x21862163615381436152513243214230532053a750a7a38787a375834283a08370838543804385625362806240316521432182304230512053a7a38775a487a374a354a3a4837483428380435362506253425142a032403143214230a38787a3428365a2806240314321423042a8a38787a3a683826340314321421042a883a7a38787a382a3a4834031 box5148_14_gram30_run0_eq (run_from_eq row5148Orientation.signs 8 53 0x21862163615381436152513243214230532053a750a7a38787a375834283a08370838543804385625362806240316521432182304230512053a7a38775a487a374a354a3a4837483428380435362506253425142a032403143214230a38787a3428365a2806240314321423042a8a38787a3a683826340314321 box5148_14_gram30_run8_eq (run_from_eq row5148Orientation.signs 8 45 0x21862163615381436152513243214230532053a750a7a38787a375834283a08370838543804385625362806240316521432182304230512053a7a38775a487a374a354a3a4837483428380435362506253425142a032403143214230a38787a3428365a2806240314321 box5148_14_gram30_run16_eq (run_from_eq row5148Orientation.signs 8 37 0x21862163615381436152513243214230532053a750a7a38787a375834283a08370838543804385625362806240316521432182304230512053a7a38775a487a374a354a3a4837483428380435362506253425142a03240314321 box5148_14_gram30_run24_eq (run_from_eq row5148Orientation.signs 8 29 0x21862163615381436152513243214230532053a750a7a38787a375834283a08370838543804385625362806240316521432182304230512053a7a38775a487a374a354a3a48374834283 box5148_14_gram30_run32_eq (run_from_eq row5148Orientation.signs 8 21 0x21862163615381436152513243214230532053a750a7a38787a375834283a08370838543804385625362806240316521432182304230512053a7 box5148_14_gram30_run40_eq (run_from_eq row5148Orientation.signs 8 13 0x21862163615381436152513243214230532053a750a7a38787a375834283a08370838543804385625362 box5148_14_gram30_run48_eq (run_from_eq row5148Orientation.signs 8 5 0x21862163615381436152513243214230532053a750a7a38787a3 box5148_14_gram30_run56_eq (box5148_14_gram30_run64_eq))))))))

def box5148_14_gram30 : Tree 12 := .close 69 0x21862163615381436152513243214230532053a750a7a38787a375834283a08370838543804385625362806240316521432182304230512053a7a38775a487a374a354a3a4837483428380435362506253425142a032403143214230a38787a3428365a2806240314321423042a8a38787a3a683826340314321421042a883a7a38787a382a3a4834031
private theorem box5148_14_gram30_checked : box5148_14_gram30.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box5148_14_gram30_run (by decide +kernel)

private def box5148_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram29_right.bind (run row5148Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box5148_14_gram31_run0 : Option (Grid 12) := box5148_14_gram31_run0Rows.map Grid.ofRows
private theorem box5148_14_gram31_run0_eq : (box5148_14_gram29_right.bind (run row5148Orientation.signs 1 0x87a3)) = box5148_14_gram31_run0 := by decide +kernel

private theorem box5148_14_gram31_run : box5148_14_gram29_right.bind (run row5148Orientation.signs 1 0x87a3) = box5148_14_gram31_run0 :=
  box5148_14_gram31_run0_eq

private def box5148_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram31_run0 0 0 2 10 (186760539307031) false).map Grid.toRows)
private def box5148_14_gram31_left : Option (Grid 12) := box5148_14_gram31_leftRows.map Grid.ofRows
private theorem box5148_14_gram31_left_eq : splitChild? row5148Orientation.signs box5148_14_gram31_run0 0 0 2 10 (186760539307031) false = box5148_14_gram31_left := by decide +kernel

private def box5148_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram31_run0 0 0 2 10 (186760539307031) true).map Grid.toRows)
private def box5148_14_gram31_right : Option (Grid 12) := box5148_14_gram31_rightRows.map Grid.ofRows
private theorem box5148_14_gram31_right_eq : splitChild? row5148Orientation.signs box5148_14_gram31_run0 0 0 2 10 (186760539307031) true = box5148_14_gram31_right := by decide +kernel

private def box5148_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram31_left.bind (run row5148Orientation.signs 8 0x403143214230403143214210a132403142a8a162a632))).map Grid.toRows)
private def box5148_14_gram32_run0 : Option (Grid 12) := box5148_14_gram32_run0Rows.map Grid.ofRows
private theorem box5148_14_gram32_run0_eq : (box5148_14_gram31_left.bind (run row5148Orientation.signs 8 0x403143214230403143214210a132403142a8a162a632)) = box5148_14_gram32_run0 := by decide +kernel

private def box5148_14_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram32_run0.bind (run row5148Orientation.signs 3 0x403143214230))).map Grid.toRows)
private def box5148_14_gram32_run8 : Option (Grid 12) := box5148_14_gram32_run8Rows.map Grid.ofRows
private theorem box5148_14_gram32_run8_eq : (box5148_14_gram32_run0.bind (run row5148Orientation.signs 3 0x403143214230)) = box5148_14_gram32_run8 := by decide +kernel

private theorem box5148_14_gram32_run : box5148_14_gram31_left.bind (run row5148Orientation.signs 11 0x403143214230403143214210a132403142a8a162a632) = box5148_14_gram32_run8 :=
  run_from_eq row5148Orientation.signs 8 3 0x403143214230403143214210a132403142a8a162a632 box5148_14_gram32_run0_eq (box5148_14_gram32_run8_eq)

private def box5148_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram32_run8 0 0 3 10 (-99718656973712) false).map Grid.toRows)
private def box5148_14_gram32_left : Option (Grid 12) := box5148_14_gram32_leftRows.map Grid.ofRows
private theorem box5148_14_gram32_left_eq : splitChild? row5148Orientation.signs box5148_14_gram32_run8 0 0 3 10 (-99718656973712) false = box5148_14_gram32_left := by decide +kernel

private def box5148_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram32_run8 0 0 3 10 (-99718656973712) true).map Grid.toRows)
private def box5148_14_gram32_right : Option (Grid 12) := box5148_14_gram32_rightRows.map Grid.ofRows
private theorem box5148_14_gram32_right_eq : splitChild? row5148Orientation.signs box5148_14_gram32_run8 0 0 3 10 (-99718656973712) true = box5148_14_gram32_right := by decide +kernel

private def box5148_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram32_left.bind (run row5148Orientation.signs 8 0x2163615251325320512053a775835083853253a7758382437580423053a7807474a385a2403143217580423042a8807487a374a3a4837483824385a25362806250624031432142a883a787a382a3a48365a2a6324230))).map Grid.toRows)
private def box5148_14_gram33_run0 : Option (Grid 12) := box5148_14_gram33_run0Rows.map Grid.ofRows
private theorem box5148_14_gram33_run0_eq : (box5148_14_gram32_left.bind (run row5148Orientation.signs 8 0x2163615251325320512053a775835083853253a7758382437580423053a7807474a385a2403143217580423042a8807487a374a3a4837483824385a25362806250624031432142a883a787a382a3a48365a2a6324230)) = box5148_14_gram33_run0 := by decide +kernel

private def box5148_14_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram33_run0.bind (run row5148Orientation.signs 8 0x2163615251325320512053a775835083853253a7758382437580423053a7807474a385a2403143217580423042a8807487a374a3a4837483824385a253628062506240314321))).map Grid.toRows)
private def box5148_14_gram33_run8 : Option (Grid 12) := box5148_14_gram33_run8Rows.map Grid.ofRows
private theorem box5148_14_gram33_run8_eq : (box5148_14_gram33_run0.bind (run row5148Orientation.signs 8 0x2163615251325320512053a775835083853253a7758382437580423053a7807474a385a2403143217580423042a8807487a374a3a4837483824385a253628062506240314321)) = box5148_14_gram33_run8 := by decide +kernel

private def box5148_14_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram33_run8.bind (run row5148Orientation.signs 8 0x2163615251325320512053a775835083853253a7758382437580423053a7807474a385a2403143217580423042a8807487a374a3a483))).map Grid.toRows)
private def box5148_14_gram33_run16 : Option (Grid 12) := box5148_14_gram33_run16Rows.map Grid.ofRows
private theorem box5148_14_gram33_run16_eq : (box5148_14_gram33_run8.bind (run row5148Orientation.signs 8 0x2163615251325320512053a775835083853253a7758382437580423053a7807474a385a2403143217580423042a8807487a374a3a483)) = box5148_14_gram33_run16 := by decide +kernel

private def box5148_14_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram33_run16.bind (run row5148Orientation.signs 8 0x2163615251325320512053a775835083853253a7758382437580423053a7807474a385a24031))).map Grid.toRows)
private def box5148_14_gram33_run24 : Option (Grid 12) := box5148_14_gram33_run24Rows.map Grid.ofRows
private theorem box5148_14_gram33_run24_eq : (box5148_14_gram33_run16.bind (run row5148Orientation.signs 8 0x2163615251325320512053a775835083853253a7758382437580423053a7807474a385a24031)) = box5148_14_gram33_run24 := by decide +kernel

private def box5148_14_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram33_run24.bind (run row5148Orientation.signs 8 0x2163615251325320512053a775835083853253a77583))).map Grid.toRows)
private def box5148_14_gram33_run32 : Option (Grid 12) := box5148_14_gram33_run32Rows.map Grid.ofRows
private theorem box5148_14_gram33_run32_eq : (box5148_14_gram33_run24.bind (run row5148Orientation.signs 8 0x2163615251325320512053a775835083853253a77583)) = box5148_14_gram33_run32 := by decide +kernel

private def box5148_14_gram33_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram33_run32.bind (run row5148Orientation.signs 3 0x216361525132))).map Grid.toRows)
private def box5148_14_gram33_run40 : Option (Grid 12) := box5148_14_gram33_run40Rows.map Grid.ofRows
private theorem box5148_14_gram33_run40_eq : (box5148_14_gram33_run32.bind (run row5148Orientation.signs 3 0x216361525132)) = box5148_14_gram33_run40 := by decide +kernel

private theorem box5148_14_gram33_run : box5148_14_gram32_left.bind (run row5148Orientation.signs 43 0x2163615251325320512053a775835083853253a7758382437580423053a7807474a385a2403143217580423042a8807487a374a3a4837483824385a25362806250624031432142a883a787a382a3a48365a2a6324230) = box5148_14_gram33_run40 :=
  run_from_eq row5148Orientation.signs 8 35 0x2163615251325320512053a775835083853253a7758382437580423053a7807474a385a2403143217580423042a8807487a374a3a4837483824385a25362806250624031432142a883a787a382a3a48365a2a6324230 box5148_14_gram33_run0_eq (run_from_eq row5148Orientation.signs 8 27 0x2163615251325320512053a775835083853253a7758382437580423053a7807474a385a2403143217580423042a8807487a374a3a4837483824385a253628062506240314321 box5148_14_gram33_run8_eq (run_from_eq row5148Orientation.signs 8 19 0x2163615251325320512053a775835083853253a7758382437580423053a7807474a385a2403143217580423042a8807487a374a3a483 box5148_14_gram33_run16_eq (run_from_eq row5148Orientation.signs 8 11 0x2163615251325320512053a775835083853253a7758382437580423053a7807474a385a24031 box5148_14_gram33_run24_eq (run_from_eq row5148Orientation.signs 8 3 0x2163615251325320512053a775835083853253a77583 box5148_14_gram33_run32_eq (box5148_14_gram33_run40_eq)))))

def box5148_14_gram33 : Tree 12 := .close 43 0x2163615251325320512053a775835083853253a7758382437580423053a7807474a385a2403143217580423042a8807487a374a3a4837483824385a25362806250624031432142a883a787a382a3a48365a2a6324230
private theorem box5148_14_gram33_checked : box5148_14_gram33.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box5148_14_gram33_run (by decide +kernel)

private def box5148_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram32_right.bind (run row5148Orientation.signs 8 0xa53253a7754343217540423042a874a354a340a3a4837483824340314321423042a853a253625062a032a43174314031432142a853a787a371a365a2a062a632a132a4314230))).map Grid.toRows)
private def box5148_14_gram34_run0 : Option (Grid 12) := box5148_14_gram34_run0Rows.map Grid.ofRows
private theorem box5148_14_gram34_run0_eq : (box5148_14_gram32_right.bind (run row5148Orientation.signs 8 0xa53253a7754343217540423042a874a354a340a3a4837483824340314321423042a853a253625062a032a43174314031432142a853a787a371a365a2a062a632a132a4314230)) = box5148_14_gram34_run0 := by decide +kernel

private def box5148_14_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram34_run0.bind (run row5148Orientation.signs 8 0xa53253a7754343217540423042a874a354a340a3a4837483824340314321423042a853a253625062a032a43174314031432142a853a7))).map Grid.toRows)
private def box5148_14_gram34_run8 : Option (Grid 12) := box5148_14_gram34_run8Rows.map Grid.ofRows
private theorem box5148_14_gram34_run8_eq : (box5148_14_gram34_run0.bind (run row5148Orientation.signs 8 0xa53253a7754343217540423042a874a354a340a3a4837483824340314321423042a853a253625062a032a43174314031432142a853a7)) = box5148_14_gram34_run8 := by decide +kernel

private def box5148_14_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram34_run8.bind (run row5148Orientation.signs 8 0xa53253a7754343217540423042a874a354a340a3a4837483824340314321423042a853a25362))).map Grid.toRows)
private def box5148_14_gram34_run16 : Option (Grid 12) := box5148_14_gram34_run16Rows.map Grid.ofRows
private theorem box5148_14_gram34_run16_eq : (box5148_14_gram34_run8.bind (run row5148Orientation.signs 8 0xa53253a7754343217540423042a874a354a340a3a4837483824340314321423042a853a25362)) = box5148_14_gram34_run16 := by decide +kernel

private def box5148_14_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram34_run16.bind (run row5148Orientation.signs 8 0xa53253a7754343217540423042a874a354a340a3a483))).map Grid.toRows)
private def box5148_14_gram34_run24 : Option (Grid 12) := box5148_14_gram34_run24Rows.map Grid.ofRows
private theorem box5148_14_gram34_run24_eq : (box5148_14_gram34_run16.bind (run row5148Orientation.signs 8 0xa53253a7754343217540423042a874a354a340a3a483)) = box5148_14_gram34_run24 := by decide +kernel

private def box5148_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram34_run24.bind (run row5148Orientation.signs 3 0xa53253a77543))).map Grid.toRows)
private def box5148_14_gram34_run32 : Option (Grid 12) := box5148_14_gram34_run32Rows.map Grid.ofRows
private theorem box5148_14_gram34_run32_eq : (box5148_14_gram34_run24.bind (run row5148Orientation.signs 3 0xa53253a77543)) = box5148_14_gram34_run32 := by decide +kernel

private theorem box5148_14_gram34_run : box5148_14_gram32_right.bind (run row5148Orientation.signs 35 0xa53253a7754343217540423042a874a354a340a3a4837483824340314321423042a853a253625062a032a43174314031432142a853a787a371a365a2a062a632a132a4314230) = box5148_14_gram34_run32 :=
  run_from_eq row5148Orientation.signs 8 27 0xa53253a7754343217540423042a874a354a340a3a4837483824340314321423042a853a253625062a032a43174314031432142a853a787a371a365a2a062a632a132a4314230 box5148_14_gram34_run0_eq (run_from_eq row5148Orientation.signs 8 19 0xa53253a7754343217540423042a874a354a340a3a4837483824340314321423042a853a253625062a032a43174314031432142a853a7 box5148_14_gram34_run8_eq (run_from_eq row5148Orientation.signs 8 11 0xa53253a7754343217540423042a874a354a340a3a4837483824340314321423042a853a25362 box5148_14_gram34_run16_eq (run_from_eq row5148Orientation.signs 8 3 0xa53253a7754343217540423042a874a354a340a3a483 box5148_14_gram34_run24_eq (box5148_14_gram34_run32_eq))))

def box5148_14_gram34 : Tree 12 := .close 35 0xa53253a7754343217540423042a874a354a340a3a4837483824340314321423042a853a253625062a032a43174314031432142a853a787a371a365a2a062a632a132a4314230
private theorem box5148_14_gram34_checked : box5148_14_gram34.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box5148_14_gram34_run (by decide +kernel)

def box5148_14_gram32 : Tree 12 := .split 11 0x403143214230403143214210a132403142a8a162a632 3 10 (-99718656973712) box5148_14_gram33 box5148_14_gram34
private theorem box5148_14_gram32_checked : box5148_14_gram32.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram31_left = true :=
  Tree.checkToFrom_split_eq box5148_14_gram32_run box5148_14_gram32_left_eq box5148_14_gram32_right_eq box5148_14_gram33_checked box5148_14_gram34_checked

private def box5148_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram31_right.bind (run row5148Orientation.signs 8 0x758085a253628062506282a365a2a652a632))).map Grid.toRows)
private def box5148_14_gram35_run0 : Option (Grid 12) := box5148_14_gram35_run0Rows.map Grid.ofRows
private theorem box5148_14_gram35_run0_eq : (box5148_14_gram31_right.bind (run row5148Orientation.signs 8 0x758085a253628062506282a365a2a652a632)) = box5148_14_gram35_run0 := by decide +kernel

private def box5148_14_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram35_run0.bind (run row5148Orientation.signs 1 0x7580))).map Grid.toRows)
private def box5148_14_gram35_run8 : Option (Grid 12) := box5148_14_gram35_run8Rows.map Grid.ofRows
private theorem box5148_14_gram35_run8_eq : (box5148_14_gram35_run0.bind (run row5148Orientation.signs 1 0x7580)) = box5148_14_gram35_run8 := by decide +kernel

private theorem box5148_14_gram35_run : box5148_14_gram31_right.bind (run row5148Orientation.signs 9 0x758085a253628062506282a365a2a652a632) = box5148_14_gram35_run8 :=
  run_from_eq row5148Orientation.signs 8 1 0x758085a253628062506282a365a2a652a632 box5148_14_gram35_run0_eq (box5148_14_gram35_run8_eq)

private def box5148_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram35_run8 0 0 3 10 (-99718656973712) false).map Grid.toRows)
private def box5148_14_gram35_left : Option (Grid 12) := box5148_14_gram35_leftRows.map Grid.ofRows
private theorem box5148_14_gram35_left_eq : splitChild? row5148Orientation.signs box5148_14_gram35_run8 0 0 3 10 (-99718656973712) false = box5148_14_gram35_left := by decide +kernel

private def box5148_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_14_gram35_run8 0 0 3 10 (-99718656973712) true).map Grid.toRows)
private def box5148_14_gram35_right : Option (Grid 12) := box5148_14_gram35_rightRows.map Grid.ofRows
private theorem box5148_14_gram35_right_eq : splitChild? row5148Orientation.signs box5148_14_gram35_run8 0 0 3 10 (-99718656973712) true = box5148_14_gram35_right := by decide +kernel

private def box5148_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram35_left.bind (run row5148Orientation.signs 8 0x216361525132512053a775a3758350635362653253a7758383a753a787a3))).map Grid.toRows)
private def box5148_14_gram36_run0 : Option (Grid 12) := box5148_14_gram36_run0Rows.map Grid.ofRows
private theorem box5148_14_gram36_run0_eq : (box5148_14_gram35_left.bind (run row5148Orientation.signs 8 0x216361525132512053a775a3758350635362653253a7758383a753a787a3)) = box5148_14_gram36_run0 := by decide +kernel

private def box5148_14_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram36_run0.bind (run row5148Orientation.signs 7 0x216361525132512053a775a37583))).map Grid.toRows)
private def box5148_14_gram36_run8 : Option (Grid 12) := box5148_14_gram36_run8Rows.map Grid.ofRows
private theorem box5148_14_gram36_run8_eq : (box5148_14_gram36_run0.bind (run row5148Orientation.signs 7 0x216361525132512053a775a37583)) = box5148_14_gram36_run8 := by decide +kernel

private theorem box5148_14_gram36_run : box5148_14_gram35_left.bind (run row5148Orientation.signs 15 0x216361525132512053a775a3758350635362653253a7758383a753a787a3) = box5148_14_gram36_run8 :=
  run_from_eq row5148Orientation.signs 8 7 0x216361525132512053a775a3758350635362653253a7758383a753a787a3 box5148_14_gram36_run0_eq (box5148_14_gram36_run8_eq)

def box5148_14_gram36 : Tree 12 := .close 15 0x216361525132512053a775a3758350635362653253a7758383a753a787a3
private theorem box5148_14_gram36_checked : box5148_14_gram36.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram35_left = true :=
  Tree.checkToFrom_close_eq box5148_14_gram36_run (by decide +kernel)

private def box5148_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram35_right.bind (run row5148Orientation.signs 8 0x205350625032652132505320512053a775a375835032532053a77583506353625062653253a7758353a787a3))).map Grid.toRows)
private def box5148_14_gram37_run0 : Option (Grid 12) := box5148_14_gram37_run0Rows.map Grid.ofRows
private theorem box5148_14_gram37_run0_eq : (box5148_14_gram35_right.bind (run row5148Orientation.signs 8 0x205350625032652132505320512053a775a375835032532053a77583506353625062653253a7758353a787a3)) = box5148_14_gram37_run0 := by decide +kernel

private def box5148_14_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram37_run0.bind (run row5148Orientation.signs 8 0x205350625032652132505320512053a775a375835032532053a77583))).map Grid.toRows)
private def box5148_14_gram37_run8 : Option (Grid 12) := box5148_14_gram37_run8Rows.map Grid.ofRows
private theorem box5148_14_gram37_run8_eq : (box5148_14_gram37_run0.bind (run row5148Orientation.signs 8 0x205350625032652132505320512053a775a375835032532053a77583)) = box5148_14_gram37_run8 := by decide +kernel

private def box5148_14_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_14_gram37_run8.bind (run row5148Orientation.signs 6 0x205350625032652132505320))).map Grid.toRows)
private def box5148_14_gram37_run16 : Option (Grid 12) := box5148_14_gram37_run16Rows.map Grid.ofRows
private theorem box5148_14_gram37_run16_eq : (box5148_14_gram37_run8.bind (run row5148Orientation.signs 6 0x205350625032652132505320)) = box5148_14_gram37_run16 := by decide +kernel

private theorem box5148_14_gram37_run : box5148_14_gram35_right.bind (run row5148Orientation.signs 22 0x205350625032652132505320512053a775a375835032532053a77583506353625062653253a7758353a787a3) = box5148_14_gram37_run16 :=
  run_from_eq row5148Orientation.signs 8 14 0x205350625032652132505320512053a775a375835032532053a77583506353625062653253a7758353a787a3 box5148_14_gram37_run0_eq (run_from_eq row5148Orientation.signs 8 6 0x205350625032652132505320512053a775a375835032532053a77583 box5148_14_gram37_run8_eq (box5148_14_gram37_run16_eq))

def box5148_14_gram37 : Tree 12 := .close 22 0x205350625032652132505320512053a775a375835032532053a77583506353625062653253a7758353a787a3
private theorem box5148_14_gram37_checked : box5148_14_gram37.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box5148_14_gram37_run (by decide +kernel)

def box5148_14_gram35 : Tree 12 := .split 9 0x758085a253628062506282a365a2a652a632 3 10 (-99718656973712) box5148_14_gram36 box5148_14_gram37
private theorem box5148_14_gram35_checked : box5148_14_gram35.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram31_right = true :=
  Tree.checkToFrom_split_eq box5148_14_gram35_run box5148_14_gram35_left_eq box5148_14_gram35_right_eq box5148_14_gram36_checked box5148_14_gram37_checked

def box5148_14_gram31 : Tree 12 := .split 1 0x87a3 2 10 (186760539307031) box5148_14_gram32 box5148_14_gram35
private theorem box5148_14_gram31_checked : box5148_14_gram31.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram29_right = true :=
  Tree.checkToFrom_split_eq box5148_14_gram31_run box5148_14_gram31_left_eq box5148_14_gram31_right_eq box5148_14_gram32_checked box5148_14_gram35_checked

def box5148_14_gram29 : Tree 12 := .split 13 0x3210603221303210826361322130321021303210213032102130 3 10 (-112293668944570) box5148_14_gram30 box5148_14_gram31
private theorem box5148_14_gram29_checked : box5148_14_gram29.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box5148_14_gram29_run box5148_14_gram29_left_eq box5148_14_gram29_right_eq box5148_14_gram30_checked box5148_14_gram31_checked

def box5148_14_gram21 : Tree 12 := .split 1 0xa652 2 3 (87413832796539) box5148_14_gram22 box5148_14_gram29
private theorem box5148_14_gram21_checked : box5148_14_gram21.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box5148_14_gram21_run box5148_14_gram21_left_eq box5148_14_gram21_right_eq box5148_14_gram22_checked box5148_14_gram29_checked

def box5148_14_gram11 : Tree 12 := .split 5 0xa38787a3a683a387a483 2 10 (164191656871557) box5148_14_gram12 box5148_14_gram21
theorem box5148_14_gram11_checked : box5148_14_gram11.checkToFrom row5148Orientation.signs (fun _ => false) box5148_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box5148_14_gram11_run box5148_14_gram11_left_eq box5148_14_gram11_right_eq box5148_14_gram12_checked box5148_14_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

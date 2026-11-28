module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_29_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram159_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
private def box30328_29_gram219_run0 : Option (Grid 12) := box30328_29_gram219_run0Rows.map Grid.ofRows
private theorem box30328_29_gram219_run0_eq : (box30328_29_gram159_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_29_gram219_run0 := by decide +kernel

private theorem box30328_29_gram219_run : box30328_29_gram159_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_29_gram219_run0 :=
  box30328_29_gram219_run0_eq

private def box30328_29_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram219_run0 0 0 0 5 (74327698933506) false).map Grid.toRows)
private def box30328_29_gram219_left : Option (Grid 12) := box30328_29_gram219_leftRows.map Grid.ofRows
private theorem box30328_29_gram219_left_eq : splitChild? row30328Orientation.signs box30328_29_gram219_run0 0 0 0 5 (74327698933506) false = box30328_29_gram219_left := by decide +kernel

private def box30328_29_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram219_run0 0 0 0 5 (74327698933506) true).map Grid.toRows)
private def box30328_29_gram219_right : Option (Grid 12) := box30328_29_gram219_rightRows.map Grid.ofRows
private theorem box30328_29_gram219_right_eq : splitChild? row30328Orientation.signs box30328_29_gram219_run0 0 0 0 5 (74327698933506) true = box30328_29_gram219_right := by decide +kernel

private def box30328_29_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram219_left.bind (run row30328Orientation.signs 6 0x205121505021215050212150))).map Grid.toRows)
private def box30328_29_gram220_run0 : Option (Grid 12) := box30328_29_gram220_run0Rows.map Grid.ofRows
private theorem box30328_29_gram220_run0_eq : (box30328_29_gram219_left.bind (run row30328Orientation.signs 6 0x205121505021215050212150)) = box30328_29_gram220_run0 := by decide +kernel

private theorem box30328_29_gram220_run : box30328_29_gram219_left.bind (run row30328Orientation.signs 6 0x205121505021215050212150) = box30328_29_gram220_run0 :=
  box30328_29_gram220_run0_eq

def box30328_29_gram220 : Tree 12 := .close 6 0x205121505021215050212150
private theorem box30328_29_gram220_checked : box30328_29_gram220.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram219_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram220_run (by decide +kernel)

private theorem box30328_29_gram221_run : box30328_29_gram219_right.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram219_right :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram219_right

private def box30328_29_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram219_right 0 0 0 7 (164328847472839) false).map Grid.toRows)
private def box30328_29_gram221_left : Option (Grid 12) := box30328_29_gram221_leftRows.map Grid.ofRows
private theorem box30328_29_gram221_left_eq : splitChild? row30328Orientation.signs box30328_29_gram219_right 0 0 0 7 (164328847472839) false = box30328_29_gram221_left := by decide +kernel

private def box30328_29_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram219_right 0 0 0 7 (164328847472839) true).map Grid.toRows)
private def box30328_29_gram221_right : Option (Grid 12) := box30328_29_gram221_rightRows.map Grid.ofRows
private theorem box30328_29_gram221_right_eq : splitChild? row30328Orientation.signs box30328_29_gram219_right 0 0 0 7 (164328847472839) true = box30328_29_gram221_right := by decide +kernel

private theorem box30328_29_gram222_run : box30328_29_gram221_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram221_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram221_left

private def box30328_29_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram221_left 0 0 5 7 (-92350290901830) false).map Grid.toRows)
private def box30328_29_gram222_left : Option (Grid 12) := box30328_29_gram222_leftRows.map Grid.ofRows
private theorem box30328_29_gram222_left_eq : splitChild? row30328Orientation.signs box30328_29_gram221_left 0 0 5 7 (-92350290901830) false = box30328_29_gram222_left := by decide +kernel

private def box30328_29_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram221_left 0 0 5 7 (-92350290901830) true).map Grid.toRows)
private def box30328_29_gram222_right : Option (Grid 12) := box30328_29_gram222_rightRows.map Grid.ofRows
private theorem box30328_29_gram222_right_eq : splitChild? row30328Orientation.signs box30328_29_gram221_left 0 0 5 7 (-92350290901830) true = box30328_29_gram222_right := by decide +kernel

private def box30328_29_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram222_left.bind (run row30328Orientation.signs 10 0xa072607232708765807365b7b3a7b2a6ba758765))).map Grid.toRows)
private def box30328_29_gram223_run0 : Option (Grid 12) := box30328_29_gram223_run0Rows.map Grid.ofRows
private theorem box30328_29_gram223_run0_eq : (box30328_29_gram222_left.bind (run row30328Orientation.signs 10 0xa072607232708765807365b7b3a7b2a6ba758765)) = box30328_29_gram223_run0 := by decide +kernel

private theorem box30328_29_gram223_run : box30328_29_gram222_left.bind (run row30328Orientation.signs 10 0xa072607232708765807365b7b3a7b2a6ba758765) = box30328_29_gram223_run0 :=
  box30328_29_gram223_run0_eq

private def box30328_29_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram223_run0 0 0 0 5 (96827986068339) false).map Grid.toRows)
private def box30328_29_gram223_left : Option (Grid 12) := box30328_29_gram223_leftRows.map Grid.ofRows
private theorem box30328_29_gram223_left_eq : splitChild? row30328Orientation.signs box30328_29_gram223_run0 0 0 0 5 (96827986068339) false = box30328_29_gram223_left := by decide +kernel

private def box30328_29_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram223_run0 0 0 0 5 (96827986068339) true).map Grid.toRows)
private def box30328_29_gram223_right : Option (Grid 12) := box30328_29_gram223_rightRows.map Grid.ofRows
private theorem box30328_29_gram223_right_eq : splitChild? row30328Orientation.signs box30328_29_gram223_run0 0 0 0 5 (96827986068339) true = box30328_29_gram223_right := by decide +kernel

private def box30328_29_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram223_left.bind (run row30328Orientation.signs 30 0x60826072865276326571725171802180823081307130632061203120321060b8b0a782b6a085807331808750865081503120a8b78073b05287502150))).map Grid.toRows)
private def box30328_29_gram224_run0 : Option (Grid 12) := box30328_29_gram224_run0Rows.map Grid.ofRows
private theorem box30328_29_gram224_run0_eq : (box30328_29_gram223_left.bind (run row30328Orientation.signs 30 0x60826072865276326571725171802180823081307130632061203120321060b8b0a782b6a085807331808750865081503120a8b78073b05287502150)) = box30328_29_gram224_run0 := by decide +kernel

private theorem box30328_29_gram224_run : box30328_29_gram223_left.bind (run row30328Orientation.signs 30 0x60826072865276326571725171802180823081307130632061203120321060b8b0a782b6a085807331808750865081503120a8b78073b05287502150) = box30328_29_gram224_run0 :=
  box30328_29_gram224_run0_eq

def box30328_29_gram224 : Tree 12 := .close 30 0x60826072865276326571725171802180823081307130632061203120321060b8b0a782b6a085807331808750865081503120a8b78073b05287502150
private theorem box30328_29_gram224_checked : box30328_29_gram224.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram223_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram224_run (by decide +kernel)

private theorem box30328_29_gram225_run : box30328_29_gram223_right.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram223_right :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram223_right

private def box30328_29_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram223_right 0 0 0 7 (141828560338006) false).map Grid.toRows)
private def box30328_29_gram225_left : Option (Grid 12) := box30328_29_gram225_leftRows.map Grid.ofRows
private theorem box30328_29_gram225_left_eq : splitChild? row30328Orientation.signs box30328_29_gram223_right 0 0 0 7 (141828560338006) false = box30328_29_gram225_left := by decide +kernel

private def box30328_29_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram223_right 0 0 0 7 (141828560338006) true).map Grid.toRows)
private def box30328_29_gram225_right : Option (Grid 12) := box30328_29_gram225_rightRows.map Grid.ofRows
private theorem box30328_29_gram225_right_eq : splitChild? row30328Orientation.signs box30328_29_gram223_right 0 0 0 7 (141828560338006) true = box30328_29_gram225_right := by decide +kernel

private def box30328_29_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram225_left.bind (run row30328Orientation.signs 10 0x852082b680738750865082738073607232708750))).map Grid.toRows)
private def box30328_29_gram226_run0 : Option (Grid 12) := box30328_29_gram226_run0Rows.map Grid.ofRows
private theorem box30328_29_gram226_run0_eq : (box30328_29_gram225_left.bind (run row30328Orientation.signs 10 0x852082b680738750865082738073607232708750)) = box30328_29_gram226_run0 := by decide +kernel

private theorem box30328_29_gram226_run : box30328_29_gram225_left.bind (run row30328Orientation.signs 10 0x852082b680738750865082738073607232708750) = box30328_29_gram226_run0 :=
  box30328_29_gram226_run0_eq

def box30328_29_gram226 : Tree 12 := .close 10 0x852082b680738750865082738073607232708750
private theorem box30328_29_gram226_checked : box30328_29_gram226.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram225_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram226_run (by decide +kernel)

private def box30328_29_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram225_right.bind (run row30328Orientation.signs 12 0x706363b8b38786758753532053a7a3726372607232707230))).map Grid.toRows)
private def box30328_29_gram227_run0 : Option (Grid 12) := box30328_29_gram227_run0Rows.map Grid.ofRows
private theorem box30328_29_gram227_run0_eq : (box30328_29_gram225_right.bind (run row30328Orientation.signs 12 0x706363b8b38786758753532053a7a3726372607232707230)) = box30328_29_gram227_run0 := by decide +kernel

private theorem box30328_29_gram227_run : box30328_29_gram225_right.bind (run row30328Orientation.signs 12 0x706363b8b38786758753532053a7a3726372607232707230) = box30328_29_gram227_run0 :=
  box30328_29_gram227_run0_eq

def box30328_29_gram227 : Tree 12 := .close 12 0x706363b8b38786758753532053a7a3726372607232707230
private theorem box30328_29_gram227_checked : box30328_29_gram227.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram225_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram227_run (by decide +kernel)

def box30328_29_gram225 : Tree 12 := .split 0 0x0 0 7 (141828560338006) box30328_29_gram226 box30328_29_gram227
private theorem box30328_29_gram225_checked : box30328_29_gram225.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram223_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram225_run box30328_29_gram225_left_eq box30328_29_gram225_right_eq box30328_29_gram226_checked box30328_29_gram227_checked

def box30328_29_gram223 : Tree 12 := .split 10 0xa072607232708765807365b7b3a7b2a6ba758765 0 5 (96827986068339) box30328_29_gram224 box30328_29_gram225
private theorem box30328_29_gram223_checked : box30328_29_gram223.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram222_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram223_run box30328_29_gram223_left_eq box30328_29_gram223_right_eq box30328_29_gram224_checked box30328_29_gram225_checked

private def box30328_29_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram222_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_29_gram228_run0 : Option (Grid 12) := box30328_29_gram228_run0Rows.map Grid.ofRows
private theorem box30328_29_gram228_run0_eq : (box30328_29_gram222_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_29_gram228_run0 := by decide +kernel

private theorem box30328_29_gram228_run : box30328_29_gram222_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_29_gram228_run0 :=
  box30328_29_gram228_run0_eq

def box30328_29_gram228 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_29_gram228_checked : box30328_29_gram228.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram222_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram228_run (by decide +kernel)

def box30328_29_gram222 : Tree 12 := .split 0 0x0 5 7 (-92350290901830) box30328_29_gram223 box30328_29_gram228
private theorem box30328_29_gram222_checked : box30328_29_gram222.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram221_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram222_run box30328_29_gram222_left_eq box30328_29_gram222_right_eq box30328_29_gram223_checked box30328_29_gram228_checked

private def box30328_29_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram221_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230))).map Grid.toRows)
private def box30328_29_gram229_run0 : Option (Grid 12) := box30328_29_gram229_run0Rows.map Grid.ofRows
private theorem box30328_29_gram229_run0_eq : (box30328_29_gram221_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230)) = box30328_29_gram229_run0 := by decide +kernel

private theorem box30328_29_gram229_run : box30328_29_gram221_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230) = box30328_29_gram229_run0 :=
  box30328_29_gram229_run0_eq

def box30328_29_gram229 : Tree 12 := .close 5 0x723032a7a37232707230
private theorem box30328_29_gram229_checked : box30328_29_gram229.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram221_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram229_run (by decide +kernel)

def box30328_29_gram221 : Tree 12 := .split 0 0x0 0 7 (164328847472839) box30328_29_gram222 box30328_29_gram229
private theorem box30328_29_gram221_checked : box30328_29_gram221.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram219_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram221_run box30328_29_gram221_left_eq box30328_29_gram221_right_eq box30328_29_gram222_checked box30328_29_gram229_checked

def box30328_29_gram219 : Tree 12 := .split 1 0x65a7 0 5 (74327698933506) box30328_29_gram220 box30328_29_gram221
theorem box30328_29_gram219_checked : box30328_29_gram219.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram159_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram219_run box30328_29_gram219_left_eq box30328_29_gram219_right_eq box30328_29_gram220_checked box30328_29_gram221_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

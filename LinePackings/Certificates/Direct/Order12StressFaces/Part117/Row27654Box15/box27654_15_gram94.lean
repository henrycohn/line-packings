module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box15.Bounds

/-! # Gram checks for row 27654 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27654_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram0_right.bind (run row27654Orientation.signs 1 0xb074))).map Grid.toRows)
private def box27654_15_gram94_run0 : Option (Grid 12) := box27654_15_gram94_run0Rows.map Grid.ofRows
private theorem box27654_15_gram94_run0_eq : (box27654_15_gram0_right.bind (run row27654Orientation.signs 1 0xb074)) = box27654_15_gram94_run0 := by decide +kernel

private theorem box27654_15_gram94_run : box27654_15_gram0_right.bind (run row27654Orientation.signs 1 0xb074) = box27654_15_gram94_run0 :=
  box27654_15_gram94_run0_eq

private def box27654_15_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram94_run0 0 0 1 7 (-85835302199756) false).map Grid.toRows)
private def box27654_15_gram94_left : Option (Grid 12) := box27654_15_gram94_leftRows.map Grid.ofRows
private theorem box27654_15_gram94_left_eq : splitChild? row27654Orientation.signs box27654_15_gram94_run0 0 0 1 7 (-85835302199756) false = box27654_15_gram94_left := by decide +kernel

private def box27654_15_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram94_run0 0 0 1 7 (-85835302199756) true).map Grid.toRows)
private def box27654_15_gram94_right : Option (Grid 12) := box27654_15_gram94_rightRows.map Grid.ofRows
private theorem box27654_15_gram94_right_eq : splitChild? row27654Orientation.signs box27654_15_gram94_run0 0 0 1 7 (-85835302199756) true = box27654_15_gram94_right := by decide +kernel

private def box27654_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram94_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_15_gram95_run0 : Option (Grid 12) := box27654_15_gram95_run0Rows.map Grid.ofRows
private theorem box27654_15_gram95_run0_eq : (box27654_15_gram94_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_15_gram95_run0 := by decide +kernel

private theorem box27654_15_gram95_run : box27654_15_gram94_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_15_gram95_run0 :=
  box27654_15_gram95_run0_eq

def box27654_15_gram95 : Tree 12 := .close 1 0x7210
private theorem box27654_15_gram95_checked : box27654_15_gram95.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram94_left = true :=
  Tree.checkToFrom_close_eq box27654_15_gram95_run (by decide +kernel)

private def box27654_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram94_right.bind (run row27654Orientation.signs 5 0x71545471b17471545471))).map Grid.toRows)
private def box27654_15_gram96_run0 : Option (Grid 12) := box27654_15_gram96_run0Rows.map Grid.ofRows
private theorem box27654_15_gram96_run0_eq : (box27654_15_gram94_right.bind (run row27654Orientation.signs 5 0x71545471b17471545471)) = box27654_15_gram96_run0 := by decide +kernel

private theorem box27654_15_gram96_run : box27654_15_gram94_right.bind (run row27654Orientation.signs 5 0x71545471b17471545471) = box27654_15_gram96_run0 :=
  box27654_15_gram96_run0_eq

private def box27654_15_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram96_run0 0 0 0 7 (159480017778159) false).map Grid.toRows)
private def box27654_15_gram96_left : Option (Grid 12) := box27654_15_gram96_leftRows.map Grid.ofRows
private theorem box27654_15_gram96_left_eq : splitChild? row27654Orientation.signs box27654_15_gram96_run0 0 0 0 7 (159480017778159) false = box27654_15_gram96_left := by decide +kernel

private def box27654_15_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram96_run0 0 0 0 7 (159480017778159) true).map Grid.toRows)
private def box27654_15_gram96_right : Option (Grid 12) := box27654_15_gram96_rightRows.map Grid.ofRows
private theorem box27654_15_gram96_right_eq : splitChild? row27654Orientation.signs box27654_15_gram96_run0 0 0 0 7 (159480017778159) true = box27654_15_gram96_right := by decide +kernel

private theorem box27654_15_gram97_run : box27654_15_gram96_left.bind (run row27654Orientation.signs 0 0x0) = box27654_15_gram96_left :=
  run_from_zero row27654Orientation.signs 0 box27654_15_gram96_left

private def box27654_15_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram96_left 0 0 1 7 (-61478734103536) false).map Grid.toRows)
private def box27654_15_gram97_left : Option (Grid 12) := box27654_15_gram97_leftRows.map Grid.ofRows
private theorem box27654_15_gram97_left_eq : splitChild? row27654Orientation.signs box27654_15_gram96_left 0 0 1 7 (-61478734103536) false = box27654_15_gram97_left := by decide +kernel

private def box27654_15_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram96_left 0 0 1 7 (-61478734103536) true).map Grid.toRows)
private def box27654_15_gram97_right : Option (Grid 12) := box27654_15_gram97_rightRows.map Grid.ofRows
private theorem box27654_15_gram97_right_eq : splitChild? row27654Orientation.signs box27654_15_gram96_left 0 0 1 7 (-61478734103536) true = box27654_15_gram97_right := by decide +kernel

private def box27654_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram97_left.bind (run row27654Orientation.signs 3 0x954054715071))).map Grid.toRows)
private def box27654_15_gram98_run0 : Option (Grid 12) := box27654_15_gram98_run0Rows.map Grid.ofRows
private theorem box27654_15_gram98_run0_eq : (box27654_15_gram97_left.bind (run row27654Orientation.signs 3 0x954054715071)) = box27654_15_gram98_run0 := by decide +kernel

private theorem box27654_15_gram98_run : box27654_15_gram97_left.bind (run row27654Orientation.signs 3 0x954054715071) = box27654_15_gram98_run0 :=
  box27654_15_gram98_run0_eq

private def box27654_15_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram98_run0 0 0 0 7 (140190725939383) false).map Grid.toRows)
private def box27654_15_gram98_left : Option (Grid 12) := box27654_15_gram98_leftRows.map Grid.ofRows
private theorem box27654_15_gram98_left_eq : splitChild? row27654Orientation.signs box27654_15_gram98_run0 0 0 0 7 (140190725939383) false = box27654_15_gram98_left := by decide +kernel

private def box27654_15_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram98_run0 0 0 0 7 (140190725939383) true).map Grid.toRows)
private def box27654_15_gram98_right : Option (Grid 12) := box27654_15_gram98_rightRows.map Grid.ofRows
private theorem box27654_15_gram98_right_eq : splitChild? row27654Orientation.signs box27654_15_gram98_run0 0 0 0 7 (140190725939383) true = box27654_15_gram98_right := by decide +kernel

private def box27654_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram98_left.bind (run row27654Orientation.signs 1 0x8072))).map Grid.toRows)
private def box27654_15_gram99_run0 : Option (Grid 12) := box27654_15_gram99_run0Rows.map Grid.ofRows
private theorem box27654_15_gram99_run0_eq : (box27654_15_gram98_left.bind (run row27654Orientation.signs 1 0x8072)) = box27654_15_gram99_run0 := by decide +kernel

private theorem box27654_15_gram99_run : box27654_15_gram98_left.bind (run row27654Orientation.signs 1 0x8072) = box27654_15_gram99_run0 :=
  box27654_15_gram99_run0_eq

private def box27654_15_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram99_run0 0 0 1 7 (-73657018151646) false).map Grid.toRows)
private def box27654_15_gram99_left : Option (Grid 12) := box27654_15_gram99_leftRows.map Grid.ofRows
private theorem box27654_15_gram99_left_eq : splitChild? row27654Orientation.signs box27654_15_gram99_run0 0 0 1 7 (-73657018151646) false = box27654_15_gram99_left := by decide +kernel

private def box27654_15_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram99_run0 0 0 1 7 (-73657018151646) true).map Grid.toRows)
private def box27654_15_gram99_right : Option (Grid 12) := box27654_15_gram99_rightRows.map Grid.ofRows
private theorem box27654_15_gram99_right_eq : splitChild? row27654Orientation.signs box27654_15_gram99_run0 0 0 1 7 (-73657018151646) true = box27654_15_gram99_right := by decide +kernel

private def box27654_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram99_left.bind (run row27654Orientation.signs 32 0xb09898a7a89780979087b9a597a5a795a975a7b497a4a751a451a490a17097ba95bab9a5a175a7b4a0b4b983985287b1b071a751a451b321a490b270b170a150b940974085b7b0a5a095b175a0b4905387b1a451b9a0b170a150b5409540b0a5a09592539053325095409053547150718721327021707310))).map Grid.toRows)
private def box27654_15_gram100_run0 : Option (Grid 12) := box27654_15_gram100_run0Rows.map Grid.ofRows
private theorem box27654_15_gram100_run0_eq : (box27654_15_gram99_left.bind (run row27654Orientation.signs 32 0xb09898a7a89780979087b9a597a5a795a975a7b497a4a751a451a490a17097ba95bab9a5a175a7b4a0b4b983985287b1b071a751a451b321a490b270b170a150b940974085b7b0a5a095b175a0b4905387b1a451b9a0b170a150b5409540b0a5a09592539053325095409053547150718721327021707310)) = box27654_15_gram100_run0 := by decide +kernel

private def box27654_15_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram100_run0.bind (run row27654Orientation.signs 28 0xb09898a7a89780979087b9a597a5a795a975a7b497a4a751a451a490a17097ba95bab9a5a175a7b4a0b4b983985287b1b071a751a451b321))).map Grid.toRows)
private def box27654_15_gram100_run32 : Option (Grid 12) := box27654_15_gram100_run32Rows.map Grid.ofRows
private theorem box27654_15_gram100_run32_eq : (box27654_15_gram100_run0.bind (run row27654Orientation.signs 28 0xb09898a7a89780979087b9a597a5a795a975a7b497a4a751a451a490a17097ba95bab9a5a175a7b4a0b4b983985287b1b071a751a451b321)) = box27654_15_gram100_run32 := by decide +kernel

private theorem box27654_15_gram100_run : box27654_15_gram99_left.bind (run row27654Orientation.signs 60 0xb09898a7a89780979087b9a597a5a795a975a7b497a4a751a451a490a17097ba95bab9a5a175a7b4a0b4b983985287b1b071a751a451b321a490b270b170a150b940974085b7b0a5a095b175a0b4905387b1a451b9a0b170a150b5409540b0a5a09592539053325095409053547150718721327021707310) = box27654_15_gram100_run32 :=
  run_from_eq row27654Orientation.signs 32 28 0xb09898a7a89780979087b9a597a5a795a975a7b497a4a751a451a490a17097ba95bab9a5a175a7b4a0b4b983985287b1b071a751a451b321a490b270b170a150b940974085b7b0a5a095b175a0b4905387b1a451b9a0b170a150b5409540b0a5a09592539053325095409053547150718721327021707310 box27654_15_gram100_run0_eq (box27654_15_gram100_run32_eq)

def box27654_15_gram100 : Tree 12 := .close 60 0xb09898a7a89780979087b9a597a5a795a975a7b497a4a751a451a490a17097ba95bab9a5a175a7b4a0b4b983985287b1b071a751a451b321a490b270b170a150b940974085b7b0a5a095b175a0b4905387b1a451b9a0b170a150b5409540b0a5a09592539053325095409053547150718721327021707310
private theorem box27654_15_gram100_checked : box27654_15_gram100.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram99_left = true :=
  Tree.checkToFrom_close_eq box27654_15_gram100_run (by decide +kernel)

private def box27654_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram99_right.bind (run row27654Orientation.signs 2 0x51745471))).map Grid.toRows)
private def box27654_15_gram101_run0 : Option (Grid 12) := box27654_15_gram101_run0Rows.map Grid.ofRows
private theorem box27654_15_gram101_run0_eq : (box27654_15_gram99_right.bind (run row27654Orientation.signs 2 0x51745471)) = box27654_15_gram101_run0 := by decide +kernel

private theorem box27654_15_gram101_run : box27654_15_gram99_right.bind (run row27654Orientation.signs 2 0x51745471) = box27654_15_gram101_run0 :=
  box27654_15_gram101_run0_eq

def box27654_15_gram101 : Tree 12 := .close 2 0x51745471
private theorem box27654_15_gram101_checked : box27654_15_gram101.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram99_right = true :=
  Tree.checkToFrom_close_eq box27654_15_gram101_run (by decide +kernel)

def box27654_15_gram99 : Tree 12 := .split 1 0x8072 1 7 (-73657018151646) box27654_15_gram100 box27654_15_gram101
private theorem box27654_15_gram99_checked : box27654_15_gram99.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram98_left = true :=
  Tree.checkToFrom_split_eq box27654_15_gram99_run box27654_15_gram99_left_eq box27654_15_gram99_right_eq box27654_15_gram100_checked box27654_15_gram101_checked

private def box27654_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram98_right.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_15_gram102_run0 : Option (Grid 12) := box27654_15_gram102_run0Rows.map Grid.ofRows
private theorem box27654_15_gram102_run0_eq : (box27654_15_gram98_right.bind (run row27654Orientation.signs 1 0x7210)) = box27654_15_gram102_run0 := by decide +kernel

private theorem box27654_15_gram102_run : box27654_15_gram98_right.bind (run row27654Orientation.signs 1 0x7210) = box27654_15_gram102_run0 :=
  box27654_15_gram102_run0_eq

def box27654_15_gram102 : Tree 12 := .close 1 0x7210
private theorem box27654_15_gram102_checked : box27654_15_gram102.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram98_right = true :=
  Tree.checkToFrom_close_eq box27654_15_gram102_run (by decide +kernel)

def box27654_15_gram98 : Tree 12 := .split 3 0x954054715071 0 7 (140190725939383) box27654_15_gram99 box27654_15_gram102
private theorem box27654_15_gram98_checked : box27654_15_gram98.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram97_left = true :=
  Tree.checkToFrom_split_eq box27654_15_gram98_run box27654_15_gram98_left_eq box27654_15_gram98_right_eq box27654_15_gram99_checked box27654_15_gram102_checked

private def box27654_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram97_right.bind (run row27654Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27654_15_gram103_run0 : Option (Grid 12) := box27654_15_gram103_run0Rows.map Grid.ofRows
private theorem box27654_15_gram103_run0_eq : (box27654_15_gram97_right.bind (run row27654Orientation.signs 1 0x7541)) = box27654_15_gram103_run0 := by decide +kernel

private theorem box27654_15_gram103_run : box27654_15_gram97_right.bind (run row27654Orientation.signs 1 0x7541) = box27654_15_gram103_run0 :=
  box27654_15_gram103_run0_eq

def box27654_15_gram103 : Tree 12 := .close 1 0x7541
private theorem box27654_15_gram103_checked : box27654_15_gram103.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram97_right = true :=
  Tree.checkToFrom_close_eq box27654_15_gram103_run (by decide +kernel)

def box27654_15_gram97 : Tree 12 := .split 0 0x0 1 7 (-61478734103536) box27654_15_gram98 box27654_15_gram103
private theorem box27654_15_gram97_checked : box27654_15_gram97.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram96_left = true :=
  Tree.checkToFrom_split_eq box27654_15_gram97_run box27654_15_gram97_left_eq box27654_15_gram97_right_eq box27654_15_gram98_checked box27654_15_gram103_checked

private def box27654_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram96_right.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_15_gram104_run0 : Option (Grid 12) := box27654_15_gram104_run0Rows.map Grid.ofRows
private theorem box27654_15_gram104_run0_eq : (box27654_15_gram96_right.bind (run row27654Orientation.signs 1 0x7210)) = box27654_15_gram104_run0 := by decide +kernel

private theorem box27654_15_gram104_run : box27654_15_gram96_right.bind (run row27654Orientation.signs 1 0x7210) = box27654_15_gram104_run0 :=
  box27654_15_gram104_run0_eq

def box27654_15_gram104 : Tree 12 := .close 1 0x7210
private theorem box27654_15_gram104_checked : box27654_15_gram104.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram96_right = true :=
  Tree.checkToFrom_close_eq box27654_15_gram104_run (by decide +kernel)

def box27654_15_gram96 : Tree 12 := .split 5 0x71545471b17471545471 0 7 (159480017778159) box27654_15_gram97 box27654_15_gram104
private theorem box27654_15_gram96_checked : box27654_15_gram96.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram94_right = true :=
  Tree.checkToFrom_split_eq box27654_15_gram96_run box27654_15_gram96_left_eq box27654_15_gram96_right_eq box27654_15_gram97_checked box27654_15_gram104_checked

def box27654_15_gram94 : Tree 12 := .split 1 0xb074 1 7 (-85835302199756) box27654_15_gram95 box27654_15_gram96
theorem box27654_15_gram94_checked : box27654_15_gram94.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27654_15_gram94_run box27654_15_gram94_left_eq box27654_15_gram94_right_eq box27654_15_gram95_checked box27654_15_gram96_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

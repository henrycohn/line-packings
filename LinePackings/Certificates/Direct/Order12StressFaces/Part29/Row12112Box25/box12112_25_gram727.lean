module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

/-! # Gram checks for row 12112 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_25_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram726_left.bind (run row12112Orientation.signs 5 0x50635162653261326032))).map Grid.toRows)
private def box12112_25_gram727_run0 : Option (Grid 12) := box12112_25_gram727_run0Rows.map Grid.ofRows
private theorem box12112_25_gram727_run0_eq : (box12112_25_gram726_left.bind (run row12112Orientation.signs 5 0x50635162653261326032)) = box12112_25_gram727_run0 := by decide +kernel

private theorem box12112_25_gram727_run : box12112_25_gram726_left.bind (run row12112Orientation.signs 5 0x50635162653261326032) = box12112_25_gram727_run0 :=
  box12112_25_gram727_run0_eq

private def box12112_25_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram727_run0 0 0 2 8 (-140544712837055) false).map Grid.toRows)
private def box12112_25_gram727_left : Option (Grid 12) := box12112_25_gram727_leftRows.map Grid.ofRows
private theorem box12112_25_gram727_left_eq : splitChild? row12112Orientation.signs box12112_25_gram727_run0 0 0 2 8 (-140544712837055) false = box12112_25_gram727_left := by decide +kernel

private def box12112_25_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram727_run0 0 0 2 8 (-140544712837055) true).map Grid.toRows)
private def box12112_25_gram727_right : Option (Grid 12) := box12112_25_gram727_rightRows.map Grid.ofRows
private theorem box12112_25_gram727_right_eq : splitChild? row12112Orientation.signs box12112_25_gram727_run0 0 0 2 8 (-140544712837055) true = box12112_25_gram727_right := by decide +kernel

private def box12112_25_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram727_left.bind (run row12112Orientation.signs 2 0xb1627283))).map Grid.toRows)
private def box12112_25_gram728_run0 : Option (Grid 12) := box12112_25_gram728_run0Rows.map Grid.ofRows
private theorem box12112_25_gram728_run0_eq : (box12112_25_gram727_left.bind (run row12112Orientation.signs 2 0xb1627283)) = box12112_25_gram728_run0 := by decide +kernel

private theorem box12112_25_gram728_run : box12112_25_gram727_left.bind (run row12112Orientation.signs 2 0xb1627283) = box12112_25_gram728_run0 :=
  box12112_25_gram728_run0_eq

private def box12112_25_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram728_run0 0 0 2 3 (65117759929233) false).map Grid.toRows)
private def box12112_25_gram728_left : Option (Grid 12) := box12112_25_gram728_leftRows.map Grid.ofRows
private theorem box12112_25_gram728_left_eq : splitChild? row12112Orientation.signs box12112_25_gram728_run0 0 0 2 3 (65117759929233) false = box12112_25_gram728_left := by decide +kernel

private def box12112_25_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram728_run0 0 0 2 3 (65117759929233) true).map Grid.toRows)
private def box12112_25_gram728_right : Option (Grid 12) := box12112_25_gram728_rightRows.map Grid.ofRows
private theorem box12112_25_gram728_right_eq : splitChild? row12112Orientation.signs box12112_25_gram728_run0 0 0 2 3 (65117759929233) true = box12112_25_gram728_right := by decide +kernel

private def box12112_25_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram728_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b37286904210b263b3729071403170324391728591838673b263b372936276329271752172859183b26393627521b38772837183906281528052b832813251326032503292712130))).map Grid.toRows)
private def box12112_25_gram729_run0 : Option (Grid 12) := box12112_25_gram729_run0Rows.map Grid.ofRows
private theorem box12112_25_gram729_run0_eq : (box12112_25_gram728_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b37286904210b263b3729071403170324391728591838673b263b372936276329271752172859183b26393627521b38772837183906281528052b832813251326032503292712130)) = box12112_25_gram729_run0 := by decide +kernel

private def box12112_25_gram729_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram729_run0.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b372b263b37286904210b263))).map Grid.toRows)
private def box12112_25_gram729_run32 : Option (Grid 12) := box12112_25_gram729_run32Rows.map Grid.ofRows
private theorem box12112_25_gram729_run32_eq : (box12112_25_gram729_run0.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b372b263b37286904210b263)) = box12112_25_gram729_run32 := by decide +kernel

private theorem box12112_25_gram729_run : box12112_25_gram728_left.bind (run row12112Orientation.signs 47 0xb263b372b263b372b263b372b263b372b263b372b263b37286904210b263b3729071403170324391728591838673b263b372936276329271752172859183b26393627521b38772837183906281528052b832813251326032503292712130) = box12112_25_gram729_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb263b372b263b372b263b372b263b372b263b372b263b37286904210b263b3729071403170324391728591838673b263b372936276329271752172859183b26393627521b38772837183906281528052b832813251326032503292712130 box12112_25_gram729_run0_eq (box12112_25_gram729_run32_eq)

private def box12112_25_gram729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram729_run32 0 0 3 6 (31491043460220) false).map Grid.toRows)
private def box12112_25_gram729_left : Option (Grid 12) := box12112_25_gram729_leftRows.map Grid.ofRows
private theorem box12112_25_gram729_left_eq : splitChild? row12112Orientation.signs box12112_25_gram729_run32 0 0 3 6 (31491043460220) false = box12112_25_gram729_left := by decide +kernel

private def box12112_25_gram729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram729_run32 0 0 3 6 (31491043460220) true).map Grid.toRows)
private def box12112_25_gram729_right : Option (Grid 12) := box12112_25_gram729_rightRows.map Grid.ofRows
private theorem box12112_25_gram729_right_eq : splitChild? row12112Orientation.signs box12112_25_gram729_run32 0 0 3 6 (31491043460220) true = box12112_25_gram729_right := by decide +kernel

private def box12112_25_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram729_left.bind (run row12112Orientation.signs 32 0xb142b432b13242818461823143214296819692866194918364818690849064809086b263b3729362906284919071869092869183b2637063b372936290628632763261326032))).map Grid.toRows)
private def box12112_25_gram730_run0 : Option (Grid 12) := box12112_25_gram730_run0Rows.map Grid.ofRows
private theorem box12112_25_gram730_run0_eq : (box12112_25_gram729_left.bind (run row12112Orientation.signs 32 0xb142b432b13242818461823143214296819692866194918364818690849064809086b263b3729362906284919071869092869183b2637063b372936290628632763261326032)) = box12112_25_gram730_run0 := by decide +kernel

private def box12112_25_gram730_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram730_run0.bind (run row12112Orientation.signs 3 0xb142b432b132))).map Grid.toRows)
private def box12112_25_gram730_run32 : Option (Grid 12) := box12112_25_gram730_run32Rows.map Grid.ofRows
private theorem box12112_25_gram730_run32_eq : (box12112_25_gram730_run0.bind (run row12112Orientation.signs 3 0xb142b432b132)) = box12112_25_gram730_run32 := by decide +kernel

private theorem box12112_25_gram730_run : box12112_25_gram729_left.bind (run row12112Orientation.signs 35 0xb142b432b13242818461823143214296819692866194918364818690849064809086b263b3729362906284919071869092869183b2637063b372936290628632763261326032) = box12112_25_gram730_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb142b432b13242818461823143214296819692866194918364818690849064809086b263b3729362906284919071869092869183b2637063b372936290628632763261326032 box12112_25_gram730_run0_eq (box12112_25_gram730_run32_eq)

def box12112_25_gram730 : Tree 12 := .close 35 0xb142b432b13242818461823143214296819692866194918364818690849064809086b263b3729362906284919071869092869183b2637063b372936290628632763261326032
private theorem box12112_25_gram730_checked : box12112_25_gram730.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram729_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram730_run (by decide +kernel)

private def box12112_25_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram729_right.bind (run row12112Orientation.signs 32 0xb241b194b263426343b2b972b372b432b13242514321b98054ba4296b563b263b063b372b432b03264514251643054bab563b263b372b432425154bab563b263b372b43243919183b263b37293629271b263b37265326132))).map Grid.toRows)
private def box12112_25_gram731_run0 : Option (Grid 12) := box12112_25_gram731_run0Rows.map Grid.ofRows
private theorem box12112_25_gram731_run0_eq : (box12112_25_gram729_right.bind (run row12112Orientation.signs 32 0xb241b194b263426343b2b972b372b432b13242514321b98054ba4296b563b263b063b372b432b03264514251643054bab563b263b372b432425154bab563b263b372b43243919183b263b37293629271b263b37265326132)) = box12112_25_gram731_run0 := by decide +kernel

private def box12112_25_gram731_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram731_run0.bind (run row12112Orientation.signs 12 0xb241b194b263426343b2b972b372b432b13242514321b980))).map Grid.toRows)
private def box12112_25_gram731_run32 : Option (Grid 12) := box12112_25_gram731_run32Rows.map Grid.ofRows
private theorem box12112_25_gram731_run32_eq : (box12112_25_gram731_run0.bind (run row12112Orientation.signs 12 0xb241b194b263426343b2b972b372b432b13242514321b980)) = box12112_25_gram731_run32 := by decide +kernel

private theorem box12112_25_gram731_run : box12112_25_gram729_right.bind (run row12112Orientation.signs 44 0xb241b194b263426343b2b972b372b432b13242514321b98054ba4296b563b263b063b372b432b03264514251643054bab563b263b372b432425154bab563b263b372b43243919183b263b37293629271b263b37265326132) = box12112_25_gram731_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb241b194b263426343b2b972b372b432b13242514321b98054ba4296b563b263b063b372b432b03264514251643054bab563b263b372b432425154bab563b263b372b43243919183b263b37293629271b263b37265326132 box12112_25_gram731_run0_eq (box12112_25_gram731_run32_eq)

def box12112_25_gram731 : Tree 12 := .close 44 0xb241b194b263426343b2b972b372b432b13242514321b98054ba4296b563b263b063b372b432b03264514251643054bab563b263b372b432425154bab563b263b372b43243919183b263b37293629271b263b37265326132
private theorem box12112_25_gram731_checked : box12112_25_gram731.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram729_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram731_run (by decide +kernel)

def box12112_25_gram729 : Tree 12 := .split 47 0xb263b372b263b372b263b372b263b372b263b372b263b37286904210b263b3729071403170324391728591838673b263b372936276329271752172859183b26393627521b38772837183906281528052b832813251326032503292712130 3 6 (31491043460220) box12112_25_gram730 box12112_25_gram731
private theorem box12112_25_gram729_checked : box12112_25_gram729.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram728_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram729_run box12112_25_gram729_left_eq box12112_25_gram729_right_eq box12112_25_gram730_checked box12112_25_gram731_checked

private def box12112_25_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram728_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram732_run0 : Option (Grid 12) := box12112_25_gram732_run0Rows.map Grid.ofRows
private theorem box12112_25_gram732_run0_eq : (box12112_25_gram728_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram732_run0 := by decide +kernel

private theorem box12112_25_gram732_run : box12112_25_gram728_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram732_run0 :=
  box12112_25_gram732_run0_eq

def box12112_25_gram732 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram732_checked : box12112_25_gram732.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram728_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram732_run (by decide +kernel)

def box12112_25_gram728 : Tree 12 := .split 2 0xb1627283 2 3 (65117759929233) box12112_25_gram729 box12112_25_gram732
private theorem box12112_25_gram728_checked : box12112_25_gram728.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram727_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram728_run box12112_25_gram728_left_eq box12112_25_gram728_right_eq box12112_25_gram729_checked box12112_25_gram732_checked

private theorem box12112_25_gram733_run : box12112_25_gram727_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram727_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram727_right

private def box12112_25_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram727_right 0 0 2 3 (65117759929233) false).map Grid.toRows)
private def box12112_25_gram733_left : Option (Grid 12) := box12112_25_gram733_leftRows.map Grid.ofRows
private theorem box12112_25_gram733_left_eq : splitChild? row12112Orientation.signs box12112_25_gram727_right 0 0 2 3 (65117759929233) false = box12112_25_gram733_left := by decide +kernel

private def box12112_25_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram727_right 0 0 2 3 (65117759929233) true).map Grid.toRows)
private def box12112_25_gram733_right : Option (Grid 12) := box12112_25_gram733_rightRows.map Grid.ofRows
private theorem box12112_25_gram733_right_eq : splitChild? row12112Orientation.signs box12112_25_gram727_right 0 0 2 3 (65117759929233) true = box12112_25_gram733_right := by decide +kernel

private def box12112_25_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram733_left.bind (run row12112Orientation.signs 8 0x72857521728575217283b16251322130))).map Grid.toRows)
private def box12112_25_gram734_run0 : Option (Grid 12) := box12112_25_gram734_run0Rows.map Grid.ofRows
private theorem box12112_25_gram734_run0_eq : (box12112_25_gram733_left.bind (run row12112Orientation.signs 8 0x72857521728575217283b16251322130)) = box12112_25_gram734_run0 := by decide +kernel

private theorem box12112_25_gram734_run : box12112_25_gram733_left.bind (run row12112Orientation.signs 8 0x72857521728575217283b16251322130) = box12112_25_gram734_run0 :=
  box12112_25_gram734_run0_eq

private def box12112_25_gram734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram734_run0 0 0 3 6 (31491043460220) false).map Grid.toRows)
private def box12112_25_gram734_left : Option (Grid 12) := box12112_25_gram734_leftRows.map Grid.ofRows
private theorem box12112_25_gram734_left_eq : splitChild? row12112Orientation.signs box12112_25_gram734_run0 0 0 3 6 (31491043460220) false = box12112_25_gram734_left := by decide +kernel

private def box12112_25_gram734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram734_run0 0 0 3 6 (31491043460220) true).map Grid.toRows)
private def box12112_25_gram734_right : Option (Grid 12) := box12112_25_gram734_rightRows.map Grid.ofRows
private theorem box12112_25_gram734_right_eq : splitChild? row12112Orientation.signs box12112_25_gram734_run0 0 0 3 6 (31491043460220) true = box12112_25_gram734_right := by decide +kernel

private theorem box12112_25_gram735_run : box12112_25_gram734_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram734_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram734_left

private def box12112_25_gram735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram734_left 0 0 2 8 (-129203739988457) false).map Grid.toRows)
private def box12112_25_gram735_left : Option (Grid 12) := box12112_25_gram735_leftRows.map Grid.ofRows
private theorem box12112_25_gram735_left_eq : splitChild? row12112Orientation.signs box12112_25_gram734_left 0 0 2 8 (-129203739988457) false = box12112_25_gram735_left := by decide +kernel

private def box12112_25_gram735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram734_left 0 0 2 8 (-129203739988457) true).map Grid.toRows)
private def box12112_25_gram735_right : Option (Grid 12) := box12112_25_gram735_rightRows.map Grid.ofRows
private theorem box12112_25_gram735_right_eq : splitChild? row12112Orientation.signs box12112_25_gram734_left 0 0 2 8 (-129203739988457) true = box12112_25_gram735_right := by decide +kernel

private def box12112_25_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram735_left.bind (run row12112Orientation.signs 32 0xb263b37243917285b263b372b263b372936275217285b263b37271329271752172859183b263b3729362713275217285b263b372713275217285b263b372b263b372713275217285b263713292717521728575217283718381528132))).map Grid.toRows)
private def box12112_25_gram736_run0 : Option (Grid 12) := box12112_25_gram736_run0Rows.map Grid.ofRows
private theorem box12112_25_gram736_run0_eq : (box12112_25_gram735_left.bind (run row12112Orientation.signs 32 0xb263b37243917285b263b372b263b372936275217285b263b37271329271752172859183b263b3729362713275217285b263b372713275217285b263b372b263b372713275217285b263713292717521728575217283718381528132)) = box12112_25_gram736_run0 := by decide +kernel

private def box12112_25_gram736_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram736_run0.bind (run row12112Orientation.signs 14 0xb263b37243917285b263b372b263b372936275217285b263b3727132))).map Grid.toRows)
private def box12112_25_gram736_run32 : Option (Grid 12) := box12112_25_gram736_run32Rows.map Grid.ofRows
private theorem box12112_25_gram736_run32_eq : (box12112_25_gram736_run0.bind (run row12112Orientation.signs 14 0xb263b37243917285b263b372b263b372936275217285b263b3727132)) = box12112_25_gram736_run32 := by decide +kernel

private theorem box12112_25_gram736_run : box12112_25_gram735_left.bind (run row12112Orientation.signs 46 0xb263b37243917285b263b372b263b372936275217285b263b37271329271752172859183b263b3729362713275217285b263b372713275217285b263b372b263b372713275217285b263713292717521728575217283718381528132) = box12112_25_gram736_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xb263b37243917285b263b372b263b372936275217285b263b37271329271752172859183b263b3729362713275217285b263b372713275217285b263b372b263b372713275217285b263713292717521728575217283718381528132 box12112_25_gram736_run0_eq (box12112_25_gram736_run32_eq)

private def box12112_25_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram736_run32 0 0 2 3 (58787297332874) false).map Grid.toRows)
private def box12112_25_gram736_left : Option (Grid 12) := box12112_25_gram736_leftRows.map Grid.ofRows
private theorem box12112_25_gram736_left_eq : splitChild? row12112Orientation.signs box12112_25_gram736_run32 0 0 2 3 (58787297332874) false = box12112_25_gram736_left := by decide +kernel

private def box12112_25_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram736_run32 0 0 2 3 (58787297332874) true).map Grid.toRows)
private def box12112_25_gram736_right : Option (Grid 12) := box12112_25_gram736_rightRows.map Grid.ofRows
private theorem box12112_25_gram736_right_eq : splitChild? row12112Orientation.signs box12112_25_gram736_run32 0 0 2 3 (58787297332874) true = box12112_25_gram736_right := by decide +kernel

private def box12112_25_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram736_left.bind (run row12112Orientation.signs 11 0x51bab1a5a1949183b563b37293626532b13251322130))).map Grid.toRows)
private def box12112_25_gram737_run0 : Option (Grid 12) := box12112_25_gram737_run0Rows.map Grid.ofRows
private theorem box12112_25_gram737_run0_eq : (box12112_25_gram736_left.bind (run row12112Orientation.signs 11 0x51bab1a5a1949183b563b37293626532b13251322130)) = box12112_25_gram737_run0 := by decide +kernel

private theorem box12112_25_gram737_run : box12112_25_gram736_left.bind (run row12112Orientation.signs 11 0x51bab1a5a1949183b563b37293626532b13251322130) = box12112_25_gram737_run0 :=
  box12112_25_gram737_run0_eq

def box12112_25_gram737 : Tree 12 := .close 11 0x51bab1a5a1949183b563b37293626532b13251322130
private theorem box12112_25_gram737_checked : box12112_25_gram737.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram736_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram737_run (by decide +kernel)

private def box12112_25_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram736_right.bind (run row12112Orientation.signs 30 0xb1a4a194a982a152b432b132a2b143919271a251b3214210b1a5a194728391837183b563b2634253b372936281526532b13281325132927140312130))).map Grid.toRows)
private def box12112_25_gram738_run0 : Option (Grid 12) := box12112_25_gram738_run0Rows.map Grid.ofRows
private theorem box12112_25_gram738_run0_eq : (box12112_25_gram736_right.bind (run row12112Orientation.signs 30 0xb1a4a194a982a152b432b132a2b143919271a251b3214210b1a5a194728391837183b563b2634253b372936281526532b13281325132927140312130)) = box12112_25_gram738_run0 := by decide +kernel

private theorem box12112_25_gram738_run : box12112_25_gram736_right.bind (run row12112Orientation.signs 30 0xb1a4a194a982a152b432b132a2b143919271a251b3214210b1a5a194728391837183b563b2634253b372936281526532b13281325132927140312130) = box12112_25_gram738_run0 :=
  box12112_25_gram738_run0_eq

def box12112_25_gram738 : Tree 12 := .close 30 0xb1a4a194a982a152b432b132a2b143919271a251b3214210b1a5a194728391837183b563b2634253b372936281526532b13281325132927140312130
private theorem box12112_25_gram738_checked : box12112_25_gram738.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram736_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram738_run (by decide +kernel)

def box12112_25_gram736 : Tree 12 := .split 46 0xb263b37243917285b263b372b263b372936275217285b263b37271329271752172859183b263b3729362713275217285b263b372713275217285b263b372b263b372713275217285b263713292717521728575217283718381528132 2 3 (58787297332874) box12112_25_gram737 box12112_25_gram738
private theorem box12112_25_gram736_checked : box12112_25_gram736.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram735_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram736_run box12112_25_gram736_left_eq box12112_25_gram736_right_eq box12112_25_gram737_checked box12112_25_gram738_checked

private def box12112_25_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram735_right.bind (run row12112Orientation.signs 6 0xb372b263b372b26372835382))).map Grid.toRows)
private def box12112_25_gram739_run0 : Option (Grid 12) := box12112_25_gram739_run0Rows.map Grid.ofRows
private theorem box12112_25_gram739_run0_eq : (box12112_25_gram735_right.bind (run row12112Orientation.signs 6 0xb372b263b372b26372835382)) = box12112_25_gram739_run0 := by decide +kernel

private theorem box12112_25_gram739_run : box12112_25_gram735_right.bind (run row12112Orientation.signs 6 0xb372b263b372b26372835382) = box12112_25_gram739_run0 :=
  box12112_25_gram739_run0_eq

private def box12112_25_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram739_run0 0 0 2 3 (58787297332874) false).map Grid.toRows)
private def box12112_25_gram739_left : Option (Grid 12) := box12112_25_gram739_leftRows.map Grid.ofRows
private theorem box12112_25_gram739_left_eq : splitChild? row12112Orientation.signs box12112_25_gram739_run0 0 0 2 3 (58787297332874) false = box12112_25_gram739_left := by decide +kernel

private def box12112_25_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram739_run0 0 0 2 3 (58787297332874) true).map Grid.toRows)
private def box12112_25_gram739_right : Option (Grid 12) := box12112_25_gram739_rightRows.map Grid.ofRows
private theorem box12112_25_gram739_right_eq : splitChild? row12112Orientation.signs box12112_25_gram739_run0 0 0 2 3 (58787297332874) true = box12112_25_gram739_right := by decide +kernel

private def box12112_25_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram739_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130))).map Grid.toRows)
private def box12112_25_gram740_run0 : Option (Grid 12) := box12112_25_gram740_run0Rows.map Grid.ofRows
private theorem box12112_25_gram740_run0_eq : (box12112_25_gram739_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130)) = box12112_25_gram740_run0 := by decide +kernel

private theorem box12112_25_gram740_run : box12112_25_gram739_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130) = box12112_25_gram740_run0 :=
  box12112_25_gram740_run0_eq

def box12112_25_gram740 : Tree 12 := .close 11 0xb1a5a1949183b56393626532b1328132513292712130
private theorem box12112_25_gram740_checked : box12112_25_gram740.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram739_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram740_run (by decide +kernel)

private def box12112_25_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram739_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130))).map Grid.toRows)
private def box12112_25_gram741_run0 : Option (Grid 12) := box12112_25_gram741_run0Rows.map Grid.ofRows
private theorem box12112_25_gram741_run0_eq : (box12112_25_gram739_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130)) = box12112_25_gram741_run0 := by decide +kernel

private theorem box12112_25_gram741_run : box12112_25_gram739_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130) = box12112_25_gram741_run0 :=
  box12112_25_gram741_run0_eq

def box12112_25_gram741 : Tree 12 := .close 11 0xb1a5a1949183b56393626532b1328132513292712130
private theorem box12112_25_gram741_checked : box12112_25_gram741.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram739_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram741_run (by decide +kernel)

def box12112_25_gram739 : Tree 12 := .split 6 0xb372b263b372b26372835382 2 3 (58787297332874) box12112_25_gram740 box12112_25_gram741
private theorem box12112_25_gram739_checked : box12112_25_gram739.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram735_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram739_run box12112_25_gram739_left_eq box12112_25_gram739_right_eq box12112_25_gram740_checked box12112_25_gram741_checked

def box12112_25_gram735 : Tree 12 := .split 0 0x0 2 8 (-129203739988457) box12112_25_gram736 box12112_25_gram739
private theorem box12112_25_gram735_checked : box12112_25_gram735.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram734_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram735_run box12112_25_gram735_left_eq box12112_25_gram735_right_eq box12112_25_gram736_checked box12112_25_gram739_checked

private def box12112_25_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram734_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372728575637683b2636532))).map Grid.toRows)
private def box12112_25_gram742_run0 : Option (Grid 12) := box12112_25_gram742_run0Rows.map Grid.ofRows
private theorem box12112_25_gram742_run0_eq : (box12112_25_gram734_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372728575637683b2636532)) = box12112_25_gram742_run0 := by decide +kernel

private theorem box12112_25_gram742_run : box12112_25_gram734_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372728575637683b2636532) = box12112_25_gram742_run0 :=
  box12112_25_gram742_run0_eq

private def box12112_25_gram742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram742_run0 0 0 2 8 (-129203739988457) false).map Grid.toRows)
private def box12112_25_gram742_left : Option (Grid 12) := box12112_25_gram742_leftRows.map Grid.ofRows
private theorem box12112_25_gram742_left_eq : splitChild? row12112Orientation.signs box12112_25_gram742_run0 0 0 2 8 (-129203739988457) false = box12112_25_gram742_left := by decide +kernel

private def box12112_25_gram742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram742_run0 0 0 2 8 (-129203739988457) true).map Grid.toRows)
private def box12112_25_gram742_right : Option (Grid 12) := box12112_25_gram742_rightRows.map Grid.ofRows
private theorem box12112_25_gram742_right_eq : splitChild? row12112Orientation.signs box12112_25_gram742_run0 0 0 2 8 (-129203739988457) true = box12112_25_gram742_right := by decide +kernel

private def box12112_25_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram742_left.bind (run row12112Orientation.signs 28 0x7285b263b37275217285b263b372b263b372713275217285b263b372713275217285b263b372713275217285752172857283718381528132))).map Grid.toRows)
private def box12112_25_gram743_run0 : Option (Grid 12) := box12112_25_gram743_run0Rows.map Grid.ofRows
private theorem box12112_25_gram743_run0_eq : (box12112_25_gram742_left.bind (run row12112Orientation.signs 28 0x7285b263b37275217285b263b372b263b372713275217285b263b372713275217285b263b372713275217285752172857283718381528132)) = box12112_25_gram743_run0 := by decide +kernel

private theorem box12112_25_gram743_run : box12112_25_gram742_left.bind (run row12112Orientation.signs 28 0x7285b263b37275217285b263b372b263b372713275217285b263b372713275217285b263b372713275217285752172857283718381528132) = box12112_25_gram743_run0 :=
  box12112_25_gram743_run0_eq

private def box12112_25_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram743_run0 0 0 2 3 (58787297332874) false).map Grid.toRows)
private def box12112_25_gram743_left : Option (Grid 12) := box12112_25_gram743_leftRows.map Grid.ofRows
private theorem box12112_25_gram743_left_eq : splitChild? row12112Orientation.signs box12112_25_gram743_run0 0 0 2 3 (58787297332874) false = box12112_25_gram743_left := by decide +kernel

private def box12112_25_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram743_run0 0 0 2 3 (58787297332874) true).map Grid.toRows)
private def box12112_25_gram743_right : Option (Grid 12) := box12112_25_gram743_rightRows.map Grid.ofRows
private theorem box12112_25_gram743_right_eq : splitChild? row12112Orientation.signs box12112_25_gram743_run0 0 0 2 3 (58787297332874) true = box12112_25_gram743_right := by decide +kernel

private def box12112_25_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram743_left.bind (run row12112Orientation.signs 11 0x51bab1a5a1949183b56393626532b132513292712130))).map Grid.toRows)
private def box12112_25_gram744_run0 : Option (Grid 12) := box12112_25_gram744_run0Rows.map Grid.ofRows
private theorem box12112_25_gram744_run0_eq : (box12112_25_gram743_left.bind (run row12112Orientation.signs 11 0x51bab1a5a1949183b56393626532b132513292712130)) = box12112_25_gram744_run0 := by decide +kernel

private theorem box12112_25_gram744_run : box12112_25_gram743_left.bind (run row12112Orientation.signs 11 0x51bab1a5a1949183b56393626532b132513292712130) = box12112_25_gram744_run0 :=
  box12112_25_gram744_run0_eq

def box12112_25_gram744 : Tree 12 := .close 11 0x51bab1a5a1949183b56393626532b132513292712130
private theorem box12112_25_gram744_checked : box12112_25_gram744.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram743_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram744_run (by decide +kernel)

private def box12112_25_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram743_right.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a1949183b563b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_25_gram745_run0 : Option (Grid 12) := box12112_25_gram745_run0Rows.map Grid.ofRows
private theorem box12112_25_gram745_run0_eq : (box12112_25_gram743_right.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a1949183b563b37293626532b1328132513292712130)) = box12112_25_gram745_run0 := by decide +kernel

private theorem box12112_25_gram745_run : box12112_25_gram743_right.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a1949183b563b37293626532b1328132513292712130) = box12112_25_gram745_run0 :=
  box12112_25_gram745_run0_eq

def box12112_25_gram745 : Tree 12 := .close 17 0xb1a2a152a2b1a25151bab1a5a1949183b563b37293626532b1328132513292712130
private theorem box12112_25_gram745_checked : box12112_25_gram745.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram743_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram745_run (by decide +kernel)

def box12112_25_gram743 : Tree 12 := .split 28 0x7285b263b37275217285b263b372b263b372713275217285b263b372713275217285b263b372713275217285752172857283718381528132 2 3 (58787297332874) box12112_25_gram744 box12112_25_gram745
private theorem box12112_25_gram743_checked : box12112_25_gram743.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram742_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram743_run box12112_25_gram743_left_eq box12112_25_gram743_right_eq box12112_25_gram744_checked box12112_25_gram745_checked

private def box12112_25_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram742_right.bind (run row12112Orientation.signs 27 0xb1a5a1949183815251baa152b132a253b372a3b5b563b263b37293629271a3b6b263b372a632b263b372653251327283b2635382b372))).map Grid.toRows)
private def box12112_25_gram746_run0 : Option (Grid 12) := box12112_25_gram746_run0Rows.map Grid.ofRows
private theorem box12112_25_gram746_run0_eq : (box12112_25_gram742_right.bind (run row12112Orientation.signs 27 0xb1a5a1949183815251baa152b132a253b372a3b5b563b263b37293629271a3b6b263b372a632b263b372653251327283b2635382b372)) = box12112_25_gram746_run0 := by decide +kernel

private theorem box12112_25_gram746_run : box12112_25_gram742_right.bind (run row12112Orientation.signs 27 0xb1a5a1949183815251baa152b132a253b372a3b5b563b263b37293629271a3b6b263b372a632b263b372653251327283b2635382b372) = box12112_25_gram746_run0 :=
  box12112_25_gram746_run0_eq

def box12112_25_gram746 : Tree 12 := .close 27 0xb1a5a1949183815251baa152b132a253b372a3b5b563b263b37293629271a3b6b263b372a632b263b372653251327283b2635382b372
private theorem box12112_25_gram746_checked : box12112_25_gram746.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram742_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram746_run (by decide +kernel)

def box12112_25_gram742 : Tree 12 := .split 9 0xb263b372b263b372728575637683b2636532 2 8 (-129203739988457) box12112_25_gram743 box12112_25_gram746
private theorem box12112_25_gram742_checked : box12112_25_gram742.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram734_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram742_run box12112_25_gram742_left_eq box12112_25_gram742_right_eq box12112_25_gram743_checked box12112_25_gram746_checked

def box12112_25_gram734 : Tree 12 := .split 8 0x72857521728575217283b16251322130 3 6 (31491043460220) box12112_25_gram735 box12112_25_gram742
private theorem box12112_25_gram734_checked : box12112_25_gram734.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram733_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram734_run box12112_25_gram734_left_eq box12112_25_gram734_right_eq box12112_25_gram735_checked box12112_25_gram742_checked

private def box12112_25_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram733_right.bind (run row12112Orientation.signs 10 0x728592717521728575217283b162813251322130))).map Grid.toRows)
private def box12112_25_gram747_run0 : Option (Grid 12) := box12112_25_gram747_run0Rows.map Grid.ofRows
private theorem box12112_25_gram747_run0_eq : (box12112_25_gram733_right.bind (run row12112Orientation.signs 10 0x728592717521728575217283b162813251322130)) = box12112_25_gram747_run0 := by decide +kernel

private theorem box12112_25_gram747_run : box12112_25_gram733_right.bind (run row12112Orientation.signs 10 0x728592717521728575217283b162813251322130) = box12112_25_gram747_run0 :=
  box12112_25_gram747_run0_eq

private def box12112_25_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram747_run0 0 0 3 6 (31491043460220) false).map Grid.toRows)
private def box12112_25_gram747_left : Option (Grid 12) := box12112_25_gram747_leftRows.map Grid.ofRows
private theorem box12112_25_gram747_left_eq : splitChild? row12112Orientation.signs box12112_25_gram747_run0 0 0 3 6 (31491043460220) false = box12112_25_gram747_left := by decide +kernel

private def box12112_25_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram747_run0 0 0 3 6 (31491043460220) true).map Grid.toRows)
private def box12112_25_gram747_right : Option (Grid 12) := box12112_25_gram747_rightRows.map Grid.ofRows
private theorem box12112_25_gram747_right_eq : splitChild? row12112Orientation.signs box12112_25_gram747_run0 0 0 3 6 (31491043460220) true = box12112_25_gram747_right := by decide +kernel

private def box12112_25_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram747_left.bind (run row12112Orientation.signs 10 0x8690907191838673706393629062763261326032))).map Grid.toRows)
private def box12112_25_gram748_run0 : Option (Grid 12) := box12112_25_gram748_run0Rows.map Grid.ofRows
private theorem box12112_25_gram748_run0_eq : (box12112_25_gram747_left.bind (run row12112Orientation.signs 10 0x8690907191838673706393629062763261326032)) = box12112_25_gram748_run0 := by decide +kernel

private theorem box12112_25_gram748_run : box12112_25_gram747_left.bind (run row12112Orientation.signs 10 0x8690907191838673706393629062763261326032) = box12112_25_gram748_run0 :=
  box12112_25_gram748_run0_eq

private def box12112_25_gram748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram748_run0 0 0 2 8 (-129203739988457) false).map Grid.toRows)
private def box12112_25_gram748_left : Option (Grid 12) := box12112_25_gram748_leftRows.map Grid.ofRows
private theorem box12112_25_gram748_left_eq : splitChild? row12112Orientation.signs box12112_25_gram748_run0 0 0 2 8 (-129203739988457) false = box12112_25_gram748_left := by decide +kernel

private def box12112_25_gram748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram748_run0 0 0 2 8 (-129203739988457) true).map Grid.toRows)
private def box12112_25_gram748_right : Option (Grid 12) := box12112_25_gram748_rightRows.map Grid.ofRows
private theorem box12112_25_gram748_right_eq : splitChild? row12112Orientation.signs box12112_25_gram748_run0 0 0 2 8 (-129203739988457) true = box12112_25_gram748_right := by decide +kernel

private def box12112_25_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram748_left.bind (run row12112Orientation.signs 16 0x6198819681938692938291729362927192867285728391837183815286328132))).map Grid.toRows)
private def box12112_25_gram749_run0 : Option (Grid 12) := box12112_25_gram749_run0Rows.map Grid.ofRows
private theorem box12112_25_gram749_run0_eq : (box12112_25_gram748_left.bind (run row12112Orientation.signs 16 0x6198819681938692938291729362927192867285728391837183815286328132)) = box12112_25_gram749_run0 := by decide +kernel

private theorem box12112_25_gram749_run : box12112_25_gram748_left.bind (run row12112Orientation.signs 16 0x6198819681938692938291729362927192867285728391837183815286328132) = box12112_25_gram749_run0 :=
  box12112_25_gram749_run0_eq

def box12112_25_gram749 : Tree 12 := .close 16 0x6198819681938692938291729362927192867285728391837183815286328132
private theorem box12112_25_gram749_checked : box12112_25_gram749.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram748_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram749_run (by decide +kernel)

private def box12112_25_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram748_right.bind (run row12112Orientation.signs 3 0x907171838152))).map Grid.toRows)
private def box12112_25_gram750_run0 : Option (Grid 12) := box12112_25_gram750_run0Rows.map Grid.ofRows
private theorem box12112_25_gram750_run0_eq : (box12112_25_gram748_right.bind (run row12112Orientation.signs 3 0x907171838152)) = box12112_25_gram750_run0 := by decide +kernel

private theorem box12112_25_gram750_run : box12112_25_gram748_right.bind (run row12112Orientation.signs 3 0x907171838152) = box12112_25_gram750_run0 :=
  box12112_25_gram750_run0_eq

private def box12112_25_gram750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram750_run0 0 0 2 3 (71448222525592) false).map Grid.toRows)
private def box12112_25_gram750_left : Option (Grid 12) := box12112_25_gram750_leftRows.map Grid.ofRows
private theorem box12112_25_gram750_left_eq : splitChild? row12112Orientation.signs box12112_25_gram750_run0 0 0 2 3 (71448222525592) false = box12112_25_gram750_left := by decide +kernel

private def box12112_25_gram750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram750_run0 0 0 2 3 (71448222525592) true).map Grid.toRows)
private def box12112_25_gram750_right : Option (Grid 12) := box12112_25_gram750_rightRows.map Grid.ofRows
private theorem box12112_25_gram750_right_eq : splitChild? row12112Orientation.signs box12112_25_gram750_run0 0 0 2 3 (71448222525592) true = box12112_25_gram750_right := by decide +kernel

private def box12112_25_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram750_left.bind (run row12112Orientation.signs 15 0x619464304063403143214253439154614210918393626532613251322130))).map Grid.toRows)
private def box12112_25_gram751_run0 : Option (Grid 12) := box12112_25_gram751_run0Rows.map Grid.ofRows
private theorem box12112_25_gram751_run0_eq : (box12112_25_gram750_left.bind (run row12112Orientation.signs 15 0x619464304063403143214253439154614210918393626532613251322130)) = box12112_25_gram751_run0 := by decide +kernel

private theorem box12112_25_gram751_run : box12112_25_gram750_left.bind (run row12112Orientation.signs 15 0x619464304063403143214253439154614210918393626532613251322130) = box12112_25_gram751_run0 :=
  box12112_25_gram751_run0_eq

def box12112_25_gram751 : Tree 12 := .close 15 0x619464304063403143214253439154614210918393626532613251322130
private theorem box12112_25_gram751_checked : box12112_25_gram751.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram750_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram751_run (by decide +kernel)

private def box12112_25_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram750_right.bind (run row12112Orientation.signs 32 0x86418690819680969086819391838163936290629271907186909286706376328491907190318690728391837183706393629062815280528632763281326132603250322130))).map Grid.toRows)
private def box12112_25_gram752_run0 : Option (Grid 12) := box12112_25_gram752_run0Rows.map Grid.ofRows
private theorem box12112_25_gram752_run0_eq : (box12112_25_gram750_right.bind (run row12112Orientation.signs 32 0x86418690819680969086819391838163936290629271907186909286706376328491907190318690728391837183706393629062815280528632763281326132603250322130)) = box12112_25_gram752_run0 := by decide +kernel

private def box12112_25_gram752_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram752_run0.bind (run row12112Orientation.signs 3 0x864186908196))).map Grid.toRows)
private def box12112_25_gram752_run32 : Option (Grid 12) := box12112_25_gram752_run32Rows.map Grid.ofRows
private theorem box12112_25_gram752_run32_eq : (box12112_25_gram752_run0.bind (run row12112Orientation.signs 3 0x864186908196)) = box12112_25_gram752_run32 := by decide +kernel

private theorem box12112_25_gram752_run : box12112_25_gram750_right.bind (run row12112Orientation.signs 35 0x86418690819680969086819391838163936290629271907186909286706376328491907190318690728391837183706393629062815280528632763281326132603250322130) = box12112_25_gram752_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x86418690819680969086819391838163936290629271907186909286706376328491907190318690728391837183706393629062815280528632763281326132603250322130 box12112_25_gram752_run0_eq (box12112_25_gram752_run32_eq)

def box12112_25_gram752 : Tree 12 := .close 35 0x86418690819680969086819391838163936290629271907186909286706376328491907190318690728391837183706393629062815280528632763281326132603250322130
private theorem box12112_25_gram752_checked : box12112_25_gram752.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram750_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram752_run (by decide +kernel)

def box12112_25_gram750 : Tree 12 := .split 3 0x907171838152 2 3 (71448222525592) box12112_25_gram751 box12112_25_gram752
private theorem box12112_25_gram750_checked : box12112_25_gram750.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram748_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram750_run box12112_25_gram750_left_eq box12112_25_gram750_right_eq box12112_25_gram751_checked box12112_25_gram752_checked

def box12112_25_gram748 : Tree 12 := .split 10 0x8690907191838673706393629062763261326032 2 8 (-129203739988457) box12112_25_gram749 box12112_25_gram750
private theorem box12112_25_gram748_checked : box12112_25_gram748.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram747_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram748_run box12112_25_gram748_left_eq box12112_25_gram748_right_eq box12112_25_gram749_checked box12112_25_gram750_checked

private def box12112_25_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram747_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3728673b263936276326032))).map Grid.toRows)
private def box12112_25_gram753_run0 : Option (Grid 12) := box12112_25_gram753_run0Rows.map Grid.ofRows
private theorem box12112_25_gram753_run0_eq : (box12112_25_gram747_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3728673b263936276326032)) = box12112_25_gram753_run0 := by decide +kernel

private theorem box12112_25_gram753_run : box12112_25_gram747_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3728673b263936276326032) = box12112_25_gram753_run0 :=
  box12112_25_gram753_run0_eq

private def box12112_25_gram753_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram753_run0 0 0 2 8 (-129203739988457) false).map Grid.toRows)
private def box12112_25_gram753_left : Option (Grid 12) := box12112_25_gram753_leftRows.map Grid.ofRows
private theorem box12112_25_gram753_left_eq : splitChild? row12112Orientation.signs box12112_25_gram753_run0 0 0 2 8 (-129203739988457) false = box12112_25_gram753_left := by decide +kernel

private def box12112_25_gram753_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram753_run0 0 0 2 8 (-129203739988457) true).map Grid.toRows)
private def box12112_25_gram753_right : Option (Grid 12) := box12112_25_gram753_rightRows.map Grid.ofRows
private theorem box12112_25_gram753_right_eq : splitChild? row12112Orientation.signs box12112_25_gram753_run0 0 0 2 8 (-129203739988457) true = box12112_25_gram753_right := by decide +kernel

private def box12112_25_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram753_left.bind (run row12112Orientation.signs 32 0xb241b421b480423043104296409692869086b263b372b17290314031869064309183b263b0634063b872b3729362849143919071903140319286728591838673b2637063b3729362763243919271752192867285728391837183b863b263b372815286328132))).map Grid.toRows)
private def box12112_25_gram754_run0 : Option (Grid 12) := box12112_25_gram754_run0Rows.map Grid.ofRows
private theorem box12112_25_gram754_run0_eq : (box12112_25_gram753_left.bind (run row12112Orientation.signs 32 0xb241b421b480423043104296409692869086b263b372b17290314031869064309183b263b0634063b872b3729362849143919071903140319286728591838673b2637063b3729362763243919271752192867285728391837183b863b263b372815286328132)) = box12112_25_gram754_run0 := by decide +kernel

private def box12112_25_gram754_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram754_run0.bind (run row12112Orientation.signs 19 0xb241b421b480423043104296409692869086b263b372b17290314031869064309183b263b063))).map Grid.toRows)
private def box12112_25_gram754_run32 : Option (Grid 12) := box12112_25_gram754_run32Rows.map Grid.ofRows
private theorem box12112_25_gram754_run32_eq : (box12112_25_gram754_run0.bind (run row12112Orientation.signs 19 0xb241b421b480423043104296409692869086b263b372b17290314031869064309183b263b063)) = box12112_25_gram754_run32 := by decide +kernel

private theorem box12112_25_gram754_run : box12112_25_gram753_left.bind (run row12112Orientation.signs 51 0xb241b421b480423043104296409692869086b263b372b17290314031869064309183b263b0634063b872b3729362849143919071903140319286728591838673b2637063b3729362763243919271752192867285728391837183b863b263b372815286328132) = box12112_25_gram754_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xb241b421b480423043104296409692869086b263b372b17290314031869064309183b263b0634063b872b3729362849143919071903140319286728591838673b2637063b3729362763243919271752192867285728391837183b863b263b372815286328132 box12112_25_gram754_run0_eq (box12112_25_gram754_run32_eq)

def box12112_25_gram754 : Tree 12 := .close 51 0xb241b421b480423043104296409692869086b263b372b17290314031869064309183b263b0634063b872b3729362849143919071903140319286728591838673b2637063b3729362763243919271752192867285728391837183b863b263b372815286328132
private theorem box12112_25_gram754_checked : box12112_25_gram754.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram753_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram754_run (by decide +kernel)

private def box12112_25_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram753_right.bind (run row12112Orientation.signs 21 0xb263b372b263b3724031b263b37243917285b263b372936292717521728591837183b263b37281528132))).map Grid.toRows)
private def box12112_25_gram755_run0 : Option (Grid 12) := box12112_25_gram755_run0Rows.map Grid.ofRows
private theorem box12112_25_gram755_run0_eq : (box12112_25_gram753_right.bind (run row12112Orientation.signs 21 0xb263b372b263b3724031b263b37243917285b263b372936292717521728591837183b263b37281528132)) = box12112_25_gram755_run0 := by decide +kernel

private theorem box12112_25_gram755_run : box12112_25_gram753_right.bind (run row12112Orientation.signs 21 0xb263b372b263b3724031b263b37243917285b263b372936292717521728591837183b263b37281528132) = box12112_25_gram755_run0 :=
  box12112_25_gram755_run0_eq

private def box12112_25_gram755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram755_run0 0 0 2 3 (71448222525592) false).map Grid.toRows)
private def box12112_25_gram755_left : Option (Grid 12) := box12112_25_gram755_leftRows.map Grid.ofRows
private theorem box12112_25_gram755_left_eq : splitChild? row12112Orientation.signs box12112_25_gram755_run0 0 0 2 3 (71448222525592) false = box12112_25_gram755_left := by decide +kernel

private def box12112_25_gram755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram755_run0 0 0 2 3 (71448222525592) true).map Grid.toRows)
private def box12112_25_gram755_right : Option (Grid 12) := box12112_25_gram755_rightRows.map Grid.ofRows
private theorem box12112_25_gram755_right_eq : splitChild? row12112Orientation.signs box12112_25_gram755_run0 0 0 2 3 (71448222525592) true = box12112_25_gram755_right := by decide +kernel

private def box12112_25_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram755_left.bind (run row12112Orientation.signs 26 0x42b3b26342636453b3724361645154bab563b263b372b4324321b2634253b3724391546142107283918393626532613251322130))).map Grid.toRows)
private def box12112_25_gram756_run0 : Option (Grid 12) := box12112_25_gram756_run0Rows.map Grid.ofRows
private theorem box12112_25_gram756_run0_eq : (box12112_25_gram755_left.bind (run row12112Orientation.signs 26 0x42b3b26342636453b3724361645154bab563b263b372b4324321b2634253b3724391546142107283918393626532613251322130)) = box12112_25_gram756_run0 := by decide +kernel

private theorem box12112_25_gram756_run : box12112_25_gram755_left.bind (run row12112Orientation.signs 26 0x42b3b26342636453b3724361645154bab563b263b372b4324321b2634253b3724391546142107283918393626532613251322130) = box12112_25_gram756_run0 :=
  box12112_25_gram756_run0_eq

def box12112_25_gram756 : Tree 12 := .close 26 0x42b3b26342636453b3724361645154bab563b263b372b4324321b2634253b3724391546142107283918393626532613251322130
private theorem box12112_25_gram756_checked : box12112_25_gram756.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram755_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram756_run (by decide +kernel)

private def box12112_25_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram755_right.bind (run row12112Orientation.signs 32 0x8173816371b2b142b43242b1436164514251b4218690423054ba429640966194b563b263b372b172b43290716451425140314321643054ba7285b563b2637063b3727632b4324391752142107285728391837183b2634253b3729362906281528052653281326132513260325032927175212130))).map Grid.toRows)
private def box12112_25_gram757_run0 : Option (Grid 12) := box12112_25_gram757_run0Rows.map Grid.ofRows
private theorem box12112_25_gram757_run0_eq : (box12112_25_gram755_right.bind (run row12112Orientation.signs 32 0x8173816371b2b142b43242b1436164514251b4218690423054ba429640966194b563b263b372b172b43290716451425140314321643054ba7285b563b2637063b3727632b4324391752142107285728391837183b2634253b3729362906281528052653281326132513260325032927175212130)) = box12112_25_gram757_run0 := by decide +kernel

private def box12112_25_gram757_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram757_run0.bind (run row12112Orientation.signs 26 0x8173816371b2b142b43242b1436164514251b4218690423054ba429640966194b563b263b372b172b43290716451425140314321))).map Grid.toRows)
private def box12112_25_gram757_run32 : Option (Grid 12) := box12112_25_gram757_run32Rows.map Grid.ofRows
private theorem box12112_25_gram757_run32_eq : (box12112_25_gram757_run0.bind (run row12112Orientation.signs 26 0x8173816371b2b142b43242b1436164514251b4218690423054ba429640966194b563b263b372b172b43290716451425140314321)) = box12112_25_gram757_run32 := by decide +kernel

private theorem box12112_25_gram757_run : box12112_25_gram755_right.bind (run row12112Orientation.signs 58 0x8173816371b2b142b43242b1436164514251b4218690423054ba429640966194b563b263b372b172b43290716451425140314321643054ba7285b563b2637063b3727632b4324391752142107285728391837183b2634253b3729362906281528052653281326132513260325032927175212130) = box12112_25_gram757_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0x8173816371b2b142b43242b1436164514251b4218690423054ba429640966194b563b263b372b172b43290716451425140314321643054ba7285b563b2637063b3727632b4324391752142107285728391837183b2634253b3729362906281528052653281326132513260325032927175212130 box12112_25_gram757_run0_eq (box12112_25_gram757_run32_eq)

def box12112_25_gram757 : Tree 12 := .close 58 0x8173816371b2b142b43242b1436164514251b4218690423054ba429640966194b563b263b372b172b43290716451425140314321643054ba7285b563b2637063b3727632b4324391752142107285728391837183b2634253b3729362906281528052653281326132513260325032927175212130
private theorem box12112_25_gram757_checked : box12112_25_gram757.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram755_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram757_run (by decide +kernel)

def box12112_25_gram755 : Tree 12 := .split 21 0xb263b372b263b3724031b263b37243917285b263b372936292717521728591837183b263b37281528132 2 3 (71448222525592) box12112_25_gram756 box12112_25_gram757
private theorem box12112_25_gram755_checked : box12112_25_gram755.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram753_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram755_run box12112_25_gram755_left_eq box12112_25_gram755_right_eq box12112_25_gram756_checked box12112_25_gram757_checked

def box12112_25_gram753 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3728673b263936276326032 2 8 (-129203739988457) box12112_25_gram754 box12112_25_gram755
private theorem box12112_25_gram753_checked : box12112_25_gram753.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram747_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram753_run box12112_25_gram753_left_eq box12112_25_gram753_right_eq box12112_25_gram754_checked box12112_25_gram755_checked

def box12112_25_gram747 : Tree 12 := .split 10 0x728592717521728575217283b162813251322130 3 6 (31491043460220) box12112_25_gram748 box12112_25_gram753
private theorem box12112_25_gram747_checked : box12112_25_gram747.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram733_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram747_run box12112_25_gram747_left_eq box12112_25_gram747_right_eq box12112_25_gram748_checked box12112_25_gram753_checked

def box12112_25_gram733 : Tree 12 := .split 0 0x0 2 3 (65117759929233) box12112_25_gram734 box12112_25_gram747
private theorem box12112_25_gram733_checked : box12112_25_gram733.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram727_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram733_run box12112_25_gram733_left_eq box12112_25_gram733_right_eq box12112_25_gram734_checked box12112_25_gram747_checked

def box12112_25_gram727 : Tree 12 := .split 5 0x50635162653261326032 2 8 (-140544712837055) box12112_25_gram728 box12112_25_gram733
theorem box12112_25_gram727_checked : box12112_25_gram727.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram726_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram727_run box12112_25_gram727_left_eq box12112_25_gram727_right_eq box12112_25_gram728_checked box12112_25_gram733_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

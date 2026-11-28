module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17457 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17457_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17457Pattern row17457Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box17457_2_start : Option (Grid 12) := box17457_2_startRows.map Grid.ofRows
private theorem box17457_2_start_eq : (some (angleStart row17457Pattern row17457Cuts (204526754952379, 204896190859312))) = box17457_2_start := by decide +kernel

private def box17457_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_start.bind (run row17457Orientation.signs 1 0x6194))).map Grid.toRows)
private def box17457_2_gram0_run0 : Option (Grid 12) := box17457_2_gram0_run0Rows.map Grid.ofRows
private theorem box17457_2_gram0_run0_eq : (box17457_2_start.bind (run row17457Orientation.signs 1 0x6194)) = box17457_2_gram0_run0 := by decide +kernel

private theorem box17457_2_gram0_run : box17457_2_start.bind (run row17457Orientation.signs 1 0x6194) = box17457_2_gram0_run0 :=
  box17457_2_gram0_run0_eq

private def box17457_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_2_gram0_run0 0 0 3 5 (-110324860391599) false).map Grid.toRows)
private def box17457_2_gram0_left : Option (Grid 12) := box17457_2_gram0_leftRows.map Grid.ofRows
private theorem box17457_2_gram0_left_eq : splitChild? row17457Orientation.signs box17457_2_gram0_run0 0 0 3 5 (-110324860391599) false = box17457_2_gram0_left := by decide +kernel

private def box17457_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_2_gram0_run0 0 0 3 5 (-110324860391599) true).map Grid.toRows)
private def box17457_2_gram0_right : Option (Grid 12) := box17457_2_gram0_rightRows.map Grid.ofRows
private theorem box17457_2_gram0_right_eq : splitChild? row17457Orientation.signs box17457_2_gram0_run0 0 0 3 5 (-110324860391599) true = box17457_2_gram0_right := by decide +kernel

private def box17457_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_gram0_left.bind (run row17457Orientation.signs 13 0x639464904031432040314320403132a54375a354508342537352))).map Grid.toRows)
private def box17457_2_gram1_run0 : Option (Grid 12) := box17457_2_gram1_run0Rows.map Grid.ofRows
private theorem box17457_2_gram1_run0_eq : (box17457_2_gram0_left.bind (run row17457Orientation.signs 13 0x639464904031432040314320403132a54375a354508342537352)) = box17457_2_gram1_run0 := by decide +kernel

private theorem box17457_2_gram1_run : box17457_2_gram0_left.bind (run row17457Orientation.signs 13 0x639464904031432040314320403132a54375a354508342537352) = box17457_2_gram1_run0 :=
  box17457_2_gram1_run0_eq

private def box17457_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_2_gram1_run0 0 0 0 5 (84372071608004) false).map Grid.toRows)
private def box17457_2_gram1_left : Option (Grid 12) := box17457_2_gram1_leftRows.map Grid.ofRows
private theorem box17457_2_gram1_left_eq : splitChild? row17457Orientation.signs box17457_2_gram1_run0 0 0 0 5 (84372071608004) false = box17457_2_gram1_left := by decide +kernel

private def box17457_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_2_gram1_run0 0 0 0 5 (84372071608004) true).map Grid.toRows)
private def box17457_2_gram1_right : Option (Grid 12) := box17457_2_gram1_rightRows.map Grid.ofRows
private theorem box17457_2_gram1_right_eq : splitChild? row17457Orientation.signs box17457_2_gram1_run0 0 0 0 5 (84372071608004) true = box17457_2_gram1_right := by decide +kernel

private def box17457_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_gram1_left.bind (run row17457Orientation.signs 13 0x867287b176507150513086957065985353625062605265906520))).map Grid.toRows)
private def box17457_2_gram2_run0 : Option (Grid 12) := box17457_2_gram2_run0Rows.map Grid.ofRows
private theorem box17457_2_gram2_run0_eq : (box17457_2_gram1_left.bind (run row17457Orientation.signs 13 0x867287b176507150513086957065985353625062605265906520)) = box17457_2_gram2_run0 := by decide +kernel

private theorem box17457_2_gram2_run : box17457_2_gram1_left.bind (run row17457Orientation.signs 13 0x867287b176507150513086957065985353625062605265906520) = box17457_2_gram2_run0 :=
  box17457_2_gram2_run0_eq

def box17457_2_gram2 : Tree 12 := .close 13 0x867287b176507150513086957065985353625062605265906520
private theorem box17457_2_gram2_checked : box17457_2_gram2.checkToFrom row17457Orientation.signs (fun _ => false) box17457_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box17457_2_gram2_run (by decide +kernel)

private def box17457_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_gram1_right.bind (run row17457Orientation.signs 3 0x405340314350))).map Grid.toRows)
private def box17457_2_gram3_run0 : Option (Grid 12) := box17457_2_gram3_run0Rows.map Grid.ofRows
private theorem box17457_2_gram3_run0_eq : (box17457_2_gram1_right.bind (run row17457Orientation.signs 3 0x405340314350)) = box17457_2_gram3_run0 := by decide +kernel

private theorem box17457_2_gram3_run : box17457_2_gram1_right.bind (run row17457Orientation.signs 3 0x405340314350) = box17457_2_gram3_run0 :=
  box17457_2_gram3_run0_eq

def box17457_2_gram3 : Tree 12 := .close 3 0x405340314350
private theorem box17457_2_gram3_checked : box17457_2_gram3.checkToFrom row17457Orientation.signs (fun _ => false) box17457_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box17457_2_gram3_run (by decide +kernel)

def box17457_2_gram1 : Tree 12 := .split 13 0x639464904031432040314320403132a54375a354508342537352 0 5 (84372071608004) box17457_2_gram2 box17457_2_gram3
private theorem box17457_2_gram1_checked : box17457_2_gram1.checkToFrom row17457Orientation.signs (fun _ => false) box17457_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box17457_2_gram1_run box17457_2_gram1_left_eq box17457_2_gram1_right_eq box17457_2_gram2_checked box17457_2_gram3_checked

private theorem box17457_2_gram4_run : box17457_2_gram0_right.bind (run row17457Orientation.signs 0 0x0) = box17457_2_gram0_right :=
  run_from_zero row17457Orientation.signs 0 box17457_2_gram0_right

private def box17457_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_2_gram0_right 0 0 0 5 (112690954108126) false).map Grid.toRows)
private def box17457_2_gram4_left : Option (Grid 12) := box17457_2_gram4_leftRows.map Grid.ofRows
private theorem box17457_2_gram4_left_eq : splitChild? row17457Orientation.signs box17457_2_gram0_right 0 0 0 5 (112690954108126) false = box17457_2_gram4_left := by decide +kernel

private def box17457_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_2_gram0_right 0 0 0 5 (112690954108126) true).map Grid.toRows)
private def box17457_2_gram4_right : Option (Grid 12) := box17457_2_gram4_rightRows.map Grid.ofRows
private theorem box17457_2_gram4_right_eq : splitChild? row17457Orientation.signs box17457_2_gram0_right 0 0 0 5 (112690954108126) true = box17457_2_gram4_right := by decide +kernel

private def box17457_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_gram4_left.bind (run row17457Orientation.signs 3 0x506270526590))).map Grid.toRows)
private def box17457_2_gram5_run0 : Option (Grid 12) := box17457_2_gram5_run0Rows.map Grid.ofRows
private theorem box17457_2_gram5_run0_eq : (box17457_2_gram4_left.bind (run row17457Orientation.signs 3 0x506270526590)) = box17457_2_gram5_run0 := by decide +kernel

private theorem box17457_2_gram5_run : box17457_2_gram4_left.bind (run row17457Orientation.signs 3 0x506270526590) = box17457_2_gram5_run0 :=
  box17457_2_gram5_run0_eq

private def box17457_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_2_gram5_run0 0 0 3 5 (-63039195157743) false).map Grid.toRows)
private def box17457_2_gram5_left : Option (Grid 12) := box17457_2_gram5_leftRows.map Grid.ofRows
private theorem box17457_2_gram5_left_eq : splitChild? row17457Orientation.signs box17457_2_gram5_run0 0 0 3 5 (-63039195157743) false = box17457_2_gram5_left := by decide +kernel

private def box17457_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_2_gram5_run0 0 0 3 5 (-63039195157743) true).map Grid.toRows)
private def box17457_2_gram5_right : Option (Grid 12) := box17457_2_gram5_rightRows.map Grid.ofRows
private theorem box17457_2_gram5_right_eq : splitChild? row17457Orientation.signs box17457_2_gram5_run0 0 0 3 5 (-63039195157743) true = box17457_2_gram5_right := by decide +kernel

private theorem box17457_2_gram6_run : box17457_2_gram5_left.bind (run row17457Orientation.signs 0 0x0) = box17457_2_gram5_left :=
  run_from_zero row17457Orientation.signs 0 box17457_2_gram5_left

private def box17457_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_2_gram5_left 0 0 0 5 (74683431918551) false).map Grid.toRows)
private def box17457_2_gram6_left : Option (Grid 12) := box17457_2_gram6_leftRows.map Grid.ofRows
private theorem box17457_2_gram6_left_eq : splitChild? row17457Orientation.signs box17457_2_gram5_left 0 0 0 5 (74683431918551) false = box17457_2_gram6_left := by decide +kernel

private def box17457_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_2_gram5_left 0 0 0 5 (74683431918551) true).map Grid.toRows)
private def box17457_2_gram6_right : Option (Grid 12) := box17457_2_gram6_rightRows.map Grid.ofRows
private theorem box17457_2_gram6_right_eq : splitChild? row17457Orientation.signs box17457_2_gram5_left 0 0 0 5 (74683431918551) true = box17457_2_gram6_right := by decide +kernel

private def box17457_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_gram6_left.bind (run row17457Orientation.signs 7 0x60a5a07570627052605265907650))).map Grid.toRows)
private def box17457_2_gram7_run0 : Option (Grid 12) := box17457_2_gram7_run0Rows.map Grid.ofRows
private theorem box17457_2_gram7_run0_eq : (box17457_2_gram6_left.bind (run row17457Orientation.signs 7 0x60a5a07570627052605265907650)) = box17457_2_gram7_run0 := by decide +kernel

private theorem box17457_2_gram7_run : box17457_2_gram6_left.bind (run row17457Orientation.signs 7 0x60a5a07570627052605265907650) = box17457_2_gram7_run0 :=
  box17457_2_gram7_run0_eq

def box17457_2_gram7 : Tree 12 := .close 7 0x60a5a07570627052605265907650
private theorem box17457_2_gram7_checked : box17457_2_gram7.checkToFrom row17457Orientation.signs (fun _ => false) box17457_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box17457_2_gram7_run (by decide +kernel)

private def box17457_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_gram6_right.bind (run row17457Orientation.signs 2 0x32807650))).map Grid.toRows)
private def box17457_2_gram8_run0 : Option (Grid 12) := box17457_2_gram8_run0Rows.map Grid.ofRows
private theorem box17457_2_gram8_run0_eq : (box17457_2_gram6_right.bind (run row17457Orientation.signs 2 0x32807650)) = box17457_2_gram8_run0 := by decide +kernel

private theorem box17457_2_gram8_run : box17457_2_gram6_right.bind (run row17457Orientation.signs 2 0x32807650) = box17457_2_gram8_run0 :=
  box17457_2_gram8_run0_eq

private def box17457_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_2_gram8_run0 0 0 3 5 (-86682027774671) false).map Grid.toRows)
private def box17457_2_gram8_left : Option (Grid 12) := box17457_2_gram8_leftRows.map Grid.ofRows
private theorem box17457_2_gram8_left_eq : splitChild? row17457Orientation.signs box17457_2_gram8_run0 0 0 3 5 (-86682027774671) false = box17457_2_gram8_left := by decide +kernel

private def box17457_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_2_gram8_run0 0 0 3 5 (-86682027774671) true).map Grid.toRows)
private def box17457_2_gram8_right : Option (Grid 12) := box17457_2_gram8_rightRows.map Grid.ofRows
private theorem box17457_2_gram8_right_eq : splitChild? row17457Orientation.signs box17457_2_gram8_run0 0 0 3 5 (-86682027774671) true = box17457_2_gram8_right := by decide +kernel

private def box17457_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_gram8_left.bind (run row17457Orientation.signs 32 0xb28797a587958295a985a875a8b4914387b29762ba42b281928140318490918021304310b28797a587958295a985a875a8b4914387b29762ba428091b28192814031849032402130b28742503240431097a58795a985a875a8b491439762ba429281403142502130431040318490324043104031431097a540314250431086959853425380534053914340314350))).map Grid.toRows)
private def box17457_2_gram9_run0 : Option (Grid 12) := box17457_2_gram9_run0Rows.map Grid.ofRows
private theorem box17457_2_gram9_run0_eq : (box17457_2_gram8_left.bind (run row17457Orientation.signs 32 0xb28797a587958295a985a875a8b4914387b29762ba42b281928140318490918021304310b28797a587958295a985a875a8b4914387b29762ba428091b28192814031849032402130b28742503240431097a58795a985a875a8b491439762ba429281403142502130431040318490324043104031431097a540314250431086959853425380534053914340314350)) = box17457_2_gram9_run0 := by decide +kernel

private def box17457_2_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_gram9_run0.bind (run row17457Orientation.signs 32 0xb28797a587958295a985a875a8b4914387b29762ba42b281928140318490918021304310b28797a587958295a985a875a8b4914387b29762ba428091b28192814031849032402130b28742503240))).map Grid.toRows)
private def box17457_2_gram9_run32 : Option (Grid 12) := box17457_2_gram9_run32Rows.map Grid.ofRows
private theorem box17457_2_gram9_run32_eq : (box17457_2_gram9_run0.bind (run row17457Orientation.signs 32 0xb28797a587958295a985a875a8b4914387b29762ba42b281928140318490918021304310b28797a587958295a985a875a8b4914387b29762ba428091b28192814031849032402130b28742503240)) = box17457_2_gram9_run32 := by decide +kernel

private def box17457_2_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_gram9_run32.bind (run row17457Orientation.signs 7 0xb28797a587958295a985a875a8b4))).map Grid.toRows)
private def box17457_2_gram9_run64 : Option (Grid 12) := box17457_2_gram9_run64Rows.map Grid.ofRows
private theorem box17457_2_gram9_run64_eq : (box17457_2_gram9_run32.bind (run row17457Orientation.signs 7 0xb28797a587958295a985a875a8b4)) = box17457_2_gram9_run64 := by decide +kernel

private theorem box17457_2_gram9_run : box17457_2_gram8_left.bind (run row17457Orientation.signs 71 0xb28797a587958295a985a875a8b4914387b29762ba42b281928140318490918021304310b28797a587958295a985a875a8b4914387b29762ba428091b28192814031849032402130b28742503240431097a58795a985a875a8b491439762ba429281403142502130431040318490324043104031431097a540314250431086959853425380534053914340314350) = box17457_2_gram9_run64 :=
  run_from_eq row17457Orientation.signs 32 39 0xb28797a587958295a985a875a8b4914387b29762ba42b281928140318490918021304310b28797a587958295a985a875a8b4914387b29762ba428091b28192814031849032402130b28742503240431097a58795a985a875a8b491439762ba429281403142502130431040318490324043104031431097a540314250431086959853425380534053914340314350 box17457_2_gram9_run0_eq (run_from_eq row17457Orientation.signs 32 7 0xb28797a587958295a985a875a8b4914387b29762ba42b281928140318490918021304310b28797a587958295a985a875a8b4914387b29762ba428091b28192814031849032402130b28742503240 box17457_2_gram9_run32_eq (box17457_2_gram9_run64_eq))

private def box17457_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_2_gram9_run64 0 0 0 5 (93687193013338) false).map Grid.toRows)
private def box17457_2_gram9_left : Option (Grid 12) := box17457_2_gram9_leftRows.map Grid.ofRows
private theorem box17457_2_gram9_left_eq : splitChild? row17457Orientation.signs box17457_2_gram9_run64 0 0 0 5 (93687193013338) false = box17457_2_gram9_left := by decide +kernel

private def box17457_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_2_gram9_run64 0 0 0 5 (93687193013338) true).map Grid.toRows)
private def box17457_2_gram9_right : Option (Grid 12) := box17457_2_gram9_rightRows.map Grid.ofRows
private theorem box17457_2_gram9_right_eq : splitChild? row17457Orientation.signs box17457_2_gram9_run64 0 0 0 5 (93687193013338) true = box17457_2_gram9_right := by decide +kernel

private def box17457_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_gram9_left.bind (run row17457Orientation.signs 13 0x867287b1715071208695706587b26052b2816590215051306520))).map Grid.toRows)
private def box17457_2_gram10_run0 : Option (Grid 12) := box17457_2_gram10_run0Rows.map Grid.ofRows
private theorem box17457_2_gram10_run0_eq : (box17457_2_gram9_left.bind (run row17457Orientation.signs 13 0x867287b1715071208695706587b26052b2816590215051306520)) = box17457_2_gram10_run0 := by decide +kernel

private theorem box17457_2_gram10_run : box17457_2_gram9_left.bind (run row17457Orientation.signs 13 0x867287b1715071208695706587b26052b2816590215051306520) = box17457_2_gram10_run0 :=
  box17457_2_gram10_run0_eq

def box17457_2_gram10 : Tree 12 := .close 13 0x867287b1715071208695706587b26052b2816590215051306520
private theorem box17457_2_gram10_checked : box17457_2_gram10.checkToFrom row17457Orientation.signs (fun _ => false) box17457_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box17457_2_gram10_run (by decide +kernel)

private def box17457_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_gram9_right.bind (run row17457Orientation.signs 32 0xb983b96363b2b3826382b672b962b642b281b32186906490425021503240214082b7b2878795948551b4849380534053b943904387b2b6729762605240528091b581b281928140314350425021505130))).map Grid.toRows)
private def box17457_2_gram11_run0 : Option (Grid 12) := box17457_2_gram11_run0Rows.map Grid.ofRows
private theorem box17457_2_gram11_run0_eq : (box17457_2_gram9_right.bind (run row17457Orientation.signs 32 0xb983b96363b2b3826382b672b962b642b281b32186906490425021503240214082b7b2878795948551b4849380534053b943904387b2b6729762605240528091b581b281928140314350425021505130)) = box17457_2_gram11_run0 := by decide +kernel

private def box17457_2_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_gram11_run0.bind (run row17457Orientation.signs 8 0xb983b96363b2b3826382b672b962b642))).map Grid.toRows)
private def box17457_2_gram11_run32 : Option (Grid 12) := box17457_2_gram11_run32Rows.map Grid.ofRows
private theorem box17457_2_gram11_run32_eq : (box17457_2_gram11_run0.bind (run row17457Orientation.signs 8 0xb983b96363b2b3826382b672b962b642)) = box17457_2_gram11_run32 := by decide +kernel

private theorem box17457_2_gram11_run : box17457_2_gram9_right.bind (run row17457Orientation.signs 40 0xb983b96363b2b3826382b672b962b642b281b32186906490425021503240214082b7b2878795948551b4849380534053b943904387b2b6729762605240528091b581b281928140314350425021505130) = box17457_2_gram11_run32 :=
  run_from_eq row17457Orientation.signs 32 8 0xb983b96363b2b3826382b672b962b642b281b32186906490425021503240214082b7b2878795948551b4849380534053b943904387b2b6729762605240528091b581b281928140314350425021505130 box17457_2_gram11_run0_eq (box17457_2_gram11_run32_eq)

def box17457_2_gram11 : Tree 12 := .close 40 0xb983b96363b2b3826382b672b962b642b281b32186906490425021503240214082b7b2878795948551b4849380534053b943904387b2b6729762605240528091b581b281928140314350425021505130
private theorem box17457_2_gram11_checked : box17457_2_gram11.checkToFrom row17457Orientation.signs (fun _ => false) box17457_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box17457_2_gram11_run (by decide +kernel)

def box17457_2_gram9 : Tree 12 := .split 71 0xb28797a587958295a985a875a8b4914387b29762ba42b281928140318490918021304310b28797a587958295a985a875a8b4914387b29762ba428091b28192814031849032402130b28742503240431097a58795a985a875a8b491439762ba429281403142502130431040318490324043104031431097a540314250431086959853425380534053914340314350 0 5 (93687193013338) box17457_2_gram10 box17457_2_gram11
private theorem box17457_2_gram9_checked : box17457_2_gram9.checkToFrom row17457Orientation.signs (fun _ => false) box17457_2_gram8_left = true :=
  Tree.checkToFrom_split_eq box17457_2_gram9_run box17457_2_gram9_left_eq box17457_2_gram9_right_eq box17457_2_gram10_checked box17457_2_gram11_checked

private theorem box17457_2_gram12_run : box17457_2_gram8_right.bind (run row17457Orientation.signs 0 0x0) = box17457_2_gram8_right :=
  run_from_zero row17457Orientation.signs 0 box17457_2_gram8_right

private def box17457_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_2_gram8_right 0 0 0 5 (93687193013338) false).map Grid.toRows)
private def box17457_2_gram12_left : Option (Grid 12) := box17457_2_gram12_leftRows.map Grid.ofRows
private theorem box17457_2_gram12_left_eq : splitChild? row17457Orientation.signs box17457_2_gram8_right 0 0 0 5 (93687193013338) false = box17457_2_gram12_left := by decide +kernel

private def box17457_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_2_gram8_right 0 0 0 5 (93687193013338) true).map Grid.toRows)
private def box17457_2_gram12_right : Option (Grid 12) := box17457_2_gram12_rightRows.map Grid.ofRows
private theorem box17457_2_gram12_right_eq : splitChild? row17457Orientation.signs box17457_2_gram8_right 0 0 0 5 (93687193013338) true = box17457_2_gram12_right := by decide +kernel

private def box17457_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_gram12_left.bind (run row17457Orientation.signs 10 0x507676a575626052659076506520905360526590))).map Grid.toRows)
private def box17457_2_gram13_run0 : Option (Grid 12) := box17457_2_gram13_run0Rows.map Grid.ofRows
private theorem box17457_2_gram13_run0_eq : (box17457_2_gram12_left.bind (run row17457Orientation.signs 10 0x507676a575626052659076506520905360526590)) = box17457_2_gram13_run0 := by decide +kernel

private theorem box17457_2_gram13_run : box17457_2_gram12_left.bind (run row17457Orientation.signs 10 0x507676a575626052659076506520905360526590) = box17457_2_gram13_run0 :=
  box17457_2_gram13_run0_eq

def box17457_2_gram13 : Tree 12 := .close 10 0x507676a575626052659076506520905360526590
private theorem box17457_2_gram13_checked : box17457_2_gram13.checkToFrom row17457Orientation.signs (fun _ => false) box17457_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box17457_2_gram13_run (by decide +kernel)

private def box17457_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_gram12_right.bind (run row17457Orientation.signs 7 0xb287403176506520431040534031))).map Grid.toRows)
private def box17457_2_gram14_run0 : Option (Grid 12) := box17457_2_gram14_run0Rows.map Grid.ofRows
private theorem box17457_2_gram14_run0_eq : (box17457_2_gram12_right.bind (run row17457Orientation.signs 7 0xb287403176506520431040534031)) = box17457_2_gram14_run0 := by decide +kernel

private theorem box17457_2_gram14_run : box17457_2_gram12_right.bind (run row17457Orientation.signs 7 0xb287403176506520431040534031) = box17457_2_gram14_run0 :=
  box17457_2_gram14_run0_eq

private def box17457_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_2_gram14_run0 0 0 3 5 (-74860611466207) false).map Grid.toRows)
private def box17457_2_gram14_left : Option (Grid 12) := box17457_2_gram14_leftRows.map Grid.ofRows
private theorem box17457_2_gram14_left_eq : splitChild? row17457Orientation.signs box17457_2_gram14_run0 0 0 3 5 (-74860611466207) false = box17457_2_gram14_left := by decide +kernel

private def box17457_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_2_gram14_run0 0 0 3 5 (-74860611466207) true).map Grid.toRows)
private def box17457_2_gram14_right : Option (Grid 12) := box17457_2_gram14_rightRows.map Grid.ofRows
private theorem box17457_2_gram14_right_eq : splitChild? row17457Orientation.signs box17457_2_gram14_run0 0 0 3 5 (-74860611466207) true = box17457_2_gram14_right := by decide +kernel

private def box17457_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_gram14_left.bind (run row17457Orientation.signs 32 0x94a6a985a875a8b484538762ba42b28186906490765043108295948581934031659084909180925092404310869598534253905380534053914340314350425021505130))).map Grid.toRows)
private def box17457_2_gram15_run0 : Option (Grid 12) := box17457_2_gram15_run0Rows.map Grid.ofRows
private theorem box17457_2_gram15_run0_eq : (box17457_2_gram14_left.bind (run row17457Orientation.signs 32 0x94a6a985a875a8b484538762ba42b28186906490765043108295948581934031659084909180925092404310869598534253905380534053914340314350425021505130)) = box17457_2_gram15_run0 := by decide +kernel

private def box17457_2_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_gram15_run0.bind (run row17457Orientation.signs 2 0x94a6a985))).map Grid.toRows)
private def box17457_2_gram15_run32 : Option (Grid 12) := box17457_2_gram15_run32Rows.map Grid.ofRows
private theorem box17457_2_gram15_run32_eq : (box17457_2_gram15_run0.bind (run row17457Orientation.signs 2 0x94a6a985)) = box17457_2_gram15_run32 := by decide +kernel

private theorem box17457_2_gram15_run : box17457_2_gram14_left.bind (run row17457Orientation.signs 34 0x94a6a985a875a8b484538762ba42b28186906490765043108295948581934031659084909180925092404310869598534253905380534053914340314350425021505130) = box17457_2_gram15_run32 :=
  run_from_eq row17457Orientation.signs 32 2 0x94a6a985a875a8b484538762ba42b28186906490765043108295948581934031659084909180925092404310869598534253905380534053914340314350425021505130 box17457_2_gram15_run0_eq (box17457_2_gram15_run32_eq)

def box17457_2_gram15 : Tree 12 := .close 34 0x94a6a985a875a8b484538762ba42b28186906490765043108295948581934031659084909180925092404310869598534253905380534053914340314350425021505130
private theorem box17457_2_gram15_checked : box17457_2_gram15.checkToFrom row17457Orientation.signs (fun _ => false) box17457_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box17457_2_gram15_run (by decide +kernel)

private def box17457_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_gram14_right.bind (run row17457Orientation.signs 25 0x876287b18690765071508130712082b77065805387b287626052b28186906590213032108695809598539053805321505130))).map Grid.toRows)
private def box17457_2_gram16_run0 : Option (Grid 12) := box17457_2_gram16_run0Rows.map Grid.ofRows
private theorem box17457_2_gram16_run0_eq : (box17457_2_gram14_right.bind (run row17457Orientation.signs 25 0x876287b18690765071508130712082b77065805387b287626052b28186906590213032108695809598539053805321505130)) = box17457_2_gram16_run0 := by decide +kernel

private theorem box17457_2_gram16_run : box17457_2_gram14_right.bind (run row17457Orientation.signs 25 0x876287b18690765071508130712082b77065805387b287626052b28186906590213032108695809598539053805321505130) = box17457_2_gram16_run0 :=
  box17457_2_gram16_run0_eq

def box17457_2_gram16 : Tree 12 := .close 25 0x876287b18690765071508130712082b77065805387b287626052b28186906590213032108695809598539053805321505130
private theorem box17457_2_gram16_checked : box17457_2_gram16.checkToFrom row17457Orientation.signs (fun _ => false) box17457_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box17457_2_gram16_run (by decide +kernel)

def box17457_2_gram14 : Tree 12 := .split 7 0xb287403176506520431040534031 3 5 (-74860611466207) box17457_2_gram15 box17457_2_gram16
private theorem box17457_2_gram14_checked : box17457_2_gram14.checkToFrom row17457Orientation.signs (fun _ => false) box17457_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box17457_2_gram14_run box17457_2_gram14_left_eq box17457_2_gram14_right_eq box17457_2_gram15_checked box17457_2_gram16_checked

def box17457_2_gram12 : Tree 12 := .split 0 0x0 0 5 (93687193013338) box17457_2_gram13 box17457_2_gram14
private theorem box17457_2_gram12_checked : box17457_2_gram12.checkToFrom row17457Orientation.signs (fun _ => false) box17457_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box17457_2_gram12_run box17457_2_gram12_left_eq box17457_2_gram12_right_eq box17457_2_gram13_checked box17457_2_gram14_checked

def box17457_2_gram8 : Tree 12 := .split 2 0x32807650 3 5 (-86682027774671) box17457_2_gram9 box17457_2_gram12
private theorem box17457_2_gram8_checked : box17457_2_gram8.checkToFrom row17457Orientation.signs (fun _ => false) box17457_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box17457_2_gram8_run box17457_2_gram8_left_eq box17457_2_gram8_right_eq box17457_2_gram9_checked box17457_2_gram12_checked

def box17457_2_gram6 : Tree 12 := .split 0 0x0 0 5 (74683431918551) box17457_2_gram7 box17457_2_gram8
private theorem box17457_2_gram6_checked : box17457_2_gram6.checkToFrom row17457Orientation.signs (fun _ => false) box17457_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box17457_2_gram6_run box17457_2_gram6_left_eq box17457_2_gram6_right_eq box17457_2_gram7_checked box17457_2_gram8_checked

private def box17457_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_gram5_right.bind (run row17457Orientation.signs 13 0x5398328080959853805353989853539898535398985353989853))).map Grid.toRows)
private def box17457_2_gram17_run0 : Option (Grid 12) := box17457_2_gram17_run0Rows.map Grid.ofRows
private theorem box17457_2_gram17_run0_eq : (box17457_2_gram5_right.bind (run row17457Orientation.signs 13 0x5398328080959853805353989853539898535398985353989853)) = box17457_2_gram17_run0 := by decide +kernel

private theorem box17457_2_gram17_run : box17457_2_gram5_right.bind (run row17457Orientation.signs 13 0x5398328080959853805353989853539898535398985353989853) = box17457_2_gram17_run0 :=
  box17457_2_gram17_run0_eq

private def box17457_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_2_gram17_run0 0 0 0 5 (74683431918551) false).map Grid.toRows)
private def box17457_2_gram17_left : Option (Grid 12) := box17457_2_gram17_leftRows.map Grid.ofRows
private theorem box17457_2_gram17_left_eq : splitChild? row17457Orientation.signs box17457_2_gram17_run0 0 0 0 5 (74683431918551) false = box17457_2_gram17_left := by decide +kernel

private def box17457_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_2_gram17_run0 0 0 0 5 (74683431918551) true).map Grid.toRows)
private def box17457_2_gram17_right : Option (Grid 12) := box17457_2_gram17_rightRows.map Grid.ofRows
private theorem box17457_2_gram17_right_eq : splitChild? row17457Orientation.signs box17457_2_gram17_run0 0 0 0 5 (74683431918551) true = box17457_2_gram17_right := by decide +kernel

private def box17457_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_gram17_left.bind (run row17457Orientation.signs 5 0x90659053506265906520))).map Grid.toRows)
private def box17457_2_gram18_run0 : Option (Grid 12) := box17457_2_gram18_run0Rows.map Grid.ofRows
private theorem box17457_2_gram18_run0_eq : (box17457_2_gram17_left.bind (run row17457Orientation.signs 5 0x90659053506265906520)) = box17457_2_gram18_run0 := by decide +kernel

private theorem box17457_2_gram18_run : box17457_2_gram17_left.bind (run row17457Orientation.signs 5 0x90659053506265906520) = box17457_2_gram18_run0 :=
  box17457_2_gram18_run0_eq

def box17457_2_gram18 : Tree 12 := .close 5 0x90659053506265906520
private theorem box17457_2_gram18_checked : box17457_2_gram18.checkToFrom row17457Orientation.signs (fun _ => false) box17457_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box17457_2_gram18_run (by decide +kernel)

private def box17457_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_gram17_right.bind (run row17457Orientation.signs 32 0x87b28762b281869076508130213082b7b2878295908398539253805387b287626052b2819281869065903250213032105398b28786958095985391539053805376502150513021306520))).map Grid.toRows)
private def box17457_2_gram19_run0 : Option (Grid 12) := box17457_2_gram19_run0Rows.map Grid.ofRows
private theorem box17457_2_gram19_run0_eq : (box17457_2_gram17_right.bind (run row17457Orientation.signs 32 0x87b28762b281869076508130213082b7b2878295908398539253805387b287626052b2819281869065903250213032105398b28786958095985391539053805376502150513021306520)) = box17457_2_gram19_run0 := by decide +kernel

private def box17457_2_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_gram19_run0.bind (run row17457Orientation.signs 5 0x87b28762b28186907650))).map Grid.toRows)
private def box17457_2_gram19_run32 : Option (Grid 12) := box17457_2_gram19_run32Rows.map Grid.ofRows
private theorem box17457_2_gram19_run32_eq : (box17457_2_gram19_run0.bind (run row17457Orientation.signs 5 0x87b28762b28186907650)) = box17457_2_gram19_run32 := by decide +kernel

private theorem box17457_2_gram19_run : box17457_2_gram17_right.bind (run row17457Orientation.signs 37 0x87b28762b281869076508130213082b7b2878295908398539253805387b287626052b2819281869065903250213032105398b28786958095985391539053805376502150513021306520) = box17457_2_gram19_run32 :=
  run_from_eq row17457Orientation.signs 32 5 0x87b28762b281869076508130213082b7b2878295908398539253805387b287626052b2819281869065903250213032105398b28786958095985391539053805376502150513021306520 box17457_2_gram19_run0_eq (box17457_2_gram19_run32_eq)

def box17457_2_gram19 : Tree 12 := .close 37 0x87b28762b281869076508130213082b7b2878295908398539253805387b287626052b2819281869065903250213032105398b28786958095985391539053805376502150513021306520
private theorem box17457_2_gram19_checked : box17457_2_gram19.checkToFrom row17457Orientation.signs (fun _ => false) box17457_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box17457_2_gram19_run (by decide +kernel)

def box17457_2_gram17 : Tree 12 := .split 13 0x5398328080959853805353989853539898535398985353989853 0 5 (74683431918551) box17457_2_gram18 box17457_2_gram19
private theorem box17457_2_gram17_checked : box17457_2_gram17.checkToFrom row17457Orientation.signs (fun _ => false) box17457_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box17457_2_gram17_run box17457_2_gram17_left_eq box17457_2_gram17_right_eq box17457_2_gram18_checked box17457_2_gram19_checked

def box17457_2_gram5 : Tree 12 := .split 3 0x506270526590 3 5 (-63039195157743) box17457_2_gram6 box17457_2_gram17
private theorem box17457_2_gram5_checked : box17457_2_gram5.checkToFrom row17457Orientation.signs (fun _ => false) box17457_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box17457_2_gram5_run box17457_2_gram5_left_eq box17457_2_gram5_right_eq box17457_2_gram6_checked box17457_2_gram17_checked

private def box17457_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_gram4_right.bind (run row17457Orientation.signs 4 0x403176a540956590))).map Grid.toRows)
private def box17457_2_gram20_run0 : Option (Grid 12) := box17457_2_gram20_run0Rows.map Grid.ofRows
private theorem box17457_2_gram20_run0_eq : (box17457_2_gram4_right.bind (run row17457Orientation.signs 4 0x403176a540956590)) = box17457_2_gram20_run0 := by decide +kernel

private theorem box17457_2_gram20_run : box17457_2_gram4_right.bind (run row17457Orientation.signs 4 0x403176a540956590) = box17457_2_gram20_run0 :=
  box17457_2_gram20_run0_eq

private def box17457_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_2_gram20_run0 0 0 3 5 (-63039195157743) false).map Grid.toRows)
private def box17457_2_gram20_left : Option (Grid 12) := box17457_2_gram20_leftRows.map Grid.ofRows
private theorem box17457_2_gram20_left_eq : splitChild? row17457Orientation.signs box17457_2_gram20_run0 0 0 3 5 (-63039195157743) false = box17457_2_gram20_left := by decide +kernel

private def box17457_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_2_gram20_run0 0 0 3 5 (-63039195157743) true).map Grid.toRows)
private def box17457_2_gram20_right : Option (Grid 12) := box17457_2_gram20_rightRows.map Grid.ofRows
private theorem box17457_2_gram20_right_eq : splitChild? row17457Orientation.signs box17457_2_gram20_run0 0 0 3 5 (-63039195157743) true = box17457_2_gram20_right := by decide +kernel

private def box17457_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_gram20_left.bind (run row17457Orientation.signs 12 0x904350434031431040314310403143104031431042534053))).map Grid.toRows)
private def box17457_2_gram21_run0 : Option (Grid 12) := box17457_2_gram21_run0Rows.map Grid.ofRows
private theorem box17457_2_gram21_run0_eq : (box17457_2_gram20_left.bind (run row17457Orientation.signs 12 0x904350434031431040314310403143104031431042534053)) = box17457_2_gram21_run0 := by decide +kernel

private theorem box17457_2_gram21_run : box17457_2_gram20_left.bind (run row17457Orientation.signs 12 0x904350434031431040314310403143104031431042534053) = box17457_2_gram21_run0 :=
  box17457_2_gram21_run0_eq

private def box17457_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_2_gram21_run0 0 0 0 5 (136357862513694) false).map Grid.toRows)
private def box17457_2_gram21_left : Option (Grid 12) := box17457_2_gram21_leftRows.map Grid.ofRows
private theorem box17457_2_gram21_left_eq : splitChild? row17457Orientation.signs box17457_2_gram21_run0 0 0 0 5 (136357862513694) false = box17457_2_gram21_left := by decide +kernel

private def box17457_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_2_gram21_run0 0 0 0 5 (136357862513694) true).map Grid.toRows)
private def box17457_2_gram21_right : Option (Grid 12) := box17457_2_gram21_rightRows.map Grid.ofRows
private theorem box17457_2_gram21_right_eq : splitChild? row17457Orientation.signs box17457_2_gram21_run0 0 0 0 5 (136357862513694) true = box17457_2_gram21_right := by decide +kernel

private def box17457_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_gram21_left.bind (run row17457Orientation.signs 32 0xb985b287985387b28091b2816490918076504250b2878053b543904387b281324031b321659032404310b28791439043403153104310b05470526542b2814031649042502150514051304310))).map Grid.toRows)
private def box17457_2_gram22_run0 : Option (Grid 12) := box17457_2_gram22_run0Rows.map Grid.ofRows
private theorem box17457_2_gram22_run0_eq : (box17457_2_gram21_left.bind (run row17457Orientation.signs 32 0xb985b287985387b28091b2816490918076504250b2878053b543904387b281324031b321659032404310b28791439043403153104310b05470526542b2814031649042502150514051304310)) = box17457_2_gram22_run0 := by decide +kernel

private def box17457_2_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_gram22_run0.bind (run row17457Orientation.signs 6 0xb985b287985387b28091b281))).map Grid.toRows)
private def box17457_2_gram22_run32 : Option (Grid 12) := box17457_2_gram22_run32Rows.map Grid.ofRows
private theorem box17457_2_gram22_run32_eq : (box17457_2_gram22_run0.bind (run row17457Orientation.signs 6 0xb985b287985387b28091b281)) = box17457_2_gram22_run32 := by decide +kernel

private theorem box17457_2_gram22_run : box17457_2_gram21_left.bind (run row17457Orientation.signs 38 0xb985b287985387b28091b2816490918076504250b2878053b543904387b281324031b321659032404310b28791439043403153104310b05470526542b2814031649042502150514051304310) = box17457_2_gram22_run32 :=
  run_from_eq row17457Orientation.signs 32 6 0xb985b287985387b28091b2816490918076504250b2878053b543904387b281324031b321659032404310b28791439043403153104310b05470526542b2814031649042502150514051304310 box17457_2_gram22_run0_eq (box17457_2_gram22_run32_eq)

private def box17457_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_2_gram22_run32 0 0 3 5 (-81256979936702) false).map Grid.toRows)
private def box17457_2_gram22_left : Option (Grid 12) := box17457_2_gram22_leftRows.map Grid.ofRows
private theorem box17457_2_gram22_left_eq : splitChild? row17457Orientation.signs box17457_2_gram22_run32 0 0 3 5 (-81256979936702) false = box17457_2_gram22_left := by decide +kernel

private def box17457_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_2_gram22_run32 0 0 3 5 (-81256979936702) true).map Grid.toRows)
private def box17457_2_gram22_right : Option (Grid 12) := box17457_2_gram22_rightRows.map Grid.ofRows
private theorem box17457_2_gram22_right_eq : splitChild? row17457Orientation.signs box17457_2_gram22_run32 0 0 3 5 (-81256979936702) true = box17457_2_gram22_right := by decide +kernel

private def box17457_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_gram22_left.bind (run row17457Orientation.signs 3 0x405340314350))).map Grid.toRows)
private def box17457_2_gram23_run0 : Option (Grid 12) := box17457_2_gram23_run0Rows.map Grid.ofRows
private theorem box17457_2_gram23_run0_eq : (box17457_2_gram22_left.bind (run row17457Orientation.signs 3 0x405340314350)) = box17457_2_gram23_run0 := by decide +kernel

private theorem box17457_2_gram23_run : box17457_2_gram22_left.bind (run row17457Orientation.signs 3 0x405340314350) = box17457_2_gram23_run0 :=
  box17457_2_gram23_run0_eq

def box17457_2_gram23 : Tree 12 := .close 3 0x405340314350
private theorem box17457_2_gram23_checked : box17457_2_gram23.checkToFrom row17457Orientation.signs (fun _ => false) box17457_2_gram22_left = true :=
  Tree.checkToFrom_close_eq box17457_2_gram23_run (by decide +kernel)

private def box17457_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_gram22_right.bind (run row17457Orientation.signs 20 0x82b7876286b1b68186b0b086b094b672b642b0918091b981b2818690819391806180869598538053))).map Grid.toRows)
private def box17457_2_gram24_run0 : Option (Grid 12) := box17457_2_gram24_run0Rows.map Grid.ofRows
private theorem box17457_2_gram24_run0_eq : (box17457_2_gram22_right.bind (run row17457Orientation.signs 20 0x82b7876286b1b68186b0b086b094b672b642b0918091b981b2818690819391806180869598538053)) = box17457_2_gram24_run0 := by decide +kernel

private theorem box17457_2_gram24_run : box17457_2_gram22_right.bind (run row17457Orientation.signs 20 0x82b7876286b1b68186b0b086b094b672b642b0918091b981b2818690819391806180869598538053) = box17457_2_gram24_run0 :=
  box17457_2_gram24_run0_eq

def box17457_2_gram24 : Tree 12 := .close 20 0x82b7876286b1b68186b0b086b094b672b642b0918091b981b2818690819391806180869598538053
private theorem box17457_2_gram24_checked : box17457_2_gram24.checkToFrom row17457Orientation.signs (fun _ => false) box17457_2_gram22_right = true :=
  Tree.checkToFrom_close_eq box17457_2_gram24_run (by decide +kernel)

def box17457_2_gram22 : Tree 12 := .split 38 0xb985b287985387b28091b2816490918076504250b2878053b543904387b281324031b321659032404310b28791439043403153104310b05470526542b2814031649042502150514051304310 3 5 (-81256979936702) box17457_2_gram23 box17457_2_gram24
private theorem box17457_2_gram22_checked : box17457_2_gram22.checkToFrom row17457Orientation.signs (fun _ => false) box17457_2_gram21_left = true :=
  Tree.checkToFrom_split_eq box17457_2_gram22_run box17457_2_gram22_left_eq box17457_2_gram22_right_eq box17457_2_gram23_checked box17457_2_gram24_checked

private def box17457_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_gram21_right.bind (run row17457Orientation.signs 1 0x4350))).map Grid.toRows)
private def box17457_2_gram25_run0 : Option (Grid 12) := box17457_2_gram25_run0Rows.map Grid.ofRows
private theorem box17457_2_gram25_run0_eq : (box17457_2_gram21_right.bind (run row17457Orientation.signs 1 0x4350)) = box17457_2_gram25_run0 := by decide +kernel

private theorem box17457_2_gram25_run : box17457_2_gram21_right.bind (run row17457Orientation.signs 1 0x4350) = box17457_2_gram25_run0 :=
  box17457_2_gram25_run0_eq

def box17457_2_gram25 : Tree 12 := .close 1 0x4350
private theorem box17457_2_gram25_checked : box17457_2_gram25.checkToFrom row17457Orientation.signs (fun _ => false) box17457_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box17457_2_gram25_run (by decide +kernel)

def box17457_2_gram21 : Tree 12 := .split 12 0x904350434031431040314310403143104031431042534053 0 5 (136357862513694) box17457_2_gram22 box17457_2_gram25
private theorem box17457_2_gram21_checked : box17457_2_gram21.checkToFrom row17457Orientation.signs (fun _ => false) box17457_2_gram20_left = true :=
  Tree.checkToFrom_split_eq box17457_2_gram21_run box17457_2_gram21_left_eq box17457_2_gram21_right_eq box17457_2_gram22_checked box17457_2_gram25_checked

private def box17457_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_gram20_right.bind (run row17457Orientation.signs 32 0x82b7b29682959253b672876286b1b981b281b69076806180218032405398b2878295b0948193985392534253805340539143904387b26182b672b6428091b981b28140318690649091802180324043105398b287829594858193985384539253425380534053914387b28091b2819281403191802180324043105398b28781939853425380534053914387b242b18091b2813241403184909180218043105398b287b9858193985380534053b5439143b0824031918043105398985380534053539886959853403121304310))).map Grid.toRows)
private def box17457_2_gram26_run0 : Option (Grid 12) := box17457_2_gram26_run0Rows.map Grid.ofRows
private theorem box17457_2_gram26_run0_eq : (box17457_2_gram20_right.bind (run row17457Orientation.signs 32 0x82b7b29682959253b672876286b1b981b281b69076806180218032405398b2878295b0948193985392534253805340539143904387b26182b672b6428091b981b28140318690649091802180324043105398b287829594858193985384539253425380534053914387b28091b2819281403191802180324043105398b28781939853425380534053914387b242b18091b2813241403184909180218043105398b287b9858193985380534053b5439143b0824031918043105398985380534053539886959853403121304310)) = box17457_2_gram26_run0 := by decide +kernel

private def box17457_2_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_gram26_run0.bind (run row17457Orientation.signs 32 0x82b7b29682959253b672876286b1b981b281b69076806180218032405398b2878295b0948193985392534253805340539143904387b26182b672b6428091b981b28140318690649091802180324043105398b287829594858193985384539253425380534053914387b28091b2819281403191802180324043105398b28781939853425380534053914387b2))).map Grid.toRows)
private def box17457_2_gram26_run32 : Option (Grid 12) := box17457_2_gram26_run32Rows.map Grid.ofRows
private theorem box17457_2_gram26_run32_eq : (box17457_2_gram26_run0.bind (run row17457Orientation.signs 32 0x82b7b29682959253b672876286b1b981b281b69076806180218032405398b2878295b0948193985392534253805340539143904387b26182b672b6428091b981b28140318690649091802180324043105398b287829594858193985384539253425380534053914387b28091b2819281403191802180324043105398b28781939853425380534053914387b2)) = box17457_2_gram26_run32 := by decide +kernel

private def box17457_2_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_gram26_run32.bind (run row17457Orientation.signs 32 0x82b7b29682959253b672876286b1b981b281b69076806180218032405398b2878295b0948193985392534253805340539143904387b26182b672b6428091b981b28140318690649091802180))).map Grid.toRows)
private def box17457_2_gram26_run64 : Option (Grid 12) := box17457_2_gram26_run64Rows.map Grid.ofRows
private theorem box17457_2_gram26_run64_eq : (box17457_2_gram26_run32.bind (run row17457Orientation.signs 32 0x82b7b29682959253b672876286b1b981b281b69076806180218032405398b2878295b0948193985392534253805340539143904387b26182b672b6428091b981b28140318690649091802180)) = box17457_2_gram26_run64 := by decide +kernel

private def box17457_2_gram26_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_2_gram26_run64.bind (run row17457Orientation.signs 6 0x82b7b29682959253b6728762))).map Grid.toRows)
private def box17457_2_gram26_run96 : Option (Grid 12) := box17457_2_gram26_run96Rows.map Grid.ofRows
private theorem box17457_2_gram26_run96_eq : (box17457_2_gram26_run64.bind (run row17457Orientation.signs 6 0x82b7b29682959253b6728762)) = box17457_2_gram26_run96 := by decide +kernel

private theorem box17457_2_gram26_run : box17457_2_gram20_right.bind (run row17457Orientation.signs 102 0x82b7b29682959253b672876286b1b981b281b69076806180218032405398b2878295b0948193985392534253805340539143904387b26182b672b6428091b981b28140318690649091802180324043105398b287829594858193985384539253425380534053914387b28091b2819281403191802180324043105398b28781939853425380534053914387b242b18091b2813241403184909180218043105398b287b9858193985380534053b5439143b0824031918043105398985380534053539886959853403121304310) = box17457_2_gram26_run96 :=
  run_from_eq row17457Orientation.signs 32 70 0x82b7b29682959253b672876286b1b981b281b69076806180218032405398b2878295b0948193985392534253805340539143904387b26182b672b6428091b981b28140318690649091802180324043105398b287829594858193985384539253425380534053914387b28091b2819281403191802180324043105398b28781939853425380534053914387b242b18091b2813241403184909180218043105398b287b9858193985380534053b5439143b0824031918043105398985380534053539886959853403121304310 box17457_2_gram26_run0_eq (run_from_eq row17457Orientation.signs 32 38 0x82b7b29682959253b672876286b1b981b281b69076806180218032405398b2878295b0948193985392534253805340539143904387b26182b672b6428091b981b28140318690649091802180324043105398b287829594858193985384539253425380534053914387b28091b2819281403191802180324043105398b28781939853425380534053914387b2 box17457_2_gram26_run32_eq (run_from_eq row17457Orientation.signs 32 6 0x82b7b29682959253b672876286b1b981b281b69076806180218032405398b2878295b0948193985392534253805340539143904387b26182b672b6428091b981b28140318690649091802180 box17457_2_gram26_run64_eq (box17457_2_gram26_run96_eq)))

def box17457_2_gram26 : Tree 12 := .close 102 0x82b7b29682959253b672876286b1b981b281b69076806180218032405398b2878295b0948193985392534253805340539143904387b26182b672b6428091b981b28140318690649091802180324043105398b287829594858193985384539253425380534053914387b28091b2819281403191802180324043105398b28781939853425380534053914387b242b18091b2813241403184909180218043105398b287b9858193985380534053b5439143b0824031918043105398985380534053539886959853403121304310
private theorem box17457_2_gram26_checked : box17457_2_gram26.checkToFrom row17457Orientation.signs (fun _ => false) box17457_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box17457_2_gram26_run (by decide +kernel)

def box17457_2_gram20 : Tree 12 := .split 4 0x403176a540956590 3 5 (-63039195157743) box17457_2_gram21 box17457_2_gram26
private theorem box17457_2_gram20_checked : box17457_2_gram20.checkToFrom row17457Orientation.signs (fun _ => false) box17457_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box17457_2_gram20_run box17457_2_gram20_left_eq box17457_2_gram20_right_eq box17457_2_gram21_checked box17457_2_gram26_checked

def box17457_2_gram4 : Tree 12 := .split 0 0x0 0 5 (112690954108126) box17457_2_gram5 box17457_2_gram20
private theorem box17457_2_gram4_checked : box17457_2_gram4.checkToFrom row17457Orientation.signs (fun _ => false) box17457_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box17457_2_gram4_run box17457_2_gram4_left_eq box17457_2_gram4_right_eq box17457_2_gram5_checked box17457_2_gram20_checked

def box17457_2_gram0 : Tree 12 := .split 1 0x6194 3 5 (-110324860391599) box17457_2_gram1 box17457_2_gram4
private theorem box17457_2_gram0_checked : box17457_2_gram0.checkToFrom row17457Orientation.signs (fun _ => false) box17457_2_start = true :=
  Tree.checkToFrom_split_eq box17457_2_gram0_run box17457_2_gram0_left_eq box17457_2_gram0_right_eq box17457_2_gram1_checked box17457_2_gram4_checked

def box17457_2 : CoherenceTree 12 := .box box17457_2_gram0

theorem box17457_2_checked : box17457_2.withAngles row17457Pattern row17457Orientation.signs row17457Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17457Pattern) (s := row17457Orientation.signs) (cuts := row17457Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box17457_2_gram0)
    box17457_2_start_eq box17457_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box06.Bounds

/-! # Gram checks for row 27719 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27719_6_gram1_run : box27719_6_gram0_left.bind (run row27719Orientation.signs 0 0x0) = box27719_6_gram0_left :=
  run_from_zero row27719Orientation.signs 0 box27719_6_gram0_left

private def box27719_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram0_left 0 0 1 6 (115447380884958) false).map Grid.toRows)
private def box27719_6_gram1_left : Option (Grid 12) := box27719_6_gram1_leftRows.map Grid.ofRows
private theorem box27719_6_gram1_left_eq : splitChild? row27719Orientation.signs box27719_6_gram0_left 0 0 1 6 (115447380884958) false = box27719_6_gram1_left := by decide +kernel

private def box27719_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram0_left 0 0 1 6 (115447380884958) true).map Grid.toRows)
private def box27719_6_gram1_right : Option (Grid 12) := box27719_6_gram1_rightRows.map Grid.ofRows
private theorem box27719_6_gram1_right_eq : splitChild? row27719Orientation.signs box27719_6_gram0_left 0 0 1 6 (115447380884958) true = box27719_6_gram1_right := by decide +kernel

private def box27719_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram1_left.bind (run row27719Orientation.signs 5 0xa9836083a38680616310))).map Grid.toRows)
private def box27719_6_gram2_run0 : Option (Grid 12) := box27719_6_gram2_run0Rows.map Grid.ofRows
private theorem box27719_6_gram2_run0_eq : (box27719_6_gram1_left.bind (run row27719Orientation.signs 5 0xa9836083a38680616310)) = box27719_6_gram2_run0 := by decide +kernel

private theorem box27719_6_gram2_run : box27719_6_gram1_left.bind (run row27719Orientation.signs 5 0xa9836083a38680616310) = box27719_6_gram2_run0 :=
  box27719_6_gram2_run0_eq

private def box27719_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram2_run0 0 0 1 6 (69984104083915) false).map Grid.toRows)
private def box27719_6_gram2_left : Option (Grid 12) := box27719_6_gram2_leftRows.map Grid.ofRows
private theorem box27719_6_gram2_left_eq : splitChild? row27719Orientation.signs box27719_6_gram2_run0 0 0 1 6 (69984104083915) false = box27719_6_gram2_left := by decide +kernel

private def box27719_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram2_run0 0 0 1 6 (69984104083915) true).map Grid.toRows)
private def box27719_6_gram2_right : Option (Grid 12) := box27719_6_gram2_rightRows.map Grid.ofRows
private theorem box27719_6_gram2_right_eq : splitChild? row27719Orientation.signs box27719_6_gram2_run0 0 0 1 6 (69984104083915) true = box27719_6_gram2_right := by decide +kernel

private def box27719_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram2_left.bind (run row27719Orientation.signs 10 0x613063b9b3a8b3a5ba6596a36083a653ba616310))).map Grid.toRows)
private def box27719_6_gram3_run0 : Option (Grid 12) := box27719_6_gram3_run0Rows.map Grid.ofRows
private theorem box27719_6_gram3_run0_eq : (box27719_6_gram2_left.bind (run row27719Orientation.signs 10 0x613063b9b3a8b3a5ba6596a36083a653ba616310)) = box27719_6_gram3_run0 := by decide +kernel

private theorem box27719_6_gram3_run : box27719_6_gram2_left.bind (run row27719Orientation.signs 10 0x613063b9b3a8b3a5ba6596a36083a653ba616310) = box27719_6_gram3_run0 :=
  box27719_6_gram3_run0_eq

def box27719_6_gram3 : Tree 12 := .close 10 0x613063b9b3a8b3a5ba6596a36083a653ba616310
private theorem box27719_6_gram3_checked : box27719_6_gram3.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box27719_6_gram3_run (by decide +kernel)

private def box27719_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram2_right.bind (run row27719Orientation.signs 27 0x613063b9b3a8ba65b3656083a6539653631063b9b3a8b3a5ba656083a65386b1ba6196506310a386b165a1656083a653806150616310))).map Grid.toRows)
private def box27719_6_gram4_run0 : Option (Grid 12) := box27719_6_gram4_run0Rows.map Grid.ofRows
private theorem box27719_6_gram4_run0_eq : (box27719_6_gram2_right.bind (run row27719Orientation.signs 27 0x613063b9b3a8ba65b3656083a6539653631063b9b3a8b3a5ba656083a65386b1ba6196506310a386b165a1656083a653806150616310)) = box27719_6_gram4_run0 := by decide +kernel

private theorem box27719_6_gram4_run : box27719_6_gram2_right.bind (run row27719Orientation.signs 27 0x613063b9b3a8ba65b3656083a6539653631063b9b3a8b3a5ba656083a65386b1ba6196506310a386b165a1656083a653806150616310) = box27719_6_gram4_run0 :=
  box27719_6_gram4_run0_eq

def box27719_6_gram4 : Tree 12 := .close 27 0x613063b9b3a8ba65b3656083a6539653631063b9b3a8b3a5ba656083a65386b1ba6196506310a386b165a1656083a653806150616310
private theorem box27719_6_gram4_checked : box27719_6_gram4.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box27719_6_gram4_run (by decide +kernel)

def box27719_6_gram2 : Tree 12 := .split 5 0xa9836083a38680616310 1 6 (69984104083915) box27719_6_gram3 box27719_6_gram4
private theorem box27719_6_gram2_checked : box27719_6_gram2.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27719_6_gram2_run box27719_6_gram2_left_eq box27719_6_gram2_right_eq box27719_6_gram3_checked box27719_6_gram4_checked

private def box27719_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram1_right.bind (run row27719Orientation.signs 32 0xb165b065b083608384b180b140b15061b32121602130632061203210a386b165b06560836381b261506121602130632061203210608363812160213063206120321060836451b49054902160823021306320b210321084b9b165b065608354b1638180615061b49021602130632061203210b165b06550616021213061203210213032102160))).map Grid.toRows)
private def box27719_6_gram5_run0 : Option (Grid 12) := box27719_6_gram5_run0Rows.map Grid.ofRows
private theorem box27719_6_gram5_run0_eq : (box27719_6_gram1_right.bind (run row27719Orientation.signs 32 0xb165b065b083608384b180b140b15061b32121602130632061203210a386b165b06560836381b261506121602130632061203210608363812160213063206120321060836451b49054902160823021306320b210321084b9b165b065608354b1638180615061b49021602130632061203210b165b06550616021213061203210213032102160)) = box27719_6_gram5_run0 := by decide +kernel

private def box27719_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram5_run0.bind (run row27719Orientation.signs 32 0xb165b065b083608384b180b140b15061b32121602130632061203210a386b165b06560836381b261506121602130632061203210608363812160213063206120321060836451))).map Grid.toRows)
private def box27719_6_gram5_run32 : Option (Grid 12) := box27719_6_gram5_run32Rows.map Grid.ofRows
private theorem box27719_6_gram5_run32_eq : (box27719_6_gram5_run0.bind (run row27719Orientation.signs 32 0xb165b065b083608384b180b140b15061b32121602130632061203210a386b165b06560836381b261506121602130632061203210608363812160213063206120321060836451)) = box27719_6_gram5_run32 := by decide +kernel

private def box27719_6_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram5_run32.bind (run row27719Orientation.signs 3 0xb165b065b083))).map Grid.toRows)
private def box27719_6_gram5_run64 : Option (Grid 12) := box27719_6_gram5_run64Rows.map Grid.ofRows
private theorem box27719_6_gram5_run64_eq : (box27719_6_gram5_run32.bind (run row27719Orientation.signs 3 0xb165b065b083)) = box27719_6_gram5_run64 := by decide +kernel

private theorem box27719_6_gram5_run : box27719_6_gram1_right.bind (run row27719Orientation.signs 67 0xb165b065b083608384b180b140b15061b32121602130632061203210a386b165b06560836381b261506121602130632061203210608363812160213063206120321060836451b49054902160823021306320b210321084b9b165b065608354b1638180615061b49021602130632061203210b165b06550616021213061203210213032102160) = box27719_6_gram5_run64 :=
  run_from_eq row27719Orientation.signs 32 35 0xb165b065b083608384b180b140b15061b32121602130632061203210a386b165b06560836381b261506121602130632061203210608363812160213063206120321060836451b49054902160823021306320b210321084b9b165b065608354b1638180615061b49021602130632061203210b165b06550616021213061203210213032102160 box27719_6_gram5_run0_eq (run_from_eq row27719Orientation.signs 32 3 0xb165b065b083608384b180b140b15061b32121602130632061203210a386b165b06560836381b261506121602130632061203210608363812160213063206120321060836451 box27719_6_gram5_run32_eq (box27719_6_gram5_run64_eq))

private def box27719_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram5_run64 0 0 0 6 (82257622845147) false).map Grid.toRows)
private def box27719_6_gram5_left : Option (Grid 12) := box27719_6_gram5_leftRows.map Grid.ofRows
private theorem box27719_6_gram5_left_eq : splitChild? row27719Orientation.signs box27719_6_gram5_run64 0 0 0 6 (82257622845147) false = box27719_6_gram5_left := by decide +kernel

private def box27719_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram5_run64 0 0 0 6 (82257622845147) true).map Grid.toRows)
private def box27719_6_gram5_right : Option (Grid 12) := box27719_6_gram5_rightRows.map Grid.ofRows
private theorem box27719_6_gram5_right_eq : splitChild? row27719Orientation.signs box27719_6_gram5_run64 0 0 0 6 (82257622845147) true = box27719_6_gram5_right := by decide +kernel

private def box27719_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram5_left.bind (run row27719Orientation.signs 7 0xb18282b1b2618231816021606120))).map Grid.toRows)
private def box27719_6_gram6_run0 : Option (Grid 12) := box27719_6_gram6_run0Rows.map Grid.ofRows
private theorem box27719_6_gram6_run0_eq : (box27719_6_gram5_left.bind (run row27719Orientation.signs 7 0xb18282b1b2618231816021606120)) = box27719_6_gram6_run0 := by decide +kernel

private theorem box27719_6_gram6_run : box27719_6_gram5_left.bind (run row27719Orientation.signs 7 0xb18282b1b2618231816021606120) = box27719_6_gram6_run0 :=
  box27719_6_gram6_run0_eq

def box27719_6_gram6 : Tree 12 := .close 7 0xb18282b1b2618231816021606120
private theorem box27719_6_gram6_checked : box27719_6_gram6.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box27719_6_gram6_run (by decide +kernel)

private def box27719_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram5_right.bind (run row27719Orientation.signs 32 0x432121304310321042a7a486a274a263a65364b142b140b1b490846043502130642063206120321042a7a486a386b165b065b083a263a65384b164b154b140b15061b321b4908460216021306120641063103210))).map Grid.toRows)
private def box27719_6_gram7_run0 : Option (Grid 12) := box27719_6_gram7_run0Rows.map Grid.ofRows
private theorem box27719_6_gram7_run0_eq : (box27719_6_gram5_right.bind (run row27719Orientation.signs 32 0x432121304310321042a7a486a274a263a65364b142b140b1b490846043502130642063206120321042a7a486a386b165b065b083a263a65384b164b154b140b15061b321b4908460216021306120641063103210)) = box27719_6_gram7_run0 := by decide +kernel

private def box27719_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram7_run0.bind (run row27719Orientation.signs 10 0x432121304310321042a7a486a274a263a65364b1))).map Grid.toRows)
private def box27719_6_gram7_run32 : Option (Grid 12) := box27719_6_gram7_run32Rows.map Grid.ofRows
private theorem box27719_6_gram7_run32_eq : (box27719_6_gram7_run0.bind (run row27719Orientation.signs 10 0x432121304310321042a7a486a274a263a65364b1)) = box27719_6_gram7_run32 := by decide +kernel

private theorem box27719_6_gram7_run : box27719_6_gram5_right.bind (run row27719Orientation.signs 42 0x432121304310321042a7a486a274a263a65364b142b140b1b490846043502130642063206120321042a7a486a386b165b065b083a263a65384b164b154b140b15061b321b4908460216021306120641063103210) = box27719_6_gram7_run32 :=
  run_from_eq row27719Orientation.signs 32 10 0x432121304310321042a7a486a274a263a65364b142b140b1b490846043502130642063206120321042a7a486a386b165b065b083a263a65384b164b154b140b15061b321b4908460216021306120641063103210 box27719_6_gram7_run0_eq (box27719_6_gram7_run32_eq)

def box27719_6_gram7 : Tree 12 := .close 42 0x432121304310321042a7a486a274a263a65364b142b140b1b490846043502130642063206120321042a7a486a386b165b065b083a263a65384b164b154b140b15061b321b4908460216021306120641063103210
private theorem box27719_6_gram7_checked : box27719_6_gram7.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box27719_6_gram7_run (by decide +kernel)

def box27719_6_gram5 : Tree 12 := .split 67 0xb165b065b083608384b180b140b15061b32121602130632061203210a386b165b06560836381b261506121602130632061203210608363812160213063206120321060836451b49054902160823021306320b210321084b9b165b065608354b1638180615061b49021602130632061203210b165b06550616021213061203210213032102160 0 6 (82257622845147) box27719_6_gram6 box27719_6_gram7
private theorem box27719_6_gram5_checked : box27719_6_gram5.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box27719_6_gram5_run box27719_6_gram5_left_eq box27719_6_gram5_right_eq box27719_6_gram6_checked box27719_6_gram7_checked

def box27719_6_gram1 : Tree 12 := .split 0 0x0 1 6 (115447380884958) box27719_6_gram2 box27719_6_gram5
theorem box27719_6_gram1_checked : box27719_6_gram1.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27719_6_gram1_run box27719_6_gram1_left_eq box27719_6_gram1_right_eq box27719_6_gram2_checked box27719_6_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

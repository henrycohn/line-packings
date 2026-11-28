module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28022 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28022_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28022Pattern row28022Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box28022_11_start : Option (Grid 12) := box28022_11_startRows.map Grid.ofRows
private theorem box28022_11_start_eq : (some (angleStart row28022Pattern row28022Cuts (207851678114774, 208221114021707))) = box28022_11_start := by decide +kernel

private def box28022_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_start.bind (run row28022Orientation.signs 5 0x6340a953a153a053a043))).map Grid.toRows)
private def box28022_11_gram0_run0 : Option (Grid 12) := box28022_11_gram0_run0Rows.map Grid.ofRows
private theorem box28022_11_gram0_run0_eq : (box28022_11_start.bind (run row28022Orientation.signs 5 0x6340a953a153a053a043)) = box28022_11_gram0_run0 := by decide +kernel

private theorem box28022_11_gram0_run : box28022_11_start.bind (run row28022Orientation.signs 5 0x6340a953a153a053a043) = box28022_11_gram0_run0 :=
  box28022_11_gram0_run0_eq

private def box28022_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_11_gram0_run0 0 0 3 11 (-116858542213403) false).map Grid.toRows)
private def box28022_11_gram0_left : Option (Grid 12) := box28022_11_gram0_leftRows.map Grid.ofRows
private theorem box28022_11_gram0_left_eq : splitChild? row28022Orientation.signs box28022_11_gram0_run0 0 0 3 11 (-116858542213403) false = box28022_11_gram0_left := by decide +kernel

private def box28022_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_11_gram0_run0 0 0 3 11 (-116858542213403) true).map Grid.toRows)
private def box28022_11_gram0_right : Option (Grid 12) := box28022_11_gram0_rightRows.map Grid.ofRows
private theorem box28022_11_gram0_right_eq : splitChild? row28022Orientation.signs box28022_11_gram0_run0 0 0 3 11 (-116858542213403) true = box28022_11_gram0_right := by decide +kernel

private def box28022_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram0_left.bind (run row28022Orientation.signs 1 0xb493))).map Grid.toRows)
private def box28022_11_gram1_run0 : Option (Grid 12) := box28022_11_gram1_run0Rows.map Grid.ofRows
private theorem box28022_11_gram1_run0_eq : (box28022_11_gram0_left.bind (run row28022Orientation.signs 1 0xb493)) = box28022_11_gram1_run0 := by decide +kernel

private theorem box28022_11_gram1_run : box28022_11_gram0_left.bind (run row28022Orientation.signs 1 0xb493) = box28022_11_gram1_run0 :=
  box28022_11_gram1_run0_eq

private def box28022_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_11_gram1_run0 0 0 1 11 (78950793444724) false).map Grid.toRows)
private def box28022_11_gram1_left : Option (Grid 12) := box28022_11_gram1_leftRows.map Grid.ofRows
private theorem box28022_11_gram1_left_eq : splitChild? row28022Orientation.signs box28022_11_gram1_run0 0 0 1 11 (78950793444724) false = box28022_11_gram1_left := by decide +kernel

private def box28022_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_11_gram1_run0 0 0 1 11 (78950793444724) true).map Grid.toRows)
private def box28022_11_gram1_right : Option (Grid 12) := box28022_11_gram1_rightRows.map Grid.ofRows
private theorem box28022_11_gram1_right_eq : splitChild? row28022Orientation.signs box28022_11_gram1_run0 0 0 1 11 (78950793444724) true = box28022_11_gram1_right := by decide +kernel

private def box28022_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram1_left.bind (run row28022Orientation.signs 32 0x21a9a287a1b5b184ba64a964a893a95395b192618261b490b19021909260a940a64060b4b08494839083b6918691b09180916091b4819481b490b084849381939183908398b1b091))).map Grid.toRows)
private def box28022_11_gram2_run0 : Option (Grid 12) := box28022_11_gram2_run0Rows.map Grid.ofRows
private theorem box28022_11_gram2_run0_eq : (box28022_11_gram1_left.bind (run row28022Orientation.signs 32 0x21a9a287a1b5b184ba64a964a893a95395b192618261b490b19021909260a940a64060b4b08494839083b6918691b09180916091b4819481b490b084849381939183908398b1b091)) = box28022_11_gram2_run0 := by decide +kernel

private def box28022_11_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram2_run0.bind (run row28022Orientation.signs 4 0x21a9a287a1b5b184))).map Grid.toRows)
private def box28022_11_gram2_run32 : Option (Grid 12) := box28022_11_gram2_run32Rows.map Grid.ofRows
private theorem box28022_11_gram2_run32_eq : (box28022_11_gram2_run0.bind (run row28022Orientation.signs 4 0x21a9a287a1b5b184)) = box28022_11_gram2_run32 := by decide +kernel

private theorem box28022_11_gram2_run : box28022_11_gram1_left.bind (run row28022Orientation.signs 36 0x21a9a287a1b5b184ba64a964a893a95395b192618261b490b19021909260a940a64060b4b08494839083b6918691b09180916091b4819481b490b084849381939183908398b1b091) = box28022_11_gram2_run32 :=
  run_from_eq row28022Orientation.signs 32 4 0x21a9a287a1b5b184ba64a964a893a95395b192618261b490b19021909260a940a64060b4b08494839083b6918691b09180916091b4819481b490b084849381939183908398b1b091 box28022_11_gram2_run0_eq (box28022_11_gram2_run32_eq)

def box28022_11_gram2 : Tree 12 := .close 36 0x21a9a287a1b5b184ba64a964a893a95395b192618261b490b19021909260a940a64060b4b08494839083b6918691b09180916091b4819481b490b084849381939183908398b1b091
private theorem box28022_11_gram2_checked : box28022_11_gram2.checkToFrom row28022Orientation.signs (fun _ => false) box28022_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box28022_11_gram2_run (by decide +kernel)

private theorem box28022_11_gram3_run : box28022_11_gram1_right.bind (run row28022Orientation.signs 0 0x0) = box28022_11_gram1_right :=
  run_from_zero row28022Orientation.signs 0 box28022_11_gram1_right

private def box28022_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_11_gram1_right 0 0 3 11 (-148353416875744) false).map Grid.toRows)
private def box28022_11_gram3_left : Option (Grid 12) := box28022_11_gram3_leftRows.map Grid.ofRows
private theorem box28022_11_gram3_left_eq : splitChild? row28022Orientation.signs box28022_11_gram1_right 0 0 3 11 (-148353416875744) false = box28022_11_gram3_left := by decide +kernel

private def box28022_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_11_gram1_right 0 0 3 11 (-148353416875744) true).map Grid.toRows)
private def box28022_11_gram3_right : Option (Grid 12) := box28022_11_gram3_rightRows.map Grid.ofRows
private theorem box28022_11_gram3_right_eq : splitChild? row28022Orientation.signs box28022_11_gram1_right 0 0 3 11 (-148353416875744) true = box28022_11_gram3_right := by decide +kernel

private def box28022_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram3_left.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_11_gram4_run0 : Option (Grid 12) := box28022_11_gram4_run0Rows.map Grid.ofRows
private theorem box28022_11_gram4_run0_eq : (box28022_11_gram3_left.bind (run row28022Orientation.signs 1 0xb031)) = box28022_11_gram4_run0 := by decide +kernel

private theorem box28022_11_gram4_run : box28022_11_gram3_left.bind (run row28022Orientation.signs 1 0xb031) = box28022_11_gram4_run0 :=
  box28022_11_gram4_run0_eq

def box28022_11_gram4 : Tree 12 := .close 1 0xb031
private theorem box28022_11_gram4_checked : box28022_11_gram4.checkToFrom row28022Orientation.signs (fun _ => false) box28022_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box28022_11_gram4_run (by decide +kernel)

private def box28022_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram3_right.bind (run row28022Orientation.signs 32 0xa940a0535091926195b0509195b02160509195b06091509195b06184509195b0509195b0914350b1869182306394b19381938093948391438043943084939083b04398b3b493b083))).map Grid.toRows)
private def box28022_11_gram5_run0 : Option (Grid 12) := box28022_11_gram5_run0Rows.map Grid.ofRows
private theorem box28022_11_gram5_run0_eq : (box28022_11_gram3_right.bind (run row28022Orientation.signs 32 0xa940a0535091926195b0509195b02160509195b06091509195b06184509195b0509195b0914350b1869182306394b19381938093948391438043943084939083b04398b3b493b083)) = box28022_11_gram5_run0 := by decide +kernel

private def box28022_11_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram5_run0.bind (run row28022Orientation.signs 4 0xa940a05350919261))).map Grid.toRows)
private def box28022_11_gram5_run32 : Option (Grid 12) := box28022_11_gram5_run32Rows.map Grid.ofRows
private theorem box28022_11_gram5_run32_eq : (box28022_11_gram5_run0.bind (run row28022Orientation.signs 4 0xa940a05350919261)) = box28022_11_gram5_run32 := by decide +kernel

private theorem box28022_11_gram5_run : box28022_11_gram3_right.bind (run row28022Orientation.signs 36 0xa940a0535091926195b0509195b02160509195b06091509195b06184509195b0509195b0914350b1869182306394b19381938093948391438043943084939083b04398b3b493b083) = box28022_11_gram5_run32 :=
  run_from_eq row28022Orientation.signs 32 4 0xa940a0535091926195b0509195b02160509195b06091509195b06184509195b0509195b0914350b1869182306394b19381938093948391438043943084939083b04398b3b493b083 box28022_11_gram5_run0_eq (box28022_11_gram5_run32_eq)

private def box28022_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_11_gram5_run32 0 0 1 11 (100524579997731) false).map Grid.toRows)
private def box28022_11_gram5_left : Option (Grid 12) := box28022_11_gram5_leftRows.map Grid.ofRows
private theorem box28022_11_gram5_left_eq : splitChild? row28022Orientation.signs box28022_11_gram5_run32 0 0 1 11 (100524579997731) false = box28022_11_gram5_left := by decide +kernel

private def box28022_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_11_gram5_run32 0 0 1 11 (100524579997731) true).map Grid.toRows)
private def box28022_11_gram5_right : Option (Grid 12) := box28022_11_gram5_rightRows.map Grid.ofRows
private theorem box28022_11_gram5_right_eq : splitChild? row28022Orientation.signs box28022_11_gram5_run32 0 0 1 11 (100524579997731) true = box28022_11_gram5_right := by decide +kernel

private def box28022_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram5_left.bind (run row28022Orientation.signs 10 0xa287a8935091a964a953a65395b165b1b6916591))).map Grid.toRows)
private def box28022_11_gram6_run0 : Option (Grid 12) := box28022_11_gram6_run0Rows.map Grid.ofRows
private theorem box28022_11_gram6_run0_eq : (box28022_11_gram5_left.bind (run row28022Orientation.signs 10 0xa287a8935091a964a953a65395b165b1b6916591)) = box28022_11_gram6_run0 := by decide +kernel

private theorem box28022_11_gram6_run : box28022_11_gram5_left.bind (run row28022Orientation.signs 10 0xa287a8935091a964a953a65395b165b1b6916591) = box28022_11_gram6_run0 :=
  box28022_11_gram6_run0_eq

private def box28022_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_11_gram6_run0 0 0 3 11 (-132605979544574) false).map Grid.toRows)
private def box28022_11_gram6_left : Option (Grid 12) := box28022_11_gram6_leftRows.map Grid.ofRows
private theorem box28022_11_gram6_left_eq : splitChild? row28022Orientation.signs box28022_11_gram6_run0 0 0 3 11 (-132605979544574) false = box28022_11_gram6_left := by decide +kernel

private def box28022_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_11_gram6_run0 0 0 3 11 (-132605979544574) true).map Grid.toRows)
private def box28022_11_gram6_right : Option (Grid 12) := box28022_11_gram6_rightRows.map Grid.ofRows
private theorem box28022_11_gram6_right_eq : splitChild? row28022Orientation.signs box28022_11_gram6_run0 0 0 3 11 (-132605979544574) true = box28022_11_gram6_right := by decide +kernel

private def box28022_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram6_left.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_11_gram7_run0 : Option (Grid 12) := box28022_11_gram7_run0Rows.map Grid.ofRows
private theorem box28022_11_gram7_run0_eq : (box28022_11_gram6_left.bind (run row28022Orientation.signs 1 0xb031)) = box28022_11_gram7_run0 := by decide +kernel

private theorem box28022_11_gram7_run : box28022_11_gram6_left.bind (run row28022Orientation.signs 1 0xb031) = box28022_11_gram7_run0 :=
  box28022_11_gram7_run0_eq

def box28022_11_gram7 : Tree 12 := .close 1 0xb031
private theorem box28022_11_gram7_checked : box28022_11_gram7.checkToFrom row28022Orientation.signs (fun _ => false) box28022_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box28022_11_gram7_run (by decide +kernel)

private def box28022_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram6_right.bind (run row28022Orientation.signs 32 0xa910a1b5a062a691a291a09160919261ba90a1902160a28760b46184a964a893b4938493b093948391839083a953b043a062a6918691a29195b0a1b598b3ba93b493b083))).map Grid.toRows)
private def box28022_11_gram8_run0 : Option (Grid 12) := box28022_11_gram8_run0Rows.map Grid.ofRows
private theorem box28022_11_gram8_run0_eq : (box28022_11_gram6_right.bind (run row28022Orientation.signs 32 0xa910a1b5a062a691a291a09160919261ba90a1902160a28760b46184a964a893b4938493b093948391839083a953b043a062a6918691a29195b0a1b598b3ba93b493b083)) = box28022_11_gram8_run0 := by decide +kernel

private def box28022_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram8_run0.bind (run row28022Orientation.signs 2 0xa910a1b5))).map Grid.toRows)
private def box28022_11_gram8_run32 : Option (Grid 12) := box28022_11_gram8_run32Rows.map Grid.ofRows
private theorem box28022_11_gram8_run32_eq : (box28022_11_gram8_run0.bind (run row28022Orientation.signs 2 0xa910a1b5)) = box28022_11_gram8_run32 := by decide +kernel

private theorem box28022_11_gram8_run : box28022_11_gram6_right.bind (run row28022Orientation.signs 34 0xa910a1b5a062a691a291a09160919261ba90a1902160a28760b46184a964a893b4938493b093948391839083a953b043a062a6918691a29195b0a1b598b3ba93b493b083) = box28022_11_gram8_run32 :=
  run_from_eq row28022Orientation.signs 32 2 0xa910a1b5a062a691a291a09160919261ba90a1902160a28760b46184a964a893b4938493b093948391839083a953b043a062a6918691a29195b0a1b598b3ba93b493b083 box28022_11_gram8_run0_eq (box28022_11_gram8_run32_eq)

def box28022_11_gram8 : Tree 12 := .close 34 0xa910a1b5a062a691a291a09160919261ba90a1902160a28760b46184a964a893b4938493b093948391839083a953b043a062a6918691a29195b0a1b598b3ba93b493b083
private theorem box28022_11_gram8_checked : box28022_11_gram8.checkToFrom row28022Orientation.signs (fun _ => false) box28022_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box28022_11_gram8_run (by decide +kernel)

def box28022_11_gram6 : Tree 12 := .split 10 0xa287a8935091a964a953a65395b165b1b6916591 3 11 (-132605979544574) box28022_11_gram7 box28022_11_gram8
private theorem box28022_11_gram6_checked : box28022_11_gram6.checkToFrom row28022Orientation.signs (fun _ => false) box28022_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box28022_11_gram6_run box28022_11_gram6_left_eq box28022_11_gram6_right_eq box28022_11_gram7_checked box28022_11_gram8_checked

private def box28022_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram5_right.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_11_gram9_run0 : Option (Grid 12) := box28022_11_gram9_run0Rows.map Grid.ofRows
private theorem box28022_11_gram9_run0_eq : (box28022_11_gram5_right.bind (run row28022Orientation.signs 1 0xb031)) = box28022_11_gram9_run0 := by decide +kernel

private theorem box28022_11_gram9_run : box28022_11_gram5_right.bind (run row28022Orientation.signs 1 0xb031) = box28022_11_gram9_run0 :=
  box28022_11_gram9_run0_eq

def box28022_11_gram9 : Tree 12 := .close 1 0xb031
private theorem box28022_11_gram9_checked : box28022_11_gram9.checkToFrom row28022Orientation.signs (fun _ => false) box28022_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box28022_11_gram9_run (by decide +kernel)

def box28022_11_gram5 : Tree 12 := .split 36 0xa940a0535091926195b0509195b02160509195b06091509195b06184509195b0509195b0914350b1869182306394b19381938093948391438043943084939083b04398b3b493b083 1 11 (100524579997731) box28022_11_gram6 box28022_11_gram9
private theorem box28022_11_gram5_checked : box28022_11_gram5.checkToFrom row28022Orientation.signs (fun _ => false) box28022_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box28022_11_gram5_run box28022_11_gram5_left_eq box28022_11_gram5_right_eq box28022_11_gram6_checked box28022_11_gram9_checked

def box28022_11_gram3 : Tree 12 := .split 0 0x0 3 11 (-148353416875744) box28022_11_gram4 box28022_11_gram5
private theorem box28022_11_gram3_checked : box28022_11_gram3.checkToFrom row28022Orientation.signs (fun _ => false) box28022_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box28022_11_gram3_run box28022_11_gram3_left_eq box28022_11_gram3_right_eq box28022_11_gram4_checked box28022_11_gram5_checked

def box28022_11_gram1 : Tree 12 := .split 1 0xb493 1 11 (78950793444724) box28022_11_gram2 box28022_11_gram3
private theorem box28022_11_gram1_checked : box28022_11_gram1.checkToFrom row28022Orientation.signs (fun _ => false) box28022_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box28022_11_gram1_run box28022_11_gram1_left_eq box28022_11_gram1_right_eq box28022_11_gram2_checked box28022_11_gram3_checked

private theorem box28022_11_gram10_run : box28022_11_gram0_right.bind (run row28022Orientation.signs 0 0x0) = box28022_11_gram0_right :=
  run_from_zero row28022Orientation.signs 0 box28022_11_gram0_right

private def box28022_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_11_gram0_right 0 0 1 11 (84665815166821) false).map Grid.toRows)
private def box28022_11_gram10_left : Option (Grid 12) := box28022_11_gram10_leftRows.map Grid.ofRows
private theorem box28022_11_gram10_left_eq : splitChild? row28022Orientation.signs box28022_11_gram0_right 0 0 1 11 (84665815166821) false = box28022_11_gram10_left := by decide +kernel

private def box28022_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_11_gram0_right 0 0 1 11 (84665815166821) true).map Grid.toRows)
private def box28022_11_gram10_right : Option (Grid 12) := box28022_11_gram10_rightRows.map Grid.ofRows
private theorem box28022_11_gram10_right_eq : splitChild? row28022Orientation.signs box28022_11_gram0_right 0 0 1 11 (84665815166821) true = box28022_11_gram10_right := by decide +kernel

private def box28022_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram10_left.bind (run row28022Orientation.signs 32 0x612021a9a287a1b560b4ba64a964a893a653b69165918291926195b094b0659021909260a940b430b13063b963b460b4618498b39483b04350b1b6918691b0916091b481b4309430b130b410b498b39884938193b0939183908398b1b091))).map Grid.toRows)
private def box28022_11_gram11_run0 : Option (Grid 12) := box28022_11_gram11_run0Rows.map Grid.ofRows
private theorem box28022_11_gram11_run0_eq : (box28022_11_gram10_left.bind (run row28022Orientation.signs 32 0x612021a9a287a1b560b4ba64a964a893a653b69165918291926195b094b0659021909260a940b430b13063b963b460b4618498b39483b04350b1b6918691b0916091b481b4309430b130b410b498b39884938193b0939183908398b1b091)) = box28022_11_gram11_run0 := by decide +kernel

private def box28022_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram11_run0.bind (run row28022Orientation.signs 15 0x612021a9a287a1b560b4ba64a964a893a653b69165918291926195b094b0))).map Grid.toRows)
private def box28022_11_gram11_run32 : Option (Grid 12) := box28022_11_gram11_run32Rows.map Grid.ofRows
private theorem box28022_11_gram11_run32_eq : (box28022_11_gram11_run0.bind (run row28022Orientation.signs 15 0x612021a9a287a1b560b4ba64a964a893a653b69165918291926195b094b0)) = box28022_11_gram11_run32 := by decide +kernel

private theorem box28022_11_gram11_run : box28022_11_gram10_left.bind (run row28022Orientation.signs 47 0x612021a9a287a1b560b4ba64a964a893a653b69165918291926195b094b0659021909260a940b430b13063b963b460b4618498b39483b04350b1b6918691b0916091b481b4309430b130b410b498b39884938193b0939183908398b1b091) = box28022_11_gram11_run32 :=
  run_from_eq row28022Orientation.signs 32 15 0x612021a9a287a1b560b4ba64a964a893a653b69165918291926195b094b0659021909260a940b430b13063b963b460b4618498b39483b04350b1b6918691b0916091b481b4309430b130b410b498b39884938193b0939183908398b1b091 box28022_11_gram11_run0_eq (box28022_11_gram11_run32_eq)

def box28022_11_gram11 : Tree 12 := .close 47 0x612021a9a287a1b560b4ba64a964a893a653b69165918291926195b094b0659021909260a940b430b13063b963b460b4618498b39483b04350b1b6918691b0916091b481b4309430b130b410b498b39884938193b0939183908398b1b091
private theorem box28022_11_gram11_checked : box28022_11_gram11.checkToFrom row28022Orientation.signs (fun _ => false) box28022_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box28022_11_gram11_run (by decide +kernel)

private def box28022_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram10_right.bind (run row28022Orientation.signs 4 0xb19595b1b195b051))).map Grid.toRows)
private def box28022_11_gram12_run0 : Option (Grid 12) := box28022_11_gram12_run0Rows.map Grid.ofRows
private theorem box28022_11_gram12_run0_eq : (box28022_11_gram10_right.bind (run row28022Orientation.signs 4 0xb19595b1b195b051)) = box28022_11_gram12_run0 := by decide +kernel

private theorem box28022_11_gram12_run : box28022_11_gram10_right.bind (run row28022Orientation.signs 4 0xb19595b1b195b051) = box28022_11_gram12_run0 :=
  box28022_11_gram12_run0_eq

private def box28022_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_11_gram12_run0 0 0 3 11 (-71177256309251) false).map Grid.toRows)
private def box28022_11_gram12_left : Option (Grid 12) := box28022_11_gram12_leftRows.map Grid.ofRows
private theorem box28022_11_gram12_left_eq : splitChild? row28022Orientation.signs box28022_11_gram12_run0 0 0 3 11 (-71177256309251) false = box28022_11_gram12_left := by decide +kernel

private def box28022_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_11_gram12_run0 0 0 3 11 (-71177256309251) true).map Grid.toRows)
private def box28022_11_gram12_right : Option (Grid 12) := box28022_11_gram12_rightRows.map Grid.ofRows
private theorem box28022_11_gram12_right_eq : splitChild? row28022Orientation.signs box28022_11_gram12_run0 0 0 3 11 (-71177256309251) true = box28022_11_gram12_right := by decide +kernel

private theorem box28022_11_gram13_run : box28022_11_gram12_left.bind (run row28022Orientation.signs 0 0x0) = box28022_11_gram12_left :=
  run_from_zero row28022Orientation.signs 0 box28022_11_gram12_left

private def box28022_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_11_gram12_left 0 0 1 11 (110471891378642) false).map Grid.toRows)
private def box28022_11_gram13_left : Option (Grid 12) := box28022_11_gram13_leftRows.map Grid.ofRows
private theorem box28022_11_gram13_left_eq : splitChild? row28022Orientation.signs box28022_11_gram12_left 0 0 1 11 (110471891378642) false = box28022_11_gram13_left := by decide +kernel

private def box28022_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_11_gram12_left 0 0 1 11 (110471891378642) true).map Grid.toRows)
private def box28022_11_gram13_right : Option (Grid 12) := box28022_11_gram13_rightRows.map Grid.ofRows
private theorem box28022_11_gram13_right_eq : splitChild? row28022Orientation.signs box28022_11_gram12_left 0 0 1 11 (110471891378642) true = box28022_11_gram13_right := by decide +kernel

private def box28022_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram13_left.bind (run row28022Orientation.signs 7 0x6591b481b451541095b150b1b091))).map Grid.toRows)
private def box28022_11_gram14_run0 : Option (Grid 12) := box28022_11_gram14_run0Rows.map Grid.ofRows
private theorem box28022_11_gram14_run0_eq : (box28022_11_gram13_left.bind (run row28022Orientation.signs 7 0x6591b481b451541095b150b1b091)) = box28022_11_gram14_run0 := by decide +kernel

private theorem box28022_11_gram14_run : box28022_11_gram13_left.bind (run row28022Orientation.signs 7 0x6591b481b451541095b150b1b091) = box28022_11_gram14_run0 :=
  box28022_11_gram14_run0_eq

private def box28022_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_11_gram14_run0 0 0 3 11 (-94017899261327) false).map Grid.toRows)
private def box28022_11_gram14_left : Option (Grid 12) := box28022_11_gram14_leftRows.map Grid.ofRows
private theorem box28022_11_gram14_left_eq : splitChild? row28022Orientation.signs box28022_11_gram14_run0 0 0 3 11 (-94017899261327) false = box28022_11_gram14_left := by decide +kernel

private def box28022_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_11_gram14_run0 0 0 3 11 (-94017899261327) true).map Grid.toRows)
private def box28022_11_gram14_right : Option (Grid 12) := box28022_11_gram14_rightRows.map Grid.ofRows
private theorem box28022_11_gram14_right_eq : splitChild? row28022Orientation.signs box28022_11_gram14_run0 0 0 3 11 (-94017899261327) true = box28022_11_gram14_right := by decide +kernel

private def box28022_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram14_left.bind (run row28022Orientation.signs 9 0x54b06091509194308493908398b3b493b083))).map Grid.toRows)
private def box28022_11_gram15_run0 : Option (Grid 12) := box28022_11_gram15_run0Rows.map Grid.ofRows
private theorem box28022_11_gram15_run0_eq : (box28022_11_gram14_left.bind (run row28022Orientation.signs 9 0x54b06091509194308493908398b3b493b083)) = box28022_11_gram15_run0 := by decide +kernel

private theorem box28022_11_gram15_run : box28022_11_gram14_left.bind (run row28022Orientation.signs 9 0x54b06091509194308493908398b3b493b083) = box28022_11_gram15_run0 :=
  box28022_11_gram15_run0_eq

private def box28022_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_11_gram15_run0 0 0 1 11 (97568853272731) false).map Grid.toRows)
private def box28022_11_gram15_left : Option (Grid 12) := box28022_11_gram15_leftRows.map Grid.ofRows
private theorem box28022_11_gram15_left_eq : splitChild? row28022Orientation.signs box28022_11_gram15_run0 0 0 1 11 (97568853272731) false = box28022_11_gram15_left := by decide +kernel

private def box28022_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_11_gram15_run0 0 0 1 11 (97568853272731) true).map Grid.toRows)
private def box28022_11_gram15_right : Option (Grid 12) := box28022_11_gram15_rightRows.map Grid.ofRows
private theorem box28022_11_gram15_right_eq : splitChild? row28022Orientation.signs box28022_11_gram15_run0 0 0 1 11 (97568853272731) true = box28022_11_gram15_right := by decide +kernel

private def box28022_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram15_left.bind (run row28022Orientation.signs 14 0xb691b0916091a65391435041a64063b460b494b365b154b1b691b481))).map Grid.toRows)
private def box28022_11_gram16_run0 : Option (Grid 12) := box28022_11_gram16_run0Rows.map Grid.ofRows
private theorem box28022_11_gram16_run0_eq : (box28022_11_gram15_left.bind (run row28022Orientation.signs 14 0xb691b0916091a65391435041a64063b460b494b365b154b1b691b481)) = box28022_11_gram16_run0 := by decide +kernel

private theorem box28022_11_gram16_run : box28022_11_gram15_left.bind (run row28022Orientation.signs 14 0xb691b0916091a65391435041a64063b460b494b365b154b1b691b481) = box28022_11_gram16_run0 :=
  box28022_11_gram16_run0_eq

private def box28022_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_11_gram16_run0 0 0 3 11 (-105438220737365) false).map Grid.toRows)
private def box28022_11_gram16_left : Option (Grid 12) := box28022_11_gram16_leftRows.map Grid.ofRows
private theorem box28022_11_gram16_left_eq : splitChild? row28022Orientation.signs box28022_11_gram16_run0 0 0 3 11 (-105438220737365) false = box28022_11_gram16_left := by decide +kernel

private def box28022_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_11_gram16_run0 0 0 3 11 (-105438220737365) true).map Grid.toRows)
private def box28022_11_gram16_right : Option (Grid 12) := box28022_11_gram16_rightRows.map Grid.ofRows
private theorem box28022_11_gram16_right_eq : splitChild? row28022Orientation.signs box28022_11_gram16_run0 0 0 3 11 (-105438220737365) true = box28022_11_gram16_right := by decide +kernel

private def box28022_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram16_left.bind (run row28022Orientation.signs 26 0xa287a893a953a2919261826195b021909260a1b56184ba93849381939083a9539143869195b060b4a96498b394b3b493b483b083))).map Grid.toRows)
private def box28022_11_gram17_run0 : Option (Grid 12) := box28022_11_gram17_run0Rows.map Grid.ofRows
private theorem box28022_11_gram17_run0_eq : (box28022_11_gram16_left.bind (run row28022Orientation.signs 26 0xa287a893a953a2919261826195b021909260a1b56184ba93849381939083a9539143869195b060b4a96498b394b3b493b483b083)) = box28022_11_gram17_run0 := by decide +kernel

private theorem box28022_11_gram17_run : box28022_11_gram16_left.bind (run row28022Orientation.signs 26 0xa287a893a953a2919261826195b021909260a1b56184ba93849381939083a9539143869195b060b4a96498b394b3b493b483b083) = box28022_11_gram17_run0 :=
  box28022_11_gram17_run0_eq

def box28022_11_gram17 : Tree 12 := .close 26 0xa287a893a953a2919261826195b021909260a1b56184ba93849381939083a9539143869195b060b4a96498b394b3b493b483b083
private theorem box28022_11_gram17_checked : box28022_11_gram17.checkToFrom row28022Orientation.signs (fun _ => false) box28022_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box28022_11_gram17_run (by decide +kernel)

private def box28022_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram16_right.bind (run row28022Orientation.signs 32 0x612021a9a287a1b560b4ba64a864a953a65395b165b1b6918691b481926182615341216065a461848493914354b1869163b963b460b4a96498b394b3b493b083))).map Grid.toRows)
private def box28022_11_gram18_run0 : Option (Grid 12) := box28022_11_gram18_run0Rows.map Grid.ofRows
private theorem box28022_11_gram18_run0_eq : (box28022_11_gram16_right.bind (run row28022Orientation.signs 32 0x612021a9a287a1b560b4ba64a864a953a65395b165b1b6918691b481926182615341216065a461848493914354b1869163b963b460b4a96498b394b3b493b083)) = box28022_11_gram18_run0 := by decide +kernel

private theorem box28022_11_gram18_run : box28022_11_gram16_right.bind (run row28022Orientation.signs 32 0x612021a9a287a1b560b4ba64a864a953a65395b165b1b6918691b481926182615341216065a461848493914354b1869163b963b460b4a96498b394b3b493b083) = box28022_11_gram18_run0 :=
  box28022_11_gram18_run0_eq

def box28022_11_gram18 : Tree 12 := .close 32 0x612021a9a287a1b560b4ba64a864a953a65395b165b1b6918691b481926182615341216065a461848493914354b1869163b963b460b4a96498b394b3b493b083
private theorem box28022_11_gram18_checked : box28022_11_gram18.checkToFrom row28022Orientation.signs (fun _ => false) box28022_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box28022_11_gram18_run (by decide +kernel)

def box28022_11_gram16 : Tree 12 := .split 14 0xb691b0916091a65391435041a64063b460b494b365b154b1b691b481 3 11 (-105438220737365) box28022_11_gram17 box28022_11_gram18
private theorem box28022_11_gram16_checked : box28022_11_gram16.checkToFrom row28022Orientation.signs (fun _ => false) box28022_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box28022_11_gram16_run box28022_11_gram16_left_eq box28022_11_gram16_right_eq box28022_11_gram17_checked box28022_11_gram18_checked

private def box28022_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram15_right.bind (run row28022Orientation.signs 20 0xa953a964a65363b465a495b165b1b6916391b0916091b4515341a64091b5a05354b150b1b451b051))).map Grid.toRows)
private def box28022_11_gram19_run0 : Option (Grid 12) := box28022_11_gram19_run0Rows.map Grid.ofRows
private theorem box28022_11_gram19_run0_eq : (box28022_11_gram15_right.bind (run row28022Orientation.signs 20 0xa953a964a65363b465a495b165b1b6916391b0916091b4515341a64091b5a05354b150b1b451b051)) = box28022_11_gram19_run0 := by decide +kernel

private theorem box28022_11_gram19_run : box28022_11_gram15_right.bind (run row28022Orientation.signs 20 0xa953a964a65363b465a495b165b1b6916391b0916091b4515341a64091b5a05354b150b1b451b051) = box28022_11_gram19_run0 :=
  box28022_11_gram19_run0_eq

private def box28022_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_11_gram19_run0 0 0 3 11 (-105438220737365) false).map Grid.toRows)
private def box28022_11_gram19_left : Option (Grid 12) := box28022_11_gram19_leftRows.map Grid.ofRows
private theorem box28022_11_gram19_left_eq : splitChild? row28022Orientation.signs box28022_11_gram19_run0 0 0 3 11 (-105438220737365) false = box28022_11_gram19_left := by decide +kernel

private def box28022_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_11_gram19_run0 0 0 3 11 (-105438220737365) true).map Grid.toRows)
private def box28022_11_gram19_right : Option (Grid 12) := box28022_11_gram19_rightRows.map Grid.ofRows
private theorem box28022_11_gram19_right_eq : splitChild? row28022Orientation.signs box28022_11_gram19_run0 0 0 3 11 (-105438220737365) true = box28022_11_gram19_right := by decide +kernel

private def box28022_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram19_left.bind (run row28022Orientation.signs 20 0xa2878264a8938691a291829142b0b29092602160a1b560b4ba64a96498b394b391b381b3b431b031))).map Grid.toRows)
private def box28022_11_gram20_run0 : Option (Grid 12) := box28022_11_gram20_run0Rows.map Grid.ofRows
private theorem box28022_11_gram20_run0_eq : (box28022_11_gram19_left.bind (run row28022Orientation.signs 20 0xa2878264a8938691a291829142b0b29092602160a1b560b4ba64a96498b394b391b381b3b431b031)) = box28022_11_gram20_run0 := by decide +kernel

private theorem box28022_11_gram20_run : box28022_11_gram19_left.bind (run row28022Orientation.signs 20 0xa2878264a8938691a291829142b0b29092602160a1b560b4ba64a96498b394b391b381b3b431b031) = box28022_11_gram20_run0 :=
  box28022_11_gram20_run0_eq

def box28022_11_gram20 : Tree 12 := .close 20 0xa2878264a8938691a291829142b0b29092602160a1b560b4ba64a96498b394b391b381b3b431b031
private theorem box28022_11_gram20_checked : box28022_11_gram20.checkToFrom row28022Orientation.signs (fun _ => false) box28022_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box28022_11_gram20_run (by decide +kernel)

private def box28022_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram19_right.bind (run row28022Orientation.signs 32 0xa287a864a653a291926182618621219063b982a7a1956184a893a953914395b165b18691a2919261b651a19565a46184a9648493819394839083914354b18691216060b498b394b3b493))).map Grid.toRows)
private def box28022_11_gram21_run0 : Option (Grid 12) := box28022_11_gram21_run0Rows.map Grid.ofRows
private theorem box28022_11_gram21_run0_eq : (box28022_11_gram19_right.bind (run row28022Orientation.signs 32 0xa287a864a653a291926182618621219063b982a7a1956184a893a953914395b165b18691a2919261b651a19565a46184a9648493819394839083914354b18691216060b498b394b3b493)) = box28022_11_gram21_run0 := by decide +kernel

private def box28022_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram21_run0.bind (run row28022Orientation.signs 5 0xa287a864a653a2919261))).map Grid.toRows)
private def box28022_11_gram21_run32 : Option (Grid 12) := box28022_11_gram21_run32Rows.map Grid.ofRows
private theorem box28022_11_gram21_run32_eq : (box28022_11_gram21_run0.bind (run row28022Orientation.signs 5 0xa287a864a653a2919261)) = box28022_11_gram21_run32 := by decide +kernel

private theorem box28022_11_gram21_run : box28022_11_gram19_right.bind (run row28022Orientation.signs 37 0xa287a864a653a291926182618621219063b982a7a1956184a893a953914395b165b18691a2919261b651a19565a46184a9648493819394839083914354b18691216060b498b394b3b493) = box28022_11_gram21_run32 :=
  run_from_eq row28022Orientation.signs 32 5 0xa287a864a653a291926182618621219063b982a7a1956184a893a953914395b165b18691a2919261b651a19565a46184a9648493819394839083914354b18691216060b498b394b3b493 box28022_11_gram21_run0_eq (box28022_11_gram21_run32_eq)

def box28022_11_gram21 : Tree 12 := .close 37 0xa287a864a653a291926182618621219063b982a7a1956184a893a953914395b165b18691a2919261b651a19565a46184a9648493819394839083914354b18691216060b498b394b3b493
private theorem box28022_11_gram21_checked : box28022_11_gram21.checkToFrom row28022Orientation.signs (fun _ => false) box28022_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box28022_11_gram21_run (by decide +kernel)

def box28022_11_gram19 : Tree 12 := .split 20 0xa953a964a65363b465a495b165b1b6916391b0916091b4515341a64091b5a05354b150b1b451b051 3 11 (-105438220737365) box28022_11_gram20 box28022_11_gram21
private theorem box28022_11_gram19_checked : box28022_11_gram19.checkToFrom row28022Orientation.signs (fun _ => false) box28022_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box28022_11_gram19_run box28022_11_gram19_left_eq box28022_11_gram19_right_eq box28022_11_gram20_checked box28022_11_gram21_checked

def box28022_11_gram15 : Tree 12 := .split 9 0x54b06091509194308493908398b3b493b083 1 11 (97568853272731) box28022_11_gram16 box28022_11_gram19
private theorem box28022_11_gram15_checked : box28022_11_gram15.checkToFrom row28022Orientation.signs (fun _ => false) box28022_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box28022_11_gram15_run box28022_11_gram15_left_eq box28022_11_gram15_right_eq box28022_11_gram16_checked box28022_11_gram19_checked

private def box28022_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram14_right.bind (run row28022Orientation.signs 10 0x618454b0a640b053a0538691509198b3b493b043))).map Grid.toRows)
private def box28022_11_gram22_run0 : Option (Grid 12) := box28022_11_gram22_run0Rows.map Grid.ofRows
private theorem box28022_11_gram22_run0_eq : (box28022_11_gram14_right.bind (run row28022Orientation.signs 10 0x618454b0a640b053a0538691509198b3b493b043)) = box28022_11_gram22_run0 := by decide +kernel

private theorem box28022_11_gram22_run : box28022_11_gram14_right.bind (run row28022Orientation.signs 10 0x618454b0a640b053a0538691509198b3b493b043) = box28022_11_gram22_run0 :=
  box28022_11_gram22_run0_eq

private def box28022_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_11_gram22_run0 0 0 1 11 (97568853272731) false).map Grid.toRows)
private def box28022_11_gram22_left : Option (Grid 12) := box28022_11_gram22_leftRows.map Grid.ofRows
private theorem box28022_11_gram22_left_eq : splitChild? row28022Orientation.signs box28022_11_gram22_run0 0 0 1 11 (97568853272731) false = box28022_11_gram22_left := by decide +kernel

private def box28022_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_11_gram22_run0 0 0 1 11 (97568853272731) true).map Grid.toRows)
private def box28022_11_gram22_right : Option (Grid 12) := box28022_11_gram22_rightRows.map Grid.ofRows
private theorem box28022_11_gram22_right_eq : splitChild? row28022Orientation.signs box28022_11_gram22_run0 0 0 1 11 (97568853272731) true = box28022_11_gram22_right := by decide +kernel

private def box28022_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram22_left.bind (run row28022Orientation.signs 2 0xb091b031))).map Grid.toRows)
private def box28022_11_gram23_run0 : Option (Grid 12) := box28022_11_gram23_run0Rows.map Grid.ofRows
private theorem box28022_11_gram23_run0_eq : (box28022_11_gram22_left.bind (run row28022Orientation.signs 2 0xb091b031)) = box28022_11_gram23_run0 := by decide +kernel

private theorem box28022_11_gram23_run : box28022_11_gram22_left.bind (run row28022Orientation.signs 2 0xb091b031) = box28022_11_gram23_run0 :=
  box28022_11_gram23_run0_eq

def box28022_11_gram23 : Tree 12 := .close 2 0xb091b031
private theorem box28022_11_gram23_checked : box28022_11_gram23.checkToFrom row28022Orientation.signs (fun _ => false) box28022_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box28022_11_gram23_run (by decide +kernel)

private def box28022_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram22_right.bind (run row28022Orientation.signs 24 0xba515341a195a9536184a96494b3a653b05395b165b150b1b69186916391b0916091b45191b563b465a454b1b691b451))).map Grid.toRows)
private def box28022_11_gram24_run0 : Option (Grid 12) := box28022_11_gram24_run0Rows.map Grid.ofRows
private theorem box28022_11_gram24_run0_eq : (box28022_11_gram22_right.bind (run row28022Orientation.signs 24 0xba515341a195a9536184a96494b3a653b05395b165b150b1b69186916391b0916091b45191b563b465a454b1b691b451)) = box28022_11_gram24_run0 := by decide +kernel

private theorem box28022_11_gram24_run : box28022_11_gram22_right.bind (run row28022Orientation.signs 24 0xba515341a195a9536184a96494b3a653b05395b165b150b1b69186916391b0916091b45191b563b465a454b1b691b451) = box28022_11_gram24_run0 :=
  box28022_11_gram24_run0_eq

private def box28022_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_11_gram24_run0 0 0 3 11 (-82597577785289) false).map Grid.toRows)
private def box28022_11_gram24_left : Option (Grid 12) := box28022_11_gram24_leftRows.map Grid.ofRows
private theorem box28022_11_gram24_left_eq : splitChild? row28022Orientation.signs box28022_11_gram24_run0 0 0 3 11 (-82597577785289) false = box28022_11_gram24_left := by decide +kernel

private def box28022_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_11_gram24_run0 0 0 3 11 (-82597577785289) true).map Grid.toRows)
private def box28022_11_gram24_right : Option (Grid 12) := box28022_11_gram24_rightRows.map Grid.ofRows
private theorem box28022_11_gram24_right_eq : splitChild? row28022Orientation.signs box28022_11_gram24_run0 0 0 3 11 (-82597577785289) true = box28022_11_gram24_right := by decide +kernel

private def box28022_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram24_left.bind (run row28022Orientation.signs 32 0xa062a2919261a1902160a287a195a6b4a0b460b4a864a9b3ba53b05395b1b6918691b0916091509182615341b4a06184849390839143a06254b18691a29192612160a195a6b460b4a964a9b398b394b3b493ba53))).map Grid.toRows)
private def box28022_11_gram25_run0 : Option (Grid 12) := box28022_11_gram25_run0Rows.map Grid.ofRows
private theorem box28022_11_gram25_run0_eq : (box28022_11_gram24_left.bind (run row28022Orientation.signs 32 0xa062a2919261a1902160a287a195a6b4a0b460b4a864a9b3ba53b05395b1b6918691b0916091509182615341b4a06184849390839143a06254b18691a29192612160a195a6b460b4a964a9b398b394b3b493ba53)) = box28022_11_gram25_run0 := by decide +kernel

private def box28022_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram25_run0.bind (run row28022Orientation.signs 10 0xa062a2919261a1902160a287a195a6b4a0b460b4))).map Grid.toRows)
private def box28022_11_gram25_run32 : Option (Grid 12) := box28022_11_gram25_run32Rows.map Grid.ofRows
private theorem box28022_11_gram25_run32_eq : (box28022_11_gram25_run0.bind (run row28022Orientation.signs 10 0xa062a2919261a1902160a287a195a6b4a0b460b4)) = box28022_11_gram25_run32 := by decide +kernel

private theorem box28022_11_gram25_run : box28022_11_gram24_left.bind (run row28022Orientation.signs 42 0xa062a2919261a1902160a287a195a6b4a0b460b4a864a9b3ba53b05395b1b6918691b0916091509182615341b4a06184849390839143a06254b18691a29192612160a195a6b460b4a964a9b398b394b3b493ba53) = box28022_11_gram25_run32 :=
  run_from_eq row28022Orientation.signs 32 10 0xa062a2919261a1902160a287a195a6b4a0b460b4a864a9b3ba53b05395b1b6918691b0916091509182615341b4a06184849390839143a06254b18691a29192612160a195a6b460b4a964a9b398b394b3b493ba53 box28022_11_gram25_run0_eq (box28022_11_gram25_run32_eq)

def box28022_11_gram25 : Tree 12 := .close 42 0xa062a2919261a1902160a287a195a6b4a0b460b4a864a9b3ba53b05395b1b6918691b0916091509182615341b4a06184849390839143a06254b18691a29192612160a195a6b460b4a964a9b398b394b3b493ba53
private theorem box28022_11_gram25_checked : box28022_11_gram25.checkToFrom row28022Orientation.signs (fun _ => false) box28022_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box28022_11_gram25_run (by decide +kernel)

private def box28022_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram24_right.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_11_gram26_run0 : Option (Grid 12) := box28022_11_gram26_run0Rows.map Grid.ofRows
private theorem box28022_11_gram26_run0_eq : (box28022_11_gram24_right.bind (run row28022Orientation.signs 1 0xb031)) = box28022_11_gram26_run0 := by decide +kernel

private theorem box28022_11_gram26_run : box28022_11_gram24_right.bind (run row28022Orientation.signs 1 0xb031) = box28022_11_gram26_run0 :=
  box28022_11_gram26_run0_eq

def box28022_11_gram26 : Tree 12 := .close 1 0xb031
private theorem box28022_11_gram26_checked : box28022_11_gram26.checkToFrom row28022Orientation.signs (fun _ => false) box28022_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box28022_11_gram26_run (by decide +kernel)

def box28022_11_gram24 : Tree 12 := .split 24 0xba515341a195a9536184a96494b3a653b05395b165b150b1b69186916391b0916091b45191b563b465a454b1b691b451 3 11 (-82597577785289) box28022_11_gram25 box28022_11_gram26
private theorem box28022_11_gram24_checked : box28022_11_gram24.checkToFrom row28022Orientation.signs (fun _ => false) box28022_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box28022_11_gram24_run box28022_11_gram24_left_eq box28022_11_gram24_right_eq box28022_11_gram25_checked box28022_11_gram26_checked

def box28022_11_gram22 : Tree 12 := .split 10 0x618454b0a640b053a0538691509198b3b493b043 1 11 (97568853272731) box28022_11_gram23 box28022_11_gram24
private theorem box28022_11_gram22_checked : box28022_11_gram22.checkToFrom row28022Orientation.signs (fun _ => false) box28022_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box28022_11_gram22_run box28022_11_gram22_left_eq box28022_11_gram22_right_eq box28022_11_gram23_checked box28022_11_gram24_checked

def box28022_11_gram14 : Tree 12 := .split 7 0x6591b481b451541095b150b1b091 3 11 (-94017899261327) box28022_11_gram15 box28022_11_gram22
private theorem box28022_11_gram14_checked : box28022_11_gram14.checkToFrom row28022Orientation.signs (fun _ => false) box28022_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box28022_11_gram14_run box28022_11_gram14_left_eq box28022_11_gram14_right_eq box28022_11_gram15_checked box28022_11_gram22_checked

private def box28022_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram13_right.bind (run row28022Orientation.signs 32 0xa062a691a291a091a96192612160a19560b4a6946184a964a953a653905395b1b6918691659163915391b09160915091a951b451b19563946184b49384935493904395b186919831943191b5b051))).map Grid.toRows)
private def box28022_11_gram27_run0 : Option (Grid 12) := box28022_11_gram27_run0Rows.map Grid.ofRows
private theorem box28022_11_gram27_run0_eq : (box28022_11_gram13_right.bind (run row28022Orientation.signs 32 0xa062a691a291a091a96192612160a19560b4a6946184a964a953a653905395b1b6918691659163915391b09160915091a951b451b19563946184b49384935493904395b186919831943191b5b051)) = box28022_11_gram27_run0 := by decide +kernel

private def box28022_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram27_run0.bind (run row28022Orientation.signs 7 0xa062a691a291a091a96192612160))).map Grid.toRows)
private def box28022_11_gram27_run32 : Option (Grid 12) := box28022_11_gram27_run32Rows.map Grid.ofRows
private theorem box28022_11_gram27_run32_eq : (box28022_11_gram27_run0.bind (run row28022Orientation.signs 7 0xa062a691a291a091a96192612160)) = box28022_11_gram27_run32 := by decide +kernel

private theorem box28022_11_gram27_run : box28022_11_gram13_right.bind (run row28022Orientation.signs 39 0xa062a691a291a091a96192612160a19560b4a6946184a964a953a653905395b1b6918691659163915391b09160915091a951b451b19563946184b49384935493904395b186919831943191b5b051) = box28022_11_gram27_run32 :=
  run_from_eq row28022Orientation.signs 32 7 0xa062a691a291a091a96192612160a19560b4a6946184a964a953a653905395b1b6918691659163915391b09160915091a951b451b19563946184b49384935493904395b186919831943191b5b051 box28022_11_gram27_run0_eq (box28022_11_gram27_run32_eq)

def box28022_11_gram27 : Tree 12 := .close 39 0xa062a691a291a091a96192612160a19560b4a6946184a964a953a653905395b1b6918691659163915391b09160915091a951b451b19563946184b49384935493904395b186919831943191b5b051
private theorem box28022_11_gram27_checked : box28022_11_gram27.checkToFrom row28022Orientation.signs (fun _ => false) box28022_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box28022_11_gram27_run (by decide +kernel)

def box28022_11_gram13 : Tree 12 := .split 0 0x0 1 11 (110471891378642) box28022_11_gram14 box28022_11_gram27
private theorem box28022_11_gram13_checked : box28022_11_gram13.checkToFrom row28022Orientation.signs (fun _ => false) box28022_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box28022_11_gram13_run box28022_11_gram13_left_eq box28022_11_gram13_right_eq box28022_11_gram14_checked box28022_11_gram27_checked

private def box28022_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram12_right.bind (run row28022Orientation.signs 32 0x80a7a087708480b3b053706260917681504154a07190712074ba71ba70ba97b874b871b8b7a8b195a1b4a0b46184a864a8b395a3b493b083ba53a69186912160a140b398a1b5a0b46184a964a9b398b3b08386916091a640a9b8b398a0b46184a8b398b3b493b083ba5350b18691b39898b3b093b483b083))).map Grid.toRows)
private def box28022_11_gram28_run0 : Option (Grid 12) := box28022_11_gram28_run0Rows.map Grid.ofRows
private theorem box28022_11_gram28_run0_eq : (box28022_11_gram12_right.bind (run row28022Orientation.signs 32 0x80a7a087708480b3b053706260917681504154a07190712074ba71ba70ba97b874b871b8b7a8b195a1b4a0b46184a864a8b395a3b493b083ba53a69186912160a140b398a1b5a0b46184a964a9b398b3b08386916091a640a9b8b398a0b46184a8b398b3b493b083ba5350b18691b39898b3b093b483b083)) = box28022_11_gram28_run0 := by decide +kernel

private def box28022_11_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_11_gram28_run0.bind (run row28022Orientation.signs 28 0x80a7a087708480b3b053706260917681504154a07190712074ba71ba70ba97b874b871b8b7a8b195a1b4a0b46184a864a8b395a3b493b083))).map Grid.toRows)
private def box28022_11_gram28_run32 : Option (Grid 12) := box28022_11_gram28_run32Rows.map Grid.ofRows
private theorem box28022_11_gram28_run32_eq : (box28022_11_gram28_run0.bind (run row28022Orientation.signs 28 0x80a7a087708480b3b053706260917681504154a07190712074ba71ba70ba97b874b871b8b7a8b195a1b4a0b46184a864a8b395a3b493b083)) = box28022_11_gram28_run32 := by decide +kernel

private theorem box28022_11_gram28_run : box28022_11_gram12_right.bind (run row28022Orientation.signs 60 0x80a7a087708480b3b053706260917681504154a07190712074ba71ba70ba97b874b871b8b7a8b195a1b4a0b46184a864a8b395a3b493b083ba53a69186912160a140b398a1b5a0b46184a964a9b398b3b08386916091a640a9b8b398a0b46184a8b398b3b493b083ba5350b18691b39898b3b093b483b083) = box28022_11_gram28_run32 :=
  run_from_eq row28022Orientation.signs 32 28 0x80a7a087708480b3b053706260917681504154a07190712074ba71ba70ba97b874b871b8b7a8b195a1b4a0b46184a864a8b395a3b493b083ba53a69186912160a140b398a1b5a0b46184a964a9b398b3b08386916091a640a9b8b398a0b46184a8b398b3b493b083ba5350b18691b39898b3b093b483b083 box28022_11_gram28_run0_eq (box28022_11_gram28_run32_eq)

def box28022_11_gram28 : Tree 12 := .close 60 0x80a7a087708480b3b053706260917681504154a07190712074ba71ba70ba97b874b871b8b7a8b195a1b4a0b46184a864a8b395a3b493b083ba53a69186912160a140b398a1b5a0b46184a964a9b398b3b08386916091a640a9b8b398a0b46184a8b398b3b493b083ba5350b18691b39898b3b093b483b083
private theorem box28022_11_gram28_checked : box28022_11_gram28.checkToFrom row28022Orientation.signs (fun _ => false) box28022_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box28022_11_gram28_run (by decide +kernel)

def box28022_11_gram12 : Tree 12 := .split 4 0xb19595b1b195b051 3 11 (-71177256309251) box28022_11_gram13 box28022_11_gram28
private theorem box28022_11_gram12_checked : box28022_11_gram12.checkToFrom row28022Orientation.signs (fun _ => false) box28022_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box28022_11_gram12_run box28022_11_gram12_left_eq box28022_11_gram12_right_eq box28022_11_gram13_checked box28022_11_gram28_checked

def box28022_11_gram10 : Tree 12 := .split 0 0x0 1 11 (84665815166821) box28022_11_gram11 box28022_11_gram12
private theorem box28022_11_gram10_checked : box28022_11_gram10.checkToFrom row28022Orientation.signs (fun _ => false) box28022_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box28022_11_gram10_run box28022_11_gram10_left_eq box28022_11_gram10_right_eq box28022_11_gram11_checked box28022_11_gram12_checked

def box28022_11_gram0 : Tree 12 := .split 5 0x6340a953a153a053a043 3 11 (-116858542213403) box28022_11_gram1 box28022_11_gram10
private theorem box28022_11_gram0_checked : box28022_11_gram0.checkToFrom row28022Orientation.signs (fun _ => false) box28022_11_start = true :=
  Tree.checkToFrom_split_eq box28022_11_gram0_run box28022_11_gram0_left_eq box28022_11_gram0_right_eq box28022_11_gram1_checked box28022_11_gram10_checked

def box28022_11 : CoherenceTree 12 := .box box28022_11_gram0

theorem box28022_11_checked : box28022_11.withAngles row28022Pattern row28022Orientation.signs row28022Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28022Pattern) (s := row28022Orientation.signs) (cuts := row28022Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box28022_11_gram0)
    box28022_11_start_eq box28022_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

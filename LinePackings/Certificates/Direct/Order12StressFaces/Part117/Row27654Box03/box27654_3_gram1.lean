module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box03.Bounds

/-! # Gram checks for row 27654 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27654_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram0_left.bind (run row27654Orientation.signs 1 0x8072))).map Grid.toRows)
private def box27654_3_gram1_run0 : Option (Grid 12) := box27654_3_gram1_run0Rows.map Grid.ofRows
private theorem box27654_3_gram1_run0_eq : (box27654_3_gram0_left.bind (run row27654Orientation.signs 1 0x8072)) = box27654_3_gram1_run0 := by decide +kernel

private theorem box27654_3_gram1_run : box27654_3_gram0_left.bind (run row27654Orientation.signs 1 0x8072) = box27654_3_gram1_run0 :=
  box27654_3_gram1_run0_eq

private def box27654_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram1_run0 0 0 1 7 (-101299225974199) false).map Grid.toRows)
private def box27654_3_gram1_left : Option (Grid 12) := box27654_3_gram1_leftRows.map Grid.ofRows
private theorem box27654_3_gram1_left_eq : splitChild? row27654Orientation.signs box27654_3_gram1_run0 0 0 1 7 (-101299225974199) false = box27654_3_gram1_left := by decide +kernel

private def box27654_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram1_run0 0 0 1 7 (-101299225974199) true).map Grid.toRows)
private def box27654_3_gram1_right : Option (Grid 12) := box27654_3_gram1_rightRows.map Grid.ofRows
private theorem box27654_3_gram1_right_eq : splitChild? row27654Orientation.signs box27654_3_gram1_run0 0 0 1 7 (-101299225974199) true = box27654_3_gram1_right := by decide +kernel

private def box27654_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram1_left.bind (run row27654Orientation.signs 2 0xa1759174))).map Grid.toRows)
private def box27654_3_gram2_run0 : Option (Grid 12) := box27654_3_gram2_run0Rows.map Grid.ofRows
private theorem box27654_3_gram2_run0_eq : (box27654_3_gram1_left.bind (run row27654Orientation.signs 2 0xa1759174)) = box27654_3_gram2_run0 := by decide +kernel

private theorem box27654_3_gram2_run : box27654_3_gram1_left.bind (run row27654Orientation.signs 2 0xa1759174) = box27654_3_gram2_run0 :=
  box27654_3_gram2_run0_eq

private def box27654_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram2_run0 0 0 0 7 (64314040393752) false).map Grid.toRows)
private def box27654_3_gram2_left : Option (Grid 12) := box27654_3_gram2_leftRows.map Grid.ofRows
private theorem box27654_3_gram2_left_eq : splitChild? row27654Orientation.signs box27654_3_gram2_run0 0 0 0 7 (64314040393752) false = box27654_3_gram2_left := by decide +kernel

private def box27654_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram2_run0 0 0 0 7 (64314040393752) true).map Grid.toRows)
private def box27654_3_gram2_right : Option (Grid 12) := box27654_3_gram2_rightRows.map Grid.ofRows
private theorem box27654_3_gram2_right_eq : splitChild? row27654Orientation.signs box27654_3_gram2_run0 0 0 0 7 (64314040393752) true = box27654_3_gram2_right := by decide +kernel

private def box27654_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram2_left.bind (run row27654Orientation.signs 17 0x80b4b084b0747082b07280728790849098708720b287849380728790987097408720))).map Grid.toRows)
private def box27654_3_gram3_run0 : Option (Grid 12) := box27654_3_gram3_run0Rows.map Grid.ofRows
private theorem box27654_3_gram3_run0_eq : (box27654_3_gram2_left.bind (run row27654Orientation.signs 17 0x80b4b084b0747082b07280728790849098708720b287849380728790987097408720)) = box27654_3_gram3_run0 := by decide +kernel

private theorem box27654_3_gram3_run : box27654_3_gram2_left.bind (run row27654Orientation.signs 17 0x80b4b084b0747082b07280728790849098708720b287849380728790987097408720) = box27654_3_gram3_run0 :=
  box27654_3_gram3_run0_eq

def box27654_3_gram3 : Tree 12 := .close 17 0x80b4b084b0747082b07280728790849098708720b287849380728790987097408720
private theorem box27654_3_gram3_checked : box27654_3_gram3.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box27654_3_gram3_run (by decide +kernel)

private theorem box27654_3_gram4_run : box27654_3_gram2_right.bind (run row27654Orientation.signs 0 0x0) = box27654_3_gram2_right :=
  run_from_zero row27654Orientation.signs 0 box27654_3_gram2_right

private def box27654_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram2_right 0 0 1 7 (-143534706382978) false).map Grid.toRows)
private def box27654_3_gram4_left : Option (Grid 12) := box27654_3_gram4_leftRows.map Grid.ofRows
private theorem box27654_3_gram4_left_eq : splitChild? row27654Orientation.signs box27654_3_gram2_right 0 0 1 7 (-143534706382978) false = box27654_3_gram4_left := by decide +kernel

private def box27654_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram2_right 0 0 1 7 (-143534706382978) true).map Grid.toRows)
private def box27654_3_gram4_right : Option (Grid 12) := box27654_3_gram4_rightRows.map Grid.ofRows
private theorem box27654_3_gram4_right_eq : splitChild? row27654Orientation.signs box27654_3_gram2_right 0 0 1 7 (-143534706382978) true = box27654_3_gram4_right := by decide +kernel

private def box27654_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram4_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_3_gram5_run0 : Option (Grid 12) := box27654_3_gram5_run0Rows.map Grid.ofRows
private theorem box27654_3_gram5_run0_eq : (box27654_3_gram4_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_3_gram5_run0 := by decide +kernel

private theorem box27654_3_gram5_run : box27654_3_gram4_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_3_gram5_run0 :=
  box27654_3_gram5_run0_eq

def box27654_3_gram5 : Tree 12 := .close 1 0x7210
private theorem box27654_3_gram5_checked : box27654_3_gram5.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box27654_3_gram5_run (by decide +kernel)

private def box27654_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram4_right.bind (run row27654Orientation.signs 3 0x954154719741))).map Grid.toRows)
private def box27654_3_gram6_run0 : Option (Grid 12) := box27654_3_gram6_run0Rows.map Grid.ofRows
private theorem box27654_3_gram6_run0_eq : (box27654_3_gram4_right.bind (run row27654Orientation.signs 3 0x954154719741)) = box27654_3_gram6_run0 := by decide +kernel

private theorem box27654_3_gram6_run : box27654_3_gram4_right.bind (run row27654Orientation.signs 3 0x954154719741) = box27654_3_gram6_run0 :=
  box27654_3_gram6_run0_eq

private def box27654_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram6_run0 0 0 0 7 (87805971455834) false).map Grid.toRows)
private def box27654_3_gram6_left : Option (Grid 12) := box27654_3_gram6_leftRows.map Grid.ofRows
private theorem box27654_3_gram6_left_eq : splitChild? row27654Orientation.signs box27654_3_gram6_run0 0 0 0 7 (87805971455834) false = box27654_3_gram6_left := by decide +kernel

private def box27654_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram6_run0 0 0 0 7 (87805971455834) true).map Grid.toRows)
private def box27654_3_gram6_right : Option (Grid 12) := box27654_3_gram6_rightRows.map Grid.ofRows
private theorem box27654_3_gram6_right_eq : splitChild? row27654Orientation.signs box27654_3_gram6_run0 0 0 0 7 (87805971455834) true = box27654_3_gram6_right := by decide +kernel

private def box27654_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram6_left.bind (run row27654Orientation.signs 32 0x8490987073b885b721b7b287b1758072b35287215021879098703270b54073b821b7b287b175b0728072b352b07187215021879098703270b54073b821b7b287b175b0728072b352b071872150218790b54021b7b287b175b0728072b0718721502187909870b54021b7b287b175b0728072b07150218790b540872021b7b287b175b072807287909870b5408720b287b072807287903280b2878072879098708493807287908072879098704350a097a175807287215021a790217097407310))).map Grid.toRows)
private def box27654_3_gram7_run0 : Option (Grid 12) := box27654_3_gram7_run0Rows.map Grid.ofRows
private theorem box27654_3_gram7_run0_eq : (box27654_3_gram6_left.bind (run row27654Orientation.signs 32 0x8490987073b885b721b7b287b1758072b35287215021879098703270b54073b821b7b287b175b0728072b352b07187215021879098703270b54073b821b7b287b175b0728072b352b071872150218790b54021b7b287b175b0728072b0718721502187909870b54021b7b287b175b0728072b07150218790b540872021b7b287b175b072807287909870b5408720b287b072807287903280b2878072879098708493807287908072879098704350a097a175807287215021a790217097407310)) = box27654_3_gram7_run0 := by decide +kernel

private def box27654_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram7_run0.bind (run row27654Orientation.signs 32 0x8490987073b885b721b7b287b1758072b35287215021879098703270b54073b821b7b287b175b0728072b352b07187215021879098703270b54073b821b7b287b175b0728072b352b071872150218790b54021b7b287b175b0728072b0718721502187909870b54021b7b287b175b0728072b07150218790b540872021b7b287))).map Grid.toRows)
private def box27654_3_gram7_run32 : Option (Grid 12) := box27654_3_gram7_run32Rows.map Grid.ofRows
private theorem box27654_3_gram7_run32_eq : (box27654_3_gram7_run0.bind (run row27654Orientation.signs 32 0x8490987073b885b721b7b287b1758072b35287215021879098703270b54073b821b7b287b175b0728072b352b07187215021879098703270b54073b821b7b287b175b0728072b352b071872150218790b54021b7b287b175b0728072b0718721502187909870b54021b7b287b175b0728072b07150218790b540872021b7b287)) = box27654_3_gram7_run32 := by decide +kernel

private def box27654_3_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram7_run32.bind (run row27654Orientation.signs 32 0x8490987073b885b721b7b287b1758072b35287215021879098703270b54073b821b7b287b175b0728072b352b07187215021879098703270b54073b821b7b287))).map Grid.toRows)
private def box27654_3_gram7_run64 : Option (Grid 12) := box27654_3_gram7_run64Rows.map Grid.ofRows
private theorem box27654_3_gram7_run64_eq : (box27654_3_gram7_run32.bind (run row27654Orientation.signs 32 0x8490987073b885b721b7b287b1758072b35287215021879098703270b54073b821b7b287b175b0728072b352b07187215021879098703270b54073b821b7b287)) = box27654_3_gram7_run64 := by decide +kernel

private theorem box27654_3_gram7_run : box27654_3_gram6_left.bind (run row27654Orientation.signs 96 0x8490987073b885b721b7b287b1758072b35287215021879098703270b54073b821b7b287b175b0728072b352b07187215021879098703270b54073b821b7b287b175b0728072b352b071872150218790b54021b7b287b175b0728072b0718721502187909870b54021b7b287b175b0728072b07150218790b540872021b7b287b175b072807287909870b5408720b287b072807287903280b2878072879098708493807287908072879098704350a097a175807287215021a790217097407310) = box27654_3_gram7_run64 :=
  run_from_eq row27654Orientation.signs 32 64 0x8490987073b885b721b7b287b1758072b35287215021879098703270b54073b821b7b287b175b0728072b352b07187215021879098703270b54073b821b7b287b175b0728072b352b071872150218790b54021b7b287b175b0728072b0718721502187909870b54021b7b287b175b0728072b07150218790b540872021b7b287b175b072807287909870b5408720b287b072807287903280b2878072879098708493807287908072879098704350a097a175807287215021a790217097407310 box27654_3_gram7_run0_eq (run_from_eq row27654Orientation.signs 32 32 0x8490987073b885b721b7b287b1758072b35287215021879098703270b54073b821b7b287b175b0728072b352b07187215021879098703270b54073b821b7b287b175b0728072b352b071872150218790b54021b7b287b175b0728072b0718721502187909870b54021b7b287b175b0728072b07150218790b540872021b7b287 box27654_3_gram7_run32_eq (box27654_3_gram7_run64_eq))

private def box27654_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram7_run64 0 0 1 7 (-122416966178589) false).map Grid.toRows)
private def box27654_3_gram7_left : Option (Grid 12) := box27654_3_gram7_leftRows.map Grid.ofRows
private theorem box27654_3_gram7_left_eq : splitChild? row27654Orientation.signs box27654_3_gram7_run64 0 0 1 7 (-122416966178589) false = box27654_3_gram7_left := by decide +kernel

private def box27654_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram7_run64 0 0 1 7 (-122416966178589) true).map Grid.toRows)
private def box27654_3_gram7_right : Option (Grid 12) := box27654_3_gram7_rightRows.map Grid.ofRows
private theorem box27654_3_gram7_right_eq : splitChild? row27654Orientation.signs box27654_3_gram7_run64 0 0 1 7 (-122416966178589) true = box27654_3_gram7_right := by decide +kernel

private def box27654_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram7_left.bind (run row27654Orientation.signs 13 0x80b7b084b0548493987380725471507187218790437021707310))).map Grid.toRows)
private def box27654_3_gram8_run0 : Option (Grid 12) := box27654_3_gram8_run0Rows.map Grid.ofRows
private theorem box27654_3_gram8_run0_eq : (box27654_3_gram7_left.bind (run row27654Orientation.signs 13 0x80b7b084b0548493987380725471507187218790437021707310)) = box27654_3_gram8_run0 := by decide +kernel

private theorem box27654_3_gram8_run : box27654_3_gram7_left.bind (run row27654Orientation.signs 13 0x80b7b084b0548493987380725471507187218790437021707310) = box27654_3_gram8_run0 :=
  box27654_3_gram8_run0_eq

def box27654_3_gram8 : Tree 12 := .close 13 0x80b7b084b0548493987380725471507187218790437021707310
private theorem box27654_3_gram8_checked : box27654_3_gram8.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box27654_3_gram8_run (by decide +kernel)

private def box27654_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram7_right.bind (run row27654Orientation.signs 32 0x90a5a095a0b4a094b084508480728452b071a45142518741954150218490918098708450954085b721b742858475b1758175807285715471872150218790b5408540))).map Grid.toRows)
private def box27654_3_gram9_run0 : Option (Grid 12) := box27654_3_gram9_run0Rows.map Grid.ofRows
private theorem box27654_3_gram9_run0_eq : (box27654_3_gram7_right.bind (run row27654Orientation.signs 32 0x90a5a095a0b4a094b084508480728452b071a45142518741954150218490918098708450954085b721b742858475b1758175807285715471872150218790b5408540)) = box27654_3_gram9_run0 := by decide +kernel

private def box27654_3_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram9_run0.bind (run row27654Orientation.signs 1 0x90a5))).map Grid.toRows)
private def box27654_3_gram9_run32 : Option (Grid 12) := box27654_3_gram9_run32Rows.map Grid.ofRows
private theorem box27654_3_gram9_run32_eq : (box27654_3_gram9_run0.bind (run row27654Orientation.signs 1 0x90a5)) = box27654_3_gram9_run32 := by decide +kernel

private theorem box27654_3_gram9_run : box27654_3_gram7_right.bind (run row27654Orientation.signs 33 0x90a5a095a0b4a094b084508480728452b071a45142518741954150218490918098708450954085b721b742858475b1758175807285715471872150218790b5408540) = box27654_3_gram9_run32 :=
  run_from_eq row27654Orientation.signs 32 1 0x90a5a095a0b4a094b084508480728452b071a45142518741954150218490918098708450954085b721b742858475b1758175807285715471872150218790b5408540 box27654_3_gram9_run0_eq (box27654_3_gram9_run32_eq)

def box27654_3_gram9 : Tree 12 := .close 33 0x90a5a095a0b4a094b084508480728452b071a45142518741954150218490918098708450954085b721b742858475b1758175807285715471872150218790b5408540
private theorem box27654_3_gram9_checked : box27654_3_gram9.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box27654_3_gram9_run (by decide +kernel)

def box27654_3_gram7 : Tree 12 := .split 96 0x8490987073b885b721b7b287b1758072b35287215021879098703270b54073b821b7b287b175b0728072b352b07187215021879098703270b54073b821b7b287b175b0728072b352b071872150218790b54021b7b287b175b0728072b0718721502187909870b54021b7b287b175b0728072b07150218790b540872021b7b287b175b072807287909870b5408720b287b072807287903280b2878072879098708493807287908072879098704350a097a175807287215021a790217097407310 1 7 (-122416966178589) box27654_3_gram8 box27654_3_gram9
private theorem box27654_3_gram7_checked : box27654_3_gram7.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box27654_3_gram7_run box27654_3_gram7_left_eq box27654_3_gram7_right_eq box27654_3_gram8_checked box27654_3_gram9_checked

private theorem box27654_3_gram10_run : box27654_3_gram6_right.bind (run row27654Orientation.signs 0 0x0) = box27654_3_gram6_right :=
  run_from_zero row27654Orientation.signs 0 box27654_3_gram6_right

private def box27654_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram6_right 0 0 1 7 (-122416966178589) false).map Grid.toRows)
private def box27654_3_gram10_left : Option (Grid 12) := box27654_3_gram10_leftRows.map Grid.ofRows
private theorem box27654_3_gram10_left_eq : splitChild? row27654Orientation.signs box27654_3_gram6_right 0 0 1 7 (-122416966178589) false = box27654_3_gram10_left := by decide +kernel

private def box27654_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram6_right 0 0 1 7 (-122416966178589) true).map Grid.toRows)
private def box27654_3_gram10_right : Option (Grid 12) := box27654_3_gram10_rightRows.map Grid.ofRows
private theorem box27654_3_gram10_right_eq : splitChild? row27654Orientation.signs box27654_3_gram6_right 0 0 1 7 (-122416966178589) true = box27654_3_gram10_right := by decide +kernel

private def box27654_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram10_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_3_gram11_run0 : Option (Grid 12) := box27654_3_gram11_run0Rows.map Grid.ofRows
private theorem box27654_3_gram11_run0_eq : (box27654_3_gram10_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_3_gram11_run0 := by decide +kernel

private theorem box27654_3_gram11_run : box27654_3_gram10_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_3_gram11_run0 :=
  box27654_3_gram11_run0_eq

def box27654_3_gram11 : Tree 12 := .close 1 0x7210
private theorem box27654_3_gram11_checked : box27654_3_gram11.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box27654_3_gram11_run (by decide +kernel)

private def box27654_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram10_right.bind (run row27654Orientation.signs 11 0x43509753a052a4517341534150414350954054715071))).map Grid.toRows)
private def box27654_3_gram12_run0 : Option (Grid 12) := box27654_3_gram12_run0Rows.map Grid.ofRows
private theorem box27654_3_gram12_run0_eq : (box27654_3_gram10_right.bind (run row27654Orientation.signs 11 0x43509753a052a4517341534150414350954054715071)) = box27654_3_gram12_run0 := by decide +kernel

private theorem box27654_3_gram12_run : box27654_3_gram10_right.bind (run row27654Orientation.signs 11 0x43509753a052a4517341534150414350954054715071) = box27654_3_gram12_run0 :=
  box27654_3_gram12_run0_eq

private def box27654_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram12_run0 0 0 0 7 (99551936986875) false).map Grid.toRows)
private def box27654_3_gram12_left : Option (Grid 12) := box27654_3_gram12_leftRows.map Grid.ofRows
private theorem box27654_3_gram12_left_eq : splitChild? row27654Orientation.signs box27654_3_gram12_run0 0 0 0 7 (99551936986875) false = box27654_3_gram12_left := by decide +kernel

private def box27654_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram12_run0 0 0 0 7 (99551936986875) true).map Grid.toRows)
private def box27654_3_gram12_right : Option (Grid 12) := box27654_3_gram12_rightRows.map Grid.ofRows
private theorem box27654_3_gram12_right_eq : splitChild? row27654Orientation.signs box27654_3_gram12_run0 0 0 0 7 (99551936986875) true = box27654_3_gram12_right := by decide +kernel

private def box27654_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram12_left.bind (run row27654Orientation.signs 32 0x85baa8b2b532b281b175b352b532b281b175b352b532b281b170b175b072b352b532b2819870b170a097b287b175b974b352b532872192703270217097407310))).map Grid.toRows)
private def box27654_3_gram13_run0 : Option (Grid 12) := box27654_3_gram13_run0Rows.map Grid.ofRows
private theorem box27654_3_gram13_run0_eq : (box27654_3_gram12_left.bind (run row27654Orientation.signs 32 0x85baa8b2b532b281b175b352b532b281b175b352b532b281b170b175b072b352b532b2819870b170a097b287b175b974b352b532872192703270217097407310)) = box27654_3_gram13_run0 := by decide +kernel

private theorem box27654_3_gram13_run : box27654_3_gram12_left.bind (run row27654Orientation.signs 32 0x85baa8b2b532b281b175b352b532b281b175b352b532b281b170b175b072b352b532b2819870b170a097b287b175b974b352b532872192703270217097407310) = box27654_3_gram13_run0 :=
  box27654_3_gram13_run0_eq

private def box27654_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram13_run0 0 0 1 7 (-111858096076394) false).map Grid.toRows)
private def box27654_3_gram13_left : Option (Grid 12) := box27654_3_gram13_leftRows.map Grid.ofRows
private theorem box27654_3_gram13_left_eq : splitChild? row27654Orientation.signs box27654_3_gram13_run0 0 0 1 7 (-111858096076394) false = box27654_3_gram13_left := by decide +kernel

private def box27654_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram13_run0 0 0 1 7 (-111858096076394) true).map Grid.toRows)
private def box27654_3_gram13_right : Option (Grid 12) := box27654_3_gram13_rightRows.map Grid.ofRows
private theorem box27654_3_gram13_right_eq : splitChild? row27654Orientation.signs box27654_3_gram13_run0 0 0 1 7 (-111858096076394) true = box27654_3_gram13_right := by decide +kernel

private def box27654_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram13_left.bind (run row27654Orientation.signs 22 0x85418450853050a985b780b7a095a0b487938493b532b281987154714371b071507173418721327021707310))).map Grid.toRows)
private def box27654_3_gram14_run0 : Option (Grid 12) := box27654_3_gram14_run0Rows.map Grid.ofRows
private theorem box27654_3_gram14_run0_eq : (box27654_3_gram13_left.bind (run row27654Orientation.signs 22 0x85418450853050a985b780b7a095a0b487938493b532b281987154714371b071507173418721327021707310)) = box27654_3_gram14_run0 := by decide +kernel

private theorem box27654_3_gram14_run : box27654_3_gram13_left.bind (run row27654Orientation.signs 22 0x85418450853050a985b780b7a095a0b487938493b532b281987154714371b071507173418721327021707310) = box27654_3_gram14_run0 :=
  box27654_3_gram14_run0_eq

def box27654_3_gram14 : Tree 12 := .close 22 0x85418450853050a985b780b7a095a0b487938493b532b281987154714371b071507173418721327021707310
private theorem box27654_3_gram14_checked : box27654_3_gram14.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box27654_3_gram14_run (by decide +kernel)

private def box27654_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram13_right.bind (run row27654Orientation.signs 21 0x50a9a095a0b4b094b9839852b352b5328532b281a4515341504132704350954021b7b175547150717341))).map Grid.toRows)
private def box27654_3_gram15_run0 : Option (Grid 12) := box27654_3_gram15_run0Rows.map Grid.ofRows
private theorem box27654_3_gram15_run0_eq : (box27654_3_gram13_right.bind (run row27654Orientation.signs 21 0x50a9a095a0b4b094b9839852b352b5328532b281a4515341504132704350954021b7b175547150717341)) = box27654_3_gram15_run0 := by decide +kernel

private theorem box27654_3_gram15_run : box27654_3_gram13_right.bind (run row27654Orientation.signs 21 0x50a9a095a0b4b094b9839852b352b5328532b281a4515341504132704350954021b7b175547150717341) = box27654_3_gram15_run0 :=
  box27654_3_gram15_run0_eq

def box27654_3_gram15 : Tree 12 := .close 21 0x50a9a095a0b4b094b9839852b352b5328532b281a4515341504132704350954021b7b175547150717341
private theorem box27654_3_gram15_checked : box27654_3_gram15.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box27654_3_gram15_run (by decide +kernel)

def box27654_3_gram13 : Tree 12 := .split 32 0x85baa8b2b532b281b175b352b532b281b175b352b532b281b170b175b072b352b532b2819870b170a097b287b175b974b352b532872192703270217097407310 1 7 (-111858096076394) box27654_3_gram14 box27654_3_gram15
private theorem box27654_3_gram13_checked : box27654_3_gram13.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box27654_3_gram13_run box27654_3_gram13_left_eq box27654_3_gram13_right_eq box27654_3_gram14_checked box27654_3_gram15_checked

private def box27654_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram12_right.bind (run row27654Orientation.signs 32 0xa950954050a9a0b4b094b983b972b072985285bab3759253a8b2b532b28173415341b321987043509540a097b287b175b5325071872192703270b170217097407310))).map Grid.toRows)
private def box27654_3_gram16_run0 : Option (Grid 12) := box27654_3_gram16_run0Rows.map Grid.ofRows
private theorem box27654_3_gram16_run0_eq : (box27654_3_gram12_right.bind (run row27654Orientation.signs 32 0xa950954050a9a0b4b094b983b972b072985285bab3759253a8b2b532b28173415341b321987043509540a097b287b175b5325071872192703270b170217097407310)) = box27654_3_gram16_run0 := by decide +kernel

private def box27654_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram16_run0.bind (run row27654Orientation.signs 1 0xa950))).map Grid.toRows)
private def box27654_3_gram16_run32 : Option (Grid 12) := box27654_3_gram16_run32Rows.map Grid.ofRows
private theorem box27654_3_gram16_run32_eq : (box27654_3_gram16_run0.bind (run row27654Orientation.signs 1 0xa950)) = box27654_3_gram16_run32 := by decide +kernel

private theorem box27654_3_gram16_run : box27654_3_gram12_right.bind (run row27654Orientation.signs 33 0xa950954050a9a0b4b094b983b972b072985285bab3759253a8b2b532b28173415341b321987043509540a097b287b175b5325071872192703270b170217097407310) = box27654_3_gram16_run32 :=
  run_from_eq row27654Orientation.signs 32 1 0xa950954050a9a0b4b094b983b972b072985285bab3759253a8b2b532b28173415341b321987043509540a097b287b175b5325071872192703270b170217097407310 box27654_3_gram16_run0_eq (box27654_3_gram16_run32_eq)

def box27654_3_gram16 : Tree 12 := .close 33 0xa950954050a9a0b4b094b983b972b072985285bab3759253a8b2b532b28173415341b321987043509540a097b287b175b5325071872192703270b170217097407310
private theorem box27654_3_gram16_checked : box27654_3_gram16.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box27654_3_gram16_run (by decide +kernel)

def box27654_3_gram12 : Tree 12 := .split 11 0x43509753a052a4517341534150414350954054715071 0 7 (99551936986875) box27654_3_gram13 box27654_3_gram16
private theorem box27654_3_gram12_checked : box27654_3_gram12.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box27654_3_gram12_run box27654_3_gram12_left_eq box27654_3_gram12_right_eq box27654_3_gram13_checked box27654_3_gram16_checked

def box27654_3_gram10 : Tree 12 := .split 0 0x0 1 7 (-122416966178589) box27654_3_gram11 box27654_3_gram12
private theorem box27654_3_gram10_checked : box27654_3_gram10.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box27654_3_gram10_run box27654_3_gram10_left_eq box27654_3_gram10_right_eq box27654_3_gram11_checked box27654_3_gram12_checked

def box27654_3_gram6 : Tree 12 := .split 3 0x954154719741 0 7 (87805971455834) box27654_3_gram7 box27654_3_gram10
private theorem box27654_3_gram6_checked : box27654_3_gram6.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box27654_3_gram6_run box27654_3_gram6_left_eq box27654_3_gram6_right_eq box27654_3_gram7_checked box27654_3_gram10_checked

def box27654_3_gram4 : Tree 12 := .split 0 0x0 1 7 (-143534706382978) box27654_3_gram5 box27654_3_gram6
private theorem box27654_3_gram4_checked : box27654_3_gram4.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box27654_3_gram4_run box27654_3_gram4_left_eq box27654_3_gram4_right_eq box27654_3_gram5_checked box27654_3_gram6_checked

def box27654_3_gram2 : Tree 12 := .split 2 0xa1759174 0 7 (64314040393752) box27654_3_gram3 box27654_3_gram4
private theorem box27654_3_gram2_checked : box27654_3_gram2.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box27654_3_gram2_run box27654_3_gram2_left_eq box27654_3_gram2_right_eq box27654_3_gram3_checked box27654_3_gram4_checked

private def box27654_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram1_right.bind (run row27654Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box27654_3_gram17_run0 : Option (Grid 12) := box27654_3_gram17_run0Rows.map Grid.ofRows
private theorem box27654_3_gram17_run0_eq : (box27654_3_gram1_right.bind (run row27654Orientation.signs 2 0x95415471)) = box27654_3_gram17_run0 := by decide +kernel

private theorem box27654_3_gram17_run : box27654_3_gram1_right.bind (run row27654Orientation.signs 2 0x95415471) = box27654_3_gram17_run0 :=
  box27654_3_gram17_run0_eq

private def box27654_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram17_run0 0 0 0 7 (64314040393752) false).map Grid.toRows)
private def box27654_3_gram17_left : Option (Grid 12) := box27654_3_gram17_leftRows.map Grid.ofRows
private theorem box27654_3_gram17_left_eq : splitChild? row27654Orientation.signs box27654_3_gram17_run0 0 0 0 7 (64314040393752) false = box27654_3_gram17_left := by decide +kernel

private def box27654_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram17_run0 0 0 0 7 (64314040393752) true).map Grid.toRows)
private def box27654_3_gram17_right : Option (Grid 12) := box27654_3_gram17_rightRows.map Grid.ofRows
private theorem box27654_3_gram17_right_eq : splitChild? row27654Orientation.signs box27654_3_gram17_run0 0 0 0 7 (64314040393752) true = box27654_3_gram17_right := by decide +kernel

private def box27654_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram17_left.bind (run row27654Orientation.signs 17 0xb084b08240818071849071809870847087208710b072807287908490987097408720))).map Grid.toRows)
private def box27654_3_gram18_run0 : Option (Grid 12) := box27654_3_gram18_run0Rows.map Grid.ofRows
private theorem box27654_3_gram18_run0_eq : (box27654_3_gram17_left.bind (run row27654Orientation.signs 17 0xb084b08240818071849071809870847087208710b072807287908490987097408720)) = box27654_3_gram18_run0 := by decide +kernel

private theorem box27654_3_gram18_run : box27654_3_gram17_left.bind (run row27654Orientation.signs 17 0xb084b08240818071849071809870847087208710b072807287908490987097408720) = box27654_3_gram18_run0 :=
  box27654_3_gram18_run0_eq

def box27654_3_gram18 : Tree 12 := .close 17 0xb084b08240818071849071809870847087208710b072807287908490987097408720
private theorem box27654_3_gram18_checked : box27654_3_gram18.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box27654_3_gram18_run (by decide +kernel)

private theorem box27654_3_gram19_run : box27654_3_gram17_right.bind (run row27654Orientation.signs 0 0x0) = box27654_3_gram17_right :=
  run_from_zero row27654Orientation.signs 0 box27654_3_gram17_right

private def box27654_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram17_right 0 0 1 7 (-59063745565421) false).map Grid.toRows)
private def box27654_3_gram19_left : Option (Grid 12) := box27654_3_gram19_leftRows.map Grid.ofRows
private theorem box27654_3_gram19_left_eq : splitChild? row27654Orientation.signs box27654_3_gram17_right 0 0 1 7 (-59063745565421) false = box27654_3_gram19_left := by decide +kernel

private def box27654_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram17_right 0 0 1 7 (-59063745565421) true).map Grid.toRows)
private def box27654_3_gram19_right : Option (Grid 12) := box27654_3_gram19_rightRows.map Grid.ofRows
private theorem box27654_3_gram19_right_eq : splitChild? row27654Orientation.signs box27654_3_gram17_right 0 0 1 7 (-59063745565421) true = box27654_3_gram19_right := by decide +kernel

private theorem box27654_3_gram20_run : box27654_3_gram19_left.bind (run row27654Orientation.signs 0 0x0) = box27654_3_gram19_left :=
  run_from_zero row27654Orientation.signs 0 box27654_3_gram19_left

private def box27654_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram19_left 0 0 0 7 (87805971455834) false).map Grid.toRows)
private def box27654_3_gram20_left : Option (Grid 12) := box27654_3_gram20_leftRows.map Grid.ofRows
private theorem box27654_3_gram20_left_eq : splitChild? row27654Orientation.signs box27654_3_gram19_left 0 0 0 7 (87805971455834) false = box27654_3_gram20_left := by decide +kernel

private def box27654_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram19_left 0 0 0 7 (87805971455834) true).map Grid.toRows)
private def box27654_3_gram20_right : Option (Grid 12) := box27654_3_gram20_rightRows.map Grid.ofRows
private theorem box27654_3_gram20_right_eq : splitChild? row27654Orientation.signs box27654_3_gram19_left 0 0 0 7 (87805971455834) true = box27654_3_gram20_right := by decide +kernel

private def box27654_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram20_left.bind (run row27654Orientation.signs 1 0x8072))).map Grid.toRows)
private def box27654_3_gram21_run0 : Option (Grid 12) := box27654_3_gram21_run0Rows.map Grid.ofRows
private theorem box27654_3_gram21_run0_eq : (box27654_3_gram20_left.bind (run row27654Orientation.signs 1 0x8072)) = box27654_3_gram21_run0 := by decide +kernel

private theorem box27654_3_gram21_run : box27654_3_gram20_left.bind (run row27654Orientation.signs 1 0x8072) = box27654_3_gram21_run0 :=
  box27654_3_gram21_run0_eq

private def box27654_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram21_run0 0 0 1 7 (-80181485769810) false).map Grid.toRows)
private def box27654_3_gram21_left : Option (Grid 12) := box27654_3_gram21_leftRows.map Grid.ofRows
private theorem box27654_3_gram21_left_eq : splitChild? row27654Orientation.signs box27654_3_gram21_run0 0 0 1 7 (-80181485769810) false = box27654_3_gram21_left := by decide +kernel

private def box27654_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram21_run0 0 0 1 7 (-80181485769810) true).map Grid.toRows)
private def box27654_3_gram21_right : Option (Grid 12) := box27654_3_gram21_rightRows.map Grid.ofRows
private theorem box27654_3_gram21_right_eq : splitChild? row27654Orientation.signs box27654_3_gram21_run0 0 0 1 7 (-80181485769810) true = box27654_3_gram21_right := by decide +kernel

private def box27654_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram21_left.bind (run row27654Orientation.signs 32 0x90a5a095a0b4b084b0728072b28184715021879084908470b1702170954021308720b0a9a095b175b983b572807250218790849021809870327021508720731073b8b287a4758072b3528790328098708720a097b287a79680729541a790879091709740507454714071))).map Grid.toRows)
private def box27654_3_gram22_run0 : Option (Grid 12) := box27654_3_gram22_run0Rows.map Grid.ofRows
private theorem box27654_3_gram22_run0_eq : (box27654_3_gram21_left.bind (run row27654Orientation.signs 32 0x90a5a095a0b4b084b0728072b28184715021879084908470b1702170954021308720b0a9a095b175b983b572807250218790849021809870327021508720731073b8b287a4758072b3528790328098708720a097b287a79680729541a790879091709740507454714071)) = box27654_3_gram22_run0 := by decide +kernel

private def box27654_3_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram22_run0.bind (run row27654Orientation.signs 21 0x90a5a095a0b4b084b0728072b28184715021879084908470b1702170954021308720b0a9a095b175b983))).map Grid.toRows)
private def box27654_3_gram22_run32 : Option (Grid 12) := box27654_3_gram22_run32Rows.map Grid.ofRows
private theorem box27654_3_gram22_run32_eq : (box27654_3_gram22_run0.bind (run row27654Orientation.signs 21 0x90a5a095a0b4b084b0728072b28184715021879084908470b1702170954021308720b0a9a095b175b983)) = box27654_3_gram22_run32 := by decide +kernel

private theorem box27654_3_gram22_run : box27654_3_gram21_left.bind (run row27654Orientation.signs 53 0x90a5a095a0b4b084b0728072b28184715021879084908470b1702170954021308720b0a9a095b175b983b572807250218790849021809870327021508720731073b8b287a4758072b3528790328098708720a097b287a79680729541a790879091709740507454714071) = box27654_3_gram22_run32 :=
  run_from_eq row27654Orientation.signs 32 21 0x90a5a095a0b4b084b0728072b28184715021879084908470b1702170954021308720b0a9a095b175b983b572807250218790849021809870327021508720731073b8b287a4758072b3528790328098708720a097b287a79680729541a790879091709740507454714071 box27654_3_gram22_run0_eq (box27654_3_gram22_run32_eq)

def box27654_3_gram22 : Tree 12 := .close 53 0x90a5a095a0b4b084b0728072b28184715021879084908470b1702170954021308720b0a9a095b175b983b572807250218790849021809870327021508720731073b8b287a4758072b3528790328098708720a097b287a79680729541a790879091709740507454714071
private theorem box27654_3_gram22_checked : box27654_3_gram22.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box27654_3_gram22_run (by decide +kernel)

private def box27654_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram21_right.bind (run row27654Orientation.signs 26 0xb094b983b372b2814051502132809870b170b94021308720b0738073b97250719270327097407310b174b0745074547140717351))).map Grid.toRows)
private def box27654_3_gram23_run0 : Option (Grid 12) := box27654_3_gram23_run0Rows.map Grid.ofRows
private theorem box27654_3_gram23_run0_eq : (box27654_3_gram21_right.bind (run row27654Orientation.signs 26 0xb094b983b372b2814051502132809870b170b94021308720b0738073b97250719270327097407310b174b0745074547140717351)) = box27654_3_gram23_run0 := by decide +kernel

private theorem box27654_3_gram23_run : box27654_3_gram21_right.bind (run row27654Orientation.signs 26 0xb094b983b372b2814051502132809870b170b94021308720b0738073b97250719270327097407310b174b0745074547140717351) = box27654_3_gram23_run0 :=
  box27654_3_gram23_run0_eq

def box27654_3_gram23 : Tree 12 := .close 26 0xb094b983b372b2814051502132809870b170b94021308720b0738073b97250719270327097407310b174b0745074547140717351
private theorem box27654_3_gram23_checked : box27654_3_gram23.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box27654_3_gram23_run (by decide +kernel)

def box27654_3_gram21 : Tree 12 := .split 1 0x8072 1 7 (-80181485769810) box27654_3_gram22 box27654_3_gram23
private theorem box27654_3_gram21_checked : box27654_3_gram21.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram20_left = true :=
  Tree.checkToFrom_split_eq box27654_3_gram21_run box27654_3_gram21_left_eq box27654_3_gram21_right_eq box27654_3_gram22_checked box27654_3_gram23_checked

private theorem box27654_3_gram24_run : box27654_3_gram20_right.bind (run row27654Orientation.signs 0 0x0) = box27654_3_gram20_right :=
  run_from_zero row27654Orientation.signs 0 box27654_3_gram20_right

private def box27654_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram20_right 0 0 1 7 (-80181485769810) false).map Grid.toRows)
private def box27654_3_gram24_left : Option (Grid 12) := box27654_3_gram24_leftRows.map Grid.ofRows
private theorem box27654_3_gram24_left_eq : splitChild? row27654Orientation.signs box27654_3_gram20_right 0 0 1 7 (-80181485769810) false = box27654_3_gram24_left := by decide +kernel

private def box27654_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram20_right 0 0 1 7 (-80181485769810) true).map Grid.toRows)
private def box27654_3_gram24_right : Option (Grid 12) := box27654_3_gram24_rightRows.map Grid.ofRows
private theorem box27654_3_gram24_right_eq : splitChild? row27654Orientation.signs box27654_3_gram20_right 0 0 1 7 (-80181485769810) true = box27654_3_gram24_right := by decide +kernel

private def box27654_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram24_left.bind (run row27654Orientation.signs 2 0x54715071))).map Grid.toRows)
private def box27654_3_gram25_run0 : Option (Grid 12) := box27654_3_gram25_run0Rows.map Grid.ofRows
private theorem box27654_3_gram25_run0_eq : (box27654_3_gram24_left.bind (run row27654Orientation.signs 2 0x54715071)) = box27654_3_gram25_run0 := by decide +kernel

private theorem box27654_3_gram25_run : box27654_3_gram24_left.bind (run row27654Orientation.signs 2 0x54715071) = box27654_3_gram25_run0 :=
  box27654_3_gram25_run0_eq

private def box27654_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram25_run0 0 0 0 7 (99551936986875) false).map Grid.toRows)
private def box27654_3_gram25_left : Option (Grid 12) := box27654_3_gram25_leftRows.map Grid.ofRows
private theorem box27654_3_gram25_left_eq : splitChild? row27654Orientation.signs box27654_3_gram25_run0 0 0 0 7 (99551936986875) false = box27654_3_gram25_left := by decide +kernel

private def box27654_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram25_run0 0 0 0 7 (99551936986875) true).map Grid.toRows)
private def box27654_3_gram25_right : Option (Grid 12) := box27654_3_gram25_rightRows.map Grid.ofRows
private theorem box27654_3_gram25_right_eq : splitChild? row27654Orientation.signs box27654_3_gram25_run0 0 0 0 7 (99551936986875) true = box27654_3_gram25_right := by decide +kernel

private def box27654_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram25_left.bind (run row27654Orientation.signs 32 0xb6a9b986807298528790b940b6a985b7b986b576b07280728790b6a9b287807287909870b940b072807287909870a097b287b9749174807287909870927097409741435095409140b07450748072407187212170))).map Grid.toRows)
private def box27654_3_gram26_run0 : Option (Grid 12) := box27654_3_gram26_run0Rows.map Grid.ofRows
private theorem box27654_3_gram26_run0_eq : (box27654_3_gram25_left.bind (run row27654Orientation.signs 32 0xb6a9b986807298528790b940b6a985b7b986b576b07280728790b6a9b287807287909870b940b072807287909870a097b287b9749174807287909870927097409741435095409140b07450748072407187212170)) = box27654_3_gram26_run0 := by decide +kernel

private def box27654_3_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram26_run0.bind (run row27654Orientation.signs 10 0xb6a9b986807298528790b940b6a985b7b986b576))).map Grid.toRows)
private def box27654_3_gram26_run32 : Option (Grid 12) := box27654_3_gram26_run32Rows.map Grid.ofRows
private theorem box27654_3_gram26_run32_eq : (box27654_3_gram26_run0.bind (run row27654Orientation.signs 10 0xb6a9b986807298528790b940b6a985b7b986b576)) = box27654_3_gram26_run32 := by decide +kernel

private theorem box27654_3_gram26_run : box27654_3_gram25_left.bind (run row27654Orientation.signs 42 0xb6a9b986807298528790b940b6a985b7b986b576b07280728790b6a9b287807287909870b940b072807287909870a097b287b9749174807287909870927097409741435095409140b07450748072407187212170) = box27654_3_gram26_run32 :=
  run_from_eq row27654Orientation.signs 32 10 0xb6a9b986807298528790b940b6a985b7b986b576b07280728790b6a9b287807287909870b940b072807287909870a097b287b9749174807287909870927097409741435095409140b07450748072407187212170 box27654_3_gram26_run0_eq (box27654_3_gram26_run32_eq)

private def box27654_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram26_run32 0 0 1 7 (-90740355872005) false).map Grid.toRows)
private def box27654_3_gram26_left : Option (Grid 12) := box27654_3_gram26_leftRows.map Grid.ofRows
private theorem box27654_3_gram26_left_eq : splitChild? row27654Orientation.signs box27654_3_gram26_run32 0 0 1 7 (-90740355872005) false = box27654_3_gram26_left := by decide +kernel

private def box27654_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram26_run32 0 0 1 7 (-90740355872005) true).map Grid.toRows)
private def box27654_3_gram26_right : Option (Grid 12) := box27654_3_gram26_rightRows.map Grid.ofRows
private theorem box27654_3_gram26_right_eq : splitChild? row27654Orientation.signs box27654_3_gram26_run32 0 0 1 7 (-90740355872005) true = box27654_3_gram26_right := by decide +kernel

private def box27654_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram26_left.bind (run row27654Orientation.signs 29 0x954095ba50a9b9839852b352534132704350b54095404310b0a950a985b7b287b986a095b0745074987154715071407173418721879021707310))).map Grid.toRows)
private def box27654_3_gram27_run0 : Option (Grid 12) := box27654_3_gram27_run0Rows.map Grid.ofRows
private theorem box27654_3_gram27_run0_eq : (box27654_3_gram26_left.bind (run row27654Orientation.signs 29 0x954095ba50a9b9839852b352534132704350b54095404310b0a950a985b7b287b986a095b0745074987154715071407173418721879021707310)) = box27654_3_gram27_run0 := by decide +kernel

private theorem box27654_3_gram27_run : box27654_3_gram26_left.bind (run row27654Orientation.signs 29 0x954095ba50a9b9839852b352534132704350b54095404310b0a950a985b7b287b986a095b0745074987154715071407173418721879021707310) = box27654_3_gram27_run0 :=
  box27654_3_gram27_run0_eq

def box27654_3_gram27 : Tree 12 := .close 29 0x954095ba50a9b9839852b352534132704350b54095404310b0a950a985b7b287b986a095b0745074987154715071407173418721879021707310
private theorem box27654_3_gram27_checked : box27654_3_gram27.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box27654_3_gram27_run (by decide +kernel)

private def box27654_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram26_right.bind (run row27654Orientation.signs 18 0x81b7b1a7a197a795b1758721879021509740b5409540b0a950a9a0955074547150714071))).map Grid.toRows)
private def box27654_3_gram28_run0 : Option (Grid 12) := box27654_3_gram28_run0Rows.map Grid.ofRows
private theorem box27654_3_gram28_run0_eq : (box27654_3_gram26_right.bind (run row27654Orientation.signs 18 0x81b7b1a7a197a795b1758721879021509740b5409540b0a950a9a0955074547150714071)) = box27654_3_gram28_run0 := by decide +kernel

private theorem box27654_3_gram28_run : box27654_3_gram26_right.bind (run row27654Orientation.signs 18 0x81b7b1a7a197a795b1758721879021509740b5409540b0a950a9a0955074547150714071) = box27654_3_gram28_run0 :=
  box27654_3_gram28_run0_eq

def box27654_3_gram28 : Tree 12 := .close 18 0x81b7b1a7a197a795b1758721879021509740b5409540b0a950a9a0955074547150714071
private theorem box27654_3_gram28_checked : box27654_3_gram28.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box27654_3_gram28_run (by decide +kernel)

def box27654_3_gram26 : Tree 12 := .split 42 0xb6a9b986807298528790b940b6a985b7b986b576b07280728790b6a9b287807287909870b940b072807287909870a097b287b9749174807287909870927097409741435095409140b07450748072407187212170 1 7 (-90740355872005) box27654_3_gram27 box27654_3_gram28
private theorem box27654_3_gram26_checked : box27654_3_gram26.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram25_left = true :=
  Tree.checkToFrom_split_eq box27654_3_gram26_run box27654_3_gram26_left_eq box27654_3_gram26_right_eq box27654_3_gram27_checked box27654_3_gram28_checked

private def box27654_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram25_right.bind (run row27654Orientation.signs 1 0x4350))).map Grid.toRows)
private def box27654_3_gram29_run0 : Option (Grid 12) := box27654_3_gram29_run0Rows.map Grid.ofRows
private theorem box27654_3_gram29_run0_eq : (box27654_3_gram25_right.bind (run row27654Orientation.signs 1 0x4350)) = box27654_3_gram29_run0 := by decide +kernel

private theorem box27654_3_gram29_run : box27654_3_gram25_right.bind (run row27654Orientation.signs 1 0x4350) = box27654_3_gram29_run0 :=
  box27654_3_gram29_run0_eq

private def box27654_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram29_run0 0 0 1 7 (-90740355872005) false).map Grid.toRows)
private def box27654_3_gram29_left : Option (Grid 12) := box27654_3_gram29_leftRows.map Grid.ofRows
private theorem box27654_3_gram29_left_eq : splitChild? row27654Orientation.signs box27654_3_gram29_run0 0 0 1 7 (-90740355872005) false = box27654_3_gram29_left := by decide +kernel

private def box27654_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram29_run0 0 0 1 7 (-90740355872005) true).map Grid.toRows)
private def box27654_3_gram29_right : Option (Grid 12) := box27654_3_gram29_rightRows.map Grid.ofRows
private theorem box27654_3_gram29_right_eq : splitChild? row27654Orientation.signs box27654_3_gram29_run0 0 0 1 7 (-90740355872005) true = box27654_3_gram29_right := by decide +kernel

private def box27654_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram29_left.bind (run row27654Orientation.signs 32 0x985385b2b28198b095b021b0b570b2705270b170b940b52085bab0a950a9a095b175a0b4b094b974b9839053a8b29852b352b532b2819270954085baa097b17592539053a8b2b352b532b28198703270b17097409540b17597539053b072b352b532a45173415341327043509540b287547150717341872121707310))).map Grid.toRows)
private def box27654_3_gram30_run0 : Option (Grid 12) := box27654_3_gram30_run0Rows.map Grid.ofRows
private theorem box27654_3_gram30_run0_eq : (box27654_3_gram29_left.bind (run row27654Orientation.signs 32 0x985385b2b28198b095b021b0b570b2705270b170b940b52085bab0a950a9a095b175a0b4b094b974b9839053a8b29852b352b532b2819270954085baa097b17592539053a8b2b352b532b28198703270b17097409540b17597539053b072b352b532a45173415341327043509540b287547150717341872121707310)) = box27654_3_gram30_run0 := by decide +kernel

private def box27654_3_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram30_run0.bind (run row27654Orientation.signs 30 0x985385b2b28198b095b021b0b570b2705270b170b940b52085bab0a950a9a095b175a0b4b094b974b9839053a8b29852b352b532b2819270954085ba))).map Grid.toRows)
private def box27654_3_gram30_run32 : Option (Grid 12) := box27654_3_gram30_run32Rows.map Grid.ofRows
private theorem box27654_3_gram30_run32_eq : (box27654_3_gram30_run0.bind (run row27654Orientation.signs 30 0x985385b2b28198b095b021b0b570b2705270b170b940b52085bab0a950a9a095b175a0b4b094b974b9839053a8b29852b352b532b2819270954085ba)) = box27654_3_gram30_run32 := by decide +kernel

private theorem box27654_3_gram30_run : box27654_3_gram29_left.bind (run row27654Orientation.signs 62 0x985385b2b28198b095b021b0b570b2705270b170b940b52085bab0a950a9a095b175a0b4b094b974b9839053a8b29852b352b532b2819270954085baa097b17592539053a8b2b352b532b28198703270b17097409540b17597539053b072b352b532a45173415341327043509540b287547150717341872121707310) = box27654_3_gram30_run32 :=
  run_from_eq row27654Orientation.signs 32 30 0x985385b2b28198b095b021b0b570b2705270b170b940b52085bab0a950a9a095b175a0b4b094b974b9839053a8b29852b352b532b2819270954085baa097b17592539053a8b2b352b532b28198703270b17097409540b17597539053b072b352b532a45173415341327043509540b287547150717341872121707310 box27654_3_gram30_run0_eq (box27654_3_gram30_run32_eq)

def box27654_3_gram30 : Tree 12 := .close 62 0x985385b2b28198b095b021b0b570b2705270b170b940b52085bab0a950a9a095b175a0b4b094b974b9839053a8b29852b352b532b2819270954085baa097b17592539053a8b2b352b532b28198703270b17097409540b17597539053b072b352b532a45173415341327043509540b287547150717341872121707310
private theorem box27654_3_gram30_checked : box27654_3_gram30.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram29_left = true :=
  Tree.checkToFrom_close_eq box27654_3_gram30_run (by decide +kernel)

private def box27654_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram29_right.bind (run row27654Orientation.signs 4 0x7341435054715071))).map Grid.toRows)
private def box27654_3_gram31_run0 : Option (Grid 12) := box27654_3_gram31_run0Rows.map Grid.ofRows
private theorem box27654_3_gram31_run0_eq : (box27654_3_gram29_right.bind (run row27654Orientation.signs 4 0x7341435054715071)) = box27654_3_gram31_run0 := by decide +kernel

private theorem box27654_3_gram31_run : box27654_3_gram29_right.bind (run row27654Orientation.signs 4 0x7341435054715071) = box27654_3_gram31_run0 :=
  box27654_3_gram31_run0_eq

private def box27654_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram31_run0 0 0 0 7 (105424919752395) false).map Grid.toRows)
private def box27654_3_gram31_left : Option (Grid 12) := box27654_3_gram31_leftRows.map Grid.ofRows
private theorem box27654_3_gram31_left_eq : splitChild? row27654Orientation.signs box27654_3_gram31_run0 0 0 0 7 (105424919752395) false = box27654_3_gram31_left := by decide +kernel

private def box27654_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram31_run0 0 0 0 7 (105424919752395) true).map Grid.toRows)
private def box27654_3_gram31_right : Option (Grid 12) := box27654_3_gram31_rightRows.map Grid.ofRows
private theorem box27654_3_gram31_right_eq : splitChild? row27654Orientation.signs box27654_3_gram31_run0 0 0 0 7 (105424919752395) true = box27654_3_gram31_right := by decide +kernel

private def box27654_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram31_left.bind (run row27654Orientation.signs 16 0x80b7b084b0748493b07398328732843280324371407192703270974097307310))).map Grid.toRows)
private def box27654_3_gram32_run0 : Option (Grid 12) := box27654_3_gram32_run0Rows.map Grid.ofRows
private theorem box27654_3_gram32_run0_eq : (box27654_3_gram31_left.bind (run row27654Orientation.signs 16 0x80b7b084b0748493b07398328732843280324371407192703270974097307310)) = box27654_3_gram32_run0 := by decide +kernel

private theorem box27654_3_gram32_run : box27654_3_gram31_left.bind (run row27654Orientation.signs 16 0x80b7b084b0748493b07398328732843280324371407192703270974097307310) = box27654_3_gram32_run0 :=
  box27654_3_gram32_run0_eq

def box27654_3_gram32 : Tree 12 := .close 16 0x80b7b084b0748493b07398328732843280324371407192703270974097307310
private theorem box27654_3_gram32_checked : box27654_3_gram32.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram31_left = true :=
  Tree.checkToFrom_close_eq box27654_3_gram32_run (by decide +kernel)

private def box27654_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram31_right.bind (run row27654Orientation.signs 2 0x9540b175))).map Grid.toRows)
private def box27654_3_gram33_run0 : Option (Grid 12) := box27654_3_gram33_run0Rows.map Grid.ofRows
private theorem box27654_3_gram33_run0_eq : (box27654_3_gram31_right.bind (run row27654Orientation.signs 2 0x9540b175)) = box27654_3_gram33_run0 := by decide +kernel

private theorem box27654_3_gram33_run : box27654_3_gram31_right.bind (run row27654Orientation.signs 2 0x9540b175) = box27654_3_gram33_run0 :=
  box27654_3_gram33_run0_eq

private def box27654_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram33_run0 0 0 1 7 (-85460920820908) false).map Grid.toRows)
private def box27654_3_gram33_left : Option (Grid 12) := box27654_3_gram33_leftRows.map Grid.ofRows
private theorem box27654_3_gram33_left_eq : splitChild? row27654Orientation.signs box27654_3_gram33_run0 0 0 1 7 (-85460920820908) false = box27654_3_gram33_left := by decide +kernel

private def box27654_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram33_run0 0 0 1 7 (-85460920820908) true).map Grid.toRows)
private def box27654_3_gram33_right : Option (Grid 12) := box27654_3_gram33_rightRows.map Grid.ofRows
private theorem box27654_3_gram33_right_eq : splitChild? row27654Orientation.signs box27654_3_gram33_run0 0 0 1 7 (-85460920820908) true = box27654_3_gram33_right := by decide +kernel

private def box27654_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram33_left.bind (run row27654Orientation.signs 26 0xa095a0b4b094b974b9839053b072b352a05298715071a45153419740954091404310b28750745471507140718721327021707310))).map Grid.toRows)
private def box27654_3_gram34_run0 : Option (Grid 12) := box27654_3_gram34_run0Rows.map Grid.ofRows
private theorem box27654_3_gram34_run0_eq : (box27654_3_gram33_left.bind (run row27654Orientation.signs 26 0xa095a0b4b094b974b9839053b072b352a05298715071a45153419740954091404310b28750745471507140718721327021707310)) = box27654_3_gram34_run0 := by decide +kernel

private theorem box27654_3_gram34_run : box27654_3_gram33_left.bind (run row27654Orientation.signs 26 0xa095a0b4b094b974b9839053b072b352a05298715071a45153419740954091404310b28750745471507140718721327021707310) = box27654_3_gram34_run0 :=
  box27654_3_gram34_run0_eq

def box27654_3_gram34 : Tree 12 := .close 26 0xa095a0b4b094b974b9839053b072b352a05298715071a45153419740954091404310b28750745471507140718721327021707310
private theorem box27654_3_gram34_checked : box27654_3_gram34.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram33_left = true :=
  Tree.checkToFrom_close_eq box27654_3_gram34_run (by decide +kernel)

private def box27654_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram33_right.bind (run row27654Orientation.signs 16 0x80b4b0848493b07398528532843280324371b071407192703270974097307310))).map Grid.toRows)
private def box27654_3_gram35_run0 : Option (Grid 12) := box27654_3_gram35_run0Rows.map Grid.ofRows
private theorem box27654_3_gram35_run0_eq : (box27654_3_gram33_right.bind (run row27654Orientation.signs 16 0x80b4b0848493b07398528532843280324371b071407192703270974097307310)) = box27654_3_gram35_run0 := by decide +kernel

private theorem box27654_3_gram35_run : box27654_3_gram33_right.bind (run row27654Orientation.signs 16 0x80b4b0848493b07398528532843280324371b071407192703270974097307310) = box27654_3_gram35_run0 :=
  box27654_3_gram35_run0_eq

def box27654_3_gram35 : Tree 12 := .close 16 0x80b4b0848493b07398528532843280324371b071407192703270974097307310
private theorem box27654_3_gram35_checked : box27654_3_gram35.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram33_right = true :=
  Tree.checkToFrom_close_eq box27654_3_gram35_run (by decide +kernel)

def box27654_3_gram33 : Tree 12 := .split 2 0x9540b175 1 7 (-85460920820908) box27654_3_gram34 box27654_3_gram35
private theorem box27654_3_gram33_checked : box27654_3_gram33.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram31_right = true :=
  Tree.checkToFrom_split_eq box27654_3_gram33_run box27654_3_gram33_left_eq box27654_3_gram33_right_eq box27654_3_gram34_checked box27654_3_gram35_checked

def box27654_3_gram31 : Tree 12 := .split 4 0x7341435054715071 0 7 (105424919752395) box27654_3_gram32 box27654_3_gram33
private theorem box27654_3_gram31_checked : box27654_3_gram31.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram29_right = true :=
  Tree.checkToFrom_split_eq box27654_3_gram31_run box27654_3_gram31_left_eq box27654_3_gram31_right_eq box27654_3_gram32_checked box27654_3_gram33_checked

def box27654_3_gram29 : Tree 12 := .split 1 0x4350 1 7 (-90740355872005) box27654_3_gram30 box27654_3_gram31
private theorem box27654_3_gram29_checked : box27654_3_gram29.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram25_right = true :=
  Tree.checkToFrom_split_eq box27654_3_gram29_run box27654_3_gram29_left_eq box27654_3_gram29_right_eq box27654_3_gram30_checked box27654_3_gram31_checked

def box27654_3_gram25 : Tree 12 := .split 2 0x54715071 0 7 (99551936986875) box27654_3_gram26 box27654_3_gram29
private theorem box27654_3_gram25_checked : box27654_3_gram25.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box27654_3_gram25_run box27654_3_gram25_left_eq box27654_3_gram25_right_eq box27654_3_gram26_checked box27654_3_gram29_checked

private def box27654_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram24_right.bind (run row27654Orientation.signs 6 0x97419140b174547140717351))).map Grid.toRows)
private def box27654_3_gram36_run0 : Option (Grid 12) := box27654_3_gram36_run0Rows.map Grid.ofRows
private theorem box27654_3_gram36_run0_eq : (box27654_3_gram24_right.bind (run row27654Orientation.signs 6 0x97419140b174547140717351)) = box27654_3_gram36_run0 := by decide +kernel

private theorem box27654_3_gram36_run : box27654_3_gram24_right.bind (run row27654Orientation.signs 6 0x97419140b174547140717351) = box27654_3_gram36_run0 :=
  box27654_3_gram36_run0_eq

private def box27654_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram36_run0 0 0 0 7 (99551936986875) false).map Grid.toRows)
private def box27654_3_gram36_left : Option (Grid 12) := box27654_3_gram36_leftRows.map Grid.ofRows
private theorem box27654_3_gram36_left_eq : splitChild? row27654Orientation.signs box27654_3_gram36_run0 0 0 0 7 (99551936986875) false = box27654_3_gram36_left := by decide +kernel

private def box27654_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram36_run0 0 0 0 7 (99551936986875) true).map Grid.toRows)
private def box27654_3_gram36_right : Option (Grid 12) := box27654_3_gram36_rightRows.map Grid.ofRows
private theorem box27654_3_gram36_right_eq : splitChild? row27654Orientation.signs box27654_3_gram36_run0 0 0 0 7 (99551936986875) true = box27654_3_gram36_right := by decide +kernel

private def box27654_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram36_left.bind (run row27654Orientation.signs 14 0xb094b983b073b372b2819870b170974021308720b073807332707310))).map Grid.toRows)
private def box27654_3_gram37_run0 : Option (Grid 12) := box27654_3_gram37_run0Rows.map Grid.ofRows
private theorem box27654_3_gram37_run0_eq : (box27654_3_gram36_left.bind (run row27654Orientation.signs 14 0xb094b983b073b372b2819870b170974021308720b073807332707310)) = box27654_3_gram37_run0 := by decide +kernel

private theorem box27654_3_gram37_run : box27654_3_gram36_left.bind (run row27654Orientation.signs 14 0xb094b983b073b372b2819870b170974021308720b073807332707310) = box27654_3_gram37_run0 :=
  box27654_3_gram37_run0_eq

def box27654_3_gram37 : Tree 12 := .close 14 0xb094b983b073b372b2819870b170974021308720b073807332707310
private theorem box27654_3_gram37_checked : box27654_3_gram37.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram36_left = true :=
  Tree.checkToFrom_close_eq box27654_3_gram37_run (by decide +kernel)

private def box27654_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram36_right.bind (run row27654Orientation.signs 14 0xb6a9217442704297a0979270b94097409540b974b074507140719740))).map Grid.toRows)
private def box27654_3_gram38_run0 : Option (Grid 12) := box27654_3_gram38_run0Rows.map Grid.ofRows
private theorem box27654_3_gram38_run0_eq : (box27654_3_gram36_right.bind (run row27654Orientation.signs 14 0xb6a9217442704297a0979270b94097409540b974b074507140719740)) = box27654_3_gram38_run0 := by decide +kernel

private theorem box27654_3_gram38_run : box27654_3_gram36_right.bind (run row27654Orientation.signs 14 0xb6a9217442704297a0979270b94097409540b974b074507140719740) = box27654_3_gram38_run0 :=
  box27654_3_gram38_run0_eq

private def box27654_3_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram38_run0 0 0 1 7 (-69622615667616) false).map Grid.toRows)
private def box27654_3_gram38_left : Option (Grid 12) := box27654_3_gram38_leftRows.map Grid.ofRows
private theorem box27654_3_gram38_left_eq : splitChild? row27654Orientation.signs box27654_3_gram38_run0 0 0 1 7 (-69622615667616) false = box27654_3_gram38_left := by decide +kernel

private def box27654_3_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_3_gram38_run0 0 0 1 7 (-69622615667616) true).map Grid.toRows)
private def box27654_3_gram38_right : Option (Grid 12) := box27654_3_gram38_rightRows.map Grid.ofRows
private theorem box27654_3_gram38_right_eq : splitChild? row27654Orientation.signs box27654_3_gram38_run0 0 0 1 7 (-69622615667616) true = box27654_3_gram38_right := by decide +kernel

private def box27654_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram38_left.bind (run row27654Orientation.signs 19 0xa095a0b4b072b2815071b17021709540b0a9b986a095a4752174507498715471507140718721))).map Grid.toRows)
private def box27654_3_gram39_run0 : Option (Grid 12) := box27654_3_gram39_run0Rows.map Grid.ofRows
private theorem box27654_3_gram39_run0_eq : (box27654_3_gram38_left.bind (run row27654Orientation.signs 19 0xa095a0b4b072b2815071b17021709540b0a9b986a095a4752174507498715471507140718721)) = box27654_3_gram39_run0 := by decide +kernel

private theorem box27654_3_gram39_run : box27654_3_gram38_left.bind (run row27654Orientation.signs 19 0xa095a0b4b072b2815071b17021709540b0a9b986a095a4752174507498715471507140718721) = box27654_3_gram39_run0 :=
  box27654_3_gram39_run0_eq

def box27654_3_gram39 : Tree 12 := .close 19 0xa095a0b4b072b2815071b17021709540b0a9b986a095a4752174507498715471507140718721
private theorem box27654_3_gram39_checked : box27654_3_gram39.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram38_left = true :=
  Tree.checkToFrom_close_eq box27654_3_gram39_run (by decide +kernel)

private def box27654_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram38_right.bind (run row27654Orientation.signs 10 0xb094b983b073987140718721b370917021707310))).map Grid.toRows)
private def box27654_3_gram40_run0 : Option (Grid 12) := box27654_3_gram40_run0Rows.map Grid.ofRows
private theorem box27654_3_gram40_run0_eq : (box27654_3_gram38_right.bind (run row27654Orientation.signs 10 0xb094b983b073987140718721b370917021707310)) = box27654_3_gram40_run0 := by decide +kernel

private theorem box27654_3_gram40_run : box27654_3_gram38_right.bind (run row27654Orientation.signs 10 0xb094b983b073987140718721b370917021707310) = box27654_3_gram40_run0 :=
  box27654_3_gram40_run0_eq

def box27654_3_gram40 : Tree 12 := .close 10 0xb094b983b073987140718721b370917021707310
private theorem box27654_3_gram40_checked : box27654_3_gram40.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram38_right = true :=
  Tree.checkToFrom_close_eq box27654_3_gram40_run (by decide +kernel)

def box27654_3_gram38 : Tree 12 := .split 14 0xb6a9217442704297a0979270b94097409540b974b074507140719740 1 7 (-69622615667616) box27654_3_gram39 box27654_3_gram40
private theorem box27654_3_gram38_checked : box27654_3_gram38.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram36_right = true :=
  Tree.checkToFrom_split_eq box27654_3_gram38_run box27654_3_gram38_left_eq box27654_3_gram38_right_eq box27654_3_gram39_checked box27654_3_gram40_checked

def box27654_3_gram36 : Tree 12 := .split 6 0x97419140b174547140717351 0 7 (99551936986875) box27654_3_gram37 box27654_3_gram38
private theorem box27654_3_gram36_checked : box27654_3_gram36.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram24_right = true :=
  Tree.checkToFrom_split_eq box27654_3_gram36_run box27654_3_gram36_left_eq box27654_3_gram36_right_eq box27654_3_gram37_checked box27654_3_gram38_checked

def box27654_3_gram24 : Tree 12 := .split 0 0x0 1 7 (-80181485769810) box27654_3_gram25 box27654_3_gram36
private theorem box27654_3_gram24_checked : box27654_3_gram24.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram20_right = true :=
  Tree.checkToFrom_split_eq box27654_3_gram24_run box27654_3_gram24_left_eq box27654_3_gram24_right_eq box27654_3_gram25_checked box27654_3_gram36_checked

def box27654_3_gram20 : Tree 12 := .split 0 0x0 0 7 (87805971455834) box27654_3_gram21 box27654_3_gram24
private theorem box27654_3_gram20_checked : box27654_3_gram20.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram19_left = true :=
  Tree.checkToFrom_split_eq box27654_3_gram20_run box27654_3_gram20_left_eq box27654_3_gram20_right_eq box27654_3_gram21_checked box27654_3_gram24_checked

private def box27654_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_3_gram19_right.bind (run row27654Orientation.signs 2 0x71545471))).map Grid.toRows)
private def box27654_3_gram41_run0 : Option (Grid 12) := box27654_3_gram41_run0Rows.map Grid.ofRows
private theorem box27654_3_gram41_run0_eq : (box27654_3_gram19_right.bind (run row27654Orientation.signs 2 0x71545471)) = box27654_3_gram41_run0 := by decide +kernel

private theorem box27654_3_gram41_run : box27654_3_gram19_right.bind (run row27654Orientation.signs 2 0x71545471) = box27654_3_gram41_run0 :=
  box27654_3_gram41_run0_eq

def box27654_3_gram41 : Tree 12 := .close 2 0x71545471
private theorem box27654_3_gram41_checked : box27654_3_gram41.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box27654_3_gram41_run (by decide +kernel)

def box27654_3_gram19 : Tree 12 := .split 0 0x0 1 7 (-59063745565421) box27654_3_gram20 box27654_3_gram41
private theorem box27654_3_gram19_checked : box27654_3_gram19.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box27654_3_gram19_run box27654_3_gram19_left_eq box27654_3_gram19_right_eq box27654_3_gram20_checked box27654_3_gram41_checked

def box27654_3_gram17 : Tree 12 := .split 2 0x95415471 0 7 (64314040393752) box27654_3_gram18 box27654_3_gram19
private theorem box27654_3_gram17_checked : box27654_3_gram17.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box27654_3_gram17_run box27654_3_gram17_left_eq box27654_3_gram17_right_eq box27654_3_gram18_checked box27654_3_gram19_checked

def box27654_3_gram1 : Tree 12 := .split 1 0x8072 1 7 (-101299225974199) box27654_3_gram2 box27654_3_gram17
theorem box27654_3_gram1_checked : box27654_3_gram1.checkToFrom row27654Orientation.signs (fun _ => false) box27654_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27654_3_gram1_run box27654_3_gram1_left_eq box27654_3_gram1_right_eq box27654_3_gram2_checked box27654_3_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

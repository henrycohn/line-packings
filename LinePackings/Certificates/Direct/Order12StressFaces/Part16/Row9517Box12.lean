module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9517Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9517Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9517 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9517_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9517Pattern row9517Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box9517_12_start : Option (Grid 12) := box9517_12_startRows.map Grid.ofRows
private theorem box9517_12_start_eq : (some (angleStart row9517Pattern row9517Cuts (208221114021707, 208590549928640))) = box9517_12_start := by decide +kernel

private def box9517_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_12_start.bind (run row9517Orientation.signs 1 0x5042))).map Grid.toRows)
private def box9517_12_gram0_run0 : Option (Grid 12) := box9517_12_gram0_run0Rows.map Grid.ofRows
private theorem box9517_12_gram0_run0_eq : (box9517_12_start.bind (run row9517Orientation.signs 1 0x5042)) = box9517_12_gram0_run0 := by decide +kernel

private theorem box9517_12_gram0_run : box9517_12_start.bind (run row9517Orientation.signs 1 0x5042) = box9517_12_gram0_run0 :=
  box9517_12_gram0_run0_eq

private def box9517_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_12_gram0_run0 0 0 6 9 (-119621583717204) false).map Grid.toRows)
private def box9517_12_gram0_left : Option (Grid 12) := box9517_12_gram0_leftRows.map Grid.ofRows
private theorem box9517_12_gram0_left_eq : splitChild? row9517Orientation.signs box9517_12_gram0_run0 0 0 6 9 (-119621583717204) false = box9517_12_gram0_left := by decide +kernel

private def box9517_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_12_gram0_run0 0 0 6 9 (-119621583717204) true).map Grid.toRows)
private def box9517_12_gram0_right : Option (Grid 12) := box9517_12_gram0_rightRows.map Grid.ofRows
private theorem box9517_12_gram0_right_eq : splitChild? row9517Orientation.signs box9517_12_gram0_run0 0 0 6 9 (-119621583717204) true = box9517_12_gram0_right := by decide +kernel

private def box9517_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_12_gram0_left.bind (run row9517Orientation.signs 20 0x75a997a540314380431040314380431075a997a54031438040314380431086b975a997b640314380))).map Grid.toRows)
private def box9517_12_gram1_run0 : Option (Grid 12) := box9517_12_gram1_run0Rows.map Grid.ofRows
private theorem box9517_12_gram1_run0_eq : (box9517_12_gram0_left.bind (run row9517Orientation.signs 20 0x75a997a540314380431040314380431075a997a54031438040314380431086b975a997b640314380)) = box9517_12_gram1_run0 := by decide +kernel

private theorem box9517_12_gram1_run : box9517_12_gram0_left.bind (run row9517Orientation.signs 20 0x75a997a540314380431040314380431075a997a54031438040314380431086b975a997b640314380) = box9517_12_gram1_run0 :=
  box9517_12_gram1_run0_eq

private def box9517_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_12_gram1_run0 0 0 5 6 (74657858010735) false).map Grid.toRows)
private def box9517_12_gram1_left : Option (Grid 12) := box9517_12_gram1_leftRows.map Grid.ofRows
private theorem box9517_12_gram1_left_eq : splitChild? row9517Orientation.signs box9517_12_gram1_run0 0 0 5 6 (74657858010735) false = box9517_12_gram1_left := by decide +kernel

private def box9517_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_12_gram1_run0 0 0 5 6 (74657858010735) true).map Grid.toRows)
private def box9517_12_gram1_right : Option (Grid 12) := box9517_12_gram1_rightRows.map Grid.ofRows
private theorem box9517_12_gram1_right_eq : splitChild? row9517Orientation.signs box9517_12_gram1_run0 0 0 5 6 (74657858010735) true = box9517_12_gram1_right := by decide +kernel

private def box9517_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_12_gram1_left.bind (run row9517Orientation.signs 32 0x90b8b09890b7b9a597a5ba92b0928092904292ba82b975a9b09890b7b9a597a5ba759765b2659265986496b265b2ba92b062904292ba75a982b697a59765b2659265608465b240314380431075a997a5ba75b26540314310))).map Grid.toRows)
private def box9517_12_gram2_run0 : Option (Grid 12) := box9517_12_gram2_run0Rows.map Grid.ofRows
private theorem box9517_12_gram2_run0_eq : (box9517_12_gram1_left.bind (run row9517Orientation.signs 32 0x90b8b09890b7b9a597a5ba92b0928092904292ba82b975a9b09890b7b9a597a5ba759765b2659265986496b265b2ba92b062904292ba75a982b697a59765b2659265608465b240314380431075a997a5ba75b26540314310)) = box9517_12_gram2_run0 := by decide +kernel

private def box9517_12_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_12_gram2_run0.bind (run row9517Orientation.signs 12 0x90b8b09890b7b9a597a5ba92b0928092904292ba82b975a9))).map Grid.toRows)
private def box9517_12_gram2_run32 : Option (Grid 12) := box9517_12_gram2_run32Rows.map Grid.ofRows
private theorem box9517_12_gram2_run32_eq : (box9517_12_gram2_run0.bind (run row9517Orientation.signs 12 0x90b8b09890b7b9a597a5ba92b0928092904292ba82b975a9)) = box9517_12_gram2_run32 := by decide +kernel

private theorem box9517_12_gram2_run : box9517_12_gram1_left.bind (run row9517Orientation.signs 44 0x90b8b09890b7b9a597a5ba92b0928092904292ba82b975a9b09890b7b9a597a5ba759765b2659265986496b265b2ba92b062904292ba75a982b697a59765b2659265608465b240314380431075a997a5ba75b26540314310) = box9517_12_gram2_run32 :=
  run_from_eq row9517Orientation.signs 32 12 0x90b8b09890b7b9a597a5ba92b0928092904292ba82b975a9b09890b7b9a597a5ba759765b2659265986496b265b2ba92b062904292ba75a982b697a59765b2659265608465b240314380431075a997a5ba75b26540314310 box9517_12_gram2_run0_eq (box9517_12_gram2_run32_eq)

def box9517_12_gram2 : Tree 12 := .close 44 0x90b8b09890b7b9a597a5ba92b0928092904292ba82b975a9b09890b7b9a597a5ba759765b2659265986496b265b2ba92b062904292ba75a982b697a59765b2659265608465b240314380431075a997a5ba75b26540314310
private theorem box9517_12_gram2_checked : box9517_12_gram2.checkToFrom row9517Orientation.signs (fun _ => false) box9517_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box9517_12_gram2_run (by decide +kernel)

private def box9517_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_12_gram1_right.bind (run row9517Orientation.signs 4 0x97a575a997a59765))).map Grid.toRows)
private def box9517_12_gram3_run0 : Option (Grid 12) := box9517_12_gram3_run0Rows.map Grid.ofRows
private theorem box9517_12_gram3_run0_eq : (box9517_12_gram1_right.bind (run row9517Orientation.signs 4 0x97a575a997a59765)) = box9517_12_gram3_run0 := by decide +kernel

private theorem box9517_12_gram3_run : box9517_12_gram1_right.bind (run row9517Orientation.signs 4 0x97a575a997a59765) = box9517_12_gram3_run0 :=
  box9517_12_gram3_run0_eq

def box9517_12_gram3 : Tree 12 := .close 4 0x97a575a997a59765
private theorem box9517_12_gram3_checked : box9517_12_gram3.checkToFrom row9517Orientation.signs (fun _ => false) box9517_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box9517_12_gram3_run (by decide +kernel)

def box9517_12_gram1 : Tree 12 := .split 20 0x75a997a540314380431040314380431075a997a54031438040314380431086b975a997b640314380 5 6 (74657858010735) box9517_12_gram2 box9517_12_gram3
private theorem box9517_12_gram1_checked : box9517_12_gram1.checkToFrom row9517Orientation.signs (fun _ => false) box9517_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box9517_12_gram1_run box9517_12_gram1_left_eq box9517_12_gram1_right_eq box9517_12_gram2_checked box9517_12_gram3_checked

private def box9517_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_12_gram0_right.bind (run row9517Orientation.signs 21 0x4031438043104031438043104031438043104031438043104031438043104031438065a9869440314380))).map Grid.toRows)
private def box9517_12_gram4_run0 : Option (Grid 12) := box9517_12_gram4_run0Rows.map Grid.ofRows
private theorem box9517_12_gram4_run0_eq : (box9517_12_gram0_right.bind (run row9517Orientation.signs 21 0x4031438043104031438043104031438043104031438043104031438043104031438065a9869440314380)) = box9517_12_gram4_run0 := by decide +kernel

private theorem box9517_12_gram4_run : box9517_12_gram0_right.bind (run row9517Orientation.signs 21 0x4031438043104031438043104031438043104031438043104031438043104031438065a9869440314380) = box9517_12_gram4_run0 :=
  box9517_12_gram4_run0_eq

private def box9517_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_12_gram4_run0 0 0 5 6 (101057007650780) false).map Grid.toRows)
private def box9517_12_gram4_left : Option (Grid 12) := box9517_12_gram4_leftRows.map Grid.ofRows
private theorem box9517_12_gram4_left_eq : splitChild? row9517Orientation.signs box9517_12_gram4_run0 0 0 5 6 (101057007650780) false = box9517_12_gram4_left := by decide +kernel

private def box9517_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_12_gram4_run0 0 0 5 6 (101057007650780) true).map Grid.toRows)
private def box9517_12_gram4_right : Option (Grid 12) := box9517_12_gram4_rightRows.map Grid.ofRows
private theorem box9517_12_gram4_right_eq : splitChild? row9517Orientation.signs box9517_12_gram4_run0 0 0 5 6 (101057007650780) true = box9517_12_gram4_right := by decide +kernel

private def box9517_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_12_gram4_left.bind (run row9517Orientation.signs 9 0x4031438021404310b2656084814340314310))).map Grid.toRows)
private def box9517_12_gram5_run0 : Option (Grid 12) := box9517_12_gram5_run0Rows.map Grid.ofRows
private theorem box9517_12_gram5_run0_eq : (box9517_12_gram4_left.bind (run row9517Orientation.signs 9 0x4031438021404310b2656084814340314310)) = box9517_12_gram5_run0 := by decide +kernel

private theorem box9517_12_gram5_run : box9517_12_gram4_left.bind (run row9517Orientation.signs 9 0x4031438021404310b2656084814340314310) = box9517_12_gram5_run0 :=
  box9517_12_gram5_run0_eq

private def box9517_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_12_gram5_run0 0 0 6 9 (-75137100611486) false).map Grid.toRows)
private def box9517_12_gram5_left : Option (Grid 12) := box9517_12_gram5_leftRows.map Grid.ofRows
private theorem box9517_12_gram5_left_eq : splitChild? row9517Orientation.signs box9517_12_gram5_run0 0 0 6 9 (-75137100611486) false = box9517_12_gram5_left := by decide +kernel

private def box9517_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_12_gram5_run0 0 0 6 9 (-75137100611486) true).map Grid.toRows)
private def box9517_12_gram5_right : Option (Grid 12) := box9517_12_gram5_rightRows.map Grid.ofRows
private theorem box9517_12_gram5_right_eq : splitChild? row9517Orientation.signs box9517_12_gram5_run0 0 0 6 9 (-75137100611486) true = box9517_12_gram5_right := by decide +kernel

private theorem box9517_12_gram6_run : box9517_12_gram5_left.bind (run row9517Orientation.signs 0 0x0) = box9517_12_gram5_left :=
  run_from_zero row9517Orientation.signs 0 box9517_12_gram5_left

private def box9517_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_12_gram5_left 0 0 5 6 (63822584567619) false).map Grid.toRows)
private def box9517_12_gram6_left : Option (Grid 12) := box9517_12_gram6_leftRows.map Grid.ofRows
private theorem box9517_12_gram6_left_eq : splitChild? row9517Orientation.signs box9517_12_gram5_left 0 0 5 6 (63822584567619) false = box9517_12_gram6_left := by decide +kernel

private def box9517_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_12_gram5_left 0 0 5 6 (63822584567619) true).map Grid.toRows)
private def box9517_12_gram6_right : Option (Grid 12) := box9517_12_gram6_rightRows.map Grid.ofRows
private theorem box9517_12_gram6_right_eq : splitChild? row9517Orientation.signs box9517_12_gram5_left 0 0 5 6 (63822584567619) true = box9517_12_gram6_right := by decide +kernel

private def box9517_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_12_gram6_left.bind (run row9517Orientation.signs 1 0xb652))).map Grid.toRows)
private def box9517_12_gram7_run0 : Option (Grid 12) := box9517_12_gram7_run0Rows.map Grid.ofRows
private theorem box9517_12_gram7_run0_eq : (box9517_12_gram6_left.bind (run row9517Orientation.signs 1 0xb652)) = box9517_12_gram7_run0 := by decide +kernel

private theorem box9517_12_gram7_run : box9517_12_gram6_left.bind (run row9517Orientation.signs 1 0xb652) = box9517_12_gram7_run0 :=
  box9517_12_gram7_run0_eq

def box9517_12_gram7 : Tree 12 := .close 1 0xb652
private theorem box9517_12_gram7_checked : box9517_12_gram7.checkToFrom row9517Orientation.signs (fun _ => false) box9517_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box9517_12_gram7_run (by decide +kernel)

private def box9517_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_12_gram6_right.bind (run row9517Orientation.signs 1 0xb265))).map Grid.toRows)
private def box9517_12_gram8_run0 : Option (Grid 12) := box9517_12_gram8_run0Rows.map Grid.ofRows
private theorem box9517_12_gram8_run0_eq : (box9517_12_gram6_right.bind (run row9517Orientation.signs 1 0xb265)) = box9517_12_gram8_run0 := by decide +kernel

private theorem box9517_12_gram8_run : box9517_12_gram6_right.bind (run row9517Orientation.signs 1 0xb265) = box9517_12_gram8_run0 :=
  box9517_12_gram8_run0_eq

private def box9517_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_12_gram8_run0 0 0 6 9 (-97379342164345) false).map Grid.toRows)
private def box9517_12_gram8_left : Option (Grid 12) := box9517_12_gram8_leftRows.map Grid.ofRows
private theorem box9517_12_gram8_left_eq : splitChild? row9517Orientation.signs box9517_12_gram8_run0 0 0 6 9 (-97379342164345) false = box9517_12_gram8_left := by decide +kernel

private def box9517_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_12_gram8_run0 0 0 6 9 (-97379342164345) true).map Grid.toRows)
private def box9517_12_gram8_right : Option (Grid 12) := box9517_12_gram8_rightRows.map Grid.ofRows
private theorem box9517_12_gram8_right_eq : splitChild? row9517Orientation.signs box9517_12_gram8_run0 0 0 6 9 (-97379342164345) true = box9517_12_gram8_right := by decide +kernel

private def box9517_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_12_gram8_left.bind (run row9517Orientation.signs 6 0x75a997a575a997a575a99765))).map Grid.toRows)
private def box9517_12_gram9_run0 : Option (Grid 12) := box9517_12_gram9_run0Rows.map Grid.ofRows
private theorem box9517_12_gram9_run0_eq : (box9517_12_gram8_left.bind (run row9517Orientation.signs 6 0x75a997a575a997a575a99765)) = box9517_12_gram9_run0 := by decide +kernel

private theorem box9517_12_gram9_run : box9517_12_gram8_left.bind (run row9517Orientation.signs 6 0x75a997a575a997a575a99765) = box9517_12_gram9_run0 :=
  box9517_12_gram9_run0_eq

private def box9517_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_12_gram9_run0 0 0 5 6 (82439796109199) false).map Grid.toRows)
private def box9517_12_gram9_left : Option (Grid 12) := box9517_12_gram9_leftRows.map Grid.ofRows
private theorem box9517_12_gram9_left_eq : splitChild? row9517Orientation.signs box9517_12_gram9_run0 0 0 5 6 (82439796109199) false = box9517_12_gram9_left := by decide +kernel

private def box9517_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_12_gram9_run0 0 0 5 6 (82439796109199) true).map Grid.toRows)
private def box9517_12_gram9_right : Option (Grid 12) := box9517_12_gram9_rightRows.map Grid.ofRows
private theorem box9517_12_gram9_right_eq : splitChild? row9517Orientation.signs box9517_12_gram9_run0 0 0 5 6 (82439796109199) true = box9517_12_gram9_right := by decide +kernel

private def box9517_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_12_gram9_left.bind (run row9517Orientation.signs 26 0x92ba75a997a575a9b9a597a5ba75ba9292ba75a997a5ba7575a997a575a997a5ba9275a997a575a997a575a982b697a5b2659265))).map Grid.toRows)
private def box9517_12_gram10_run0 : Option (Grid 12) := box9517_12_gram10_run0Rows.map Grid.ofRows
private theorem box9517_12_gram10_run0_eq : (box9517_12_gram9_left.bind (run row9517Orientation.signs 26 0x92ba75a997a575a9b9a597a5ba75ba9292ba75a997a5ba7575a997a575a997a5ba9275a997a575a997a575a982b697a5b2659265)) = box9517_12_gram10_run0 := by decide +kernel

private theorem box9517_12_gram10_run : box9517_12_gram9_left.bind (run row9517Orientation.signs 26 0x92ba75a997a575a9b9a597a5ba75ba9292ba75a997a5ba7575a997a575a997a5ba9275a997a575a997a575a982b697a5b2659265) = box9517_12_gram10_run0 :=
  box9517_12_gram10_run0_eq

private def box9517_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_12_gram10_run0 0 0 6 9 (-108500462940775) false).map Grid.toRows)
private def box9517_12_gram10_left : Option (Grid 12) := box9517_12_gram10_leftRows.map Grid.ofRows
private theorem box9517_12_gram10_left_eq : splitChild? row9517Orientation.signs box9517_12_gram10_run0 0 0 6 9 (-108500462940775) false = box9517_12_gram10_left := by decide +kernel

private def box9517_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_12_gram10_run0 0 0 6 9 (-108500462940775) true).map Grid.toRows)
private def box9517_12_gram10_right : Option (Grid 12) := box9517_12_gram10_rightRows.map Grid.ofRows
private theorem box9517_12_gram10_right_eq : splitChild? row9517Orientation.signs box9517_12_gram10_run0 0 0 6 9 (-108500462940775) true = box9517_12_gram10_right := by decide +kernel

private def box9517_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_12_gram10_left.bind (run row9517Orientation.signs 28 0xb097b096907697a570946094b084609290824082b0629042824192ba82b975a942b6b496b476b9a597a5ba75ba9275a9749697a597659265))).map Grid.toRows)
private def box9517_12_gram11_run0 : Option (Grid 12) := box9517_12_gram11_run0Rows.map Grid.ofRows
private theorem box9517_12_gram11_run0_eq : (box9517_12_gram10_left.bind (run row9517Orientation.signs 28 0xb097b096907697a570946094b084609290824082b0629042824192ba82b975a942b6b496b476b9a597a5ba75ba9275a9749697a597659265)) = box9517_12_gram11_run0 := by decide +kernel

private theorem box9517_12_gram11_run : box9517_12_gram10_left.bind (run row9517Orientation.signs 28 0xb097b096907697a570946094b084609290824082b0629042824192ba82b975a942b6b496b476b9a597a5ba75ba9275a9749697a597659265) = box9517_12_gram11_run0 :=
  box9517_12_gram11_run0_eq

def box9517_12_gram11 : Tree 12 := .close 28 0xb097b096907697a570946094b084609290824082b0629042824192ba82b975a942b6b496b476b9a597a5ba75ba9275a9749697a597659265
private theorem box9517_12_gram11_checked : box9517_12_gram11.checkToFrom row9517Orientation.signs (fun _ => false) box9517_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box9517_12_gram11_run (by decide +kernel)

private def box9517_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_12_gram10_right.bind (run row9517Orientation.signs 14 0x421040b82184b062604242b6b49681966084b4a286b9a496a6958694))).map Grid.toRows)
private def box9517_12_gram12_run0 : Option (Grid 12) := box9517_12_gram12_run0Rows.map Grid.ofRows
private theorem box9517_12_gram12_run0_eq : (box9517_12_gram10_right.bind (run row9517Orientation.signs 14 0x421040b82184b062604242b6b49681966084b4a286b9a496a6958694)) = box9517_12_gram12_run0 := by decide +kernel

private theorem box9517_12_gram12_run : box9517_12_gram10_right.bind (run row9517Orientation.signs 14 0x421040b82184b062604242b6b49681966084b4a286b9a496a6958694) = box9517_12_gram12_run0 :=
  box9517_12_gram12_run0_eq

def box9517_12_gram12 : Tree 12 := .close 14 0x421040b82184b062604242b6b49681966084b4a286b9a496a6958694
private theorem box9517_12_gram12_checked : box9517_12_gram12.checkToFrom row9517Orientation.signs (fun _ => false) box9517_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box9517_12_gram12_run (by decide +kernel)

def box9517_12_gram10 : Tree 12 := .split 26 0x92ba75a997a575a9b9a597a5ba75ba9292ba75a997a5ba7575a997a575a997a5ba9275a997a575a997a575a982b697a5b2659265 6 9 (-108500462940775) box9517_12_gram11 box9517_12_gram12
private theorem box9517_12_gram10_checked : box9517_12_gram10.checkToFrom row9517Orientation.signs (fun _ => false) box9517_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box9517_12_gram10_run box9517_12_gram10_left_eq box9517_12_gram10_right_eq box9517_12_gram11_checked box9517_12_gram12_checked

private def box9517_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_12_gram9_right.bind (run row9517Orientation.signs 32 0x421040b8b496b9a521848174ba92b0929042824192ba90b742b6b4967496b9a597a5ba75b08481747083ba92b062904292ba87b982b975a9b48782b6749697a5ba7597657465b2659265))).map Grid.toRows)
private def box9517_12_gram13_run0 : Option (Grid 12) := box9517_12_gram13_run0Rows.map Grid.ofRows
private theorem box9517_12_gram13_run0_eq : (box9517_12_gram9_right.bind (run row9517Orientation.signs 32 0x421040b8b496b9a521848174ba92b0929042824192ba90b742b6b4967496b9a597a5ba75b08481747083ba92b062904292ba87b982b975a9b48782b6749697a5ba7597657465b2659265)) = box9517_12_gram13_run0 := by decide +kernel

private def box9517_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_12_gram13_run0.bind (run row9517Orientation.signs 5 0x421040b8b496b9a52184))).map Grid.toRows)
private def box9517_12_gram13_run32 : Option (Grid 12) := box9517_12_gram13_run32Rows.map Grid.ofRows
private theorem box9517_12_gram13_run32_eq : (box9517_12_gram13_run0.bind (run row9517Orientation.signs 5 0x421040b8b496b9a52184)) = box9517_12_gram13_run32 := by decide +kernel

private theorem box9517_12_gram13_run : box9517_12_gram9_right.bind (run row9517Orientation.signs 37 0x421040b8b496b9a521848174ba92b0929042824192ba90b742b6b4967496b9a597a5ba75b08481747083ba92b062904292ba87b982b975a9b48782b6749697a5ba7597657465b2659265) = box9517_12_gram13_run32 :=
  run_from_eq row9517Orientation.signs 32 5 0x421040b8b496b9a521848174ba92b0929042824192ba90b742b6b4967496b9a597a5ba75b08481747083ba92b062904292ba87b982b975a9b48782b6749697a5ba7597657465b2659265 box9517_12_gram13_run0_eq (box9517_12_gram13_run32_eq)

def box9517_12_gram13 : Tree 12 := .close 37 0x421040b8b496b9a521848174ba92b0929042824192ba90b742b6b4967496b9a597a5ba75b08481747083ba92b062904292ba87b982b975a9b48782b6749697a5ba7597657465b2659265
private theorem box9517_12_gram13_checked : box9517_12_gram13.checkToFrom row9517Orientation.signs (fun _ => false) box9517_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box9517_12_gram13_run (by decide +kernel)

def box9517_12_gram9 : Tree 12 := .split 6 0x75a997a575a997a575a99765 5 6 (82439796109199) box9517_12_gram10 box9517_12_gram13
private theorem box9517_12_gram9_checked : box9517_12_gram9.checkToFrom row9517Orientation.signs (fun _ => false) box9517_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box9517_12_gram9_run box9517_12_gram9_left_eq box9517_12_gram9_right_eq box9517_12_gram10_checked box9517_12_gram13_checked

private def box9517_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_12_gram8_right.bind (run row9517Orientation.signs 16 0x4083438240828042823121303210218482313210218482b6819686b986949164))).map Grid.toRows)
private def box9517_12_gram14_run0 : Option (Grid 12) := box9517_12_gram14_run0Rows.map Grid.ofRows
private theorem box9517_12_gram14_run0_eq : (box9517_12_gram8_right.bind (run row9517Orientation.signs 16 0x4083438240828042823121303210218482313210218482b6819686b986949164)) = box9517_12_gram14_run0 := by decide +kernel

private theorem box9517_12_gram14_run : box9517_12_gram8_right.bind (run row9517Orientation.signs 16 0x4083438240828042823121303210218482313210218482b6819686b986949164) = box9517_12_gram14_run0 :=
  box9517_12_gram14_run0_eq

def box9517_12_gram14 : Tree 12 := .close 16 0x4083438240828042823121303210218482313210218482b6819686b986949164
private theorem box9517_12_gram14_checked : box9517_12_gram14.checkToFrom row9517Orientation.signs (fun _ => false) box9517_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box9517_12_gram14_run (by decide +kernel)

def box9517_12_gram8 : Tree 12 := .split 1 0xb265 6 9 (-97379342164345) box9517_12_gram9 box9517_12_gram14
private theorem box9517_12_gram8_checked : box9517_12_gram8.checkToFrom row9517Orientation.signs (fun _ => false) box9517_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box9517_12_gram8_run box9517_12_gram8_left_eq box9517_12_gram8_right_eq box9517_12_gram9_checked box9517_12_gram14_checked

def box9517_12_gram6 : Tree 12 := .split 0 0x0 5 6 (63822584567619) box9517_12_gram7 box9517_12_gram8
private theorem box9517_12_gram6_checked : box9517_12_gram6.checkToFrom row9517Orientation.signs (fun _ => false) box9517_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box9517_12_gram6_run box9517_12_gram6_left_eq box9517_12_gram6_right_eq box9517_12_gram7_checked box9517_12_gram8_checked

private def box9517_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_12_gram5_right.bind (run row9517Orientation.signs 16 0x8231328082402130321082b642b6b4968196b4869684218486b982b681968694))).map Grid.toRows)
private def box9517_12_gram15_run0 : Option (Grid 12) := box9517_12_gram15_run0Rows.map Grid.ofRows
private theorem box9517_12_gram15_run0_eq : (box9517_12_gram5_right.bind (run row9517Orientation.signs 16 0x8231328082402130321082b642b6b4968196b4869684218486b982b681968694)) = box9517_12_gram15_run0 := by decide +kernel

private theorem box9517_12_gram15_run : box9517_12_gram5_right.bind (run row9517Orientation.signs 16 0x8231328082402130321082b642b6b4968196b4869684218486b982b681968694) = box9517_12_gram15_run0 :=
  box9517_12_gram15_run0_eq

def box9517_12_gram15 : Tree 12 := .close 16 0x8231328082402130321082b642b6b4968196b4869684218486b982b681968694
private theorem box9517_12_gram15_checked : box9517_12_gram15.checkToFrom row9517Orientation.signs (fun _ => false) box9517_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box9517_12_gram15_run (by decide +kernel)

def box9517_12_gram5 : Tree 12 := .split 9 0x4031438021404310b2656084814340314310 6 9 (-75137100611486) box9517_12_gram6 box9517_12_gram15
private theorem box9517_12_gram5_checked : box9517_12_gram5.checkToFrom row9517Orientation.signs (fun _ => false) box9517_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box9517_12_gram5_run box9517_12_gram5_left_eq box9517_12_gram5_right_eq box9517_12_gram6_checked box9517_12_gram15_checked

private def box9517_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_12_gram4_right.bind (run row9517Orientation.signs 32 0x82b62184865463545463536285403210b2a982b62184865463549254546353625062321082b6218460848654635482318540b2a982b6218486549254546353625062603185403240b2a982b68654635492548254546353625062603140314380854032402140b2a963549254546353625062635454635362403143803240635454635362403143803240608463545463536240314380324063545362634240313240321092ba54b697a5ba75b1848174437175614031438021404310b48774655164605240314310))).map Grid.toRows)
private def box9517_12_gram16_run0 : Option (Grid 12) := box9517_12_gram16_run0Rows.map Grid.ofRows
private theorem box9517_12_gram16_run0_eq : (box9517_12_gram4_right.bind (run row9517Orientation.signs 32 0x82b62184865463545463536285403210b2a982b62184865463549254546353625062321082b6218460848654635482318540b2a982b6218486549254546353625062603185403240b2a982b68654635492548254546353625062603140314380854032402140b2a963549254546353625062635454635362403143803240635454635362403143803240608463545463536240314380324063545362634240313240321092ba54b697a5ba75b1848174437175614031438021404310b48774655164605240314310)) = box9517_12_gram16_run0 := by decide +kernel

private def box9517_12_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_12_gram16_run0.bind (run row9517Orientation.signs 32 0x82b62184865463545463536285403210b2a982b62184865463549254546353625062321082b6218460848654635482318540b2a982b6218486549254546353625062603185403240b2a982b68654635492548254546353625062603140314380854032402140b2a96354925454635362506263545463536240314380324063545463536240314380))).map Grid.toRows)
private def box9517_12_gram16_run32 : Option (Grid 12) := box9517_12_gram16_run32Rows.map Grid.ofRows
private theorem box9517_12_gram16_run32_eq : (box9517_12_gram16_run0.bind (run row9517Orientation.signs 32 0x82b62184865463545463536285403210b2a982b62184865463549254546353625062321082b6218460848654635482318540b2a982b6218486549254546353625062603185403240b2a982b68654635492548254546353625062603140314380854032402140b2a96354925454635362506263545463536240314380324063545463536240314380)) = box9517_12_gram16_run32 := by decide +kernel

private def box9517_12_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_12_gram16_run32.bind (run row9517Orientation.signs 32 0x82b62184865463545463536285403210b2a982b62184865463549254546353625062321082b6218460848654635482318540b2a982b6218486549254546353625062603185403240))).map Grid.toRows)
private def box9517_12_gram16_run64 : Option (Grid 12) := box9517_12_gram16_run64Rows.map Grid.ofRows
private theorem box9517_12_gram16_run64_eq : (box9517_12_gram16_run32.bind (run row9517Orientation.signs 32 0x82b62184865463545463536285403210b2a982b62184865463549254546353625062321082b6218460848654635482318540b2a982b6218486549254546353625062603185403240)) = box9517_12_gram16_run64 := by decide +kernel

private def box9517_12_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_12_gram16_run64.bind (run row9517Orientation.signs 4 0x82b6218486546354))).map Grid.toRows)
private def box9517_12_gram16_run96 : Option (Grid 12) := box9517_12_gram16_run96Rows.map Grid.ofRows
private theorem box9517_12_gram16_run96_eq : (box9517_12_gram16_run64.bind (run row9517Orientation.signs 4 0x82b6218486546354)) = box9517_12_gram16_run96 := by decide +kernel

private theorem box9517_12_gram16_run : box9517_12_gram4_right.bind (run row9517Orientation.signs 100 0x82b62184865463545463536285403210b2a982b62184865463549254546353625062321082b6218460848654635482318540b2a982b6218486549254546353625062603185403240b2a982b68654635492548254546353625062603140314380854032402140b2a963549254546353625062635454635362403143803240635454635362403143803240608463545463536240314380324063545362634240313240321092ba54b697a5ba75b1848174437175614031438021404310b48774655164605240314310) = box9517_12_gram16_run96 :=
  run_from_eq row9517Orientation.signs 32 68 0x82b62184865463545463536285403210b2a982b62184865463549254546353625062321082b6218460848654635482318540b2a982b6218486549254546353625062603185403240b2a982b68654635492548254546353625062603140314380854032402140b2a963549254546353625062635454635362403143803240635454635362403143803240608463545463536240314380324063545362634240313240321092ba54b697a5ba75b1848174437175614031438021404310b48774655164605240314310 box9517_12_gram16_run0_eq (run_from_eq row9517Orientation.signs 32 36 0x82b62184865463545463536285403210b2a982b62184865463549254546353625062321082b6218460848654635482318540b2a982b6218486549254546353625062603185403240b2a982b68654635492548254546353625062603140314380854032402140b2a96354925454635362506263545463536240314380324063545463536240314380 box9517_12_gram16_run32_eq (run_from_eq row9517Orientation.signs 32 4 0x82b62184865463545463536285403210b2a982b62184865463549254546353625062321082b6218460848654635482318540b2a982b6218486549254546353625062603185403240 box9517_12_gram16_run64_eq (box9517_12_gram16_run96_eq)))

private def box9517_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_12_gram16_run96 0 0 6 9 (-75137100611486) false).map Grid.toRows)
private def box9517_12_gram16_left : Option (Grid 12) := box9517_12_gram16_leftRows.map Grid.ofRows
private theorem box9517_12_gram16_left_eq : splitChild? row9517Orientation.signs box9517_12_gram16_run96 0 0 6 9 (-75137100611486) false = box9517_12_gram16_left := by decide +kernel

private def box9517_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_12_gram16_run96 0 0 6 9 (-75137100611486) true).map Grid.toRows)
private def box9517_12_gram16_right : Option (Grid 12) := box9517_12_gram16_rightRows.map Grid.ofRows
private theorem box9517_12_gram16_right_eq : splitChild? row9517Orientation.signs box9517_12_gram16_run96 0 0 6 9 (-75137100611486) true = box9517_12_gram16_right := by decide +kernel

private def box9517_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_12_gram16_left.bind (run row9517Orientation.signs 32 0x40828042823140312130321082b642b621b686b5b1754365b265817486545463b163516353628540321075a965a985b6749697652184865463545463536250628231603185403210))).map Grid.toRows)
private def box9517_12_gram17_run0 : Option (Grid 12) := box9517_12_gram17_run0Rows.map Grid.ofRows
private theorem box9517_12_gram17_run0_eq : (box9517_12_gram16_left.bind (run row9517Orientation.signs 32 0x40828042823140312130321082b642b621b686b5b1754365b265817486545463b163516353628540321075a965a985b6749697652184865463545463536250628231603185403210)) = box9517_12_gram17_run0 := by decide +kernel

private def box9517_12_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_12_gram17_run0.bind (run row9517Orientation.signs 4 0x4082804282314031))).map Grid.toRows)
private def box9517_12_gram17_run32 : Option (Grid 12) := box9517_12_gram17_run32Rows.map Grid.ofRows
private theorem box9517_12_gram17_run32_eq : (box9517_12_gram17_run0.bind (run row9517Orientation.signs 4 0x4082804282314031)) = box9517_12_gram17_run32 := by decide +kernel

private theorem box9517_12_gram17_run : box9517_12_gram16_left.bind (run row9517Orientation.signs 36 0x40828042823140312130321082b642b621b686b5b1754365b265817486545463b163516353628540321075a965a985b6749697652184865463545463536250628231603185403210) = box9517_12_gram17_run32 :=
  run_from_eq row9517Orientation.signs 32 4 0x40828042823140312130321082b642b621b686b5b1754365b265817486545463b163516353628540321075a965a985b6749697652184865463545463536250628231603185403210 box9517_12_gram17_run0_eq (box9517_12_gram17_run32_eq)

def box9517_12_gram17 : Tree 12 := .close 36 0x40828042823140312130321082b642b621b686b5b1754365b265817486545463b163516353628540321075a965a985b6749697652184865463545463536250628231603185403210
private theorem box9517_12_gram17_checked : box9517_12_gram17.checkToFrom row9517Orientation.signs (fun _ => false) box9517_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box9517_12_gram17_run (by decide +kernel)

private def box9517_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_12_gram16_right.bind (run row9517Orientation.signs 12 0x40b8b496b096b486908696846084b062904186b986949164))).map Grid.toRows)
private def box9517_12_gram18_run0 : Option (Grid 12) := box9517_12_gram18_run0Rows.map Grid.ofRows
private theorem box9517_12_gram18_run0_eq : (box9517_12_gram16_right.bind (run row9517Orientation.signs 12 0x40b8b496b096b486908696846084b062904186b986949164)) = box9517_12_gram18_run0 := by decide +kernel

private theorem box9517_12_gram18_run : box9517_12_gram16_right.bind (run row9517Orientation.signs 12 0x40b8b496b096b486908696846084b062904186b986949164) = box9517_12_gram18_run0 :=
  box9517_12_gram18_run0_eq

def box9517_12_gram18 : Tree 12 := .close 12 0x40b8b496b096b486908696846084b062904186b986949164
private theorem box9517_12_gram18_checked : box9517_12_gram18.checkToFrom row9517Orientation.signs (fun _ => false) box9517_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box9517_12_gram18_run (by decide +kernel)

def box9517_12_gram16 : Tree 12 := .split 100 0x82b62184865463545463536285403210b2a982b62184865463549254546353625062321082b6218460848654635482318540b2a982b6218486549254546353625062603185403240b2a982b68654635492548254546353625062603140314380854032402140b2a963549254546353625062635454635362403143803240635454635362403143803240608463545463536240314380324063545362634240313240321092ba54b697a5ba75b1848174437175614031438021404310b48774655164605240314310 6 9 (-75137100611486) box9517_12_gram17 box9517_12_gram18
private theorem box9517_12_gram16_checked : box9517_12_gram16.checkToFrom row9517Orientation.signs (fun _ => false) box9517_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box9517_12_gram16_run box9517_12_gram16_left_eq box9517_12_gram16_right_eq box9517_12_gram17_checked box9517_12_gram18_checked

def box9517_12_gram4 : Tree 12 := .split 21 0x4031438043104031438043104031438043104031438043104031438043104031438065a9869440314380 5 6 (101057007650780) box9517_12_gram5 box9517_12_gram16
private theorem box9517_12_gram4_checked : box9517_12_gram4.checkToFrom row9517Orientation.signs (fun _ => false) box9517_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box9517_12_gram4_run box9517_12_gram4_left_eq box9517_12_gram4_right_eq box9517_12_gram5_checked box9517_12_gram16_checked

def box9517_12_gram0 : Tree 12 := .split 1 0x5042 6 9 (-119621583717204) box9517_12_gram1 box9517_12_gram4
private theorem box9517_12_gram0_checked : box9517_12_gram0.checkToFrom row9517Orientation.signs (fun _ => false) box9517_12_start = true :=
  Tree.checkToFrom_split_eq box9517_12_gram0_run box9517_12_gram0_left_eq box9517_12_gram0_right_eq box9517_12_gram1_checked box9517_12_gram4_checked

def box9517_12 : CoherenceTree 12 := .box box9517_12_gram0

theorem box9517_12_checked : box9517_12.withAngles row9517Pattern row9517Orientation.signs row9517Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9517Pattern) (s := row9517Orientation.signs) (cuts := row9517Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box9517_12_gram0)
    box9517_12_start_eq box9517_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

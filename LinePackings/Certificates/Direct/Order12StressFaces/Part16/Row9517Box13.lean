module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9517Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9517Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9517 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9517_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9517Pattern row9517Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box9517_13_start : Option (Grid 12) := box9517_13_startRows.map Grid.ofRows
private theorem box9517_13_start_eq : (some (angleStart row9517Pattern row9517Cuts (208590549928640, 208959985835573))) = box9517_13_start := by decide +kernel

private def box9517_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_13_start.bind (run row9517Orientation.signs 1 0x5042))).map Grid.toRows)
private def box9517_13_gram0_run0 : Option (Grid 12) := box9517_13_gram0_run0Rows.map Grid.ofRows
private theorem box9517_13_gram0_run0_eq : (box9517_13_start.bind (run row9517Orientation.signs 1 0x5042)) = box9517_13_gram0_run0 := by decide +kernel

private theorem box9517_13_gram0_run : box9517_13_start.bind (run row9517Orientation.signs 1 0x5042) = box9517_13_gram0_run0 :=
  box9517_13_gram0_run0_eq

private def box9517_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_13_gram0_run0 0 0 6 9 (-120321873988821) false).map Grid.toRows)
private def box9517_13_gram0_left : Option (Grid 12) := box9517_13_gram0_leftRows.map Grid.ofRows
private theorem box9517_13_gram0_left_eq : splitChild? row9517Orientation.signs box9517_13_gram0_run0 0 0 6 9 (-120321873988821) false = box9517_13_gram0_left := by decide +kernel

private def box9517_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_13_gram0_run0 0 0 6 9 (-120321873988821) true).map Grid.toRows)
private def box9517_13_gram0_right : Option (Grid 12) := box9517_13_gram0_rightRows.map Grid.ofRows
private theorem box9517_13_gram0_right_eq : splitChild? row9517Orientation.signs box9517_13_gram0_run0 0 0 6 9 (-120321873988821) true = box9517_13_gram0_right := by decide +kernel

private def box9517_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_13_gram0_left.bind (run row9517Orientation.signs 12 0x40314380431075a997a54031438086b975a997b640314380))).map Grid.toRows)
private def box9517_13_gram1_run0 : Option (Grid 12) := box9517_13_gram1_run0Rows.map Grid.ofRows
private theorem box9517_13_gram1_run0_eq : (box9517_13_gram0_left.bind (run row9517Orientation.signs 12 0x40314380431075a997a54031438086b975a997b640314380)) = box9517_13_gram1_run0 := by decide +kernel

private theorem box9517_13_gram1_run : box9517_13_gram0_left.bind (run row9517Orientation.signs 12 0x40314380431075a997a54031438086b975a997b640314380) = box9517_13_gram1_run0 :=
  box9517_13_gram1_run0_eq

private def box9517_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_13_gram1_run0 0 0 5 6 (74495912234013) false).map Grid.toRows)
private def box9517_13_gram1_left : Option (Grid 12) := box9517_13_gram1_leftRows.map Grid.ofRows
private theorem box9517_13_gram1_left_eq : splitChild? row9517Orientation.signs box9517_13_gram1_run0 0 0 5 6 (74495912234013) false = box9517_13_gram1_left := by decide +kernel

private def box9517_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_13_gram1_run0 0 0 5 6 (74495912234013) true).map Grid.toRows)
private def box9517_13_gram1_right : Option (Grid 12) := box9517_13_gram1_rightRows.map Grid.ofRows
private theorem box9517_13_gram1_right_eq : splitChild? row9517Orientation.signs box9517_13_gram1_run0 0 0 5 6 (74495912234013) true = box9517_13_gram1_right := by decide +kernel

private def box9517_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_13_gram1_left.bind (run row9517Orientation.signs 32 0x908290424031438092ba82b990b7b9a597a5ba75b26592659864708396b265b2ba92b06275a997a59765b2659265608487b365b24031431092ba75a997a5ba75b2659042403143804310))).map Grid.toRows)
private def box9517_13_gram2_run0 : Option (Grid 12) := box9517_13_gram2_run0Rows.map Grid.ofRows
private theorem box9517_13_gram2_run0_eq : (box9517_13_gram1_left.bind (run row9517Orientation.signs 32 0x908290424031438092ba82b990b7b9a597a5ba75b26592659864708396b265b2ba92b06275a997a59765b2659265608487b365b24031431092ba75a997a5ba75b2659042403143804310)) = box9517_13_gram2_run0 := by decide +kernel

private def box9517_13_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_13_gram2_run0.bind (run row9517Orientation.signs 5 0x908290424031438092ba))).map Grid.toRows)
private def box9517_13_gram2_run32 : Option (Grid 12) := box9517_13_gram2_run32Rows.map Grid.ofRows
private theorem box9517_13_gram2_run32_eq : (box9517_13_gram2_run0.bind (run row9517Orientation.signs 5 0x908290424031438092ba)) = box9517_13_gram2_run32 := by decide +kernel

private theorem box9517_13_gram2_run : box9517_13_gram1_left.bind (run row9517Orientation.signs 37 0x908290424031438092ba82b990b7b9a597a5ba75b26592659864708396b265b2ba92b06275a997a59765b2659265608487b365b24031431092ba75a997a5ba75b2659042403143804310) = box9517_13_gram2_run32 :=
  run_from_eq row9517Orientation.signs 32 5 0x908290424031438092ba82b990b7b9a597a5ba75b26592659864708396b265b2ba92b06275a997a59765b2659265608487b365b24031431092ba75a997a5ba75b2659042403143804310 box9517_13_gram2_run0_eq (box9517_13_gram2_run32_eq)

def box9517_13_gram2 : Tree 12 := .close 37 0x908290424031438092ba82b990b7b9a597a5ba75b26592659864708396b265b2ba92b06275a997a59765b2659265608487b365b24031431092ba75a997a5ba75b2659042403143804310
private theorem box9517_13_gram2_checked : box9517_13_gram2.checkToFrom row9517Orientation.signs (fun _ => false) box9517_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box9517_13_gram2_run (by decide +kernel)

private def box9517_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_13_gram1_right.bind (run row9517Orientation.signs 4 0x97a575a997a59765))).map Grid.toRows)
private def box9517_13_gram3_run0 : Option (Grid 12) := box9517_13_gram3_run0Rows.map Grid.ofRows
private theorem box9517_13_gram3_run0_eq : (box9517_13_gram1_right.bind (run row9517Orientation.signs 4 0x97a575a997a59765)) = box9517_13_gram3_run0 := by decide +kernel

private theorem box9517_13_gram3_run : box9517_13_gram1_right.bind (run row9517Orientation.signs 4 0x97a575a997a59765) = box9517_13_gram3_run0 :=
  box9517_13_gram3_run0_eq

def box9517_13_gram3 : Tree 12 := .close 4 0x97a575a997a59765
private theorem box9517_13_gram3_checked : box9517_13_gram3.checkToFrom row9517Orientation.signs (fun _ => false) box9517_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box9517_13_gram3_run (by decide +kernel)

def box9517_13_gram1 : Tree 12 := .split 12 0x40314380431075a997a54031438086b975a997b640314380 5 6 (74495912234013) box9517_13_gram2 box9517_13_gram3
private theorem box9517_13_gram1_checked : box9517_13_gram1.checkToFrom row9517Orientation.signs (fun _ => false) box9517_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box9517_13_gram1_run box9517_13_gram1_left_eq box9517_13_gram1_right_eq box9517_13_gram2_checked box9517_13_gram3_checked

private def box9517_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_13_gram0_right.bind (run row9517Orientation.signs 24 0x403143804310403143804310403143804310403143804310403143804310403143804310403143804031438065a98694))).map Grid.toRows)
private def box9517_13_gram4_run0 : Option (Grid 12) := box9517_13_gram4_run0Rows.map Grid.ofRows
private theorem box9517_13_gram4_run0_eq : (box9517_13_gram0_right.bind (run row9517Orientation.signs 24 0x403143804310403143804310403143804310403143804310403143804310403143804310403143804031438065a98694)) = box9517_13_gram4_run0 := by decide +kernel

private theorem box9517_13_gram4_run : box9517_13_gram0_right.bind (run row9517Orientation.signs 24 0x403143804310403143804310403143804310403143804310403143804310403143804310403143804031438065a98694) = box9517_13_gram4_run0 :=
  box9517_13_gram4_run0_eq

private def box9517_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_13_gram4_run0 0 0 5 6 (100891353318954) false).map Grid.toRows)
private def box9517_13_gram4_left : Option (Grid 12) := box9517_13_gram4_leftRows.map Grid.ofRows
private theorem box9517_13_gram4_left_eq : splitChild? row9517Orientation.signs box9517_13_gram4_run0 0 0 5 6 (100891353318954) false = box9517_13_gram4_left := by decide +kernel

private def box9517_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_13_gram4_run0 0 0 5 6 (100891353318954) true).map Grid.toRows)
private def box9517_13_gram4_right : Option (Grid 12) := box9517_13_gram4_rightRows.map Grid.ofRows
private theorem box9517_13_gram4_right_eq : splitChild? row9517Orientation.signs box9517_13_gram4_run0 0 0 5 6 (100891353318954) true = box9517_13_gram4_right := by decide +kernel

private def box9517_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_13_gram4_left.bind (run row9517Orientation.signs 8 0x403121404310b2658143403143804310))).map Grid.toRows)
private def box9517_13_gram5_run0 : Option (Grid 12) := box9517_13_gram5_run0Rows.map Grid.ofRows
private theorem box9517_13_gram5_run0_eq : (box9517_13_gram4_left.bind (run row9517Orientation.signs 8 0x403121404310b2658143403143804310)) = box9517_13_gram5_run0 := by decide +kernel

private theorem box9517_13_gram5_run : box9517_13_gram4_left.bind (run row9517Orientation.signs 8 0x403121404310b2658143403143804310) = box9517_13_gram5_run0 :=
  box9517_13_gram5_run0_eq

private def box9517_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_13_gram5_run0 0 0 6 9 (-76002818065445) false).map Grid.toRows)
private def box9517_13_gram5_left : Option (Grid 12) := box9517_13_gram5_leftRows.map Grid.ofRows
private theorem box9517_13_gram5_left_eq : splitChild? row9517Orientation.signs box9517_13_gram5_run0 0 0 6 9 (-76002818065445) false = box9517_13_gram5_left := by decide +kernel

private def box9517_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_13_gram5_run0 0 0 6 9 (-76002818065445) true).map Grid.toRows)
private def box9517_13_gram5_right : Option (Grid 12) := box9517_13_gram5_rightRows.map Grid.ofRows
private theorem box9517_13_gram5_right_eq : splitChild? row9517Orientation.signs box9517_13_gram5_run0 0 0 6 9 (-76002818065445) true = box9517_13_gram5_right := by decide +kernel

private theorem box9517_13_gram6_run : box9517_13_gram5_left.bind (run row9517Orientation.signs 0 0x0) = box9517_13_gram5_left :=
  run_from_zero row9517Orientation.signs 0 box9517_13_gram5_left

private def box9517_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_13_gram5_left 0 0 5 6 (64286822710641) false).map Grid.toRows)
private def box9517_13_gram6_left : Option (Grid 12) := box9517_13_gram6_leftRows.map Grid.ofRows
private theorem box9517_13_gram6_left_eq : splitChild? row9517Orientation.signs box9517_13_gram5_left 0 0 5 6 (64286822710641) false = box9517_13_gram6_left := by decide +kernel

private def box9517_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_13_gram5_left 0 0 5 6 (64286822710641) true).map Grid.toRows)
private def box9517_13_gram6_right : Option (Grid 12) := box9517_13_gram6_rightRows.map Grid.ofRows
private theorem box9517_13_gram6_right_eq : splitChild? row9517Orientation.signs box9517_13_gram5_left 0 0 5 6 (64286822710641) true = box9517_13_gram6_right := by decide +kernel

private def box9517_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_13_gram6_left.bind (run row9517Orientation.signs 1 0xb652))).map Grid.toRows)
private def box9517_13_gram7_run0 : Option (Grid 12) := box9517_13_gram7_run0Rows.map Grid.ofRows
private theorem box9517_13_gram7_run0_eq : (box9517_13_gram6_left.bind (run row9517Orientation.signs 1 0xb652)) = box9517_13_gram7_run0 := by decide +kernel

private theorem box9517_13_gram7_run : box9517_13_gram6_left.bind (run row9517Orientation.signs 1 0xb652) = box9517_13_gram7_run0 :=
  box9517_13_gram7_run0_eq

def box9517_13_gram7 : Tree 12 := .close 1 0xb652
private theorem box9517_13_gram7_checked : box9517_13_gram7.checkToFrom row9517Orientation.signs (fun _ => false) box9517_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box9517_13_gram7_run (by decide +kernel)

private def box9517_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_13_gram6_right.bind (run row9517Orientation.signs 3 0xb4877465b265))).map Grid.toRows)
private def box9517_13_gram8_run0 : Option (Grid 12) := box9517_13_gram8_run0Rows.map Grid.ofRows
private theorem box9517_13_gram8_run0_eq : (box9517_13_gram6_right.bind (run row9517Orientation.signs 3 0xb4877465b265)) = box9517_13_gram8_run0 := by decide +kernel

private theorem box9517_13_gram8_run : box9517_13_gram6_right.bind (run row9517Orientation.signs 3 0xb4877465b265) = box9517_13_gram8_run0 :=
  box9517_13_gram8_run0_eq

private def box9517_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_13_gram8_run0 0 0 6 9 (-98162346027133) false).map Grid.toRows)
private def box9517_13_gram8_left : Option (Grid 12) := box9517_13_gram8_leftRows.map Grid.ofRows
private theorem box9517_13_gram8_left_eq : splitChild? row9517Orientation.signs box9517_13_gram8_run0 0 0 6 9 (-98162346027133) false = box9517_13_gram8_left := by decide +kernel

private def box9517_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_13_gram8_run0 0 0 6 9 (-98162346027133) true).map Grid.toRows)
private def box9517_13_gram8_right : Option (Grid 12) := box9517_13_gram8_rightRows.map Grid.ofRows
private theorem box9517_13_gram8_right_eq : splitChild? row9517Orientation.signs box9517_13_gram8_run0 0 0 6 9 (-98162346027133) true = box9517_13_gram8_right := by decide +kernel

private def box9517_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_13_gram8_left.bind (run row9517Orientation.signs 4 0x75a997a575a99765))).map Grid.toRows)
private def box9517_13_gram9_run0 : Option (Grid 12) := box9517_13_gram9_run0Rows.map Grid.ofRows
private theorem box9517_13_gram9_run0_eq : (box9517_13_gram8_left.bind (run row9517Orientation.signs 4 0x75a997a575a99765)) = box9517_13_gram9_run0 := by decide +kernel

private theorem box9517_13_gram9_run : box9517_13_gram8_left.bind (run row9517Orientation.signs 4 0x75a997a575a99765) = box9517_13_gram9_run0 :=
  box9517_13_gram9_run0_eq

private def box9517_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_13_gram9_run0 0 0 5 6 (82589088014797) false).map Grid.toRows)
private def box9517_13_gram9_left : Option (Grid 12) := box9517_13_gram9_leftRows.map Grid.ofRows
private theorem box9517_13_gram9_left_eq : splitChild? row9517Orientation.signs box9517_13_gram9_run0 0 0 5 6 (82589088014797) false = box9517_13_gram9_left := by decide +kernel

private def box9517_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_13_gram9_run0 0 0 5 6 (82589088014797) true).map Grid.toRows)
private def box9517_13_gram9_right : Option (Grid 12) := box9517_13_gram9_rightRows.map Grid.ofRows
private theorem box9517_13_gram9_right_eq : splitChild? row9517Orientation.signs box9517_13_gram9_run0 0 0 5 6 (82589088014797) true = box9517_13_gram9_right := by decide +kernel

private def box9517_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_13_gram9_left.bind (run row9517Orientation.signs 13 0xb9a5ba9292baba7575a997a5ba9275a9b05282b697a5b2659265))).map Grid.toRows)
private def box9517_13_gram10_run0 : Option (Grid 12) := box9517_13_gram10_run0Rows.map Grid.ofRows
private theorem box9517_13_gram10_run0_eq : (box9517_13_gram9_left.bind (run row9517Orientation.signs 13 0xb9a5ba9292baba7575a997a5ba9275a9b05282b697a5b2659265)) = box9517_13_gram10_run0 := by decide +kernel

private theorem box9517_13_gram10_run : box9517_13_gram9_left.bind (run row9517Orientation.signs 13 0xb9a5ba9292baba7575a997a5ba9275a9b05282b697a5b2659265) = box9517_13_gram10_run0 :=
  box9517_13_gram10_run0_eq

private def box9517_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_13_gram10_run0 0 0 6 9 (-109242110007977) false).map Grid.toRows)
private def box9517_13_gram10_left : Option (Grid 12) := box9517_13_gram10_leftRows.map Grid.ofRows
private theorem box9517_13_gram10_left_eq : splitChild? row9517Orientation.signs box9517_13_gram10_run0 0 0 6 9 (-109242110007977) false = box9517_13_gram10_left := by decide +kernel

private def box9517_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_13_gram10_run0 0 0 6 9 (-109242110007977) true).map Grid.toRows)
private def box9517_13_gram10_right : Option (Grid 12) := box9517_13_gram10_rightRows.map Grid.ofRows
private theorem box9517_13_gram10_right_eq : splitChild? row9517Orientation.signs box9517_13_gram10_run0 0 0 6 9 (-109242110007977) true = box9517_13_gram10_right := by decide +kernel

private def box9517_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_13_gram10_left.bind (run row9517Orientation.signs 32 0x60977096907660b597a570946094b084b09250929082408290425042824192ba82b975a990b742b6b496b9a597a5ba75b084b4a2ba92b092904275a9b496a496749697a5a69597659265))).map Grid.toRows)
private def box9517_13_gram11_run0 : Option (Grid 12) := box9517_13_gram11_run0Rows.map Grid.ofRows
private theorem box9517_13_gram11_run0_eq : (box9517_13_gram10_left.bind (run row9517Orientation.signs 32 0x60977096907660b597a570946094b084b09250929082408290425042824192ba82b975a990b742b6b496b9a597a5ba75b084b4a2ba92b092904275a9b496a496749697a5a69597659265)) = box9517_13_gram11_run0 := by decide +kernel

private def box9517_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_13_gram11_run0.bind (run row9517Orientation.signs 5 0x60977096907660b597a5))).map Grid.toRows)
private def box9517_13_gram11_run32 : Option (Grid 12) := box9517_13_gram11_run32Rows.map Grid.ofRows
private theorem box9517_13_gram11_run32_eq : (box9517_13_gram11_run0.bind (run row9517Orientation.signs 5 0x60977096907660b597a5)) = box9517_13_gram11_run32 := by decide +kernel

private theorem box9517_13_gram11_run : box9517_13_gram10_left.bind (run row9517Orientation.signs 37 0x60977096907660b597a570946094b084b09250929082408290425042824192ba82b975a990b742b6b496b9a597a5ba75b084b4a2ba92b092904275a9b496a496749697a5a69597659265) = box9517_13_gram11_run32 :=
  run_from_eq row9517Orientation.signs 32 5 0x60977096907660b597a570946094b084b09250929082408290425042824192ba82b975a990b742b6b496b9a597a5ba75b084b4a2ba92b092904275a9b496a496749697a5a69597659265 box9517_13_gram11_run0_eq (box9517_13_gram11_run32_eq)

def box9517_13_gram11 : Tree 12 := .close 37 0x60977096907660b597a570946094b084b09250929082408290425042824192ba82b975a990b742b6b496b9a597a5ba75b084b4a2ba92b092904275a9b496a496749697a5a69597659265
private theorem box9517_13_gram11_checked : box9517_13_gram11.checkToFrom row9517Orientation.signs (fun _ => false) box9517_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box9517_13_gram11_run (by decide +kernel)

private def box9517_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_13_gram10_right.bind (run row9517Orientation.signs 11 0x421040b82184b06281966084604286b942b6b4968694))).map Grid.toRows)
private def box9517_13_gram12_run0 : Option (Grid 12) := box9517_13_gram12_run0Rows.map Grid.ofRows
private theorem box9517_13_gram12_run0_eq : (box9517_13_gram10_right.bind (run row9517Orientation.signs 11 0x421040b82184b06281966084604286b942b6b4968694)) = box9517_13_gram12_run0 := by decide +kernel

private theorem box9517_13_gram12_run : box9517_13_gram10_right.bind (run row9517Orientation.signs 11 0x421040b82184b06281966084604286b942b6b4968694) = box9517_13_gram12_run0 :=
  box9517_13_gram12_run0_eq

def box9517_13_gram12 : Tree 12 := .close 11 0x421040b82184b06281966084604286b942b6b4968694
private theorem box9517_13_gram12_checked : box9517_13_gram12.checkToFrom row9517Orientation.signs (fun _ => false) box9517_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box9517_13_gram12_run (by decide +kernel)

def box9517_13_gram10 : Tree 12 := .split 13 0xb9a5ba9292baba7575a997a5ba9275a9b05282b697a5b2659265 6 9 (-109242110007977) box9517_13_gram11 box9517_13_gram12
private theorem box9517_13_gram10_checked : box9517_13_gram10.checkToFrom row9517Orientation.signs (fun _ => false) box9517_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box9517_13_gram10_run box9517_13_gram10_left_eq box9517_13_gram10_right_eq box9517_13_gram11_checked box9517_13_gram12_checked

private def box9517_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_13_gram9_right.bind (run row9517Orientation.signs 32 0x421040b8b496b9a5ba7521848174ba92b092b0529042824192ba82b975a942b6b4967496b9a597a5ba758174ba9275a9b48782b6749697a597657465b2659265))).map Grid.toRows)
private def box9517_13_gram13_run0 : Option (Grid 12) := box9517_13_gram13_run0Rows.map Grid.ofRows
private theorem box9517_13_gram13_run0_eq : (box9517_13_gram9_right.bind (run row9517Orientation.signs 32 0x421040b8b496b9a5ba7521848174ba92b092b0529042824192ba82b975a942b6b4967496b9a597a5ba758174ba9275a9b48782b6749697a597657465b2659265)) = box9517_13_gram13_run0 := by decide +kernel

private theorem box9517_13_gram13_run : box9517_13_gram9_right.bind (run row9517Orientation.signs 32 0x421040b8b496b9a5ba7521848174ba92b092b0529042824192ba82b975a942b6b4967496b9a597a5ba758174ba9275a9b48782b6749697a597657465b2659265) = box9517_13_gram13_run0 :=
  box9517_13_gram13_run0_eq

def box9517_13_gram13 : Tree 12 := .close 32 0x421040b8b496b9a5ba7521848174ba92b092b0529042824192ba82b975a942b6b4967496b9a597a5ba758174ba9275a9b48782b6749697a597657465b2659265
private theorem box9517_13_gram13_checked : box9517_13_gram13.checkToFrom row9517Orientation.signs (fun _ => false) box9517_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box9517_13_gram13_run (by decide +kernel)

def box9517_13_gram9 : Tree 12 := .split 4 0x75a997a575a99765 5 6 (82589088014797) box9517_13_gram10 box9517_13_gram13
private theorem box9517_13_gram9_checked : box9517_13_gram9.checkToFrom row9517Orientation.signs (fun _ => false) box9517_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box9517_13_gram9_run box9517_13_gram9_left_eq box9517_13_gram9_right_eq box9517_13_gram10_checked box9517_13_gram13_checked

private def box9517_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_13_gram8_right.bind (run row9517Orientation.signs 21 0x804240314380428082404310421021844082823121303210218482313210218482b6819686b986949164))).map Grid.toRows)
private def box9517_13_gram14_run0 : Option (Grid 12) := box9517_13_gram14_run0Rows.map Grid.ofRows
private theorem box9517_13_gram14_run0_eq : (box9517_13_gram8_right.bind (run row9517Orientation.signs 21 0x804240314380428082404310421021844082823121303210218482313210218482b6819686b986949164)) = box9517_13_gram14_run0 := by decide +kernel

private theorem box9517_13_gram14_run : box9517_13_gram8_right.bind (run row9517Orientation.signs 21 0x804240314380428082404310421021844082823121303210218482313210218482b6819686b986949164) = box9517_13_gram14_run0 :=
  box9517_13_gram14_run0_eq

def box9517_13_gram14 : Tree 12 := .close 21 0x804240314380428082404310421021844082823121303210218482313210218482b6819686b986949164
private theorem box9517_13_gram14_checked : box9517_13_gram14.checkToFrom row9517Orientation.signs (fun _ => false) box9517_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box9517_13_gram14_run (by decide +kernel)

def box9517_13_gram8 : Tree 12 := .split 3 0xb4877465b265 6 9 (-98162346027133) box9517_13_gram9 box9517_13_gram14
private theorem box9517_13_gram8_checked : box9517_13_gram8.checkToFrom row9517Orientation.signs (fun _ => false) box9517_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box9517_13_gram8_run box9517_13_gram8_left_eq box9517_13_gram8_right_eq box9517_13_gram9_checked box9517_13_gram14_checked

def box9517_13_gram6 : Tree 12 := .split 0 0x0 5 6 (64286822710641) box9517_13_gram7 box9517_13_gram8
private theorem box9517_13_gram6_checked : box9517_13_gram6.checkToFrom row9517Orientation.signs (fun _ => false) box9517_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box9517_13_gram6_run box9517_13_gram6_left_eq box9517_13_gram6_right_eq box9517_13_gram7_checked box9517_13_gram8_checked

private def box9517_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_13_gram5_right.bind (run row9517Orientation.signs 20 0x4082804282312130321082b642b6b4968196b4869186968461842184986486b982b6819686949164))).map Grid.toRows)
private def box9517_13_gram15_run0 : Option (Grid 12) := box9517_13_gram15_run0Rows.map Grid.ofRows
private theorem box9517_13_gram15_run0_eq : (box9517_13_gram5_right.bind (run row9517Orientation.signs 20 0x4082804282312130321082b642b6b4968196b4869186968461842184986486b982b6819686949164)) = box9517_13_gram15_run0 := by decide +kernel

private theorem box9517_13_gram15_run : box9517_13_gram5_right.bind (run row9517Orientation.signs 20 0x4082804282312130321082b642b6b4968196b4869186968461842184986486b982b6819686949164) = box9517_13_gram15_run0 :=
  box9517_13_gram15_run0_eq

def box9517_13_gram15 : Tree 12 := .close 20 0x4082804282312130321082b642b6b4968196b4869186968461842184986486b982b6819686949164
private theorem box9517_13_gram15_checked : box9517_13_gram15.checkToFrom row9517Orientation.signs (fun _ => false) box9517_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box9517_13_gram15_run (by decide +kernel)

def box9517_13_gram5 : Tree 12 := .split 8 0x403121404310b2658143403143804310 6 9 (-76002818065445) box9517_13_gram6 box9517_13_gram15
private theorem box9517_13_gram5_checked : box9517_13_gram5.checkToFrom row9517Orientation.signs (fun _ => false) box9517_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box9517_13_gram5_run box9517_13_gram5_left_eq box9517_13_gram5_right_eq box9517_13_gram6_checked box9517_13_gram15_checked

private def box9517_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_13_gram4_right.bind (run row9517Orientation.signs 32 0x8430431040b8b0626031b2a9635492545463536243803240635454635362403143803240b0756354708354635362876463545463536240314380324063545362634240313240321092ba54b6ba7543717561403121404310b4877465516460524380))).map Grid.toRows)
private def box9517_13_gram16_run0 : Option (Grid 12) := box9517_13_gram16_run0Rows.map Grid.ofRows
private theorem box9517_13_gram16_run0_eq : (box9517_13_gram4_right.bind (run row9517Orientation.signs 32 0x8430431040b8b0626031b2a9635492545463536243803240635454635362403143803240b0756354708354635362876463545463536240314380324063545362634240313240321092ba54b6ba7543717561403121404310b4877465516460524380)) = box9517_13_gram16_run0 := by decide +kernel

private def box9517_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_13_gram16_run0.bind (run row9517Orientation.signs 17 0x8430431040b8b0626031b2a963549254546353624380324063545463536240314380))).map Grid.toRows)
private def box9517_13_gram16_run32 : Option (Grid 12) := box9517_13_gram16_run32Rows.map Grid.ofRows
private theorem box9517_13_gram16_run32_eq : (box9517_13_gram16_run0.bind (run row9517Orientation.signs 17 0x8430431040b8b0626031b2a963549254546353624380324063545463536240314380)) = box9517_13_gram16_run32 := by decide +kernel

private theorem box9517_13_gram16_run : box9517_13_gram4_right.bind (run row9517Orientation.signs 49 0x8430431040b8b0626031b2a9635492545463536243803240635454635362403143803240b0756354708354635362876463545463536240314380324063545362634240313240321092ba54b6ba7543717561403121404310b4877465516460524380) = box9517_13_gram16_run32 :=
  run_from_eq row9517Orientation.signs 32 17 0x8430431040b8b0626031b2a9635492545463536243803240635454635362403143803240b0756354708354635362876463545463536240314380324063545362634240313240321092ba54b6ba7543717561403121404310b4877465516460524380 box9517_13_gram16_run0_eq (box9517_13_gram16_run32_eq)

def box9517_13_gram16 : Tree 12 := .close 49 0x8430431040b8b0626031b2a9635492545463536243803240635454635362403143803240b0756354708354635362876463545463536240314380324063545362634240313240321092ba54b6ba7543717561403121404310b4877465516460524380
private theorem box9517_13_gram16_checked : box9517_13_gram16.checkToFrom row9517Orientation.signs (fun _ => false) box9517_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box9517_13_gram16_run (by decide +kernel)

def box9517_13_gram4 : Tree 12 := .split 24 0x403143804310403143804310403143804310403143804310403143804310403143804310403143804031438065a98694 5 6 (100891353318954) box9517_13_gram5 box9517_13_gram16
private theorem box9517_13_gram4_checked : box9517_13_gram4.checkToFrom row9517Orientation.signs (fun _ => false) box9517_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box9517_13_gram4_run box9517_13_gram4_left_eq box9517_13_gram4_right_eq box9517_13_gram5_checked box9517_13_gram16_checked

def box9517_13_gram0 : Tree 12 := .split 1 0x5042 6 9 (-120321873988821) box9517_13_gram1 box9517_13_gram4
private theorem box9517_13_gram0_checked : box9517_13_gram0.checkToFrom row9517Orientation.signs (fun _ => false) box9517_13_start = true :=
  Tree.checkToFrom_split_eq box9517_13_gram0_run box9517_13_gram0_left_eq box9517_13_gram0_right_eq box9517_13_gram1_checked box9517_13_gram4_checked

def box9517_13 : CoherenceTree 12 := .box box9517_13_gram0

theorem box9517_13_checked : box9517_13.withAngles row9517Pattern row9517Orientation.signs row9517Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9517Pattern) (s := row9517Orientation.signs) (cuts := row9517Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box9517_13_gram0)
    box9517_13_start_eq box9517_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

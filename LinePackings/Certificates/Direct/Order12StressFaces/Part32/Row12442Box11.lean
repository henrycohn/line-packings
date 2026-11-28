module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12442 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12442_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12442Pattern row12442Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box12442_11_start : Option (Grid 12) := box12442_11_startRows.map Grid.ofRows
private theorem box12442_11_start_eq : (some (angleStart row12442Pattern row12442Cuts (207851678114774, 208221114021707))) = box12442_11_start := by decide +kernel

private def box12442_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_11_start.bind (run row12442Orientation.signs 6 0x21303270b1a442536572a372))).map Grid.toRows)
private def box12442_11_gram0_run0 : Option (Grid 12) := box12442_11_gram0_run0Rows.map Grid.ofRows
private theorem box12442_11_gram0_run0_eq : (box12442_11_start.bind (run row12442Orientation.signs 6 0x21303270b1a442536572a372)) = box12442_11_gram0_run0 := by decide +kernel

private theorem box12442_11_gram0_run : box12442_11_start.bind (run row12442Orientation.signs 6 0x21303270b1a442536572a372) = box12442_11_gram0_run0 :=
  box12442_11_gram0_run0_eq

private def box12442_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_11_gram0_run0 0 0 4 6 (-115052523533645) false).map Grid.toRows)
private def box12442_11_gram0_left : Option (Grid 12) := box12442_11_gram0_leftRows.map Grid.ofRows
private theorem box12442_11_gram0_left_eq : splitChild? row12442Orientation.signs box12442_11_gram0_run0 0 0 4 6 (-115052523533645) false = box12442_11_gram0_left := by decide +kernel

private def box12442_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_11_gram0_run0 0 0 4 6 (-115052523533645) true).map Grid.toRows)
private def box12442_11_gram0_right : Option (Grid 12) := box12442_11_gram0_rightRows.map Grid.ofRows
private theorem box12442_11_gram0_right_eq : splitChild? row12442Orientation.signs box12442_11_gram0_run0 0 0 4 6 (-115052523533645) true = box12442_11_gram0_right := by decide +kernel

private def box12442_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_11_gram0_left.bind (run row12442Orientation.signs 1 0x86b4))).map Grid.toRows)
private def box12442_11_gram1_run0 : Option (Grid 12) := box12442_11_gram1_run0Rows.map Grid.ofRows
private theorem box12442_11_gram1_run0_eq : (box12442_11_gram0_left.bind (run row12442Orientation.signs 1 0x86b4)) = box12442_11_gram1_run0 := by decide +kernel

private theorem box12442_11_gram1_run : box12442_11_gram0_left.bind (run row12442Orientation.signs 1 0x86b4) = box12442_11_gram1_run0 :=
  box12442_11_gram1_run0_eq

private def box12442_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_11_gram1_run0 0 0 5 6 (82264878535736) false).map Grid.toRows)
private def box12442_11_gram1_left : Option (Grid 12) := box12442_11_gram1_leftRows.map Grid.ofRows
private theorem box12442_11_gram1_left_eq : splitChild? row12442Orientation.signs box12442_11_gram1_run0 0 0 5 6 (82264878535736) false = box12442_11_gram1_left := by decide +kernel

private def box12442_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_11_gram1_run0 0 0 5 6 (82264878535736) true).map Grid.toRows)
private def box12442_11_gram1_right : Option (Grid 12) := box12442_11_gram1_rightRows.map Grid.ofRows
private theorem box12442_11_gram1_right_eq : splitChild? row12442Orientation.signs box12442_11_gram1_run0 0 0 5 6 (82264878535736) true = box12442_11_gram1_right := by decide +kernel

private def box12442_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_11_gram1_left.bind (run row12442Orientation.signs 3 0x82b67465b265))).map Grid.toRows)
private def box12442_11_gram2_run0 : Option (Grid 12) := box12442_11_gram2_run0Rows.map Grid.ofRows
private theorem box12442_11_gram2_run0_eq : (box12442_11_gram1_left.bind (run row12442Orientation.signs 3 0x82b67465b265)) = box12442_11_gram2_run0 := by decide +kernel

private theorem box12442_11_gram2_run : box12442_11_gram1_left.bind (run row12442Orientation.signs 3 0x82b67465b265) = box12442_11_gram2_run0 :=
  box12442_11_gram2_run0_eq

private def box12442_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_11_gram2_run0 0 0 4 6 (-159830800097918) false).map Grid.toRows)
private def box12442_11_gram2_left : Option (Grid 12) := box12442_11_gram2_leftRows.map Grid.ofRows
private theorem box12442_11_gram2_left_eq : splitChild? row12442Orientation.signs box12442_11_gram2_run0 0 0 4 6 (-159830800097918) false = box12442_11_gram2_left := by decide +kernel

private def box12442_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_11_gram2_run0 0 0 4 6 (-159830800097918) true).map Grid.toRows)
private def box12442_11_gram2_right : Option (Grid 12) := box12442_11_gram2_rightRows.map Grid.ofRows
private theorem box12442_11_gram2_right_eq : splitChild? row12442Orientation.signs box12442_11_gram2_run0 0 0 4 6 (-159830800097918) true = box12442_11_gram2_right := by decide +kernel

private def box12442_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_11_gram2_left.bind (run row12442Orientation.signs 1 0x6042))).map Grid.toRows)
private def box12442_11_gram3_run0 : Option (Grid 12) := box12442_11_gram3_run0Rows.map Grid.ofRows
private theorem box12442_11_gram3_run0_eq : (box12442_11_gram2_left.bind (run row12442Orientation.signs 1 0x6042)) = box12442_11_gram3_run0 := by decide +kernel

private theorem box12442_11_gram3_run : box12442_11_gram2_left.bind (run row12442Orientation.signs 1 0x6042) = box12442_11_gram3_run0 :=
  box12442_11_gram3_run0_eq

def box12442_11_gram3 : Tree 12 := .close 1 0x6042
private theorem box12442_11_gram3_checked : box12442_11_gram3.checkToFrom row12442Orientation.signs (fun _ => false) box12442_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box12442_11_gram3_run (by decide +kernel)

private def box12442_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_11_gram2_right.bind (run row12442Orientation.signs 4 0x6194917297a4a964))).map Grid.toRows)
private def box12442_11_gram4_run0 : Option (Grid 12) := box12442_11_gram4_run0Rows.map Grid.ofRows
private theorem box12442_11_gram4_run0_eq : (box12442_11_gram2_right.bind (run row12442Orientation.signs 4 0x6194917297a4a964)) = box12442_11_gram4_run0 := by decide +kernel

private theorem box12442_11_gram4_run : box12442_11_gram2_right.bind (run row12442Orientation.signs 4 0x6194917297a4a964) = box12442_11_gram4_run0 :=
  box12442_11_gram4_run0_eq

private def box12442_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_11_gram4_run0 0 0 5 6 (57855107152614) false).map Grid.toRows)
private def box12442_11_gram4_left : Option (Grid 12) := box12442_11_gram4_leftRows.map Grid.ofRows
private theorem box12442_11_gram4_left_eq : splitChild? row12442Orientation.signs box12442_11_gram4_run0 0 0 5 6 (57855107152614) false = box12442_11_gram4_left := by decide +kernel

private def box12442_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_11_gram4_run0 0 0 5 6 (57855107152614) true).map Grid.toRows)
private def box12442_11_gram4_right : Option (Grid 12) := box12442_11_gram4_rightRows.map Grid.ofRows
private theorem box12442_11_gram4_right_eq : splitChild? row12442Orientation.signs box12442_11_gram4_run0 0 0 5 6 (57855107152614) true = box12442_11_gram4_right := by decide +kernel

private def box12442_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_11_gram4_left.bind (run row12442Orientation.signs 1 0xb652))).map Grid.toRows)
private def box12442_11_gram5_run0 : Option (Grid 12) := box12442_11_gram5_run0Rows.map Grid.ofRows
private theorem box12442_11_gram5_run0_eq : (box12442_11_gram4_left.bind (run row12442Orientation.signs 1 0xb652)) = box12442_11_gram5_run0 := by decide +kernel

private theorem box12442_11_gram5_run : box12442_11_gram4_left.bind (run row12442Orientation.signs 1 0xb652) = box12442_11_gram5_run0 :=
  box12442_11_gram5_run0_eq

def box12442_11_gram5 : Tree 12 := .close 1 0xb652
private theorem box12442_11_gram5_checked : box12442_11_gram5.checkToFrom row12442Orientation.signs (fun _ => false) box12442_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box12442_11_gram5_run (by decide +kernel)

private def box12442_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_11_gram4_right.bind (run row12442Orientation.signs 32 0x93b8b39882b681b621b691a6a8b486b4a3b4a1b461b4b9a2b1626152b34293428432a2b1a26143212130321021b66152b1422130321021b661b4b1a2b1522130321021bab1522130321021bab1522130321021bab1522130321021baa965b152a5712130321021bab1645164b152213021ba6194b1649172b152324021306194917240313240a27697a476a44371403143a751a77465b2654265a5645164))).map Grid.toRows)
private def box12442_11_gram6_run0 : Option (Grid 12) := box12442_11_gram6_run0Rows.map Grid.ofRows
private theorem box12442_11_gram6_run0_eq : (box12442_11_gram4_right.bind (run row12442Orientation.signs 32 0x93b8b39882b681b621b691a6a8b486b4a3b4a1b461b4b9a2b1626152b34293428432a2b1a26143212130321021b66152b1422130321021b661b4b1a2b1522130321021bab1522130321021bab1522130321021bab1522130321021baa965b152a5712130321021bab1645164b152213021ba6194b1649172b152324021306194917240313240a27697a476a44371403143a751a77465b2654265a5645164)) = box12442_11_gram6_run0 := by decide +kernel

private def box12442_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_11_gram6_run0.bind (run row12442Orientation.signs 32 0x93b8b39882b681b621b691a6a8b486b4a3b4a1b461b4b9a2b1626152b34293428432a2b1a26143212130321021b66152b1422130321021b661b4b1a2b1522130321021bab1522130321021bab1522130321021bab1522130321021baa965))).map Grid.toRows)
private def box12442_11_gram6_run32 : Option (Grid 12) := box12442_11_gram6_run32Rows.map Grid.ofRows
private theorem box12442_11_gram6_run32_eq : (box12442_11_gram6_run0.bind (run row12442Orientation.signs 32 0x93b8b39882b681b621b691a6a8b486b4a3b4a1b461b4b9a2b1626152b34293428432a2b1a26143212130321021b66152b1422130321021b661b4b1a2b1522130321021bab1522130321021bab1522130321021bab1522130321021baa965)) = box12442_11_gram6_run32 := by decide +kernel

private def box12442_11_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_11_gram6_run32.bind (run row12442Orientation.signs 15 0x93b8b39882b681b621b691a6a8b486b4a3b4a1b461b4b9a2b1626152b342))).map Grid.toRows)
private def box12442_11_gram6_run64 : Option (Grid 12) := box12442_11_gram6_run64Rows.map Grid.ofRows
private theorem box12442_11_gram6_run64_eq : (box12442_11_gram6_run32.bind (run row12442Orientation.signs 15 0x93b8b39882b681b621b691a6a8b486b4a3b4a1b461b4b9a2b1626152b342)) = box12442_11_gram6_run64 := by decide +kernel

private theorem box12442_11_gram6_run : box12442_11_gram4_right.bind (run row12442Orientation.signs 79 0x93b8b39882b681b621b691a6a8b486b4a3b4a1b461b4b9a2b1626152b34293428432a2b1a26143212130321021b66152b1422130321021b661b4b1a2b1522130321021bab1522130321021bab1522130321021bab1522130321021baa965b152a5712130321021bab1645164b152213021ba6194b1649172b152324021306194917240313240a27697a476a44371403143a751a77465b2654265a5645164) = box12442_11_gram6_run64 :=
  run_from_eq row12442Orientation.signs 32 47 0x93b8b39882b681b621b691a6a8b486b4a3b4a1b461b4b9a2b1626152b34293428432a2b1a26143212130321021b66152b1422130321021b661b4b1a2b1522130321021bab1522130321021bab1522130321021bab1522130321021baa965b152a5712130321021bab1645164b152213021ba6194b1649172b152324021306194917240313240a27697a476a44371403143a751a77465b2654265a5645164 box12442_11_gram6_run0_eq (run_from_eq row12442Orientation.signs 32 15 0x93b8b39882b681b621b691a6a8b486b4a3b4a1b461b4b9a2b1626152b34293428432a2b1a26143212130321021b66152b1422130321021b661b4b1a2b1522130321021bab1522130321021bab1522130321021bab1522130321021baa965 box12442_11_gram6_run32_eq (box12442_11_gram6_run64_eq))

private def box12442_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_11_gram6_run64 0 0 4 6 (-137441661815782) false).map Grid.toRows)
private def box12442_11_gram6_left : Option (Grid 12) := box12442_11_gram6_leftRows.map Grid.ofRows
private theorem box12442_11_gram6_left_eq : splitChild? row12442Orientation.signs box12442_11_gram6_run64 0 0 4 6 (-137441661815782) false = box12442_11_gram6_left := by decide +kernel

private def box12442_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_11_gram6_run64 0 0 4 6 (-137441661815782) true).map Grid.toRows)
private def box12442_11_gram6_right : Option (Grid 12) := box12442_11_gram6_rightRows.map Grid.ofRows
private theorem box12442_11_gram6_right_eq : splitChild? row12442Orientation.signs box12442_11_gram6_run64 0 0 4 6 (-137441661815782) true = box12442_11_gram6_right := by decide +kernel

private def box12442_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_11_gram6_left.bind (run row12442Orientation.signs 9 0x43b243929382b46142619241823121303210))).map Grid.toRows)
private def box12442_11_gram7_run0 : Option (Grid 12) := box12442_11_gram7_run0Rows.map Grid.ofRows
private theorem box12442_11_gram7_run0_eq : (box12442_11_gram6_left.bind (run row12442Orientation.signs 9 0x43b243929382b46142619241823121303210)) = box12442_11_gram7_run0 := by decide +kernel

private theorem box12442_11_gram7_run : box12442_11_gram6_left.bind (run row12442Orientation.signs 9 0x43b243929382b46142619241823121303210) = box12442_11_gram7_run0 :=
  box12442_11_gram7_run0_eq

def box12442_11_gram7 : Tree 12 := .close 9 0x43b243929382b46142619241823121303210
private theorem box12442_11_gram7_checked : box12442_11_gram7.checkToFrom row12442Orientation.signs (fun _ => false) box12442_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box12442_11_gram7_run (by decide +kernel)

private def box12442_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_11_gram6_right.bind (run row12442Orientation.signs 10 0xa8b2a892a932a832a2b1a2618231a32121303210))).map Grid.toRows)
private def box12442_11_gram8_run0 : Option (Grid 12) := box12442_11_gram8_run0Rows.map Grid.ofRows
private theorem box12442_11_gram8_run0_eq : (box12442_11_gram6_right.bind (run row12442Orientation.signs 10 0xa8b2a892a932a832a2b1a2618231a32121303210)) = box12442_11_gram8_run0 := by decide +kernel

private theorem box12442_11_gram8_run : box12442_11_gram6_right.bind (run row12442Orientation.signs 10 0xa8b2a892a932a832a2b1a2618231a32121303210) = box12442_11_gram8_run0 :=
  box12442_11_gram8_run0_eq

def box12442_11_gram8 : Tree 12 := .close 10 0xa8b2a892a932a832a2b1a2618231a32121303210
private theorem box12442_11_gram8_checked : box12442_11_gram8.checkToFrom row12442Orientation.signs (fun _ => false) box12442_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box12442_11_gram8_run (by decide +kernel)

def box12442_11_gram6 : Tree 12 := .split 79 0x93b8b39882b681b621b691a6a8b486b4a3b4a1b461b4b9a2b1626152b34293428432a2b1a26143212130321021b66152b1422130321021b661b4b1a2b1522130321021bab1522130321021bab1522130321021bab1522130321021baa965b152a5712130321021bab1645164b152213021ba6194b1649172b152324021306194917240313240a27697a476a44371403143a751a77465b2654265a5645164 4 6 (-137441661815782) box12442_11_gram7 box12442_11_gram8
private theorem box12442_11_gram6_checked : box12442_11_gram6.checkToFrom row12442Orientation.signs (fun _ => false) box12442_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box12442_11_gram6_run box12442_11_gram6_left_eq box12442_11_gram6_right_eq box12442_11_gram7_checked box12442_11_gram8_checked

def box12442_11_gram4 : Tree 12 := .split 4 0x6194917297a4a964 5 6 (57855107152614) box12442_11_gram5 box12442_11_gram6
private theorem box12442_11_gram4_checked : box12442_11_gram4.checkToFrom row12442Orientation.signs (fun _ => false) box12442_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box12442_11_gram4_run box12442_11_gram4_left_eq box12442_11_gram4_right_eq box12442_11_gram5_checked box12442_11_gram6_checked

def box12442_11_gram2 : Tree 12 := .split 3 0x82b67465b265 4 6 (-159830800097918) box12442_11_gram3 box12442_11_gram4
private theorem box12442_11_gram2_checked : box12442_11_gram2.checkToFrom row12442Orientation.signs (fun _ => false) box12442_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box12442_11_gram2_run box12442_11_gram2_left_eq box12442_11_gram2_right_eq box12442_11_gram3_checked box12442_11_gram4_checked

private def box12442_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_11_gram1_right.bind (run row12442Orientation.signs 2 0x70417465))).map Grid.toRows)
private def box12442_11_gram9_run0 : Option (Grid 12) := box12442_11_gram9_run0Rows.map Grid.ofRows
private theorem box12442_11_gram9_run0_eq : (box12442_11_gram1_right.bind (run row12442Orientation.signs 2 0x70417465)) = box12442_11_gram9_run0 := by decide +kernel

private theorem box12442_11_gram9_run : box12442_11_gram1_right.bind (run row12442Orientation.signs 2 0x70417465) = box12442_11_gram9_run0 :=
  box12442_11_gram9_run0_eq

def box12442_11_gram9 : Tree 12 := .close 2 0x70417465
private theorem box12442_11_gram9_checked : box12442_11_gram9.checkToFrom row12442Orientation.signs (fun _ => false) box12442_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box12442_11_gram9_run (by decide +kernel)

def box12442_11_gram1 : Tree 12 := .split 1 0x86b4 5 6 (82264878535736) box12442_11_gram2 box12442_11_gram9
private theorem box12442_11_gram1_checked : box12442_11_gram1.checkToFrom row12442Orientation.signs (fun _ => false) box12442_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box12442_11_gram1_run box12442_11_gram1_left_eq box12442_11_gram1_right_eq box12442_11_gram2_checked box12442_11_gram9_checked

private theorem box12442_11_gram10_run : box12442_11_gram0_right.bind (run row12442Orientation.signs 0 0x0) = box12442_11_gram0_right :=
  run_from_zero row12442Orientation.signs 0 box12442_11_gram0_right

private def box12442_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_11_gram0_right 0 0 5 6 (115052523533644) false).map Grid.toRows)
private def box12442_11_gram10_left : Option (Grid 12) := box12442_11_gram10_leftRows.map Grid.ofRows
private theorem box12442_11_gram10_left_eq : splitChild? row12442Orientation.signs box12442_11_gram0_right 0 0 5 6 (115052523533644) false = box12442_11_gram10_left := by decide +kernel

private def box12442_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_11_gram0_right 0 0 5 6 (115052523533644) true).map Grid.toRows)
private def box12442_11_gram10_right : Option (Grid 12) := box12442_11_gram10_rightRows.map Grid.ofRows
private theorem box12442_11_gram10_right_eq : splitChild? row12442Orientation.signs box12442_11_gram0_right 0 0 5 6 (115052523533644) true = box12442_11_gram10_right := by decide +kernel

private theorem box12442_11_gram11_run : box12442_11_gram10_left.bind (run row12442Orientation.signs 0 0x0) = box12442_11_gram10_left :=
  run_from_zero row12442Orientation.signs 0 box12442_11_gram10_left

private def box12442_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_11_gram10_left 0 0 4 6 (-70274246969372) false).map Grid.toRows)
private def box12442_11_gram11_left : Option (Grid 12) := box12442_11_gram11_leftRows.map Grid.ofRows
private theorem box12442_11_gram11_left_eq : splitChild? row12442Orientation.signs box12442_11_gram10_left 0 0 4 6 (-70274246969372) false = box12442_11_gram11_left := by decide +kernel

private def box12442_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_11_gram10_left 0 0 4 6 (-70274246969372) true).map Grid.toRows)
private def box12442_11_gram11_right : Option (Grid 12) := box12442_11_gram11_rightRows.map Grid.ofRows
private theorem box12442_11_gram11_right_eq : splitChild? row12442Orientation.signs box12442_11_gram10_left 0 0 4 6 (-70274246969372) true = box12442_11_gram11_right := by decide +kernel

private def box12442_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_11_gram11_left.bind (run row12442Orientation.signs 2 0x86b4a964))).map Grid.toRows)
private def box12442_11_gram12_run0 : Option (Grid 12) := box12442_11_gram12_run0Rows.map Grid.ofRows
private theorem box12442_11_gram12_run0_eq : (box12442_11_gram11_left.bind (run row12442Orientation.signs 2 0x86b4a964)) = box12442_11_gram12_run0 := by decide +kernel

private theorem box12442_11_gram12_run : box12442_11_gram11_left.bind (run row12442Orientation.signs 2 0x86b4a964) = box12442_11_gram12_run0 :=
  box12442_11_gram12_run0_eq

private def box12442_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_11_gram12_run0 0 0 5 6 (70274246969371) false).map Grid.toRows)
private def box12442_11_gram12_left : Option (Grid 12) := box12442_11_gram12_leftRows.map Grid.ofRows
private theorem box12442_11_gram12_left_eq : splitChild? row12442Orientation.signs box12442_11_gram12_run0 0 0 5 6 (70274246969371) false = box12442_11_gram12_left := by decide +kernel

private def box12442_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_11_gram12_run0 0 0 5 6 (70274246969371) true).map Grid.toRows)
private def box12442_11_gram12_right : Option (Grid 12) := box12442_11_gram12_rightRows.map Grid.ofRows
private theorem box12442_11_gram12_right_eq : splitChild? row12442Orientation.signs box12442_11_gram12_run0 0 0 5 6 (70274246969371) true = box12442_11_gram12_right := by decide +kernel

private def box12442_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_11_gram12_left.bind (run row12442Orientation.signs 5 0xb26565b2b26565b2b265))).map Grid.toRows)
private def box12442_11_gram13_run0 : Option (Grid 12) := box12442_11_gram13_run0Rows.map Grid.ofRows
private theorem box12442_11_gram13_run0_eq : (box12442_11_gram12_left.bind (run row12442Orientation.signs 5 0xb26565b2b26565b2b265)) = box12442_11_gram13_run0 := by decide +kernel

private theorem box12442_11_gram13_run : box12442_11_gram12_left.bind (run row12442Orientation.signs 5 0xb26565b2b26565b2b265) = box12442_11_gram13_run0 :=
  box12442_11_gram13_run0_eq

def box12442_11_gram13 : Tree 12 := .close 5 0xb26565b2b26565b2b265
private theorem box12442_11_gram13_checked : box12442_11_gram13.checkToFrom row12442Orientation.signs (fun _ => false) box12442_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box12442_11_gram13_run (by decide +kernel)

private def box12442_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_11_gram12_right.bind (run row12442Orientation.signs 4 0x917297a47465b265))).map Grid.toRows)
private def box12442_11_gram14_run0 : Option (Grid 12) := box12442_11_gram14_run0Rows.map Grid.ofRows
private theorem box12442_11_gram14_run0_eq : (box12442_11_gram12_right.bind (run row12442Orientation.signs 4 0x917297a47465b265)) = box12442_11_gram14_run0 := by decide +kernel

private theorem box12442_11_gram14_run : box12442_11_gram12_right.bind (run row12442Orientation.signs 4 0x917297a47465b265) = box12442_11_gram14_run0 :=
  box12442_11_gram14_run0_eq

private def box12442_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_11_gram14_run0 0 0 4 6 (-92663385251509) false).map Grid.toRows)
private def box12442_11_gram14_left : Option (Grid 12) := box12442_11_gram14_leftRows.map Grid.ofRows
private theorem box12442_11_gram14_left_eq : splitChild? row12442Orientation.signs box12442_11_gram14_run0 0 0 4 6 (-92663385251509) false = box12442_11_gram14_left := by decide +kernel

private def box12442_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_11_gram14_run0 0 0 4 6 (-92663385251509) true).map Grid.toRows)
private def box12442_11_gram14_right : Option (Grid 12) := box12442_11_gram14_rightRows.map Grid.ofRows
private theorem box12442_11_gram14_right_eq : splitChild? row12442Orientation.signs box12442_11_gram14_run0 0 0 4 6 (-92663385251509) true = box12442_11_gram14_right := by decide +kernel

private def box12442_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_11_gram14_left.bind (run row12442Orientation.signs 32 0x516261522130321021b6b1a2b152a2612130321021b6b15261522130321021b6b15261522130321021baa276b1645164b15276a1a1946194516491a661949172615297a4516451a76194a964a564))).map Grid.toRows)
private def box12442_11_gram15_run0 : Option (Grid 12) := box12442_11_gram15_run0Rows.map Grid.ofRows
private theorem box12442_11_gram15_run0_eq : (box12442_11_gram14_left.bind (run row12442Orientation.signs 32 0x516261522130321021b6b1a2b152a2612130321021b6b15261522130321021b6b15261522130321021baa276b1645164b15276a1a1946194516491a661949172615297a4516451a76194a964a564)) = box12442_11_gram15_run0 := by decide +kernel

private def box12442_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_11_gram15_run0.bind (run row12442Orientation.signs 7 0x516261522130321021b6b1a2b152))).map Grid.toRows)
private def box12442_11_gram15_run32 : Option (Grid 12) := box12442_11_gram15_run32Rows.map Grid.ofRows
private theorem box12442_11_gram15_run32_eq : (box12442_11_gram15_run0.bind (run row12442Orientation.signs 7 0x516261522130321021b6b1a2b152)) = box12442_11_gram15_run32 := by decide +kernel

private theorem box12442_11_gram15_run : box12442_11_gram14_left.bind (run row12442Orientation.signs 39 0x516261522130321021b6b1a2b152a2612130321021b6b15261522130321021b6b15261522130321021baa276b1645164b15276a1a1946194516491a661949172615297a4516451a76194a964a564) = box12442_11_gram15_run32 :=
  run_from_eq row12442Orientation.signs 32 7 0x516261522130321021b6b1a2b152a2612130321021b6b15261522130321021b6b15261522130321021baa276b1645164b15276a1a1946194516491a661949172615297a4516451a76194a964a564 box12442_11_gram15_run0_eq (box12442_11_gram15_run32_eq)

def box12442_11_gram15 : Tree 12 := .close 39 0x516261522130321021b6b1a2b152a2612130321021b6b15261522130321021b6b15261522130321021baa276b1645164b15276a1a1946194516491a661949172615297a4516451a76194a964a564
private theorem box12442_11_gram15_checked : box12442_11_gram15.checkToFrom row12442Orientation.signs (fun _ => false) box12442_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box12442_11_gram15_run (by decide +kernel)

private def box12442_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_11_gram14_right.bind (run row12442Orientation.signs 5 0x51a751a46194a964a564))).map Grid.toRows)
private def box12442_11_gram16_run0 : Option (Grid 12) := box12442_11_gram16_run0Rows.map Grid.ofRows
private theorem box12442_11_gram16_run0_eq : (box12442_11_gram14_right.bind (run row12442Orientation.signs 5 0x51a751a46194a964a564)) = box12442_11_gram16_run0 := by decide +kernel

private theorem box12442_11_gram16_run : box12442_11_gram14_right.bind (run row12442Orientation.signs 5 0x51a751a46194a964a564) = box12442_11_gram16_run0 :=
  box12442_11_gram16_run0_eq

private def box12442_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_11_gram16_run0 0 0 5 6 (92663385251507) false).map Grid.toRows)
private def box12442_11_gram16_left : Option (Grid 12) := box12442_11_gram16_leftRows.map Grid.ofRows
private theorem box12442_11_gram16_left_eq : splitChild? row12442Orientation.signs box12442_11_gram16_run0 0 0 5 6 (92663385251507) false = box12442_11_gram16_left := by decide +kernel

private def box12442_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_11_gram16_run0 0 0 5 6 (92663385251507) true).map Grid.toRows)
private def box12442_11_gram16_right : Option (Grid 12) := box12442_11_gram16_rightRows.map Grid.ofRows
private theorem box12442_11_gram16_right_eq : splitChild? row12442Orientation.signs box12442_11_gram16_run0 0 0 5 6 (92663385251507) true = box12442_11_gram16_right := by decide +kernel

private def box12442_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_11_gram16_left.bind (run row12442Orientation.signs 6 0x9172b9a497a4b4657465b265))).map Grid.toRows)
private def box12442_11_gram17_run0 : Option (Grid 12) := box12442_11_gram17_run0Rows.map Grid.ofRows
private theorem box12442_11_gram17_run0_eq : (box12442_11_gram16_left.bind (run row12442Orientation.signs 6 0x9172b9a497a4b4657465b265)) = box12442_11_gram17_run0 := by decide +kernel

private theorem box12442_11_gram17_run : box12442_11_gram16_left.bind (run row12442Orientation.signs 6 0x9172b9a497a4b4657465b265) = box12442_11_gram17_run0 :=
  box12442_11_gram17_run0_eq

private def box12442_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_11_gram17_run0 0 0 4 6 (-81468816110441) false).map Grid.toRows)
private def box12442_11_gram17_left : Option (Grid 12) := box12442_11_gram17_leftRows.map Grid.ofRows
private theorem box12442_11_gram17_left_eq : splitChild? row12442Orientation.signs box12442_11_gram17_run0 0 0 4 6 (-81468816110441) false = box12442_11_gram17_left := by decide +kernel

private def box12442_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_11_gram17_run0 0 0 4 6 (-81468816110441) true).map Grid.toRows)
private def box12442_11_gram17_right : Option (Grid 12) := box12442_11_gram17_rightRows.map Grid.ofRows
private theorem box12442_11_gram17_right_eq : splitChild? row12442Orientation.signs box12442_11_gram17_run0 0 0 4 6 (-81468816110441) true = box12442_11_gram17_right := by decide +kernel

private def box12442_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_11_gram17_left.bind (run row12442Orientation.signs 27 0x516261522130321021b66194b1649164516461522130321021b66194b16451649172b152615251a792b697a46194b964a964a5645164))).map Grid.toRows)
private def box12442_11_gram18_run0 : Option (Grid 12) := box12442_11_gram18_run0Rows.map Grid.ofRows
private theorem box12442_11_gram18_run0_eq : (box12442_11_gram17_left.bind (run row12442Orientation.signs 27 0x516261522130321021b66194b1649164516461522130321021b66194b16451649172b152615251a792b697a46194b964a964a5645164)) = box12442_11_gram18_run0 := by decide +kernel

private theorem box12442_11_gram18_run : box12442_11_gram17_left.bind (run row12442Orientation.signs 27 0x516261522130321021b66194b1649164516461522130321021b66194b16451649172b152615251a792b697a46194b964a964a5645164) = box12442_11_gram18_run0 :=
  box12442_11_gram18_run0_eq

def box12442_11_gram18 : Tree 12 := .close 27 0x516261522130321021b66194b1649164516461522130321021b66194b16451649172b152615251a792b697a46194b964a964a5645164
private theorem box12442_11_gram18_checked : box12442_11_gram18.checkToFrom row12442Orientation.signs (fun _ => false) box12442_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box12442_11_gram18_run (by decide +kernel)

private def box12442_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_11_gram17_right.bind (run row12442Orientation.signs 32 0x85b28592b26182312130321082bab19881b621b6b1649164a892b1626152a261a241823182302130321081ba2165a1946194b16491645164b152915261522130321082b6a896215486b94265b96451a792b642b6ba96b46551a4b964a964a5649564))).map Grid.toRows)
private def box12442_11_gram19_run0 : Option (Grid 12) := box12442_11_gram19_run0Rows.map Grid.ofRows
private theorem box12442_11_gram19_run0_eq : (box12442_11_gram17_right.bind (run row12442Orientation.signs 32 0x85b28592b26182312130321082bab19881b621b6b1649164a892b1626152a261a241823182302130321081ba2165a1946194b16491645164b152915261522130321082b6a896215486b94265b96451a792b642b6ba96b46551a4b964a964a5649564)) = box12442_11_gram19_run0 := by decide +kernel

private def box12442_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_11_gram19_run0.bind (run row12442Orientation.signs 17 0x85b28592b26182312130321082bab19881b621b6b1649164a892b1626152a261a241))).map Grid.toRows)
private def box12442_11_gram19_run32 : Option (Grid 12) := box12442_11_gram19_run32Rows.map Grid.ofRows
private theorem box12442_11_gram19_run32_eq : (box12442_11_gram19_run0.bind (run row12442Orientation.signs 17 0x85b28592b26182312130321082bab19881b621b6b1649164a892b1626152a261a241)) = box12442_11_gram19_run32 := by decide +kernel

private theorem box12442_11_gram19_run : box12442_11_gram17_right.bind (run row12442Orientation.signs 49 0x85b28592b26182312130321082bab19881b621b6b1649164a892b1626152a261a241823182302130321081ba2165a1946194b16491645164b152915261522130321082b6a896215486b94265b96451a792b642b6ba96b46551a4b964a964a5649564) = box12442_11_gram19_run32 :=
  run_from_eq row12442Orientation.signs 32 17 0x85b28592b26182312130321082bab19881b621b6b1649164a892b1626152a261a241823182302130321081ba2165a1946194b16491645164b152915261522130321082b6a896215486b94265b96451a792b642b6ba96b46551a4b964a964a5649564 box12442_11_gram19_run0_eq (box12442_11_gram19_run32_eq)

def box12442_11_gram19 : Tree 12 := .close 49 0x85b28592b26182312130321082bab19881b621b6b1649164a892b1626152a261a241823182302130321081ba2165a1946194b16491645164b152915261522130321082b6a896215486b94265b96451a792b642b6ba96b46551a4b964a964a5649564
private theorem box12442_11_gram19_checked : box12442_11_gram19.checkToFrom row12442Orientation.signs (fun _ => false) box12442_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box12442_11_gram19_run (by decide +kernel)

def box12442_11_gram17 : Tree 12 := .split 6 0x9172b9a497a4b4657465b265 4 6 (-81468816110441) box12442_11_gram18 box12442_11_gram19
private theorem box12442_11_gram17_checked : box12442_11_gram17.checkToFrom row12442Orientation.signs (fun _ => false) box12442_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box12442_11_gram17_run box12442_11_gram17_left_eq box12442_11_gram17_right_eq box12442_11_gram18_checked box12442_11_gram19_checked

private def box12442_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_11_gram16_right.bind (run row12442Orientation.signs 20 0x312021b66194b1a26152a2612130321021b691a6a2766194b152615251a791a6b26551a4a5646152))).map Grid.toRows)
private def box12442_11_gram20_run0 : Option (Grid 12) := box12442_11_gram20_run0Rows.map Grid.ofRows
private theorem box12442_11_gram20_run0_eq : (box12442_11_gram16_right.bind (run row12442Orientation.signs 20 0x312021b66194b1a26152a2612130321021b691a6a2766194b152615251a791a6b26551a4a5646152)) = box12442_11_gram20_run0 := by decide +kernel

private theorem box12442_11_gram20_run : box12442_11_gram16_right.bind (run row12442Orientation.signs 20 0x312021b66194b1a26152a2612130321021b691a6a2766194b152615251a791a6b26551a4a5646152) = box12442_11_gram20_run0 :=
  box12442_11_gram20_run0_eq

def box12442_11_gram20 : Tree 12 := .close 20 0x312021b66194b1a26152a2612130321021b691a6a2766194b152615251a791a6b26551a4a5646152
private theorem box12442_11_gram20_checked : box12442_11_gram20.checkToFrom row12442Orientation.signs (fun _ => false) box12442_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box12442_11_gram20_run (by decide +kernel)

def box12442_11_gram16 : Tree 12 := .split 5 0x51a751a46194a964a564 5 6 (92663385251507) box12442_11_gram17 box12442_11_gram20
private theorem box12442_11_gram16_checked : box12442_11_gram16.checkToFrom row12442Orientation.signs (fun _ => false) box12442_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box12442_11_gram16_run box12442_11_gram16_left_eq box12442_11_gram16_right_eq box12442_11_gram17_checked box12442_11_gram20_checked

def box12442_11_gram14 : Tree 12 := .split 4 0x917297a47465b265 4 6 (-92663385251509) box12442_11_gram15 box12442_11_gram16
private theorem box12442_11_gram14_checked : box12442_11_gram14.checkToFrom row12442Orientation.signs (fun _ => false) box12442_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box12442_11_gram14_run box12442_11_gram14_left_eq box12442_11_gram14_right_eq box12442_11_gram15_checked box12442_11_gram16_checked

def box12442_11_gram12 : Tree 12 := .split 2 0x86b4a964 5 6 (70274246969371) box12442_11_gram13 box12442_11_gram14
private theorem box12442_11_gram12_checked : box12442_11_gram12.checkToFrom row12442Orientation.signs (fun _ => false) box12442_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box12442_11_gram12_run box12442_11_gram12_left_eq box12442_11_gram12_right_eq box12442_11_gram13_checked box12442_11_gram14_checked

private def box12442_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_11_gram11_right.bind (run row12442Orientation.signs 5 0xa96464a9a96464a9a964))).map Grid.toRows)
private def box12442_11_gram21_run0 : Option (Grid 12) := box12442_11_gram21_run0Rows.map Grid.ofRows
private theorem box12442_11_gram21_run0_eq : (box12442_11_gram11_right.bind (run row12442Orientation.signs 5 0xa96464a9a96464a9a964)) = box12442_11_gram21_run0 := by decide +kernel

private theorem box12442_11_gram21_run : box12442_11_gram11_right.bind (run row12442Orientation.signs 5 0xa96464a9a96464a9a964) = box12442_11_gram21_run0 :=
  box12442_11_gram21_run0_eq

def box12442_11_gram21 : Tree 12 := .close 5 0xa96464a9a96464a9a964
private theorem box12442_11_gram21_checked : box12442_11_gram21.checkToFrom row12442Orientation.signs (fun _ => false) box12442_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box12442_11_gram21_run (by decide +kernel)

def box12442_11_gram11 : Tree 12 := .split 0 0x0 4 6 (-70274246969372) box12442_11_gram12 box12442_11_gram21
private theorem box12442_11_gram11_checked : box12442_11_gram11.checkToFrom row12442Orientation.signs (fun _ => false) box12442_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box12442_11_gram11_run box12442_11_gram11_left_eq box12442_11_gram11_right_eq box12442_11_gram12_checked box12442_11_gram21_checked

private def box12442_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_11_gram10_right.bind (run row12442Orientation.signs 32 0x312021b66175b265b16551a4b1a26152b2a16571a5612130321021baa27651766175b26551a4b1526152b2a1657176512130321021baa596a2765176b265b154a1546152657176515176769597a451a46152a5965176769574656152659797a451a451a7a5b6a96597657465))).map Grid.toRows)
private def box12442_11_gram22_run0 : Option (Grid 12) := box12442_11_gram22_run0Rows.map Grid.ofRows
private theorem box12442_11_gram22_run0_eq : (box12442_11_gram10_right.bind (run row12442Orientation.signs 32 0x312021b66175b265b16551a4b1a26152b2a16571a5612130321021baa27651766175b26551a4b1526152b2a1657176512130321021baa596a2765176b265b154a1546152657176515176769597a451a46152a5965176769574656152659797a451a451a7a5b6a96597657465)) = box12442_11_gram22_run0 := by decide +kernel

private def box12442_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_11_gram22_run0.bind (run row12442Orientation.signs 22 0x312021b66175b265b16551a4b1a26152b2a16571a5612130321021baa27651766175b26551a4b1526152b2a1))).map Grid.toRows)
private def box12442_11_gram22_run32 : Option (Grid 12) := box12442_11_gram22_run32Rows.map Grid.ofRows
private theorem box12442_11_gram22_run32_eq : (box12442_11_gram22_run0.bind (run row12442Orientation.signs 22 0x312021b66175b265b16551a4b1a26152b2a16571a5612130321021baa27651766175b26551a4b1526152b2a1)) = box12442_11_gram22_run32 := by decide +kernel

private theorem box12442_11_gram22_run : box12442_11_gram10_right.bind (run row12442Orientation.signs 54 0x312021b66175b265b16551a4b1a26152b2a16571a5612130321021baa27651766175b26551a4b1526152b2a1657176512130321021baa596a2765176b265b154a1546152657176515176769597a451a46152a5965176769574656152659797a451a451a7a5b6a96597657465) = box12442_11_gram22_run32 :=
  run_from_eq row12442Orientation.signs 32 22 0x312021b66175b265b16551a4b1a26152b2a16571a5612130321021baa27651766175b26551a4b1526152b2a1657176512130321021baa596a2765176b265b154a1546152657176515176769597a451a46152a5965176769574656152659797a451a451a7a5b6a96597657465 box12442_11_gram22_run0_eq (box12442_11_gram22_run32_eq)

def box12442_11_gram22 : Tree 12 := .close 54 0x312021b66175b265b16551a4b1a26152b2a16571a5612130321021baa27651766175b26551a4b1526152b2a1657176512130321021baa596a2765176b265b154a1546152657176515176769597a451a46152a5965176769574656152659797a451a451a7a5b6a96597657465
private theorem box12442_11_gram22_checked : box12442_11_gram22.checkToFrom row12442Orientation.signs (fun _ => false) box12442_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box12442_11_gram22_run (by decide +kernel)

def box12442_11_gram10 : Tree 12 := .split 0 0x0 5 6 (115052523533644) box12442_11_gram11 box12442_11_gram22
private theorem box12442_11_gram10_checked : box12442_11_gram10.checkToFrom row12442Orientation.signs (fun _ => false) box12442_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box12442_11_gram10_run box12442_11_gram10_left_eq box12442_11_gram10_right_eq box12442_11_gram11_checked box12442_11_gram22_checked

def box12442_11_gram0 : Tree 12 := .split 6 0x21303270b1a442536572a372 4 6 (-115052523533645) box12442_11_gram1 box12442_11_gram10
private theorem box12442_11_gram0_checked : box12442_11_gram0.checkToFrom row12442Orientation.signs (fun _ => false) box12442_11_start = true :=
  Tree.checkToFrom_split_eq box12442_11_gram0_run box12442_11_gram0_left_eq box12442_11_gram0_right_eq box12442_11_gram1_checked box12442_11_gram10_checked

def box12442_11 : CoherenceTree 12 := .box box12442_11_gram0

theorem box12442_11_checked : box12442_11.withAngles row12442Pattern row12442Orientation.signs row12442Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12442Pattern) (s := row12442Orientation.signs) (cuts := row12442Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box12442_11_gram0)
    box12442_11_start_eq box12442_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12117 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12117_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12117Pattern row12117Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box12117_12_start : Option (Grid 12) := box12117_12_startRows.map Grid.ofRows
private theorem box12117_12_start_eq : (some (angleStart row12117Pattern row12117Cuts (208221114021707, 208590549928640))) = box12117_12_start := by decide +kernel

private def box12117_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_start.bind (run row12117Orientation.signs 17 0x21303210213032107083817387b3a7b863b76197b38774a67496a96487b340315120))).map Grid.toRows)
private def box12117_12_gram0_run0 : Option (Grid 12) := box12117_12_gram0_run0Rows.map Grid.ofRows
private theorem box12117_12_gram0_run0_eq : (box12117_12_start.bind (run row12117Orientation.signs 17 0x21303210213032107083817387b3a7b863b76197b38774a67496a96487b340315120)) = box12117_12_gram0_run0 := by decide +kernel

private theorem box12117_12_gram0_run : box12117_12_start.bind (run row12117Orientation.signs 17 0x21303210213032107083817387b3a7b863b76197b38774a67496a96487b340315120) = box12117_12_gram0_run0 :=
  box12117_12_gram0_run0_eq

private def box12117_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram0_run0 0 0 5 11 (-116079045214568) false).map Grid.toRows)
private def box12117_12_gram0_left : Option (Grid 12) := box12117_12_gram0_leftRows.map Grid.ofRows
private theorem box12117_12_gram0_left_eq : splitChild? row12117Orientation.signs box12117_12_gram0_run0 0 0 5 11 (-116079045214568) false = box12117_12_gram0_left := by decide +kernel

private def box12117_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram0_run0 0 0 5 11 (-116079045214568) true).map Grid.toRows)
private def box12117_12_gram0_right : Option (Grid 12) := box12117_12_gram0_rightRows.map Grid.ofRows
private theorem box12117_12_gram0_right_eq : splitChild? row12117Orientation.signs box12117_12_gram0_run0 0 0 5 11 (-116079045214568) true = box12117_12_gram0_right := by decide +kernel

private def box12117_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram0_left.bind (run row12117Orientation.signs 32 0xa9b8a7b8a197a8b5328591a4a9b8a7b8b5a8a187a8b582b5a7b8b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b587b3b5a8b387a8b5b5a8a8b5b5a8a8b575b865b8b5a8a8b5518354ba87b986b995b853b872b8b5a8a8b582b5b8a5b495))).map Grid.toRows)
private def box12117_12_gram1_run0 : Option (Grid 12) := box12117_12_gram1_run0Rows.map Grid.ofRows
private theorem box12117_12_gram1_run0_eq : (box12117_12_gram0_left.bind (run row12117Orientation.signs 32 0xa9b8a7b8a197a8b5328591a4a9b8a7b8b5a8a187a8b582b5a7b8b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b587b3b5a8b387a8b5b5a8a8b5b5a8a8b575b865b8b5a8a8b5518354ba87b986b995b853b872b8b5a8a8b582b5b8a5b495)) = box12117_12_gram1_run0 := by decide +kernel

private def box12117_12_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram1_run0.bind (run row12117Orientation.signs 15 0xa9b8a7b8a197a8b5328591a4a9b8a7b8b5a8a187a8b582b5a7b8b5a8a8b5))).map Grid.toRows)
private def box12117_12_gram1_run32 : Option (Grid 12) := box12117_12_gram1_run32Rows.map Grid.ofRows
private theorem box12117_12_gram1_run32_eq : (box12117_12_gram1_run0.bind (run row12117Orientation.signs 15 0xa9b8a7b8a197a8b5328591a4a9b8a7b8b5a8a187a8b582b5a7b8b5a8a8b5)) = box12117_12_gram1_run32 := by decide +kernel

private theorem box12117_12_gram1_run : box12117_12_gram0_left.bind (run row12117Orientation.signs 47 0xa9b8a7b8a197a8b5328591a4a9b8a7b8b5a8a187a8b582b5a7b8b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b587b3b5a8b387a8b5b5a8a8b5b5a8a8b575b865b8b5a8a8b5518354ba87b986b995b853b872b8b5a8a8b582b5b8a5b495) = box12117_12_gram1_run32 :=
  run_from_eq row12117Orientation.signs 32 15 0xa9b8a7b8a197a8b5328591a4a9b8a7b8b5a8a187a8b582b5a7b8b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b587b3b5a8b387a8b5b5a8a8b5b5a8a8b575b865b8b5a8a8b5518354ba87b986b995b853b872b8b5a8a8b582b5b8a5b495 box12117_12_gram1_run0_eq (box12117_12_gram1_run32_eq)

private def box12117_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram1_run32 0 0 5 9 (-59828994473486) false).map Grid.toRows)
private def box12117_12_gram1_left : Option (Grid 12) := box12117_12_gram1_leftRows.map Grid.ofRows
private theorem box12117_12_gram1_left_eq : splitChild? row12117Orientation.signs box12117_12_gram1_run32 0 0 5 9 (-59828994473486) false = box12117_12_gram1_left := by decide +kernel

private def box12117_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram1_run32 0 0 5 9 (-59828994473486) true).map Grid.toRows)
private def box12117_12_gram1_right : Option (Grid 12) := box12117_12_gram1_rightRows.map Grid.ofRows
private theorem box12117_12_gram1_right_eq : splitChild? row12117Orientation.signs box12117_12_gram1_run32 0 0 5 9 (-59828994473486) true = box12117_12_gram1_right := by decide +kernel

private def box12117_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram1_left.bind (run row12117Orientation.signs 17 0x6120219761a46194917460545032213054ba65b974b964b9a197729692b5b49591a4))).map Grid.toRows)
private def box12117_12_gram2_run0 : Option (Grid 12) := box12117_12_gram2_run0Rows.map Grid.ofRows
private theorem box12117_12_gram2_run0_eq : (box12117_12_gram1_left.bind (run row12117Orientation.signs 17 0x6120219761a46194917460545032213054ba65b974b964b9a197729692b5b49591a4)) = box12117_12_gram2_run0 := by decide +kernel

private theorem box12117_12_gram2_run : box12117_12_gram1_left.bind (run row12117Orientation.signs 17 0x6120219761a46194917460545032213054ba65b974b964b9a197729692b5b49591a4) = box12117_12_gram2_run0 :=
  box12117_12_gram2_run0_eq

def box12117_12_gram2 : Tree 12 := .close 17 0x6120219761a46194917460545032213054ba65b974b964b9a197729692b5b49591a4
private theorem box12117_12_gram2_checked : box12117_12_gram2.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box12117_12_gram2_run (by decide +kernel)

private def box12117_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram1_right.bind (run row12117Orientation.signs 25 0x61202197927671957285926561a46194915460544051754165b9a6b8a19751977596a9b586957495a98591a4513250322130))).map Grid.toRows)
private def box12117_12_gram3_run0 : Option (Grid 12) := box12117_12_gram3_run0Rows.map Grid.ofRows
private theorem box12117_12_gram3_run0_eq : (box12117_12_gram1_right.bind (run row12117Orientation.signs 25 0x61202197927671957285926561a46194915460544051754165b9a6b8a19751977596a9b586957495a98591a4513250322130)) = box12117_12_gram3_run0 := by decide +kernel

private theorem box12117_12_gram3_run : box12117_12_gram1_right.bind (run row12117Orientation.signs 25 0x61202197927671957285926561a46194915460544051754165b9a6b8a19751977596a9b586957495a98591a4513250322130) = box12117_12_gram3_run0 :=
  box12117_12_gram3_run0_eq

def box12117_12_gram3 : Tree 12 := .close 25 0x61202197927671957285926561a46194915460544051754165b9a6b8a19751977596a9b586957495a98591a4513250322130
private theorem box12117_12_gram3_checked : box12117_12_gram3.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box12117_12_gram3_run (by decide +kernel)

def box12117_12_gram1 : Tree 12 := .split 47 0xa9b8a7b8a197a8b5328591a4a9b8a7b8b5a8a187a8b582b5a7b8b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b587b3b5a8b387a8b5b5a8a8b5b5a8a8b575b865b8b5a8a8b5518354ba87b986b995b853b872b8b5a8a8b582b5b8a5b495 5 9 (-59828994473486) box12117_12_gram2 box12117_12_gram3
private theorem box12117_12_gram1_checked : box12117_12_gram1.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box12117_12_gram1_run box12117_12_gram1_left_eq box12117_12_gram1_right_eq box12117_12_gram2_checked box12117_12_gram3_checked

private theorem box12117_12_gram4_run : box12117_12_gram0_right.bind (run row12117Orientation.signs 0 0x0) = box12117_12_gram0_right :=
  run_from_zero row12117Orientation.signs 0 box12117_12_gram0_right

private def box12117_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram0_right 0 0 5 9 (-115134239152676) false).map Grid.toRows)
private def box12117_12_gram4_left : Option (Grid 12) := box12117_12_gram4_leftRows.map Grid.ofRows
private theorem box12117_12_gram4_left_eq : splitChild? row12117Orientation.signs box12117_12_gram0_right 0 0 5 9 (-115134239152676) false = box12117_12_gram4_left := by decide +kernel

private def box12117_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram0_right 0 0 5 9 (-115134239152676) true).map Grid.toRows)
private def box12117_12_gram4_right : Option (Grid 12) := box12117_12_gram4_rightRows.map Grid.ofRows
private theorem box12117_12_gram4_right_eq : splitChild? row12117Orientation.signs box12117_12_gram0_right 0 0 5 9 (-115134239152676) true = box12117_12_gram4_right := by decide +kernel

private theorem box12117_12_gram5_run : box12117_12_gram4_left.bind (run row12117Orientation.signs 0 0x0) = box12117_12_gram4_left :=
  run_from_zero row12117Orientation.signs 0 box12117_12_gram4_left

private def box12117_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram4_left 0 0 5 11 (-71333603349513) false).map Grid.toRows)
private def box12117_12_gram5_left : Option (Grid 12) := box12117_12_gram5_leftRows.map Grid.ofRows
private theorem box12117_12_gram5_left_eq : splitChild? row12117Orientation.signs box12117_12_gram4_left 0 0 5 11 (-71333603349513) false = box12117_12_gram5_left := by decide +kernel

private def box12117_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram4_left 0 0 5 11 (-71333603349513) true).map Grid.toRows)
private def box12117_12_gram5_right : Option (Grid 12) := box12117_12_gram5_rightRows.map Grid.ofRows
private theorem box12117_12_gram5_right_eq : splitChild? row12117Orientation.signs box12117_12_gram4_left 0 0 5 11 (-71333603349513) true = box12117_12_gram5_right := by decide +kernel

private def box12117_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram5_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495))).map Grid.toRows)
private def box12117_12_gram6_run0 : Option (Grid 12) := box12117_12_gram6_run0Rows.map Grid.ofRows
private theorem box12117_12_gram6_run0_eq : (box12117_12_gram5_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495)) = box12117_12_gram6_run0 := by decide +kernel

private theorem box12117_12_gram6_run : box12117_12_gram5_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495) = box12117_12_gram6_run0 :=
  box12117_12_gram6_run0_eq

def box12117_12_gram6 : Tree 12 := .close 10 0x3120219772969174725454ba75b974b992b5b495
private theorem box12117_12_gram6_checked : box12117_12_gram6.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box12117_12_gram6_run (by decide +kernel)

private theorem box12117_12_gram7_run : box12117_12_gram5_right.bind (run row12117Orientation.signs 0 0x0) = box12117_12_gram5_right :=
  run_from_zero row12117Orientation.signs 0 box12117_12_gram5_right

private def box12117_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram5_right 0 0 5 9 (-152527767533118) false).map Grid.toRows)
private def box12117_12_gram7_left : Option (Grid 12) := box12117_12_gram7_leftRows.map Grid.ofRows
private theorem box12117_12_gram7_left_eq : splitChild? row12117Orientation.signs box12117_12_gram5_right 0 0 5 9 (-152527767533118) false = box12117_12_gram7_left := by decide +kernel

private def box12117_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram5_right 0 0 5 9 (-152527767533118) true).map Grid.toRows)
private def box12117_12_gram7_right : Option (Grid 12) := box12117_12_gram7_rightRows.map Grid.ofRows
private theorem box12117_12_gram7_right_eq : splitChild? row12117Orientation.signs box12117_12_gram5_right 0 0 5 9 (-152527767533118) true = box12117_12_gram7_right := by decide +kernel

private def box12117_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram7_left.bind (run row12117Orientation.signs 1 0xa095))).map Grid.toRows)
private def box12117_12_gram8_run0 : Option (Grid 12) := box12117_12_gram8_run0Rows.map Grid.ofRows
private theorem box12117_12_gram8_run0_eq : (box12117_12_gram7_left.bind (run row12117Orientation.signs 1 0xa095)) = box12117_12_gram8_run0 := by decide +kernel

private theorem box12117_12_gram8_run : box12117_12_gram7_left.bind (run row12117Orientation.signs 1 0xa095) = box12117_12_gram8_run0 :=
  box12117_12_gram8_run0_eq

def box12117_12_gram8 : Tree 12 := .close 1 0xa095
private theorem box12117_12_gram8_checked : box12117_12_gram8.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box12117_12_gram8_run (by decide +kernel)

private def box12117_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram7_right.bind (run row12117Orientation.signs 1 0x75b9))).map Grid.toRows)
private def box12117_12_gram9_run0 : Option (Grid 12) := box12117_12_gram9_run0Rows.map Grid.ofRows
private theorem box12117_12_gram9_run0_eq : (box12117_12_gram7_right.bind (run row12117Orientation.signs 1 0x75b9)) = box12117_12_gram9_run0 := by decide +kernel

private theorem box12117_12_gram9_run : box12117_12_gram7_right.bind (run row12117Orientation.signs 1 0x75b9) = box12117_12_gram9_run0 :=
  box12117_12_gram9_run0_eq

private def box12117_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram9_run0 0 0 5 11 (-48960882416986) false).map Grid.toRows)
private def box12117_12_gram9_left : Option (Grid 12) := box12117_12_gram9_leftRows.map Grid.ofRows
private theorem box12117_12_gram9_left_eq : splitChild? row12117Orientation.signs box12117_12_gram9_run0 0 0 5 11 (-48960882416986) false = box12117_12_gram9_left := by decide +kernel

private def box12117_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram9_run0 0 0 5 11 (-48960882416986) true).map Grid.toRows)
private def box12117_12_gram9_right : Option (Grid 12) := box12117_12_gram9_rightRows.map Grid.ofRows
private theorem box12117_12_gram9_right_eq : splitChild? row12117Orientation.signs box12117_12_gram9_run0 0 0 5 11 (-48960882416986) true = box12117_12_gram9_right := by decide +kernel

private def box12117_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram9_left.bind (run row12117Orientation.signs 16 0x631061a463716031a19761a4a1946194917491a4a197a7b974b964b9a9b5b495))).map Grid.toRows)
private def box12117_12_gram10_run0 : Option (Grid 12) := box12117_12_gram10_run0Rows.map Grid.ofRows
private theorem box12117_12_gram10_run0_eq : (box12117_12_gram9_left.bind (run row12117Orientation.signs 16 0x631061a463716031a19761a4a1946194917491a4a197a7b974b964b9a9b5b495)) = box12117_12_gram10_run0 := by decide +kernel

private theorem box12117_12_gram10_run : box12117_12_gram9_left.bind (run row12117Orientation.signs 16 0x631061a463716031a19761a4a1946194917491a4a197a7b974b964b9a9b5b495) = box12117_12_gram10_run0 :=
  box12117_12_gram10_run0_eq

def box12117_12_gram10 : Tree 12 := .close 16 0x631061a463716031a19761a4a1946194917491a4a197a7b974b964b9a9b5b495
private theorem box12117_12_gram10_checked : box12117_12_gram10.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box12117_12_gram10_run (by decide +kernel)

private def box12117_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram9_right.bind (run row12117Orientation.signs 28 0x621021b5b1a461a45174603151985497a197519761a461945194917475baa19791a4a7b974b9a19791a4a197a964a7b964b9b4a9a796a9b5))).map Grid.toRows)
private def box12117_12_gram11_run0 : Option (Grid 12) := box12117_12_gram11_run0Rows.map Grid.ofRows
private theorem box12117_12_gram11_run0_eq : (box12117_12_gram9_right.bind (run row12117Orientation.signs 28 0x621021b5b1a461a45174603151985497a197519761a461945194917475baa19791a4a7b974b9a19791a4a197a964a7b964b9b4a9a796a9b5)) = box12117_12_gram11_run0 := by decide +kernel

private theorem box12117_12_gram11_run : box12117_12_gram9_right.bind (run row12117Orientation.signs 28 0x621021b5b1a461a45174603151985497a197519761a461945194917475baa19791a4a7b974b9a19791a4a197a964a7b964b9b4a9a796a9b5) = box12117_12_gram11_run0 :=
  box12117_12_gram11_run0_eq

def box12117_12_gram11 : Tree 12 := .close 28 0x621021b5b1a461a45174603151985497a197519761a461945194917475baa19791a4a7b974b9a19791a4a197a964a7b964b9b4a9a796a9b5
private theorem box12117_12_gram11_checked : box12117_12_gram11.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box12117_12_gram11_run (by decide +kernel)

def box12117_12_gram9 : Tree 12 := .split 1 0x75b9 5 11 (-48960882416986) box12117_12_gram10 box12117_12_gram11
private theorem box12117_12_gram9_checked : box12117_12_gram9.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box12117_12_gram9_run box12117_12_gram9_left_eq box12117_12_gram9_right_eq box12117_12_gram10_checked box12117_12_gram11_checked

def box12117_12_gram7 : Tree 12 := .split 0 0x0 5 9 (-152527767533118) box12117_12_gram8 box12117_12_gram9
private theorem box12117_12_gram7_checked : box12117_12_gram7.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box12117_12_gram7_run box12117_12_gram7_left_eq box12117_12_gram7_right_eq box12117_12_gram8_checked box12117_12_gram9_checked

def box12117_12_gram5 : Tree 12 := .split 0 0x0 5 11 (-71333603349513) box12117_12_gram6 box12117_12_gram7
private theorem box12117_12_gram5_checked : box12117_12_gram5.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box12117_12_gram5_run box12117_12_gram5_left_eq box12117_12_gram5_right_eq box12117_12_gram6_checked box12117_12_gram7_checked

private theorem box12117_12_gram12_run : box12117_12_gram4_right.bind (run row12117Orientation.signs 0 0x0) = box12117_12_gram4_right :=
  run_from_zero row12117Orientation.signs 0 box12117_12_gram4_right

private def box12117_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram4_right 0 0 5 11 (-71333603349513) false).map Grid.toRows)
private def box12117_12_gram12_left : Option (Grid 12) := box12117_12_gram12_leftRows.map Grid.ofRows
private theorem box12117_12_gram12_left_eq : splitChild? row12117Orientation.signs box12117_12_gram4_right 0 0 5 11 (-71333603349513) false = box12117_12_gram12_left := by decide +kernel

private def box12117_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram4_right 0 0 5 11 (-71333603349513) true).map Grid.toRows)
private def box12117_12_gram12_right : Option (Grid 12) := box12117_12_gram12_rightRows.map Grid.ofRows
private theorem box12117_12_gram12_right_eq : splitChild? row12117Orientation.signs box12117_12_gram4_right 0 0 5 11 (-71333603349513) true = box12117_12_gram12_right := by decide +kernel

private def box12117_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram12_left.bind (run row12117Orientation.signs 2 0x75b853b8))).map Grid.toRows)
private def box12117_12_gram13_run0 : Option (Grid 12) := box12117_12_gram13_run0Rows.map Grid.ofRows
private theorem box12117_12_gram13_run0_eq : (box12117_12_gram12_left.bind (run row12117Orientation.signs 2 0x75b853b8)) = box12117_12_gram13_run0 := by decide +kernel

private theorem box12117_12_gram13_run : box12117_12_gram12_left.bind (run row12117Orientation.signs 2 0x75b853b8) = box12117_12_gram13_run0 :=
  box12117_12_gram13_run0_eq

private def box12117_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram13_run0 0 0 5 9 (-70861200318567) false).map Grid.toRows)
private def box12117_12_gram13_left : Option (Grid 12) := box12117_12_gram13_leftRows.map Grid.ofRows
private theorem box12117_12_gram13_left_eq : splitChild? row12117Orientation.signs box12117_12_gram13_run0 0 0 5 9 (-70861200318567) false = box12117_12_gram13_left := by decide +kernel

private def box12117_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram13_run0 0 0 5 9 (-70861200318567) true).map Grid.toRows)
private def box12117_12_gram13_right : Option (Grid 12) := box12117_12_gram13_rightRows.map Grid.ofRows
private theorem box12117_12_gram13_right_eq : splitChild? row12117Orientation.signs box12117_12_gram13_run0 0 0 5 9 (-70861200318567) true = box12117_12_gram13_right := by decide +kernel

private def box12117_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram13_left.bind (run row12117Orientation.signs 3 0x54ba7596b495))).map Grid.toRows)
private def box12117_12_gram14_run0 : Option (Grid 12) := box12117_12_gram14_run0Rows.map Grid.ofRows
private theorem box12117_12_gram14_run0_eq : (box12117_12_gram13_left.bind (run row12117Orientation.signs 3 0x54ba7596b495)) = box12117_12_gram14_run0 := by decide +kernel

private theorem box12117_12_gram14_run : box12117_12_gram13_left.bind (run row12117Orientation.signs 3 0x54ba7596b495) = box12117_12_gram14_run0 :=
  box12117_12_gram14_run0_eq

private def box12117_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram14_run0 0 0 5 11 (-93706324282041) false).map Grid.toRows)
private def box12117_12_gram14_left : Option (Grid 12) := box12117_12_gram14_leftRows.map Grid.ofRows
private theorem box12117_12_gram14_left_eq : splitChild? row12117Orientation.signs box12117_12_gram14_run0 0 0 5 11 (-93706324282041) false = box12117_12_gram14_left := by decide +kernel

private def box12117_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram14_run0 0 0 5 11 (-93706324282041) true).map Grid.toRows)
private def box12117_12_gram14_right : Option (Grid 12) := box12117_12_gram14_rightRows.map Grid.ofRows
private theorem box12117_12_gram14_right_eq : splitChild? row12117Orientation.signs box12117_12_gram14_run0 0 0 5 11 (-93706324282041) true = box12117_12_gram14_right := by decide +kernel

private def box12117_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram14_left.bind (run row12117Orientation.signs 7 0x7296728575b974b992b582b5b495))).map Grid.toRows)
private def box12117_12_gram15_run0 : Option (Grid 12) := box12117_12_gram15_run0Rows.map Grid.ofRows
private theorem box12117_12_gram15_run0_eq : (box12117_12_gram14_left.bind (run row12117Orientation.signs 7 0x7296728575b974b992b582b5b495)) = box12117_12_gram15_run0 := by decide +kernel

private theorem box12117_12_gram15_run : box12117_12_gram14_left.bind (run row12117Orientation.signs 7 0x7296728575b974b992b582b5b495) = box12117_12_gram15_run0 :=
  box12117_12_gram15_run0_eq

private def box12117_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram15_run0 0 0 5 9 (-92997719735622) false).map Grid.toRows)
private def box12117_12_gram15_left : Option (Grid 12) := box12117_12_gram15_leftRows.map Grid.ofRows
private theorem box12117_12_gram15_left_eq : splitChild? row12117Orientation.signs box12117_12_gram15_run0 0 0 5 9 (-92997719735622) false = box12117_12_gram15_left := by decide +kernel

private def box12117_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram15_run0 0 0 5 9 (-92997719735622) true).map Grid.toRows)
private def box12117_12_gram15_right : Option (Grid 12) := box12117_12_gram15_rightRows.map Grid.ofRows
private theorem box12117_12_gram15_right_eq : splitChild? row12117Orientation.signs box12117_12_gram15_run0 0 0 5 9 (-92997719735622) true = box12117_12_gram15_right := by decide +kernel

private def box12117_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram15_left.bind (run row12117Orientation.signs 7 0x31202197917474b9729692b5b495))).map Grid.toRows)
private def box12117_12_gram16_run0 : Option (Grid 12) := box12117_12_gram16_run0Rows.map Grid.ofRows
private theorem box12117_12_gram16_run0_eq : (box12117_12_gram15_left.bind (run row12117Orientation.signs 7 0x31202197917474b9729692b5b495)) = box12117_12_gram16_run0 := by decide +kernel

private theorem box12117_12_gram16_run : box12117_12_gram15_left.bind (run row12117Orientation.signs 7 0x31202197917474b9729692b5b495) = box12117_12_gram16_run0 :=
  box12117_12_gram16_run0_eq

def box12117_12_gram16 : Tree 12 := .close 7 0x31202197917474b9729692b5b495
private theorem box12117_12_gram16_checked : box12117_12_gram16.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box12117_12_gram16_run (by decide +kernel)

private def box12117_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram15_right.bind (run row12117Orientation.signs 2 0x75b97596))).map Grid.toRows)
private def box12117_12_gram17_run0 : Option (Grid 12) := box12117_12_gram17_run0Rows.map Grid.ofRows
private theorem box12117_12_gram17_run0_eq : (box12117_12_gram15_right.bind (run row12117Orientation.signs 2 0x75b97596)) = box12117_12_gram17_run0 := by decide +kernel

private theorem box12117_12_gram17_run : box12117_12_gram15_right.bind (run row12117Orientation.signs 2 0x75b97596) = box12117_12_gram17_run0 :=
  box12117_12_gram17_run0_eq

private def box12117_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram17_run0 0 0 5 11 (-104892684748305) false).map Grid.toRows)
private def box12117_12_gram17_left : Option (Grid 12) := box12117_12_gram17_leftRows.map Grid.ofRows
private theorem box12117_12_gram17_left_eq : splitChild? row12117Orientation.signs box12117_12_gram17_run0 0 0 5 11 (-104892684748305) false = box12117_12_gram17_left := by decide +kernel

private def box12117_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram17_run0 0 0 5 11 (-104892684748305) true).map Grid.toRows)
private def box12117_12_gram17_right : Option (Grid 12) := box12117_12_gram17_rightRows.map Grid.ofRows
private theorem box12117_12_gram17_right_eq : splitChild? row12117Orientation.signs box12117_12_gram17_run0 0 0 5 11 (-104892684748305) true = box12117_12_gram17_right := by decide +kernel

private def box12117_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram17_left.bind (run row12117Orientation.signs 30 0x6031632121306120321063b7219761a461949174b3722130a197a7b5328591a4a964607275b974b964b953b8a1977296a9b5a7b592b582b5b8a5b495))).map Grid.toRows)
private def box12117_12_gram18_run0 : Option (Grid 12) := box12117_12_gram18_run0Rows.map Grid.ofRows
private theorem box12117_12_gram18_run0_eq : (box12117_12_gram17_left.bind (run row12117Orientation.signs 30 0x6031632121306120321063b7219761a461949174b3722130a197a7b5328591a4a964607275b974b964b953b8a1977296a9b5a7b592b582b5b8a5b495)) = box12117_12_gram18_run0 := by decide +kernel

private theorem box12117_12_gram18_run : box12117_12_gram17_left.bind (run row12117Orientation.signs 30 0x6031632121306120321063b7219761a461949174b3722130a197a7b5328591a4a964607275b974b964b953b8a1977296a9b5a7b592b582b5b8a5b495) = box12117_12_gram18_run0 :=
  box12117_12_gram18_run0_eq

def box12117_12_gram18 : Tree 12 := .close 30 0x6031632121306120321063b7219761a461949174b3722130a197a7b5328591a4a964607275b974b964b953b8a1977296a9b5a7b592b582b5b8a5b495
private theorem box12117_12_gram18_checked : box12117_12_gram18.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box12117_12_gram18_run (by decide +kernel)

private def box12117_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram17_right.bind (run row12117Orientation.signs 19 0x612021977296917661a492716031a19761a461949174a19791a4a19791a4a197a7b575b9a9b5))).map Grid.toRows)
private def box12117_12_gram19_run0 : Option (Grid 12) := box12117_12_gram19_run0Rows.map Grid.ofRows
private theorem box12117_12_gram19_run0_eq : (box12117_12_gram17_right.bind (run row12117Orientation.signs 19 0x612021977296917661a492716031a19761a461949174a19791a4a19791a4a197a7b575b9a9b5)) = box12117_12_gram19_run0 := by decide +kernel

private theorem box12117_12_gram19_run : box12117_12_gram17_right.bind (run row12117Orientation.signs 19 0x612021977296917661a492716031a19761a461949174a19791a4a19791a4a197a7b575b9a9b5) = box12117_12_gram19_run0 :=
  box12117_12_gram19_run0_eq

def box12117_12_gram19 : Tree 12 := .close 19 0x612021977296917661a492716031a19761a461949174a19791a4a19791a4a197a7b575b9a9b5
private theorem box12117_12_gram19_checked : box12117_12_gram19.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box12117_12_gram19_run (by decide +kernel)

def box12117_12_gram17 : Tree 12 := .split 2 0x75b97596 5 11 (-104892684748305) box12117_12_gram18 box12117_12_gram19
private theorem box12117_12_gram17_checked : box12117_12_gram17.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box12117_12_gram17_run box12117_12_gram17_left_eq box12117_12_gram17_right_eq box12117_12_gram18_checked box12117_12_gram19_checked

def box12117_12_gram15 : Tree 12 := .split 7 0x7296728575b974b992b582b5b495 5 9 (-92997719735622) box12117_12_gram16 box12117_12_gram17
private theorem box12117_12_gram15_checked : box12117_12_gram15.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box12117_12_gram15_run box12117_12_gram15_left_eq box12117_12_gram15_right_eq box12117_12_gram16_checked box12117_12_gram17_checked

private theorem box12117_12_gram20_run : box12117_12_gram14_right.bind (run row12117Orientation.signs 0 0x0) = box12117_12_gram14_right :=
  run_from_zero row12117Orientation.signs 0 box12117_12_gram14_right

private def box12117_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram14_right 0 0 5 9 (-92997719735622) false).map Grid.toRows)
private def box12117_12_gram20_left : Option (Grid 12) := box12117_12_gram20_leftRows.map Grid.ofRows
private theorem box12117_12_gram20_left_eq : splitChild? row12117Orientation.signs box12117_12_gram14_right 0 0 5 9 (-92997719735622) false = box12117_12_gram20_left := by decide +kernel

private def box12117_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram14_right 0 0 5 9 (-92997719735622) true).map Grid.toRows)
private def box12117_12_gram20_right : Option (Grid 12) := box12117_12_gram20_rightRows.map Grid.ofRows
private theorem box12117_12_gram20_right_eq : splitChild? row12117Orientation.signs box12117_12_gram14_right 0 0 5 9 (-92997719735622) true = box12117_12_gram20_right := by decide +kernel

private def box12117_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram20_left.bind (run row12117Orientation.signs 9 0xa7b9a96475b974b964b9a796a9b592b5b495))).map Grid.toRows)
private def box12117_12_gram21_run0 : Option (Grid 12) := box12117_12_gram21_run0Rows.map Grid.ofRows
private theorem box12117_12_gram21_run0_eq : (box12117_12_gram20_left.bind (run row12117Orientation.signs 9 0xa7b9a96475b974b964b9a796a9b592b5b495)) = box12117_12_gram21_run0 := by decide +kernel

private theorem box12117_12_gram21_run : box12117_12_gram20_left.bind (run row12117Orientation.signs 9 0xa7b9a96475b974b964b9a796a9b592b5b495) = box12117_12_gram21_run0 :=
  box12117_12_gram21_run0_eq

private def box12117_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram21_run0 0 0 5 11 (-82519963815777) false).map Grid.toRows)
private def box12117_12_gram21_left : Option (Grid 12) := box12117_12_gram21_leftRows.map Grid.ofRows
private theorem box12117_12_gram21_left_eq : splitChild? row12117Orientation.signs box12117_12_gram21_run0 0 0 5 11 (-82519963815777) false = box12117_12_gram21_left := by decide +kernel

private def box12117_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram21_run0 0 0 5 11 (-82519963815777) true).map Grid.toRows)
private def box12117_12_gram21_right : Option (Grid 12) := box12117_12_gram21_rightRows.map Grid.ofRows
private theorem box12117_12_gram21_right_eq : splitChild? row12117Orientation.signs box12117_12_gram21_run0 0 0 5 11 (-82519963815777) true = box12117_12_gram21_right := by decide +kernel

private def box12117_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram21_left.bind (run row12117Orientation.signs 22 0xb273b3727291b2719271b321213032102197b1a4a1949174b17291a4b17474b9a1977296a9b592b572b5b495))).map Grid.toRows)
private def box12117_12_gram22_run0 : Option (Grid 12) := box12117_12_gram22_run0Rows.map Grid.ofRows
private theorem box12117_12_gram22_run0_eq : (box12117_12_gram21_left.bind (run row12117Orientation.signs 22 0xb273b3727291b2719271b321213032102197b1a4a1949174b17291a4b17474b9a1977296a9b592b572b5b495)) = box12117_12_gram22_run0 := by decide +kernel

private theorem box12117_12_gram22_run : box12117_12_gram21_left.bind (run row12117Orientation.signs 22 0xb273b3727291b2719271b321213032102197b1a4a1949174b17291a4b17474b9a1977296a9b592b572b5b495) = box12117_12_gram22_run0 :=
  box12117_12_gram22_run0_eq

def box12117_12_gram22 : Tree 12 := .close 22 0xb273b3727291b2719271b321213032102197b1a4a1949174b17291a4b17474b9a1977296a9b592b572b5b495
private theorem box12117_12_gram22_checked : box12117_12_gram22.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box12117_12_gram22_run (by decide +kernel)

private def box12117_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram21_right.bind (run row12117Orientation.signs 31 0x612021b5b1a461a4517460326371213032105198a19751972197b176b1a461a4619451949174a19791a4a197759691a4a7b965b9a197a7967296a9b572b5))).map Grid.toRows)
private def box12117_12_gram23_run0 : Option (Grid 12) := box12117_12_gram23_run0Rows.map Grid.ofRows
private theorem box12117_12_gram23_run0_eq : (box12117_12_gram21_right.bind (run row12117Orientation.signs 31 0x612021b5b1a461a4517460326371213032105198a19751972197b176b1a461a4619451949174a19791a4a197759691a4a7b965b9a197a7967296a9b572b5)) = box12117_12_gram23_run0 := by decide +kernel

private theorem box12117_12_gram23_run : box12117_12_gram21_right.bind (run row12117Orientation.signs 31 0x612021b5b1a461a4517460326371213032105198a19751972197b176b1a461a4619451949174a19791a4a197759691a4a7b965b9a197a7967296a9b572b5) = box12117_12_gram23_run0 :=
  box12117_12_gram23_run0_eq

def box12117_12_gram23 : Tree 12 := .close 31 0x612021b5b1a461a4517460326371213032105198a19751972197b176b1a461a4619451949174a19791a4a197759691a4a7b965b9a197a7967296a9b572b5
private theorem box12117_12_gram23_checked : box12117_12_gram23.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box12117_12_gram23_run (by decide +kernel)

def box12117_12_gram21 : Tree 12 := .split 9 0xa7b9a96475b974b964b9a796a9b592b5b495 5 11 (-82519963815777) box12117_12_gram22 box12117_12_gram23
private theorem box12117_12_gram21_checked : box12117_12_gram21.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box12117_12_gram21_run box12117_12_gram21_left_eq box12117_12_gram21_right_eq box12117_12_gram22_checked box12117_12_gram23_checked

private def box12117_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram20_right.bind (run row12117Orientation.signs 3 0x749575b97596))).map Grid.toRows)
private def box12117_12_gram24_run0 : Option (Grid 12) := box12117_12_gram24_run0Rows.map Grid.ofRows
private theorem box12117_12_gram24_run0_eq : (box12117_12_gram20_right.bind (run row12117Orientation.signs 3 0x749575b97596)) = box12117_12_gram24_run0 := by decide +kernel

private theorem box12117_12_gram24_run : box12117_12_gram20_right.bind (run row12117Orientation.signs 3 0x749575b97596) = box12117_12_gram24_run0 :=
  box12117_12_gram24_run0_eq

private def box12117_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram24_run0 0 0 5 11 (-82519963815777) false).map Grid.toRows)
private def box12117_12_gram24_left : Option (Grid 12) := box12117_12_gram24_leftRows.map Grid.ofRows
private theorem box12117_12_gram24_left_eq : splitChild? row12117Orientation.signs box12117_12_gram24_run0 0 0 5 11 (-82519963815777) false = box12117_12_gram24_left := by decide +kernel

private def box12117_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram24_run0 0 0 5 11 (-82519963815777) true).map Grid.toRows)
private def box12117_12_gram24_right : Option (Grid 12) := box12117_12_gram24_rightRows.map Grid.ofRows
private theorem box12117_12_gram24_right_eq : splitChild? row12117Orientation.signs box12117_12_gram24_run0 0 0 5 11 (-82519963815777) true = box12117_12_gram24_right := by decide +kernel

private def box12117_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram24_left.bind (run row12117Orientation.signs 24 0x41bab17661a46194a164615251b8a1976175b1a491a45174a197519791a451a454ba65b974b9a197a9b5a7b5b895b495))).map Grid.toRows)
private def box12117_12_gram25_run0 : Option (Grid 12) := box12117_12_gram25_run0Rows.map Grid.ofRows
private theorem box12117_12_gram25_run0_eq : (box12117_12_gram24_left.bind (run row12117Orientation.signs 24 0x41bab17661a46194a164615251b8a1976175b1a491a45174a197519791a451a454ba65b974b9a197a9b5a7b5b895b495)) = box12117_12_gram25_run0 := by decide +kernel

private theorem box12117_12_gram25_run : box12117_12_gram24_left.bind (run row12117Orientation.signs 24 0x41bab17661a46194a164615251b8a1976175b1a491a45174a197519791a451a454ba65b974b9a197a9b5a7b5b895b495) = box12117_12_gram25_run0 :=
  box12117_12_gram25_run0_eq

def box12117_12_gram25 : Tree 12 := .close 24 0x41bab17661a46194a164615251b8a1976175b1a491a45174a197519791a451a454ba65b974b9a197a9b5a7b5b895b495
private theorem box12117_12_gram25_checked : box12117_12_gram25.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box12117_12_gram25_run (by decide +kernel)

private def box12117_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram24_right.bind (run row12117Orientation.signs 29 0x51a7a1975197a9b5a7b571b5b1759175b1a491a4a19451747541b1a8a1975197a976a7b5917591a451a4517375b953b8a197a9b5a8b5a7b5b895))).map Grid.toRows)
private def box12117_12_gram26_run0 : Option (Grid 12) := box12117_12_gram26_run0Rows.map Grid.ofRows
private theorem box12117_12_gram26_run0_eq : (box12117_12_gram24_right.bind (run row12117Orientation.signs 29 0x51a7a1975197a9b5a7b571b5b1759175b1a491a4a19451747541b1a8a1975197a976a7b5917591a451a4517375b953b8a197a9b5a8b5a7b5b895)) = box12117_12_gram26_run0 := by decide +kernel

private theorem box12117_12_gram26_run : box12117_12_gram24_right.bind (run row12117Orientation.signs 29 0x51a7a1975197a9b5a7b571b5b1759175b1a491a4a19451747541b1a8a1975197a976a7b5917591a451a4517375b953b8a197a9b5a8b5a7b5b895) = box12117_12_gram26_run0 :=
  box12117_12_gram26_run0_eq

def box12117_12_gram26 : Tree 12 := .close 29 0x51a7a1975197a9b5a7b571b5b1759175b1a491a4a19451747541b1a8a1975197a976a7b5917591a451a4517375b953b8a197a9b5a8b5a7b5b895
private theorem box12117_12_gram26_checked : box12117_12_gram26.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box12117_12_gram26_run (by decide +kernel)

def box12117_12_gram24 : Tree 12 := .split 3 0x749575b97596 5 11 (-82519963815777) box12117_12_gram25 box12117_12_gram26
private theorem box12117_12_gram24_checked : box12117_12_gram24.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box12117_12_gram24_run box12117_12_gram24_left_eq box12117_12_gram24_right_eq box12117_12_gram25_checked box12117_12_gram26_checked

def box12117_12_gram20 : Tree 12 := .split 0 0x0 5 9 (-92997719735622) box12117_12_gram21 box12117_12_gram24
private theorem box12117_12_gram20_checked : box12117_12_gram20.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box12117_12_gram20_run box12117_12_gram20_left_eq box12117_12_gram20_right_eq box12117_12_gram21_checked box12117_12_gram24_checked

def box12117_12_gram14 : Tree 12 := .split 3 0x54ba7596b495 5 11 (-93706324282041) box12117_12_gram15 box12117_12_gram20
private theorem box12117_12_gram14_checked : box12117_12_gram14.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box12117_12_gram14_run box12117_12_gram14_left_eq box12117_12_gram14_right_eq box12117_12_gram15_checked box12117_12_gram20_checked

private def box12117_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram13_right.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_12_gram27_run0 : Option (Grid 12) := box12117_12_gram27_run0Rows.map Grid.ofRows
private theorem box12117_12_gram27_run0_eq : (box12117_12_gram13_right.bind (run row12117Orientation.signs 1 0x7596)) = box12117_12_gram27_run0 := by decide +kernel

private theorem box12117_12_gram27_run : box12117_12_gram13_right.bind (run row12117Orientation.signs 1 0x7596) = box12117_12_gram27_run0 :=
  box12117_12_gram27_run0_eq

private def box12117_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram27_run0 0 0 5 11 (-93706324282041) false).map Grid.toRows)
private def box12117_12_gram27_left : Option (Grid 12) := box12117_12_gram27_leftRows.map Grid.ofRows
private theorem box12117_12_gram27_left_eq : splitChild? row12117Orientation.signs box12117_12_gram27_run0 0 0 5 11 (-93706324282041) false = box12117_12_gram27_left := by decide +kernel

private def box12117_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram27_run0 0 0 5 11 (-93706324282041) true).map Grid.toRows)
private def box12117_12_gram27_right : Option (Grid 12) := box12117_12_gram27_rightRows.map Grid.ofRows
private theorem box12117_12_gram27_right_eq : splitChild? row12117Orientation.signs box12117_12_gram27_run0 0 0 5 11 (-93706324282041) true = box12117_12_gram27_right := by decide +kernel

private def box12117_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram27_left.bind (run row12117Orientation.signs 2 0x53b8a8b5))).map Grid.toRows)
private def box12117_12_gram28_run0 : Option (Grid 12) := box12117_12_gram28_run0Rows.map Grid.ofRows
private theorem box12117_12_gram28_run0_eq : (box12117_12_gram27_left.bind (run row12117Orientation.signs 2 0x53b8a8b5)) = box12117_12_gram28_run0 := by decide +kernel

private theorem box12117_12_gram28_run : box12117_12_gram27_left.bind (run row12117Orientation.signs 2 0x53b8a8b5) = box12117_12_gram28_run0 :=
  box12117_12_gram28_run0_eq

private def box12117_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram28_run0 0 0 5 9 (-48724680901513) false).map Grid.toRows)
private def box12117_12_gram28_left : Option (Grid 12) := box12117_12_gram28_leftRows.map Grid.ofRows
private theorem box12117_12_gram28_left_eq : splitChild? row12117Orientation.signs box12117_12_gram28_run0 0 0 5 9 (-48724680901513) false = box12117_12_gram28_left := by decide +kernel

private def box12117_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram28_run0 0 0 5 9 (-48724680901513) true).map Grid.toRows)
private def box12117_12_gram28_right : Option (Grid 12) := box12117_12_gram28_rightRows.map Grid.ofRows
private theorem box12117_12_gram28_right_eq : splitChild? row12117Orientation.signs box12117_12_gram28_run0 0 0 5 9 (-48724680901513) true = box12117_12_gram28_right := by decide +kernel

private def box12117_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram28_left.bind (run row12117Orientation.signs 3 0x54ba75b9b495))).map Grid.toRows)
private def box12117_12_gram29_run0 : Option (Grid 12) := box12117_12_gram29_run0Rows.map Grid.ofRows
private theorem box12117_12_gram29_run0_eq : (box12117_12_gram28_left.bind (run row12117Orientation.signs 3 0x54ba75b9b495)) = box12117_12_gram29_run0 := by decide +kernel

private theorem box12117_12_gram29_run : box12117_12_gram28_left.bind (run row12117Orientation.signs 3 0x54ba75b9b495) = box12117_12_gram29_run0 :=
  box12117_12_gram29_run0_eq

private def box12117_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram29_run0 0 0 5 11 (-104892684748305) false).map Grid.toRows)
private def box12117_12_gram29_left : Option (Grid 12) := box12117_12_gram29_leftRows.map Grid.ofRows
private theorem box12117_12_gram29_left_eq : splitChild? row12117Orientation.signs box12117_12_gram29_run0 0 0 5 11 (-104892684748305) false = box12117_12_gram29_left := by decide +kernel

private def box12117_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram29_run0 0 0 5 11 (-104892684748305) true).map Grid.toRows)
private def box12117_12_gram29_right : Option (Grid 12) := box12117_12_gram29_rightRows.map Grid.ofRows
private theorem box12117_12_gram29_right_eq : splitChild? row12117Orientation.signs box12117_12_gram29_run0 0 0 5 11 (-104892684748305) true = box12117_12_gram29_right := by decide +kernel

private def box12117_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram29_left.bind (run row12117Orientation.signs 14 0x5198519791a4a197a9b5a98591a4a197a187a976a9b5a8b5a7b5b8a5))).map Grid.toRows)
private def box12117_12_gram30_run0 : Option (Grid 12) := box12117_12_gram30_run0Rows.map Grid.ofRows
private theorem box12117_12_gram30_run0_eq : (box12117_12_gram29_left.bind (run row12117Orientation.signs 14 0x5198519791a4a197a9b5a98591a4a197a187a976a9b5a8b5a7b5b8a5)) = box12117_12_gram30_run0 := by decide +kernel

private theorem box12117_12_gram30_run : box12117_12_gram29_left.bind (run row12117Orientation.signs 14 0x5198519791a4a197a9b5a98591a4a197a187a976a9b5a8b5a7b5b8a5) = box12117_12_gram30_run0 :=
  box12117_12_gram30_run0_eq

def box12117_12_gram30 : Tree 12 := .close 14 0x5198519791a4a197a9b5a98591a4a197a187a976a9b5a8b5a7b5b8a5
private theorem box12117_12_gram30_checked : box12117_12_gram30.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box12117_12_gram30_run (by decide +kernel)

private def box12117_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram29_right.bind (run row12117Orientation.signs 15 0x917591a451a4a194a197a187a9b5a7b587b59175a964517375b964b9b495))).map Grid.toRows)
private def box12117_12_gram31_run0 : Option (Grid 12) := box12117_12_gram31_run0Rows.map Grid.ofRows
private theorem box12117_12_gram31_run0_eq : (box12117_12_gram29_right.bind (run row12117Orientation.signs 15 0x917591a451a4a194a197a187a9b5a7b587b59175a964517375b964b9b495)) = box12117_12_gram31_run0 := by decide +kernel

private theorem box12117_12_gram31_run : box12117_12_gram29_right.bind (run row12117Orientation.signs 15 0x917591a451a4a194a197a187a9b5a7b587b59175a964517375b964b9b495) = box12117_12_gram31_run0 :=
  box12117_12_gram31_run0_eq

def box12117_12_gram31 : Tree 12 := .close 15 0x917591a451a4a194a197a187a9b5a7b587b59175a964517375b964b9b495
private theorem box12117_12_gram31_checked : box12117_12_gram31.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box12117_12_gram31_run (by decide +kernel)

def box12117_12_gram29 : Tree 12 := .split 3 0x54ba75b9b495 5 11 (-104892684748305) box12117_12_gram30 box12117_12_gram31
private theorem box12117_12_gram29_checked : box12117_12_gram29.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box12117_12_gram29_run box12117_12_gram29_left_eq box12117_12_gram29_right_eq box12117_12_gram30_checked box12117_12_gram31_checked

private def box12117_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram28_right.bind (run row12117Orientation.signs 15 0x519881a751a7519791a4a194a187a976a7b5879591755183517375b97598))).map Grid.toRows)
private def box12117_12_gram32_run0 : Option (Grid 12) := box12117_12_gram32_run0Rows.map Grid.ofRows
private theorem box12117_12_gram32_run0_eq : (box12117_12_gram28_right.bind (run row12117Orientation.signs 15 0x519881a751a7519791a4a194a187a976a7b5879591755183517375b97598)) = box12117_12_gram32_run0 := by decide +kernel

private theorem box12117_12_gram32_run : box12117_12_gram28_right.bind (run row12117Orientation.signs 15 0x519881a751a7519791a4a194a187a976a7b5879591755183517375b97598) = box12117_12_gram32_run0 :=
  box12117_12_gram32_run0_eq

def box12117_12_gram32 : Tree 12 := .close 15 0x519881a751a7519791a4a194a187a976a7b5879591755183517375b97598
private theorem box12117_12_gram32_checked : box12117_12_gram32.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box12117_12_gram32_run (by decide +kernel)

def box12117_12_gram28 : Tree 12 := .split 2 0x53b8a8b5 5 9 (-48724680901513) box12117_12_gram29 box12117_12_gram32
private theorem box12117_12_gram28_checked : box12117_12_gram28.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram27_left = true :=
  Tree.checkToFrom_split_eq box12117_12_gram28_run box12117_12_gram28_left_eq box12117_12_gram28_right_eq box12117_12_gram29_checked box12117_12_gram32_checked

private def box12117_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram27_right.bind (run row12117Orientation.signs 4 0xa7b5517375b9a8b5))).map Grid.toRows)
private def box12117_12_gram33_run0 : Option (Grid 12) := box12117_12_gram33_run0Rows.map Grid.ofRows
private theorem box12117_12_gram33_run0_eq : (box12117_12_gram27_right.bind (run row12117Orientation.signs 4 0xa7b5517375b9a8b5)) = box12117_12_gram33_run0 := by decide +kernel

private theorem box12117_12_gram33_run : box12117_12_gram27_right.bind (run row12117Orientation.signs 4 0xa7b5517375b9a8b5) = box12117_12_gram33_run0 :=
  box12117_12_gram33_run0_eq

private def box12117_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram33_run0 0 0 5 9 (-48724680901513) false).map Grid.toRows)
private def box12117_12_gram33_left : Option (Grid 12) := box12117_12_gram33_leftRows.map Grid.ofRows
private theorem box12117_12_gram33_left_eq : splitChild? row12117Orientation.signs box12117_12_gram33_run0 0 0 5 9 (-48724680901513) false = box12117_12_gram33_left := by decide +kernel

private def box12117_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram33_run0 0 0 5 9 (-48724680901513) true).map Grid.toRows)
private def box12117_12_gram33_right : Option (Grid 12) := box12117_12_gram33_rightRows.map Grid.ofRows
private theorem box12117_12_gram33_right_eq : splitChild? row12117Orientation.signs box12117_12_gram33_run0 0 0 5 9 (-48724680901513) true = box12117_12_gram33_right := by decide +kernel

private def box12117_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram33_left.bind (run row12117Orientation.signs 4 0xa1949175517375b9))).map Grid.toRows)
private def box12117_12_gram34_run0 : Option (Grid 12) := box12117_12_gram34_run0Rows.map Grid.ofRows
private theorem box12117_12_gram34_run0_eq : (box12117_12_gram33_left.bind (run row12117Orientation.signs 4 0xa1949175517375b9)) = box12117_12_gram34_run0 := by decide +kernel

private theorem box12117_12_gram34_run : box12117_12_gram33_left.bind (run row12117Orientation.signs 4 0xa1949175517375b9) = box12117_12_gram34_run0 :=
  box12117_12_gram34_run0_eq

private def box12117_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram34_run0 0 0 5 11 (-82519963815777) false).map Grid.toRows)
private def box12117_12_gram34_left : Option (Grid 12) := box12117_12_gram34_leftRows.map Grid.ofRows
private theorem box12117_12_gram34_left_eq : splitChild? row12117Orientation.signs box12117_12_gram34_run0 0 0 5 11 (-82519963815777) false = box12117_12_gram34_left := by decide +kernel

private def box12117_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram34_run0 0 0 5 11 (-82519963815777) true).map Grid.toRows)
private def box12117_12_gram34_right : Option (Grid 12) := box12117_12_gram34_rightRows.map Grid.ofRows
private theorem box12117_12_gram34_right_eq : splitChild? row12117Orientation.signs box12117_12_gram34_run0 0 0 5 11 (-82519963815777) true = box12117_12_gram34_right := by decide +kernel

private def box12117_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram34_left.bind (run row12117Orientation.signs 8 0x91a491a7a197a187a976a9b5a7b587b5))).map Grid.toRows)
private def box12117_12_gram35_run0 : Option (Grid 12) := box12117_12_gram35_run0Rows.map Grid.ofRows
private theorem box12117_12_gram35_run0_eq : (box12117_12_gram34_left.bind (run row12117Orientation.signs 8 0x91a491a7a197a187a976a9b5a7b587b5)) = box12117_12_gram35_run0 := by decide +kernel

private theorem box12117_12_gram35_run : box12117_12_gram34_left.bind (run row12117Orientation.signs 8 0x91a491a7a197a187a976a9b5a7b587b5) = box12117_12_gram35_run0 :=
  box12117_12_gram35_run0_eq

def box12117_12_gram35 : Tree 12 := .close 8 0x91a491a7a197a187a976a9b5a7b587b5
private theorem box12117_12_gram35_checked : box12117_12_gram35.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box12117_12_gram35_run (by decide +kernel)

private def box12117_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram34_right.bind (run row12117Orientation.signs 11 0x719591a4517375b9a197a187a976a9b5a8b5a7b587b5))).map Grid.toRows)
private def box12117_12_gram36_run0 : Option (Grid 12) := box12117_12_gram36_run0Rows.map Grid.ofRows
private theorem box12117_12_gram36_run0_eq : (box12117_12_gram34_right.bind (run row12117Orientation.signs 11 0x719591a4517375b9a197a187a976a9b5a8b5a7b587b5)) = box12117_12_gram36_run0 := by decide +kernel

private theorem box12117_12_gram36_run : box12117_12_gram34_right.bind (run row12117Orientation.signs 11 0x719591a4517375b9a197a187a976a9b5a8b5a7b587b5) = box12117_12_gram36_run0 :=
  box12117_12_gram36_run0_eq

def box12117_12_gram36 : Tree 12 := .close 11 0x719591a4517375b9a197a187a976a9b5a8b5a7b587b5
private theorem box12117_12_gram36_checked : box12117_12_gram36.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box12117_12_gram36_run (by decide +kernel)

def box12117_12_gram34 : Tree 12 := .split 4 0xa1949175517375b9 5 11 (-82519963815777) box12117_12_gram35 box12117_12_gram36
private theorem box12117_12_gram34_checked : box12117_12_gram34.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram33_left = true :=
  Tree.checkToFrom_split_eq box12117_12_gram34_run box12117_12_gram34_left_eq box12117_12_gram34_right_eq box12117_12_gram35_checked box12117_12_gram36_checked

private def box12117_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram33_right.bind (run row12117Orientation.signs 16 0xa197a987a187a9b5a7b58795a975917591a4a19475b97598a1878795a9859175))).map Grid.toRows)
private def box12117_12_gram37_run0 : Option (Grid 12) := box12117_12_gram37_run0Rows.map Grid.ofRows
private theorem box12117_12_gram37_run0_eq : (box12117_12_gram33_right.bind (run row12117Orientation.signs 16 0xa197a987a187a9b5a7b58795a975917591a4a19475b97598a1878795a9859175)) = box12117_12_gram37_run0 := by decide +kernel

private theorem box12117_12_gram37_run : box12117_12_gram33_right.bind (run row12117Orientation.signs 16 0xa197a987a187a9b5a7b58795a975917591a4a19475b97598a1878795a9859175) = box12117_12_gram37_run0 :=
  box12117_12_gram37_run0_eq

def box12117_12_gram37 : Tree 12 := .close 16 0xa197a987a187a9b5a7b58795a975917591a4a19475b97598a1878795a9859175
private theorem box12117_12_gram37_checked : box12117_12_gram37.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box12117_12_gram37_run (by decide +kernel)

def box12117_12_gram33 : Tree 12 := .split 4 0xa7b5517375b9a8b5 5 9 (-48724680901513) box12117_12_gram34 box12117_12_gram37
private theorem box12117_12_gram33_checked : box12117_12_gram33.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram27_right = true :=
  Tree.checkToFrom_split_eq box12117_12_gram33_run box12117_12_gram33_left_eq box12117_12_gram33_right_eq box12117_12_gram34_checked box12117_12_gram37_checked

def box12117_12_gram27 : Tree 12 := .split 1 0x7596 5 11 (-93706324282041) box12117_12_gram28 box12117_12_gram33
private theorem box12117_12_gram27_checked : box12117_12_gram27.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box12117_12_gram27_run box12117_12_gram27_left_eq box12117_12_gram27_right_eq box12117_12_gram28_checked box12117_12_gram33_checked

def box12117_12_gram13 : Tree 12 := .split 2 0x75b853b8 5 9 (-70861200318567) box12117_12_gram14 box12117_12_gram27
private theorem box12117_12_gram13_checked : box12117_12_gram13.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box12117_12_gram13_run box12117_12_gram13_left_eq box12117_12_gram13_right_eq box12117_12_gram14_checked box12117_12_gram27_checked

private def box12117_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram12_right.bind (run row12117Orientation.signs 1 0x82b5))).map Grid.toRows)
private def box12117_12_gram38_run0 : Option (Grid 12) := box12117_12_gram38_run0Rows.map Grid.ofRows
private theorem box12117_12_gram38_run0_eq : (box12117_12_gram12_right.bind (run row12117Orientation.signs 1 0x82b5)) = box12117_12_gram38_run0 := by decide +kernel

private theorem box12117_12_gram38_run : box12117_12_gram12_right.bind (run row12117Orientation.signs 1 0x82b5) = box12117_12_gram38_run0 :=
  box12117_12_gram38_run0_eq

private def box12117_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram38_run0 0 0 5 9 (-70861200318567) false).map Grid.toRows)
private def box12117_12_gram38_left : Option (Grid 12) := box12117_12_gram38_leftRows.map Grid.ofRows
private theorem box12117_12_gram38_left_eq : splitChild? row12117Orientation.signs box12117_12_gram38_run0 0 0 5 9 (-70861200318567) false = box12117_12_gram38_left := by decide +kernel

private def box12117_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram38_run0 0 0 5 9 (-70861200318567) true).map Grid.toRows)
private def box12117_12_gram38_right : Option (Grid 12) := box12117_12_gram38_rightRows.map Grid.ofRows
private theorem box12117_12_gram38_right_eq : splitChild? row12117Orientation.signs box12117_12_gram38_run0 0 0 5 9 (-70861200318567) true = box12117_12_gram38_right := by decide +kernel

private theorem box12117_12_gram39_run : box12117_12_gram38_left.bind (run row12117Orientation.signs 0 0x0) = box12117_12_gram38_left :=
  run_from_zero row12117Orientation.signs 0 box12117_12_gram38_left

private def box12117_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram38_left 0 0 5 11 (-48960882416986) false).map Grid.toRows)
private def box12117_12_gram39_left : Option (Grid 12) := box12117_12_gram39_leftRows.map Grid.ofRows
private theorem box12117_12_gram39_left_eq : splitChild? row12117Orientation.signs box12117_12_gram38_left 0 0 5 11 (-48960882416986) false = box12117_12_gram39_left := by decide +kernel

private def box12117_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram38_left 0 0 5 11 (-48960882416986) true).map Grid.toRows)
private def box12117_12_gram39_right : Option (Grid 12) := box12117_12_gram39_rightRows.map Grid.ofRows
private theorem box12117_12_gram39_right_eq : splitChild? row12117Orientation.signs box12117_12_gram38_left 0 0 5 11 (-48960882416986) true = box12117_12_gram39_right := by decide +kernel

private def box12117_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram39_left.bind (run row12117Orientation.signs 2 0x65b9b495))).map Grid.toRows)
private def box12117_12_gram40_run0 : Option (Grid 12) := box12117_12_gram40_run0Rows.map Grid.ofRows
private theorem box12117_12_gram40_run0_eq : (box12117_12_gram39_left.bind (run row12117Orientation.signs 2 0x65b9b495)) = box12117_12_gram40_run0 := by decide +kernel

private theorem box12117_12_gram40_run : box12117_12_gram39_left.bind (run row12117Orientation.signs 2 0x65b9b495) = box12117_12_gram40_run0 :=
  box12117_12_gram40_run0_eq

private def box12117_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram40_run0 0 0 5 9 (-92997719735622) false).map Grid.toRows)
private def box12117_12_gram40_left : Option (Grid 12) := box12117_12_gram40_leftRows.map Grid.ofRows
private theorem box12117_12_gram40_left_eq : splitChild? row12117Orientation.signs box12117_12_gram40_run0 0 0 5 9 (-92997719735622) false = box12117_12_gram40_left := by decide +kernel

private def box12117_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram40_run0 0 0 5 9 (-92997719735622) true).map Grid.toRows)
private def box12117_12_gram40_right : Option (Grid 12) := box12117_12_gram40_rightRows.map Grid.ofRows
private theorem box12117_12_gram40_right_eq : splitChild? row12117Orientation.signs box12117_12_gram40_run0 0 0 5 9 (-92997719735622) true = box12117_12_gram40_right := by decide +kernel

private def box12117_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram40_left.bind (run row12117Orientation.signs 2 0x75b97596))).map Grid.toRows)
private def box12117_12_gram41_run0 : Option (Grid 12) := box12117_12_gram41_run0Rows.map Grid.ofRows
private theorem box12117_12_gram41_run0_eq : (box12117_12_gram40_left.bind (run row12117Orientation.signs 2 0x75b97596)) = box12117_12_gram41_run0 := by decide +kernel

private theorem box12117_12_gram41_run : box12117_12_gram40_left.bind (run row12117Orientation.signs 2 0x75b97596) = box12117_12_gram41_run0 :=
  box12117_12_gram41_run0_eq

private def box12117_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram41_run0 0 0 5 11 (-60147242883250) false).map Grid.toRows)
private def box12117_12_gram41_left : Option (Grid 12) := box12117_12_gram41_leftRows.map Grid.ofRows
private theorem box12117_12_gram41_left_eq : splitChild? row12117Orientation.signs box12117_12_gram41_run0 0 0 5 11 (-60147242883250) false = box12117_12_gram41_left := by decide +kernel

private def box12117_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram41_run0 0 0 5 11 (-60147242883250) true).map Grid.toRows)
private def box12117_12_gram41_right : Option (Grid 12) := box12117_12_gram41_rightRows.map Grid.ofRows
private theorem box12117_12_gram41_right_eq : splitChild? row12117Orientation.signs box12117_12_gram41_run0 0 0 5 11 (-60147242883250) true = box12117_12_gram41_right := by decide +kernel

private def box12117_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram41_left.bind (run row12117Orientation.signs 24 0xb152b1322130321021b8519881b5b195b1a491a45174a197519791a451a454ba74b9a197a796a9b5a7b582b5b895b495))).map Grid.toRows)
private def box12117_12_gram42_run0 : Option (Grid 12) := box12117_12_gram42_run0Rows.map Grid.ofRows
private theorem box12117_12_gram42_run0_eq : (box12117_12_gram41_left.bind (run row12117Orientation.signs 24 0xb152b1322130321021b8519881b5b195b1a491a45174a197519791a451a454ba74b9a197a796a9b5a7b582b5b895b495)) = box12117_12_gram42_run0 := by decide +kernel

private theorem box12117_12_gram42_run : box12117_12_gram41_left.bind (run row12117Orientation.signs 24 0xb152b1322130321021b8519881b5b195b1a491a45174a197519791a451a454ba74b9a197a796a9b5a7b582b5b895b495) = box12117_12_gram42_run0 :=
  box12117_12_gram42_run0_eq

def box12117_12_gram42 : Tree 12 := .close 24 0xb152b1322130321021b8519881b5b195b1a491a45174a197519791a451a454ba74b9a197a796a9b5a7b582b5b895b495
private theorem box12117_12_gram42_checked : box12117_12_gram42.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram41_left = true :=
  Tree.checkToFrom_close_eq box12117_12_gram42_run (by decide +kernel)

private def box12117_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram41_right.bind (run row12117Orientation.signs 32 0x715451b2b1525142b132425121303210b1a8a19751972197b1a491a442b95497a1979276a7b572b542a5a285926591a4517375b965b974b9b4a9a197a9b5a8b5a7b582b5))).map Grid.toRows)
private def box12117_12_gram43_run0 : Option (Grid 12) := box12117_12_gram43_run0Rows.map Grid.ofRows
private theorem box12117_12_gram43_run0_eq : (box12117_12_gram41_right.bind (run row12117Orientation.signs 32 0x715451b2b1525142b132425121303210b1a8a19751972197b1a491a442b95497a1979276a7b572b542a5a285926591a4517375b965b974b9b4a9a197a9b5a8b5a7b582b5)) = box12117_12_gram43_run0 := by decide +kernel

private def box12117_12_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram43_run0.bind (run row12117Orientation.signs 2 0x715451b2))).map Grid.toRows)
private def box12117_12_gram43_run32 : Option (Grid 12) := box12117_12_gram43_run32Rows.map Grid.ofRows
private theorem box12117_12_gram43_run32_eq : (box12117_12_gram43_run0.bind (run row12117Orientation.signs 2 0x715451b2)) = box12117_12_gram43_run32 := by decide +kernel

private theorem box12117_12_gram43_run : box12117_12_gram41_right.bind (run row12117Orientation.signs 34 0x715451b2b1525142b132425121303210b1a8a19751972197b1a491a442b95497a1979276a7b572b542a5a285926591a4517375b965b974b9b4a9a197a9b5a8b5a7b582b5) = box12117_12_gram43_run32 :=
  run_from_eq row12117Orientation.signs 32 2 0x715451b2b1525142b132425121303210b1a8a19751972197b1a491a442b95497a1979276a7b572b542a5a285926591a4517375b965b974b9b4a9a197a9b5a8b5a7b582b5 box12117_12_gram43_run0_eq (box12117_12_gram43_run32_eq)

def box12117_12_gram43 : Tree 12 := .close 34 0x715451b2b1525142b132425121303210b1a8a19751972197b1a491a442b95497a1979276a7b572b542a5a285926591a4517375b965b974b9b4a9a197a9b5a8b5a7b582b5
private theorem box12117_12_gram43_checked : box12117_12_gram43.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram41_right = true :=
  Tree.checkToFrom_close_eq box12117_12_gram43_run (by decide +kernel)

def box12117_12_gram41 : Tree 12 := .split 2 0x75b97596 5 11 (-60147242883250) box12117_12_gram42 box12117_12_gram43
private theorem box12117_12_gram41_checked : box12117_12_gram41.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram40_left = true :=
  Tree.checkToFrom_split_eq box12117_12_gram41_run box12117_12_gram41_left_eq box12117_12_gram41_right_eq box12117_12_gram42_checked box12117_12_gram43_checked

private def box12117_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram40_right.bind (run row12117Orientation.signs 6 0xb1979175517375b953b87596))).map Grid.toRows)
private def box12117_12_gram44_run0 : Option (Grid 12) := box12117_12_gram44_run0Rows.map Grid.ofRows
private theorem box12117_12_gram44_run0_eq : (box12117_12_gram40_right.bind (run row12117Orientation.signs 6 0xb1979175517375b953b87596)) = box12117_12_gram44_run0 := by decide +kernel

private theorem box12117_12_gram44_run : box12117_12_gram40_right.bind (run row12117Orientation.signs 6 0xb1979175517375b953b87596) = box12117_12_gram44_run0 :=
  box12117_12_gram44_run0_eq

private def box12117_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram44_run0 0 0 5 11 (-60147242883250) false).map Grid.toRows)
private def box12117_12_gram44_left : Option (Grid 12) := box12117_12_gram44_leftRows.map Grid.ofRows
private theorem box12117_12_gram44_left_eq : splitChild? row12117Orientation.signs box12117_12_gram44_run0 0 0 5 11 (-60147242883250) false = box12117_12_gram44_left := by decide +kernel

private def box12117_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram44_run0 0 0 5 11 (-60147242883250) true).map Grid.toRows)
private def box12117_12_gram44_right : Option (Grid 12) := box12117_12_gram44_rightRows.map Grid.ofRows
private theorem box12117_12_gram44_right_eq : splitChild? row12117Orientation.signs box12117_12_gram44_run0 0 0 5 11 (-60147242883250) true = box12117_12_gram44_right := by decide +kernel

private def box12117_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram44_left.bind (run row12117Orientation.signs 10 0xa197a9b5a7b591a4a19475b9a197a976a9b5a7b5))).map Grid.toRows)
private def box12117_12_gram45_run0 : Option (Grid 12) := box12117_12_gram45_run0Rows.map Grid.ofRows
private theorem box12117_12_gram45_run0_eq : (box12117_12_gram44_left.bind (run row12117Orientation.signs 10 0xa197a9b5a7b591a4a19475b9a197a976a9b5a7b5)) = box12117_12_gram45_run0 := by decide +kernel

private theorem box12117_12_gram45_run : box12117_12_gram44_left.bind (run row12117Orientation.signs 10 0xa197a9b5a7b591a4a19475b9a197a976a9b5a7b5) = box12117_12_gram45_run0 :=
  box12117_12_gram45_run0_eq

def box12117_12_gram45 : Tree 12 := .close 10 0xa197a9b5a7b591a4a19475b9a197a976a9b5a7b5
private theorem box12117_12_gram45_checked : box12117_12_gram45.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram44_left = true :=
  Tree.checkToFrom_close_eq box12117_12_gram45_run (by decide +kernel)

private def box12117_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram44_right.bind (run row12117Orientation.signs 12 0xb19771b5b1759175b1a491a451a4a19475b9a197a9b5a7b5))).map Grid.toRows)
private def box12117_12_gram46_run0 : Option (Grid 12) := box12117_12_gram46_run0Rows.map Grid.ofRows
private theorem box12117_12_gram46_run0_eq : (box12117_12_gram44_right.bind (run row12117Orientation.signs 12 0xb19771b5b1759175b1a491a451a4a19475b9a197a9b5a7b5)) = box12117_12_gram46_run0 := by decide +kernel

private theorem box12117_12_gram46_run : box12117_12_gram44_right.bind (run row12117Orientation.signs 12 0xb19771b5b1759175b1a491a451a4a19475b9a197a9b5a7b5) = box12117_12_gram46_run0 :=
  box12117_12_gram46_run0_eq

def box12117_12_gram46 : Tree 12 := .close 12 0xb19771b5b1759175b1a491a451a4a19475b9a197a9b5a7b5
private theorem box12117_12_gram46_checked : box12117_12_gram46.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box12117_12_gram46_run (by decide +kernel)

def box12117_12_gram44 : Tree 12 := .split 6 0xb1979175517375b953b87596 5 11 (-60147242883250) box12117_12_gram45 box12117_12_gram46
private theorem box12117_12_gram44_checked : box12117_12_gram44.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram40_right = true :=
  Tree.checkToFrom_split_eq box12117_12_gram44_run box12117_12_gram44_left_eq box12117_12_gram44_right_eq box12117_12_gram45_checked box12117_12_gram46_checked

def box12117_12_gram40 : Tree 12 := .split 2 0x65b9b495 5 9 (-92997719735622) box12117_12_gram41 box12117_12_gram44
private theorem box12117_12_gram40_checked : box12117_12_gram40.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram39_left = true :=
  Tree.checkToFrom_split_eq box12117_12_gram40_run box12117_12_gram40_left_eq box12117_12_gram40_right_eq box12117_12_gram41_checked box12117_12_gram44_checked

private def box12117_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram39_right.bind (run row12117Orientation.signs 3 0x759665b982b5))).map Grid.toRows)
private def box12117_12_gram47_run0 : Option (Grid 12) := box12117_12_gram47_run0Rows.map Grid.ofRows
private theorem box12117_12_gram47_run0_eq : (box12117_12_gram39_right.bind (run row12117Orientation.signs 3 0x759665b982b5)) = box12117_12_gram47_run0 := by decide +kernel

private theorem box12117_12_gram47_run : box12117_12_gram39_right.bind (run row12117Orientation.signs 3 0x759665b982b5) = box12117_12_gram47_run0 :=
  box12117_12_gram47_run0_eq

private def box12117_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram47_run0 0 0 5 9 (-92997719735622) false).map Grid.toRows)
private def box12117_12_gram47_left : Option (Grid 12) := box12117_12_gram47_leftRows.map Grid.ofRows
private theorem box12117_12_gram47_left_eq : splitChild? row12117Orientation.signs box12117_12_gram47_run0 0 0 5 9 (-92997719735622) false = box12117_12_gram47_left := by decide +kernel

private def box12117_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram47_run0 0 0 5 9 (-92997719735622) true).map Grid.toRows)
private def box12117_12_gram47_right : Option (Grid 12) := box12117_12_gram47_rightRows.map Grid.ofRows
private theorem box12117_12_gram47_right_eq : splitChild? row12117Orientation.signs box12117_12_gram47_run0 0 0 5 9 (-92997719735622) true = box12117_12_gram47_right := by decide +kernel

private def box12117_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram47_left.bind (run row12117Orientation.signs 24 0x754151b75197b1a491a4a19791a4a194b197a197917591a451a4a19791755173a7b975b974b954b9b4a953b8a796a9b5))).map Grid.toRows)
private def box12117_12_gram48_run0 : Option (Grid 12) := box12117_12_gram48_run0Rows.map Grid.ofRows
private theorem box12117_12_gram48_run0_eq : (box12117_12_gram47_left.bind (run row12117Orientation.signs 24 0x754151b75197b1a491a4a19791a4a194b197a197917591a451a4a19791755173a7b975b974b954b9b4a953b8a796a9b5)) = box12117_12_gram48_run0 := by decide +kernel

private theorem box12117_12_gram48_run : box12117_12_gram47_left.bind (run row12117Orientation.signs 24 0x754151b75197b1a491a4a19791a4a194b197a197917591a451a4a19791755173a7b975b974b954b9b4a953b8a796a9b5) = box12117_12_gram48_run0 :=
  box12117_12_gram48_run0_eq

def box12117_12_gram48 : Tree 12 := .close 24 0x754151b75197b1a491a4a19791a4a194b197a197917591a451a4a19791755173a7b975b974b954b9b4a953b8a796a9b5
private theorem box12117_12_gram48_checked : box12117_12_gram48.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram47_left = true :=
  Tree.checkToFrom_close_eq box12117_12_gram48_run (by decide +kernel)

private def box12117_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram47_right.bind (run row12117Orientation.signs 32 0x4271745142517231752172302130321042b951972197b27692769175517353b272312130321021979276729521305120321075b954b9b4a9219772964296a9b592b59285))).map Grid.toRows)
private def box12117_12_gram49_run0 : Option (Grid 12) := box12117_12_gram49_run0Rows.map Grid.ofRows
private theorem box12117_12_gram49_run0_eq : (box12117_12_gram47_right.bind (run row12117Orientation.signs 32 0x4271745142517231752172302130321042b951972197b27692769175517353b272312130321021979276729521305120321075b954b9b4a9219772964296a9b592b59285)) = box12117_12_gram49_run0 := by decide +kernel

private def box12117_12_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram49_run0.bind (run row12117Orientation.signs 2 0x42717451))).map Grid.toRows)
private def box12117_12_gram49_run32 : Option (Grid 12) := box12117_12_gram49_run32Rows.map Grid.ofRows
private theorem box12117_12_gram49_run32_eq : (box12117_12_gram49_run0.bind (run row12117Orientation.signs 2 0x42717451)) = box12117_12_gram49_run32 := by decide +kernel

private theorem box12117_12_gram49_run : box12117_12_gram47_right.bind (run row12117Orientation.signs 34 0x4271745142517231752172302130321042b951972197b27692769175517353b272312130321021979276729521305120321075b954b9b4a9219772964296a9b592b59285) = box12117_12_gram49_run32 :=
  run_from_eq row12117Orientation.signs 32 2 0x4271745142517231752172302130321042b951972197b27692769175517353b272312130321021979276729521305120321075b954b9b4a9219772964296a9b592b59285 box12117_12_gram49_run0_eq (box12117_12_gram49_run32_eq)

def box12117_12_gram49 : Tree 12 := .close 34 0x4271745142517231752172302130321042b951972197b27692769175517353b272312130321021979276729521305120321075b954b9b4a9219772964296a9b592b59285
private theorem box12117_12_gram49_checked : box12117_12_gram49.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram47_right = true :=
  Tree.checkToFrom_close_eq box12117_12_gram49_run (by decide +kernel)

def box12117_12_gram47 : Tree 12 := .split 3 0x759665b982b5 5 9 (-92997719735622) box12117_12_gram48 box12117_12_gram49
private theorem box12117_12_gram47_checked : box12117_12_gram47.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram39_right = true :=
  Tree.checkToFrom_split_eq box12117_12_gram47_run box12117_12_gram47_left_eq box12117_12_gram47_right_eq box12117_12_gram48_checked box12117_12_gram49_checked

def box12117_12_gram39 : Tree 12 := .split 0 0x0 5 11 (-48960882416986) box12117_12_gram40 box12117_12_gram47
private theorem box12117_12_gram39_checked : box12117_12_gram39.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram38_left = true :=
  Tree.checkToFrom_split_eq box12117_12_gram39_run box12117_12_gram39_left_eq box12117_12_gram39_right_eq box12117_12_gram40_checked box12117_12_gram47_checked

private def box12117_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram38_right.bind (run row12117Orientation.signs 32 0x519821979276729571959175b1a4a16451b26132213032105198219795879276729571959175b1a4a16451b261322130321075b951982197958792768795729571959175b1a4a16451b261322130321075b951989175b1a4a16451b2613221303210519861972197958792767195917551b2213032107295b175b1a4a164517353b2613221305120321075b9619721979587b387927687957295917521305120321075b92197958792768795729551732130321075b9219792b57295b19795879276879572959175517375b9759665b975989285))).map Grid.toRows)
private def box12117_12_gram50_run0 : Option (Grid 12) := box12117_12_gram50_run0Rows.map Grid.ofRows
private theorem box12117_12_gram50_run0_eq : (box12117_12_gram38_right.bind (run row12117Orientation.signs 32 0x519821979276729571959175b1a4a16451b26132213032105198219795879276729571959175b1a4a16451b261322130321075b951982197958792768795729571959175b1a4a16451b261322130321075b951989175b1a4a16451b2613221303210519861972197958792767195917551b2213032107295b175b1a4a164517353b2613221305120321075b9619721979587b387927687957295917521305120321075b92197958792768795729551732130321075b9219792b57295b19795879276879572959175517375b9759665b975989285)) = box12117_12_gram50_run0 := by decide +kernel

private def box12117_12_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram50_run0.bind (run row12117Orientation.signs 32 0x519821979276729571959175b1a4a16451b26132213032105198219795879276729571959175b1a4a16451b261322130321075b951982197958792768795729571959175b1a4a16451b261322130321075b951989175b1a4a16451b2613221303210519861972197958792767195917551b2213032107295b175b1a4a164517353b2613221305120321075b9619721979587b387))).map Grid.toRows)
private def box12117_12_gram50_run32 : Option (Grid 12) := box12117_12_gram50_run32Rows.map Grid.ofRows
private theorem box12117_12_gram50_run32_eq : (box12117_12_gram50_run0.bind (run row12117Orientation.signs 32 0x519821979276729571959175b1a4a16451b26132213032105198219795879276729571959175b1a4a16451b261322130321075b951982197958792768795729571959175b1a4a16451b261322130321075b951989175b1a4a16451b2613221303210519861972197958792767195917551b2213032107295b175b1a4a164517353b2613221305120321075b9619721979587b387)) = box12117_12_gram50_run32 := by decide +kernel

private def box12117_12_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram50_run32.bind (run row12117Orientation.signs 32 0x519821979276729571959175b1a4a16451b26132213032105198219795879276729571959175b1a4a16451b261322130321075b951982197958792768795729571959175b1a4a16451b261322130321075b95198))).map Grid.toRows)
private def box12117_12_gram50_run64 : Option (Grid 12) := box12117_12_gram50_run64Rows.map Grid.ofRows
private theorem box12117_12_gram50_run64_eq : (box12117_12_gram50_run32.bind (run row12117Orientation.signs 32 0x519821979276729571959175b1a4a16451b26132213032105198219795879276729571959175b1a4a16451b261322130321075b951982197958792768795729571959175b1a4a16451b261322130321075b95198)) = box12117_12_gram50_run64 := by decide +kernel

private def box12117_12_gram50_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram50_run64.bind (run row12117Orientation.signs 10 0x519821979276729571959175b1a4a16451b26132))).map Grid.toRows)
private def box12117_12_gram50_run96 : Option (Grid 12) := box12117_12_gram50_run96Rows.map Grid.ofRows
private theorem box12117_12_gram50_run96_eq : (box12117_12_gram50_run64.bind (run row12117Orientation.signs 10 0x519821979276729571959175b1a4a16451b26132)) = box12117_12_gram50_run96 := by decide +kernel

private theorem box12117_12_gram50_run : box12117_12_gram38_right.bind (run row12117Orientation.signs 106 0x519821979276729571959175b1a4a16451b26132213032105198219795879276729571959175b1a4a16451b261322130321075b951982197958792768795729571959175b1a4a16451b261322130321075b951989175b1a4a16451b2613221303210519861972197958792767195917551b2213032107295b175b1a4a164517353b2613221305120321075b9619721979587b387927687957295917521305120321075b92197958792768795729551732130321075b9219792b57295b19795879276879572959175517375b9759665b975989285) = box12117_12_gram50_run96 :=
  run_from_eq row12117Orientation.signs 32 74 0x519821979276729571959175b1a4a16451b26132213032105198219795879276729571959175b1a4a16451b261322130321075b951982197958792768795729571959175b1a4a16451b261322130321075b951989175b1a4a16451b2613221303210519861972197958792767195917551b2213032107295b175b1a4a164517353b2613221305120321075b9619721979587b387927687957295917521305120321075b92197958792768795729551732130321075b9219792b57295b19795879276879572959175517375b9759665b975989285 box12117_12_gram50_run0_eq (run_from_eq row12117Orientation.signs 32 42 0x519821979276729571959175b1a4a16451b26132213032105198219795879276729571959175b1a4a16451b261322130321075b951982197958792768795729571959175b1a4a16451b261322130321075b951989175b1a4a16451b2613221303210519861972197958792767195917551b2213032107295b175b1a4a164517353b2613221305120321075b9619721979587b387 box12117_12_gram50_run32_eq (run_from_eq row12117Orientation.signs 32 10 0x519821979276729571959175b1a4a16451b26132213032105198219795879276729571959175b1a4a16451b261322130321075b951982197958792768795729571959175b1a4a16451b261322130321075b95198 box12117_12_gram50_run64_eq (box12117_12_gram50_run96_eq)))

private def box12117_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram50_run96 0 0 5 11 (-48960882416986) false).map Grid.toRows)
private def box12117_12_gram50_left : Option (Grid 12) := box12117_12_gram50_leftRows.map Grid.ofRows
private theorem box12117_12_gram50_left_eq : splitChild? row12117Orientation.signs box12117_12_gram50_run96 0 0 5 11 (-48960882416986) false = box12117_12_gram50_left := by decide +kernel

private def box12117_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_12_gram50_run96 0 0 5 11 (-48960882416986) true).map Grid.toRows)
private def box12117_12_gram50_right : Option (Grid 12) := box12117_12_gram50_rightRows.map Grid.ofRows
private theorem box12117_12_gram50_right_eq : splitChild? row12117Orientation.signs box12117_12_gram50_run96 0 0 5 11 (-48960882416986) true = box12117_12_gram50_right := by decide +kernel

private def box12117_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram50_left.bind (run row12117Orientation.signs 4 0x719591a4a971a7b5))).map Grid.toRows)
private def box12117_12_gram51_run0 : Option (Grid 12) := box12117_12_gram51_run0Rows.map Grid.ofRows
private theorem box12117_12_gram51_run0_eq : (box12117_12_gram50_left.bind (run row12117Orientation.signs 4 0x719591a4a971a7b5)) = box12117_12_gram51_run0 := by decide +kernel

private theorem box12117_12_gram51_run : box12117_12_gram50_left.bind (run row12117Orientation.signs 4 0x719591a4a971a7b5) = box12117_12_gram51_run0 :=
  box12117_12_gram51_run0_eq

def box12117_12_gram51 : Tree 12 := .close 4 0x719591a4a971a7b5
private theorem box12117_12_gram51_checked : box12117_12_gram51.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram50_left = true :=
  Tree.checkToFrom_close_eq box12117_12_gram51_run (by decide +kernel)

private def box12117_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_12_gram50_right.bind (run row12117Orientation.signs 9 0x51b75197b1957195917595b251b221303210))).map Grid.toRows)
private def box12117_12_gram52_run0 : Option (Grid 12) := box12117_12_gram52_run0Rows.map Grid.ofRows
private theorem box12117_12_gram52_run0_eq : (box12117_12_gram50_right.bind (run row12117Orientation.signs 9 0x51b75197b1957195917595b251b221303210)) = box12117_12_gram52_run0 := by decide +kernel

private theorem box12117_12_gram52_run : box12117_12_gram50_right.bind (run row12117Orientation.signs 9 0x51b75197b1957195917595b251b221303210) = box12117_12_gram52_run0 :=
  box12117_12_gram52_run0_eq

def box12117_12_gram52 : Tree 12 := .close 9 0x51b75197b1957195917595b251b221303210
private theorem box12117_12_gram52_checked : box12117_12_gram52.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram50_right = true :=
  Tree.checkToFrom_close_eq box12117_12_gram52_run (by decide +kernel)

def box12117_12_gram50 : Tree 12 := .split 106 0x519821979276729571959175b1a4a16451b26132213032105198219795879276729571959175b1a4a16451b261322130321075b951982197958792768795729571959175b1a4a16451b261322130321075b951989175b1a4a16451b2613221303210519861972197958792767195917551b2213032107295b175b1a4a164517353b2613221305120321075b9619721979587b387927687957295917521305120321075b92197958792768795729551732130321075b9219792b57295b19795879276879572959175517375b9759665b975989285 5 11 (-48960882416986) box12117_12_gram51 box12117_12_gram52
private theorem box12117_12_gram50_checked : box12117_12_gram50.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram38_right = true :=
  Tree.checkToFrom_split_eq box12117_12_gram50_run box12117_12_gram50_left_eq box12117_12_gram50_right_eq box12117_12_gram51_checked box12117_12_gram52_checked

def box12117_12_gram38 : Tree 12 := .split 1 0x82b5 5 9 (-70861200318567) box12117_12_gram39 box12117_12_gram50
private theorem box12117_12_gram38_checked : box12117_12_gram38.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box12117_12_gram38_run box12117_12_gram38_left_eq box12117_12_gram38_right_eq box12117_12_gram39_checked box12117_12_gram50_checked

def box12117_12_gram12 : Tree 12 := .split 0 0x0 5 11 (-71333603349513) box12117_12_gram13 box12117_12_gram38
private theorem box12117_12_gram12_checked : box12117_12_gram12.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box12117_12_gram12_run box12117_12_gram12_left_eq box12117_12_gram12_right_eq box12117_12_gram13_checked box12117_12_gram38_checked

def box12117_12_gram4 : Tree 12 := .split 0 0x0 5 9 (-115134239152676) box12117_12_gram5 box12117_12_gram12
private theorem box12117_12_gram4_checked : box12117_12_gram4.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box12117_12_gram4_run box12117_12_gram4_left_eq box12117_12_gram4_right_eq box12117_12_gram5_checked box12117_12_gram12_checked

def box12117_12_gram0 : Tree 12 := .split 17 0x21303210213032107083817387b3a7b863b76197b38774a67496a96487b340315120 5 11 (-116079045214568) box12117_12_gram1 box12117_12_gram4
private theorem box12117_12_gram0_checked : box12117_12_gram0.checkToFrom row12117Orientation.signs (fun _ => false) box12117_12_start = true :=
  Tree.checkToFrom_split_eq box12117_12_gram0_run box12117_12_gram0_left_eq box12117_12_gram0_right_eq box12117_12_gram1_checked box12117_12_gram4_checked

def box12117_12 : CoherenceTree 12 := .box box12117_12_gram0

theorem box12117_12_checked : box12117_12.withAngles row12117Pattern row12117Orientation.signs row12117Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12117Pattern) (s := row12117Orientation.signs) (cuts := row12117Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box12117_12_gram0)
    box12117_12_start_eq box12117_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

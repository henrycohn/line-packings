module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29527 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29527_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29527Pattern row29527Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box29527_9_start : Option (Grid 12) := box29527_9_startRows.map Grid.ofRows
private theorem box29527_9_start_eq : (some (angleStart row29527Pattern row29527Cuts (208221114021707, 208590549928640))) = box29527_9_start := by decide +kernel

private def box29527_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_9_start.bind (run row29527Orientation.signs 6 0x63a4a043b092327073407310))).map Grid.toRows)
private def box29527_9_gram0_run0 : Option (Grid 12) := box29527_9_gram0_run0Rows.map Grid.ofRows
private theorem box29527_9_gram0_run0_eq : (box29527_9_start.bind (run row29527Orientation.signs 6 0x63a4a043b092327073407310)) = box29527_9_gram0_run0 := by decide +kernel

private theorem box29527_9_gram0_run : box29527_9_start.bind (run row29527Orientation.signs 6 0x63a4a043b092327073407310) = box29527_9_gram0_run0 :=
  box29527_9_gram0_run0_eq

private def box29527_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_9_gram0_run0 0 0 2 4 (-104807862411871) false).map Grid.toRows)
private def box29527_9_gram0_left : Option (Grid 12) := box29527_9_gram0_leftRows.map Grid.ofRows
private theorem box29527_9_gram0_left_eq : splitChild? row29527Orientation.signs box29527_9_gram0_run0 0 0 2 4 (-104807862411871) false = box29527_9_gram0_left := by decide +kernel

private def box29527_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_9_gram0_run0 0 0 2 4 (-104807862411871) true).map Grid.toRows)
private def box29527_9_gram0_right : Option (Grid 12) := box29527_9_gram0_rightRows.map Grid.ofRows
private theorem box29527_9_gram0_right_eq : splitChild? row29527Orientation.signs box29527_9_gram0_run0 0 0 2 4 (-104807862411871) true = box29527_9_gram0_right := by decide +kernel

private def box29527_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_9_gram0_left.bind (run row29527Orientation.signs 3 0xb791b7212140))).map Grid.toRows)
private def box29527_9_gram1_run0 : Option (Grid 12) := box29527_9_gram1_run0Rows.map Grid.ofRows
private theorem box29527_9_gram1_run0_eq : (box29527_9_gram0_left.bind (run row29527Orientation.signs 3 0xb791b7212140)) = box29527_9_gram1_run0 := by decide +kernel

private theorem box29527_9_gram1_run : box29527_9_gram0_left.bind (run row29527Orientation.signs 3 0xb791b7212140) = box29527_9_gram1_run0 :=
  box29527_9_gram1_run0_eq

private def box29527_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_9_gram1_run0 0 0 2 4 (-138097021038824) false).map Grid.toRows)
private def box29527_9_gram1_left : Option (Grid 12) := box29527_9_gram1_leftRows.map Grid.ofRows
private theorem box29527_9_gram1_left_eq : splitChild? row29527Orientation.signs box29527_9_gram1_run0 0 0 2 4 (-138097021038824) false = box29527_9_gram1_left := by decide +kernel

private def box29527_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_9_gram1_run0 0 0 2 4 (-138097021038824) true).map Grid.toRows)
private def box29527_9_gram1_right : Option (Grid 12) := box29527_9_gram1_rightRows.map Grid.ofRows
private theorem box29527_9_gram1_right_eq : splitChild? row29527Orientation.signs box29527_9_gram1_run0 0 0 2 4 (-138097021038824) true = box29527_9_gram1_right := by decide +kernel

private def box29527_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_9_gram1_left.bind (run row29527Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29527_9_gram2_run0 : Option (Grid 12) := box29527_9_gram2_run0Rows.map Grid.ofRows
private theorem box29527_9_gram2_run0_eq : (box29527_9_gram1_left.bind (run row29527Orientation.signs 1 0x4120)) = box29527_9_gram2_run0 := by decide +kernel

private theorem box29527_9_gram2_run : box29527_9_gram1_left.bind (run row29527Orientation.signs 1 0x4120) = box29527_9_gram2_run0 :=
  box29527_9_gram2_run0_eq

def box29527_9_gram2 : Tree 12 := .close 1 0x4120
private theorem box29527_9_gram2_checked : box29527_9_gram2.checkToFrom row29527Orientation.signs (fun _ => false) box29527_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box29527_9_gram2_run (by decide +kernel)

private theorem box29527_9_gram3_run : box29527_9_gram1_right.bind (run row29527Orientation.signs 0 0x0) = box29527_9_gram1_right :=
  run_from_zero row29527Orientation.signs 0 box29527_9_gram1_right

private def box29527_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_9_gram1_right 0 0 2 4 (-121452441725348) false).map Grid.toRows)
private def box29527_9_gram3_left : Option (Grid 12) := box29527_9_gram3_leftRows.map Grid.ofRows
private theorem box29527_9_gram3_left_eq : splitChild? row29527Orientation.signs box29527_9_gram1_right 0 0 2 4 (-121452441725348) false = box29527_9_gram3_left := by decide +kernel

private def box29527_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_9_gram1_right 0 0 2 4 (-121452441725348) true).map Grid.toRows)
private def box29527_9_gram3_right : Option (Grid 12) := box29527_9_gram3_rightRows.map Grid.ofRows
private theorem box29527_9_gram3_right_eq : splitChild? row29527Orientation.signs box29527_9_gram1_right 0 0 2 4 (-121452441725348) true = box29527_9_gram3_right := by decide +kernel

private def box29527_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_9_gram3_left.bind (run row29527Orientation.signs 32 0xb2a884a6a2645263a653b482b472ba525321b2a884a6a2645263a653ba52b2715321a2645263a653b7915321b4705263914332749473b071734063407140706263426042812064729432b4212140))).map Grid.toRows)
private def box29527_9_gram4_run0 : Option (Grid 12) := box29527_9_gram4_run0Rows.map Grid.ofRows
private theorem box29527_9_gram4_run0_eq : (box29527_9_gram3_left.bind (run row29527Orientation.signs 32 0xb2a884a6a2645263a653b482b472ba525321b2a884a6a2645263a653ba52b2715321a2645263a653b7915321b4705263914332749473b071734063407140706263426042812064729432b4212140)) = box29527_9_gram4_run0 := by decide +kernel

private def box29527_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_9_gram4_run0.bind (run row29527Orientation.signs 7 0xb2a884a6a2645263a653b482b472))).map Grid.toRows)
private def box29527_9_gram4_run32 : Option (Grid 12) := box29527_9_gram4_run32Rows.map Grid.ofRows
private theorem box29527_9_gram4_run32_eq : (box29527_9_gram4_run0.bind (run row29527Orientation.signs 7 0xb2a884a6a2645263a653b482b472)) = box29527_9_gram4_run32 := by decide +kernel

private theorem box29527_9_gram4_run : box29527_9_gram3_left.bind (run row29527Orientation.signs 39 0xb2a884a6a2645263a653b482b472ba525321b2a884a6a2645263a653ba52b2715321a2645263a653b7915321b4705263914332749473b071734063407140706263426042812064729432b4212140) = box29527_9_gram4_run32 :=
  run_from_eq row29527Orientation.signs 32 7 0xb2a884a6a2645263a653b482b472ba525321b2a884a6a2645263a653ba52b2715321a2645263a653b7915321b4705263914332749473b071734063407140706263426042812064729432b4212140 box29527_9_gram4_run0_eq (box29527_9_gram4_run32_eq)

private def box29527_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_9_gram4_run32 0 0 2 4 (-129774731382086) false).map Grid.toRows)
private def box29527_9_gram4_left : Option (Grid 12) := box29527_9_gram4_leftRows.map Grid.ofRows
private theorem box29527_9_gram4_left_eq : splitChild? row29527Orientation.signs box29527_9_gram4_run32 0 0 2 4 (-129774731382086) false = box29527_9_gram4_left := by decide +kernel

private def box29527_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_9_gram4_run32 0 0 2 4 (-129774731382086) true).map Grid.toRows)
private def box29527_9_gram4_right : Option (Grid 12) := box29527_9_gram4_rightRows.map Grid.ofRows
private theorem box29527_9_gram4_right_eq : splitChild? row29527Orientation.signs box29527_9_gram4_run32 0 0 2 4 (-129774731382086) true = box29527_9_gram4_right := by decide +kernel

private def box29527_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_9_gram4_left.bind (run row29527Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29527_9_gram5_run0 : Option (Grid 12) := box29527_9_gram5_run0Rows.map Grid.ofRows
private theorem box29527_9_gram5_run0_eq : (box29527_9_gram4_left.bind (run row29527Orientation.signs 1 0x4120)) = box29527_9_gram5_run0 := by decide +kernel

private theorem box29527_9_gram5_run : box29527_9_gram4_left.bind (run row29527Orientation.signs 1 0x4120) = box29527_9_gram5_run0 :=
  box29527_9_gram5_run0_eq

def box29527_9_gram5 : Tree 12 := .close 1 0x4120
private theorem box29527_9_gram5_checked : box29527_9_gram5.checkToFrom row29527Orientation.signs (fun _ => false) box29527_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box29527_9_gram5_run (by decide +kernel)

private def box29527_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_9_gram4_right.bind (run row29527Orientation.signs 26 0x92b8b274b482b472b271982181707140b2a881b784a6ba64a264a653b482b4726472807270628742b64286426342814260425321))).map Grid.toRows)
private def box29527_9_gram6_run0 : Option (Grid 12) := box29527_9_gram6_run0Rows.map Grid.ofRows
private theorem box29527_9_gram6_run0_eq : (box29527_9_gram4_right.bind (run row29527Orientation.signs 26 0x92b8b274b482b472b271982181707140b2a881b784a6ba64a264a653b482b4726472807270628742b64286426342814260425321)) = box29527_9_gram6_run0 := by decide +kernel

private theorem box29527_9_gram6_run : box29527_9_gram4_right.bind (run row29527Orientation.signs 26 0x92b8b274b482b472b271982181707140b2a881b784a6ba64a264a653b482b4726472807270628742b64286426342814260425321) = box29527_9_gram6_run0 :=
  box29527_9_gram6_run0_eq

def box29527_9_gram6 : Tree 12 := .close 26 0x92b8b274b482b472b271982181707140b2a881b784a6ba64a264a653b482b4726472807270628742b64286426342814260425321
private theorem box29527_9_gram6_checked : box29527_9_gram6.checkToFrom row29527Orientation.signs (fun _ => false) box29527_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box29527_9_gram6_run (by decide +kernel)

def box29527_9_gram4 : Tree 12 := .split 39 0xb2a884a6a2645263a653b482b472ba525321b2a884a6a2645263a653ba52b2715321a2645263a653b7915321b4705263914332749473b071734063407140706263426042812064729432b4212140 2 4 (-129774731382086) box29527_9_gram5 box29527_9_gram6
private theorem box29527_9_gram4_checked : box29527_9_gram4.checkToFrom row29527Orientation.signs (fun _ => false) box29527_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box29527_9_gram4_run box29527_9_gram4_left_eq box29527_9_gram4_right_eq box29527_9_gram5_checked box29527_9_gram6_checked

private def box29527_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_9_gram3_right.bind (run row29527Orientation.signs 32 0x32b8b3a58364b293b3928392ba3298b18120b2a884a6b3a5a364a264a653ba32913253212140b2a8b3a552632143b3925321ba703240b2a83274a3645263b7919871b071ba7081702170a740734063407140813083743274a064806470628742864263426042b791b0717340714084a6a264647260727042))).map Grid.toRows)
private def box29527_9_gram7_run0 : Option (Grid 12) := box29527_9_gram7_run0Rows.map Grid.ofRows
private theorem box29527_9_gram7_run0_eq : (box29527_9_gram3_right.bind (run row29527Orientation.signs 32 0x32b8b3a58364b293b3928392ba3298b18120b2a884a6b3a5a364a264a653ba32913253212140b2a8b3a552632143b3925321ba703240b2a83274a3645263b7919871b071ba7081702170a740734063407140813083743274a064806470628742864263426042b791b0717340714084a6a264647260727042)) = box29527_9_gram7_run0 := by decide +kernel

private def box29527_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_9_gram7_run0.bind (run row29527Orientation.signs 28 0x32b8b3a58364b293b3928392ba3298b18120b2a884a6b3a5a364a264a653ba32913253212140b2a8b3a552632143b3925321ba703240b2a8))).map Grid.toRows)
private def box29527_9_gram7_run32 : Option (Grid 12) := box29527_9_gram7_run32Rows.map Grid.ofRows
private theorem box29527_9_gram7_run32_eq : (box29527_9_gram7_run0.bind (run row29527Orientation.signs 28 0x32b8b3a58364b293b3928392ba3298b18120b2a884a6b3a5a364a264a653ba32913253212140b2a8b3a552632143b3925321ba703240b2a8)) = box29527_9_gram7_run32 := by decide +kernel

private theorem box29527_9_gram7_run : box29527_9_gram3_right.bind (run row29527Orientation.signs 60 0x32b8b3a58364b293b3928392ba3298b18120b2a884a6b3a5a364a264a653ba32913253212140b2a8b3a552632143b3925321ba703240b2a83274a3645263b7919871b071ba7081702170a740734063407140813083743274a064806470628742864263426042b791b0717340714084a6a264647260727042) = box29527_9_gram7_run32 :=
  run_from_eq row29527Orientation.signs 32 28 0x32b8b3a58364b293b3928392ba3298b18120b2a884a6b3a5a364a264a653ba32913253212140b2a8b3a552632143b3925321ba703240b2a83274a3645263b7919871b071ba7081702170a740734063407140813083743274a064806470628742864263426042b791b0717340714084a6a264647260727042 box29527_9_gram7_run0_eq (box29527_9_gram7_run32_eq)

def box29527_9_gram7 : Tree 12 := .close 60 0x32b8b3a58364b293b3928392ba3298b18120b2a884a6b3a5a364a264a653ba32913253212140b2a8b3a552632143b3925321ba703240b2a83274a3645263b7919871b071ba7081702170a740734063407140813083743274a064806470628742864263426042b791b0717340714084a6a264647260727042
private theorem box29527_9_gram7_checked : box29527_9_gram7.checkToFrom row29527Orientation.signs (fun _ => false) box29527_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box29527_9_gram7_run (by decide +kernel)

def box29527_9_gram3 : Tree 12 := .split 0 0x0 2 4 (-121452441725348) box29527_9_gram4 box29527_9_gram7
private theorem box29527_9_gram3_checked : box29527_9_gram3.checkToFrom row29527Orientation.signs (fun _ => false) box29527_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box29527_9_gram3_run box29527_9_gram3_left_eq box29527_9_gram3_right_eq box29527_9_gram4_checked box29527_9_gram7_checked

def box29527_9_gram1 : Tree 12 := .split 3 0xb791b7212140 2 4 (-138097021038824) box29527_9_gram2 box29527_9_gram3
private theorem box29527_9_gram1_checked : box29527_9_gram1.checkToFrom row29527Orientation.signs (fun _ => false) box29527_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box29527_9_gram1_run box29527_9_gram1_left_eq box29527_9_gram1_right_eq box29527_9_gram2_checked box29527_9_gram3_checked

private theorem box29527_9_gram8_run : box29527_9_gram0_right.bind (run row29527Orientation.signs 0 0x0) = box29527_9_gram0_right :=
  run_from_zero row29527Orientation.signs 0 box29527_9_gram0_right

private def box29527_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_9_gram0_right 0 0 2 4 (-67730239958820) false).map Grid.toRows)
private def box29527_9_gram8_left : Option (Grid 12) := box29527_9_gram8_leftRows.map Grid.ofRows
private theorem box29527_9_gram8_left_eq : splitChild? row29527Orientation.signs box29527_9_gram0_right 0 0 2 4 (-67730239958820) false = box29527_9_gram8_left := by decide +kernel

private def box29527_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_9_gram0_right 0 0 2 4 (-67730239958820) true).map Grid.toRows)
private def box29527_9_gram8_right : Option (Grid 12) := box29527_9_gram8_rightRows.map Grid.ofRows
private theorem box29527_9_gram8_right_eq : splitChild? row29527Orientation.signs box29527_9_gram0_right 0 0 2 4 (-67730239958820) true = box29527_9_gram8_right := by decide +kernel

private def box29527_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_9_gram8_left.bind (run row29527Orientation.signs 14 0x84a6864284a6864284a694738642b7917340714084a6327464727042))).map Grid.toRows)
private def box29527_9_gram9_run0 : Option (Grid 12) := box29527_9_gram9_run0Rows.map Grid.ofRows
private theorem box29527_9_gram9_run0_eq : (box29527_9_gram8_left.bind (run row29527Orientation.signs 14 0x84a6864284a6864284a694738642b7917340714084a6327464727042)) = box29527_9_gram9_run0 := by decide +kernel

private theorem box29527_9_gram9_run : box29527_9_gram8_left.bind (run row29527Orientation.signs 14 0x84a6864284a6864284a694738642b7917340714084a6327464727042) = box29527_9_gram9_run0 :=
  box29527_9_gram9_run0_eq

private def box29527_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_9_gram9_run0 0 0 2 4 (-86269051185346) false).map Grid.toRows)
private def box29527_9_gram9_left : Option (Grid 12) := box29527_9_gram9_leftRows.map Grid.ofRows
private theorem box29527_9_gram9_left_eq : splitChild? row29527Orientation.signs box29527_9_gram9_run0 0 0 2 4 (-86269051185346) false = box29527_9_gram9_left := by decide +kernel

private def box29527_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_9_gram9_run0 0 0 2 4 (-86269051185346) true).map Grid.toRows)
private def box29527_9_gram9_right : Option (Grid 12) := box29527_9_gram9_rightRows.map Grid.ofRows
private theorem box29527_9_gram9_right_eq : splitChild? row29527Orientation.signs box29527_9_gram9_run0 0 0 2 4 (-86269051185346) true = box29527_9_gram9_right := by decide +kernel

private def box29527_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_9_gram9_left.bind (run row29527Orientation.signs 32 0xb09494b390b3b493b043b392b342b491b281b49094708140214021308120b4a8b29881a784a6a16581a4a784a6846143214390438742864280429432ba71b071a170a74063403240a14071408420639784a6a0863274a064806464729642864270426042))).map Grid.toRows)
private def box29527_9_gram10_run0 : Option (Grid 12) := box29527_9_gram10_run0Rows.map Grid.ofRows
private theorem box29527_9_gram10_run0_eq : (box29527_9_gram9_left.bind (run row29527Orientation.signs 32 0xb09494b390b3b493b043b392b342b491b281b49094708140214021308120b4a8b29881a784a6a16581a4a784a6846143214390438742864280429432ba71b071a170a74063403240a14071408420639784a6a0863274a064806464729642864270426042)) = box29527_9_gram10_run0 := by decide +kernel

private def box29527_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_9_gram10_run0.bind (run row29527Orientation.signs 18 0xb09494b390b3b493b043b392b342b491b281b49094708140214021308120b4a8b29881a7))).map Grid.toRows)
private def box29527_9_gram10_run32 : Option (Grid 12) := box29527_9_gram10_run32Rows.map Grid.ofRows
private theorem box29527_9_gram10_run32_eq : (box29527_9_gram10_run0.bind (run row29527Orientation.signs 18 0xb09494b390b3b493b043b392b342b491b281b49094708140214021308120b4a8b29881a7)) = box29527_9_gram10_run32 := by decide +kernel

private theorem box29527_9_gram10_run : box29527_9_gram9_left.bind (run row29527Orientation.signs 50 0xb09494b390b3b493b043b392b342b491b281b49094708140214021308120b4a8b29881a784a6a16581a4a784a6846143214390438742864280429432ba71b071a170a74063403240a14071408420639784a6a0863274a064806464729642864270426042) = box29527_9_gram10_run32 :=
  run_from_eq row29527Orientation.signs 32 18 0xb09494b390b3b493b043b392b342b491b281b49094708140214021308120b4a8b29881a784a6a16581a4a784a6846143214390438742864280429432ba71b071a170a74063403240a14071408420639784a6a0863274a064806464729642864270426042 box29527_9_gram10_run0_eq (box29527_9_gram10_run32_eq)

def box29527_9_gram10 : Tree 12 := .close 50 0xb09494b390b3b493b043b392b342b491b281b49094708140214021308120b4a8b29881a784a6a16581a4a784a6846143214390438742864280429432ba71b071a170a74063403240a14071408420639784a6a0863274a064806464729642864270426042
private theorem box29527_9_gram10_checked : box29527_9_gram10.checkToFrom row29527Orientation.signs (fun _ => false) box29527_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box29527_9_gram10_run (by decide +kernel)

private def box29527_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_9_gram9_right.bind (run row29527Orientation.signs 3 0x214021303240))).map Grid.toRows)
private def box29527_9_gram11_run0 : Option (Grid 12) := box29527_9_gram11_run0Rows.map Grid.ofRows
private theorem box29527_9_gram11_run0_eq : (box29527_9_gram9_right.bind (run row29527Orientation.signs 3 0x214021303240)) = box29527_9_gram11_run0 := by decide +kernel

private theorem box29527_9_gram11_run : box29527_9_gram9_right.bind (run row29527Orientation.signs 3 0x214021303240) = box29527_9_gram11_run0 :=
  box29527_9_gram11_run0_eq

def box29527_9_gram11 : Tree 12 := .close 3 0x214021303240
private theorem box29527_9_gram11_checked : box29527_9_gram11.checkToFrom row29527Orientation.signs (fun _ => false) box29527_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box29527_9_gram11_run (by decide +kernel)

def box29527_9_gram9 : Tree 12 := .split 14 0x84a6864284a6864284a694738642b7917340714084a6327464727042 2 4 (-86269051185346) box29527_9_gram10 box29527_9_gram11
private theorem box29527_9_gram9_checked : box29527_9_gram9.checkToFrom row29527Orientation.signs (fun _ => false) box29527_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box29527_9_gram9_run box29527_9_gram9_left_eq box29527_9_gram9_right_eq box29527_9_gram10_checked box29527_9_gram11_checked

private def box29527_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_9_gram8_right.bind (run row29527Orientation.signs 3 0x947294323240))).map Grid.toRows)
private def box29527_9_gram12_run0 : Option (Grid 12) := box29527_9_gram12_run0Rows.map Grid.ofRows
private theorem box29527_9_gram12_run0_eq : (box29527_9_gram8_right.bind (run row29527Orientation.signs 3 0x947294323240)) = box29527_9_gram12_run0 := by decide +kernel

private theorem box29527_9_gram12_run : box29527_9_gram8_right.bind (run row29527Orientation.signs 3 0x947294323240) = box29527_9_gram12_run0 :=
  box29527_9_gram12_run0_eq

def box29527_9_gram12 : Tree 12 := .close 3 0x947294323240
private theorem box29527_9_gram12_checked : box29527_9_gram12.checkToFrom row29527Orientation.signs (fun _ => false) box29527_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box29527_9_gram12_run (by decide +kernel)

def box29527_9_gram8 : Tree 12 := .split 0 0x0 2 4 (-67730239958820) box29527_9_gram9 box29527_9_gram12
private theorem box29527_9_gram8_checked : box29527_9_gram8.checkToFrom row29527Orientation.signs (fun _ => false) box29527_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box29527_9_gram8_run box29527_9_gram8_left_eq box29527_9_gram8_right_eq box29527_9_gram9_checked box29527_9_gram12_checked

def box29527_9_gram0 : Tree 12 := .split 6 0x63a4a043b092327073407310 2 4 (-104807862411871) box29527_9_gram1 box29527_9_gram8
private theorem box29527_9_gram0_checked : box29527_9_gram0.checkToFrom row29527Orientation.signs (fun _ => false) box29527_9_start = true :=
  Tree.checkToFrom_split_eq box29527_9_gram0_run box29527_9_gram0_left_eq box29527_9_gram0_right_eq box29527_9_gram1_checked box29527_9_gram8_checked

def box29527_9 : CoherenceTree 12 := .box box29527_9_gram0

theorem box29527_9_checked : box29527_9.withAngles row29527Pattern row29527Orientation.signs row29527Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29527Pattern) (s := row29527Orientation.signs) (cuts := row29527Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box29527_9_gram0)
    box29527_9_start_eq box29527_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

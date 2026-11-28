module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29527 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29527_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29527Pattern row29527Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box29527_11_start : Option (Grid 12) := box29527_11_startRows.map Grid.ofRows
private theorem box29527_11_start_eq : (some (angleStart row29527Pattern row29527Cuts (208959985835573, 209329421742506))) = box29527_11_start := by decide +kernel

private def box29527_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_11_start.bind (run row29527Orientation.signs 6 0x63a49473a043b09273407310))).map Grid.toRows)
private def box29527_11_gram0_run0 : Option (Grid 12) := box29527_11_gram0_run0Rows.map Grid.ofRows
private theorem box29527_11_gram0_run0_eq : (box29527_11_start.bind (run row29527Orientation.signs 6 0x63a49473a043b09273407310)) = box29527_11_gram0_run0 := by decide +kernel

private theorem box29527_11_gram0_run : box29527_11_start.bind (run row29527Orientation.signs 6 0x63a49473a043b09273407310) = box29527_11_gram0_run0 :=
  box29527_11_gram0_run0_eq

private def box29527_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_11_gram0_run0 0 0 2 4 (-104921749600169) false).map Grid.toRows)
private def box29527_11_gram0_left : Option (Grid 12) := box29527_11_gram0_leftRows.map Grid.ofRows
private theorem box29527_11_gram0_left_eq : splitChild? row29527Orientation.signs box29527_11_gram0_run0 0 0 2 4 (-104921749600169) false = box29527_11_gram0_left := by decide +kernel

private def box29527_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_11_gram0_run0 0 0 2 4 (-104921749600169) true).map Grid.toRows)
private def box29527_11_gram0_right : Option (Grid 12) := box29527_11_gram0_rightRows.map Grid.ofRows
private theorem box29527_11_gram0_right_eq : splitChild? row29527Orientation.signs box29527_11_gram0_run0 0 0 2 4 (-104921749600169) true = box29527_11_gram0_right := by decide +kernel

private def box29527_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_11_gram0_left.bind (run row29527Orientation.signs 2 0x94322140))).map Grid.toRows)
private def box29527_11_gram1_run0 : Option (Grid 12) := box29527_11_gram1_run0Rows.map Grid.ofRows
private theorem box29527_11_gram1_run0_eq : (box29527_11_gram0_left.bind (run row29527Orientation.signs 2 0x94322140)) = box29527_11_gram1_run0 := by decide +kernel

private theorem box29527_11_gram1_run : box29527_11_gram0_left.bind (run row29527Orientation.signs 2 0x94322140) = box29527_11_gram1_run0 :=
  box29527_11_gram1_run0_eq

private def box29527_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_11_gram1_run0 0 0 2 4 (-136131414867213) false).map Grid.toRows)
private def box29527_11_gram1_left : Option (Grid 12) := box29527_11_gram1_leftRows.map Grid.ofRows
private theorem box29527_11_gram1_left_eq : splitChild? row29527Orientation.signs box29527_11_gram1_run0 0 0 2 4 (-136131414867213) false = box29527_11_gram1_left := by decide +kernel

private def box29527_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_11_gram1_run0 0 0 2 4 (-136131414867213) true).map Grid.toRows)
private def box29527_11_gram1_right : Option (Grid 12) := box29527_11_gram1_rightRows.map Grid.ofRows
private theorem box29527_11_gram1_right_eq : splitChild? row29527Orientation.signs box29527_11_gram1_run0 0 0 2 4 (-136131414867213) true = box29527_11_gram1_right := by decide +kernel

private def box29527_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_11_gram1_left.bind (run row29527Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29527_11_gram2_run0 : Option (Grid 12) := box29527_11_gram2_run0Rows.map Grid.ofRows
private theorem box29527_11_gram2_run0_eq : (box29527_11_gram1_left.bind (run row29527Orientation.signs 1 0x4120)) = box29527_11_gram2_run0 := by decide +kernel

private theorem box29527_11_gram2_run : box29527_11_gram1_left.bind (run row29527Orientation.signs 1 0x4120) = box29527_11_gram2_run0 :=
  box29527_11_gram2_run0_eq

def box29527_11_gram2 : Tree 12 := .close 1 0x4120
private theorem box29527_11_gram2_checked : box29527_11_gram2.checkToFrom row29527Orientation.signs (fun _ => false) box29527_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box29527_11_gram2_run (by decide +kernel)

private theorem box29527_11_gram3_run : box29527_11_gram1_right.bind (run row29527Orientation.signs 0 0x0) = box29527_11_gram1_right :=
  run_from_zero row29527Orientation.signs 0 box29527_11_gram1_right

private def box29527_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_11_gram1_right 0 0 2 4 (-120526582233691) false).map Grid.toRows)
private def box29527_11_gram3_left : Option (Grid 12) := box29527_11_gram3_leftRows.map Grid.ofRows
private theorem box29527_11_gram3_left_eq : splitChild? row29527Orientation.signs box29527_11_gram1_right 0 0 2 4 (-120526582233691) false = box29527_11_gram3_left := by decide +kernel

private def box29527_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_11_gram1_right 0 0 2 4 (-120526582233691) true).map Grid.toRows)
private def box29527_11_gram3_right : Option (Grid 12) := box29527_11_gram3_rightRows.map Grid.ofRows
private theorem box29527_11_gram3_right_eq : splitChild? row29527Orientation.signs box29527_11_gram1_right 0 0 2 4 (-120526582233691) true = box29527_11_gram3_right := by decide +kernel

private def box29527_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_11_gram3_left.bind (run row29527Orientation.signs 15 0x94735263532173406340526370626342604284a6a2646472b42132402140))).map Grid.toRows)
private def box29527_11_gram4_run0 : Option (Grid 12) := box29527_11_gram4_run0Rows.map Grid.ofRows
private theorem box29527_11_gram4_run0_eq : (box29527_11_gram3_left.bind (run row29527Orientation.signs 15 0x94735263532173406340526370626342604284a6a2646472b42132402140)) = box29527_11_gram4_run0 := by decide +kernel

private theorem box29527_11_gram4_run : box29527_11_gram3_left.bind (run row29527Orientation.signs 15 0x94735263532173406340526370626342604284a6a2646472b42132402140) = box29527_11_gram4_run0 :=
  box29527_11_gram4_run0_eq

private def box29527_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_11_gram4_run0 0 0 2 4 (-128328998550452) false).map Grid.toRows)
private def box29527_11_gram4_left : Option (Grid 12) := box29527_11_gram4_leftRows.map Grid.ofRows
private theorem box29527_11_gram4_left_eq : splitChild? row29527Orientation.signs box29527_11_gram4_run0 0 0 2 4 (-128328998550452) false = box29527_11_gram4_left := by decide +kernel

private def box29527_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_11_gram4_run0 0 0 2 4 (-128328998550452) true).map Grid.toRows)
private def box29527_11_gram4_right : Option (Grid 12) := box29527_11_gram4_rightRows.map Grid.ofRows
private theorem box29527_11_gram4_right_eq : splitChild? row29527Orientation.signs box29527_11_gram4_run0 0 0 2 4 (-128328998550452) true = box29527_11_gram4_right := by decide +kernel

private def box29527_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_11_gram4_left.bind (run row29527Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29527_11_gram5_run0 : Option (Grid 12) := box29527_11_gram5_run0Rows.map Grid.ofRows
private theorem box29527_11_gram5_run0_eq : (box29527_11_gram4_left.bind (run row29527Orientation.signs 1 0x4120)) = box29527_11_gram5_run0 := by decide +kernel

private theorem box29527_11_gram5_run : box29527_11_gram4_left.bind (run row29527Orientation.signs 1 0x4120) = box29527_11_gram5_run0 :=
  box29527_11_gram5_run0_eq

def box29527_11_gram5 : Tree 12 := .close 1 0x4120
private theorem box29527_11_gram5_checked : box29527_11_gram5.checkToFrom row29527Orientation.signs (fun _ => false) box29527_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box29527_11_gram5_run (by decide +kernel)

private def box29527_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_11_gram4_right.bind (run row29527Orientation.signs 32 0xb482b472b791b291b2a8ba87b165b684ba64a7649143b192b482b472b721b2a8619784a6b684ba64a2649473a653b482b472b6429642b791927153217340634071406140b2a8b68784a6a364a2645263a653b4827062ba52a742874263426042b791532163407140b2a884a6a364a2645263a653914364726172ba52864263429432532132402140))).map Grid.toRows)
private def box29527_11_gram6_run0 : Option (Grid 12) := box29527_11_gram6_run0Rows.map Grid.ofRows
private theorem box29527_11_gram6_run0_eq : (box29527_11_gram4_right.bind (run row29527Orientation.signs 32 0xb482b472b791b291b2a8ba87b165b684ba64a7649143b192b482b472b721b2a8619784a6b684ba64a2649473a653b482b472b6429642b791927153217340634071406140b2a8b68784a6a364a2645263a653b4827062ba52a742874263426042b791532163407140b2a884a6a364a2645263a653914364726172ba52864263429432532132402140)) = box29527_11_gram6_run0 := by decide +kernel

private def box29527_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_11_gram6_run0.bind (run row29527Orientation.signs 32 0xb482b472b791b291b2a8ba87b165b684ba64a7649143b192b482b472b721b2a8619784a6b684ba64a2649473a653b482b472b6429642b791927153217340634071406140b2a8b687))).map Grid.toRows)
private def box29527_11_gram6_run32 : Option (Grid 12) := box29527_11_gram6_run32Rows.map Grid.ofRows
private theorem box29527_11_gram6_run32_eq : (box29527_11_gram6_run0.bind (run row29527Orientation.signs 32 0xb482b472b791b291b2a8ba87b165b684ba64a7649143b192b482b472b721b2a8619784a6b684ba64a2649473a653b482b472b6429642b791927153217340634071406140b2a8b687)) = box29527_11_gram6_run32 := by decide +kernel

private def box29527_11_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_11_gram6_run32.bind (run row29527Orientation.signs 4 0xb482b472b791b291))).map Grid.toRows)
private def box29527_11_gram6_run64 : Option (Grid 12) := box29527_11_gram6_run64Rows.map Grid.ofRows
private theorem box29527_11_gram6_run64_eq : (box29527_11_gram6_run32.bind (run row29527Orientation.signs 4 0xb482b472b791b291)) = box29527_11_gram6_run64 := by decide +kernel

private theorem box29527_11_gram6_run : box29527_11_gram4_right.bind (run row29527Orientation.signs 68 0xb482b472b791b291b2a8ba87b165b684ba64a7649143b192b482b472b721b2a8619784a6b684ba64a2649473a653b482b472b6429642b791927153217340634071406140b2a8b68784a6a364a2645263a653b4827062ba52a742874263426042b791532163407140b2a884a6a364a2645263a653914364726172ba52864263429432532132402140) = box29527_11_gram6_run64 :=
  run_from_eq row29527Orientation.signs 32 36 0xb482b472b791b291b2a8ba87b165b684ba64a7649143b192b482b472b721b2a8619784a6b684ba64a2649473a653b482b472b6429642b791927153217340634071406140b2a8b68784a6a364a2645263a653b4827062ba52a742874263426042b791532163407140b2a884a6a364a2645263a653914364726172ba52864263429432532132402140 box29527_11_gram6_run0_eq (run_from_eq row29527Orientation.signs 32 4 0xb482b472b791b291b2a8ba87b165b684ba64a7649143b192b482b472b721b2a8619784a6b684ba64a2649473a653b482b472b6429642b791927153217340634071406140b2a8b687 box29527_11_gram6_run32_eq (box29527_11_gram6_run64_eq))

def box29527_11_gram6 : Tree 12 := .close 68 0xb482b472b791b291b2a8ba87b165b684ba64a7649143b192b482b472b721b2a8619784a6b684ba64a2649473a653b482b472b6429642b791927153217340634071406140b2a8b68784a6a364a2645263a653b4827062ba52a742874263426042b791532163407140b2a884a6a364a2645263a653914364726172ba52864263429432532132402140
private theorem box29527_11_gram6_checked : box29527_11_gram6.checkToFrom row29527Orientation.signs (fun _ => false) box29527_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box29527_11_gram6_run (by decide +kernel)

def box29527_11_gram4 : Tree 12 := .split 15 0x94735263532173406340526370626342604284a6a2646472b42132402140 2 4 (-128328998550452) box29527_11_gram5 box29527_11_gram6
private theorem box29527_11_gram4_checked : box29527_11_gram4.checkToFrom row29527Orientation.signs (fun _ => false) box29527_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box29527_11_gram4_run box29527_11_gram4_left_eq box29527_11_gram4_right_eq box29527_11_gram5_checked box29527_11_gram6_checked

private def box29527_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_11_gram3_right.bind (run row29527Orientation.signs 32 0xb2a881b7ba53b3928742ba32b2a8b392ba32b2a8b392ba32b2a8b3a58374a364a2648064a653b392ba32b2a8b392ba325321b2a884a6b3a5a364a2645263a653b3925321ba70b2a8a364a264a0645263a6535321ba70a0645263a653b791b07153215263914321433240327494738642b791a74073406340714084a6a064706263426042647260727042))).map Grid.toRows)
private def box29527_11_gram7_run0 : Option (Grid 12) := box29527_11_gram7_run0Rows.map Grid.ofRows
private theorem box29527_11_gram7_run0_eq : (box29527_11_gram3_right.bind (run row29527Orientation.signs 32 0xb2a881b7ba53b3928742ba32b2a8b392ba32b2a8b392ba32b2a8b3a58374a364a2648064a653b392ba32b2a8b392ba325321b2a884a6b3a5a364a2645263a653b3925321ba70b2a8a364a264a0645263a6535321ba70a0645263a653b791b07153215263914321433240327494738642b791a74073406340714084a6a064706263426042647260727042)) = box29527_11_gram7_run0 := by decide +kernel

private def box29527_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_11_gram7_run0.bind (run row29527Orientation.signs 32 0xb2a881b7ba53b3928742ba32b2a8b392ba32b2a8b392ba32b2a8b3a58374a364a2648064a653b392ba32b2a8b392ba325321b2a884a6b3a5a364a2645263a653b3925321ba70b2a8a364))).map Grid.toRows)
private def box29527_11_gram7_run32 : Option (Grid 12) := box29527_11_gram7_run32Rows.map Grid.ofRows
private theorem box29527_11_gram7_run32_eq : (box29527_11_gram7_run0.bind (run row29527Orientation.signs 32 0xb2a881b7ba53b3928742ba32b2a8b392ba32b2a8b392ba32b2a8b3a58374a364a2648064a653b392ba32b2a8b392ba325321b2a884a6b3a5a364a2645263a653b3925321ba70b2a8a364)) = box29527_11_gram7_run32 := by decide +kernel

private def box29527_11_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_11_gram7_run32.bind (run row29527Orientation.signs 5 0xb2a881b7ba53b3928742))).map Grid.toRows)
private def box29527_11_gram7_run64 : Option (Grid 12) := box29527_11_gram7_run64Rows.map Grid.ofRows
private theorem box29527_11_gram7_run64_eq : (box29527_11_gram7_run32.bind (run row29527Orientation.signs 5 0xb2a881b7ba53b3928742)) = box29527_11_gram7_run64 := by decide +kernel

private theorem box29527_11_gram7_run : box29527_11_gram3_right.bind (run row29527Orientation.signs 69 0xb2a881b7ba53b3928742ba32b2a8b392ba32b2a8b392ba32b2a8b3a58374a364a2648064a653b392ba32b2a8b392ba325321b2a884a6b3a5a364a2645263a653b3925321ba70b2a8a364a264a0645263a6535321ba70a0645263a653b791b07153215263914321433240327494738642b791a74073406340714084a6a064706263426042647260727042) = box29527_11_gram7_run64 :=
  run_from_eq row29527Orientation.signs 32 37 0xb2a881b7ba53b3928742ba32b2a8b392ba32b2a8b392ba32b2a8b3a58374a364a2648064a653b392ba32b2a8b392ba325321b2a884a6b3a5a364a2645263a653b3925321ba70b2a8a364a264a0645263a6535321ba70a0645263a653b791b07153215263914321433240327494738642b791a74073406340714084a6a064706263426042647260727042 box29527_11_gram7_run0_eq (run_from_eq row29527Orientation.signs 32 5 0xb2a881b7ba53b3928742ba32b2a8b392ba32b2a8b392ba32b2a8b3a58374a364a2648064a653b392ba32b2a8b392ba325321b2a884a6b3a5a364a2645263a653b3925321ba70b2a8a364 box29527_11_gram7_run32_eq (box29527_11_gram7_run64_eq))

private def box29527_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_11_gram7_run64 0 0 2 4 (-112724165916930) false).map Grid.toRows)
private def box29527_11_gram7_left : Option (Grid 12) := box29527_11_gram7_leftRows.map Grid.ofRows
private theorem box29527_11_gram7_left_eq : splitChild? row29527Orientation.signs box29527_11_gram7_run64 0 0 2 4 (-112724165916930) false = box29527_11_gram7_left := by decide +kernel

private def box29527_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_11_gram7_run64 0 0 2 4 (-112724165916930) true).map Grid.toRows)
private def box29527_11_gram7_right : Option (Grid 12) := box29527_11_gram7_rightRows.map Grid.ofRows
private theorem box29527_11_gram7_right_eq : splitChild? row29527Orientation.signs box29527_11_gram7_run64 0 0 2 4 (-112724165916930) true = box29527_11_gram7_right := by decide +kernel

private def box29527_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_11_gram7_left.bind (run row29527Orientation.signs 11 0xb26552b35263b653b253b3926342b632532132402140))).map Grid.toRows)
private def box29527_11_gram8_run0 : Option (Grid 12) := box29527_11_gram8_run0Rows.map Grid.ofRows
private theorem box29527_11_gram8_run0_eq : (box29527_11_gram7_left.bind (run row29527Orientation.signs 11 0xb26552b35263b653b253b3926342b632532132402140)) = box29527_11_gram8_run0 := by decide +kernel

private theorem box29527_11_gram8_run : box29527_11_gram7_left.bind (run row29527Orientation.signs 11 0xb26552b35263b653b253b3926342b632532132402140) = box29527_11_gram8_run0 :=
  box29527_11_gram8_run0_eq

def box29527_11_gram8 : Tree 12 := .close 11 0xb26552b35263b653b253b3926342b632532132402140
private theorem box29527_11_gram8_checked : box29527_11_gram8.checkToFrom row29527Orientation.signs (fun _ => false) box29527_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box29527_11_gram8_run (by decide +kernel)

private def box29527_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_11_gram7_right.bind (run row29527Orientation.signs 21 0xb18661b5b1658165b68485b38563b463b6536143b392b482864283426342b13253218170324021408420))).map Grid.toRows)
private def box29527_11_gram9_run0 : Option (Grid 12) := box29527_11_gram9_run0Rows.map Grid.ofRows
private theorem box29527_11_gram9_run0_eq : (box29527_11_gram7_right.bind (run row29527Orientation.signs 21 0xb18661b5b1658165b68485b38563b463b6536143b392b482864283426342b13253218170324021408420)) = box29527_11_gram9_run0 := by decide +kernel

private theorem box29527_11_gram9_run : box29527_11_gram7_right.bind (run row29527Orientation.signs 21 0xb18661b5b1658165b68485b38563b463b6536143b392b482864283426342b13253218170324021408420) = box29527_11_gram9_run0 :=
  box29527_11_gram9_run0_eq

def box29527_11_gram9 : Tree 12 := .close 21 0xb18661b5b1658165b68485b38563b463b6536143b392b482864283426342b13253218170324021408420
private theorem box29527_11_gram9_checked : box29527_11_gram9.checkToFrom row29527Orientation.signs (fun _ => false) box29527_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box29527_11_gram9_run (by decide +kernel)

def box29527_11_gram7 : Tree 12 := .split 69 0xb2a881b7ba53b3928742ba32b2a8b392ba32b2a8b392ba32b2a8b3a58374a364a2648064a653b392ba32b2a8b392ba325321b2a884a6b3a5a364a2645263a653b3925321ba70b2a8a364a264a0645263a6535321ba70a0645263a653b791b07153215263914321433240327494738642b791a74073406340714084a6a064706263426042647260727042 2 4 (-112724165916930) box29527_11_gram8 box29527_11_gram9
private theorem box29527_11_gram7_checked : box29527_11_gram7.checkToFrom row29527Orientation.signs (fun _ => false) box29527_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box29527_11_gram7_run box29527_11_gram7_left_eq box29527_11_gram7_right_eq box29527_11_gram8_checked box29527_11_gram9_checked

def box29527_11_gram3 : Tree 12 := .split 0 0x0 2 4 (-120526582233691) box29527_11_gram4 box29527_11_gram7
private theorem box29527_11_gram3_checked : box29527_11_gram3.checkToFrom row29527Orientation.signs (fun _ => false) box29527_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box29527_11_gram3_run box29527_11_gram3_left_eq box29527_11_gram3_right_eq box29527_11_gram4_checked box29527_11_gram7_checked

def box29527_11_gram1 : Tree 12 := .split 2 0x94322140 2 4 (-136131414867213) box29527_11_gram2 box29527_11_gram3
private theorem box29527_11_gram1_checked : box29527_11_gram1.checkToFrom row29527Orientation.signs (fun _ => false) box29527_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box29527_11_gram1_run box29527_11_gram1_left_eq box29527_11_gram1_right_eq box29527_11_gram2_checked box29527_11_gram3_checked

private def box29527_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_11_gram0_right.bind (run row29527Orientation.signs 1 0x9472))).map Grid.toRows)
private def box29527_11_gram10_run0 : Option (Grid 12) := box29527_11_gram10_run0Rows.map Grid.ofRows
private theorem box29527_11_gram10_run0_eq : (box29527_11_gram0_right.bind (run row29527Orientation.signs 1 0x9472)) = box29527_11_gram10_run0 := by decide +kernel

private theorem box29527_11_gram10_run : box29527_11_gram0_right.bind (run row29527Orientation.signs 1 0x9472) = box29527_11_gram10_run0 :=
  box29527_11_gram10_run0_eq

private def box29527_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_11_gram10_run0 0 0 2 4 (-68819634215422) false).map Grid.toRows)
private def box29527_11_gram10_left : Option (Grid 12) := box29527_11_gram10_leftRows.map Grid.ofRows
private theorem box29527_11_gram10_left_eq : splitChild? row29527Orientation.signs box29527_11_gram10_run0 0 0 2 4 (-68819634215422) false = box29527_11_gram10_left := by decide +kernel

private def box29527_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_11_gram10_run0 0 0 2 4 (-68819634215422) true).map Grid.toRows)
private def box29527_11_gram10_right : Option (Grid 12) := box29527_11_gram10_rightRows.map Grid.ofRows
private theorem box29527_11_gram10_right_eq : splitChild? row29527Orientation.signs box29527_11_gram10_run0 0 0 2 4 (-68819634215422) true = box29527_11_gram10_right := by decide +kernel

private def box29527_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_11_gram10_left.bind (run row29527Orientation.signs 5 0x84a63274734064727042))).map Grid.toRows)
private def box29527_11_gram11_run0 : Option (Grid 12) := box29527_11_gram11_run0Rows.map Grid.ofRows
private theorem box29527_11_gram11_run0_eq : (box29527_11_gram10_left.bind (run row29527Orientation.signs 5 0x84a63274734064727042)) = box29527_11_gram11_run0 := by decide +kernel

private theorem box29527_11_gram11_run : box29527_11_gram10_left.bind (run row29527Orientation.signs 5 0x84a63274734064727042) = box29527_11_gram11_run0 :=
  box29527_11_gram11_run0_eq

private def box29527_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_11_gram11_run0 0 0 2 4 (-86870691907796) false).map Grid.toRows)
private def box29527_11_gram11_left : Option (Grid 12) := box29527_11_gram11_leftRows.map Grid.ofRows
private theorem box29527_11_gram11_left_eq : splitChild? row29527Orientation.signs box29527_11_gram11_run0 0 0 2 4 (-86870691907796) false = box29527_11_gram11_left := by decide +kernel

private def box29527_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_11_gram11_run0 0 0 2 4 (-86870691907796) true).map Grid.toRows)
private def box29527_11_gram11_right : Option (Grid 12) := box29527_11_gram11_rightRows.map Grid.ofRows
private theorem box29527_11_gram11_right_eq : splitChild? row29527Orientation.signs box29527_11_gram11_run0 0 0 2 4 (-86870691907796) true = box29527_11_gram11_right := by decide +kernel

private def box29527_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_11_gram11_left.bind (run row29527Orientation.signs 32 0x8143839298b183408120321084a6b1a5a6539143ba32b281b321532194706340a140214021308120a086a3648364526321439043864280429432a1323240b298639784a6a284327496438642604273406340842084a6a064806464728642704260422140))).map Grid.toRows)
private def box29527_11_gram12_run0 : Option (Grid 12) := box29527_11_gram12_run0Rows.map Grid.ofRows
private theorem box29527_11_gram12_run0_eq : (box29527_11_gram11_left.bind (run row29527Orientation.signs 32 0x8143839298b183408120321084a6b1a5a6539143ba32b281b321532194706340a140214021308120a086a3648364526321439043864280429432a1323240b298639784a6a284327496438642604273406340842084a6a064806464728642704260422140)) = box29527_11_gram12_run0 := by decide +kernel

private def box29527_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_11_gram12_run0.bind (run row29527Orientation.signs 18 0x8143839298b183408120321084a6b1a5a6539143ba32b281b321532194706340a1402140))).map Grid.toRows)
private def box29527_11_gram12_run32 : Option (Grid 12) := box29527_11_gram12_run32Rows.map Grid.ofRows
private theorem box29527_11_gram12_run32_eq : (box29527_11_gram12_run0.bind (run row29527Orientation.signs 18 0x8143839298b183408120321084a6b1a5a6539143ba32b281b321532194706340a1402140)) = box29527_11_gram12_run32 := by decide +kernel

private theorem box29527_11_gram12_run : box29527_11_gram11_left.bind (run row29527Orientation.signs 50 0x8143839298b183408120321084a6b1a5a6539143ba32b281b321532194706340a140214021308120a086a3648364526321439043864280429432a1323240b298639784a6a284327496438642604273406340842084a6a064806464728642704260422140) = box29527_11_gram12_run32 :=
  run_from_eq row29527Orientation.signs 32 18 0x8143839298b183408120321084a6b1a5a6539143ba32b281b321532194706340a140214021308120a086a3648364526321439043864280429432a1323240b298639784a6a284327496438642604273406340842084a6a064806464728642704260422140 box29527_11_gram12_run0_eq (box29527_11_gram12_run32_eq)

def box29527_11_gram12 : Tree 12 := .close 50 0x8143839298b183408120321084a6b1a5a6539143ba32b281b321532194706340a140214021308120a086a3648364526321439043864280429432a1323240b298639784a6a284327496438642604273406340842084a6a064806464728642704260422140
private theorem box29527_11_gram12_checked : box29527_11_gram12.checkToFrom row29527Orientation.signs (fun _ => false) box29527_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box29527_11_gram12_run (by decide +kernel)

private def box29527_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_11_gram11_right.bind (run row29527Orientation.signs 3 0x214021303240))).map Grid.toRows)
private def box29527_11_gram13_run0 : Option (Grid 12) := box29527_11_gram13_run0Rows.map Grid.ofRows
private theorem box29527_11_gram13_run0_eq : (box29527_11_gram11_right.bind (run row29527Orientation.signs 3 0x214021303240)) = box29527_11_gram13_run0 := by decide +kernel

private theorem box29527_11_gram13_run : box29527_11_gram11_right.bind (run row29527Orientation.signs 3 0x214021303240) = box29527_11_gram13_run0 :=
  box29527_11_gram13_run0_eq

def box29527_11_gram13 : Tree 12 := .close 3 0x214021303240
private theorem box29527_11_gram13_checked : box29527_11_gram13.checkToFrom row29527Orientation.signs (fun _ => false) box29527_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box29527_11_gram13_run (by decide +kernel)

def box29527_11_gram11 : Tree 12 := .split 5 0x84a63274734064727042 2 4 (-86870691907796) box29527_11_gram12 box29527_11_gram13
private theorem box29527_11_gram11_checked : box29527_11_gram11.checkToFrom row29527Orientation.signs (fun _ => false) box29527_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box29527_11_gram11_run box29527_11_gram11_left_eq box29527_11_gram11_right_eq box29527_11_gram12_checked box29527_11_gram13_checked

private def box29527_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_11_gram10_right.bind (run row29527Orientation.signs 6 0x924094309420904394729042))).map Grid.toRows)
private def box29527_11_gram14_run0 : Option (Grid 12) := box29527_11_gram14_run0Rows.map Grid.ofRows
private theorem box29527_11_gram14_run0_eq : (box29527_11_gram10_right.bind (run row29527Orientation.signs 6 0x924094309420904394729042)) = box29527_11_gram14_run0 := by decide +kernel

private theorem box29527_11_gram14_run : box29527_11_gram10_right.bind (run row29527Orientation.signs 6 0x924094309420904394729042) = box29527_11_gram14_run0 :=
  box29527_11_gram14_run0_eq

def box29527_11_gram14 : Tree 12 := .close 6 0x924094309420904394729042
private theorem box29527_11_gram14_checked : box29527_11_gram14.checkToFrom row29527Orientation.signs (fun _ => false) box29527_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box29527_11_gram14_run (by decide +kernel)

def box29527_11_gram10 : Tree 12 := .split 1 0x9472 2 4 (-68819634215422) box29527_11_gram11 box29527_11_gram14
private theorem box29527_11_gram10_checked : box29527_11_gram10.checkToFrom row29527Orientation.signs (fun _ => false) box29527_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box29527_11_gram10_run box29527_11_gram10_left_eq box29527_11_gram10_right_eq box29527_11_gram11_checked box29527_11_gram14_checked

def box29527_11_gram0 : Tree 12 := .split 6 0x63a49473a043b09273407310 2 4 (-104921749600169) box29527_11_gram1 box29527_11_gram10
private theorem box29527_11_gram0_checked : box29527_11_gram0.checkToFrom row29527Orientation.signs (fun _ => false) box29527_11_start = true :=
  Tree.checkToFrom_split_eq box29527_11_gram0_run box29527_11_gram0_left_eq box29527_11_gram0_right_eq box29527_11_gram1_checked box29527_11_gram10_checked

def box29527_11 : CoherenceTree 12 := .box box29527_11_gram0

theorem box29527_11_checked : box29527_11.withAngles row29527Pattern row29527Orientation.signs row29527Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29527Pattern) (s := row29527Orientation.signs) (cuts := row29527Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box29527_11_gram0)
    box29527_11_start_eq box29527_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

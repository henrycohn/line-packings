module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29527 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29527_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29527Pattern row29527Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box29527_12_start : Option (Grid 12) := box29527_12_startRows.map Grid.ofRows
private theorem box29527_12_start_eq : (some (angleStart row29527Pattern row29527Cuts (209329421742506, 209698857649439))) = box29527_12_start := by decide +kernel

private def box29527_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_12_start.bind (run row29527Orientation.signs 6 0x63a4a043b092907171407310))).map Grid.toRows)
private def box29527_12_gram0_run0 : Option (Grid 12) := box29527_12_gram0_run0Rows.map Grid.ofRows
private theorem box29527_12_gram0_run0_eq : (box29527_12_start.bind (run row29527Orientation.signs 6 0x63a4a043b092907171407310)) = box29527_12_gram0_run0 := by decide +kernel

private theorem box29527_12_gram0_run : box29527_12_start.bind (run row29527Orientation.signs 6 0x63a4a043b092907171407310) = box29527_12_gram0_run0 :=
  box29527_12_gram0_run0_eq

private def box29527_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_12_gram0_run0 0 0 2 4 (-104967897630515) false).map Grid.toRows)
private def box29527_12_gram0_left : Option (Grid 12) := box29527_12_gram0_leftRows.map Grid.ofRows
private theorem box29527_12_gram0_left_eq : splitChild? row29527Orientation.signs box29527_12_gram0_run0 0 0 2 4 (-104967897630515) false = box29527_12_gram0_left := by decide +kernel

private def box29527_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_12_gram0_run0 0 0 2 4 (-104967897630515) true).map Grid.toRows)
private def box29527_12_gram0_right : Option (Grid 12) := box29527_12_gram0_rightRows.map Grid.ofRows
private theorem box29527_12_gram0_right_eq : splitChild? row29527Orientation.signs box29527_12_gram0_run0 0 0 2 4 (-104967897630515) true = box29527_12_gram0_right := by decide +kernel

private def box29527_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_12_gram0_left.bind (run row29527Orientation.signs 1 0x9432))).map Grid.toRows)
private def box29527_12_gram1_run0 : Option (Grid 12) := box29527_12_gram1_run0Rows.map Grid.ofRows
private theorem box29527_12_gram1_run0_eq : (box29527_12_gram0_left.bind (run row29527Orientation.signs 1 0x9432)) = box29527_12_gram1_run0 := by decide +kernel

private theorem box29527_12_gram1_run : box29527_12_gram0_left.bind (run row29527Orientation.signs 1 0x9432) = box29527_12_gram1_run0 :=
  box29527_12_gram1_run0_eq

private def box29527_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_12_gram1_run0 0 0 2 4 (-135127400843953) false).map Grid.toRows)
private def box29527_12_gram1_left : Option (Grid 12) := box29527_12_gram1_leftRows.map Grid.ofRows
private theorem box29527_12_gram1_left_eq : splitChild? row29527Orientation.signs box29527_12_gram1_run0 0 0 2 4 (-135127400843953) false = box29527_12_gram1_left := by decide +kernel

private def box29527_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_12_gram1_run0 0 0 2 4 (-135127400843953) true).map Grid.toRows)
private def box29527_12_gram1_right : Option (Grid 12) := box29527_12_gram1_rightRows.map Grid.ofRows
private theorem box29527_12_gram1_right_eq : splitChild? row29527Orientation.signs box29527_12_gram1_run0 0 0 2 4 (-135127400843953) true = box29527_12_gram1_right := by decide +kernel

private def box29527_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_12_gram1_left.bind (run row29527Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29527_12_gram2_run0 : Option (Grid 12) := box29527_12_gram2_run0Rows.map Grid.ofRows
private theorem box29527_12_gram2_run0_eq : (box29527_12_gram1_left.bind (run row29527Orientation.signs 1 0x4120)) = box29527_12_gram2_run0 := by decide +kernel

private theorem box29527_12_gram2_run : box29527_12_gram1_left.bind (run row29527Orientation.signs 1 0x4120) = box29527_12_gram2_run0 :=
  box29527_12_gram2_run0_eq

def box29527_12_gram2 : Tree 12 := .close 1 0x4120
private theorem box29527_12_gram2_checked : box29527_12_gram2.checkToFrom row29527Orientation.signs (fun _ => false) box29527_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box29527_12_gram2_run (by decide +kernel)

private theorem box29527_12_gram3_run : box29527_12_gram1_right.bind (run row29527Orientation.signs 0 0x0) = box29527_12_gram1_right :=
  run_from_zero row29527Orientation.signs 0 box29527_12_gram1_right

private def box29527_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_12_gram1_right 0 0 2 4 (-120047649237234) false).map Grid.toRows)
private def box29527_12_gram3_left : Option (Grid 12) := box29527_12_gram3_leftRows.map Grid.ofRows
private theorem box29527_12_gram3_left_eq : splitChild? row29527Orientation.signs box29527_12_gram1_right 0 0 2 4 (-120047649237234) false = box29527_12_gram3_left := by decide +kernel

private def box29527_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_12_gram1_right 0 0 2 4 (-120047649237234) true).map Grid.toRows)
private def box29527_12_gram3_right : Option (Grid 12) := box29527_12_gram3_rightRows.map Grid.ofRows
private theorem box29527_12_gram3_right_eq : splitChild? row29527Orientation.signs box29527_12_gram1_right 0 0 2 4 (-120047649237234) true = box29527_12_gram3_right := by decide +kernel

private def box29527_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_12_gram3_left.bind (run row29527Orientation.signs 22 0x84a6a2645263a653532152635321a36452639473532173406340714052637062634260426472b42132402140))).map Grid.toRows)
private def box29527_12_gram4_run0 : Option (Grid 12) := box29527_12_gram4_run0Rows.map Grid.ofRows
private theorem box29527_12_gram4_run0_eq : (box29527_12_gram3_left.bind (run row29527Orientation.signs 22 0x84a6a2645263a653532152635321a36452639473532173406340714052637062634260426472b42132402140)) = box29527_12_gram4_run0 := by decide +kernel

private theorem box29527_12_gram4_run : box29527_12_gram3_left.bind (run row29527Orientation.signs 22 0x84a6a2645263a653532152635321a36452639473532173406340714052637062634260426472b42132402140) = box29527_12_gram4_run0 :=
  box29527_12_gram4_run0_eq

private def box29527_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_12_gram4_run0 0 0 2 4 (-127587525040594) false).map Grid.toRows)
private def box29527_12_gram4_left : Option (Grid 12) := box29527_12_gram4_leftRows.map Grid.ofRows
private theorem box29527_12_gram4_left_eq : splitChild? row29527Orientation.signs box29527_12_gram4_run0 0 0 2 4 (-127587525040594) false = box29527_12_gram4_left := by decide +kernel

private def box29527_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_12_gram4_run0 0 0 2 4 (-127587525040594) true).map Grid.toRows)
private def box29527_12_gram4_right : Option (Grid 12) := box29527_12_gram4_rightRows.map Grid.ofRows
private theorem box29527_12_gram4_right_eq : splitChild? row29527Orientation.signs box29527_12_gram4_run0 0 0 2 4 (-127587525040594) true = box29527_12_gram4_right := by decide +kernel

private def box29527_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_12_gram4_left.bind (run row29527Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29527_12_gram5_run0 : Option (Grid 12) := box29527_12_gram5_run0Rows.map Grid.ofRows
private theorem box29527_12_gram5_run0_eq : (box29527_12_gram4_left.bind (run row29527Orientation.signs 1 0x4120)) = box29527_12_gram5_run0 := by decide +kernel

private theorem box29527_12_gram5_run : box29527_12_gram4_left.bind (run row29527Orientation.signs 1 0x4120) = box29527_12_gram5_run0 :=
  box29527_12_gram5_run0_eq

def box29527_12_gram5 : Tree 12 := .close 1 0x4120
private theorem box29527_12_gram5_checked : box29527_12_gram5.checkToFrom row29527Orientation.signs (fun _ => false) box29527_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box29527_12_gram5_run (by decide +kernel)

private def box29527_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_12_gram4_right.bind (run row29527Orientation.signs 32 0x1093904391b2947292b19271b2a8ba87b165b684ba64a264a6539143b482b472b742a74287425321b2a884a6ba64a26494735263a653b482b472b642b79153217340634071406140b2a884a6a364a2645263a653b482b4727062ba5263426042b79153216340b2a884a6a364a2645263a653914364726172ba52864263429432532132402140))).map Grid.toRows)
private def box29527_12_gram6_run0 : Option (Grid 12) := box29527_12_gram6_run0Rows.map Grid.ofRows
private theorem box29527_12_gram6_run0_eq : (box29527_12_gram4_right.bind (run row29527Orientation.signs 32 0x1093904391b2947292b19271b2a8ba87b165b684ba64a264a6539143b482b472b742a74287425321b2a884a6ba64a26494735263a653b482b472b642b79153217340634071406140b2a884a6a364a2645263a653b482b4727062ba5263426042b79153216340b2a884a6a364a2645263a653914364726172ba52864263429432532132402140)) = box29527_12_gram6_run0 := by decide +kernel

private def box29527_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_12_gram6_run0.bind (run row29527Orientation.signs 32 0x1093904391b2947292b19271b2a8ba87b165b684ba64a264a6539143b482b472b742a74287425321b2a884a6ba64a26494735263a653b482b472b642b7915321734063407140))).map Grid.toRows)
private def box29527_12_gram6_run32 : Option (Grid 12) := box29527_12_gram6_run32Rows.map Grid.ofRows
private theorem box29527_12_gram6_run32_eq : (box29527_12_gram6_run0.bind (run row29527Orientation.signs 32 0x1093904391b2947292b19271b2a8ba87b165b684ba64a264a6539143b482b472b742a74287425321b2a884a6ba64a26494735263a653b482b472b642b7915321734063407140)) = box29527_12_gram6_run32 := by decide +kernel

private def box29527_12_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_12_gram6_run32.bind (run row29527Orientation.signs 3 0x1093904391b2))).map Grid.toRows)
private def box29527_12_gram6_run64 : Option (Grid 12) := box29527_12_gram6_run64Rows.map Grid.ofRows
private theorem box29527_12_gram6_run64_eq : (box29527_12_gram6_run32.bind (run row29527Orientation.signs 3 0x1093904391b2)) = box29527_12_gram6_run64 := by decide +kernel

private theorem box29527_12_gram6_run : box29527_12_gram4_right.bind (run row29527Orientation.signs 67 0x1093904391b2947292b19271b2a8ba87b165b684ba64a264a6539143b482b472b742a74287425321b2a884a6ba64a26494735263a653b482b472b642b79153217340634071406140b2a884a6a364a2645263a653b482b4727062ba5263426042b79153216340b2a884a6a364a2645263a653914364726172ba52864263429432532132402140) = box29527_12_gram6_run64 :=
  run_from_eq row29527Orientation.signs 32 35 0x1093904391b2947292b19271b2a8ba87b165b684ba64a264a6539143b482b472b742a74287425321b2a884a6ba64a26494735263a653b482b472b642b79153217340634071406140b2a884a6a364a2645263a653b482b4727062ba5263426042b79153216340b2a884a6a364a2645263a653914364726172ba52864263429432532132402140 box29527_12_gram6_run0_eq (run_from_eq row29527Orientation.signs 32 3 0x1093904391b2947292b19271b2a8ba87b165b684ba64a264a6539143b482b472b742a74287425321b2a884a6ba64a26494735263a653b482b472b642b7915321734063407140 box29527_12_gram6_run32_eq (box29527_12_gram6_run64_eq))

def box29527_12_gram6 : Tree 12 := .close 67 0x1093904391b2947292b19271b2a8ba87b165b684ba64a264a6539143b482b472b742a74287425321b2a884a6ba64a26494735263a653b482b472b642b79153217340634071406140b2a884a6a364a2645263a653b482b4727062ba5263426042b79153216340b2a884a6a364a2645263a653914364726172ba52864263429432532132402140
private theorem box29527_12_gram6_checked : box29527_12_gram6.checkToFrom row29527Orientation.signs (fun _ => false) box29527_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box29527_12_gram6_run (by decide +kernel)

def box29527_12_gram4 : Tree 12 := .split 22 0x84a6a2645263a653532152635321a36452639473532173406340714052637062634260426472b42132402140 2 4 (-127587525040594) box29527_12_gram5 box29527_12_gram6
private theorem box29527_12_gram4_checked : box29527_12_gram4.checkToFrom row29527Orientation.signs (fun _ => false) box29527_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box29527_12_gram4_run box29527_12_gram4_left_eq box29527_12_gram4_right_eq box29527_12_gram5_checked box29527_12_gram6_checked

private def box29527_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_12_gram3_right.bind (run row29527Orientation.signs 25 0x806484a68642b791b07184a6526391438642b79184a632749473914373406340714094737062634260427340647260727042))).map Grid.toRows)
private def box29527_12_gram7_run0 : Option (Grid 12) := box29527_12_gram7_run0Rows.map Grid.ofRows
private theorem box29527_12_gram7_run0_eq : (box29527_12_gram3_right.bind (run row29527Orientation.signs 25 0x806484a68642b791b07184a6526391438642b79184a632749473914373406340714094737062634260427340647260727042)) = box29527_12_gram7_run0 := by decide +kernel

private theorem box29527_12_gram7_run : box29527_12_gram3_right.bind (run row29527Orientation.signs 25 0x806484a68642b791b07184a6526391438642b79184a632749473914373406340714094737062634260427340647260727042) = box29527_12_gram7_run0 :=
  box29527_12_gram7_run0_eq

private def box29527_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_12_gram7_run0 0 0 2 4 (-112507773433875) false).map Grid.toRows)
private def box29527_12_gram7_left : Option (Grid 12) := box29527_12_gram7_leftRows.map Grid.ofRows
private theorem box29527_12_gram7_left_eq : splitChild? row29527Orientation.signs box29527_12_gram7_run0 0 0 2 4 (-112507773433875) false = box29527_12_gram7_left := by decide +kernel

private def box29527_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_12_gram7_run0 0 0 2 4 (-112507773433875) true).map Grid.toRows)
private def box29527_12_gram7_right : Option (Grid 12) := box29527_12_gram7_rightRows.map Grid.ofRows
private theorem box29527_12_gram7_right_eq : splitChild? row29527Orientation.signs box29527_12_gram7_run0 0 0 2 4 (-112507773433875) true = box29527_12_gram7_right := by decide +kernel

private def box29527_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_12_gram7_left.bind (run row29527Orientation.signs 32 0xb95395b2b392b35295329271532171402140b2a8a2645263a6539143214370626342604294325321ba702170a7406340324071403274a0645263a653647270626342604253212140))).map Grid.toRows)
private def box29527_12_gram8_run0 : Option (Grid 12) := box29527_12_gram8_run0Rows.map Grid.ofRows
private theorem box29527_12_gram8_run0_eq : (box29527_12_gram7_left.bind (run row29527Orientation.signs 32 0xb95395b2b392b35295329271532171402140b2a8a2645263a6539143214370626342604294325321ba702170a7406340324071403274a0645263a653647270626342604253212140)) = box29527_12_gram8_run0 := by decide +kernel

private def box29527_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_12_gram8_run0.bind (run row29527Orientation.signs 4 0xb95395b2b392b352))).map Grid.toRows)
private def box29527_12_gram8_run32 : Option (Grid 12) := box29527_12_gram8_run32Rows.map Grid.ofRows
private theorem box29527_12_gram8_run32_eq : (box29527_12_gram8_run0.bind (run row29527Orientation.signs 4 0xb95395b2b392b352)) = box29527_12_gram8_run32 := by decide +kernel

private theorem box29527_12_gram8_run : box29527_12_gram7_left.bind (run row29527Orientation.signs 36 0xb95395b2b392b35295329271532171402140b2a8a2645263a6539143214370626342604294325321ba702170a7406340324071403274a0645263a653647270626342604253212140) = box29527_12_gram8_run32 :=
  run_from_eq row29527Orientation.signs 32 4 0xb95395b2b392b35295329271532171402140b2a8a2645263a6539143214370626342604294325321ba702170a7406340324071403274a0645263a653647270626342604253212140 box29527_12_gram8_run0_eq (box29527_12_gram8_run32_eq)

def box29527_12_gram8 : Tree 12 := .close 36 0xb95395b2b392b35295329271532171402140b2a8a2645263a6539143214370626342604294325321ba702170a7406340324071403274a0645263a653647270626342604253212140
private theorem box29527_12_gram8_checked : box29527_12_gram8.checkToFrom row29527Orientation.signs (fun _ => false) box29527_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box29527_12_gram8_run (by decide +kernel)

private def box29527_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_12_gram7_right.bind (run row29527Orientation.signs 29 0x32b9b2a8ba87a786b3a5a364a264a653874286426342b7915321ba70a7407140214084a6a0645263914321436472864270426042943232408420))).map Grid.toRows)
private def box29527_12_gram9_run0 : Option (Grid 12) := box29527_12_gram9_run0Rows.map Grid.ofRows
private theorem box29527_12_gram9_run0_eq : (box29527_12_gram7_right.bind (run row29527Orientation.signs 29 0x32b9b2a8ba87a786b3a5a364a264a653874286426342b7915321ba70a7407140214084a6a0645263914321436472864270426042943232408420)) = box29527_12_gram9_run0 := by decide +kernel

private theorem box29527_12_gram9_run : box29527_12_gram7_right.bind (run row29527Orientation.signs 29 0x32b9b2a8ba87a786b3a5a364a264a653874286426342b7915321ba70a7407140214084a6a0645263914321436472864270426042943232408420) = box29527_12_gram9_run0 :=
  box29527_12_gram9_run0_eq

def box29527_12_gram9 : Tree 12 := .close 29 0x32b9b2a8ba87a786b3a5a364a264a653874286426342b7915321ba70a7407140214084a6a0645263914321436472864270426042943232408420
private theorem box29527_12_gram9_checked : box29527_12_gram9.checkToFrom row29527Orientation.signs (fun _ => false) box29527_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box29527_12_gram9_run (by decide +kernel)

def box29527_12_gram7 : Tree 12 := .split 25 0x806484a68642b791b07184a6526391438642b79184a632749473914373406340714094737062634260427340647260727042 2 4 (-112507773433875) box29527_12_gram8 box29527_12_gram9
private theorem box29527_12_gram7_checked : box29527_12_gram7.checkToFrom row29527Orientation.signs (fun _ => false) box29527_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box29527_12_gram7_run box29527_12_gram7_left_eq box29527_12_gram7_right_eq box29527_12_gram8_checked box29527_12_gram9_checked

def box29527_12_gram3 : Tree 12 := .split 0 0x0 2 4 (-120047649237234) box29527_12_gram4 box29527_12_gram7
private theorem box29527_12_gram3_checked : box29527_12_gram3.checkToFrom row29527Orientation.signs (fun _ => false) box29527_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box29527_12_gram3_run box29527_12_gram3_left_eq box29527_12_gram3_right_eq box29527_12_gram4_checked box29527_12_gram7_checked

def box29527_12_gram1 : Tree 12 := .split 1 0x9432 2 4 (-135127400843953) box29527_12_gram2 box29527_12_gram3
private theorem box29527_12_gram1_checked : box29527_12_gram1.checkToFrom row29527Orientation.signs (fun _ => false) box29527_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box29527_12_gram1_run box29527_12_gram1_left_eq box29527_12_gram1_right_eq box29527_12_gram2_checked box29527_12_gram3_checked

private theorem box29527_12_gram10_run : box29527_12_gram0_right.bind (run row29527Orientation.signs 0 0x0) = box29527_12_gram0_right :=
  run_from_zero row29527Orientation.signs 0 box29527_12_gram0_right

private def box29527_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_12_gram0_right 0 0 2 4 (-69360890603704) false).map Grid.toRows)
private def box29527_12_gram10_left : Option (Grid 12) := box29527_12_gram10_leftRows.map Grid.ofRows
private theorem box29527_12_gram10_left_eq : splitChild? row29527Orientation.signs box29527_12_gram0_right 0 0 2 4 (-69360890603704) false = box29527_12_gram10_left := by decide +kernel

private def box29527_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_12_gram0_right 0 0 2 4 (-69360890603704) true).map Grid.toRows)
private def box29527_12_gram10_right : Option (Grid 12) := box29527_12_gram10_rightRows.map Grid.ofRows
private theorem box29527_12_gram10_right_eq : splitChild? row29527Orientation.signs box29527_12_gram0_right 0 0 2 4 (-69360890603704) true = box29527_12_gram10_right := by decide +kernel

private def box29527_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_12_gram10_left.bind (run row29527Orientation.signs 6 0x84a632747340647260727042))).map Grid.toRows)
private def box29527_12_gram11_run0 : Option (Grid 12) := box29527_12_gram11_run0Rows.map Grid.ofRows
private theorem box29527_12_gram11_run0_eq : (box29527_12_gram10_left.bind (run row29527Orientation.signs 6 0x84a632747340647260727042)) = box29527_12_gram11_run0 := by decide +kernel

private theorem box29527_12_gram11_run : box29527_12_gram10_left.bind (run row29527Orientation.signs 6 0x84a632747340647260727042) = box29527_12_gram11_run0 :=
  box29527_12_gram11_run0_eq

private def box29527_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_12_gram11_run0 0 0 2 4 (-87164394117110) false).map Grid.toRows)
private def box29527_12_gram11_left : Option (Grid 12) := box29527_12_gram11_leftRows.map Grid.ofRows
private theorem box29527_12_gram11_left_eq : splitChild? row29527Orientation.signs box29527_12_gram11_run0 0 0 2 4 (-87164394117110) false = box29527_12_gram11_left := by decide +kernel

private def box29527_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_12_gram11_run0 0 0 2 4 (-87164394117110) true).map Grid.toRows)
private def box29527_12_gram11_right : Option (Grid 12) := box29527_12_gram11_rightRows.map Grid.ofRows
private theorem box29527_12_gram11_right_eq : splitChild? row29527Orientation.signs box29527_12_gram11_run0 0 0 2 4 (-87164394117110) true = box29527_12_gram11_right := by decide +kernel

private def box29527_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_12_gram11_left.bind (run row29527Orientation.signs 32 0xb043b392b482b0828042b2a8ba9884a6a9b5a6b5ba84b684a264b293a653ba429842b6428642a9329532943298b1b4919271532181203210a9b8b4a8b2a884a6b3a5a364a2645263a653914398428642ba32b281b3215321b4909470214021308120a284a364526321439043b08280429432b07163403240639784a6964286426042b4819470327073408140714084208120b29884a680649043947264728642704260422140))).map Grid.toRows)
private def box29527_12_gram12_run0 : Option (Grid 12) := box29527_12_gram12_run0Rows.map Grid.ofRows
private theorem box29527_12_gram12_run0_eq : (box29527_12_gram11_left.bind (run row29527Orientation.signs 32 0xb043b392b482b0828042b2a8ba9884a6a9b5a6b5ba84b684a264b293a653ba429842b6428642a9329532943298b1b4919271532181203210a9b8b4a8b2a884a6b3a5a364a2645263a653914398428642ba32b281b3215321b4909470214021308120a284a364526321439043b08280429432b07163403240639784a6964286426042b4819470327073408140714084208120b29884a680649043947264728642704260422140)) = box29527_12_gram12_run0 := by decide +kernel

private def box29527_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_12_gram12_run0.bind (run row29527Orientation.signs 32 0xb043b392b482b0828042b2a8ba9884a6a9b5a6b5ba84b684a264b293a653ba429842b6428642a9329532943298b1b4919271532181203210a9b8b4a8b2a884a6b3a5a364a2645263a653914398428642ba32b281b3215321b4909470214021308120a284a364))).map Grid.toRows)
private def box29527_12_gram12_run32 : Option (Grid 12) := box29527_12_gram12_run32Rows.map Grid.ofRows
private theorem box29527_12_gram12_run32_eq : (box29527_12_gram12_run0.bind (run row29527Orientation.signs 32 0xb043b392b482b0828042b2a8ba9884a6a9b5a6b5ba84b684a264b293a653ba429842b6428642a9329532943298b1b4919271532181203210a9b8b4a8b2a884a6b3a5a364a2645263a653914398428642ba32b281b3215321b4909470214021308120a284a364)) = box29527_12_gram12_run32 := by decide +kernel

private def box29527_12_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_12_gram12_run32.bind (run row29527Orientation.signs 19 0xb043b392b482b0828042b2a8ba9884a6a9b5a6b5ba84b684a264b293a653ba429842b6428642))).map Grid.toRows)
private def box29527_12_gram12_run64 : Option (Grid 12) := box29527_12_gram12_run64Rows.map Grid.ofRows
private theorem box29527_12_gram12_run64_eq : (box29527_12_gram12_run32.bind (run row29527Orientation.signs 19 0xb043b392b482b0828042b2a8ba9884a6a9b5a6b5ba84b684a264b293a653ba429842b6428642)) = box29527_12_gram12_run64 := by decide +kernel

private theorem box29527_12_gram12_run : box29527_12_gram11_left.bind (run row29527Orientation.signs 83 0xb043b392b482b0828042b2a8ba9884a6a9b5a6b5ba84b684a264b293a653ba429842b6428642a9329532943298b1b4919271532181203210a9b8b4a8b2a884a6b3a5a364a2645263a653914398428642ba32b281b3215321b4909470214021308120a284a364526321439043b08280429432b07163403240639784a6964286426042b4819470327073408140714084208120b29884a680649043947264728642704260422140) = box29527_12_gram12_run64 :=
  run_from_eq row29527Orientation.signs 32 51 0xb043b392b482b0828042b2a8ba9884a6a9b5a6b5ba84b684a264b293a653ba429842b6428642a9329532943298b1b4919271532181203210a9b8b4a8b2a884a6b3a5a364a2645263a653914398428642ba32b281b3215321b4909470214021308120a284a364526321439043b08280429432b07163403240639784a6964286426042b4819470327073408140714084208120b29884a680649043947264728642704260422140 box29527_12_gram12_run0_eq (run_from_eq row29527Orientation.signs 32 19 0xb043b392b482b0828042b2a8ba9884a6a9b5a6b5ba84b684a264b293a653ba429842b6428642a9329532943298b1b4919271532181203210a9b8b4a8b2a884a6b3a5a364a2645263a653914398428642ba32b281b3215321b4909470214021308120a284a364 box29527_12_gram12_run32_eq (box29527_12_gram12_run64_eq))

def box29527_12_gram12 : Tree 12 := .close 83 0xb043b392b482b0828042b2a8ba9884a6a9b5a6b5ba84b684a264b293a653ba429842b6428642a9329532943298b1b4919271532181203210a9b8b4a8b2a884a6b3a5a364a2645263a653914398428642ba32b281b3215321b4909470214021308120a284a364526321439043b08280429432b07163403240639784a6964286426042b4819470327073408140714084208120b29884a680649043947264728642704260422140
private theorem box29527_12_gram12_checked : box29527_12_gram12.checkToFrom row29527Orientation.signs (fun _ => false) box29527_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box29527_12_gram12_run (by decide +kernel)

private def box29527_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_12_gram11_right.bind (run row29527Orientation.signs 3 0x214021303240))).map Grid.toRows)
private def box29527_12_gram13_run0 : Option (Grid 12) := box29527_12_gram13_run0Rows.map Grid.ofRows
private theorem box29527_12_gram13_run0_eq : (box29527_12_gram11_right.bind (run row29527Orientation.signs 3 0x214021303240)) = box29527_12_gram13_run0 := by decide +kernel

private theorem box29527_12_gram13_run : box29527_12_gram11_right.bind (run row29527Orientation.signs 3 0x214021303240) = box29527_12_gram13_run0 :=
  box29527_12_gram13_run0_eq

def box29527_12_gram13 : Tree 12 := .close 3 0x214021303240
private theorem box29527_12_gram13_checked : box29527_12_gram13.checkToFrom row29527Orientation.signs (fun _ => false) box29527_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box29527_12_gram13_run (by decide +kernel)

def box29527_12_gram11 : Tree 12 := .split 6 0x84a632747340647260727042 2 4 (-87164394117110) box29527_12_gram12 box29527_12_gram13
private theorem box29527_12_gram11_checked : box29527_12_gram11.checkToFrom row29527Orientation.signs (fun _ => false) box29527_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box29527_12_gram11_run box29527_12_gram11_left_eq box29527_12_gram11_right_eq box29527_12_gram12_checked box29527_12_gram13_checked

private def box29527_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_12_gram10_right.bind (run row29527Orientation.signs 13 0x4021429021909470216092402130942061979043947296426042))).map Grid.toRows)
private def box29527_12_gram14_run0 : Option (Grid 12) := box29527_12_gram14_run0Rows.map Grid.ofRows
private theorem box29527_12_gram14_run0_eq : (box29527_12_gram10_right.bind (run row29527Orientation.signs 13 0x4021429021909470216092402130942061979043947296426042)) = box29527_12_gram14_run0 := by decide +kernel

private theorem box29527_12_gram14_run : box29527_12_gram10_right.bind (run row29527Orientation.signs 13 0x4021429021909470216092402130942061979043947296426042) = box29527_12_gram14_run0 :=
  box29527_12_gram14_run0_eq

def box29527_12_gram14 : Tree 12 := .close 13 0x4021429021909470216092402130942061979043947296426042
private theorem box29527_12_gram14_checked : box29527_12_gram14.checkToFrom row29527Orientation.signs (fun _ => false) box29527_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box29527_12_gram14_run (by decide +kernel)

def box29527_12_gram10 : Tree 12 := .split 0 0x0 2 4 (-69360890603704) box29527_12_gram11 box29527_12_gram14
private theorem box29527_12_gram10_checked : box29527_12_gram10.checkToFrom row29527Orientation.signs (fun _ => false) box29527_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box29527_12_gram10_run box29527_12_gram10_left_eq box29527_12_gram10_right_eq box29527_12_gram11_checked box29527_12_gram14_checked

def box29527_12_gram0 : Tree 12 := .split 6 0x63a4a043b092907171407310 2 4 (-104967897630515) box29527_12_gram1 box29527_12_gram10
private theorem box29527_12_gram0_checked : box29527_12_gram0.checkToFrom row29527Orientation.signs (fun _ => false) box29527_12_start = true :=
  Tree.checkToFrom_split_eq box29527_12_gram0_run box29527_12_gram0_left_eq box29527_12_gram0_right_eq box29527_12_gram1_checked box29527_12_gram10_checked

def box29527_12 : CoherenceTree 12 := .box box29527_12_gram0

theorem box29527_12_checked : box29527_12.withAngles row29527Pattern row29527Orientation.signs row29527Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29527Pattern) (s := row29527Orientation.signs) (cuts := row29527Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box29527_12_gram0)
    box29527_12_start_eq box29527_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

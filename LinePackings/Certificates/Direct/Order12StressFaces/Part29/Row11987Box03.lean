module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11987 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11987_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11987Pattern row11987Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box11987_3_start : Option (Grid 12) := box11987_3_startRows.map Grid.ofRows
private theorem box11987_3_start_eq : (some (angleStart row11987Pattern row11987Cuts (204896190859312, 205265626766245))) = box11987_3_start := by decide +kernel

private def box11987_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_start.bind (run row11987Orientation.signs 5 0x53a8b8a5637240312130))).map Grid.toRows)
private def box11987_3_gram0_run0 : Option (Grid 12) := box11987_3_gram0_run0Rows.map Grid.ofRows
private theorem box11987_3_gram0_run0_eq : (box11987_3_start.bind (run row11987Orientation.signs 5 0x53a8b8a5637240312130)) = box11987_3_gram0_run0 := by decide +kernel

private theorem box11987_3_gram0_run : box11987_3_start.bind (run row11987Orientation.signs 5 0x53a8b8a5637240312130) = box11987_3_gram0_run0 :=
  box11987_3_gram0_run0_eq

private def box11987_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram0_run0 0 0 0 5 (111046945961443) false).map Grid.toRows)
private def box11987_3_gram0_left : Option (Grid 12) := box11987_3_gram0_leftRows.map Grid.ofRows
private theorem box11987_3_gram0_left_eq : splitChild? row11987Orientation.signs box11987_3_gram0_run0 0 0 0 5 (111046945961443) false = box11987_3_gram0_left := by decide +kernel

private def box11987_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram0_run0 0 0 0 5 (111046945961443) true).map Grid.toRows)
private def box11987_3_gram0_right : Option (Grid 12) := box11987_3_gram0_rightRows.map Grid.ofRows
private theorem box11987_3_gram0_right_eq : splitChild? row11987Orientation.signs box11987_3_gram0_run0 0 0 0 5 (111046945961443) true = box11987_3_gram0_right := by decide +kernel

private theorem box11987_3_gram1_run : box11987_3_gram0_left.bind (run row11987Orientation.signs 0 0x0) = box11987_3_gram0_left :=
  run_from_zero row11987Orientation.signs 0 box11987_3_gram0_left

private def box11987_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram0_left 0 0 0 7 (113378073571005) false).map Grid.toRows)
private def box11987_3_gram1_left : Option (Grid 12) := box11987_3_gram1_leftRows.map Grid.ofRows
private theorem box11987_3_gram1_left_eq : splitChild? row11987Orientation.signs box11987_3_gram0_left 0 0 0 7 (113378073571005) false = box11987_3_gram1_left := by decide +kernel

private def box11987_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram0_left 0 0 0 7 (113378073571005) true).map Grid.toRows)
private def box11987_3_gram1_right : Option (Grid 12) := box11987_3_gram1_rightRows.map Grid.ofRows
private theorem box11987_3_gram1_right_eq : splitChild? row11987Orientation.signs box11987_3_gram0_left 0 0 0 7 (113378073571005) true = box11987_3_gram1_right := by decide +kernel

private def box11987_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram1_left.bind (run row11987Orientation.signs 3 0x421040712170))).map Grid.toRows)
private def box11987_3_gram2_run0 : Option (Grid 12) := box11987_3_gram2_run0Rows.map Grid.ofRows
private theorem box11987_3_gram2_run0_eq : (box11987_3_gram1_left.bind (run row11987Orientation.signs 3 0x421040712170)) = box11987_3_gram2_run0 := by decide +kernel

private theorem box11987_3_gram2_run : box11987_3_gram1_left.bind (run row11987Orientation.signs 3 0x421040712170) = box11987_3_gram2_run0 :=
  box11987_3_gram2_run0_eq

private def box11987_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram2_run0 0 0 0 5 (63937605559042) false).map Grid.toRows)
private def box11987_3_gram2_left : Option (Grid 12) := box11987_3_gram2_leftRows.map Grid.ofRows
private theorem box11987_3_gram2_left_eq : splitChild? row11987Orientation.signs box11987_3_gram2_run0 0 0 0 5 (63937605559042) false = box11987_3_gram2_left := by decide +kernel

private def box11987_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram2_run0 0 0 0 5 (63937605559042) true).map Grid.toRows)
private def box11987_3_gram2_right : Option (Grid 12) := box11987_3_gram2_rightRows.map Grid.ofRows
private theorem box11987_3_gram2_right_eq : splitChild? row11987Orientation.signs box11987_3_gram2_run0 0 0 0 5 (63937605559042) true = box11987_3_gram2_right := by decide +kernel

private def box11987_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram2_left.bind (run row11987Orientation.signs 5 0x40755480847054708750))).map Grid.toRows)
private def box11987_3_gram3_run0 : Option (Grid 12) := box11987_3_gram3_run0Rows.map Grid.ofRows
private theorem box11987_3_gram3_run0_eq : (box11987_3_gram2_left.bind (run row11987Orientation.signs 5 0x40755480847054708750)) = box11987_3_gram3_run0 := by decide +kernel

private theorem box11987_3_gram3_run : box11987_3_gram2_left.bind (run row11987Orientation.signs 5 0x40755480847054708750) = box11987_3_gram3_run0 :=
  box11987_3_gram3_run0_eq

def box11987_3_gram3 : Tree 12 := .close 5 0x40755480847054708750
private theorem box11987_3_gram3_checked : box11987_3_gram3.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box11987_3_gram3_run (by decide +kernel)

private def box11987_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram2_right.bind (run row11987Orientation.signs 1 0x4250))).map Grid.toRows)
private def box11987_3_gram4_run0 : Option (Grid 12) := box11987_3_gram4_run0Rows.map Grid.ofRows
private theorem box11987_3_gram4_run0_eq : (box11987_3_gram2_right.bind (run row11987Orientation.signs 1 0x4250)) = box11987_3_gram4_run0 := by decide +kernel

private theorem box11987_3_gram4_run : box11987_3_gram2_right.bind (run row11987Orientation.signs 1 0x4250) = box11987_3_gram4_run0 :=
  box11987_3_gram4_run0_eq

private def box11987_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram4_run0 0 0 0 7 (67434296973385) false).map Grid.toRows)
private def box11987_3_gram4_left : Option (Grid 12) := box11987_3_gram4_leftRows.map Grid.ofRows
private theorem box11987_3_gram4_left_eq : splitChild? row11987Orientation.signs box11987_3_gram4_run0 0 0 0 7 (67434296973385) false = box11987_3_gram4_left := by decide +kernel

private def box11987_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram4_run0 0 0 0 7 (67434296973385) true).map Grid.toRows)
private def box11987_3_gram4_right : Option (Grid 12) := box11987_3_gram4_rightRows.map Grid.ofRows
private theorem box11987_3_gram4_right_eq : splitChild? row11987Orientation.signs box11987_3_gram4_run0 0 0 0 7 (67434296973385) true = box11987_3_gram4_right := by decide +kernel

private def box11987_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram4_left.bind (run row11987Orientation.signs 9 0x805484524052504242715480847054702170))).map Grid.toRows)
private def box11987_3_gram5_run0 : Option (Grid 12) := box11987_3_gram5_run0Rows.map Grid.ofRows
private theorem box11987_3_gram5_run0_eq : (box11987_3_gram4_left.bind (run row11987Orientation.signs 9 0x805484524052504242715480847054702170)) = box11987_3_gram5_run0 := by decide +kernel

private theorem box11987_3_gram5_run : box11987_3_gram4_left.bind (run row11987Orientation.signs 9 0x805484524052504242715480847054702170) = box11987_3_gram5_run0 :=
  box11987_3_gram5_run0_eq

def box11987_3_gram5 : Tree 12 := .close 9 0x805484524052504242715480847054702170
private theorem box11987_3_gram5_checked : box11987_3_gram5.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box11987_3_gram5_run (by decide +kernel)

private def box11987_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram4_right.bind (run row11987Orientation.signs 3 0xb07240718470))).map Grid.toRows)
private def box11987_3_gram6_run0 : Option (Grid 12) := box11987_3_gram6_run0Rows.map Grid.ofRows
private theorem box11987_3_gram6_run0_eq : (box11987_3_gram4_right.bind (run row11987Orientation.signs 3 0xb07240718470)) = box11987_3_gram6_run0 := by decide +kernel

private theorem box11987_3_gram6_run : box11987_3_gram4_right.bind (run row11987Orientation.signs 3 0xb07240718470) = box11987_3_gram6_run0 :=
  box11987_3_gram6_run0_eq

private def box11987_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram6_run0 0 0 0 5 (87492275760242) false).map Grid.toRows)
private def box11987_3_gram6_left : Option (Grid 12) := box11987_3_gram6_leftRows.map Grid.ofRows
private theorem box11987_3_gram6_left_eq : splitChild? row11987Orientation.signs box11987_3_gram6_run0 0 0 0 5 (87492275760242) false = box11987_3_gram6_left := by decide +kernel

private def box11987_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram6_run0 0 0 0 5 (87492275760242) true).map Grid.toRows)
private def box11987_3_gram6_right : Option (Grid 12) := box11987_3_gram6_rightRows.map Grid.ofRows
private theorem box11987_3_gram6_right_eq : splitChild? row11987Orientation.signs box11987_3_gram6_run0 0 0 0 5 (87492275760242) true = box11987_3_gram6_right := by decide +kernel

private def box11987_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram6_left.bind (run row11987Orientation.signs 10 0x54bab45054bab45054bab054b45054bab4505480))).map Grid.toRows)
private def box11987_3_gram7_run0 : Option (Grid 12) := box11987_3_gram7_run0Rows.map Grid.ofRows
private theorem box11987_3_gram7_run0_eq : (box11987_3_gram6_left.bind (run row11987Orientation.signs 10 0x54bab45054bab45054bab054b45054bab4505480)) = box11987_3_gram7_run0 := by decide +kernel

private theorem box11987_3_gram7_run : box11987_3_gram6_left.bind (run row11987Orientation.signs 10 0x54bab45054bab45054bab054b45054bab4505480) = box11987_3_gram7_run0 :=
  box11987_3_gram7_run0_eq

private def box11987_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram7_run0 0 0 0 7 (90406185272195) false).map Grid.toRows)
private def box11987_3_gram7_left : Option (Grid 12) := box11987_3_gram7_leftRows.map Grid.ofRows
private theorem box11987_3_gram7_left_eq : splitChild? row11987Orientation.signs box11987_3_gram7_run0 0 0 0 7 (90406185272195) false = box11987_3_gram7_left := by decide +kernel

private def box11987_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram7_run0 0 0 0 7 (90406185272195) true).map Grid.toRows)
private def box11987_3_gram7_right : Option (Grid 12) := box11987_3_gram7_rightRows.map Grid.ofRows
private theorem box11987_3_gram7_right_eq : splitChild? row11987Orientation.signs box11987_3_gram7_run0 0 0 0 7 (90406185272195) true = box11987_3_gram7_right := by decide +kernel

private def box11987_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram7_left.bind (run row11987Orientation.signs 1 0x7450))).map Grid.toRows)
private def box11987_3_gram8_run0 : Option (Grid 12) := box11987_3_gram8_run0Rows.map Grid.ofRows
private theorem box11987_3_gram8_run0_eq : (box11987_3_gram7_left.bind (run row11987Orientation.signs 1 0x7450)) = box11987_3_gram8_run0 := by decide +kernel

private theorem box11987_3_gram8_run : box11987_3_gram7_left.bind (run row11987Orientation.signs 1 0x7450) = box11987_3_gram8_run0 :=
  box11987_3_gram8_run0_eq

def box11987_3_gram8 : Tree 12 := .close 1 0x7450
private theorem box11987_3_gram8_checked : box11987_3_gram8.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box11987_3_gram8_run (by decide +kernel)

private def box11987_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram7_right.bind (run row11987Orientation.signs 32 0x32b6b37563949384643263b084a04370b25042503250534063b7a0b5b0a58475b375a07553745074b054705480738753403154704370745053406420431054bab4a75374403154a04370b4504250534074304310403143704310403143704310a0b7a074b05460724271407132707130))).map Grid.toRows)
private def box11987_3_gram9_run0 : Option (Grid 12) := box11987_3_gram9_run0Rows.map Grid.ofRows
private theorem box11987_3_gram9_run0_eq : (box11987_3_gram7_right.bind (run row11987Orientation.signs 32 0x32b6b37563949384643263b084a04370b25042503250534063b7a0b5b0a58475b375a07553745074b054705480738753403154704370745053406420431054bab4a75374403154a04370b4504250534074304310403143704310403143704310a0b7a074b05460724271407132707130)) = box11987_3_gram9_run0 := by decide +kernel

private def box11987_3_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram9_run0.bind (run row11987Orientation.signs 24 0x32b6b37563949384643263b084a04370b25042503250534063b7a0b5b0a58475b375a07553745074b054705480738753))).map Grid.toRows)
private def box11987_3_gram9_run32 : Option (Grid 12) := box11987_3_gram9_run32Rows.map Grid.ofRows
private theorem box11987_3_gram9_run32_eq : (box11987_3_gram9_run0.bind (run row11987Orientation.signs 24 0x32b6b37563949384643263b084a04370b25042503250534063b7a0b5b0a58475b375a07553745074b054705480738753)) = box11987_3_gram9_run32 := by decide +kernel

private theorem box11987_3_gram9_run : box11987_3_gram7_right.bind (run row11987Orientation.signs 56 0x32b6b37563949384643263b084a04370b25042503250534063b7a0b5b0a58475b375a07553745074b054705480738753403154704370745053406420431054bab4a75374403154a04370b4504250534074304310403143704310403143704310a0b7a074b05460724271407132707130) = box11987_3_gram9_run32 :=
  run_from_eq row11987Orientation.signs 32 24 0x32b6b37563949384643263b084a04370b25042503250534063b7a0b5b0a58475b375a07553745074b054705480738753403154704370745053406420431054bab4a75374403154a04370b4504250534074304310403143704310403143704310a0b7a074b05460724271407132707130 box11987_3_gram9_run0_eq (box11987_3_gram9_run32_eq)

def box11987_3_gram9 : Tree 12 := .close 56 0x32b6b37563949384643263b084a04370b25042503250534063b7a0b5b0a58475b375a07553745074b054705480738753403154704370745053406420431054bab4a75374403154a04370b4504250534074304310403143704310403143704310a0b7a074b05460724271407132707130
private theorem box11987_3_gram9_checked : box11987_3_gram9.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box11987_3_gram9_run (by decide +kernel)

def box11987_3_gram7 : Tree 12 := .split 10 0x54bab45054bab45054bab054b45054bab4505480 0 7 (90406185272195) box11987_3_gram8 box11987_3_gram9
private theorem box11987_3_gram7_checked : box11987_3_gram7.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box11987_3_gram7_run box11987_3_gram7_left_eq box11987_3_gram7_right_eq box11987_3_gram8_checked box11987_3_gram9_checked

private def box11987_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram6_right.bind (run row11987Orientation.signs 1 0xa085))).map Grid.toRows)
private def box11987_3_gram10_run0 : Option (Grid 12) := box11987_3_gram10_run0Rows.map Grid.ofRows
private theorem box11987_3_gram10_run0_eq : (box11987_3_gram6_right.bind (run row11987Orientation.signs 1 0xa085)) = box11987_3_gram10_run0 := by decide +kernel

private theorem box11987_3_gram10_run : box11987_3_gram6_right.bind (run row11987Orientation.signs 1 0xa085) = box11987_3_gram10_run0 :=
  box11987_3_gram10_run0_eq

private def box11987_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram10_run0 0 0 0 7 (90406185272195) false).map Grid.toRows)
private def box11987_3_gram10_left : Option (Grid 12) := box11987_3_gram10_leftRows.map Grid.ofRows
private theorem box11987_3_gram10_left_eq : splitChild? row11987Orientation.signs box11987_3_gram10_run0 0 0 0 7 (90406185272195) false = box11987_3_gram10_left := by decide +kernel

private def box11987_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram10_run0 0 0 0 7 (90406185272195) true).map Grid.toRows)
private def box11987_3_gram10_right : Option (Grid 12) := box11987_3_gram10_rightRows.map Grid.ofRows
private theorem box11987_3_gram10_right_eq : splitChild? row11987Orientation.signs box11987_3_gram10_run0 0 0 0 7 (90406185272195) true = box11987_3_gram10_right := by decide +kernel

private def box11987_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram10_left.bind (run row11987Orientation.signs 32 0x706476b264b260b276426432427163b0b37032702170b450b250725072407130431042b6b276b475b0755074b054705476b2407154707450b25071306420b2a7b2765074b054705460724271407154a02170b450a25042507130a0b5b0a5b054705454a0a075a0744071b4707130))).map Grid.toRows)
private def box11987_3_gram11_run0 : Option (Grid 12) := box11987_3_gram11_run0Rows.map Grid.ofRows
private theorem box11987_3_gram11_run0_eq : (box11987_3_gram10_left.bind (run row11987Orientation.signs 32 0x706476b264b260b276426432427163b0b37032702170b450b250725072407130431042b6b276b475b0755074b054705476b2407154707450b25071306420b2a7b2765074b054705460724271407154a02170b450a25042507130a0b5b0a5b054705454a0a075a0744071b4707130)) = box11987_3_gram11_run0 := by decide +kernel

private def box11987_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram11_run0.bind (run row11987Orientation.signs 23 0x706476b264b260b276426432427163b0b37032702170b450b250725072407130431042b6b276b475b0755074b054))).map Grid.toRows)
private def box11987_3_gram11_run32 : Option (Grid 12) := box11987_3_gram11_run32Rows.map Grid.ofRows
private theorem box11987_3_gram11_run32_eq : (box11987_3_gram11_run0.bind (run row11987Orientation.signs 23 0x706476b264b260b276426432427163b0b37032702170b450b250725072407130431042b6b276b475b0755074b054)) = box11987_3_gram11_run32 := by decide +kernel

private theorem box11987_3_gram11_run : box11987_3_gram10_left.bind (run row11987Orientation.signs 55 0x706476b264b260b276426432427163b0b37032702170b450b250725072407130431042b6b276b475b0755074b054705476b2407154707450b25071306420b2a7b2765074b054705460724271407154a02170b450a25042507130a0b5b0a5b054705454a0a075a0744071b4707130) = box11987_3_gram11_run32 :=
  run_from_eq row11987Orientation.signs 32 23 0x706476b264b260b276426432427163b0b37032702170b450b250725072407130431042b6b276b475b0755074b054705476b2407154707450b25071306420b2a7b2765074b054705460724271407154a02170b450a25042507130a0b5b0a5b054705454a0a075a0744071b4707130 box11987_3_gram11_run0_eq (box11987_3_gram11_run32_eq)

def box11987_3_gram11 : Tree 12 := .close 55 0x706476b264b260b276426432427163b0b37032702170b450b250725072407130431042b6b276b475b0755074b054705476b2407154707450b25071306420b2a7b2765074b054705460724271407154a02170b450a25042507130a0b5b0a5b054705454a0a075a0744071b4707130
private theorem box11987_3_gram11_checked : box11987_3_gram11.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box11987_3_gram11_run (by decide +kernel)

private def box11987_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram10_right.bind (run row11987Orientation.signs 32 0x906221746074b0548073924376b242503240743021306420431054bab4a7b2a742b6b276938460748753a25376b2403184a0437084503240743064204310b4a7b2a742b6b2765374a074607480738753a25376b2403143704250324074306420431054ba53a8b4a7b2a742b6b276a8758753a25376b240314370425032407430431054bab4a7b2a742b65374a25340314370425032407430431054bab4a742b6b276b28540314370b850a2508250425074306420431054bab4a75374b054807387534031437042507430431054bab4a790a45374403154a0b470437074304310403143704310a074427140314370531043108273607240713270517087507130))).map Grid.toRows)
private def box11987_3_gram12_run0 : Option (Grid 12) := box11987_3_gram12_run0Rows.map Grid.ofRows
private theorem box11987_3_gram12_run0_eq : (box11987_3_gram10_right.bind (run row11987Orientation.signs 32 0x906221746074b0548073924376b242503240743021306420431054bab4a7b2a742b6b276938460748753a25376b2403184a0437084503240743064204310b4a7b2a742b6b2765374a074607480738753a25376b2403143704250324074306420431054ba53a8b4a7b2a742b6b276a8758753a25376b240314370425032407430431054bab4a7b2a742b65374a25340314370425032407430431054bab4a742b6b276b28540314370b850a2508250425074306420431054bab4a75374b054807387534031437042507430431054bab4a790a45374403154a0b470437074304310403143704310a074427140314370531043108273607240713270517087507130)) = box11987_3_gram12_run0 := by decide +kernel

private def box11987_3_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram12_run0.bind (run row11987Orientation.signs 32 0x906221746074b0548073924376b242503240743021306420431054bab4a7b2a742b6b276938460748753a25376b2403184a0437084503240743064204310b4a7b2a742b6b2765374a074607480738753a25376b2403143704250324074306420431054ba53a8b4a7b2a742b6b276a8758753a25376b240314370425032407430431054bab4a7b2a742b65374a25340314370425032407430431054bab4a742b6b276b28540314370b850a2508250425074306420431054bab4a75374b0548073))).map Grid.toRows)
private def box11987_3_gram12_run32 : Option (Grid 12) := box11987_3_gram12_run32Rows.map Grid.ofRows
private theorem box11987_3_gram12_run32_eq : (box11987_3_gram12_run0.bind (run row11987Orientation.signs 32 0x906221746074b0548073924376b242503240743021306420431054bab4a7b2a742b6b276938460748753a25376b2403184a0437084503240743064204310b4a7b2a742b6b2765374a074607480738753a25376b2403143704250324074306420431054ba53a8b4a7b2a742b6b276a8758753a25376b240314370425032407430431054bab4a7b2a742b65374a25340314370425032407430431054bab4a742b6b276b28540314370b850a2508250425074306420431054bab4a75374b0548073)) = box11987_3_gram12_run32 := by decide +kernel

private def box11987_3_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram12_run32.bind (run row11987Orientation.signs 32 0x906221746074b0548073924376b242503240743021306420431054bab4a7b2a742b6b276938460748753a25376b2403184a0437084503240743064204310b4a7b2a742b6b2765374a074607480738753a25376b2403143704250324074306420431054ba53a8b4a7b2a742b6b276a8758753a25376b240314370425032407430))).map Grid.toRows)
private def box11987_3_gram12_run64 : Option (Grid 12) := box11987_3_gram12_run64Rows.map Grid.ofRows
private theorem box11987_3_gram12_run64_eq : (box11987_3_gram12_run32.bind (run row11987Orientation.signs 32 0x906221746074b0548073924376b242503240743021306420431054bab4a7b2a742b6b276938460748753a25376b2403184a0437084503240743064204310b4a7b2a742b6b2765374a074607480738753a25376b2403143704250324074306420431054ba53a8b4a7b2a742b6b276a8758753a25376b240314370425032407430)) = box11987_3_gram12_run64 := by decide +kernel

private def box11987_3_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram12_run64.bind (run row11987Orientation.signs 32 0x906221746074b0548073924376b242503240743021306420431054bab4a7b2a742b6b276938460748753a25376b2403184a0437084503240743064204310b4a7))).map Grid.toRows)
private def box11987_3_gram12_run96 : Option (Grid 12) := box11987_3_gram12_run96Rows.map Grid.ofRows
private theorem box11987_3_gram12_run96_eq : (box11987_3_gram12_run64.bind (run row11987Orientation.signs 32 0x906221746074b0548073924376b242503240743021306420431054bab4a7b2a742b6b276938460748753a25376b2403184a0437084503240743064204310b4a7)) = box11987_3_gram12_run96 := by decide +kernel

private theorem box11987_3_gram12_run : box11987_3_gram10_right.bind (run row11987Orientation.signs 128 0x906221746074b0548073924376b242503240743021306420431054bab4a7b2a742b6b276938460748753a25376b2403184a0437084503240743064204310b4a7b2a742b6b2765374a074607480738753a25376b2403143704250324074306420431054ba53a8b4a7b2a742b6b276a8758753a25376b240314370425032407430431054bab4a7b2a742b65374a25340314370425032407430431054bab4a742b6b276b28540314370b850a2508250425074306420431054bab4a75374b054807387534031437042507430431054bab4a790a45374403154a0b470437074304310403143704310a074427140314370531043108273607240713270517087507130) = box11987_3_gram12_run96 :=
  run_from_eq row11987Orientation.signs 32 96 0x906221746074b0548073924376b242503240743021306420431054bab4a7b2a742b6b276938460748753a25376b2403184a0437084503240743064204310b4a7b2a742b6b2765374a074607480738753a25376b2403143704250324074306420431054ba53a8b4a7b2a742b6b276a8758753a25376b240314370425032407430431054bab4a7b2a742b65374a25340314370425032407430431054bab4a742b6b276b28540314370b850a2508250425074306420431054bab4a75374b054807387534031437042507430431054bab4a790a45374403154a0b470437074304310403143704310a074427140314370531043108273607240713270517087507130 box11987_3_gram12_run0_eq (run_from_eq row11987Orientation.signs 32 64 0x906221746074b0548073924376b242503240743021306420431054bab4a7b2a742b6b276938460748753a25376b2403184a0437084503240743064204310b4a7b2a742b6b2765374a074607480738753a25376b2403143704250324074306420431054ba53a8b4a7b2a742b6b276a8758753a25376b240314370425032407430431054bab4a7b2a742b65374a25340314370425032407430431054bab4a742b6b276b28540314370b850a2508250425074306420431054bab4a75374b0548073 box11987_3_gram12_run32_eq (run_from_eq row11987Orientation.signs 32 32 0x906221746074b0548073924376b242503240743021306420431054bab4a7b2a742b6b276938460748753a25376b2403184a0437084503240743064204310b4a7b2a742b6b2765374a074607480738753a25376b2403143704250324074306420431054ba53a8b4a7b2a742b6b276a8758753a25376b240314370425032407430 box11987_3_gram12_run64_eq (box11987_3_gram12_run96_eq)))

private def box11987_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram12_run96 0 0 0 5 (99269610860842) false).map Grid.toRows)
private def box11987_3_gram12_left : Option (Grid 12) := box11987_3_gram12_leftRows.map Grid.ofRows
private theorem box11987_3_gram12_left_eq : splitChild? row11987Orientation.signs box11987_3_gram12_run96 0 0 0 5 (99269610860842) false = box11987_3_gram12_left := by decide +kernel

private def box11987_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram12_run96 0 0 0 5 (99269610860842) true).map Grid.toRows)
private def box11987_3_gram12_right : Option (Grid 12) := box11987_3_gram12_rightRows.map Grid.ofRows
private theorem box11987_3_gram12_right_eq : splitChild? row11987Orientation.signs box11987_3_gram12_run96 0 0 0 5 (99269610860842) true = box11987_3_gram12_right := by decide +kernel

private def box11987_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram12_left.bind (run row11987Orientation.signs 20 0x80948073906284a08740924042b6a0b5b28560949084b0549243403184904370b850825042503210))).map Grid.toRows)
private def box11987_3_gram13_run0 : Option (Grid 12) := box11987_3_gram13_run0Rows.map Grid.ofRows
private theorem box11987_3_gram13_run0_eq : (box11987_3_gram12_left.bind (run row11987Orientation.signs 20 0x80948073906284a08740924042b6a0b5b28560949084b0549243403184904370b850825042503210)) = box11987_3_gram13_run0 := by decide +kernel

private theorem box11987_3_gram13_run : box11987_3_gram12_left.bind (run row11987Orientation.signs 20 0x80948073906284a08740924042b6a0b5b28560949084b0549243403184904370b850825042503210) = box11987_3_gram13_run0 :=
  box11987_3_gram13_run0_eq

def box11987_3_gram13 : Tree 12 := .close 20 0x80948073906284a08740924042b6a0b5b28560949084b0549243403184904370b850825042503210
private theorem box11987_3_gram13_checked : box11987_3_gram13.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box11987_3_gram13_run (by decide +kernel)

private def box11987_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram12_right.bind (run row11987Orientation.signs 9 0xb296b9a49274a9839783b962934242503210))).map Grid.toRows)
private def box11987_3_gram14_run0 : Option (Grid 12) := box11987_3_gram14_run0Rows.map Grid.ofRows
private theorem box11987_3_gram14_run0_eq : (box11987_3_gram12_right.bind (run row11987Orientation.signs 9 0xb296b9a49274a9839783b962934242503210)) = box11987_3_gram14_run0 := by decide +kernel

private theorem box11987_3_gram14_run : box11987_3_gram12_right.bind (run row11987Orientation.signs 9 0xb296b9a49274a9839783b962934242503210) = box11987_3_gram14_run0 :=
  box11987_3_gram14_run0_eq

def box11987_3_gram14 : Tree 12 := .close 9 0xb296b9a49274a9839783b962934242503210
private theorem box11987_3_gram14_checked : box11987_3_gram14.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box11987_3_gram14_run (by decide +kernel)

def box11987_3_gram12 : Tree 12 := .split 128 0x906221746074b0548073924376b242503240743021306420431054bab4a7b2a742b6b276938460748753a25376b2403184a0437084503240743064204310b4a7b2a742b6b2765374a074607480738753a25376b2403143704250324074306420431054ba53a8b4a7b2a742b6b276a8758753a25376b240314370425032407430431054bab4a7b2a742b65374a25340314370425032407430431054bab4a742b6b276b28540314370b850a2508250425074306420431054bab4a75374b054807387534031437042507430431054bab4a790a45374403154a0b470437074304310403143704310a074427140314370531043108273607240713270517087507130 0 5 (99269610860842) box11987_3_gram13 box11987_3_gram14
private theorem box11987_3_gram12_checked : box11987_3_gram12.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box11987_3_gram12_run box11987_3_gram12_left_eq box11987_3_gram12_right_eq box11987_3_gram13_checked box11987_3_gram14_checked

def box11987_3_gram10 : Tree 12 := .split 1 0xa085 0 7 (90406185272195) box11987_3_gram11 box11987_3_gram12
private theorem box11987_3_gram10_checked : box11987_3_gram10.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box11987_3_gram10_run box11987_3_gram10_left_eq box11987_3_gram10_right_eq box11987_3_gram11_checked box11987_3_gram12_checked

def box11987_3_gram6 : Tree 12 := .split 3 0xb07240718470 0 5 (87492275760242) box11987_3_gram7 box11987_3_gram10
private theorem box11987_3_gram6_checked : box11987_3_gram6.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box11987_3_gram6_run box11987_3_gram6_left_eq box11987_3_gram6_right_eq box11987_3_gram7_checked box11987_3_gram10_checked

def box11987_3_gram4 : Tree 12 := .split 1 0x4250 0 7 (67434296973385) box11987_3_gram5 box11987_3_gram6
private theorem box11987_3_gram4_checked : box11987_3_gram4.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box11987_3_gram4_run box11987_3_gram4_left_eq box11987_3_gram4_right_eq box11987_3_gram5_checked box11987_3_gram6_checked

def box11987_3_gram2 : Tree 12 := .split 3 0x421040712170 0 5 (63937605559042) box11987_3_gram3 box11987_3_gram4
private theorem box11987_3_gram2_checked : box11987_3_gram2.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box11987_3_gram2_run box11987_3_gram2_left_eq box11987_3_gram2_right_eq box11987_3_gram3_checked box11987_3_gram4_checked

private theorem box11987_3_gram15_run : box11987_3_gram1_right.bind (run row11987Orientation.signs 0 0x0) = box11987_3_gram1_right :=
  run_from_zero row11987Orientation.signs 0 box11987_3_gram1_right

private def box11987_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram1_right 0 0 0 5 (63937605559042) false).map Grid.toRows)
private def box11987_3_gram15_left : Option (Grid 12) := box11987_3_gram15_leftRows.map Grid.ofRows
private theorem box11987_3_gram15_left_eq : splitChild? row11987Orientation.signs box11987_3_gram1_right 0 0 0 5 (63937605559042) false = box11987_3_gram15_left := by decide +kernel

private def box11987_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram1_right 0 0 0 5 (63937605559042) true).map Grid.toRows)
private def box11987_3_gram15_right : Option (Grid 12) := box11987_3_gram15_rightRows.map Grid.ofRows
private theorem box11987_3_gram15_right_eq : splitChild? row11987Orientation.signs box11987_3_gram1_right 0 0 0 5 (63937605559042) true = box11987_3_gram15_right := by decide +kernel

private theorem box11987_3_gram16_run : box11987_3_gram15_left.bind (run row11987Orientation.signs 0 0x0) = box11987_3_gram15_left :=
  run_from_zero row11987Orientation.signs 0 box11987_3_gram15_left

private def box11987_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram15_left 0 0 0 7 (142354145046580) false).map Grid.toRows)
private def box11987_3_gram16_left : Option (Grid 12) := box11987_3_gram16_leftRows.map Grid.ofRows
private theorem box11987_3_gram16_left_eq : splitChild? row11987Orientation.signs box11987_3_gram15_left 0 0 0 7 (142354145046580) false = box11987_3_gram16_left := by decide +kernel

private def box11987_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram15_left 0 0 0 7 (142354145046580) true).map Grid.toRows)
private def box11987_3_gram16_right : Option (Grid 12) := box11987_3_gram16_rightRows.map Grid.ofRows
private theorem box11987_3_gram16_right_eq : splitChild? row11987Orientation.signs box11987_3_gram15_left 0 0 0 7 (142354145046580) true = box11987_3_gram16_right := by decide +kernel

private def box11987_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram16_left.bind (run row11987Orientation.signs 20 0x7054407370435470431054bab4a7704340314370b450743043104031548084704370431040717130))).map Grid.toRows)
private def box11987_3_gram17_run0 : Option (Grid 12) := box11987_3_gram17_run0Rows.map Grid.ofRows
private theorem box11987_3_gram17_run0_eq : (box11987_3_gram16_left.bind (run row11987Orientation.signs 20 0x7054407370435470431054bab4a7704340314370b450743043104031548084704370431040717130)) = box11987_3_gram17_run0 := by decide +kernel

private theorem box11987_3_gram17_run : box11987_3_gram16_left.bind (run row11987Orientation.signs 20 0x7054407370435470431054bab4a7704340314370b450743043104031548084704370431040717130) = box11987_3_gram17_run0 :=
  box11987_3_gram17_run0_eq

def box11987_3_gram17 : Tree 12 := .close 20 0x7054407370435470431054bab4a7704340314370b450743043104031548084704370431040717130
private theorem box11987_3_gram17_checked : box11987_3_gram17.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box11987_3_gram17_run (by decide +kernel)

private def box11987_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram16_right.bind (run row11987Orientation.signs 1 0x7230))).map Grid.toRows)
private def box11987_3_gram18_run0 : Option (Grid 12) := box11987_3_gram18_run0Rows.map Grid.ofRows
private theorem box11987_3_gram18_run0_eq : (box11987_3_gram16_right.bind (run row11987Orientation.signs 1 0x7230)) = box11987_3_gram18_run0 := by decide +kernel

private theorem box11987_3_gram18_run : box11987_3_gram16_right.bind (run row11987Orientation.signs 1 0x7230) = box11987_3_gram18_run0 :=
  box11987_3_gram18_run0_eq

def box11987_3_gram18 : Tree 12 := .close 1 0x7230
private theorem box11987_3_gram18_checked : box11987_3_gram18.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box11987_3_gram18_run (by decide +kernel)

def box11987_3_gram16 : Tree 12 := .split 0 0x0 0 7 (142354145046580) box11987_3_gram17 box11987_3_gram18
private theorem box11987_3_gram16_checked : box11987_3_gram16.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram15_left = true :=
  Tree.checkToFrom_split_eq box11987_3_gram16_run box11987_3_gram16_left_eq box11987_3_gram16_right_eq box11987_3_gram17_checked box11987_3_gram18_checked

private theorem box11987_3_gram19_run : box11987_3_gram15_right.bind (run row11987Orientation.signs 0 0x0) = box11987_3_gram15_right :=
  run_from_zero row11987Orientation.signs 0 box11987_3_gram15_right

private def box11987_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram15_right 0 0 0 7 (142354145046580) false).map Grid.toRows)
private def box11987_3_gram19_left : Option (Grid 12) := box11987_3_gram19_leftRows.map Grid.ofRows
private theorem box11987_3_gram19_left_eq : splitChild? row11987Orientation.signs box11987_3_gram15_right 0 0 0 7 (142354145046580) false = box11987_3_gram19_left := by decide +kernel

private def box11987_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram15_right 0 0 0 7 (142354145046580) true).map Grid.toRows)
private def box11987_3_gram19_right : Option (Grid 12) := box11987_3_gram19_rightRows.map Grid.ofRows
private theorem box11987_3_gram19_right_eq : splitChild? row11987Orientation.signs box11987_3_gram15_right 0 0 0 7 (142354145046580) true = box11987_3_gram19_right := by decide +kernel

private def box11987_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram19_left.bind (run row11987Orientation.signs 11 0x74304310407343104073431040314370431040717130))).map Grid.toRows)
private def box11987_3_gram20_run0 : Option (Grid 12) := box11987_3_gram20_run0Rows.map Grid.ofRows
private theorem box11987_3_gram20_run0_eq : (box11987_3_gram19_left.bind (run row11987Orientation.signs 11 0x74304310407343104073431040314370431040717130)) = box11987_3_gram20_run0 := by decide +kernel

private theorem box11987_3_gram20_run : box11987_3_gram19_left.bind (run row11987Orientation.signs 11 0x74304310407343104073431040314370431040717130) = box11987_3_gram20_run0 :=
  box11987_3_gram20_run0_eq

def box11987_3_gram20 : Tree 12 := .close 11 0x74304310407343104073431040314370431040717130
private theorem box11987_3_gram20_checked : box11987_3_gram20.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box11987_3_gram20_run (by decide +kernel)

private def box11987_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram19_right.bind (run row11987Orientation.signs 1 0x7230))).map Grid.toRows)
private def box11987_3_gram21_run0 : Option (Grid 12) := box11987_3_gram21_run0Rows.map Grid.ofRows
private theorem box11987_3_gram21_run0_eq : (box11987_3_gram19_right.bind (run row11987Orientation.signs 1 0x7230)) = box11987_3_gram21_run0 := by decide +kernel

private theorem box11987_3_gram21_run : box11987_3_gram19_right.bind (run row11987Orientation.signs 1 0x7230) = box11987_3_gram21_run0 :=
  box11987_3_gram21_run0_eq

def box11987_3_gram21 : Tree 12 := .close 1 0x7230
private theorem box11987_3_gram21_checked : box11987_3_gram21.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box11987_3_gram21_run (by decide +kernel)

def box11987_3_gram19 : Tree 12 := .split 0 0x0 0 7 (142354145046580) box11987_3_gram20 box11987_3_gram21
private theorem box11987_3_gram19_checked : box11987_3_gram19.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram15_right = true :=
  Tree.checkToFrom_split_eq box11987_3_gram19_run box11987_3_gram19_left_eq box11987_3_gram19_right_eq box11987_3_gram20_checked box11987_3_gram21_checked

def box11987_3_gram15 : Tree 12 := .split 0 0x0 0 5 (63937605559042) box11987_3_gram16 box11987_3_gram19
private theorem box11987_3_gram15_checked : box11987_3_gram15.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box11987_3_gram15_run box11987_3_gram15_left_eq box11987_3_gram15_right_eq box11987_3_gram16_checked box11987_3_gram19_checked

def box11987_3_gram1 : Tree 12 := .split 0 0x0 0 7 (113378073571005) box11987_3_gram2 box11987_3_gram15
private theorem box11987_3_gram1_checked : box11987_3_gram1.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box11987_3_gram1_run box11987_3_gram1_left_eq box11987_3_gram1_right_eq box11987_3_gram2_checked box11987_3_gram15_checked

private def box11987_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram0_right.bind (run row11987Orientation.signs 6 0xb085a085b875b07560528750))).map Grid.toRows)
private def box11987_3_gram22_run0 : Option (Grid 12) := box11987_3_gram22_run0Rows.map Grid.ofRows
private theorem box11987_3_gram22_run0_eq : (box11987_3_gram0_right.bind (run row11987Orientation.signs 6 0xb085a085b875b07560528750)) = box11987_3_gram22_run0 := by decide +kernel

private theorem box11987_3_gram22_run : box11987_3_gram0_right.bind (run row11987Orientation.signs 6 0xb085a085b875b07560528750) = box11987_3_gram22_run0 :=
  box11987_3_gram22_run0_eq

private def box11987_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram22_run0 0 0 0 7 (76962993452464) false).map Grid.toRows)
private def box11987_3_gram22_left : Option (Grid 12) := box11987_3_gram22_leftRows.map Grid.ofRows
private theorem box11987_3_gram22_left_eq : splitChild? row11987Orientation.signs box11987_3_gram22_run0 0 0 0 7 (76962993452464) false = box11987_3_gram22_left := by decide +kernel

private def box11987_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram22_run0 0 0 0 7 (76962993452464) true).map Grid.toRows)
private def box11987_3_gram22_right : Option (Grid 12) := box11987_3_gram22_rightRows.map Grid.ofRows
private theorem box11987_3_gram22_right_eq : splitChild? row11987Orientation.signs box11987_3_gram22_run0 0 0 0 7 (76962993452464) true = box11987_3_gram22_right := by decide +kernel

private def box11987_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram22_left.bind (run row11987Orientation.signs 3 0x421040712170))).map Grid.toRows)
private def box11987_3_gram23_run0 : Option (Grid 12) := box11987_3_gram23_run0Rows.map Grid.ofRows
private theorem box11987_3_gram23_run0_eq : (box11987_3_gram22_left.bind (run row11987Orientation.signs 3 0x421040712170)) = box11987_3_gram23_run0 := by decide +kernel

private theorem box11987_3_gram23_run : box11987_3_gram22_left.bind (run row11987Orientation.signs 3 0x421040712170) = box11987_3_gram23_run0 :=
  box11987_3_gram23_run0_eq

private def box11987_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram23_run0 0 0 0 5 (158156286363844) false).map Grid.toRows)
private def box11987_3_gram23_left : Option (Grid 12) := box11987_3_gram23_leftRows.map Grid.ofRows
private theorem box11987_3_gram23_left_eq : splitChild? row11987Orientation.signs box11987_3_gram23_run0 0 0 0 5 (158156286363844) false = box11987_3_gram23_left := by decide +kernel

private def box11987_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram23_run0 0 0 0 5 (158156286363844) true).map Grid.toRows)
private def box11987_3_gram23_right : Option (Grid 12) := box11987_3_gram23_rightRows.map Grid.ofRows
private theorem box11987_3_gram23_right_eq : splitChild? row11987Orientation.signs box11987_3_gram23_run0 0 0 0 5 (158156286363844) true = box11987_3_gram23_right := by decide +kernel

private def box11987_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram23_left.bind (run row11987Orientation.signs 4 0xb375534054808470))).map Grid.toRows)
private def box11987_3_gram24_run0 : Option (Grid 12) := box11987_3_gram24_run0Rows.map Grid.ofRows
private theorem box11987_3_gram24_run0_eq : (box11987_3_gram23_left.bind (run row11987Orientation.signs 4 0xb375534054808470)) = box11987_3_gram24_run0 := by decide +kernel

private theorem box11987_3_gram24_run : box11987_3_gram23_left.bind (run row11987Orientation.signs 4 0xb375534054808470) = box11987_3_gram24_run0 :=
  box11987_3_gram24_run0_eq

private def box11987_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram24_run0 0 0 0 7 (49226756914114) false).map Grid.toRows)
private def box11987_3_gram24_left : Option (Grid 12) := box11987_3_gram24_leftRows.map Grid.ofRows
private theorem box11987_3_gram24_left_eq : splitChild? row11987Orientation.signs box11987_3_gram24_run0 0 0 0 7 (49226756914114) false = box11987_3_gram24_left := by decide +kernel

private def box11987_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram24_run0 0 0 0 7 (49226756914114) true).map Grid.toRows)
private def box11987_3_gram24_right : Option (Grid 12) := box11987_3_gram24_rightRows.map Grid.ofRows
private theorem box11987_3_gram24_right_eq : splitChild? row11987Orientation.signs box11987_3_gram24_run0 0 0 0 7 (49226756914114) true = box11987_3_gram24_right := by decide +kernel

private def box11987_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram24_left.bind (run row11987Orientation.signs 32 0x706476b260b26472b0727642b27142714071742176b02170642060b772b642b6b276b1a460b27642b271427176b0b4706470217042b6b276b1a46074b054a1837183b07381526052b2714071823176b0b470647081702170b375b1a45174607450748254b054a1837183b073875376b281526052b2714071b4708470647042708170217054ba53b7b276b375b1a451745074a1837183b07376b281526052b2714071b470b3708170217053b7b276b375b1a451745074b054a1837183b07376b28152b37054baa3b753b7b276b37551748254b0545480b4708470b370b27042705340514053a8a875b054b07340715480b4708470817021708730))).map Grid.toRows)
private def box11987_3_gram25_run0 : Option (Grid 12) := box11987_3_gram25_run0Rows.map Grid.ofRows
private theorem box11987_3_gram25_run0_eq : (box11987_3_gram24_left.bind (run row11987Orientation.signs 32 0x706476b260b26472b0727642b27142714071742176b02170642060b772b642b6b276b1a460b27642b271427176b0b4706470217042b6b276b1a46074b054a1837183b07381526052b2714071823176b0b470647081702170b375b1a45174607450748254b054a1837183b073875376b281526052b2714071b4708470647042708170217054ba53b7b276b375b1a451745074a1837183b07376b281526052b2714071b470b3708170217053b7b276b375b1a451745074b054a1837183b07376b28152b37054baa3b753b7b276b37551748254b0545480b4708470b370b27042705340514053a8a875b054b07340715480b4708470817021708730)) = box11987_3_gram25_run0 := by decide +kernel

private def box11987_3_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram25_run0.bind (run row11987Orientation.signs 32 0x706476b260b26472b0727642b27142714071742176b02170642060b772b642b6b276b1a460b27642b271427176b0b4706470217042b6b276b1a46074b054a1837183b07381526052b2714071823176b0b470647081702170b375b1a45174607450748254b054a1837183b073875376b281526052b2714071b4708470647042708170217054ba53b7b276b375b1a451745074a1837183b07376b281526052b2714071b470b3708170217053b7b276b375b1a451745074b054a183))).map Grid.toRows)
private def box11987_3_gram25_run32 : Option (Grid 12) := box11987_3_gram25_run32Rows.map Grid.ofRows
private theorem box11987_3_gram25_run32_eq : (box11987_3_gram25_run0.bind (run row11987Orientation.signs 32 0x706476b260b26472b0727642b27142714071742176b02170642060b772b642b6b276b1a460b27642b271427176b0b4706470217042b6b276b1a46074b054a1837183b07381526052b2714071823176b0b470647081702170b375b1a45174607450748254b054a1837183b073875376b281526052b2714071b4708470647042708170217054ba53b7b276b375b1a451745074a1837183b07376b281526052b2714071b470b3708170217053b7b276b375b1a451745074b054a183)) = box11987_3_gram25_run32 := by decide +kernel

private def box11987_3_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram25_run32.bind (run row11987Orientation.signs 32 0x706476b260b26472b0727642b27142714071742176b02170642060b772b642b6b276b1a460b27642b271427176b0b4706470217042b6b276b1a46074b054a1837183b07381526052b2714071823176b0b470647081702170b375b1a45174607450748254b054a1837183b073875376b281526052b2714071b470))).map Grid.toRows)
private def box11987_3_gram25_run64 : Option (Grid 12) := box11987_3_gram25_run64Rows.map Grid.ofRows
private theorem box11987_3_gram25_run64_eq : (box11987_3_gram25_run32.bind (run row11987Orientation.signs 32 0x706476b260b26472b0727642b27142714071742176b02170642060b772b642b6b276b1a460b27642b271427176b0b4706470217042b6b276b1a46074b054a1837183b07381526052b2714071823176b0b470647081702170b375b1a45174607450748254b054a1837183b073875376b281526052b2714071b470)) = box11987_3_gram25_run64 := by decide +kernel

private def box11987_3_gram25_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram25_run64.bind (run row11987Orientation.signs 29 0x706476b260b26472b0727642b27142714071742176b02170642060b772b642b6b276b1a460b27642b271427176b0b4706470217042b6b276b1a4))).map Grid.toRows)
private def box11987_3_gram25_run96 : Option (Grid 12) := box11987_3_gram25_run96Rows.map Grid.ofRows
private theorem box11987_3_gram25_run96_eq : (box11987_3_gram25_run64.bind (run row11987Orientation.signs 29 0x706476b260b26472b0727642b27142714071742176b02170642060b772b642b6b276b1a460b27642b271427176b0b4706470217042b6b276b1a4)) = box11987_3_gram25_run96 := by decide +kernel

private theorem box11987_3_gram25_run : box11987_3_gram24_left.bind (run row11987Orientation.signs 125 0x706476b260b26472b0727642b27142714071742176b02170642060b772b642b6b276b1a460b27642b271427176b0b4706470217042b6b276b1a46074b054a1837183b07381526052b2714071823176b0b470647081702170b375b1a45174607450748254b054a1837183b073875376b281526052b2714071b4708470647042708170217054ba53b7b276b375b1a451745074a1837183b07376b281526052b2714071b470b3708170217053b7b276b375b1a451745074b054a1837183b07376b28152b37054baa3b753b7b276b37551748254b0545480b4708470b370b27042705340514053a8a875b054b07340715480b4708470817021708730) = box11987_3_gram25_run96 :=
  run_from_eq row11987Orientation.signs 32 93 0x706476b260b26472b0727642b27142714071742176b02170642060b772b642b6b276b1a460b27642b271427176b0b4706470217042b6b276b1a46074b054a1837183b07381526052b2714071823176b0b470647081702170b375b1a45174607450748254b054a1837183b073875376b281526052b2714071b4708470647042708170217054ba53b7b276b375b1a451745074a1837183b07376b281526052b2714071b470b3708170217053b7b276b375b1a451745074b054a1837183b07376b28152b37054baa3b753b7b276b37551748254b0545480b4708470b370b27042705340514053a8a875b054b07340715480b4708470817021708730 box11987_3_gram25_run0_eq (run_from_eq row11987Orientation.signs 32 61 0x706476b260b26472b0727642b27142714071742176b02170642060b772b642b6b276b1a460b27642b271427176b0b4706470217042b6b276b1a46074b054a1837183b07381526052b2714071823176b0b470647081702170b375b1a45174607450748254b054a1837183b073875376b281526052b2714071b4708470647042708170217054ba53b7b276b375b1a451745074a1837183b07376b281526052b2714071b470b3708170217053b7b276b375b1a451745074b054a183 box11987_3_gram25_run32_eq (run_from_eq row11987Orientation.signs 32 29 0x706476b260b26472b0727642b27142714071742176b02170642060b772b642b6b276b1a460b27642b271427176b0b4706470217042b6b276b1a46074b054a1837183b07381526052b2714071823176b0b470647081702170b375b1a45174607450748254b054a1837183b073875376b281526052b2714071b470 box11987_3_gram25_run64_eq (box11987_3_gram25_run96_eq)))

def box11987_3_gram25 : Tree 12 := .close 125 0x706476b260b26472b0727642b27142714071742176b02170642060b772b642b6b276b1a460b27642b271427176b0b4706470217042b6b276b1a46074b054a1837183b07381526052b2714071823176b0b470647081702170b375b1a45174607450748254b054a1837183b073875376b281526052b2714071b4708470647042708170217054ba53b7b276b375b1a451745074a1837183b07376b281526052b2714071b470b3708170217053b7b276b375b1a451745074b054a1837183b07376b28152b37054baa3b753b7b276b37551748254b0545480b4708470b370b27042705340514053a8a875b054b07340715480b4708470817021708730
private theorem box11987_3_gram25_checked : box11987_3_gram25.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram24_left = true :=
  Tree.checkToFrom_close_eq box11987_3_gram25_run (by decide +kernel)

private def box11987_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram24_right.bind (run row11987Orientation.signs 16 0x647076b2b271b276b1a4b4704370a074b054a183607242714071817021707130))).map Grid.toRows)
private def box11987_3_gram26_run0 : Option (Grid 12) := box11987_3_gram26_run0Rows.map Grid.ofRows
private theorem box11987_3_gram26_run0_eq : (box11987_3_gram24_right.bind (run row11987Orientation.signs 16 0x647076b2b271b276b1a4b4704370a074b054a183607242714071817021707130)) = box11987_3_gram26_run0 := by decide +kernel

private theorem box11987_3_gram26_run : box11987_3_gram24_right.bind (run row11987Orientation.signs 16 0x647076b2b271b276b1a4b4704370a074b054a183607242714071817021707130) = box11987_3_gram26_run0 :=
  box11987_3_gram26_run0_eq

private def box11987_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram26_run0 0 0 0 5 (134601616162643) false).map Grid.toRows)
private def box11987_3_gram26_left : Option (Grid 12) := box11987_3_gram26_leftRows.map Grid.ofRows
private theorem box11987_3_gram26_left_eq : splitChild? row11987Orientation.signs box11987_3_gram26_run0 0 0 0 5 (134601616162643) false = box11987_3_gram26_left := by decide +kernel

private def box11987_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram26_run0 0 0 0 5 (134601616162643) true).map Grid.toRows)
private def box11987_3_gram26_right : Option (Grid 12) := box11987_3_gram26_rightRows.map Grid.ofRows
private theorem box11987_3_gram26_right_eq : splitChild? row11987Orientation.signs box11987_3_gram26_run0 0 0 0 5 (134601616162643) true = box11987_3_gram26_right := by decide +kernel

private def box11987_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram26_left.bind (run row11987Orientation.signs 17 0xb850b276b1a4b054a18376b2548084708170a3b7b2a7a875b3758753a25053405120))).map Grid.toRows)
private def box11987_3_gram27_run0 : Option (Grid 12) := box11987_3_gram27_run0Rows.map Grid.ofRows
private theorem box11987_3_gram27_run0_eq : (box11987_3_gram26_left.bind (run row11987Orientation.signs 17 0xb850b276b1a4b054a18376b2548084708170a3b7b2a7a875b3758753a25053405120)) = box11987_3_gram27_run0 := by decide +kernel

private theorem box11987_3_gram27_run : box11987_3_gram26_left.bind (run row11987Orientation.signs 17 0xb850b276b1a4b054a18376b2548084708170a3b7b2a7a875b3758753a25053405120) = box11987_3_gram27_run0 :=
  box11987_3_gram27_run0_eq

private def box11987_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram27_run0 0 0 0 7 (63094875183289) false).map Grid.toRows)
private def box11987_3_gram27_left : Option (Grid 12) := box11987_3_gram27_leftRows.map Grid.ofRows
private theorem box11987_3_gram27_left_eq : splitChild? row11987Orientation.signs box11987_3_gram27_run0 0 0 0 7 (63094875183289) false = box11987_3_gram27_left := by decide +kernel

private def box11987_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram27_run0 0 0 0 7 (63094875183289) true).map Grid.toRows)
private def box11987_3_gram27_right : Option (Grid 12) := box11987_3_gram27_rightRows.map Grid.ofRows
private theorem box11987_3_gram27_right_eq : splitChild? row11987Orientation.signs box11987_3_gram27_run0 0 0 0 7 (63094875183289) true = box11987_3_gram27_right := by decide +kernel

private def box11987_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram27_left.bind (run row11987Orientation.signs 30 0x742072b642b6b28582547642407174a084706470b850b450b0a742b6b285a075607450748254b05476b2b271427140715480b4708470647021707130))).map Grid.toRows)
private def box11987_3_gram28_run0 : Option (Grid 12) := box11987_3_gram28_run0Rows.map Grid.ofRows
private theorem box11987_3_gram28_run0_eq : (box11987_3_gram27_left.bind (run row11987Orientation.signs 30 0x742072b642b6b28582547642407174a084706470b850b450b0a742b6b285a075607450748254b05476b2b271427140715480b4708470647021707130)) = box11987_3_gram28_run0 := by decide +kernel

private theorem box11987_3_gram28_run : box11987_3_gram27_left.bind (run row11987Orientation.signs 30 0x742072b642b6b28582547642407174a084706470b850b450b0a742b6b285a075607450748254b05476b2b271427140715480b4708470647021707130) = box11987_3_gram28_run0 :=
  box11987_3_gram28_run0_eq

def box11987_3_gram28 : Tree 12 := .close 30 0x742072b642b6b28582547642407174a084706470b850b450b0a742b6b285a075607450748254b05476b2b271427140715480b4708470647021707130
private theorem box11987_3_gram28_checked : box11987_3_gram28.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram27_left = true :=
  Tree.checkToFrom_close_eq box11987_3_gram28_run (by decide +kernel)

private def box11987_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram27_right.bind (run row11987Orientation.signs 32 0x9174978391839342927142719780327021709740724090a872b642b687b581b5b28593849184908451748254807387537642b47084704370b850845053406420431042b6b28590a460748254b05476b2b271427140715480b47084706470817021707130))).map Grid.toRows)
private def box11987_3_gram29_run0 : Option (Grid 12) := box11987_3_gram29_run0Rows.map Grid.ofRows
private theorem box11987_3_gram29_run0_eq : (box11987_3_gram27_right.bind (run row11987Orientation.signs 32 0x9174978391839342927142719780327021709740724090a872b642b687b581b5b28593849184908451748254807387537642b47084704370b850845053406420431042b6b28590a460748254b05476b2b271427140715480b47084706470817021707130)) = box11987_3_gram29_run0 := by decide +kernel

private def box11987_3_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram29_run0.bind (run row11987Orientation.signs 18 0x9174978391839342927142719780327021709740724090a872b642b687b581b5b2859384))).map Grid.toRows)
private def box11987_3_gram29_run32 : Option (Grid 12) := box11987_3_gram29_run32Rows.map Grid.ofRows
private theorem box11987_3_gram29_run32_eq : (box11987_3_gram29_run0.bind (run row11987Orientation.signs 18 0x9174978391839342927142719780327021709740724090a872b642b687b581b5b2859384)) = box11987_3_gram29_run32 := by decide +kernel

private theorem box11987_3_gram29_run : box11987_3_gram27_right.bind (run row11987Orientation.signs 50 0x9174978391839342927142719780327021709740724090a872b642b687b581b5b28593849184908451748254807387537642b47084704370b850845053406420431042b6b28590a460748254b05476b2b271427140715480b47084706470817021707130) = box11987_3_gram29_run32 :=
  run_from_eq row11987Orientation.signs 32 18 0x9174978391839342927142719780327021709740724090a872b642b687b581b5b28593849184908451748254807387537642b47084704370b850845053406420431042b6b28590a460748254b05476b2b271427140715480b47084706470817021707130 box11987_3_gram29_run0_eq (box11987_3_gram29_run32_eq)

def box11987_3_gram29 : Tree 12 := .close 50 0x9174978391839342927142719780327021709740724090a872b642b687b581b5b28593849184908451748254807387537642b47084704370b850845053406420431042b6b28590a460748254b05476b2b271427140715480b47084706470817021707130
private theorem box11987_3_gram29_checked : box11987_3_gram29.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram27_right = true :=
  Tree.checkToFrom_close_eq box11987_3_gram29_run (by decide +kernel)

def box11987_3_gram27 : Tree 12 := .split 17 0xb850b276b1a4b054a18376b2548084708170a3b7b2a7a875b3758753a25053405120 0 7 (63094875183289) box11987_3_gram28 box11987_3_gram29
private theorem box11987_3_gram27_checked : box11987_3_gram27.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram26_left = true :=
  Tree.checkToFrom_split_eq box11987_3_gram27_run box11987_3_gram27_left_eq box11987_3_gram27_right_eq box11987_3_gram28_checked box11987_3_gram29_checked

private def box11987_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram26_right.bind (run row11987Orientation.signs 32 0xb0868694607460b264726432427176b063b043a0647032702170713063b742b670a5b385b285b085a085b875b3758254b0546052b48054808470b850875084505340))).map Grid.toRows)
private def box11987_3_gram30_run0 : Option (Grid 12) := box11987_3_gram30_run0Rows.map Grid.ofRows
private theorem box11987_3_gram30_run0_eq : (box11987_3_gram26_right.bind (run row11987Orientation.signs 32 0xb0868694607460b264726432427176b063b043a0647032702170713063b742b670a5b385b285b085a085b875b3758254b0546052b48054808470b850875084505340)) = box11987_3_gram30_run0 := by decide +kernel

private def box11987_3_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram30_run0.bind (run row11987Orientation.signs 1 0xb086))).map Grid.toRows)
private def box11987_3_gram30_run32 : Option (Grid 12) := box11987_3_gram30_run32Rows.map Grid.ofRows
private theorem box11987_3_gram30_run32_eq : (box11987_3_gram30_run0.bind (run row11987Orientation.signs 1 0xb086)) = box11987_3_gram30_run32 := by decide +kernel

private theorem box11987_3_gram30_run : box11987_3_gram26_right.bind (run row11987Orientation.signs 33 0xb0868694607460b264726432427176b063b043a0647032702170713063b742b670a5b385b285b085a085b875b3758254b0546052b48054808470b850875084505340) = box11987_3_gram30_run32 :=
  run_from_eq row11987Orientation.signs 32 1 0xb0868694607460b264726432427176b063b043a0647032702170713063b742b670a5b385b285b085a085b875b3758254b0546052b48054808470b850875084505340 box11987_3_gram30_run0_eq (box11987_3_gram30_run32_eq)

def box11987_3_gram30 : Tree 12 := .close 33 0xb0868694607460b264726432427176b063b043a0647032702170713063b742b670a5b385b285b085a085b875b3758254b0546052b48054808470b850875084505340
private theorem box11987_3_gram30_checked : box11987_3_gram30.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box11987_3_gram30_run (by decide +kernel)

def box11987_3_gram26 : Tree 12 := .split 16 0x647076b2b271b276b1a4b4704370a074b054a183607242714071817021707130 0 5 (134601616162643) box11987_3_gram27 box11987_3_gram30
private theorem box11987_3_gram26_checked : box11987_3_gram26.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram24_right = true :=
  Tree.checkToFrom_split_eq box11987_3_gram26_run box11987_3_gram26_left_eq box11987_3_gram26_right_eq box11987_3_gram27_checked box11987_3_gram30_checked

def box11987_3_gram24 : Tree 12 := .split 4 0xb375534054808470 0 7 (49226756914114) box11987_3_gram25 box11987_3_gram26
private theorem box11987_3_gram24_checked : box11987_3_gram24.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram23_left = true :=
  Tree.checkToFrom_split_eq box11987_3_gram24_run box11987_3_gram24_left_eq box11987_3_gram24_right_eq box11987_3_gram25_checked box11987_3_gram26_checked

private def box11987_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram23_right.bind (run row11987Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11987_3_gram31_run0 : Option (Grid 12) := box11987_3_gram31_run0Rows.map Grid.ofRows
private theorem box11987_3_gram31_run0_eq : (box11987_3_gram23_right.bind (run row11987Orientation.signs 1 0x5130)) = box11987_3_gram31_run0 := by decide +kernel

private theorem box11987_3_gram31_run : box11987_3_gram23_right.bind (run row11987Orientation.signs 1 0x5130) = box11987_3_gram31_run0 :=
  box11987_3_gram31_run0_eq

def box11987_3_gram31 : Tree 12 := .close 1 0x5130
private theorem box11987_3_gram31_checked : box11987_3_gram31.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram23_right = true :=
  Tree.checkToFrom_close_eq box11987_3_gram31_run (by decide +kernel)

def box11987_3_gram23 : Tree 12 := .split 3 0x421040712170 0 5 (158156286363844) box11987_3_gram24 box11987_3_gram31
private theorem box11987_3_gram23_checked : box11987_3_gram23.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram22_left = true :=
  Tree.checkToFrom_split_eq box11987_3_gram23_run box11987_3_gram23_left_eq box11987_3_gram23_right_eq box11987_3_gram24_checked box11987_3_gram31_checked

private def box11987_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram22_right.bind (run row11987Orientation.signs 15 0x82a0a250a0748073407142a0a250713050b8a0b770a5b875b07550728750))).map Grid.toRows)
private def box11987_3_gram32_run0 : Option (Grid 12) := box11987_3_gram32_run0Rows.map Grid.ofRows
private theorem box11987_3_gram32_run0_eq : (box11987_3_gram22_right.bind (run row11987Orientation.signs 15 0x82a0a250a0748073407142a0a250713050b8a0b770a5b875b07550728750)) = box11987_3_gram32_run0 := by decide +kernel

private theorem box11987_3_gram32_run : box11987_3_gram22_right.bind (run row11987Orientation.signs 15 0x82a0a250a0748073407142a0a250713050b8a0b770a5b875b07550728750) = box11987_3_gram32_run0 :=
  box11987_3_gram32_run0_eq

private def box11987_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram32_run0 0 0 0 5 (132749309954058) false).map Grid.toRows)
private def box11987_3_gram32_left : Option (Grid 12) := box11987_3_gram32_leftRows.map Grid.ofRows
private theorem box11987_3_gram32_left_eq : splitChild? row11987Orientation.signs box11987_3_gram32_run0 0 0 0 5 (132749309954058) false = box11987_3_gram32_left := by decide +kernel

private def box11987_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram32_run0 0 0 0 5 (132749309954058) true).map Grid.toRows)
private def box11987_3_gram32_right : Option (Grid 12) := box11987_3_gram32_rightRows.map Grid.ofRows
private theorem box11987_3_gram32_right_eq : splitChild? row11987Orientation.signs box11987_3_gram32_run0 0 0 0 5 (132749309954058) true = box11987_3_gram32_right := by decide +kernel

private def box11987_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram32_left.bind (run row11987Orientation.signs 13 0x607476b2b27676b2b276b2858250431080734071713070a5b075))).map Grid.toRows)
private def box11987_3_gram33_run0 : Option (Grid 12) := box11987_3_gram33_run0Rows.map Grid.ofRows
private theorem box11987_3_gram33_run0_eq : (box11987_3_gram32_left.bind (run row11987Orientation.signs 13 0x607476b2b27676b2b276b2858250431080734071713070a5b075)) = box11987_3_gram33_run0 := by decide +kernel

private theorem box11987_3_gram33_run : box11987_3_gram32_left.bind (run row11987Orientation.signs 13 0x607476b2b27676b2b276b2858250431080734071713070a5b075) = box11987_3_gram33_run0 :=
  box11987_3_gram33_run0_eq

private def box11987_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram33_run0 0 0 0 7 (93440551658555) false).map Grid.toRows)
private def box11987_3_gram33_left : Option (Grid 12) := box11987_3_gram33_leftRows.map Grid.ofRows
private theorem box11987_3_gram33_left_eq : splitChild? row11987Orientation.signs box11987_3_gram33_run0 0 0 0 7 (93440551658555) false = box11987_3_gram33_left := by decide +kernel

private def box11987_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_3_gram33_run0 0 0 0 7 (93440551658555) true).map Grid.toRows)
private def box11987_3_gram33_right : Option (Grid 12) := box11987_3_gram33_rightRows.map Grid.ofRows
private theorem box11987_3_gram33_right_eq : splitChild? row11987Orientation.signs box11987_3_gram33_run0 0 0 0 7 (93440551658555) true = box11987_3_gram33_right := by decide +kernel

private def box11987_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram33_left.bind (run row11987Orientation.signs 29 0xb085b8658694b06260426520642060b8649842b686946074407186b074a0b47084708450642042b6a0746074807342714071b470647021707130))).map Grid.toRows)
private def box11987_3_gram34_run0 : Option (Grid 12) := box11987_3_gram34_run0Rows.map Grid.ofRows
private theorem box11987_3_gram34_run0_eq : (box11987_3_gram33_left.bind (run row11987Orientation.signs 29 0xb085b8658694b06260426520642060b8649842b686946074407186b074a0b47084708450642042b6a0746074807342714071b470647021707130)) = box11987_3_gram34_run0 := by decide +kernel

private theorem box11987_3_gram34_run : box11987_3_gram33_left.bind (run row11987Orientation.signs 29 0xb085b8658694b06260426520642060b8649842b686946074407186b074a0b47084708450642042b6a0746074807342714071b470647021707130) = box11987_3_gram34_run0 :=
  box11987_3_gram34_run0_eq

def box11987_3_gram34 : Tree 12 := .close 29 0xb085b8658694b06260426520642060b8649842b686946074407186b074a0b47084708450642042b6a0746074807342714071b470647021707130
private theorem box11987_3_gram34_checked : box11987_3_gram34.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram33_left = true :=
  Tree.checkToFrom_close_eq box11987_3_gram34_run (by decide +kernel)

private def box11987_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram33_right.bind (run row11987Orientation.signs 25 0xb3626342643263b042a032a0b3704370a25063b7a0b750b742b670b5b285b875b375a375b0754031b4706470537043708750))).map Grid.toRows)
private def box11987_3_gram35_run0 : Option (Grid 12) := box11987_3_gram35_run0Rows.map Grid.ofRows
private theorem box11987_3_gram35_run0_eq : (box11987_3_gram33_right.bind (run row11987Orientation.signs 25 0xb3626342643263b042a032a0b3704370a25063b7a0b750b742b670b5b285b875b375a375b0754031b4706470537043708750)) = box11987_3_gram35_run0 := by decide +kernel

private theorem box11987_3_gram35_run : box11987_3_gram33_right.bind (run row11987Orientation.signs 25 0xb3626342643263b042a032a0b3704370a25063b7a0b750b742b670b5b285b875b375a375b0754031b4706470537043708750) = box11987_3_gram35_run0 :=
  box11987_3_gram35_run0_eq

def box11987_3_gram35 : Tree 12 := .close 25 0xb3626342643263b042a032a0b3704370a25063b7a0b750b742b670b5b285b875b375a375b0754031b4706470537043708750
private theorem box11987_3_gram35_checked : box11987_3_gram35.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram33_right = true :=
  Tree.checkToFrom_close_eq box11987_3_gram35_run (by decide +kernel)

def box11987_3_gram33 : Tree 12 := .split 13 0x607476b2b27676b2b276b2858250431080734071713070a5b075 0 7 (93440551658555) box11987_3_gram34 box11987_3_gram35
private theorem box11987_3_gram33_checked : box11987_3_gram33.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram32_left = true :=
  Tree.checkToFrom_split_eq box11987_3_gram33_run box11987_3_gram33_left_eq box11987_3_gram33_right_eq box11987_3_gram34_checked box11987_3_gram35_checked

private def box11987_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_3_gram32_right.bind (run row11987Orientation.signs 1 0x7150))).map Grid.toRows)
private def box11987_3_gram36_run0 : Option (Grid 12) := box11987_3_gram36_run0Rows.map Grid.ofRows
private theorem box11987_3_gram36_run0_eq : (box11987_3_gram32_right.bind (run row11987Orientation.signs 1 0x7150)) = box11987_3_gram36_run0 := by decide +kernel

private theorem box11987_3_gram36_run : box11987_3_gram32_right.bind (run row11987Orientation.signs 1 0x7150) = box11987_3_gram36_run0 :=
  box11987_3_gram36_run0_eq

def box11987_3_gram36 : Tree 12 := .close 1 0x7150
private theorem box11987_3_gram36_checked : box11987_3_gram36.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram32_right = true :=
  Tree.checkToFrom_close_eq box11987_3_gram36_run (by decide +kernel)

def box11987_3_gram32 : Tree 12 := .split 15 0x82a0a250a0748073407142a0a250713050b8a0b770a5b875b07550728750 0 5 (132749309954058) box11987_3_gram33 box11987_3_gram36
private theorem box11987_3_gram32_checked : box11987_3_gram32.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram22_right = true :=
  Tree.checkToFrom_split_eq box11987_3_gram32_run box11987_3_gram32_left_eq box11987_3_gram32_right_eq box11987_3_gram33_checked box11987_3_gram36_checked

def box11987_3_gram22 : Tree 12 := .split 6 0xb085a085b875b07560528750 0 7 (76962993452464) box11987_3_gram23 box11987_3_gram32
private theorem box11987_3_gram22_checked : box11987_3_gram22.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box11987_3_gram22_run box11987_3_gram22_left_eq box11987_3_gram22_right_eq box11987_3_gram23_checked box11987_3_gram32_checked

def box11987_3_gram0 : Tree 12 := .split 5 0x53a8b8a5637240312130 0 5 (111046945961443) box11987_3_gram1 box11987_3_gram22
private theorem box11987_3_gram0_checked : box11987_3_gram0.checkToFrom row11987Orientation.signs (fun _ => false) box11987_3_start = true :=
  Tree.checkToFrom_split_eq box11987_3_gram0_run box11987_3_gram0_left_eq box11987_3_gram0_right_eq box11987_3_gram1_checked box11987_3_gram22_checked

def box11987_3 : CoherenceTree 12 := .box box11987_3_gram0

theorem box11987_3_checked : box11987_3.withAngles row11987Pattern row11987Orientation.signs row11987Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11987Pattern) (s := row11987Orientation.signs) (cuts := row11987Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box11987_3_gram0)
    box11987_3_start_eq box11987_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

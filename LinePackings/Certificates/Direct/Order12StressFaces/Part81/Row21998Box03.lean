module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21998 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21998_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21998Pattern row21998Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box21998_3_start : Option (Grid 12) := box21998_3_startRows.map Grid.ofRows
private theorem box21998_3_start_eq : (some (angleStart row21998Pattern row21998Cuts (204896190859312, 205265626766245))) = box21998_3_start := by decide +kernel

private def box21998_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_3_start.bind (run row21998Orientation.signs 19 0x2153b13221303210b2532153213032102153213032108496b093215332518531946021303210))).map Grid.toRows)
private def box21998_3_gram0_run0 : Option (Grid 12) := box21998_3_gram0_run0Rows.map Grid.ofRows
private theorem box21998_3_gram0_run0_eq : (box21998_3_start.bind (run row21998Orientation.signs 19 0x2153b13221303210b2532153213032102153213032108496b093215332518531946021303210)) = box21998_3_gram0_run0 := by decide +kernel

private theorem box21998_3_gram0_run : box21998_3_start.bind (run row21998Orientation.signs 19 0x2153b13221303210b2532153213032102153213032108496b093215332518531946021303210) = box21998_3_gram0_run0 :=
  box21998_3_gram0_run0_eq

private def box21998_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_3_gram0_run0 0 0 0 8 (114725043214011) false).map Grid.toRows)
private def box21998_3_gram0_left : Option (Grid 12) := box21998_3_gram0_leftRows.map Grid.ofRows
private theorem box21998_3_gram0_left_eq : splitChild? row21998Orientation.signs box21998_3_gram0_run0 0 0 0 8 (114725043214011) false = box21998_3_gram0_left := by decide +kernel

private def box21998_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_3_gram0_run0 0 0 0 8 (114725043214011) true).map Grid.toRows)
private def box21998_3_gram0_right : Option (Grid 12) := box21998_3_gram0_rightRows.map Grid.ofRows
private theorem box21998_3_gram0_right_eq : splitChild? row21998Orientation.signs box21998_3_gram0_run0 0 0 0 8 (114725043214011) true = box21998_3_gram0_right := by decide +kernel

private def box21998_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_3_gram0_left.bind (run row21998Orientation.signs 18 0xb051b150b198b0988193908391b2b832b13280323251b051923150219180218082303210))).map Grid.toRows)
private def box21998_3_gram1_run0 : Option (Grid 12) := box21998_3_gram1_run0Rows.map Grid.ofRows
private theorem box21998_3_gram1_run0_eq : (box21998_3_gram0_left.bind (run row21998Orientation.signs 18 0xb051b150b198b0988193908391b2b832b13280323251b051923150219180218082303210)) = box21998_3_gram1_run0 := by decide +kernel

private theorem box21998_3_gram1_run : box21998_3_gram0_left.bind (run row21998Orientation.signs 18 0xb051b150b198b0988193908391b2b832b13280323251b051923150219180218082303210) = box21998_3_gram1_run0 :=
  box21998_3_gram1_run0_eq

def box21998_3_gram1 : Tree 12 := .close 18 0xb051b150b198b0988193908391b2b832b13280323251b051923150219180218082303210
private theorem box21998_3_gram1_checked : box21998_3_gram1.checkToFrom row21998Orientation.signs (fun _ => false) box21998_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box21998_3_gram1_run (by decide +kernel)

private def box21998_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_3_gram0_right.bind (run row21998Orientation.signs 18 0xb051b132213071203210b253215332107032502121303210215321303210215321303210))).map Grid.toRows)
private def box21998_3_gram2_run0 : Option (Grid 12) := box21998_3_gram2_run0Rows.map Grid.ofRows
private theorem box21998_3_gram2_run0_eq : (box21998_3_gram0_right.bind (run row21998Orientation.signs 18 0xb051b132213071203210b253215332107032502121303210215321303210215321303210)) = box21998_3_gram2_run0 := by decide +kernel

private theorem box21998_3_gram2_run : box21998_3_gram0_right.bind (run row21998Orientation.signs 18 0xb051b132213071203210b253215332107032502121303210215321303210215321303210) = box21998_3_gram2_run0 :=
  box21998_3_gram2_run0_eq

private def box21998_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_3_gram2_run0 0 0 2 8 (107027917043901) false).map Grid.toRows)
private def box21998_3_gram2_left : Option (Grid 12) := box21998_3_gram2_leftRows.map Grid.ofRows
private theorem box21998_3_gram2_left_eq : splitChild? row21998Orientation.signs box21998_3_gram2_run0 0 0 2 8 (107027917043901) false = box21998_3_gram2_left := by decide +kernel

private def box21998_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_3_gram2_run0 0 0 2 8 (107027917043901) true).map Grid.toRows)
private def box21998_3_gram2_right : Option (Grid 12) := box21998_3_gram2_rightRows.map Grid.ofRows
private theorem box21998_3_gram2_right_eq : splitChild? row21998Orientation.signs box21998_3_gram2_run0 0 0 2 8 (107027917043901) true = box21998_3_gram2_right := by decide +kernel

private def box21998_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_3_gram2_left.bind (run row21998Orientation.signs 2 0x9283b832))).map Grid.toRows)
private def box21998_3_gram3_run0 : Option (Grid 12) := box21998_3_gram3_run0Rows.map Grid.ofRows
private theorem box21998_3_gram3_run0_eq : (box21998_3_gram2_left.bind (run row21998Orientation.signs 2 0x9283b832)) = box21998_3_gram3_run0 := by decide +kernel

private theorem box21998_3_gram3_run : box21998_3_gram2_left.bind (run row21998Orientation.signs 2 0x9283b832) = box21998_3_gram3_run0 :=
  box21998_3_gram3_run0_eq

private def box21998_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_3_gram3_run0 0 0 0 8 (159995334990128) false).map Grid.toRows)
private def box21998_3_gram3_left : Option (Grid 12) := box21998_3_gram3_leftRows.map Grid.ofRows
private theorem box21998_3_gram3_left_eq : splitChild? row21998Orientation.signs box21998_3_gram3_run0 0 0 0 8 (159995334990128) false = box21998_3_gram3_left := by decide +kernel

private def box21998_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_3_gram3_run0 0 0 0 8 (159995334990128) true).map Grid.toRows)
private def box21998_3_gram3_right : Option (Grid 12) := box21998_3_gram3_rightRows.map Grid.ofRows
private theorem box21998_3_gram3_right_eq : splitChild? row21998Orientation.signs box21998_3_gram3_run0 0 0 0 8 (159995334990128) true = box21998_3_gram3_right := by decide +kernel

private def box21998_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_3_gram3_left.bind (run row21998Orientation.signs 20 0x74bab490b051b198b890b051b198b753b89073987385b0518490946097208510b198b09390838130))).map Grid.toRows)
private def box21998_3_gram4_run0 : Option (Grid 12) := box21998_3_gram4_run0Rows.map Grid.ofRows
private theorem box21998_3_gram4_run0_eq : (box21998_3_gram3_left.bind (run row21998Orientation.signs 20 0x74bab490b051b198b890b051b198b753b89073987385b0518490946097208510b198b09390838130)) = box21998_3_gram4_run0 := by decide +kernel

private theorem box21998_3_gram4_run : box21998_3_gram3_left.bind (run row21998Orientation.signs 20 0x74bab490b051b198b890b051b198b753b89073987385b0518490946097208510b198b09390838130) = box21998_3_gram4_run0 :=
  box21998_3_gram4_run0_eq

private def box21998_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_3_gram4_run0 0 0 2 8 (61928091100271) false).map Grid.toRows)
private def box21998_3_gram4_left : Option (Grid 12) := box21998_3_gram4_leftRows.map Grid.ofRows
private theorem box21998_3_gram4_left_eq : splitChild? row21998Orientation.signs box21998_3_gram4_run0 0 0 2 8 (61928091100271) false = box21998_3_gram4_left := by decide +kernel

private def box21998_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_3_gram4_run0 0 0 2 8 (61928091100271) true).map Grid.toRows)
private def box21998_3_gram4_right : Option (Grid 12) := box21998_3_gram4_rightRows.map Grid.ofRows
private theorem box21998_3_gram4_right_eq : splitChild? row21998Orientation.signs box21998_3_gram4_run0 0 0 2 8 (61928091100271) true = box21998_3_gram4_right := by decide +kernel

private def box21998_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_3_gram4_left.bind (run row21998Orientation.signs 13 0x974074ba9783b75373827082b460946082b660b2b682b832b690))).map Grid.toRows)
private def box21998_3_gram5_run0 : Option (Grid 12) := box21998_3_gram5_run0Rows.map Grid.ofRows
private theorem box21998_3_gram5_run0_eq : (box21998_3_gram4_left.bind (run row21998Orientation.signs 13 0x974074ba9783b75373827082b460946082b660b2b682b832b690)) = box21998_3_gram5_run0 := by decide +kernel

private theorem box21998_3_gram5_run : box21998_3_gram4_left.bind (run row21998Orientation.signs 13 0x974074ba9783b75373827082b460946082b660b2b682b832b690) = box21998_3_gram5_run0 :=
  box21998_3_gram5_run0_eq

def box21998_3_gram5 : Tree 12 := .close 13 0x974074ba9783b75373827082b460946082b660b2b682b832b690
private theorem box21998_3_gram5_checked : box21998_3_gram5.checkToFrom row21998Orientation.signs (fun _ => false) box21998_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box21998_3_gram5_run (by decide +kernel)

private def box21998_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_3_gram4_right.bind (run row21998Orientation.signs 19 0x72107198709870848472423174909740321074ba428670949783b75391b27382718270822180))).map Grid.toRows)
private def box21998_3_gram6_run0 : Option (Grid 12) := box21998_3_gram6_run0Rows.map Grid.ofRows
private theorem box21998_3_gram6_run0_eq : (box21998_3_gram4_right.bind (run row21998Orientation.signs 19 0x72107198709870848472423174909740321074ba428670949783b75391b27382718270822180)) = box21998_3_gram6_run0 := by decide +kernel

private theorem box21998_3_gram6_run : box21998_3_gram4_right.bind (run row21998Orientation.signs 19 0x72107198709870848472423174909740321074ba428670949783b75391b27382718270822180) = box21998_3_gram6_run0 :=
  box21998_3_gram6_run0_eq

def box21998_3_gram6 : Tree 12 := .close 19 0x72107198709870848472423174909740321074ba428670949783b75391b27382718270822180
private theorem box21998_3_gram6_checked : box21998_3_gram6.checkToFrom row21998Orientation.signs (fun _ => false) box21998_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box21998_3_gram6_run (by decide +kernel)

def box21998_3_gram4 : Tree 12 := .split 20 0x74bab490b051b198b890b051b198b753b89073987385b0518490946097208510b198b09390838130 2 8 (61928091100271) box21998_3_gram5 box21998_3_gram6
private theorem box21998_3_gram4_checked : box21998_3_gram4.checkToFrom row21998Orientation.signs (fun _ => false) box21998_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box21998_3_gram4_run box21998_3_gram4_left_eq box21998_3_gram4_right_eq box21998_3_gram5_checked box21998_3_gram6_checked

private def box21998_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_3_gram3_right.bind (run row21998Orientation.signs 3 0x946090838230))).map Grid.toRows)
private def box21998_3_gram7_run0 : Option (Grid 12) := box21998_3_gram7_run0Rows.map Grid.ofRows
private theorem box21998_3_gram7_run0_eq : (box21998_3_gram3_right.bind (run row21998Orientation.signs 3 0x946090838230)) = box21998_3_gram7_run0 := by decide +kernel

private theorem box21998_3_gram7_run : box21998_3_gram3_right.bind (run row21998Orientation.signs 3 0x946090838230) = box21998_3_gram7_run0 :=
  box21998_3_gram7_run0_eq

private def box21998_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_3_gram7_run0 0 0 2 8 (66985008270435) false).map Grid.toRows)
private def box21998_3_gram7_left : Option (Grid 12) := box21998_3_gram7_leftRows.map Grid.ofRows
private theorem box21998_3_gram7_left_eq : splitChild? row21998Orientation.signs box21998_3_gram7_run0 0 0 2 8 (66985008270435) false = box21998_3_gram7_left := by decide +kernel

private def box21998_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_3_gram7_run0 0 0 2 8 (66985008270435) true).map Grid.toRows)
private def box21998_3_gram7_right : Option (Grid 12) := box21998_3_gram7_rightRows.map Grid.ofRows
private theorem box21998_3_gram7_right_eq : splitChild? row21998Orientation.signs box21998_3_gram7_run0 0 0 2 8 (66985008270435) true = box21998_3_gram7_right := by decide +kernel

private def box21998_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_3_gram7_left.bind (run row21998Orientation.signs 32 0x9741719074ba71947094b482b7329781947142b07190946074ba7398b4a784a7a8977194b253b48284917491409197817190946074ba84a7a8977194b73240919781b49074907190946074bab3987398b482b832b732849140919781b051719094607398b198b2534091978171909130b3989783918094608460813073984296b09397839283908373827082b8328032))).map Grid.toRows)
private def box21998_3_gram8_run0 : Option (Grid 12) := box21998_3_gram8_run0Rows.map Grid.ofRows
private theorem box21998_3_gram8_run0_eq : (box21998_3_gram7_left.bind (run row21998Orientation.signs 32 0x9741719074ba71947094b482b7329781947142b07190946074ba7398b4a784a7a8977194b253b48284917491409197817190946074ba84a7a8977194b73240919781b49074907190946074bab3987398b482b832b732849140919781b051719094607398b198b2534091978171909130b3989783918094608460813073984296b09397839283908373827082b8328032)) = box21998_3_gram8_run0 := by decide +kernel

private def box21998_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_3_gram8_run0.bind (run row21998Orientation.signs 32 0x9741719074ba71947094b482b7329781947142b07190946074ba7398b4a784a7a8977194b253b48284917491409197817190946074ba84a7a8977194b73240919781b49074907190946074bab3987398))).map Grid.toRows)
private def box21998_3_gram8_run32 : Option (Grid 12) := box21998_3_gram8_run32Rows.map Grid.ofRows
private theorem box21998_3_gram8_run32_eq : (box21998_3_gram8_run0.bind (run row21998Orientation.signs 32 0x9741719074ba71947094b482b7329781947142b07190946074ba7398b4a784a7a8977194b253b48284917491409197817190946074ba84a7a8977194b73240919781b49074907190946074bab3987398)) = box21998_3_gram8_run32 := by decide +kernel

private def box21998_3_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_3_gram8_run32.bind (run row21998Orientation.signs 8 0x9741719074ba71947094b482b7329781))).map Grid.toRows)
private def box21998_3_gram8_run64 : Option (Grid 12) := box21998_3_gram8_run64Rows.map Grid.ofRows
private theorem box21998_3_gram8_run64_eq : (box21998_3_gram8_run32.bind (run row21998Orientation.signs 8 0x9741719074ba71947094b482b7329781)) = box21998_3_gram8_run64 := by decide +kernel

private theorem box21998_3_gram8_run : box21998_3_gram7_left.bind (run row21998Orientation.signs 72 0x9741719074ba71947094b482b7329781947142b07190946074ba7398b4a784a7a8977194b253b48284917491409197817190946074ba84a7a8977194b73240919781b49074907190946074bab3987398b482b832b732849140919781b051719094607398b198b2534091978171909130b3989783918094608460813073984296b09397839283908373827082b8328032) = box21998_3_gram8_run64 :=
  run_from_eq row21998Orientation.signs 32 40 0x9741719074ba71947094b482b7329781947142b07190946074ba7398b4a784a7a8977194b253b48284917491409197817190946074ba84a7a8977194b73240919781b49074907190946074bab3987398b482b832b732849140919781b051719094607398b198b2534091978171909130b3989783918094608460813073984296b09397839283908373827082b8328032 box21998_3_gram8_run0_eq (run_from_eq row21998Orientation.signs 32 8 0x9741719074ba71947094b482b7329781947142b07190946074ba7398b4a784a7a8977194b253b48284917491409197817190946074ba84a7a8977194b73240919781b49074907190946074bab3987398 box21998_3_gram8_run32_eq (box21998_3_gram8_run64_eq))

def box21998_3_gram8 : Tree 12 := .close 72 0x9741719074ba71947094b482b7329781947142b07190946074ba7398b4a784a7a8977194b253b48284917491409197817190946074ba84a7a8977194b73240919781b49074907190946074bab3987398b482b832b732849140919781b051719094607398b198b2534091978171909130b3989783918094608460813073984296b09397839283908373827082b8328032
private theorem box21998_3_gram8_checked : box21998_3_gram8.checkToFrom row21998Orientation.signs (fun _ => false) box21998_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box21998_3_gram8_run (by decide +kernel)

private def box21998_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_3_gram7_right.bind (run row21998Orientation.signs 4 0xb732978371537382))).map Grid.toRows)
private def box21998_3_gram9_run0 : Option (Grid 12) := box21998_3_gram9_run0Rows.map Grid.ofRows
private theorem box21998_3_gram9_run0_eq : (box21998_3_gram7_right.bind (run row21998Orientation.signs 4 0xb732978371537382)) = box21998_3_gram9_run0 := by decide +kernel

private theorem box21998_3_gram9_run : box21998_3_gram7_right.bind (run row21998Orientation.signs 4 0xb732978371537382) = box21998_3_gram9_run0 :=
  box21998_3_gram9_run0_eq

private def box21998_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_3_gram9_run0 0 0 0 8 (182630480878186) false).map Grid.toRows)
private def box21998_3_gram9_left : Option (Grid 12) := box21998_3_gram9_leftRows.map Grid.ofRows
private theorem box21998_3_gram9_left_eq : splitChild? row21998Orientation.signs box21998_3_gram9_run0 0 0 0 8 (182630480878186) false = box21998_3_gram9_left := by decide +kernel

private def box21998_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_3_gram9_run0 0 0 0 8 (182630480878186) true).map Grid.toRows)
private def box21998_3_gram9_right : Option (Grid 12) := box21998_3_gram9_rightRows.map Grid.ofRows
private theorem box21998_3_gram9_right_eq : splitChild? row21998Orientation.signs box21998_3_gram9_run0 0 0 0 8 (182630480878186) true = box21998_3_gram9_right := by decide +kernel

private def box21998_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_3_gram9_left.bind (run row21998Orientation.signs 24 0x749097809460974074ba709440919781b4907190946074ba40919781b051b49094609130b198b0939083708291808130))).map Grid.toRows)
private def box21998_3_gram10_run0 : Option (Grid 12) := box21998_3_gram10_run0Rows.map Grid.ofRows
private theorem box21998_3_gram10_run0_eq : (box21998_3_gram9_left.bind (run row21998Orientation.signs 24 0x749097809460974074ba709440919781b4907190946074ba40919781b051b49094609130b198b0939083708291808130)) = box21998_3_gram10_run0 := by decide +kernel

private theorem box21998_3_gram10_run : box21998_3_gram9_left.bind (run row21998Orientation.signs 24 0x749097809460974074ba709440919781b4907190946074ba40919781b051b49094609130b198b0939083708291808130) = box21998_3_gram10_run0 :=
  box21998_3_gram10_run0_eq

def box21998_3_gram10 : Tree 12 := .close 24 0x749097809460974074ba709440919781b4907190946074ba40919781b051b49094609130b198b0939083708291808130
private theorem box21998_3_gram10_checked : box21998_3_gram10.checkToFrom row21998Orientation.signs (fun _ => false) box21998_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box21998_3_gram10_run (by decide +kernel)

private def box21998_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_3_gram9_right.bind (run row21998Orientation.signs 32 0x42b9b4a74287b7a49283b732749197814281847182717321b49071902130321074ba7398b4a784a7a8972187b7a47194b73284917491978171909460213032107398b4a721877194749170914091978174ba71949781b490946074ba719440919781b49074907190946074ba40919781b051b49071909460b19840919781b0519130b19891839083708291808130))).map Grid.toRows)
private def box21998_3_gram11_run0 : Option (Grid 12) := box21998_3_gram11_run0Rows.map Grid.ofRows
private theorem box21998_3_gram11_run0_eq : (box21998_3_gram9_right.bind (run row21998Orientation.signs 32 0x42b9b4a74287b7a49283b732749197814281847182717321b49071902130321074ba7398b4a784a7a8972187b7a47194b73284917491978171909460213032107398b4a721877194749170914091978174ba71949781b490946074ba719440919781b49074907190946074ba40919781b051b49071909460b19840919781b0519130b19891839083708291808130)) = box21998_3_gram11_run0 := by decide +kernel

private def box21998_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_3_gram11_run0.bind (run row21998Orientation.signs 32 0x42b9b4a74287b7a49283b732749197814281847182717321b49071902130321074ba7398b4a784a7a8972187b7a47194b73284917491978171909460213032107398b4a721877194749170914091))).map Grid.toRows)
private def box21998_3_gram11_run32 : Option (Grid 12) := box21998_3_gram11_run32Rows.map Grid.ofRows
private theorem box21998_3_gram11_run32_eq : (box21998_3_gram11_run0.bind (run row21998Orientation.signs 32 0x42b9b4a74287b7a49283b732749197814281847182717321b49071902130321074ba7398b4a784a7a8972187b7a47194b73284917491978171909460213032107398b4a721877194749170914091)) = box21998_3_gram11_run32 := by decide +kernel

private def box21998_3_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_3_gram11_run32.bind (run row21998Orientation.signs 7 0x42b9b4a74287b7a49283b7327491))).map Grid.toRows)
private def box21998_3_gram11_run64 : Option (Grid 12) := box21998_3_gram11_run64Rows.map Grid.ofRows
private theorem box21998_3_gram11_run64_eq : (box21998_3_gram11_run32.bind (run row21998Orientation.signs 7 0x42b9b4a74287b7a49283b7327491)) = box21998_3_gram11_run64 := by decide +kernel

private theorem box21998_3_gram11_run : box21998_3_gram9_right.bind (run row21998Orientation.signs 71 0x42b9b4a74287b7a49283b732749197814281847182717321b49071902130321074ba7398b4a784a7a8972187b7a47194b73284917491978171909460213032107398b4a721877194749170914091978174ba71949781b490946074ba719440919781b49074907190946074ba40919781b051b49071909460b19840919781b0519130b19891839083708291808130) = box21998_3_gram11_run64 :=
  run_from_eq row21998Orientation.signs 32 39 0x42b9b4a74287b7a49283b732749197814281847182717321b49071902130321074ba7398b4a784a7a8972187b7a47194b73284917491978171909460213032107398b4a721877194749170914091978174ba71949781b490946074ba719440919781b49074907190946074ba40919781b051b49071909460b19840919781b0519130b19891839083708291808130 box21998_3_gram11_run0_eq (run_from_eq row21998Orientation.signs 32 7 0x42b9b4a74287b7a49283b732749197814281847182717321b49071902130321074ba7398b4a784a7a8972187b7a47194b73284917491978171909460213032107398b4a721877194749170914091 box21998_3_gram11_run32_eq (box21998_3_gram11_run64_eq))

def box21998_3_gram11 : Tree 12 := .close 71 0x42b9b4a74287b7a49283b732749197814281847182717321b49071902130321074ba7398b4a784a7a8972187b7a47194b73284917491978171909460213032107398b4a721877194749170914091978174ba71949781b490946074ba719440919781b49074907190946074ba40919781b051b49071909460b19840919781b0519130b19891839083708291808130
private theorem box21998_3_gram11_checked : box21998_3_gram11.checkToFrom row21998Orientation.signs (fun _ => false) box21998_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box21998_3_gram11_run (by decide +kernel)

def box21998_3_gram9 : Tree 12 := .split 4 0xb732978371537382 0 8 (182630480878186) box21998_3_gram10 box21998_3_gram11
private theorem box21998_3_gram9_checked : box21998_3_gram9.checkToFrom row21998Orientation.signs (fun _ => false) box21998_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box21998_3_gram9_run box21998_3_gram9_left_eq box21998_3_gram9_right_eq box21998_3_gram10_checked box21998_3_gram11_checked

def box21998_3_gram7 : Tree 12 := .split 3 0x946090838230 2 8 (66985008270435) box21998_3_gram8 box21998_3_gram9
private theorem box21998_3_gram7_checked : box21998_3_gram7.checkToFrom row21998Orientation.signs (fun _ => false) box21998_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box21998_3_gram7_run box21998_3_gram7_left_eq box21998_3_gram7_right_eq box21998_3_gram8_checked box21998_3_gram9_checked

def box21998_3_gram3 : Tree 12 := .split 2 0x9283b832 0 8 (159995334990128) box21998_3_gram4 box21998_3_gram7
private theorem box21998_3_gram3_checked : box21998_3_gram3.checkToFrom row21998Orientation.signs (fun _ => false) box21998_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box21998_3_gram3_run box21998_3_gram3_left_eq box21998_3_gram3_right_eq box21998_3_gram4_checked box21998_3_gram7_checked

private def box21998_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_3_gram2_right.bind (run row21998Orientation.signs 1 0x91b2))).map Grid.toRows)
private def box21998_3_gram12_run0 : Option (Grid 12) := box21998_3_gram12_run0Rows.map Grid.ofRows
private theorem box21998_3_gram12_run0_eq : (box21998_3_gram2_right.bind (run row21998Orientation.signs 1 0x91b2)) = box21998_3_gram12_run0 := by decide +kernel

private theorem box21998_3_gram12_run : box21998_3_gram2_right.bind (run row21998Orientation.signs 1 0x91b2) = box21998_3_gram12_run0 :=
  box21998_3_gram12_run0_eq

private def box21998_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_3_gram12_run0 0 0 0 8 (159995334990128) false).map Grid.toRows)
private def box21998_3_gram12_left : Option (Grid 12) := box21998_3_gram12_leftRows.map Grid.ofRows
private theorem box21998_3_gram12_left_eq : splitChild? row21998Orientation.signs box21998_3_gram12_run0 0 0 0 8 (159995334990128) false = box21998_3_gram12_left := by decide +kernel

private def box21998_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_3_gram12_run0 0 0 0 8 (159995334990128) true).map Grid.toRows)
private def box21998_3_gram12_right : Option (Grid 12) := box21998_3_gram12_rightRows.map Grid.ofRows
private theorem box21998_3_gram12_right_eq : splitChild? row21998Orientation.signs box21998_3_gram12_run0 0 0 0 8 (159995334990128) true = box21998_3_gram12_right := by decide +kernel

private def box21998_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_3_gram12_left.bind (run row21998Orientation.signs 10 0x8531852121808120821021533251532121808230))).map Grid.toRows)
private def box21998_3_gram13_run0 : Option (Grid 12) := box21998_3_gram13_run0Rows.map Grid.ofRows
private theorem box21998_3_gram13_run0_eq : (box21998_3_gram12_left.bind (run row21998Orientation.signs 10 0x8531852121808120821021533251532121808230)) = box21998_3_gram13_run0 := by decide +kernel

private theorem box21998_3_gram13_run : box21998_3_gram12_left.bind (run row21998Orientation.signs 10 0x8531852121808120821021533251532121808230) = box21998_3_gram13_run0 :=
  box21998_3_gram13_run0_eq

def box21998_3_gram13 : Tree 12 := .close 10 0x8531852121808120821021533251532121808230
private theorem box21998_3_gram13_checked : box21998_3_gram13.checkToFrom row21998Orientation.signs (fun _ => false) box21998_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box21998_3_gram13_run (by decide +kernel)

private def box21998_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_3_gram12_right.bind (run row21998Orientation.signs 1 0x8130))).map Grid.toRows)
private def box21998_3_gram14_run0 : Option (Grid 12) := box21998_3_gram14_run0Rows.map Grid.ofRows
private theorem box21998_3_gram14_run0_eq : (box21998_3_gram12_right.bind (run row21998Orientation.signs 1 0x8130)) = box21998_3_gram14_run0 := by decide +kernel

private theorem box21998_3_gram14_run : box21998_3_gram12_right.bind (run row21998Orientation.signs 1 0x8130) = box21998_3_gram14_run0 :=
  box21998_3_gram14_run0_eq

private def box21998_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_3_gram14_run0 0 0 2 8 (152127742987531) false).map Grid.toRows)
private def box21998_3_gram14_left : Option (Grid 12) := box21998_3_gram14_leftRows.map Grid.ofRows
private theorem box21998_3_gram14_left_eq : splitChild? row21998Orientation.signs box21998_3_gram14_run0 0 0 2 8 (152127742987531) false = box21998_3_gram14_left := by decide +kernel

private def box21998_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_3_gram14_run0 0 0 2 8 (152127742987531) true).map Grid.toRows)
private def box21998_3_gram14_right : Option (Grid 12) := box21998_3_gram14_rightRows.map Grid.ofRows
private theorem box21998_3_gram14_right_eq : splitChild? row21998Orientation.signs box21998_3_gram14_run0 0 0 2 8 (152127742987531) true = box21998_3_gram14_right := by decide +kernel

private def box21998_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_3_gram14_left.bind (run row21998Orientation.signs 2 0x97837382))).map Grid.toRows)
private def box21998_3_gram15_run0 : Option (Grid 12) := box21998_3_gram15_run0Rows.map Grid.ofRows
private theorem box21998_3_gram15_run0_eq : (box21998_3_gram14_left.bind (run row21998Orientation.signs 2 0x97837382)) = box21998_3_gram15_run0 := by decide +kernel

private theorem box21998_3_gram15_run : box21998_3_gram14_left.bind (run row21998Orientation.signs 2 0x97837382) = box21998_3_gram15_run0 :=
  box21998_3_gram15_run0_eq

private def box21998_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_3_gram15_run0 0 0 0 8 (182630480878186) false).map Grid.toRows)
private def box21998_3_gram15_left : Option (Grid 12) := box21998_3_gram15_leftRows.map Grid.ofRows
private theorem box21998_3_gram15_left_eq : splitChild? row21998Orientation.signs box21998_3_gram15_run0 0 0 0 8 (182630480878186) false = box21998_3_gram15_left := by decide +kernel

private def box21998_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_3_gram15_run0 0 0 0 8 (182630480878186) true).map Grid.toRows)
private def box21998_3_gram15_right : Option (Grid 12) := box21998_3_gram15_rightRows.map Grid.ofRows
private theorem box21998_3_gram15_right_eq : splitChild? row21998Orientation.signs box21998_3_gram15_run0 0 0 0 8 (182630480878186) true = box21998_3_gram15_right := by decide +kernel

private def box21998_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_3_gram15_left.bind (run row21998Orientation.signs 17 0x974074bab73240919781b490946091303210b0939083715371827082918021808130))).map Grid.toRows)
private def box21998_3_gram16_run0 : Option (Grid 12) := box21998_3_gram16_run0Rows.map Grid.ofRows
private theorem box21998_3_gram16_run0_eq : (box21998_3_gram15_left.bind (run row21998Orientation.signs 17 0x974074bab73240919781b490946091303210b0939083715371827082918021808130)) = box21998_3_gram16_run0 := by decide +kernel

private theorem box21998_3_gram16_run : box21998_3_gram15_left.bind (run row21998Orientation.signs 17 0x974074bab73240919781b490946091303210b0939083715371827082918021808130) = box21998_3_gram16_run0 :=
  box21998_3_gram16_run0_eq

def box21998_3_gram16 : Tree 12 := .close 17 0x974074bab73240919781b490946091303210b0939083715371827082918021808130
private theorem box21998_3_gram16_checked : box21998_3_gram16.checkToFrom row21998Orientation.signs (fun _ => false) box21998_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box21998_3_gram16_run (by decide +kernel)

private def box21998_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_3_gram15_right.bind (run row21998Orientation.signs 32 0x409197819460b1982153b832409194603210b2537153215340912190946032102153409192812190946032104091928121909460409192819130908370828130))).map Grid.toRows)
private def box21998_3_gram17_run0 : Option (Grid 12) := box21998_3_gram17_run0Rows.map Grid.ofRows
private theorem box21998_3_gram17_run0_eq : (box21998_3_gram15_right.bind (run row21998Orientation.signs 32 0x409197819460b1982153b832409194603210b2537153215340912190946032102153409192812190946032104091928121909460409192819130908370828130)) = box21998_3_gram17_run0 := by decide +kernel

private theorem box21998_3_gram17_run : box21998_3_gram15_right.bind (run row21998Orientation.signs 32 0x409197819460b1982153b832409194603210b2537153215340912190946032102153409192812190946032104091928121909460409192819130908370828130) = box21998_3_gram17_run0 :=
  box21998_3_gram17_run0_eq

private def box21998_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_3_gram17_run0 0 0 2 8 (129577830015716) false).map Grid.toRows)
private def box21998_3_gram17_left : Option (Grid 12) := box21998_3_gram17_leftRows.map Grid.ofRows
private theorem box21998_3_gram17_left_eq : splitChild? row21998Orientation.signs box21998_3_gram17_run0 0 0 2 8 (129577830015716) false = box21998_3_gram17_left := by decide +kernel

private def box21998_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_3_gram17_run0 0 0 2 8 (129577830015716) true).map Grid.toRows)
private def box21998_3_gram17_right : Option (Grid 12) := box21998_3_gram17_rightRows.map Grid.ofRows
private theorem box21998_3_gram17_right_eq : splitChild? row21998Orientation.signs box21998_3_gram17_run0 0 0 2 8 (129577830015716) true = box21998_3_gram17_right := by decide +kernel

private def box21998_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_3_gram17_left.bind (run row21998Orientation.signs 14 0x91877194974074bab7329781b4907490b051b198738271827082b832))).map Grid.toRows)
private def box21998_3_gram18_run0 : Option (Grid 12) := box21998_3_gram18_run0Rows.map Grid.ofRows
private theorem box21998_3_gram18_run0_eq : (box21998_3_gram17_left.bind (run row21998Orientation.signs 14 0x91877194974074bab7329781b4907490b051b198738271827082b832)) = box21998_3_gram18_run0 := by decide +kernel

private theorem box21998_3_gram18_run : box21998_3_gram17_left.bind (run row21998Orientation.signs 14 0x91877194974074bab7329781b4907490b051b198738271827082b832) = box21998_3_gram18_run0 :=
  box21998_3_gram18_run0_eq

def box21998_3_gram18 : Tree 12 := .close 14 0x91877194974074bab7329781b4907490b051b198738271827082b832
private theorem box21998_3_gram18_checked : box21998_3_gram18.checkToFrom row21998Orientation.signs (fun _ => false) box21998_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box21998_3_gram18_run (by decide +kernel)

private def box21998_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_3_gram17_right.bind (run row21998Orientation.signs 32 0x42877485428584757532547142318521749043907190219074ba71537382b73275327091978154819281325185215321b4907190219094602185b2537153b09273827082853284914391409197819281b05171902180946092103210))).map Grid.toRows)
private def box21998_3_gram19_run0 : Option (Grid 12) := box21998_3_gram19_run0Rows.map Grid.ofRows
private theorem box21998_3_gram19_run0_eq : (box21998_3_gram17_right.bind (run row21998Orientation.signs 32 0x42877485428584757532547142318521749043907190219074ba71537382b73275327091978154819281325185215321b4907190219094602185b2537153b09273827082853284914391409197819281b05171902180946092103210)) = box21998_3_gram19_run0 := by decide +kernel

private def box21998_3_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_3_gram19_run0.bind (run row21998Orientation.signs 14 0x42877485428584757532547142318521749043907190219074ba7153))).map Grid.toRows)
private def box21998_3_gram19_run32 : Option (Grid 12) := box21998_3_gram19_run32Rows.map Grid.ofRows
private theorem box21998_3_gram19_run32_eq : (box21998_3_gram19_run0.bind (run row21998Orientation.signs 14 0x42877485428584757532547142318521749043907190219074ba7153)) = box21998_3_gram19_run32 := by decide +kernel

private theorem box21998_3_gram19_run : box21998_3_gram17_right.bind (run row21998Orientation.signs 46 0x42877485428584757532547142318521749043907190219074ba71537382b73275327091978154819281325185215321b4907190219094602185b2537153b09273827082853284914391409197819281b05171902180946092103210) = box21998_3_gram19_run32 :=
  run_from_eq row21998Orientation.signs 32 14 0x42877485428584757532547142318521749043907190219074ba71537382b73275327091978154819281325185215321b4907190219094602185b2537153b09273827082853284914391409197819281b05171902180946092103210 box21998_3_gram19_run0_eq (box21998_3_gram19_run32_eq)

def box21998_3_gram19 : Tree 12 := .close 46 0x42877485428584757532547142318521749043907190219074ba71537382b73275327091978154819281325185215321b4907190219094602185b2537153b09273827082853284914391409197819281b05171902180946092103210
private theorem box21998_3_gram19_checked : box21998_3_gram19.checkToFrom row21998Orientation.signs (fun _ => false) box21998_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box21998_3_gram19_run (by decide +kernel)

def box21998_3_gram17 : Tree 12 := .split 32 0x409197819460b1982153b832409194603210b2537153215340912190946032102153409192812190946032104091928121909460409192819130908370828130 2 8 (129577830015716) box21998_3_gram18 box21998_3_gram19
private theorem box21998_3_gram17_checked : box21998_3_gram17.checkToFrom row21998Orientation.signs (fun _ => false) box21998_3_gram15_right = true :=
  Tree.checkToFrom_split_eq box21998_3_gram17_run box21998_3_gram17_left_eq box21998_3_gram17_right_eq box21998_3_gram18_checked box21998_3_gram19_checked

def box21998_3_gram15 : Tree 12 := .split 2 0x97837382 0 8 (182630480878186) box21998_3_gram16 box21998_3_gram17
private theorem box21998_3_gram15_checked : box21998_3_gram15.checkToFrom row21998Orientation.signs (fun _ => false) box21998_3_gram14_left = true :=
  Tree.checkToFrom_split_eq box21998_3_gram15_run box21998_3_gram15_left_eq box21998_3_gram15_right_eq box21998_3_gram16_checked box21998_3_gram17_checked

private def box21998_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_3_gram14_right.bind (run row21998Orientation.signs 6 0x908292102185853291329281))).map Grid.toRows)
private def box21998_3_gram20_run0 : Option (Grid 12) := box21998_3_gram20_run0Rows.map Grid.ofRows
private theorem box21998_3_gram20_run0_eq : (box21998_3_gram14_right.bind (run row21998Orientation.signs 6 0x908292102185853291329281)) = box21998_3_gram20_run0 := by decide +kernel

private theorem box21998_3_gram20_run : box21998_3_gram14_right.bind (run row21998Orientation.signs 6 0x908292102185853291329281) = box21998_3_gram20_run0 :=
  box21998_3_gram20_run0_eq

def box21998_3_gram20 : Tree 12 := .close 6 0x908292102185853291329281
private theorem box21998_3_gram20_checked : box21998_3_gram20.checkToFrom row21998Orientation.signs (fun _ => false) box21998_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box21998_3_gram20_run (by decide +kernel)

def box21998_3_gram14 : Tree 12 := .split 1 0x8130 2 8 (152127742987531) box21998_3_gram15 box21998_3_gram20
private theorem box21998_3_gram14_checked : box21998_3_gram14.checkToFrom row21998Orientation.signs (fun _ => false) box21998_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box21998_3_gram14_run box21998_3_gram14_left_eq box21998_3_gram14_right_eq box21998_3_gram15_checked box21998_3_gram20_checked

def box21998_3_gram12 : Tree 12 := .split 1 0x91b2 0 8 (159995334990128) box21998_3_gram13 box21998_3_gram14
private theorem box21998_3_gram12_checked : box21998_3_gram12.checkToFrom row21998Orientation.signs (fun _ => false) box21998_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box21998_3_gram12_run box21998_3_gram12_left_eq box21998_3_gram12_right_eq box21998_3_gram13_checked box21998_3_gram14_checked

def box21998_3_gram2 : Tree 12 := .split 18 0xb051b132213071203210b253215332107032502121303210215321303210215321303210 2 8 (107027917043901) box21998_3_gram3 box21998_3_gram12
private theorem box21998_3_gram2_checked : box21998_3_gram2.checkToFrom row21998Orientation.signs (fun _ => false) box21998_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box21998_3_gram2_run box21998_3_gram2_left_eq box21998_3_gram2_right_eq box21998_3_gram3_checked box21998_3_gram12_checked

def box21998_3_gram0 : Tree 12 := .split 19 0x2153b13221303210b2532153213032102153213032108496b093215332518531946021303210 0 8 (114725043214011) box21998_3_gram1 box21998_3_gram2
private theorem box21998_3_gram0_checked : box21998_3_gram0.checkToFrom row21998Orientation.signs (fun _ => false) box21998_3_start = true :=
  Tree.checkToFrom_split_eq box21998_3_gram0_run box21998_3_gram0_left_eq box21998_3_gram0_right_eq box21998_3_gram1_checked box21998_3_gram2_checked

def box21998_3 : CoherenceTree 12 := .box box21998_3_gram0

theorem box21998_3_checked : box21998_3.withAngles row21998Pattern row21998Orientation.signs row21998Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21998Pattern) (s := row21998Orientation.signs) (cuts := row21998Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box21998_3_gram0)
    box21998_3_start_eq box21998_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

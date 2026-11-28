module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14881 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14881_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14881Pattern row14881Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box14881_2_start : Option (Grid 12) := box14881_2_startRows.map Grid.ofRows
private theorem box14881_2_start_eq : (some (angleStart row14881Pattern row14881Cuts (204526754952379, 204896190859312))) = box14881_2_start := by decide +kernel

private def box14881_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_start.bind (run row14881Orientation.signs 16 0xb285321082b5b2852130321082b5b28521303210b0975183b081408121303210))).map Grid.toRows)
private def box14881_2_gram0_run0 : Option (Grid 12) := box14881_2_gram0_run0Rows.map Grid.ofRows
private theorem box14881_2_gram0_run0_eq : (box14881_2_start.bind (run row14881Orientation.signs 16 0xb285321082b5b2852130321082b5b28521303210b0975183b081408121303210)) = box14881_2_gram0_run0 := by decide +kernel

private theorem box14881_2_gram0_run : box14881_2_start.bind (run row14881Orientation.signs 16 0xb285321082b5b2852130321082b5b28521303210b0975183b081408121303210) = box14881_2_gram0_run0 :=
  box14881_2_gram0_run0_eq

private def box14881_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_2_gram0_run0 0 0 1 11 (112115861655739) false).map Grid.toRows)
private def box14881_2_gram0_left : Option (Grid 12) := box14881_2_gram0_leftRows.map Grid.ofRows
private theorem box14881_2_gram0_left_eq : splitChild? row14881Orientation.signs box14881_2_gram0_run0 0 0 1 11 (112115861655739) false = box14881_2_gram0_left := by decide +kernel

private def box14881_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_2_gram0_run0 0 0 1 11 (112115861655739) true).map Grid.toRows)
private def box14881_2_gram0_right : Option (Grid 12) := box14881_2_gram0_rightRows.map Grid.ofRows
private theorem box14881_2_gram0_right_eq : splitChild? row14881Orientation.signs box14881_2_gram0_run0 0 0 1 11 (112115861655739) true = box14881_2_gram0_right := by decide +kernel

private theorem box14881_2_gram1_run : box14881_2_gram0_left.bind (run row14881Orientation.signs 0 0x0) = box14881_2_gram0_left :=
  run_from_zero row14881Orientation.signs 0 box14881_2_gram0_left

private def box14881_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_2_gram0_left 0 0 3 11 (-119580964996344) false).map Grid.toRows)
private def box14881_2_gram1_left : Option (Grid 12) := box14881_2_gram1_leftRows.map Grid.ofRows
private theorem box14881_2_gram1_left_eq : splitChild? row14881Orientation.signs box14881_2_gram0_left 0 0 3 11 (-119580964996344) false = box14881_2_gram1_left := by decide +kernel

private def box14881_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_2_gram0_left 0 0 3 11 (-119580964996344) true).map Grid.toRows)
private def box14881_2_gram1_right : Option (Grid 12) := box14881_2_gram1_rightRows.map Grid.ofRows
private theorem box14881_2_gram1_right_eq : splitChild? row14881Orientation.signs box14881_2_gram0_left 0 0 3 11 (-119580964996344) true = box14881_2_gram1_right := by decide +kernel

private def box14881_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram1_left.bind (run row14881Orientation.signs 32 0x503232503240432053b832b850b8b38782b5b28587b3b093807350b2b052408184b082b042b0b980b25050b8b097b38782b587b3b0939783807350b2b390b980b25070b950b8b09787b3b0939783807350b2b390b980b09787b3b09397838073b390b98070b9b09787b3b093b390b980b093))).map Grid.toRows)
private def box14881_2_gram2_run0 : Option (Grid 12) := box14881_2_gram2_run0Rows.map Grid.ofRows
private theorem box14881_2_gram2_run0_eq : (box14881_2_gram1_left.bind (run row14881Orientation.signs 32 0x503232503240432053b832b850b8b38782b5b28587b3b093807350b2b052408184b082b042b0b980b25050b8b097b38782b587b3b0939783807350b2b390b980b25070b950b8b09787b3b0939783807350b2b390b980b09787b3b09397838073b390b98070b9b09787b3b093b390b980b093)) = box14881_2_gram2_run0 := by decide +kernel

private def box14881_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram2_run0.bind (run row14881Orientation.signs 25 0x503232503240432053b832b850b8b38782b5b28587b3b093807350b2b052408184b082b042b0b980b25050b8b097b38782b5))).map Grid.toRows)
private def box14881_2_gram2_run32 : Option (Grid 12) := box14881_2_gram2_run32Rows.map Grid.ofRows
private theorem box14881_2_gram2_run32_eq : (box14881_2_gram2_run0.bind (run row14881Orientation.signs 25 0x503232503240432053b832b850b8b38782b5b28587b3b093807350b2b052408184b082b042b0b980b25050b8b097b38782b5)) = box14881_2_gram2_run32 := by decide +kernel

private theorem box14881_2_gram2_run : box14881_2_gram1_left.bind (run row14881Orientation.signs 57 0x503232503240432053b832b850b8b38782b5b28587b3b093807350b2b052408184b082b042b0b980b25050b8b097b38782b587b3b0939783807350b2b390b980b25070b950b8b09787b3b0939783807350b2b390b980b09787b3b09397838073b390b98070b9b09787b3b093b390b980b093) = box14881_2_gram2_run32 :=
  run_from_eq row14881Orientation.signs 32 25 0x503232503240432053b832b850b8b38782b5b28587b3b093807350b2b052408184b082b042b0b980b25050b8b097b38782b587b3b0939783807350b2b390b980b25070b950b8b09787b3b0939783807350b2b390b980b09787b3b09397838073b390b98070b9b09787b3b093b390b980b093 box14881_2_gram2_run0_eq (box14881_2_gram2_run32_eq)

def box14881_2_gram2 : Tree 12 := .close 57 0x503232503240432053b832b850b8b38782b5b28587b3b093807350b2b052408184b082b042b0b980b25050b8b097b38782b587b3b0939783807350b2b390b980b25070b950b8b09787b3b0939783807350b2b390b980b09787b3b09397838073b390b98070b9b09787b3b093b390b980b093
private theorem box14881_2_gram2_checked : box14881_2_gram2.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box14881_2_gram2_run (by decide +kernel)

private theorem box14881_2_gram3_run : box14881_2_gram1_right.bind (run row14881Orientation.signs 0 0x0) = box14881_2_gram1_right :=
  run_from_zero row14881Orientation.signs 0 box14881_2_gram1_right

private def box14881_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_2_gram1_right 0 0 3 11 (-83276255620213) false).map Grid.toRows)
private def box14881_2_gram3_left : Option (Grid 12) := box14881_2_gram3_leftRows.map Grid.ofRows
private theorem box14881_2_gram3_left_eq : splitChild? row14881Orientation.signs box14881_2_gram1_right 0 0 3 11 (-83276255620213) false = box14881_2_gram3_left := by decide +kernel

private def box14881_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_2_gram1_right 0 0 3 11 (-83276255620213) true).map Grid.toRows)
private def box14881_2_gram3_right : Option (Grid 12) := box14881_2_gram3_rightRows.map Grid.ofRows
private theorem box14881_2_gram3_right_eq : splitChild? row14881Orientation.signs box14881_2_gram1_right 0 0 3 11 (-83276255620213) true = box14881_2_gram3_right := by decide +kernel

private def box14881_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram3_left.bind (run row14881Orientation.signs 7 0xb05260528073507353b887b3b093))).map Grid.toRows)
private def box14881_2_gram4_run0 : Option (Grid 12) := box14881_2_gram4_run0Rows.map Grid.ofRows
private theorem box14881_2_gram4_run0_eq : (box14881_2_gram3_left.bind (run row14881Orientation.signs 7 0xb05260528073507353b887b3b093)) = box14881_2_gram4_run0 := by decide +kernel

private theorem box14881_2_gram4_run : box14881_2_gram3_left.bind (run row14881Orientation.signs 7 0xb05260528073507353b887b3b093) = box14881_2_gram4_run0 :=
  box14881_2_gram4_run0_eq

private def box14881_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_2_gram4_run0 0 0 1 11 (82287246059771) false).map Grid.toRows)
private def box14881_2_gram4_left : Option (Grid 12) := box14881_2_gram4_leftRows.map Grid.ofRows
private theorem box14881_2_gram4_left_eq : splitChild? row14881Orientation.signs box14881_2_gram4_run0 0 0 1 11 (82287246059771) false = box14881_2_gram4_left := by decide +kernel

private def box14881_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_2_gram4_run0 0 0 1 11 (82287246059771) true).map Grid.toRows)
private def box14881_2_gram4_right : Option (Grid 12) := box14881_2_gram4_rightRows.map Grid.ofRows
private theorem box14881_2_gram4_right_eq : splitChild? row14881Orientation.signs box14881_2_gram4_run0 0 0 1 11 (82287246059771) true = box14881_2_gram4_right := by decide +kernel

private def box14881_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram4_left.bind (run row14881Orientation.signs 7 0xb0858073705350b287b1b081b041))).map Grid.toRows)
private def box14881_2_gram5_run0 : Option (Grid 12) := box14881_2_gram5_run0Rows.map Grid.ofRows
private theorem box14881_2_gram5_run0_eq : (box14881_2_gram4_left.bind (run row14881Orientation.signs 7 0xb0858073705350b287b1b081b041)) = box14881_2_gram5_run0 := by decide +kernel

private theorem box14881_2_gram5_run : box14881_2_gram4_left.bind (run row14881Orientation.signs 7 0xb0858073705350b287b1b081b041) = box14881_2_gram5_run0 :=
  box14881_2_gram5_run0_eq

def box14881_2_gram5 : Tree 12 := .close 7 0xb0858073705350b287b1b081b041
private theorem box14881_2_gram5_checked : box14881_2_gram5.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box14881_2_gram5_run (by decide +kernel)

private def box14881_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram4_right.bind (run row14881Orientation.signs 4 0x615351b850b2b081))).map Grid.toRows)
private def box14881_2_gram6_run0 : Option (Grid 12) := box14881_2_gram6_run0Rows.map Grid.ofRows
private theorem box14881_2_gram6_run0_eq : (box14881_2_gram4_right.bind (run row14881Orientation.signs 4 0x615351b850b2b081)) = box14881_2_gram6_run0 := by decide +kernel

private theorem box14881_2_gram6_run : box14881_2_gram4_right.bind (run row14881Orientation.signs 4 0x615351b850b2b081) = box14881_2_gram6_run0 :=
  box14881_2_gram6_run0_eq

private def box14881_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_2_gram6_run0 0 0 3 11 (-101428610308279) false).map Grid.toRows)
private def box14881_2_gram6_left : Option (Grid 12) := box14881_2_gram6_leftRows.map Grid.ofRows
private theorem box14881_2_gram6_left_eq : splitChild? row14881Orientation.signs box14881_2_gram6_run0 0 0 3 11 (-101428610308279) false = box14881_2_gram6_left := by decide +kernel

private def box14881_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_2_gram6_run0 0 0 3 11 (-101428610308279) true).map Grid.toRows)
private def box14881_2_gram6_right : Option (Grid 12) := box14881_2_gram6_rightRows.map Grid.ofRows
private theorem box14881_2_gram6_right_eq : splitChild? row14881Orientation.signs box14881_2_gram6_run0 0 0 3 11 (-101428610308279) true = box14881_2_gram6_right := by decide +kernel

private def box14881_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram6_left.bind (run row14881Orientation.signs 32 0x63a5a395637595b3a543a592659296524381a23195b084b054b0a3b043b092b032b021b0b980b25050b8928596a4a194a09490b381939173b05350b2b0524081a04194b084b094806480b250b097a19495b39783b08390837083657381738073507350b24081867194b084b070b975b853b8a59886b787b395b3b093b983))).map Grid.toRows)
private def box14881_2_gram7_run0 : Option (Grid 12) := box14881_2_gram7_run0Rows.map Grid.ofRows
private theorem box14881_2_gram7_run0_eq : (box14881_2_gram6_left.bind (run row14881Orientation.signs 32 0x63a5a395637595b3a543a592659296524381a23195b084b054b0a3b043b092b032b021b0b980b25050b8928596a4a194a09490b381939173b05350b2b0524081a04194b084b094806480b250b097a19495b39783b08390837083657381738073507350b24081867194b084b070b975b853b8a59886b787b395b3b093b983)) = box14881_2_gram7_run0 := by decide +kernel

private def box14881_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram7_run0.bind (run row14881Orientation.signs 31 0x63a5a395637595b3a543a592659296524381a23195b084b054b0a3b043b092b032b021b0b980b25050b8928596a4a194a09490b381939173b05350b2b052))).map Grid.toRows)
private def box14881_2_gram7_run32 : Option (Grid 12) := box14881_2_gram7_run32Rows.map Grid.ofRows
private theorem box14881_2_gram7_run32_eq : (box14881_2_gram7_run0.bind (run row14881Orientation.signs 31 0x63a5a395637595b3a543a592659296524381a23195b084b054b0a3b043b092b032b021b0b980b25050b8928596a4a194a09490b381939173b05350b2b052)) = box14881_2_gram7_run32 := by decide +kernel

private theorem box14881_2_gram7_run : box14881_2_gram6_left.bind (run row14881Orientation.signs 63 0x63a5a395637595b3a543a592659296524381a23195b084b054b0a3b043b092b032b021b0b980b25050b8928596a4a194a09490b381939173b05350b2b0524081a04194b084b094806480b250b097a19495b39783b08390837083657381738073507350b24081867194b084b070b975b853b8a59886b787b395b3b093b983) = box14881_2_gram7_run32 :=
  run_from_eq row14881Orientation.signs 32 31 0x63a5a395637595b3a543a592659296524381a23195b084b054b0a3b043b092b032b021b0b980b25050b8928596a4a194a09490b381939173b05350b2b0524081a04194b084b094806480b250b097a19495b39783b08390837083657381738073507350b24081867194b084b070b975b853b8a59886b787b395b3b093b983 box14881_2_gram7_run0_eq (box14881_2_gram7_run32_eq)

def box14881_2_gram7 : Tree 12 := .close 63 0x63a5a395637595b3a543a592659296524381a23195b084b054b0a3b043b092b032b021b0b980b25050b8928596a4a194a09490b381939173b05350b2b0524081a04194b084b094806480b250b097a19495b39783b08390837083657381738073507350b24081867194b084b070b975b853b8a59886b787b395b3b093b983
private theorem box14881_2_gram7_checked : box14881_2_gram7.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box14881_2_gram7_run (by decide +kernel)

private def box14881_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram6_right.bind (run row14881Orientation.signs 32 0x90a4a062605260325032a281408132b0213032b882b5a194b25350b294b084b032b09480b253b052b081408184b0b250321081939173507350b2b052b0814081a04184b0215075b397836573517380735073a8b975b853b887b3b983))).map Grid.toRows)
private def box14881_2_gram8_run0 : Option (Grid 12) := box14881_2_gram8_run0Rows.map Grid.ofRows
private theorem box14881_2_gram8_run0_eq : (box14881_2_gram6_right.bind (run row14881Orientation.signs 32 0x90a4a062605260325032a281408132b0213032b882b5a194b25350b294b084b032b09480b253b052b081408184b0b250321081939173507350b2b052b0814081a04184b0215075b397836573517380735073a8b975b853b887b3b983)) = box14881_2_gram8_run0 := by decide +kernel

private def box14881_2_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram8_run0.bind (run row14881Orientation.signs 14 0x90a4a062605260325032a281408132b0213032b882b5a194b25350b2))).map Grid.toRows)
private def box14881_2_gram8_run32 : Option (Grid 12) := box14881_2_gram8_run32Rows.map Grid.ofRows
private theorem box14881_2_gram8_run32_eq : (box14881_2_gram8_run0.bind (run row14881Orientation.signs 14 0x90a4a062605260325032a281408132b0213032b882b5a194b25350b2)) = box14881_2_gram8_run32 := by decide +kernel

private theorem box14881_2_gram8_run : box14881_2_gram6_right.bind (run row14881Orientation.signs 46 0x90a4a062605260325032a281408132b0213032b882b5a194b25350b294b084b032b09480b253b052b081408184b0b250321081939173507350b2b052b0814081a04184b0215075b397836573517380735073a8b975b853b887b3b983) = box14881_2_gram8_run32 :=
  run_from_eq row14881Orientation.signs 32 14 0x90a4a062605260325032a281408132b0213032b882b5a194b25350b294b084b032b09480b253b052b081408184b0b250321081939173507350b2b052b0814081a04184b0215075b397836573517380735073a8b975b853b887b3b983 box14881_2_gram8_run0_eq (box14881_2_gram8_run32_eq)

def box14881_2_gram8 : Tree 12 := .close 46 0x90a4a062605260325032a281408132b0213032b882b5a194b25350b294b084b032b09480b253b052b081408184b0b250321081939173507350b2b052b0814081a04184b0215075b397836573517380735073a8b975b853b887b3b983
private theorem box14881_2_gram8_checked : box14881_2_gram8.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box14881_2_gram8_run (by decide +kernel)

def box14881_2_gram6 : Tree 12 := .split 4 0x615351b850b2b081 3 11 (-101428610308279) box14881_2_gram7 box14881_2_gram8
private theorem box14881_2_gram6_checked : box14881_2_gram6.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box14881_2_gram6_run box14881_2_gram6_left_eq box14881_2_gram6_right_eq box14881_2_gram7_checked box14881_2_gram8_checked

def box14881_2_gram4 : Tree 12 := .split 7 0xb05260528073507353b887b3b093 1 11 (82287246059771) box14881_2_gram5 box14881_2_gram6
private theorem box14881_2_gram4_checked : box14881_2_gram4.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box14881_2_gram4_run box14881_2_gram4_left_eq box14881_2_gram4_right_eq box14881_2_gram5_checked box14881_2_gram6_checked

private def box14881_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram3_right.bind (run row14881Orientation.signs 13 0xb031b097b193b983b081b397b0979783807387b187b3b193b973))).map Grid.toRows)
private def box14881_2_gram9_run0 : Option (Grid 12) := box14881_2_gram9_run0Rows.map Grid.ofRows
private theorem box14881_2_gram9_run0_eq : (box14881_2_gram3_right.bind (run row14881Orientation.signs 13 0xb031b097b193b983b081b397b0979783807387b187b3b193b973)) = box14881_2_gram9_run0 := by decide +kernel

private theorem box14881_2_gram9_run : box14881_2_gram3_right.bind (run row14881Orientation.signs 13 0xb031b097b193b983b081b397b0979783807387b187b3b193b973) = box14881_2_gram9_run0 :=
  box14881_2_gram9_run0_eq

def box14881_2_gram9 : Tree 12 := .close 13 0xb031b097b193b983b081b397b0979783807387b187b3b193b973
private theorem box14881_2_gram9_checked : box14881_2_gram9.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box14881_2_gram9_run (by decide +kernel)

def box14881_2_gram3 : Tree 12 := .split 0 0x0 3 11 (-83276255620213) box14881_2_gram4 box14881_2_gram9
private theorem box14881_2_gram3_checked : box14881_2_gram3.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box14881_2_gram3_run box14881_2_gram3_left_eq box14881_2_gram3_right_eq box14881_2_gram4_checked box14881_2_gram9_checked

def box14881_2_gram1 : Tree 12 := .split 0 0x0 3 11 (-119580964996344) box14881_2_gram2 box14881_2_gram3
private theorem box14881_2_gram1_checked : box14881_2_gram1.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box14881_2_gram1_run box14881_2_gram1_left_eq box14881_2_gram1_right_eq box14881_2_gram2_checked box14881_2_gram3_checked

private theorem box14881_2_gram10_run : box14881_2_gram0_right.bind (run row14881Orientation.signs 0 0x0) = box14881_2_gram0_right :=
  run_from_zero row14881Orientation.signs 0 box14881_2_gram0_right

private def box14881_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_2_gram0_right 0 0 3 11 (-100977079117731) false).map Grid.toRows)
private def box14881_2_gram10_left : Option (Grid 12) := box14881_2_gram10_leftRows.map Grid.ofRows
private theorem box14881_2_gram10_left_eq : splitChild? row14881Orientation.signs box14881_2_gram0_right 0 0 3 11 (-100977079117731) false = box14881_2_gram10_left := by decide +kernel

private def box14881_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_2_gram0_right 0 0 3 11 (-100977079117731) true).map Grid.toRows)
private def box14881_2_gram10_right : Option (Grid 12) := box14881_2_gram10_rightRows.map Grid.ofRows
private theorem box14881_2_gram10_right_eq : splitChild? row14881Orientation.signs box14881_2_gram0_right 0 0 3 11 (-100977079117731) true = box14881_2_gram10_right := by decide +kernel

private def box14881_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram10_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_2_gram11_run0 : Option (Grid 12) := box14881_2_gram11_run0Rows.map Grid.ofRows
private theorem box14881_2_gram11_run0_eq : (box14881_2_gram10_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_2_gram11_run0 := by decide +kernel

private theorem box14881_2_gram11_run : box14881_2_gram10_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_2_gram11_run0 :=
  box14881_2_gram11_run0_eq

def box14881_2_gram11 : Tree 12 := .close 1 0xb031
private theorem box14881_2_gram11_checked : box14881_2_gram11.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box14881_2_gram11_run (by decide +kernel)

private theorem box14881_2_gram12_run : box14881_2_gram10_right.bind (run row14881Orientation.signs 0 0x0) = box14881_2_gram10_right :=
  run_from_zero row14881Orientation.signs 0 box14881_2_gram10_right

private def box14881_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_2_gram10_right 0 0 1 11 (146764155955564) false).map Grid.toRows)
private def box14881_2_gram12_left : Option (Grid 12) := box14881_2_gram12_leftRows.map Grid.ofRows
private theorem box14881_2_gram12_left_eq : splitChild? row14881Orientation.signs box14881_2_gram10_right 0 0 1 11 (146764155955564) false = box14881_2_gram12_left := by decide +kernel

private def box14881_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_2_gram10_right 0 0 1 11 (146764155955564) true).map Grid.toRows)
private def box14881_2_gram12_right : Option (Grid 12) := box14881_2_gram12_rightRows.map Grid.ofRows
private theorem box14881_2_gram12_right_eq : splitChild? row14881Orientation.signs box14881_2_gram10_right 0 0 1 11 (146764155955564) true = box14881_2_gram12_right := by decide +kernel

private theorem box14881_2_gram13_run : box14881_2_gram12_left.bind (run row14881Orientation.signs 0 0x0) = box14881_2_gram12_left :=
  run_from_zero row14881Orientation.signs 0 box14881_2_gram12_left

private def box14881_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_2_gram12_left 0 0 3 11 (-74250517267421) false).map Grid.toRows)
private def box14881_2_gram13_left : Option (Grid 12) := box14881_2_gram13_leftRows.map Grid.ofRows
private theorem box14881_2_gram13_left_eq : splitChild? row14881Orientation.signs box14881_2_gram12_left 0 0 3 11 (-74250517267421) false = box14881_2_gram13_left := by decide +kernel

private def box14881_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_2_gram12_left 0 0 3 11 (-74250517267421) true).map Grid.toRows)
private def box14881_2_gram13_right : Option (Grid 12) := box14881_2_gram13_rightRows.map Grid.ofRows
private theorem box14881_2_gram13_right_eq : splitChild? row14881Orientation.signs box14881_2_gram12_left 0 0 3 11 (-74250517267421) true = box14881_2_gram13_right := by decide +kernel

private def box14881_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram13_left.bind (run row14881Orientation.signs 3 0xb097b093b983))).map Grid.toRows)
private def box14881_2_gram14_run0 : Option (Grid 12) := box14881_2_gram14_run0Rows.map Grid.ofRows
private theorem box14881_2_gram14_run0_eq : (box14881_2_gram13_left.bind (run row14881Orientation.signs 3 0xb097b093b983)) = box14881_2_gram14_run0 := by decide +kernel

private theorem box14881_2_gram14_run : box14881_2_gram13_left.bind (run row14881Orientation.signs 3 0xb097b093b983) = box14881_2_gram14_run0 :=
  box14881_2_gram14_run0_eq

private def box14881_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_2_gram14_run0 0 0 1 11 (129440008805651) false).map Grid.toRows)
private def box14881_2_gram14_left : Option (Grid 12) := box14881_2_gram14_leftRows.map Grid.ofRows
private theorem box14881_2_gram14_left_eq : splitChild? row14881Orientation.signs box14881_2_gram14_run0 0 0 1 11 (129440008805651) false = box14881_2_gram14_left := by decide +kernel

private def box14881_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_2_gram14_run0 0 0 1 11 (129440008805651) true).map Grid.toRows)
private def box14881_2_gram14_right : Option (Grid 12) := box14881_2_gram14_rightRows.map Grid.ofRows
private theorem box14881_2_gram14_right_eq : splitChild? row14881Orientation.signs box14881_2_gram14_run0 0 0 1 11 (129440008805651) true = box14881_2_gram14_right := by decide +kernel

private def box14881_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram14_left.bind (run row14881Orientation.signs 1 0xb081))).map Grid.toRows)
private def box14881_2_gram15_run0 : Option (Grid 12) := box14881_2_gram15_run0Rows.map Grid.ofRows
private theorem box14881_2_gram15_run0_eq : (box14881_2_gram14_left.bind (run row14881Orientation.signs 1 0xb081)) = box14881_2_gram15_run0 := by decide +kernel

private theorem box14881_2_gram15_run : box14881_2_gram14_left.bind (run row14881Orientation.signs 1 0xb081) = box14881_2_gram15_run0 :=
  box14881_2_gram15_run0_eq

private def box14881_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_2_gram15_run0 0 0 3 11 (-87613798192576) false).map Grid.toRows)
private def box14881_2_gram15_left : Option (Grid 12) := box14881_2_gram15_leftRows.map Grid.ofRows
private theorem box14881_2_gram15_left_eq : splitChild? row14881Orientation.signs box14881_2_gram15_run0 0 0 3 11 (-87613798192576) false = box14881_2_gram15_left := by decide +kernel

private def box14881_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_2_gram15_run0 0 0 3 11 (-87613798192576) true).map Grid.toRows)
private def box14881_2_gram15_right : Option (Grid 12) := box14881_2_gram15_rightRows.map Grid.ofRows
private theorem box14881_2_gram15_right_eq : splitChild? row14881Orientation.signs box14881_2_gram15_run0 0 0 3 11 (-87613798192576) true = box14881_2_gram15_right := by decide +kernel

private def box14881_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram15_left.bind (run row14881Orientation.signs 32 0x42a6a276a7957253a543a592a281a3b092b032b0a59064804280218032b882b5a194a094b253a062605254b1408194b084b0948042103210a0b490b381935193657391735073b052408184b021802150b09795b375b351b39783b083517380735073a8b975b853b886b7928587b395b3b093b98343b1))).map Grid.toRows)
private def box14881_2_gram16_run0 : Option (Grid 12) := box14881_2_gram16_run0Rows.map Grid.ofRows
private theorem box14881_2_gram16_run0_eq : (box14881_2_gram15_left.bind (run row14881Orientation.signs 32 0x42a6a276a7957253a543a592a281a3b092b032b0a59064804280218032b882b5a194a094b253a062605254b1408194b084b0948042103210a0b490b381935193657391735073b052408184b021802150b09795b375b351b39783b083517380735073a8b975b853b886b7928587b395b3b093b98343b1)) = box14881_2_gram16_run0 := by decide +kernel

private def box14881_2_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram16_run0.bind (run row14881Orientation.signs 27 0x42a6a276a7957253a543a592a281a3b092b032b0a59064804280218032b882b5a194a094b253a062605254b1408194b084b094804210))).map Grid.toRows)
private def box14881_2_gram16_run32 : Option (Grid 12) := box14881_2_gram16_run32Rows.map Grid.ofRows
private theorem box14881_2_gram16_run32_eq : (box14881_2_gram16_run0.bind (run row14881Orientation.signs 27 0x42a6a276a7957253a543a592a281a3b092b032b0a59064804280218032b882b5a194a094b253a062605254b1408194b084b094804210)) = box14881_2_gram16_run32 := by decide +kernel

private theorem box14881_2_gram16_run : box14881_2_gram15_left.bind (run row14881Orientation.signs 59 0x42a6a276a7957253a543a592a281a3b092b032b0a59064804280218032b882b5a194a094b253a062605254b1408194b084b0948042103210a0b490b381935193657391735073b052408184b021802150b09795b375b351b39783b083517380735073a8b975b853b886b7928587b395b3b093b98343b1) = box14881_2_gram16_run32 :=
  run_from_eq row14881Orientation.signs 32 27 0x42a6a276a7957253a543a592a281a3b092b032b0a59064804280218032b882b5a194a094b253a062605254b1408194b084b0948042103210a0b490b381935193657391735073b052408184b021802150b09795b375b351b39783b083517380735073a8b975b853b886b7928587b395b3b093b98343b1 box14881_2_gram16_run0_eq (box14881_2_gram16_run32_eq)

def box14881_2_gram16 : Tree 12 := .close 59 0x42a6a276a7957253a543a592a281a3b092b032b0a59064804280218032b882b5a194a094b253a062605254b1408194b084b0948042103210a0b490b381935193657391735073b052408184b021802150b09795b375b351b39783b083517380735073a8b975b853b886b7928587b395b3b093b98343b1
private theorem box14881_2_gram16_checked : box14881_2_gram16.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box14881_2_gram16_run (by decide +kernel)

private def box14881_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram15_right.bind (run row14881Orientation.signs 32 0x64a996b794a6967596a4b653653232b0648086b76375b6926592965294b092b0b253b0526052b08132b096b7639795b375b3978380735073b25353b8928587b395b392b3b983))).map Grid.toRows)
private def box14881_2_gram17_run0 : Option (Grid 12) := box14881_2_gram17_run0Rows.map Grid.ofRows
private theorem box14881_2_gram17_run0_eq : (box14881_2_gram15_right.bind (run row14881Orientation.signs 32 0x64a996b794a6967596a4b653653232b0648086b76375b6926592965294b092b0b253b0526052b08132b096b7639795b375b3978380735073b25353b8928587b395b392b3b983)) = box14881_2_gram17_run0 := by decide +kernel

private def box14881_2_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram17_run0.bind (run row14881Orientation.signs 3 0x64a996b794a6))).map Grid.toRows)
private def box14881_2_gram17_run32 : Option (Grid 12) := box14881_2_gram17_run32Rows.map Grid.ofRows
private theorem box14881_2_gram17_run32_eq : (box14881_2_gram17_run0.bind (run row14881Orientation.signs 3 0x64a996b794a6)) = box14881_2_gram17_run32 := by decide +kernel

private theorem box14881_2_gram17_run : box14881_2_gram15_right.bind (run row14881Orientation.signs 35 0x64a996b794a6967596a4b653653232b0648086b76375b6926592965294b092b0b253b0526052b08132b096b7639795b375b3978380735073b25353b8928587b395b392b3b983) = box14881_2_gram17_run32 :=
  run_from_eq row14881Orientation.signs 32 3 0x64a996b794a6967596a4b653653232b0648086b76375b6926592965294b092b0b253b0526052b08132b096b7639795b375b3978380735073b25353b8928587b395b392b3b983 box14881_2_gram17_run0_eq (box14881_2_gram17_run32_eq)

def box14881_2_gram17 : Tree 12 := .close 35 0x64a996b794a6967596a4b653653232b0648086b76375b6926592965294b092b0b253b0526052b08132b096b7639795b375b3978380735073b25353b8928587b395b392b3b983
private theorem box14881_2_gram17_checked : box14881_2_gram17.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box14881_2_gram17_run (by decide +kernel)

def box14881_2_gram15 : Tree 12 := .split 1 0xb081 3 11 (-87613798192576) box14881_2_gram16 box14881_2_gram17
private theorem box14881_2_gram15_checked : box14881_2_gram15.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_gram14_left = true :=
  Tree.checkToFrom_split_eq box14881_2_gram15_run box14881_2_gram15_left_eq box14881_2_gram15_right_eq box14881_2_gram16_checked box14881_2_gram17_checked

private def box14881_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram14_right.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_2_gram18_run0 : Option (Grid 12) := box14881_2_gram18_run0Rows.map Grid.ofRows
private theorem box14881_2_gram18_run0_eq : (box14881_2_gram14_right.bind (run row14881Orientation.signs 1 0xb031)) = box14881_2_gram18_run0 := by decide +kernel

private theorem box14881_2_gram18_run : box14881_2_gram14_right.bind (run row14881Orientation.signs 1 0xb031) = box14881_2_gram18_run0 :=
  box14881_2_gram18_run0_eq

private def box14881_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_2_gram18_run0 0 0 3 11 (-87613798192576) false).map Grid.toRows)
private def box14881_2_gram18_left : Option (Grid 12) := box14881_2_gram18_leftRows.map Grid.ofRows
private theorem box14881_2_gram18_left_eq : splitChild? row14881Orientation.signs box14881_2_gram18_run0 0 0 3 11 (-87613798192576) false = box14881_2_gram18_left := by decide +kernel

private def box14881_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_2_gram18_run0 0 0 3 11 (-87613798192576) true).map Grid.toRows)
private def box14881_2_gram18_right : Option (Grid 12) := box14881_2_gram18_rightRows.map Grid.ofRows
private theorem box14881_2_gram18_right_eq : splitChild? row14881Orientation.signs box14881_2_gram18_run0 0 0 3 11 (-87613798192576) true = box14881_2_gram18_right := by decide +kernel

private def box14881_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram18_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_2_gram19_run0 : Option (Grid 12) := box14881_2_gram19_run0Rows.map Grid.ofRows
private theorem box14881_2_gram19_run0_eq : (box14881_2_gram18_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_2_gram19_run0 := by decide +kernel

private theorem box14881_2_gram19_run : box14881_2_gram18_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_2_gram19_run0 :=
  box14881_2_gram19_run0_eq

def box14881_2_gram19 : Tree 12 := .close 1 0xb031
private theorem box14881_2_gram19_checked : box14881_2_gram19.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_gram18_left = true :=
  Tree.checkToFrom_close_eq box14881_2_gram19_run (by decide +kernel)

private def box14881_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram18_right.bind (run row14881Orientation.signs 32 0x9576967596a46453653264a932b882b5967563756592965294b092b032b0b25332b0948096b7639795b375b354b397838073b25353b8928587b395b392b3b98343b1))).map Grid.toRows)
private def box14881_2_gram20_run0 : Option (Grid 12) := box14881_2_gram20_run0Rows.map Grid.ofRows
private theorem box14881_2_gram20_run0_eq : (box14881_2_gram18_right.bind (run row14881Orientation.signs 32 0x9576967596a46453653264a932b882b5967563756592965294b092b032b0b25332b0948096b7639795b375b354b397838073b25353b8928587b395b392b3b98343b1)) = box14881_2_gram20_run0 := by decide +kernel

private def box14881_2_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram20_run0.bind (run row14881Orientation.signs 1 0x9576))).map Grid.toRows)
private def box14881_2_gram20_run32 : Option (Grid 12) := box14881_2_gram20_run32Rows.map Grid.ofRows
private theorem box14881_2_gram20_run32_eq : (box14881_2_gram20_run0.bind (run row14881Orientation.signs 1 0x9576)) = box14881_2_gram20_run32 := by decide +kernel

private theorem box14881_2_gram20_run : box14881_2_gram18_right.bind (run row14881Orientation.signs 33 0x9576967596a46453653264a932b882b5967563756592965294b092b032b0b25332b0948096b7639795b375b354b397838073b25353b8928587b395b392b3b98343b1) = box14881_2_gram20_run32 :=
  run_from_eq row14881Orientation.signs 32 1 0x9576967596a46453653264a932b882b5967563756592965294b092b032b0b25332b0948096b7639795b375b354b397838073b25353b8928587b395b392b3b98343b1 box14881_2_gram20_run0_eq (box14881_2_gram20_run32_eq)

def box14881_2_gram20 : Tree 12 := .close 33 0x9576967596a46453653264a932b882b5967563756592965294b092b032b0b25332b0948096b7639795b375b354b397838073b25353b8928587b395b392b3b98343b1
private theorem box14881_2_gram20_checked : box14881_2_gram20.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box14881_2_gram20_run (by decide +kernel)

def box14881_2_gram18 : Tree 12 := .split 1 0xb031 3 11 (-87613798192576) box14881_2_gram19 box14881_2_gram20
private theorem box14881_2_gram18_checked : box14881_2_gram18.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_gram14_right = true :=
  Tree.checkToFrom_split_eq box14881_2_gram18_run box14881_2_gram18_left_eq box14881_2_gram18_right_eq box14881_2_gram19_checked box14881_2_gram20_checked

def box14881_2_gram14 : Tree 12 := .split 3 0xb097b093b983 1 11 (129440008805651) box14881_2_gram15 box14881_2_gram18
private theorem box14881_2_gram14_checked : box14881_2_gram14.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box14881_2_gram14_run box14881_2_gram14_left_eq box14881_2_gram14_right_eq box14881_2_gram15_checked box14881_2_gram18_checked

private def box14881_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram13_right.bind (run row14881Orientation.signs 14 0x3210218082b55183b25353b8b397b097978387b3b397928595b3b973))).map Grid.toRows)
private def box14881_2_gram21_run0 : Option (Grid 12) := box14881_2_gram21_run0Rows.map Grid.ofRows
private theorem box14881_2_gram21_run0_eq : (box14881_2_gram13_right.bind (run row14881Orientation.signs 14 0x3210218082b55183b25353b8b397b097978387b3b397928595b3b973)) = box14881_2_gram21_run0 := by decide +kernel

private theorem box14881_2_gram21_run : box14881_2_gram13_right.bind (run row14881Orientation.signs 14 0x3210218082b55183b25353b8b397b097978387b3b397928595b3b973) = box14881_2_gram21_run0 :=
  box14881_2_gram21_run0_eq

private def box14881_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_2_gram21_run0 0 0 1 11 (129440008805651) false).map Grid.toRows)
private def box14881_2_gram21_left : Option (Grid 12) := box14881_2_gram21_leftRows.map Grid.ofRows
private theorem box14881_2_gram21_left_eq : splitChild? row14881Orientation.signs box14881_2_gram21_run0 0 0 1 11 (129440008805651) false = box14881_2_gram21_left := by decide +kernel

private def box14881_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_2_gram21_run0 0 0 1 11 (129440008805651) true).map Grid.toRows)
private def box14881_2_gram21_right : Option (Grid 12) := box14881_2_gram21_rightRows.map Grid.ofRows
private theorem box14881_2_gram21_right_eq : splitChild? row14881Orientation.signs box14881_2_gram21_run0 0 0 1 11 (129440008805651) true = box14881_2_gram21_right := by decide +kernel

private def box14881_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram21_left.bind (run row14881Orientation.signs 5 0x32b0b25332b051b8b253))).map Grid.toRows)
private def box14881_2_gram22_run0 : Option (Grid 12) := box14881_2_gram22_run0Rows.map Grid.ofRows
private theorem box14881_2_gram22_run0_eq : (box14881_2_gram21_left.bind (run row14881Orientation.signs 5 0x32b0b25332b051b8b253)) = box14881_2_gram22_run0 := by decide +kernel

private theorem box14881_2_gram22_run : box14881_2_gram21_left.bind (run row14881Orientation.signs 5 0x32b0b25332b051b8b253) = box14881_2_gram22_run0 :=
  box14881_2_gram22_run0_eq

private def box14881_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_2_gram22_run0 0 0 3 11 (-63306449604799) false).map Grid.toRows)
private def box14881_2_gram22_left : Option (Grid 12) := box14881_2_gram22_leftRows.map Grid.ofRows
private theorem box14881_2_gram22_left_eq : splitChild? row14881Orientation.signs box14881_2_gram22_run0 0 0 3 11 (-63306449604799) false = box14881_2_gram22_left := by decide +kernel

private def box14881_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_2_gram22_run0 0 0 3 11 (-63306449604799) true).map Grid.toRows)
private def box14881_2_gram22_right : Option (Grid 12) := box14881_2_gram22_rightRows.map Grid.ofRows
private theorem box14881_2_gram22_right_eq : splitChild? row14881Orientation.signs box14881_2_gram22_run0 0 0 3 11 (-63306449604799) true = box14881_2_gram22_right := by decide +kernel

private def box14881_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram22_left.bind (run row14881Orientation.signs 32 0x864064a996b786b794a6967596a4b65365326375659232b0648096b786b763b796a46084b67192b06480618086b76084b253b67132b0618086b76084b6716480618086b76084b67194b0618086b7b6926152b052605292b0218082b595b375b35073b253659292b032b053b896b787b395b392b3b093b983b253))).map Grid.toRows)
private def box14881_2_gram23_run0 : Option (Grid 12) := box14881_2_gram23_run0Rows.map Grid.ofRows
private theorem box14881_2_gram23_run0_eq : (box14881_2_gram22_left.bind (run row14881Orientation.signs 32 0x864064a996b786b794a6967596a4b65365326375659232b0648096b786b763b796a46084b67192b06480618086b76084b253b67132b0618086b76084b6716480618086b76084b67194b0618086b7b6926152b052605292b0218082b595b375b35073b253659292b032b053b896b787b395b392b3b093b983b253)) = box14881_2_gram23_run0 := by decide +kernel

private def box14881_2_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram23_run0.bind (run row14881Orientation.signs 29 0x864064a996b786b794a6967596a4b65365326375659232b0648096b786b763b796a46084b67192b06480618086b76084b253b67132b0618086b7))).map Grid.toRows)
private def box14881_2_gram23_run32 : Option (Grid 12) := box14881_2_gram23_run32Rows.map Grid.ofRows
private theorem box14881_2_gram23_run32_eq : (box14881_2_gram23_run0.bind (run row14881Orientation.signs 29 0x864064a996b786b794a6967596a4b65365326375659232b0648096b786b763b796a46084b67192b06480618086b76084b253b67132b0618086b7)) = box14881_2_gram23_run32 := by decide +kernel

private theorem box14881_2_gram23_run : box14881_2_gram22_left.bind (run row14881Orientation.signs 61 0x864064a996b786b794a6967596a4b65365326375659232b0648096b786b763b796a46084b67192b06480618086b76084b253b67132b0618086b76084b6716480618086b76084b67194b0618086b7b6926152b052605292b0218082b595b375b35073b253659292b032b053b896b787b395b392b3b093b983b253) = box14881_2_gram23_run32 :=
  run_from_eq row14881Orientation.signs 32 29 0x864064a996b786b794a6967596a4b65365326375659232b0648096b786b763b796a46084b67192b06480618086b76084b253b67132b0618086b76084b6716480618086b76084b67194b0618086b7b6926152b052605292b0218082b595b375b35073b253659292b032b053b896b787b395b392b3b093b983b253 box14881_2_gram23_run0_eq (box14881_2_gram23_run32_eq)

def box14881_2_gram23 : Tree 12 := .close 61 0x864064a996b786b794a6967596a4b65365326375659232b0648096b786b763b796a46084b67192b06480618086b76084b253b67132b0618086b76084b6716480618086b76084b67194b0618086b7b6926152b052605292b0218082b595b375b35073b253659292b032b053b896b787b395b392b3b093b983b253
private theorem box14881_2_gram23_checked : box14881_2_gram23.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_gram22_left = true :=
  Tree.checkToFrom_close_eq box14881_2_gram23_run (by decide +kernel)

private def box14881_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram22_right.bind (run row14881Orientation.signs 5 0xb931b38787b391b3b973))).map Grid.toRows)
private def box14881_2_gram24_run0 : Option (Grid 12) := box14881_2_gram24_run0Rows.map Grid.ofRows
private theorem box14881_2_gram24_run0_eq : (box14881_2_gram22_right.bind (run row14881Orientation.signs 5 0xb931b38787b391b3b973)) = box14881_2_gram24_run0 := by decide +kernel

private theorem box14881_2_gram24_run : box14881_2_gram22_right.bind (run row14881Orientation.signs 5 0xb931b38787b391b3b973) = box14881_2_gram24_run0 :=
  box14881_2_gram24_run0_eq

def box14881_2_gram24 : Tree 12 := .close 5 0xb931b38787b391b3b973
private theorem box14881_2_gram24_checked : box14881_2_gram24.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_gram22_right = true :=
  Tree.checkToFrom_close_eq box14881_2_gram24_run (by decide +kernel)

def box14881_2_gram22 : Tree 12 := .split 5 0x32b0b25332b051b8b253 3 11 (-63306449604799) box14881_2_gram23 box14881_2_gram24
private theorem box14881_2_gram22_checked : box14881_2_gram22.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_gram21_left = true :=
  Tree.checkToFrom_split_eq box14881_2_gram22_run box14881_2_gram22_left_eq box14881_2_gram22_right_eq box14881_2_gram23_checked box14881_2_gram24_checked

private def box14881_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram21_right.bind (run row14881Orientation.signs 6 0xb25332b0b25332b0b253b041))).map Grid.toRows)
private def box14881_2_gram25_run0 : Option (Grid 12) := box14881_2_gram25_run0Rows.map Grid.ofRows
private theorem box14881_2_gram25_run0_eq : (box14881_2_gram21_right.bind (run row14881Orientation.signs 6 0xb25332b0b25332b0b253b041)) = box14881_2_gram25_run0 := by decide +kernel

private theorem box14881_2_gram25_run : box14881_2_gram21_right.bind (run row14881Orientation.signs 6 0xb25332b0b25332b0b253b041) = box14881_2_gram25_run0 :=
  box14881_2_gram25_run0_eq

private def box14881_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_2_gram25_run0 0 0 3 11 (-63306449604799) false).map Grid.toRows)
private def box14881_2_gram25_left : Option (Grid 12) := box14881_2_gram25_leftRows.map Grid.ofRows
private theorem box14881_2_gram25_left_eq : splitChild? row14881Orientation.signs box14881_2_gram25_run0 0 0 3 11 (-63306449604799) false = box14881_2_gram25_left := by decide +kernel

private def box14881_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_2_gram25_run0 0 0 3 11 (-63306449604799) true).map Grid.toRows)
private def box14881_2_gram25_right : Option (Grid 12) := box14881_2_gram25_rightRows.map Grid.ofRows
private theorem box14881_2_gram25_right_eq : splitChild? row14881Orientation.signs box14881_2_gram25_run0 0 0 3 11 (-63306449604799) true = box14881_2_gram25_right := by decide +kernel

private def box14881_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram25_left.bind (run row14881Orientation.signs 32 0x64a996b794a6967596a4b653653232b0648064a996b786b7637596a4b6716480618086b763b76084b2536592b6716480618086b7b6926152605292b032b0218082b595b375b351b35073b253659294b092b032b053b896b787b395b392b3b093b983))).map Grid.toRows)
private def box14881_2_gram26_run0 : Option (Grid 12) := box14881_2_gram26_run0Rows.map Grid.ofRows
private theorem box14881_2_gram26_run0_eq : (box14881_2_gram25_left.bind (run row14881Orientation.signs 32 0x64a996b794a6967596a4b653653232b0648064a996b786b7637596a4b6716480618086b763b76084b2536592b6716480618086b7b6926152605292b032b0218082b595b375b351b35073b253659294b092b032b053b896b787b395b392b3b093b983)) = box14881_2_gram26_run0 := by decide +kernel

private def box14881_2_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram26_run0.bind (run row14881Orientation.signs 17 0x64a996b794a6967596a4b653653232b0648064a996b786b7637596a4b67164806180))).map Grid.toRows)
private def box14881_2_gram26_run32 : Option (Grid 12) := box14881_2_gram26_run32Rows.map Grid.ofRows
private theorem box14881_2_gram26_run32_eq : (box14881_2_gram26_run0.bind (run row14881Orientation.signs 17 0x64a996b794a6967596a4b653653232b0648064a996b786b7637596a4b67164806180)) = box14881_2_gram26_run32 := by decide +kernel

private theorem box14881_2_gram26_run : box14881_2_gram25_left.bind (run row14881Orientation.signs 49 0x64a996b794a6967596a4b653653232b0648064a996b786b7637596a4b6716480618086b763b76084b2536592b6716480618086b7b6926152605292b032b0218082b595b375b351b35073b253659294b092b032b053b896b787b395b392b3b093b983) = box14881_2_gram26_run32 :=
  run_from_eq row14881Orientation.signs 32 17 0x64a996b794a6967596a4b653653232b0648064a996b786b7637596a4b6716480618086b763b76084b2536592b6716480618086b7b6926152605292b032b0218082b595b375b351b35073b253659294b092b032b053b896b787b395b392b3b093b983 box14881_2_gram26_run0_eq (box14881_2_gram26_run32_eq)

def box14881_2_gram26 : Tree 12 := .close 49 0x64a996b794a6967596a4b653653232b0648064a996b786b7637596a4b6716480618086b763b76084b2536592b6716480618086b7b6926152605292b032b0218082b595b375b351b35073b253659294b092b032b053b896b787b395b392b3b093b983
private theorem box14881_2_gram26_checked : box14881_2_gram26.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_gram25_left = true :=
  Tree.checkToFrom_close_eq box14881_2_gram26_run (by decide +kernel)

private def box14881_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram25_right.bind (run row14881Orientation.signs 32 0x94a6967596a495b39573653294b032b0648064a975b853b896b786b7b697b097b387b67596756375608487b395b397839573b2536592605294b092b032b0648095b875b8509896b786b753b7b6976397b097b38797b387b395b392b3b973b25332b0))).map Grid.toRows)
private def box14881_2_gram27_run0 : Option (Grid 12) := box14881_2_gram27_run0Rows.map Grid.ofRows
private theorem box14881_2_gram27_run0_eq : (box14881_2_gram25_right.bind (run row14881Orientation.signs 32 0x94a6967596a495b39573653294b032b0648064a975b853b896b786b7b697b097b387b67596756375608487b395b397839573b2536592605294b092b032b0648095b875b8509896b786b753b7b6976397b097b38797b387b395b392b3b973b25332b0)) = box14881_2_gram27_run0 := by decide +kernel

private def box14881_2_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram27_run0.bind (run row14881Orientation.signs 17 0x94a6967596a495b39573653294b032b0648064a975b853b896b786b7b697b097b387))).map Grid.toRows)
private def box14881_2_gram27_run32 : Option (Grid 12) := box14881_2_gram27_run32Rows.map Grid.ofRows
private theorem box14881_2_gram27_run32_eq : (box14881_2_gram27_run0.bind (run row14881Orientation.signs 17 0x94a6967596a495b39573653294b032b0648064a975b853b896b786b7b697b097b387)) = box14881_2_gram27_run32 := by decide +kernel

private theorem box14881_2_gram27_run : box14881_2_gram25_right.bind (run row14881Orientation.signs 49 0x94a6967596a495b39573653294b032b0648064a975b853b896b786b7b697b097b387b67596756375608487b395b397839573b2536592605294b092b032b0648095b875b8509896b786b753b7b6976397b097b38797b387b395b392b3b973b25332b0) = box14881_2_gram27_run32 :=
  run_from_eq row14881Orientation.signs 32 17 0x94a6967596a495b39573653294b032b0648064a975b853b896b786b7b697b097b387b67596756375608487b395b397839573b2536592605294b092b032b0648095b875b8509896b786b753b7b6976397b097b38797b387b395b392b3b973b25332b0 box14881_2_gram27_run0_eq (box14881_2_gram27_run32_eq)

def box14881_2_gram27 : Tree 12 := .close 49 0x94a6967596a495b39573653294b032b0648064a975b853b896b786b7b697b097b387b67596756375608487b395b397839573b2536592605294b092b032b0648095b875b8509896b786b753b7b6976397b097b38797b387b395b392b3b973b25332b0
private theorem box14881_2_gram27_checked : box14881_2_gram27.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box14881_2_gram27_run (by decide +kernel)

def box14881_2_gram25 : Tree 12 := .split 6 0xb25332b0b25332b0b253b041 3 11 (-63306449604799) box14881_2_gram26 box14881_2_gram27
private theorem box14881_2_gram25_checked : box14881_2_gram25.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_gram21_right = true :=
  Tree.checkToFrom_split_eq box14881_2_gram25_run box14881_2_gram25_left_eq box14881_2_gram25_right_eq box14881_2_gram26_checked box14881_2_gram27_checked

def box14881_2_gram21 : Tree 12 := .split 14 0x3210218082b55183b25353b8b397b097978387b3b397928595b3b973 1 11 (129440008805651) box14881_2_gram22 box14881_2_gram25
private theorem box14881_2_gram21_checked : box14881_2_gram21.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_gram13_right = true :=
  Tree.checkToFrom_split_eq box14881_2_gram21_run box14881_2_gram21_left_eq box14881_2_gram21_right_eq box14881_2_gram22_checked box14881_2_gram25_checked

def box14881_2_gram13 : Tree 12 := .split 0 0x0 3 11 (-74250517267421) box14881_2_gram14 box14881_2_gram21
private theorem box14881_2_gram13_checked : box14881_2_gram13.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box14881_2_gram13_run box14881_2_gram13_left_eq box14881_2_gram13_right_eq box14881_2_gram14_checked box14881_2_gram21_checked

private def box14881_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram12_right.bind (run row14881Orientation.signs 1 0xb041))).map Grid.toRows)
private def box14881_2_gram28_run0 : Option (Grid 12) := box14881_2_gram28_run0Rows.map Grid.ofRows
private theorem box14881_2_gram28_run0_eq : (box14881_2_gram12_right.bind (run row14881Orientation.signs 1 0xb041)) = box14881_2_gram28_run0 := by decide +kernel

private theorem box14881_2_gram28_run : box14881_2_gram12_right.bind (run row14881Orientation.signs 1 0xb041) = box14881_2_gram28_run0 :=
  box14881_2_gram28_run0_eq

private def box14881_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_2_gram28_run0 0 0 3 11 (-75950761844776) false).map Grid.toRows)
private def box14881_2_gram28_left : Option (Grid 12) := box14881_2_gram28_leftRows.map Grid.ofRows
private theorem box14881_2_gram28_left_eq : splitChild? row14881Orientation.signs box14881_2_gram28_run0 0 0 3 11 (-75950761844776) false = box14881_2_gram28_left := by decide +kernel

private def box14881_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_2_gram28_run0 0 0 3 11 (-75950761844776) true).map Grid.toRows)
private def box14881_2_gram28_right : Option (Grid 12) := box14881_2_gram28_rightRows.map Grid.ofRows
private theorem box14881_2_gram28_right_eq : splitChild? row14881Orientation.signs box14881_2_gram28_run0 0 0 3 11 (-75950761844776) true = box14881_2_gram28_right := by decide +kernel

private def box14881_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram28_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_2_gram29_run0 : Option (Grid 12) := box14881_2_gram29_run0Rows.map Grid.ofRows
private theorem box14881_2_gram29_run0_eq : (box14881_2_gram28_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_2_gram29_run0 := by decide +kernel

private theorem box14881_2_gram29_run : box14881_2_gram28_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_2_gram29_run0 :=
  box14881_2_gram29_run0_eq

def box14881_2_gram29 : Tree 12 := .close 1 0xb031
private theorem box14881_2_gram29_checked : box14881_2_gram29.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_gram28_left = true :=
  Tree.checkToFrom_close_eq box14881_2_gram29_run (by decide +kernel)

private def box14881_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram28_right.bind (run row14881Orientation.signs 5 0x53b8b3979783928587b3))).map Grid.toRows)
private def box14881_2_gram30_run0 : Option (Grid 12) := box14881_2_gram30_run0Rows.map Grid.ofRows
private theorem box14881_2_gram30_run0_eq : (box14881_2_gram28_right.bind (run row14881Orientation.signs 5 0x53b8b3979783928587b3)) = box14881_2_gram30_run0 := by decide +kernel

private theorem box14881_2_gram30_run : box14881_2_gram28_right.bind (run row14881Orientation.signs 5 0x53b8b3979783928587b3) = box14881_2_gram30_run0 :=
  box14881_2_gram30_run0_eq

private def box14881_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_2_gram30_run0 0 0 3 11 (-63912854522989) false).map Grid.toRows)
private def box14881_2_gram30_left : Option (Grid 12) := box14881_2_gram30_leftRows.map Grid.ofRows
private theorem box14881_2_gram30_left_eq : splitChild? row14881Orientation.signs box14881_2_gram30_run0 0 0 3 11 (-63912854522989) false = box14881_2_gram30_left := by decide +kernel

private def box14881_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_2_gram30_run0 0 0 3 11 (-63912854522989) true).map Grid.toRows)
private def box14881_2_gram30_right : Option (Grid 12) := box14881_2_gram30_rightRows.map Grid.ofRows
private theorem box14881_2_gram30_right_eq : splitChild? row14881Orientation.signs box14881_2_gram30_run0 0 0 3 11 (-63912854522989) true = box14881_2_gram30_right := by decide +kernel

private def box14881_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram30_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_2_gram31_run0 : Option (Grid 12) := box14881_2_gram31_run0Rows.map Grid.ofRows
private theorem box14881_2_gram31_run0_eq : (box14881_2_gram30_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_2_gram31_run0 := by decide +kernel

private theorem box14881_2_gram31_run : box14881_2_gram30_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_2_gram31_run0 :=
  box14881_2_gram31_run0_eq

def box14881_2_gram31 : Tree 12 := .close 1 0xb031
private theorem box14881_2_gram31_checked : box14881_2_gram31.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_gram30_left = true :=
  Tree.checkToFrom_close_eq box14881_2_gram31_run (by decide +kernel)

private def box14881_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram30_right.bind (run row14881Orientation.signs 32 0x42a6a276a795a57495b374b354b39573a7537253a59243b142b17481a28192b042b032b06480218075b886b7b697b39782b5a1b487b395b392b381b3b193978391838073b2536052b03132b0a8b9a598509853b7b397b09797b387b395b381b370b3b193b973b253))).map Grid.toRows)
private def box14881_2_gram32_run0 : Option (Grid 12) := box14881_2_gram32_run0Rows.map Grid.ofRows
private theorem box14881_2_gram32_run0_eq : (box14881_2_gram30_right.bind (run row14881Orientation.signs 32 0x42a6a276a795a57495b374b354b39573a7537253a59243b142b17481a28192b042b032b06480218075b886b7b697b39782b5a1b487b395b392b381b3b193978391838073b2536052b03132b0a8b9a598509853b7b397b09797b387b395b381b370b3b193b973b253)) = box14881_2_gram32_run0 := by decide +kernel

private def box14881_2_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_2_gram32_run0.bind (run row14881Orientation.signs 20 0x42a6a276a795a57495b374b354b39573a7537253a59243b142b17481a28192b042b032b064802180))).map Grid.toRows)
private def box14881_2_gram32_run32 : Option (Grid 12) := box14881_2_gram32_run32Rows.map Grid.ofRows
private theorem box14881_2_gram32_run32_eq : (box14881_2_gram32_run0.bind (run row14881Orientation.signs 20 0x42a6a276a795a57495b374b354b39573a7537253a59243b142b17481a28192b042b032b064802180)) = box14881_2_gram32_run32 := by decide +kernel

private theorem box14881_2_gram32_run : box14881_2_gram30_right.bind (run row14881Orientation.signs 52 0x42a6a276a795a57495b374b354b39573a7537253a59243b142b17481a28192b042b032b06480218075b886b7b697b39782b5a1b487b395b392b381b3b193978391838073b2536052b03132b0a8b9a598509853b7b397b09797b387b395b381b370b3b193b973b253) = box14881_2_gram32_run32 :=
  run_from_eq row14881Orientation.signs 32 20 0x42a6a276a795a57495b374b354b39573a7537253a59243b142b17481a28192b042b032b06480218075b886b7b697b39782b5a1b487b395b392b381b3b193978391838073b2536052b03132b0a8b9a598509853b7b397b09797b387b395b381b370b3b193b973b253 box14881_2_gram32_run0_eq (box14881_2_gram32_run32_eq)

def box14881_2_gram32 : Tree 12 := .close 52 0x42a6a276a795a57495b374b354b39573a7537253a59243b142b17481a28192b042b032b06480218075b886b7b697b39782b5a1b487b395b392b381b3b193978391838073b2536052b03132b0a8b9a598509853b7b397b09797b387b395b381b370b3b193b973b253
private theorem box14881_2_gram32_checked : box14881_2_gram32.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_gram30_right = true :=
  Tree.checkToFrom_close_eq box14881_2_gram32_run (by decide +kernel)

def box14881_2_gram30 : Tree 12 := .split 5 0x53b8b3979783928587b3 3 11 (-63912854522989) box14881_2_gram31 box14881_2_gram32
private theorem box14881_2_gram30_checked : box14881_2_gram30.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_gram28_right = true :=
  Tree.checkToFrom_split_eq box14881_2_gram30_run box14881_2_gram30_left_eq box14881_2_gram30_right_eq box14881_2_gram31_checked box14881_2_gram32_checked

def box14881_2_gram28 : Tree 12 := .split 1 0xb041 3 11 (-75950761844776) box14881_2_gram29 box14881_2_gram30
private theorem box14881_2_gram28_checked : box14881_2_gram28.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box14881_2_gram28_run box14881_2_gram28_left_eq box14881_2_gram28_right_eq box14881_2_gram29_checked box14881_2_gram30_checked

def box14881_2_gram12 : Tree 12 := .split 0 0x0 1 11 (146764155955564) box14881_2_gram13 box14881_2_gram28
private theorem box14881_2_gram12_checked : box14881_2_gram12.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_gram10_right = true :=
  Tree.checkToFrom_split_eq box14881_2_gram12_run box14881_2_gram12_left_eq box14881_2_gram12_right_eq box14881_2_gram13_checked box14881_2_gram28_checked

def box14881_2_gram10 : Tree 12 := .split 0 0x0 3 11 (-100977079117731) box14881_2_gram11 box14881_2_gram12
private theorem box14881_2_gram10_checked : box14881_2_gram10.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box14881_2_gram10_run box14881_2_gram10_left_eq box14881_2_gram10_right_eq box14881_2_gram11_checked box14881_2_gram12_checked

def box14881_2_gram0 : Tree 12 := .split 16 0xb285321082b5b2852130321082b5b28521303210b0975183b081408121303210 1 11 (112115861655739) box14881_2_gram1 box14881_2_gram10
private theorem box14881_2_gram0_checked : box14881_2_gram0.checkToFrom row14881Orientation.signs (fun _ => false) box14881_2_start = true :=
  Tree.checkToFrom_split_eq box14881_2_gram0_run box14881_2_gram0_left_eq box14881_2_gram0_right_eq box14881_2_gram1_checked box14881_2_gram10_checked

def box14881_2 : CoherenceTree 12 := .box box14881_2_gram0

theorem box14881_2_checked : box14881_2.withAngles row14881Pattern row14881Orientation.signs row14881Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14881Pattern) (s := row14881Orientation.signs) (cuts := row14881Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box14881_2_gram0)
    box14881_2_start_eq box14881_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

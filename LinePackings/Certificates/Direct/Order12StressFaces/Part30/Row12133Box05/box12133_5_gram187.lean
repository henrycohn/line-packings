module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box05.Bounds

/-! # Gram checks for row 12133 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_5_gram187_run : box12133_5_gram186_left.bind (run row12133Orientation.signs 0 0x0) = box12133_5_gram186_left :=
  run_from_zero row12133Orientation.signs 0 box12133_5_gram186_left

private def box12133_5_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram186_left 0 0 4 8 (96776882242099) false).map Grid.toRows)
private def box12133_5_gram187_left : Option (Grid 12) := box12133_5_gram187_leftRows.map Grid.ofRows
private theorem box12133_5_gram187_left_eq : splitChild? row12133Orientation.signs box12133_5_gram186_left 0 0 4 8 (96776882242099) false = box12133_5_gram187_left := by decide +kernel

private def box12133_5_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram186_left 0 0 4 8 (96776882242099) true).map Grid.toRows)
private def box12133_5_gram187_right : Option (Grid 12) := box12133_5_gram187_rightRows.map Grid.ofRows
private theorem box12133_5_gram187_right_eq : splitChild? row12133Orientation.signs box12133_5_gram186_left 0 0 4 8 (96776882242099) true = box12133_5_gram187_right := by decide +kernel

private theorem box12133_5_gram188_run : box12133_5_gram187_left.bind (run row12133Orientation.signs 0 0x0) = box12133_5_gram187_left :=
  run_from_zero row12133Orientation.signs 0 box12133_5_gram187_left

private def box12133_5_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram187_left 0 0 1 10 (159249262494504) false).map Grid.toRows)
private def box12133_5_gram188_left : Option (Grid 12) := box12133_5_gram188_leftRows.map Grid.ofRows
private theorem box12133_5_gram188_left_eq : splitChild? row12133Orientation.signs box12133_5_gram187_left 0 0 1 10 (159249262494504) false = box12133_5_gram188_left := by decide +kernel

private def box12133_5_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram187_left 0 0 1 10 (159249262494504) true).map Grid.toRows)
private def box12133_5_gram188_right : Option (Grid 12) := box12133_5_gram188_rightRows.map Grid.ofRows
private theorem box12133_5_gram188_right_eq : splitChild? row12133Orientation.signs box12133_5_gram187_left 0 0 1 10 (159249262494504) true = box12133_5_gram188_right := by decide +kernel

private theorem box12133_5_gram189_run : box12133_5_gram188_left.bind (run row12133Orientation.signs 0 0x0) = box12133_5_gram188_left :=
  run_from_zero row12133Orientation.signs 0 box12133_5_gram188_left

private def box12133_5_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram188_left 0 0 1 8 (69132184190016) false).map Grid.toRows)
private def box12133_5_gram189_left : Option (Grid 12) := box12133_5_gram189_leftRows.map Grid.ofRows
private theorem box12133_5_gram189_left_eq : splitChild? row12133Orientation.signs box12133_5_gram188_left 0 0 1 8 (69132184190016) false = box12133_5_gram189_left := by decide +kernel

private def box12133_5_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram188_left 0 0 1 8 (69132184190016) true).map Grid.toRows)
private def box12133_5_gram189_right : Option (Grid 12) := box12133_5_gram189_rightRows.map Grid.ofRows
private theorem box12133_5_gram189_right_eq : splitChild? row12133Orientation.signs box12133_5_gram188_left 0 0 1 8 (69132184190016) true = box12133_5_gram189_right := by decide +kernel

private def box12133_5_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram189_left.bind (run row12133Orientation.signs 4 0x96b8867161838731))).map Grid.toRows)
private def box12133_5_gram190_run0 : Option (Grid 12) := box12133_5_gram190_run0Rows.map Grid.ofRows
private theorem box12133_5_gram190_run0_eq : (box12133_5_gram189_left.bind (run row12133Orientation.signs 4 0x96b8867161838731)) = box12133_5_gram190_run0 := by decide +kernel

private theorem box12133_5_gram190_run : box12133_5_gram189_left.bind (run row12133Orientation.signs 4 0x96b8867161838731) = box12133_5_gram190_run0 :=
  box12133_5_gram190_run0_eq

private def box12133_5_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram190_run0 0 0 4 8 (57880218239892) false).map Grid.toRows)
private def box12133_5_gram190_left : Option (Grid 12) := box12133_5_gram190_leftRows.map Grid.ofRows
private theorem box12133_5_gram190_left_eq : splitChild? row12133Orientation.signs box12133_5_gram190_run0 0 0 4 8 (57880218239892) false = box12133_5_gram190_left := by decide +kernel

private def box12133_5_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram190_run0 0 0 4 8 (57880218239892) true).map Grid.toRows)
private def box12133_5_gram190_right : Option (Grid 12) := box12133_5_gram190_rightRows.map Grid.ofRows
private theorem box12133_5_gram190_right_eq : splitChild? row12133Orientation.signs box12133_5_gram190_run0 0 0 4 8 (57880218239892) true = box12133_5_gram190_right := by decide +kernel

private def box12133_5_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram190_left.bind (run row12133Orientation.signs 5 0xb498a98490844081a841))).map Grid.toRows)
private def box12133_5_gram191_run0 : Option (Grid 12) := box12133_5_gram191_run0Rows.map Grid.ofRows
private theorem box12133_5_gram191_run0_eq : (box12133_5_gram190_left.bind (run row12133Orientation.signs 5 0xb498a98490844081a841)) = box12133_5_gram191_run0 := by decide +kernel

private theorem box12133_5_gram191_run : box12133_5_gram190_left.bind (run row12133Orientation.signs 5 0xb498a98490844081a841) = box12133_5_gram191_run0 :=
  box12133_5_gram191_run0_eq

private def box12133_5_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram191_run0 0 0 1 10 (135871644451701) false).map Grid.toRows)
private def box12133_5_gram191_left : Option (Grid 12) := box12133_5_gram191_leftRows.map Grid.ofRows
private theorem box12133_5_gram191_left_eq : splitChild? row12133Orientation.signs box12133_5_gram191_run0 0 0 1 10 (135871644451701) false = box12133_5_gram191_left := by decide +kernel

private def box12133_5_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram191_run0 0 0 1 10 (135871644451701) true).map Grid.toRows)
private def box12133_5_gram191_right : Option (Grid 12) := box12133_5_gram191_rightRows.map Grid.ofRows
private theorem box12133_5_gram191_right_eq : splitChild? row12133Orientation.signs box12133_5_gram191_run0 0 0 1 10 (135871644451701) true = box12133_5_gram191_right := by decide +kernel

private def box12133_5_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram191_left.bind (run row12133Orientation.signs 1 0xa041))).map Grid.toRows)
private def box12133_5_gram192_run0 : Option (Grid 12) := box12133_5_gram192_run0Rows.map Grid.ofRows
private theorem box12133_5_gram192_run0_eq : (box12133_5_gram191_left.bind (run row12133Orientation.signs 1 0xa041)) = box12133_5_gram192_run0 := by decide +kernel

private theorem box12133_5_gram192_run : box12133_5_gram191_left.bind (run row12133Orientation.signs 1 0xa041) = box12133_5_gram192_run0 :=
  box12133_5_gram192_run0_eq

private def box12133_5_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram192_run0 0 0 1 8 (46320131791667) false).map Grid.toRows)
private def box12133_5_gram192_left : Option (Grid 12) := box12133_5_gram192_leftRows.map Grid.ofRows
private theorem box12133_5_gram192_left_eq : splitChild? row12133Orientation.signs box12133_5_gram192_run0 0 0 1 8 (46320131791667) false = box12133_5_gram192_left := by decide +kernel

private def box12133_5_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram192_run0 0 0 1 8 (46320131791667) true).map Grid.toRows)
private def box12133_5_gram192_right : Option (Grid 12) := box12133_5_gram192_rightRows.map Grid.ofRows
private theorem box12133_5_gram192_right_eq : splitChild? row12133Orientation.signs box12133_5_gram192_run0 0 0 1 8 (46320131791667) true = box12133_5_gram192_right := by decide +kernel

private def box12133_5_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram192_left.bind (run row12133Orientation.signs 19 0x40b3b062b2712130431032106084b7814081867121a06120b18361834381a081a84180418731))).map Grid.toRows)
private def box12133_5_gram193_run0 : Option (Grid 12) := box12133_5_gram193_run0Rows.map Grid.ofRows
private theorem box12133_5_gram193_run0_eq : (box12133_5_gram192_left.bind (run row12133Orientation.signs 19 0x40b3b062b2712130431032106084b7814081867121a06120b18361834381a081a84180418731)) = box12133_5_gram193_run0 := by decide +kernel

private theorem box12133_5_gram193_run : box12133_5_gram192_left.bind (run row12133Orientation.signs 19 0x40b3b062b2712130431032106084b7814081867121a06120b18361834381a081a84180418731) = box12133_5_gram193_run0 :=
  box12133_5_gram193_run0_eq

def box12133_5_gram193 : Tree 12 := .close 19 0x40b3b062b2712130431032106084b7814081867121a06120b18361834381a081a84180418731
private theorem box12133_5_gram193_checked : box12133_5_gram193.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram192_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram193_run (by decide +kernel)

private def box12133_5_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram192_right.bind (run row12133Orientation.signs 32 0xba21a2b02130321021baa285b184b084a0b2b062b2a0b480ba408295b062b2a192a12130ba85a2856084b58082403240642050a942a0ba40a940a84092a46084ba818671a04190416420612043104210b1989184b0844081a84187318031))).map Grid.toRows)
private def box12133_5_gram194_run0 : Option (Grid 12) := box12133_5_gram194_run0Rows.map Grid.ofRows
private theorem box12133_5_gram194_run0_eq : (box12133_5_gram192_right.bind (run row12133Orientation.signs 32 0xba21a2b02130321021baa285b184b084a0b2b062b2a0b480ba408295b062b2a192a12130ba85a2856084b58082403240642050a942a0ba40a940a84092a46084ba818671a04190416420612043104210b1989184b0844081a84187318031)) = box12133_5_gram194_run0 := by decide +kernel

private def box12133_5_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram194_run0.bind (run row12133Orientation.signs 15 0xba21a2b02130321021baa285b184b084a0b2b062b2a0b480ba408295b062))).map Grid.toRows)
private def box12133_5_gram194_run32 : Option (Grid 12) := box12133_5_gram194_run32Rows.map Grid.ofRows
private theorem box12133_5_gram194_run32_eq : (box12133_5_gram194_run0.bind (run row12133Orientation.signs 15 0xba21a2b02130321021baa285b184b084a0b2b062b2a0b480ba408295b062)) = box12133_5_gram194_run32 := by decide +kernel

private theorem box12133_5_gram194_run : box12133_5_gram192_right.bind (run row12133Orientation.signs 47 0xba21a2b02130321021baa285b184b084a0b2b062b2a0b480ba408295b062b2a192a12130ba85a2856084b58082403240642050a942a0ba40a940a84092a46084ba818671a04190416420612043104210b1989184b0844081a84187318031) = box12133_5_gram194_run32 :=
  run_from_eq row12133Orientation.signs 32 15 0xba21a2b02130321021baa285b184b084a0b2b062b2a0b480ba408295b062b2a192a12130ba85a2856084b58082403240642050a942a0ba40a940a84092a46084ba818671a04190416420612043104210b1989184b0844081a84187318031 box12133_5_gram194_run0_eq (box12133_5_gram194_run32_eq)

def box12133_5_gram194 : Tree 12 := .close 47 0xba21a2b02130321021baa285b184b084a0b2b062b2a0b480ba408295b062b2a192a12130ba85a2856084b58082403240642050a942a0ba40a940a84092a46084ba818671a04190416420612043104210b1989184b0844081a84187318031
private theorem box12133_5_gram194_checked : box12133_5_gram194.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram192_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram194_run (by decide +kernel)

def box12133_5_gram192 : Tree 12 := .split 1 0xa041 1 8 (46320131791667) box12133_5_gram193 box12133_5_gram194
private theorem box12133_5_gram192_checked : box12133_5_gram192.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram191_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram192_run box12133_5_gram192_left_eq box12133_5_gram192_right_eq box12133_5_gram193_checked box12133_5_gram194_checked

private def box12133_5_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram191_right.bind (run row12133Orientation.signs 7 0xa94050989041a840b19891a4a041))).map Grid.toRows)
private def box12133_5_gram195_run0 : Option (Grid 12) := box12133_5_gram195_run0Rows.map Grid.ofRows
private theorem box12133_5_gram195_run0_eq : (box12133_5_gram191_right.bind (run row12133Orientation.signs 7 0xa94050989041a840b19891a4a041)) = box12133_5_gram195_run0 := by decide +kernel

private theorem box12133_5_gram195_run : box12133_5_gram191_right.bind (run row12133Orientation.signs 7 0xa94050989041a840b19891a4a041) = box12133_5_gram195_run0 :=
  box12133_5_gram195_run0_eq

private def box12133_5_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram195_run0 0 0 1 8 (46320131791667) false).map Grid.toRows)
private def box12133_5_gram195_left : Option (Grid 12) := box12133_5_gram195_leftRows.map Grid.ofRows
private theorem box12133_5_gram195_left_eq : splitChild? row12133Orientation.signs box12133_5_gram195_run0 0 0 1 8 (46320131791667) false = box12133_5_gram195_left := by decide +kernel

private def box12133_5_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram195_run0 0 0 1 8 (46320131791667) true).map Grid.toRows)
private def box12133_5_gram195_right : Option (Grid 12) := box12133_5_gram195_rightRows.map Grid.ofRows
private theorem box12133_5_gram195_right_eq : splitChild? row12133Orientation.signs box12133_5_gram195_run0 0 0 1 8 (46320131791667) true = box12133_5_gram195_right := by decide +kernel

private def box12133_5_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram195_left.bind (run row12133Orientation.signs 32 0x40b3b0626052b2a1b4a0a250ba4050a9b4985098a095ba859084608490418431b580a940a84064204310421050a9b076b0849084b183ba81b7814381a08170814081867180418731))).map Grid.toRows)
private def box12133_5_gram196_run0 : Option (Grid 12) := box12133_5_gram196_run0Rows.map Grid.ofRows
private theorem box12133_5_gram196_run0_eq : (box12133_5_gram195_left.bind (run row12133Orientation.signs 32 0x40b3b0626052b2a1b4a0a250ba4050a9b4985098a095ba859084608490418431b580a940a84064204310421050a9b076b0849084b183ba81b7814381a08170814081867180418731)) = box12133_5_gram196_run0 := by decide +kernel

private def box12133_5_gram196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram196_run0.bind (run row12133Orientation.signs 4 0x40b3b0626052b2a1))).map Grid.toRows)
private def box12133_5_gram196_run32 : Option (Grid 12) := box12133_5_gram196_run32Rows.map Grid.ofRows
private theorem box12133_5_gram196_run32_eq : (box12133_5_gram196_run0.bind (run row12133Orientation.signs 4 0x40b3b0626052b2a1)) = box12133_5_gram196_run32 := by decide +kernel

private theorem box12133_5_gram196_run : box12133_5_gram195_left.bind (run row12133Orientation.signs 36 0x40b3b0626052b2a1b4a0a250ba4050a9b4985098a095ba859084608490418431b580a940a84064204310421050a9b076b0849084b183ba81b7814381a08170814081867180418731) = box12133_5_gram196_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0x40b3b0626052b2a1b4a0a250ba4050a9b4985098a095ba859084608490418431b580a940a84064204310421050a9b076b0849084b183ba81b7814381a08170814081867180418731 box12133_5_gram196_run0_eq (box12133_5_gram196_run32_eq)

def box12133_5_gram196 : Tree 12 := .close 36 0x40b3b0626052b2a1b4a0a250ba4050a9b4985098a095ba859084608490418431b580a940a84064204310421050a9b076b0849084b183ba81b7814381a08170814081867180418731
private theorem box12133_5_gram196_checked : box12133_5_gram196.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram195_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram196_run (by decide +kernel)

private def box12133_5_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram195_right.bind (run row12133Orientation.signs 32 0xa052a2b0b2a0ba40b0a950a990a5a095ba85a285b062b2a1ba81b580a250a940a840824050a942a590a5a095ba856084867187315490b580a940a8406420612050a95098a0419041a9404210b198b084908440818031))).map Grid.toRows)
private def box12133_5_gram197_run0 : Option (Grid 12) := box12133_5_gram197_run0Rows.map Grid.ofRows
private theorem box12133_5_gram197_run0_eq : (box12133_5_gram195_right.bind (run row12133Orientation.signs 32 0xa052a2b0b2a0ba40b0a950a990a5a095ba85a285b062b2a1ba81b580a250a940a840824050a942a590a5a095ba856084867187315490b580a940a8406420612050a95098a0419041a9404210b198b084908440818031)) = box12133_5_gram197_run0 := by decide +kernel

private def box12133_5_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram197_run0.bind (run row12133Orientation.signs 11 0xa052a2b0b2a0ba40b0a950a990a5a095ba85a285b062))).map Grid.toRows)
private def box12133_5_gram197_run32 : Option (Grid 12) := box12133_5_gram197_run32Rows.map Grid.ofRows
private theorem box12133_5_gram197_run32_eq : (box12133_5_gram197_run0.bind (run row12133Orientation.signs 11 0xa052a2b0b2a0ba40b0a950a990a5a095ba85a285b062)) = box12133_5_gram197_run32 := by decide +kernel

private theorem box12133_5_gram197_run : box12133_5_gram195_right.bind (run row12133Orientation.signs 43 0xa052a2b0b2a0ba40b0a950a990a5a095ba85a285b062b2a1ba81b580a250a940a840824050a942a590a5a095ba856084867187315490b580a940a8406420612050a95098a0419041a9404210b198b084908440818031) = box12133_5_gram197_run32 :=
  run_from_eq row12133Orientation.signs 32 11 0xa052a2b0b2a0ba40b0a950a990a5a095ba85a285b062b2a1ba81b580a250a940a840824050a942a590a5a095ba856084867187315490b580a940a8406420612050a95098a0419041a9404210b198b084908440818031 box12133_5_gram197_run0_eq (box12133_5_gram197_run32_eq)

def box12133_5_gram197 : Tree 12 := .close 43 0xa052a2b0b2a0ba40b0a950a990a5a095ba85a285b062b2a1ba81b580a250a940a840824050a942a590a5a095ba856084867187315490b580a940a8406420612050a95098a0419041a9404210b198b084908440818031
private theorem box12133_5_gram197_checked : box12133_5_gram197.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram195_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram197_run (by decide +kernel)

def box12133_5_gram195 : Tree 12 := .split 7 0xa94050989041a840b19891a4a041 1 8 (46320131791667) box12133_5_gram196 box12133_5_gram197
private theorem box12133_5_gram195_checked : box12133_5_gram195.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram191_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram195_run box12133_5_gram195_left_eq box12133_5_gram195_right_eq box12133_5_gram196_checked box12133_5_gram197_checked

def box12133_5_gram191 : Tree 12 := .split 5 0xb498a98490844081a841 1 10 (135871644451701) box12133_5_gram192 box12133_5_gram195
private theorem box12133_5_gram191_checked : box12133_5_gram191.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram190_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram191_run box12133_5_gram191_left_eq box12133_5_gram191_right_eq box12133_5_gram192_checked box12133_5_gram195_checked

private def box12133_5_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram190_right.bind (run row12133Orientation.signs 26 0xb062b27121b0b076b084608486718041703140316120431064a771b361b37483b7314031431064b9b498b1989184438170814081))).map Grid.toRows)
private def box12133_5_gram198_run0 : Option (Grid 12) := box12133_5_gram198_run0Rows.map Grid.ofRows
private theorem box12133_5_gram198_run0_eq : (box12133_5_gram190_right.bind (run row12133Orientation.signs 26 0xb062b27121b0b076b084608486718041703140316120431064a771b361b37483b7314031431064b9b498b1989184438170814081)) = box12133_5_gram198_run0 := by decide +kernel

private theorem box12133_5_gram198_run : box12133_5_gram190_right.bind (run row12133Orientation.signs 26 0xb062b27121b0b076b084608486718041703140316120431064a771b361b37483b7314031431064b9b498b1989184438170814081) = box12133_5_gram198_run0 :=
  box12133_5_gram198_run0_eq

def box12133_5_gram198 : Tree 12 := .close 26 0xb062b27121b0b076b084608486718041703140316120431064a771b361b37483b7314031431064b9b498b1989184438170814081
private theorem box12133_5_gram198_checked : box12133_5_gram198.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram190_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram198_run (by decide +kernel)

def box12133_5_gram190 : Tree 12 := .split 4 0x96b8867161838731 4 8 (57880218239892) box12133_5_gram191 box12133_5_gram198
private theorem box12133_5_gram190_checked : box12133_5_gram190.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram189_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram190_run box12133_5_gram190_left_eq box12133_5_gram190_right_eq box12133_5_gram191_checked box12133_5_gram198_checked

private def box12133_5_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram189_right.bind (run row12133Orientation.signs 3 0x904140818031))).map Grid.toRows)
private def box12133_5_gram199_run0 : Option (Grid 12) := box12133_5_gram199_run0Rows.map Grid.ofRows
private theorem box12133_5_gram199_run0_eq : (box12133_5_gram189_right.bind (run row12133Orientation.signs 3 0x904140818031)) = box12133_5_gram199_run0 := by decide +kernel

private theorem box12133_5_gram199_run : box12133_5_gram189_right.bind (run row12133Orientation.signs 3 0x904140818031) = box12133_5_gram199_run0 :=
  box12133_5_gram199_run0_eq

private def box12133_5_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram199_run0 0 0 4 8 (57880218239892) false).map Grid.toRows)
private def box12133_5_gram199_left : Option (Grid 12) := box12133_5_gram199_leftRows.map Grid.ofRows
private theorem box12133_5_gram199_left_eq : splitChild? row12133Orientation.signs box12133_5_gram199_run0 0 0 4 8 (57880218239892) false = box12133_5_gram199_left := by decide +kernel

private def box12133_5_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram199_run0 0 0 4 8 (57880218239892) true).map Grid.toRows)
private def box12133_5_gram199_right : Option (Grid 12) := box12133_5_gram199_rightRows.map Grid.ofRows
private theorem box12133_5_gram199_right_eq : splitChild? row12133Orientation.signs box12133_5_gram199_run0 0 0 4 8 (57880218239892) true = box12133_5_gram199_right := by decide +kernel

private def box12133_5_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram199_left.bind (run row12133Orientation.signs 2 0xb4989184))).map Grid.toRows)
private def box12133_5_gram200_run0 : Option (Grid 12) := box12133_5_gram200_run0Rows.map Grid.ofRows
private theorem box12133_5_gram200_run0_eq : (box12133_5_gram199_left.bind (run row12133Orientation.signs 2 0xb4989184)) = box12133_5_gram200_run0 := by decide +kernel

private theorem box12133_5_gram200_run : box12133_5_gram199_left.bind (run row12133Orientation.signs 2 0xb4989184) = box12133_5_gram200_run0 :=
  box12133_5_gram200_run0_eq

private def box12133_5_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram200_run0 0 0 1 10 (135871644451701) false).map Grid.toRows)
private def box12133_5_gram200_left : Option (Grid 12) := box12133_5_gram200_leftRows.map Grid.ofRows
private theorem box12133_5_gram200_left_eq : splitChild? row12133Orientation.signs box12133_5_gram200_run0 0 0 1 10 (135871644451701) false = box12133_5_gram200_left := by decide +kernel

private def box12133_5_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram200_run0 0 0 1 10 (135871644451701) true).map Grid.toRows)
private def box12133_5_gram200_right : Option (Grid 12) := box12133_5_gram200_rightRows.map Grid.ofRows
private theorem box12133_5_gram200_right_eq : splitChild? row12133Orientation.signs box12133_5_gram200_run0 0 0 1 10 (135871644451701) true = box12133_5_gram200_right := by decide +kernel

private def box12133_5_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram200_left.bind (run row12133Orientation.signs 1 0xa941))).map Grid.toRows)
private def box12133_5_gram201_run0 : Option (Grid 12) := box12133_5_gram201_run0Rows.map Grid.ofRows
private theorem box12133_5_gram201_run0_eq : (box12133_5_gram200_left.bind (run row12133Orientation.signs 1 0xa941)) = box12133_5_gram201_run0 := by decide +kernel

private theorem box12133_5_gram201_run : box12133_5_gram200_left.bind (run row12133Orientation.signs 1 0xa941) = box12133_5_gram201_run0 :=
  box12133_5_gram201_run0_eq

private def box12133_5_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram201_run0 0 0 1 8 (91944236588365) false).map Grid.toRows)
private def box12133_5_gram201_left : Option (Grid 12) := box12133_5_gram201_leftRows.map Grid.ofRows
private theorem box12133_5_gram201_left_eq : splitChild? row12133Orientation.signs box12133_5_gram201_run0 0 0 1 8 (91944236588365) false = box12133_5_gram201_left := by decide +kernel

private def box12133_5_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram201_run0 0 0 1 8 (91944236588365) true).map Grid.toRows)
private def box12133_5_gram201_right : Option (Grid 12) := box12133_5_gram201_rightRows.map Grid.ofRows
private theorem box12133_5_gram201_right_eq : splitChild? row12133Orientation.signs box12133_5_gram201_run0 0 0 1 8 (91944236588365) true = box12133_5_gram201_right := by decide +kernel

private def box12133_5_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram201_left.bind (run row12133Orientation.signs 11 0xa940a041b5804210b1985098b0849084908140818031))).map Grid.toRows)
private def box12133_5_gram202_run0 : Option (Grid 12) := box12133_5_gram202_run0Rows.map Grid.ofRows
private theorem box12133_5_gram202_run0_eq : (box12133_5_gram201_left.bind (run row12133Orientation.signs 11 0xa940a041b5804210b1985098b0849084908140818031)) = box12133_5_gram202_run0 := by decide +kernel

private theorem box12133_5_gram202_run : box12133_5_gram201_left.bind (run row12133Orientation.signs 11 0xa940a041b5804210b1985098b0849084908140818031) = box12133_5_gram202_run0 :=
  box12133_5_gram202_run0_eq

private def box12133_5_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram202_run0 0 0 4 8 (38431886238789) false).map Grid.toRows)
private def box12133_5_gram202_left : Option (Grid 12) := box12133_5_gram202_leftRows.map Grid.ofRows
private theorem box12133_5_gram202_left_eq : splitChild? row12133Orientation.signs box12133_5_gram202_run0 0 0 4 8 (38431886238789) false = box12133_5_gram202_left := by decide +kernel

private def box12133_5_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram202_run0 0 0 4 8 (38431886238789) true).map Grid.toRows)
private def box12133_5_gram202_right : Option (Grid 12) := box12133_5_gram202_rightRows.map Grid.ofRows
private theorem box12133_5_gram202_right_eq : splitChild? row12133Orientation.signs box12133_5_gram202_run0 0 0 4 8 (38431886238789) true = box12133_5_gram202_right := by decide +kernel

private def box12133_5_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram202_left.bind (run row12133Orientation.signs 32 0x321032ba21baba85a285b580a8408240213050a942a5a940324054b842a5a095b084a341b580a94050a954b8b498b198b09882a5a98491849084ba814381a841))).map Grid.toRows)
private def box12133_5_gram203_run0 : Option (Grid 12) := box12133_5_gram203_run0Rows.map Grid.ofRows
private theorem box12133_5_gram203_run0_eq : (box12133_5_gram202_left.bind (run row12133Orientation.signs 32 0x321032ba21baba85a285b580a8408240213050a942a5a940324054b842a5a095b084a341b580a94050a954b8b498b198b09882a5a98491849084ba814381a841)) = box12133_5_gram203_run0 := by decide +kernel

private theorem box12133_5_gram203_run : box12133_5_gram202_left.bind (run row12133Orientation.signs 32 0x321032ba21baba85a285b580a8408240213050a942a5a940324054b842a5a095b084a341b580a94050a954b8b498b198b09882a5a98491849084ba814381a841) = box12133_5_gram203_run0 :=
  box12133_5_gram203_run0_eq

def box12133_5_gram203 : Tree 12 := .close 32 0x321032ba21baba85a285b580a8408240213050a942a5a940324054b842a5a095b084a341b580a94050a954b8b498b198b09882a5a98491849084ba814381a841
private theorem box12133_5_gram203_checked : box12133_5_gram203.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram202_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram203_run (by decide +kernel)

private def box12133_5_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram202_right.bind (run row12133Orientation.signs 21 0x40b8b052b5a1b2a15180ba40514050a954b8b498b1985098ba85a2859184b0849084ba814081a841a840))).map Grid.toRows)
private def box12133_5_gram204_run0 : Option (Grid 12) := box12133_5_gram204_run0Rows.map Grid.ofRows
private theorem box12133_5_gram204_run0_eq : (box12133_5_gram202_right.bind (run row12133Orientation.signs 21 0x40b8b052b5a1b2a15180ba40514050a954b8b498b1985098ba85a2859184b0849084ba814081a841a840)) = box12133_5_gram204_run0 := by decide +kernel

private theorem box12133_5_gram204_run : box12133_5_gram202_right.bind (run row12133Orientation.signs 21 0x40b8b052b5a1b2a15180ba40514050a954b8b498b1985098ba85a2859184b0849084ba814081a841a840) = box12133_5_gram204_run0 :=
  box12133_5_gram204_run0_eq

def box12133_5_gram204 : Tree 12 := .close 21 0x40b8b052b5a1b2a15180ba40514050a954b8b498b1985098ba85a2859184b0849084ba814081a841a840
private theorem box12133_5_gram204_checked : box12133_5_gram204.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram202_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram204_run (by decide +kernel)

def box12133_5_gram202 : Tree 12 := .split 11 0xa940a041b5804210b1985098b0849084908140818031 4 8 (38431886238789) box12133_5_gram203 box12133_5_gram204
private theorem box12133_5_gram202_checked : box12133_5_gram202.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram201_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram202_run box12133_5_gram202_left_eq box12133_5_gram202_right_eq box12133_5_gram203_checked box12133_5_gram204_checked

private def box12133_5_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram201_right.bind (run row12133Orientation.signs 2 0x90818031))).map Grid.toRows)
private def box12133_5_gram205_run0 : Option (Grid 12) := box12133_5_gram205_run0Rows.map Grid.ofRows
private theorem box12133_5_gram205_run0_eq : (box12133_5_gram201_right.bind (run row12133Orientation.signs 2 0x90818031)) = box12133_5_gram205_run0 := by decide +kernel

private theorem box12133_5_gram205_run : box12133_5_gram201_right.bind (run row12133Orientation.signs 2 0x90818031) = box12133_5_gram205_run0 :=
  box12133_5_gram205_run0_eq

private def box12133_5_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram205_run0 0 0 4 8 (38431886238789) false).map Grid.toRows)
private def box12133_5_gram205_left : Option (Grid 12) := box12133_5_gram205_leftRows.map Grid.ofRows
private theorem box12133_5_gram205_left_eq : splitChild? row12133Orientation.signs box12133_5_gram205_run0 0 0 4 8 (38431886238789) false = box12133_5_gram205_left := by decide +kernel

private def box12133_5_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram205_run0 0 0 4 8 (38431886238789) true).map Grid.toRows)
private def box12133_5_gram205_right : Option (Grid 12) := box12133_5_gram205_rightRows.map Grid.ofRows
private theorem box12133_5_gram205_right_eq : splitChild? row12133Orientation.signs box12133_5_gram205_run0 0 0 4 8 (38431886238789) true = box12133_5_gram205_right := by decide +kernel

private def box12133_5_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram205_left.bind (run row12133Orientation.signs 11 0x108551a454b8b58151a951a4a941b4985498b1989184))).map Grid.toRows)
private def box12133_5_gram206_run0 : Option (Grid 12) := box12133_5_gram206_run0Rows.map Grid.ofRows
private theorem box12133_5_gram206_run0_eq : (box12133_5_gram205_left.bind (run row12133Orientation.signs 11 0x108551a454b8b58151a951a4a941b4985498b1989184)) = box12133_5_gram206_run0 := by decide +kernel

private theorem box12133_5_gram206_run : box12133_5_gram205_left.bind (run row12133Orientation.signs 11 0x108551a454b8b58151a951a4a941b4985498b1989184) = box12133_5_gram206_run0 :=
  box12133_5_gram206_run0_eq

def box12133_5_gram206 : Tree 12 := .close 11 0x108551a454b8b58151a951a4a941b4985498b1989184
private theorem box12133_5_gram206_checked : box12133_5_gram206.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram205_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram206_run (by decide +kernel)

private def box12133_5_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram205_right.bind (run row12133Orientation.signs 12 0xb052b580b28050a9b084a941a041b4985098918490844081))).map Grid.toRows)
private def box12133_5_gram207_run0 : Option (Grid 12) := box12133_5_gram207_run0Rows.map Grid.ofRows
private theorem box12133_5_gram207_run0_eq : (box12133_5_gram205_right.bind (run row12133Orientation.signs 12 0xb052b580b28050a9b084a941a041b4985098918490844081)) = box12133_5_gram207_run0 := by decide +kernel

private theorem box12133_5_gram207_run : box12133_5_gram205_right.bind (run row12133Orientation.signs 12 0xb052b580b28050a9b084a941a041b4985098918490844081) = box12133_5_gram207_run0 :=
  box12133_5_gram207_run0_eq

def box12133_5_gram207 : Tree 12 := .close 12 0xb052b580b28050a9b084a941a041b4985098918490844081
private theorem box12133_5_gram207_checked : box12133_5_gram207.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram205_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram207_run (by decide +kernel)

def box12133_5_gram205 : Tree 12 := .split 2 0x90818031 4 8 (38431886238789) box12133_5_gram206 box12133_5_gram207
private theorem box12133_5_gram205_checked : box12133_5_gram205.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram201_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram205_run box12133_5_gram205_left_eq box12133_5_gram205_right_eq box12133_5_gram206_checked box12133_5_gram207_checked

def box12133_5_gram201 : Tree 12 := .split 1 0xa941 1 8 (91944236588365) box12133_5_gram202 box12133_5_gram205
private theorem box12133_5_gram201_checked : box12133_5_gram201.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram200_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram201_run box12133_5_gram201_left_eq box12133_5_gram201_right_eq box12133_5_gram202_checked box12133_5_gram205_checked

private def box12133_5_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram200_right.bind (run row12133Orientation.signs 2 0xa94191a4))).map Grid.toRows)
private def box12133_5_gram208_run0 : Option (Grid 12) := box12133_5_gram208_run0Rows.map Grid.ofRows
private theorem box12133_5_gram208_run0_eq : (box12133_5_gram200_right.bind (run row12133Orientation.signs 2 0xa94191a4)) = box12133_5_gram208_run0 := by decide +kernel

private theorem box12133_5_gram208_run : box12133_5_gram200_right.bind (run row12133Orientation.signs 2 0xa94191a4) = box12133_5_gram208_run0 :=
  box12133_5_gram208_run0_eq

private def box12133_5_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram208_run0 0 0 1 8 (91944236588365) false).map Grid.toRows)
private def box12133_5_gram208_left : Option (Grid 12) := box12133_5_gram208_leftRows.map Grid.ofRows
private theorem box12133_5_gram208_left_eq : splitChild? row12133Orientation.signs box12133_5_gram208_run0 0 0 1 8 (91944236588365) false = box12133_5_gram208_left := by decide +kernel

private def box12133_5_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram208_run0 0 0 1 8 (91944236588365) true).map Grid.toRows)
private def box12133_5_gram208_right : Option (Grid 12) := box12133_5_gram208_rightRows.map Grid.ofRows
private theorem box12133_5_gram208_right_eq : splitChild? row12133Orientation.signs box12133_5_gram208_run0 0 0 1 8 (91944236588365) true = box12133_5_gram208_right := by decide +kernel

private def box12133_5_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram208_left.bind (run row12133Orientation.signs 26 0xba20b09890a5a095ba85b285a285b052b581a051824050a942a551a450a4ba81a04154904210b1985098908490814081a8418031))).map Grid.toRows)
private def box12133_5_gram209_run0 : Option (Grid 12) := box12133_5_gram209_run0Rows.map Grid.ofRows
private theorem box12133_5_gram209_run0_eq : (box12133_5_gram208_left.bind (run row12133Orientation.signs 26 0xba20b09890a5a095ba85b285a285b052b581a051824050a942a551a450a4ba81a04154904210b1985098908490814081a8418031)) = box12133_5_gram209_run0 := by decide +kernel

private theorem box12133_5_gram209_run : box12133_5_gram208_left.bind (run row12133Orientation.signs 26 0xba20b09890a5a095ba85b285a285b052b581a051824050a942a551a450a4ba81a04154904210b1985098908490814081a8418031) = box12133_5_gram209_run0 :=
  box12133_5_gram209_run0_eq

def box12133_5_gram209 : Tree 12 := .close 26 0xba20b09890a5a095ba85b285a285b052b581a051824050a942a551a450a4ba81a04154904210b1985098908490814081a8418031
private theorem box12133_5_gram209_checked : box12133_5_gram209.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram208_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram209_run (by decide +kernel)

private def box12133_5_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram208_right.bind (run row12133Orientation.signs 24 0xb052b2a1ba81b5815081a25151a951b8b19891a5ba8551a4a941b580548051b8b19850989184b08490814081a8418031))).map Grid.toRows)
private def box12133_5_gram210_run0 : Option (Grid 12) := box12133_5_gram210_run0Rows.map Grid.ofRows
private theorem box12133_5_gram210_run0_eq : (box12133_5_gram208_right.bind (run row12133Orientation.signs 24 0xb052b2a1ba81b5815081a25151a951b8b19891a5ba8551a4a941b580548051b8b19850989184b08490814081a8418031)) = box12133_5_gram210_run0 := by decide +kernel

private theorem box12133_5_gram210_run : box12133_5_gram208_right.bind (run row12133Orientation.signs 24 0xb052b2a1ba81b5815081a25151a951b8b19891a5ba8551a4a941b580548051b8b19850989184b08490814081a8418031) = box12133_5_gram210_run0 :=
  box12133_5_gram210_run0_eq

def box12133_5_gram210 : Tree 12 := .close 24 0xb052b2a1ba81b5815081a25151a951b8b19891a5ba8551a4a941b580548051b8b19850989184b08490814081a8418031
private theorem box12133_5_gram210_checked : box12133_5_gram210.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram208_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram210_run (by decide +kernel)

def box12133_5_gram208 : Tree 12 := .split 2 0xa94191a4 1 8 (91944236588365) box12133_5_gram209 box12133_5_gram210
private theorem box12133_5_gram208_checked : box12133_5_gram208.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram200_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram208_run box12133_5_gram208_left_eq box12133_5_gram208_right_eq box12133_5_gram209_checked box12133_5_gram210_checked

def box12133_5_gram200 : Tree 12 := .split 2 0xb4989184 1 10 (135871644451701) box12133_5_gram201 box12133_5_gram208
private theorem box12133_5_gram200_checked : box12133_5_gram200.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram199_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram200_run box12133_5_gram200_left_eq box12133_5_gram200_right_eq box12133_5_gram201_checked box12133_5_gram208_checked

private def box12133_5_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram199_right.bind (run row12133Orientation.signs 14 0x54b8ba85b580a8405098b0849084a0419041b498b19891844081a841))).map Grid.toRows)
private def box12133_5_gram211_run0 : Option (Grid 12) := box12133_5_gram211_run0Rows.map Grid.ofRows
private theorem box12133_5_gram211_run0_eq : (box12133_5_gram199_right.bind (run row12133Orientation.signs 14 0x54b8ba85b580a8405098b0849084a0419041b498b19891844081a841)) = box12133_5_gram211_run0 := by decide +kernel

private theorem box12133_5_gram211_run : box12133_5_gram199_right.bind (run row12133Orientation.signs 14 0x54b8ba85b580a8405098b0849084a0419041b498b19891844081a841) = box12133_5_gram211_run0 :=
  box12133_5_gram211_run0_eq

private def box12133_5_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram211_run0 0 0 1 10 (135871644451701) false).map Grid.toRows)
private def box12133_5_gram211_left : Option (Grid 12) := box12133_5_gram211_leftRows.map Grid.ofRows
private theorem box12133_5_gram211_left_eq : splitChild? row12133Orientation.signs box12133_5_gram211_run0 0 0 1 10 (135871644451701) false = box12133_5_gram211_left := by decide +kernel

private def box12133_5_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram211_run0 0 0 1 10 (135871644451701) true).map Grid.toRows)
private def box12133_5_gram211_right : Option (Grid 12) := box12133_5_gram211_rightRows.map Grid.ofRows
private theorem box12133_5_gram211_right_eq : splitChild? row12133Orientation.signs box12133_5_gram211_run0 0 0 1 10 (135871644451701) true = box12133_5_gram211_right := by decide +kernel

private def box12133_5_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram211_left.bind (run row12133Orientation.signs 6 0xba41ba81b1a4ba85ba84a841))).map Grid.toRows)
private def box12133_5_gram212_run0 : Option (Grid 12) := box12133_5_gram212_run0Rows.map Grid.ofRows
private theorem box12133_5_gram212_run0_eq : (box12133_5_gram211_left.bind (run row12133Orientation.signs 6 0xba41ba81b1a4ba85ba84a841)) = box12133_5_gram212_run0 := by decide +kernel

private theorem box12133_5_gram212_run : box12133_5_gram211_left.bind (run row12133Orientation.signs 6 0xba41ba81b1a4ba85ba84a841) = box12133_5_gram212_run0 :=
  box12133_5_gram212_run0_eq

private def box12133_5_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram212_run0 0 0 1 8 (91944236588365) false).map Grid.toRows)
private def box12133_5_gram212_left : Option (Grid 12) := box12133_5_gram212_leftRows.map Grid.ofRows
private theorem box12133_5_gram212_left_eq : splitChild? row12133Orientation.signs box12133_5_gram212_run0 0 0 1 8 (91944236588365) false = box12133_5_gram212_left := by decide +kernel

private def box12133_5_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram212_run0 0 0 1 8 (91944236588365) true).map Grid.toRows)
private def box12133_5_gram212_right : Option (Grid 12) := box12133_5_gram212_rightRows.map Grid.ofRows
private theorem box12133_5_gram212_right_eq : splitChild? row12133Orientation.signs box12133_5_gram212_run0 0 0 1 8 (91944236588365) true = box12133_5_gram212_right := by decide +kernel

private def box12133_5_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram212_left.bind (run row12133Orientation.signs 18 0x54a054b8b5985098a085905454a0b580958054805098a0b4b0849084a0814081a8418031))).map Grid.toRows)
private def box12133_5_gram213_run0 : Option (Grid 12) := box12133_5_gram213_run0Rows.map Grid.ofRows
private theorem box12133_5_gram213_run0_eq : (box12133_5_gram212_left.bind (run row12133Orientation.signs 18 0x54a054b8b5985098a085905454a0b580958054805098a0b4b0849084a0814081a8418031)) = box12133_5_gram213_run0 := by decide +kernel

private theorem box12133_5_gram213_run : box12133_5_gram212_left.bind (run row12133Orientation.signs 18 0x54a054b8b5985098a085905454a0b580958054805098a0b4b0849084a0814081a8418031) = box12133_5_gram213_run0 :=
  box12133_5_gram213_run0_eq

def box12133_5_gram213 : Tree 12 := .close 18 0x54a054b8b5985098a085905454a0b580958054805098a0b4b0849084a0814081a8418031
private theorem box12133_5_gram213_checked : box12133_5_gram213.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram212_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram213_run (by decide +kernel)

private def box12133_5_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram212_right.bind (run row12133Orientation.signs 10 0x108551a454b8b598b5809580b084908440818031))).map Grid.toRows)
private def box12133_5_gram214_run0 : Option (Grid 12) := box12133_5_gram214_run0Rows.map Grid.ofRows
private theorem box12133_5_gram214_run0_eq : (box12133_5_gram212_right.bind (run row12133Orientation.signs 10 0x108551a454b8b598b5809580b084908440818031)) = box12133_5_gram214_run0 := by decide +kernel

private theorem box12133_5_gram214_run : box12133_5_gram212_right.bind (run row12133Orientation.signs 10 0x108551a454b8b598b5809580b084908440818031) = box12133_5_gram214_run0 :=
  box12133_5_gram214_run0_eq

def box12133_5_gram214 : Tree 12 := .close 10 0x108551a454b8b598b5809580b084908440818031
private theorem box12133_5_gram214_checked : box12133_5_gram214.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram212_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram214_run (by decide +kernel)

def box12133_5_gram212 : Tree 12 := .split 6 0xba41ba81b1a4ba85ba84a841 1 8 (91944236588365) box12133_5_gram213 box12133_5_gram214
private theorem box12133_5_gram212_checked : box12133_5_gram212.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram211_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram212_run box12133_5_gram212_left_eq box12133_5_gram212_right_eq box12133_5_gram213_checked box12133_5_gram214_checked

private def box12133_5_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram211_right.bind (run row12133Orientation.signs 25 0xa052a2b1a0b1b2a150a1a251ba41b031215051b8ba85b1a451a4b58154b8ba85b1a4b581a840ba85b1a451a4ba81a841a041))).map Grid.toRows)
private def box12133_5_gram215_run0 : Option (Grid 12) := box12133_5_gram215_run0Rows.map Grid.ofRows
private theorem box12133_5_gram215_run0_eq : (box12133_5_gram211_right.bind (run row12133Orientation.signs 25 0xa052a2b1a0b1b2a150a1a251ba41b031215051b8ba85b1a451a4b58154b8ba85b1a4b581a840ba85b1a451a4ba81a841a041)) = box12133_5_gram215_run0 := by decide +kernel

private theorem box12133_5_gram215_run : box12133_5_gram211_right.bind (run row12133Orientation.signs 25 0xa052a2b1a0b1b2a150a1a251ba41b031215051b8ba85b1a451a4b58154b8ba85b1a4b581a840ba85b1a451a4ba81a841a041) = box12133_5_gram215_run0 :=
  box12133_5_gram215_run0_eq

def box12133_5_gram215 : Tree 12 := .close 25 0xa052a2b1a0b1b2a150a1a251ba41b031215051b8ba85b1a451a4b58154b8ba85b1a4b581a840ba85b1a451a4ba81a841a041
private theorem box12133_5_gram215_checked : box12133_5_gram215.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram211_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram215_run (by decide +kernel)

def box12133_5_gram211 : Tree 12 := .split 14 0x54b8ba85b580a8405098b0849084a0419041b498b19891844081a841 1 10 (135871644451701) box12133_5_gram212 box12133_5_gram215
private theorem box12133_5_gram211_checked : box12133_5_gram211.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram199_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram211_run box12133_5_gram211_left_eq box12133_5_gram211_right_eq box12133_5_gram212_checked box12133_5_gram215_checked

def box12133_5_gram199 : Tree 12 := .split 3 0x904140818031 4 8 (57880218239892) box12133_5_gram200 box12133_5_gram211
private theorem box12133_5_gram199_checked : box12133_5_gram199.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram189_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram199_run box12133_5_gram199_left_eq box12133_5_gram199_right_eq box12133_5_gram200_checked box12133_5_gram211_checked

def box12133_5_gram189 : Tree 12 := .split 0 0x0 1 8 (69132184190016) box12133_5_gram190 box12133_5_gram199
private theorem box12133_5_gram189_checked : box12133_5_gram189.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram188_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram189_run box12133_5_gram189_left_eq box12133_5_gram189_right_eq box12133_5_gram190_checked box12133_5_gram199_checked

private def box12133_5_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram188_right.bind (run row12133Orientation.signs 2 0xa041a031))).map Grid.toRows)
private def box12133_5_gram216_run0 : Option (Grid 12) := box12133_5_gram216_run0Rows.map Grid.ofRows
private theorem box12133_5_gram216_run0_eq : (box12133_5_gram188_right.bind (run row12133Orientation.signs 2 0xa041a031)) = box12133_5_gram216_run0 := by decide +kernel

private theorem box12133_5_gram216_run : box12133_5_gram188_right.bind (run row12133Orientation.signs 2 0xa041a031) = box12133_5_gram216_run0 :=
  box12133_5_gram216_run0_eq

private def box12133_5_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram216_run0 0 0 1 8 (69132184190016) false).map Grid.toRows)
private def box12133_5_gram216_left : Option (Grid 12) := box12133_5_gram216_leftRows.map Grid.ofRows
private theorem box12133_5_gram216_left_eq : splitChild? row12133Orientation.signs box12133_5_gram216_run0 0 0 1 8 (69132184190016) false = box12133_5_gram216_left := by decide +kernel

private def box12133_5_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram216_run0 0 0 1 8 (69132184190016) true).map Grid.toRows)
private def box12133_5_gram216_right : Option (Grid 12) := box12133_5_gram216_rightRows.map Grid.ofRows
private theorem box12133_5_gram216_right_eq : splitChild? row12133Orientation.signs box12133_5_gram216_run0 0 0 1 8 (69132184190016) true = box12133_5_gram216_right := by decide +kernel

private def box12133_5_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram216_left.bind (run row12133Orientation.signs 5 0x91a44310438140818731))).map Grid.toRows)
private def box12133_5_gram217_run0 : Option (Grid 12) := box12133_5_gram217_run0Rows.map Grid.ofRows
private theorem box12133_5_gram217_run0_eq : (box12133_5_gram216_left.bind (run row12133Orientation.signs 5 0x91a44310438140818731)) = box12133_5_gram217_run0 := by decide +kernel

private theorem box12133_5_gram217_run : box12133_5_gram216_left.bind (run row12133Orientation.signs 5 0x91a44310438140818731) = box12133_5_gram217_run0 :=
  box12133_5_gram217_run0_eq

private def box12133_5_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram217_run0 0 0 4 8 (57880218239892) false).map Grid.toRows)
private def box12133_5_gram217_left : Option (Grid 12) := box12133_5_gram217_leftRows.map Grid.ofRows
private theorem box12133_5_gram217_left_eq : splitChild? row12133Orientation.signs box12133_5_gram217_run0 0 0 4 8 (57880218239892) false = box12133_5_gram217_left := by decide +kernel

private def box12133_5_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram217_run0 0 0 4 8 (57880218239892) true).map Grid.toRows)
private def box12133_5_gram217_right : Option (Grid 12) := box12133_5_gram217_rightRows.map Grid.ofRows
private theorem box12133_5_gram217_right_eq : splitChild? row12133Orientation.signs box12133_5_gram217_run0 0 0 4 8 (57880218239892) true = box12133_5_gram217_right := by decide +kernel

private def box12133_5_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram217_left.bind (run row12133Orientation.signs 20 0xa950a94090a5a095908550a45490a940908550a4a043a34154904310509890a4a98490844081a841))).map Grid.toRows)
private def box12133_5_gram218_run0 : Option (Grid 12) := box12133_5_gram218_run0Rows.map Grid.ofRows
private theorem box12133_5_gram218_run0_eq : (box12133_5_gram217_left.bind (run row12133Orientation.signs 20 0xa950a94090a5a095908550a45490a940908550a4a043a34154904310509890a4a98490844081a841)) = box12133_5_gram218_run0 := by decide +kernel

private theorem box12133_5_gram218_run : box12133_5_gram217_left.bind (run row12133Orientation.signs 20 0xa950a94090a5a095908550a45490a940908550a4a043a34154904310509890a4a98490844081a841) = box12133_5_gram218_run0 :=
  box12133_5_gram218_run0_eq

def box12133_5_gram218 : Tree 12 := .close 20 0xa950a94090a5a095908550a45490a940908550a4a043a34154904310509890a4a98490844081a841
private theorem box12133_5_gram218_checked : box12133_5_gram218.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram217_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram218_run (by decide +kernel)

private def box12133_5_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram217_right.bind (run row12133Orientation.signs 32 0x40baa095ba85a0859085a9b450b450a4b084b5a3ba73ba43a043a341ba31403154a05480a840b5405340431054b8b498b1985098b0769184b0849084a043b78143817081408190418041))).map Grid.toRows)
private def box12133_5_gram219_run0 : Option (Grid 12) := box12133_5_gram219_run0Rows.map Grid.ofRows
private theorem box12133_5_gram219_run0_eq : (box12133_5_gram217_right.bind (run row12133Orientation.signs 32 0x40baa095ba85a0859085a9b450b450a4b084b5a3ba73ba43a043a341ba31403154a05480a840b5405340431054b8b498b1985098b0769184b0849084a043b78143817081408190418041)) = box12133_5_gram219_run0 := by decide +kernel

private def box12133_5_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram219_run0.bind (run row12133Orientation.signs 5 0x40baa095ba85a0859085))).map Grid.toRows)
private def box12133_5_gram219_run32 : Option (Grid 12) := box12133_5_gram219_run32Rows.map Grid.ofRows
private theorem box12133_5_gram219_run32_eq : (box12133_5_gram219_run0.bind (run row12133Orientation.signs 5 0x40baa095ba85a0859085)) = box12133_5_gram219_run32 := by decide +kernel

private theorem box12133_5_gram219_run : box12133_5_gram217_right.bind (run row12133Orientation.signs 37 0x40baa095ba85a0859085a9b450b450a4b084b5a3ba73ba43a043a341ba31403154a05480a840b5405340431054b8b498b1985098b0769184b0849084a043b78143817081408190418041) = box12133_5_gram219_run32 :=
  run_from_eq row12133Orientation.signs 32 5 0x40baa095ba85a0859085a9b450b450a4b084b5a3ba73ba43a043a341ba31403154a05480a840b5405340431054b8b498b1985098b0769184b0849084a043b78143817081408190418041 box12133_5_gram219_run0_eq (box12133_5_gram219_run32_eq)

def box12133_5_gram219 : Tree 12 := .close 37 0x40baa095ba85a0859085a9b450b450a4b084b5a3ba73ba43a043a341ba31403154a05480a840b5405340431054b8b498b1985098b0769184b0849084a043b78143817081408190418041
private theorem box12133_5_gram219_checked : box12133_5_gram219.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram217_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram219_run (by decide +kernel)

def box12133_5_gram217 : Tree 12 := .split 5 0x91a44310438140818731 4 8 (57880218239892) box12133_5_gram218 box12133_5_gram219
private theorem box12133_5_gram217_checked : box12133_5_gram217.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram216_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram217_run box12133_5_gram217_left_eq box12133_5_gram217_right_eq box12133_5_gram218_checked box12133_5_gram219_checked

private def box12133_5_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram216_right.bind (run row12133Orientation.signs 4 0x904191a440818031))).map Grid.toRows)
private def box12133_5_gram220_run0 : Option (Grid 12) := box12133_5_gram220_run0Rows.map Grid.ofRows
private theorem box12133_5_gram220_run0_eq : (box12133_5_gram216_right.bind (run row12133Orientation.signs 4 0x904191a440818031)) = box12133_5_gram220_run0 := by decide +kernel

private theorem box12133_5_gram220_run : box12133_5_gram216_right.bind (run row12133Orientation.signs 4 0x904191a440818031) = box12133_5_gram220_run0 :=
  box12133_5_gram220_run0_eq

private def box12133_5_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram220_run0 0 0 4 8 (57880218239892) false).map Grid.toRows)
private def box12133_5_gram220_left : Option (Grid 12) := box12133_5_gram220_leftRows.map Grid.ofRows
private theorem box12133_5_gram220_left_eq : splitChild? row12133Orientation.signs box12133_5_gram220_run0 0 0 4 8 (57880218239892) false = box12133_5_gram220_left := by decide +kernel

private def box12133_5_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram220_run0 0 0 4 8 (57880218239892) true).map Grid.toRows)
private def box12133_5_gram220_right : Option (Grid 12) := box12133_5_gram220_rightRows.map Grid.ofRows
private theorem box12133_5_gram220_right_eq : splitChild? row12133Orientation.signs box12133_5_gram220_run0 0 0 4 8 (57880218239892) true = box12133_5_gram220_right := by decide +kernel

private def box12133_5_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram220_left.bind (run row12133Orientation.signs 32 0x10b3b052b581b2712130321051a450a4b2434251a051b73121303210215354a142a551a450a454b854a1b581b1985198b09891a451a4a94154905098908191a4b184a941b498918490844381))).map Grid.toRows)
private def box12133_5_gram221_run0 : Option (Grid 12) := box12133_5_gram221_run0Rows.map Grid.ofRows
private theorem box12133_5_gram221_run0_eq : (box12133_5_gram220_left.bind (run row12133Orientation.signs 32 0x10b3b052b581b2712130321051a450a4b2434251a051b73121303210215354a142a551a450a454b854a1b581b1985198b09891a451a4a94154905098908191a4b184a941b498918490844381)) = box12133_5_gram221_run0 := by decide +kernel

private def box12133_5_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram221_run0.bind (run row12133Orientation.signs 6 0x10b3b052b581b27121303210))).map Grid.toRows)
private def box12133_5_gram221_run32 : Option (Grid 12) := box12133_5_gram221_run32Rows.map Grid.ofRows
private theorem box12133_5_gram221_run32_eq : (box12133_5_gram221_run0.bind (run row12133Orientation.signs 6 0x10b3b052b581b27121303210)) = box12133_5_gram221_run32 := by decide +kernel

private theorem box12133_5_gram221_run : box12133_5_gram220_left.bind (run row12133Orientation.signs 38 0x10b3b052b581b2712130321051a450a4b2434251a051b73121303210215354a142a551a450a454b854a1b581b1985198b09891a451a4a94154905098908191a4b184a941b498918490844381) = box12133_5_gram221_run32 :=
  run_from_eq row12133Orientation.signs 32 6 0x10b3b052b581b2712130321051a450a4b2434251a051b73121303210215354a142a551a450a454b854a1b581b1985198b09891a451a4a94154905098908191a4b184a941b498918490844381 box12133_5_gram221_run0_eq (box12133_5_gram221_run32_eq)

def box12133_5_gram221 : Tree 12 := .close 38 0x10b3b052b581b2712130321051a450a4b2434251a051b73121303210215354a142a551a450a454b854a1b581b1985198b09891a451a4a94154905098908191a4b184a941b498918490844381
private theorem box12133_5_gram221_checked : box12133_5_gram221.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram220_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram221_run (by decide +kernel)

private def box12133_5_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram220_right.bind (run row12133Orientation.signs 26 0x40a5a0b4ba53b052b581a371531051a450a454b8b581b1a451a454b8ba85ba81b580b184b084a840b498b198509890844081a841))).map Grid.toRows)
private def box12133_5_gram222_run0 : Option (Grid 12) := box12133_5_gram222_run0Rows.map Grid.ofRows
private theorem box12133_5_gram222_run0_eq : (box12133_5_gram220_right.bind (run row12133Orientation.signs 26 0x40a5a0b4ba53b052b581a371531051a450a454b8b581b1a451a454b8ba85ba81b580b184b084a840b498b198509890844081a841)) = box12133_5_gram222_run0 := by decide +kernel

private theorem box12133_5_gram222_run : box12133_5_gram220_right.bind (run row12133Orientation.signs 26 0x40a5a0b4ba53b052b581a371531051a450a454b8b581b1a451a454b8ba85ba81b580b184b084a840b498b198509890844081a841) = box12133_5_gram222_run0 :=
  box12133_5_gram222_run0_eq

def box12133_5_gram222 : Tree 12 := .close 26 0x40a5a0b4ba53b052b581a371531051a450a454b8b581b1a451a454b8ba85ba81b580b184b084a840b498b198509890844081a841
private theorem box12133_5_gram222_checked : box12133_5_gram222.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram220_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram222_run (by decide +kernel)

def box12133_5_gram220 : Tree 12 := .split 4 0x904191a440818031 4 8 (57880218239892) box12133_5_gram221 box12133_5_gram222
private theorem box12133_5_gram220_checked : box12133_5_gram220.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram216_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram220_run box12133_5_gram220_left_eq box12133_5_gram220_right_eq box12133_5_gram221_checked box12133_5_gram222_checked

def box12133_5_gram216 : Tree 12 := .split 2 0xa041a031 1 8 (69132184190016) box12133_5_gram217 box12133_5_gram220
private theorem box12133_5_gram216_checked : box12133_5_gram216.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram188_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram216_run box12133_5_gram216_left_eq box12133_5_gram216_right_eq box12133_5_gram217_checked box12133_5_gram220_checked

def box12133_5_gram188 : Tree 12 := .split 0 0x0 1 10 (159249262494504) box12133_5_gram189 box12133_5_gram216
private theorem box12133_5_gram188_checked : box12133_5_gram188.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram187_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram188_run box12133_5_gram188_left_eq box12133_5_gram188_right_eq box12133_5_gram189_checked box12133_5_gram216_checked

private def box12133_5_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram187_right.bind (run row12133Orientation.signs 32 0xa1959185a9b481b451b451a4a154ba4154b8b598b498519881b4ba849580b54084b954b8b4985098b18491849084408184b9b498b1989041403184b9b4984381))).map Grid.toRows)
private def box12133_5_gram223_run0 : Option (Grid 12) := box12133_5_gram223_run0Rows.map Grid.ofRows
private theorem box12133_5_gram223_run0_eq : (box12133_5_gram187_right.bind (run row12133Orientation.signs 32 0xa1959185a9b481b451b451a4a154ba4154b8b598b498519881b4ba849580b54084b954b8b4985098b18491849084408184b9b498b1989041403184b9b4984381)) = box12133_5_gram223_run0 := by decide +kernel

private theorem box12133_5_gram223_run : box12133_5_gram187_right.bind (run row12133Orientation.signs 32 0xa1959185a9b481b451b451a4a154ba4154b8b598b498519881b4ba849580b54084b954b8b4985098b18491849084408184b9b498b1989041403184b9b4984381) = box12133_5_gram223_run0 :=
  box12133_5_gram223_run0_eq

def box12133_5_gram223 : Tree 12 := .close 32 0xa1959185a9b481b451b451a4a154ba4154b8b598b498519881b4ba849580b54084b954b8b4985098b18491849084408184b9b498b1989041403184b9b4984381
private theorem box12133_5_gram223_checked : box12133_5_gram223.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram187_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram223_run (by decide +kernel)

def box12133_5_gram187 : Tree 12 := .split 0 0x0 4 8 (96776882242099) box12133_5_gram188 box12133_5_gram223
theorem box12133_5_gram187_checked : box12133_5_gram187.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram186_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram187_run box12133_5_gram187_left_eq box12133_5_gram187_right_eq box12133_5_gram188_checked box12133_5_gram223_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

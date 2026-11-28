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
private theorem box12133_5_gram27_run : box12133_5_gram3_right.bind (run row12133Orientation.signs 0 0x0) = box12133_5_gram3_right :=
  run_from_zero row12133Orientation.signs 0 box12133_5_gram3_right

private def box12133_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram3_right 0 0 1 8 (69132184190016) false).map Grid.toRows)
private def box12133_5_gram27_left : Option (Grid 12) := box12133_5_gram27_leftRows.map Grid.ofRows
private theorem box12133_5_gram27_left_eq : splitChild? row12133Orientation.signs box12133_5_gram3_right 0 0 1 8 (69132184190016) false = box12133_5_gram27_left := by decide +kernel

private def box12133_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram3_right 0 0 1 8 (69132184190016) true).map Grid.toRows)
private def box12133_5_gram27_right : Option (Grid 12) := box12133_5_gram27_rightRows.map Grid.ofRows
private theorem box12133_5_gram27_right_eq : splitChild? row12133Orientation.signs box12133_5_gram3_right 0 0 1 8 (69132184190016) true = box12133_5_gram27_right := by decide +kernel

private def box12133_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram27_left.bind (run row12133Orientation.signs 3 0xa04161838731))).map Grid.toRows)
private def box12133_5_gram28_run0 : Option (Grid 12) := box12133_5_gram28_run0Rows.map Grid.ofRows
private theorem box12133_5_gram28_run0_eq : (box12133_5_gram27_left.bind (run row12133Orientation.signs 3 0xa04161838731)) = box12133_5_gram28_run0 := by decide +kernel

private theorem box12133_5_gram28_run : box12133_5_gram27_left.bind (run row12133Orientation.signs 3 0xa04161838731) = box12133_5_gram28_run0 :=
  box12133_5_gram28_run0_eq

private def box12133_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram28_run0 0 0 4 8 (57880218239892) false).map Grid.toRows)
private def box12133_5_gram28_left : Option (Grid 12) := box12133_5_gram28_leftRows.map Grid.ofRows
private theorem box12133_5_gram28_left_eq : splitChild? row12133Orientation.signs box12133_5_gram28_run0 0 0 4 8 (57880218239892) false = box12133_5_gram28_left := by decide +kernel

private def box12133_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram28_run0 0 0 4 8 (57880218239892) true).map Grid.toRows)
private def box12133_5_gram28_right : Option (Grid 12) := box12133_5_gram28_rightRows.map Grid.ofRows
private theorem box12133_5_gram28_right_eq : splitChild? row12133Orientation.signs box12133_5_gram28_run0 0 0 4 8 (57880218239892) true = box12133_5_gram28_right := by decide +kernel

private def box12133_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram28_left.bind (run row12133Orientation.signs 9 0x6120b58064a7b08490414310b498a9844081))).map Grid.toRows)
private def box12133_5_gram29_run0 : Option (Grid 12) := box12133_5_gram29_run0Rows.map Grid.ofRows
private theorem box12133_5_gram29_run0_eq : (box12133_5_gram28_left.bind (run row12133Orientation.signs 9 0x6120b58064a7b08490414310b498a9844081)) = box12133_5_gram29_run0 := by decide +kernel

private theorem box12133_5_gram29_run : box12133_5_gram28_left.bind (run row12133Orientation.signs 9 0x6120b58064a7b08490414310b498a9844081) = box12133_5_gram29_run0 :=
  box12133_5_gram29_run0_eq

private def box12133_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram29_run0 0 0 1 10 (89116408366095) false).map Grid.toRows)
private def box12133_5_gram29_left : Option (Grid 12) := box12133_5_gram29_leftRows.map Grid.ofRows
private theorem box12133_5_gram29_left_eq : splitChild? row12133Orientation.signs box12133_5_gram29_run0 0 0 1 10 (89116408366095) false = box12133_5_gram29_left := by decide +kernel

private def box12133_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram29_run0 0 0 1 10 (89116408366095) true).map Grid.toRows)
private def box12133_5_gram29_right : Option (Grid 12) := box12133_5_gram29_rightRows.map Grid.ofRows
private theorem box12133_5_gram29_right_eq : splitChild? row12133Orientation.signs box12133_5_gram29_run0 0 0 1 10 (89116408366095) true = box12133_5_gram29_right := by decide +kernel

private def box12133_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram29_left.bind (run row12133Orientation.signs 7 0x21303240421042a0a081a841a041))).map Grid.toRows)
private def box12133_5_gram30_run0 : Option (Grid 12) := box12133_5_gram30_run0Rows.map Grid.ofRows
private theorem box12133_5_gram30_run0_eq : (box12133_5_gram29_left.bind (run row12133Orientation.signs 7 0x21303240421042a0a081a841a041)) = box12133_5_gram30_run0 := by decide +kernel

private theorem box12133_5_gram30_run : box12133_5_gram29_left.bind (run row12133Orientation.signs 7 0x21303240421042a0a081a841a041) = box12133_5_gram30_run0 :=
  box12133_5_gram30_run0_eq

private def box12133_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram30_run0 0 0 1 8 (46320131791667) false).map Grid.toRows)
private def box12133_5_gram30_left : Option (Grid 12) := box12133_5_gram30_leftRows.map Grid.ofRows
private theorem box12133_5_gram30_left_eq : splitChild? row12133Orientation.signs box12133_5_gram30_run0 0 0 1 8 (46320131791667) false = box12133_5_gram30_left := by decide +kernel

private def box12133_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram30_run0 0 0 1 8 (46320131791667) true).map Grid.toRows)
private def box12133_5_gram30_right : Option (Grid 12) := box12133_5_gram30_rightRows.map Grid.ofRows
private theorem box12133_5_gram30_right_eq : splitChild? row12133Orientation.signs box12133_5_gram30_run0 0 0 1 8 (46320131791667) true = box12133_5_gram30_right := by decide +kernel

private def box12133_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram30_left.bind (run row12133Orientation.signs 6 0x87a1a871a840408180418731))).map Grid.toRows)
private def box12133_5_gram31_run0 : Option (Grid 12) := box12133_5_gram31_run0Rows.map Grid.ofRows
private theorem box12133_5_gram31_run0_eq : (box12133_5_gram30_left.bind (run row12133Orientation.signs 6 0x87a1a871a840408180418731)) = box12133_5_gram31_run0 := by decide +kernel

private theorem box12133_5_gram31_run : box12133_5_gram30_left.bind (run row12133Orientation.signs 6 0x87a1a871a840408180418731) = box12133_5_gram31_run0 :=
  box12133_5_gram31_run0_eq

def box12133_5_gram31 : Tree 12 := .close 6 0x87a1a871a840408180418731
private theorem box12133_5_gram31_checked : box12133_5_gram31.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram30_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram31_run (by decide +kernel)

private def box12133_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram30_right.bind (run row12133Orientation.signs 32 0xb42042b8b062428142a0b480b24082402130321021a992b8a285b243b062b2a192a1ba814281a04142a082403240213043104210b19882a5ba85a28592a4a9849184b08460844381a0814081a8718671a8418731803182403240642061204210))).map Grid.toRows)
private def box12133_5_gram32_run0 : Option (Grid 12) := box12133_5_gram32_run0Rows.map Grid.ofRows
private theorem box12133_5_gram32_run0_eq : (box12133_5_gram30_right.bind (run row12133Orientation.signs 32 0xb42042b8b062428142a0b480b24082402130321021a992b8a285b243b062b2a192a1ba814281a04142a082403240213043104210b19882a5ba85a28592a4a9849184b08460844381a0814081a8718671a8418731803182403240642061204210)) = box12133_5_gram32_run0 := by decide +kernel

private def box12133_5_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram32_run0.bind (run row12133Orientation.signs 16 0xb42042b8b062428142a0b480b24082402130321021a992b8a285b243b062b2a1))).map Grid.toRows)
private def box12133_5_gram32_run32 : Option (Grid 12) := box12133_5_gram32_run32Rows.map Grid.ofRows
private theorem box12133_5_gram32_run32_eq : (box12133_5_gram32_run0.bind (run row12133Orientation.signs 16 0xb42042b8b062428142a0b480b24082402130321021a992b8a285b243b062b2a1)) = box12133_5_gram32_run32 := by decide +kernel

private theorem box12133_5_gram32_run : box12133_5_gram30_right.bind (run row12133Orientation.signs 48 0xb42042b8b062428142a0b480b24082402130321021a992b8a285b243b062b2a192a1ba814281a04142a082403240213043104210b19882a5ba85a28592a4a9849184b08460844381a0814081a8718671a8418731803182403240642061204210) = box12133_5_gram32_run32 :=
  run_from_eq row12133Orientation.signs 32 16 0xb42042b8b062428142a0b480b24082402130321021a992b8a285b243b062b2a192a1ba814281a04142a082403240213043104210b19882a5ba85a28592a4a9849184b08460844381a0814081a8718671a8418731803182403240642061204210 box12133_5_gram32_run0_eq (box12133_5_gram32_run32_eq)

def box12133_5_gram32 : Tree 12 := .close 48 0xb42042b8b062428142a0b480b24082402130321021a992b8a285b243b062b2a192a1ba814281a04142a082403240213043104210b19882a5ba85a28592a4a9849184b08460844381a0814081a8718671a8418731803182403240642061204210
private theorem box12133_5_gram32_checked : box12133_5_gram32.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram30_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram32_run (by decide +kernel)

def box12133_5_gram30 : Tree 12 := .split 7 0x21303240421042a0a081a841a041 1 8 (46320131791667) box12133_5_gram31 box12133_5_gram32
private theorem box12133_5_gram30_checked : box12133_5_gram30.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram29_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram30_run box12133_5_gram30_left_eq box12133_5_gram30_right_eq box12133_5_gram31_checked box12133_5_gram32_checked

private def box12133_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram29_right.bind (run row12133Orientation.signs 2 0x42a0a041))).map Grid.toRows)
private def box12133_5_gram33_run0 : Option (Grid 12) := box12133_5_gram33_run0Rows.map Grid.ofRows
private theorem box12133_5_gram33_run0_eq : (box12133_5_gram29_right.bind (run row12133Orientation.signs 2 0x42a0a041)) = box12133_5_gram33_run0 := by decide +kernel

private theorem box12133_5_gram33_run : box12133_5_gram29_right.bind (run row12133Orientation.signs 2 0x42a0a041) = box12133_5_gram33_run0 :=
  box12133_5_gram33_run0_eq

private def box12133_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram33_run0 0 0 1 8 (46320131791667) false).map Grid.toRows)
private def box12133_5_gram33_left : Option (Grid 12) := box12133_5_gram33_leftRows.map Grid.ofRows
private theorem box12133_5_gram33_left_eq : splitChild? row12133Orientation.signs box12133_5_gram33_run0 0 0 1 8 (46320131791667) false = box12133_5_gram33_left := by decide +kernel

private def box12133_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram33_run0 0 0 1 8 (46320131791667) true).map Grid.toRows)
private def box12133_5_gram33_right : Option (Grid 12) := box12133_5_gram33_rightRows.map Grid.ofRows
private theorem box12133_5_gram33_right_eq : splitChild? row12133Orientation.signs box12133_5_gram33_run0 0 0 1 8 (46320131791667) true = box12133_5_gram33_right := by decide +kernel

private def box12133_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram33_left.bind (run row12133Orientation.signs 17 0xb062b27121303210b0846084b7818671843121a04310b183a0814081a84180418731))).map Grid.toRows)
private def box12133_5_gram34_run0 : Option (Grid 12) := box12133_5_gram34_run0Rows.map Grid.ofRows
private theorem box12133_5_gram34_run0_eq : (box12133_5_gram33_left.bind (run row12133Orientation.signs 17 0xb062b27121303210b0846084b7818671843121a04310b183a0814081a84180418731)) = box12133_5_gram34_run0 := by decide +kernel

private theorem box12133_5_gram34_run : box12133_5_gram33_left.bind (run row12133Orientation.signs 17 0xb062b27121303210b0846084b7818671843121a04310b183a0814081a84180418731) = box12133_5_gram34_run0 :=
  box12133_5_gram34_run0_eq

def box12133_5_gram34 : Tree 12 := .close 17 0xb062b27121303210b0846084b7818671843121a04310b183a0814081a84180418731
private theorem box12133_5_gram34_checked : box12133_5_gram34.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram33_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram34_run (by decide +kernel)

private def box12133_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram33_right.bind (run row12133Orientation.signs 32 0xb1a2b132b2a121b0ba40b340321021ba21a992b8a285ba94b184b084b06292a1b480ba40b240824021304210a2856084b062b2a1ba408240324021306420ba85a2856084b062b2a1867142a0ba40a8408240324064206120ba85a28592a46084ba81a04142a0b580a940a8408240642043104210b19882a59184b08490846084a08140818671a84187318031))).map Grid.toRows)
private def box12133_5_gram35_run0 : Option (Grid 12) := box12133_5_gram35_run0Rows.map Grid.ofRows
private theorem box12133_5_gram35_run0_eq : (box12133_5_gram33_right.bind (run row12133Orientation.signs 32 0xb1a2b132b2a121b0ba40b340321021ba21a992b8a285ba94b184b084b06292a1b480ba40b240824021304210a2856084b062b2a1ba408240324021306420ba85a2856084b062b2a1867142a0ba40a8408240324064206120ba85a28592a46084ba81a04142a0b580a940a8408240642043104210b19882a59184b08490846084a08140818671a84187318031)) = box12133_5_gram35_run0 := by decide +kernel

private def box12133_5_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram35_run0.bind (run row12133Orientation.signs 32 0xb1a2b132b2a121b0ba40b340321021ba21a992b8a285ba94b184b084b06292a1b480ba40b240824021304210a2856084b062b2a1ba408240324021306420ba85a2856084b062b2a1867142a0))).map Grid.toRows)
private def box12133_5_gram35_run32 : Option (Grid 12) := box12133_5_gram35_run32Rows.map Grid.ofRows
private theorem box12133_5_gram35_run32_eq : (box12133_5_gram35_run0.bind (run row12133Orientation.signs 32 0xb1a2b132b2a121b0ba40b340321021ba21a992b8a285ba94b184b084b06292a1b480ba40b240824021304210a2856084b062b2a1ba408240324021306420ba85a2856084b062b2a1867142a0)) = box12133_5_gram35_run32 := by decide +kernel

private def box12133_5_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram35_run32.bind (run row12133Orientation.signs 6 0xb1a2b132b2a121b0ba40b340))).map Grid.toRows)
private def box12133_5_gram35_run64 : Option (Grid 12) := box12133_5_gram35_run64Rows.map Grid.ofRows
private theorem box12133_5_gram35_run64_eq : (box12133_5_gram35_run32.bind (run row12133Orientation.signs 6 0xb1a2b132b2a121b0ba40b340)) = box12133_5_gram35_run64 := by decide +kernel

private theorem box12133_5_gram35_run : box12133_5_gram33_right.bind (run row12133Orientation.signs 70 0xb1a2b132b2a121b0ba40b340321021ba21a992b8a285ba94b184b084b06292a1b480ba40b240824021304210a2856084b062b2a1ba408240324021306420ba85a2856084b062b2a1867142a0ba40a8408240324064206120ba85a28592a46084ba81a04142a0b580a940a8408240642043104210b19882a59184b08490846084a08140818671a84187318031) = box12133_5_gram35_run64 :=
  run_from_eq row12133Orientation.signs 32 38 0xb1a2b132b2a121b0ba40b340321021ba21a992b8a285ba94b184b084b06292a1b480ba40b240824021304210a2856084b062b2a1ba408240324021306420ba85a2856084b062b2a1867142a0ba40a8408240324064206120ba85a28592a46084ba81a04142a0b580a940a8408240642043104210b19882a59184b08490846084a08140818671a84187318031 box12133_5_gram35_run0_eq (run_from_eq row12133Orientation.signs 32 6 0xb1a2b132b2a121b0ba40b340321021ba21a992b8a285ba94b184b084b06292a1b480ba40b240824021304210a2856084b062b2a1ba408240324021306420ba85a2856084b062b2a1867142a0 box12133_5_gram35_run32_eq (box12133_5_gram35_run64_eq))

def box12133_5_gram35 : Tree 12 := .close 70 0xb1a2b132b2a121b0ba40b340321021ba21a992b8a285ba94b184b084b06292a1b480ba40b240824021304210a2856084b062b2a1ba408240324021306420ba85a2856084b062b2a1867142a0ba40a8408240324064206120ba85a28592a46084ba81a04142a0b580a940a8408240642043104210b19882a59184b08490846084a08140818671a84187318031
private theorem box12133_5_gram35_checked : box12133_5_gram35.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram33_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram35_run (by decide +kernel)

def box12133_5_gram33 : Tree 12 := .split 2 0x42a0a041 1 8 (46320131791667) box12133_5_gram34 box12133_5_gram35
private theorem box12133_5_gram33_checked : box12133_5_gram33.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram29_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram33_run box12133_5_gram33_left_eq box12133_5_gram33_right_eq box12133_5_gram34_checked box12133_5_gram35_checked

def box12133_5_gram29 : Tree 12 := .split 9 0x6120b58064a7b08490414310b498a9844081 1 10 (89116408366095) box12133_5_gram30 box12133_5_gram33
private theorem box12133_5_gram29_checked : box12133_5_gram29.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram28_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram29_run box12133_5_gram29_left_eq box12133_5_gram29_right_eq box12133_5_gram30_checked box12133_5_gram33_checked

private def box12133_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram28_right.bind (run row12133Orientation.signs 32 0xb062b2404210b076b08460848671b2718041703140316120431064a771b361b37483b243b731403142a04310421064b9b498b19891844381a08170814081a8418041))).map Grid.toRows)
private def box12133_5_gram36_run0 : Option (Grid 12) := box12133_5_gram36_run0Rows.map Grid.ofRows
private theorem box12133_5_gram36_run0_eq : (box12133_5_gram28_right.bind (run row12133Orientation.signs 32 0xb062b2404210b076b08460848671b2718041703140316120431064a771b361b37483b243b731403142a04310421064b9b498b19891844381a08170814081a8418041)) = box12133_5_gram36_run0 := by decide +kernel

private def box12133_5_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram36_run0.bind (run row12133Orientation.signs 1 0xb062))).map Grid.toRows)
private def box12133_5_gram36_run32 : Option (Grid 12) := box12133_5_gram36_run32Rows.map Grid.ofRows
private theorem box12133_5_gram36_run32_eq : (box12133_5_gram36_run0.bind (run row12133Orientation.signs 1 0xb062)) = box12133_5_gram36_run32 := by decide +kernel

private theorem box12133_5_gram36_run : box12133_5_gram28_right.bind (run row12133Orientation.signs 33 0xb062b2404210b076b08460848671b2718041703140316120431064a771b361b37483b243b731403142a04310421064b9b498b19891844381a08170814081a8418041) = box12133_5_gram36_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0xb062b2404210b076b08460848671b2718041703140316120431064a771b361b37483b243b731403142a04310421064b9b498b19891844381a08170814081a8418041 box12133_5_gram36_run0_eq (box12133_5_gram36_run32_eq)

def box12133_5_gram36 : Tree 12 := .close 33 0xb062b2404210b076b08460848671b2718041703140316120431064a771b361b37483b243b731403142a04310421064b9b498b19891844381a08170814081a8418041
private theorem box12133_5_gram36_checked : box12133_5_gram36.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram36_run (by decide +kernel)

def box12133_5_gram28 : Tree 12 := .split 3 0xa04161838731 4 8 (57880218239892) box12133_5_gram29 box12133_5_gram36
private theorem box12133_5_gram28_checked : box12133_5_gram28.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram27_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram28_run box12133_5_gram28_left_eq box12133_5_gram28_right_eq box12133_5_gram29_checked box12133_5_gram36_checked

private def box12133_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram27_right.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_5_gram37_run0 : Option (Grid 12) := box12133_5_gram37_run0Rows.map Grid.ofRows
private theorem box12133_5_gram37_run0_eq : (box12133_5_gram27_right.bind (run row12133Orientation.signs 1 0x8031)) = box12133_5_gram37_run0 := by decide +kernel

private theorem box12133_5_gram37_run : box12133_5_gram27_right.bind (run row12133Orientation.signs 1 0x8031) = box12133_5_gram37_run0 :=
  box12133_5_gram37_run0_eq

private def box12133_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram37_run0 0 0 4 8 (57880218239892) false).map Grid.toRows)
private def box12133_5_gram37_left : Option (Grid 12) := box12133_5_gram37_leftRows.map Grid.ofRows
private theorem box12133_5_gram37_left_eq : splitChild? row12133Orientation.signs box12133_5_gram37_run0 0 0 4 8 (57880218239892) false = box12133_5_gram37_left := by decide +kernel

private def box12133_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram37_run0 0 0 4 8 (57880218239892) true).map Grid.toRows)
private def box12133_5_gram37_right : Option (Grid 12) := box12133_5_gram37_rightRows.map Grid.ofRows
private theorem box12133_5_gram37_right_eq : splitChild? row12133Orientation.signs box12133_5_gram37_run0 0 0 4 8 (57880218239892) true = box12133_5_gram37_right := by decide +kernel

private def box12133_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram37_left.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_5_gram38_run0 : Option (Grid 12) := box12133_5_gram38_run0Rows.map Grid.ofRows
private theorem box12133_5_gram38_run0_eq : (box12133_5_gram37_left.bind (run row12133Orientation.signs 1 0xb498)) = box12133_5_gram38_run0 := by decide +kernel

private theorem box12133_5_gram38_run : box12133_5_gram37_left.bind (run row12133Orientation.signs 1 0xb498) = box12133_5_gram38_run0 :=
  box12133_5_gram38_run0_eq

private def box12133_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram38_run0 0 0 1 10 (89116408366095) false).map Grid.toRows)
private def box12133_5_gram38_left : Option (Grid 12) := box12133_5_gram38_leftRows.map Grid.ofRows
private theorem box12133_5_gram38_left_eq : splitChild? row12133Orientation.signs box12133_5_gram38_run0 0 0 1 10 (89116408366095) false = box12133_5_gram38_left := by decide +kernel

private def box12133_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram38_run0 0 0 1 10 (89116408366095) true).map Grid.toRows)
private def box12133_5_gram38_right : Option (Grid 12) := box12133_5_gram38_rightRows.map Grid.ofRows
private theorem box12133_5_gram38_right_eq : splitChild? row12133Orientation.signs box12133_5_gram38_run0 0 0 1 10 (89116408366095) true = box12133_5_gram38_right := by decide +kernel

private theorem box12133_5_gram39_run : box12133_5_gram38_left.bind (run row12133Orientation.signs 0 0x0) = box12133_5_gram38_left :=
  run_from_zero row12133Orientation.signs 0 box12133_5_gram38_left

private def box12133_5_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram38_left 0 0 1 8 (91944236588365) false).map Grid.toRows)
private def box12133_5_gram39_left : Option (Grid 12) := box12133_5_gram39_leftRows.map Grid.ofRows
private theorem box12133_5_gram39_left_eq : splitChild? row12133Orientation.signs box12133_5_gram38_left 0 0 1 8 (91944236588365) false = box12133_5_gram39_left := by decide +kernel

private def box12133_5_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram38_left 0 0 1 8 (91944236588365) true).map Grid.toRows)
private def box12133_5_gram39_right : Option (Grid 12) := box12133_5_gram39_rightRows.map Grid.ofRows
private theorem box12133_5_gram39_right_eq : splitChild? row12133Orientation.signs box12133_5_gram38_left 0 0 1 8 (91944236588365) true = box12133_5_gram39_right := by decide +kernel

private def box12133_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram39_left.bind (run row12133Orientation.signs 11 0x3240421021303240421042a1b580b084438140818031))).map Grid.toRows)
private def box12133_5_gram40_run0 : Option (Grid 12) := box12133_5_gram40_run0Rows.map Grid.ofRows
private theorem box12133_5_gram40_run0_eq : (box12133_5_gram39_left.bind (run row12133Orientation.signs 11 0x3240421021303240421042a1b580b084438140818031)) = box12133_5_gram40_run0 := by decide +kernel

private theorem box12133_5_gram40_run : box12133_5_gram39_left.bind (run row12133Orientation.signs 11 0x3240421021303240421042a1b580b084438140818031) = box12133_5_gram40_run0 :=
  box12133_5_gram40_run0_eq

private def box12133_5_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram40_run0 0 0 4 8 (38431886238789) false).map Grid.toRows)
private def box12133_5_gram40_left : Option (Grid 12) := box12133_5_gram40_leftRows.map Grid.ofRows
private theorem box12133_5_gram40_left_eq : splitChild? row12133Orientation.signs box12133_5_gram40_run0 0 0 4 8 (38431886238789) false = box12133_5_gram40_left := by decide +kernel

private def box12133_5_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram40_run0 0 0 4 8 (38431886238789) true).map Grid.toRows)
private def box12133_5_gram40_right : Option (Grid 12) := box12133_5_gram40_rightRows.map Grid.ofRows
private theorem box12133_5_gram40_right_eq : splitChild? row12133Orientation.signs box12133_5_gram40_run0 0 0 4 8 (38431886238789) true = box12133_5_gram40_right := by decide +kernel

private def box12133_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram40_left.bind (run row12133Orientation.signs 28 0xb062b042603242a13240214042b8b2a12130a2858240324042a5421054b8ba85ba81b5802130b184b0843240b498b19882a591844381a841))).map Grid.toRows)
private def box12133_5_gram41_run0 : Option (Grid 12) := box12133_5_gram41_run0Rows.map Grid.ofRows
private theorem box12133_5_gram41_run0_eq : (box12133_5_gram40_left.bind (run row12133Orientation.signs 28 0xb062b042603242a13240214042b8b2a12130a2858240324042a5421054b8ba85ba81b5802130b184b0843240b498b19882a591844381a841)) = box12133_5_gram41_run0 := by decide +kernel

private theorem box12133_5_gram41_run : box12133_5_gram40_left.bind (run row12133Orientation.signs 28 0xb062b042603242a13240214042b8b2a12130a2858240324042a5421054b8ba85ba81b5802130b184b0843240b498b19882a591844381a841) = box12133_5_gram41_run0 :=
  box12133_5_gram41_run0_eq

def box12133_5_gram41 : Tree 12 := .close 28 0xb062b042603242a13240214042b8b2a12130a2858240324042a5421054b8ba85ba81b5802130b184b0843240b498b19882a591844381a841
private theorem box12133_5_gram41_checked : box12133_5_gram41.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram40_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram41_run (by decide +kernel)

private def box12133_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram40_right.bind (run row12133Orientation.signs 22 0x42b8b27682a542a5a2b172b1b7a1b2a1ba81b7318240421054b8b498b198ba85a28591844081a84182402130))).map Grid.toRows)
private def box12133_5_gram42_run0 : Option (Grid 12) := box12133_5_gram42_run0Rows.map Grid.ofRows
private theorem box12133_5_gram42_run0_eq : (box12133_5_gram40_right.bind (run row12133Orientation.signs 22 0x42b8b27682a542a5a2b172b1b7a1b2a1ba81b7318240421054b8b498b198ba85a28591844081a84182402130)) = box12133_5_gram42_run0 := by decide +kernel

private theorem box12133_5_gram42_run : box12133_5_gram40_right.bind (run row12133Orientation.signs 22 0x42b8b27682a542a5a2b172b1b7a1b2a1ba81b7318240421054b8b498b198ba85a28591844081a84182402130) = box12133_5_gram42_run0 :=
  box12133_5_gram42_run0_eq

def box12133_5_gram42 : Tree 12 := .close 22 0x42b8b27682a542a5a2b172b1b7a1b2a1ba81b7318240421054b8b498b198ba85a28591844081a84182402130
private theorem box12133_5_gram42_checked : box12133_5_gram42.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram40_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram42_run (by decide +kernel)

def box12133_5_gram40 : Tree 12 := .split 11 0x3240421021303240421042a1b580b084438140818031 4 8 (38431886238789) box12133_5_gram41 box12133_5_gram42
private theorem box12133_5_gram40_checked : box12133_5_gram40.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram39_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram40_run box12133_5_gram40_left_eq box12133_5_gram40_right_eq box12133_5_gram41_checked box12133_5_gram42_checked

private def box12133_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram39_right.bind (run row12133Orientation.signs 5 0xb580b198b08440818031))).map Grid.toRows)
private def box12133_5_gram43_run0 : Option (Grid 12) := box12133_5_gram43_run0Rows.map Grid.ofRows
private theorem box12133_5_gram43_run0_eq : (box12133_5_gram39_right.bind (run row12133Orientation.signs 5 0xb580b198b08440818031)) = box12133_5_gram43_run0 := by decide +kernel

private theorem box12133_5_gram43_run : box12133_5_gram39_right.bind (run row12133Orientation.signs 5 0xb580b198b08440818031) = box12133_5_gram43_run0 :=
  box12133_5_gram43_run0_eq

private def box12133_5_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram43_run0 0 0 4 8 (38431886238789) false).map Grid.toRows)
private def box12133_5_gram43_left : Option (Grid 12) := box12133_5_gram43_leftRows.map Grid.ofRows
private theorem box12133_5_gram43_left_eq : splitChild? row12133Orientation.signs box12133_5_gram43_run0 0 0 4 8 (38431886238789) false = box12133_5_gram43_left := by decide +kernel

private def box12133_5_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram43_run0 0 0 4 8 (38431886238789) true).map Grid.toRows)
private def box12133_5_gram43_right : Option (Grid 12) := box12133_5_gram43_rightRows.map Grid.ofRows
private theorem box12133_5_gram43_right_eq : splitChild? row12133Orientation.signs box12133_5_gram43_run0 0 0 4 8 (38431886238789) true = box12133_5_gram43_right := by decide +kernel

private def box12133_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram43_left.bind (run row12133Orientation.signs 19 0x21303240421021303240421042a554b8b580b0849081903151b8b498b1989384918480434381))).map Grid.toRows)
private def box12133_5_gram44_run0 : Option (Grid 12) := box12133_5_gram44_run0Rows.map Grid.ofRows
private theorem box12133_5_gram44_run0_eq : (box12133_5_gram43_left.bind (run row12133Orientation.signs 19 0x21303240421021303240421042a554b8b580b0849081903151b8b498b1989384918480434381)) = box12133_5_gram44_run0 := by decide +kernel

private theorem box12133_5_gram44_run : box12133_5_gram43_left.bind (run row12133Orientation.signs 19 0x21303240421021303240421042a554b8b580b0849081903151b8b498b1989384918480434381) = box12133_5_gram44_run0 :=
  box12133_5_gram44_run0_eq

private def box12133_5_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram44_run0 0 0 1 10 (77427599344693) false).map Grid.toRows)
private def box12133_5_gram44_left : Option (Grid 12) := box12133_5_gram44_leftRows.map Grid.ofRows
private theorem box12133_5_gram44_left_eq : splitChild? row12133Orientation.signs box12133_5_gram44_run0 0 0 1 10 (77427599344693) false = box12133_5_gram44_left := by decide +kernel

private def box12133_5_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram44_run0 0 0 1 10 (77427599344693) true).map Grid.toRows)
private def box12133_5_gram44_right : Option (Grid 12) := box12133_5_gram44_rightRows.map Grid.ofRows
private theorem box12133_5_gram44_right_eq : splitChild? row12133Orientation.signs box12133_5_gram44_run0 0 0 1 10 (77427599344693) true = box12133_5_gram44_right := by decide +kernel

private def box12133_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram44_left.bind (run row12133Orientation.signs 31 0x312021a442b3324042b8a295829592a142a121304210321021a992b8a2958295b2a192a19280213092b8ba85a285b2438240324082a542a1ba81a941a841))).map Grid.toRows)
private def box12133_5_gram45_run0 : Option (Grid 12) := box12133_5_gram45_run0Rows.map Grid.ofRows
private theorem box12133_5_gram45_run0_eq : (box12133_5_gram44_left.bind (run row12133Orientation.signs 31 0x312021a442b3324042b8a295829592a142a121304210321021a992b8a2958295b2a192a19280213092b8ba85a285b2438240324082a542a1ba81a941a841)) = box12133_5_gram45_run0 := by decide +kernel

private theorem box12133_5_gram45_run : box12133_5_gram44_left.bind (run row12133Orientation.signs 31 0x312021a442b3324042b8a295829592a142a121304210321021a992b8a2958295b2a192a19280213092b8ba85a285b2438240324082a542a1ba81a941a841) = box12133_5_gram45_run0 :=
  box12133_5_gram45_run0_eq

def box12133_5_gram45 : Tree 12 := .close 31 0x312021a442b3324042b8a295829592a142a121304210321021a992b8a2958295b2a192a19280213092b8ba85a285b2438240324082a542a1ba81a941a841
private theorem box12133_5_gram45_checked : box12133_5_gram45.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram44_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram45_run (by decide +kernel)

private def box12133_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram44_right.bind (run row12133Orientation.signs 17 0x82404210213032404210ba85a840213051a982a551a4a081a941a841a04132404210))).map Grid.toRows)
private def box12133_5_gram46_run0 : Option (Grid 12) := box12133_5_gram46_run0Rows.map Grid.ofRows
private theorem box12133_5_gram46_run0_eq : (box12133_5_gram44_right.bind (run row12133Orientation.signs 17 0x82404210213032404210ba85a840213051a982a551a4a081a941a841a04132404210)) = box12133_5_gram46_run0 := by decide +kernel

private theorem box12133_5_gram46_run : box12133_5_gram44_right.bind (run row12133Orientation.signs 17 0x82404210213032404210ba85a840213051a982a551a4a081a941a841a04132404210) = box12133_5_gram46_run0 :=
  box12133_5_gram46_run0_eq

private def box12133_5_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram46_run0 0 0 1 8 (103350262787539) false).map Grid.toRows)
private def box12133_5_gram46_left : Option (Grid 12) := box12133_5_gram46_leftRows.map Grid.ofRows
private theorem box12133_5_gram46_left_eq : splitChild? row12133Orientation.signs box12133_5_gram46_run0 0 0 1 8 (103350262787539) false = box12133_5_gram46_left := by decide +kernel

private def box12133_5_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram46_run0 0 0 1 8 (103350262787539) true).map Grid.toRows)
private def box12133_5_gram46_right : Option (Grid 12) := box12133_5_gram46_rightRows.map Grid.ofRows
private theorem box12133_5_gram46_right_eq : splitChild? row12133Orientation.signs box12133_5_gram46_run0 0 0 1 8 (103350262787539) true = box12133_5_gram46_right := by decide +kernel

private def box12133_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram46_left.bind (run row12133Orientation.signs 17 0x312021baba85a285ba81b580a8408240421050a9b198b098a08190814081a8418031))).map Grid.toRows)
private def box12133_5_gram47_run0 : Option (Grid 12) := box12133_5_gram47_run0Rows.map Grid.ofRows
private theorem box12133_5_gram47_run0_eq : (box12133_5_gram46_left.bind (run row12133Orientation.signs 17 0x312021baba85a285ba81b580a8408240421050a9b198b098a08190814081a8418031)) = box12133_5_gram47_run0 := by decide +kernel

private theorem box12133_5_gram47_run : box12133_5_gram46_left.bind (run row12133Orientation.signs 17 0x312021baba85a285ba81b580a8408240421050a9b198b098a08190814081a8418031) = box12133_5_gram47_run0 :=
  box12133_5_gram47_run0_eq

def box12133_5_gram47 : Tree 12 := .close 17 0x312021baba85a285ba81b580a8408240421050a9b198b098a08190814081a8418031
private theorem box12133_5_gram47_checked : box12133_5_gram47.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram46_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram47_run (by decide +kernel)

private def box12133_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram46_right.bind (run row12133Orientation.signs 27 0x80a550b2b052b5a1b2a1ba81a041a8402130321021ba50a951b8b198b0985098ba85a28591849084b5a1ba81a08190814081a8418031))).map Grid.toRows)
private def box12133_5_gram48_run0 : Option (Grid 12) := box12133_5_gram48_run0Rows.map Grid.ofRows
private theorem box12133_5_gram48_run0_eq : (box12133_5_gram46_right.bind (run row12133Orientation.signs 27 0x80a550b2b052b5a1b2a1ba81a041a8402130321021ba50a951b8b198b0985098ba85a28591849084b5a1ba81a08190814081a8418031)) = box12133_5_gram48_run0 := by decide +kernel

private theorem box12133_5_gram48_run : box12133_5_gram46_right.bind (run row12133Orientation.signs 27 0x80a550b2b052b5a1b2a1ba81a041a8402130321021ba50a951b8b198b0985098ba85a28591849084b5a1ba81a08190814081a8418031) = box12133_5_gram48_run0 :=
  box12133_5_gram48_run0_eq

def box12133_5_gram48 : Tree 12 := .close 27 0x80a550b2b052b5a1b2a1ba81a041a8402130321021ba50a951b8b198b0985098ba85a28591849084b5a1ba81a08190814081a8418031
private theorem box12133_5_gram48_checked : box12133_5_gram48.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram46_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram48_run (by decide +kernel)

def box12133_5_gram46 : Tree 12 := .split 17 0x82404210213032404210ba85a840213051a982a551a4a081a941a841a04132404210 1 8 (103350262787539) box12133_5_gram47 box12133_5_gram48
private theorem box12133_5_gram46_checked : box12133_5_gram46.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram44_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram46_run box12133_5_gram46_left_eq box12133_5_gram46_right_eq box12133_5_gram47_checked box12133_5_gram48_checked

def box12133_5_gram44 : Tree 12 := .split 19 0x21303240421021303240421042a554b8b580b0849081903151b8b498b1989384918480434381 1 10 (77427599344693) box12133_5_gram45 box12133_5_gram46
private theorem box12133_5_gram44_checked : box12133_5_gram44.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram43_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram44_run box12133_5_gram44_left_eq box12133_5_gram44_right_eq box12133_5_gram45_checked box12133_5_gram46_checked

private def box12133_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram43_right.bind (run row12133Orientation.signs 23 0x312021baba85a285ba71b731b580a840824042a5b043ba41a041421054b8b498b1989184ba814381a0814081a841))).map Grid.toRows)
private def box12133_5_gram49_run0 : Option (Grid 12) := box12133_5_gram49_run0Rows.map Grid.ofRows
private theorem box12133_5_gram49_run0_eq : (box12133_5_gram43_right.bind (run row12133Orientation.signs 23 0x312021baba85a285ba71b731b580a840824042a5b043ba41a041421054b8b498b1989184ba814381a0814081a841)) = box12133_5_gram49_run0 := by decide +kernel

private theorem box12133_5_gram49_run : box12133_5_gram43_right.bind (run row12133Orientation.signs 23 0x312021baba85a285ba71b731b580a840824042a5b043ba41a041421054b8b498b1989184ba814381a0814081a841) = box12133_5_gram49_run0 :=
  box12133_5_gram49_run0_eq

def box12133_5_gram49 : Tree 12 := .close 23 0x312021baba85a285ba71b731b580a840824042a5b043ba41a041421054b8b498b1989184ba814381a0814081a841
private theorem box12133_5_gram49_checked : box12133_5_gram49.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram43_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram49_run (by decide +kernel)

def box12133_5_gram43 : Tree 12 := .split 5 0xb580b198b08440818031 4 8 (38431886238789) box12133_5_gram44 box12133_5_gram49
private theorem box12133_5_gram43_checked : box12133_5_gram43.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram39_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram43_run box12133_5_gram43_left_eq box12133_5_gram43_right_eq box12133_5_gram44_checked box12133_5_gram49_checked

def box12133_5_gram39 : Tree 12 := .split 0 0x0 1 8 (91944236588365) box12133_5_gram40 box12133_5_gram43
private theorem box12133_5_gram39_checked : box12133_5_gram39.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram38_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram39_run box12133_5_gram39_left_eq box12133_5_gram39_right_eq box12133_5_gram40_checked box12133_5_gram43_checked

private theorem box12133_5_gram50_run : box12133_5_gram38_right.bind (run row12133Orientation.signs 0 0x0) = box12133_5_gram38_right :=
  run_from_zero row12133Orientation.signs 0 box12133_5_gram38_right

private def box12133_5_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram38_right 0 0 1 8 (91944236588365) false).map Grid.toRows)
private def box12133_5_gram50_left : Option (Grid 12) := box12133_5_gram50_leftRows.map Grid.ofRows
private theorem box12133_5_gram50_left_eq : splitChild? row12133Orientation.signs box12133_5_gram38_right 0 0 1 8 (91944236588365) false = box12133_5_gram50_left := by decide +kernel

private def box12133_5_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram38_right 0 0 1 8 (91944236588365) true).map Grid.toRows)
private def box12133_5_gram50_right : Option (Grid 12) := box12133_5_gram50_rightRows.map Grid.ofRows
private theorem box12133_5_gram50_right_eq : splitChild? row12133Orientation.signs box12133_5_gram38_right 0 0 1 8 (91944236588365) true = box12133_5_gram50_right := by decide +kernel

private def box12133_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram50_left.bind (run row12133Orientation.signs 5 0xa0414210b19840818031))).map Grid.toRows)
private def box12133_5_gram51_run0 : Option (Grid 12) := box12133_5_gram51_run0Rows.map Grid.ofRows
private theorem box12133_5_gram51_run0_eq : (box12133_5_gram50_left.bind (run row12133Orientation.signs 5 0xa0414210b19840818031)) = box12133_5_gram51_run0 := by decide +kernel

private theorem box12133_5_gram51_run : box12133_5_gram50_left.bind (run row12133Orientation.signs 5 0xa0414210b19840818031) = box12133_5_gram51_run0 :=
  box12133_5_gram51_run0_eq

private def box12133_5_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram51_run0 0 0 4 8 (38431886238789) false).map Grid.toRows)
private def box12133_5_gram51_left : Option (Grid 12) := box12133_5_gram51_leftRows.map Grid.ofRows
private theorem box12133_5_gram51_left_eq : splitChild? row12133Orientation.signs box12133_5_gram51_run0 0 0 4 8 (38431886238789) false = box12133_5_gram51_left := by decide +kernel

private def box12133_5_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram51_run0 0 0 4 8 (38431886238789) true).map Grid.toRows)
private def box12133_5_gram51_right : Option (Grid 12) := box12133_5_gram51_rightRows.map Grid.ofRows
private theorem box12133_5_gram51_right_eq : splitChild? row12133Orientation.signs box12133_5_gram51_run0 0 0 4 8 (38431886238789) true = box12133_5_gram51_right := by decide +kernel

private def box12133_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram51_left.bind (run row12133Orientation.signs 32 0xb432b2a142a132402140421042b8a285b2a18240213042a5a2858240324054b842a5ba85b58054b8b184b084b580b498b19882a59184b084ba814381a841a840))).map Grid.toRows)
private def box12133_5_gram52_run0 : Option (Grid 12) := box12133_5_gram52_run0Rows.map Grid.ofRows
private theorem box12133_5_gram52_run0_eq : (box12133_5_gram51_left.bind (run row12133Orientation.signs 32 0xb432b2a142a132402140421042b8a285b2a18240213042a5a2858240324054b842a5ba85b58054b8b184b084b580b498b19882a59184b084ba814381a841a840)) = box12133_5_gram52_run0 := by decide +kernel

private theorem box12133_5_gram52_run : box12133_5_gram51_left.bind (run row12133Orientation.signs 32 0xb432b2a142a132402140421042b8a285b2a18240213042a5a2858240324054b842a5ba85b58054b8b184b084b580b498b19882a59184b084ba814381a841a840) = box12133_5_gram52_run0 :=
  box12133_5_gram52_run0_eq

def box12133_5_gram52 : Tree 12 := .close 32 0xb432b2a142a132402140421042b8a285b2a18240213042a5a2858240324054b842a5ba85b58054b8b184b084b580b498b19882a59184b084ba814381a841a840
private theorem box12133_5_gram52_checked : box12133_5_gram52.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram51_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram52_run (by decide +kernel)

private def box12133_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram51_right.bind (run row12133Orientation.signs 20 0xb062b271b731b28060a9a6b7b184b08490849081a941a0419031ba40b4989184b084ba814081a841))).map Grid.toRows)
private def box12133_5_gram53_run0 : Option (Grid 12) := box12133_5_gram53_run0Rows.map Grid.ofRows
private theorem box12133_5_gram53_run0_eq : (box12133_5_gram51_right.bind (run row12133Orientation.signs 20 0xb062b271b731b28060a9a6b7b184b08490849081a941a0419031ba40b4989184b084ba814081a841)) = box12133_5_gram53_run0 := by decide +kernel

private theorem box12133_5_gram53_run : box12133_5_gram51_right.bind (run row12133Orientation.signs 20 0xb062b271b731b28060a9a6b7b184b08490849081a941a0419031ba40b4989184b084ba814081a841) = box12133_5_gram53_run0 :=
  box12133_5_gram53_run0_eq

def box12133_5_gram53 : Tree 12 := .close 20 0xb062b271b731b28060a9a6b7b184b08490849081a941a0419031ba40b4989184b084ba814081a841
private theorem box12133_5_gram53_checked : box12133_5_gram53.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram51_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram53_run (by decide +kernel)

def box12133_5_gram51 : Tree 12 := .split 5 0xa0414210b19840818031 4 8 (38431886238789) box12133_5_gram52 box12133_5_gram53
private theorem box12133_5_gram51_checked : box12133_5_gram51.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram50_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram51_run box12133_5_gram51_left_eq box12133_5_gram51_right_eq box12133_5_gram52_checked box12133_5_gram53_checked

private def box12133_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram50_right.bind (run row12133Orientation.signs 6 0xa041b580b198b08440818031))).map Grid.toRows)
private def box12133_5_gram54_run0 : Option (Grid 12) := box12133_5_gram54_run0Rows.map Grid.ofRows
private theorem box12133_5_gram54_run0_eq : (box12133_5_gram50_right.bind (run row12133Orientation.signs 6 0xa041b580b198b08440818031)) = box12133_5_gram54_run0 := by decide +kernel

private theorem box12133_5_gram54_run : box12133_5_gram50_right.bind (run row12133Orientation.signs 6 0xa041b580b198b08440818031) = box12133_5_gram54_run0 :=
  box12133_5_gram54_run0_eq

private def box12133_5_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram54_run0 0 0 4 8 (38431886238789) false).map Grid.toRows)
private def box12133_5_gram54_left : Option (Grid 12) := box12133_5_gram54_leftRows.map Grid.ofRows
private theorem box12133_5_gram54_left_eq : splitChild? row12133Orientation.signs box12133_5_gram54_run0 0 0 4 8 (38431886238789) false = box12133_5_gram54_left := by decide +kernel

private def box12133_5_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram54_run0 0 0 4 8 (38431886238789) true).map Grid.toRows)
private def box12133_5_gram54_right : Option (Grid 12) := box12133_5_gram54_rightRows.map Grid.ofRows
private theorem box12133_5_gram54_right_eq : splitChild? row12133Orientation.signs box12133_5_gram54_run0 0 0 4 8 (38431886238789) true = box12133_5_gram54_right := by decide +kernel

private def box12133_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram54_left.bind (run row12133Orientation.signs 21 0x42a551a454b8ba85b580a84050a9b084a0819081a941903151b8b498b19893849184908480434381a841))).map Grid.toRows)
private def box12133_5_gram55_run0 : Option (Grid 12) := box12133_5_gram55_run0Rows.map Grid.ofRows
private theorem box12133_5_gram55_run0_eq : (box12133_5_gram54_left.bind (run row12133Orientation.signs 21 0x42a551a454b8ba85b580a84050a9b084a0819081a941903151b8b498b19893849184908480434381a841)) = box12133_5_gram55_run0 := by decide +kernel

private theorem box12133_5_gram55_run : box12133_5_gram54_left.bind (run row12133Orientation.signs 21 0x42a551a454b8ba85b580a84050a9b084a0819081a941903151b8b498b19893849184908480434381a841) = box12133_5_gram55_run0 :=
  box12133_5_gram55_run0_eq

private def box12133_5_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram55_run0 0 0 1 10 (100805217387496) false).map Grid.toRows)
private def box12133_5_gram55_left : Option (Grid 12) := box12133_5_gram55_leftRows.map Grid.ofRows
private theorem box12133_5_gram55_left_eq : splitChild? row12133Orientation.signs box12133_5_gram55_run0 0 0 1 10 (100805217387496) false = box12133_5_gram55_left := by decide +kernel

private def box12133_5_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram55_run0 0 0 1 10 (100805217387496) true).map Grid.toRows)
private def box12133_5_gram55_right : Option (Grid 12) := box12133_5_gram55_rightRows.map Grid.ofRows
private theorem box12133_5_gram55_right_eq : splitChild? row12133Orientation.signs box12133_5_gram55_run0 0 0 1 10 (100805217387496) true = box12133_5_gram55_right := by decide +kernel

private def box12133_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram55_left.bind (run row12133Orientation.signs 21 0x43b2b432b2a142a142a02130321021baa285824042a5421054b8ba85b58050a982a5ba81a081a941a841))).map Grid.toRows)
private def box12133_5_gram56_run0 : Option (Grid 12) := box12133_5_gram56_run0Rows.map Grid.ofRows
private theorem box12133_5_gram56_run0_eq : (box12133_5_gram55_left.bind (run row12133Orientation.signs 21 0x43b2b432b2a142a142a02130321021baa285824042a5421054b8ba85b58050a982a5ba81a081a941a841)) = box12133_5_gram56_run0 := by decide +kernel

private theorem box12133_5_gram56_run : box12133_5_gram55_left.bind (run row12133Orientation.signs 21 0x43b2b432b2a142a142a02130321021baa285824042a5421054b8ba85b58050a982a5ba81a081a941a841) = box12133_5_gram56_run0 :=
  box12133_5_gram56_run0_eq

def box12133_5_gram56 : Tree 12 := .close 21 0x43b2b432b2a142a142a02130321021baa285824042a5421054b8ba85b58050a982a5ba81a081a941a841
private theorem box12133_5_gram56_checked : box12133_5_gram56.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram55_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram56_run (by decide +kernel)

private def box12133_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram55_right.bind (run row12133Orientation.signs 32 0x21a442b3b432b2a142a142512130321021ba42a5ba85a28551a454a1b5808240421051a950a954b8b398b09842a5ba819081a941b580a840213050a954b8b19882a591a4b5a1ba81a081a941a84132404210))).map Grid.toRows)
private def box12133_5_gram57_run0 : Option (Grid 12) := box12133_5_gram57_run0Rows.map Grid.ofRows
private theorem box12133_5_gram57_run0_eq : (box12133_5_gram55_right.bind (run row12133Orientation.signs 32 0x21a442b3b432b2a142a142512130321021ba42a5ba85a28551a454a1b5808240421051a950a954b8b398b09842a5ba819081a941b580a840213050a954b8b19882a591a4b5a1ba81a081a941a84132404210)) = box12133_5_gram57_run0 := by decide +kernel

private def box12133_5_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram57_run0.bind (run row12133Orientation.signs 9 0x21a442b3b432b2a142a142512130321021ba))).map Grid.toRows)
private def box12133_5_gram57_run32 : Option (Grid 12) := box12133_5_gram57_run32Rows.map Grid.ofRows
private theorem box12133_5_gram57_run32_eq : (box12133_5_gram57_run0.bind (run row12133Orientation.signs 9 0x21a442b3b432b2a142a142512130321021ba)) = box12133_5_gram57_run32 := by decide +kernel

private theorem box12133_5_gram57_run : box12133_5_gram55_right.bind (run row12133Orientation.signs 41 0x21a442b3b432b2a142a142512130321021ba42a5ba85a28551a454a1b5808240421051a950a954b8b398b09842a5ba819081a941b580a840213050a954b8b19882a591a4b5a1ba81a081a941a84132404210) = box12133_5_gram57_run32 :=
  run_from_eq row12133Orientation.signs 32 9 0x21a442b3b432b2a142a142512130321021ba42a5ba85a28551a454a1b5808240421051a950a954b8b398b09842a5ba819081a941b580a840213050a954b8b19882a591a4b5a1ba81a081a941a84132404210 box12133_5_gram57_run0_eq (box12133_5_gram57_run32_eq)

def box12133_5_gram57 : Tree 12 := .close 41 0x21a442b3b432b2a142a142512130321021ba42a5ba85a28551a454a1b5808240421051a950a954b8b398b09842a5ba819081a941b580a840213050a954b8b19882a591a4b5a1ba81a081a941a84132404210
private theorem box12133_5_gram57_checked : box12133_5_gram57.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram55_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram57_run (by decide +kernel)

def box12133_5_gram55 : Tree 12 := .split 21 0x42a551a454b8ba85b580a84050a9b084a0819081a941903151b8b498b19893849184908480434381a841 1 10 (100805217387496) box12133_5_gram56 box12133_5_gram57
private theorem box12133_5_gram55_checked : box12133_5_gram55.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram54_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram55_run box12133_5_gram55_left_eq box12133_5_gram55_right_eq box12133_5_gram56_checked box12133_5_gram57_checked

private def box12133_5_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram54_right.bind (run row12133Orientation.signs 26 0x40b8b062b2a1a25151a960a9a6b7ba8551a490845183ba41a941a041b731903154b8b4985398b19893849184ba8143814081a841))).map Grid.toRows)
private def box12133_5_gram58_run0 : Option (Grid 12) := box12133_5_gram58_run0Rows.map Grid.ofRows
private theorem box12133_5_gram58_run0_eq : (box12133_5_gram54_right.bind (run row12133Orientation.signs 26 0x40b8b062b2a1a25151a960a9a6b7ba8551a490845183ba41a941a041b731903154b8b4985398b19893849184ba8143814081a841)) = box12133_5_gram58_run0 := by decide +kernel

private theorem box12133_5_gram58_run : box12133_5_gram54_right.bind (run row12133Orientation.signs 26 0x40b8b062b2a1a25151a960a9a6b7ba8551a490845183ba41a941a041b731903154b8b4985398b19893849184ba8143814081a841) = box12133_5_gram58_run0 :=
  box12133_5_gram58_run0_eq

def box12133_5_gram58 : Tree 12 := .close 26 0x40b8b062b2a1a25151a960a9a6b7ba8551a490845183ba41a941a041b731903154b8b4985398b19893849184ba8143814081a841
private theorem box12133_5_gram58_checked : box12133_5_gram58.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram54_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram58_run (by decide +kernel)

def box12133_5_gram54 : Tree 12 := .split 6 0xa041b580b198b08440818031 4 8 (38431886238789) box12133_5_gram55 box12133_5_gram58
private theorem box12133_5_gram54_checked : box12133_5_gram54.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram50_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram54_run box12133_5_gram54_left_eq box12133_5_gram54_right_eq box12133_5_gram55_checked box12133_5_gram58_checked

def box12133_5_gram50 : Tree 12 := .split 0 0x0 1 8 (91944236588365) box12133_5_gram51 box12133_5_gram54
private theorem box12133_5_gram50_checked : box12133_5_gram50.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram38_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram50_run box12133_5_gram50_left_eq box12133_5_gram50_right_eq box12133_5_gram51_checked box12133_5_gram54_checked

def box12133_5_gram38 : Tree 12 := .split 1 0xb498 1 10 (89116408366095) box12133_5_gram39 box12133_5_gram50
private theorem box12133_5_gram38_checked : box12133_5_gram38.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram37_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram38_run box12133_5_gram38_left_eq box12133_5_gram38_right_eq box12133_5_gram39_checked box12133_5_gram50_checked

private def box12133_5_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram37_right.bind (run row12133Orientation.signs 6 0xb580b0849041b49891844081))).map Grid.toRows)
private def box12133_5_gram59_run0 : Option (Grid 12) := box12133_5_gram59_run0Rows.map Grid.ofRows
private theorem box12133_5_gram59_run0_eq : (box12133_5_gram37_right.bind (run row12133Orientation.signs 6 0xb580b0849041b49891844081)) = box12133_5_gram59_run0 := by decide +kernel

private theorem box12133_5_gram59_run : box12133_5_gram37_right.bind (run row12133Orientation.signs 6 0xb580b0849041b49891844081) = box12133_5_gram59_run0 :=
  box12133_5_gram59_run0_eq

private def box12133_5_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram59_run0 0 0 1 10 (89116408366095) false).map Grid.toRows)
private def box12133_5_gram59_left : Option (Grid 12) := box12133_5_gram59_leftRows.map Grid.ofRows
private theorem box12133_5_gram59_left_eq : splitChild? row12133Orientation.signs box12133_5_gram59_run0 0 0 1 10 (89116408366095) false = box12133_5_gram59_left := by decide +kernel

private def box12133_5_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram59_run0 0 0 1 10 (89116408366095) true).map Grid.toRows)
private def box12133_5_gram59_right : Option (Grid 12) := box12133_5_gram59_rightRows.map Grid.ofRows
private theorem box12133_5_gram59_right_eq : splitChild? row12133Orientation.signs box12133_5_gram59_run0 0 0 1 10 (89116408366095) true = box12133_5_gram59_right := by decide +kernel

private def box12133_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram59_left.bind (run row12133Orientation.signs 2 0x42a1a041))).map Grid.toRows)
private def box12133_5_gram60_run0 : Option (Grid 12) := box12133_5_gram60_run0Rows.map Grid.ofRows
private theorem box12133_5_gram60_run0_eq : (box12133_5_gram59_left.bind (run row12133Orientation.signs 2 0x42a1a041)) = box12133_5_gram60_run0 := by decide +kernel

private theorem box12133_5_gram60_run : box12133_5_gram59_left.bind (run row12133Orientation.signs 2 0x42a1a041) = box12133_5_gram60_run0 :=
  box12133_5_gram60_run0_eq

private def box12133_5_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram60_run0 0 0 1 8 (91944236588365) false).map Grid.toRows)
private def box12133_5_gram60_left : Option (Grid 12) := box12133_5_gram60_leftRows.map Grid.ofRows
private theorem box12133_5_gram60_left_eq : splitChild? row12133Orientation.signs box12133_5_gram60_run0 0 0 1 8 (91944236588365) false = box12133_5_gram60_left := by decide +kernel

private def box12133_5_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram60_run0 0 0 1 8 (91944236588365) true).map Grid.toRows)
private def box12133_5_gram60_right : Option (Grid 12) := box12133_5_gram60_rightRows.map Grid.ofRows
private theorem box12133_5_gram60_right_eq : splitChild? row12133Orientation.signs box12133_5_gram60_run0 0 0 1 8 (91944236588365) true = box12133_5_gram60_right := by decide +kernel

private def box12133_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram60_left.bind (run row12133Orientation.signs 20 0x312021b772b6b173b243b7a1b73142a0ba40324043104210b198ba85ba8491844381a0814081a841))).map Grid.toRows)
private def box12133_5_gram61_run0 : Option (Grid 12) := box12133_5_gram61_run0Rows.map Grid.ofRows
private theorem box12133_5_gram61_run0_eq : (box12133_5_gram60_left.bind (run row12133Orientation.signs 20 0x312021b772b6b173b243b7a1b73142a0ba40324043104210b198ba85ba8491844381a0814081a841)) = box12133_5_gram61_run0 := by decide +kernel

private theorem box12133_5_gram61_run : box12133_5_gram60_left.bind (run row12133Orientation.signs 20 0x312021b772b6b173b243b7a1b73142a0ba40324043104210b198ba85ba8491844381a0814081a841) = box12133_5_gram61_run0 :=
  box12133_5_gram61_run0_eq

def box12133_5_gram61 : Tree 12 := .close 20 0x312021b772b6b173b243b7a1b73142a0ba40324043104210b198ba85ba8491844381a0814081a841
private theorem box12133_5_gram61_checked : box12133_5_gram61.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram60_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram61_run (by decide +kernel)

private def box12133_5_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram60_right.bind (run row12133Orientation.signs 32 0xb2a1ba41a24142b021b0b480b2404210b173b062b7a1b2714250213054b8b598ba8560b3b243ba41b731b580958032404210b1985098ba849184b084908443814081a8418031))).map Grid.toRows)
private def box12133_5_gram62_run0 : Option (Grid 12) := box12133_5_gram62_run0Rows.map Grid.ofRows
private theorem box12133_5_gram62_run0_eq : (box12133_5_gram60_right.bind (run row12133Orientation.signs 32 0xb2a1ba41a24142b021b0b480b2404210b173b062b7a1b2714250213054b8b598ba8560b3b243ba41b731b580958032404210b1985098ba849184b084908443814081a8418031)) = box12133_5_gram62_run0 := by decide +kernel

private def box12133_5_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram62_run0.bind (run row12133Orientation.signs 3 0xb2a1ba41a241))).map Grid.toRows)
private def box12133_5_gram62_run32 : Option (Grid 12) := box12133_5_gram62_run32Rows.map Grid.ofRows
private theorem box12133_5_gram62_run32_eq : (box12133_5_gram62_run0.bind (run row12133Orientation.signs 3 0xb2a1ba41a241)) = box12133_5_gram62_run32 := by decide +kernel

private theorem box12133_5_gram62_run : box12133_5_gram60_right.bind (run row12133Orientation.signs 35 0xb2a1ba41a24142b021b0b480b2404210b173b062b7a1b2714250213054b8b598ba8560b3b243ba41b731b580958032404210b1985098ba849184b084908443814081a8418031) = box12133_5_gram62_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0xb2a1ba41a24142b021b0b480b2404210b173b062b7a1b2714250213054b8b598ba8560b3b243ba41b731b580958032404210b1985098ba849184b084908443814081a8418031 box12133_5_gram62_run0_eq (box12133_5_gram62_run32_eq)

def box12133_5_gram62 : Tree 12 := .close 35 0xb2a1ba41a24142b021b0b480b2404210b173b062b7a1b2714250213054b8b598ba8560b3b243ba41b731b580958032404210b1985098ba849184b084908443814081a8418031
private theorem box12133_5_gram62_checked : box12133_5_gram62.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram60_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram62_run (by decide +kernel)

def box12133_5_gram60 : Tree 12 := .split 2 0x42a1a041 1 8 (91944236588365) box12133_5_gram61 box12133_5_gram62
private theorem box12133_5_gram60_checked : box12133_5_gram60.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram59_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram60_run box12133_5_gram60_left_eq box12133_5_gram60_right_eq box12133_5_gram61_checked box12133_5_gram62_checked

private def box12133_5_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram59_right.bind (run row12133Orientation.signs 1 0xa041))).map Grid.toRows)
private def box12133_5_gram63_run0 : Option (Grid 12) := box12133_5_gram63_run0Rows.map Grid.ofRows
private theorem box12133_5_gram63_run0_eq : (box12133_5_gram59_right.bind (run row12133Orientation.signs 1 0xa041)) = box12133_5_gram63_run0 := by decide +kernel

private theorem box12133_5_gram63_run : box12133_5_gram59_right.bind (run row12133Orientation.signs 1 0xa041) = box12133_5_gram63_run0 :=
  box12133_5_gram63_run0_eq

private def box12133_5_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram63_run0 0 0 1 8 (91944236588365) false).map Grid.toRows)
private def box12133_5_gram63_left : Option (Grid 12) := box12133_5_gram63_leftRows.map Grid.ofRows
private theorem box12133_5_gram63_left_eq : splitChild? row12133Orientation.signs box12133_5_gram63_run0 0 0 1 8 (91944236588365) false = box12133_5_gram63_left := by decide +kernel

private def box12133_5_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram63_run0 0 0 1 8 (91944236588365) true).map Grid.toRows)
private def box12133_5_gram63_right : Option (Grid 12) := box12133_5_gram63_rightRows.map Grid.ofRows
private theorem box12133_5_gram63_right_eq : splitChild? row12133Orientation.signs box12133_5_gram63_run0 0 0 1 8 (91944236588365) true = box12133_5_gram63_right := by decide +kernel

private def box12133_5_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram63_left.bind (run row12133Orientation.signs 28 0x821082a521a551a4a2b1b27154b8b598ba85b2a1ba71b731b5809580b280ba40a840a210b198ba85ba849184b0849084a0814081a8418031))).map Grid.toRows)
private def box12133_5_gram64_run0 : Option (Grid 12) := box12133_5_gram64_run0Rows.map Grid.ofRows
private theorem box12133_5_gram64_run0_eq : (box12133_5_gram63_left.bind (run row12133Orientation.signs 28 0x821082a521a551a4a2b1b27154b8b598ba85b2a1ba71b731b5809580b280ba40a840a210b198ba85ba849184b0849084a0814081a8418031)) = box12133_5_gram64_run0 := by decide +kernel

private theorem box12133_5_gram64_run : box12133_5_gram63_left.bind (run row12133Orientation.signs 28 0x821082a521a551a4a2b1b27154b8b598ba85b2a1ba71b731b5809580b280ba40a840a210b198ba85ba849184b0849084a0814081a8418031) = box12133_5_gram64_run0 :=
  box12133_5_gram64_run0_eq

def box12133_5_gram64 : Tree 12 := .close 28 0x821082a521a551a4a2b1b27154b8b598ba85b2a1ba71b731b5809580b280ba40a840a210b198ba85ba849184b0849084a0814081a8418031
private theorem box12133_5_gram64_checked : box12133_5_gram64.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram63_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram64_run (by decide +kernel)

private def box12133_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram63_right.bind (run row12133Orientation.signs 31 0xa2b1a25121b02150ba40b240b19842a5ba859185b1a451a4b243b052425054b8b5985198ba85b5809580a84042105098ba84b084908443814081a8418031))).map Grid.toRows)
private def box12133_5_gram65_run0 : Option (Grid 12) := box12133_5_gram65_run0Rows.map Grid.ofRows
private theorem box12133_5_gram65_run0_eq : (box12133_5_gram63_right.bind (run row12133Orientation.signs 31 0xa2b1a25121b02150ba40b240b19842a5ba859185b1a451a4b243b052425054b8b5985198ba85b5809580a84042105098ba84b084908443814081a8418031)) = box12133_5_gram65_run0 := by decide +kernel

private theorem box12133_5_gram65_run : box12133_5_gram63_right.bind (run row12133Orientation.signs 31 0xa2b1a25121b02150ba40b240b19842a5ba859185b1a451a4b243b052425054b8b5985198ba85b5809580a84042105098ba84b084908443814081a8418031) = box12133_5_gram65_run0 :=
  box12133_5_gram65_run0_eq

def box12133_5_gram65 : Tree 12 := .close 31 0xa2b1a25121b02150ba40b240b19842a5ba859185b1a451a4b243b052425054b8b5985198ba85b5809580a84042105098ba84b084908443814081a8418031
private theorem box12133_5_gram65_checked : box12133_5_gram65.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram63_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram65_run (by decide +kernel)

def box12133_5_gram63 : Tree 12 := .split 1 0xa041 1 8 (91944236588365) box12133_5_gram64 box12133_5_gram65
private theorem box12133_5_gram63_checked : box12133_5_gram63.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram59_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram63_run box12133_5_gram63_left_eq box12133_5_gram63_right_eq box12133_5_gram64_checked box12133_5_gram65_checked

def box12133_5_gram59 : Tree 12 := .split 6 0xb580b0849041b49891844081 1 10 (89116408366095) box12133_5_gram60 box12133_5_gram63
private theorem box12133_5_gram59_checked : box12133_5_gram59.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram37_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram59_run box12133_5_gram59_left_eq box12133_5_gram59_right_eq box12133_5_gram60_checked box12133_5_gram63_checked

def box12133_5_gram37 : Tree 12 := .split 1 0x8031 4 8 (57880218239892) box12133_5_gram38 box12133_5_gram59
private theorem box12133_5_gram37_checked : box12133_5_gram37.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram27_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram37_run box12133_5_gram37_left_eq box12133_5_gram37_right_eq box12133_5_gram38_checked box12133_5_gram59_checked

def box12133_5_gram27 : Tree 12 := .split 0 0x0 1 8 (69132184190016) box12133_5_gram28 box12133_5_gram37
theorem box12133_5_gram27_checked : box12133_5_gram27.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram27_run box12133_5_gram27_left_eq box12133_5_gram27_right_eq box12133_5_gram28_checked box12133_5_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07.Bounds

/-! # Gram checks for row 12133 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram29_left.bind (run row12133Orientation.signs 5 0x96b88671a04161838731))).map Grid.toRows)
private def box12133_7_gram30_run0 : Option (Grid 12) := box12133_7_gram30_run0Rows.map Grid.ofRows
private theorem box12133_7_gram30_run0_eq : (box12133_7_gram29_left.bind (run row12133Orientation.signs 5 0x96b88671a04161838731)) = box12133_7_gram30_run0 := by decide +kernel

private theorem box12133_7_gram30_run : box12133_7_gram29_left.bind (run row12133Orientation.signs 5 0x96b88671a04161838731) = box12133_7_gram30_run0 :=
  box12133_7_gram30_run0_eq

private def box12133_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram30_run0 0 0 4 8 (59749611115153) false).map Grid.toRows)
private def box12133_7_gram30_left : Option (Grid 12) := box12133_7_gram30_leftRows.map Grid.ofRows
private theorem box12133_7_gram30_left_eq : splitChild? row12133Orientation.signs box12133_7_gram30_run0 0 0 4 8 (59749611115153) false = box12133_7_gram30_left := by decide +kernel

private def box12133_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram30_run0 0 0 4 8 (59749611115153) true).map Grid.toRows)
private def box12133_7_gram30_right : Option (Grid 12) := box12133_7_gram30_rightRows.map Grid.ofRows
private theorem box12133_7_gram30_right_eq : splitChild? row12133Orientation.signs box12133_7_gram30_run0 0 0 4 8 (59749611115153) true = box12133_7_gram30_right := by decide +kernel

private def box12133_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram30_left.bind (run row12133Orientation.signs 6 0xb580b0844310b49864a74081))).map Grid.toRows)
private def box12133_7_gram31_run0 : Option (Grid 12) := box12133_7_gram31_run0Rows.map Grid.ofRows
private theorem box12133_7_gram31_run0_eq : (box12133_7_gram30_left.bind (run row12133Orientation.signs 6 0xb580b0844310b49864a74081)) = box12133_7_gram31_run0 := by decide +kernel

private theorem box12133_7_gram31_run : box12133_7_gram30_left.bind (run row12133Orientation.signs 6 0xb580b0844310b49864a74081) = box12133_7_gram31_run0 :=
  box12133_7_gram31_run0_eq

private def box12133_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram31_run0 0 0 1 10 (90745389818228) false).map Grid.toRows)
private def box12133_7_gram31_left : Option (Grid 12) := box12133_7_gram31_leftRows.map Grid.ofRows
private theorem box12133_7_gram31_left_eq : splitChild? row12133Orientation.signs box12133_7_gram31_run0 0 0 1 10 (90745389818228) false = box12133_7_gram31_left := by decide +kernel

private def box12133_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram31_run0 0 0 1 10 (90745389818228) true).map Grid.toRows)
private def box12133_7_gram31_right : Option (Grid 12) := box12133_7_gram31_rightRows.map Grid.ofRows
private theorem box12133_7_gram31_right_eq : splitChild? row12133Orientation.signs box12133_7_gram31_run0 0 0 1 10 (90745389818228) true = box12133_7_gram31_right := by decide +kernel

private def box12133_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram31_left.bind (run row12133Orientation.signs 7 0x21303240421042a0a081a841a041))).map Grid.toRows)
private def box12133_7_gram32_run0 : Option (Grid 12) := box12133_7_gram32_run0Rows.map Grid.ofRows
private theorem box12133_7_gram32_run0_eq : (box12133_7_gram31_left.bind (run row12133Orientation.signs 7 0x21303240421042a0a081a841a041)) = box12133_7_gram32_run0 := by decide +kernel

private theorem box12133_7_gram32_run : box12133_7_gram31_left.bind (run row12133Orientation.signs 7 0x21303240421042a0a081a841a041) = box12133_7_gram32_run0 :=
  box12133_7_gram32_run0_eq

private def box12133_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram32_run0 0 0 1 8 (48187109742757) false).map Grid.toRows)
private def box12133_7_gram32_left : Option (Grid 12) := box12133_7_gram32_leftRows.map Grid.ofRows
private theorem box12133_7_gram32_left_eq : splitChild? row12133Orientation.signs box12133_7_gram32_run0 0 0 1 8 (48187109742757) false = box12133_7_gram32_left := by decide +kernel

private def box12133_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram32_run0 0 0 1 8 (48187109742757) true).map Grid.toRows)
private def box12133_7_gram32_right : Option (Grid 12) := box12133_7_gram32_rightRows.map Grid.ofRows
private theorem box12133_7_gram32_right_eq : splitChild? row12133Orientation.signs box12133_7_gram32_run0 0 0 1 8 (48187109742757) true = box12133_7_gram32_right := by decide +kernel

private def box12133_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram32_left.bind (run row12133Orientation.signs 11 0x40b3b062b27143106084b783b1834081867180418731))).map Grid.toRows)
private def box12133_7_gram33_run0 : Option (Grid 12) := box12133_7_gram33_run0Rows.map Grid.ofRows
private theorem box12133_7_gram33_run0_eq : (box12133_7_gram32_left.bind (run row12133Orientation.signs 11 0x40b3b062b27143106084b783b1834081867180418731)) = box12133_7_gram33_run0 := by decide +kernel

private theorem box12133_7_gram33_run : box12133_7_gram32_left.bind (run row12133Orientation.signs 11 0x40b3b062b27143106084b783b1834081867180418731) = box12133_7_gram33_run0 :=
  box12133_7_gram33_run0_eq

def box12133_7_gram33 : Tree 12 := .close 11 0x40b3b062b27143106084b783b1834081867180418731
private theorem box12133_7_gram33_checked : box12133_7_gram33.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram32_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram33_run (by decide +kernel)

private def box12133_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram32_right.bind (run row12133Orientation.signs 32 0x432142b021b0b180b240b140b42021ba42b8a285ba94b184b084b062b432b2a14281ba40824032402130b420321021a992b8a2856084b062b2a14281867142a08240213064206120ba85a2856084ba81a04142a0b58082403240642043104210b19882a5a9849184b0844381a0814081a8718671a84187318031))).map Grid.toRows)
private def box12133_7_gram34_run0 : Option (Grid 12) := box12133_7_gram34_run0Rows.map Grid.ofRows
private theorem box12133_7_gram34_run0_eq : (box12133_7_gram32_right.bind (run row12133Orientation.signs 32 0x432142b021b0b180b240b140b42021ba42b8a285ba94b184b084b062b432b2a14281ba40824032402130b420321021a992b8a2856084b062b2a14281867142a08240213064206120ba85a2856084ba81a04142a0b58082403240642043104210b19882a5a9849184b0844381a0814081a8718671a84187318031)) = box12133_7_gram34_run0 := by decide +kernel

private def box12133_7_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram34_run0.bind (run row12133Orientation.signs 29 0x432142b021b0b180b240b140b42021ba42b8a285ba94b184b084b062b432b2a14281ba40824032402130b420321021a992b8a2856084b062b2a1))).map Grid.toRows)
private def box12133_7_gram34_run32 : Option (Grid 12) := box12133_7_gram34_run32Rows.map Grid.ofRows
private theorem box12133_7_gram34_run32_eq : (box12133_7_gram34_run0.bind (run row12133Orientation.signs 29 0x432142b021b0b180b240b140b42021ba42b8a285ba94b184b084b062b432b2a14281ba40824032402130b420321021a992b8a2856084b062b2a1)) = box12133_7_gram34_run32 := by decide +kernel

private theorem box12133_7_gram34_run : box12133_7_gram32_right.bind (run row12133Orientation.signs 61 0x432142b021b0b180b240b140b42021ba42b8a285ba94b184b084b062b432b2a14281ba40824032402130b420321021a992b8a2856084b062b2a14281867142a08240213064206120ba85a2856084ba81a04142a0b58082403240642043104210b19882a5a9849184b0844381a0814081a8718671a84187318031) = box12133_7_gram34_run32 :=
  run_from_eq row12133Orientation.signs 32 29 0x432142b021b0b180b240b140b42021ba42b8a285ba94b184b084b062b432b2a14281ba40824032402130b420321021a992b8a2856084b062b2a14281867142a08240213064206120ba85a2856084ba81a04142a0b58082403240642043104210b19882a5a9849184b0844381a0814081a8718671a84187318031 box12133_7_gram34_run0_eq (box12133_7_gram34_run32_eq)

def box12133_7_gram34 : Tree 12 := .close 61 0x432142b021b0b180b240b140b42021ba42b8a285ba94b184b084b062b432b2a14281ba40824032402130b420321021a992b8a2856084b062b2a14281867142a08240213064206120ba85a2856084ba81a04142a0b58082403240642043104210b19882a5a9849184b0844381a0814081a8718671a84187318031
private theorem box12133_7_gram34_checked : box12133_7_gram34.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram32_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram34_run (by decide +kernel)

def box12133_7_gram32 : Tree 12 := .split 7 0x21303240421042a0a081a841a041 1 8 (48187109742757) box12133_7_gram33 box12133_7_gram34
private theorem box12133_7_gram32_checked : box12133_7_gram32.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram31_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram32_run box12133_7_gram32_left_eq box12133_7_gram32_right_eq box12133_7_gram33_checked box12133_7_gram34_checked

private def box12133_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram31_right.bind (run row12133Orientation.signs 2 0x42a0a041))).map Grid.toRows)
private def box12133_7_gram35_run0 : Option (Grid 12) := box12133_7_gram35_run0Rows.map Grid.ofRows
private theorem box12133_7_gram35_run0_eq : (box12133_7_gram31_right.bind (run row12133Orientation.signs 2 0x42a0a041)) = box12133_7_gram35_run0 := by decide +kernel

private theorem box12133_7_gram35_run : box12133_7_gram31_right.bind (run row12133Orientation.signs 2 0x42a0a041) = box12133_7_gram35_run0 :=
  box12133_7_gram35_run0_eq

private def box12133_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram35_run0 0 0 1 8 (48187109742757) false).map Grid.toRows)
private def box12133_7_gram35_left : Option (Grid 12) := box12133_7_gram35_leftRows.map Grid.ofRows
private theorem box12133_7_gram35_left_eq : splitChild? row12133Orientation.signs box12133_7_gram35_run0 0 0 1 8 (48187109742757) false = box12133_7_gram35_left := by decide +kernel

private def box12133_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram35_run0 0 0 1 8 (48187109742757) true).map Grid.toRows)
private def box12133_7_gram35_right : Option (Grid 12) := box12133_7_gram35_rightRows.map Grid.ofRows
private theorem box12133_7_gram35_right_eq : splitChild? row12133Orientation.signs box12133_7_gram35_run0 0 0 1 8 (48187109742757) true = box12133_7_gram35_right := by decide +kernel

private def box12133_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram35_left.bind (run row12133Orientation.signs 26 0xb062b240b084b243b062b2a1ba814081843142a021a0a84032404310a2104210ba856084b1834381a08140818671a84180418731))).map Grid.toRows)
private def box12133_7_gram36_run0 : Option (Grid 12) := box12133_7_gram36_run0Rows.map Grid.ofRows
private theorem box12133_7_gram36_run0_eq : (box12133_7_gram35_left.bind (run row12133Orientation.signs 26 0xb062b240b084b243b062b2a1ba814081843142a021a0a84032404310a2104210ba856084b1834381a08140818671a84180418731)) = box12133_7_gram36_run0 := by decide +kernel

private theorem box12133_7_gram36_run : box12133_7_gram35_left.bind (run row12133Orientation.signs 26 0xb062b240b084b243b062b2a1ba814081843142a021a0a84032404310a2104210ba856084b1834381a08140818671a84180418731) = box12133_7_gram36_run0 :=
  box12133_7_gram36_run0_eq

def box12133_7_gram36 : Tree 12 := .close 26 0xb062b240b084b243b062b2a1ba814081843142a021a0a84032404310a2104210ba856084b1834381a08140818671a84180418731
private theorem box12133_7_gram36_checked : box12133_7_gram36.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram35_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram36_run (by decide +kernel)

private def box12133_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram35_right.bind (run row12133Orientation.signs 32 0xb1a2b132b2a1ba40b3402130321021baa285ba94b184b084b062b2a1b480ba40824021304210a285b1846084b0628671b480b2408240324021306420612042106084b062b2a18671ba4032402130642061204210a2856084b062b2a18671ba40824032402130642061204210ba85a2856084b062b27142a0a84082403240213064206084b243ba81b7818671a04142a0b5803240642043104210b1989184b0844381a0814081a84187318031))).map Grid.toRows)
private def box12133_7_gram37_run0 : Option (Grid 12) := box12133_7_gram37_run0Rows.map Grid.ofRows
private theorem box12133_7_gram37_run0_eq : (box12133_7_gram35_right.bind (run row12133Orientation.signs 32 0xb1a2b132b2a1ba40b3402130321021baa285ba94b184b084b062b2a1b480ba40824021304210a285b1846084b0628671b480b2408240324021306420612042106084b062b2a18671ba4032402130642061204210a2856084b062b2a18671ba40824032402130642061204210ba85a2856084b062b27142a0a84082403240213064206084b243ba81b7818671a04142a0b5803240642043104210b1989184b0844381a0814081a84187318031)) = box12133_7_gram37_run0 := by decide +kernel

private def box12133_7_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram37_run0.bind (run row12133Orientation.signs 32 0xb1a2b132b2a1ba40b3402130321021baa285ba94b184b084b062b2a1b480ba40824021304210a285b1846084b0628671b480b2408240324021306420612042106084b062b2a18671ba4032402130642061204210a2856084b062b2a18671ba40824032402130642061204210))).map Grid.toRows)
private def box12133_7_gram37_run32 : Option (Grid 12) := box12133_7_gram37_run32Rows.map Grid.ofRows
private theorem box12133_7_gram37_run32_eq : (box12133_7_gram37_run0.bind (run row12133Orientation.signs 32 0xb1a2b132b2a1ba40b3402130321021baa285ba94b184b084b062b2a1b480ba40824021304210a285b1846084b0628671b480b2408240324021306420612042106084b062b2a18671ba4032402130642061204210a2856084b062b2a18671ba40824032402130642061204210)) = box12133_7_gram37_run32 := by decide +kernel

private def box12133_7_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram37_run32.bind (run row12133Orientation.signs 22 0xb1a2b132b2a1ba40b3402130321021baa285ba94b184b084b062b2a1b480ba40824021304210a285b1846084))).map Grid.toRows)
private def box12133_7_gram37_run64 : Option (Grid 12) := box12133_7_gram37_run64Rows.map Grid.ofRows
private theorem box12133_7_gram37_run64_eq : (box12133_7_gram37_run32.bind (run row12133Orientation.signs 22 0xb1a2b132b2a1ba40b3402130321021baa285ba94b184b084b062b2a1b480ba40824021304210a285b1846084)) = box12133_7_gram37_run64 := by decide +kernel

private theorem box12133_7_gram37_run : box12133_7_gram35_right.bind (run row12133Orientation.signs 86 0xb1a2b132b2a1ba40b3402130321021baa285ba94b184b084b062b2a1b480ba40824021304210a285b1846084b0628671b480b2408240324021306420612042106084b062b2a18671ba4032402130642061204210a2856084b062b2a18671ba40824032402130642061204210ba85a2856084b062b27142a0a84082403240213064206084b243ba81b7818671a04142a0b5803240642043104210b1989184b0844381a0814081a84187318031) = box12133_7_gram37_run64 :=
  run_from_eq row12133Orientation.signs 32 54 0xb1a2b132b2a1ba40b3402130321021baa285ba94b184b084b062b2a1b480ba40824021304210a285b1846084b0628671b480b2408240324021306420612042106084b062b2a18671ba4032402130642061204210a2856084b062b2a18671ba40824032402130642061204210ba85a2856084b062b27142a0a84082403240213064206084b243ba81b7818671a04142a0b5803240642043104210b1989184b0844381a0814081a84187318031 box12133_7_gram37_run0_eq (run_from_eq row12133Orientation.signs 32 22 0xb1a2b132b2a1ba40b3402130321021baa285ba94b184b084b062b2a1b480ba40824021304210a285b1846084b0628671b480b2408240324021306420612042106084b062b2a18671ba4032402130642061204210a2856084b062b2a18671ba40824032402130642061204210 box12133_7_gram37_run32_eq (box12133_7_gram37_run64_eq))

def box12133_7_gram37 : Tree 12 := .close 86 0xb1a2b132b2a1ba40b3402130321021baa285ba94b184b084b062b2a1b480ba40824021304210a285b1846084b0628671b480b2408240324021306420612042106084b062b2a18671ba4032402130642061204210a2856084b062b2a18671ba40824032402130642061204210ba85a2856084b062b27142a0a84082403240213064206084b243ba81b7818671a04142a0b5803240642043104210b1989184b0844381a0814081a84187318031
private theorem box12133_7_gram37_checked : box12133_7_gram37.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram35_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram37_run (by decide +kernel)

def box12133_7_gram35 : Tree 12 := .split 2 0x42a0a041 1 8 (48187109742757) box12133_7_gram36 box12133_7_gram37
private theorem box12133_7_gram35_checked : box12133_7_gram35.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram31_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram35_run box12133_7_gram35_left_eq box12133_7_gram35_right_eq box12133_7_gram36_checked box12133_7_gram37_checked

def box12133_7_gram31 : Tree 12 := .split 6 0xb580b0844310b49864a74081 1 10 (90745389818228) box12133_7_gram32 box12133_7_gram35
private theorem box12133_7_gram31_checked : box12133_7_gram31.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram30_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram31_run box12133_7_gram31_left_eq box12133_7_gram31_right_eq box12133_7_gram32_checked box12133_7_gram35_checked

private def box12133_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram30_right.bind (run row12133Orientation.signs 28 0xb062b240b076b08460848671b2717031403164a771b361b37483b243b73142a04310421064b9b498b19891844381a08170814081a8418041))).map Grid.toRows)
private def box12133_7_gram38_run0 : Option (Grid 12) := box12133_7_gram38_run0Rows.map Grid.ofRows
private theorem box12133_7_gram38_run0_eq : (box12133_7_gram30_right.bind (run row12133Orientation.signs 28 0xb062b240b076b08460848671b2717031403164a771b361b37483b243b73142a04310421064b9b498b19891844381a08170814081a8418041)) = box12133_7_gram38_run0 := by decide +kernel

private theorem box12133_7_gram38_run : box12133_7_gram30_right.bind (run row12133Orientation.signs 28 0xb062b240b076b08460848671b2717031403164a771b361b37483b243b73142a04310421064b9b498b19891844381a08170814081a8418041) = box12133_7_gram38_run0 :=
  box12133_7_gram38_run0_eq

def box12133_7_gram38 : Tree 12 := .close 28 0xb062b240b076b08460848671b2717031403164a771b361b37483b243b73142a04310421064b9b498b19891844381a08170814081a8418041
private theorem box12133_7_gram38_checked : box12133_7_gram38.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram38_run (by decide +kernel)

def box12133_7_gram30 : Tree 12 := .split 5 0x96b88671a04161838731 4 8 (59749611115153) box12133_7_gram31 box12133_7_gram38
theorem box12133_7_gram30_checked : box12133_7_gram30.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram30_run box12133_7_gram30_left_eq box12133_7_gram30_right_eq box12133_7_gram31_checked box12133_7_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

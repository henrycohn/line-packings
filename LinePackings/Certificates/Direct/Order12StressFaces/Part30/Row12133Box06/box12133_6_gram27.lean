module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box06.Bounds

/-! # Gram checks for row 12133 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_6_gram27_run : box12133_6_gram3_right.bind (run row12133Orientation.signs 0 0x0) = box12133_6_gram3_right :=
  run_from_zero row12133Orientation.signs 0 box12133_6_gram3_right

private def box12133_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram3_right 0 0 1 8 (69984104083915) false).map Grid.toRows)
private def box12133_6_gram27_left : Option (Grid 12) := box12133_6_gram27_leftRows.map Grid.ofRows
private theorem box12133_6_gram27_left_eq : splitChild? row12133Orientation.signs box12133_6_gram3_right 0 0 1 8 (69984104083915) false = box12133_6_gram27_left := by decide +kernel

private def box12133_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram3_right 0 0 1 8 (69984104083915) true).map Grid.toRows)
private def box12133_6_gram27_right : Option (Grid 12) := box12133_6_gram27_rightRows.map Grid.ofRows
private theorem box12133_6_gram27_right_eq : splitChild? row12133Orientation.signs box12133_6_gram3_right 0 0 1 8 (69984104083915) true = box12133_6_gram27_right := by decide +kernel

private def box12133_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram27_left.bind (run row12133Orientation.signs 5 0x96b88671a04161838731))).map Grid.toRows)
private def box12133_6_gram28_run0 : Option (Grid 12) := box12133_6_gram28_run0Rows.map Grid.ofRows
private theorem box12133_6_gram28_run0_eq : (box12133_6_gram27_left.bind (run row12133Orientation.signs 5 0x96b88671a04161838731)) = box12133_6_gram28_run0 := by decide +kernel

private theorem box12133_6_gram28_run : box12133_6_gram27_left.bind (run row12133Orientation.signs 5 0x96b88671a04161838731) = box12133_6_gram28_run0 :=
  box12133_6_gram28_run0_eq

private def box12133_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram28_run0 0 0 4 8 (58814140639893) false).map Grid.toRows)
private def box12133_6_gram28_left : Option (Grid 12) := box12133_6_gram28_leftRows.map Grid.ofRows
private theorem box12133_6_gram28_left_eq : splitChild? row12133Orientation.signs box12133_6_gram28_run0 0 0 4 8 (58814140639893) false = box12133_6_gram28_left := by decide +kernel

private def box12133_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram28_run0 0 0 4 8 (58814140639893) true).map Grid.toRows)
private def box12133_6_gram28_right : Option (Grid 12) := box12133_6_gram28_rightRows.map Grid.ofRows
private theorem box12133_6_gram28_right_eq : splitChild? row12133Orientation.signs box12133_6_gram28_run0 0 0 4 8 (58814140639893) true = box12133_6_gram28_right := by decide +kernel

private def box12133_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram28_left.bind (run row12133Orientation.signs 3 0x4310b4984081))).map Grid.toRows)
private def box12133_6_gram29_run0 : Option (Grid 12) := box12133_6_gram29_run0Rows.map Grid.ofRows
private theorem box12133_6_gram29_run0_eq : (box12133_6_gram28_left.bind (run row12133Orientation.signs 3 0x4310b4984081)) = box12133_6_gram29_run0 := by decide +kernel

private theorem box12133_6_gram29_run : box12133_6_gram28_left.bind (run row12133Orientation.signs 3 0x4310b4984081) = box12133_6_gram29_run0 :=
  box12133_6_gram29_run0_eq

private def box12133_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram29_run0 0 0 1 10 (89930292986377) false).map Grid.toRows)
private def box12133_6_gram29_left : Option (Grid 12) := box12133_6_gram29_leftRows.map Grid.ofRows
private theorem box12133_6_gram29_left_eq : splitChild? row12133Orientation.signs box12133_6_gram29_run0 0 0 1 10 (89930292986377) false = box12133_6_gram29_left := by decide +kernel

private def box12133_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram29_run0 0 0 1 10 (89930292986377) true).map Grid.toRows)
private def box12133_6_gram29_right : Option (Grid 12) := box12133_6_gram29_rightRows.map Grid.ofRows
private theorem box12133_6_gram29_right_eq : splitChild? row12133Orientation.signs box12133_6_gram29_run0 0 0 1 10 (89930292986377) true = box12133_6_gram29_right := by decide +kernel

private def box12133_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram29_left.bind (run row12133Orientation.signs 10 0x21303240421021303240421042a0a081a841a041))).map Grid.toRows)
private def box12133_6_gram30_run0 : Option (Grid 12) := box12133_6_gram30_run0Rows.map Grid.ofRows
private theorem box12133_6_gram30_run0_eq : (box12133_6_gram29_left.bind (run row12133Orientation.signs 10 0x21303240421021303240421042a0a081a841a041)) = box12133_6_gram30_run0 := by decide +kernel

private theorem box12133_6_gram30_run : box12133_6_gram29_left.bind (run row12133Orientation.signs 10 0x21303240421021303240421042a0a081a841a041) = box12133_6_gram30_run0 :=
  box12133_6_gram30_run0_eq

private def box12133_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram30_run0 0 0 1 8 (47252465683394) false).map Grid.toRows)
private def box12133_6_gram30_left : Option (Grid 12) := box12133_6_gram30_leftRows.map Grid.ofRows
private theorem box12133_6_gram30_left_eq : splitChild? row12133Orientation.signs box12133_6_gram30_run0 0 0 1 8 (47252465683394) false = box12133_6_gram30_left := by decide +kernel

private def box12133_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram30_run0 0 0 1 8 (47252465683394) true).map Grid.toRows)
private def box12133_6_gram30_right : Option (Grid 12) := box12133_6_gram30_rightRows.map Grid.ofRows
private theorem box12133_6_gram30_right_eq : splitChild? row12133Orientation.signs box12133_6_gram30_run0 0 0 1 8 (47252465683394) true = box12133_6_gram30_right := by decide +kernel

private def box12133_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram30_left.bind (run row12133Orientation.signs 8 0x87a1a871a84087a1a0814081a8418041))).map Grid.toRows)
private def box12133_6_gram31_run0 : Option (Grid 12) := box12133_6_gram31_run0Rows.map Grid.ofRows
private theorem box12133_6_gram31_run0_eq : (box12133_6_gram30_left.bind (run row12133Orientation.signs 8 0x87a1a871a84087a1a0814081a8418041)) = box12133_6_gram31_run0 := by decide +kernel

private theorem box12133_6_gram31_run : box12133_6_gram30_left.bind (run row12133Orientation.signs 8 0x87a1a871a84087a1a0814081a8418041) = box12133_6_gram31_run0 :=
  box12133_6_gram31_run0_eq

def box12133_6_gram31 : Tree 12 := .close 8 0x87a1a871a84087a1a0814081a8418041
private theorem box12133_6_gram31_checked : box12133_6_gram31.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram30_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram31_run (by decide +kernel)

private def box12133_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram30_right.bind (run row12133Orientation.signs 32 0x40b343b2b062b342b4326032b2a142a14281b480ba402130321021a992b8a28591a2b062b2a192a18240213092b8ba85a2856084b243ba81428142a0b58082403240642043104210b19882a5a9849184b084a0814081a8718671a84187318031))).map Grid.toRows)
private def box12133_6_gram32_run0 : Option (Grid 12) := box12133_6_gram32_run0Rows.map Grid.ofRows
private theorem box12133_6_gram32_run0_eq : (box12133_6_gram30_right.bind (run row12133Orientation.signs 32 0x40b343b2b062b342b4326032b2a142a14281b480ba402130321021a992b8a28591a2b062b2a192a18240213092b8ba85a2856084b243ba81428142a0b58082403240642043104210b19882a5a9849184b084a0814081a8718671a84187318031)) = box12133_6_gram32_run0 := by decide +kernel

private def box12133_6_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram32_run0.bind (run row12133Orientation.signs 16 0x40b343b2b062b342b4326032b2a142a14281b480ba402130321021a992b8a285))).map Grid.toRows)
private def box12133_6_gram32_run32 : Option (Grid 12) := box12133_6_gram32_run32Rows.map Grid.ofRows
private theorem box12133_6_gram32_run32_eq : (box12133_6_gram32_run0.bind (run row12133Orientation.signs 16 0x40b343b2b062b342b4326032b2a142a14281b480ba402130321021a992b8a285)) = box12133_6_gram32_run32 := by decide +kernel

private theorem box12133_6_gram32_run : box12133_6_gram30_right.bind (run row12133Orientation.signs 48 0x40b343b2b062b342b4326032b2a142a14281b480ba402130321021a992b8a28591a2b062b2a192a18240213092b8ba85a2856084b243ba81428142a0b58082403240642043104210b19882a5a9849184b084a0814081a8718671a84187318031) = box12133_6_gram32_run32 :=
  run_from_eq row12133Orientation.signs 32 16 0x40b343b2b062b342b4326032b2a142a14281b480ba402130321021a992b8a28591a2b062b2a192a18240213092b8ba85a2856084b243ba81428142a0b58082403240642043104210b19882a5a9849184b084a0814081a8718671a84187318031 box12133_6_gram32_run0_eq (box12133_6_gram32_run32_eq)

def box12133_6_gram32 : Tree 12 := .close 48 0x40b343b2b062b342b4326032b2a142a14281b480ba402130321021a992b8a28591a2b062b2a192a18240213092b8ba85a2856084b243ba81428142a0b58082403240642043104210b19882a5a9849184b084a0814081a8718671a84187318031
private theorem box12133_6_gram32_checked : box12133_6_gram32.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram30_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram32_run (by decide +kernel)

def box12133_6_gram30 : Tree 12 := .split 10 0x21303240421021303240421042a0a081a841a041 1 8 (47252465683394) box12133_6_gram31 box12133_6_gram32
private theorem box12133_6_gram30_checked : box12133_6_gram30.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram29_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram30_run box12133_6_gram30_left_eq box12133_6_gram30_right_eq box12133_6_gram31_checked box12133_6_gram32_checked

private def box12133_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram29_right.bind (run row12133Orientation.signs 2 0x42a0a041))).map Grid.toRows)
private def box12133_6_gram33_run0 : Option (Grid 12) := box12133_6_gram33_run0Rows.map Grid.ofRows
private theorem box12133_6_gram33_run0_eq : (box12133_6_gram29_right.bind (run row12133Orientation.signs 2 0x42a0a041)) = box12133_6_gram33_run0 := by decide +kernel

private theorem box12133_6_gram33_run : box12133_6_gram29_right.bind (run row12133Orientation.signs 2 0x42a0a041) = box12133_6_gram33_run0 :=
  box12133_6_gram33_run0_eq

private def box12133_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram33_run0 0 0 1 8 (47252465683394) false).map Grid.toRows)
private def box12133_6_gram33_left : Option (Grid 12) := box12133_6_gram33_leftRows.map Grid.ofRows
private theorem box12133_6_gram33_left_eq : splitChild? row12133Orientation.signs box12133_6_gram33_run0 0 0 1 8 (47252465683394) false = box12133_6_gram33_left := by decide +kernel

private def box12133_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram33_run0 0 0 1 8 (47252465683394) true).map Grid.toRows)
private def box12133_6_gram33_right : Option (Grid 12) := box12133_6_gram33_rightRows.map Grid.ofRows
private theorem box12133_6_gram33_right_eq : splitChild? row12133Orientation.signs box12133_6_gram33_run0 0 0 1 8 (47252465683394) true = box12133_6_gram33_right := by decide +kernel

private def box12133_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram33_left.bind (run row12133Orientation.signs 20 0xb062b2a1ba85a2856084ba81a8718671b580a840824064204210b084b183a0814081a84180418731))).map Grid.toRows)
private def box12133_6_gram34_run0 : Option (Grid 12) := box12133_6_gram34_run0Rows.map Grid.ofRows
private theorem box12133_6_gram34_run0_eq : (box12133_6_gram33_left.bind (run row12133Orientation.signs 20 0xb062b2a1ba85a2856084ba81a8718671b580a840824064204210b084b183a0814081a84180418731)) = box12133_6_gram34_run0 := by decide +kernel

private theorem box12133_6_gram34_run : box12133_6_gram33_left.bind (run row12133Orientation.signs 20 0xb062b2a1ba85a2856084ba81a8718671b580a840824064204210b084b183a0814081a84180418731) = box12133_6_gram34_run0 :=
  box12133_6_gram34_run0_eq

def box12133_6_gram34 : Tree 12 := .close 20 0xb062b2a1ba85a2856084ba81a8718671b580a840824064204210b084b183a0814081a84180418731
private theorem box12133_6_gram34_checked : box12133_6_gram34.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram33_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram34_run (by decide +kernel)

private def box12133_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram33_right.bind (run row12133Orientation.signs 32 0xba32ba212130321021baa285ba94b184b480ba40b062b2406084b062b2a18671ba4082402130642061204210ba85a2856084b062b27142a0a84082403240213064206084b243ba81b7818671a341a04142a0b5803240642043104210b1989184b0844381a0814081a84187318031))).map Grid.toRows)
private def box12133_6_gram35_run0 : Option (Grid 12) := box12133_6_gram35_run0Rows.map Grid.ofRows
private theorem box12133_6_gram35_run0_eq : (box12133_6_gram33_right.bind (run row12133Orientation.signs 32 0xba32ba212130321021baa285ba94b184b480ba40b062b2406084b062b2a18671ba4082402130642061204210ba85a2856084b062b27142a0a84082403240213064206084b243ba81b7818671a341a04142a0b5803240642043104210b1989184b0844381a0814081a84187318031)) = box12133_6_gram35_run0 := by decide +kernel

private def box12133_6_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram35_run0.bind (run row12133Orientation.signs 23 0xba32ba212130321021baa285ba94b184b480ba40b062b2406084b062b2a18671ba4082402130642061204210ba85))).map Grid.toRows)
private def box12133_6_gram35_run32 : Option (Grid 12) := box12133_6_gram35_run32Rows.map Grid.ofRows
private theorem box12133_6_gram35_run32_eq : (box12133_6_gram35_run0.bind (run row12133Orientation.signs 23 0xba32ba212130321021baa285ba94b184b480ba40b062b2406084b062b2a18671ba4082402130642061204210ba85)) = box12133_6_gram35_run32 := by decide +kernel

private theorem box12133_6_gram35_run : box12133_6_gram33_right.bind (run row12133Orientation.signs 55 0xba32ba212130321021baa285ba94b184b480ba40b062b2406084b062b2a18671ba4082402130642061204210ba85a2856084b062b27142a0a84082403240213064206084b243ba81b7818671a341a04142a0b5803240642043104210b1989184b0844381a0814081a84187318031) = box12133_6_gram35_run32 :=
  run_from_eq row12133Orientation.signs 32 23 0xba32ba212130321021baa285ba94b184b480ba40b062b2406084b062b2a18671ba4082402130642061204210ba85a2856084b062b27142a0a84082403240213064206084b243ba81b7818671a341a04142a0b5803240642043104210b1989184b0844381a0814081a84187318031 box12133_6_gram35_run0_eq (box12133_6_gram35_run32_eq)

def box12133_6_gram35 : Tree 12 := .close 55 0xba32ba212130321021baa285ba94b184b480ba40b062b2406084b062b2a18671ba4082402130642061204210ba85a2856084b062b27142a0a84082403240213064206084b243ba81b7818671a341a04142a0b5803240642043104210b1989184b0844381a0814081a84187318031
private theorem box12133_6_gram35_checked : box12133_6_gram35.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram33_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram35_run (by decide +kernel)

def box12133_6_gram33 : Tree 12 := .split 2 0x42a0a041 1 8 (47252465683394) box12133_6_gram34 box12133_6_gram35
private theorem box12133_6_gram33_checked : box12133_6_gram33.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram29_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram33_run box12133_6_gram33_left_eq box12133_6_gram33_right_eq box12133_6_gram34_checked box12133_6_gram35_checked

def box12133_6_gram29 : Tree 12 := .split 3 0x4310b4984081 1 10 (89930292986377) box12133_6_gram30 box12133_6_gram33
private theorem box12133_6_gram29_checked : box12133_6_gram29.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram28_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram29_run box12133_6_gram29_left_eq box12133_6_gram29_right_eq box12133_6_gram30_checked box12133_6_gram33_checked

private def box12133_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram28_right.bind (run row12133Orientation.signs 27 0xb062b0846084b243867180418731403132404310421064a771b361b37483403142a0431064b9b498b19891844381a0814081a8418041))).map Grid.toRows)
private def box12133_6_gram36_run0 : Option (Grid 12) := box12133_6_gram36_run0Rows.map Grid.ofRows
private theorem box12133_6_gram36_run0_eq : (box12133_6_gram28_right.bind (run row12133Orientation.signs 27 0xb062b0846084b243867180418731403132404310421064a771b361b37483403142a0431064b9b498b19891844381a0814081a8418041)) = box12133_6_gram36_run0 := by decide +kernel

private theorem box12133_6_gram36_run : box12133_6_gram28_right.bind (run row12133Orientation.signs 27 0xb062b0846084b243867180418731403132404310421064a771b361b37483403142a0431064b9b498b19891844381a0814081a8418041) = box12133_6_gram36_run0 :=
  box12133_6_gram36_run0_eq

def box12133_6_gram36 : Tree 12 := .close 27 0xb062b0846084b243867180418731403132404310421064a771b361b37483403142a0431064b9b498b19891844381a0814081a8418041
private theorem box12133_6_gram36_checked : box12133_6_gram36.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram28_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram36_run (by decide +kernel)

def box12133_6_gram28 : Tree 12 := .split 5 0x96b88671a04161838731 4 8 (58814140639893) box12133_6_gram29 box12133_6_gram36
private theorem box12133_6_gram28_checked : box12133_6_gram28.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram27_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram28_run box12133_6_gram28_left_eq box12133_6_gram28_right_eq box12133_6_gram29_checked box12133_6_gram36_checked

private def box12133_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram27_right.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_6_gram37_run0 : Option (Grid 12) := box12133_6_gram37_run0Rows.map Grid.ofRows
private theorem box12133_6_gram37_run0_eq : (box12133_6_gram27_right.bind (run row12133Orientation.signs 1 0x8031)) = box12133_6_gram37_run0 := by decide +kernel

private theorem box12133_6_gram37_run : box12133_6_gram27_right.bind (run row12133Orientation.signs 1 0x8031) = box12133_6_gram37_run0 :=
  box12133_6_gram37_run0_eq

private def box12133_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram37_run0 0 0 4 8 (58814140639893) false).map Grid.toRows)
private def box12133_6_gram37_left : Option (Grid 12) := box12133_6_gram37_leftRows.map Grid.ofRows
private theorem box12133_6_gram37_left_eq : splitChild? row12133Orientation.signs box12133_6_gram37_run0 0 0 4 8 (58814140639893) false = box12133_6_gram37_left := by decide +kernel

private def box12133_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram37_run0 0 0 4 8 (58814140639893) true).map Grid.toRows)
private def box12133_6_gram37_right : Option (Grid 12) := box12133_6_gram37_rightRows.map Grid.ofRows
private theorem box12133_6_gram37_right_eq : splitChild? row12133Orientation.signs box12133_6_gram37_run0 0 0 4 8 (58814140639893) true = box12133_6_gram37_right := by decide +kernel

private def box12133_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram37_left.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_6_gram38_run0 : Option (Grid 12) := box12133_6_gram38_run0Rows.map Grid.ofRows
private theorem box12133_6_gram38_run0_eq : (box12133_6_gram37_left.bind (run row12133Orientation.signs 1 0xb498)) = box12133_6_gram38_run0 := by decide +kernel

private theorem box12133_6_gram38_run : box12133_6_gram37_left.bind (run row12133Orientation.signs 1 0xb498) = box12133_6_gram38_run0 :=
  box12133_6_gram38_run0_eq

private def box12133_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram38_run0 0 0 1 10 (89930292986377) false).map Grid.toRows)
private def box12133_6_gram38_left : Option (Grid 12) := box12133_6_gram38_leftRows.map Grid.ofRows
private theorem box12133_6_gram38_left_eq : splitChild? row12133Orientation.signs box12133_6_gram38_run0 0 0 1 10 (89930292986377) false = box12133_6_gram38_left := by decide +kernel

private def box12133_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram38_run0 0 0 1 10 (89930292986377) true).map Grid.toRows)
private def box12133_6_gram38_right : Option (Grid 12) := box12133_6_gram38_rightRows.map Grid.ofRows
private theorem box12133_6_gram38_right_eq : splitChild? row12133Orientation.signs box12133_6_gram38_run0 0 0 1 10 (89930292986377) true = box12133_6_gram38_right := by decide +kernel

private theorem box12133_6_gram39_run : box12133_6_gram38_left.bind (run row12133Orientation.signs 0 0x0) = box12133_6_gram38_left :=
  run_from_zero row12133Orientation.signs 0 box12133_6_gram38_left

private def box12133_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram38_left 0 0 1 8 (92715742484436) false).map Grid.toRows)
private def box12133_6_gram39_left : Option (Grid 12) := box12133_6_gram39_leftRows.map Grid.ofRows
private theorem box12133_6_gram39_left_eq : splitChild? row12133Orientation.signs box12133_6_gram38_left 0 0 1 8 (92715742484436) false = box12133_6_gram39_left := by decide +kernel

private def box12133_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram38_left 0 0 1 8 (92715742484436) true).map Grid.toRows)
private def box12133_6_gram39_right : Option (Grid 12) := box12133_6_gram39_rightRows.map Grid.ofRows
private theorem box12133_6_gram39_right_eq : splitChild? row12133Orientation.signs box12133_6_gram38_left 0 0 1 8 (92715742484436) true = box12133_6_gram39_right := by decide +kernel

private def box12133_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram39_left.bind (run row12133Orientation.signs 16 0x3240421042a121303240421021303240421042a1a041b580b084438140818031))).map Grid.toRows)
private def box12133_6_gram40_run0 : Option (Grid 12) := box12133_6_gram40_run0Rows.map Grid.ofRows
private theorem box12133_6_gram40_run0_eq : (box12133_6_gram39_left.bind (run row12133Orientation.signs 16 0x3240421042a121303240421021303240421042a1a041b580b084438140818031)) = box12133_6_gram40_run0 := by decide +kernel

private theorem box12133_6_gram40_run : box12133_6_gram39_left.bind (run row12133Orientation.signs 16 0x3240421042a121303240421021303240421042a1a041b580b084438140818031) = box12133_6_gram40_run0 :=
  box12133_6_gram40_run0_eq

private def box12133_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram40_run0 0 0 4 8 (39439124362935) false).map Grid.toRows)
private def box12133_6_gram40_left : Option (Grid 12) := box12133_6_gram40_leftRows.map Grid.ofRows
private theorem box12133_6_gram40_left_eq : splitChild? row12133Orientation.signs box12133_6_gram40_run0 0 0 4 8 (39439124362935) false = box12133_6_gram40_left := by decide +kernel

private def box12133_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram40_run0 0 0 4 8 (39439124362935) true).map Grid.toRows)
private def box12133_6_gram40_right : Option (Grid 12) := box12133_6_gram40_rightRows.map Grid.ofRows
private theorem box12133_6_gram40_right_eq : splitChild? row12133Orientation.signs box12133_6_gram40_run0 0 0 4 8 (39439124362935) true = box12133_6_gram40_right := by decide +kernel

private def box12133_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram40_left.bind (run row12133Orientation.signs 27 0x92b8a285b2a18240324021304210a28582403240213042103240213042a5324054b8b580b184b084b498b19882a5ba8591844381a841))).map Grid.toRows)
private def box12133_6_gram41_run0 : Option (Grid 12) := box12133_6_gram41_run0Rows.map Grid.ofRows
private theorem box12133_6_gram41_run0_eq : (box12133_6_gram40_left.bind (run row12133Orientation.signs 27 0x92b8a285b2a18240324021304210a28582403240213042103240213042a5324054b8b580b184b084b498b19882a5ba8591844381a841)) = box12133_6_gram41_run0 := by decide +kernel

private theorem box12133_6_gram41_run : box12133_6_gram40_left.bind (run row12133Orientation.signs 27 0x92b8a285b2a18240324021304210a28582403240213042103240213042a5324054b8b580b184b084b498b19882a5ba8591844381a841) = box12133_6_gram41_run0 :=
  box12133_6_gram41_run0_eq

private def box12133_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram41_run0 0 0 1 10 (78285928836310) false).map Grid.toRows)
private def box12133_6_gram41_left : Option (Grid 12) := box12133_6_gram41_leftRows.map Grid.ofRows
private theorem box12133_6_gram41_left_eq : splitChild? row12133Orientation.signs box12133_6_gram41_run0 0 0 1 10 (78285928836310) false = box12133_6_gram41_left := by decide +kernel

private def box12133_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram41_run0 0 0 1 10 (78285928836310) true).map Grid.toRows)
private def box12133_6_gram41_right : Option (Grid 12) := box12133_6_gram41_rightRows.map Grid.ofRows
private theorem box12133_6_gram41_right_eq : splitChild? row12133Orientation.signs box12133_6_gram41_run0 0 0 1 10 (78285928836310) true = box12133_6_gram41_right := by decide +kernel

private def box12133_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram41_left.bind (run row12133Orientation.signs 19 0xb432b2a142a1324021402130321021ba42b882a5ba85a285b2a142a1ba81a841824021304210))).map Grid.toRows)
private def box12133_6_gram42_run0 : Option (Grid 12) := box12133_6_gram42_run0Rows.map Grid.ofRows
private theorem box12133_6_gram42_run0_eq : (box12133_6_gram41_left.bind (run row12133Orientation.signs 19 0xb432b2a142a1324021402130321021ba42b882a5ba85a285b2a142a1ba81a841824021304210)) = box12133_6_gram42_run0 := by decide +kernel

private theorem box12133_6_gram42_run : box12133_6_gram41_left.bind (run row12133Orientation.signs 19 0xb432b2a142a1324021402130321021ba42b882a5ba85a285b2a142a1ba81a841824021304210) = box12133_6_gram42_run0 :=
  box12133_6_gram42_run0_eq

def box12133_6_gram42 : Tree 12 := .close 19 0xb432b2a142a1324021402130321021ba42b882a5ba85a285b2a142a1ba81a841824021304210
private theorem box12133_6_gram42_checked : box12133_6_gram42.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram41_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram42_run (by decide +kernel)

private def box12133_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram41_right.bind (run row12133Orientation.signs 19 0x42b343b2b342b432b2a142a12130321021a992b882a5ba85a285a984b2a192a1ba81a941a841))).map Grid.toRows)
private def box12133_6_gram43_run0 : Option (Grid 12) := box12133_6_gram43_run0Rows.map Grid.ofRows
private theorem box12133_6_gram43_run0_eq : (box12133_6_gram41_right.bind (run row12133Orientation.signs 19 0x42b343b2b342b432b2a142a12130321021a992b882a5ba85a285a984b2a192a1ba81a941a841)) = box12133_6_gram43_run0 := by decide +kernel

private theorem box12133_6_gram43_run : box12133_6_gram41_right.bind (run row12133Orientation.signs 19 0x42b343b2b342b432b2a142a12130321021a992b882a5ba85a285a984b2a192a1ba81a941a841) = box12133_6_gram43_run0 :=
  box12133_6_gram43_run0_eq

def box12133_6_gram43 : Tree 12 := .close 19 0x42b343b2b342b432b2a142a12130321021a992b882a5ba85a285a984b2a192a1ba81a941a841
private theorem box12133_6_gram43_checked : box12133_6_gram43.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram41_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram43_run (by decide +kernel)

def box12133_6_gram41 : Tree 12 := .split 27 0x92b8a285b2a18240324021304210a28582403240213042103240213042a5324054b8b580b184b084b498b19882a5ba8591844381a841 1 10 (78285928836310) box12133_6_gram42 box12133_6_gram43
private theorem box12133_6_gram41_checked : box12133_6_gram41.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram40_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram41_run box12133_6_gram41_left_eq box12133_6_gram41_right_eq box12133_6_gram42_checked box12133_6_gram43_checked

private def box12133_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram40_right.bind (run row12133Orientation.signs 32 0x321021a992b8b27682a5a28532b4b384b243a2b172b1b2a1ba81a941b73142a0824032404210b498b398b198ba85a2859384918442a14381a0814081a84182402130))).map Grid.toRows)
private def box12133_6_gram44_run0 : Option (Grid 12) := box12133_6_gram44_run0Rows.map Grid.ofRows
private theorem box12133_6_gram44_run0_eq : (box12133_6_gram40_right.bind (run row12133Orientation.signs 32 0x321021a992b8b27682a5a28532b4b384b243a2b172b1b2a1ba81a941b73142a0824032404210b498b398b198ba85a2859384918442a14381a0814081a84182402130)) = box12133_6_gram44_run0 := by decide +kernel

private def box12133_6_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram44_run0.bind (run row12133Orientation.signs 1 0x3210))).map Grid.toRows)
private def box12133_6_gram44_run32 : Option (Grid 12) := box12133_6_gram44_run32Rows.map Grid.ofRows
private theorem box12133_6_gram44_run32_eq : (box12133_6_gram44_run0.bind (run row12133Orientation.signs 1 0x3210)) = box12133_6_gram44_run32 := by decide +kernel

private theorem box12133_6_gram44_run : box12133_6_gram40_right.bind (run row12133Orientation.signs 33 0x321021a992b8b27682a5a28532b4b384b243a2b172b1b2a1ba81a941b73142a0824032404210b498b398b198ba85a2859384918442a14381a0814081a84182402130) = box12133_6_gram44_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0x321021a992b8b27682a5a28532b4b384b243a2b172b1b2a1ba81a941b73142a0824032404210b498b398b198ba85a2859384918442a14381a0814081a84182402130 box12133_6_gram44_run0_eq (box12133_6_gram44_run32_eq)

def box12133_6_gram44 : Tree 12 := .close 33 0x321021a992b8b27682a5a28532b4b384b243a2b172b1b2a1ba81a941b73142a0824032404210b498b398b198ba85a2859384918442a14381a0814081a84182402130
private theorem box12133_6_gram44_checked : box12133_6_gram44.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram40_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram44_run (by decide +kernel)

def box12133_6_gram40 : Tree 12 := .split 16 0x3240421042a121303240421021303240421042a1a041b580b084438140818031 4 8 (39439124362935) box12133_6_gram41 box12133_6_gram44
private theorem box12133_6_gram40_checked : box12133_6_gram40.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram39_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram40_run box12133_6_gram40_left_eq box12133_6_gram40_right_eq box12133_6_gram41_checked box12133_6_gram44_checked

private def box12133_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram39_right.bind (run row12133Orientation.signs 5 0xb580b198b08440818031))).map Grid.toRows)
private def box12133_6_gram45_run0 : Option (Grid 12) := box12133_6_gram45_run0Rows.map Grid.ofRows
private theorem box12133_6_gram45_run0_eq : (box12133_6_gram39_right.bind (run row12133Orientation.signs 5 0xb580b198b08440818031)) = box12133_6_gram45_run0 := by decide +kernel

private theorem box12133_6_gram45_run : box12133_6_gram39_right.bind (run row12133Orientation.signs 5 0xb580b198b08440818031) = box12133_6_gram45_run0 :=
  box12133_6_gram45_run0_eq

private def box12133_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram45_run0 0 0 4 8 (39439124362935) false).map Grid.toRows)
private def box12133_6_gram45_left : Option (Grid 12) := box12133_6_gram45_leftRows.map Grid.ofRows
private theorem box12133_6_gram45_left_eq : splitChild? row12133Orientation.signs box12133_6_gram45_run0 0 0 4 8 (39439124362935) false = box12133_6_gram45_left := by decide +kernel

private def box12133_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram45_run0 0 0 4 8 (39439124362935) true).map Grid.toRows)
private def box12133_6_gram45_right : Option (Grid 12) := box12133_6_gram45_rightRows.map Grid.ofRows
private theorem box12133_6_gram45_right_eq : splitChild? row12133Orientation.signs box12133_6_gram45_run0 0 0 4 8 (39439124362935) true = box12133_6_gram45_right := by decide +kernel

private def box12133_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram45_left.bind (run row12133Orientation.signs 14 0x21303240421042a554b8b580b08490819031b498b198938491844381))).map Grid.toRows)
private def box12133_6_gram46_run0 : Option (Grid 12) := box12133_6_gram46_run0Rows.map Grid.ofRows
private theorem box12133_6_gram46_run0_eq : (box12133_6_gram45_left.bind (run row12133Orientation.signs 14 0x21303240421042a554b8b580b08490819031b498b198938491844381)) = box12133_6_gram46_run0 := by decide +kernel

private theorem box12133_6_gram46_run : box12133_6_gram45_left.bind (run row12133Orientation.signs 14 0x21303240421042a554b8b580b08490819031b498b198938491844381) = box12133_6_gram46_run0 :=
  box12133_6_gram46_run0_eq

private def box12133_6_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram46_run0 0 0 1 10 (78285928836310) false).map Grid.toRows)
private def box12133_6_gram46_left : Option (Grid 12) := box12133_6_gram46_leftRows.map Grid.ofRows
private theorem box12133_6_gram46_left_eq : splitChild? row12133Orientation.signs box12133_6_gram46_run0 0 0 1 10 (78285928836310) false = box12133_6_gram46_left := by decide +kernel

private def box12133_6_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram46_run0 0 0 1 10 (78285928836310) true).map Grid.toRows)
private def box12133_6_gram46_right : Option (Grid 12) := box12133_6_gram46_rightRows.map Grid.ofRows
private theorem box12133_6_gram46_right_eq : splitChild? row12133Orientation.signs box12133_6_gram46_run0 0 0 1 10 (78285928836310) true = box12133_6_gram46_right := by decide +kernel

private def box12133_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram46_left.bind (run row12133Orientation.signs 32 0x21b02130b120b210321021a442b3b0626032324042b8829592a142a12130421021baa285b2a13240829592a142a12130a28532404210829592a142a192802130ba85a285a8408240324082a542a1ba81a081a941a841a0414210))).map Grid.toRows)
private def box12133_6_gram47_run0 : Option (Grid 12) := box12133_6_gram47_run0Rows.map Grid.ofRows
private theorem box12133_6_gram47_run0_eq : (box12133_6_gram46_left.bind (run row12133Orientation.signs 32 0x21b02130b120b210321021a442b3b0626032324042b8829592a142a12130421021baa285b2a13240829592a142a12130a28532404210829592a142a192802130ba85a285a8408240324082a542a1ba81a081a941a841a0414210)) = box12133_6_gram47_run0 := by decide +kernel

private def box12133_6_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram47_run0.bind (run row12133Orientation.signs 13 0x21b02130b120b210321021a442b3b0626032324042b8829592a1))).map Grid.toRows)
private def box12133_6_gram47_run32 : Option (Grid 12) := box12133_6_gram47_run32Rows.map Grid.ofRows
private theorem box12133_6_gram47_run32_eq : (box12133_6_gram47_run0.bind (run row12133Orientation.signs 13 0x21b02130b120b210321021a442b3b0626032324042b8829592a1)) = box12133_6_gram47_run32 := by decide +kernel

private theorem box12133_6_gram47_run : box12133_6_gram46_left.bind (run row12133Orientation.signs 45 0x21b02130b120b210321021a442b3b0626032324042b8829592a142a12130421021baa285b2a13240829592a142a12130a28532404210829592a142a192802130ba85a285a8408240324082a542a1ba81a081a941a841a0414210) = box12133_6_gram47_run32 :=
  run_from_eq row12133Orientation.signs 32 13 0x21b02130b120b210321021a442b3b0626032324042b8829592a142a12130421021baa285b2a13240829592a142a12130a28532404210829592a142a192802130ba85a285a8408240324082a542a1ba81a081a941a841a0414210 box12133_6_gram47_run0_eq (box12133_6_gram47_run32_eq)

def box12133_6_gram47 : Tree 12 := .close 45 0x21b02130b120b210321021a442b3b0626032324042b8829592a142a12130421021baa285b2a13240829592a142a12130a28532404210829592a142a192802130ba85a285a8408240324082a542a1ba81a081a941a841a0414210
private theorem box12133_6_gram47_checked : box12133_6_gram47.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram46_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram47_run (by decide +kernel)

private def box12133_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram46_right.bind (run row12133Orientation.signs 2 0xa941a041))).map Grid.toRows)
private def box12133_6_gram48_run0 : Option (Grid 12) := box12133_6_gram48_run0Rows.map Grid.ofRows
private theorem box12133_6_gram48_run0_eq : (box12133_6_gram46_right.bind (run row12133Orientation.signs 2 0xa941a041)) = box12133_6_gram48_run0 := by decide +kernel

private theorem box12133_6_gram48_run : box12133_6_gram46_right.bind (run row12133Orientation.signs 2 0xa941a041) = box12133_6_gram48_run0 :=
  box12133_6_gram48_run0_eq

private def box12133_6_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram48_run0 0 0 1 8 (104081561684697) false).map Grid.toRows)
private def box12133_6_gram48_left : Option (Grid 12) := box12133_6_gram48_leftRows.map Grid.ofRows
private theorem box12133_6_gram48_left_eq : splitChild? row12133Orientation.signs box12133_6_gram48_run0 0 0 1 8 (104081561684697) false = box12133_6_gram48_left := by decide +kernel

private def box12133_6_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram48_run0 0 0 1 8 (104081561684697) true).map Grid.toRows)
private def box12133_6_gram48_right : Option (Grid 12) := box12133_6_gram48_rightRows.map Grid.ofRows
private theorem box12133_6_gram48_right_eq : splitChild? row12133Orientation.signs box12133_6_gram48_run0 0 0 1 8 (104081561684697) true = box12133_6_gram48_right := by decide +kernel

private def box12133_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram48_left.bind (run row12133Orientation.signs 25 0xb321b28021308210321021baba85a285ba81b580a8408240421050a9b398b19882a59384b0844381a08190814081a8418031))).map Grid.toRows)
private def box12133_6_gram49_run0 : Option (Grid 12) := box12133_6_gram49_run0Rows.map Grid.ofRows
private theorem box12133_6_gram49_run0_eq : (box12133_6_gram48_left.bind (run row12133Orientation.signs 25 0xb321b28021308210321021baba85a285ba81b580a8408240421050a9b398b19882a59384b0844381a08190814081a8418031)) = box12133_6_gram49_run0 := by decide +kernel

private theorem box12133_6_gram49_run : box12133_6_gram48_left.bind (run row12133Orientation.signs 25 0xb321b28021308210321021baba85a285ba81b580a8408240421050a9b398b19882a59384b0844381a08190814081a8418031) = box12133_6_gram49_run0 :=
  box12133_6_gram49_run0_eq

def box12133_6_gram49 : Tree 12 := .close 25 0xb321b28021308210321021baba85a285ba81b580a8408240421050a9b398b19882a59384b0844381a08190814081a8418031
private theorem box12133_6_gram49_checked : box12133_6_gram49.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram48_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram49_run (by decide +kernel)

private def box12133_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram48_right.bind (run row12133Orientation.signs 30 0xb3212130321021bab398ba85a2858243b2a1ba819381b580a8403240421050a9b198b09882a5ba85a2859184908442a14381a08190814081a8418031))).map Grid.toRows)
private def box12133_6_gram50_run0 : Option (Grid 12) := box12133_6_gram50_run0Rows.map Grid.ofRows
private theorem box12133_6_gram50_run0_eq : (box12133_6_gram48_right.bind (run row12133Orientation.signs 30 0xb3212130321021bab398ba85a2858243b2a1ba819381b580a8403240421050a9b198b09882a5ba85a2859184908442a14381a08190814081a8418031)) = box12133_6_gram50_run0 := by decide +kernel

private theorem box12133_6_gram50_run : box12133_6_gram48_right.bind (run row12133Orientation.signs 30 0xb3212130321021bab398ba85a2858243b2a1ba819381b580a8403240421050a9b198b09882a5ba85a2859184908442a14381a08190814081a8418031) = box12133_6_gram50_run0 :=
  box12133_6_gram50_run0_eq

def box12133_6_gram50 : Tree 12 := .close 30 0xb3212130321021bab398ba85a2858243b2a1ba819381b580a8403240421050a9b198b09882a5ba85a2859184908442a14381a08190814081a8418031
private theorem box12133_6_gram50_checked : box12133_6_gram50.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram48_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram50_run (by decide +kernel)

def box12133_6_gram48 : Tree 12 := .split 2 0xa941a041 1 8 (104081561684697) box12133_6_gram49 box12133_6_gram50
private theorem box12133_6_gram48_checked : box12133_6_gram48.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram46_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram48_run box12133_6_gram48_left_eq box12133_6_gram48_right_eq box12133_6_gram49_checked box12133_6_gram50_checked

def box12133_6_gram46 : Tree 12 := .split 14 0x21303240421042a554b8b580b08490819031b498b198938491844381 1 10 (78285928836310) box12133_6_gram47 box12133_6_gram48
private theorem box12133_6_gram46_checked : box12133_6_gram46.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram45_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram46_run box12133_6_gram46_left_eq box12133_6_gram46_right_eq box12133_6_gram47_checked box12133_6_gram48_checked

private def box12133_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram45_right.bind (run row12133Orientation.signs 19 0x312021baba85a285ba71b731b580824042a5b084ba41421054b8b498b1989184ba814081a841))).map Grid.toRows)
private def box12133_6_gram51_run0 : Option (Grid 12) := box12133_6_gram51_run0Rows.map Grid.ofRows
private theorem box12133_6_gram51_run0_eq : (box12133_6_gram45_right.bind (run row12133Orientation.signs 19 0x312021baba85a285ba71b731b580824042a5b084ba41421054b8b498b1989184ba814081a841)) = box12133_6_gram51_run0 := by decide +kernel

private theorem box12133_6_gram51_run : box12133_6_gram45_right.bind (run row12133Orientation.signs 19 0x312021baba85a285ba71b731b580824042a5b084ba41421054b8b498b1989184ba814081a841) = box12133_6_gram51_run0 :=
  box12133_6_gram51_run0_eq

def box12133_6_gram51 : Tree 12 := .close 19 0x312021baba85a285ba71b731b580824042a5b084ba41421054b8b498b1989184ba814081a841
private theorem box12133_6_gram51_checked : box12133_6_gram51.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram45_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram51_run (by decide +kernel)

def box12133_6_gram45 : Tree 12 := .split 5 0xb580b198b08440818031 4 8 (39439124362935) box12133_6_gram46 box12133_6_gram51
private theorem box12133_6_gram45_checked : box12133_6_gram45.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram39_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram45_run box12133_6_gram45_left_eq box12133_6_gram45_right_eq box12133_6_gram46_checked box12133_6_gram51_checked

def box12133_6_gram39 : Tree 12 := .split 0 0x0 1 8 (92715742484436) box12133_6_gram40 box12133_6_gram45
private theorem box12133_6_gram39_checked : box12133_6_gram39.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram38_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram39_run box12133_6_gram39_left_eq box12133_6_gram39_right_eq box12133_6_gram40_checked box12133_6_gram45_checked

private theorem box12133_6_gram52_run : box12133_6_gram38_right.bind (run row12133Orientation.signs 0 0x0) = box12133_6_gram38_right :=
  run_from_zero row12133Orientation.signs 0 box12133_6_gram38_right

private def box12133_6_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram38_right 0 0 1 8 (92715742484436) false).map Grid.toRows)
private def box12133_6_gram52_left : Option (Grid 12) := box12133_6_gram52_leftRows.map Grid.ofRows
private theorem box12133_6_gram52_left_eq : splitChild? row12133Orientation.signs box12133_6_gram38_right 0 0 1 8 (92715742484436) false = box12133_6_gram52_left := by decide +kernel

private def box12133_6_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram38_right 0 0 1 8 (92715742484436) true).map Grid.toRows)
private def box12133_6_gram52_right : Option (Grid 12) := box12133_6_gram52_rightRows.map Grid.ofRows
private theorem box12133_6_gram52_right_eq : splitChild? row12133Orientation.signs box12133_6_gram38_right 0 0 1 8 (92715742484436) true = box12133_6_gram52_right := by decide +kernel

private def box12133_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram52_left.bind (run row12133Orientation.signs 7 0xa041b5804210b198b08440818031))).map Grid.toRows)
private def box12133_6_gram53_run0 : Option (Grid 12) := box12133_6_gram53_run0Rows.map Grid.ofRows
private theorem box12133_6_gram53_run0_eq : (box12133_6_gram52_left.bind (run row12133Orientation.signs 7 0xa041b5804210b198b08440818031)) = box12133_6_gram53_run0 := by decide +kernel

private theorem box12133_6_gram53_run : box12133_6_gram52_left.bind (run row12133Orientation.signs 7 0xa041b5804210b198b08440818031) = box12133_6_gram53_run0 :=
  box12133_6_gram53_run0_eq

private def box12133_6_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram53_run0 0 0 4 8 (39439124362935) false).map Grid.toRows)
private def box12133_6_gram53_left : Option (Grid 12) := box12133_6_gram53_leftRows.map Grid.ofRows
private theorem box12133_6_gram53_left_eq : splitChild? row12133Orientation.signs box12133_6_gram53_run0 0 0 4 8 (39439124362935) false = box12133_6_gram53_left := by decide +kernel

private def box12133_6_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram53_run0 0 0 4 8 (39439124362935) true).map Grid.toRows)
private def box12133_6_gram53_right : Option (Grid 12) := box12133_6_gram53_rightRows.map Grid.ofRows
private theorem box12133_6_gram53_right_eq : splitChild? row12133Orientation.signs box12133_6_gram53_run0 0 0 4 8 (39439124362935) true = box12133_6_gram53_right := by decide +kernel

private def box12133_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram53_left.bind (run row12133Orientation.signs 32 0x803282b132b1b23121308210321021b8b1a2b2a12130321021baa2858240421042a5213054b8ba85ba81b580324042a5b184b08454b8b498b19882a591844381a841a840))).map Grid.toRows)
private def box12133_6_gram54_run0 : Option (Grid 12) := box12133_6_gram54_run0Rows.map Grid.ofRows
private theorem box12133_6_gram54_run0_eq : (box12133_6_gram53_left.bind (run row12133Orientation.signs 32 0x803282b132b1b23121308210321021b8b1a2b2a12130321021baa2858240421042a5213054b8ba85ba81b580324042a5b184b08454b8b498b19882a591844381a841a840)) = box12133_6_gram54_run0 := by decide +kernel

private def box12133_6_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram54_run0.bind (run row12133Orientation.signs 2 0x803282b1))).map Grid.toRows)
private def box12133_6_gram54_run32 : Option (Grid 12) := box12133_6_gram54_run32Rows.map Grid.ofRows
private theorem box12133_6_gram54_run32_eq : (box12133_6_gram54_run0.bind (run row12133Orientation.signs 2 0x803282b1)) = box12133_6_gram54_run32 := by decide +kernel

private theorem box12133_6_gram54_run : box12133_6_gram53_left.bind (run row12133Orientation.signs 34 0x803282b132b1b23121308210321021b8b1a2b2a12130321021baa2858240421042a5213054b8ba85ba81b580324042a5b184b08454b8b498b19882a591844381a841a840) = box12133_6_gram54_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0x803282b132b1b23121308210321021b8b1a2b2a12130321021baa2858240421042a5213054b8ba85ba81b580324042a5b184b08454b8b498b19882a591844381a841a840 box12133_6_gram54_run0_eq (box12133_6_gram54_run32_eq)

def box12133_6_gram54 : Tree 12 := .close 34 0x803282b132b1b23121308210321021b8b1a2b2a12130321021baa2858240421042a5213054b8ba85ba81b580324042a5b184b08454b8b498b19882a591844381a841a840
private theorem box12133_6_gram54_checked : box12133_6_gram54.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram53_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram54_run (by decide +kernel)

private def box12133_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram53_right.bind (run row12133Orientation.signs 19 0xb062b280824060a9a6b742a5b08490849081a941a0419031ba4054b8b4989184ba814081a841))).map Grid.toRows)
private def box12133_6_gram55_run0 : Option (Grid 12) := box12133_6_gram55_run0Rows.map Grid.ofRows
private theorem box12133_6_gram55_run0_eq : (box12133_6_gram53_right.bind (run row12133Orientation.signs 19 0xb062b280824060a9a6b742a5b08490849081a941a0419031ba4054b8b4989184ba814081a841)) = box12133_6_gram55_run0 := by decide +kernel

private theorem box12133_6_gram55_run : box12133_6_gram53_right.bind (run row12133Orientation.signs 19 0xb062b280824060a9a6b742a5b08490849081a941a0419031ba4054b8b4989184ba814081a841) = box12133_6_gram55_run0 :=
  box12133_6_gram55_run0_eq

def box12133_6_gram55 : Tree 12 := .close 19 0xb062b280824060a9a6b742a5b08490849081a941a0419031ba4054b8b4989184ba814081a841
private theorem box12133_6_gram55_checked : box12133_6_gram55.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram53_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram55_run (by decide +kernel)

def box12133_6_gram53 : Tree 12 := .split 7 0xa041b5804210b198b08440818031 4 8 (39439124362935) box12133_6_gram54 box12133_6_gram55
private theorem box12133_6_gram53_checked : box12133_6_gram53.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram52_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram53_run box12133_6_gram53_left_eq box12133_6_gram53_right_eq box12133_6_gram54_checked box12133_6_gram55_checked

private def box12133_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram52_right.bind (run row12133Orientation.signs 5 0xb580b198b08440818031))).map Grid.toRows)
private def box12133_6_gram56_run0 : Option (Grid 12) := box12133_6_gram56_run0Rows.map Grid.ofRows
private theorem box12133_6_gram56_run0_eq : (box12133_6_gram52_right.bind (run row12133Orientation.signs 5 0xb580b198b08440818031)) = box12133_6_gram56_run0 := by decide +kernel

private theorem box12133_6_gram56_run : box12133_6_gram52_right.bind (run row12133Orientation.signs 5 0xb580b198b08440818031) = box12133_6_gram56_run0 :=
  box12133_6_gram56_run0_eq

private def box12133_6_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram56_run0 0 0 4 8 (39439124362935) false).map Grid.toRows)
private def box12133_6_gram56_left : Option (Grid 12) := box12133_6_gram56_leftRows.map Grid.ofRows
private theorem box12133_6_gram56_left_eq : splitChild? row12133Orientation.signs box12133_6_gram56_run0 0 0 4 8 (39439124362935) false = box12133_6_gram56_left := by decide +kernel

private def box12133_6_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram56_run0 0 0 4 8 (39439124362935) true).map Grid.toRows)
private def box12133_6_gram56_right : Option (Grid 12) := box12133_6_gram56_rightRows.map Grid.ofRows
private theorem box12133_6_gram56_right_eq : splitChild? row12133Orientation.signs box12133_6_gram56_run0 0 0 4 8 (39439124362935) true = box12133_6_gram56_right := by decide +kernel

private def box12133_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram56_left.bind (run row12133Orientation.signs 14 0x42a554b8b580b08490819031b498b398b19893849184908480434381))).map Grid.toRows)
private def box12133_6_gram57_run0 : Option (Grid 12) := box12133_6_gram57_run0Rows.map Grid.ofRows
private theorem box12133_6_gram57_run0_eq : (box12133_6_gram56_left.bind (run row12133Orientation.signs 14 0x42a554b8b580b08490819031b498b398b19893849184908480434381)) = box12133_6_gram57_run0 := by decide +kernel

private theorem box12133_6_gram57_run : box12133_6_gram56_left.bind (run row12133Orientation.signs 14 0x42a554b8b580b08490819031b498b398b19893849184908480434381) = box12133_6_gram57_run0 :=
  box12133_6_gram57_run0_eq

private def box12133_6_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram57_run0 0 0 1 10 (101574657136443) false).map Grid.toRows)
private def box12133_6_gram57_left : Option (Grid 12) := box12133_6_gram57_leftRows.map Grid.ofRows
private theorem box12133_6_gram57_left_eq : splitChild? row12133Orientation.signs box12133_6_gram57_run0 0 0 1 10 (101574657136443) false = box12133_6_gram57_left := by decide +kernel

private def box12133_6_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram57_run0 0 0 1 10 (101574657136443) true).map Grid.toRows)
private def box12133_6_gram57_right : Option (Grid 12) := box12133_6_gram57_rightRows.map Grid.ofRows
private theorem box12133_6_gram57_right_eq : splitChild? row12133Orientation.signs box12133_6_gram57_run0 0 0 1 10 (101574657136443) true = box12133_6_gram57_right := by decide +kernel

private def box12133_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram57_left.bind (run row12133Orientation.signs 32 0x403232b142a121304210321021ba42b88295a2858243b1a2b2a192a192802130321021baa2858240213042a53240421054b8ba85b580a840213050a982a5ba81a081a941a841a04132404210))).map Grid.toRows)
private def box12133_6_gram58_run0 : Option (Grid 12) := box12133_6_gram58_run0Rows.map Grid.ofRows
private theorem box12133_6_gram58_run0_eq : (box12133_6_gram57_left.bind (run row12133Orientation.signs 32 0x403232b142a121304210321021ba42b88295a2858243b1a2b2a192a192802130321021baa2858240213042a53240421054b8ba85b580a840213050a982a5ba81a081a941a841a04132404210)) = box12133_6_gram58_run0 := by decide +kernel

private def box12133_6_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram58_run0.bind (run row12133Orientation.signs 6 0x403232b142a1213042103210))).map Grid.toRows)
private def box12133_6_gram58_run32 : Option (Grid 12) := box12133_6_gram58_run32Rows.map Grid.ofRows
private theorem box12133_6_gram58_run32_eq : (box12133_6_gram58_run0.bind (run row12133Orientation.signs 6 0x403232b142a1213042103210)) = box12133_6_gram58_run32 := by decide +kernel

private theorem box12133_6_gram58_run : box12133_6_gram57_left.bind (run row12133Orientation.signs 38 0x403232b142a121304210321021ba42b88295a2858243b1a2b2a192a192802130321021baa2858240213042a53240421054b8ba85b580a840213050a982a5ba81a081a941a841a04132404210) = box12133_6_gram58_run32 :=
  run_from_eq row12133Orientation.signs 32 6 0x403232b142a121304210321021ba42b88295a2858243b1a2b2a192a192802130321021baa2858240213042a53240421054b8ba85b580a840213050a982a5ba81a081a941a841a04132404210 box12133_6_gram58_run0_eq (box12133_6_gram58_run32_eq)

def box12133_6_gram58 : Tree 12 := .close 38 0x403232b142a121304210321021ba42b88295a2858243b1a2b2a192a192802130321021baa2858240213042a53240421054b8ba85b580a840213050a982a5ba81a081a941a841a04132404210
private theorem box12133_6_gram58_checked : box12133_6_gram58.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram57_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram58_run (by decide +kernel)

private def box12133_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram57_right.bind (run row12133Orientation.signs 32 0xa2b1a2412130321021ba42b842a5ba85a285b243a8408240324054b842a5b580421050a954b8ba819081a941b580213050a9b19882a5a28591a4a081a941a841a04132404210))).map Grid.toRows)
private def box12133_6_gram59_run0 : Option (Grid 12) := box12133_6_gram59_run0Rows.map Grid.ofRows
private theorem box12133_6_gram59_run0_eq : (box12133_6_gram57_right.bind (run row12133Orientation.signs 32 0xa2b1a2412130321021ba42b842a5ba85a285b243a8408240324054b842a5b580421050a954b8ba819081a941b580213050a9b19882a5a28591a4a081a941a841a04132404210)) = box12133_6_gram59_run0 := by decide +kernel

private def box12133_6_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram59_run0.bind (run row12133Orientation.signs 3 0xa2b1a2412130))).map Grid.toRows)
private def box12133_6_gram59_run32 : Option (Grid 12) := box12133_6_gram59_run32Rows.map Grid.ofRows
private theorem box12133_6_gram59_run32_eq : (box12133_6_gram59_run0.bind (run row12133Orientation.signs 3 0xa2b1a2412130)) = box12133_6_gram59_run32 := by decide +kernel

private theorem box12133_6_gram59_run : box12133_6_gram57_right.bind (run row12133Orientation.signs 35 0xa2b1a2412130321021ba42b842a5ba85a285b243a8408240324054b842a5b580421050a954b8ba819081a941b580213050a9b19882a5a28591a4a081a941a841a04132404210) = box12133_6_gram59_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0xa2b1a2412130321021ba42b842a5ba85a285b243a8408240324054b842a5b580421050a954b8ba819081a941b580213050a9b19882a5a28591a4a081a941a841a04132404210 box12133_6_gram59_run0_eq (box12133_6_gram59_run32_eq)

def box12133_6_gram59 : Tree 12 := .close 35 0xa2b1a2412130321021ba42b842a5ba85a285b243a8408240324054b842a5b580421050a954b8ba819081a941b580213050a9b19882a5a28591a4a081a941a841a04132404210
private theorem box12133_6_gram59_checked : box12133_6_gram59.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram57_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram59_run (by decide +kernel)

def box12133_6_gram57 : Tree 12 := .split 14 0x42a554b8b580b08490819031b498b398b19893849184908480434381 1 10 (101574657136443) box12133_6_gram58 box12133_6_gram59
private theorem box12133_6_gram57_checked : box12133_6_gram57.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram56_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram57_run box12133_6_gram57_left_eq box12133_6_gram57_right_eq box12133_6_gram58_checked box12133_6_gram59_checked

private def box12133_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram56_right.bind (run row12133Orientation.signs 32 0xb21021baba85a285b062b5a1b2a1a2515180824051a960a950a95098a6b742a5ba8551a4b08490849081ba41a941a041b731421054b890b8b498b1989184b084ba814081a841))).map Grid.toRows)
private def box12133_6_gram60_run0 : Option (Grid 12) := box12133_6_gram60_run0Rows.map Grid.ofRows
private theorem box12133_6_gram60_run0_eq : (box12133_6_gram56_right.bind (run row12133Orientation.signs 32 0xb21021baba85a285b062b5a1b2a1a2515180824051a960a950a95098a6b742a5ba8551a4b08490849081ba41a941a041b731421054b890b8b498b1989184b084ba814081a841)) = box12133_6_gram60_run0 := by decide +kernel

private def box12133_6_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram60_run0.bind (run row12133Orientation.signs 3 0xb21021baba85))).map Grid.toRows)
private def box12133_6_gram60_run32 : Option (Grid 12) := box12133_6_gram60_run32Rows.map Grid.ofRows
private theorem box12133_6_gram60_run32_eq : (box12133_6_gram60_run0.bind (run row12133Orientation.signs 3 0xb21021baba85)) = box12133_6_gram60_run32 := by decide +kernel

private theorem box12133_6_gram60_run : box12133_6_gram56_right.bind (run row12133Orientation.signs 35 0xb21021baba85a285b062b5a1b2a1a2515180824051a960a950a95098a6b742a5ba8551a4b08490849081ba41a941a041b731421054b890b8b498b1989184b084ba814081a841) = box12133_6_gram60_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0xb21021baba85a285b062b5a1b2a1a2515180824051a960a950a95098a6b742a5ba8551a4b08490849081ba41a941a041b731421054b890b8b498b1989184b084ba814081a841 box12133_6_gram60_run0_eq (box12133_6_gram60_run32_eq)

def box12133_6_gram60 : Tree 12 := .close 35 0xb21021baba85a285b062b5a1b2a1a2515180824051a960a950a95098a6b742a5ba8551a4b08490849081ba41a941a041b731421054b890b8b498b1989184b084ba814081a841
private theorem box12133_6_gram60_checked : box12133_6_gram60.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram56_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram60_run (by decide +kernel)

def box12133_6_gram56 : Tree 12 := .split 5 0xb580b198b08440818031 4 8 (39439124362935) box12133_6_gram57 box12133_6_gram60
private theorem box12133_6_gram56_checked : box12133_6_gram56.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram52_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram56_run box12133_6_gram56_left_eq box12133_6_gram56_right_eq box12133_6_gram57_checked box12133_6_gram60_checked

def box12133_6_gram52 : Tree 12 := .split 0 0x0 1 8 (92715742484436) box12133_6_gram53 box12133_6_gram56
private theorem box12133_6_gram52_checked : box12133_6_gram52.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram38_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram52_run box12133_6_gram52_left_eq box12133_6_gram52_right_eq box12133_6_gram53_checked box12133_6_gram56_checked

def box12133_6_gram38 : Tree 12 := .split 1 0xb498 1 10 (89930292986377) box12133_6_gram39 box12133_6_gram52
private theorem box12133_6_gram38_checked : box12133_6_gram38.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram37_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram38_run box12133_6_gram38_left_eq box12133_6_gram38_right_eq box12133_6_gram39_checked box12133_6_gram52_checked

private def box12133_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram37_right.bind (run row12133Orientation.signs 6 0xb580b0849041b49891844081))).map Grid.toRows)
private def box12133_6_gram61_run0 : Option (Grid 12) := box12133_6_gram61_run0Rows.map Grid.ofRows
private theorem box12133_6_gram61_run0_eq : (box12133_6_gram37_right.bind (run row12133Orientation.signs 6 0xb580b0849041b49891844081)) = box12133_6_gram61_run0 := by decide +kernel

private theorem box12133_6_gram61_run : box12133_6_gram37_right.bind (run row12133Orientation.signs 6 0xb580b0849041b49891844081) = box12133_6_gram61_run0 :=
  box12133_6_gram61_run0_eq

private def box12133_6_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram61_run0 0 0 1 10 (89930292986377) false).map Grid.toRows)
private def box12133_6_gram61_left : Option (Grid 12) := box12133_6_gram61_leftRows.map Grid.ofRows
private theorem box12133_6_gram61_left_eq : splitChild? row12133Orientation.signs box12133_6_gram61_run0 0 0 1 10 (89930292986377) false = box12133_6_gram61_left := by decide +kernel

private def box12133_6_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram61_run0 0 0 1 10 (89930292986377) true).map Grid.toRows)
private def box12133_6_gram61_right : Option (Grid 12) := box12133_6_gram61_rightRows.map Grid.ofRows
private theorem box12133_6_gram61_right_eq : splitChild? row12133Orientation.signs box12133_6_gram61_run0 0 0 1 10 (89930292986377) true = box12133_6_gram61_right := by decide +kernel

private def box12133_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram61_left.bind (run row12133Orientation.signs 2 0x42a1a041))).map Grid.toRows)
private def box12133_6_gram62_run0 : Option (Grid 12) := box12133_6_gram62_run0Rows.map Grid.ofRows
private theorem box12133_6_gram62_run0_eq : (box12133_6_gram61_left.bind (run row12133Orientation.signs 2 0x42a1a041)) = box12133_6_gram62_run0 := by decide +kernel

private theorem box12133_6_gram62_run : box12133_6_gram61_left.bind (run row12133Orientation.signs 2 0x42a1a041) = box12133_6_gram62_run0 :=
  box12133_6_gram62_run0_eq

private def box12133_6_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram62_run0 0 0 1 8 (92715742484436) false).map Grid.toRows)
private def box12133_6_gram62_left : Option (Grid 12) := box12133_6_gram62_leftRows.map Grid.ofRows
private theorem box12133_6_gram62_left_eq : splitChild? row12133Orientation.signs box12133_6_gram62_run0 0 0 1 8 (92715742484436) false = box12133_6_gram62_left := by decide +kernel

private def box12133_6_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram62_run0 0 0 1 8 (92715742484436) true).map Grid.toRows)
private def box12133_6_gram62_right : Option (Grid 12) := box12133_6_gram62_rightRows.map Grid.ofRows
private theorem box12133_6_gram62_right_eq : splitChild? row12133Orientation.signs box12133_6_gram62_run0 0 0 1 8 (92715742484436) true = box12133_6_gram62_right := by decide +kernel

private def box12133_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram62_left.bind (run row12133Orientation.signs 21 0xa072a2b172b1ba71b271b7312130b243b7a1ba40324043104210b198ba85ba849184b084a0814081a841))).map Grid.toRows)
private def box12133_6_gram63_run0 : Option (Grid 12) := box12133_6_gram63_run0Rows.map Grid.ofRows
private theorem box12133_6_gram63_run0_eq : (box12133_6_gram62_left.bind (run row12133Orientation.signs 21 0xa072a2b172b1ba71b271b7312130b243b7a1ba40324043104210b198ba85ba849184b084a0814081a841)) = box12133_6_gram63_run0 := by decide +kernel

private theorem box12133_6_gram63_run : box12133_6_gram62_left.bind (run row12133Orientation.signs 21 0xa072a2b172b1ba71b271b7312130b243b7a1ba40324043104210b198ba85ba849184b084a0814081a841) = box12133_6_gram63_run0 :=
  box12133_6_gram63_run0_eq

def box12133_6_gram63 : Tree 12 := .close 21 0xa072a2b172b1ba71b271b7312130b243b7a1ba40324043104210b198ba85ba849184b084a0814081a841
private theorem box12133_6_gram63_checked : box12133_6_gram63.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram62_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram63_run (by decide +kernel)

private def box12133_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram62_right.bind (run row12133Orientation.signs 32 0xa152a2b1ba71a251b73121b0ba40b240421042a5ba8551a471b3b243b052213054b8b598a041b580958032404210b19851985098ba84b3849184b084908443814081a8418031))).map Grid.toRows)
private def box12133_6_gram64_run0 : Option (Grid 12) := box12133_6_gram64_run0Rows.map Grid.ofRows
private theorem box12133_6_gram64_run0_eq : (box12133_6_gram62_right.bind (run row12133Orientation.signs 32 0xa152a2b1ba71a251b73121b0ba40b240421042a5ba8551a471b3b243b052213054b8b598a041b580958032404210b19851985098ba84b3849184b084908443814081a8418031)) = box12133_6_gram64_run0 := by decide +kernel

private def box12133_6_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram64_run0.bind (run row12133Orientation.signs 3 0xa152a2b1ba71))).map Grid.toRows)
private def box12133_6_gram64_run32 : Option (Grid 12) := box12133_6_gram64_run32Rows.map Grid.ofRows
private theorem box12133_6_gram64_run32_eq : (box12133_6_gram64_run0.bind (run row12133Orientation.signs 3 0xa152a2b1ba71)) = box12133_6_gram64_run32 := by decide +kernel

private theorem box12133_6_gram64_run : box12133_6_gram62_right.bind (run row12133Orientation.signs 35 0xa152a2b1ba71a251b73121b0ba40b240421042a5ba8551a471b3b243b052213054b8b598a041b580958032404210b19851985098ba84b3849184b084908443814081a8418031) = box12133_6_gram64_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0xa152a2b1ba71a251b73121b0ba40b240421042a5ba8551a471b3b243b052213054b8b598a041b580958032404210b19851985098ba84b3849184b084908443814081a8418031 box12133_6_gram64_run0_eq (box12133_6_gram64_run32_eq)

def box12133_6_gram64 : Tree 12 := .close 35 0xa152a2b1ba71a251b73121b0ba40b240421042a5ba8551a471b3b243b052213054b8b598a041b580958032404210b19851985098ba84b3849184b084908443814081a8418031
private theorem box12133_6_gram64_checked : box12133_6_gram64.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram62_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram64_run (by decide +kernel)

def box12133_6_gram62 : Tree 12 := .split 2 0x42a1a041 1 8 (92715742484436) box12133_6_gram63 box12133_6_gram64
private theorem box12133_6_gram62_checked : box12133_6_gram62.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram61_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram62_run box12133_6_gram62_left_eq box12133_6_gram62_right_eq box12133_6_gram63_checked box12133_6_gram64_checked

private def box12133_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram61_right.bind (run row12133Orientation.signs 1 0xa041))).map Grid.toRows)
private def box12133_6_gram65_run0 : Option (Grid 12) := box12133_6_gram65_run0Rows.map Grid.ofRows
private theorem box12133_6_gram65_run0_eq : (box12133_6_gram61_right.bind (run row12133Orientation.signs 1 0xa041)) = box12133_6_gram65_run0 := by decide +kernel

private theorem box12133_6_gram65_run : box12133_6_gram61_right.bind (run row12133Orientation.signs 1 0xa041) = box12133_6_gram65_run0 :=
  box12133_6_gram65_run0_eq

private def box12133_6_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram65_run0 0 0 1 8 (92715742484436) false).map Grid.toRows)
private def box12133_6_gram65_left : Option (Grid 12) := box12133_6_gram65_leftRows.map Grid.ofRows
private theorem box12133_6_gram65_left_eq : splitChild? row12133Orientation.signs box12133_6_gram65_run0 0 0 1 8 (92715742484436) false = box12133_6_gram65_left := by decide +kernel

private def box12133_6_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram65_run0 0 0 1 8 (92715742484436) true).map Grid.toRows)
private def box12133_6_gram65_right : Option (Grid 12) := box12133_6_gram65_rightRows.map Grid.ofRows
private theorem box12133_6_gram65_right_eq : splitChild? row12133Orientation.signs box12133_6_gram65_run0 0 0 1 8 (92715742484436) true = box12133_6_gram65_right := by decide +kernel

private def box12133_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram65_left.bind (run row12133Orientation.signs 29 0x821082a521a551a4a2b1b27154b8b5985198ba85b2a1ba71b731b5809580b280ba40a840a210b198ba85ba849184b0849084a0814081a8418031))).map Grid.toRows)
private def box12133_6_gram66_run0 : Option (Grid 12) := box12133_6_gram66_run0Rows.map Grid.ofRows
private theorem box12133_6_gram66_run0_eq : (box12133_6_gram65_left.bind (run row12133Orientation.signs 29 0x821082a521a551a4a2b1b27154b8b5985198ba85b2a1ba71b731b5809580b280ba40a840a210b198ba85ba849184b0849084a0814081a8418031)) = box12133_6_gram66_run0 := by decide +kernel

private theorem box12133_6_gram66_run : box12133_6_gram65_left.bind (run row12133Orientation.signs 29 0x821082a521a551a4a2b1b27154b8b5985198ba85b2a1ba71b731b5809580b280ba40a840a210b198ba85ba849184b0849084a0814081a8418031) = box12133_6_gram66_run0 :=
  box12133_6_gram66_run0_eq

def box12133_6_gram66 : Tree 12 := .close 29 0x821082a521a551a4a2b1b27154b8b5985198ba85b2a1ba71b731b5809580b280ba40a840a210b198ba85ba849184b0849084a0814081a8418031
private theorem box12133_6_gram66_checked : box12133_6_gram66.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram65_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram66_run (by decide +kernel)

private def box12133_6_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram65_right.bind (run row12133Orientation.signs 32 0xb042b2a142a1a251425121b02150ba40b24042a5ba8551a4b243b0524250a84054b8b5985198a085b580958054804210b1985098b084908443814081a8418031))).map Grid.toRows)
private def box12133_6_gram67_run0 : Option (Grid 12) := box12133_6_gram67_run0Rows.map Grid.ofRows
private theorem box12133_6_gram67_run0_eq : (box12133_6_gram65_right.bind (run row12133Orientation.signs 32 0xb042b2a142a1a251425121b02150ba40b24042a5ba8551a4b243b0524250a84054b8b5985198a085b580958054804210b1985098b084908443814081a8418031)) = box12133_6_gram67_run0 := by decide +kernel

private theorem box12133_6_gram67_run : box12133_6_gram65_right.bind (run row12133Orientation.signs 32 0xb042b2a142a1a251425121b02150ba40b24042a5ba8551a4b243b0524250a84054b8b5985198a085b580958054804210b1985098b084908443814081a8418031) = box12133_6_gram67_run0 :=
  box12133_6_gram67_run0_eq

def box12133_6_gram67 : Tree 12 := .close 32 0xb042b2a142a1a251425121b02150ba40b24042a5ba8551a4b243b0524250a84054b8b5985198a085b580958054804210b1985098b084908443814081a8418031
private theorem box12133_6_gram67_checked : box12133_6_gram67.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram65_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram67_run (by decide +kernel)

def box12133_6_gram65 : Tree 12 := .split 1 0xa041 1 8 (92715742484436) box12133_6_gram66 box12133_6_gram67
private theorem box12133_6_gram65_checked : box12133_6_gram65.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram61_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram65_run box12133_6_gram65_left_eq box12133_6_gram65_right_eq box12133_6_gram66_checked box12133_6_gram67_checked

def box12133_6_gram61 : Tree 12 := .split 6 0xb580b0849041b49891844081 1 10 (89930292986377) box12133_6_gram62 box12133_6_gram65
private theorem box12133_6_gram61_checked : box12133_6_gram61.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram37_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram61_run box12133_6_gram61_left_eq box12133_6_gram61_right_eq box12133_6_gram62_checked box12133_6_gram65_checked

def box12133_6_gram37 : Tree 12 := .split 1 0x8031 4 8 (58814140639893) box12133_6_gram38 box12133_6_gram61
private theorem box12133_6_gram37_checked : box12133_6_gram37.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram27_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram37_run box12133_6_gram37_left_eq box12133_6_gram37_right_eq box12133_6_gram38_checked box12133_6_gram61_checked

def box12133_6_gram27 : Tree 12 := .split 0 0x0 1 8 (69984104083915) box12133_6_gram28 box12133_6_gram37
theorem box12133_6_gram27_checked : box12133_6_gram27.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram27_run box12133_6_gram27_left_eq box12133_6_gram27_right_eq box12133_6_gram28_checked box12133_6_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

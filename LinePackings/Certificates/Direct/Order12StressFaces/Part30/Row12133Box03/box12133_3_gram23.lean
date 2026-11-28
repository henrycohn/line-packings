module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box03.Bounds

/-! # Gram checks for row 12133 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_3_gram23_run : box12133_3_gram3_right.bind (run row12133Orientation.signs 0 0x0) = box12133_3_gram3_right :=
  run_from_zero row12133Orientation.signs 0 box12133_3_gram3_right

private def box12133_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram3_right 0 0 1 8 (67434296973385) false).map Grid.toRows)
private def box12133_3_gram23_left : Option (Grid 12) := box12133_3_gram23_leftRows.map Grid.ofRows
private theorem box12133_3_gram23_left_eq : splitChild? row12133Orientation.signs box12133_3_gram3_right 0 0 1 8 (67434296973385) false = box12133_3_gram23_left := by decide +kernel

private def box12133_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram3_right 0 0 1 8 (67434296973385) true).map Grid.toRows)
private def box12133_3_gram23_right : Option (Grid 12) := box12133_3_gram23_rightRows.map Grid.ofRows
private theorem box12133_3_gram23_right_eq : splitChild? row12133Orientation.signs box12133_3_gram3_right 0 0 1 8 (67434296973385) true = box12133_3_gram23_right := by decide +kernel

private def box12133_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram23_left.bind (run row12133Orientation.signs 8 0x96b88671a0414310b783618340818731))).map Grid.toRows)
private def box12133_3_gram24_run0 : Option (Grid 12) := box12133_3_gram24_run0Rows.map Grid.ofRows
private theorem box12133_3_gram24_run0_eq : (box12133_3_gram23_left.bind (run row12133Orientation.signs 8 0x96b88671a0414310b783618340818731)) = box12133_3_gram24_run0 := by decide +kernel

private theorem box12133_3_gram24_run : box12133_3_gram23_left.bind (run row12133Orientation.signs 8 0x96b88671a0414310b783618340818731) = box12133_3_gram24_run0 :=
  box12133_3_gram24_run0_eq

private def box12133_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram24_run0 0 0 4 8 (56017018513603) false).map Grid.toRows)
private def box12133_3_gram24_left : Option (Grid 12) := box12133_3_gram24_leftRows.map Grid.ofRows
private theorem box12133_3_gram24_left_eq : splitChild? row12133Orientation.signs box12133_3_gram24_run0 0 0 4 8 (56017018513603) false = box12133_3_gram24_left := by decide +kernel

private def box12133_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram24_run0 0 0 4 8 (56017018513603) true).map Grid.toRows)
private def box12133_3_gram24_right : Option (Grid 12) := box12133_3_gram24_rightRows.map Grid.ofRows
private theorem box12133_3_gram24_right_eq : splitChild? row12133Orientation.signs box12133_3_gram24_run0 0 0 4 8 (56017018513603) true = box12133_3_gram24_right := by decide +kernel

private def box12133_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram24_left.bind (run row12133Orientation.signs 5 0xa081a0414210b4984081))).map Grid.toRows)
private def box12133_3_gram25_run0 : Option (Grid 12) := box12133_3_gram25_run0Rows.map Grid.ofRows
private theorem box12133_3_gram25_run0_eq : (box12133_3_gram24_left.bind (run row12133Orientation.signs 5 0xa081a0414210b4984081)) = box12133_3_gram25_run0 := by decide +kernel

private theorem box12133_3_gram25_run : box12133_3_gram24_left.bind (run row12133Orientation.signs 5 0xa081a0414210b4984081) = box12133_3_gram25_run0 :=
  box12133_3_gram25_run0_eq

private def box12133_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram25_run0 0 0 1 10 (87492275760242) false).map Grid.toRows)
private def box12133_3_gram25_left : Option (Grid 12) := box12133_3_gram25_leftRows.map Grid.ofRows
private theorem box12133_3_gram25_left_eq : splitChild? row12133Orientation.signs box12133_3_gram25_run0 0 0 1 10 (87492275760242) false = box12133_3_gram25_left := by decide +kernel

private def box12133_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram25_run0 0 0 1 10 (87492275760242) true).map Grid.toRows)
private def box12133_3_gram25_right : Option (Grid 12) := box12133_3_gram25_rightRows.map Grid.ofRows
private theorem box12133_3_gram25_right_eq : splitChild? row12133Orientation.signs box12133_3_gram25_run0 0 0 1 10 (87492275760242) true = box12133_3_gram25_right := by decide +kernel

private def box12133_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram25_left.bind (run row12133Orientation.signs 3 0x42a06420a081))).map Grid.toRows)
private def box12133_3_gram26_run0 : Option (Grid 12) := box12133_3_gram26_run0Rows.map Grid.ofRows
private theorem box12133_3_gram26_run0_eq : (box12133_3_gram25_left.bind (run row12133Orientation.signs 3 0x42a06420a081)) = box12133_3_gram26_run0 := by decide +kernel

private theorem box12133_3_gram26_run : box12133_3_gram25_left.bind (run row12133Orientation.signs 3 0x42a06420a081) = box12133_3_gram26_run0 :=
  box12133_3_gram26_run0_eq

private def box12133_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram26_run0 0 0 1 8 (44462408674575) false).map Grid.toRows)
private def box12133_3_gram26_left : Option (Grid 12) := box12133_3_gram26_leftRows.map Grid.ofRows
private theorem box12133_3_gram26_left_eq : splitChild? row12133Orientation.signs box12133_3_gram26_run0 0 0 1 8 (44462408674575) false = box12133_3_gram26_left := by decide +kernel

private def box12133_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram26_run0 0 0 1 8 (44462408674575) true).map Grid.toRows)
private def box12133_3_gram26_right : Option (Grid 12) := box12133_3_gram26_rightRows.map Grid.ofRows
private theorem box12133_3_gram26_right_eq : splitChild? row12133Orientation.signs box12133_3_gram26_run0 0 0 1 8 (44462408674575) true = box12133_3_gram26_right := by decide +kernel

private def box12133_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram26_left.bind (run row12133Orientation.signs 4 0x87a1a871a8418731))).map Grid.toRows)
private def box12133_3_gram27_run0 : Option (Grid 12) := box12133_3_gram27_run0Rows.map Grid.ofRows
private theorem box12133_3_gram27_run0_eq : (box12133_3_gram26_left.bind (run row12133Orientation.signs 4 0x87a1a871a8418731)) = box12133_3_gram27_run0 := by decide +kernel

private theorem box12133_3_gram27_run : box12133_3_gram26_left.bind (run row12133Orientation.signs 4 0x87a1a871a8418731) = box12133_3_gram27_run0 :=
  box12133_3_gram27_run0_eq

def box12133_3_gram27 : Tree 12 := .close 4 0x87a1a871a8418731
private theorem box12133_3_gram27_checked : box12133_3_gram27.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram27_run (by decide +kernel)

private def box12133_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram26_right.bind (run row12133Orientation.signs 26 0x40b3b062b2a12130ba85a2856084ba818671b58082403240642043104210b19882a59184b084608443814081a871a84187318031))).map Grid.toRows)
private def box12133_3_gram28_run0 : Option (Grid 12) := box12133_3_gram28_run0Rows.map Grid.ofRows
private theorem box12133_3_gram28_run0_eq : (box12133_3_gram26_right.bind (run row12133Orientation.signs 26 0x40b3b062b2a12130ba85a2856084ba818671b58082403240642043104210b19882a59184b084608443814081a871a84187318031)) = box12133_3_gram28_run0 := by decide +kernel

private theorem box12133_3_gram28_run : box12133_3_gram26_right.bind (run row12133Orientation.signs 26 0x40b3b062b2a12130ba85a2856084ba818671b58082403240642043104210b19882a59184b084608443814081a871a84187318031) = box12133_3_gram28_run0 :=
  box12133_3_gram28_run0_eq

def box12133_3_gram28 : Tree 12 := .close 26 0x40b3b062b2a12130ba85a2856084ba818671b58082403240642043104210b19882a59184b084608443814081a871a84187318031
private theorem box12133_3_gram28_checked : box12133_3_gram28.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram28_run (by decide +kernel)

def box12133_3_gram26 : Tree 12 := .split 3 0x42a06420a081 1 8 (44462408674575) box12133_3_gram27 box12133_3_gram28
private theorem box12133_3_gram26_checked : box12133_3_gram26.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram25_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram26_run box12133_3_gram26_left_eq box12133_3_gram26_right_eq box12133_3_gram27_checked box12133_3_gram28_checked

private def box12133_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram25_right.bind (run row12133Orientation.signs 2 0x42a0a041))).map Grid.toRows)
private def box12133_3_gram29_run0 : Option (Grid 12) := box12133_3_gram29_run0Rows.map Grid.ofRows
private theorem box12133_3_gram29_run0_eq : (box12133_3_gram25_right.bind (run row12133Orientation.signs 2 0x42a0a041)) = box12133_3_gram29_run0 := by decide +kernel

private theorem box12133_3_gram29_run : box12133_3_gram25_right.bind (run row12133Orientation.signs 2 0x42a0a041) = box12133_3_gram29_run0 :=
  box12133_3_gram29_run0_eq

private def box12133_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram29_run0 0 0 1 8 (44462408674575) false).map Grid.toRows)
private def box12133_3_gram29_left : Option (Grid 12) := box12133_3_gram29_leftRows.map Grid.ofRows
private theorem box12133_3_gram29_left_eq : splitChild? row12133Orientation.signs box12133_3_gram29_run0 0 0 1 8 (44462408674575) false = box12133_3_gram29_left := by decide +kernel

private def box12133_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram29_run0 0 0 1 8 (44462408674575) true).map Grid.toRows)
private def box12133_3_gram29_right : Option (Grid 12) := box12133_3_gram29_rightRows.map Grid.ofRows
private theorem box12133_3_gram29_right_eq : splitChild? row12133Orientation.signs box12133_3_gram29_run0 0 0 1 8 (44462408674575) true = box12133_3_gram29_right := by decide +kernel

private def box12133_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram29_left.bind (run row12133Orientation.signs 31 0x312021ba21a992b8ba85a28532b4b243ba814281843142a0b580824032404310421050a882a5a285a9849184b183b0434381a0814081a871a84180418731))).map Grid.toRows)
private def box12133_3_gram30_run0 : Option (Grid 12) := box12133_3_gram30_run0Rows.map Grid.ofRows
private theorem box12133_3_gram30_run0_eq : (box12133_3_gram29_left.bind (run row12133Orientation.signs 31 0x312021ba21a992b8ba85a28532b4b243ba814281843142a0b580824032404310421050a882a5a285a9849184b183b0434381a0814081a871a84180418731)) = box12133_3_gram30_run0 := by decide +kernel

private theorem box12133_3_gram30_run : box12133_3_gram29_left.bind (run row12133Orientation.signs 31 0x312021ba21a992b8ba85a28532b4b243ba814281843142a0b580824032404310421050a882a5a285a9849184b183b0434381a0814081a871a84180418731) = box12133_3_gram30_run0 :=
  box12133_3_gram30_run0_eq

def box12133_3_gram30 : Tree 12 := .close 31 0x312021ba21a992b8ba85a28532b4b243ba814281843142a0b580824032404310421050a882a5a285a9849184b183b0434381a0814081a871a84180418731
private theorem box12133_3_gram30_checked : box12133_3_gram30.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram29_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram30_run (by decide +kernel)

private def box12133_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram29_right.bind (run row12133Orientation.signs 32 0x31b0b180b340b140b43080b4b084b062b2a1b480ba402130ba85a2856084b062b2a18671ba40a84082403240213064206120ba85a2856084ba818671a04142a0b580a84082403240642043104210b198b0769184b0844381a08170814081a84187318031))).map Grid.toRows)
private def box12133_3_gram31_run0 : Option (Grid 12) := box12133_3_gram31_run0Rows.map Grid.ofRows
private theorem box12133_3_gram31_run0_eq : (box12133_3_gram29_right.bind (run row12133Orientation.signs 32 0x31b0b180b340b140b43080b4b084b062b2a1b480ba402130ba85a2856084b062b2a18671ba40a84082403240213064206120ba85a2856084ba818671a04142a0b580a84082403240642043104210b198b0769184b0844381a08170814081a84187318031)) = box12133_3_gram31_run0 := by decide +kernel

private def box12133_3_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram31_run0.bind (run row12133Orientation.signs 18 0x31b0b180b340b140b43080b4b084b062b2a1b480ba402130ba85a2856084b062b2a18671))).map Grid.toRows)
private def box12133_3_gram31_run32 : Option (Grid 12) := box12133_3_gram31_run32Rows.map Grid.ofRows
private theorem box12133_3_gram31_run32_eq : (box12133_3_gram31_run0.bind (run row12133Orientation.signs 18 0x31b0b180b340b140b43080b4b084b062b2a1b480ba402130ba85a2856084b062b2a18671)) = box12133_3_gram31_run32 := by decide +kernel

private theorem box12133_3_gram31_run : box12133_3_gram29_right.bind (run row12133Orientation.signs 50 0x31b0b180b340b140b43080b4b084b062b2a1b480ba402130ba85a2856084b062b2a18671ba40a84082403240213064206120ba85a2856084ba818671a04142a0b580a84082403240642043104210b198b0769184b0844381a08170814081a84187318031) = box12133_3_gram31_run32 :=
  run_from_eq row12133Orientation.signs 32 18 0x31b0b180b340b140b43080b4b084b062b2a1b480ba402130ba85a2856084b062b2a18671ba40a84082403240213064206120ba85a2856084ba818671a04142a0b580a84082403240642043104210b198b0769184b0844381a08170814081a84187318031 box12133_3_gram31_run0_eq (box12133_3_gram31_run32_eq)

def box12133_3_gram31 : Tree 12 := .close 50 0x31b0b180b340b140b43080b4b084b062b2a1b480ba402130ba85a2856084b062b2a18671ba40a84082403240213064206120ba85a2856084ba818671a04142a0b580a84082403240642043104210b198b0769184b0844381a08170814081a84187318031
private theorem box12133_3_gram31_checked : box12133_3_gram31.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram29_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram31_run (by decide +kernel)

def box12133_3_gram29 : Tree 12 := .split 2 0x42a0a041 1 8 (44462408674575) box12133_3_gram30 box12133_3_gram31
private theorem box12133_3_gram29_checked : box12133_3_gram29.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram25_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram29_run box12133_3_gram29_left_eq box12133_3_gram29_right_eq box12133_3_gram30_checked box12133_3_gram31_checked

def box12133_3_gram25 : Tree 12 := .split 5 0xa081a0414210b4984081 1 10 (87492275760242) box12133_3_gram26 box12133_3_gram29
private theorem box12133_3_gram25_checked : box12133_3_gram25.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram25_run box12133_3_gram25_left_eq box12133_3_gram25_right_eq box12133_3_gram26_checked box12133_3_gram29_checked

private def box12133_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram24_right.bind (run row12133Orientation.signs 29 0x40b8b062b27121b0b2808240b07670b4b08460848041b731403142a04310421064b9b498b19864a7b076918474834381a08170814081a8418041))).map Grid.toRows)
private def box12133_3_gram32_run0 : Option (Grid 12) := box12133_3_gram32_run0Rows.map Grid.ofRows
private theorem box12133_3_gram32_run0_eq : (box12133_3_gram24_right.bind (run row12133Orientation.signs 29 0x40b8b062b27121b0b2808240b07670b4b08460848041b731403142a04310421064b9b498b19864a7b076918474834381a08170814081a8418041)) = box12133_3_gram32_run0 := by decide +kernel

private theorem box12133_3_gram32_run : box12133_3_gram24_right.bind (run row12133Orientation.signs 29 0x40b8b062b27121b0b2808240b07670b4b08460848041b731403142a04310421064b9b498b19864a7b076918474834381a08170814081a8418041) = box12133_3_gram32_run0 :=
  box12133_3_gram32_run0_eq

def box12133_3_gram32 : Tree 12 := .close 29 0x40b8b062b27121b0b2808240b07670b4b08460848041b731403142a04310421064b9b498b19864a7b076918474834381a08170814081a8418041
private theorem box12133_3_gram32_checked : box12133_3_gram32.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram24_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram32_run (by decide +kernel)

def box12133_3_gram24 : Tree 12 := .split 8 0x96b88671a0414310b783618340818731 4 8 (56017018513603) box12133_3_gram25 box12133_3_gram32
private theorem box12133_3_gram24_checked : box12133_3_gram24.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram23_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram24_run box12133_3_gram24_left_eq box12133_3_gram24_right_eq box12133_3_gram25_checked box12133_3_gram32_checked

private theorem box12133_3_gram33_run : box12133_3_gram23_right.bind (run row12133Orientation.signs 0 0x0) = box12133_3_gram23_right :=
  run_from_zero row12133Orientation.signs 0 box12133_3_gram23_right

private def box12133_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram23_right 0 0 4 8 (56017018513603) false).map Grid.toRows)
private def box12133_3_gram33_left : Option (Grid 12) := box12133_3_gram33_leftRows.map Grid.ofRows
private theorem box12133_3_gram33_left_eq : splitChild? row12133Orientation.signs box12133_3_gram23_right 0 0 4 8 (56017018513603) false = box12133_3_gram33_left := by decide +kernel

private def box12133_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram23_right 0 0 4 8 (56017018513603) true).map Grid.toRows)
private def box12133_3_gram33_right : Option (Grid 12) := box12133_3_gram33_rightRows.map Grid.ofRows
private theorem box12133_3_gram33_right_eq : splitChild? row12133Orientation.signs box12133_3_gram23_right 0 0 4 8 (56017018513603) true = box12133_3_gram33_right := by decide +kernel

private def box12133_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram33_left.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_3_gram34_run0 : Option (Grid 12) := box12133_3_gram34_run0Rows.map Grid.ofRows
private theorem box12133_3_gram34_run0_eq : (box12133_3_gram33_left.bind (run row12133Orientation.signs 1 0xb498)) = box12133_3_gram34_run0 := by decide +kernel

private theorem box12133_3_gram34_run : box12133_3_gram33_left.bind (run row12133Orientation.signs 1 0xb498) = box12133_3_gram34_run0 :=
  box12133_3_gram34_run0_eq

private def box12133_3_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram34_run0 0 0 1 10 (87492275760242) false).map Grid.toRows)
private def box12133_3_gram34_left : Option (Grid 12) := box12133_3_gram34_leftRows.map Grid.ofRows
private theorem box12133_3_gram34_left_eq : splitChild? row12133Orientation.signs box12133_3_gram34_run0 0 0 1 10 (87492275760242) false = box12133_3_gram34_left := by decide +kernel

private def box12133_3_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram34_run0 0 0 1 10 (87492275760242) true).map Grid.toRows)
private def box12133_3_gram34_right : Option (Grid 12) := box12133_3_gram34_rightRows.map Grid.ofRows
private theorem box12133_3_gram34_right_eq : splitChild? row12133Orientation.signs box12133_3_gram34_run0 0 0 1 10 (87492275760242) true = box12133_3_gram34_right := by decide +kernel

private theorem box12133_3_gram35_run : box12133_3_gram34_left.bind (run row12133Orientation.signs 0 0x0) = box12133_3_gram34_left :=
  run_from_zero row12133Orientation.signs 0 box12133_3_gram34_left

private def box12133_3_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram34_left 0 0 1 8 (90406185272195) false).map Grid.toRows)
private def box12133_3_gram35_left : Option (Grid 12) := box12133_3_gram35_leftRows.map Grid.ofRows
private theorem box12133_3_gram35_left_eq : splitChild? row12133Orientation.signs box12133_3_gram34_left 0 0 1 8 (90406185272195) false = box12133_3_gram35_left := by decide +kernel

private def box12133_3_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram34_left 0 0 1 8 (90406185272195) true).map Grid.toRows)
private def box12133_3_gram35_right : Option (Grid 12) := box12133_3_gram35_rightRows.map Grid.ofRows
private theorem box12133_3_gram35_right_eq : splitChild? row12133Orientation.signs box12133_3_gram34_left 0 0 1 8 (90406185272195) true = box12133_3_gram35_right := by decide +kernel

private def box12133_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram35_left.bind (run row12133Orientation.signs 10 0x42a121303240421042a1b580b084438140818031))).map Grid.toRows)
private def box12133_3_gram36_run0 : Option (Grid 12) := box12133_3_gram36_run0Rows.map Grid.ofRows
private theorem box12133_3_gram36_run0_eq : (box12133_3_gram35_left.bind (run row12133Orientation.signs 10 0x42a121303240421042a1b580b084438140818031)) = box12133_3_gram36_run0 := by decide +kernel

private theorem box12133_3_gram36_run : box12133_3_gram35_left.bind (run row12133Orientation.signs 10 0x42a121303240421042a1b580b084438140818031) = box12133_3_gram36_run0 :=
  box12133_3_gram36_run0_eq

private def box12133_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram36_run0 0 0 4 8 (36422641835122) false).map Grid.toRows)
private def box12133_3_gram36_left : Option (Grid 12) := box12133_3_gram36_leftRows.map Grid.ofRows
private theorem box12133_3_gram36_left_eq : splitChild? row12133Orientation.signs box12133_3_gram36_run0 0 0 4 8 (36422641835122) false = box12133_3_gram36_left := by decide +kernel

private def box12133_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram36_run0 0 0 4 8 (36422641835122) true).map Grid.toRows)
private def box12133_3_gram36_right : Option (Grid 12) := box12133_3_gram36_rightRows.map Grid.ofRows
private theorem box12133_3_gram36_right_eq : splitChild? row12133Orientation.signs box12133_3_gram36_run0 0 0 4 8 (36422641835122) true = box12133_3_gram36_right := by decide +kernel

private def box12133_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram36_left.bind (run row12133Orientation.signs 32 0xb43242a1324021402130432042b8a285b2a182403240213042a5a28582403240421054b842a5ba85ba81b58054b8b184b084b580b498b19882a59184b084a841))).map Grid.toRows)
private def box12133_3_gram37_run0 : Option (Grid 12) := box12133_3_gram37_run0Rows.map Grid.ofRows
private theorem box12133_3_gram37_run0_eq : (box12133_3_gram36_left.bind (run row12133Orientation.signs 32 0xb43242a1324021402130432042b8a285b2a182403240213042a5a28582403240421054b842a5ba85ba81b58054b8b184b084b580b498b19882a59184b084a841)) = box12133_3_gram37_run0 := by decide +kernel

private theorem box12133_3_gram37_run : box12133_3_gram36_left.bind (run row12133Orientation.signs 32 0xb43242a1324021402130432042b8a285b2a182403240213042a5a28582403240421054b842a5ba85ba81b58054b8b184b084b580b498b19882a59184b084a841) = box12133_3_gram37_run0 :=
  box12133_3_gram37_run0_eq

def box12133_3_gram37 : Tree 12 := .close 32 0xb43242a1324021402130432042b8a285b2a182403240213042a5a28582403240421054b842a5ba85ba81b58054b8b184b084b580b498b19882a59184b084a841
private theorem box12133_3_gram37_checked : box12133_3_gram37.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram36_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram37_run (by decide +kernel)

private def box12133_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram36_right.bind (run row12133Orientation.signs 15 0x21b772b6b27671b372b1b7a1b2a1ba81b731b198ba85a2859184a8418240))).map Grid.toRows)
private def box12133_3_gram38_run0 : Option (Grid 12) := box12133_3_gram38_run0Rows.map Grid.ofRows
private theorem box12133_3_gram38_run0_eq : (box12133_3_gram36_right.bind (run row12133Orientation.signs 15 0x21b772b6b27671b372b1b7a1b2a1ba81b731b198ba85a2859184a8418240)) = box12133_3_gram38_run0 := by decide +kernel

private theorem box12133_3_gram38_run : box12133_3_gram36_right.bind (run row12133Orientation.signs 15 0x21b772b6b27671b372b1b7a1b2a1ba81b731b198ba85a2859184a8418240) = box12133_3_gram38_run0 :=
  box12133_3_gram38_run0_eq

def box12133_3_gram38 : Tree 12 := .close 15 0x21b772b6b27671b372b1b7a1b2a1ba81b731b198ba85a2859184a8418240
private theorem box12133_3_gram38_checked : box12133_3_gram38.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram36_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram38_run (by decide +kernel)

def box12133_3_gram36 : Tree 12 := .split 10 0x42a121303240421042a1b580b084438140818031 4 8 (36422641835122) box12133_3_gram37 box12133_3_gram38
private theorem box12133_3_gram36_checked : box12133_3_gram36.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram35_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram36_run box12133_3_gram36_left_eq box12133_3_gram36_right_eq box12133_3_gram37_checked box12133_3_gram38_checked

private def box12133_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram35_right.bind (run row12133Orientation.signs 6 0xb580b198b043438140818031))).map Grid.toRows)
private def box12133_3_gram39_run0 : Option (Grid 12) := box12133_3_gram39_run0Rows.map Grid.ofRows
private theorem box12133_3_gram39_run0_eq : (box12133_3_gram35_right.bind (run row12133Orientation.signs 6 0xb580b198b043438140818031)) = box12133_3_gram39_run0 := by decide +kernel

private theorem box12133_3_gram39_run : box12133_3_gram35_right.bind (run row12133Orientation.signs 6 0xb580b198b043438140818031) = box12133_3_gram39_run0 :=
  box12133_3_gram39_run0_eq

private def box12133_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram39_run0 0 0 4 8 (36422641835122) false).map Grid.toRows)
private def box12133_3_gram39_left : Option (Grid 12) := box12133_3_gram39_leftRows.map Grid.ofRows
private theorem box12133_3_gram39_left_eq : splitChild? row12133Orientation.signs box12133_3_gram39_run0 0 0 4 8 (36422641835122) false = box12133_3_gram39_left := by decide +kernel

private def box12133_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram39_run0 0 0 4 8 (36422641835122) true).map Grid.toRows)
private def box12133_3_gram39_right : Option (Grid 12) := box12133_3_gram39_rightRows.map Grid.ofRows
private theorem box12133_3_gram39_right_eq : splitChild? row12133Orientation.signs box12133_3_gram39_run0 0 0 4 8 (36422641835122) true = box12133_3_gram39_right := by decide +kernel

private def box12133_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram39_left.bind (run row12133Orientation.signs 19 0x2130a28582403240421042a554b8ba85b580b084b498b398b19882a59384918480434381a841))).map Grid.toRows)
private def box12133_3_gram40_run0 : Option (Grid 12) := box12133_3_gram40_run0Rows.map Grid.ofRows
private theorem box12133_3_gram40_run0_eq : (box12133_3_gram39_left.bind (run row12133Orientation.signs 19 0x2130a28582403240421042a554b8ba85b580b084b498b398b19882a59384918480434381a841)) = box12133_3_gram40_run0 := by decide +kernel

private theorem box12133_3_gram40_run : box12133_3_gram39_left.bind (run row12133Orientation.signs 19 0x2130a28582403240421042a554b8ba85b580b084b498b398b19882a59384918480434381a841) = box12133_3_gram40_run0 :=
  box12133_3_gram40_run0_eq

private def box12133_3_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram40_run0 0 0 1 10 (75714940659642) false).map Grid.toRows)
private def box12133_3_gram40_left : Option (Grid 12) := box12133_3_gram40_leftRows.map Grid.ofRows
private theorem box12133_3_gram40_left_eq : splitChild? row12133Orientation.signs box12133_3_gram40_run0 0 0 1 10 (75714940659642) false = box12133_3_gram40_left := by decide +kernel

private def box12133_3_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram40_run0 0 0 1 10 (75714940659642) true).map Grid.toRows)
private def box12133_3_gram40_right : Option (Grid 12) := box12133_3_gram40_rightRows.map Grid.ofRows
private theorem box12133_3_gram40_right_eq : splitChild? row12133Orientation.signs box12133_3_gram40_run0 0 0 1 10 (75714940659642) true = box12133_3_gram40_right := by decide +kernel

private def box12133_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram40_left.bind (run row12133Orientation.signs 14 0x312021a442b342a12130321021baa285b2a1824042a1ba81a8414210))).map Grid.toRows)
private def box12133_3_gram41_run0 : Option (Grid 12) := box12133_3_gram41_run0Rows.map Grid.ofRows
private theorem box12133_3_gram41_run0_eq : (box12133_3_gram40_left.bind (run row12133Orientation.signs 14 0x312021a442b342a12130321021baa285b2a1824042a1ba81a8414210)) = box12133_3_gram41_run0 := by decide +kernel

private theorem box12133_3_gram41_run : box12133_3_gram40_left.bind (run row12133Orientation.signs 14 0x312021a442b342a12130321021baa285b2a1824042a1ba81a8414210) = box12133_3_gram41_run0 :=
  box12133_3_gram41_run0_eq

def box12133_3_gram41 : Tree 12 := .close 14 0x312021a442b342a12130321021baa285b2a1824042a1ba81a8414210
private theorem box12133_3_gram41_checked : box12133_3_gram41.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram40_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram41_run (by decide +kernel)

private def box12133_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram40_right.bind (run row12133Orientation.signs 22 0x103232b12130321021a992b8a2958295b1a292a12130321021ba92b882a5a285b2a1ba81a941a84182404210))).map Grid.toRows)
private def box12133_3_gram42_run0 : Option (Grid 12) := box12133_3_gram42_run0Rows.map Grid.ofRows
private theorem box12133_3_gram42_run0_eq : (box12133_3_gram40_right.bind (run row12133Orientation.signs 22 0x103232b12130321021a992b8a2958295b1a292a12130321021ba92b882a5a285b2a1ba81a941a84182404210)) = box12133_3_gram42_run0 := by decide +kernel

private theorem box12133_3_gram42_run : box12133_3_gram40_right.bind (run row12133Orientation.signs 22 0x103232b12130321021a992b8a2958295b1a292a12130321021ba92b882a5a285b2a1ba81a941a84182404210) = box12133_3_gram42_run0 :=
  box12133_3_gram42_run0_eq

def box12133_3_gram42 : Tree 12 := .close 22 0x103232b12130321021a992b8a2958295b1a292a12130321021ba92b882a5a285b2a1ba81a941a84182404210
private theorem box12133_3_gram42_checked : box12133_3_gram42.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram40_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram42_run (by decide +kernel)

def box12133_3_gram40 : Tree 12 := .split 19 0x2130a28582403240421042a554b8ba85b580b084b498b398b19882a59384918480434381a841 1 10 (75714940659642) box12133_3_gram41 box12133_3_gram42
private theorem box12133_3_gram40_checked : box12133_3_gram40.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram39_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram40_run box12133_3_gram40_left_eq box12133_3_gram40_right_eq box12133_3_gram41_checked box12133_3_gram42_checked

private def box12133_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram39_right.bind (run row12133Orientation.signs 25 0x312021baba85a285b5a1ba71b731a840824051a942a5ba8551a4ba41a941421054b851b8b498b1989184ba81a0814081a841))).map Grid.toRows)
private def box12133_3_gram43_run0 : Option (Grid 12) := box12133_3_gram43_run0Rows.map Grid.ofRows
private theorem box12133_3_gram43_run0_eq : (box12133_3_gram39_right.bind (run row12133Orientation.signs 25 0x312021baba85a285b5a1ba71b731a840824051a942a5ba8551a4ba41a941421054b851b8b498b1989184ba81a0814081a841)) = box12133_3_gram43_run0 := by decide +kernel

private theorem box12133_3_gram43_run : box12133_3_gram39_right.bind (run row12133Orientation.signs 25 0x312021baba85a285b5a1ba71b731a840824051a942a5ba8551a4ba41a941421054b851b8b498b1989184ba81a0814081a841) = box12133_3_gram43_run0 :=
  box12133_3_gram43_run0_eq

def box12133_3_gram43 : Tree 12 := .close 25 0x312021baba85a285b5a1ba71b731a840824051a942a5ba8551a4ba41a941421054b851b8b498b1989184ba81a0814081a841
private theorem box12133_3_gram43_checked : box12133_3_gram43.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram39_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram43_run (by decide +kernel)

def box12133_3_gram39 : Tree 12 := .split 6 0xb580b198b043438140818031 4 8 (36422641835122) box12133_3_gram40 box12133_3_gram43
private theorem box12133_3_gram39_checked : box12133_3_gram39.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram35_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram39_run box12133_3_gram39_left_eq box12133_3_gram39_right_eq box12133_3_gram40_checked box12133_3_gram43_checked

def box12133_3_gram35 : Tree 12 := .split 0 0x0 1 8 (90406185272195) box12133_3_gram36 box12133_3_gram39
private theorem box12133_3_gram35_checked : box12133_3_gram35.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram34_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram35_run box12133_3_gram35_left_eq box12133_3_gram35_right_eq box12133_3_gram36_checked box12133_3_gram39_checked

private theorem box12133_3_gram44_run : box12133_3_gram34_right.bind (run row12133Orientation.signs 0 0x0) = box12133_3_gram34_right :=
  run_from_zero row12133Orientation.signs 0 box12133_3_gram34_right

private def box12133_3_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram34_right 0 0 1 8 (90406185272195) false).map Grid.toRows)
private def box12133_3_gram44_left : Option (Grid 12) := box12133_3_gram44_leftRows.map Grid.ofRows
private theorem box12133_3_gram44_left_eq : splitChild? row12133Orientation.signs box12133_3_gram34_right 0 0 1 8 (90406185272195) false = box12133_3_gram44_left := by decide +kernel

private def box12133_3_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram34_right 0 0 1 8 (90406185272195) true).map Grid.toRows)
private def box12133_3_gram44_right : Option (Grid 12) := box12133_3_gram44_rightRows.map Grid.ofRows
private theorem box12133_3_gram44_right_eq : splitChild? row12133Orientation.signs box12133_3_gram34_right 0 0 1 8 (90406185272195) true = box12133_3_gram44_right := by decide +kernel

private def box12133_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram44_left.bind (run row12133Orientation.signs 7 0xa041b5804210b198b08440818031))).map Grid.toRows)
private def box12133_3_gram45_run0 : Option (Grid 12) := box12133_3_gram45_run0Rows.map Grid.ofRows
private theorem box12133_3_gram45_run0_eq : (box12133_3_gram44_left.bind (run row12133Orientation.signs 7 0xa041b5804210b198b08440818031)) = box12133_3_gram45_run0 := by decide +kernel

private theorem box12133_3_gram45_run : box12133_3_gram44_left.bind (run row12133Orientation.signs 7 0xa041b5804210b198b08440818031) = box12133_3_gram45_run0 :=
  box12133_3_gram45_run0_eq

private def box12133_3_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram45_run0 0 0 4 8 (36422641835122) false).map Grid.toRows)
private def box12133_3_gram45_left : Option (Grid 12) := box12133_3_gram45_leftRows.map Grid.ofRows
private theorem box12133_3_gram45_left_eq : splitChild? row12133Orientation.signs box12133_3_gram45_run0 0 0 4 8 (36422641835122) false = box12133_3_gram45_left := by decide +kernel

private def box12133_3_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram45_run0 0 0 4 8 (36422641835122) true).map Grid.toRows)
private def box12133_3_gram45_right : Option (Grid 12) := box12133_3_gram45_rightRows.map Grid.ofRows
private theorem box12133_3_gram45_right_eq : splitChild? row12133Orientation.signs box12133_3_gram45_run0 0 0 4 8 (36422641835122) true = box12133_3_gram45_right := by decide +kernel

private def box12133_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram45_left.bind (run row12133Orientation.signs 32 0x21a442b321b3b1a242a12130321021ba21a992b8a285b2a142a08240213042a5ba85a285ba81b580a9408240324054b842a5b184b08490819041b58054b8b498b19882a59184b08490844381a841a840))).map Grid.toRows)
private def box12133_3_gram46_run0 : Option (Grid 12) := box12133_3_gram46_run0Rows.map Grid.ofRows
private theorem box12133_3_gram46_run0_eq : (box12133_3_gram45_left.bind (run row12133Orientation.signs 32 0x21a442b321b3b1a242a12130321021ba21a992b8a285b2a142a08240213042a5ba85a285ba81b580a9408240324054b842a5b184b08490819041b58054b8b498b19882a59184b08490844381a841a840)) = box12133_3_gram46_run0 := by decide +kernel

private def box12133_3_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram46_run0.bind (run row12133Orientation.signs 8 0x21a442b321b3b1a242a12130321021ba))).map Grid.toRows)
private def box12133_3_gram46_run32 : Option (Grid 12) := box12133_3_gram46_run32Rows.map Grid.ofRows
private theorem box12133_3_gram46_run32_eq : (box12133_3_gram46_run0.bind (run row12133Orientation.signs 8 0x21a442b321b3b1a242a12130321021ba)) = box12133_3_gram46_run32 := by decide +kernel

private theorem box12133_3_gram46_run : box12133_3_gram45_left.bind (run row12133Orientation.signs 40 0x21a442b321b3b1a242a12130321021ba21a992b8a285b2a142a08240213042a5ba85a285ba81b580a9408240324054b842a5b184b08490819041b58054b8b498b19882a59184b08490844381a841a840) = box12133_3_gram46_run32 :=
  run_from_eq row12133Orientation.signs 32 8 0x21a442b321b3b1a242a12130321021ba21a992b8a285b2a142a08240213042a5ba85a285ba81b580a9408240324054b842a5b184b08490819041b58054b8b498b19882a59184b08490844381a841a840 box12133_3_gram46_run0_eq (box12133_3_gram46_run32_eq)

def box12133_3_gram46 : Tree 12 := .close 40 0x21a442b321b3b1a242a12130321021ba21a992b8a285b2a142a08240213042a5ba85a285ba81b580a9408240324054b842a5b184b08490819041b58054b8b498b19882a59184b08490844381a841a840
private theorem box12133_3_gram46_checked : box12133_3_gram46.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram45_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram46_run (by decide +kernel)

private def box12133_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram45_right.bind (run row12133Orientation.signs 23 0xb052b580b24050a942a5b084b2a19081a9419031ba4054b8b498b198ba85a2859184b0849084ba814081a841a840))).map Grid.toRows)
private def box12133_3_gram47_run0 : Option (Grid 12) := box12133_3_gram47_run0Rows.map Grid.ofRows
private theorem box12133_3_gram47_run0_eq : (box12133_3_gram45_right.bind (run row12133Orientation.signs 23 0xb052b580b24050a942a5b084b2a19081a9419031ba4054b8b498b198ba85a2859184b0849084ba814081a841a840)) = box12133_3_gram47_run0 := by decide +kernel

private theorem box12133_3_gram47_run : box12133_3_gram45_right.bind (run row12133Orientation.signs 23 0xb052b580b24050a942a5b084b2a19081a9419031ba4054b8b498b198ba85a2859184b0849084ba814081a841a840) = box12133_3_gram47_run0 :=
  box12133_3_gram47_run0_eq

def box12133_3_gram47 : Tree 12 := .close 23 0xb052b580b24050a942a5b084b2a19081a9419031ba4054b8b498b198ba85a2859184b0849084ba814081a841a840
private theorem box12133_3_gram47_checked : box12133_3_gram47.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram45_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram47_run (by decide +kernel)

def box12133_3_gram45 : Tree 12 := .split 7 0xa041b5804210b198b08440818031 4 8 (36422641835122) box12133_3_gram46 box12133_3_gram47
private theorem box12133_3_gram45_checked : box12133_3_gram45.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram44_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram45_run box12133_3_gram45_left_eq box12133_3_gram45_right_eq box12133_3_gram46_checked box12133_3_gram47_checked

private def box12133_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram44_right.bind (run row12133Orientation.signs 6 0xa0414210b198918440818031))).map Grid.toRows)
private def box12133_3_gram48_run0 : Option (Grid 12) := box12133_3_gram48_run0Rows.map Grid.ofRows
private theorem box12133_3_gram48_run0_eq : (box12133_3_gram44_right.bind (run row12133Orientation.signs 6 0xa0414210b198918440818031)) = box12133_3_gram48_run0 := by decide +kernel

private theorem box12133_3_gram48_run : box12133_3_gram44_right.bind (run row12133Orientation.signs 6 0xa0414210b198918440818031) = box12133_3_gram48_run0 :=
  box12133_3_gram48_run0_eq

private def box12133_3_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram48_run0 0 0 4 8 (36422641835122) false).map Grid.toRows)
private def box12133_3_gram48_left : Option (Grid 12) := box12133_3_gram48_leftRows.map Grid.ofRows
private theorem box12133_3_gram48_left_eq : splitChild? row12133Orientation.signs box12133_3_gram48_run0 0 0 4 8 (36422641835122) false = box12133_3_gram48_left := by decide +kernel

private def box12133_3_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram48_run0 0 0 4 8 (36422641835122) true).map Grid.toRows)
private def box12133_3_gram48_right : Option (Grid 12) := box12133_3_gram48_rightRows.map Grid.ofRows
private theorem box12133_3_gram48_right_eq : splitChild? row12133Orientation.signs box12133_3_gram48_run0 0 0 4 8 (36422641835122) true = box12133_3_gram48_right := by decide +kernel

private def box12133_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram48_left.bind (run row12133Orientation.signs 32 0x403232b142a02130321021a992b842b8a2858243b1a2b2a192a142a092802130321021baa285824042a554b8ba85b580a84050a9b084a0819081a9419031b498b398b19882a59384918490848043ba814381a841))).map Grid.toRows)
private def box12133_3_gram49_run0 : Option (Grid 12) := box12133_3_gram49_run0Rows.map Grid.ofRows
private theorem box12133_3_gram49_run0_eq : (box12133_3_gram48_left.bind (run row12133Orientation.signs 32 0x403232b142a02130321021a992b842b8a2858243b1a2b2a192a142a092802130321021baa285824042a554b8ba85b580a84050a9b084a0819081a9419031b498b398b19882a59384918490848043ba814381a841)) = box12133_3_gram49_run0 := by decide +kernel

private def box12133_3_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram49_run0.bind (run row12133Orientation.signs 10 0x403232b142a02130321021a992b842b8a2858243))).map Grid.toRows)
private def box12133_3_gram49_run32 : Option (Grid 12) := box12133_3_gram49_run32Rows.map Grid.ofRows
private theorem box12133_3_gram49_run32_eq : (box12133_3_gram49_run0.bind (run row12133Orientation.signs 10 0x403232b142a02130321021a992b842b8a2858243)) = box12133_3_gram49_run32 := by decide +kernel

private theorem box12133_3_gram49_run : box12133_3_gram48_left.bind (run row12133Orientation.signs 42 0x403232b142a02130321021a992b842b8a2858243b1a2b2a192a142a092802130321021baa285824042a554b8ba85b580a84050a9b084a0819081a9419031b498b398b19882a59384918490848043ba814381a841) = box12133_3_gram49_run32 :=
  run_from_eq row12133Orientation.signs 32 10 0x403232b142a02130321021a992b842b8a2858243b1a2b2a192a142a092802130321021baa285824042a554b8ba85b580a84050a9b084a0819081a9419031b498b398b19882a59384918490848043ba814381a841 box12133_3_gram49_run0_eq (box12133_3_gram49_run32_eq)

def box12133_3_gram49 : Tree 12 := .close 42 0x403232b142a02130321021a992b842b8a2858243b1a2b2a192a142a092802130321021baa285824042a554b8ba85b580a84050a9b084a0819081a9419031b498b398b19882a59384918490848043ba814381a841
private theorem box12133_3_gram49_checked : box12133_3_gram49.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram48_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram49_run (by decide +kernel)

private def box12133_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram48_right.bind (run row12133Orientation.signs 21 0xb062b2a160a9a6b7ba85b08490849081ba41a941a0419031b580b498b198a2859184b084ba814081a841))).map Grid.toRows)
private def box12133_3_gram50_run0 : Option (Grid 12) := box12133_3_gram50_run0Rows.map Grid.ofRows
private theorem box12133_3_gram50_run0_eq : (box12133_3_gram48_right.bind (run row12133Orientation.signs 21 0xb062b2a160a9a6b7ba85b08490849081ba41a941a0419031b580b498b198a2859184b084ba814081a841)) = box12133_3_gram50_run0 := by decide +kernel

private theorem box12133_3_gram50_run : box12133_3_gram48_right.bind (run row12133Orientation.signs 21 0xb062b2a160a9a6b7ba85b08490849081ba41a941a0419031b580b498b198a2859184b084ba814081a841) = box12133_3_gram50_run0 :=
  box12133_3_gram50_run0_eq

def box12133_3_gram50 : Tree 12 := .close 21 0xb062b2a160a9a6b7ba85b08490849081ba41a941a0419031b580b498b198a2859184b084ba814081a841
private theorem box12133_3_gram50_checked : box12133_3_gram50.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram48_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram50_run (by decide +kernel)

def box12133_3_gram48 : Tree 12 := .split 6 0xa0414210b198918440818031 4 8 (36422641835122) box12133_3_gram49 box12133_3_gram50
private theorem box12133_3_gram48_checked : box12133_3_gram48.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram44_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram48_run box12133_3_gram48_left_eq box12133_3_gram48_right_eq box12133_3_gram49_checked box12133_3_gram50_checked

def box12133_3_gram44 : Tree 12 := .split 0 0x0 1 8 (90406185272195) box12133_3_gram45 box12133_3_gram48
private theorem box12133_3_gram44_checked : box12133_3_gram44.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram34_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram44_run box12133_3_gram44_left_eq box12133_3_gram44_right_eq box12133_3_gram45_checked box12133_3_gram48_checked

def box12133_3_gram34 : Tree 12 := .split 1 0xb498 1 10 (87492275760242) box12133_3_gram35 box12133_3_gram44
private theorem box12133_3_gram34_checked : box12133_3_gram34.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram33_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram34_run box12133_3_gram34_left_eq box12133_3_gram34_right_eq box12133_3_gram35_checked box12133_3_gram44_checked

private def box12133_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram33_right.bind (run row12133Orientation.signs 6 0xb580b084904154b8b4989184))).map Grid.toRows)
private def box12133_3_gram51_run0 : Option (Grid 12) := box12133_3_gram51_run0Rows.map Grid.ofRows
private theorem box12133_3_gram51_run0_eq : (box12133_3_gram33_right.bind (run row12133Orientation.signs 6 0xb580b084904154b8b4989184)) = box12133_3_gram51_run0 := by decide +kernel

private theorem box12133_3_gram51_run : box12133_3_gram33_right.bind (run row12133Orientation.signs 6 0xb580b084904154b8b4989184) = box12133_3_gram51_run0 :=
  box12133_3_gram51_run0_eq

private def box12133_3_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram51_run0 0 0 1 10 (87492275760242) false).map Grid.toRows)
private def box12133_3_gram51_left : Option (Grid 12) := box12133_3_gram51_leftRows.map Grid.ofRows
private theorem box12133_3_gram51_left_eq : splitChild? row12133Orientation.signs box12133_3_gram51_run0 0 0 1 10 (87492275760242) false = box12133_3_gram51_left := by decide +kernel

private def box12133_3_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram51_run0 0 0 1 10 (87492275760242) true).map Grid.toRows)
private def box12133_3_gram51_right : Option (Grid 12) := box12133_3_gram51_rightRows.map Grid.ofRows
private theorem box12133_3_gram51_right_eq : splitChild? row12133Orientation.signs box12133_3_gram51_run0 0 0 1 10 (87492275760242) true = box12133_3_gram51_right := by decide +kernel

private def box12133_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram51_left.bind (run row12133Orientation.signs 2 0x42a1a041))).map Grid.toRows)
private def box12133_3_gram52_run0 : Option (Grid 12) := box12133_3_gram52_run0Rows.map Grid.ofRows
private theorem box12133_3_gram52_run0_eq : (box12133_3_gram51_left.bind (run row12133Orientation.signs 2 0x42a1a041)) = box12133_3_gram52_run0 := by decide +kernel

private theorem box12133_3_gram52_run : box12133_3_gram51_left.bind (run row12133Orientation.signs 2 0x42a1a041) = box12133_3_gram52_run0 :=
  box12133_3_gram52_run0_eq

private def box12133_3_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram52_run0 0 0 1 8 (90406185272195) false).map Grid.toRows)
private def box12133_3_gram52_left : Option (Grid 12) := box12133_3_gram52_leftRows.map Grid.ofRows
private theorem box12133_3_gram52_left_eq : splitChild? row12133Orientation.signs box12133_3_gram52_run0 0 0 1 8 (90406185272195) false = box12133_3_gram52_left := by decide +kernel

private def box12133_3_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram52_run0 0 0 1 8 (90406185272195) true).map Grid.toRows)
private def box12133_3_gram52_right : Option (Grid 12) := box12133_3_gram52_rightRows.map Grid.ofRows
private theorem box12133_3_gram52_right_eq : splitChild? row12133Orientation.signs box12133_3_gram52_run0 0 0 1 8 (90406185272195) true = box12133_3_gram52_right := by decide +kernel

private def box12133_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram52_left.bind (run row12133Orientation.signs 28 0xa052a2b1b2a1ba712130ba8532b4b384b173b7a1b73142a0ba40b5404310a2104210b1985098ba85ba84918490844381a0814081a8418031))).map Grid.toRows)
private def box12133_3_gram53_run0 : Option (Grid 12) := box12133_3_gram53_run0Rows.map Grid.ofRows
private theorem box12133_3_gram53_run0_eq : (box12133_3_gram52_left.bind (run row12133Orientation.signs 28 0xa052a2b1b2a1ba712130ba8532b4b384b173b7a1b73142a0ba40b5404310a2104210b1985098ba85ba84918490844381a0814081a8418031)) = box12133_3_gram53_run0 := by decide +kernel

private theorem box12133_3_gram53_run : box12133_3_gram52_left.bind (run row12133Orientation.signs 28 0xa052a2b1b2a1ba712130ba8532b4b384b173b7a1b73142a0ba40b5404310a2104210b1985098ba85ba84918490844381a0814081a8418031) = box12133_3_gram53_run0 :=
  box12133_3_gram53_run0_eq

def box12133_3_gram53 : Tree 12 := .close 28 0xa052a2b1b2a1ba712130ba8532b4b384b173b7a1b73142a0ba40b5404310a2104210b1985098ba85ba84918490844381a0814081a8418031
private theorem box12133_3_gram53_checked : box12133_3_gram53.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram52_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram53_run (by decide +kernel)

private def box12133_3_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram52_right.bind (run row12133Orientation.signs 10 0x40b8b06260b3b24332404210b084438140818031))).map Grid.toRows)
private def box12133_3_gram54_run0 : Option (Grid 12) := box12133_3_gram54_run0Rows.map Grid.ofRows
private theorem box12133_3_gram54_run0_eq : (box12133_3_gram52_right.bind (run row12133Orientation.signs 10 0x40b8b06260b3b24332404210b084438140818031)) = box12133_3_gram54_run0 := by decide +kernel

private theorem box12133_3_gram54_run : box12133_3_gram52_right.bind (run row12133Orientation.signs 10 0x40b8b06260b3b24332404210b084438140818031) = box12133_3_gram54_run0 :=
  box12133_3_gram54_run0_eq

def box12133_3_gram54 : Tree 12 := .close 10 0x40b8b06260b3b24332404210b084438140818031
private theorem box12133_3_gram54_checked : box12133_3_gram54.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram52_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram54_run (by decide +kernel)

def box12133_3_gram52 : Tree 12 := .split 2 0x42a1a041 1 8 (90406185272195) box12133_3_gram53 box12133_3_gram54
private theorem box12133_3_gram52_checked : box12133_3_gram52.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram51_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram52_run box12133_3_gram52_left_eq box12133_3_gram52_right_eq box12133_3_gram53_checked box12133_3_gram54_checked

private def box12133_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram51_right.bind (run row12133Orientation.signs 1 0xa041))).map Grid.toRows)
private def box12133_3_gram55_run0 : Option (Grid 12) := box12133_3_gram55_run0Rows.map Grid.ofRows
private theorem box12133_3_gram55_run0_eq : (box12133_3_gram51_right.bind (run row12133Orientation.signs 1 0xa041)) = box12133_3_gram55_run0 := by decide +kernel

private theorem box12133_3_gram55_run : box12133_3_gram51_right.bind (run row12133Orientation.signs 1 0xa041) = box12133_3_gram55_run0 :=
  box12133_3_gram55_run0_eq

private def box12133_3_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram55_run0 0 0 1 8 (90406185272195) false).map Grid.toRows)
private def box12133_3_gram55_left : Option (Grid 12) := box12133_3_gram55_leftRows.map Grid.ofRows
private theorem box12133_3_gram55_left_eq : splitChild? row12133Orientation.signs box12133_3_gram55_run0 0 0 1 8 (90406185272195) false = box12133_3_gram55_left := by decide +kernel

private def box12133_3_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram55_run0 0 0 1 8 (90406185272195) true).map Grid.toRows)
private def box12133_3_gram55_right : Option (Grid 12) := box12133_3_gram55_rightRows.map Grid.ofRows
private theorem box12133_3_gram55_right_eq : splitChild? row12133Orientation.signs box12133_3_gram55_run0 0 0 1 8 (90406185272195) true = box12133_3_gram55_right := by decide +kernel

private def box12133_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram55_left.bind (run row12133Orientation.signs 30 0x21a551a4a2b1ba71213054b8b5985198ba8532b4b384b243b73142a09580ba40b54043104210b1985098ba849184b08490844381a0814081a8418031))).map Grid.toRows)
private def box12133_3_gram56_run0 : Option (Grid 12) := box12133_3_gram56_run0Rows.map Grid.ofRows
private theorem box12133_3_gram56_run0_eq : (box12133_3_gram55_left.bind (run row12133Orientation.signs 30 0x21a551a4a2b1ba71213054b8b5985198ba8532b4b384b243b73142a09580ba40b54043104210b1985098ba849184b08490844381a0814081a8418031)) = box12133_3_gram56_run0 := by decide +kernel

private theorem box12133_3_gram56_run : box12133_3_gram55_left.bind (run row12133Orientation.signs 30 0x21a551a4a2b1ba71213054b8b5985198ba8532b4b384b243b73142a09580ba40b54043104210b1985098ba849184b08490844381a0814081a8418031) = box12133_3_gram56_run0 :=
  box12133_3_gram56_run0_eq

def box12133_3_gram56 : Tree 12 := .close 30 0x21a551a4a2b1ba71213054b8b5985198ba8532b4b384b243b73142a09580ba40b54043104210b1985098ba849184b08490844381a0814081a8418031
private theorem box12133_3_gram56_checked : box12133_3_gram56.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram55_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram56_run (by decide +kernel)

private def box12133_3_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram55_right.bind (run row12133Orientation.signs 32 0xb062b271b73121b0213072b6b1a4b243b062b7a1b2a1a251ba403240519842a5ba8551a460b3a041b58095805480a8404210b1985098ba84b3849184b084908443814081a8418031))).map Grid.toRows)
private def box12133_3_gram57_run0 : Option (Grid 12) := box12133_3_gram57_run0Rows.map Grid.ofRows
private theorem box12133_3_gram57_run0_eq : (box12133_3_gram55_right.bind (run row12133Orientation.signs 32 0xb062b271b73121b0213072b6b1a4b243b062b7a1b2a1a251ba403240519842a5ba8551a460b3a041b58095805480a8404210b1985098ba84b3849184b084908443814081a8418031)) = box12133_3_gram57_run0 := by decide +kernel

private def box12133_3_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram57_run0.bind (run row12133Orientation.signs 4 0xb062b271b73121b0))).map Grid.toRows)
private def box12133_3_gram57_run32 : Option (Grid 12) := box12133_3_gram57_run32Rows.map Grid.ofRows
private theorem box12133_3_gram57_run32_eq : (box12133_3_gram57_run0.bind (run row12133Orientation.signs 4 0xb062b271b73121b0)) = box12133_3_gram57_run32 := by decide +kernel

private theorem box12133_3_gram57_run : box12133_3_gram55_right.bind (run row12133Orientation.signs 36 0xb062b271b73121b0213072b6b1a4b243b062b7a1b2a1a251ba403240519842a5ba8551a460b3a041b58095805480a8404210b1985098ba84b3849184b084908443814081a8418031) = box12133_3_gram57_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0xb062b271b73121b0213072b6b1a4b243b062b7a1b2a1a251ba403240519842a5ba8551a460b3a041b58095805480a8404210b1985098ba84b3849184b084908443814081a8418031 box12133_3_gram57_run0_eq (box12133_3_gram57_run32_eq)

def box12133_3_gram57 : Tree 12 := .close 36 0xb062b271b73121b0213072b6b1a4b243b062b7a1b2a1a251ba403240519842a5ba8551a460b3a041b58095805480a8404210b1985098ba84b3849184b084908443814081a8418031
private theorem box12133_3_gram57_checked : box12133_3_gram57.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram55_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram57_run (by decide +kernel)

def box12133_3_gram55 : Tree 12 := .split 1 0xa041 1 8 (90406185272195) box12133_3_gram56 box12133_3_gram57
private theorem box12133_3_gram55_checked : box12133_3_gram55.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram51_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram55_run box12133_3_gram55_left_eq box12133_3_gram55_right_eq box12133_3_gram56_checked box12133_3_gram57_checked

def box12133_3_gram51 : Tree 12 := .split 6 0xb580b084904154b8b4989184 1 10 (87492275760242) box12133_3_gram52 box12133_3_gram55
private theorem box12133_3_gram51_checked : box12133_3_gram51.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram33_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram51_run box12133_3_gram51_left_eq box12133_3_gram51_right_eq box12133_3_gram52_checked box12133_3_gram55_checked

def box12133_3_gram33 : Tree 12 := .split 0 0x0 4 8 (56017018513603) box12133_3_gram34 box12133_3_gram51
private theorem box12133_3_gram33_checked : box12133_3_gram33.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram23_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram33_run box12133_3_gram33_left_eq box12133_3_gram33_right_eq box12133_3_gram34_checked box12133_3_gram51_checked

def box12133_3_gram23 : Tree 12 := .split 0 0x0 1 8 (67434296973385) box12133_3_gram24 box12133_3_gram33
theorem box12133_3_gram23_checked : box12133_3_gram23.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram23_run box12133_3_gram23_left_eq box12133_3_gram23_right_eq box12133_3_gram24_checked box12133_3_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

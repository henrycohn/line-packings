module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box01.Bounds

/-! # Gram checks for row 12133 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_1_gram23_run : box12133_1_gram3_right.bind (run row12133Orientation.signs 0 0x0) = box12133_1_gram3_right :=
  run_from_zero row12133Orientation.signs 0 box12133_1_gram3_right

private def box12133_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram3_right 0 0 1 8 (65744366799136) false).map Grid.toRows)
private def box12133_1_gram23_left : Option (Grid 12) := box12133_1_gram23_leftRows.map Grid.ofRows
private theorem box12133_1_gram23_left_eq : splitChild? row12133Orientation.signs box12133_1_gram3_right 0 0 1 8 (65744366799136) false = box12133_1_gram23_left := by decide +kernel

private def box12133_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram3_right 0 0 1 8 (65744366799136) true).map Grid.toRows)
private def box12133_1_gram23_right : Option (Grid 12) := box12133_1_gram23_rightRows.map Grid.ofRows
private theorem box12133_1_gram23_right_eq : splitChild? row12133Orientation.signs box12133_1_gram3_right 0 0 1 8 (65744366799136) true = box12133_1_gram23_right := by decide +kernel

private def box12133_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram23_left.bind (run row12133Orientation.signs 9 0x96b8b7818671a0414310b183618340818731))).map Grid.toRows)
private def box12133_1_gram24_run0 : Option (Grid 12) := box12133_1_gram24_run0Rows.map Grid.ofRows
private theorem box12133_1_gram24_run0_eq : (box12133_1_gram23_left.bind (run row12133Orientation.signs 9 0x96b8b7818671a0414310b183618340818731)) = box12133_1_gram24_run0 := by decide +kernel

private theorem box12133_1_gram24_run : box12133_1_gram23_left.bind (run row12133Orientation.signs 9 0x96b8b7818671a0414310b183618340818731) = box12133_1_gram24_run0 :=
  box12133_1_gram24_run0_eq

private def box12133_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram24_run0 0 0 4 8 (54160013638720) false).map Grid.toRows)
private def box12133_1_gram24_left : Option (Grid 12) := box12133_1_gram24_leftRows.map Grid.ofRows
private theorem box12133_1_gram24_left_eq : splitChild? row12133Orientation.signs box12133_1_gram24_run0 0 0 4 8 (54160013638720) false = box12133_1_gram24_left := by decide +kernel

private def box12133_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram24_run0 0 0 4 8 (54160013638720) true).map Grid.toRows)
private def box12133_1_gram24_right : Option (Grid 12) := box12133_1_gram24_rightRows.map Grid.ofRows
private theorem box12133_1_gram24_right_eq : splitChild? row12133Orientation.signs box12133_1_gram24_run0 0 0 4 8 (54160013638720) true = box12133_1_gram24_right := by decide +kernel

private def box12133_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram24_left.bind (run row12133Orientation.signs 11 0xb58092a4b084a081a0414210b498a98491844081a841))).map Grid.toRows)
private def box12133_1_gram25_run0 : Option (Grid 12) := box12133_1_gram25_run0Rows.map Grid.ofRows
private theorem box12133_1_gram25_run0_eq : (box12133_1_gram24_left.bind (run row12133Orientation.signs 11 0xb58092a4b084a081a0414210b498a98491844081a841)) = box12133_1_gram25_run0 := by decide +kernel

private theorem box12133_1_gram25_run : box12133_1_gram24_left.bind (run row12133Orientation.signs 11 0xb58092a4b084a081a0414210b498a98491844081a841) = box12133_1_gram25_run0 :=
  box12133_1_gram25_run0_eq

private def box12133_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram25_run0 0 0 1 10 (85872992000666) false).map Grid.toRows)
private def box12133_1_gram25_left : Option (Grid 12) := box12133_1_gram25_leftRows.map Grid.ofRows
private theorem box12133_1_gram25_left_eq : splitChild? row12133Orientation.signs box12133_1_gram25_run0 0 0 1 10 (85872992000666) false = box12133_1_gram25_left := by decide +kernel

private def box12133_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram25_run0 0 0 1 10 (85872992000666) true).map Grid.toRows)
private def box12133_1_gram25_right : Option (Grid 12) := box12133_1_gram25_rightRows.map Grid.ofRows
private theorem box12133_1_gram25_right_eq : splitChild? row12133Orientation.signs box12133_1_gram25_run0 0 0 1 10 (85872992000666) true = box12133_1_gram25_right := by decide +kernel

private def box12133_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram25_left.bind (run row12133Orientation.signs 31 0xb43242a142812130321021a992b8b298a28592a182a12130321021a992b8a285b2a182a1a28582a1a28582a5ba85a285a984ba81a871a840824042a1a081))).map Grid.toRows)
private def box12133_1_gram26_run0 : Option (Grid 12) := box12133_1_gram26_run0Rows.map Grid.ofRows
private theorem box12133_1_gram26_run0_eq : (box12133_1_gram25_left.bind (run row12133Orientation.signs 31 0xb43242a142812130321021a992b8b298a28592a182a12130321021a992b8a285b2a182a1a28582a1a28582a5ba85a285a984ba81a871a840824042a1a081)) = box12133_1_gram26_run0 := by decide +kernel

private theorem box12133_1_gram26_run : box12133_1_gram25_left.bind (run row12133Orientation.signs 31 0xb43242a142812130321021a992b8b298a28592a182a12130321021a992b8a285b2a182a1a28582a1a28582a5ba85a285a984ba81a871a840824042a1a081) = box12133_1_gram26_run0 :=
  box12133_1_gram26_run0_eq

def box12133_1_gram26 : Tree 12 := .close 31 0xb43242a142812130321021a992b8b298a28592a182a12130321021a992b8a285b2a182a1a28582a1a28582a5ba85a285a984ba81a871a840824042a1a081
private theorem box12133_1_gram26_checked : box12133_1_gram26.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram25_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram26_run (by decide +kernel)

private def box12133_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram25_right.bind (run row12133Orientation.signs 3 0x642042a0a041))).map Grid.toRows)
private def box12133_1_gram27_run0 : Option (Grid 12) := box12133_1_gram27_run0Rows.map Grid.ofRows
private theorem box12133_1_gram27_run0_eq : (box12133_1_gram25_right.bind (run row12133Orientation.signs 3 0x642042a0a041)) = box12133_1_gram27_run0 := by decide +kernel

private theorem box12133_1_gram27_run : box12133_1_gram25_right.bind (run row12133Orientation.signs 3 0x642042a0a041) = box12133_1_gram27_run0 :=
  box12133_1_gram27_run0_eq

private def box12133_1_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram27_run0 0 0 1 8 (42613968773595) false).map Grid.toRows)
private def box12133_1_gram27_left : Option (Grid 12) := box12133_1_gram27_leftRows.map Grid.ofRows
private theorem box12133_1_gram27_left_eq : splitChild? row12133Orientation.signs box12133_1_gram27_run0 0 0 1 8 (42613968773595) false = box12133_1_gram27_left := by decide +kernel

private def box12133_1_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram27_run0 0 0 1 8 (42613968773595) true).map Grid.toRows)
private def box12133_1_gram27_right : Option (Grid 12) := box12133_1_gram27_rightRows.map Grid.ofRows
private theorem box12133_1_gram27_right_eq : splitChild? row12133Orientation.signs box12133_1_gram27_run0 0 0 1 8 (42613968773595) true = box12133_1_gram27_right := by decide +kernel

private def box12133_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram27_left.bind (run row12133Orientation.signs 24 0x312021a992b882a5a28532b492a4a9849184b243428142a0824032404310421082a5a285a0814081a871a84180418731))).map Grid.toRows)
private def box12133_1_gram28_run0 : Option (Grid 12) := box12133_1_gram28_run0Rows.map Grid.ofRows
private theorem box12133_1_gram28_run0_eq : (box12133_1_gram27_left.bind (run row12133Orientation.signs 24 0x312021a992b882a5a28532b492a4a9849184b243428142a0824032404310421082a5a285a0814081a871a84180418731)) = box12133_1_gram28_run0 := by decide +kernel

private theorem box12133_1_gram28_run : box12133_1_gram27_left.bind (run row12133Orientation.signs 24 0x312021a992b882a5a28532b492a4a9849184b243428142a0824032404310421082a5a285a0814081a871a84180418731) = box12133_1_gram28_run0 :=
  box12133_1_gram28_run0_eq

def box12133_1_gram28 : Tree 12 := .close 24 0x312021a992b882a5a28532b492a4a9849184b243428142a0824032404310421082a5a285a0814081a871a84180418731
private theorem box12133_1_gram28_checked : box12133_1_gram28.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram27_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram28_run (by decide +kernel)

private def box12133_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram27_right.bind (run row12133Orientation.signs 27 0xb140b430b130b062b2a1ba402130ba85a2856084ba818671a041b580a84082403240642043104210b198b08460844081a84187318031))).map Grid.toRows)
private def box12133_1_gram29_run0 : Option (Grid 12) := box12133_1_gram29_run0Rows.map Grid.ofRows
private theorem box12133_1_gram29_run0_eq : (box12133_1_gram27_right.bind (run row12133Orientation.signs 27 0xb140b430b130b062b2a1ba402130ba85a2856084ba818671a041b580a84082403240642043104210b198b08460844081a84187318031)) = box12133_1_gram29_run0 := by decide +kernel

private theorem box12133_1_gram29_run : box12133_1_gram27_right.bind (run row12133Orientation.signs 27 0xb140b430b130b062b2a1ba402130ba85a2856084ba818671a041b580a84082403240642043104210b198b08460844081a84187318031) = box12133_1_gram29_run0 :=
  box12133_1_gram29_run0_eq

def box12133_1_gram29 : Tree 12 := .close 27 0xb140b430b130b062b2a1ba402130ba85a2856084ba818671a041b580a84082403240642043104210b198b08460844081a84187318031
private theorem box12133_1_gram29_checked : box12133_1_gram29.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram27_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram29_run (by decide +kernel)

def box12133_1_gram27 : Tree 12 := .split 3 0x642042a0a041 1 8 (42613968773595) box12133_1_gram28 box12133_1_gram29
private theorem box12133_1_gram27_checked : box12133_1_gram27.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram25_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram27_run box12133_1_gram27_left_eq box12133_1_gram27_right_eq box12133_1_gram28_checked box12133_1_gram29_checked

def box12133_1_gram25 : Tree 12 := .split 11 0xb58092a4b084a081a0414210b498a98491844081a841 1 10 (85872992000666) box12133_1_gram26 box12133_1_gram27
private theorem box12133_1_gram25_checked : box12133_1_gram25.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram24_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram25_run box12133_1_gram25_left_eq box12133_1_gram25_right_eq box12133_1_gram26_checked box12133_1_gram27_checked

private def box12133_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram24_right.bind (run row12133Orientation.signs 31 0xb08440b3b062b27121b0b280824043104210b07670b4b384b0846084b731403142a0431064b9b498b19864a7b076918474834381a08170814081a8418041))).map Grid.toRows)
private def box12133_1_gram30_run0 : Option (Grid 12) := box12133_1_gram30_run0Rows.map Grid.ofRows
private theorem box12133_1_gram30_run0_eq : (box12133_1_gram24_right.bind (run row12133Orientation.signs 31 0xb08440b3b062b27121b0b280824043104210b07670b4b384b0846084b731403142a0431064b9b498b19864a7b076918474834381a08170814081a8418041)) = box12133_1_gram30_run0 := by decide +kernel

private theorem box12133_1_gram30_run : box12133_1_gram24_right.bind (run row12133Orientation.signs 31 0xb08440b3b062b27121b0b280824043104210b07670b4b384b0846084b731403142a0431064b9b498b19864a7b076918474834381a08170814081a8418041) = box12133_1_gram30_run0 :=
  box12133_1_gram30_run0_eq

def box12133_1_gram30 : Tree 12 := .close 31 0xb08440b3b062b27121b0b280824043104210b07670b4b384b0846084b731403142a0431064b9b498b19864a7b076918474834381a08170814081a8418041
private theorem box12133_1_gram30_checked : box12133_1_gram30.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram24_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram30_run (by decide +kernel)

def box12133_1_gram24 : Tree 12 := .split 9 0x96b8b7818671a0414310b183618340818731 4 8 (54160013638720) box12133_1_gram25 box12133_1_gram30
private theorem box12133_1_gram24_checked : box12133_1_gram24.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram23_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram24_run box12133_1_gram24_left_eq box12133_1_gram24_right_eq box12133_1_gram25_checked box12133_1_gram30_checked

private def box12133_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram23_right.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_1_gram31_run0 : Option (Grid 12) := box12133_1_gram31_run0Rows.map Grid.ofRows
private theorem box12133_1_gram31_run0_eq : (box12133_1_gram23_right.bind (run row12133Orientation.signs 1 0x8031)) = box12133_1_gram31_run0 := by decide +kernel

private theorem box12133_1_gram31_run : box12133_1_gram23_right.bind (run row12133Orientation.signs 1 0x8031) = box12133_1_gram31_run0 :=
  box12133_1_gram31_run0_eq

private def box12133_1_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram31_run0 0 0 4 8 (54160013638720) false).map Grid.toRows)
private def box12133_1_gram31_left : Option (Grid 12) := box12133_1_gram31_leftRows.map Grid.ofRows
private theorem box12133_1_gram31_left_eq : splitChild? row12133Orientation.signs box12133_1_gram31_run0 0 0 4 8 (54160013638720) false = box12133_1_gram31_left := by decide +kernel

private def box12133_1_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram31_run0 0 0 4 8 (54160013638720) true).map Grid.toRows)
private def box12133_1_gram31_right : Option (Grid 12) := box12133_1_gram31_rightRows.map Grid.ofRows
private theorem box12133_1_gram31_right_eq : splitChild? row12133Orientation.signs box12133_1_gram31_run0 0 0 4 8 (54160013638720) true = box12133_1_gram31_right := by decide +kernel

private def box12133_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram31_left.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_1_gram32_run0 : Option (Grid 12) := box12133_1_gram32_run0Rows.map Grid.ofRows
private theorem box12133_1_gram32_run0_eq : (box12133_1_gram31_left.bind (run row12133Orientation.signs 1 0xb498)) = box12133_1_gram32_run0 := by decide +kernel

private theorem box12133_1_gram32_run : box12133_1_gram31_left.bind (run row12133Orientation.signs 1 0xb498) = box12133_1_gram32_run0 :=
  box12133_1_gram32_run0_eq

private def box12133_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram32_run0 0 0 1 10 (85872992000666) false).map Grid.toRows)
private def box12133_1_gram32_left : Option (Grid 12) := box12133_1_gram32_leftRows.map Grid.ofRows
private theorem box12133_1_gram32_left_eq : splitChild? row12133Orientation.signs box12133_1_gram32_run0 0 0 1 10 (85872992000666) false = box12133_1_gram32_left := by decide +kernel

private def box12133_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram32_run0 0 0 1 10 (85872992000666) true).map Grid.toRows)
private def box12133_1_gram32_right : Option (Grid 12) := box12133_1_gram32_rightRows.map Grid.ofRows
private theorem box12133_1_gram32_right_eq : splitChild? row12133Orientation.signs box12133_1_gram32_run0 0 0 1 10 (85872992000666) true = box12133_1_gram32_right := by decide +kernel

private def box12133_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram32_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_1_gram33_run0 : Option (Grid 12) := box12133_1_gram33_run0Rows.map Grid.ofRows
private theorem box12133_1_gram33_run0_eq : (box12133_1_gram32_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_1_gram33_run0 := by decide +kernel

private theorem box12133_1_gram33_run : box12133_1_gram32_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_1_gram33_run0 :=
  box12133_1_gram33_run0_eq

private def box12133_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram33_run0 0 0 1 8 (88874764824676) false).map Grid.toRows)
private def box12133_1_gram33_left : Option (Grid 12) := box12133_1_gram33_leftRows.map Grid.ofRows
private theorem box12133_1_gram33_left_eq : splitChild? row12133Orientation.signs box12133_1_gram33_run0 0 0 1 8 (88874764824676) false = box12133_1_gram33_left := by decide +kernel

private def box12133_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram33_run0 0 0 1 8 (88874764824676) true).map Grid.toRows)
private def box12133_1_gram33_right : Option (Grid 12) := box12133_1_gram33_rightRows.map Grid.ofRows
private theorem box12133_1_gram33_right_eq : splitChild? row12133Orientation.signs box12133_1_gram33_run0 0 0 1 8 (88874764824676) true = box12133_1_gram33_right := by decide +kernel

private def box12133_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram33_left.bind (run row12133Orientation.signs 17 0x42a121303240421042a121303240421042a12130b58032404210b084438140818031))).map Grid.toRows)
private def box12133_1_gram34_run0 : Option (Grid 12) := box12133_1_gram34_run0Rows.map Grid.ofRows
private theorem box12133_1_gram34_run0_eq : (box12133_1_gram33_left.bind (run row12133Orientation.signs 17 0x42a121303240421042a121303240421042a12130b58032404210b084438140818031)) = box12133_1_gram34_run0 := by decide +kernel

private theorem box12133_1_gram34_run : box12133_1_gram33_left.bind (run row12133Orientation.signs 17 0x42a121303240421042a121303240421042a12130b58032404210b084438140818031) = box12133_1_gram34_run0 :=
  box12133_1_gram34_run0_eq

private def box12133_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram34_run0 0 0 4 8 (34420373934180) false).map Grid.toRows)
private def box12133_1_gram34_left : Option (Grid 12) := box12133_1_gram34_leftRows.map Grid.ofRows
private theorem box12133_1_gram34_left_eq : splitChild? row12133Orientation.signs box12133_1_gram34_run0 0 0 4 8 (34420373934180) false = box12133_1_gram34_left := by decide +kernel

private def box12133_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram34_run0 0 0 4 8 (34420373934180) true).map Grid.toRows)
private def box12133_1_gram34_right : Option (Grid 12) := box12133_1_gram34_rightRows.map Grid.ofRows
private theorem box12133_1_gram34_right_eq : splitChild? row12133Orientation.signs box12133_1_gram34_run0 0 0 4 8 (34420373934180) true = box12133_1_gram34_right := by decide +kernel

private def box12133_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram34_left.bind (run row12133Orientation.signs 32 0x312021a992b8a28532b4b24342a1428121308210321021a992b8a285b2a192a1ba81824042a5ba85a285421054b8b498b19882a5a984928491844381a8418240))).map Grid.toRows)
private def box12133_1_gram35_run0 : Option (Grid 12) := box12133_1_gram35_run0Rows.map Grid.ofRows
private theorem box12133_1_gram35_run0_eq : (box12133_1_gram34_left.bind (run row12133Orientation.signs 32 0x312021a992b8a28532b4b24342a1428121308210321021a992b8a285b2a192a1ba81824042a5ba85a285421054b8b498b19882a5a984928491844381a8418240)) = box12133_1_gram35_run0 := by decide +kernel

private theorem box12133_1_gram35_run : box12133_1_gram34_left.bind (run row12133Orientation.signs 32 0x312021a992b8a28532b4b24342a1428121308210321021a992b8a285b2a192a1ba81824042a5ba85a285421054b8b498b19882a5a984928491844381a8418240) = box12133_1_gram35_run0 :=
  box12133_1_gram35_run0_eq

def box12133_1_gram35 : Tree 12 := .close 32 0x312021a992b8a28532b4b24342a1428121308210321021a992b8a285b2a192a1ba81824042a5ba85a285421054b8b498b19882a5a984928491844381a8418240
private theorem box12133_1_gram35_checked : box12133_1_gram35.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram34_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram35_run (by decide +kernel)

private def box12133_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram34_right.bind (run row12133Orientation.signs 12 0xb27672b1b7a1b2a1ba81b731b198ba85a2859184a8418240))).map Grid.toRows)
private def box12133_1_gram36_run0 : Option (Grid 12) := box12133_1_gram36_run0Rows.map Grid.ofRows
private theorem box12133_1_gram36_run0_eq : (box12133_1_gram34_right.bind (run row12133Orientation.signs 12 0xb27672b1b7a1b2a1ba81b731b198ba85a2859184a8418240)) = box12133_1_gram36_run0 := by decide +kernel

private theorem box12133_1_gram36_run : box12133_1_gram34_right.bind (run row12133Orientation.signs 12 0xb27672b1b7a1b2a1ba81b731b198ba85a2859184a8418240) = box12133_1_gram36_run0 :=
  box12133_1_gram36_run0_eq

def box12133_1_gram36 : Tree 12 := .close 12 0xb27672b1b7a1b2a1ba81b731b198ba85a2859184a8418240
private theorem box12133_1_gram36_checked : box12133_1_gram36.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram34_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram36_run (by decide +kernel)

def box12133_1_gram34 : Tree 12 := .split 17 0x42a121303240421042a121303240421042a12130b58032404210b084438140818031 4 8 (34420373934180) box12133_1_gram35 box12133_1_gram36
private theorem box12133_1_gram34_checked : box12133_1_gram34.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram33_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram34_run box12133_1_gram34_left_eq box12133_1_gram34_right_eq box12133_1_gram35_checked box12133_1_gram36_checked

private def box12133_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram33_right.bind (run row12133Orientation.signs 5 0x4210b198918440818031))).map Grid.toRows)
private def box12133_1_gram37_run0 : Option (Grid 12) := box12133_1_gram37_run0Rows.map Grid.ofRows
private theorem box12133_1_gram37_run0_eq : (box12133_1_gram33_right.bind (run row12133Orientation.signs 5 0x4210b198918440818031)) = box12133_1_gram37_run0 := by decide +kernel

private theorem box12133_1_gram37_run : box12133_1_gram33_right.bind (run row12133Orientation.signs 5 0x4210b198918440818031) = box12133_1_gram37_run0 :=
  box12133_1_gram37_run0_eq

private def box12133_1_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram37_run0 0 0 4 8 (34420373934180) false).map Grid.toRows)
private def box12133_1_gram37_left : Option (Grid 12) := box12133_1_gram37_leftRows.map Grid.ofRows
private theorem box12133_1_gram37_left_eq : splitChild? row12133Orientation.signs box12133_1_gram37_run0 0 0 4 8 (34420373934180) false = box12133_1_gram37_left := by decide +kernel

private def box12133_1_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram37_run0 0 0 4 8 (34420373934180) true).map Grid.toRows)
private def box12133_1_gram37_right : Option (Grid 12) := box12133_1_gram37_rightRows.map Grid.ofRows
private theorem box12133_1_gram37_right_eq : splitChild? row12133Orientation.signs box12133_1_gram37_run0 0 0 4 8 (34420373934180) true = box12133_1_gram37_right := by decide +kernel

private def box12133_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram37_left.bind (run row12133Orientation.signs 32 0xb13232b1b3212130321021a992b88295a2858243b1a2b2a192a12130321021baa28592808240213042103240213042a5324054b842a5ba85b58054b8b0849081a9419031b580b498b19882a593849184b0848043ba814381a841))).map Grid.toRows)
private def box12133_1_gram38_run0 : Option (Grid 12) := box12133_1_gram38_run0Rows.map Grid.ofRows
private theorem box12133_1_gram38_run0_eq : (box12133_1_gram37_left.bind (run row12133Orientation.signs 32 0xb13232b1b3212130321021a992b88295a2858243b1a2b2a192a12130321021baa28592808240213042103240213042a5324054b842a5ba85b58054b8b0849081a9419031b580b498b19882a593849184b0848043ba814381a841)) = box12133_1_gram38_run0 := by decide +kernel

private def box12133_1_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram38_run0.bind (run row12133Orientation.signs 13 0xb13232b1b3212130321021a992b88295a2858243b1a2b2a192a1))).map Grid.toRows)
private def box12133_1_gram38_run32 : Option (Grid 12) := box12133_1_gram38_run32Rows.map Grid.ofRows
private theorem box12133_1_gram38_run32_eq : (box12133_1_gram38_run0.bind (run row12133Orientation.signs 13 0xb13232b1b3212130321021a992b88295a2858243b1a2b2a192a1)) = box12133_1_gram38_run32 := by decide +kernel

private theorem box12133_1_gram38_run : box12133_1_gram37_left.bind (run row12133Orientation.signs 45 0xb13232b1b3212130321021a992b88295a2858243b1a2b2a192a12130321021baa28592808240213042103240213042a5324054b842a5ba85b58054b8b0849081a9419031b580b498b19882a593849184b0848043ba814381a841) = box12133_1_gram38_run32 :=
  run_from_eq row12133Orientation.signs 32 13 0xb13232b1b3212130321021a992b88295a2858243b1a2b2a192a12130321021baa28592808240213042103240213042a5324054b842a5ba85b58054b8b0849081a9419031b580b498b19882a593849184b0848043ba814381a841 box12133_1_gram38_run0_eq (box12133_1_gram38_run32_eq)

def box12133_1_gram38 : Tree 12 := .close 45 0xb13232b1b3212130321021a992b88295a2858243b1a2b2a192a12130321021baa28592808240213042103240213042a5324054b842a5ba85b58054b8b0849081a9419031b580b498b19882a593849184b0848043ba814381a841
private theorem box12133_1_gram38_checked : box12133_1_gram38.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram37_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram38_run (by decide +kernel)

private def box12133_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram37_right.bind (run row12133Orientation.signs 27 0xa072a2b172b1b7a1b2a12130ba85a28532b4b384b184ba71ba41b731b580a84032404210b498b1989184b084ba814381a0814081a841))).map Grid.toRows)
private def box12133_1_gram39_run0 : Option (Grid 12) := box12133_1_gram39_run0Rows.map Grid.ofRows
private theorem box12133_1_gram39_run0_eq : (box12133_1_gram37_right.bind (run row12133Orientation.signs 27 0xa072a2b172b1b7a1b2a12130ba85a28532b4b384b184ba71ba41b731b580a84032404210b498b1989184b084ba814381a0814081a841)) = box12133_1_gram39_run0 := by decide +kernel

private theorem box12133_1_gram39_run : box12133_1_gram37_right.bind (run row12133Orientation.signs 27 0xa072a2b172b1b7a1b2a12130ba85a28532b4b384b184ba71ba41b731b580a84032404210b498b1989184b084ba814381a0814081a841) = box12133_1_gram39_run0 :=
  box12133_1_gram39_run0_eq

def box12133_1_gram39 : Tree 12 := .close 27 0xa072a2b172b1b7a1b2a12130ba85a28532b4b384b184ba71ba41b731b580a84032404210b498b1989184b084ba814381a0814081a841
private theorem box12133_1_gram39_checked : box12133_1_gram39.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram37_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram39_run (by decide +kernel)

def box12133_1_gram37 : Tree 12 := .split 5 0x4210b198918440818031 4 8 (34420373934180) box12133_1_gram38 box12133_1_gram39
private theorem box12133_1_gram37_checked : box12133_1_gram37.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram33_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram37_run box12133_1_gram37_left_eq box12133_1_gram37_right_eq box12133_1_gram38_checked box12133_1_gram39_checked

def box12133_1_gram33 : Tree 12 := .split 1 0x42a1 1 8 (88874764824676) box12133_1_gram34 box12133_1_gram37
private theorem box12133_1_gram33_checked : box12133_1_gram33.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram32_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram33_run box12133_1_gram33_left_eq box12133_1_gram33_right_eq box12133_1_gram34_checked box12133_1_gram37_checked

private theorem box12133_1_gram40_run : box12133_1_gram32_right.bind (run row12133Orientation.signs 0 0x0) = box12133_1_gram32_right :=
  run_from_zero row12133Orientation.signs 0 box12133_1_gram32_right

private def box12133_1_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram32_right 0 0 1 8 (88874764824676) false).map Grid.toRows)
private def box12133_1_gram40_left : Option (Grid 12) := box12133_1_gram40_leftRows.map Grid.ofRows
private theorem box12133_1_gram40_left_eq : splitChild? row12133Orientation.signs box12133_1_gram32_right 0 0 1 8 (88874764824676) false = box12133_1_gram40_left := by decide +kernel

private def box12133_1_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram32_right 0 0 1 8 (88874764824676) true).map Grid.toRows)
private def box12133_1_gram40_right : Option (Grid 12) := box12133_1_gram40_rightRows.map Grid.ofRows
private theorem box12133_1_gram40_right_eq : splitChild? row12133Orientation.signs box12133_1_gram32_right 0 0 1 8 (88874764824676) true = box12133_1_gram40_right := by decide +kernel

private def box12133_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram40_left.bind (run row12133Orientation.signs 7 0xa041b5804210b198b08440818031))).map Grid.toRows)
private def box12133_1_gram41_run0 : Option (Grid 12) := box12133_1_gram41_run0Rows.map Grid.ofRows
private theorem box12133_1_gram41_run0_eq : (box12133_1_gram40_left.bind (run row12133Orientation.signs 7 0xa041b5804210b198b08440818031)) = box12133_1_gram41_run0 := by decide +kernel

private theorem box12133_1_gram41_run : box12133_1_gram40_left.bind (run row12133Orientation.signs 7 0xa041b5804210b198b08440818031) = box12133_1_gram41_run0 :=
  box12133_1_gram41_run0_eq

private def box12133_1_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram41_run0 0 0 4 8 (34420373934180) false).map Grid.toRows)
private def box12133_1_gram41_left : Option (Grid 12) := box12133_1_gram41_leftRows.map Grid.ofRows
private theorem box12133_1_gram41_left_eq : splitChild? row12133Orientation.signs box12133_1_gram41_run0 0 0 4 8 (34420373934180) false = box12133_1_gram41_left := by decide +kernel

private def box12133_1_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram41_run0 0 0 4 8 (34420373934180) true).map Grid.toRows)
private def box12133_1_gram41_right : Option (Grid 12) := box12133_1_gram41_rightRows.map Grid.ofRows
private theorem box12133_1_gram41_right_eq : splitChild? row12133Orientation.signs box12133_1_gram41_run0 0 0 4 8 (34420373934180) true = box12133_1_gram41_right := by decide +kernel

private def box12133_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram41_left.bind (run row12133Orientation.signs 25 0x2184825442b321b3b1a2b2a142a142812130321021baba85a285ba81b580824042a5b184b08454b8b49882a54381a841a840))).map Grid.toRows)
private def box12133_1_gram42_run0 : Option (Grid 12) := box12133_1_gram42_run0Rows.map Grid.ofRows
private theorem box12133_1_gram42_run0_eq : (box12133_1_gram41_left.bind (run row12133Orientation.signs 25 0x2184825442b321b3b1a2b2a142a142812130321021baba85a285ba81b580824042a5b184b08454b8b49882a54381a841a840)) = box12133_1_gram42_run0 := by decide +kernel

private theorem box12133_1_gram42_run : box12133_1_gram41_left.bind (run row12133Orientation.signs 25 0x2184825442b321b3b1a2b2a142a142812130321021baba85a285ba81b580824042a5b184b08454b8b49882a54381a841a840) = box12133_1_gram42_run0 :=
  box12133_1_gram42_run0_eq

def box12133_1_gram42 : Tree 12 := .close 25 0x2184825442b321b3b1a2b2a142a142812130321021baba85a285ba81b580824042a5b184b08454b8b49882a54381a841a840
private theorem box12133_1_gram42_checked : box12133_1_gram42.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram41_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram42_run (by decide +kernel)

private def box12133_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram41_right.bind (run row12133Orientation.signs 21 0xb4323240432042a532b4b384b2a142a0421054b8b498b198ba85a2859184ba814381a0814081a841a840))).map Grid.toRows)
private def box12133_1_gram43_run0 : Option (Grid 12) := box12133_1_gram43_run0Rows.map Grid.ofRows
private theorem box12133_1_gram43_run0_eq : (box12133_1_gram41_right.bind (run row12133Orientation.signs 21 0xb4323240432042a532b4b384b2a142a0421054b8b498b198ba85a2859184ba814381a0814081a841a840)) = box12133_1_gram43_run0 := by decide +kernel

private theorem box12133_1_gram43_run : box12133_1_gram41_right.bind (run row12133Orientation.signs 21 0xb4323240432042a532b4b384b2a142a0421054b8b498b198ba85a2859184ba814381a0814081a841a840) = box12133_1_gram43_run0 :=
  box12133_1_gram43_run0_eq

def box12133_1_gram43 : Tree 12 := .close 21 0xb4323240432042a532b4b384b2a142a0421054b8b498b198ba85a2859184ba814381a0814081a841a840
private theorem box12133_1_gram43_checked : box12133_1_gram43.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram41_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram43_run (by decide +kernel)

def box12133_1_gram41 : Tree 12 := .split 7 0xa041b5804210b198b08440818031 4 8 (34420373934180) box12133_1_gram42 box12133_1_gram43
private theorem box12133_1_gram41_checked : box12133_1_gram41.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram40_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram41_run box12133_1_gram41_left_eq box12133_1_gram41_right_eq box12133_1_gram42_checked box12133_1_gram43_checked

private def box12133_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram40_right.bind (run row12133Orientation.signs 5 0xa0414210b19840818031))).map Grid.toRows)
private def box12133_1_gram44_run0 : Option (Grid 12) := box12133_1_gram44_run0Rows.map Grid.ofRows
private theorem box12133_1_gram44_run0_eq : (box12133_1_gram40_right.bind (run row12133Orientation.signs 5 0xa0414210b19840818031)) = box12133_1_gram44_run0 := by decide +kernel

private theorem box12133_1_gram44_run : box12133_1_gram40_right.bind (run row12133Orientation.signs 5 0xa0414210b19840818031) = box12133_1_gram44_run0 :=
  box12133_1_gram44_run0_eq

private def box12133_1_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram44_run0 0 0 4 8 (34420373934180) false).map Grid.toRows)
private def box12133_1_gram44_left : Option (Grid 12) := box12133_1_gram44_leftRows.map Grid.ofRows
private theorem box12133_1_gram44_left_eq : splitChild? row12133Orientation.signs box12133_1_gram44_run0 0 0 4 8 (34420373934180) false = box12133_1_gram44_left := by decide +kernel

private def box12133_1_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram44_run0 0 0 4 8 (34420373934180) true).map Grid.toRows)
private def box12133_1_gram44_right : Option (Grid 12) := box12133_1_gram44_rightRows.map Grid.ofRows
private theorem box12133_1_gram44_right_eq : splitChild? row12133Orientation.signs box12133_1_gram44_run0 0 0 4 8 (34420373934180) true = box12133_1_gram44_right := by decide +kernel

private def box12133_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram44_left.bind (run row12133Orientation.signs 32 0xa2b1a241ba2142a02130321021ba42b8a285b2438240324042a554b8ba85b58050a9b0849081a9419031b498b398b19882a5a2859384918490848043ba814381a081a841))).map Grid.toRows)
private def box12133_1_gram45_run0 : Option (Grid 12) := box12133_1_gram45_run0Rows.map Grid.ofRows
private theorem box12133_1_gram45_run0_eq : (box12133_1_gram44_left.bind (run row12133Orientation.signs 32 0xa2b1a241ba2142a02130321021ba42b8a285b2438240324042a554b8ba85b58050a9b0849081a9419031b498b398b19882a5a2859384918490848043ba814381a081a841)) = box12133_1_gram45_run0 := by decide +kernel

private def box12133_1_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram45_run0.bind (run row12133Orientation.signs 2 0xa2b1a241))).map Grid.toRows)
private def box12133_1_gram45_run32 : Option (Grid 12) := box12133_1_gram45_run32Rows.map Grid.ofRows
private theorem box12133_1_gram45_run32_eq : (box12133_1_gram45_run0.bind (run row12133Orientation.signs 2 0xa2b1a241)) = box12133_1_gram45_run32 := by decide +kernel

private theorem box12133_1_gram45_run : box12133_1_gram44_left.bind (run row12133Orientation.signs 34 0xa2b1a241ba2142a02130321021ba42b8a285b2438240324042a554b8ba85b58050a9b0849081a9419031b498b398b19882a5a2859384918490848043ba814381a081a841) = box12133_1_gram45_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0xa2b1a241ba2142a02130321021ba42b8a285b2438240324042a554b8ba85b58050a9b0849081a9419031b498b398b19882a5a2859384918490848043ba814381a081a841 box12133_1_gram45_run0_eq (box12133_1_gram45_run32_eq)

def box12133_1_gram45 : Tree 12 := .close 34 0xa2b1a241ba2142a02130321021ba42b8a285b2438240324042a554b8ba85b58050a9b0849081a9419031b498b398b19882a5a2859384918490848043ba814381a081a841
private theorem box12133_1_gram45_checked : box12133_1_gram45.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram44_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram45_run (by decide +kernel)

private def box12133_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram44_right.bind (run row12133Orientation.signs 14 0xb052b580b28050a95098b08490849081a941a0419031b49891844081))).map Grid.toRows)
private def box12133_1_gram46_run0 : Option (Grid 12) := box12133_1_gram46_run0Rows.map Grid.ofRows
private theorem box12133_1_gram46_run0_eq : (box12133_1_gram44_right.bind (run row12133Orientation.signs 14 0xb052b580b28050a95098b08490849081a941a0419031b49891844081)) = box12133_1_gram46_run0 := by decide +kernel

private theorem box12133_1_gram46_run : box12133_1_gram44_right.bind (run row12133Orientation.signs 14 0xb052b580b28050a95098b08490849081a941a0419031b49891844081) = box12133_1_gram46_run0 :=
  box12133_1_gram46_run0_eq

def box12133_1_gram46 : Tree 12 := .close 14 0xb052b580b28050a95098b08490849081a941a0419031b49891844081
private theorem box12133_1_gram46_checked : box12133_1_gram46.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram44_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram46_run (by decide +kernel)

def box12133_1_gram44 : Tree 12 := .split 5 0xa0414210b19840818031 4 8 (34420373934180) box12133_1_gram45 box12133_1_gram46
private theorem box12133_1_gram44_checked : box12133_1_gram44.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram40_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram44_run box12133_1_gram44_left_eq box12133_1_gram44_right_eq box12133_1_gram45_checked box12133_1_gram46_checked

def box12133_1_gram40 : Tree 12 := .split 0 0x0 1 8 (88874764824676) box12133_1_gram41 box12133_1_gram44
private theorem box12133_1_gram40_checked : box12133_1_gram40.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram32_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram40_run box12133_1_gram40_left_eq box12133_1_gram40_right_eq box12133_1_gram41_checked box12133_1_gram44_checked

def box12133_1_gram32 : Tree 12 := .split 1 0xb498 1 10 (85872992000666) box12133_1_gram33 box12133_1_gram40
private theorem box12133_1_gram32_checked : box12133_1_gram32.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram31_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram32_run box12133_1_gram32_left_eq box12133_1_gram32_right_eq box12133_1_gram33_checked box12133_1_gram40_checked

private def box12133_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram31_right.bind (run row12133Orientation.signs 9 0xb5405098b0849084904154b8b49891844081))).map Grid.toRows)
private def box12133_1_gram47_run0 : Option (Grid 12) := box12133_1_gram47_run0Rows.map Grid.ofRows
private theorem box12133_1_gram47_run0_eq : (box12133_1_gram31_right.bind (run row12133Orientation.signs 9 0xb5405098b0849084904154b8b49891844081)) = box12133_1_gram47_run0 := by decide +kernel

private theorem box12133_1_gram47_run : box12133_1_gram31_right.bind (run row12133Orientation.signs 9 0xb5405098b0849084904154b8b49891844081) = box12133_1_gram47_run0 :=
  box12133_1_gram47_run0_eq

private def box12133_1_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram47_run0 0 0 1 10 (85872992000666) false).map Grid.toRows)
private def box12133_1_gram47_left : Option (Grid 12) := box12133_1_gram47_leftRows.map Grid.ofRows
private theorem box12133_1_gram47_left_eq : splitChild? row12133Orientation.signs box12133_1_gram47_run0 0 0 1 10 (85872992000666) false = box12133_1_gram47_left := by decide +kernel

private def box12133_1_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram47_run0 0 0 1 10 (85872992000666) true).map Grid.toRows)
private def box12133_1_gram47_right : Option (Grid 12) := box12133_1_gram47_rightRows.map Grid.ofRows
private theorem box12133_1_gram47_right_eq : splitChild? row12133Orientation.signs box12133_1_gram47_run0 0 0 1 10 (85872992000666) true = box12133_1_gram47_right := by decide +kernel

private def box12133_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram47_left.bind (run row12133Orientation.signs 2 0x42a1a041))).map Grid.toRows)
private def box12133_1_gram48_run0 : Option (Grid 12) := box12133_1_gram48_run0Rows.map Grid.ofRows
private theorem box12133_1_gram48_run0_eq : (box12133_1_gram47_left.bind (run row12133Orientation.signs 2 0x42a1a041)) = box12133_1_gram48_run0 := by decide +kernel

private theorem box12133_1_gram48_run : box12133_1_gram47_left.bind (run row12133Orientation.signs 2 0x42a1a041) = box12133_1_gram48_run0 :=
  box12133_1_gram48_run0_eq

private def box12133_1_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram48_run0 0 0 1 8 (88874764824676) false).map Grid.toRows)
private def box12133_1_gram48_left : Option (Grid 12) := box12133_1_gram48_leftRows.map Grid.ofRows
private theorem box12133_1_gram48_left_eq : splitChild? row12133Orientation.signs box12133_1_gram48_run0 0 0 1 8 (88874764824676) false = box12133_1_gram48_left := by decide +kernel

private def box12133_1_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram48_run0 0 0 1 8 (88874764824676) true).map Grid.toRows)
private def box12133_1_gram48_right : Option (Grid 12) := box12133_1_gram48_rightRows.map Grid.ofRows
private theorem box12133_1_gram48_right_eq : splitChild? row12133Orientation.signs box12133_1_gram48_run0 0 0 1 8 (88874764824676) true = box12133_1_gram48_right := by decide +kernel

private def box12133_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram48_left.bind (run row12133Orientation.signs 23 0xb721213072b632b4b38471b3b173b7a1b2a1b73142a0ba404310a2104210b198ba85ba8491844381a0814081a841))).map Grid.toRows)
private def box12133_1_gram49_run0 : Option (Grid 12) := box12133_1_gram49_run0Rows.map Grid.ofRows
private theorem box12133_1_gram49_run0_eq : (box12133_1_gram48_left.bind (run row12133Orientation.signs 23 0xb721213072b632b4b38471b3b173b7a1b2a1b73142a0ba404310a2104210b198ba85ba8491844381a0814081a841)) = box12133_1_gram49_run0 := by decide +kernel

private theorem box12133_1_gram49_run : box12133_1_gram48_left.bind (run row12133Orientation.signs 23 0xb721213072b632b4b38471b3b173b7a1b2a1b73142a0ba404310a2104210b198ba85ba8491844381a0814081a841) = box12133_1_gram49_run0 :=
  box12133_1_gram49_run0_eq

def box12133_1_gram49 : Tree 12 := .close 23 0xb721213072b632b4b38471b3b173b7a1b2a1b73142a0ba404310a2104210b198ba85ba8491844381a0814081a841
private theorem box12133_1_gram49_checked : box12133_1_gram49.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram48_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram49_run (by decide +kernel)

private def box12133_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram48_right.bind (run row12133Orientation.signs 21 0xb062b271b731213072b671b360b3b243b7a1ba4132404210b198ba85ba849184b08443814081a8418031))).map Grid.toRows)
private def box12133_1_gram50_run0 : Option (Grid 12) := box12133_1_gram50_run0Rows.map Grid.ofRows
private theorem box12133_1_gram50_run0_eq : (box12133_1_gram48_right.bind (run row12133Orientation.signs 21 0xb062b271b731213072b671b360b3b243b7a1ba4132404210b198ba85ba849184b08443814081a8418031)) = box12133_1_gram50_run0 := by decide +kernel

private theorem box12133_1_gram50_run : box12133_1_gram48_right.bind (run row12133Orientation.signs 21 0xb062b271b731213072b671b360b3b243b7a1ba4132404210b198ba85ba849184b08443814081a8418031) = box12133_1_gram50_run0 :=
  box12133_1_gram50_run0_eq

def box12133_1_gram50 : Tree 12 := .close 21 0xb062b271b731213072b671b360b3b243b7a1ba4132404210b198ba85ba849184b08443814081a8418031
private theorem box12133_1_gram50_checked : box12133_1_gram50.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram48_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram50_run (by decide +kernel)

def box12133_1_gram48 : Tree 12 := .split 2 0x42a1a041 1 8 (88874764824676) box12133_1_gram49 box12133_1_gram50
private theorem box12133_1_gram48_checked : box12133_1_gram48.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram47_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram48_run box12133_1_gram48_left_eq box12133_1_gram48_right_eq box12133_1_gram49_checked box12133_1_gram50_checked

private def box12133_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram47_right.bind (run row12133Orientation.signs 1 0xa041))).map Grid.toRows)
private def box12133_1_gram51_run0 : Option (Grid 12) := box12133_1_gram51_run0Rows.map Grid.ofRows
private theorem box12133_1_gram51_run0_eq : (box12133_1_gram47_right.bind (run row12133Orientation.signs 1 0xa041)) = box12133_1_gram51_run0 := by decide +kernel

private theorem box12133_1_gram51_run : box12133_1_gram47_right.bind (run row12133Orientation.signs 1 0xa041) = box12133_1_gram51_run0 :=
  box12133_1_gram51_run0_eq

private def box12133_1_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram51_run0 0 0 1 8 (88874764824676) false).map Grid.toRows)
private def box12133_1_gram51_left : Option (Grid 12) := box12133_1_gram51_leftRows.map Grid.ofRows
private theorem box12133_1_gram51_left_eq : splitChild? row12133Orientation.signs box12133_1_gram51_run0 0 0 1 8 (88874764824676) false = box12133_1_gram51_left := by decide +kernel

private def box12133_1_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram51_run0 0 0 1 8 (88874764824676) true).map Grid.toRows)
private def box12133_1_gram51_right : Option (Grid 12) := box12133_1_gram51_rightRows.map Grid.ofRows
private theorem box12133_1_gram51_right_eq : splitChild? row12133Orientation.signs box12133_1_gram51_run0 0 0 1 8 (88874764824676) true = box12133_1_gram51_right := by decide +kernel

private def box12133_1_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram51_left.bind (run row12133Orientation.signs 32 0xa072a2b172b1b7a1ba71b271b7312130ba8532b4b38471b3b173b243b7a142a0ba40a840b54043104210b1985098ba85ba84918490844381a0814081a8418031))).map Grid.toRows)
private def box12133_1_gram52_run0 : Option (Grid 12) := box12133_1_gram52_run0Rows.map Grid.ofRows
private theorem box12133_1_gram52_run0_eq : (box12133_1_gram51_left.bind (run row12133Orientation.signs 32 0xa072a2b172b1b7a1ba71b271b7312130ba8532b4b38471b3b173b243b7a142a0ba40a840b54043104210b1985098ba85ba84918490844381a0814081a8418031)) = box12133_1_gram52_run0 := by decide +kernel

private theorem box12133_1_gram52_run : box12133_1_gram51_left.bind (run row12133Orientation.signs 32 0xa072a2b172b1b7a1ba71b271b7312130ba8532b4b38471b3b173b243b7a142a0ba40a840b54043104210b1985098ba85ba84918490844381a0814081a8418031) = box12133_1_gram52_run0 :=
  box12133_1_gram52_run0_eq

def box12133_1_gram52 : Tree 12 := .close 32 0xa072a2b172b1b7a1ba71b271b7312130ba8532b4b38471b3b173b243b7a142a0ba40a840b54043104210b1985098ba85ba84918490844381a0814081a8418031
private theorem box12133_1_gram52_checked : box12133_1_gram52.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram51_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram52_run (by decide +kernel)

private def box12133_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram51_right.bind (run row12133Orientation.signs 23 0x40b8b062b2a1ba71a2515198ba8551a460b3b73195805480ba40b1985098a085ba849184b08490844081a8418031))).map Grid.toRows)
private def box12133_1_gram53_run0 : Option (Grid 12) := box12133_1_gram53_run0Rows.map Grid.ofRows
private theorem box12133_1_gram53_run0_eq : (box12133_1_gram51_right.bind (run row12133Orientation.signs 23 0x40b8b062b2a1ba71a2515198ba8551a460b3b73195805480ba40b1985098a085ba849184b08490844081a8418031)) = box12133_1_gram53_run0 := by decide +kernel

private theorem box12133_1_gram53_run : box12133_1_gram51_right.bind (run row12133Orientation.signs 23 0x40b8b062b2a1ba71a2515198ba8551a460b3b73195805480ba40b1985098a085ba849184b08490844081a8418031) = box12133_1_gram53_run0 :=
  box12133_1_gram53_run0_eq

def box12133_1_gram53 : Tree 12 := .close 23 0x40b8b062b2a1ba71a2515198ba8551a460b3b73195805480ba40b1985098a085ba849184b08490844081a8418031
private theorem box12133_1_gram53_checked : box12133_1_gram53.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram51_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram53_run (by decide +kernel)

def box12133_1_gram51 : Tree 12 := .split 1 0xa041 1 8 (88874764824676) box12133_1_gram52 box12133_1_gram53
private theorem box12133_1_gram51_checked : box12133_1_gram51.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram47_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram51_run box12133_1_gram51_left_eq box12133_1_gram51_right_eq box12133_1_gram52_checked box12133_1_gram53_checked

def box12133_1_gram47 : Tree 12 := .split 9 0xb5405098b0849084904154b8b49891844081 1 10 (85872992000666) box12133_1_gram48 box12133_1_gram51
private theorem box12133_1_gram47_checked : box12133_1_gram47.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram31_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram47_run box12133_1_gram47_left_eq box12133_1_gram47_right_eq box12133_1_gram48_checked box12133_1_gram51_checked

def box12133_1_gram31 : Tree 12 := .split 1 0x8031 4 8 (54160013638720) box12133_1_gram32 box12133_1_gram47
private theorem box12133_1_gram31_checked : box12133_1_gram31.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram23_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram31_run box12133_1_gram31_left_eq box12133_1_gram31_right_eq box12133_1_gram32_checked box12133_1_gram47_checked

def box12133_1_gram23 : Tree 12 := .split 0 0x0 1 8 (65744366799136) box12133_1_gram24 box12133_1_gram31
theorem box12133_1_gram23_checked : box12133_1_gram23.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram23_run box12133_1_gram23_left_eq box12133_1_gram23_right_eq box12133_1_gram24_checked box12133_1_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

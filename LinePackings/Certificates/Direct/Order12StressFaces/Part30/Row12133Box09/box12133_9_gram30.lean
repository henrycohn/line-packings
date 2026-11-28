module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.Bounds

/-! # Gram checks for row 12133 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram29_left.bind (run row12133Orientation.signs 5 0x96b88671a04161838731))).map Grid.toRows)
private def box12133_9_gram30_run0 : Option (Grid 12) := box12133_9_gram30_run0Rows.map Grid.ofRows
private theorem box12133_9_gram30_run0_eq : (box12133_9_gram29_left.bind (run row12133Orientation.signs 5 0x96b88671a04161838731)) = box12133_9_gram30_run0 := by decide +kernel

private theorem box12133_9_gram30_run : box12133_9_gram29_left.bind (run row12133Orientation.signs 5 0x96b88671a04161838731) = box12133_9_gram30_run0 :=
  box12133_9_gram30_run0_eq

private def box12133_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram30_run0 0 0 4 8 (61625195447456) false).map Grid.toRows)
private def box12133_9_gram30_left : Option (Grid 12) := box12133_9_gram30_leftRows.map Grid.ofRows
private theorem box12133_9_gram30_left_eq : splitChild? row12133Orientation.signs box12133_9_gram30_run0 0 0 4 8 (61625195447456) false = box12133_9_gram30_left := by decide +kernel

private def box12133_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram30_run0 0 0 4 8 (61625195447456) true).map Grid.toRows)
private def box12133_9_gram30_right : Option (Grid 12) := box12133_9_gram30_rightRows.map Grid.ofRows
private theorem box12133_9_gram30_right_eq : splitChild? row12133Orientation.signs box12133_9_gram30_run0 0 0 4 8 (61625195447456) true = box12133_9_gram30_right := by decide +kernel

private def box12133_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram30_left.bind (run row12133Orientation.signs 6 0xb580b0844310b49864a74081))).map Grid.toRows)
private def box12133_9_gram31_run0 : Option (Grid 12) := box12133_9_gram31_run0Rows.map Grid.ofRows
private theorem box12133_9_gram31_run0_eq : (box12133_9_gram30_left.bind (run row12133Orientation.signs 6 0xb580b0844310b49864a74081)) = box12133_9_gram31_run0 := by decide +kernel

private theorem box12133_9_gram31_run : box12133_9_gram30_left.bind (run row12133Orientation.signs 6 0xb580b0844310b49864a74081) = box12133_9_gram31_run0 :=
  box12133_9_gram31_run0_eq

private def box12133_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram31_run0 0 0 1 10 (92379220116636) false).map Grid.toRows)
private def box12133_9_gram31_left : Option (Grid 12) := box12133_9_gram31_leftRows.map Grid.ofRows
private theorem box12133_9_gram31_left_eq : splitChild? row12133Orientation.signs box12133_9_gram31_run0 0 0 1 10 (92379220116636) false = box12133_9_gram31_left := by decide +kernel

private def box12133_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram31_run0 0 0 1 10 (92379220116636) true).map Grid.toRows)
private def box12133_9_gram31_right : Option (Grid 12) := box12133_9_gram31_rightRows.map Grid.ofRows
private theorem box12133_9_gram31_right_eq : splitChild? row12133Orientation.signs box12133_9_gram31_run0 0 0 1 10 (92379220116636) true = box12133_9_gram31_right := by decide +kernel

private def box12133_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram31_left.bind (run row12133Orientation.signs 7 0x21303240421042a0a081a841a041))).map Grid.toRows)
private def box12133_9_gram32_run0 : Option (Grid 12) := box12133_9_gram32_run0Rows.map Grid.ofRows
private theorem box12133_9_gram32_run0_eq : (box12133_9_gram31_left.bind (run row12133Orientation.signs 7 0x21303240421042a0a081a841a041)) = box12133_9_gram32_run0 := by decide +kernel

private theorem box12133_9_gram32_run : box12133_9_gram31_left.bind (run row12133Orientation.signs 7 0x21303240421042a0a081a841a041) = box12133_9_gram32_run0 :=
  box12133_9_gram32_run0_eq

private def box12133_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram32_run0 0 0 1 8 (50063314234064) false).map Grid.toRows)
private def box12133_9_gram32_left : Option (Grid 12) := box12133_9_gram32_leftRows.map Grid.ofRows
private theorem box12133_9_gram32_left_eq : splitChild? row12133Orientation.signs box12133_9_gram32_run0 0 0 1 8 (50063314234064) false = box12133_9_gram32_left := by decide +kernel

private def box12133_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram32_run0 0 0 1 8 (50063314234064) true).map Grid.toRows)
private def box12133_9_gram32_right : Option (Grid 12) := box12133_9_gram32_rightRows.map Grid.ofRows
private theorem box12133_9_gram32_right_eq : splitChild? row12133Orientation.signs box12133_9_gram32_run0 0 0 1 8 (50063314234064) true = box12133_9_gram32_right := by decide +kernel

private def box12133_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram32_left.bind (run row12133Orientation.signs 11 0x40b3b062b2716084b783b18343814081867180418731))).map Grid.toRows)
private def box12133_9_gram33_run0 : Option (Grid 12) := box12133_9_gram33_run0Rows.map Grid.ofRows
private theorem box12133_9_gram33_run0_eq : (box12133_9_gram32_left.bind (run row12133Orientation.signs 11 0x40b3b062b2716084b783b18343814081867180418731)) = box12133_9_gram33_run0 := by decide +kernel

private theorem box12133_9_gram33_run : box12133_9_gram32_left.bind (run row12133Orientation.signs 11 0x40b3b062b2716084b783b18343814081867180418731) = box12133_9_gram33_run0 :=
  box12133_9_gram33_run0_eq

def box12133_9_gram33 : Tree 12 := .close 11 0x40b3b062b2716084b783b18343814081867180418731
private theorem box12133_9_gram33_checked : box12133_9_gram33.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram33_run (by decide +kernel)

private def box12133_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram32_right.bind (run row12133Orientation.signs 32 0xb04242b0b240b42042b8b4984231b2408240213084b9b043b062b4324231b24032402130b4206084b243b0628671423142a021a0324021306420612042106084b243a04142a032402130642043104210b0844381a08140818671a8418731803132404210))).map Grid.toRows)
private def box12133_9_gram34_run0 : Option (Grid 12) := box12133_9_gram34_run0Rows.map Grid.ofRows
private theorem box12133_9_gram34_run0_eq : (box12133_9_gram32_right.bind (run row12133Orientation.signs 32 0xb04242b0b240b42042b8b4984231b2408240213084b9b043b062b4324231b24032402130b4206084b243b0628671423142a021a0324021306420612042106084b243a04142a032402130642043104210b0844381a08140818671a8418731803132404210)) = box12133_9_gram34_run0 := by decide +kernel

private def box12133_9_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram34_run0.bind (run row12133Orientation.signs 18 0xb04242b0b240b42042b8b4984231b2408240213084b9b043b062b4324231b24032402130))).map Grid.toRows)
private def box12133_9_gram34_run32 : Option (Grid 12) := box12133_9_gram34_run32Rows.map Grid.ofRows
private theorem box12133_9_gram34_run32_eq : (box12133_9_gram34_run0.bind (run row12133Orientation.signs 18 0xb04242b0b240b42042b8b4984231b2408240213084b9b043b062b4324231b24032402130)) = box12133_9_gram34_run32 := by decide +kernel

private theorem box12133_9_gram34_run : box12133_9_gram32_right.bind (run row12133Orientation.signs 50 0xb04242b0b240b42042b8b4984231b2408240213084b9b043b062b4324231b24032402130b4206084b243b0628671423142a021a0324021306420612042106084b243a04142a032402130642043104210b0844381a08140818671a8418731803132404210) = box12133_9_gram34_run32 :=
  run_from_eq row12133Orientation.signs 32 18 0xb04242b0b240b42042b8b4984231b2408240213084b9b043b062b4324231b24032402130b4206084b243b0628671423142a021a0324021306420612042106084b243a04142a032402130642043104210b0844381a08140818671a8418731803132404210 box12133_9_gram34_run0_eq (box12133_9_gram34_run32_eq)

def box12133_9_gram34 : Tree 12 := .close 50 0xb04242b0b240b42042b8b4984231b2408240213084b9b043b062b4324231b24032402130b4206084b243b0628671423142a021a0324021306420612042106084b243a04142a032402130642043104210b0844381a08140818671a8418731803132404210
private theorem box12133_9_gram34_checked : box12133_9_gram34.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram34_run (by decide +kernel)

def box12133_9_gram32 : Tree 12 := .split 7 0x21303240421042a0a081a841a041 1 8 (50063314234064) box12133_9_gram33 box12133_9_gram34
private theorem box12133_9_gram32_checked : box12133_9_gram32.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram31_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram32_run box12133_9_gram32_left_eq box12133_9_gram32_right_eq box12133_9_gram33_checked box12133_9_gram34_checked

private def box12133_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram31_right.bind (run row12133Orientation.signs 2 0x42a0a041))).map Grid.toRows)
private def box12133_9_gram35_run0 : Option (Grid 12) := box12133_9_gram35_run0Rows.map Grid.ofRows
private theorem box12133_9_gram35_run0_eq : (box12133_9_gram31_right.bind (run row12133Orientation.signs 2 0x42a0a041)) = box12133_9_gram35_run0 := by decide +kernel

private theorem box12133_9_gram35_run : box12133_9_gram31_right.bind (run row12133Orientation.signs 2 0x42a0a041) = box12133_9_gram35_run0 :=
  box12133_9_gram35_run0_eq

private def box12133_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram35_run0 0 0 1 8 (50063314234064) false).map Grid.toRows)
private def box12133_9_gram35_left : Option (Grid 12) := box12133_9_gram35_leftRows.map Grid.ofRows
private theorem box12133_9_gram35_left_eq : splitChild? row12133Orientation.signs box12133_9_gram35_run0 0 0 1 8 (50063314234064) false = box12133_9_gram35_left := by decide +kernel

private def box12133_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram35_run0 0 0 1 8 (50063314234064) true).map Grid.toRows)
private def box12133_9_gram35_right : Option (Grid 12) := box12133_9_gram35_rightRows.map Grid.ofRows
private theorem box12133_9_gram35_right_eq : splitChild? row12133Orientation.signs box12133_9_gram35_run0 0 0 1 8 (50063314234064) true = box12133_9_gram35_right := by decide +kernel

private def box12133_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram35_left.bind (run row12133Orientation.signs 27 0xb062b240b0846084b243b062b2a1ba8140818431423142a021a032404310a2104210ba856084b1834381a08140818671a84180418731))).map Grid.toRows)
private def box12133_9_gram36_run0 : Option (Grid 12) := box12133_9_gram36_run0Rows.map Grid.ofRows
private theorem box12133_9_gram36_run0_eq : (box12133_9_gram35_left.bind (run row12133Orientation.signs 27 0xb062b240b0846084b243b062b2a1ba8140818431423142a021a032404310a2104210ba856084b1834381a08140818671a84180418731)) = box12133_9_gram36_run0 := by decide +kernel

private theorem box12133_9_gram36_run : box12133_9_gram35_left.bind (run row12133Orientation.signs 27 0xb062b240b0846084b243b062b2a1ba8140818431423142a021a032404310a2104210ba856084b1834381a08140818671a84180418731) = box12133_9_gram36_run0 :=
  box12133_9_gram36_run0_eq

def box12133_9_gram36 : Tree 12 := .close 27 0xb062b240b0846084b243b062b2a1ba8140818431423142a021a032404310a2104210ba856084b1834381a08140818671a84180418731
private theorem box12133_9_gram36_checked : box12133_9_gram36.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram36_run (by decide +kernel)

private def box12133_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram35_right.bind (run row12133Orientation.signs 32 0xb062b2404210b0846084b0628671b480b240213064206120b0846084b0628671b480b2403240642061204210b0846084b0628671b480b2402130642061206084b0628671b24032406420612042106084b0628671213064203240612042106084b2a18671ba402130642061204210a285608482403240213064204210ba8542a021a0a84032402130ba818671a04142a0b580324043104210b1989184b084a0814081a84187318031))).map Grid.toRows)
private def box12133_9_gram37_run0 : Option (Grid 12) := box12133_9_gram37_run0Rows.map Grid.ofRows
private theorem box12133_9_gram37_run0_eq : (box12133_9_gram35_right.bind (run row12133Orientation.signs 32 0xb062b2404210b0846084b0628671b480b240213064206120b0846084b0628671b480b2403240642061204210b0846084b0628671b480b2402130642061206084b0628671b24032406420612042106084b0628671213064203240612042106084b2a18671ba402130642061204210a285608482403240213064204210ba8542a021a0a84032402130ba818671a04142a0b580324043104210b1989184b084a0814081a84187318031)) = box12133_9_gram37_run0 := by decide +kernel

private def box12133_9_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram37_run0.bind (run row12133Orientation.signs 32 0xb062b2404210b0846084b0628671b480b240213064206120b0846084b0628671b480b2403240642061204210b0846084b0628671b480b2402130642061206084b0628671b24032406420612042106084b0628671213064203240612042106084b2a18671ba402130))).map Grid.toRows)
private def box12133_9_gram37_run32 : Option (Grid 12) := box12133_9_gram37_run32Rows.map Grid.ofRows
private theorem box12133_9_gram37_run32_eq : (box12133_9_gram37_run0.bind (run row12133Orientation.signs 32 0xb062b2404210b0846084b0628671b480b240213064206120b0846084b0628671b480b2403240642061204210b0846084b0628671b480b2402130642061206084b0628671b24032406420612042106084b0628671213064203240612042106084b2a18671ba402130)) = box12133_9_gram37_run32 := by decide +kernel

private def box12133_9_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram37_run32.bind (run row12133Orientation.signs 20 0xb062b2404210b0846084b0628671b480b240213064206120b0846084b0628671b480b24032406420))).map Grid.toRows)
private def box12133_9_gram37_run64 : Option (Grid 12) := box12133_9_gram37_run64Rows.map Grid.ofRows
private theorem box12133_9_gram37_run64_eq : (box12133_9_gram37_run32.bind (run row12133Orientation.signs 20 0xb062b2404210b0846084b0628671b480b240213064206120b0846084b0628671b480b24032406420)) = box12133_9_gram37_run64 := by decide +kernel

private theorem box12133_9_gram37_run : box12133_9_gram35_right.bind (run row12133Orientation.signs 84 0xb062b2404210b0846084b0628671b480b240213064206120b0846084b0628671b480b2403240642061204210b0846084b0628671b480b2402130642061206084b0628671b24032406420612042106084b0628671213064203240612042106084b2a18671ba402130642061204210a285608482403240213064204210ba8542a021a0a84032402130ba818671a04142a0b580324043104210b1989184b084a0814081a84187318031) = box12133_9_gram37_run64 :=
  run_from_eq row12133Orientation.signs 32 52 0xb062b2404210b0846084b0628671b480b240213064206120b0846084b0628671b480b2403240642061204210b0846084b0628671b480b2402130642061206084b0628671b24032406420612042106084b0628671213064203240612042106084b2a18671ba402130642061204210a285608482403240213064204210ba8542a021a0a84032402130ba818671a04142a0b580324043104210b1989184b084a0814081a84187318031 box12133_9_gram37_run0_eq (run_from_eq row12133Orientation.signs 32 20 0xb062b2404210b0846084b0628671b480b240213064206120b0846084b0628671b480b2403240642061204210b0846084b0628671b480b2402130642061206084b0628671b24032406420612042106084b0628671213064203240612042106084b2a18671ba402130 box12133_9_gram37_run32_eq (box12133_9_gram37_run64_eq))

private def box12133_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram37_run64 0 0 4 8 (42471301154685) false).map Grid.toRows)
private def box12133_9_gram37_left : Option (Grid 12) := box12133_9_gram37_leftRows.map Grid.ofRows
private theorem box12133_9_gram37_left_eq : splitChild? row12133Orientation.signs box12133_9_gram37_run64 0 0 4 8 (42471301154685) false = box12133_9_gram37_left := by decide +kernel

private def box12133_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram37_run64 0 0 4 8 (42471301154685) true).map Grid.toRows)
private def box12133_9_gram37_right : Option (Grid 12) := box12133_9_gram37_rightRows.map Grid.ofRows
private theorem box12133_9_gram37_right_eq : splitChild? row12133Orientation.signs box12133_9_gram37_run64 0 0 4 8 (42471301154685) true = box12133_9_gram37_right := by decide +kernel

private def box12133_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram37_left.bind (run row12133Orientation.signs 16 0xa24142b021402130321021a992b842b8b49882a5a285a9849184b084a8418240))).map Grid.toRows)
private def box12133_9_gram38_run0 : Option (Grid 12) := box12133_9_gram38_run0Rows.map Grid.ofRows
private theorem box12133_9_gram38_run0_eq : (box12133_9_gram37_left.bind (run row12133Orientation.signs 16 0xa24142b021402130321021a992b842b8b49882a5a285a9849184b084a8418240)) = box12133_9_gram38_run0 := by decide +kernel

private theorem box12133_9_gram38_run : box12133_9_gram37_left.bind (run row12133Orientation.signs 16 0xa24142b021402130321021a992b842b8b49882a5a285a9849184b084a8418240) = box12133_9_gram38_run0 :=
  box12133_9_gram38_run0_eq

def box12133_9_gram38 : Tree 12 := .close 16 0xa24142b021402130321021a992b842b8b49882a5a285a9849184b084a8418240
private theorem box12133_9_gram38_checked : box12133_9_gram38.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram37_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram38_run (by decide +kernel)

private def box12133_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram37_right.bind (run row12133Orientation.signs 2 0xb894b480))).map Grid.toRows)
private def box12133_9_gram39_run0 : Option (Grid 12) := box12133_9_gram39_run0Rows.map Grid.ofRows
private theorem box12133_9_gram39_run0_eq : (box12133_9_gram37_right.bind (run row12133Orientation.signs 2 0xb894b480)) = box12133_9_gram39_run0 := by decide +kernel

private theorem box12133_9_gram39_run : box12133_9_gram37_right.bind (run row12133Orientation.signs 2 0xb894b480) = box12133_9_gram39_run0 :=
  box12133_9_gram39_run0_eq

def box12133_9_gram39 : Tree 12 := .close 2 0xb894b480
private theorem box12133_9_gram39_checked : box12133_9_gram39.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram39_run (by decide +kernel)

def box12133_9_gram37 : Tree 12 := .split 84 0xb062b2404210b0846084b0628671b480b240213064206120b0846084b0628671b480b2403240642061204210b0846084b0628671b480b2402130642061206084b0628671b24032406420612042106084b0628671213064203240612042106084b2a18671ba402130642061204210a285608482403240213064204210ba8542a021a0a84032402130ba818671a04142a0b580324043104210b1989184b084a0814081a84187318031 4 8 (42471301154685) box12133_9_gram38 box12133_9_gram39
private theorem box12133_9_gram37_checked : box12133_9_gram37.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram35_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram37_run box12133_9_gram37_left_eq box12133_9_gram37_right_eq box12133_9_gram38_checked box12133_9_gram39_checked

def box12133_9_gram35 : Tree 12 := .split 2 0x42a0a041 1 8 (50063314234064) box12133_9_gram36 box12133_9_gram37
private theorem box12133_9_gram35_checked : box12133_9_gram35.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram31_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram35_run box12133_9_gram35_left_eq box12133_9_gram35_right_eq box12133_9_gram36_checked box12133_9_gram37_checked

def box12133_9_gram31 : Tree 12 := .split 6 0xb580b0844310b49864a74081 1 10 (92379220116636) box12133_9_gram32 box12133_9_gram35
private theorem box12133_9_gram31_checked : box12133_9_gram31.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram30_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram31_run box12133_9_gram31_left_eq box12133_9_gram31_right_eq box12133_9_gram32_checked box12133_9_gram35_checked

private def box12133_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram30_right.bind (run row12133Orientation.signs 30 0xb062b240b076b08460848671b2718041703164b771b361b3b24374b1b731403142a04310421064b9b498b198918474834381a08170814081a8418041))).map Grid.toRows)
private def box12133_9_gram40_run0 : Option (Grid 12) := box12133_9_gram40_run0Rows.map Grid.ofRows
private theorem box12133_9_gram40_run0_eq : (box12133_9_gram30_right.bind (run row12133Orientation.signs 30 0xb062b240b076b08460848671b2718041703164b771b361b3b24374b1b731403142a04310421064b9b498b198918474834381a08170814081a8418041)) = box12133_9_gram40_run0 := by decide +kernel

private theorem box12133_9_gram40_run : box12133_9_gram30_right.bind (run row12133Orientation.signs 30 0xb062b240b076b08460848671b2718041703164b771b361b3b24374b1b731403142a04310421064b9b498b198918474834381a08170814081a8418041) = box12133_9_gram40_run0 :=
  box12133_9_gram40_run0_eq

def box12133_9_gram40 : Tree 12 := .close 30 0xb062b240b076b08460848671b2718041703164b771b361b3b24374b1b731403142a04310421064b9b498b198918474834381a08170814081a8418041
private theorem box12133_9_gram40_checked : box12133_9_gram40.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram40_run (by decide +kernel)

def box12133_9_gram30 : Tree 12 := .split 5 0x96b88671a04161838731 4 8 (61625195447456) box12133_9_gram31 box12133_9_gram40
theorem box12133_9_gram30_checked : box12133_9_gram30.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram29_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram30_run box12133_9_gram30_left_eq box12133_9_gram30_right_eq box12133_9_gram31_checked box12133_9_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

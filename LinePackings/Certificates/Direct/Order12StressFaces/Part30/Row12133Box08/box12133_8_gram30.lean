module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box08.Bounds

/-! # Gram checks for row 12133 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram29_left.bind (run row12133Orientation.signs 6 0x96b88671a041431061838731))).map Grid.toRows)
private def box12133_8_gram30_run0 : Option (Grid 12) := box12133_8_gram30_run0Rows.map Grid.ofRows
private theorem box12133_8_gram30_run0_eq : (box12133_8_gram29_left.bind (run row12133Orientation.signs 6 0x96b88671a041431061838731)) = box12133_8_gram30_run0 := by decide +kernel

private theorem box12133_8_gram30_run : box12133_8_gram29_left.bind (run row12133Orientation.signs 6 0x96b88671a041431061838731) = box12133_8_gram30_run0 :=
  box12133_8_gram30_run0_eq

private def box12133_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram30_run0 0 0 4 8 (60686629454510) false).map Grid.toRows)
private def box12133_8_gram30_left : Option (Grid 12) := box12133_8_gram30_leftRows.map Grid.ofRows
private theorem box12133_8_gram30_left_eq : splitChild? row12133Orientation.signs box12133_8_gram30_run0 0 0 4 8 (60686629454510) false = box12133_8_gram30_left := by decide +kernel

private def box12133_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram30_run0 0 0 4 8 (60686629454510) true).map Grid.toRows)
private def box12133_8_gram30_right : Option (Grid 12) := box12133_8_gram30_rightRows.map Grid.ofRows
private theorem box12133_8_gram30_right_eq : splitChild? row12133Orientation.signs box12133_8_gram30_run0 0 0 4 8 (60686629454510) true = box12133_8_gram30_right := by decide +kernel

private def box12133_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram30_left.bind (run row12133Orientation.signs 6 0xb580b0844310b49864a74081))).map Grid.toRows)
private def box12133_8_gram31_run0 : Option (Grid 12) := box12133_8_gram31_run0Rows.map Grid.ofRows
private theorem box12133_8_gram31_run0_eq : (box12133_8_gram30_left.bind (run row12133Orientation.signs 6 0xb580b0844310b49864a74081)) = box12133_8_gram31_run0 := by decide +kernel

private theorem box12133_8_gram31_run : box12133_8_gram30_left.bind (run row12133Orientation.signs 6 0xb580b0844310b49864a74081) = box12133_8_gram31_run0 :=
  box12133_8_gram31_run0_eq

private def box12133_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram31_run0 0 0 1 10 (91561698861648) false).map Grid.toRows)
private def box12133_8_gram31_left : Option (Grid 12) := box12133_8_gram31_leftRows.map Grid.ofRows
private theorem box12133_8_gram31_left_eq : splitChild? row12133Orientation.signs box12133_8_gram31_run0 0 0 1 10 (91561698861648) false = box12133_8_gram31_left := by decide +kernel

private def box12133_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram31_run0 0 0 1 10 (91561698861648) true).map Grid.toRows)
private def box12133_8_gram31_right : Option (Grid 12) := box12133_8_gram31_rightRows.map Grid.ofRows
private theorem box12133_8_gram31_right_eq : splitChild? row12133Orientation.signs box12133_8_gram31_run0 0 0 1 10 (91561698861648) true = box12133_8_gram31_right := by decide +kernel

private def box12133_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram31_left.bind (run row12133Orientation.signs 13 0x21303240421021303240421021303240421042a0a081a841a041))).map Grid.toRows)
private def box12133_8_gram32_run0 : Option (Grid 12) := box12133_8_gram32_run0Rows.map Grid.ofRows
private theorem box12133_8_gram32_run0_eq : (box12133_8_gram31_left.bind (run row12133Orientation.signs 13 0x21303240421021303240421021303240421042a0a081a841a041)) = box12133_8_gram32_run0 := by decide +kernel

private theorem box12133_8_gram32_run : box12133_8_gram31_left.bind (run row12133Orientation.signs 13 0x21303240421021303240421021303240421042a0a081a841a041) = box12133_8_gram32_run0 :=
  box12133_8_gram32_run0_eq

private def box12133_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram32_run0 0 0 1 8 (49124060435795) false).map Grid.toRows)
private def box12133_8_gram32_left : Option (Grid 12) := box12133_8_gram32_leftRows.map Grid.ofRows
private theorem box12133_8_gram32_left_eq : splitChild? row12133Orientation.signs box12133_8_gram32_run0 0 0 1 8 (49124060435795) false = box12133_8_gram32_left := by decide +kernel

private def box12133_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram32_run0 0 0 1 8 (49124060435795) true).map Grid.toRows)
private def box12133_8_gram32_right : Option (Grid 12) := box12133_8_gram32_rightRows.map Grid.ofRows
private theorem box12133_8_gram32_right_eq : splitChild? row12133Orientation.signs box12133_8_gram32_run0 0 0 1 8 (49124060435795) true = box12133_8_gram32_right := by decide +kernel

private def box12133_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram32_left.bind (run row12133Orientation.signs 11 0x40b3b062b2716084b783b18343814081867180418731))).map Grid.toRows)
private def box12133_8_gram33_run0 : Option (Grid 12) := box12133_8_gram33_run0Rows.map Grid.ofRows
private theorem box12133_8_gram33_run0_eq : (box12133_8_gram32_left.bind (run row12133Orientation.signs 11 0x40b3b062b2716084b783b18343814081867180418731)) = box12133_8_gram33_run0 := by decide +kernel

private theorem box12133_8_gram33_run : box12133_8_gram32_left.bind (run row12133Orientation.signs 11 0x40b3b062b2716084b783b18343814081867180418731) = box12133_8_gram33_run0 :=
  box12133_8_gram33_run0_eq

def box12133_8_gram33 : Tree 12 := .close 11 0x40b3b062b2716084b783b18343814081867180418731
private theorem box12133_8_gram33_checked : box12133_8_gram33.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram33_run (by decide +kernel)

private def box12133_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram32_right.bind (run row12133Orientation.signs 32 0xb32121b0b180b2403240b1402140b420432042b8b498b19882a59184b084b062a871a8414231b24082402130421084b9b0846084b062b43286714231b24032402130b4206420612042106084b243b06242a03240213064206084b243a04142a03240642043104210b08460844381a08140818671a8418731803164206120))).map Grid.toRows)
private def box12133_8_gram34_run0 : Option (Grid 12) := box12133_8_gram34_run0Rows.map Grid.ofRows
private theorem box12133_8_gram34_run0_eq : (box12133_8_gram32_right.bind (run row12133Orientation.signs 32 0xb32121b0b180b2403240b1402140b420432042b8b498b19882a59184b084b062a871a8414231b24082402130421084b9b0846084b062b43286714231b24032402130b4206420612042106084b243b06242a03240213064206084b243a04142a03240642043104210b08460844381a08140818671a8418731803164206120)) = box12133_8_gram34_run0 := by decide +kernel

private def box12133_8_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram34_run0.bind (run row12133Orientation.signs 31 0xb32121b0b180b2403240b1402140b420432042b8b498b19882a59184b084b062a871a8414231b24082402130421084b9b0846084b062b43286714231b240))).map Grid.toRows)
private def box12133_8_gram34_run32 : Option (Grid 12) := box12133_8_gram34_run32Rows.map Grid.ofRows
private theorem box12133_8_gram34_run32_eq : (box12133_8_gram34_run0.bind (run row12133Orientation.signs 31 0xb32121b0b180b2403240b1402140b420432042b8b498b19882a59184b084b062a871a8414231b24082402130421084b9b0846084b062b43286714231b240)) = box12133_8_gram34_run32 := by decide +kernel

private theorem box12133_8_gram34_run : box12133_8_gram32_right.bind (run row12133Orientation.signs 63 0xb32121b0b180b2403240b1402140b420432042b8b498b19882a59184b084b062a871a8414231b24082402130421084b9b0846084b062b43286714231b24032402130b4206420612042106084b243b06242a03240213064206084b243a04142a03240642043104210b08460844381a08140818671a8418731803164206120) = box12133_8_gram34_run32 :=
  run_from_eq row12133Orientation.signs 32 31 0xb32121b0b180b2403240b1402140b420432042b8b498b19882a59184b084b062a871a8414231b24082402130421084b9b0846084b062b43286714231b24032402130b4206420612042106084b243b06242a03240213064206084b243a04142a03240642043104210b08460844381a08140818671a8418731803164206120 box12133_8_gram34_run0_eq (box12133_8_gram34_run32_eq)

def box12133_8_gram34 : Tree 12 := .close 63 0xb32121b0b180b2403240b1402140b420432042b8b498b19882a59184b084b062a871a8414231b24082402130421084b9b0846084b062b43286714231b24032402130b4206420612042106084b243b06242a03240213064206084b243a04142a03240642043104210b08460844381a08140818671a8418731803164206120
private theorem box12133_8_gram34_checked : box12133_8_gram34.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram34_run (by decide +kernel)

def box12133_8_gram32 : Tree 12 := .split 13 0x21303240421021303240421021303240421042a0a081a841a041 1 8 (49124060435795) box12133_8_gram33 box12133_8_gram34
private theorem box12133_8_gram32_checked : box12133_8_gram32.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram31_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram32_run box12133_8_gram32_left_eq box12133_8_gram32_right_eq box12133_8_gram33_checked box12133_8_gram34_checked

private def box12133_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram31_right.bind (run row12133Orientation.signs 2 0x42a0a041))).map Grid.toRows)
private def box12133_8_gram35_run0 : Option (Grid 12) := box12133_8_gram35_run0Rows.map Grid.ofRows
private theorem box12133_8_gram35_run0_eq : (box12133_8_gram31_right.bind (run row12133Orientation.signs 2 0x42a0a041)) = box12133_8_gram35_run0 := by decide +kernel

private theorem box12133_8_gram35_run : box12133_8_gram31_right.bind (run row12133Orientation.signs 2 0x42a0a041) = box12133_8_gram35_run0 :=
  box12133_8_gram35_run0_eq

private def box12133_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram35_run0 0 0 1 8 (49124060435795) false).map Grid.toRows)
private def box12133_8_gram35_left : Option (Grid 12) := box12133_8_gram35_leftRows.map Grid.ofRows
private theorem box12133_8_gram35_left_eq : splitChild? row12133Orientation.signs box12133_8_gram35_run0 0 0 1 8 (49124060435795) false = box12133_8_gram35_left := by decide +kernel

private def box12133_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram35_run0 0 0 1 8 (49124060435795) true).map Grid.toRows)
private def box12133_8_gram35_right : Option (Grid 12) := box12133_8_gram35_rightRows.map Grid.ofRows
private theorem box12133_8_gram35_right_eq : splitChild? row12133Orientation.signs box12133_8_gram35_run0 0 0 1 8 (49124060435795) true = box12133_8_gram35_right := by decide +kernel

private def box12133_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram35_left.bind (run row12133Orientation.signs 28 0xb062b2406084b243b062b2a1ba818431423142a021a0a840324064204310a2104210ba85b0846084b1834381a08140818671a84180418731))).map Grid.toRows)
private def box12133_8_gram36_run0 : Option (Grid 12) := box12133_8_gram36_run0Rows.map Grid.ofRows
private theorem box12133_8_gram36_run0_eq : (box12133_8_gram35_left.bind (run row12133Orientation.signs 28 0xb062b2406084b243b062b2a1ba818431423142a021a0a840324064204310a2104210ba85b0846084b1834381a08140818671a84180418731)) = box12133_8_gram36_run0 := by decide +kernel

private theorem box12133_8_gram36_run : box12133_8_gram35_left.bind (run row12133Orientation.signs 28 0xb062b2406084b243b062b2a1ba818431423142a021a0a840324064204310a2104210ba85b0846084b1834381a08140818671a84180418731) = box12133_8_gram36_run0 :=
  box12133_8_gram36_run0_eq

def box12133_8_gram36 : Tree 12 := .close 28 0xb062b2406084b243b062b2a1ba818431423142a021a0a840324064204310a2104210ba85b0846084b1834381a08140818671a84180418731
private theorem box12133_8_gram36_checked : box12133_8_gram36.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram35_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram36_run (by decide +kernel)

private def box12133_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram35_right.bind (run row12133Orientation.signs 32 0xb120b210b1989184b08421b3b1a2b062b432b2a1ba40b34021304210321021ba84b9a285ba94b1846084b062b2a1b480ba40b062b2a18671ba4082402130642061204210a285b184b0846084b0628671b480b2408240324021306420612042106084b0628671b24032402130642061204210608432402130642042106084b062b2a18671ba4032402130642061204210a2856084b062b2a18671ba40824032402130642061204210ba85a2856084867142a021a0a840824032402130ba81a04142a0b58032406420612043104210b1989184b084a0814081a84187318031))).map Grid.toRows)
private def box12133_8_gram37_run0 : Option (Grid 12) := box12133_8_gram37_run0Rows.map Grid.ofRows
private theorem box12133_8_gram37_run0_eq : (box12133_8_gram35_right.bind (run row12133Orientation.signs 32 0xb120b210b1989184b08421b3b1a2b062b432b2a1ba40b34021304210321021ba84b9a285ba94b1846084b062b2a1b480ba40b062b2a18671ba4082402130642061204210a285b184b0846084b0628671b480b2408240324021306420612042106084b0628671b24032402130642061204210608432402130642042106084b062b2a18671ba4032402130642061204210a2856084b062b2a18671ba40824032402130642061204210ba85a2856084867142a021a0a840824032402130ba81a04142a0b58032406420612043104210b1989184b084a0814081a84187318031)) = box12133_8_gram37_run0 := by decide +kernel

private def box12133_8_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram37_run0.bind (run row12133Orientation.signs 32 0xb120b210b1989184b08421b3b1a2b062b432b2a1ba40b34021304210321021ba84b9a285ba94b1846084b062b2a1b480ba40b062b2a18671ba4082402130642061204210a285b184b0846084b0628671b480b2408240324021306420612042106084b0628671b24032402130642061204210608432402130642042106084b062b2a18671ba4032402130642061204210a2856084b062b2a18671ba408240))).map Grid.toRows)
private def box12133_8_gram37_run32 : Option (Grid 12) := box12133_8_gram37_run32Rows.map Grid.ofRows
private theorem box12133_8_gram37_run32_eq : (box12133_8_gram37_run0.bind (run row12133Orientation.signs 32 0xb120b210b1989184b08421b3b1a2b062b432b2a1ba40b34021304210321021ba84b9a285ba94b1846084b062b2a1b480ba40b062b2a18671ba4082402130642061204210a285b184b0846084b0628671b480b2408240324021306420612042106084b0628671b24032402130642061204210608432402130642042106084b062b2a18671ba4032402130642061204210a2856084b062b2a18671ba408240)) = box12133_8_gram37_run32 := by decide +kernel

private def box12133_8_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram37_run32.bind (run row12133Orientation.signs 32 0xb120b210b1989184b08421b3b1a2b062b432b2a1ba40b34021304210321021ba84b9a285ba94b1846084b062b2a1b480ba40b062b2a18671ba4082402130642061204210a285b184b0846084b0628671b480b24082403240213064206120))).map Grid.toRows)
private def box12133_8_gram37_run64 : Option (Grid 12) := box12133_8_gram37_run64Rows.map Grid.ofRows
private theorem box12133_8_gram37_run64_eq : (box12133_8_gram37_run32.bind (run row12133Orientation.signs 32 0xb120b210b1989184b08421b3b1a2b062b432b2a1ba40b34021304210321021ba84b9a285ba94b1846084b062b2a1b480ba40b062b2a18671ba4082402130642061204210a285b184b0846084b0628671b480b24082403240213064206120)) = box12133_8_gram37_run64 := by decide +kernel

private def box12133_8_gram37_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram37_run64.bind (run row12133Orientation.signs 15 0xb120b210b1989184b08421b3b1a2b062b432b2a1ba40b340213042103210))).map Grid.toRows)
private def box12133_8_gram37_run96 : Option (Grid 12) := box12133_8_gram37_run96Rows.map Grid.ofRows
private theorem box12133_8_gram37_run96_eq : (box12133_8_gram37_run64.bind (run row12133Orientation.signs 15 0xb120b210b1989184b08421b3b1a2b062b432b2a1ba40b340213042103210)) = box12133_8_gram37_run96 := by decide +kernel

private theorem box12133_8_gram37_run : box12133_8_gram35_right.bind (run row12133Orientation.signs 111 0xb120b210b1989184b08421b3b1a2b062b432b2a1ba40b34021304210321021ba84b9a285ba94b1846084b062b2a1b480ba40b062b2a18671ba4082402130642061204210a285b184b0846084b0628671b480b2408240324021306420612042106084b0628671b24032402130642061204210608432402130642042106084b062b2a18671ba4032402130642061204210a2856084b062b2a18671ba40824032402130642061204210ba85a2856084867142a021a0a840824032402130ba81a04142a0b58032406420612043104210b1989184b084a0814081a84187318031) = box12133_8_gram37_run96 :=
  run_from_eq row12133Orientation.signs 32 79 0xb120b210b1989184b08421b3b1a2b062b432b2a1ba40b34021304210321021ba84b9a285ba94b1846084b062b2a1b480ba40b062b2a18671ba4082402130642061204210a285b184b0846084b0628671b480b2408240324021306420612042106084b0628671b24032402130642061204210608432402130642042106084b062b2a18671ba4032402130642061204210a2856084b062b2a18671ba40824032402130642061204210ba85a2856084867142a021a0a840824032402130ba81a04142a0b58032406420612043104210b1989184b084a0814081a84187318031 box12133_8_gram37_run0_eq (run_from_eq row12133Orientation.signs 32 47 0xb120b210b1989184b08421b3b1a2b062b432b2a1ba40b34021304210321021ba84b9a285ba94b1846084b062b2a1b480ba40b062b2a18671ba4082402130642061204210a285b184b0846084b0628671b480b2408240324021306420612042106084b0628671b24032402130642061204210608432402130642042106084b062b2a18671ba4032402130642061204210a2856084b062b2a18671ba408240 box12133_8_gram37_run32_eq (run_from_eq row12133Orientation.signs 32 15 0xb120b210b1989184b08421b3b1a2b062b432b2a1ba40b34021304210321021ba84b9a285ba94b1846084b062b2a1b480ba40b062b2a18671ba4082402130642061204210a285b184b0846084b0628671b480b24082403240213064206120 box12133_8_gram37_run64_eq (box12133_8_gram37_run96_eq)))

def box12133_8_gram37 : Tree 12 := .close 111 0xb120b210b1989184b08421b3b1a2b062b432b2a1ba40b34021304210321021ba84b9a285ba94b1846084b062b2a1b480ba40b062b2a18671ba4082402130642061204210a285b184b0846084b0628671b480b2408240324021306420612042106084b0628671b24032402130642061204210608432402130642042106084b062b2a18671ba4032402130642061204210a2856084b062b2a18671ba40824032402130642061204210ba85a2856084867142a021a0a840824032402130ba81a04142a0b58032406420612043104210b1989184b084a0814081a84187318031
private theorem box12133_8_gram37_checked : box12133_8_gram37.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram37_run (by decide +kernel)

def box12133_8_gram35 : Tree 12 := .split 2 0x42a0a041 1 8 (49124060435795) box12133_8_gram36 box12133_8_gram37
private theorem box12133_8_gram35_checked : box12133_8_gram35.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram31_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram35_run box12133_8_gram35_left_eq box12133_8_gram35_right_eq box12133_8_gram36_checked box12133_8_gram37_checked

def box12133_8_gram31 : Tree 12 := .split 6 0xb580b0844310b49864a74081 1 10 (91561698861648) box12133_8_gram32 box12133_8_gram35
private theorem box12133_8_gram31_checked : box12133_8_gram31.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram30_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram31_run box12133_8_gram31_left_eq box12133_8_gram31_right_eq box12133_8_gram32_checked box12133_8_gram35_checked

private def box12133_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram30_right.bind (run row12133Orientation.signs 32 0xb062b240b076b0846084b2438671804187317031403132404310421064b771b361b374b1b731403142a0431064b9b498b198918474834381a08170814081a8418041))).map Grid.toRows)
private def box12133_8_gram38_run0 : Option (Grid 12) := box12133_8_gram38_run0Rows.map Grid.ofRows
private theorem box12133_8_gram38_run0_eq : (box12133_8_gram30_right.bind (run row12133Orientation.signs 32 0xb062b240b076b0846084b2438671804187317031403132404310421064b771b361b374b1b731403142a0431064b9b498b198918474834381a08170814081a8418041)) = box12133_8_gram38_run0 := by decide +kernel

private def box12133_8_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram38_run0.bind (run row12133Orientation.signs 1 0xb062))).map Grid.toRows)
private def box12133_8_gram38_run32 : Option (Grid 12) := box12133_8_gram38_run32Rows.map Grid.ofRows
private theorem box12133_8_gram38_run32_eq : (box12133_8_gram38_run0.bind (run row12133Orientation.signs 1 0xb062)) = box12133_8_gram38_run32 := by decide +kernel

private theorem box12133_8_gram38_run : box12133_8_gram30_right.bind (run row12133Orientation.signs 33 0xb062b240b076b0846084b2438671804187317031403132404310421064b771b361b374b1b731403142a0431064b9b498b198918474834381a08170814081a8418041) = box12133_8_gram38_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0xb062b240b076b0846084b2438671804187317031403132404310421064b771b361b374b1b731403142a0431064b9b498b198918474834381a08170814081a8418041 box12133_8_gram38_run0_eq (box12133_8_gram38_run32_eq)

def box12133_8_gram38 : Tree 12 := .close 33 0xb062b240b076b0846084b2438671804187317031403132404310421064b771b361b374b1b731403142a0431064b9b498b198918474834381a08170814081a8418041
private theorem box12133_8_gram38_checked : box12133_8_gram38.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram38_run (by decide +kernel)

def box12133_8_gram30 : Tree 12 := .split 6 0x96b88671a041431061838731 4 8 (60686629454510) box12133_8_gram31 box12133_8_gram38
theorem box12133_8_gram30_checked : box12133_8_gram30.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram29_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram30_run box12133_8_gram30_left_eq box12133_8_gram30_right_eq box12133_8_gram31_checked box12133_8_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

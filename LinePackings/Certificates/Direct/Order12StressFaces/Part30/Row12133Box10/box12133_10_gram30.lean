module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10.Bounds

/-! # Gram checks for row 12133 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram29_left.bind (run row12133Orientation.signs 5 0xa04196b8867161838731))).map Grid.toRows)
private def box12133_10_gram30_run0 : Option (Grid 12) := box12133_10_gram30_run0Rows.map Grid.ofRows
private theorem box12133_10_gram30_run0_eq : (box12133_10_gram29_left.bind (run row12133Orientation.signs 5 0xa04196b8867161838731)) = box12133_10_gram30_run0 := by decide +kernel

private theorem box12133_10_gram30_run : box12133_10_gram29_left.bind (run row12133Orientation.signs 5 0xa04196b8867161838731) = box12133_10_gram30_run0 :=
  box12133_10_gram30_run0_eq

private def box12133_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram30_run0 0 0 4 8 (62565308884137) false).map Grid.toRows)
private def box12133_10_gram30_left : Option (Grid 12) := box12133_10_gram30_leftRows.map Grid.ofRows
private theorem box12133_10_gram30_left_eq : splitChild? row12133Orientation.signs box12133_10_gram30_run0 0 0 4 8 (62565308884137) false = box12133_10_gram30_left := by decide +kernel

private def box12133_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram30_run0 0 0 4 8 (62565308884137) true).map Grid.toRows)
private def box12133_10_gram30_right : Option (Grid 12) := box12133_10_gram30_rightRows.map Grid.ofRows
private theorem box12133_10_gram30_right_eq : splitChild? row12133Orientation.signs box12133_10_gram30_run0 0 0 4 8 (62565308884137) true = box12133_10_gram30_right := by decide +kernel

private def box12133_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram30_left.bind (run row12133Orientation.signs 7 0xb58064a7b04390414310b4984081))).map Grid.toRows)
private def box12133_10_gram31_run0 : Option (Grid 12) := box12133_10_gram31_run0Rows.map Grid.ofRows
private theorem box12133_10_gram31_run0_eq : (box12133_10_gram30_left.bind (run row12133Orientation.signs 7 0xb58064a7b04390414310b4984081)) = box12133_10_gram31_run0 := by decide +kernel

private theorem box12133_10_gram31_run : box12133_10_gram30_left.bind (run row12133Orientation.signs 7 0xb58064a7b04390414310b4984081) = box12133_10_gram31_run0 :=
  box12133_10_gram31_run0_eq

private def box12133_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram31_run0 0 0 1 10 (93197953583196) false).map Grid.toRows)
private def box12133_10_gram31_left : Option (Grid 12) := box12133_10_gram31_leftRows.map Grid.ofRows
private theorem box12133_10_gram31_left_eq : splitChild? row12133Orientation.signs box12133_10_gram31_run0 0 0 1 10 (93197953583196) false = box12133_10_gram31_left := by decide +kernel

private def box12133_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram31_run0 0 0 1 10 (93197953583196) true).map Grid.toRows)
private def box12133_10_gram31_right : Option (Grid 12) := box12133_10_gram31_rightRows.map Grid.ofRows
private theorem box12133_10_gram31_right_eq : splitChild? row12133Orientation.signs box12133_10_gram31_run0 0 0 1 10 (93197953583196) true = box12133_10_gram31_right := by decide +kernel

private def box12133_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram31_left.bind (run row12133Orientation.signs 10 0x21303240421021303240421042a0a081a841a041))).map Grid.toRows)
private def box12133_10_gram32_run0 : Option (Grid 12) := box12133_10_gram32_run0Rows.map Grid.ofRows
private theorem box12133_10_gram32_run0_eq : (box12133_10_gram31_left.bind (run row12133Orientation.signs 10 0x21303240421021303240421042a0a081a841a041)) = box12133_10_gram32_run0 := by decide +kernel

private theorem box12133_10_gram32_run : box12133_10_gram31_left.bind (run row12133Orientation.signs 10 0x21303240421021303240421042a0a081a841a041) = box12133_10_gram32_run0 :=
  box12133_10_gram32_run0_eq

private def box12133_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram32_run0 0 0 1 8 (51004867614646) false).map Grid.toRows)
private def box12133_10_gram32_left : Option (Grid 12) := box12133_10_gram32_leftRows.map Grid.ofRows
private theorem box12133_10_gram32_left_eq : splitChild? row12133Orientation.signs box12133_10_gram32_run0 0 0 1 8 (51004867614646) false = box12133_10_gram32_left := by decide +kernel

private def box12133_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram32_run0 0 0 1 8 (51004867614646) true).map Grid.toRows)
private def box12133_10_gram32_right : Option (Grid 12) := box12133_10_gram32_rightRows.map Grid.ofRows
private theorem box12133_10_gram32_right_eq : splitChild? row12133Orientation.signs box12133_10_gram32_run0 0 0 1 8 (51004867614646) true = box12133_10_gram32_right := by decide +kernel

private def box12133_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram32_left.bind (run row12133Orientation.signs 17 0x40b3b062b2a1ba81a8404310a210ba856084b1834381a08140818671a84180418731))).map Grid.toRows)
private def box12133_10_gram33_run0 : Option (Grid 12) := box12133_10_gram33_run0Rows.map Grid.ofRows
private theorem box12133_10_gram33_run0_eq : (box12133_10_gram32_left.bind (run row12133Orientation.signs 17 0x40b3b062b2a1ba81a8404310a210ba856084b1834381a08140818671a84180418731)) = box12133_10_gram33_run0 := by decide +kernel

private theorem box12133_10_gram33_run : box12133_10_gram32_left.bind (run row12133Orientation.signs 17 0x40b3b062b2a1ba81a8404310a210ba856084b1834381a08140818671a84180418731) = box12133_10_gram33_run0 :=
  box12133_10_gram33_run0_eq

def box12133_10_gram33 : Tree 12 := .close 17 0x40b3b062b2a1ba81a8404310a210ba856084b1834381a08140818671a84180418731
private theorem box12133_10_gram33_checked : box12133_10_gram33.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram33_run (by decide +kernel)

private def box12133_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram32_right.bind (run row12133Orientation.signs 32 0xb04242b0b240b42042b8b498b084b0624231b2408240213084b96084b043b062b43286714231b24032402130b4206420612042106084b243b0628671423142a021a032402130642061206084b243a04142a03240642043104210b08460844381a08140818671a84187318031))).map Grid.toRows)
private def box12133_10_gram34_run0 : Option (Grid 12) := box12133_10_gram34_run0Rows.map Grid.ofRows
private theorem box12133_10_gram34_run0_eq : (box12133_10_gram32_right.bind (run row12133Orientation.signs 32 0xb04242b0b240b42042b8b498b084b0624231b2408240213084b96084b043b062b43286714231b24032402130b4206420612042106084b243b0628671423142a021a032402130642061206084b243a04142a03240642043104210b08460844381a08140818671a84187318031)) = box12133_10_gram34_run0 := by decide +kernel

private def box12133_10_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram34_run0.bind (run row12133Orientation.signs 22 0xb04242b0b240b42042b8b498b084b0624231b2408240213084b96084b043b062b43286714231b24032402130))).map Grid.toRows)
private def box12133_10_gram34_run32 : Option (Grid 12) := box12133_10_gram34_run32Rows.map Grid.ofRows
private theorem box12133_10_gram34_run32_eq : (box12133_10_gram34_run0.bind (run row12133Orientation.signs 22 0xb04242b0b240b42042b8b498b084b0624231b2408240213084b96084b043b062b43286714231b24032402130)) = box12133_10_gram34_run32 := by decide +kernel

private theorem box12133_10_gram34_run : box12133_10_gram32_right.bind (run row12133Orientation.signs 54 0xb04242b0b240b42042b8b498b084b0624231b2408240213084b96084b043b062b43286714231b24032402130b4206420612042106084b243b0628671423142a021a032402130642061206084b243a04142a03240642043104210b08460844381a08140818671a84187318031) = box12133_10_gram34_run32 :=
  run_from_eq row12133Orientation.signs 32 22 0xb04242b0b240b42042b8b498b084b0624231b2408240213084b96084b043b062b43286714231b24032402130b4206420612042106084b243b0628671423142a021a032402130642061206084b243a04142a03240642043104210b08460844381a08140818671a84187318031 box12133_10_gram34_run0_eq (box12133_10_gram34_run32_eq)

def box12133_10_gram34 : Tree 12 := .close 54 0xb04242b0b240b42042b8b498b084b0624231b2408240213084b96084b043b062b43286714231b24032402130b4206420612042106084b243b0628671423142a021a032402130642061206084b243a04142a03240642043104210b08460844381a08140818671a84187318031
private theorem box12133_10_gram34_checked : box12133_10_gram34.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram34_run (by decide +kernel)

def box12133_10_gram32 : Tree 12 := .split 10 0x21303240421021303240421042a0a081a841a041 1 8 (51004867614646) box12133_10_gram33 box12133_10_gram34
private theorem box12133_10_gram32_checked : box12133_10_gram32.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram32_run box12133_10_gram32_left_eq box12133_10_gram32_right_eq box12133_10_gram33_checked box12133_10_gram34_checked

private def box12133_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram31_right.bind (run row12133Orientation.signs 3 0x42a0a984a041))).map Grid.toRows)
private def box12133_10_gram35_run0 : Option (Grid 12) := box12133_10_gram35_run0Rows.map Grid.ofRows
private theorem box12133_10_gram35_run0_eq : (box12133_10_gram31_right.bind (run row12133Orientation.signs 3 0x42a0a984a041)) = box12133_10_gram35_run0 := by decide +kernel

private theorem box12133_10_gram35_run : box12133_10_gram31_right.bind (run row12133Orientation.signs 3 0x42a0a984a041) = box12133_10_gram35_run0 :=
  box12133_10_gram35_run0_eq

private def box12133_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram35_run0 0 0 1 8 (51004867614646) false).map Grid.toRows)
private def box12133_10_gram35_left : Option (Grid 12) := box12133_10_gram35_leftRows.map Grid.ofRows
private theorem box12133_10_gram35_left_eq : splitChild? row12133Orientation.signs box12133_10_gram35_run0 0 0 1 8 (51004867614646) false = box12133_10_gram35_left := by decide +kernel

private def box12133_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram35_run0 0 0 1 8 (51004867614646) true).map Grid.toRows)
private def box12133_10_gram35_right : Option (Grid 12) := box12133_10_gram35_rightRows.map Grid.ofRows
private theorem box12133_10_gram35_right_eq : splitChild? row12133Orientation.signs box12133_10_gram35_run0 0 0 1 8 (51004867614646) true = box12133_10_gram35_right := by decide +kernel

private def box12133_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram35_left.bind (run row12133Orientation.signs 30 0xb062b240b498b0846084b243b062b2a1ba8140818431423142a021a0a84032404310a21042106487ba856084b1834381a08140818671a84180418731))).map Grid.toRows)
private def box12133_10_gram36_run0 : Option (Grid 12) := box12133_10_gram36_run0Rows.map Grid.ofRows
private theorem box12133_10_gram36_run0_eq : (box12133_10_gram35_left.bind (run row12133Orientation.signs 30 0xb062b240b498b0846084b243b062b2a1ba8140818431423142a021a0a84032404310a21042106487ba856084b1834381a08140818671a84180418731)) = box12133_10_gram36_run0 := by decide +kernel

private theorem box12133_10_gram36_run : box12133_10_gram35_left.bind (run row12133Orientation.signs 30 0xb062b240b498b0846084b243b062b2a1ba8140818431423142a021a0a84032404310a21042106487ba856084b1834381a08140818671a84180418731) = box12133_10_gram36_run0 :=
  box12133_10_gram36_run0_eq

def box12133_10_gram36 : Tree 12 := .close 30 0xb062b240b498b0846084b243b062b2a1ba8140818431423142a021a0a84032404310a21042106487ba856084b1834381a08140818671a84180418731
private theorem box12133_10_gram36_checked : box12133_10_gram36.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram36_run (by decide +kernel)

private def box12133_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram35_right.bind (run row12133Orientation.signs 32 0xa2856084b0628671b24021306420612042106084b0628671b2408240324021306420612042106084b243b062423132402130642042106084b243867132402130642061204210608442a021a032402130642092a46084ba81a04142a0b580a940324043104210b19864a7b084908474814381a08140818671a84187318031))).map Grid.toRows)
private def box12133_10_gram37_run0 : Option (Grid 12) := box12133_10_gram37_run0Rows.map Grid.ofRows
private theorem box12133_10_gram37_run0_eq : (box12133_10_gram35_right.bind (run row12133Orientation.signs 32 0xa2856084b0628671b24021306420612042106084b0628671b2408240324021306420612042106084b243b062423132402130642042106084b243867132402130642061204210608442a021a032402130642092a46084ba81a04142a0b580a940324043104210b19864a7b084908474814381a08140818671a84187318031)) = box12133_10_gram37_run0 := by decide +kernel

private def box12133_10_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram37_run0.bind (run row12133Orientation.signs 31 0xa2856084b0628671b24021306420612042106084b0628671b2408240324021306420612042106084b243b062423132402130642042106084b24386713240))).map Grid.toRows)
private def box12133_10_gram37_run32 : Option (Grid 12) := box12133_10_gram37_run32Rows.map Grid.ofRows
private theorem box12133_10_gram37_run32_eq : (box12133_10_gram37_run0.bind (run row12133Orientation.signs 31 0xa2856084b0628671b24021306420612042106084b0628671b2408240324021306420612042106084b243b062423132402130642042106084b24386713240)) = box12133_10_gram37_run32 := by decide +kernel

private theorem box12133_10_gram37_run : box12133_10_gram35_right.bind (run row12133Orientation.signs 63 0xa2856084b0628671b24021306420612042106084b0628671b2408240324021306420612042106084b243b062423132402130642042106084b243867132402130642061204210608442a021a032402130642092a46084ba81a04142a0b580a940324043104210b19864a7b084908474814381a08140818671a84187318031) = box12133_10_gram37_run32 :=
  run_from_eq row12133Orientation.signs 32 31 0xa2856084b0628671b24021306420612042106084b0628671b2408240324021306420612042106084b243b062423132402130642042106084b243867132402130642061204210608442a021a032402130642092a46084ba81a04142a0b580a940324043104210b19864a7b084908474814381a08140818671a84187318031 box12133_10_gram37_run0_eq (box12133_10_gram37_run32_eq)

private def box12133_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram37_run32 0 0 4 8 (43485513874193) false).map Grid.toRows)
private def box12133_10_gram37_left : Option (Grid 12) := box12133_10_gram37_leftRows.map Grid.ofRows
private theorem box12133_10_gram37_left_eq : splitChild? row12133Orientation.signs box12133_10_gram37_run32 0 0 4 8 (43485513874193) false = box12133_10_gram37_left := by decide +kernel

private def box12133_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram37_run32 0 0 4 8 (43485513874193) true).map Grid.toRows)
private def box12133_10_gram37_right : Option (Grid 12) := box12133_10_gram37_rightRows.map Grid.ofRows
private theorem box12133_10_gram37_right_eq : splitChild? row12133Orientation.signs box12133_10_gram37_run32 0 0 4 8 (43485513874193) true = box12133_10_gram37_right := by decide +kernel

private def box12133_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram37_left.bind (run row12133Orientation.signs 26 0xa2b1a241ba2142b0ba40b14021402130b420321021ba42b8b498b19882a5ba85a2859184b084b062a841ba40a840b24082404210))).map Grid.toRows)
private def box12133_10_gram38_run0 : Option (Grid 12) := box12133_10_gram38_run0Rows.map Grid.ofRows
private theorem box12133_10_gram38_run0_eq : (box12133_10_gram37_left.bind (run row12133Orientation.signs 26 0xa2b1a241ba2142b0ba40b14021402130b420321021ba42b8b498b19882a5ba85a2859184b084b062a841ba40a840b24082404210)) = box12133_10_gram38_run0 := by decide +kernel

private theorem box12133_10_gram38_run : box12133_10_gram37_left.bind (run row12133Orientation.signs 26 0xa2b1a241ba2142b0ba40b14021402130b420321021ba42b8b498b19882a5ba85a2859184b084b062a841ba40a840b24082404210) = box12133_10_gram38_run0 :=
  box12133_10_gram38_run0_eq

def box12133_10_gram38 : Tree 12 := .close 26 0xa2b1a241ba2142b0ba40b14021402130b420321021ba42b8b498b19882a5ba85a2859184b084b062a841ba40a840b24082404210
private theorem box12133_10_gram38_checked : box12133_10_gram38.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram37_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram38_run (by decide +kernel)

private def box12133_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram37_right.bind (run row12133Orientation.signs 15 0xb12021ba21a992b8b198ba85a2859184b084824392a14381a841ba40b240))).map Grid.toRows)
private def box12133_10_gram39_run0 : Option (Grid 12) := box12133_10_gram39_run0Rows.map Grid.ofRows
private theorem box12133_10_gram39_run0_eq : (box12133_10_gram37_right.bind (run row12133Orientation.signs 15 0xb12021ba21a992b8b198ba85a2859184b084824392a14381a841ba40b240)) = box12133_10_gram39_run0 := by decide +kernel

private theorem box12133_10_gram39_run : box12133_10_gram37_right.bind (run row12133Orientation.signs 15 0xb12021ba21a992b8b198ba85a2859184b084824392a14381a841ba40b240) = box12133_10_gram39_run0 :=
  box12133_10_gram39_run0_eq

def box12133_10_gram39 : Tree 12 := .close 15 0xb12021ba21a992b8b198ba85a2859184b084824392a14381a841ba40b240
private theorem box12133_10_gram39_checked : box12133_10_gram39.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram37_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram39_run (by decide +kernel)

def box12133_10_gram37 : Tree 12 := .split 63 0xa2856084b0628671b24021306420612042106084b0628671b2408240324021306420612042106084b243b062423132402130642042106084b243867132402130642061204210608442a021a032402130642092a46084ba81a04142a0b580a940324043104210b19864a7b084908474814381a08140818671a84187318031 4 8 (43485513874193) box12133_10_gram38 box12133_10_gram39
private theorem box12133_10_gram37_checked : box12133_10_gram37.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram35_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram37_run box12133_10_gram37_left_eq box12133_10_gram37_right_eq box12133_10_gram38_checked box12133_10_gram39_checked

def box12133_10_gram35 : Tree 12 := .split 3 0x42a0a984a041 1 8 (51004867614646) box12133_10_gram36 box12133_10_gram37
private theorem box12133_10_gram35_checked : box12133_10_gram35.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram35_run box12133_10_gram35_left_eq box12133_10_gram35_right_eq box12133_10_gram36_checked box12133_10_gram37_checked

def box12133_10_gram31 : Tree 12 := .split 7 0xb58064a7b04390414310b4984081 1 10 (93197953583196) box12133_10_gram32 box12133_10_gram35
private theorem box12133_10_gram31_checked : box12133_10_gram31.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram30_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram31_run box12133_10_gram31_left_eq box12133_10_gram31_right_eq box12133_10_gram32_checked box12133_10_gram35_checked

private def box12133_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram30_right.bind (run row12133Orientation.signs 30 0xb062b2404210b076b08460848671b27180417031403142a0431064b771b361b374b172b1b73164b9b498b198918474834381a08170814081a8418041))).map Grid.toRows)
private def box12133_10_gram40_run0 : Option (Grid 12) := box12133_10_gram40_run0Rows.map Grid.ofRows
private theorem box12133_10_gram40_run0_eq : (box12133_10_gram30_right.bind (run row12133Orientation.signs 30 0xb062b2404210b076b08460848671b27180417031403142a0431064b771b361b374b172b1b73164b9b498b198918474834381a08170814081a8418041)) = box12133_10_gram40_run0 := by decide +kernel

private theorem box12133_10_gram40_run : box12133_10_gram30_right.bind (run row12133Orientation.signs 30 0xb062b2404210b076b08460848671b27180417031403142a0431064b771b361b374b172b1b73164b9b498b198918474834381a08170814081a8418041) = box12133_10_gram40_run0 :=
  box12133_10_gram40_run0_eq

def box12133_10_gram40 : Tree 12 := .close 30 0xb062b2404210b076b08460848671b27180417031403142a0431064b771b361b374b172b1b73164b9b498b198918474834381a08170814081a8418041
private theorem box12133_10_gram40_checked : box12133_10_gram40.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram30_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram40_run (by decide +kernel)

def box12133_10_gram30 : Tree 12 := .split 5 0xa04196b8867161838731 4 8 (62565308884137) box12133_10_gram31 box12133_10_gram40
theorem box12133_10_gram30_checked : box12133_10_gram30.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram29_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram30_run box12133_10_gram30_left_eq box12133_10_gram30_right_eq box12133_10_gram31_checked box12133_10_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

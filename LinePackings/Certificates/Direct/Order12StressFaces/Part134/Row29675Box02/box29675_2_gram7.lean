module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box02.Bounds

/-! # Gram checks for row 29675 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram6_left.bind (run row29675Orientation.signs 5 0xa8746082807287408720))).map Grid.toRows)
private def box29675_2_gram7_run0 : Option (Grid 12) := box29675_2_gram7_run0Rows.map Grid.ofRows
private theorem box29675_2_gram7_run0_eq : (box29675_2_gram6_left.bind (run row29675Orientation.signs 5 0xa8746082807287408720)) = box29675_2_gram7_run0 := by decide +kernel

private theorem box29675_2_gram7_run : box29675_2_gram6_left.bind (run row29675Orientation.signs 5 0xa8746082807287408720) = box29675_2_gram7_run0 :=
  box29675_2_gram7_run0_eq

private def box29675_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram7_run0 0 0 1 8 (-63039195157743) false).map Grid.toRows)
private def box29675_2_gram7_left : Option (Grid 12) := box29675_2_gram7_leftRows.map Grid.ofRows
private theorem box29675_2_gram7_left_eq : splitChild? row29675Orientation.signs box29675_2_gram7_run0 0 0 1 8 (-63039195157743) false = box29675_2_gram7_left := by decide +kernel

private def box29675_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram7_run0 0 0 1 8 (-63039195157743) true).map Grid.toRows)
private def box29675_2_gram7_right : Option (Grid 12) := box29675_2_gram7_rightRows.map Grid.ofRows
private theorem box29675_2_gram7_right_eq : splitChild? row29675Orientation.signs box29675_2_gram7_run0 0 0 1 8 (-63039195157743) true = box29675_2_gram7_right := by decide +kernel

private theorem box29675_2_gram8_run : box29675_2_gram7_left.bind (run row29675Orientation.signs 0 0x0) = box29675_2_gram7_left :=
  run_from_zero row29675Orientation.signs 0 box29675_2_gram7_left

private def box29675_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram7_left 0 0 0 8 (74683431918551) false).map Grid.toRows)
private def box29675_2_gram8_left : Option (Grid 12) := box29675_2_gram8_leftRows.map Grid.ofRows
private theorem box29675_2_gram8_left_eq : splitChild? row29675Orientation.signs box29675_2_gram7_left 0 0 0 8 (74683431918551) false = box29675_2_gram8_left := by decide +kernel

private def box29675_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram7_left 0 0 0 8 (74683431918551) true).map Grid.toRows)
private def box29675_2_gram8_right : Option (Grid 12) := box29675_2_gram8_rightRows.map Grid.ofRows
private theorem box29675_2_gram8_right_eq : splitChild? row29675Orientation.signs box29675_2_gram7_left 0 0 0 8 (74683431918551) true = box29675_2_gram8_right := by decide +kernel

private def box29675_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram8_left.bind (run row29675Orientation.signs 6 0x871071848174718087408720))).map Grid.toRows)
private def box29675_2_gram9_run0 : Option (Grid 12) := box29675_2_gram9_run0Rows.map Grid.ofRows
private theorem box29675_2_gram9_run0_eq : (box29675_2_gram8_left.bind (run row29675Orientation.signs 6 0x871071848174718087408720)) = box29675_2_gram9_run0 := by decide +kernel

private theorem box29675_2_gram9_run : box29675_2_gram8_left.bind (run row29675Orientation.signs 6 0x871071848174718087408720) = box29675_2_gram9_run0 :=
  box29675_2_gram9_run0_eq

def box29675_2_gram9 : Tree 12 := .close 6 0x871071848174718087408720
private theorem box29675_2_gram9_checked : box29675_2_gram9.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box29675_2_gram9_run (by decide +kernel)

private theorem box29675_2_gram10_run : box29675_2_gram8_right.bind (run row29675Orientation.signs 0 0x0) = box29675_2_gram8_right :=
  run_from_zero row29675Orientation.signs 0 box29675_2_gram8_right

private def box29675_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram8_right 0 0 1 8 (-86682027774671) false).map Grid.toRows)
private def box29675_2_gram10_left : Option (Grid 12) := box29675_2_gram10_leftRows.map Grid.ofRows
private theorem box29675_2_gram10_left_eq : splitChild? row29675Orientation.signs box29675_2_gram8_right 0 0 1 8 (-86682027774671) false = box29675_2_gram10_left := by decide +kernel

private def box29675_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram8_right 0 0 1 8 (-86682027774671) true).map Grid.toRows)
private def box29675_2_gram10_right : Option (Grid 12) := box29675_2_gram10_rightRows.map Grid.ofRows
private theorem box29675_2_gram10_right_eq : splitChild? row29675Orientation.signs box29675_2_gram8_right 0 0 1 8 (-86682027774671) true = box29675_2_gram10_right := by decide +kernel

private def box29675_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram10_left.bind (run row29675Orientation.signs 8 0xba40b094b485b1859782b89154819281))).map Grid.toRows)
private def box29675_2_gram11_run0 : Option (Grid 12) := box29675_2_gram11_run0Rows.map Grid.ofRows
private theorem box29675_2_gram11_run0_eq : (box29675_2_gram10_left.bind (run row29675Orientation.signs 8 0xba40b094b485b1859782b89154819281)) = box29675_2_gram11_run0 := by decide +kernel

private theorem box29675_2_gram11_run : box29675_2_gram10_left.bind (run row29675Orientation.signs 8 0xba40b094b485b1859782b89154819281) = box29675_2_gram11_run0 :=
  box29675_2_gram11_run0_eq

private def box29675_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram11_run0 0 0 0 8 (93687193013338) false).map Grid.toRows)
private def box29675_2_gram11_left : Option (Grid 12) := box29675_2_gram11_leftRows.map Grid.ofRows
private theorem box29675_2_gram11_left_eq : splitChild? row29675Orientation.signs box29675_2_gram11_run0 0 0 0 8 (93687193013338) false = box29675_2_gram11_left := by decide +kernel

private def box29675_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram11_run0 0 0 0 8 (93687193013338) true).map Grid.toRows)
private def box29675_2_gram11_right : Option (Grid 12) := box29675_2_gram11_rightRows.map Grid.ofRows
private theorem box29675_2_gram11_right_eq : splitChild? row29675Orientation.signs box29675_2_gram11_run0 0 0 0 8 (93687193013338) true = box29675_2_gram11_right := by decide +kernel

private def box29675_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram11_left.bind (run row29675Orientation.signs 30 0xb074b472b062b781b281b081b871b851b451b197b185718497a360727352b7819781b8718720731042876087b7a62175758471847082768087408720))).map Grid.toRows)
private def box29675_2_gram12_run0 : Option (Grid 12) := box29675_2_gram12_run0Rows.map Grid.ofRows
private theorem box29675_2_gram12_run0_eq : (box29675_2_gram11_left.bind (run row29675Orientation.signs 30 0xb074b472b062b781b281b081b871b851b451b197b185718497a360727352b7819781b8718720731042876087b7a62175758471847082768087408720)) = box29675_2_gram12_run0 := by decide +kernel

private theorem box29675_2_gram12_run : box29675_2_gram11_left.bind (run row29675Orientation.signs 30 0xb074b472b062b781b281b081b871b851b451b197b185718497a360727352b7819781b8718720731042876087b7a62175758471847082768087408720) = box29675_2_gram12_run0 :=
  box29675_2_gram12_run0_eq

def box29675_2_gram12 : Tree 12 := .close 30 0xb074b472b062b781b281b081b871b851b451b197b185718497a360727352b7819781b8718720731042876087b7a62175758471847082768087408720
private theorem box29675_2_gram12_checked : box29675_2_gram12.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box29675_2_gram12_run (by decide +kernel)

private def box29675_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram11_right.bind (run row29675Orientation.signs 3 0xb7a676808720))).map Grid.toRows)
private def box29675_2_gram13_run0 : Option (Grid 12) := box29675_2_gram13_run0Rows.map Grid.ofRows
private theorem box29675_2_gram13_run0_eq : (box29675_2_gram11_right.bind (run row29675Orientation.signs 3 0xb7a676808720)) = box29675_2_gram13_run0 := by decide +kernel

private theorem box29675_2_gram13_run : box29675_2_gram11_right.bind (run row29675Orientation.signs 3 0xb7a676808720) = box29675_2_gram13_run0 :=
  box29675_2_gram13_run0_eq

private def box29675_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram13_run0 0 0 1 8 (-98503444083135) false).map Grid.toRows)
private def box29675_2_gram13_left : Option (Grid 12) := box29675_2_gram13_leftRows.map Grid.ofRows
private theorem box29675_2_gram13_left_eq : splitChild? row29675Orientation.signs box29675_2_gram13_run0 0 0 1 8 (-98503444083135) false = box29675_2_gram13_left := by decide +kernel

private def box29675_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram13_run0 0 0 1 8 (-98503444083135) true).map Grid.toRows)
private def box29675_2_gram13_right : Option (Grid 12) := box29675_2_gram13_rightRows.map Grid.ofRows
private theorem box29675_2_gram13_right_eq : splitChild? row29675Orientation.signs box29675_2_gram13_run0 0 0 1 8 (-98503444083135) true = box29675_2_gram13_right := by decide +kernel

private def box29675_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram13_left.bind (run row29675Orientation.signs 26 0xb075b0a4b0947562b052b7815041a4707540b7a6b485b891b871b85140314350ba40b185b09475847184b8915481438190815081))).map Grid.toRows)
private def box29675_2_gram14_run0 : Option (Grid 12) := box29675_2_gram14_run0Rows.map Grid.ofRows
private theorem box29675_2_gram14_run0_eq : (box29675_2_gram13_left.bind (run row29675Orientation.signs 26 0xb075b0a4b0947562b052b7815041a4707540b7a6b485b891b871b85140314350ba40b185b09475847184b8915481438190815081)) = box29675_2_gram14_run0 := by decide +kernel

private theorem box29675_2_gram14_run : box29675_2_gram13_left.bind (run row29675Orientation.signs 26 0xb075b0a4b0947562b052b7815041a4707540b7a6b485b891b871b85140314350ba40b185b09475847184b8915481438190815081) = box29675_2_gram14_run0 :=
  box29675_2_gram14_run0_eq

def box29675_2_gram14 : Tree 12 := .close 26 0xb075b0a4b0947562b052b7815041a4707540b7a6b485b891b871b85140314350ba40b185b09475847184b8915481438190815081
private theorem box29675_2_gram14_checked : box29675_2_gram14.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box29675_2_gram14_run (by decide +kernel)

private def box29675_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram13_right.bind (run row29675Orientation.signs 8 0xb7a6ba40b0944350b485718454815081))).map Grid.toRows)
private def box29675_2_gram15_run0 : Option (Grid 12) := box29675_2_gram15_run0Rows.map Grid.ofRows
private theorem box29675_2_gram15_run0_eq : (box29675_2_gram13_right.bind (run row29675Orientation.signs 8 0xb7a6ba40b0944350b485718454815081)) = box29675_2_gram15_run0 := by decide +kernel

private theorem box29675_2_gram15_run : box29675_2_gram13_right.bind (run row29675Orientation.signs 8 0xb7a6ba40b0944350b485718454815081) = box29675_2_gram15_run0 :=
  box29675_2_gram15_run0_eq

private def box29675_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram15_run0 0 0 0 8 (103189073560732) false).map Grid.toRows)
private def box29675_2_gram15_left : Option (Grid 12) := box29675_2_gram15_leftRows.map Grid.ofRows
private theorem box29675_2_gram15_left_eq : splitChild? row29675Orientation.signs box29675_2_gram15_run0 0 0 0 8 (103189073560732) false = box29675_2_gram15_left := by decide +kernel

private def box29675_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram15_run0 0 0 0 8 (103189073560732) true).map Grid.toRows)
private def box29675_2_gram15_right : Option (Grid 12) := box29675_2_gram15_rightRows.map Grid.ofRows
private theorem box29675_2_gram15_right_eq : splitChild? row29675Orientation.signs box29675_2_gram15_run0 0 0 0 8 (103189073560732) true = box29675_2_gram15_right := by decide +kernel

private def box29675_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram15_left.bind (run row29675Orientation.signs 25 0xb075b0a47584b062b781b081b87187a0a480a47087406087b7a6b485b18571845084a89370824081b8717680874087208310))).map Grid.toRows)
private def box29675_2_gram16_run0 : Option (Grid 12) := box29675_2_gram16_run0Rows.map Grid.ofRows
private theorem box29675_2_gram16_run0_eq : (box29675_2_gram15_left.bind (run row29675Orientation.signs 25 0xb075b0a47584b062b781b081b87187a0a480a47087406087b7a6b485b18571845084a89370824081b8717680874087208310)) = box29675_2_gram16_run0 := by decide +kernel

private theorem box29675_2_gram16_run : box29675_2_gram15_left.bind (run row29675Orientation.signs 25 0xb075b0a47584b062b781b081b87187a0a480a47087406087b7a6b485b18571845084a89370824081b8717680874087208310) = box29675_2_gram16_run0 :=
  box29675_2_gram16_run0_eq

def box29675_2_gram16 : Tree 12 := .close 25 0xb075b0a47584b062b781b081b87187a0a480a47087406087b7a6b485b18571845084a89370824081b8717680874087208310
private theorem box29675_2_gram16_checked : box29675_2_gram16.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box29675_2_gram16_run (by decide +kernel)

private def box29675_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram15_right.bind (run row29675Orientation.signs 32 0x40bab485b075b062b891b791b7819781b081b87175a0a470ba40a5406087a5b6b7a6b485b185718497a365727352b871978076807380ba4087407540b7a67584718440317680ba408740b0947082653243819081508132808310))).map Grid.toRows)
private def box29675_2_gram17_run0 : Option (Grid 12) := box29675_2_gram17_run0Rows.map Grid.ofRows
private theorem box29675_2_gram17_run0_eq : (box29675_2_gram15_right.bind (run row29675Orientation.signs 32 0x40bab485b075b062b891b791b7819781b081b87175a0a470ba40a5406087a5b6b7a6b485b185718497a365727352b871978076807380ba4087407540b7a67584718440317680ba408740b0947082653243819081508132808310)) = box29675_2_gram17_run0 := by decide +kernel

private def box29675_2_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram17_run0.bind (run row29675Orientation.signs 13 0x40bab485b075b062b891b791b7819781b081b87175a0a470ba40))).map Grid.toRows)
private def box29675_2_gram17_run32 : Option (Grid 12) := box29675_2_gram17_run32Rows.map Grid.ofRows
private theorem box29675_2_gram17_run32_eq : (box29675_2_gram17_run0.bind (run row29675Orientation.signs 13 0x40bab485b075b062b891b791b7819781b081b87175a0a470ba40)) = box29675_2_gram17_run32 := by decide +kernel

private theorem box29675_2_gram17_run : box29675_2_gram15_right.bind (run row29675Orientation.signs 45 0x40bab485b075b062b891b791b7819781b081b87175a0a470ba40a5406087a5b6b7a6b485b185718497a365727352b871978076807380ba4087407540b7a67584718440317680ba408740b0947082653243819081508132808310) = box29675_2_gram17_run32 :=
  run_from_eq row29675Orientation.signs 32 13 0x40bab485b075b062b891b791b7819781b081b87175a0a470ba40a5406087a5b6b7a6b485b185718497a365727352b871978076807380ba4087407540b7a67584718440317680ba408740b0947082653243819081508132808310 box29675_2_gram17_run0_eq (box29675_2_gram17_run32_eq)

def box29675_2_gram17 : Tree 12 := .close 45 0x40bab485b075b062b891b791b7819781b081b87175a0a470ba40a5406087a5b6b7a6b485b185718497a365727352b871978076807380ba4087407540b7a67584718440317680ba408740b0947082653243819081508132808310
private theorem box29675_2_gram17_checked : box29675_2_gram17.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box29675_2_gram17_run (by decide +kernel)

def box29675_2_gram15 : Tree 12 := .split 8 0xb7a6ba40b0944350b485718454815081 0 8 (103189073560732) box29675_2_gram16 box29675_2_gram17
private theorem box29675_2_gram15_checked : box29675_2_gram15.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram13_right = true :=
  Tree.checkToFrom_split_eq box29675_2_gram15_run box29675_2_gram15_left_eq box29675_2_gram15_right_eq box29675_2_gram16_checked box29675_2_gram17_checked

def box29675_2_gram13 : Tree 12 := .split 3 0xb7a676808720 1 8 (-98503444083135) box29675_2_gram14 box29675_2_gram15
private theorem box29675_2_gram13_checked : box29675_2_gram13.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box29675_2_gram13_run box29675_2_gram13_left_eq box29675_2_gram13_right_eq box29675_2_gram14_checked box29675_2_gram15_checked

def box29675_2_gram11 : Tree 12 := .split 8 0xba40b094b485b1859782b89154819281 0 8 (93687193013338) box29675_2_gram12 box29675_2_gram13
private theorem box29675_2_gram11_checked : box29675_2_gram11.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box29675_2_gram11_run box29675_2_gram11_left_eq box29675_2_gram11_right_eq box29675_2_gram12_checked box29675_2_gram13_checked

private def box29675_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram10_right.bind (run row29675Orientation.signs 2 0xb4855481))).map Grid.toRows)
private def box29675_2_gram18_run0 : Option (Grid 12) := box29675_2_gram18_run0Rows.map Grid.ofRows
private theorem box29675_2_gram18_run0_eq : (box29675_2_gram10_right.bind (run row29675Orientation.signs 2 0xb4855481)) = box29675_2_gram18_run0 := by decide +kernel

private theorem box29675_2_gram18_run : box29675_2_gram10_right.bind (run row29675Orientation.signs 2 0xb4855481) = box29675_2_gram18_run0 :=
  box29675_2_gram18_run0_eq

private def box29675_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram18_run0 0 0 0 8 (93687193013338) false).map Grid.toRows)
private def box29675_2_gram18_left : Option (Grid 12) := box29675_2_gram18_leftRows.map Grid.ofRows
private theorem box29675_2_gram18_left_eq : splitChild? row29675Orientation.signs box29675_2_gram18_run0 0 0 0 8 (93687193013338) false = box29675_2_gram18_left := by decide +kernel

private def box29675_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram18_run0 0 0 0 8 (93687193013338) true).map Grid.toRows)
private def box29675_2_gram18_right : Option (Grid 12) := box29675_2_gram18_rightRows.map Grid.ofRows
private theorem box29675_2_gram18_right_eq : splitChild? row29675Orientation.signs box29675_2_gram18_run0 0 0 0 8 (93687193013338) true = box29675_2_gram18_right := by decide +kernel

private def box29675_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram18_left.bind (run row29675Orientation.signs 14 0xa874a89387a08390a480a870a470874090a4a094a893908340818310))).map Grid.toRows)
private def box29675_2_gram19_run0 : Option (Grid 12) := box29675_2_gram19_run0Rows.map Grid.ofRows
private theorem box29675_2_gram19_run0_eq : (box29675_2_gram18_left.bind (run row29675Orientation.signs 14 0xa874a89387a08390a480a870a470874090a4a094a893908340818310)) = box29675_2_gram19_run0 := by decide +kernel

private theorem box29675_2_gram19_run : box29675_2_gram18_left.bind (run row29675Orientation.signs 14 0xa874a89387a08390a480a870a470874090a4a094a893908340818310) = box29675_2_gram19_run0 :=
  box29675_2_gram19_run0_eq

def box29675_2_gram19 : Tree 12 := .close 14 0xa874a89387a08390a480a870a470874090a4a094a893908340818310
private theorem box29675_2_gram19_checked : box29675_2_gram19.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram18_left = true :=
  Tree.checkToFrom_close_eq box29675_2_gram19_run (by decide +kernel)

private theorem box29675_2_gram20_run : box29675_2_gram18_right.bind (run row29675Orientation.signs 0 0x0) = box29675_2_gram18_right :=
  run_from_zero row29675Orientation.signs 0 box29675_2_gram18_right

private def box29675_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram18_right 0 0 1 8 (-74860611466207) false).map Grid.toRows)
private def box29675_2_gram20_left : Option (Grid 12) := box29675_2_gram20_leftRows.map Grid.ofRows
private theorem box29675_2_gram20_left_eq : splitChild? row29675Orientation.signs box29675_2_gram18_right 0 0 1 8 (-74860611466207) false = box29675_2_gram20_left := by decide +kernel

private def box29675_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram18_right 0 0 1 8 (-74860611466207) true).map Grid.toRows)
private def box29675_2_gram20_right : Option (Grid 12) := box29675_2_gram20_rightRows.map Grid.ofRows
private theorem box29675_2_gram20_right_eq : splitChild? row29675Orientation.signs box29675_2_gram18_right 0 0 1 8 (-74860611466207) true = box29675_2_gram20_right := by decide +kernel

private def box29675_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram20_left.bind (run row29675Orientation.signs 32 0xb075b0a4b094b062b781b87175a0a5406087a5b6b7a6b485b18590a46572b87187a07680ba40b7a6b09475847184708287a07680a480a470ba40a8408740b485b185b0945084a893b8915481508140818310))).map Grid.toRows)
private def box29675_2_gram21_run0 : Option (Grid 12) := box29675_2_gram21_run0Rows.map Grid.ofRows
private theorem box29675_2_gram21_run0_eq : (box29675_2_gram20_left.bind (run row29675Orientation.signs 32 0xb075b0a4b094b062b781b87175a0a5406087a5b6b7a6b485b18590a46572b87187a07680ba40b7a6b09475847184708287a07680a480a470ba40a8408740b485b185b0945084a893b8915481508140818310)) = box29675_2_gram21_run0 := by decide +kernel

private def box29675_2_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram21_run0.bind (run row29675Orientation.signs 9 0xb075b0a4b094b062b781b87175a0a5406087))).map Grid.toRows)
private def box29675_2_gram21_run32 : Option (Grid 12) := box29675_2_gram21_run32Rows.map Grid.ofRows
private theorem box29675_2_gram21_run32_eq : (box29675_2_gram21_run0.bind (run row29675Orientation.signs 9 0xb075b0a4b094b062b781b87175a0a5406087)) = box29675_2_gram21_run32 := by decide +kernel

private theorem box29675_2_gram21_run : box29675_2_gram20_left.bind (run row29675Orientation.signs 41 0xb075b0a4b094b062b781b87175a0a5406087a5b6b7a6b485b18590a46572b87187a07680ba40b7a6b09475847184708287a07680a480a470ba40a8408740b485b185b0945084a893b8915481508140818310) = box29675_2_gram21_run32 :=
  run_from_eq row29675Orientation.signs 32 9 0xb075b0a4b094b062b781b87175a0a5406087a5b6b7a6b485b18590a46572b87187a07680ba40b7a6b09475847184708287a07680a480a470ba40a8408740b485b185b0945084a893b8915481508140818310 box29675_2_gram21_run0_eq (box29675_2_gram21_run32_eq)

def box29675_2_gram21 : Tree 12 := .close 41 0xb075b0a4b094b062b781b87175a0a5406087a5b6b7a6b485b18590a46572b87187a07680ba40b7a6b09475847184708287a07680a480a470ba40a8408740b485b185b0945084a893b8915481508140818310
private theorem box29675_2_gram21_checked : box29675_2_gram21.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box29675_2_gram21_run (by decide +kernel)

private def box29675_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram20_right.bind (run row29675Orientation.signs 14 0xa874a89387a08390a480a870a470874090a4a094a893908340818310))).map Grid.toRows)
private def box29675_2_gram22_run0 : Option (Grid 12) := box29675_2_gram22_run0Rows.map Grid.ofRows
private theorem box29675_2_gram22_run0_eq : (box29675_2_gram20_right.bind (run row29675Orientation.signs 14 0xa874a89387a08390a480a870a470874090a4a094a893908340818310)) = box29675_2_gram22_run0 := by decide +kernel

private theorem box29675_2_gram22_run : box29675_2_gram20_right.bind (run row29675Orientation.signs 14 0xa874a89387a08390a480a870a470874090a4a094a893908340818310) = box29675_2_gram22_run0 :=
  box29675_2_gram22_run0_eq

def box29675_2_gram22 : Tree 12 := .close 14 0xa874a89387a08390a480a870a470874090a4a094a893908340818310
private theorem box29675_2_gram22_checked : box29675_2_gram22.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box29675_2_gram22_run (by decide +kernel)

def box29675_2_gram20 : Tree 12 := .split 0 0x0 1 8 (-74860611466207) box29675_2_gram21 box29675_2_gram22
private theorem box29675_2_gram20_checked : box29675_2_gram20.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box29675_2_gram20_run box29675_2_gram20_left_eq box29675_2_gram20_right_eq box29675_2_gram21_checked box29675_2_gram22_checked

def box29675_2_gram18 : Tree 12 := .split 2 0xb4855481 0 8 (93687193013338) box29675_2_gram19 box29675_2_gram20
private theorem box29675_2_gram18_checked : box29675_2_gram18.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram10_right = true :=
  Tree.checkToFrom_split_eq box29675_2_gram18_run box29675_2_gram18_left_eq box29675_2_gram18_right_eq box29675_2_gram19_checked box29675_2_gram20_checked

def box29675_2_gram10 : Tree 12 := .split 0 0x0 1 8 (-86682027774671) box29675_2_gram11 box29675_2_gram18
private theorem box29675_2_gram10_checked : box29675_2_gram10.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box29675_2_gram10_run box29675_2_gram10_left_eq box29675_2_gram10_right_eq box29675_2_gram11_checked box29675_2_gram18_checked

def box29675_2_gram8 : Tree 12 := .split 0 0x0 0 8 (74683431918551) box29675_2_gram9 box29675_2_gram10
private theorem box29675_2_gram8_checked : box29675_2_gram8.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram7_left = true :=
  Tree.checkToFrom_split_eq box29675_2_gram8_run box29675_2_gram8_left_eq box29675_2_gram8_right_eq box29675_2_gram9_checked box29675_2_gram10_checked

private def box29675_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram7_right.bind (run row29675Orientation.signs 7 0x7184815454818154548181545481))).map Grid.toRows)
private def box29675_2_gram23_run0 : Option (Grid 12) := box29675_2_gram23_run0Rows.map Grid.ofRows
private theorem box29675_2_gram23_run0_eq : (box29675_2_gram7_right.bind (run row29675Orientation.signs 7 0x7184815454818154548181545481)) = box29675_2_gram23_run0 := by decide +kernel

private theorem box29675_2_gram23_run : box29675_2_gram7_right.bind (run row29675Orientation.signs 7 0x7184815454818154548181545481) = box29675_2_gram23_run0 :=
  box29675_2_gram23_run0_eq

private def box29675_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram23_run0 0 0 0 8 (74683431918551) false).map Grid.toRows)
private def box29675_2_gram23_left : Option (Grid 12) := box29675_2_gram23_leftRows.map Grid.ofRows
private theorem box29675_2_gram23_left_eq : splitChild? row29675Orientation.signs box29675_2_gram23_run0 0 0 0 8 (74683431918551) false = box29675_2_gram23_left := by decide +kernel

private def box29675_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram23_run0 0 0 0 8 (74683431918551) true).map Grid.toRows)
private def box29675_2_gram23_right : Option (Grid 12) := box29675_2_gram23_rightRows.map Grid.ofRows
private theorem box29675_2_gram23_right_eq : splitChild? row29675Orientation.signs box29675_2_gram23_run0 0 0 0 8 (74683431918551) true = box29675_2_gram23_right := by decide +kernel

private def box29675_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram23_left.bind (run row29675Orientation.signs 5 0x80728741718087408720))).map Grid.toRows)
private def box29675_2_gram24_run0 : Option (Grid 12) := box29675_2_gram24_run0Rows.map Grid.ofRows
private theorem box29675_2_gram24_run0_eq : (box29675_2_gram23_left.bind (run row29675Orientation.signs 5 0x80728741718087408720)) = box29675_2_gram24_run0 := by decide +kernel

private theorem box29675_2_gram24_run : box29675_2_gram23_left.bind (run row29675Orientation.signs 5 0x80728741718087408720) = box29675_2_gram24_run0 :=
  box29675_2_gram24_run0_eq

def box29675_2_gram24 : Tree 12 := .close 5 0x80728741718087408720
private theorem box29675_2_gram24_checked : box29675_2_gram24.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box29675_2_gram24_run (by decide +kernel)

private def box29675_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram23_right.bind (run row29675Orientation.signs 6 0xa0949081a470908340818310))).map Grid.toRows)
private def box29675_2_gram25_run0 : Option (Grid 12) := box29675_2_gram25_run0Rows.map Grid.ofRows
private theorem box29675_2_gram25_run0_eq : (box29675_2_gram23_right.bind (run row29675Orientation.signs 6 0xa0949081a470908340818310)) = box29675_2_gram25_run0 := by decide +kernel

private theorem box29675_2_gram25_run : box29675_2_gram23_right.bind (run row29675Orientation.signs 6 0xa0949081a470908340818310) = box29675_2_gram25_run0 :=
  box29675_2_gram25_run0_eq

def box29675_2_gram25 : Tree 12 := .close 6 0xa0949081a470908340818310
private theorem box29675_2_gram25_checked : box29675_2_gram25.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box29675_2_gram25_run (by decide +kernel)

def box29675_2_gram23 : Tree 12 := .split 7 0x7184815454818154548181545481 0 8 (74683431918551) box29675_2_gram24 box29675_2_gram25
private theorem box29675_2_gram23_checked : box29675_2_gram23.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram7_right = true :=
  Tree.checkToFrom_split_eq box29675_2_gram23_run box29675_2_gram23_left_eq box29675_2_gram23_right_eq box29675_2_gram24_checked box29675_2_gram25_checked

def box29675_2_gram7 : Tree 12 := .split 5 0xa8746082807287408720 1 8 (-63039195157743) box29675_2_gram8 box29675_2_gram23
theorem box29675_2_gram7_checked : box29675_2_gram7.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box29675_2_gram7_run box29675_2_gram7_left_eq box29675_2_gram7_right_eq box29675_2_gram8_checked box29675_2_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

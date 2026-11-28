module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box11.Bounds

/-! # Gram checks for row 12184 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12184_11_gram15_run : box12184_11_gram14_left.bind (run row12184Orientation.signs 0 0x0) = box12184_11_gram14_left :=
  run_from_zero row12184Orientation.signs 0 box12184_11_gram14_left

private def box12184_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram14_left 0 0 0 5 (162539828117554) false).map Grid.toRows)
private def box12184_11_gram15_left : Option (Grid 12) := box12184_11_gram15_leftRows.map Grid.ofRows
private theorem box12184_11_gram15_left_eq : splitChild? row12184Orientation.signs box12184_11_gram14_left 0 0 0 5 (162539828117554) false = box12184_11_gram15_left := by decide +kernel

private def box12184_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram14_left 0 0 0 5 (162539828117554) true).map Grid.toRows)
private def box12184_11_gram15_right : Option (Grid 12) := box12184_11_gram15_rightRows.map Grid.ofRows
private theorem box12184_11_gram15_right_eq : splitChild? row12184Orientation.signs box12184_11_gram14_left 0 0 0 5 (162539828117554) true = box12184_11_gram15_right := by decide +kernel

private theorem box12184_11_gram16_run : box12184_11_gram15_left.bind (run row12184Orientation.signs 0 0x0) = box12184_11_gram15_left :=
  run_from_zero row12184Orientation.signs 0 box12184_11_gram15_left

private def box12184_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram15_left 0 0 0 7 (74273345197498) false).map Grid.toRows)
private def box12184_11_gram16_left : Option (Grid 12) := box12184_11_gram16_leftRows.map Grid.ofRows
private theorem box12184_11_gram16_left_eq : splitChild? row12184Orientation.signs box12184_11_gram15_left 0 0 0 7 (74273345197498) false = box12184_11_gram16_left := by decide +kernel

private def box12184_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram15_left 0 0 0 7 (74273345197498) true).map Grid.toRows)
private def box12184_11_gram16_right : Option (Grid 12) := box12184_11_gram16_rightRows.map Grid.ofRows
private theorem box12184_11_gram16_right_eq : splitChild? row12184Orientation.signs box12184_11_gram15_left 0 0 0 7 (74273345197498) true = box12184_11_gram16_right := by decide +kernel

private def box12184_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram16_left.bind (run row12184Orientation.signs 6 0x857085b785a787a585708730))).map Grid.toRows)
private def box12184_11_gram17_run0 : Option (Grid 12) := box12184_11_gram17_run0Rows.map Grid.ofRows
private theorem box12184_11_gram17_run0_eq : (box12184_11_gram16_left.bind (run row12184Orientation.signs 6 0x857085b785a787a585708730)) = box12184_11_gram17_run0 := by decide +kernel

private theorem box12184_11_gram17_run : box12184_11_gram16_left.bind (run row12184Orientation.signs 6 0x857085b785a787a585708730) = box12184_11_gram17_run0 :=
  box12184_11_gram17_run0_eq

def box12184_11_gram17 : Tree 12 := .close 6 0x857085b785a787a585708730
private theorem box12184_11_gram17_checked : box12184_11_gram17.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box12184_11_gram17_run (by decide +kernel)

private def box12184_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram16_right.bind (run row12184Orientation.signs 2 0x21707250))).map Grid.toRows)
private def box12184_11_gram18_run0 : Option (Grid 12) := box12184_11_gram18_run0Rows.map Grid.ofRows
private theorem box12184_11_gram18_run0_eq : (box12184_11_gram16_right.bind (run row12184Orientation.signs 2 0x21707250)) = box12184_11_gram18_run0 := by decide +kernel

private theorem box12184_11_gram18_run : box12184_11_gram16_right.bind (run row12184Orientation.signs 2 0x21707250) = box12184_11_gram18_run0 :=
  box12184_11_gram18_run0_eq

private def box12184_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram18_run0 0 0 0 5 (139699185165478) false).map Grid.toRows)
private def box12184_11_gram18_left : Option (Grid 12) := box12184_11_gram18_leftRows.map Grid.ofRows
private theorem box12184_11_gram18_left_eq : splitChild? row12184Orientation.signs box12184_11_gram18_run0 0 0 0 5 (139699185165478) false = box12184_11_gram18_left := by decide +kernel

private def box12184_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram18_run0 0 0 0 5 (139699185165478) true).map Grid.toRows)
private def box12184_11_gram18_right : Option (Grid 12) := box12184_11_gram18_rightRows.map Grid.ofRows
private theorem box12184_11_gram18_right_eq : splitChild? row12184Orientation.signs box12184_11_gram18_run0 0 0 0 5 (139699185165478) true = box12184_11_gram18_right := by decide +kernel

private def box12184_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram18_left.bind (run row12184Orientation.signs 4 0x7530531051705120))).map Grid.toRows)
private def box12184_11_gram19_run0 : Option (Grid 12) := box12184_11_gram19_run0Rows.map Grid.ofRows
private theorem box12184_11_gram19_run0_eq : (box12184_11_gram18_left.bind (run row12184Orientation.signs 4 0x7530531051705120)) = box12184_11_gram19_run0 := by decide +kernel

private theorem box12184_11_gram19_run : box12184_11_gram18_left.bind (run row12184Orientation.signs 4 0x7530531051705120) = box12184_11_gram19_run0 :=
  box12184_11_gram19_run0_eq

def box12184_11_gram19 : Tree 12 := .close 4 0x7530531051705120
private theorem box12184_11_gram19_checked : box12184_11_gram19.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box12184_11_gram19_run (by decide +kernel)

private def box12184_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram18_right.bind (run row12184Orientation.signs 25 0x8073705350318750531085b751b7b18387b0b380517087308130713053b7b387b07570838173807387b0b075b0a5a075a052))).map Grid.toRows)
private def box12184_11_gram20_run0 : Option (Grid 12) := box12184_11_gram20_run0Rows.map Grid.ofRows
private theorem box12184_11_gram20_run0_eq : (box12184_11_gram18_right.bind (run row12184Orientation.signs 25 0x8073705350318750531085b751b7b18387b0b380517087308130713053b7b387b07570838173807387b0b075b0a5a075a052)) = box12184_11_gram20_run0 := by decide +kernel

private theorem box12184_11_gram20_run : box12184_11_gram18_right.bind (run row12184Orientation.signs 25 0x8073705350318750531085b751b7b18387b0b380517087308130713053b7b387b07570838173807387b0b075b0a5a075a052) = box12184_11_gram20_run0 :=
  box12184_11_gram20_run0_eq

def box12184_11_gram20 : Tree 12 := .close 25 0x8073705350318750531085b751b7b18387b0b380517087308130713053b7b387b07570838173807387b0b075b0a5a075a052
private theorem box12184_11_gram20_checked : box12184_11_gram20.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box12184_11_gram20_run (by decide +kernel)

def box12184_11_gram18 : Tree 12 := .split 2 0x21707250 0 5 (139699185165478) box12184_11_gram19 box12184_11_gram20
private theorem box12184_11_gram18_checked : box12184_11_gram18.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box12184_11_gram18_run box12184_11_gram18_left_eq box12184_11_gram18_right_eq box12184_11_gram19_checked box12184_11_gram20_checked

def box12184_11_gram16 : Tree 12 := .split 0 0x0 0 7 (74273345197498) box12184_11_gram17 box12184_11_gram18
private theorem box12184_11_gram16_checked : box12184_11_gram16.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box12184_11_gram16_run box12184_11_gram16_left_eq box12184_11_gram16_right_eq box12184_11_gram17_checked box12184_11_gram18_checked

private def box12184_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram15_right.bind (run row12184Orientation.signs 2 0xa0525120))).map Grid.toRows)
private def box12184_11_gram21_run0 : Option (Grid 12) := box12184_11_gram21_run0Rows.map Grid.ofRows
private theorem box12184_11_gram21_run0_eq : (box12184_11_gram15_right.bind (run row12184Orientation.signs 2 0xa0525120)) = box12184_11_gram21_run0 := by decide +kernel

private theorem box12184_11_gram21_run : box12184_11_gram15_right.bind (run row12184Orientation.signs 2 0xa0525120) = box12184_11_gram21_run0 :=
  box12184_11_gram21_run0_eq

private def box12184_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram21_run0 0 0 0 7 (74273345197498) false).map Grid.toRows)
private def box12184_11_gram21_left : Option (Grid 12) := box12184_11_gram21_leftRows.map Grid.ofRows
private theorem box12184_11_gram21_left_eq : splitChild? row12184Orientation.signs box12184_11_gram21_run0 0 0 0 7 (74273345197498) false = box12184_11_gram21_left := by decide +kernel

private def box12184_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram21_run0 0 0 0 7 (74273345197498) true).map Grid.toRows)
private def box12184_11_gram21_right : Option (Grid 12) := box12184_11_gram21_rightRows.map Grid.ofRows
private theorem box12184_11_gram21_right_eq : splitChild? row12184Orientation.signs box12184_11_gram21_run0 0 0 0 7 (74273345197498) true = box12184_11_gram21_right := by decide +kernel

private def box12184_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram21_left.bind (run row12184Orientation.signs 24 0x207550727052725050727052725072303210213050723270725072303210507272302130321021303210327021707230))).map Grid.toRows)
private def box12184_11_gram22_run0 : Option (Grid 12) := box12184_11_gram22_run0Rows.map Grid.ofRows
private theorem box12184_11_gram22_run0_eq : (box12184_11_gram21_left.bind (run row12184Orientation.signs 24 0x207550727052725050727052725072303210213050723270725072303210507272302130321021303210327021707230)) = box12184_11_gram22_run0 := by decide +kernel

private theorem box12184_11_gram22_run : box12184_11_gram21_left.bind (run row12184Orientation.signs 24 0x207550727052725050727052725072303210213050723270725072303210507272302130321021303210327021707230) = box12184_11_gram22_run0 :=
  box12184_11_gram22_run0_eq

def box12184_11_gram22 : Tree 12 := .close 24 0x207550727052725050727052725072303210213050723270725072303210507272302130321021303210327021707230
private theorem box12184_11_gram22_checked : box12184_11_gram22.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box12184_11_gram22_run (by decide +kernel)

private def box12184_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram21_right.bind (run row12184Orientation.signs 1 0x2170))).map Grid.toRows)
private def box12184_11_gram23_run0 : Option (Grid 12) := box12184_11_gram23_run0Rows.map Grid.ofRows
private theorem box12184_11_gram23_run0_eq : (box12184_11_gram21_right.bind (run row12184Orientation.signs 1 0x2170)) = box12184_11_gram23_run0 := by decide +kernel

private theorem box12184_11_gram23_run : box12184_11_gram21_right.bind (run row12184Orientation.signs 1 0x2170) = box12184_11_gram23_run0 :=
  box12184_11_gram23_run0_eq

private def box12184_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram23_run0 0 0 0 5 (185380471069630) false).map Grid.toRows)
private def box12184_11_gram23_left : Option (Grid 12) := box12184_11_gram23_leftRows.map Grid.ofRows
private theorem box12184_11_gram23_left_eq : splitChild? row12184Orientation.signs box12184_11_gram23_run0 0 0 0 5 (185380471069630) false = box12184_11_gram23_left := by decide +kernel

private def box12184_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram23_run0 0 0 0 5 (185380471069630) true).map Grid.toRows)
private def box12184_11_gram23_right : Option (Grid 12) := box12184_11_gram23_rightRows.map Grid.ofRows
private theorem box12184_11_gram23_right_eq : splitChild? row12184Orientation.signs box12184_11_gram23_run0 0 0 0 5 (185380471069630) true = box12184_11_gram23_right := by decide +kernel

private def box12184_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram23_left.bind (run row12184Orientation.signs 2 0xb0a5a075))).map Grid.toRows)
private def box12184_11_gram24_run0 : Option (Grid 12) := box12184_11_gram24_run0Rows.map Grid.ofRows
private theorem box12184_11_gram24_run0_eq : (box12184_11_gram23_left.bind (run row12184Orientation.signs 2 0xb0a5a075)) = box12184_11_gram24_run0 := by decide +kernel

private theorem box12184_11_gram24_run : box12184_11_gram23_left.bind (run row12184Orientation.signs 2 0xb0a5a075) = box12184_11_gram24_run0 :=
  box12184_11_gram24_run0_eq

private def box12184_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram24_run0 0 0 0 7 (96597973334866) false).map Grid.toRows)
private def box12184_11_gram24_left : Option (Grid 12) := box12184_11_gram24_leftRows.map Grid.ofRows
private theorem box12184_11_gram24_left_eq : splitChild? row12184Orientation.signs box12184_11_gram24_run0 0 0 0 7 (96597973334866) false = box12184_11_gram24_left := by decide +kernel

private def box12184_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram24_run0 0 0 0 7 (96597973334866) true).map Grid.toRows)
private def box12184_11_gram24_right : Option (Grid 12) := box12184_11_gram24_rightRows.map Grid.ofRows
private theorem box12184_11_gram24_right_eq : splitChild? row12184Orientation.signs box12184_11_gram24_run0 0 0 0 7 (96597973334866) true = box12184_11_gram24_right := by decide +kernel

private def box12184_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram24_left.bind (run row12184Orientation.signs 3 0x807387b0b075))).map Grid.toRows)
private def box12184_11_gram25_run0 : Option (Grid 12) := box12184_11_gram25_run0Rows.map Grid.ofRows
private theorem box12184_11_gram25_run0_eq : (box12184_11_gram24_left.bind (run row12184Orientation.signs 3 0x807387b0b075)) = box12184_11_gram25_run0 := by decide +kernel

private theorem box12184_11_gram25_run : box12184_11_gram24_left.bind (run row12184Orientation.signs 3 0x807387b0b075) = box12184_11_gram25_run0 :=
  box12184_11_gram25_run0_eq

def box12184_11_gram25 : Tree 12 := .close 3 0x807387b0b075
private theorem box12184_11_gram25_checked : box12184_11_gram25.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box12184_11_gram25_run (by decide +kernel)

private def box12184_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram24_right.bind (run row12184Orientation.signs 32 0x61a454a1a67164b06170607240b17251a1b751b7a675b18365323210b375b073b3a5b175b075817387b0637053703270217061205310b1a5b0a5a175b075a0756072437172515170217072507130))).map Grid.toRows)
private def box12184_11_gram26_run0 : Option (Grid 12) := box12184_11_gram26_run0Rows.map Grid.ofRows
private theorem box12184_11_gram26_run0_eq : (box12184_11_gram24_right.bind (run row12184Orientation.signs 32 0x61a454a1a67164b06170607240b17251a1b751b7a675b18365323210b375b073b3a5b175b075817387b0637053703270217061205310b1a5b0a5a175b075a0756072437172515170217072507130)) = box12184_11_gram26_run0 := by decide +kernel

private def box12184_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram26_run0.bind (run row12184Orientation.signs 7 0x61a454a1a67164b06170607240b1))).map Grid.toRows)
private def box12184_11_gram26_run32 : Option (Grid 12) := box12184_11_gram26_run32Rows.map Grid.ofRows
private theorem box12184_11_gram26_run32_eq : (box12184_11_gram26_run0.bind (run row12184Orientation.signs 7 0x61a454a1a67164b06170607240b1)) = box12184_11_gram26_run32 := by decide +kernel

private theorem box12184_11_gram26_run : box12184_11_gram24_right.bind (run row12184Orientation.signs 39 0x61a454a1a67164b06170607240b17251a1b751b7a675b18365323210b375b073b3a5b175b075817387b0637053703270217061205310b1a5b0a5a175b075a0756072437172515170217072507130) = box12184_11_gram26_run32 :=
  run_from_eq row12184Orientation.signs 32 7 0x61a454a1a67164b06170607240b17251a1b751b7a675b18365323210b375b073b3a5b175b075817387b0637053703270217061205310b1a5b0a5a175b075a0756072437172515170217072507130 box12184_11_gram26_run0_eq (box12184_11_gram26_run32_eq)

private def box12184_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram26_run32 0 0 0 5 (173960149593592) false).map Grid.toRows)
private def box12184_11_gram26_left : Option (Grid 12) := box12184_11_gram26_leftRows.map Grid.ofRows
private theorem box12184_11_gram26_left_eq : splitChild? row12184Orientation.signs box12184_11_gram26_run32 0 0 0 5 (173960149593592) false = box12184_11_gram26_left := by decide +kernel

private def box12184_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram26_run32 0 0 0 5 (173960149593592) true).map Grid.toRows)
private def box12184_11_gram26_right : Option (Grid 12) := box12184_11_gram26_rightRows.map Grid.ofRows
private theorem box12184_11_gram26_right_eq : splitChild? row12184Orientation.signs box12184_11_gram26_run32 0 0 0 5 (173960149593592) true = box12184_11_gram26_right := by decide +kernel

private def box12184_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram26_left.bind (run row12184Orientation.signs 27 0xb640649886a78496a675607240b1a6717261652187b086b084b064b06170217086b940b6b986b175b07561b46072725186b051702170))).map Grid.toRows)
private def box12184_11_gram27_run0 : Option (Grid 12) := box12184_11_gram27_run0Rows.map Grid.ofRows
private theorem box12184_11_gram27_run0_eq : (box12184_11_gram26_left.bind (run row12184Orientation.signs 27 0xb640649886a78496a675607240b1a6717261652187b086b084b064b06170217086b940b6b986b175b07561b46072725186b051702170)) = box12184_11_gram27_run0 := by decide +kernel

private theorem box12184_11_gram27_run : box12184_11_gram26_left.bind (run row12184Orientation.signs 27 0xb640649886a78496a675607240b1a6717261652187b086b084b064b06170217086b940b6b986b175b07561b46072725186b051702170) = box12184_11_gram27_run0 :=
  box12184_11_gram27_run0_eq

def box12184_11_gram27 : Tree 12 := .close 27 0xb640649886a78496a675607240b1a6717261652187b086b084b064b06170217086b940b6b986b175b07561b46072725186b051702170
private theorem box12184_11_gram27_checked : box12184_11_gram27.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram26_left = true :=
  Tree.checkToFrom_close_eq box12184_11_gram27_run (by decide +kernel)

private def box12184_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram26_right.bind (run row12184Orientation.signs 32 0x86b961b454a360727261435164b0217085b7b98661b454a3607240b17261435164b02170873086b9b98661b454a3b183807340b1435187b086b0b375b07554a3607243517251537021705120))).map Grid.toRows)
private def box12184_11_gram28_run0 : Option (Grid 12) := box12184_11_gram28_run0Rows.map Grid.ofRows
private theorem box12184_11_gram28_run0_eq : (box12184_11_gram26_right.bind (run row12184Orientation.signs 32 0x86b961b454a360727261435164b0217085b7b98661b454a3607240b17261435164b02170873086b9b98661b454a3b183807340b1435187b086b0b375b07554a3607243517251537021705120)) = box12184_11_gram28_run0 := by decide +kernel

private def box12184_11_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram28_run0.bind (run row12184Orientation.signs 6 0x86b961b454a3607272614351))).map Grid.toRows)
private def box12184_11_gram28_run32 : Option (Grid 12) := box12184_11_gram28_run32Rows.map Grid.ofRows
private theorem box12184_11_gram28_run32_eq : (box12184_11_gram28_run0.bind (run row12184Orientation.signs 6 0x86b961b454a3607272614351)) = box12184_11_gram28_run32 := by decide +kernel

private theorem box12184_11_gram28_run : box12184_11_gram26_right.bind (run row12184Orientation.signs 38 0x86b961b454a360727261435164b0217085b7b98661b454a3607240b17261435164b02170873086b9b98661b454a3b183807340b1435187b086b0b375b07554a3607243517251537021705120) = box12184_11_gram28_run32 :=
  run_from_eq row12184Orientation.signs 32 6 0x86b961b454a360727261435164b0217085b7b98661b454a3607240b17261435164b02170873086b9b98661b454a3b183807340b1435187b086b0b375b07554a3607243517251537021705120 box12184_11_gram28_run0_eq (box12184_11_gram28_run32_eq)

private def box12184_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram28_run32 0 0 0 7 (107760287403550) false).map Grid.toRows)
private def box12184_11_gram28_left : Option (Grid 12) := box12184_11_gram28_leftRows.map Grid.ofRows
private theorem box12184_11_gram28_left_eq : splitChild? row12184Orientation.signs box12184_11_gram28_run32 0 0 0 7 (107760287403550) false = box12184_11_gram28_left := by decide +kernel

private def box12184_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram28_run32 0 0 0 7 (107760287403550) true).map Grid.toRows)
private def box12184_11_gram28_right : Option (Grid 12) := box12184_11_gram28_rightRows.map Grid.ofRows
private theorem box12184_11_gram28_right_eq : splitChild? row12184Orientation.signs box12184_11_gram28_run32 0 0 0 7 (107760287403550) true = box12184_11_gram28_right := by decide +kernel

private def box12184_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram28_left.bind (run row12184Orientation.signs 32 0x65405410649886a784a740b68496a8b5b675a6758675b07554a37083607240b18571657160717261745143517251652187b064b05370b1708170617051702170725087307130))).map Grid.toRows)
private def box12184_11_gram29_run0 : Option (Grid 12) := box12184_11_gram29_run0Rows.map Grid.ofRows
private theorem box12184_11_gram29_run0_eq : (box12184_11_gram28_left.bind (run row12184Orientation.signs 32 0x65405410649886a784a740b68496a8b5b675a6758675b07554a37083607240b18571657160717261745143517251652187b064b05370b1708170617051702170725087307130)) = box12184_11_gram29_run0 := by decide +kernel

private def box12184_11_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram29_run0.bind (run row12184Orientation.signs 3 0x654054106498))).map Grid.toRows)
private def box12184_11_gram29_run32 : Option (Grid 12) := box12184_11_gram29_run32Rows.map Grid.ofRows
private theorem box12184_11_gram29_run32_eq : (box12184_11_gram29_run0.bind (run row12184Orientation.signs 3 0x654054106498)) = box12184_11_gram29_run32 := by decide +kernel

private theorem box12184_11_gram29_run : box12184_11_gram28_left.bind (run row12184Orientation.signs 35 0x65405410649886a784a740b68496a8b5b675a6758675b07554a37083607240b18571657160717261745143517251652187b064b05370b1708170617051702170725087307130) = box12184_11_gram29_run32 :=
  run_from_eq row12184Orientation.signs 32 3 0x65405410649886a784a740b68496a8b5b675a6758675b07554a37083607240b18571657160717261745143517251652187b064b05370b1708170617051702170725087307130 box12184_11_gram29_run0_eq (box12184_11_gram29_run32_eq)

def box12184_11_gram29 : Tree 12 := .close 35 0x65405410649886a784a740b68496a8b5b675a6758675b07554a37083607240b18571657160717261745143517251652187b064b05370b1708170617051702170725087307130
private theorem box12184_11_gram29_checked : box12184_11_gram29.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box12184_11_gram29_run (by decide +kernel)

private def box12184_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram28_right.bind (run row12184Orientation.signs 18 0x6498849686b084b064b0b6a740b6a675b0756072a6717261725165216170517021707130))).map Grid.toRows)
private def box12184_11_gram30_run0 : Option (Grid 12) := box12184_11_gram30_run0Rows.map Grid.ofRows
private theorem box12184_11_gram30_run0_eq : (box12184_11_gram28_right.bind (run row12184Orientation.signs 18 0x6498849686b084b064b0b6a740b6a675b0756072a6717261725165216170517021707130)) = box12184_11_gram30_run0 := by decide +kernel

private theorem box12184_11_gram30_run : box12184_11_gram28_right.bind (run row12184Orientation.signs 18 0x6498849686b084b064b0b6a740b6a675b0756072a6717261725165216170517021707130) = box12184_11_gram30_run0 :=
  box12184_11_gram30_run0_eq

def box12184_11_gram30 : Tree 12 := .close 18 0x6498849686b084b064b0b6a740b6a675b0756072a6717261725165216170517021707130
private theorem box12184_11_gram30_checked : box12184_11_gram30.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box12184_11_gram30_run (by decide +kernel)

def box12184_11_gram28 : Tree 12 := .split 38 0x86b961b454a360727261435164b0217085b7b98661b454a3607240b17261435164b02170873086b9b98661b454a3b183807340b1435187b086b0b375b07554a3607243517251537021705120 0 7 (107760287403550) box12184_11_gram29 box12184_11_gram30
private theorem box12184_11_gram28_checked : box12184_11_gram28.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram26_right = true :=
  Tree.checkToFrom_split_eq box12184_11_gram28_run box12184_11_gram28_left_eq box12184_11_gram28_right_eq box12184_11_gram29_checked box12184_11_gram30_checked

def box12184_11_gram26 : Tree 12 := .split 39 0x61a454a1a67164b06170607240b17251a1b751b7a675b18365323210b375b073b3a5b175b075817387b0637053703270217061205310b1a5b0a5a175b075a0756072437172515170217072507130 0 5 (173960149593592) box12184_11_gram27 box12184_11_gram28
private theorem box12184_11_gram26_checked : box12184_11_gram26.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box12184_11_gram26_run box12184_11_gram26_left_eq box12184_11_gram26_right_eq box12184_11_gram27_checked box12184_11_gram28_checked

def box12184_11_gram24 : Tree 12 := .split 2 0xb0a5a075 0 7 (96597973334866) box12184_11_gram25 box12184_11_gram26
private theorem box12184_11_gram24_checked : box12184_11_gram24.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box12184_11_gram24_run box12184_11_gram24_left_eq box12184_11_gram24_right_eq box12184_11_gram25_checked box12184_11_gram26_checked

private def box12184_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram23_right.bind (run row12184Orientation.signs 3 0x612060525120))).map Grid.toRows)
private def box12184_11_gram31_run0 : Option (Grid 12) := box12184_11_gram31_run0Rows.map Grid.ofRows
private theorem box12184_11_gram31_run0_eq : (box12184_11_gram23_right.bind (run row12184Orientation.signs 3 0x612060525120)) = box12184_11_gram31_run0 := by decide +kernel

private theorem box12184_11_gram31_run : box12184_11_gram23_right.bind (run row12184Orientation.signs 3 0x612060525120) = box12184_11_gram31_run0 :=
  box12184_11_gram31_run0_eq

private def box12184_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram31_run0 0 0 0 7 (96597973334866) false).map Grid.toRows)
private def box12184_11_gram31_left : Option (Grid 12) := box12184_11_gram31_leftRows.map Grid.ofRows
private theorem box12184_11_gram31_left_eq : splitChild? row12184Orientation.signs box12184_11_gram31_run0 0 0 0 7 (96597973334866) false = box12184_11_gram31_left := by decide +kernel

private def box12184_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram31_run0 0 0 0 7 (96597973334866) true).map Grid.toRows)
private def box12184_11_gram31_right : Option (Grid 12) := box12184_11_gram31_rightRows.map Grid.ofRows
private theorem box12184_11_gram31_right_eq : splitChild? row12184Orientation.signs box12184_11_gram31_run0 0 0 0 7 (96597973334866) true = box12184_11_gram31_right := by decide +kernel

private def box12184_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram31_left.bind (run row12184Orientation.signs 32 0x321085b721708730723032106375807363726532435187b02170723053203210b075637254a14371217072303210a1b7b0a56375b175a075a05274b132702170723053103210b1a5a275b175a17572515170217072307130))).map Grid.toRows)
private def box12184_11_gram32_run0 : Option (Grid 12) := box12184_11_gram32_run0Rows.map Grid.ofRows
private theorem box12184_11_gram32_run0_eq : (box12184_11_gram31_left.bind (run row12184Orientation.signs 32 0x321085b721708730723032106375807363726532435187b02170723053203210b075637254a14371217072303210a1b7b0a56375b175a075a05274b132702170723053103210b1a5a275b175a17572515170217072307130)) = box12184_11_gram32_run0 := by decide +kernel

private def box12184_11_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram32_run0.bind (run row12184Orientation.signs 12 0x321085b721708730723032106375807363726532435187b0))).map Grid.toRows)
private def box12184_11_gram32_run32 : Option (Grid 12) := box12184_11_gram32_run32Rows.map Grid.ofRows
private theorem box12184_11_gram32_run32_eq : (box12184_11_gram32_run0.bind (run row12184Orientation.signs 12 0x321085b721708730723032106375807363726532435187b0)) = box12184_11_gram32_run32 := by decide +kernel

private theorem box12184_11_gram32_run : box12184_11_gram31_left.bind (run row12184Orientation.signs 44 0x321085b721708730723032106375807363726532435187b02170723053203210b075637254a14371217072303210a1b7b0a56375b175a075a05274b132702170723053103210b1a5a275b175a17572515170217072307130) = box12184_11_gram32_run32 :=
  run_from_eq row12184Orientation.signs 32 12 0x321085b721708730723032106375807363726532435187b02170723053203210b075637254a14371217072303210a1b7b0a56375b175a075a05274b132702170723053103210b1a5a275b175a17572515170217072307130 box12184_11_gram32_run0_eq (box12184_11_gram32_run32_eq)

private def box12184_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram32_run32 0 0 0 5 (196800792545668) false).map Grid.toRows)
private def box12184_11_gram32_left : Option (Grid 12) := box12184_11_gram32_leftRows.map Grid.ofRows
private theorem box12184_11_gram32_left_eq : splitChild? row12184Orientation.signs box12184_11_gram32_run32 0 0 0 5 (196800792545668) false = box12184_11_gram32_left := by decide +kernel

private def box12184_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram32_run32 0 0 0 5 (196800792545668) true).map Grid.toRows)
private def box12184_11_gram32_right : Option (Grid 12) := box12184_11_gram32_rightRows.map Grid.ofRows
private theorem box12184_11_gram32_right_eq : splitChild? row12184Orientation.signs box12184_11_gram32_run32 0 0 0 5 (196800792545668) true = box12184_11_gram32_right := by decide +kernel

private def box12184_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram32_left.bind (run row12184Orientation.signs 26 0x649886a784a78496a8b5a6758571745187b064b0867087508730713085b7b07560b454a370836072435172514031532151708750))).map Grid.toRows)
private def box12184_11_gram33_run0 : Option (Grid 12) := box12184_11_gram33_run0Rows.map Grid.ofRows
private theorem box12184_11_gram33_run0_eq : (box12184_11_gram32_left.bind (run row12184Orientation.signs 26 0x649886a784a78496a8b5a6758571745187b064b0867087508730713085b7b07560b454a370836072435172514031532151708750)) = box12184_11_gram33_run0 := by decide +kernel

private theorem box12184_11_gram33_run : box12184_11_gram32_left.bind (run row12184Orientation.signs 26 0x649886a784a78496a8b5a6758571745187b064b0867087508730713085b7b07560b454a370836072435172514031532151708750) = box12184_11_gram33_run0 :=
  box12184_11_gram33_run0_eq

def box12184_11_gram33 : Tree 12 := .close 26 0x649886a784a78496a8b5a6758571745187b064b0867087508730713085b7b07560b454a370836072435172514031532151708750
private theorem box12184_11_gram33_checked : box12184_11_gram33.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box12184_11_gram33_run (by decide +kernel)

private def box12184_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram32_right.bind (run row12184Orientation.signs 32 0x5172516261526571726165212170617561a46572726164b0b6a7a67561a460726532403164b0217072303210b6a7a67563756532a6714351403132706170217053106375a175b07554a3607265324351725153205120))).map Grid.toRows)
private def box12184_11_gram34_run0 : Option (Grid 12) := box12184_11_gram34_run0Rows.map Grid.ofRows
private theorem box12184_11_gram34_run0_eq : (box12184_11_gram32_right.bind (run row12184Orientation.signs 32 0x5172516261526571726165212170617561a46572726164b0b6a7a67561a460726532403164b0217072303210b6a7a67563756532a6714351403132706170217053106375a175b07554a3607265324351725153205120)) = box12184_11_gram34_run0 := by decide +kernel

private def box12184_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram34_run0.bind (run row12184Orientation.signs 11 0x5172516261526571726165212170617561a465727261))).map Grid.toRows)
private def box12184_11_gram34_run32 : Option (Grid 12) := box12184_11_gram34_run32Rows.map Grid.ofRows
private theorem box12184_11_gram34_run32_eq : (box12184_11_gram34_run0.bind (run row12184Orientation.signs 11 0x5172516261526571726165212170617561a465727261)) = box12184_11_gram34_run32 := by decide +kernel

private theorem box12184_11_gram34_run : box12184_11_gram32_right.bind (run row12184Orientation.signs 43 0x5172516261526571726165212170617561a46572726164b0b6a7a67561a460726532403164b0217072303210b6a7a67563756532a6714351403132706170217053106375a175b07554a3607265324351725153205120) = box12184_11_gram34_run32 :=
  run_from_eq row12184Orientation.signs 32 11 0x5172516261526571726165212170617561a46572726164b0b6a7a67561a460726532403164b0217072303210b6a7a67563756532a6714351403132706170217053106375a175b07554a3607265324351725153205120 box12184_11_gram34_run0_eq (box12184_11_gram34_run32_eq)

def box12184_11_gram34 : Tree 12 := .close 43 0x5172516261526571726165212170617561a46572726164b0b6a7a67561a460726532403164b0217072303210b6a7a67563756532a6714351403132706170217053106375a175b07554a3607265324351725153205120
private theorem box12184_11_gram34_checked : box12184_11_gram34.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box12184_11_gram34_run (by decide +kernel)

def box12184_11_gram32 : Tree 12 := .split 44 0x321085b721708730723032106375807363726532435187b02170723053203210b075637254a14371217072303210a1b7b0a56375b175a075a05274b132702170723053103210b1a5a275b175a17572515170217072307130 0 5 (196800792545668) box12184_11_gram33 box12184_11_gram34
private theorem box12184_11_gram32_checked : box12184_11_gram32.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box12184_11_gram32_run box12184_11_gram32_left_eq box12184_11_gram32_right_eq box12184_11_gram33_checked box12184_11_gram34_checked

private def box12184_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram31_right.bind (run row12184Orientation.signs 3 0xa052a0757130))).map Grid.toRows)
private def box12184_11_gram35_run0 : Option (Grid 12) := box12184_11_gram35_run0Rows.map Grid.ofRows
private theorem box12184_11_gram35_run0_eq : (box12184_11_gram31_right.bind (run row12184Orientation.signs 3 0xa052a0757130)) = box12184_11_gram35_run0 := by decide +kernel

private theorem box12184_11_gram35_run : box12184_11_gram31_right.bind (run row12184Orientation.signs 3 0xa052a0757130) = box12184_11_gram35_run0 :=
  box12184_11_gram35_run0_eq

private def box12184_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram35_run0 0 0 0 5 (196800792545668) false).map Grid.toRows)
private def box12184_11_gram35_left : Option (Grid 12) := box12184_11_gram35_leftRows.map Grid.ofRows
private theorem box12184_11_gram35_left_eq : splitChild? row12184Orientation.signs box12184_11_gram35_run0 0 0 0 5 (196800792545668) false = box12184_11_gram35_left := by decide +kernel

private def box12184_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram35_run0 0 0 0 5 (196800792545668) true).map Grid.toRows)
private def box12184_11_gram35_right : Option (Grid 12) := box12184_11_gram35_rightRows.map Grid.ofRows
private theorem box12184_11_gram35_right_eq : splitChild? row12184Orientation.signs box12184_11_gram35_run0 0 0 0 5 (196800792545668) true = box12184_11_gram35_right := by decide +kernel

private def box12184_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram35_left.bind (run row12184Orientation.signs 20 0x6052653240a187b06370a1b76375b1753210b3a5b1a5b0a5a175a075537032705170217072505310))).map Grid.toRows)
private def box12184_11_gram36_run0 : Option (Grid 12) := box12184_11_gram36_run0Rows.map Grid.ofRows
private theorem box12184_11_gram36_run0_eq : (box12184_11_gram35_left.bind (run row12184Orientation.signs 20 0x6052653240a187b06370a1b76375b1753210b3a5b1a5b0a5a175a075537032705170217072505310)) = box12184_11_gram36_run0 := by decide +kernel

private theorem box12184_11_gram36_run : box12184_11_gram35_left.bind (run row12184Orientation.signs 20 0x6052653240a187b06370a1b76375b1753210b3a5b1a5b0a5a175a075537032705170217072505310) = box12184_11_gram36_run0 :=
  box12184_11_gram36_run0_eq

private def box12184_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram36_run0 0 0 0 7 (107760287403550) false).map Grid.toRows)
private def box12184_11_gram36_left : Option (Grid 12) := box12184_11_gram36_leftRows.map Grid.ofRows
private theorem box12184_11_gram36_left_eq : splitChild? row12184Orientation.signs box12184_11_gram36_run0 0 0 0 7 (107760287403550) false = box12184_11_gram36_left := by decide +kernel

private def box12184_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram36_run0 0 0 0 7 (107760287403550) true).map Grid.toRows)
private def box12184_11_gram36_right : Option (Grid 12) := box12184_11_gram36_rightRows.map Grid.ofRows
private theorem box12184_11_gram36_right_eq : splitChild? row12184Orientation.signs box12184_11_gram36_run0 0 0 0 7 (107760287403550) true = box12184_11_gram36_right := by decide +kernel

private def box12184_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram36_left.bind (run row12184Orientation.signs 32 0x649886a78496a675652164b084a08670617021708730a8b7b6a740b6a67560b461a480736072653240a1a671725187b064b0637032706170217087303210a1b7a6756375b175b075a075807360727251517021707130))).map Grid.toRows)
private def box12184_11_gram37_run0 : Option (Grid 12) := box12184_11_gram37_run0Rows.map Grid.ofRows
private theorem box12184_11_gram37_run0_eq : (box12184_11_gram36_left.bind (run row12184Orientation.signs 32 0x649886a78496a675652164b084a08670617021708730a8b7b6a740b6a67560b461a480736072653240a1a671725187b064b0637032706170217087303210a1b7a6756375b175b075a075807360727251517021707130)) = box12184_11_gram37_run0 := by decide +kernel

private def box12184_11_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram37_run0.bind (run row12184Orientation.signs 11 0x649886a78496a675652164b084a08670617021708730))).map Grid.toRows)
private def box12184_11_gram37_run32 : Option (Grid 12) := box12184_11_gram37_run32Rows.map Grid.ofRows
private theorem box12184_11_gram37_run32_eq : (box12184_11_gram37_run0.bind (run row12184Orientation.signs 11 0x649886a78496a675652164b084a08670617021708730)) = box12184_11_gram37_run32 := by decide +kernel

private theorem box12184_11_gram37_run : box12184_11_gram36_left.bind (run row12184Orientation.signs 43 0x649886a78496a675652164b084a08670617021708730a8b7b6a740b6a67560b461a480736072653240a1a671725187b064b0637032706170217087303210a1b7a6756375b175b075a075807360727251517021707130) = box12184_11_gram37_run32 :=
  run_from_eq row12184Orientation.signs 32 11 0x649886a78496a675652164b084a08670617021708730a8b7b6a740b6a67560b461a480736072653240a1a671725187b064b0637032706170217087303210a1b7a6756375b175b075a075807360727251517021707130 box12184_11_gram37_run0_eq (box12184_11_gram37_run32_eq)

def box12184_11_gram37 : Tree 12 := .close 43 0x649886a78496a675652164b084a08670617021708730a8b7b6a740b6a67560b461a480736072653240a1a671725187b064b0637032706170217087303210a1b7a6756375b175b075a075807360727251517021707130
private theorem box12184_11_gram37_checked : box12184_11_gram37.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box12184_11_gram37_run (by decide +kernel)

private def box12184_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram36_right.bind (run row12184Orientation.signs 32 0xa643a641432142a03270649886a742b684964276b2a5a6756375a275a175617561a465725172726186b084b074b064b02170431086b9b6a740b6b986a67561a460527261652186b064b061702170b6a7a67561a4605240a17261652164b0a1b7b6a7a67561b461a4b18380736052653240a187b0a6b064b063706170a2503210a1b7a675b3756375b175b075a07560756052653263705370327081705170217072507130))).map Grid.toRows)
private def box12184_11_gram38_run0 : Option (Grid 12) := box12184_11_gram38_run0Rows.map Grid.ofRows
private theorem box12184_11_gram38_run0_eq : (box12184_11_gram36_right.bind (run row12184Orientation.signs 32 0xa643a641432142a03270649886a742b684964276b2a5a6756375a275a175617561a465725172726186b084b074b064b02170431086b9b6a740b6b986a67561a460527261652186b064b061702170b6a7a67561a4605240a17261652164b0a1b7b6a7a67561b461a4b18380736052653240a187b0a6b064b063706170a2503210a1b7a675b3756375b175b075a07560756052653263705370327081705170217072507130)) = box12184_11_gram38_run0 := by decide +kernel

private def box12184_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram38_run0.bind (run row12184Orientation.signs 32 0xa643a641432142a03270649886a742b684964276b2a5a6756375a275a175617561a465725172726186b084b074b064b02170431086b9b6a740b6b986a67561a460527261652186b064b061702170b6a7a67561a4605240a17261652164b0a1b7b6a7a675))).map Grid.toRows)
private def box12184_11_gram38_run32 : Option (Grid 12) := box12184_11_gram38_run32Rows.map Grid.ofRows
private theorem box12184_11_gram38_run32_eq : (box12184_11_gram38_run0.bind (run row12184Orientation.signs 32 0xa643a641432142a03270649886a742b684964276b2a5a6756375a275a175617561a465725172726186b084b074b064b02170431086b9b6a740b6b986a67561a460527261652186b064b061702170b6a7a67561a4605240a17261652164b0a1b7b6a7a675)) = box12184_11_gram38_run32 := by decide +kernel

private def box12184_11_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram38_run32.bind (run row12184Orientation.signs 18 0xa643a641432142a03270649886a742b684964276b2a5a6756375a275a175617561a46572))).map Grid.toRows)
private def box12184_11_gram38_run64 : Option (Grid 12) := box12184_11_gram38_run64Rows.map Grid.ofRows
private theorem box12184_11_gram38_run64_eq : (box12184_11_gram38_run32.bind (run row12184Orientation.signs 18 0xa643a641432142a03270649886a742b684964276b2a5a6756375a275a175617561a46572)) = box12184_11_gram38_run64 := by decide +kernel

private theorem box12184_11_gram38_run : box12184_11_gram36_right.bind (run row12184Orientation.signs 82 0xa643a641432142a03270649886a742b684964276b2a5a6756375a275a175617561a465725172726186b084b074b064b02170431086b9b6a740b6b986a67561a460527261652186b064b061702170b6a7a67561a4605240a17261652164b0a1b7b6a7a67561b461a4b18380736052653240a187b0a6b064b063706170a2503210a1b7a675b3756375b175b075a07560756052653263705370327081705170217072507130) = box12184_11_gram38_run64 :=
  run_from_eq row12184Orientation.signs 32 50 0xa643a641432142a03270649886a742b684964276b2a5a6756375a275a175617561a465725172726186b084b074b064b02170431086b9b6a740b6b986a67561a460527261652186b064b061702170b6a7a67561a4605240a17261652164b0a1b7b6a7a67561b461a4b18380736052653240a187b0a6b064b063706170a2503210a1b7a675b3756375b175b075a07560756052653263705370327081705170217072507130 box12184_11_gram38_run0_eq (run_from_eq row12184Orientation.signs 32 18 0xa643a641432142a03270649886a742b684964276b2a5a6756375a275a175617561a465725172726186b084b074b064b02170431086b9b6a740b6b986a67561a460527261652186b064b061702170b6a7a67561a4605240a17261652164b0a1b7b6a7a675 box12184_11_gram38_run32_eq (box12184_11_gram38_run64_eq))

def box12184_11_gram38 : Tree 12 := .close 82 0xa643a641432142a03270649886a742b684964276b2a5a6756375a275a175617561a465725172726186b084b074b064b02170431086b9b6a740b6b986a67561a460527261652186b064b061702170b6a7a67561a4605240a17261652164b0a1b7b6a7a67561b461a4b18380736052653240a187b0a6b064b063706170a2503210a1b7a675b3756375b175b075a07560756052653263705370327081705170217072507130
private theorem box12184_11_gram38_checked : box12184_11_gram38.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box12184_11_gram38_run (by decide +kernel)

def box12184_11_gram36 : Tree 12 := .split 20 0x6052653240a187b06370a1b76375b1753210b3a5b1a5b0a5a175a075537032705170217072505310 0 7 (107760287403550) box12184_11_gram37 box12184_11_gram38
private theorem box12184_11_gram36_checked : box12184_11_gram36.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box12184_11_gram36_run box12184_11_gram36_left_eq box12184_11_gram36_right_eq box12184_11_gram37_checked box12184_11_gram38_checked

private def box12184_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram35_right.bind (run row12184Orientation.signs 18 0xb1a2b1808170a250a183817387b06375b0755310b0a5a075b265a0522170a25072505120))).map Grid.toRows)
private def box12184_11_gram39_run0 : Option (Grid 12) := box12184_11_gram39_run0Rows.map Grid.ofRows
private theorem box12184_11_gram39_run0_eq : (box12184_11_gram35_right.bind (run row12184Orientation.signs 18 0xb1a2b1808170a250a183817387b06375b0755310b0a5a075b265a0522170a25072505120)) = box12184_11_gram39_run0 := by decide +kernel

private theorem box12184_11_gram39_run : box12184_11_gram35_right.bind (run row12184Orientation.signs 18 0xb1a2b1808170a250a183817387b06375b0755310b0a5a075b265a0522170a25072505120) = box12184_11_gram39_run0 :=
  box12184_11_gram39_run0_eq

private def box12184_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram39_run0 0 0 0 7 (107760287403550) false).map Grid.toRows)
private def box12184_11_gram39_left : Option (Grid 12) := box12184_11_gram39_leftRows.map Grid.ofRows
private theorem box12184_11_gram39_left_eq : splitChild? row12184Orientation.signs box12184_11_gram39_run0 0 0 0 7 (107760287403550) false = box12184_11_gram39_left := by decide +kernel

private def box12184_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram39_run0 0 0 0 7 (107760287403550) true).map Grid.toRows)
private def box12184_11_gram39_right : Option (Grid 12) := box12184_11_gram39_rightRows.map Grid.ofRows
private theorem box12184_11_gram39_right_eq : splitChild? row12184Orientation.signs box12184_11_gram39_run0 0 0 0 7 (107760287403550) true = box12184_11_gram39_right := by decide +kernel

private def box12184_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram39_left.bind (run row12184Orientation.signs 29 0x605265716071652161a464b0b6a7a6756052653240a1a671637061703210a1b76375b175b075a075605265326370537032705170217072507130))).map Grid.toRows)
private def box12184_11_gram40_run0 : Option (Grid 12) := box12184_11_gram40_run0Rows.map Grid.ofRows
private theorem box12184_11_gram40_run0_eq : (box12184_11_gram39_left.bind (run row12184Orientation.signs 29 0x605265716071652161a464b0b6a7a6756052653240a1a671637061703210a1b76375b175b075a075605265326370537032705170217072507130)) = box12184_11_gram40_run0 := by decide +kernel

private theorem box12184_11_gram40_run : box12184_11_gram39_left.bind (run row12184Orientation.signs 29 0x605265716071652161a464b0b6a7a6756052653240a1a671637061703210a1b76375b175b075a075605265326370537032705170217072507130) = box12184_11_gram40_run0 :=
  box12184_11_gram40_run0_eq

def box12184_11_gram40 : Tree 12 := .close 29 0x605265716071652161a464b0b6a7a6756052653240a1a671637061703210a1b76375b175b075a075605265326370537032705170217072507130
private theorem box12184_11_gram40_checked : box12184_11_gram40.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box12184_11_gram40_run (by decide +kernel)

private def box12184_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram39_right.bind (run row12184Orientation.signs 32 0x7210217672b5b2a5b275a27561a4b271726164b0a67561a46052653240a164b06370b6a7a6756375a0526052653240a1a6b06370537061705310a1b76375b175b075a075607560526570537032705170217072507130))).map Grid.toRows)
private def box12184_11_gram41_run0 : Option (Grid 12) := box12184_11_gram41_run0Rows.map Grid.ofRows
private theorem box12184_11_gram41_run0_eq : (box12184_11_gram39_right.bind (run row12184Orientation.signs 32 0x7210217672b5b2a5b275a27561a4b271726164b0a67561a46052653240a164b06370b6a7a6756375a0526052653240a1a6b06370537061705310a1b76375b175b075a075607560526570537032705170217072507130)) = box12184_11_gram41_run0 := by decide +kernel

private def box12184_11_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram41_run0.bind (run row12184Orientation.signs 11 0x7210217672b5b2a5b275a27561a4b271726164b0a675))).map Grid.toRows)
private def box12184_11_gram41_run32 : Option (Grid 12) := box12184_11_gram41_run32Rows.map Grid.ofRows
private theorem box12184_11_gram41_run32_eq : (box12184_11_gram41_run0.bind (run row12184Orientation.signs 11 0x7210217672b5b2a5b275a27561a4b271726164b0a675)) = box12184_11_gram41_run32 := by decide +kernel

private theorem box12184_11_gram41_run : box12184_11_gram39_right.bind (run row12184Orientation.signs 43 0x7210217672b5b2a5b275a27561a4b271726164b0a67561a46052653240a164b06370b6a7a6756375a0526052653240a1a6b06370537061705310a1b76375b175b075a075607560526570537032705170217072507130) = box12184_11_gram41_run32 :=
  run_from_eq row12184Orientation.signs 32 11 0x7210217672b5b2a5b275a27561a4b271726164b0a67561a46052653240a164b06370b6a7a6756375a0526052653240a1a6b06370537061705310a1b76375b175b075a075607560526570537032705170217072507130 box12184_11_gram41_run0_eq (box12184_11_gram41_run32_eq)

def box12184_11_gram41 : Tree 12 := .close 43 0x7210217672b5b2a5b275a27561a4b271726164b0a67561a46052653240a164b06370b6a7a6756375a0526052653240a1a6b06370537061705310a1b76375b175b075a075607560526570537032705170217072507130
private theorem box12184_11_gram41_checked : box12184_11_gram41.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram39_right = true :=
  Tree.checkToFrom_close_eq box12184_11_gram41_run (by decide +kernel)

def box12184_11_gram39 : Tree 12 := .split 18 0xb1a2b1808170a250a183817387b06375b0755310b0a5a075b265a0522170a25072505120 0 7 (107760287403550) box12184_11_gram40 box12184_11_gram41
private theorem box12184_11_gram39_checked : box12184_11_gram39.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram35_right = true :=
  Tree.checkToFrom_split_eq box12184_11_gram39_run box12184_11_gram39_left_eq box12184_11_gram39_right_eq box12184_11_gram40_checked box12184_11_gram41_checked

def box12184_11_gram35 : Tree 12 := .split 3 0xa052a0757130 0 5 (196800792545668) box12184_11_gram36 box12184_11_gram39
private theorem box12184_11_gram35_checked : box12184_11_gram35.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram31_right = true :=
  Tree.checkToFrom_split_eq box12184_11_gram35_run box12184_11_gram35_left_eq box12184_11_gram35_right_eq box12184_11_gram36_checked box12184_11_gram39_checked

def box12184_11_gram31 : Tree 12 := .split 3 0x612060525120 0 7 (96597973334866) box12184_11_gram32 box12184_11_gram35
private theorem box12184_11_gram31_checked : box12184_11_gram31.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box12184_11_gram31_run box12184_11_gram31_left_eq box12184_11_gram31_right_eq box12184_11_gram32_checked box12184_11_gram35_checked

def box12184_11_gram23 : Tree 12 := .split 1 0x2170 0 5 (185380471069630) box12184_11_gram24 box12184_11_gram31
private theorem box12184_11_gram23_checked : box12184_11_gram23.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box12184_11_gram23_run box12184_11_gram23_left_eq box12184_11_gram23_right_eq box12184_11_gram24_checked box12184_11_gram31_checked

def box12184_11_gram21 : Tree 12 := .split 2 0xa0525120 0 7 (74273345197498) box12184_11_gram22 box12184_11_gram23
private theorem box12184_11_gram21_checked : box12184_11_gram21.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box12184_11_gram21_run box12184_11_gram21_left_eq box12184_11_gram21_right_eq box12184_11_gram22_checked box12184_11_gram23_checked

def box12184_11_gram15 : Tree 12 := .split 0 0x0 0 5 (162539828117554) box12184_11_gram16 box12184_11_gram21
theorem box12184_11_gram15_checked : box12184_11_gram15.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box12184_11_gram15_run box12184_11_gram15_left_eq box12184_11_gram15_right_eq box12184_11_gram16_checked box12184_11_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

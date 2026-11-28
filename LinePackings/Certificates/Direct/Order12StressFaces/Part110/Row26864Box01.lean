module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26864 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26864_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26864Pattern row26864Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box26864_1_start : Option (Grid 12) := box26864_1_startRows.map Grid.ofRows
private theorem box26864_1_start_eq : (some (angleStart row26864Pattern row26864Cuts (204157319045446, 204526754952379))) = box26864_1_start := by decide +kernel

private def box26864_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_1_start.bind (run row26864Orientation.signs 13 0x428382302130321042972130321074a9a1849043804380412130))).map Grid.toRows)
private def box26864_1_gram0_run0 : Option (Grid 12) := box26864_1_gram0_run0Rows.map Grid.ofRows
private theorem box26864_1_gram0_run0_eq : (box26864_1_start.bind (run row26864Orientation.signs 13 0x428382302130321042972130321074a9a1849043804380412130)) = box26864_1_gram0_run0 := by decide +kernel

private theorem box26864_1_gram0_run : box26864_1_start.bind (run row26864Orientation.signs 13 0x428382302130321042972130321074a9a1849043804380412130) = box26864_1_gram0_run0 :=
  box26864_1_gram0_run0_eq

private def box26864_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_1_gram0_run0 0 0 1 7 (-35215412121986) false).map Grid.toRows)
private def box26864_1_gram0_left : Option (Grid 12) := box26864_1_gram0_leftRows.map Grid.ofRows
private theorem box26864_1_gram0_left_eq : splitChild? row26864Orientation.signs box26864_1_gram0_run0 0 0 1 7 (-35215412121986) false = box26864_1_gram0_left := by decide +kernel

private def box26864_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_1_gram0_run0 0 0 1 7 (-35215412121986) true).map Grid.toRows)
private def box26864_1_gram0_right : Option (Grid 12) := box26864_1_gram0_rightRows.map Grid.ofRows
private theorem box26864_1_gram0_right_eq : splitChild? row26864Orientation.signs box26864_1_gram0_run0 0 0 1 7 (-35215412121986) true = box26864_1_gram0_right := by decide +kernel

private def box26864_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_1_gram0_left.bind (run row26864Orientation.signs 2 0x87407081))).map Grid.toRows)
private def box26864_1_gram1_run0 : Option (Grid 12) := box26864_1_gram1_run0Rows.map Grid.ofRows
private theorem box26864_1_gram1_run0_eq : (box26864_1_gram0_left.bind (run row26864Orientation.signs 2 0x87407081)) = box26864_1_gram1_run0 := by decide +kernel

private theorem box26864_1_gram1_run : box26864_1_gram0_left.bind (run row26864Orientation.signs 2 0x87407081) = box26864_1_gram1_run0 :=
  box26864_1_gram1_run0_eq

private def box26864_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_1_gram1_run0 0 0 1 10 (104943803665683) false).map Grid.toRows)
private def box26864_1_gram1_left : Option (Grid 12) := box26864_1_gram1_leftRows.map Grid.ofRows
private theorem box26864_1_gram1_left_eq : splitChild? row26864Orientation.signs box26864_1_gram1_run0 0 0 1 10 (104943803665683) false = box26864_1_gram1_left := by decide +kernel

private def box26864_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_1_gram1_run0 0 0 1 10 (104943803665683) true).map Grid.toRows)
private def box26864_1_gram1_right : Option (Grid 12) := box26864_1_gram1_rightRows.map Grid.ofRows
private theorem box26864_1_gram1_right_eq : splitChild? row26864Orientation.signs box26864_1_gram1_run0 0 0 1 10 (104943803665683) true = box26864_1_gram1_right := by decide +kernel

private def box26864_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_1_gram1_left.bind (run row26864Orientation.signs 2 0xa083a341))).map Grid.toRows)
private def box26864_1_gram2_run0 : Option (Grid 12) := box26864_1_gram2_run0Rows.map Grid.ofRows
private theorem box26864_1_gram2_run0_eq : (box26864_1_gram1_left.bind (run row26864Orientation.signs 2 0xa083a341)) = box26864_1_gram2_run0 := by decide +kernel

private theorem box26864_1_gram2_run : box26864_1_gram1_left.bind (run row26864Orientation.signs 2 0xa083a341) = box26864_1_gram2_run0 :=
  box26864_1_gram2_run0_eq

private def box26864_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_1_gram2_run0 0 0 1 7 (-106320581913860) false).map Grid.toRows)
private def box26864_1_gram2_left : Option (Grid 12) := box26864_1_gram2_leftRows.map Grid.ofRows
private theorem box26864_1_gram2_left_eq : splitChild? row26864Orientation.signs box26864_1_gram2_run0 0 0 1 7 (-106320581913860) false = box26864_1_gram2_left := by decide +kernel

private def box26864_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_1_gram2_run0 0 0 1 7 (-106320581913860) true).map Grid.toRows)
private def box26864_1_gram2_right : Option (Grid 12) := box26864_1_gram2_rightRows.map Grid.ofRows
private theorem box26864_1_gram2_right_eq : splitChild? row26864Orientation.signs box26864_1_gram2_run0 0 0 1 7 (-106320581913860) true = box26864_1_gram2_right := by decide +kernel

private def box26864_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_1_gram2_left.bind (run row26864Orientation.signs 3 0x718090727081))).map Grid.toRows)
private def box26864_1_gram3_run0 : Option (Grid 12) := box26864_1_gram3_run0Rows.map Grid.ofRows
private theorem box26864_1_gram3_run0_eq : (box26864_1_gram2_left.bind (run row26864Orientation.signs 3 0x718090727081)) = box26864_1_gram3_run0 := by decide +kernel

private theorem box26864_1_gram3_run : box26864_1_gram2_left.bind (run row26864Orientation.signs 3 0x718090727081) = box26864_1_gram3_run0 :=
  box26864_1_gram3_run0_eq

private def box26864_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_1_gram3_run0 0 0 1 10 (59812268947661) false).map Grid.toRows)
private def box26864_1_gram3_left : Option (Grid 12) := box26864_1_gram3_leftRows.map Grid.ofRows
private theorem box26864_1_gram3_left_eq : splitChild? row26864Orientation.signs box26864_1_gram3_run0 0 0 1 10 (59812268947661) false = box26864_1_gram3_left := by decide +kernel

private def box26864_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_1_gram3_run0 0 0 1 10 (59812268947661) true).map Grid.toRows)
private def box26864_1_gram3_right : Option (Grid 12) := box26864_1_gram3_rightRows.map Grid.ofRows
private theorem box26864_1_gram3_right_eq : splitChild? row26864Orientation.signs box26864_1_gram3_run0 0 0 1 10 (59812268947661) true = box26864_1_gram3_right := by decide +kernel

private def box26864_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_1_gram3_left.bind (run row26864Orientation.signs 7 0x87a08790984090a7a97474a1a081))).map Grid.toRows)
private def box26864_1_gram4_run0 : Option (Grid 12) := box26864_1_gram4_run0Rows.map Grid.ofRows
private theorem box26864_1_gram4_run0_eq : (box26864_1_gram3_left.bind (run row26864Orientation.signs 7 0x87a08790984090a7a97474a1a081)) = box26864_1_gram4_run0 := by decide +kernel

private theorem box26864_1_gram4_run : box26864_1_gram3_left.bind (run row26864Orientation.signs 7 0x87a08790984090a7a97474a1a081) = box26864_1_gram4_run0 :=
  box26864_1_gram4_run0_eq

def box26864_1_gram4 : Tree 12 := .close 7 0x87a08790984090a7a97474a1a081
private theorem box26864_1_gram4_checked : box26864_1_gram4.checkToFrom row26864Orientation.signs (fun _ => false) box26864_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box26864_1_gram4_run (by decide +kernel)

private def box26864_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_1_gram3_right.bind (run row26864Orientation.signs 13 0x90a790a47094a974907474a0a480a94074a9a97474a1a481a081))).map Grid.toRows)
private def box26864_1_gram5_run0 : Option (Grid 12) := box26864_1_gram5_run0Rows.map Grid.ofRows
private theorem box26864_1_gram5_run0_eq : (box26864_1_gram3_right.bind (run row26864Orientation.signs 13 0x90a790a47094a974907474a0a480a94074a9a97474a1a481a081)) = box26864_1_gram5_run0 := by decide +kernel

private theorem box26864_1_gram5_run : box26864_1_gram3_right.bind (run row26864Orientation.signs 13 0x90a790a47094a974907474a0a480a94074a9a97474a1a481a081) = box26864_1_gram5_run0 :=
  box26864_1_gram5_run0_eq

def box26864_1_gram5 : Tree 12 := .close 13 0x90a790a47094a974907474a0a480a94074a9a97474a1a481a081
private theorem box26864_1_gram5_checked : box26864_1_gram5.checkToFrom row26864Orientation.signs (fun _ => false) box26864_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box26864_1_gram5_run (by decide +kernel)

def box26864_1_gram3 : Tree 12 := .split 3 0x718090727081 1 10 (59812268947661) box26864_1_gram4 box26864_1_gram5
private theorem box26864_1_gram3_checked : box26864_1_gram3.checkToFrom row26864Orientation.signs (fun _ => false) box26864_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box26864_1_gram3_run box26864_1_gram3_left_eq box26864_1_gram3_right_eq box26864_1_gram4_checked box26864_1_gram5_checked

private theorem box26864_1_gram6_run : box26864_1_gram2_right.bind (run row26864Orientation.signs 0 0x0) = box26864_1_gram2_right :=
  run_from_zero row26864Orientation.signs 0 box26864_1_gram2_right

private def box26864_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_1_gram2_right 0 0 1 10 (59812268947661) false).map Grid.toRows)
private def box26864_1_gram6_left : Option (Grid 12) := box26864_1_gram6_leftRows.map Grid.ofRows
private theorem box26864_1_gram6_left_eq : splitChild? row26864Orientation.signs box26864_1_gram2_right 0 0 1 10 (59812268947661) false = box26864_1_gram6_left := by decide +kernel

private def box26864_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_1_gram2_right 0 0 1 10 (59812268947661) true).map Grid.toRows)
private def box26864_1_gram6_right : Option (Grid 12) := box26864_1_gram6_rightRows.map Grid.ofRows
private theorem box26864_1_gram6_right_eq : splitChild? row26864Orientation.signs box26864_1_gram2_right 0 0 1 10 (59812268947661) true = box26864_1_gram6_right := by decide +kernel

private def box26864_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_1_gram6_left.bind (run row26864Orientation.signs 15 0x907292a121a0a28791a49084a9719871827091747081a480748087a1a081))).map Grid.toRows)
private def box26864_1_gram7_run0 : Option (Grid 12) := box26864_1_gram7_run0Rows.map Grid.ofRows
private theorem box26864_1_gram7_run0_eq : (box26864_1_gram6_left.bind (run row26864Orientation.signs 15 0x907292a121a0a28791a49084a9719871827091747081a480748087a1a081)) = box26864_1_gram7_run0 := by decide +kernel

private theorem box26864_1_gram7_run : box26864_1_gram6_left.bind (run row26864Orientation.signs 15 0x907292a121a0a28791a49084a9719871827091747081a480748087a1a081) = box26864_1_gram7_run0 :=
  box26864_1_gram7_run0_eq

def box26864_1_gram7 : Tree 12 := .close 15 0x907292a121a0a28791a49084a9719871827091747081a480748087a1a081
private theorem box26864_1_gram7_checked : box26864_1_gram7.checkToFrom row26864Orientation.signs (fun _ => false) box26864_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box26864_1_gram7_run (by decide +kernel)

private def box26864_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_1_gram6_right.bind (run row26864Orientation.signs 21 0xba85851050a8a287218082308510321087a187a082a0a4802180b1a591a450a454a182a1ba81a481a081))).map Grid.toRows)
private def box26864_1_gram8_run0 : Option (Grid 12) := box26864_1_gram8_run0Rows.map Grid.ofRows
private theorem box26864_1_gram8_run0_eq : (box26864_1_gram6_right.bind (run row26864Orientation.signs 21 0xba85851050a8a287218082308510321087a187a082a0a4802180b1a591a450a454a182a1ba81a481a081)) = box26864_1_gram8_run0 := by decide +kernel

private theorem box26864_1_gram8_run : box26864_1_gram6_right.bind (run row26864Orientation.signs 21 0xba85851050a8a287218082308510321087a187a082a0a4802180b1a591a450a454a182a1ba81a481a081) = box26864_1_gram8_run0 :=
  box26864_1_gram8_run0_eq

private def box26864_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_1_gram8_run0 0 0 1 7 (-70767997017923) false).map Grid.toRows)
private def box26864_1_gram8_left : Option (Grid 12) := box26864_1_gram8_leftRows.map Grid.ofRows
private theorem box26864_1_gram8_left_eq : splitChild? row26864Orientation.signs box26864_1_gram8_run0 0 0 1 7 (-70767997017923) false = box26864_1_gram8_left := by decide +kernel

private def box26864_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_1_gram8_run0 0 0 1 7 (-70767997017923) true).map Grid.toRows)
private def box26864_1_gram8_right : Option (Grid 12) := box26864_1_gram8_rightRows.map Grid.ofRows
private theorem box26864_1_gram8_right_eq : splitChild? row26864Orientation.signs box26864_1_gram8_run0 0 0 1 7 (-70767997017923) true = box26864_1_gram8_right := by decide +kernel

private def box26864_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_1_gram8_left.bind (run row26864Orientation.signs 13 0x907292a17081a971a2712180827090a4a974917487a174a17081))).map Grid.toRows)
private def box26864_1_gram9_run0 : Option (Grid 12) := box26864_1_gram9_run0Rows.map Grid.ofRows
private theorem box26864_1_gram9_run0_eq : (box26864_1_gram8_left.bind (run row26864Orientation.signs 13 0x907292a17081a971a2712180827090a4a974917487a174a17081)) = box26864_1_gram9_run0 := by decide +kernel

private theorem box26864_1_gram9_run : box26864_1_gram8_left.bind (run row26864Orientation.signs 13 0x907292a17081a971a2712180827090a4a974917487a174a17081) = box26864_1_gram9_run0 :=
  box26864_1_gram9_run0_eq

def box26864_1_gram9 : Tree 12 := .close 13 0x907292a17081a971a2712180827090a4a974917487a174a17081
private theorem box26864_1_gram9_checked : box26864_1_gram9.checkToFrom row26864Orientation.signs (fun _ => false) box26864_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box26864_1_gram9_run (by decide +kernel)

private def box26864_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_1_gram8_right.bind (run row26864Orientation.signs 19 0x429792b6b953b2a192a17481a9719571a27142a02180827095a4917487a175a174817081a271))).map Grid.toRows)
private def box26864_1_gram10_run0 : Option (Grid 12) := box26864_1_gram10_run0Rows.map Grid.ofRows
private theorem box26864_1_gram10_run0_eq : (box26864_1_gram8_right.bind (run row26864Orientation.signs 19 0x429792b6b953b2a192a17481a9719571a27142a02180827095a4917487a175a174817081a271)) = box26864_1_gram10_run0 := by decide +kernel

private theorem box26864_1_gram10_run : box26864_1_gram8_right.bind (run row26864Orientation.signs 19 0x429792b6b953b2a192a17481a9719571a27142a02180827095a4917487a175a174817081a271) = box26864_1_gram10_run0 :=
  box26864_1_gram10_run0_eq

def box26864_1_gram10 : Tree 12 := .close 19 0x429792b6b953b2a192a17481a9719571a27142a02180827095a4917487a175a174817081a271
private theorem box26864_1_gram10_checked : box26864_1_gram10.checkToFrom row26864Orientation.signs (fun _ => false) box26864_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box26864_1_gram10_run (by decide +kernel)

def box26864_1_gram8 : Tree 12 := .split 21 0xba85851050a8a287218082308510321087a187a082a0a4802180b1a591a450a454a182a1ba81a481a081 1 7 (-70767997017923) box26864_1_gram9 box26864_1_gram10
private theorem box26864_1_gram8_checked : box26864_1_gram8.checkToFrom row26864Orientation.signs (fun _ => false) box26864_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box26864_1_gram8_run box26864_1_gram8_left_eq box26864_1_gram8_right_eq box26864_1_gram9_checked box26864_1_gram10_checked

def box26864_1_gram6 : Tree 12 := .split 0 0x0 1 10 (59812268947661) box26864_1_gram7 box26864_1_gram8
private theorem box26864_1_gram6_checked : box26864_1_gram6.checkToFrom row26864Orientation.signs (fun _ => false) box26864_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box26864_1_gram6_run box26864_1_gram6_left_eq box26864_1_gram6_right_eq box26864_1_gram7_checked box26864_1_gram8_checked

def box26864_1_gram2 : Tree 12 := .split 2 0xa083a341 1 7 (-106320581913860) box26864_1_gram3 box26864_1_gram6
private theorem box26864_1_gram2_checked : box26864_1_gram2.checkToFrom row26864Orientation.signs (fun _ => false) box26864_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box26864_1_gram2_run box26864_1_gram2_left_eq box26864_1_gram2_right_eq box26864_1_gram3_checked box26864_1_gram6_checked

private def box26864_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_1_gram1_right.bind (run row26864Orientation.signs 22 0x54205210429792b650a4b984a05454a354a1b481a381b281b43182a02180b1a582a4a184a084ba81a451a041))).map Grid.toRows)
private def box26864_1_gram11_run0 : Option (Grid 12) := box26864_1_gram11_run0Rows.map Grid.ofRows
private theorem box26864_1_gram11_run0_eq : (box26864_1_gram1_right.bind (run row26864Orientation.signs 22 0x54205210429792b650a4b984a05454a354a1b481a381b281b43182a02180b1a582a4a184a084ba81a451a041)) = box26864_1_gram11_run0 := by decide +kernel

private theorem box26864_1_gram11_run : box26864_1_gram1_right.bind (run row26864Orientation.signs 22 0x54205210429792b650a4b984a05454a354a1b481a381b281b43182a02180b1a582a4a184a084ba81a451a041) = box26864_1_gram11_run0 :=
  box26864_1_gram11_run0_eq

def box26864_1_gram11 : Tree 12 := .close 22 0x54205210429792b650a4b984a05454a354a1b481a381b281b43182a02180b1a582a4a184a084ba81a451a041
private theorem box26864_1_gram11_checked : box26864_1_gram11.checkToFrom row26864Orientation.signs (fun _ => false) box26864_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box26864_1_gram11_run (by decide +kernel)

def box26864_1_gram1 : Tree 12 := .split 2 0x87407081 1 10 (104943803665683) box26864_1_gram2 box26864_1_gram11
private theorem box26864_1_gram1_checked : box26864_1_gram1.checkToFrom row26864Orientation.signs (fun _ => false) box26864_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box26864_1_gram1_run box26864_1_gram1_left_eq box26864_1_gram1_right_eq box26864_1_gram2_checked box26864_1_gram11_checked

private def box26864_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_1_gram0_right.bind (run row26864Orientation.signs 1 0x71a4))).map Grid.toRows)
private def box26864_1_gram12_run0 : Option (Grid 12) := box26864_1_gram12_run0Rows.map Grid.ofRows
private theorem box26864_1_gram12_run0_eq : (box26864_1_gram0_right.bind (run row26864Orientation.signs 1 0x71a4)) = box26864_1_gram12_run0 := by decide +kernel

private theorem box26864_1_gram12_run : box26864_1_gram0_right.bind (run row26864Orientation.signs 1 0x71a4) = box26864_1_gram12_run0 :=
  box26864_1_gram12_run0_eq

private def box26864_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_1_gram12_run0 0 0 1 7 (35821889779075) false).map Grid.toRows)
private def box26864_1_gram12_left : Option (Grid 12) := box26864_1_gram12_leftRows.map Grid.ofRows
private theorem box26864_1_gram12_left_eq : splitChild? row26864Orientation.signs box26864_1_gram12_run0 0 0 1 7 (35821889779075) false = box26864_1_gram12_left := by decide +kernel

private def box26864_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_1_gram12_run0 0 0 1 7 (35821889779075) true).map Grid.toRows)
private def box26864_1_gram12_right : Option (Grid 12) := box26864_1_gram12_rightRows.map Grid.ofRows
private theorem box26864_1_gram12_right_eq : splitChild? row26864Orientation.signs box26864_1_gram12_run0 0 0 1 7 (35821889779075) true = box26864_1_gram12_right := by decide +kernel

private def box26864_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_1_gram12_left.bind (run row26864Orientation.signs 5 0x9174a072748170818741))).map Grid.toRows)
private def box26864_1_gram13_run0 : Option (Grid 12) := box26864_1_gram13_run0Rows.map Grid.ofRows
private theorem box26864_1_gram13_run0_eq : (box26864_1_gram12_left.bind (run row26864Orientation.signs 5 0x9174a072748170818741)) = box26864_1_gram13_run0 := by decide +kernel

private theorem box26864_1_gram13_run : box26864_1_gram12_left.bind (run row26864Orientation.signs 5 0x9174a072748170818741) = box26864_1_gram13_run0 :=
  box26864_1_gram13_run0_eq

private def box26864_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_1_gram13_run0 0 0 1 10 (76239268882066) false).map Grid.toRows)
private def box26864_1_gram13_left : Option (Grid 12) := box26864_1_gram13_leftRows.map Grid.ofRows
private theorem box26864_1_gram13_left_eq : splitChild? row26864Orientation.signs box26864_1_gram13_run0 0 0 1 10 (76239268882066) false = box26864_1_gram13_left := by decide +kernel

private def box26864_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_1_gram13_run0 0 0 1 10 (76239268882066) true).map Grid.toRows)
private def box26864_1_gram13_right : Option (Grid 12) := box26864_1_gram13_rightRows.map Grid.ofRows
private theorem box26864_1_gram13_right_eq : splitChild? row26864Orientation.signs box26864_1_gram13_run0 0 0 1 10 (76239268882066) true = box26864_1_gram13_right := by decide +kernel

private def box26864_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_1_gram13_left.bind (run row26864Orientation.signs 10 0xa27121a0a2712130a28732808270708187a1a081))).map Grid.toRows)
private def box26864_1_gram14_run0 : Option (Grid 12) := box26864_1_gram14_run0Rows.map Grid.ofRows
private theorem box26864_1_gram14_run0_eq : (box26864_1_gram13_left.bind (run row26864Orientation.signs 10 0xa27121a0a2712130a28732808270708187a1a081)) = box26864_1_gram14_run0 := by decide +kernel

private theorem box26864_1_gram14_run : box26864_1_gram13_left.bind (run row26864Orientation.signs 10 0xa27121a0a2712130a28732808270708187a1a081) = box26864_1_gram14_run0 :=
  box26864_1_gram14_run0_eq

private def box26864_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_1_gram14_run0 0 0 1 7 (303238828544) false).map Grid.toRows)
private def box26864_1_gram14_left : Option (Grid 12) := box26864_1_gram14_leftRows.map Grid.ofRows
private theorem box26864_1_gram14_left_eq : splitChild? row26864Orientation.signs box26864_1_gram14_run0 0 0 1 7 (303238828544) false = box26864_1_gram14_left := by decide +kernel

private def box26864_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_1_gram14_run0 0 0 1 7 (303238828544) true).map Grid.toRows)
private def box26864_1_gram14_right : Option (Grid 12) := box26864_1_gram14_rightRows.map Grid.ofRows
private theorem box26864_1_gram14_right_eq : splitChild? row26864Orientation.signs box26864_1_gram14_run0 0 0 1 7 (303238828544) true = box26864_1_gram14_right := by decide +kernel

private def box26864_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_1_gram14_left.bind (run row26864Orientation.signs 10 0xa072a042a240429792a17481a971a27142a021a0))).map Grid.toRows)
private def box26864_1_gram15_run0 : Option (Grid 12) := box26864_1_gram15_run0Rows.map Grid.ofRows
private theorem box26864_1_gram15_run0_eq : (box26864_1_gram14_left.bind (run row26864Orientation.signs 10 0xa072a042a240429792a17481a971a27142a021a0)) = box26864_1_gram15_run0 := by decide +kernel

private theorem box26864_1_gram15_run : box26864_1_gram14_left.bind (run row26864Orientation.signs 10 0xa072a042a240429792a17481a971a27142a021a0) = box26864_1_gram15_run0 :=
  box26864_1_gram15_run0_eq

def box26864_1_gram15 : Tree 12 := .close 10 0xa072a042a240429792a17481a971a27142a021a0
private theorem box26864_1_gram15_checked : box26864_1_gram15.checkToFrom row26864Orientation.signs (fun _ => false) box26864_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box26864_1_gram15_run (by decide +kernel)

private def box26864_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_1_gram14_right.bind (run row26864Orientation.signs 32 0xa972a2819281a271a980a180218098208296a07292a190817081a971a271984182a0a980a1809180218098409174a072907287a192a174817081a971a271903182a0a1802180827082a79174a07287a174817081a271))).map Grid.toRows)
private def box26864_1_gram16_run0 : Option (Grid 12) := box26864_1_gram16_run0Rows.map Grid.ofRows
private theorem box26864_1_gram16_run0_eq : (box26864_1_gram14_right.bind (run row26864Orientation.signs 32 0xa972a2819281a271a980a180218098208296a07292a190817081a971a271984182a0a980a1809180218098409174a072907287a192a174817081a971a271903182a0a1802180827082a79174a07287a174817081a271)) = box26864_1_gram16_run0 := by decide +kernel

private def box26864_1_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_1_gram16_run0.bind (run row26864Orientation.signs 11 0xa972a2819281a271a980a180218098208296a07292a1))).map Grid.toRows)
private def box26864_1_gram16_run32 : Option (Grid 12) := box26864_1_gram16_run32Rows.map Grid.ofRows
private theorem box26864_1_gram16_run32_eq : (box26864_1_gram16_run0.bind (run row26864Orientation.signs 11 0xa972a2819281a271a980a180218098208296a07292a1)) = box26864_1_gram16_run32 := by decide +kernel

private theorem box26864_1_gram16_run : box26864_1_gram14_right.bind (run row26864Orientation.signs 43 0xa972a2819281a271a980a180218098208296a07292a190817081a971a271984182a0a980a1809180218098409174a072907287a192a174817081a971a271903182a0a1802180827082a79174a07287a174817081a271) = box26864_1_gram16_run32 :=
  run_from_eq row26864Orientation.signs 32 11 0xa972a2819281a271a980a180218098208296a07292a190817081a971a271984182a0a980a1809180218098409174a072907287a192a174817081a971a271903182a0a1802180827082a79174a07287a174817081a271 box26864_1_gram16_run0_eq (box26864_1_gram16_run32_eq)

def box26864_1_gram16 : Tree 12 := .close 43 0xa972a2819281a271a980a180218098208296a07292a190817081a971a271984182a0a980a1809180218098409174a072907287a192a174817081a971a271903182a0a1802180827082a79174a07287a174817081a271
private theorem box26864_1_gram16_checked : box26864_1_gram16.checkToFrom row26864Orientation.signs (fun _ => false) box26864_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box26864_1_gram16_run (by decide +kernel)

def box26864_1_gram14 : Tree 12 := .split 10 0xa27121a0a2712130a28732808270708187a1a081 1 7 (303238828544) box26864_1_gram15 box26864_1_gram16
private theorem box26864_1_gram14_checked : box26864_1_gram14.checkToFrom row26864Orientation.signs (fun _ => false) box26864_1_gram13_left = true :=
  Tree.checkToFrom_split_eq box26864_1_gram14_run box26864_1_gram14_left_eq box26864_1_gram14_right_eq box26864_1_gram15_checked box26864_1_gram16_checked

private def box26864_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_1_gram13_right.bind (run row26864Orientation.signs 32 0xb296b962b981b2819281984182a09180218098408230321092b6a0729072b281708182719231218087408230321091a4917470a2748182a0a480218082708740b210b0a882a7a287b1a570a2a07287a1ba81a281a0817081a1808740))).map Grid.toRows)
private def box26864_1_gram17_run0 : Option (Grid 12) := box26864_1_gram17_run0Rows.map Grid.ofRows
private theorem box26864_1_gram17_run0_eq : (box26864_1_gram13_right.bind (run row26864Orientation.signs 32 0xb296b962b981b2819281984182a09180218098408230321092b6a0729072b281708182719231218087408230321091a4917470a2748182a0a480218082708740b210b0a882a7a287b1a570a2a07287a1ba81a281a0817081a1808740)) = box26864_1_gram17_run0 := by decide +kernel

private def box26864_1_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_1_gram17_run0.bind (run row26864Orientation.signs 14 0xb296b962b981b2819281984182a09180218098408230321092b6a072))).map Grid.toRows)
private def box26864_1_gram17_run32 : Option (Grid 12) := box26864_1_gram17_run32Rows.map Grid.ofRows
private theorem box26864_1_gram17_run32_eq : (box26864_1_gram17_run0.bind (run row26864Orientation.signs 14 0xb296b962b981b2819281984182a09180218098408230321092b6a072)) = box26864_1_gram17_run32 := by decide +kernel

private theorem box26864_1_gram17_run : box26864_1_gram13_right.bind (run row26864Orientation.signs 46 0xb296b962b981b2819281984182a09180218098408230321092b6a0729072b281708182719231218087408230321091a4917470a2748182a0a480218082708740b210b0a882a7a287b1a570a2a07287a1ba81a281a0817081a1808740) = box26864_1_gram17_run32 :=
  run_from_eq row26864Orientation.signs 32 14 0xb296b962b981b2819281984182a09180218098408230321092b6a0729072b281708182719231218087408230321091a4917470a2748182a0a480218082708740b210b0a882a7a287b1a570a2a07287a1ba81a281a0817081a1808740 box26864_1_gram17_run0_eq (box26864_1_gram17_run32_eq)

def box26864_1_gram17 : Tree 12 := .close 46 0xb296b962b981b2819281984182a09180218098408230321092b6a0729072b281708182719231218087408230321091a4917470a2748182a0a480218082708740b210b0a882a7a287b1a570a2a07287a1ba81a281a0817081a1808740
private theorem box26864_1_gram17_checked : box26864_1_gram17.checkToFrom row26864Orientation.signs (fun _ => false) box26864_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box26864_1_gram17_run (by decide +kernel)

def box26864_1_gram13 : Tree 12 := .split 5 0x9174a072748170818741 1 10 (76239268882066) box26864_1_gram14 box26864_1_gram17
private theorem box26864_1_gram13_checked : box26864_1_gram13.checkToFrom row26864Orientation.signs (fun _ => false) box26864_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box26864_1_gram13_run box26864_1_gram13_left_eq box26864_1_gram13_right_eq box26864_1_gram14_checked box26864_1_gram17_checked

private def box26864_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_1_gram12_right.bind (run row26864Orientation.signs 16 0x402142802180427042308210321082a721a74297a28774817081827187418710))).map Grid.toRows)
private def box26864_1_gram18_run0 : Option (Grid 12) := box26864_1_gram18_run0Rows.map Grid.ofRows
private theorem box26864_1_gram18_run0_eq : (box26864_1_gram12_right.bind (run row26864Orientation.signs 16 0x402142802180427042308210321082a721a74297a28774817081827187418710)) = box26864_1_gram18_run0 := by decide +kernel

private theorem box26864_1_gram18_run : box26864_1_gram12_right.bind (run row26864Orientation.signs 16 0x402142802180427042308210321082a721a74297a28774817081827187418710) = box26864_1_gram18_run0 :=
  box26864_1_gram18_run0_eq

def box26864_1_gram18 : Tree 12 := .close 16 0x402142802180427042308210321082a721a74297a28774817081827187418710
private theorem box26864_1_gram18_checked : box26864_1_gram18.checkToFrom row26864Orientation.signs (fun _ => false) box26864_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box26864_1_gram18_run (by decide +kernel)

def box26864_1_gram12 : Tree 12 := .split 1 0x71a4 1 7 (35821889779075) box26864_1_gram13 box26864_1_gram18
private theorem box26864_1_gram12_checked : box26864_1_gram12.checkToFrom row26864Orientation.signs (fun _ => false) box26864_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box26864_1_gram12_run box26864_1_gram12_left_eq box26864_1_gram12_right_eq box26864_1_gram13_checked box26864_1_gram18_checked

def box26864_1_gram0 : Tree 12 := .split 13 0x428382302130321042972130321074a9a1849043804380412130 1 7 (-35215412121986) box26864_1_gram1 box26864_1_gram12
private theorem box26864_1_gram0_checked : box26864_1_gram0.checkToFrom row26864Orientation.signs (fun _ => false) box26864_1_start = true :=
  Tree.checkToFrom_split_eq box26864_1_gram0_run box26864_1_gram0_left_eq box26864_1_gram0_right_eq box26864_1_gram1_checked box26864_1_gram12_checked

def box26864_1 : CoherenceTree 12 := .box box26864_1_gram0

theorem box26864_1_checked : box26864_1.withAngles row26864Pattern row26864Orientation.signs row26864Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26864Pattern) (s := row26864Orientation.signs) (cuts := row26864Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box26864_1_gram0)
    box26864_1_start_eq box26864_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box02.Bounds

/-! # Gram checks for row 27679 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram13_left.bind (run row27679Orientation.signs 1 0x5431))).map Grid.toRows)
private def box27679_2_gram14_run0 : Option (Grid 12) := box27679_2_gram14_run0Rows.map Grid.ofRows
private theorem box27679_2_gram14_run0_eq : (box27679_2_gram13_left.bind (run row27679Orientation.signs 1 0x5431)) = box27679_2_gram14_run0 := by decide +kernel

private theorem box27679_2_gram14_run : box27679_2_gram13_left.bind (run row27679Orientation.signs 1 0x5431) = box27679_2_gram14_run0 :=
  box27679_2_gram14_run0_eq

private def box27679_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram14_run0 0 0 1 7 (-123019767066945) false).map Grid.toRows)
private def box27679_2_gram14_left : Option (Grid 12) := box27679_2_gram14_leftRows.map Grid.ofRows
private theorem box27679_2_gram14_left_eq : splitChild? row27679Orientation.signs box27679_2_gram14_run0 0 0 1 7 (-123019767066945) false = box27679_2_gram14_left := by decide +kernel

private def box27679_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram14_run0 0 0 1 7 (-123019767066945) true).map Grid.toRows)
private def box27679_2_gram14_right : Option (Grid 12) := box27679_2_gram14_rightRows.map Grid.ofRows
private theorem box27679_2_gram14_right_eq : splitChild? row27679Orientation.signs box27679_2_gram14_run0 0 0 1 7 (-123019767066945) true = box27679_2_gram14_right := by decide +kernel

private def box27679_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram14_left.bind (run row27679Orientation.signs 2 0x82717531))).map Grid.toRows)
private def box27679_2_gram15_run0 : Option (Grid 12) := box27679_2_gram15_run0Rows.map Grid.ofRows
private theorem box27679_2_gram15_run0_eq : (box27679_2_gram14_left.bind (run row27679Orientation.signs 2 0x82717531)) = box27679_2_gram15_run0 := by decide +kernel

private theorem box27679_2_gram15_run : box27679_2_gram14_left.bind (run row27679Orientation.signs 2 0x82717531) = box27679_2_gram15_run0 :=
  box27679_2_gram15_run0_eq

private def box27679_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram15_run0 0 0 3 4 (143904922822373) false).map Grid.toRows)
private def box27679_2_gram15_left : Option (Grid 12) := box27679_2_gram15_leftRows.map Grid.ofRows
private theorem box27679_2_gram15_left_eq : splitChild? row27679Orientation.signs box27679_2_gram15_run0 0 0 3 4 (143904922822373) false = box27679_2_gram15_left := by decide +kernel

private def box27679_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram15_run0 0 0 3 4 (143904922822373) true).map Grid.toRows)
private def box27679_2_gram15_right : Option (Grid 12) := box27679_2_gram15_rightRows.map Grid.ofRows
private theorem box27679_2_gram15_right_eq : splitChild? row27679Orientation.signs box27679_2_gram15_run0 0 0 3 4 (143904922822373) true = box27679_2_gram15_right := by decide +kernel

private def box27679_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram15_left.bind (run row27679Orientation.signs 13 0x3210a82121303210a17297402130327175417341704154314031))).map Grid.toRows)
private def box27679_2_gram16_run0 : Option (Grid 12) := box27679_2_gram16_run0Rows.map Grid.ofRows
private theorem box27679_2_gram16_run0_eq : (box27679_2_gram15_left.bind (run row27679Orientation.signs 13 0x3210a82121303210a17297402130327175417341704154314031)) = box27679_2_gram16_run0 := by decide +kernel

private theorem box27679_2_gram16_run : box27679_2_gram15_left.bind (run row27679Orientation.signs 13 0x3210a82121303210a17297402130327175417341704154314031) = box27679_2_gram16_run0 :=
  box27679_2_gram16_run0_eq

private def box27679_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram16_run0 0 0 1 7 (-133746390781251) false).map Grid.toRows)
private def box27679_2_gram16_left : Option (Grid 12) := box27679_2_gram16_leftRows.map Grid.ofRows
private theorem box27679_2_gram16_left_eq : splitChild? row27679Orientation.signs box27679_2_gram16_run0 0 0 1 7 (-133746390781251) false = box27679_2_gram16_left := by decide +kernel

private def box27679_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram16_run0 0 0 1 7 (-133746390781251) true).map Grid.toRows)
private def box27679_2_gram16_right : Option (Grid 12) := box27679_2_gram16_rightRows.map Grid.ofRows
private theorem box27679_2_gram16_right_eq : splitChild? row27679Orientation.signs box27679_2_gram16_run0 0 0 1 7 (-133746390781251) true = box27679_2_gram16_right := by decide +kernel

private def box27679_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram16_left.bind (run row27679Orientation.signs 8 0x75a3a3212130a397a387a17575417341))).map Grid.toRows)
private def box27679_2_gram17_run0 : Option (Grid 12) := box27679_2_gram17_run0Rows.map Grid.ofRows
private theorem box27679_2_gram17_run0_eq : (box27679_2_gram16_left.bind (run row27679Orientation.signs 8 0x75a3a3212130a397a387a17575417341)) = box27679_2_gram17_run0 := by decide +kernel

private theorem box27679_2_gram17_run : box27679_2_gram16_left.bind (run row27679Orientation.signs 8 0x75a3a3212130a397a387a17575417341) = box27679_2_gram17_run0 :=
  box27679_2_gram17_run0_eq

def box27679_2_gram17 : Tree 12 := .close 8 0x75a3a3212130a397a387a17575417341
private theorem box27679_2_gram17_checked : box27679_2_gram17.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box27679_2_gram17_run (by decide +kernel)

private def box27679_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram16_right.bind (run row27679Orientation.signs 13 0xa175a17475a3a4535471a3212130a397a387a175756332717341))).map Grid.toRows)
private def box27679_2_gram18_run0 : Option (Grid 12) := box27679_2_gram18_run0Rows.map Grid.ofRows
private theorem box27679_2_gram18_run0_eq : (box27679_2_gram16_right.bind (run row27679Orientation.signs 13 0xa175a17475a3a4535471a3212130a397a387a175756332717341)) = box27679_2_gram18_run0 := by decide +kernel

private theorem box27679_2_gram18_run : box27679_2_gram16_right.bind (run row27679Orientation.signs 13 0xa175a17475a3a4535471a3212130a397a387a175756332717341) = box27679_2_gram18_run0 :=
  box27679_2_gram18_run0_eq

def box27679_2_gram18 : Tree 12 := .close 13 0xa175a17475a3a4535471a3212130a397a387a175756332717341
private theorem box27679_2_gram18_checked : box27679_2_gram18.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram18_run (by decide +kernel)

def box27679_2_gram16 : Tree 12 := .split 13 0x3210a82121303210a17297402130327175417341704154314031 1 7 (-133746390781251) box27679_2_gram17 box27679_2_gram18
private theorem box27679_2_gram16_checked : box27679_2_gram16.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram15_left = true :=
  Tree.checkToFrom_split_eq box27679_2_gram16_run box27679_2_gram16_left_eq box27679_2_gram16_right_eq box27679_2_gram17_checked box27679_2_gram18_checked

private def box27679_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram15_right.bind (run row27679Orientation.signs 27 0x85a775bab543547175bab5435471a82175bab793b543a1725471a8972197984097409140b384b084b083914390438043734170414031))).map Grid.toRows)
private def box27679_2_gram19_run0 : Option (Grid 12) := box27679_2_gram19_run0Rows.map Grid.ofRows
private theorem box27679_2_gram19_run0_eq : (box27679_2_gram15_right.bind (run row27679Orientation.signs 27 0x85a775bab543547175bab5435471a82175bab793b543a1725471a8972197984097409140b384b084b083914390438043734170414031)) = box27679_2_gram19_run0 := by decide +kernel

private theorem box27679_2_gram19_run : box27679_2_gram15_right.bind (run row27679Orientation.signs 27 0x85a775bab543547175bab5435471a82175bab793b543a1725471a8972197984097409140b384b084b083914390438043734170414031) = box27679_2_gram19_run0 :=
  box27679_2_gram19_run0_eq

private def box27679_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram19_run0 0 0 1 7 (-133746390781251) false).map Grid.toRows)
private def box27679_2_gram19_left : Option (Grid 12) := box27679_2_gram19_leftRows.map Grid.ofRows
private theorem box27679_2_gram19_left_eq : splitChild? row27679Orientation.signs box27679_2_gram19_run0 0 0 1 7 (-133746390781251) false = box27679_2_gram19_left := by decide +kernel

private def box27679_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram19_run0 0 0 1 7 (-133746390781251) true).map Grid.toRows)
private def box27679_2_gram19_right : Option (Grid 12) := box27679_2_gram19_rightRows.map Grid.ofRows
private theorem box27679_2_gram19_right_eq : splitChild? row27679Orientation.signs box27679_2_gram19_run0 0 0 1 7 (-133746390781251) true = box27679_2_gram19_right := by decide +kernel

private def box27679_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram19_left.bind (run row27679Orientation.signs 32 0xa0b9b0a7b097b7a5b084b054a054a0739073a971a4715471a0517051a341b790b4909740b54075baa387a175b584b084b054b79390738073b543a172a072a47154717341704150417531))).map Grid.toRows)
private def box27679_2_gram20_run0 : Option (Grid 12) := box27679_2_gram20_run0Rows.map Grid.ofRows
private theorem box27679_2_gram20_run0_eq : (box27679_2_gram19_left.bind (run row27679Orientation.signs 32 0xa0b9b0a7b097b7a5b084b054a054a0739073a971a4715471a0517051a341b790b4909740b54075baa387a175b584b084b054b79390738073b543a172a072a47154717341704150417531)) = box27679_2_gram20_run0 := by decide +kernel

private def box27679_2_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram20_run0.bind (run row27679Orientation.signs 5 0xa0b9b0a7b097b7a5b084))).map Grid.toRows)
private def box27679_2_gram20_run32 : Option (Grid 12) := box27679_2_gram20_run32Rows.map Grid.ofRows
private theorem box27679_2_gram20_run32_eq : (box27679_2_gram20_run0.bind (run row27679Orientation.signs 5 0xa0b9b0a7b097b7a5b084)) = box27679_2_gram20_run32 := by decide +kernel

private theorem box27679_2_gram20_run : box27679_2_gram19_left.bind (run row27679Orientation.signs 37 0xa0b9b0a7b097b7a5b084b054a054a0739073a971a4715471a0517051a341b790b4909740b54075baa387a175b584b084b054b79390738073b543a172a072a47154717341704150417531) = box27679_2_gram20_run32 :=
  run_from_eq row27679Orientation.signs 32 5 0xa0b9b0a7b097b7a5b084b054a054a0739073a971a4715471a0517051a341b790b4909740b54075baa387a175b584b084b054b79390738073b543a172a072a47154717341704150417531 box27679_2_gram20_run0_eq (box27679_2_gram20_run32_eq)

def box27679_2_gram20 : Tree 12 := .close 37 0xa0b9b0a7b097b7a5b084b054a054a0739073a971a4715471a0517051a341b790b4909740b54075baa387a175b584b084b054b79390738073b543a172a072a47154717341704150417531
private theorem box27679_2_gram20_checked : box27679_2_gram20.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box27679_2_gram20_run (by decide +kernel)

private def box27679_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram19_right.bind (run row27679Orientation.signs 32 0xb3a7b397b7a5a375b584b793547173515431b490974075bab5a785a7b3a7a387b7a5a375b584b084a854a354b0549073a471547153717051a3415431b790b490974075ba85a7a175a854b054a47154715371a821b790b54075baa17585b4b0549073a17254715041b7909740b54075bab584b054b79390735471504175319740b54075ba2197b584b084b793907380735471734170415041))).map Grid.toRows)
private def box27679_2_gram21_run0 : Option (Grid 12) := box27679_2_gram21_run0Rows.map Grid.ofRows
private theorem box27679_2_gram21_run0_eq : (box27679_2_gram19_right.bind (run row27679Orientation.signs 32 0xb3a7b397b7a5a375b584b793547173515431b490974075bab5a785a7b3a7a387b7a5a375b584b084a854a354b0549073a471547153717051a3415431b790b490974075ba85a7a175a854b054a47154715371a821b790b54075baa17585b4b0549073a17254715041b7909740b54075bab584b054b79390735471504175319740b54075ba2197b584b084b793907380735471734170415041)) = box27679_2_gram21_run0 := by decide +kernel

private def box27679_2_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram21_run0.bind (run row27679Orientation.signs 32 0xb3a7b397b7a5a375b584b793547173515431b490974075bab5a785a7b3a7a387b7a5a375b584b084a854a354b0549073a471547153717051a3415431b790b490974075ba85a7a175a854b054a47154715371a821b790b540))).map Grid.toRows)
private def box27679_2_gram21_run32 : Option (Grid 12) := box27679_2_gram21_run32Rows.map Grid.ofRows
private theorem box27679_2_gram21_run32_eq : (box27679_2_gram21_run0.bind (run row27679Orientation.signs 32 0xb3a7b397b7a5a375b584b793547173515431b490974075bab5a785a7b3a7a387b7a5a375b584b084a854a354b0549073a471547153717051a3415431b790b490974075ba85a7a175a854b054a47154715371a821b790b540)) = box27679_2_gram21_run32 := by decide +kernel

private def box27679_2_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram21_run32.bind (run row27679Orientation.signs 12 0xb3a7b397b7a5a375b584b793547173515431b490974075ba))).map Grid.toRows)
private def box27679_2_gram21_run64 : Option (Grid 12) := box27679_2_gram21_run64Rows.map Grid.ofRows
private theorem box27679_2_gram21_run64_eq : (box27679_2_gram21_run32.bind (run row27679Orientation.signs 12 0xb3a7b397b7a5a375b584b793547173515431b490974075ba)) = box27679_2_gram21_run64 := by decide +kernel

private theorem box27679_2_gram21_run : box27679_2_gram19_right.bind (run row27679Orientation.signs 76 0xb3a7b397b7a5a375b584b793547173515431b490974075bab5a785a7b3a7a387b7a5a375b584b084a854a354b0549073a471547153717051a3415431b790b490974075ba85a7a175a854b054a47154715371a821b790b54075baa17585b4b0549073a17254715041b7909740b54075bab584b054b79390735471504175319740b54075ba2197b584b084b793907380735471734170415041) = box27679_2_gram21_run64 :=
  run_from_eq row27679Orientation.signs 32 44 0xb3a7b397b7a5a375b584b793547173515431b490974075bab5a785a7b3a7a387b7a5a375b584b084a854a354b0549073a471547153717051a3415431b790b490974075ba85a7a175a854b054a47154715371a821b790b54075baa17585b4b0549073a17254715041b7909740b54075bab584b054b79390735471504175319740b54075ba2197b584b084b793907380735471734170415041 box27679_2_gram21_run0_eq (run_from_eq row27679Orientation.signs 32 12 0xb3a7b397b7a5a375b584b793547173515431b490974075bab5a785a7b3a7a387b7a5a375b584b084a854a354b0549073a471547153717051a3415431b790b490974075ba85a7a175a854b054a47154715371a821b790b540 box27679_2_gram21_run32_eq (box27679_2_gram21_run64_eq))

def box27679_2_gram21 : Tree 12 := .close 76 0xb3a7b397b7a5a375b584b793547173515431b490974075bab5a785a7b3a7a387b7a5a375b584b084a854a354b0549073a471547153717051a3415431b790b490974075ba85a7a175a854b054a47154715371a821b790b54075baa17585b4b0549073a17254715041b7909740b54075bab584b054b79390735471504175319740b54075ba2197b584b084b793907380735471734170415041
private theorem box27679_2_gram21_checked : box27679_2_gram21.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram21_run (by decide +kernel)

def box27679_2_gram19 : Tree 12 := .split 27 0x85a775bab543547175bab5435471a82175bab793b543a1725471a8972197984097409140b384b084b083914390438043734170414031 1 7 (-133746390781251) box27679_2_gram20 box27679_2_gram21
private theorem box27679_2_gram19_checked : box27679_2_gram19.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram15_right = true :=
  Tree.checkToFrom_split_eq box27679_2_gram19_run box27679_2_gram19_left_eq box27679_2_gram19_right_eq box27679_2_gram20_checked box27679_2_gram21_checked

def box27679_2_gram15 : Tree 12 := .split 2 0x82717531 3 4 (143904922822373) box27679_2_gram16 box27679_2_gram19
private theorem box27679_2_gram15_checked : box27679_2_gram15.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram14_left = true :=
  Tree.checkToFrom_split_eq box27679_2_gram15_run box27679_2_gram15_left_eq box27679_2_gram15_right_eq box27679_2_gram16_checked box27679_2_gram19_checked

private theorem box27679_2_gram22_run : box27679_2_gram14_right.bind (run row27679Orientation.signs 0 0x0) = box27679_2_gram14_right :=
  run_from_zero row27679Orientation.signs 0 box27679_2_gram14_right

private def box27679_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram14_right 0 0 3 4 (143904922822373) false).map Grid.toRows)
private def box27679_2_gram22_left : Option (Grid 12) := box27679_2_gram22_leftRows.map Grid.ofRows
private theorem box27679_2_gram22_left_eq : splitChild? row27679Orientation.signs box27679_2_gram14_right 0 0 3 4 (143904922822373) false = box27679_2_gram22_left := by decide +kernel

private def box27679_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram14_right 0 0 3 4 (143904922822373) true).map Grid.toRows)
private def box27679_2_gram22_right : Option (Grid 12) := box27679_2_gram22_rightRows.map Grid.ofRows
private theorem box27679_2_gram22_right_eq : splitChild? row27679Orientation.signs box27679_2_gram14_right 0 0 3 4 (143904922822373) true = box27679_2_gram22_right := by decide +kernel

private def box27679_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram22_left.bind (run row27679Orientation.signs 4 0x9043754154314031))).map Grid.toRows)
private def box27679_2_gram23_run0 : Option (Grid 12) := box27679_2_gram23_run0Rows.map Grid.ofRows
private theorem box27679_2_gram23_run0_eq : (box27679_2_gram22_left.bind (run row27679Orientation.signs 4 0x9043754154314031)) = box27679_2_gram23_run0 := by decide +kernel

private theorem box27679_2_gram23_run : box27679_2_gram22_left.bind (run row27679Orientation.signs 4 0x9043754154314031) = box27679_2_gram23_run0 :=
  box27679_2_gram23_run0_eq

private def box27679_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram23_run0 0 0 1 7 (-112293143352639) false).map Grid.toRows)
private def box27679_2_gram23_left : Option (Grid 12) := box27679_2_gram23_leftRows.map Grid.ofRows
private theorem box27679_2_gram23_left_eq : splitChild? row27679Orientation.signs box27679_2_gram23_run0 0 0 1 7 (-112293143352639) false = box27679_2_gram23_left := by decide +kernel

private def box27679_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram23_run0 0 0 1 7 (-112293143352639) true).map Grid.toRows)
private def box27679_2_gram23_right : Option (Grid 12) := box27679_2_gram23_rightRows.map Grid.ofRows
private theorem box27679_2_gram23_right_eq : splitChild? row27679Orientation.signs box27679_2_gram23_run0 0 0 1 7 (-112293143352639) true = box27679_2_gram23_right := by decide +kernel

private def box27679_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram23_left.bind (run row27679Orientation.signs 22 0x5471a821a4738273a3877563a132a82121303210827321303210a397a3879740213082713271754173417041))).map Grid.toRows)
private def box27679_2_gram24_run0 : Option (Grid 12) := box27679_2_gram24_run0Rows.map Grid.ofRows
private theorem box27679_2_gram24_run0_eq : (box27679_2_gram23_left.bind (run row27679Orientation.signs 22 0x5471a821a4738273a3877563a132a82121303210827321303210a397a3879740213082713271754173417041)) = box27679_2_gram24_run0 := by decide +kernel

private theorem box27679_2_gram24_run : box27679_2_gram23_left.bind (run row27679Orientation.signs 22 0x5471a821a4738273a3877563a132a82121303210827321303210a397a3879740213082713271754173417041) = box27679_2_gram24_run0 :=
  box27679_2_gram24_run0_eq

private def box27679_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram24_run0 0 0 3 4 (133739711482883) false).map Grid.toRows)
private def box27679_2_gram24_left : Option (Grid 12) := box27679_2_gram24_leftRows.map Grid.ofRows
private theorem box27679_2_gram24_left_eq : splitChild? row27679Orientation.signs box27679_2_gram24_run0 0 0 3 4 (133739711482883) false = box27679_2_gram24_left := by decide +kernel

private def box27679_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram24_run0 0 0 3 4 (133739711482883) true).map Grid.toRows)
private def box27679_2_gram24_right : Option (Grid 12) := box27679_2_gram24_rightRows.map Grid.ofRows
private theorem box27679_2_gram24_right_eq : splitChild? row27679Orientation.signs box27679_2_gram24_run0 0 0 3 4 (133739711482883) true = box27679_2_gram24_right := by decide +kernel

private def box27679_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram24_left.bind (run row27679Orientation.signs 4 0x71a5a174a4535341))).map Grid.toRows)
private def box27679_2_gram25_run0 : Option (Grid 12) := box27679_2_gram25_run0Rows.map Grid.ofRows
private theorem box27679_2_gram25_run0_eq : (box27679_2_gram24_left.bind (run row27679Orientation.signs 4 0x71a5a174a4535341)) = box27679_2_gram25_run0 := by decide +kernel

private theorem box27679_2_gram25_run : box27679_2_gram24_left.bind (run row27679Orientation.signs 4 0x71a5a174a4535341) = box27679_2_gram25_run0 :=
  box27679_2_gram25_run0_eq

def box27679_2_gram25 : Tree 12 := .close 4 0x71a5a174a4535341
private theorem box27679_2_gram25_checked : box27679_2_gram25.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram24_left = true :=
  Tree.checkToFrom_close_eq box27679_2_gram25_run (by decide +kernel)

private def box27679_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram24_right.bind (run row27679Orientation.signs 9 0xa175a17475a3a4535471a397a38775637341))).map Grid.toRows)
private def box27679_2_gram26_run0 : Option (Grid 12) := box27679_2_gram26_run0Rows.map Grid.ofRows
private theorem box27679_2_gram26_run0_eq : (box27679_2_gram24_right.bind (run row27679Orientation.signs 9 0xa175a17475a3a4535471a397a38775637341)) = box27679_2_gram26_run0 := by decide +kernel

private theorem box27679_2_gram26_run : box27679_2_gram24_right.bind (run row27679Orientation.signs 9 0xa175a17475a3a4535471a397a38775637341) = box27679_2_gram26_run0 :=
  box27679_2_gram26_run0_eq

def box27679_2_gram26 : Tree 12 := .close 9 0xa175a17475a3a4535471a397a38775637341
private theorem box27679_2_gram26_checked : box27679_2_gram26.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram24_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram26_run (by decide +kernel)

def box27679_2_gram24 : Tree 12 := .split 22 0x5471a821a4738273a3877563a132a82121303210827321303210a397a3879740213082713271754173417041 3 4 (133739711482883) box27679_2_gram25 box27679_2_gram26
private theorem box27679_2_gram24_checked : box27679_2_gram24.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram23_left = true :=
  Tree.checkToFrom_split_eq box27679_2_gram24_run box27679_2_gram24_left_eq box27679_2_gram24_right_eq box27679_2_gram25_checked box27679_2_gram26_checked

private def box27679_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram23_right.bind (run row27679Orientation.signs 7 0xa897703198409740807373417041))).map Grid.toRows)
private def box27679_2_gram27_run0 : Option (Grid 12) := box27679_2_gram27_run0Rows.map Grid.ofRows
private theorem box27679_2_gram27_run0_eq : (box27679_2_gram23_right.bind (run row27679Orientation.signs 7 0xa897703198409740807373417041)) = box27679_2_gram27_run0 := by decide +kernel

private theorem box27679_2_gram27_run : box27679_2_gram23_right.bind (run row27679Orientation.signs 7 0xa897703198409740807373417041) = box27679_2_gram27_run0 :=
  box27679_2_gram27_run0_eq

private def box27679_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram27_run0 0 0 3 4 (133739711482883) false).map Grid.toRows)
private def box27679_2_gram27_left : Option (Grid 12) := box27679_2_gram27_leftRows.map Grid.ofRows
private theorem box27679_2_gram27_left_eq : splitChild? row27679Orientation.signs box27679_2_gram27_run0 0 0 3 4 (133739711482883) false = box27679_2_gram27_left := by decide +kernel

private def box27679_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram27_run0 0 0 3 4 (133739711482883) true).map Grid.toRows)
private def box27679_2_gram27_right : Option (Grid 12) := box27679_2_gram27_rightRows.map Grid.ofRows
private theorem box27679_2_gram27_right_eq : splitChild? row27679Orientation.signs box27679_2_gram27_run0 0 0 3 4 (133739711482883) true = box27679_2_gram27_right := by decide +kernel

private def box27679_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram27_left.bind (run row27679Orientation.signs 17 0x71a5a174a4535481847185a7a897a397a38781939873756398439143754173415431))).map Grid.toRows)
private def box27679_2_gram28_run0 : Option (Grid 12) := box27679_2_gram28_run0Rows.map Grid.ofRows
private theorem box27679_2_gram28_run0_eq : (box27679_2_gram27_left.bind (run row27679Orientation.signs 17 0x71a5a174a4535481847185a7a897a397a38781939873756398439143754173415431)) = box27679_2_gram28_run0 := by decide +kernel

private theorem box27679_2_gram28_run : box27679_2_gram27_left.bind (run row27679Orientation.signs 17 0x71a5a174a4535481847185a7a897a397a38781939873756398439143754173415431) = box27679_2_gram28_run0 :=
  box27679_2_gram28_run0_eq

def box27679_2_gram28 : Tree 12 := .close 17 0x71a5a174a4535481847185a7a897a397a38781939873756398439143754173415431
private theorem box27679_2_gram28_checked : box27679_2_gram28.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram27_left = true :=
  Tree.checkToFrom_close_eq box27679_2_gram28_run (by decide +kernel)

private def box27679_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram27_right.bind (run row27679Orientation.signs 32 0x81b991b8b1a5a175a17475a3a453b571547175baa397a387b584b18481939873a473b781847154718531974085a7a897a387b184b1938193b7839873984391439043734170414031))).map Grid.toRows)
private def box27679_2_gram29_run0 : Option (Grid 12) := box27679_2_gram29_run0Rows.map Grid.ofRows
private theorem box27679_2_gram29_run0_eq : (box27679_2_gram27_right.bind (run row27679Orientation.signs 32 0x81b991b8b1a5a175a17475a3a453b571547175baa397a387b584b18481939873a473b781847154718531974085a7a897a387b184b1938193b7839873984391439043734170414031)) = box27679_2_gram29_run0 := by decide +kernel

private def box27679_2_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram29_run0.bind (run row27679Orientation.signs 4 0x81b991b8b1a5a175))).map Grid.toRows)
private def box27679_2_gram29_run32 : Option (Grid 12) := box27679_2_gram29_run32Rows.map Grid.ofRows
private theorem box27679_2_gram29_run32_eq : (box27679_2_gram29_run0.bind (run row27679Orientation.signs 4 0x81b991b8b1a5a175)) = box27679_2_gram29_run32 := by decide +kernel

private theorem box27679_2_gram29_run : box27679_2_gram27_right.bind (run row27679Orientation.signs 36 0x81b991b8b1a5a175a17475a3a453b571547175baa397a387b584b18481939873a473b781847154718531974085a7a897a387b184b1938193b7839873984391439043734170414031) = box27679_2_gram29_run32 :=
  run_from_eq row27679Orientation.signs 32 4 0x81b991b8b1a5a175a17475a3a453b571547175baa397a387b584b18481939873a473b781847154718531974085a7a897a387b184b1938193b7839873984391439043734170414031 box27679_2_gram29_run0_eq (box27679_2_gram29_run32_eq)

def box27679_2_gram29 : Tree 12 := .close 36 0x81b991b8b1a5a175a17475a3a453b571547175baa397a387b584b18481939873a473b781847154718531974085a7a897a387b184b1938193b7839873984391439043734170414031
private theorem box27679_2_gram29_checked : box27679_2_gram29.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram27_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram29_run (by decide +kernel)

def box27679_2_gram27 : Tree 12 := .split 7 0xa897703198409740807373417041 3 4 (133739711482883) box27679_2_gram28 box27679_2_gram29
private theorem box27679_2_gram27_checked : box27679_2_gram27.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram23_right = true :=
  Tree.checkToFrom_split_eq box27679_2_gram27_run box27679_2_gram27_left_eq box27679_2_gram27_right_eq box27679_2_gram28_checked box27679_2_gram29_checked

def box27679_2_gram23 : Tree 12 := .split 4 0x9043754154314031 1 7 (-112293143352639) box27679_2_gram24 box27679_2_gram27
private theorem box27679_2_gram23_checked : box27679_2_gram23.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram22_left = true :=
  Tree.checkToFrom_split_eq box27679_2_gram23_run box27679_2_gram23_left_eq box27679_2_gram23_right_eq box27679_2_gram24_checked box27679_2_gram27_checked

private def box27679_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram22_right.bind (run row27679Orientation.signs 5 0x90319140b38491434031))).map Grid.toRows)
private def box27679_2_gram30_run0 : Option (Grid 12) := box27679_2_gram30_run0Rows.map Grid.ofRows
private theorem box27679_2_gram30_run0_eq : (box27679_2_gram22_right.bind (run row27679Orientation.signs 5 0x90319140b38491434031)) = box27679_2_gram30_run0 := by decide +kernel

private theorem box27679_2_gram30_run : box27679_2_gram22_right.bind (run row27679Orientation.signs 5 0x90319140b38491434031) = box27679_2_gram30_run0 :=
  box27679_2_gram30_run0_eq

private def box27679_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram30_run0 0 0 1 7 (-112293143352639) false).map Grid.toRows)
private def box27679_2_gram30_left : Option (Grid 12) := box27679_2_gram30_leftRows.map Grid.ofRows
private theorem box27679_2_gram30_left_eq : splitChild? row27679Orientation.signs box27679_2_gram30_run0 0 0 1 7 (-112293143352639) false = box27679_2_gram30_left := by decide +kernel

private def box27679_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram30_run0 0 0 1 7 (-112293143352639) true).map Grid.toRows)
private def box27679_2_gram30_right : Option (Grid 12) := box27679_2_gram30_rightRows.map Grid.ofRows
private theorem box27679_2_gram30_right_eq : splitChild? row27679Orientation.signs box27679_2_gram30_run0 0 0 1 7 (-112293143352639) true = box27679_2_gram30_right := by decide +kernel

private def box27679_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram30_left.bind (run row27679Orientation.signs 6 0x547132709740756373417041))).map Grid.toRows)
private def box27679_2_gram31_run0 : Option (Grid 12) := box27679_2_gram31_run0Rows.map Grid.ofRows
private theorem box27679_2_gram31_run0_eq : (box27679_2_gram30_left.bind (run row27679Orientation.signs 6 0x547132709740756373417041)) = box27679_2_gram31_run0 := by decide +kernel

private theorem box27679_2_gram31_run : box27679_2_gram30_left.bind (run row27679Orientation.signs 6 0x547132709740756373417041) = box27679_2_gram31_run0 :=
  box27679_2_gram31_run0_eq

private def box27679_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram31_run0 0 0 3 4 (154070134161863) false).map Grid.toRows)
private def box27679_2_gram31_left : Option (Grid 12) := box27679_2_gram31_leftRows.map Grid.ofRows
private theorem box27679_2_gram31_left_eq : splitChild? row27679Orientation.signs box27679_2_gram31_run0 0 0 3 4 (154070134161863) false = box27679_2_gram31_left := by decide +kernel

private def box27679_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram31_run0 0 0 3 4 (154070134161863) true).map Grid.toRows)
private def box27679_2_gram31_right : Option (Grid 12) := box27679_2_gram31_rightRows.map Grid.ofRows
private theorem box27679_2_gram31_right_eq : splitChild? row27679Orientation.signs box27679_2_gram31_run0 0 0 3 4 (154070134161863) true = box27679_2_gram31_right := by decide +kernel

private def box27679_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram31_left.bind (run row27679Orientation.signs 32 0xb0a4b054a054a073a453a471a3415431b49053a7a387a475a175a174a854a354b054a05475a3a4535043a4715471537175ba85a7a397a38775a3b793a132a971a8219740b54081302130851075baa397a387b084b793b08382738073b5439143904380433271754173417041504154314031))).map Grid.toRows)
private def box27679_2_gram32_run0 : Option (Grid 12) := box27679_2_gram32_run0Rows.map Grid.ofRows
private theorem box27679_2_gram32_run0_eq : (box27679_2_gram31_left.bind (run row27679Orientation.signs 32 0xb0a4b054a054a073a453a471a3415431b49053a7a387a475a175a174a854a354b054a05475a3a4535043a4715471537175ba85a7a397a38775a3b793a132a971a8219740b54081302130851075baa397a387b084b793b08382738073b5439143904380433271754173417041504154314031)) = box27679_2_gram32_run0 := by decide +kernel

private def box27679_2_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram32_run0.bind (run row27679Orientation.signs 25 0xb0a4b054a054a073a453a471a3415431b49053a7a387a475a175a174a854a354b054a05475a3a4535043a4715471537175ba))).map Grid.toRows)
private def box27679_2_gram32_run32 : Option (Grid 12) := box27679_2_gram32_run32Rows.map Grid.ofRows
private theorem box27679_2_gram32_run32_eq : (box27679_2_gram32_run0.bind (run row27679Orientation.signs 25 0xb0a4b054a054a073a453a471a3415431b49053a7a387a475a175a174a854a354b054a05475a3a4535043a4715471537175ba)) = box27679_2_gram32_run32 := by decide +kernel

private theorem box27679_2_gram32_run : box27679_2_gram31_left.bind (run row27679Orientation.signs 57 0xb0a4b054a054a073a453a471a3415431b49053a7a387a475a175a174a854a354b054a05475a3a4535043a4715471537175ba85a7a397a38775a3b793a132a971a8219740b54081302130851075baa397a387b084b793b08382738073b5439143904380433271754173417041504154314031) = box27679_2_gram32_run32 :=
  run_from_eq row27679Orientation.signs 32 25 0xb0a4b054a054a073a453a471a3415431b49053a7a387a475a175a174a854a354b054a05475a3a4535043a4715471537175ba85a7a397a38775a3b793a132a971a8219740b54081302130851075baa397a387b084b793b08382738073b5439143904380433271754173417041504154314031 box27679_2_gram32_run0_eq (box27679_2_gram32_run32_eq)

def box27679_2_gram32 : Tree 12 := .close 57 0xb0a4b054a054a073a453a471a3415431b49053a7a387a475a175a174a854a354b054a05475a3a4535043a4715471537175ba85a7a397a38775a3b793a132a971a8219740b54081302130851075baa397a387b084b793b08382738073b5439143904380433271754173417041504154314031
private theorem box27679_2_gram32_checked : box27679_2_gram32.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram31_left = true :=
  Tree.checkToFrom_close_eq box27679_2_gram32_run (by decide +kernel)

private def box27679_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram31_right.bind (run row27679Orientation.signs 32 0xa0b9b097b7a5a965a065b084b05475a3a973a673a07360737563a6536072a35276329571547153415041a321b490b54075baa3976397a387a0875296a175b0842174b05475637653b5435043763295715471a821427075ba63974297b79321737563b54376325471b49092703270974075bab384b084b793b0838073b543914390438043734170414031))).map Grid.toRows)
private def box27679_2_gram33_run0 : Option (Grid 12) := box27679_2_gram33_run0Rows.map Grid.ofRows
private theorem box27679_2_gram33_run0_eq : (box27679_2_gram31_right.bind (run row27679Orientation.signs 32 0xa0b9b097b7a5a965a065b084b05475a3a973a673a07360737563a6536072a35276329571547153415041a321b490b54075baa3976397a387a0875296a175b0842174b05475637653b5435043763295715471a821427075ba63974297b79321737563b54376325471b49092703270974075bab384b084b793b0838073b543914390438043734170414031)) = box27679_2_gram33_run0 := by decide +kernel

private def box27679_2_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram33_run0.bind (run row27679Orientation.signs 32 0xa0b9b097b7a5a965a065b084b05475a3a973a673a07360737563a6536072a35276329571547153415041a321b490b54075baa3976397a387a0875296a175b0842174b05475637653b543))).map Grid.toRows)
private def box27679_2_gram33_run32 : Option (Grid 12) := box27679_2_gram33_run32Rows.map Grid.ofRows
private theorem box27679_2_gram33_run32_eq : (box27679_2_gram33_run0.bind (run row27679Orientation.signs 32 0xa0b9b097b7a5a965a065b084b05475a3a973a673a07360737563a6536072a35276329571547153415041a321b490b54075baa3976397a387a0875296a175b0842174b05475637653b543)) = box27679_2_gram33_run32 := by decide +kernel

private def box27679_2_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram33_run32.bind (run row27679Orientation.signs 5 0xa0b9b097b7a5a965a065))).map Grid.toRows)
private def box27679_2_gram33_run64 : Option (Grid 12) := box27679_2_gram33_run64Rows.map Grid.ofRows
private theorem box27679_2_gram33_run64_eq : (box27679_2_gram33_run32.bind (run row27679Orientation.signs 5 0xa0b9b097b7a5a965a065)) = box27679_2_gram33_run64 := by decide +kernel

private theorem box27679_2_gram33_run : box27679_2_gram31_right.bind (run row27679Orientation.signs 69 0xa0b9b097b7a5a965a065b084b05475a3a973a673a07360737563a6536072a35276329571547153415041a321b490b54075baa3976397a387a0875296a175b0842174b05475637653b5435043763295715471a821427075ba63974297b79321737563b54376325471b49092703270974075bab384b084b793b0838073b543914390438043734170414031) = box27679_2_gram33_run64 :=
  run_from_eq row27679Orientation.signs 32 37 0xa0b9b097b7a5a965a065b084b05475a3a973a673a07360737563a6536072a35276329571547153415041a321b490b54075baa3976397a387a0875296a175b0842174b05475637653b5435043763295715471a821427075ba63974297b79321737563b54376325471b49092703270974075bab384b084b793b0838073b543914390438043734170414031 box27679_2_gram33_run0_eq (run_from_eq row27679Orientation.signs 32 5 0xa0b9b097b7a5a965a065b084b05475a3a973a673a07360737563a6536072a35276329571547153415041a321b490b54075baa3976397a387a0875296a175b0842174b05475637653b543 box27679_2_gram33_run32_eq (box27679_2_gram33_run64_eq))

def box27679_2_gram33 : Tree 12 := .close 69 0xa0b9b097b7a5a965a065b084b05475a3a973a673a07360737563a6536072a35276329571547153415041a321b490b54075baa3976397a387a0875296a175b0842174b05475637653b5435043763295715471a821427075ba63974297b79321737563b54376325471b49092703270974075bab384b084b793b0838073b543914390438043734170414031
private theorem box27679_2_gram33_checked : box27679_2_gram33.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram31_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram33_run (by decide +kernel)

def box27679_2_gram31 : Tree 12 := .split 6 0x547132709740756373417041 3 4 (154070134161863) box27679_2_gram32 box27679_2_gram33
private theorem box27679_2_gram31_checked : box27679_2_gram31.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram30_left = true :=
  Tree.checkToFrom_split_eq box27679_2_gram31_run box27679_2_gram31_left_eq box27679_2_gram31_right_eq box27679_2_gram32_checked box27679_2_gram33_checked

private def box27679_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram30_right.bind (run row27679Orientation.signs 7 0xa897987132709740547173417041))).map Grid.toRows)
private def box27679_2_gram34_run0 : Option (Grid 12) := box27679_2_gram34_run0Rows.map Grid.ofRows
private theorem box27679_2_gram34_run0_eq : (box27679_2_gram30_right.bind (run row27679Orientation.signs 7 0xa897987132709740547173417041)) = box27679_2_gram34_run0 := by decide +kernel

private theorem box27679_2_gram34_run : box27679_2_gram30_right.bind (run row27679Orientation.signs 7 0xa897987132709740547173417041) = box27679_2_gram34_run0 :=
  box27679_2_gram34_run0_eq

private def box27679_2_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram34_run0 0 0 3 4 (154070134161863) false).map Grid.toRows)
private def box27679_2_gram34_left : Option (Grid 12) := box27679_2_gram34_leftRows.map Grid.ofRows
private theorem box27679_2_gram34_left_eq : splitChild? row27679Orientation.signs box27679_2_gram34_run0 0 0 3 4 (154070134161863) false = box27679_2_gram34_left := by decide +kernel

private def box27679_2_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram34_run0 0 0 3 4 (154070134161863) true).map Grid.toRows)
private def box27679_2_gram34_right : Option (Grid 12) := box27679_2_gram34_rightRows.map Grid.ofRows
private theorem box27679_2_gram34_right_eq : splitChild? row27679Orientation.signs box27679_2_gram34_run0 0 0 3 4 (154070134161863) true = box27679_2_gram34_right := by decide +kernel

private def box27679_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram34_left.bind (run row27679Orientation.signs 32 0x71b9b7a5b1a5a175b584b184a17475a38573a4537532547153418521b49085a7a3875296b1a5a174a854a354b05475a3a453b54395718571a471547185a75097a387b08475a352a3a132847175baa897a397a387b7938193987382732173b54398719571a8219270327098409740b083827381732173807391439043804375417341704154314031))).map Grid.toRows)
private def box27679_2_gram35_run0 : Option (Grid 12) := box27679_2_gram35_run0Rows.map Grid.ofRows
private theorem box27679_2_gram35_run0_eq : (box27679_2_gram34_left.bind (run row27679Orientation.signs 32 0x71b9b7a5b1a5a175b584b184a17475a38573a4537532547153418521b49085a7a3875296b1a5a174a854a354b05475a3a453b54395718571a471547185a75097a387b08475a352a3a132847175baa897a397a387b7938193987382732173b54398719571a8219270327098409740b083827381732173807391439043804375417341704154314031)) = box27679_2_gram35_run0 := by decide +kernel

private def box27679_2_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram35_run0.bind (run row27679Orientation.signs 32 0x71b9b7a5b1a5a175b584b184a17475a38573a4537532547153418521b49085a7a3875296b1a5a174a854a354b05475a3a453b54395718571a471547185a75097a387b08475a352a3))).map Grid.toRows)
private def box27679_2_gram35_run32 : Option (Grid 12) := box27679_2_gram35_run32Rows.map Grid.ofRows
private theorem box27679_2_gram35_run32_eq : (box27679_2_gram35_run0.bind (run row27679Orientation.signs 32 0x71b9b7a5b1a5a175b584b184a17475a38573a4537532547153418521b49085a7a3875296b1a5a174a854a354b05475a3a453b54395718571a471547185a75097a387b08475a352a3)) = box27679_2_gram35_run32 := by decide +kernel

private def box27679_2_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram35_run32.bind (run row27679Orientation.signs 4 0x71b9b7a5b1a5a175))).map Grid.toRows)
private def box27679_2_gram35_run64 : Option (Grid 12) := box27679_2_gram35_run64Rows.map Grid.ofRows
private theorem box27679_2_gram35_run64_eq : (box27679_2_gram35_run32.bind (run row27679Orientation.signs 4 0x71b9b7a5b1a5a175)) = box27679_2_gram35_run64 := by decide +kernel

private theorem box27679_2_gram35_run : box27679_2_gram34_left.bind (run row27679Orientation.signs 68 0x71b9b7a5b1a5a175b584b184a17475a38573a4537532547153418521b49085a7a3875296b1a5a174a854a354b05475a3a453b54395718571a471547185a75097a387b08475a352a3a132847175baa897a397a387b7938193987382732173b54398719571a8219270327098409740b083827381732173807391439043804375417341704154314031) = box27679_2_gram35_run64 :=
  run_from_eq row27679Orientation.signs 32 36 0x71b9b7a5b1a5a175b584b184a17475a38573a4537532547153418521b49085a7a3875296b1a5a174a854a354b05475a3a453b54395718571a471547185a75097a387b08475a352a3a132847175baa897a397a387b7938193987382732173b54398719571a8219270327098409740b083827381732173807391439043804375417341704154314031 box27679_2_gram35_run0_eq (run_from_eq row27679Orientation.signs 32 4 0x71b9b7a5b1a5a175b584b184a17475a38573a4537532547153418521b49085a7a3875296b1a5a174a854a354b05475a3a453b54395718571a471547185a75097a387b08475a352a3 box27679_2_gram35_run32_eq (box27679_2_gram35_run64_eq))

def box27679_2_gram35 : Tree 12 := .close 68 0x71b9b7a5b1a5a175b584b184a17475a38573a4537532547153418521b49085a7a3875296b1a5a174a854a354b05475a3a453b54395718571a471547185a75097a387b08475a352a3a132847175baa897a397a387b7938193987382732173b54398719571a8219270327098409740b083827381732173807391439043804375417341704154314031
private theorem box27679_2_gram35_checked : box27679_2_gram35.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram34_left = true :=
  Tree.checkToFrom_close_eq box27679_2_gram35_run (by decide +kernel)

private def box27679_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram34_right.bind (run row27679Orientation.signs 32 0x73523251754154315231213053a7a38732a67596529676a532a5a375a854a35475a3a673a653a4537632753295718571a4715471a32185a76397a3875296a17575a352a3a1329571a821a387a175217475a375637632a821427075baa39763974297b79382732173b54376329270327097409140a387b38491439043734170414031))).map Grid.toRows)
private def box27679_2_gram36_run0 : Option (Grid 12) := box27679_2_gram36_run0Rows.map Grid.ofRows
private theorem box27679_2_gram36_run0_eq : (box27679_2_gram34_right.bind (run row27679Orientation.signs 32 0x73523251754154315231213053a7a38732a67596529676a532a5a375a854a35475a3a673a653a4537632753295718571a4715471a32185a76397a3875296a17575a352a3a1329571a821a387a175217475a375637632a821427075baa39763974297b79382732173b54376329270327097409140a387b38491439043734170414031)) = box27679_2_gram36_run0 := by decide +kernel

private def box27679_2_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram36_run0.bind (run row27679Orientation.signs 32 0x73523251754154315231213053a7a38732a67596529676a532a5a375a854a35475a3a673a653a4537632753295718571a4715471a32185a76397a3875296a17575a3))).map Grid.toRows)
private def box27679_2_gram36_run32 : Option (Grid 12) := box27679_2_gram36_run32Rows.map Grid.ofRows
private theorem box27679_2_gram36_run32_eq : (box27679_2_gram36_run0.bind (run row27679Orientation.signs 32 0x73523251754154315231213053a7a38732a67596529676a532a5a375a854a35475a3a673a653a4537632753295718571a4715471a32185a76397a3875296a17575a3)) = box27679_2_gram36_run32 := by decide +kernel

private def box27679_2_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram36_run32.bind (run row27679Orientation.signs 1 0x7352))).map Grid.toRows)
private def box27679_2_gram36_run64 : Option (Grid 12) := box27679_2_gram36_run64Rows.map Grid.ofRows
private theorem box27679_2_gram36_run64_eq : (box27679_2_gram36_run32.bind (run row27679Orientation.signs 1 0x7352)) = box27679_2_gram36_run64 := by decide +kernel

private theorem box27679_2_gram36_run : box27679_2_gram34_right.bind (run row27679Orientation.signs 65 0x73523251754154315231213053a7a38732a67596529676a532a5a375a854a35475a3a673a653a4537632753295718571a4715471a32185a76397a3875296a17575a352a3a1329571a821a387a175217475a375637632a821427075baa39763974297b79382732173b54376329270327097409140a387b38491439043734170414031) = box27679_2_gram36_run64 :=
  run_from_eq row27679Orientation.signs 32 33 0x73523251754154315231213053a7a38732a67596529676a532a5a375a854a35475a3a673a653a4537632753295718571a4715471a32185a76397a3875296a17575a352a3a1329571a821a387a175217475a375637632a821427075baa39763974297b79382732173b54376329270327097409140a387b38491439043734170414031 box27679_2_gram36_run0_eq (run_from_eq row27679Orientation.signs 32 1 0x73523251754154315231213053a7a38732a67596529676a532a5a375a854a35475a3a673a653a4537632753295718571a4715471a32185a76397a3875296a17575a3 box27679_2_gram36_run32_eq (box27679_2_gram36_run64_eq))

def box27679_2_gram36 : Tree 12 := .close 65 0x73523251754154315231213053a7a38732a67596529676a532a5a375a854a35475a3a673a653a4537632753295718571a4715471a32185a76397a3875296a17575a352a3a1329571a821a387a175217475a375637632a821427075baa39763974297b79382732173b54376329270327097409140a387b38491439043734170414031
private theorem box27679_2_gram36_checked : box27679_2_gram36.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram34_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram36_run (by decide +kernel)

def box27679_2_gram34 : Tree 12 := .split 7 0xa897987132709740547173417041 3 4 (154070134161863) box27679_2_gram35 box27679_2_gram36
private theorem box27679_2_gram34_checked : box27679_2_gram34.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram30_right = true :=
  Tree.checkToFrom_split_eq box27679_2_gram34_run box27679_2_gram34_left_eq box27679_2_gram34_right_eq box27679_2_gram35_checked box27679_2_gram36_checked

def box27679_2_gram30 : Tree 12 := .split 5 0x90319140b38491434031 1 7 (-112293143352639) box27679_2_gram31 box27679_2_gram34
private theorem box27679_2_gram30_checked : box27679_2_gram30.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram22_right = true :=
  Tree.checkToFrom_split_eq box27679_2_gram30_run box27679_2_gram30_left_eq box27679_2_gram30_right_eq box27679_2_gram31_checked box27679_2_gram34_checked

def box27679_2_gram22 : Tree 12 := .split 0 0x0 3 4 (143904922822373) box27679_2_gram23 box27679_2_gram30
private theorem box27679_2_gram22_checked : box27679_2_gram22.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram14_right = true :=
  Tree.checkToFrom_split_eq box27679_2_gram22_run box27679_2_gram22_left_eq box27679_2_gram22_right_eq box27679_2_gram23_checked box27679_2_gram30_checked

def box27679_2_gram14 : Tree 12 := .split 1 0x5431 1 7 (-123019767066945) box27679_2_gram15 box27679_2_gram22
theorem box27679_2_gram14_checked : box27679_2_gram14.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box27679_2_gram14_run box27679_2_gram14_left_eq box27679_2_gram14_right_eq box27679_2_gram15_checked box27679_2_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

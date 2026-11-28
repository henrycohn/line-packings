module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27121 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27121_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27121Pattern row27121Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27121_1_start : Option (Grid 12) := box27121_1_startRows.map Grid.ofRows
private theorem box27121_1_start_eq : (some (angleStart row27121Pattern row27121Cuts (204157319045446, 204526754952379))) = box27121_1_start := by decide +kernel

private def box27121_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_1_start.bind (run row27121Orientation.signs 8 0xa2b742b6a153a0438591938190418531))).map Grid.toRows)
private def box27121_1_gram0_run0 : Option (Grid 12) := box27121_1_gram0_run0Rows.map Grid.ofRows
private theorem box27121_1_gram0_run0_eq : (box27121_1_start.bind (run row27121Orientation.signs 8 0xa2b742b6a153a0438591938190418531)) = box27121_1_gram0_run0 := by decide +kernel

private theorem box27121_1_gram0_run : box27121_1_start.bind (run row27121Orientation.signs 8 0xa2b742b6a153a0438591938190418531) = box27121_1_gram0_run0 :=
  box27121_1_gram0_run0_eq

private def box27121_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_1_gram0_run0 0 0 0 7 (109603744591009) false).map Grid.toRows)
private def box27121_1_gram0_left : Option (Grid 12) := box27121_1_gram0_leftRows.map Grid.ofRows
private theorem box27121_1_gram0_left_eq : splitChild? row27121Orientation.signs box27121_1_gram0_run0 0 0 0 7 (109603744591009) false = box27121_1_gram0_left := by decide +kernel

private def box27121_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_1_gram0_run0 0 0 0 7 (109603744591009) true).map Grid.toRows)
private def box27121_1_gram0_right : Option (Grid 12) := box27121_1_gram0_rightRows.map Grid.ofRows
private theorem box27121_1_gram0_right_eq : splitChild? row27121Orientation.signs box27121_1_gram0_run0 0 0 0 7 (109603744591009) true = box27121_1_gram0_right := by decide +kernel

private def box27121_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_1_gram0_left.bind (run row27121Orientation.signs 3 0xb0a7b0729072))).map Grid.toRows)
private def box27121_1_gram1_run0 : Option (Grid 12) := box27121_1_gram1_run0Rows.map Grid.ofRows
private theorem box27121_1_gram1_run0_eq : (box27121_1_gram0_left.bind (run row27121Orientation.signs 3 0xb0a7b0729072)) = box27121_1_gram1_run0 := by decide +kernel

private theorem box27121_1_gram1_run : box27121_1_gram0_left.bind (run row27121Orientation.signs 3 0xb0a7b0729072) = box27121_1_gram1_run0 :=
  box27121_1_gram1_run0_eq

private def box27121_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_1_gram1_run0 0 0 4 7 (-114977752519980) false).map Grid.toRows)
private def box27121_1_gram1_left : Option (Grid 12) := box27121_1_gram1_leftRows.map Grid.ofRows
private theorem box27121_1_gram1_left_eq : splitChild? row27121Orientation.signs box27121_1_gram1_run0 0 0 4 7 (-114977752519980) false = box27121_1_gram1_left := by decide +kernel

private def box27121_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_1_gram1_run0 0 0 4 7 (-114977752519980) true).map Grid.toRows)
private def box27121_1_gram1_right : Option (Grid 12) := box27121_1_gram1_rightRows.map Grid.ofRows
private theorem box27121_1_gram1_right_eq : splitChild? row27121Orientation.signs box27121_1_gram1_run0 0 0 4 7 (-114977752519980) true = box27121_1_gram1_right := by decide +kernel

private def box27121_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_1_gram1_left.bind (run row27121Orientation.signs 18 0x73949375739473a0a053509790a793757394a953937573a0a05350975043549771a47394))).map Grid.toRows)
private def box27121_1_gram2_run0 : Option (Grid 12) := box27121_1_gram2_run0Rows.map Grid.ofRows
private theorem box27121_1_gram2_run0_eq : (box27121_1_gram1_left.bind (run row27121Orientation.signs 18 0x73949375739473a0a053509790a793757394a953937573a0a05350975043549771a47394)) = box27121_1_gram2_run0 := by decide +kernel

private theorem box27121_1_gram2_run : box27121_1_gram1_left.bind (run row27121Orientation.signs 18 0x73949375739473a0a053509790a793757394a953937573a0a05350975043549771a47394) = box27121_1_gram2_run0 :=
  box27121_1_gram2_run0_eq

private def box27121_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_1_gram2_run0 0 0 0 7 (62142239410324) false).map Grid.toRows)
private def box27121_1_gram2_left : Option (Grid 12) := box27121_1_gram2_leftRows.map Grid.ofRows
private theorem box27121_1_gram2_left_eq : splitChild? row27121Orientation.signs box27121_1_gram2_run0 0 0 0 7 (62142239410324) false = box27121_1_gram2_left := by decide +kernel

private def box27121_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_1_gram2_run0 0 0 0 7 (62142239410324) true).map Grid.toRows)
private def box27121_1_gram2_right : Option (Grid 12) := box27121_1_gram2_rightRows.map Grid.ofRows
private theorem box27121_1_gram2_right_eq : splitChild? row27121Orientation.signs box27121_1_gram2_run0 0 0 0 7 (62142239410324) true = box27121_1_gram2_right := by decide +kernel

private def box27121_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_1_gram2_left.bind (run row27121Orientation.signs 5 0x70537341504154707130))).map Grid.toRows)
private def box27121_1_gram3_run0 : Option (Grid 12) := box27121_1_gram3_run0Rows.map Grid.ofRows
private theorem box27121_1_gram3_run0_eq : (box27121_1_gram2_left.bind (run row27121Orientation.signs 5 0x70537341504154707130)) = box27121_1_gram3_run0 := by decide +kernel

private theorem box27121_1_gram3_run : box27121_1_gram2_left.bind (run row27121Orientation.signs 5 0x70537341504154707130) = box27121_1_gram3_run0 :=
  box27121_1_gram3_run0_eq

def box27121_1_gram3 : Tree 12 := .close 5 0x70537341504154707130
private theorem box27121_1_gram3_checked : box27121_1_gram3.checkToFrom row27121Orientation.signs (fun _ => false) box27121_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box27121_1_gram3_run (by decide +kernel)

private def box27121_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_1_gram2_right.bind (run row27121Orientation.signs 8 0x90759074509190517490509790759072))).map Grid.toRows)
private def box27121_1_gram4_run0 : Option (Grid 12) := box27121_1_gram4_run0Rows.map Grid.ofRows
private theorem box27121_1_gram4_run0_eq : (box27121_1_gram2_right.bind (run row27121Orientation.signs 8 0x90759074509190517490509790759072)) = box27121_1_gram4_run0 := by decide +kernel

private theorem box27121_1_gram4_run : box27121_1_gram2_right.bind (run row27121Orientation.signs 8 0x90759074509190517490509790759072) = box27121_1_gram4_run0 :=
  box27121_1_gram4_run0_eq

def box27121_1_gram4 : Tree 12 := .close 8 0x90759074509190517490509790759072
private theorem box27121_1_gram4_checked : box27121_1_gram4.checkToFrom row27121Orientation.signs (fun _ => false) box27121_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box27121_1_gram4_run (by decide +kernel)

def box27121_1_gram2 : Tree 12 := .split 18 0x73949375739473a0a053509790a793757394a953937573a0a05350975043549771a47394 0 7 (62142239410324) box27121_1_gram3 box27121_1_gram4
private theorem box27121_1_gram2_checked : box27121_1_gram2.checkToFrom row27121Orientation.signs (fun _ => false) box27121_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27121_1_gram2_run box27121_1_gram2_left_eq box27121_1_gram2_right_eq box27121_1_gram3_checked box27121_1_gram4_checked

private def box27121_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_1_gram1_right.bind (run row27121Orientation.signs 5 0x706476b26072b7407640))).map Grid.toRows)
private def box27121_1_gram5_run0 : Option (Grid 12) := box27121_1_gram5_run0Rows.map Grid.ofRows
private theorem box27121_1_gram5_run0_eq : (box27121_1_gram1_right.bind (run row27121Orientation.signs 5 0x706476b26072b7407640)) = box27121_1_gram5_run0 := by decide +kernel

private theorem box27121_1_gram5_run : box27121_1_gram1_right.bind (run row27121Orientation.signs 5 0x706476b26072b7407640) = box27121_1_gram5_run0 :=
  box27121_1_gram5_run0_eq

def box27121_1_gram5 : Tree 12 := .close 5 0x706476b26072b7407640
private theorem box27121_1_gram5_checked : box27121_1_gram5.checkToFrom row27121Orientation.signs (fun _ => false) box27121_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box27121_1_gram5_run (by decide +kernel)

def box27121_1_gram1 : Tree 12 := .split 3 0xb0a7b0729072 4 7 (-114977752519980) box27121_1_gram2 box27121_1_gram5
private theorem box27121_1_gram1_checked : box27121_1_gram1.checkToFrom row27121Orientation.signs (fun _ => false) box27121_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27121_1_gram1_run box27121_1_gram1_left_eq box27121_1_gram1_right_eq box27121_1_gram2_checked box27121_1_gram5_checked

private def box27121_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_1_gram0_right.bind (run row27121Orientation.signs 3 0xb064b0727320))).map Grid.toRows)
private def box27121_1_gram6_run0 : Option (Grid 12) := box27121_1_gram6_run0Rows.map Grid.ofRows
private theorem box27121_1_gram6_run0_eq : (box27121_1_gram0_right.bind (run row27121Orientation.signs 3 0xb064b0727320)) = box27121_1_gram6_run0 := by decide +kernel

private theorem box27121_1_gram6_run : box27121_1_gram0_right.bind (run row27121Orientation.signs 3 0xb064b0727320) = box27121_1_gram6_run0 :=
  box27121_1_gram6_run0_eq

private def box27121_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_1_gram6_run0 0 0 4 7 (-114977752519980) false).map Grid.toRows)
private def box27121_1_gram6_left : Option (Grid 12) := box27121_1_gram6_leftRows.map Grid.ofRows
private theorem box27121_1_gram6_left_eq : splitChild? row27121Orientation.signs box27121_1_gram6_run0 0 0 4 7 (-114977752519980) false = box27121_1_gram6_left := by decide +kernel

private def box27121_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_1_gram6_run0 0 0 4 7 (-114977752519980) true).map Grid.toRows)
private def box27121_1_gram6_right : Option (Grid 12) := box27121_1_gram6_rightRows.map Grid.ofRows
private theorem box27121_1_gram6_right_eq : splitChild? row27121Orientation.signs box27121_1_gram6_run0 0 0 4 7 (-114977752519980) true = box27121_1_gram6_right := by decide +kernel

private def box27121_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_1_gram6_left.bind (run row27121Orientation.signs 6 0x869585b68695b56450435497))).map Grid.toRows)
private def box27121_1_gram7_run0 : Option (Grid 12) := box27121_1_gram7_run0Rows.map Grid.ofRows
private theorem box27121_1_gram7_run0_eq : (box27121_1_gram6_left.bind (run row27121Orientation.signs 6 0x869585b68695b56450435497)) = box27121_1_gram7_run0 := by decide +kernel

private theorem box27121_1_gram7_run : box27121_1_gram6_left.bind (run row27121Orientation.signs 6 0x869585b68695b56450435497) = box27121_1_gram7_run0 :=
  box27121_1_gram7_run0_eq

private def box27121_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_1_gram7_run0 0 0 0 7 (157065249771694) false).map Grid.toRows)
private def box27121_1_gram7_left : Option (Grid 12) := box27121_1_gram7_leftRows.map Grid.ofRows
private theorem box27121_1_gram7_left_eq : splitChild? row27121Orientation.signs box27121_1_gram7_run0 0 0 0 7 (157065249771694) false = box27121_1_gram7_left := by decide +kernel

private def box27121_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_1_gram7_run0 0 0 0 7 (157065249771694) true).map Grid.toRows)
private def box27121_1_gram7_right : Option (Grid 12) := box27121_1_gram7_rightRows.map Grid.ofRows
private theorem box27121_1_gram7_right_eq : splitChild? row27121Orientation.signs box27121_1_gram7_run0 0 0 0 7 (157065249771694) true = box27121_1_gram7_right := by decide +kernel

private def box27121_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_1_gram7_left.bind (run row27121Orientation.signs 3 0xb3a8a8737340))).map Grid.toRows)
private def box27121_1_gram8_run0 : Option (Grid 12) := box27121_1_gram8_run0Rows.map Grid.ofRows
private theorem box27121_1_gram8_run0_eq : (box27121_1_gram7_left.bind (run row27121Orientation.signs 3 0xb3a8a8737340)) = box27121_1_gram8_run0 := by decide +kernel

private theorem box27121_1_gram8_run : box27121_1_gram7_left.bind (run row27121Orientation.signs 3 0xb3a8a8737340) = box27121_1_gram8_run0 :=
  box27121_1_gram8_run0_eq

private def box27121_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_1_gram8_run0 0 0 4 7 (-159752253736180) false).map Grid.toRows)
private def box27121_1_gram8_left : Option (Grid 12) := box27121_1_gram8_leftRows.map Grid.ofRows
private theorem box27121_1_gram8_left_eq : splitChild? row27121Orientation.signs box27121_1_gram8_run0 0 0 4 7 (-159752253736180) false = box27121_1_gram8_left := by decide +kernel

private def box27121_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_1_gram8_run0 0 0 4 7 (-159752253736180) true).map Grid.toRows)
private def box27121_1_gram8_right : Option (Grid 12) := box27121_1_gram8_rightRows.map Grid.ofRows
private theorem box27121_1_gram8_right_eq : splitChild? row27121Orientation.signs box27121_1_gram8_run0 0 0 4 7 (-159752253736180) true = box27121_1_gram8_right := by decide +kernel

private def box27121_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_1_gram8_left.bind (run row27121Orientation.signs 32 0x75a3758373517130539885b686957385937575a3b5738573b7a27350b3a8538785b68695719575a3a8738573a273b53252703270735085b68695b5325041b3a8549785b671a4a194a974a873b53232707340))).map Grid.toRows)
private def box27121_1_gram9_run0 : Option (Grid 12) := box27121_1_gram9_run0Rows.map Grid.ofRows
private theorem box27121_1_gram9_run0_eq : (box27121_1_gram8_left.bind (run row27121Orientation.signs 32 0x75a3758373517130539885b686957385937575a3b5738573b7a27350b3a8538785b68695719575a3a8738573a273b53252703270735085b68695b5325041b3a8549785b671a4a194a974a873b53232707340)) = box27121_1_gram9_run0 := by decide +kernel

private def box27121_1_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_1_gram9_run0.bind (run row27121Orientation.signs 9 0x75a3758373517130539885b6869573859375))).map Grid.toRows)
private def box27121_1_gram9_run32 : Option (Grid 12) := box27121_1_gram9_run32Rows.map Grid.ofRows
private theorem box27121_1_gram9_run32_eq : (box27121_1_gram9_run0.bind (run row27121Orientation.signs 9 0x75a3758373517130539885b6869573859375)) = box27121_1_gram9_run32 := by decide +kernel

private theorem box27121_1_gram9_run : box27121_1_gram8_left.bind (run row27121Orientation.signs 41 0x75a3758373517130539885b686957385937575a3b5738573b7a27350b3a8538785b68695719575a3a8738573a273b53252703270735085b68695b5325041b3a8549785b671a4a194a974a873b53232707340) = box27121_1_gram9_run32 :=
  run_from_eq row27121Orientation.signs 32 9 0x75a3758373517130539885b686957385937575a3b5738573b7a27350b3a8538785b68695719575a3a8738573a273b53252703270735085b68695b5325041b3a8549785b671a4a194a974a873b53232707340 box27121_1_gram9_run0_eq (box27121_1_gram9_run32_eq)

def box27121_1_gram9 : Tree 12 := .close 41 0x75a3758373517130539885b686957385937575a3b5738573b7a27350b3a8538785b68695719575a3a8738573a273b53252703270735085b68695b5325041b3a8549785b671a4a194a974a873b53232707340
private theorem box27121_1_gram9_checked : box27121_1_gram9.checkToFrom row27121Orientation.signs (fun _ => false) box27121_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box27121_1_gram9_run (by decide +kernel)

private def box27121_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_1_gram8_right.bind (run row27121Orientation.signs 2 0x719571a4))).map Grid.toRows)
private def box27121_1_gram10_run0 : Option (Grid 12) := box27121_1_gram10_run0Rows.map Grid.ofRows
private theorem box27121_1_gram10_run0_eq : (box27121_1_gram8_right.bind (run row27121Orientation.signs 2 0x719571a4)) = box27121_1_gram10_run0 := by decide +kernel

private theorem box27121_1_gram10_run : box27121_1_gram8_right.bind (run row27121Orientation.signs 2 0x719571a4) = box27121_1_gram10_run0 :=
  box27121_1_gram10_run0_eq

private def box27121_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_1_gram10_run0 0 0 0 7 (133334497181351) false).map Grid.toRows)
private def box27121_1_gram10_left : Option (Grid 12) := box27121_1_gram10_leftRows.map Grid.ofRows
private theorem box27121_1_gram10_left_eq : splitChild? row27121Orientation.signs box27121_1_gram10_run0 0 0 0 7 (133334497181351) false = box27121_1_gram10_left := by decide +kernel

private def box27121_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_1_gram10_run0 0 0 0 7 (133334497181351) true).map Grid.toRows)
private def box27121_1_gram10_right : Option (Grid 12) := box27121_1_gram10_rightRows.map Grid.ofRows
private theorem box27121_1_gram10_right_eq : splitChild? row27121Orientation.signs box27121_1_gram10_run0 0 0 0 7 (133334497181351) true = box27121_1_gram10_right := by decide +kernel

private def box27121_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_1_gram10_left.bind (run row27121Orientation.signs 6 0x714074307130731073407130))).map Grid.toRows)
private def box27121_1_gram11_run0 : Option (Grid 12) := box27121_1_gram11_run0Rows.map Grid.ofRows
private theorem box27121_1_gram11_run0_eq : (box27121_1_gram10_left.bind (run row27121Orientation.signs 6 0x714074307130731073407130)) = box27121_1_gram11_run0 := by decide +kernel

private theorem box27121_1_gram11_run : box27121_1_gram10_left.bind (run row27121Orientation.signs 6 0x714074307130731073407130) = box27121_1_gram11_run0 :=
  box27121_1_gram11_run0_eq

def box27121_1_gram11 : Tree 12 := .close 6 0x714074307130731073407130
private theorem box27121_1_gram11_checked : box27121_1_gram11.checkToFrom row27121Orientation.signs (fun _ => false) box27121_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box27121_1_gram11_run (by decide +kernel)

private def box27121_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_1_gram10_right.bind (run row27121Orientation.signs 6 0x70a4a074a073a07273407320))).map Grid.toRows)
private def box27121_1_gram12_run0 : Option (Grid 12) := box27121_1_gram12_run0Rows.map Grid.ofRows
private theorem box27121_1_gram12_run0_eq : (box27121_1_gram10_right.bind (run row27121Orientation.signs 6 0x70a4a074a073a07273407320)) = box27121_1_gram12_run0 := by decide +kernel

private theorem box27121_1_gram12_run : box27121_1_gram10_right.bind (run row27121Orientation.signs 6 0x70a4a074a073a07273407320) = box27121_1_gram12_run0 :=
  box27121_1_gram12_run0_eq

def box27121_1_gram12 : Tree 12 := .close 6 0x70a4a074a073a07273407320
private theorem box27121_1_gram12_checked : box27121_1_gram12.checkToFrom row27121Orientation.signs (fun _ => false) box27121_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box27121_1_gram12_run (by decide +kernel)

def box27121_1_gram10 : Tree 12 := .split 2 0x719571a4 0 7 (133334497181351) box27121_1_gram11 box27121_1_gram12
private theorem box27121_1_gram10_checked : box27121_1_gram10.checkToFrom row27121Orientation.signs (fun _ => false) box27121_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box27121_1_gram10_run box27121_1_gram10_left_eq box27121_1_gram10_right_eq box27121_1_gram11_checked box27121_1_gram12_checked

def box27121_1_gram8 : Tree 12 := .split 3 0xb3a8a8737340 4 7 (-159752253736180) box27121_1_gram9 box27121_1_gram10
private theorem box27121_1_gram8_checked : box27121_1_gram8.checkToFrom row27121Orientation.signs (fun _ => false) box27121_1_gram7_left = true :=
  Tree.checkToFrom_split_eq box27121_1_gram8_run box27121_1_gram8_left_eq box27121_1_gram8_right_eq box27121_1_gram9_checked box27121_1_gram10_checked

private def box27121_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_1_gram7_right.bind (run row27121Orientation.signs 13 0x872182307130213032a7732032a7719582733270734071307320))).map Grid.toRows)
private def box27121_1_gram13_run0 : Option (Grid 12) := box27121_1_gram13_run0Rows.map Grid.ofRows
private theorem box27121_1_gram13_run0_eq : (box27121_1_gram7_right.bind (run row27121Orientation.signs 13 0x872182307130213032a7732032a7719582733270734071307320)) = box27121_1_gram13_run0 := by decide +kernel

private theorem box27121_1_gram13_run : box27121_1_gram7_right.bind (run row27121Orientation.signs 13 0x872182307130213032a7732032a7719582733270734071307320) = box27121_1_gram13_run0 :=
  box27121_1_gram13_run0_eq

def box27121_1_gram13 : Tree 12 := .close 13 0x872182307130213032a7732032a7719582733270734071307320
private theorem box27121_1_gram13_checked : box27121_1_gram13.checkToFrom row27121Orientation.signs (fun _ => false) box27121_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box27121_1_gram13_run (by decide +kernel)

def box27121_1_gram7 : Tree 12 := .split 6 0x869585b68695b56450435497 0 7 (157065249771694) box27121_1_gram8 box27121_1_gram13
private theorem box27121_1_gram7_checked : box27121_1_gram7.checkToFrom row27121Orientation.signs (fun _ => false) box27121_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box27121_1_gram7_run box27121_1_gram7_left_eq box27121_1_gram7_right_eq box27121_1_gram8_checked box27121_1_gram13_checked

private def box27121_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_1_gram6_right.bind (run row27121Orientation.signs 10 0xb230b0423240b3a842a7a897a29792b6b9a5a974))).map Grid.toRows)
private def box27121_1_gram14_run0 : Option (Grid 12) := box27121_1_gram14_run0Rows.map Grid.ofRows
private theorem box27121_1_gram14_run0_eq : (box27121_1_gram6_right.bind (run row27121Orientation.signs 10 0xb230b0423240b3a842a7a897a29792b6b9a5a974)) = box27121_1_gram14_run0 := by decide +kernel

private theorem box27121_1_gram14_run : box27121_1_gram6_right.bind (run row27121Orientation.signs 10 0xb230b0423240b3a842a7a897a29792b6b9a5a974) = box27121_1_gram14_run0 :=
  box27121_1_gram14_run0_eq

def box27121_1_gram14 : Tree 12 := .close 10 0xb230b0423240b3a842a7a897a29792b6b9a5a974
private theorem box27121_1_gram14_checked : box27121_1_gram14.checkToFrom row27121Orientation.signs (fun _ => false) box27121_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box27121_1_gram14_run (by decide +kernel)

def box27121_1_gram6 : Tree 12 := .split 3 0xb064b0727320 4 7 (-114977752519980) box27121_1_gram7 box27121_1_gram14
private theorem box27121_1_gram6_checked : box27121_1_gram6.checkToFrom row27121Orientation.signs (fun _ => false) box27121_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27121_1_gram6_run box27121_1_gram6_left_eq box27121_1_gram6_right_eq box27121_1_gram7_checked box27121_1_gram14_checked

def box27121_1_gram0 : Tree 12 := .split 8 0xa2b742b6a153a0438591938190418531 0 7 (109603744591009) box27121_1_gram1 box27121_1_gram6
private theorem box27121_1_gram0_checked : box27121_1_gram0.checkToFrom row27121Orientation.signs (fun _ => false) box27121_1_start = true :=
  Tree.checkToFrom_split_eq box27121_1_gram0_run box27121_1_gram0_left_eq box27121_1_gram0_right_eq box27121_1_gram1_checked box27121_1_gram6_checked

def box27121_1 : CoherenceTree 12 := .box box27121_1_gram0

theorem box27121_1_checked : box27121_1.withAngles row27121Pattern row27121Orientation.signs row27121Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27121Pattern) (s := row27121Orientation.signs) (cuts := row27121Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27121_1_gram0)
    box27121_1_start_eq box27121_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

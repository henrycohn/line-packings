module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27689 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27689_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27689Pattern row27689Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27689_1_start : Option (Grid 12) := box27689_1_startRows.map Grid.ofRows
private theorem box27689_1_start_eq : (some (angleStart row27689Pattern row27689Cuts (204157319045446, 204526754952379))) = box27689_1_start := by decide +kernel

private def box27689_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_start.bind (run row27689Orientation.signs 12 0x76b275a221303210b27652a376b221303210439021303210))).map Grid.toRows)
private def box27689_1_gram0_run0 : Option (Grid 12) := box27689_1_gram0_run0Rows.map Grid.ofRows
private theorem box27689_1_gram0_run0_eq : (box27689_1_start.bind (run row27689Orientation.signs 12 0x76b275a221303210b27652a376b221303210439021303210)) = box27689_1_gram0_run0 := by decide +kernel

private theorem box27689_1_gram0_run : box27689_1_start.bind (run row27689Orientation.signs 12 0x76b275a221303210b27652a376b221303210439021303210) = box27689_1_gram0_run0 :=
  box27689_1_gram0_run0_eq

private def box27689_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram0_run0 0 0 1 7 (-109603744591010) false).map Grid.toRows)
private def box27689_1_gram0_left : Option (Grid 12) := box27689_1_gram0_leftRows.map Grid.ofRows
private theorem box27689_1_gram0_left_eq : splitChild? row27689Orientation.signs box27689_1_gram0_run0 0 0 1 7 (-109603744591010) false = box27689_1_gram0_left := by decide +kernel

private def box27689_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram0_run0 0 0 1 7 (-109603744591010) true).map Grid.toRows)
private def box27689_1_gram0_right : Option (Grid 12) := box27689_1_gram0_rightRows.map Grid.ofRows
private theorem box27689_1_gram0_right_eq : splitChild? row27689Orientation.signs box27689_1_gram0_run0 0 0 1 7 (-109603744591010) true = box27689_1_gram0_right := by decide +kernel

private def box27689_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram0_left.bind (run row27689Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27689_1_gram1_run0 : Option (Grid 12) := box27689_1_gram1_run0Rows.map Grid.ofRows
private theorem box27689_1_gram1_run0_eq : (box27689_1_gram0_left.bind (run row27689Orientation.signs 1 0x7531)) = box27689_1_gram1_run0 := by decide +kernel

private theorem box27689_1_gram1_run : box27689_1_gram0_left.bind (run row27689Orientation.signs 1 0x7531) = box27689_1_gram1_run0 :=
  box27689_1_gram1_run0_eq

private def box27689_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram1_run0 0 0 3 7 (87357789745706) false).map Grid.toRows)
private def box27689_1_gram1_left : Option (Grid 12) := box27689_1_gram1_leftRows.map Grid.ofRows
private theorem box27689_1_gram1_left_eq : splitChild? row27689Orientation.signs box27689_1_gram1_run0 0 0 3 7 (87357789745706) false = box27689_1_gram1_left := by decide +kernel

private def box27689_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram1_run0 0 0 3 7 (87357789745706) true).map Grid.toRows)
private def box27689_1_gram1_right : Option (Grid 12) := box27689_1_gram1_rightRows.map Grid.ofRows
private theorem box27689_1_gram1_right_eq : splitChild? row27689Orientation.signs box27689_1_gram1_run0 0 0 3 7 (87357789745706) true = box27689_1_gram1_right := by decide +kernel

private def box27689_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram1_left.bind (run row27689Orientation.signs 11 0x7541543143b9b387b475b573547175a37153735175a3))).map Grid.toRows)
private def box27689_1_gram2_run0 : Option (Grid 12) := box27689_1_gram2_run0Rows.map Grid.ofRows
private theorem box27689_1_gram2_run0_eq : (box27689_1_gram1_left.bind (run row27689Orientation.signs 11 0x7541543143b9b387b475b573547175a37153735175a3)) = box27689_1_gram2_run0 := by decide +kernel

private theorem box27689_1_gram2_run : box27689_1_gram1_left.bind (run row27689Orientation.signs 11 0x7541543143b9b387b475b573547175a37153735175a3) = box27689_1_gram2_run0 :=
  box27689_1_gram2_run0_eq

def box27689_1_gram2 : Tree 12 := .close 11 0x7541543143b9b387b475b573547175a37153735175a3
private theorem box27689_1_gram2_checked : box27689_1_gram2.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box27689_1_gram2_run (by decide +kernel)

private def box27689_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram1_right.bind (run row27689Orientation.signs 2 0x70527531))).map Grid.toRows)
private def box27689_1_gram3_run0 : Option (Grid 12) := box27689_1_gram3_run0Rows.map Grid.ofRows
private theorem box27689_1_gram3_run0_eq : (box27689_1_gram1_right.bind (run row27689Orientation.signs 2 0x70527531)) = box27689_1_gram3_run0 := by decide +kernel

private theorem box27689_1_gram3_run : box27689_1_gram1_right.bind (run row27689Orientation.signs 2 0x70527531) = box27689_1_gram3_run0 :=
  box27689_1_gram3_run0_eq

def box27689_1_gram3 : Tree 12 := .close 2 0x70527531
private theorem box27689_1_gram3_checked : box27689_1_gram3.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box27689_1_gram3_run (by decide +kernel)

def box27689_1_gram1 : Tree 12 := .split 1 0x7531 3 7 (87357789745706) box27689_1_gram2 box27689_1_gram3
private theorem box27689_1_gram1_checked : box27689_1_gram1.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27689_1_gram1_run box27689_1_gram1_left_eq box27689_1_gram1_right_eq box27689_1_gram2_checked box27689_1_gram3_checked

private theorem box27689_1_gram4_run : box27689_1_gram0_right.bind (run row27689Orientation.signs 0 0x0) = box27689_1_gram0_right :=
  run_from_zero row27689Orientation.signs 0 box27689_1_gram0_right

private def box27689_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram0_right 0 0 3 7 (112005162850217) false).map Grid.toRows)
private def box27689_1_gram4_left : Option (Grid 12) := box27689_1_gram4_leftRows.map Grid.ofRows
private theorem box27689_1_gram4_left_eq : splitChild? row27689Orientation.signs box27689_1_gram0_right 0 0 3 7 (112005162850217) false = box27689_1_gram4_left := by decide +kernel

private def box27689_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram0_right 0 0 3 7 (112005162850217) true).map Grid.toRows)
private def box27689_1_gram4_right : Option (Grid 12) := box27689_1_gram4_rightRows.map Grid.ofRows
private theorem box27689_1_gram4_right_eq : splitChild? row27689Orientation.signs box27689_1_gram0_right 0 0 3 7 (112005162850217) true = box27689_1_gram4_right := by decide +kernel

private theorem box27689_1_gram5_run : box27689_1_gram4_left.bind (run row27689Orientation.signs 0 0x0) = box27689_1_gram4_left :=
  run_from_zero row27689Orientation.signs 0 box27689_1_gram4_left

private def box27689_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram4_left 0 0 1 7 (-62142239410325) false).map Grid.toRows)
private def box27689_1_gram5_left : Option (Grid 12) := box27689_1_gram5_leftRows.map Grid.ofRows
private theorem box27689_1_gram5_left_eq : splitChild? row27689Orientation.signs box27689_1_gram4_left 0 0 1 7 (-62142239410325) false = box27689_1_gram5_left := by decide +kernel

private def box27689_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram4_left 0 0 1 7 (-62142239410325) true).map Grid.toRows)
private def box27689_1_gram5_right : Option (Grid 12) := box27689_1_gram5_rightRows.map Grid.ofRows
private theorem box27689_1_gram5_right_eq : splitChild? row27689Orientation.signs box27689_1_gram4_left 0 0 1 7 (-62142239410325) true = box27689_1_gram5_right := by decide +kernel

private theorem box27689_1_gram6_run : box27689_1_gram5_left.bind (run row27689Orientation.signs 0 0x0) = box27689_1_gram5_left :=
  run_from_zero row27689Orientation.signs 0 box27689_1_gram5_left

private def box27689_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram5_left 0 0 3 7 (65744366799136) false).map Grid.toRows)
private def box27689_1_gram6_left : Option (Grid 12) := box27689_1_gram6_leftRows.map Grid.ofRows
private theorem box27689_1_gram6_left_eq : splitChild? row27689Orientation.signs box27689_1_gram5_left 0 0 3 7 (65744366799136) false = box27689_1_gram6_left := by decide +kernel

private def box27689_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram5_left 0 0 3 7 (65744366799136) true).map Grid.toRows)
private def box27689_1_gram6_right : Option (Grid 12) := box27689_1_gram6_rightRows.map Grid.ofRows
private theorem box27689_1_gram6_right_eq : splitChild? row27689Orientation.signs box27689_1_gram5_left 0 0 3 7 (65744366799136) true = box27689_1_gram6_right := by decide +kernel

private def box27689_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram6_left.bind (run row27689Orientation.signs 4 0xb3754375547175a3))).map Grid.toRows)
private def box27689_1_gram7_run0 : Option (Grid 12) := box27689_1_gram7_run0Rows.map Grid.ofRows
private theorem box27689_1_gram7_run0_eq : (box27689_1_gram6_left.bind (run row27689Orientation.signs 4 0xb3754375547175a3)) = box27689_1_gram7_run0 := by decide +kernel

private theorem box27689_1_gram7_run : box27689_1_gram6_left.bind (run row27689Orientation.signs 4 0xb3754375547175a3) = box27689_1_gram7_run0 :=
  box27689_1_gram7_run0_eq

private def box27689_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram7_run0 0 0 1 7 (-85872992000668) false).map Grid.toRows)
private def box27689_1_gram7_left : Option (Grid 12) := box27689_1_gram7_leftRows.map Grid.ofRows
private theorem box27689_1_gram7_left_eq : splitChild? row27689Orientation.signs box27689_1_gram7_run0 0 0 1 7 (-85872992000668) false = box27689_1_gram7_left := by decide +kernel

private def box27689_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram7_run0 0 0 1 7 (-85872992000668) true).map Grid.toRows)
private def box27689_1_gram7_right : Option (Grid 12) := box27689_1_gram7_rightRows.map Grid.ofRows
private theorem box27689_1_gram7_right_eq : splitChild? row27689Orientation.signs box27689_1_gram7_run0 0 0 1 7 (-85872992000668) true = box27689_1_gram7_right := by decide +kernel

private def box27689_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram7_left.bind (run row27689Orientation.signs 3 0x547175a35371))).map Grid.toRows)
private def box27689_1_gram8_run0 : Option (Grid 12) := box27689_1_gram8_run0Rows.map Grid.ofRows
private theorem box27689_1_gram8_run0_eq : (box27689_1_gram7_left.bind (run row27689Orientation.signs 3 0x547175a35371)) = box27689_1_gram8_run0 := by decide +kernel

private theorem box27689_1_gram8_run : box27689_1_gram7_left.bind (run row27689Orientation.signs 3 0x547175a35371) = box27689_1_gram8_run0 :=
  box27689_1_gram8_run0_eq

private def box27689_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram8_run0 0 0 3 7 (42613968773595) false).map Grid.toRows)
private def box27689_1_gram8_left : Option (Grid 12) := box27689_1_gram8_leftRows.map Grid.ofRows
private theorem box27689_1_gram8_left_eq : splitChild? row27689Orientation.signs box27689_1_gram8_run0 0 0 3 7 (42613968773595) false = box27689_1_gram8_left := by decide +kernel

private def box27689_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram8_run0 0 0 3 7 (42613968773595) true).map Grid.toRows)
private def box27689_1_gram8_right : Option (Grid 12) := box27689_1_gram8_rightRows.map Grid.ofRows
private theorem box27689_1_gram8_right_eq : splitChild? row27689Orientation.signs box27689_1_gram8_run0 0 0 3 7 (42613968773595) true = box27689_1_gram8_right := by decide +kernel

private def box27689_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram8_left.bind (run row27689Orientation.signs 9 0x7543543143b9b387b47575a3b493b5734371))).map Grid.toRows)
private def box27689_1_gram9_run0 : Option (Grid 12) := box27689_1_gram9_run0Rows.map Grid.ofRows
private theorem box27689_1_gram9_run0_eq : (box27689_1_gram8_left.bind (run row27689Orientation.signs 9 0x7543543143b9b387b47575a3b493b5734371)) = box27689_1_gram9_run0 := by decide +kernel

private theorem box27689_1_gram9_run : box27689_1_gram8_left.bind (run row27689Orientation.signs 9 0x7543543143b9b387b47575a3b493b5734371) = box27689_1_gram9_run0 :=
  box27689_1_gram9_run0_eq

def box27689_1_gram9 : Tree 12 := .close 9 0x7543543143b9b387b47575a3b493b5734371
private theorem box27689_1_gram9_checked : box27689_1_gram9.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box27689_1_gram9_run (by decide +kernel)

private def box27689_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram8_right.bind (run row27689Orientation.signs 16 0x43b9b475b375437554717541543143b9b475b37575a3b5735471a38775a35371))).map Grid.toRows)
private def box27689_1_gram10_run0 : Option (Grid 12) := box27689_1_gram10_run0Rows.map Grid.ofRows
private theorem box27689_1_gram10_run0_eq : (box27689_1_gram8_right.bind (run row27689Orientation.signs 16 0x43b9b475b375437554717541543143b9b475b37575a3b5735471a38775a35371)) = box27689_1_gram10_run0 := by decide +kernel

private theorem box27689_1_gram10_run : box27689_1_gram8_right.bind (run row27689Orientation.signs 16 0x43b9b475b375437554717541543143b9b475b37575a3b5735471a38775a35371) = box27689_1_gram10_run0 :=
  box27689_1_gram10_run0_eq

def box27689_1_gram10 : Tree 12 := .close 16 0x43b9b475b375437554717541543143b9b475b37575a3b5735471a38775a35371
private theorem box27689_1_gram10_checked : box27689_1_gram10.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box27689_1_gram10_run (by decide +kernel)

def box27689_1_gram8 : Tree 12 := .split 3 0x547175a35371 3 7 (42613968773595) box27689_1_gram9 box27689_1_gram10
private theorem box27689_1_gram8_checked : box27689_1_gram8.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram7_left = true :=
  Tree.checkToFrom_split_eq box27689_1_gram8_run box27689_1_gram8_left_eq box27689_1_gram8_right_eq box27689_1_gram9_checked box27689_1_gram10_checked

private def box27689_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram7_right.bind (run row27689Orientation.signs 2 0xb4934371))).map Grid.toRows)
private def box27689_1_gram11_run0 : Option (Grid 12) := box27689_1_gram11_run0Rows.map Grid.ofRows
private theorem box27689_1_gram11_run0_eq : (box27689_1_gram7_right.bind (run row27689Orientation.signs 2 0xb4934371)) = box27689_1_gram11_run0 := by decide +kernel

private theorem box27689_1_gram11_run : box27689_1_gram7_right.bind (run row27689Orientation.signs 2 0xb4934371) = box27689_1_gram11_run0 :=
  box27689_1_gram11_run0_eq

private def box27689_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram11_run0 0 0 3 7 (42613968773595) false).map Grid.toRows)
private def box27689_1_gram11_left : Option (Grid 12) := box27689_1_gram11_leftRows.map Grid.ofRows
private theorem box27689_1_gram11_left_eq : splitChild? row27689Orientation.signs box27689_1_gram11_run0 0 0 3 7 (42613968773595) false = box27689_1_gram11_left := by decide +kernel

private def box27689_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram11_run0 0 0 3 7 (42613968773595) true).map Grid.toRows)
private def box27689_1_gram11_right : Option (Grid 12) := box27689_1_gram11_rightRows.map Grid.ofRows
private theorem box27689_1_gram11_right_eq : splitChild? row27689Orientation.signs box27689_1_gram11_run0 0 0 3 7 (42613968773595) true = box27689_1_gram11_right := by decide +kernel

private def box27689_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram11_left.bind (run row27689Orientation.signs 6 0x31747143734143b9b3874371))).map Grid.toRows)
private def box27689_1_gram12_run0 : Option (Grid 12) := box27689_1_gram12_run0Rows.map Grid.ofRows
private theorem box27689_1_gram12_run0_eq : (box27689_1_gram11_left.bind (run row27689Orientation.signs 6 0x31747143734143b9b3874371)) = box27689_1_gram12_run0 := by decide +kernel

private theorem box27689_1_gram12_run : box27689_1_gram11_left.bind (run row27689Orientation.signs 6 0x31747143734143b9b3874371) = box27689_1_gram12_run0 :=
  box27689_1_gram12_run0_eq

def box27689_1_gram12 : Tree 12 := .close 6 0x31747143734143b9b3874371
private theorem box27689_1_gram12_checked : box27689_1_gram12.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box27689_1_gram12_run (by decide +kernel)

private def box27689_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram11_right.bind (run row27689Orientation.signs 32 0xb1626152b271b2612130321032b721b752b66175b2656152b781b57152b6b175b1745273b571b490b17475a3b072b490b175b265b5735273b173b07376b2b072537152b6b26575a3b083b57352735371213052b6b37575a3b57353714031327043a7a387b37575a3b573807353717031))).map Grid.toRows)
private def box27689_1_gram13_run0 : Option (Grid 12) := box27689_1_gram13_run0Rows.map Grid.ofRows
private theorem box27689_1_gram13_run0_eq : (box27689_1_gram11_right.bind (run row27689Orientation.signs 32 0xb1626152b271b2612130321032b721b752b66175b2656152b781b57152b6b175b1745273b571b490b17475a3b072b490b175b265b5735273b173b07376b2b072537152b6b26575a3b083b57352735371213052b6b37575a3b57353714031327043a7a387b37575a3b573807353717031)) = box27689_1_gram13_run0 := by decide +kernel

private def box27689_1_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram13_run0.bind (run row27689Orientation.signs 24 0xb1626152b271b2612130321032b721b752b66175b2656152b781b57152b6b175b1745273b571b490b17475a3b072b490))).map Grid.toRows)
private def box27689_1_gram13_run32 : Option (Grid 12) := box27689_1_gram13_run32Rows.map Grid.ofRows
private theorem box27689_1_gram13_run32_eq : (box27689_1_gram13_run0.bind (run row27689Orientation.signs 24 0xb1626152b271b2612130321032b721b752b66175b2656152b781b57152b6b175b1745273b571b490b17475a3b072b490)) = box27689_1_gram13_run32 := by decide +kernel

private theorem box27689_1_gram13_run : box27689_1_gram11_right.bind (run row27689Orientation.signs 56 0xb1626152b271b2612130321032b721b752b66175b2656152b781b57152b6b175b1745273b571b490b17475a3b072b490b175b265b5735273b173b07376b2b072537152b6b26575a3b083b57352735371213052b6b37575a3b57353714031327043a7a387b37575a3b573807353717031) = box27689_1_gram13_run32 :=
  run_from_eq row27689Orientation.signs 32 24 0xb1626152b271b2612130321032b721b752b66175b2656152b781b57152b6b175b1745273b571b490b17475a3b072b490b175b265b5735273b173b07376b2b072537152b6b26575a3b083b57352735371213052b6b37575a3b57353714031327043a7a387b37575a3b573807353717031 box27689_1_gram13_run0_eq (box27689_1_gram13_run32_eq)

def box27689_1_gram13 : Tree 12 := .close 56 0xb1626152b271b2612130321032b721b752b66175b2656152b781b57152b6b175b1745273b571b490b17475a3b072b490b175b265b5735273b173b07376b2b072537152b6b26575a3b083b57352735371213052b6b37575a3b57353714031327043a7a387b37575a3b573807353717031
private theorem box27689_1_gram13_checked : box27689_1_gram13.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box27689_1_gram13_run (by decide +kernel)

def box27689_1_gram11 : Tree 12 := .split 2 0xb4934371 3 7 (42613968773595) box27689_1_gram12 box27689_1_gram13
private theorem box27689_1_gram11_checked : box27689_1_gram11.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram7_right = true :=
  Tree.checkToFrom_split_eq box27689_1_gram11_run box27689_1_gram11_left_eq box27689_1_gram11_right_eq box27689_1_gram12_checked box27689_1_gram13_checked

def box27689_1_gram7 : Tree 12 := .split 4 0xb3754375547175a3 1 7 (-85872992000668) box27689_1_gram8 box27689_1_gram11
private theorem box27689_1_gram7_checked : box27689_1_gram7.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box27689_1_gram7_run box27689_1_gram7_left_eq box27689_1_gram7_right_eq box27689_1_gram8_checked box27689_1_gram11_checked

private def box27689_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram6_right.bind (run row27689Orientation.signs 2 0x75a3a387))).map Grid.toRows)
private def box27689_1_gram14_run0 : Option (Grid 12) := box27689_1_gram14_run0Rows.map Grid.ofRows
private theorem box27689_1_gram14_run0_eq : (box27689_1_gram6_right.bind (run row27689Orientation.signs 2 0x75a3a387)) = box27689_1_gram14_run0 := by decide +kernel

private theorem box27689_1_gram14_run : box27689_1_gram6_right.bind (run row27689Orientation.signs 2 0x75a3a387) = box27689_1_gram14_run0 :=
  box27689_1_gram14_run0_eq

private def box27689_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram14_run0 0 0 1 7 (-85872992000668) false).map Grid.toRows)
private def box27689_1_gram14_left : Option (Grid 12) := box27689_1_gram14_leftRows.map Grid.ofRows
private theorem box27689_1_gram14_left_eq : splitChild? row27689Orientation.signs box27689_1_gram14_run0 0 0 1 7 (-85872992000668) false = box27689_1_gram14_left := by decide +kernel

private def box27689_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram14_run0 0 0 1 7 (-85872992000668) true).map Grid.toRows)
private def box27689_1_gram14_right : Option (Grid 12) := box27689_1_gram14_rightRows.map Grid.ofRows
private theorem box27689_1_gram14_right_eq : splitChild? row27689Orientation.signs box27689_1_gram14_run0 0 0 1 7 (-85872992000668) true = box27689_1_gram14_right := by decide +kernel

private def box27689_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram14_left.bind (run row27689Orientation.signs 2 0xa3757531))).map Grid.toRows)
private def box27689_1_gram15_run0 : Option (Grid 12) := box27689_1_gram15_run0Rows.map Grid.ofRows
private theorem box27689_1_gram15_run0_eq : (box27689_1_gram14_left.bind (run row27689Orientation.signs 2 0xa3757531)) = box27689_1_gram15_run0 := by decide +kernel

private theorem box27689_1_gram15_run : box27689_1_gram14_left.bind (run row27689Orientation.signs 2 0xa3757531) = box27689_1_gram15_run0 :=
  box27689_1_gram15_run0_eq

def box27689_1_gram15 : Tree 12 := .close 2 0xa3757531
private theorem box27689_1_gram15_checked : box27689_1_gram15.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box27689_1_gram15_run (by decide +kernel)

private def box27689_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram14_right.bind (run row27689Orientation.signs 10 0x75a353717051503175a3537175a3507353717051))).map Grid.toRows)
private def box27689_1_gram16_run0 : Option (Grid 12) := box27689_1_gram16_run0Rows.map Grid.ofRows
private theorem box27689_1_gram16_run0_eq : (box27689_1_gram14_right.bind (run row27689Orientation.signs 10 0x75a353717051503175a3537175a3507353717051)) = box27689_1_gram16_run0 := by decide +kernel

private theorem box27689_1_gram16_run : box27689_1_gram14_right.bind (run row27689Orientation.signs 10 0x75a353717051503175a3537175a3507353717051) = box27689_1_gram16_run0 :=
  box27689_1_gram16_run0_eq

private def box27689_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram16_run0 0 0 3 7 (88874764824676) false).map Grid.toRows)
private def box27689_1_gram16_left : Option (Grid 12) := box27689_1_gram16_leftRows.map Grid.ofRows
private theorem box27689_1_gram16_left_eq : splitChild? row27689Orientation.signs box27689_1_gram16_run0 0 0 3 7 (88874764824676) false = box27689_1_gram16_left := by decide +kernel

private def box27689_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram16_run0 0 0 3 7 (88874764824676) true).map Grid.toRows)
private def box27689_1_gram16_right : Option (Grid 12) := box27689_1_gram16_rightRows.map Grid.ofRows
private theorem box27689_1_gram16_right_eq : splitChild? row27689Orientation.signs box27689_1_gram16_run0 0 0 3 7 (88874764824676) true = box27689_1_gram16_right := by decide +kernel

private def box27689_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram16_left.bind (run row27689Orientation.signs 32 0x86106084807370b2607286b176b16481b26170512150b1756175b084b574b17475a350314031b49076b2b07252b661a5a675b265b083b57352738073a653a15353714351705150314031327052b6b3756375437575a3b5735471537170515431503175a363725371a387a187b37575a38173437170313270))).map Grid.toRows)
private def box27689_1_gram17_run0 : Option (Grid 12) := box27689_1_gram17_run0Rows.map Grid.ofRows
private theorem box27689_1_gram17_run0_eq : (box27689_1_gram16_left.bind (run row27689Orientation.signs 32 0x86106084807370b2607286b176b16481b26170512150b1756175b084b574b17475a350314031b49076b2b07252b661a5a675b265b083b57352738073a653a15353714351705150314031327052b6b3756375437575a3b5735471537170515431503175a363725371a387a187b37575a38173437170313270)) = box27689_1_gram17_run0 := by decide +kernel

private def box27689_1_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram17_run0.bind (run row27689Orientation.signs 28 0x86106084807370b2607286b176b16481b26170512150b1756175b084b574b17475a350314031b49076b2b07252b661a5a675b265b083b573))).map Grid.toRows)
private def box27689_1_gram17_run32 : Option (Grid 12) := box27689_1_gram17_run32Rows.map Grid.ofRows
private theorem box27689_1_gram17_run32_eq : (box27689_1_gram17_run0.bind (run row27689Orientation.signs 28 0x86106084807370b2607286b176b16481b26170512150b1756175b084b574b17475a350314031b49076b2b07252b661a5a675b265b083b573)) = box27689_1_gram17_run32 := by decide +kernel

private theorem box27689_1_gram17_run : box27689_1_gram16_left.bind (run row27689Orientation.signs 60 0x86106084807370b2607286b176b16481b26170512150b1756175b084b574b17475a350314031b49076b2b07252b661a5a675b265b083b57352738073a653a15353714351705150314031327052b6b3756375437575a3b5735471537170515431503175a363725371a387a187b37575a38173437170313270) = box27689_1_gram17_run32 :=
  run_from_eq row27689Orientation.signs 32 28 0x86106084807370b2607286b176b16481b26170512150b1756175b084b574b17475a350314031b49076b2b07252b661a5a675b265b083b57352738073a653a15353714351705150314031327052b6b3756375437575a3b5735471537170515431503175a363725371a387a187b37575a38173437170313270 box27689_1_gram17_run0_eq (box27689_1_gram17_run32_eq)

def box27689_1_gram17 : Tree 12 := .close 60 0x86106084807370b2607286b176b16481b26170512150b1756175b084b574b17475a350314031b49076b2b07252b661a5a675b265b083b57352738073a653a15353714351705150314031327052b6b3756375437575a3b5735471537170515431503175a363725371a387a187b37575a38173437170313270
private theorem box27689_1_gram17_checked : box27689_1_gram17.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box27689_1_gram17_run (by decide +kernel)

private def box27689_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram16_right.bind (run row27689Orientation.signs 5 0x73a5a37575a353717531))).map Grid.toRows)
private def box27689_1_gram18_run0 : Option (Grid 12) := box27689_1_gram18_run0Rows.map Grid.ofRows
private theorem box27689_1_gram18_run0_eq : (box27689_1_gram16_right.bind (run row27689Orientation.signs 5 0x73a5a37575a353717531)) = box27689_1_gram18_run0 := by decide +kernel

private theorem box27689_1_gram18_run : box27689_1_gram16_right.bind (run row27689Orientation.signs 5 0x73a5a37575a353717531) = box27689_1_gram18_run0 :=
  box27689_1_gram18_run0_eq

def box27689_1_gram18 : Tree 12 := .close 5 0x73a5a37575a353717531
private theorem box27689_1_gram18_checked : box27689_1_gram18.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box27689_1_gram18_run (by decide +kernel)

def box27689_1_gram16 : Tree 12 := .split 10 0x75a353717051503175a3537175a3507353717051 3 7 (88874764824676) box27689_1_gram17 box27689_1_gram18
private theorem box27689_1_gram16_checked : box27689_1_gram16.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box27689_1_gram16_run box27689_1_gram16_left_eq box27689_1_gram16_right_eq box27689_1_gram17_checked box27689_1_gram18_checked

def box27689_1_gram14 : Tree 12 := .split 2 0x75a3a387 1 7 (-85872992000668) box27689_1_gram15 box27689_1_gram16
private theorem box27689_1_gram14_checked : box27689_1_gram14.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box27689_1_gram14_run box27689_1_gram14_left_eq box27689_1_gram14_right_eq box27689_1_gram15_checked box27689_1_gram16_checked

def box27689_1_gram6 : Tree 12 := .split 0 0x0 3 7 (65744366799136) box27689_1_gram7 box27689_1_gram14
private theorem box27689_1_gram6_checked : box27689_1_gram6.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box27689_1_gram6_run box27689_1_gram6_left_eq box27689_1_gram6_right_eq box27689_1_gram7_checked box27689_1_gram14_checked

private def box27689_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram5_right.bind (run row27689Orientation.signs 2 0xa471a187))).map Grid.toRows)
private def box27689_1_gram19_run0 : Option (Grid 12) := box27689_1_gram19_run0Rows.map Grid.ofRows
private theorem box27689_1_gram19_run0_eq : (box27689_1_gram5_right.bind (run row27689Orientation.signs 2 0xa471a187)) = box27689_1_gram19_run0 := by decide +kernel

private theorem box27689_1_gram19_run : box27689_1_gram5_right.bind (run row27689Orientation.signs 2 0xa471a187) = box27689_1_gram19_run0 :=
  box27689_1_gram19_run0_eq

private def box27689_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram19_run0 0 0 3 7 (65744366799136) false).map Grid.toRows)
private def box27689_1_gram19_left : Option (Grid 12) := box27689_1_gram19_leftRows.map Grid.ofRows
private theorem box27689_1_gram19_left_eq : splitChild? row27689Orientation.signs box27689_1_gram19_run0 0 0 3 7 (65744366799136) false = box27689_1_gram19_left := by decide +kernel

private def box27689_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram19_run0 0 0 3 7 (65744366799136) true).map Grid.toRows)
private def box27689_1_gram19_right : Option (Grid 12) := box27689_1_gram19_rightRows.map Grid.ofRows
private theorem box27689_1_gram19_right_eq : splitChild? row27689Orientation.signs box27689_1_gram19_run0 0 0 3 7 (65744366799136) true = box27689_1_gram19_right := by decide +kernel

private def box27689_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram19_left.bind (run row27689Orientation.signs 7 0x3270b375b175b57343a775a37031))).map Grid.toRows)
private def box27689_1_gram20_run0 : Option (Grid 12) := box27689_1_gram20_run0Rows.map Grid.ofRows
private theorem box27689_1_gram20_run0_eq : (box27689_1_gram19_left.bind (run row27689Orientation.signs 7 0x3270b375b175b57343a775a37031)) = box27689_1_gram20_run0 := by decide +kernel

private theorem box27689_1_gram20_run : box27689_1_gram19_left.bind (run row27689Orientation.signs 7 0x3270b375b175b57343a775a37031) = box27689_1_gram20_run0 :=
  box27689_1_gram20_run0_eq

private def box27689_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram20_run0 0 0 1 7 (-38411486819983) false).map Grid.toRows)
private def box27689_1_gram20_left : Option (Grid 12) := box27689_1_gram20_leftRows.map Grid.ofRows
private theorem box27689_1_gram20_left_eq : splitChild? row27689Orientation.signs box27689_1_gram20_run0 0 0 1 7 (-38411486819983) false = box27689_1_gram20_left := by decide +kernel

private def box27689_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram20_run0 0 0 1 7 (-38411486819983) true).map Grid.toRows)
private def box27689_1_gram20_right : Option (Grid 12) := box27689_1_gram20_rightRows.map Grid.ofRows
private theorem box27689_1_gram20_right_eq : splitChild? row27689Orientation.signs box27689_1_gram20_run0 0 0 1 7 (-38411486819983) true = box27689_1_gram20_right := by decide +kernel

private def box27689_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram20_left.bind (run row27689Orientation.signs 15 0xa05170515041403143b952b6b375b57154715371b17575a3b17353714371))).map Grid.toRows)
private def box27689_1_gram21_run0 : Option (Grid 12) := box27689_1_gram21_run0Rows.map Grid.ofRows
private theorem box27689_1_gram21_run0_eq : (box27689_1_gram20_left.bind (run row27689Orientation.signs 15 0xa05170515041403143b952b6b375b57154715371b17575a3b17353714371)) = box27689_1_gram21_run0 := by decide +kernel

private theorem box27689_1_gram21_run : box27689_1_gram20_left.bind (run row27689Orientation.signs 15 0xa05170515041403143b952b6b375b57154715371b17575a3b17353714371) = box27689_1_gram21_run0 :=
  box27689_1_gram21_run0_eq

private def box27689_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram21_run0 0 0 3 7 (42613968773595) false).map Grid.toRows)
private def box27689_1_gram21_left : Option (Grid 12) := box27689_1_gram21_leftRows.map Grid.ofRows
private theorem box27689_1_gram21_left_eq : splitChild? row27689Orientation.signs box27689_1_gram21_run0 0 0 3 7 (42613968773595) false = box27689_1_gram21_left := by decide +kernel

private def box27689_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram21_run0 0 0 3 7 (42613968773595) true).map Grid.toRows)
private def box27689_1_gram21_right : Option (Grid 12) := box27689_1_gram21_rightRows.map Grid.ofRows
private theorem box27689_1_gram21_right_eq : splitChild? row27689Orientation.signs box27689_1_gram21_run0 0 0 3 7 (42613968773595) true = box27689_1_gram21_right := by decide +kernel

private def box27689_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram21_left.bind (run row27689Orientation.signs 8 0x52b6b573b27352735371321021733270))).map Grid.toRows)
private def box27689_1_gram22_run0 : Option (Grid 12) := box27689_1_gram22_run0Rows.map Grid.ofRows
private theorem box27689_1_gram22_run0_eq : (box27689_1_gram21_left.bind (run row27689Orientation.signs 8 0x52b6b573b27352735371321021733270)) = box27689_1_gram22_run0 := by decide +kernel

private theorem box27689_1_gram22_run : box27689_1_gram21_left.bind (run row27689Orientation.signs 8 0x52b6b573b27352735371321021733270) = box27689_1_gram22_run0 :=
  box27689_1_gram22_run0_eq

def box27689_1_gram22 : Tree 12 := .close 8 0x52b6b573b27352735371321021733270
private theorem box27689_1_gram22_checked : box27689_1_gram22.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box27689_1_gram22_run (by decide +kernel)

private def box27689_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram21_right.bind (run row27689Orientation.signs 32 0x7532321021b752b6b265b184b573b273527332a0b490213052b6b37575a3b083b573b273a273a073b072705150414031327043a7a387b375b26575a3b5735273807370313270))).map Grid.toRows)
private def box27689_1_gram23_run0 : Option (Grid 12) := box27689_1_gram23_run0Rows.map Grid.ofRows
private theorem box27689_1_gram23_run0_eq : (box27689_1_gram21_right.bind (run row27689Orientation.signs 32 0x7532321021b752b6b265b184b573b273527332a0b490213052b6b37575a3b083b573b273a273a073b072705150414031327043a7a387b375b26575a3b5735273807370313270)) = box27689_1_gram23_run0 := by decide +kernel

private def box27689_1_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram23_run0.bind (run row27689Orientation.signs 3 0x7532321021b7))).map Grid.toRows)
private def box27689_1_gram23_run32 : Option (Grid 12) := box27689_1_gram23_run32Rows.map Grid.ofRows
private theorem box27689_1_gram23_run32_eq : (box27689_1_gram23_run0.bind (run row27689Orientation.signs 3 0x7532321021b7)) = box27689_1_gram23_run32 := by decide +kernel

private theorem box27689_1_gram23_run : box27689_1_gram21_right.bind (run row27689Orientation.signs 35 0x7532321021b752b6b265b184b573b273527332a0b490213052b6b37575a3b083b573b273a273a073b072705150414031327043a7a387b375b26575a3b5735273807370313270) = box27689_1_gram23_run32 :=
  run_from_eq row27689Orientation.signs 32 3 0x7532321021b752b6b265b184b573b273527332a0b490213052b6b37575a3b083b573b273a273a073b072705150414031327043a7a387b375b26575a3b5735273807370313270 box27689_1_gram23_run0_eq (box27689_1_gram23_run32_eq)

def box27689_1_gram23 : Tree 12 := .close 35 0x7532321021b752b6b265b184b573b273527332a0b490213052b6b37575a3b083b573b273a273a073b072705150414031327043a7a387b375b26575a3b5735273807370313270
private theorem box27689_1_gram23_checked : box27689_1_gram23.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box27689_1_gram23_run (by decide +kernel)

def box27689_1_gram21 : Tree 12 := .split 15 0xa05170515041403143b952b6b375b57154715371b17575a3b17353714371 3 7 (42613968773595) box27689_1_gram22 box27689_1_gram23
private theorem box27689_1_gram21_checked : box27689_1_gram21.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram20_left = true :=
  Tree.checkToFrom_split_eq box27689_1_gram21_run box27689_1_gram21_left_eq box27689_1_gram21_right_eq box27689_1_gram22_checked box27689_1_gram23_checked

private def box27689_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram20_right.bind (run row27689Orientation.signs 11 0x52b65273b571b27121303210b17575a3b17321735371))).map Grid.toRows)
private def box27689_1_gram24_run0 : Option (Grid 12) := box27689_1_gram24_run0Rows.map Grid.ofRows
private theorem box27689_1_gram24_run0_eq : (box27689_1_gram20_right.bind (run row27689Orientation.signs 11 0x52b65273b571b27121303210b17575a3b17321735371)) = box27689_1_gram24_run0 := by decide +kernel

private theorem box27689_1_gram24_run : box27689_1_gram20_right.bind (run row27689Orientation.signs 11 0x52b65273b571b27121303210b17575a3b17321735371) = box27689_1_gram24_run0 :=
  box27689_1_gram24_run0_eq

def box27689_1_gram24 : Tree 12 := .close 11 0x52b65273b571b27121303210b17575a3b17321735371
private theorem box27689_1_gram24_checked : box27689_1_gram24.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box27689_1_gram24_run (by decide +kernel)

def box27689_1_gram20 : Tree 12 := .split 7 0x3270b375b175b57343a775a37031 1 7 (-38411486819983) box27689_1_gram21 box27689_1_gram24
private theorem box27689_1_gram20_checked : box27689_1_gram20.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram19_left = true :=
  Tree.checkToFrom_split_eq box27689_1_gram20_run box27689_1_gram20_left_eq box27689_1_gram20_right_eq box27689_1_gram21_checked box27689_1_gram24_checked

private def box27689_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram19_right.bind (run row27689Orientation.signs 3 0xb37575a3a387))).map Grid.toRows)
private def box27689_1_gram25_run0 : Option (Grid 12) := box27689_1_gram25_run0Rows.map Grid.ofRows
private theorem box27689_1_gram25_run0_eq : (box27689_1_gram19_right.bind (run row27689Orientation.signs 3 0xb37575a3a387)) = box27689_1_gram25_run0 := by decide +kernel

private theorem box27689_1_gram25_run : box27689_1_gram19_right.bind (run row27689Orientation.signs 3 0xb37575a3a387) = box27689_1_gram25_run0 :=
  box27689_1_gram25_run0_eq

private def box27689_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram25_run0 0 0 1 7 (-38411486819983) false).map Grid.toRows)
private def box27689_1_gram25_left : Option (Grid 12) := box27689_1_gram25_leftRows.map Grid.ofRows
private theorem box27689_1_gram25_left_eq : splitChild? row27689Orientation.signs box27689_1_gram25_run0 0 0 1 7 (-38411486819983) false = box27689_1_gram25_left := by decide +kernel

private def box27689_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram25_run0 0 0 1 7 (-38411486819983) true).map Grid.toRows)
private def box27689_1_gram25_right : Option (Grid 12) := box27689_1_gram25_rightRows.map Grid.ofRows
private theorem box27689_1_gram25_right_eq : splitChild? row27689Orientation.signs box27689_1_gram25_run0 0 0 1 7 (-38411486819983) true = box27689_1_gram25_right := by decide +kernel

private def box27689_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram25_left.bind (run row27689Orientation.signs 5 0xb1939174435197b45471))).map Grid.toRows)
private def box27689_1_gram26_run0 : Option (Grid 12) := box27689_1_gram26_run0Rows.map Grid.ofRows
private theorem box27689_1_gram26_run0_eq : (box27689_1_gram25_left.bind (run row27689Orientation.signs 5 0xb1939174435197b45471)) = box27689_1_gram26_run0 := by decide +kernel

private theorem box27689_1_gram26_run : box27689_1_gram25_left.bind (run row27689Orientation.signs 5 0xb1939174435197b45471) = box27689_1_gram26_run0 :=
  box27689_1_gram26_run0_eq

private def box27689_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram26_run0 0 0 3 7 (88874764824676) false).map Grid.toRows)
private def box27689_1_gram26_left : Option (Grid 12) := box27689_1_gram26_leftRows.map Grid.ofRows
private theorem box27689_1_gram26_left_eq : splitChild? row27689Orientation.signs box27689_1_gram26_run0 0 0 3 7 (88874764824676) false = box27689_1_gram26_left := by decide +kernel

private def box27689_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram26_run0 0 0 3 7 (88874764824676) true).map Grid.toRows)
private def box27689_1_gram26_right : Option (Grid 12) := box27689_1_gram26_rightRows.map Grid.ofRows
private theorem box27689_1_gram26_right_eq : splitChild? row27689Orientation.signs box27689_1_gram26_run0 0 0 3 7 (88874764824676) true = box27689_1_gram26_right := by decide +kernel

private def box27689_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram26_left.bind (run row27689Orientation.signs 32 0x21b7b1752175b26575a352a3a253215353a2b56232a0213052b6b26552a3b573b273a273a05132a052b6b37575a3b573a273a0735073a0513270a387a187a17575a3b173817350737031))).map Grid.toRows)
private def box27689_1_gram27_run0 : Option (Grid 12) := box27689_1_gram27_run0Rows.map Grid.ofRows
private theorem box27689_1_gram27_run0_eq : (box27689_1_gram26_left.bind (run row27689Orientation.signs 32 0x21b7b1752175b26575a352a3a253215353a2b56232a0213052b6b26552a3b573b273a273a05132a052b6b37575a3b573a273a0735073a0513270a387a187a17575a3b173817350737031)) = box27689_1_gram27_run0 := by decide +kernel

private def box27689_1_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram27_run0.bind (run row27689Orientation.signs 5 0x21b7b1752175b26575a3))).map Grid.toRows)
private def box27689_1_gram27_run32 : Option (Grid 12) := box27689_1_gram27_run32Rows.map Grid.ofRows
private theorem box27689_1_gram27_run32_eq : (box27689_1_gram27_run0.bind (run row27689Orientation.signs 5 0x21b7b1752175b26575a3)) = box27689_1_gram27_run32 := by decide +kernel

private theorem box27689_1_gram27_run : box27689_1_gram26_left.bind (run row27689Orientation.signs 37 0x21b7b1752175b26575a352a3a253215353a2b56232a0213052b6b26552a3b573b273a273a05132a052b6b37575a3b573a273a0735073a0513270a387a187a17575a3b173817350737031) = box27689_1_gram27_run32 :=
  run_from_eq row27689Orientation.signs 32 5 0x21b7b1752175b26575a352a3a253215353a2b56232a0213052b6b26552a3b573b273a273a05132a052b6b37575a3b573a273a0735073a0513270a387a187a17575a3b173817350737031 box27689_1_gram27_run0_eq (box27689_1_gram27_run32_eq)

def box27689_1_gram27 : Tree 12 := .close 37 0x21b7b1752175b26575a352a3a253215353a2b56232a0213052b6b26552a3b573b273a273a05132a052b6b37575a3b573a273a0735073a0513270a387a187a17575a3b173817350737031
private theorem box27689_1_gram27_checked : box27689_1_gram27.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram26_left = true :=
  Tree.checkToFrom_close_eq box27689_1_gram27_run (by decide +kernel)

private def box27689_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram26_right.bind (run row27689Orientation.signs 32 0x7152215052b652a3b573503132a0b2a875a3ba9382735371a051503132a0a940b37575a3a973b573a0735371a05170514031a387a187a175a97475a38173504353714371))).map Grid.toRows)
private def box27689_1_gram28_run0 : Option (Grid 12) := box27689_1_gram28_run0Rows.map Grid.ofRows
private theorem box27689_1_gram28_run0_eq : (box27689_1_gram26_right.bind (run row27689Orientation.signs 32 0x7152215052b652a3b573503132a0b2a875a3ba9382735371a051503132a0a940b37575a3a973b573a0735371a05170514031a387a187a175a97475a38173504353714371)) = box27689_1_gram28_run0 := by decide +kernel

private def box27689_1_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram28_run0.bind (run row27689Orientation.signs 2 0x71522150))).map Grid.toRows)
private def box27689_1_gram28_run32 : Option (Grid 12) := box27689_1_gram28_run32Rows.map Grid.ofRows
private theorem box27689_1_gram28_run32_eq : (box27689_1_gram28_run0.bind (run row27689Orientation.signs 2 0x71522150)) = box27689_1_gram28_run32 := by decide +kernel

private theorem box27689_1_gram28_run : box27689_1_gram26_right.bind (run row27689Orientation.signs 34 0x7152215052b652a3b573503132a0b2a875a3ba9382735371a051503132a0a940b37575a3a973b573a0735371a05170514031a387a187a175a97475a38173504353714371) = box27689_1_gram28_run32 :=
  run_from_eq row27689Orientation.signs 32 2 0x7152215052b652a3b573503132a0b2a875a3ba9382735371a051503132a0a940b37575a3a973b573a0735371a05170514031a387a187a175a97475a38173504353714371 box27689_1_gram28_run0_eq (box27689_1_gram28_run32_eq)

def box27689_1_gram28 : Tree 12 := .close 34 0x7152215052b652a3b573503132a0b2a875a3ba9382735371a051503132a0a940b37575a3a973b573a0735371a05170514031a387a187a175a97475a38173504353714371
private theorem box27689_1_gram28_checked : box27689_1_gram28.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram26_right = true :=
  Tree.checkToFrom_close_eq box27689_1_gram28_run (by decide +kernel)

def box27689_1_gram26 : Tree 12 := .split 5 0xb1939174435197b45471 3 7 (88874764824676) box27689_1_gram27 box27689_1_gram28
private theorem box27689_1_gram26_checked : box27689_1_gram26.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram25_left = true :=
  Tree.checkToFrom_split_eq box27689_1_gram26_run box27689_1_gram26_left_eq box27689_1_gram26_right_eq box27689_1_gram27_checked box27689_1_gram28_checked

private def box27689_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram25_right.bind (run row27689Orientation.signs 7 0x213032708174b193914343717031))).map Grid.toRows)
private def box27689_1_gram29_run0 : Option (Grid 12) := box27689_1_gram29_run0Rows.map Grid.ofRows
private theorem box27689_1_gram29_run0_eq : (box27689_1_gram25_right.bind (run row27689Orientation.signs 7 0x213032708174b193914343717031)) = box27689_1_gram29_run0 := by decide +kernel

private theorem box27689_1_gram29_run : box27689_1_gram25_right.bind (run row27689Orientation.signs 7 0x213032708174b193914343717031) = box27689_1_gram29_run0 :=
  box27689_1_gram29_run0_eq

private def box27689_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram29_run0 0 0 3 7 (88874764824676) false).map Grid.toRows)
private def box27689_1_gram29_left : Option (Grid 12) := box27689_1_gram29_leftRows.map Grid.ofRows
private theorem box27689_1_gram29_left_eq : splitChild? row27689Orientation.signs box27689_1_gram29_run0 0 0 3 7 (88874764824676) false = box27689_1_gram29_left := by decide +kernel

private def box27689_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram29_run0 0 0 3 7 (88874764824676) true).map Grid.toRows)
private def box27689_1_gram29_right : Option (Grid 12) := box27689_1_gram29_rightRows.map Grid.ofRows
private theorem box27689_1_gram29_right_eq : splitChild? row27689Orientation.signs box27689_1_gram29_run0 0 0 3 7 (88874764824676) true = box27689_1_gram29_right := by decide +kernel

private def box27689_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram29_left.bind (run row27689Orientation.signs 16 0xa35252b652a3b273a273b571b3713210a387b17575a3b573b173217353713270))).map Grid.toRows)
private def box27689_1_gram30_run0 : Option (Grid 12) := box27689_1_gram30_run0Rows.map Grid.ofRows
private theorem box27689_1_gram30_run0_eq : (box27689_1_gram29_left.bind (run row27689Orientation.signs 16 0xa35252b652a3b273a273b571b3713210a387b17575a3b573b173217353713270)) = box27689_1_gram30_run0 := by decide +kernel

private theorem box27689_1_gram30_run : box27689_1_gram29_left.bind (run row27689Orientation.signs 16 0xa35252b652a3b273a273b571b3713210a387b17575a3b573b173217353713270) = box27689_1_gram30_run0 :=
  box27689_1_gram30_run0_eq

def box27689_1_gram30 : Tree 12 := .close 16 0xa35252b652a3b273a273b571b3713210a387b17575a3b573b173217353713270
private theorem box27689_1_gram30_checked : box27689_1_gram30.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram29_left = true :=
  Tree.checkToFrom_close_eq box27689_1_gram30_run (by decide +kernel)

private def box27689_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram29_right.bind (run row27689Orientation.signs 2 0x81747183))).map Grid.toRows)
private def box27689_1_gram31_run0 : Option (Grid 12) := box27689_1_gram31_run0Rows.map Grid.ofRows
private theorem box27689_1_gram31_run0_eq : (box27689_1_gram29_right.bind (run row27689Orientation.signs 2 0x81747183)) = box27689_1_gram31_run0 := by decide +kernel

private theorem box27689_1_gram31_run : box27689_1_gram29_right.bind (run row27689Orientation.signs 2 0x81747183) = box27689_1_gram31_run0 :=
  box27689_1_gram31_run0_eq

def box27689_1_gram31 : Tree 12 := .close 2 0x81747183
private theorem box27689_1_gram31_checked : box27689_1_gram31.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram29_right = true :=
  Tree.checkToFrom_close_eq box27689_1_gram31_run (by decide +kernel)

def box27689_1_gram29 : Tree 12 := .split 7 0x213032708174b193914343717031 3 7 (88874764824676) box27689_1_gram30 box27689_1_gram31
private theorem box27689_1_gram29_checked : box27689_1_gram29.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram25_right = true :=
  Tree.checkToFrom_split_eq box27689_1_gram29_run box27689_1_gram29_left_eq box27689_1_gram29_right_eq box27689_1_gram30_checked box27689_1_gram31_checked

def box27689_1_gram25 : Tree 12 := .split 3 0xb37575a3a387 1 7 (-38411486819983) box27689_1_gram26 box27689_1_gram29
private theorem box27689_1_gram25_checked : box27689_1_gram25.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram19_right = true :=
  Tree.checkToFrom_split_eq box27689_1_gram25_run box27689_1_gram25_left_eq box27689_1_gram25_right_eq box27689_1_gram26_checked box27689_1_gram29_checked

def box27689_1_gram19 : Tree 12 := .split 2 0xa471a187 3 7 (65744366799136) box27689_1_gram20 box27689_1_gram25
private theorem box27689_1_gram19_checked : box27689_1_gram19.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box27689_1_gram19_run box27689_1_gram19_left_eq box27689_1_gram19_right_eq box27689_1_gram20_checked box27689_1_gram25_checked

def box27689_1_gram5 : Tree 12 := .split 0 0x0 1 7 (-62142239410325) box27689_1_gram6 box27689_1_gram19
private theorem box27689_1_gram5_checked : box27689_1_gram5.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box27689_1_gram5_run box27689_1_gram5_left_eq box27689_1_gram5_right_eq box27689_1_gram6_checked box27689_1_gram19_checked

private def box27689_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram4_right.bind (run row27689Orientation.signs 1 0xb397))).map Grid.toRows)
private def box27689_1_gram32_run0 : Option (Grid 12) := box27689_1_gram32_run0Rows.map Grid.ofRows
private theorem box27689_1_gram32_run0_eq : (box27689_1_gram4_right.bind (run row27689Orientation.signs 1 0xb397)) = box27689_1_gram32_run0 := by decide +kernel

private theorem box27689_1_gram32_run : box27689_1_gram4_right.bind (run row27689Orientation.signs 1 0xb397) = box27689_1_gram32_run0 :=
  box27689_1_gram32_run0_eq

private def box27689_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram32_run0 0 0 1 7 (-62142239410325) false).map Grid.toRows)
private def box27689_1_gram32_left : Option (Grid 12) := box27689_1_gram32_leftRows.map Grid.ofRows
private theorem box27689_1_gram32_left_eq : splitChild? row27689Orientation.signs box27689_1_gram32_run0 0 0 1 7 (-62142239410325) false = box27689_1_gram32_left := by decide +kernel

private def box27689_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram32_run0 0 0 1 7 (-62142239410325) true).map Grid.toRows)
private def box27689_1_gram32_right : Option (Grid 12) := box27689_1_gram32_rightRows.map Grid.ofRows
private theorem box27689_1_gram32_right_eq : splitChild? row27689Orientation.signs box27689_1_gram32_run0 0 0 1 7 (-62142239410325) true = box27689_1_gram32_right := by decide +kernel

private def box27689_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram32_left.bind (run row27689Orientation.signs 12 0x207575a3758373212130321085a7213075a885a732717531))).map Grid.toRows)
private def box27689_1_gram33_run0 : Option (Grid 12) := box27689_1_gram33_run0Rows.map Grid.ofRows
private theorem box27689_1_gram33_run0_eq : (box27689_1_gram32_left.bind (run row27689Orientation.signs 12 0x207575a3758373212130321085a7213075a885a732717531)) = box27689_1_gram33_run0 := by decide +kernel

private theorem box27689_1_gram33_run : box27689_1_gram32_left.bind (run row27689Orientation.signs 12 0x207575a3758373212130321085a7213075a885a732717531) = box27689_1_gram33_run0 :=
  box27689_1_gram33_run0_eq

def box27689_1_gram33 : Tree 12 := .close 12 0x207575a3758373212130321085a7213075a885a732717531
private theorem box27689_1_gram33_checked : box27689_1_gram33.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram32_left = true :=
  Tree.checkToFrom_close_eq box27689_1_gram33_run (by decide +kernel)

private def box27689_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram32_right.bind (run row27689Orientation.signs 1 0xa187))).map Grid.toRows)
private def box27689_1_gram34_run0 : Option (Grid 12) := box27689_1_gram34_run0Rows.map Grid.ofRows
private theorem box27689_1_gram34_run0_eq : (box27689_1_gram32_right.bind (run row27689Orientation.signs 1 0xa187)) = box27689_1_gram34_run0 := by decide +kernel

private theorem box27689_1_gram34_run : box27689_1_gram32_right.bind (run row27689Orientation.signs 1 0xa187) = box27689_1_gram34_run0 :=
  box27689_1_gram34_run0_eq

private def box27689_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram34_run0 0 0 3 7 (158265958901298) false).map Grid.toRows)
private def box27689_1_gram34_left : Option (Grid 12) := box27689_1_gram34_leftRows.map Grid.ofRows
private theorem box27689_1_gram34_left_eq : splitChild? row27689Orientation.signs box27689_1_gram34_run0 0 0 3 7 (158265958901298) false = box27689_1_gram34_left := by decide +kernel

private def box27689_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram34_run0 0 0 3 7 (158265958901298) true).map Grid.toRows)
private def box27689_1_gram34_right : Option (Grid 12) := box27689_1_gram34_rightRows.map Grid.ofRows
private theorem box27689_1_gram34_right_eq : splitChild? row27689Orientation.signs box27689_1_gram34_run0 0 0 3 7 (158265958901298) true = box27689_1_gram34_right := by decide +kernel

private def box27689_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram34_left.bind (run row27689Orientation.signs 3 0xa38782738073))).map Grid.toRows)
private def box27689_1_gram35_run0 : Option (Grid 12) := box27689_1_gram35_run0Rows.map Grid.ofRows
private theorem box27689_1_gram35_run0_eq : (box27689_1_gram34_left.bind (run row27689Orientation.signs 3 0xa38782738073)) = box27689_1_gram35_run0 := by decide +kernel

private theorem box27689_1_gram35_run : box27689_1_gram34_left.bind (run row27689Orientation.signs 3 0xa38782738073) = box27689_1_gram35_run0 :=
  box27689_1_gram35_run0_eq

private def box27689_1_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram35_run0 0 0 1 7 (-38411486819983) false).map Grid.toRows)
private def box27689_1_gram35_left : Option (Grid 12) := box27689_1_gram35_leftRows.map Grid.ofRows
private theorem box27689_1_gram35_left_eq : splitChild? row27689Orientation.signs box27689_1_gram35_run0 0 0 1 7 (-38411486819983) false = box27689_1_gram35_left := by decide +kernel

private def box27689_1_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram35_run0 0 0 1 7 (-38411486819983) true).map Grid.toRows)
private def box27689_1_gram35_right : Option (Grid 12) := box27689_1_gram35_rightRows.map Grid.ofRows
private theorem box27689_1_gram35_right_eq : splitChild? row27689Orientation.signs box27689_1_gram35_run0 0 0 1 7 (-38411486819983) true = box27689_1_gram35_right := by decide +kernel

private def box27689_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram35_left.bind (run row27689Orientation.signs 13 0x50435471a17575a375a195415431a187a9749143437132719731))).map Grid.toRows)
private def box27689_1_gram36_run0 : Option (Grid 12) := box27689_1_gram36_run0Rows.map Grid.ofRows
private theorem box27689_1_gram36_run0_eq : (box27689_1_gram35_left.bind (run row27689Orientation.signs 13 0x50435471a17575a375a195415431a187a9749143437132719731)) = box27689_1_gram36_run0 := by decide +kernel

private theorem box27689_1_gram36_run : box27689_1_gram35_left.bind (run row27689Orientation.signs 13 0x50435471a17575a375a195415431a187a9749143437132719731) = box27689_1_gram36_run0 :=
  box27689_1_gram36_run0_eq

private def box27689_1_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram36_run0 0 0 3 7 (135135560875757) false).map Grid.toRows)
private def box27689_1_gram36_left : Option (Grid 12) := box27689_1_gram36_leftRows.map Grid.ofRows
private theorem box27689_1_gram36_left_eq : splitChild? row27689Orientation.signs box27689_1_gram36_run0 0 0 3 7 (135135560875757) false = box27689_1_gram36_left := by decide +kernel

private def box27689_1_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_1_gram36_run0 0 0 3 7 (135135560875757) true).map Grid.toRows)
private def box27689_1_gram36_right : Option (Grid 12) := box27689_1_gram36_rightRows.map Grid.ofRows
private theorem box27689_1_gram36_right_eq : splitChild? row27689Orientation.signs box27689_1_gram36_run0 0 0 3 7 (135135560875757) true = box27689_1_gram36_right := by decide +kernel

private def box27689_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram36_left.bind (run row27689Orientation.signs 32 0x52b652a3b562b28153712180b597b197b17597a395a375a352a3b193a973b573827380735371705132a0a940a387b37575a3a073a45395718271a05170517031))).map Grid.toRows)
private def box27689_1_gram37_run0 : Option (Grid 12) := box27689_1_gram37_run0Rows.map Grid.ofRows
private theorem box27689_1_gram37_run0_eq : (box27689_1_gram36_left.bind (run row27689Orientation.signs 32 0x52b652a3b562b28153712180b597b197b17597a395a375a352a3b193a973b573827380735371705132a0a940a387b37575a3a073a45395718271a05170517031)) = box27689_1_gram37_run0 := by decide +kernel

private theorem box27689_1_gram37_run : box27689_1_gram36_left.bind (run row27689Orientation.signs 32 0x52b652a3b562b28153712180b597b197b17597a395a375a352a3b193a973b573827380735371705132a0a940a387b37575a3a073a45395718271a05170517031) = box27689_1_gram37_run0 :=
  box27689_1_gram37_run0_eq

def box27689_1_gram37 : Tree 12 := .close 32 0x52b652a3b562b28153712180b597b197b17597a395a375a352a3b193a973b573827380735371705132a0a940a387b37575a3a073a45395718271a05170517031
private theorem box27689_1_gram37_checked : box27689_1_gram37.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram36_left = true :=
  Tree.checkToFrom_close_eq box27689_1_gram37_run (by decide +kernel)

private def box27689_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram36_right.bind (run row27689Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27689_1_gram38_run0 : Option (Grid 12) := box27689_1_gram38_run0Rows.map Grid.ofRows
private theorem box27689_1_gram38_run0_eq : (box27689_1_gram36_right.bind (run row27689Orientation.signs 2 0xa1757531)) = box27689_1_gram38_run0 := by decide +kernel

private theorem box27689_1_gram38_run : box27689_1_gram36_right.bind (run row27689Orientation.signs 2 0xa1757531) = box27689_1_gram38_run0 :=
  box27689_1_gram38_run0_eq

def box27689_1_gram38 : Tree 12 := .close 2 0xa1757531
private theorem box27689_1_gram38_checked : box27689_1_gram38.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram36_right = true :=
  Tree.checkToFrom_close_eq box27689_1_gram38_run (by decide +kernel)

def box27689_1_gram36 : Tree 12 := .split 13 0x50435471a17575a375a195415431a187a9749143437132719731 3 7 (135135560875757) box27689_1_gram37 box27689_1_gram38
private theorem box27689_1_gram36_checked : box27689_1_gram36.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram35_left = true :=
  Tree.checkToFrom_split_eq box27689_1_gram36_run box27689_1_gram36_left_eq box27689_1_gram36_right_eq box27689_1_gram37_checked box27689_1_gram38_checked

private def box27689_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram35_right.bind (run row27689Orientation.signs 32 0xb562b281b5718231523182a032a03280218075a885a7b197b276b17575a352a38193978380a28271a0515341762132a03280218098408540a08761a5a175708475a354a3504375a154a14081a47184718271a05180312180a187b174a1748174b193914380435043547143718271))).map Grid.toRows)
private def box27689_1_gram39_run0 : Option (Grid 12) := box27689_1_gram39_run0Rows.map Grid.ofRows
private theorem box27689_1_gram39_run0_eq : (box27689_1_gram35_right.bind (run row27689Orientation.signs 32 0xb562b281b5718231523182a032a03280218075a885a7b197b276b17575a352a38193978380a28271a0515341762132a03280218098408540a08761a5a175708475a354a3504375a154a14081a47184718271a05180312180a187b174a1748174b193914380435043547143718271)) = box27689_1_gram39_run0 := by decide +kernel

private def box27689_1_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram39_run0.bind (run row27689Orientation.signs 23 0xb562b281b5718231523182a032a03280218075a885a7b197b276b17575a352a38193978380a28271a05153417621))).map Grid.toRows)
private def box27689_1_gram39_run32 : Option (Grid 12) := box27689_1_gram39_run32Rows.map Grid.ofRows
private theorem box27689_1_gram39_run32_eq : (box27689_1_gram39_run0.bind (run row27689Orientation.signs 23 0xb562b281b5718231523182a032a03280218075a885a7b197b276b17575a352a38193978380a28271a05153417621)) = box27689_1_gram39_run32 := by decide +kernel

private theorem box27689_1_gram39_run : box27689_1_gram35_right.bind (run row27689Orientation.signs 55 0xb562b281b5718231523182a032a03280218075a885a7b197b276b17575a352a38193978380a28271a0515341762132a03280218098408540a08761a5a175708475a354a3504375a154a14081a47184718271a05180312180a187b174a1748174b193914380435043547143718271) = box27689_1_gram39_run32 :=
  run_from_eq row27689Orientation.signs 32 23 0xb562b281b5718231523182a032a03280218075a885a7b197b276b17575a352a38193978380a28271a0515341762132a03280218098408540a08761a5a175708475a354a3504375a154a14081a47184718271a05180312180a187b174a1748174b193914380435043547143718271 box27689_1_gram39_run0_eq (box27689_1_gram39_run32_eq)

def box27689_1_gram39 : Tree 12 := .close 55 0xb562b281b5718231523182a032a03280218075a885a7b197b276b17575a352a38193978380a28271a0515341762132a03280218098408540a08761a5a175708475a354a3504375a154a14081a47184718271a05180312180a187b174a1748174b193914380435043547143718271
private theorem box27689_1_gram39_checked : box27689_1_gram39.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram35_right = true :=
  Tree.checkToFrom_close_eq box27689_1_gram39_run (by decide +kernel)

def box27689_1_gram35 : Tree 12 := .split 3 0xa38782738073 1 7 (-38411486819983) box27689_1_gram36 box27689_1_gram39
private theorem box27689_1_gram35_checked : box27689_1_gram35.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram34_left = true :=
  Tree.checkToFrom_split_eq box27689_1_gram35_run box27689_1_gram35_left_eq box27689_1_gram35_right_eq box27689_1_gram36_checked box27689_1_gram39_checked

private def box27689_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_1_gram34_right.bind (run row27689Orientation.signs 6 0x731071a5a175709375317031))).map Grid.toRows)
private def box27689_1_gram40_run0 : Option (Grid 12) := box27689_1_gram40_run0Rows.map Grid.ofRows
private theorem box27689_1_gram40_run0_eq : (box27689_1_gram34_right.bind (run row27689Orientation.signs 6 0x731071a5a175709375317031)) = box27689_1_gram40_run0 := by decide +kernel

private theorem box27689_1_gram40_run : box27689_1_gram34_right.bind (run row27689Orientation.signs 6 0x731071a5a175709375317031) = box27689_1_gram40_run0 :=
  box27689_1_gram40_run0_eq

def box27689_1_gram40 : Tree 12 := .close 6 0x731071a5a175709375317031
private theorem box27689_1_gram40_checked : box27689_1_gram40.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram34_right = true :=
  Tree.checkToFrom_close_eq box27689_1_gram40_run (by decide +kernel)

def box27689_1_gram34 : Tree 12 := .split 1 0xa187 3 7 (158265958901298) box27689_1_gram35 box27689_1_gram40
private theorem box27689_1_gram34_checked : box27689_1_gram34.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram32_right = true :=
  Tree.checkToFrom_split_eq box27689_1_gram34_run box27689_1_gram34_left_eq box27689_1_gram34_right_eq box27689_1_gram35_checked box27689_1_gram40_checked

def box27689_1_gram32 : Tree 12 := .split 1 0xb397 1 7 (-62142239410325) box27689_1_gram33 box27689_1_gram34
private theorem box27689_1_gram32_checked : box27689_1_gram32.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box27689_1_gram32_run box27689_1_gram32_left_eq box27689_1_gram32_right_eq box27689_1_gram33_checked box27689_1_gram34_checked

def box27689_1_gram4 : Tree 12 := .split 0 0x0 3 7 (112005162850217) box27689_1_gram5 box27689_1_gram32
private theorem box27689_1_gram4_checked : box27689_1_gram4.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27689_1_gram4_run box27689_1_gram4_left_eq box27689_1_gram4_right_eq box27689_1_gram5_checked box27689_1_gram32_checked

def box27689_1_gram0 : Tree 12 := .split 12 0x76b275a221303210b27652a376b221303210439021303210 1 7 (-109603744591010) box27689_1_gram1 box27689_1_gram4
private theorem box27689_1_gram0_checked : box27689_1_gram0.checkToFrom row27689Orientation.signs (fun _ => false) box27689_1_start = true :=
  Tree.checkToFrom_split_eq box27689_1_gram0_run box27689_1_gram0_left_eq box27689_1_gram0_right_eq box27689_1_gram1_checked box27689_1_gram4_checked

def box27689_1 : CoherenceTree 12 := .box box27689_1_gram0

theorem box27689_1_checked : box27689_1.withAngles row27689Pattern row27689Orientation.signs row27689Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27689Pattern) (s := row27689Orientation.signs) (cuts := row27689Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27689_1_gram0)
    box27689_1_start_eq box27689_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

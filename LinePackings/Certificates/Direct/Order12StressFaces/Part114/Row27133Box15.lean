module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27133Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27133 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27133_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27133Pattern row27133Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27133_15_start : Option (Grid 12) := box27133_15_startRows.map Grid.ofRows
private theorem box27133_15_start_eq : (some (angleStart row27133Pattern row27133Cuts (209329421742506, 209698857649439))) = box27133_15_start := by decide +kernel

private def box27133_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_15_start.bind (run row27133Orientation.signs 19 0x2130321080439031213032108493213032109384849393848493a973a053a043904121303210))).map Grid.toRows)
private def box27133_15_gram0_run0 : Option (Grid 12) := box27133_15_gram0_run0Rows.map Grid.ofRows
private theorem box27133_15_gram0_run0_eq : (box27133_15_start.bind (run row27133Orientation.signs 19 0x2130321080439031213032108493213032109384849393848493a973a053a043904121303210)) = box27133_15_gram0_run0 := by decide +kernel

private theorem box27133_15_gram0_run : box27133_15_start.bind (run row27133Orientation.signs 19 0x2130321080439031213032108493213032109384849393848493a973a053a043904121303210) = box27133_15_gram0_run0 :=
  box27133_15_gram0_run0_eq

private def box27133_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_15_gram0_run0 0 0 0 7 (119787614801520) false).map Grid.toRows)
private def box27133_15_gram0_left : Option (Grid 12) := box27133_15_gram0_leftRows.map Grid.ofRows
private theorem box27133_15_gram0_left_eq : splitChild? row27133Orientation.signs box27133_15_gram0_run0 0 0 0 7 (119787614801520) false = box27133_15_gram0_left := by decide +kernel

private def box27133_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_15_gram0_run0 0 0 0 7 (119787614801520) true).map Grid.toRows)
private def box27133_15_gram0_right : Option (Grid 12) := box27133_15_gram0_rightRows.map Grid.ofRows
private theorem box27133_15_gram0_right_eq : splitChild? row27133Orientation.signs box27133_15_gram0_run0 0 0 0 7 (119787614801520) true = box27133_15_gram0_right := by decide +kernel

private def box27133_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_15_gram0_left.bind (run row27133Orientation.signs 2 0xa0729072))).map Grid.toRows)
private def box27133_15_gram1_run0 : Option (Grid 12) := box27133_15_gram1_run0Rows.map Grid.ofRows
private theorem box27133_15_gram1_run0_eq : (box27133_15_gram0_left.bind (run row27133Orientation.signs 2 0xa0729072)) = box27133_15_gram1_run0 := by decide +kernel

private theorem box27133_15_gram1_run : box27133_15_gram0_left.bind (run row27133Orientation.signs 2 0xa0729072) = box27133_15_gram1_run0 :=
  box27133_15_gram1_run0_eq

private def box27133_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_15_gram1_run0 0 0 4 7 (-119787614801521) false).map Grid.toRows)
private def box27133_15_gram1_left : Option (Grid 12) := box27133_15_gram1_leftRows.map Grid.ofRows
private theorem box27133_15_gram1_left_eq : splitChild? row27133Orientation.signs box27133_15_gram1_run0 0 0 4 7 (-119787614801521) false = box27133_15_gram1_left := by decide +kernel

private def box27133_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_15_gram1_run0 0 0 4 7 (-119787614801521) true).map Grid.toRows)
private def box27133_15_gram1_right : Option (Grid 12) := box27133_15_gram1_rightRows.map Grid.ofRows
private theorem box27133_15_gram1_right_eq : splitChild? row27133Orientation.signs box27133_15_gram1_run0 0 0 4 7 (-119787614801521) true = box27133_15_gram1_right := by decide +kernel

private def box27133_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_15_gram1_left.bind (run row27133Orientation.signs 3 0x938484977340))).map Grid.toRows)
private def box27133_15_gram2_run0 : Option (Grid 12) := box27133_15_gram2_run0Rows.map Grid.ofRows
private theorem box27133_15_gram2_run0_eq : (box27133_15_gram1_left.bind (run row27133Orientation.signs 3 0x938484977340)) = box27133_15_gram2_run0 := by decide +kernel

private theorem box27133_15_gram2_run : box27133_15_gram1_left.bind (run row27133Orientation.signs 3 0x938484977340) = box27133_15_gram2_run0 :=
  box27133_15_gram2_run0_eq

private def box27133_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_15_gram2_run0 0 0 0 7 (74831993377561) false).map Grid.toRows)
private def box27133_15_gram2_left : Option (Grid 12) := box27133_15_gram2_leftRows.map Grid.ofRows
private theorem box27133_15_gram2_left_eq : splitChild? row27133Orientation.signs box27133_15_gram2_run0 0 0 0 7 (74831993377561) false = box27133_15_gram2_left := by decide +kernel

private def box27133_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_15_gram2_run0 0 0 0 7 (74831993377561) true).map Grid.toRows)
private def box27133_15_gram2_right : Option (Grid 12) := box27133_15_gram2_rightRows.map Grid.ofRows
private theorem box27133_15_gram2_right_eq : splitChild? row27133Orientation.signs box27133_15_gram2_run0 0 0 0 7 (74831993377561) true = box27133_15_gram2_right := by decide +kernel

private def box27133_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_15_gram2_left.bind (run row27133Orientation.signs 5 0xa07470a3a07273407430))).map Grid.toRows)
private def box27133_15_gram3_run0 : Option (Grid 12) := box27133_15_gram3_run0Rows.map Grid.ofRows
private theorem box27133_15_gram3_run0_eq : (box27133_15_gram2_left.bind (run row27133Orientation.signs 5 0xa07470a3a07273407430)) = box27133_15_gram3_run0 := by decide +kernel

private theorem box27133_15_gram3_run : box27133_15_gram2_left.bind (run row27133Orientation.signs 5 0xa07470a3a07273407430) = box27133_15_gram3_run0 :=
  box27133_15_gram3_run0_eq

def box27133_15_gram3 : Tree 12 := .close 5 0xa07470a3a07273407430
private theorem box27133_15_gram3_checked : box27133_15_gram3.checkToFrom row27133Orientation.signs (fun _ => false) box27133_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box27133_15_gram3_run (by decide +kernel)

private def box27133_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_15_gram2_right.bind (run row27133Orientation.signs 19 0x40977094907470439072923174a032a074302130a09770949072928182713270734074307130))).map Grid.toRows)
private def box27133_15_gram4_run0 : Option (Grid 12) := box27133_15_gram4_run0Rows.map Grid.ofRows
private theorem box27133_15_gram4_run0_eq : (box27133_15_gram2_right.bind (run row27133Orientation.signs 19 0x40977094907470439072923174a032a074302130a09770949072928182713270734074307130)) = box27133_15_gram4_run0 := by decide +kernel

private theorem box27133_15_gram4_run : box27133_15_gram2_right.bind (run row27133Orientation.signs 19 0x40977094907470439072923174a032a074302130a09770949072928182713270734074307130) = box27133_15_gram4_run0 :=
  box27133_15_gram4_run0_eq

def box27133_15_gram4 : Tree 12 := .close 19 0x40977094907470439072923174a032a074302130a09770949072928182713270734074307130
private theorem box27133_15_gram4_checked : box27133_15_gram4.checkToFrom row27133Orientation.signs (fun _ => false) box27133_15_gram2_right = true :=
  Tree.checkToFrom_close_eq box27133_15_gram4_run (by decide +kernel)

def box27133_15_gram2 : Tree 12 := .split 3 0x938484977340 0 7 (74831993377561) box27133_15_gram3 box27133_15_gram4
private theorem box27133_15_gram2_checked : box27133_15_gram2.checkToFrom row27133Orientation.signs (fun _ => false) box27133_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box27133_15_gram2_run box27133_15_gram2_left_eq box27133_15_gram2_right_eq box27133_15_gram3_checked box27133_15_gram4_checked

private def box27133_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_15_gram1_right.bind (run row27133Orientation.signs 9 0xa094a97490727032923174a032a0a097a974))).map Grid.toRows)
private def box27133_15_gram5_run0 : Option (Grid 12) := box27133_15_gram5_run0Rows.map Grid.ofRows
private theorem box27133_15_gram5_run0_eq : (box27133_15_gram1_right.bind (run row27133Orientation.signs 9 0xa094a97490727032923174a032a0a097a974)) = box27133_15_gram5_run0 := by decide +kernel

private theorem box27133_15_gram5_run : box27133_15_gram1_right.bind (run row27133Orientation.signs 9 0xa094a97490727032923174a032a0a097a974) = box27133_15_gram5_run0 :=
  box27133_15_gram5_run0_eq

def box27133_15_gram5 : Tree 12 := .close 9 0xa094a97490727032923174a032a0a097a974
private theorem box27133_15_gram5_checked : box27133_15_gram5.checkToFrom row27133Orientation.signs (fun _ => false) box27133_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box27133_15_gram5_run (by decide +kernel)

def box27133_15_gram1 : Tree 12 := .split 2 0xa0729072 4 7 (-119787614801521) box27133_15_gram2 box27133_15_gram5
private theorem box27133_15_gram1_checked : box27133_15_gram1.checkToFrom row27133Orientation.signs (fun _ => false) box27133_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27133_15_gram1_run box27133_15_gram1_left_eq box27133_15_gram1_right_eq box27133_15_gram2_checked box27133_15_gram5_checked

private theorem box27133_15_gram6_run : box27133_15_gram0_right.bind (run row27133Orientation.signs 0 0x0) = box27133_15_gram0_right :=
  run_from_zero row27133Orientation.signs 0 box27133_15_gram0_right

private def box27133_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_15_gram0_right 0 0 4 7 (-119787614801521) false).map Grid.toRows)
private def box27133_15_gram6_left : Option (Grid 12) := box27133_15_gram6_leftRows.map Grid.ofRows
private theorem box27133_15_gram6_left_eq : splitChild? row27133Orientation.signs box27133_15_gram0_right 0 0 4 7 (-119787614801521) false = box27133_15_gram6_left := by decide +kernel

private def box27133_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_15_gram0_right 0 0 4 7 (-119787614801521) true).map Grid.toRows)
private def box27133_15_gram6_right : Option (Grid 12) := box27133_15_gram6_rightRows.map Grid.ofRows
private theorem box27133_15_gram6_right_eq : splitChild? row27133Orientation.signs box27133_15_gram0_right 0 0 4 7 (-119787614801521) true = box27133_15_gram6_right := by decide +kernel

private theorem box27133_15_gram7_run : box27133_15_gram6_left.bind (run row27133Orientation.signs 0 0x0) = box27133_15_gram6_left :=
  run_from_zero row27133Orientation.signs 0 box27133_15_gram6_left

private def box27133_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_15_gram6_left 0 0 0 7 (164743236225479) false).map Grid.toRows)
private def box27133_15_gram7_left : Option (Grid 12) := box27133_15_gram7_leftRows.map Grid.ofRows
private theorem box27133_15_gram7_left_eq : splitChild? row27133Orientation.signs box27133_15_gram6_left 0 0 0 7 (164743236225479) false = box27133_15_gram7_left := by decide +kernel

private def box27133_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_15_gram6_left 0 0 0 7 (164743236225479) true).map Grid.toRows)
private def box27133_15_gram7_right : Option (Grid 12) := box27133_15_gram7_rightRows.map Grid.ofRows
private theorem box27133_15_gram7_right_eq : splitChild? row27133Orientation.signs box27133_15_gram6_left 0 0 0 7 (164743236225479) true = box27133_15_gram7_right := by decide +kernel

private def box27133_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_15_gram7_left.bind (run row27133Orientation.signs 17 0x80949843804390729281849082708430931080438490809190729281213032707340))).map Grid.toRows)
private def box27133_15_gram8_run0 : Option (Grid 12) := box27133_15_gram8_run0Rows.map Grid.ofRows
private theorem box27133_15_gram8_run0_eq : (box27133_15_gram7_left.bind (run row27133Orientation.signs 17 0x80949843804390729281849082708430931080438490809190729281213032707340)) = box27133_15_gram8_run0 := by decide +kernel

private theorem box27133_15_gram8_run : box27133_15_gram7_left.bind (run row27133Orientation.signs 17 0x80949843804390729281849082708430931080438490809190729281213032707340) = box27133_15_gram8_run0 :=
  box27133_15_gram8_run0_eq

def box27133_15_gram8 : Tree 12 := .close 17 0x80949843804390729281849082708430931080438490809190729281213032707340
private theorem box27133_15_gram8_checked : box27133_15_gram8.checkToFrom row27133Orientation.signs (fun _ => false) box27133_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box27133_15_gram8_run (by decide +kernel)

private def box27133_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_15_gram7_right.bind (run row27133Orientation.signs 7 0x8270843021308074327073407320))).map Grid.toRows)
private def box27133_15_gram9_run0 : Option (Grid 12) := box27133_15_gram9_run0Rows.map Grid.ofRows
private theorem box27133_15_gram9_run0_eq : (box27133_15_gram7_right.bind (run row27133Orientation.signs 7 0x8270843021308074327073407320)) = box27133_15_gram9_run0 := by decide +kernel

private theorem box27133_15_gram9_run : box27133_15_gram7_right.bind (run row27133Orientation.signs 7 0x8270843021308074327073407320) = box27133_15_gram9_run0 :=
  box27133_15_gram9_run0_eq

private def box27133_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_15_gram9_run0 0 0 4 7 (-162897677355852) false).map Grid.toRows)
private def box27133_15_gram9_left : Option (Grid 12) := box27133_15_gram9_leftRows.map Grid.ofRows
private theorem box27133_15_gram9_left_eq : splitChild? row27133Orientation.signs box27133_15_gram9_run0 0 0 4 7 (-162897677355852) false = box27133_15_gram9_left := by decide +kernel

private def box27133_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_15_gram9_run0 0 0 4 7 (-162897677355852) true).map Grid.toRows)
private def box27133_15_gram9_right : Option (Grid 12) := box27133_15_gram9_rightRows.map Grid.ofRows
private theorem box27133_15_gram9_right_eq : splitChild? row27133Orientation.signs box27133_15_gram9_run0 0 0 4 7 (-162897677355852) true = box27133_15_gram9_right := by decide +kernel

private def box27133_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_15_gram9_left.bind (run row27133Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27133_15_gram10_run0 : Option (Grid 12) := box27133_15_gram10_run0Rows.map Grid.ofRows
private theorem box27133_15_gram10_run0_eq : (box27133_15_gram9_left.bind (run row27133Orientation.signs 1 0x7043)) = box27133_15_gram10_run0 := by decide +kernel

private theorem box27133_15_gram10_run : box27133_15_gram9_left.bind (run row27133Orientation.signs 1 0x7043) = box27133_15_gram10_run0 :=
  box27133_15_gram10_run0_eq

def box27133_15_gram10 : Tree 12 := .close 1 0x7043
private theorem box27133_15_gram10_checked : box27133_15_gram10.checkToFrom row27133Orientation.signs (fun _ => false) box27133_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box27133_15_gram10_run (by decide +kernel)

private def box27133_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_15_gram9_right.bind (run row27133Orientation.signs 5 0x42979281827442979281))).map Grid.toRows)
private def box27133_15_gram11_run0 : Option (Grid 12) := box27133_15_gram11_run0Rows.map Grid.ofRows
private theorem box27133_15_gram11_run0_eq : (box27133_15_gram9_right.bind (run row27133Orientation.signs 5 0x42979281827442979281)) = box27133_15_gram11_run0 := by decide +kernel

private theorem box27133_15_gram11_run : box27133_15_gram9_right.bind (run row27133Orientation.signs 5 0x42979281827442979281) = box27133_15_gram11_run0 :=
  box27133_15_gram11_run0_eq

private def box27133_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_15_gram11_run0 0 0 0 7 (187221046937459) false).map Grid.toRows)
private def box27133_15_gram11_left : Option (Grid 12) := box27133_15_gram11_leftRows.map Grid.ofRows
private theorem box27133_15_gram11_left_eq : splitChild? row27133Orientation.signs box27133_15_gram11_run0 0 0 0 7 (187221046937459) false = box27133_15_gram11_left := by decide +kernel

private def box27133_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_15_gram11_run0 0 0 0 7 (187221046937459) true).map Grid.toRows)
private def box27133_15_gram11_right : Option (Grid 12) := box27133_15_gram11_rightRows.map Grid.ofRows
private theorem box27133_15_gram11_right_eq : splitChild? row27133Orientation.signs box27133_15_gram11_run0 0 0 0 7 (187221046937459) true = box27133_15_gram11_right := by decide +kernel

private def box27133_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_15_gram11_left.bind (run row27133Orientation.signs 11 0x43213240214021304297214392814231827032707340))).map Grid.toRows)
private def box27133_15_gram12_run0 : Option (Grid 12) := box27133_15_gram12_run0Rows.map Grid.ofRows
private theorem box27133_15_gram12_run0_eq : (box27133_15_gram11_left.bind (run row27133Orientation.signs 11 0x43213240214021304297214392814231827032707340)) = box27133_15_gram12_run0 := by decide +kernel

private theorem box27133_15_gram12_run : box27133_15_gram11_left.bind (run row27133Orientation.signs 11 0x43213240214021304297214392814231827032707340) = box27133_15_gram12_run0 :=
  box27133_15_gram12_run0_eq

def box27133_15_gram12 : Tree 12 := .close 11 0x43213240214021304297214392814231827032707340
private theorem box27133_15_gram12_checked : box27133_15_gram12.checkToFrom row27133Orientation.signs (fun _ => false) box27133_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box27133_15_gram12_run (by decide +kernel)

private def box27133_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_15_gram11_right.bind (run row27133Orientation.signs 12 0x402121402130421042974273214392818270327073407320))).map Grid.toRows)
private def box27133_15_gram13_run0 : Option (Grid 12) := box27133_15_gram13_run0Rows.map Grid.ofRows
private theorem box27133_15_gram13_run0_eq : (box27133_15_gram11_right.bind (run row27133Orientation.signs 12 0x402121402130421042974273214392818270327073407320)) = box27133_15_gram13_run0 := by decide +kernel

private theorem box27133_15_gram13_run : box27133_15_gram11_right.bind (run row27133Orientation.signs 12 0x402121402130421042974273214392818270327073407320) = box27133_15_gram13_run0 :=
  box27133_15_gram13_run0_eq

def box27133_15_gram13 : Tree 12 := .close 12 0x402121402130421042974273214392818270327073407320
private theorem box27133_15_gram13_checked : box27133_15_gram13.checkToFrom row27133Orientation.signs (fun _ => false) box27133_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box27133_15_gram13_run (by decide +kernel)

def box27133_15_gram11 : Tree 12 := .split 5 0x42979281827442979281 0 7 (187221046937459) box27133_15_gram12 box27133_15_gram13
private theorem box27133_15_gram11_checked : box27133_15_gram11.checkToFrom row27133Orientation.signs (fun _ => false) box27133_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box27133_15_gram11_run box27133_15_gram11_left_eq box27133_15_gram11_right_eq box27133_15_gram12_checked box27133_15_gram13_checked

def box27133_15_gram9 : Tree 12 := .split 7 0x8270843021308074327073407320 4 7 (-162897677355852) box27133_15_gram10 box27133_15_gram11
private theorem box27133_15_gram9_checked : box27133_15_gram9.checkToFrom row27133Orientation.signs (fun _ => false) box27133_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box27133_15_gram9_run box27133_15_gram9_left_eq box27133_15_gram9_right_eq box27133_15_gram10_checked box27133_15_gram11_checked

def box27133_15_gram7 : Tree 12 := .split 0 0x0 0 7 (164743236225479) box27133_15_gram8 box27133_15_gram9
private theorem box27133_15_gram7_checked : box27133_15_gram7.checkToFrom row27133Orientation.signs (fun _ => false) box27133_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box27133_15_gram7_run box27133_15_gram7_left_eq box27133_15_gram7_right_eq box27133_15_gram8_checked box27133_15_gram9_checked

private def box27133_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_15_gram6_right.bind (run row27133Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27133_15_gram14_run0 : Option (Grid 12) := box27133_15_gram14_run0Rows.map Grid.ofRows
private theorem box27133_15_gram14_run0_eq : (box27133_15_gram6_right.bind (run row27133Orientation.signs 1 0xa974)) = box27133_15_gram14_run0 := by decide +kernel

private theorem box27133_15_gram14_run : box27133_15_gram6_right.bind (run row27133Orientation.signs 1 0xa974) = box27133_15_gram14_run0 :=
  box27133_15_gram14_run0_eq

private def box27133_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_15_gram14_run0 0 0 0 7 (164743236225479) false).map Grid.toRows)
private def box27133_15_gram14_left : Option (Grid 12) := box27133_15_gram14_leftRows.map Grid.ofRows
private theorem box27133_15_gram14_left_eq : splitChild? row27133Orientation.signs box27133_15_gram14_run0 0 0 0 7 (164743236225479) false = box27133_15_gram14_left := by decide +kernel

private def box27133_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_15_gram14_run0 0 0 0 7 (164743236225479) true).map Grid.toRows)
private def box27133_15_gram14_right : Option (Grid 12) := box27133_15_gram14_rightRows.map Grid.ofRows
private theorem box27133_15_gram14_right_eq : splitChild? row27133Orientation.signs box27133_15_gram14_run0 0 0 0 7 (164743236225479) true = box27133_15_gram14_right := by decide +kernel

private def box27133_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_15_gram14_left.bind (run row27133Orientation.signs 11 0xa09790a4a0949072923132a02130a097907232707340))).map Grid.toRows)
private def box27133_15_gram15_run0 : Option (Grid 12) := box27133_15_gram15_run0Rows.map Grid.ofRows
private theorem box27133_15_gram15_run0_eq : (box27133_15_gram14_left.bind (run row27133Orientation.signs 11 0xa09790a4a0949072923132a02130a097907232707340)) = box27133_15_gram15_run0 := by decide +kernel

private theorem box27133_15_gram15_run : box27133_15_gram14_left.bind (run row27133Orientation.signs 11 0xa09790a4a0949072923132a02130a097907232707340) = box27133_15_gram15_run0 :=
  box27133_15_gram15_run0_eq

def box27133_15_gram15 : Tree 12 := .close 11 0xa09790a4a0949072923132a02130a097907232707340
private theorem box27133_15_gram15_checked : box27133_15_gram15.checkToFrom row27133Orientation.signs (fun _ => false) box27133_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box27133_15_gram15_run (by decide +kernel)

private def box27133_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_15_gram14_right.bind (run row27133Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27133_15_gram16_run0 : Option (Grid 12) := box27133_15_gram16_run0Rows.map Grid.ofRows
private theorem box27133_15_gram16_run0_eq : (box27133_15_gram14_right.bind (run row27133Orientation.signs 1 0x7320)) = box27133_15_gram16_run0 := by decide +kernel

private theorem box27133_15_gram16_run : box27133_15_gram14_right.bind (run row27133Orientation.signs 1 0x7320) = box27133_15_gram16_run0 :=
  box27133_15_gram16_run0_eq

private def box27133_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_15_gram16_run0 0 0 4 7 (-74831993377562) false).map Grid.toRows)
private def box27133_15_gram16_left : Option (Grid 12) := box27133_15_gram16_leftRows.map Grid.ofRows
private theorem box27133_15_gram16_left_eq : splitChild? row27133Orientation.signs box27133_15_gram16_run0 0 0 4 7 (-74831993377562) false = box27133_15_gram16_left := by decide +kernel

private def box27133_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_15_gram16_run0 0 0 4 7 (-74831993377562) true).map Grid.toRows)
private def box27133_15_gram16_right : Option (Grid 12) := box27133_15_gram16_rightRows.map Grid.ofRows
private theorem box27133_15_gram16_right_eq : splitChild? row27133Orientation.signs box27133_15_gram16_run0 0 0 4 7 (-74831993377562) true = box27133_15_gram16_right := by decide +kernel

private theorem box27133_15_gram17_run : box27133_15_gram16_left.bind (run row27133Orientation.signs 0 0x0) = box27133_15_gram16_left :=
  run_from_zero row27133Orientation.signs 0 box27133_15_gram16_left

private def box27133_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_15_gram16_left 0 0 0 7 (187221046937459) false).map Grid.toRows)
private def box27133_15_gram17_left : Option (Grid 12) := box27133_15_gram17_leftRows.map Grid.ofRows
private theorem box27133_15_gram17_left_eq : splitChild? row27133Orientation.signs box27133_15_gram16_left 0 0 0 7 (187221046937459) false = box27133_15_gram17_left := by decide +kernel

private def box27133_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_15_gram16_left 0 0 0 7 (187221046937459) true).map Grid.toRows)
private def box27133_15_gram17_right : Option (Grid 12) := box27133_15_gram17_rightRows.map Grid.ofRows
private theorem box27133_15_gram17_right_eq : splitChild? row27133Orientation.signs box27133_15_gram16_left 0 0 0 7 (187221046937459) true = box27133_15_gram17_right := by decide +kernel

private def box27133_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_15_gram17_left.bind (run row27133Orientation.signs 13 0x742042104297219792a442317140423071302130429732707340))).map Grid.toRows)
private def box27133_15_gram18_run0 : Option (Grid 12) := box27133_15_gram18_run0Rows.map Grid.ofRows
private theorem box27133_15_gram18_run0_eq : (box27133_15_gram17_left.bind (run row27133Orientation.signs 13 0x742042104297219792a442317140423071302130429732707340)) = box27133_15_gram18_run0 := by decide +kernel

private theorem box27133_15_gram18_run : box27133_15_gram17_left.bind (run row27133Orientation.signs 13 0x742042104297219792a442317140423071302130429732707340) = box27133_15_gram18_run0 :=
  box27133_15_gram18_run0_eq

def box27133_15_gram18 : Tree 12 := .close 13 0x742042104297219792a442317140423071302130429732707340
private theorem box27133_15_gram18_checked : box27133_15_gram18.checkToFrom row27133Orientation.signs (fun _ => false) box27133_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box27133_15_gram18_run (by decide +kernel)

private def box27133_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_15_gram17_right.bind (run row27133Orientation.signs 17 0x2140213042103210429792a421a4a132423142302130429792818270327073407320))).map Grid.toRows)
private def box27133_15_gram19_run0 : Option (Grid 12) := box27133_15_gram19_run0Rows.map Grid.ofRows
private theorem box27133_15_gram19_run0_eq : (box27133_15_gram17_right.bind (run row27133Orientation.signs 17 0x2140213042103210429792a421a4a132423142302130429792818270327073407320)) = box27133_15_gram19_run0 := by decide +kernel

private theorem box27133_15_gram19_run : box27133_15_gram17_right.bind (run row27133Orientation.signs 17 0x2140213042103210429792a421a4a132423142302130429792818270327073407320) = box27133_15_gram19_run0 :=
  box27133_15_gram19_run0_eq

def box27133_15_gram19 : Tree 12 := .close 17 0x2140213042103210429792a421a4a132423142302130429792818270327073407320
private theorem box27133_15_gram19_checked : box27133_15_gram19.checkToFrom row27133Orientation.signs (fun _ => false) box27133_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box27133_15_gram19_run (by decide +kernel)

def box27133_15_gram17 : Tree 12 := .split 0 0x0 0 7 (187221046937459) box27133_15_gram18 box27133_15_gram19
private theorem box27133_15_gram17_checked : box27133_15_gram17.checkToFrom row27133Orientation.signs (fun _ => false) box27133_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box27133_15_gram17_run box27133_15_gram17_left_eq box27133_15_gram17_right_eq box27133_15_gram18_checked box27133_15_gram19_checked

private def box27133_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_15_gram16_right.bind (run row27133Orientation.signs 15 0x2041423142703270734021307320321074a9a9743240214074a942a7a974))).map Grid.toRows)
private def box27133_15_gram20_run0 : Option (Grid 12) := box27133_15_gram20_run0Rows.map Grid.ofRows
private theorem box27133_15_gram20_run0_eq : (box27133_15_gram16_right.bind (run row27133Orientation.signs 15 0x2041423142703270734021307320321074a9a9743240214074a942a7a974)) = box27133_15_gram20_run0 := by decide +kernel

private theorem box27133_15_gram20_run : box27133_15_gram16_right.bind (run row27133Orientation.signs 15 0x2041423142703270734021307320321074a9a9743240214074a942a7a974) = box27133_15_gram20_run0 :=
  box27133_15_gram20_run0_eq

def box27133_15_gram20 : Tree 12 := .close 15 0x2041423142703270734021307320321074a9a9743240214074a942a7a974
private theorem box27133_15_gram20_checked : box27133_15_gram20.checkToFrom row27133Orientation.signs (fun _ => false) box27133_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box27133_15_gram20_run (by decide +kernel)

def box27133_15_gram16 : Tree 12 := .split 1 0x7320 4 7 (-74831993377562) box27133_15_gram17 box27133_15_gram20
private theorem box27133_15_gram16_checked : box27133_15_gram16.checkToFrom row27133Orientation.signs (fun _ => false) box27133_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box27133_15_gram16_run box27133_15_gram16_left_eq box27133_15_gram16_right_eq box27133_15_gram17_checked box27133_15_gram20_checked

def box27133_15_gram14 : Tree 12 := .split 1 0xa974 0 7 (164743236225479) box27133_15_gram15 box27133_15_gram16
private theorem box27133_15_gram14_checked : box27133_15_gram14.checkToFrom row27133Orientation.signs (fun _ => false) box27133_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box27133_15_gram14_run box27133_15_gram14_left_eq box27133_15_gram14_right_eq box27133_15_gram15_checked box27133_15_gram16_checked

def box27133_15_gram6 : Tree 12 := .split 0 0x0 4 7 (-119787614801521) box27133_15_gram7 box27133_15_gram14
private theorem box27133_15_gram6_checked : box27133_15_gram6.checkToFrom row27133Orientation.signs (fun _ => false) box27133_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27133_15_gram6_run box27133_15_gram6_left_eq box27133_15_gram6_right_eq box27133_15_gram7_checked box27133_15_gram14_checked

def box27133_15_gram0 : Tree 12 := .split 19 0x2130321080439031213032108493213032109384849393848493a973a053a043904121303210 0 7 (119787614801520) box27133_15_gram1 box27133_15_gram6
private theorem box27133_15_gram0_checked : box27133_15_gram0.checkToFrom row27133Orientation.signs (fun _ => false) box27133_15_start = true :=
  Tree.checkToFrom_split_eq box27133_15_gram0_run box27133_15_gram0_left_eq box27133_15_gram0_right_eq box27133_15_gram1_checked box27133_15_gram6_checked

def box27133_15 : CoherenceTree 12 := .box box27133_15_gram0

theorem box27133_15_checked : box27133_15.withAngles row27133Pattern row27133Orientation.signs row27133Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27133Pattern) (s := row27133Orientation.signs) (cuts := row27133Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27133_15_gram0)
    box27133_15_start_eq box27133_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

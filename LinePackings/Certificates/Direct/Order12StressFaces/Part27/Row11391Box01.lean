module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11391 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11391_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11391Pattern row11391Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box11391_1_start : Option (Grid 12) := box11391_1_startRows.map Grid.ofRows
private theorem box11391_1_start_eq : (some (angleStart row11391Pattern row11391Cuts (204157319045446, 204526754952379))) = box11391_1_start := by decide +kernel

private def box11391_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_start.bind (run row11391Orientation.signs 14 0x213040313270708181434381a2b6b276a3849384a1848143b3726172))).map Grid.toRows)
private def box11391_1_gram0_run0 : Option (Grid 12) := box11391_1_gram0_run0Rows.map Grid.ofRows
private theorem box11391_1_gram0_run0_eq : (box11391_1_start.bind (run row11391Orientation.signs 14 0x213040313270708181434381a2b6b276a3849384a1848143b3726172)) = box11391_1_gram0_run0 := by decide +kernel

private theorem box11391_1_gram0_run : box11391_1_start.bind (run row11391Orientation.signs 14 0x213040313270708181434381a2b6b276a3849384a1848143b3726172) = box11391_1_gram0_run0 :=
  box11391_1_gram0_run0_eq

private def box11391_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram0_run0 0 0 5 10 (109603744591009) false).map Grid.toRows)
private def box11391_1_gram0_left : Option (Grid 12) := box11391_1_gram0_leftRows.map Grid.ofRows
private theorem box11391_1_gram0_left_eq : splitChild? row11391Orientation.signs box11391_1_gram0_run0 0 0 5 10 (109603744591009) false = box11391_1_gram0_left := by decide +kernel

private def box11391_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram0_run0 0 0 5 10 (109603744591009) true).map Grid.toRows)
private def box11391_1_gram0_right : Option (Grid 12) := box11391_1_gram0_rightRows.map Grid.ofRows
private theorem box11391_1_gram0_right_eq : splitChild? row11391Orientation.signs box11391_1_gram0_run0 0 0 5 10 (109603744591009) true = box11391_1_gram0_right := by decide +kernel

private theorem box11391_1_gram1_run : box11391_1_gram0_left.bind (run row11391Orientation.signs 0 0x0) = box11391_1_gram0_left :=
  run_from_zero row11391Orientation.signs 0 box11391_1_gram0_left

private def box11391_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram0_left 0 0 5 11 (-109044873993384) false).map Grid.toRows)
private def box11391_1_gram1_left : Option (Grid 12) := box11391_1_gram1_leftRows.map Grid.ofRows
private theorem box11391_1_gram1_left_eq : splitChild? row11391Orientation.signs box11391_1_gram0_left 0 0 5 11 (-109044873993384) false = box11391_1_gram1_left := by decide +kernel

private def box11391_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram0_left 0 0 5 11 (-109044873993384) true).map Grid.toRows)
private def box11391_1_gram1_right : Option (Grid 12) := box11391_1_gram1_rightRows.map Grid.ofRows
private theorem box11391_1_gram1_right_eq : splitChild? row11391Orientation.signs box11391_1_gram0_left 0 0 5 11 (-109044873993384) true = box11391_1_gram1_right := by decide +kernel

private def box11391_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram1_left.bind (run row11391Orientation.signs 1 0x65ba))).map Grid.toRows)
private def box11391_1_gram2_run0 : Option (Grid 12) := box11391_1_gram2_run0Rows.map Grid.ofRows
private theorem box11391_1_gram2_run0_eq : (box11391_1_gram1_left.bind (run row11391Orientation.signs 1 0x65ba)) = box11391_1_gram2_run0 := by decide +kernel

private theorem box11391_1_gram2_run : box11391_1_gram1_left.bind (run row11391Orientation.signs 1 0x65ba) = box11391_1_gram2_run0 :=
  box11391_1_gram2_run0_eq

private def box11391_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram2_run0 0 0 5 10 (62142239410324) false).map Grid.toRows)
private def box11391_1_gram2_left : Option (Grid 12) := box11391_1_gram2_leftRows.map Grid.ofRows
private theorem box11391_1_gram2_left_eq : splitChild? row11391Orientation.signs box11391_1_gram2_run0 0 0 5 10 (62142239410324) false = box11391_1_gram2_left := by decide +kernel

private def box11391_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram2_run0 0 0 5 10 (62142239410324) true).map Grid.toRows)
private def box11391_1_gram2_right : Option (Grid 12) := box11391_1_gram2_rightRows.map Grid.ofRows
private theorem box11391_1_gram2_right_eq : splitChild? row11391Orientation.signs box11391_1_gram2_run0 0 0 5 10 (62142239410324) true = box11391_1_gram2_right := by decide +kernel

private def box11391_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram2_left.bind (run row11391Orientation.signs 32 0x86a998a686a998a686a998a6612086a998a6213086a998a6327086a9708474b5b4a998a695a6b4a686a5b875a465875395ba65ba86a953b798a6b5a695a686a5a785))).map Grid.toRows)
private def box11391_1_gram3_run0 : Option (Grid 12) := box11391_1_gram3_run0Rows.map Grid.ofRows
private theorem box11391_1_gram3_run0_eq : (box11391_1_gram2_left.bind (run row11391Orientation.signs 32 0x86a998a686a998a686a998a6612086a998a6213086a998a6327086a9708474b5b4a998a695a6b4a686a5b875a465875395ba65ba86a953b798a6b5a695a686a5a785)) = box11391_1_gram3_run0 := by decide +kernel

private def box11391_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram3_run0.bind (run row11391Orientation.signs 1 0x86a9))).map Grid.toRows)
private def box11391_1_gram3_run32 : Option (Grid 12) := box11391_1_gram3_run32Rows.map Grid.ofRows
private theorem box11391_1_gram3_run32_eq : (box11391_1_gram3_run0.bind (run row11391Orientation.signs 1 0x86a9)) = box11391_1_gram3_run32 := by decide +kernel

private theorem box11391_1_gram3_run : box11391_1_gram2_left.bind (run row11391Orientation.signs 33 0x86a998a686a998a686a998a6612086a998a6213086a998a6327086a9708474b5b4a998a695a6b4a686a5b875a465875395ba65ba86a953b798a6b5a695a686a5a785) = box11391_1_gram3_run32 :=
  run_from_eq row11391Orientation.signs 32 1 0x86a998a686a998a686a998a6612086a998a6213086a998a6327086a9708474b5b4a998a695a6b4a686a5b875a465875395ba65ba86a953b798a6b5a695a686a5a785 box11391_1_gram3_run0_eq (box11391_1_gram3_run32_eq)

private def box11391_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram3_run32 0 0 5 11 (-140726398777813) false).map Grid.toRows)
private def box11391_1_gram3_left : Option (Grid 12) := box11391_1_gram3_leftRows.map Grid.ofRows
private theorem box11391_1_gram3_left_eq : splitChild? row11391Orientation.signs box11391_1_gram3_run32 0 0 5 11 (-140726398777813) false = box11391_1_gram3_left := by decide +kernel

private def box11391_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram3_run32 0 0 5 11 (-140726398777813) true).map Grid.toRows)
private def box11391_1_gram3_right : Option (Grid 12) := box11391_1_gram3_rightRows.map Grid.ofRows
private theorem box11391_1_gram3_right_eq : splitChild? row11391Orientation.signs box11391_1_gram3_run32 0 0 5 11 (-140726398777813) true = box11391_1_gram3_right := by decide +kernel

private def box11391_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram3_left.bind (run row11391Orientation.signs 22 0x61a5a1756175a7b476b4a794a1945194917295ba65ba76b9a4b9b4a9a4b897b574b5b875b46587b4b864b854))).map Grid.toRows)
private def box11391_1_gram4_run0 : Option (Grid 12) := box11391_1_gram4_run0Rows.map Grid.ofRows
private theorem box11391_1_gram4_run0_eq : (box11391_1_gram3_left.bind (run row11391Orientation.signs 22 0x61a5a1756175a7b476b4a794a1945194917295ba65ba76b9a4b9b4a9a4b897b574b5b875b46587b4b864b854)) = box11391_1_gram4_run0 := by decide +kernel

private theorem box11391_1_gram4_run : box11391_1_gram3_left.bind (run row11391Orientation.signs 22 0x61a5a1756175a7b476b4a794a1945194917295ba65ba76b9a4b9b4a9a4b897b574b5b875b46587b4b864b854) = box11391_1_gram4_run0 :=
  box11391_1_gram4_run0_eq

def box11391_1_gram4 : Tree 12 := .close 22 0x61a5a1756175a7b476b4a794a1945194917295ba65ba76b9a4b9b4a9a4b897b574b5b875b46587b4b864b854
private theorem box11391_1_gram4_checked : box11391_1_gram4.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box11391_1_gram4_run (by decide +kernel)

private def box11391_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram3_right.bind (run row11391Orientation.signs 18 0x86b986a998a6b87587b486b498ba86a9b4a9a4b898a6b87587b486b4b86474b5b8a5b875))).map Grid.toRows)
private def box11391_1_gram5_run0 : Option (Grid 12) := box11391_1_gram5_run0Rows.map Grid.ofRows
private theorem box11391_1_gram5_run0_eq : (box11391_1_gram3_right.bind (run row11391Orientation.signs 18 0x86b986a998a6b87587b486b498ba86a9b4a9a4b898a6b87587b486b4b86474b5b8a5b875)) = box11391_1_gram5_run0 := by decide +kernel

private theorem box11391_1_gram5_run : box11391_1_gram3_right.bind (run row11391Orientation.signs 18 0x86b986a998a6b87587b486b498ba86a9b4a9a4b898a6b87587b486b4b86474b5b8a5b875) = box11391_1_gram5_run0 :=
  box11391_1_gram5_run0_eq

def box11391_1_gram5 : Tree 12 := .close 18 0x86b986a998a6b87587b486b498ba86a9b4a9a4b898a6b87587b486b4b86474b5b8a5b875
private theorem box11391_1_gram5_checked : box11391_1_gram5.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box11391_1_gram5_run (by decide +kernel)

def box11391_1_gram3 : Tree 12 := .split 33 0x86a998a686a998a686a998a6612086a998a6213086a998a6327086a9708474b5b4a998a695a6b4a686a5b875a465875395ba65ba86a953b798a6b5a695a686a5a785 5 11 (-140726398777813) box11391_1_gram4 box11391_1_gram5
private theorem box11391_1_gram3_checked : box11391_1_gram3.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box11391_1_gram3_run box11391_1_gram3_left_eq box11391_1_gram3_right_eq box11391_1_gram4_checked box11391_1_gram5_checked

private def box11391_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram2_right.bind (run row11391Orientation.signs 1 0xb5a6))).map Grid.toRows)
private def box11391_1_gram6_run0 : Option (Grid 12) := box11391_1_gram6_run0Rows.map Grid.ofRows
private theorem box11391_1_gram6_run0_eq : (box11391_1_gram2_right.bind (run row11391Orientation.signs 1 0xb5a6)) = box11391_1_gram6_run0 := by decide +kernel

private theorem box11391_1_gram6_run : box11391_1_gram2_right.bind (run row11391Orientation.signs 1 0xb5a6) = box11391_1_gram6_run0 :=
  box11391_1_gram6_run0_eq

private def box11391_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram6_run0 0 0 5 11 (-154482782313892) false).map Grid.toRows)
private def box11391_1_gram6_left : Option (Grid 12) := box11391_1_gram6_leftRows.map Grid.ofRows
private theorem box11391_1_gram6_left_eq : splitChild? row11391Orientation.signs box11391_1_gram6_run0 0 0 5 11 (-154482782313892) false = box11391_1_gram6_left := by decide +kernel

private def box11391_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram6_run0 0 0 5 11 (-154482782313892) true).map Grid.toRows)
private def box11391_1_gram6_right : Option (Grid 12) := box11391_1_gram6_rightRows.map Grid.ofRows
private theorem box11391_1_gram6_right_eq : splitChild? row11391Orientation.signs box11391_1_gram6_run0 0 0 5 11 (-154482782313892) true = box11391_1_gram6_right := by decide +kernel

private def box11391_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram6_left.bind (run row11391Orientation.signs 14 0xb2a7a297a796a78576858764a7b976b986a597b265ba74b5b275b465))).map Grid.toRows)
private def box11391_1_gram7_run0 : Option (Grid 12) := box11391_1_gram7_run0Rows.map Grid.ofRows
private theorem box11391_1_gram7_run0_eq : (box11391_1_gram6_left.bind (run row11391Orientation.signs 14 0xb2a7a297a796a78576858764a7b976b986a597b265ba74b5b275b465)) = box11391_1_gram7_run0 := by decide +kernel

private theorem box11391_1_gram7_run : box11391_1_gram6_left.bind (run row11391Orientation.signs 14 0xb2a7a297a796a78576858764a7b976b986a597b265ba74b5b275b465) = box11391_1_gram7_run0 :=
  box11391_1_gram7_run0_eq

def box11391_1_gram7 : Tree 12 := .close 14 0xb2a7a297a796a78576858764a7b976b986a597b265ba74b5b275b465
private theorem box11391_1_gram7_checked : box11391_1_gram7.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box11391_1_gram7_run (by decide +kernel)

private def box11391_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram6_right.bind (run row11391Orientation.signs 6 0xa7b976b997b5875395ba53b7))).map Grid.toRows)
private def box11391_1_gram8_run0 : Option (Grid 12) := box11391_1_gram8_run0Rows.map Grid.ofRows
private theorem box11391_1_gram8_run0_eq : (box11391_1_gram6_right.bind (run row11391Orientation.signs 6 0xa7b976b997b5875395ba53b7)) = box11391_1_gram8_run0 := by decide +kernel

private theorem box11391_1_gram8_run : box11391_1_gram6_right.bind (run row11391Orientation.signs 6 0xa7b976b997b5875395ba53b7) = box11391_1_gram8_run0 :=
  box11391_1_gram8_run0_eq

private def box11391_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram8_run0 0 0 5 10 (85872992000666) false).map Grid.toRows)
private def box11391_1_gram8_left : Option (Grid 12) := box11391_1_gram8_leftRows.map Grid.ofRows
private theorem box11391_1_gram8_left_eq : splitChild? row11391Orientation.signs box11391_1_gram8_run0 0 0 5 10 (85872992000666) false = box11391_1_gram8_left := by decide +kernel

private def box11391_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram8_run0 0 0 5 10 (85872992000666) true).map Grid.toRows)
private def box11391_1_gram8_right : Option (Grid 12) := box11391_1_gram8_rightRows.map Grid.ofRows
private theorem box11391_1_gram8_right_eq : splitChild? row11391Orientation.signs box11391_1_gram8_run0 0 0 5 10 (85872992000666) true = box11391_1_gram8_right := by decide +kernel

private def box11391_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram8_left.bind (run row11391Orientation.signs 6 0x97b697a697ba76baa7b5a785))).map Grid.toRows)
private def box11391_1_gram9_run0 : Option (Grid 12) := box11391_1_gram9_run0Rows.map Grid.ofRows
private theorem box11391_1_gram9_run0_eq : (box11391_1_gram8_left.bind (run row11391Orientation.signs 6 0x97b697a697ba76baa7b5a785)) = box11391_1_gram9_run0 := by decide +kernel

private theorem box11391_1_gram9_run : box11391_1_gram8_left.bind (run row11391Orientation.signs 6 0x97b697a697ba76baa7b5a785) = box11391_1_gram9_run0 :=
  box11391_1_gram9_run0_eq

def box11391_1_gram9 : Tree 12 := .close 6 0x97b697a697ba76baa7b5a785
private theorem box11391_1_gram9_checked : box11391_1_gram9.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box11391_1_gram9_run (by decide +kernel)

private def box11391_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram8_right.bind (run row11391Orientation.signs 7 0x76b976a997b697ba76baa7b5a785))).map Grid.toRows)
private def box11391_1_gram10_run0 : Option (Grid 12) := box11391_1_gram10_run0Rows.map Grid.ofRows
private theorem box11391_1_gram10_run0_eq : (box11391_1_gram8_right.bind (run row11391Orientation.signs 7 0x76b976a997b697ba76baa7b5a785)) = box11391_1_gram10_run0 := by decide +kernel

private theorem box11391_1_gram10_run : box11391_1_gram8_right.bind (run row11391Orientation.signs 7 0x76b976a997b697ba76baa7b5a785) = box11391_1_gram10_run0 :=
  box11391_1_gram10_run0_eq

def box11391_1_gram10 : Tree 12 := .close 7 0x76b976a997b697ba76baa7b5a785
private theorem box11391_1_gram10_checked : box11391_1_gram10.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box11391_1_gram10_run (by decide +kernel)

def box11391_1_gram8 : Tree 12 := .split 6 0xa7b976b997b5875395ba53b7 5 10 (85872992000666) box11391_1_gram9 box11391_1_gram10
private theorem box11391_1_gram8_checked : box11391_1_gram8.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box11391_1_gram8_run box11391_1_gram8_left_eq box11391_1_gram8_right_eq box11391_1_gram9_checked box11391_1_gram10_checked

def box11391_1_gram6 : Tree 12 := .split 1 0xb5a6 5 11 (-154482782313892) box11391_1_gram7 box11391_1_gram8
private theorem box11391_1_gram6_checked : box11391_1_gram6.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box11391_1_gram6_run box11391_1_gram6_left_eq box11391_1_gram6_right_eq box11391_1_gram7_checked box11391_1_gram8_checked

def box11391_1_gram2 : Tree 12 := .split 1 0x65ba 5 10 (62142239410324) box11391_1_gram3 box11391_1_gram6
private theorem box11391_1_gram2_checked : box11391_1_gram2.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box11391_1_gram2_run box11391_1_gram2_left_eq box11391_1_gram2_right_eq box11391_1_gram3_checked box11391_1_gram6_checked

private theorem box11391_1_gram11_run : box11391_1_gram1_right.bind (run row11391Orientation.signs 0 0x0) = box11391_1_gram1_right :=
  run_from_zero row11391Orientation.signs 0 box11391_1_gram1_right

private def box11391_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram1_right 0 0 5 10 (62142239410324) false).map Grid.toRows)
private def box11391_1_gram11_left : Option (Grid 12) := box11391_1_gram11_leftRows.map Grid.ofRows
private theorem box11391_1_gram11_left_eq : splitChild? row11391Orientation.signs box11391_1_gram1_right 0 0 5 10 (62142239410324) false = box11391_1_gram11_left := by decide +kernel

private def box11391_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram1_right 0 0 5 10 (62142239410324) true).map Grid.toRows)
private def box11391_1_gram11_right : Option (Grid 12) := box11391_1_gram11_rightRows.map Grid.ofRows
private theorem box11391_1_gram11_right_eq : splitChild? row11391Orientation.signs box11391_1_gram1_right 0 0 5 10 (62142239410324) true = box11391_1_gram11_right := by decide +kernel

private def box11391_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram11_left.bind (run row11391Orientation.signs 9 0x86a998a686a998a686a998a686a595ba65ba))).map Grid.toRows)
private def box11391_1_gram12_run0 : Option (Grid 12) := box11391_1_gram12_run0Rows.map Grid.ofRows
private theorem box11391_1_gram12_run0_eq : (box11391_1_gram11_left.bind (run row11391Orientation.signs 9 0x86a998a686a998a686a998a686a595ba65ba)) = box11391_1_gram12_run0 := by decide +kernel

private theorem box11391_1_gram12_run : box11391_1_gram11_left.bind (run row11391Orientation.signs 9 0x86a998a686a998a686a998a686a595ba65ba) = box11391_1_gram12_run0 :=
  box11391_1_gram12_run0_eq

private def box11391_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram12_run0 0 0 5 11 (-61862804111512) false).map Grid.toRows)
private def box11391_1_gram12_left : Option (Grid 12) := box11391_1_gram12_leftRows.map Grid.ofRows
private theorem box11391_1_gram12_left_eq : splitChild? row11391Orientation.signs box11391_1_gram12_run0 0 0 5 11 (-61862804111512) false = box11391_1_gram12_left := by decide +kernel

private def box11391_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram12_run0 0 0 5 11 (-61862804111512) true).map Grid.toRows)
private def box11391_1_gram12_right : Option (Grid 12) := box11391_1_gram12_rightRows.map Grid.ofRows
private theorem box11391_1_gram12_right_eq : splitChild? row11391Orientation.signs box11391_1_gram12_run0 0 0 5 11 (-61862804111512) true = box11391_1_gram12_right := by decide +kernel

private def box11391_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram12_left.bind (run row11391Orientation.signs 32 0x86ba86a998a6b87587b486b474b5b87587b4b864b8a986a9b4a964a9a49898a6a4b574b586a9b4a998a6a4b5b875873286a9b4a998a6a4b582a586a9b4a9a49898a6a46586a998a6a4b586a5b49595ba65ba86a998a6))).map Grid.toRows)
private def box11391_1_gram13_run0 : Option (Grid 12) := box11391_1_gram13_run0Rows.map Grid.ofRows
private theorem box11391_1_gram13_run0_eq : (box11391_1_gram12_left.bind (run row11391Orientation.signs 32 0x86ba86a998a6b87587b486b474b5b87587b4b864b8a986a9b4a964a9a49898a6a4b574b586a9b4a998a6a4b5b875873286a9b4a998a6a4b582a586a9b4a9a49898a6a46586a998a6a4b586a5b49595ba65ba86a998a6)) = box11391_1_gram13_run0 := by decide +kernel

private def box11391_1_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram13_run0.bind (run row11391Orientation.signs 11 0x86ba86a998a6b87587b486b474b5b87587b4b864b8a9))).map Grid.toRows)
private def box11391_1_gram13_run32 : Option (Grid 12) := box11391_1_gram13_run32Rows.map Grid.ofRows
private theorem box11391_1_gram13_run32_eq : (box11391_1_gram13_run0.bind (run row11391Orientation.signs 11 0x86ba86a998a6b87587b486b474b5b87587b4b864b8a9)) = box11391_1_gram13_run32 := by decide +kernel

private theorem box11391_1_gram13_run : box11391_1_gram12_left.bind (run row11391Orientation.signs 43 0x86ba86a998a6b87587b486b474b5b87587b4b864b8a986a9b4a964a9a49898a6a4b574b586a9b4a998a6a4b5b875873286a9b4a998a6a4b582a586a9b4a9a49898a6a46586a998a6a4b586a5b49595ba65ba86a998a6) = box11391_1_gram13_run32 :=
  run_from_eq row11391Orientation.signs 32 11 0x86ba86a998a6b87587b486b474b5b87587b4b864b8a986a9b4a964a9a49898a6a4b574b586a9b4a998a6a4b5b875873286a9b4a998a6a4b582a586a9b4a9a49898a6a46586a998a6a4b586a5b49595ba65ba86a998a6 box11391_1_gram13_run0_eq (box11391_1_gram13_run32_eq)

def box11391_1_gram13 : Tree 12 := .close 43 0x86ba86a998a6b87587b486b474b5b87587b4b864b8a986a9b4a964a9a49898a6a4b574b586a9b4a998a6a4b5b875873286a9b4a998a6a4b582a586a9b4a9a49898a6a46586a998a6a4b586a5b49595ba65ba86a998a6
private theorem box11391_1_gram13_checked : box11391_1_gram13.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box11391_1_gram13_run (by decide +kernel)

private def box11391_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram12_right.bind (run row11391Orientation.signs 14 0xb2a6a2b5b2a5a2b6b276b2a576b997b6a2b6b2a5a26565ba76b997b5))).map Grid.toRows)
private def box11391_1_gram14_run0 : Option (Grid 12) := box11391_1_gram14_run0Rows.map Grid.ofRows
private theorem box11391_1_gram14_run0_eq : (box11391_1_gram12_right.bind (run row11391Orientation.signs 14 0xb2a6a2b5b2a5a2b6b276b2a576b997b6a2b6b2a5a26565ba76b997b5)) = box11391_1_gram14_run0 := by decide +kernel

private theorem box11391_1_gram14_run : box11391_1_gram12_right.bind (run row11391Orientation.signs 14 0xb2a6a2b5b2a5a2b6b276b2a576b997b6a2b6b2a5a26565ba76b997b5) = box11391_1_gram14_run0 :=
  box11391_1_gram14_run0_eq

def box11391_1_gram14 : Tree 12 := .close 14 0xb2a6a2b5b2a5a2b6b276b2a576b997b6a2b6b2a5a26565ba76b997b5
private theorem box11391_1_gram14_checked : box11391_1_gram14.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box11391_1_gram14_run (by decide +kernel)

def box11391_1_gram12 : Tree 12 := .split 9 0x86a998a686a998a686a998a686a595ba65ba 5 11 (-61862804111512) box11391_1_gram13 box11391_1_gram14
private theorem box11391_1_gram12_checked : box11391_1_gram12.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box11391_1_gram12_run box11391_1_gram12_left_eq box11391_1_gram12_right_eq box11391_1_gram13_checked box11391_1_gram14_checked

private def box11391_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram11_right.bind (run row11391Orientation.signs 1 0xa785))).map Grid.toRows)
private def box11391_1_gram15_run0 : Option (Grid 12) := box11391_1_gram15_run0Rows.map Grid.ofRows
private theorem box11391_1_gram15_run0_eq : (box11391_1_gram11_right.bind (run row11391Orientation.signs 1 0xa785)) = box11391_1_gram15_run0 := by decide +kernel

private theorem box11391_1_gram15_run : box11391_1_gram11_right.bind (run row11391Orientation.signs 1 0xa785) = box11391_1_gram15_run0 :=
  box11391_1_gram15_run0_eq

private def box11391_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram15_run0 0 0 5 11 (-61862804111512) false).map Grid.toRows)
private def box11391_1_gram15_left : Option (Grid 12) := box11391_1_gram15_leftRows.map Grid.ofRows
private theorem box11391_1_gram15_left_eq : splitChild? row11391Orientation.signs box11391_1_gram15_run0 0 0 5 11 (-61862804111512) false = box11391_1_gram15_left := by decide +kernel

private def box11391_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram15_run0 0 0 5 11 (-61862804111512) true).map Grid.toRows)
private def box11391_1_gram15_right : Option (Grid 12) := box11391_1_gram15_rightRows.map Grid.ofRows
private theorem box11391_1_gram15_right_eq : splitChild? row11391Orientation.signs box11391_1_gram15_run0 0 0 5 11 (-61862804111512) true = box11391_1_gram15_right := by decide +kernel

private theorem box11391_1_gram16_run : box11391_1_gram15_left.bind (run row11391Orientation.signs 0 0x0) = box11391_1_gram15_left :=
  run_from_zero row11391Orientation.signs 0 box11391_1_gram15_left

private def box11391_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram15_left 0 0 5 10 (85872992000666) false).map Grid.toRows)
private def box11391_1_gram16_left : Option (Grid 12) := box11391_1_gram16_leftRows.map Grid.ofRows
private theorem box11391_1_gram16_left_eq : splitChild? row11391Orientation.signs box11391_1_gram15_left 0 0 5 10 (85872992000666) false = box11391_1_gram16_left := by decide +kernel

private def box11391_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram15_left 0 0 5 10 (85872992000666) true).map Grid.toRows)
private def box11391_1_gram16_right : Option (Grid 12) := box11391_1_gram16_rightRows.map Grid.ofRows
private theorem box11391_1_gram16_right_eq : splitChild? row11391Orientation.signs box11391_1_gram15_left 0 0 5 10 (85872992000666) true = box11391_1_gram16_right := by decide +kernel

private def box11391_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram16_left.bind (run row11391Orientation.signs 10 0xb5a8b896b8758792b8a998a697b586a595ba65ba))).map Grid.toRows)
private def box11391_1_gram17_run0 : Option (Grid 12) := box11391_1_gram17_run0Rows.map Grid.ofRows
private theorem box11391_1_gram17_run0_eq : (box11391_1_gram16_left.bind (run row11391Orientation.signs 10 0xb5a8b896b8758792b8a998a697b586a595ba65ba)) = box11391_1_gram17_run0 := by decide +kernel

private theorem box11391_1_gram17_run : box11391_1_gram16_left.bind (run row11391Orientation.signs 10 0xb5a8b896b8758792b8a998a697b586a595ba65ba) = box11391_1_gram17_run0 :=
  box11391_1_gram17_run0_eq

def box11391_1_gram17 : Tree 12 := .close 10 0xb5a8b896b8758792b8a998a697b586a595ba65ba
private theorem box11391_1_gram17_checked : box11391_1_gram17.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box11391_1_gram17_run (by decide +kernel)

private def box11391_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram16_right.bind (run row11391Orientation.signs 13 0x98b6b896b8a5b8758792b8a698a697b586a582a5a26595ba65ba))).map Grid.toRows)
private def box11391_1_gram18_run0 : Option (Grid 12) := box11391_1_gram18_run0Rows.map Grid.ofRows
private theorem box11391_1_gram18_run0_eq : (box11391_1_gram16_right.bind (run row11391Orientation.signs 13 0x98b6b896b8a5b8758792b8a698a697b586a582a5a26595ba65ba)) = box11391_1_gram18_run0 := by decide +kernel

private theorem box11391_1_gram18_run : box11391_1_gram16_right.bind (run row11391Orientation.signs 13 0x98b6b896b8a5b8758792b8a698a697b586a582a5a26595ba65ba) = box11391_1_gram18_run0 :=
  box11391_1_gram18_run0_eq

def box11391_1_gram18 : Tree 12 := .close 13 0x98b6b896b8a5b8758792b8a698a697b586a582a5a26595ba65ba
private theorem box11391_1_gram18_checked : box11391_1_gram18.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box11391_1_gram18_run (by decide +kernel)

def box11391_1_gram16 : Tree 12 := .split 0 0x0 5 10 (85872992000666) box11391_1_gram17 box11391_1_gram18
private theorem box11391_1_gram16_checked : box11391_1_gram16.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram15_left = true :=
  Tree.checkToFrom_split_eq box11391_1_gram16_run box11391_1_gram16_left_eq box11391_1_gram16_right_eq box11391_1_gram17_checked box11391_1_gram18_checked

private def box11391_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram15_right.bind (run row11391Orientation.signs 32 0x873287212130321082ba72ba21a7a2b6b2a582a572a5a785b875a7b287a2b5a2a792a17297b6a2b692b6b276a7b5b2a582a576b997b6a2b6b276b2a576b9a2b697b5b2a5a26595ba65ba))).map Grid.toRows)
private def box11391_1_gram19_run0 : Option (Grid 12) := box11391_1_gram19_run0Rows.map Grid.ofRows
private theorem box11391_1_gram19_run0_eq : (box11391_1_gram15_right.bind (run row11391Orientation.signs 32 0x873287212130321082ba72ba21a7a2b6b2a582a572a5a785b875a7b287a2b5a2a792a17297b6a2b692b6b276a7b5b2a582a576b997b6a2b6b276b2a576b9a2b697b5b2a5a26595ba65ba)) = box11391_1_gram19_run0 := by decide +kernel

private def box11391_1_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram19_run0.bind (run row11391Orientation.signs 5 0x873287212130321082ba))).map Grid.toRows)
private def box11391_1_gram19_run32 : Option (Grid 12) := box11391_1_gram19_run32Rows.map Grid.ofRows
private theorem box11391_1_gram19_run32_eq : (box11391_1_gram19_run0.bind (run row11391Orientation.signs 5 0x873287212130321082ba)) = box11391_1_gram19_run32 := by decide +kernel

private theorem box11391_1_gram19_run : box11391_1_gram15_right.bind (run row11391Orientation.signs 37 0x873287212130321082ba72ba21a7a2b6b2a582a572a5a785b875a7b287a2b5a2a792a17297b6a2b692b6b276a7b5b2a582a576b997b6a2b6b276b2a576b9a2b697b5b2a5a26595ba65ba) = box11391_1_gram19_run32 :=
  run_from_eq row11391Orientation.signs 32 5 0x873287212130321082ba72ba21a7a2b6b2a582a572a5a785b875a7b287a2b5a2a792a17297b6a2b692b6b276a7b5b2a582a576b997b6a2b6b276b2a576b9a2b697b5b2a5a26595ba65ba box11391_1_gram19_run0_eq (box11391_1_gram19_run32_eq)

def box11391_1_gram19 : Tree 12 := .close 37 0x873287212130321082ba72ba21a7a2b6b2a582a572a5a785b875a7b287a2b5a2a792a17297b6a2b692b6b276a7b5b2a582a576b997b6a2b6b276b2a576b9a2b697b5b2a5a26595ba65ba
private theorem box11391_1_gram19_checked : box11391_1_gram19.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box11391_1_gram19_run (by decide +kernel)

def box11391_1_gram15 : Tree 12 := .split 1 0xa785 5 11 (-61862804111512) box11391_1_gram16 box11391_1_gram19
private theorem box11391_1_gram15_checked : box11391_1_gram15.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box11391_1_gram15_run box11391_1_gram15_left_eq box11391_1_gram15_right_eq box11391_1_gram16_checked box11391_1_gram19_checked

def box11391_1_gram11 : Tree 12 := .split 0 0x0 5 10 (62142239410324) box11391_1_gram12 box11391_1_gram15
private theorem box11391_1_gram11_checked : box11391_1_gram11.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box11391_1_gram11_run box11391_1_gram11_left_eq box11391_1_gram11_right_eq box11391_1_gram12_checked box11391_1_gram15_checked

def box11391_1_gram1 : Tree 12 := .split 0 0x0 5 11 (-109044873993384) box11391_1_gram2 box11391_1_gram11
private theorem box11391_1_gram1_checked : box11391_1_gram1.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box11391_1_gram1_run box11391_1_gram1_left_eq box11391_1_gram1_right_eq box11391_1_gram2_checked box11391_1_gram11_checked

private def box11391_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram0_right.bind (run row11391Orientation.signs 3 0x8271875353a8))).map Grid.toRows)
private def box11391_1_gram20_run0 : Option (Grid 12) := box11391_1_gram20_run0Rows.map Grid.ofRows
private theorem box11391_1_gram20_run0_eq : (box11391_1_gram0_right.bind (run row11391Orientation.signs 3 0x8271875353a8)) = box11391_1_gram20_run0 := by decide +kernel

private theorem box11391_1_gram20_run : box11391_1_gram0_right.bind (run row11391Orientation.signs 3 0x8271875353a8) = box11391_1_gram20_run0 :=
  box11391_1_gram20_run0_eq

private def box11391_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram20_run0 0 0 5 11 (-109603744591010) false).map Grid.toRows)
private def box11391_1_gram20_left : Option (Grid 12) := box11391_1_gram20_leftRows.map Grid.ofRows
private theorem box11391_1_gram20_left_eq : splitChild? row11391Orientation.signs box11391_1_gram20_run0 0 0 5 11 (-109603744591010) false = box11391_1_gram20_left := by decide +kernel

private def box11391_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram20_run0 0 0 5 11 (-109603744591010) true).map Grid.toRows)
private def box11391_1_gram20_right : Option (Grid 12) := box11391_1_gram20_rightRows.map Grid.ofRows
private theorem box11391_1_gram20_right_eq : splitChild? row11391Orientation.signs box11391_1_gram20_run0 0 0 5 11 (-109603744591010) true = box11391_1_gram20_right := by decide +kernel

private theorem box11391_1_gram21_run : box11391_1_gram20_left.bind (run row11391Orientation.signs 0 0x0) = box11391_1_gram20_left :=
  run_from_zero row11391Orientation.signs 0 box11391_1_gram20_left

private def box11391_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram20_left 0 0 5 10 (157065249771694) false).map Grid.toRows)
private def box11391_1_gram21_left : Option (Grid 12) := box11391_1_gram21_leftRows.map Grid.ofRows
private theorem box11391_1_gram21_left_eq : splitChild? row11391Orientation.signs box11391_1_gram20_left 0 0 5 10 (157065249771694) false = box11391_1_gram21_left := by decide +kernel

private def box11391_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram20_left 0 0 5 10 (157065249771694) true).map Grid.toRows)
private def box11391_1_gram21_right : Option (Grid 12) := box11391_1_gram21_rightRows.map Grid.ofRows
private theorem box11391_1_gram21_right_eq : splitChild? row11391Orientation.signs box11391_1_gram20_left 0 0 5 10 (157065249771694) true = box11391_1_gram21_right := by decide +kernel

private def box11391_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram21_left.bind (run row11391Orientation.signs 5 0xa785875365ba53a882a5))).map Grid.toRows)
private def box11391_1_gram22_run0 : Option (Grid 12) := box11391_1_gram22_run0Rows.map Grid.ofRows
private theorem box11391_1_gram22_run0_eq : (box11391_1_gram21_left.bind (run row11391Orientation.signs 5 0xa785875365ba53a882a5)) = box11391_1_gram22_run0 := by decide +kernel

private theorem box11391_1_gram22_run : box11391_1_gram21_left.bind (run row11391Orientation.signs 5 0xa785875365ba53a882a5) = box11391_1_gram22_run0 :=
  box11391_1_gram22_run0_eq

private def box11391_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram22_run0 0 0 5 11 (-157065249771695) false).map Grid.toRows)
private def box11391_1_gram22_left : Option (Grid 12) := box11391_1_gram22_leftRows.map Grid.ofRows
private theorem box11391_1_gram22_left_eq : splitChild? row11391Orientation.signs box11391_1_gram22_run0 0 0 5 11 (-157065249771695) false = box11391_1_gram22_left := by decide +kernel

private def box11391_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram22_run0 0 0 5 11 (-157065249771695) true).map Grid.toRows)
private def box11391_1_gram22_right : Option (Grid 12) := box11391_1_gram22_rightRows.map Grid.ofRows
private theorem box11391_1_gram22_right_eq : splitChild? row11391Orientation.signs box11391_1_gram22_run0 0 0 5 11 (-157065249771695) true = box11391_1_gram22_right := by decide +kernel

private def box11391_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram22_left.bind (run row11391Orientation.signs 25 0x72412130321074baa7b9b4a9a4b8b4a82197b4a6a785b875a475875397b2b8a2b85242b953b7a2b674b582b5b875b275b465))).map Grid.toRows)
private def box11391_1_gram23_run0 : Option (Grid 12) := box11391_1_gram23_run0Rows.map Grid.ofRows
private theorem box11391_1_gram23_run0_eq : (box11391_1_gram22_left.bind (run row11391Orientation.signs 25 0x72412130321074baa7b9b4a9a4b8b4a82197b4a6a785b875a475875397b2b8a2b85242b953b7a2b674b582b5b875b275b465)) = box11391_1_gram23_run0 := by decide +kernel

private theorem box11391_1_gram23_run : box11391_1_gram22_left.bind (run row11391Orientation.signs 25 0x72412130321074baa7b9b4a9a4b8b4a82197b4a6a785b875a475875397b2b8a2b85242b953b7a2b674b582b5b875b275b465) = box11391_1_gram23_run0 :=
  box11391_1_gram23_run0_eq

def box11391_1_gram23 : Tree 12 := .close 25 0x72412130321074baa7b9b4a9a4b8b4a82197b4a6a785b875a475875397b2b8a2b85242b953b7a2b674b582b5b875b275b465
private theorem box11391_1_gram23_checked : box11391_1_gram23.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram22_left = true :=
  Tree.checkToFrom_close_eq box11391_1_gram23_run (by decide +kernel)

private def box11391_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram22_right.bind (run row11391Orientation.signs 1 0x74b5))).map Grid.toRows)
private def box11391_1_gram24_run0 : Option (Grid 12) := box11391_1_gram24_run0Rows.map Grid.ofRows
private theorem box11391_1_gram24_run0_eq : (box11391_1_gram22_right.bind (run row11391Orientation.signs 1 0x74b5)) = box11391_1_gram24_run0 := by decide +kernel

private theorem box11391_1_gram24_run : box11391_1_gram22_right.bind (run row11391Orientation.signs 1 0x74b5) = box11391_1_gram24_run0 :=
  box11391_1_gram24_run0_eq

private def box11391_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram24_run0 0 0 5 10 (133334497181351) false).map Grid.toRows)
private def box11391_1_gram24_left : Option (Grid 12) := box11391_1_gram24_leftRows.map Grid.ofRows
private theorem box11391_1_gram24_left_eq : splitChild? row11391Orientation.signs box11391_1_gram24_run0 0 0 5 10 (133334497181351) false = box11391_1_gram24_left := by decide +kernel

private def box11391_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram24_run0 0 0 5 10 (133334497181351) true).map Grid.toRows)
private def box11391_1_gram24_right : Option (Grid 12) := box11391_1_gram24_rightRows.map Grid.ofRows
private theorem box11391_1_gram24_right_eq : splitChild? row11391Orientation.signs box11391_1_gram24_run0 0 0 5 10 (133334497181351) true = box11391_1_gram24_right := by decide +kernel

private def box11391_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram24_left.bind (run row11391Orientation.signs 13 0xba9898b6b896b8a5b8758792b8a698a697b586a595ba65ba82a5))).map Grid.toRows)
private def box11391_1_gram25_run0 : Option (Grid 12) := box11391_1_gram25_run0Rows.map Grid.ofRows
private theorem box11391_1_gram25_run0_eq : (box11391_1_gram24_left.bind (run row11391Orientation.signs 13 0xba9898b6b896b8a5b8758792b8a698a697b586a595ba65ba82a5)) = box11391_1_gram25_run0 := by decide +kernel

private theorem box11391_1_gram25_run : box11391_1_gram24_left.bind (run row11391Orientation.signs 13 0xba9898b6b896b8a5b8758792b8a698a697b586a595ba65ba82a5) = box11391_1_gram25_run0 :=
  box11391_1_gram25_run0_eq

def box11391_1_gram25 : Tree 12 := .close 13 0xba9898b6b896b8a5b8758792b8a698a697b586a595ba65ba82a5
private theorem box11391_1_gram25_checked : box11391_1_gram25.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram24_left = true :=
  Tree.checkToFrom_close_eq box11391_1_gram25_run (by decide +kernel)

private def box11391_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram24_right.bind (run row11391Orientation.signs 11 0xa4b7b4a7b486a7b586a574a5a785b875875353a8a485))).map Grid.toRows)
private def box11391_1_gram26_run0 : Option (Grid 12) := box11391_1_gram26_run0Rows.map Grid.ofRows
private theorem box11391_1_gram26_run0_eq : (box11391_1_gram24_right.bind (run row11391Orientation.signs 11 0xa4b7b4a7b486a7b586a574a5a785b875875353a8a485)) = box11391_1_gram26_run0 := by decide +kernel

private theorem box11391_1_gram26_run : box11391_1_gram24_right.bind (run row11391Orientation.signs 11 0xa4b7b4a7b486a7b586a574a5a785b875875353a8a485) = box11391_1_gram26_run0 :=
  box11391_1_gram26_run0_eq

def box11391_1_gram26 : Tree 12 := .close 11 0xa4b7b4a7b486a7b586a574a5a785b875875353a8a485
private theorem box11391_1_gram26_checked : box11391_1_gram26.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram24_right = true :=
  Tree.checkToFrom_close_eq box11391_1_gram26_run (by decide +kernel)

def box11391_1_gram24 : Tree 12 := .split 1 0x74b5 5 10 (133334497181351) box11391_1_gram25 box11391_1_gram26
private theorem box11391_1_gram24_checked : box11391_1_gram24.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram22_right = true :=
  Tree.checkToFrom_split_eq box11391_1_gram24_run box11391_1_gram24_left_eq box11391_1_gram24_right_eq box11391_1_gram25_checked box11391_1_gram26_checked

def box11391_1_gram22 : Tree 12 := .split 5 0xa785875365ba53a882a5 5 11 (-157065249771695) box11391_1_gram23 box11391_1_gram24
private theorem box11391_1_gram22_checked : box11391_1_gram22.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram21_left = true :=
  Tree.checkToFrom_split_eq box11391_1_gram22_run box11391_1_gram22_left_eq box11391_1_gram22_right_eq box11391_1_gram23_checked box11391_1_gram24_checked

private def box11391_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram21_right.bind (run row11391Orientation.signs 32 0x704343727042703242717241324021402130431074ba42b9b4a9a4b8b4a8b2a742a64086a785a285b875a7b4b8a486a4a754875382713241403121304310a4b964b9b4a853a8b896408674a5a785b87598a486a4a38487538143b852324140314320b4a953a8b2a642a682a5a485a285))).map Grid.toRows)
private def box11391_1_gram27_run0 : Option (Grid 12) := box11391_1_gram27_run0Rows.map Grid.ofRows
private theorem box11391_1_gram27_run0_eq : (box11391_1_gram21_right.bind (run row11391Orientation.signs 32 0x704343727042703242717241324021402130431074ba42b9b4a9a4b8b4a8b2a742a64086a785a285b875a7b4b8a486a4a754875382713241403121304310a4b964b9b4a853a8b896408674a5a785b87598a486a4a38487538143b852324140314320b4a953a8b2a642a682a5a485a285)) = box11391_1_gram27_run0 := by decide +kernel

private def box11391_1_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram27_run0.bind (run row11391Orientation.signs 24 0x704343727042703242717241324021402130431074ba42b9b4a9a4b8b4a8b2a742a64086a785a285b875a7b4b8a486a4))).map Grid.toRows)
private def box11391_1_gram27_run32 : Option (Grid 12) := box11391_1_gram27_run32Rows.map Grid.ofRows
private theorem box11391_1_gram27_run32_eq : (box11391_1_gram27_run0.bind (run row11391Orientation.signs 24 0x704343727042703242717241324021402130431074ba42b9b4a9a4b8b4a8b2a742a64086a785a285b875a7b4b8a486a4)) = box11391_1_gram27_run32 := by decide +kernel

private theorem box11391_1_gram27_run : box11391_1_gram21_right.bind (run row11391Orientation.signs 56 0x704343727042703242717241324021402130431074ba42b9b4a9a4b8b4a8b2a742a64086a785a285b875a7b4b8a486a4a754875382713241403121304310a4b964b9b4a853a8b896408674a5a785b87598a486a4a38487538143b852324140314320b4a953a8b2a642a682a5a485a285) = box11391_1_gram27_run32 :=
  run_from_eq row11391Orientation.signs 32 24 0x704343727042703242717241324021402130431074ba42b9b4a9a4b8b4a8b2a742a64086a785a285b875a7b4b8a486a4a754875382713241403121304310a4b964b9b4a853a8b896408674a5a785b87598a486a4a38487538143b852324140314320b4a953a8b2a642a682a5a485a285 box11391_1_gram27_run0_eq (box11391_1_gram27_run32_eq)

def box11391_1_gram27 : Tree 12 := .close 56 0x704343727042703242717241324021402130431074ba42b9b4a9a4b8b4a8b2a742a64086a785a285b875a7b4b8a486a4a754875382713241403121304310a4b964b9b4a853a8b896408674a5a785b87598a486a4a38487538143b852324140314320b4a953a8b2a642a682a5a485a285
private theorem box11391_1_gram27_checked : box11391_1_gram27.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box11391_1_gram27_run (by decide +kernel)

def box11391_1_gram21 : Tree 12 := .split 0 0x0 5 10 (157065249771694) box11391_1_gram22 box11391_1_gram27
private theorem box11391_1_gram21_checked : box11391_1_gram21.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram20_left = true :=
  Tree.checkToFrom_split_eq box11391_1_gram21_run box11391_1_gram21_left_eq box11391_1_gram21_right_eq box11391_1_gram22_checked box11391_1_gram27_checked

private def box11391_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram20_right.bind (run row11391Orientation.signs 1 0x95ba))).map Grid.toRows)
private def box11391_1_gram28_run0 : Option (Grid 12) := box11391_1_gram28_run0Rows.map Grid.ofRows
private theorem box11391_1_gram28_run0_eq : (box11391_1_gram20_right.bind (run row11391Orientation.signs 1 0x95ba)) = box11391_1_gram28_run0 := by decide +kernel

private theorem box11391_1_gram28_run : box11391_1_gram20_right.bind (run row11391Orientation.signs 1 0x95ba) = box11391_1_gram28_run0 :=
  box11391_1_gram28_run0_eq

private def box11391_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram28_run0 0 0 5 11 (-62142239410325) false).map Grid.toRows)
private def box11391_1_gram28_left : Option (Grid 12) := box11391_1_gram28_leftRows.map Grid.ofRows
private theorem box11391_1_gram28_left_eq : splitChild? row11391Orientation.signs box11391_1_gram28_run0 0 0 5 11 (-62142239410325) false = box11391_1_gram28_left := by decide +kernel

private def box11391_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram28_run0 0 0 5 11 (-62142239410325) true).map Grid.toRows)
private def box11391_1_gram28_right : Option (Grid 12) := box11391_1_gram28_rightRows.map Grid.ofRows
private theorem box11391_1_gram28_right_eq : splitChild? row11391Orientation.signs box11391_1_gram28_run0 0 0 5 11 (-62142239410325) true = box11391_1_gram28_right := by decide +kernel

private theorem box11391_1_gram29_run : box11391_1_gram28_left.bind (run row11391Orientation.signs 0 0x0) = box11391_1_gram28_left :=
  run_from_zero row11391Orientation.signs 0 box11391_1_gram28_left

private def box11391_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram28_left 0 0 5 10 (154762217612705) false).map Grid.toRows)
private def box11391_1_gram29_left : Option (Grid 12) := box11391_1_gram29_leftRows.map Grid.ofRows
private theorem box11391_1_gram29_left_eq : splitChild? row11391Orientation.signs box11391_1_gram28_left 0 0 5 10 (154762217612705) false = box11391_1_gram29_left := by decide +kernel

private def box11391_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram28_left 0 0 5 10 (154762217612705) true).map Grid.toRows)
private def box11391_1_gram29_right : Option (Grid 12) := box11391_1_gram29_rightRows.map Grid.ofRows
private theorem box11391_1_gram29_right_eq : splitChild? row11391Orientation.signs box11391_1_gram28_left 0 0 5 10 (154762217612705) true = box11391_1_gram29_right := by decide +kernel

private def box11391_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram29_left.bind (run row11391Orientation.signs 2 0x86a565ba))).map Grid.toRows)
private def box11391_1_gram30_run0 : Option (Grid 12) := box11391_1_gram30_run0Rows.map Grid.ofRows
private theorem box11391_1_gram30_run0_eq : (box11391_1_gram29_left.bind (run row11391Orientation.signs 2 0x86a565ba)) = box11391_1_gram30_run0 := by decide +kernel

private theorem box11391_1_gram30_run : box11391_1_gram29_left.bind (run row11391Orientation.signs 2 0x86a565ba) = box11391_1_gram30_run0 :=
  box11391_1_gram30_run0_eq

private def box11391_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram30_run0 0 0 5 11 (-85872992000668) false).map Grid.toRows)
private def box11391_1_gram30_left : Option (Grid 12) := box11391_1_gram30_leftRows.map Grid.ofRows
private theorem box11391_1_gram30_left_eq : splitChild? row11391Orientation.signs box11391_1_gram30_run0 0 0 5 11 (-85872992000668) false = box11391_1_gram30_left := by decide +kernel

private def box11391_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_1_gram30_run0 0 0 5 11 (-85872992000668) true).map Grid.toRows)
private def box11391_1_gram30_right : Option (Grid 12) := box11391_1_gram30_rightRows.map Grid.ofRows
private theorem box11391_1_gram30_right_eq : splitChild? row11391Orientation.signs box11391_1_gram30_run0 0 0 5 11 (-85872992000668) true = box11391_1_gram30_right := by decide +kernel

private def box11391_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram30_left.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998a686b5b8a5b875))).map Grid.toRows)
private def box11391_1_gram31_run0 : Option (Grid 12) := box11391_1_gram31_run0Rows.map Grid.ofRows
private theorem box11391_1_gram31_run0_eq : (box11391_1_gram30_left.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998a686b5b8a5b875)) = box11391_1_gram31_run0 := by decide +kernel

private theorem box11391_1_gram31_run : box11391_1_gram30_left.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998a686b5b8a5b875) = box11391_1_gram31_run0 :=
  box11391_1_gram31_run0_eq

def box11391_1_gram31 : Tree 12 := .close 7 0x86ba86b9b8a998a686b5b8a5b875
private theorem box11391_1_gram31_checked : box11391_1_gram31.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram30_left = true :=
  Tree.checkToFrom_close_eq box11391_1_gram31_run (by decide +kernel)

private def box11391_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram30_right.bind (run row11391Orientation.signs 10 0xa28682a5a28586b982b9b8a998a686b5b8a5b875))).map Grid.toRows)
private def box11391_1_gram32_run0 : Option (Grid 12) := box11391_1_gram32_run0Rows.map Grid.ofRows
private theorem box11391_1_gram32_run0_eq : (box11391_1_gram30_right.bind (run row11391Orientation.signs 10 0xa28682a5a28586b982b9b8a998a686b5b8a5b875)) = box11391_1_gram32_run0 := by decide +kernel

private theorem box11391_1_gram32_run : box11391_1_gram30_right.bind (run row11391Orientation.signs 10 0xa28682a5a28586b982b9b8a998a686b5b8a5b875) = box11391_1_gram32_run0 :=
  box11391_1_gram32_run0_eq

def box11391_1_gram32 : Tree 12 := .close 10 0xa28682a5a28586b982b9b8a998a686b5b8a5b875
private theorem box11391_1_gram32_checked : box11391_1_gram32.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram30_right = true :=
  Tree.checkToFrom_close_eq box11391_1_gram32_run (by decide +kernel)

def box11391_1_gram30 : Tree 12 := .split 2 0x86a565ba 5 11 (-85872992000668) box11391_1_gram31 box11391_1_gram32
private theorem box11391_1_gram30_checked : box11391_1_gram30.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram29_left = true :=
  Tree.checkToFrom_split_eq box11391_1_gram30_run box11391_1_gram30_left_eq box11391_1_gram30_right_eq box11391_1_gram31_checked box11391_1_gram32_checked

private def box11391_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram29_right.bind (run row11391Orientation.signs 9 0x84a9a4b898b6b8a6b87586a4875353a8a485))).map Grid.toRows)
private def box11391_1_gram33_run0 : Option (Grid 12) := box11391_1_gram33_run0Rows.map Grid.ofRows
private theorem box11391_1_gram33_run0_eq : (box11391_1_gram29_right.bind (run row11391Orientation.signs 9 0x84a9a4b898b6b8a6b87586a4875353a8a485)) = box11391_1_gram33_run0 := by decide +kernel

private theorem box11391_1_gram33_run : box11391_1_gram29_right.bind (run row11391Orientation.signs 9 0x84a9a4b898b6b8a6b87586a4875353a8a485) = box11391_1_gram33_run0 :=
  box11391_1_gram33_run0_eq

def box11391_1_gram33 : Tree 12 := .close 9 0x84a9a4b898b6b8a6b87586a4875353a8a485
private theorem box11391_1_gram33_checked : box11391_1_gram33.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram29_right = true :=
  Tree.checkToFrom_close_eq box11391_1_gram33_run (by decide +kernel)

def box11391_1_gram29 : Tree 12 := .split 0 0x0 5 10 (154762217612705) box11391_1_gram30 box11391_1_gram33
private theorem box11391_1_gram29_checked : box11391_1_gram29.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram28_left = true :=
  Tree.checkToFrom_split_eq box11391_1_gram29_run box11391_1_gram29_left_eq box11391_1_gram29_right_eq box11391_1_gram30_checked box11391_1_gram33_checked

private def box11391_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram28_right.bind (run row11391Orientation.signs 32 0xb2a6a285829398a29372827187212130321097ba72baa7b9b2a721a797b6a2b692b6b27682a5a78597a287a2a79282712130321076b9b2a721a797b6a2b692b682a5b295a78597a287a2a79276b997b6a2b692b6b27682a5b295a785875376b953a897b6a2b692b6b276a7b597b5b29595ba76b9a5b997b5))).map Grid.toRows)
private def box11391_1_gram34_run0 : Option (Grid 12) := box11391_1_gram34_run0Rows.map Grid.ofRows
private theorem box11391_1_gram34_run0_eq : (box11391_1_gram28_right.bind (run row11391Orientation.signs 32 0xb2a6a285829398a29372827187212130321097ba72baa7b9b2a721a797b6a2b692b6b27682a5a78597a287a2a79282712130321076b9b2a721a797b6a2b692b682a5b295a78597a287a2a79276b997b6a2b692b6b27682a5b295a785875376b953a897b6a2b692b6b276a7b597b5b29595ba76b9a5b997b5)) = box11391_1_gram34_run0 := by decide +kernel

private def box11391_1_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_1_gram34_run0.bind (run row11391Orientation.signs 28 0xb2a6a285829398a29372827187212130321097ba72baa7b9b2a721a797b6a2b692b6b27682a5a78597a287a2a79282712130321076b9b2a7))).map Grid.toRows)
private def box11391_1_gram34_run32 : Option (Grid 12) := box11391_1_gram34_run32Rows.map Grid.ofRows
private theorem box11391_1_gram34_run32_eq : (box11391_1_gram34_run0.bind (run row11391Orientation.signs 28 0xb2a6a285829398a29372827187212130321097ba72baa7b9b2a721a797b6a2b692b6b27682a5a78597a287a2a79282712130321076b9b2a7)) = box11391_1_gram34_run32 := by decide +kernel

private theorem box11391_1_gram34_run : box11391_1_gram28_right.bind (run row11391Orientation.signs 60 0xb2a6a285829398a29372827187212130321097ba72baa7b9b2a721a797b6a2b692b6b27682a5a78597a287a2a79282712130321076b9b2a721a797b6a2b692b682a5b295a78597a287a2a79276b997b6a2b692b6b27682a5b295a785875376b953a897b6a2b692b6b276a7b597b5b29595ba76b9a5b997b5) = box11391_1_gram34_run32 :=
  run_from_eq row11391Orientation.signs 32 28 0xb2a6a285829398a29372827187212130321097ba72baa7b9b2a721a797b6a2b692b6b27682a5a78597a287a2a79282712130321076b9b2a721a797b6a2b692b682a5b295a78597a287a2a79276b997b6a2b692b6b27682a5b295a785875376b953a897b6a2b692b6b276a7b597b5b29595ba76b9a5b997b5 box11391_1_gram34_run0_eq (box11391_1_gram34_run32_eq)

def box11391_1_gram34 : Tree 12 := .close 60 0xb2a6a285829398a29372827187212130321097ba72baa7b9b2a721a797b6a2b692b6b27682a5a78597a287a2a79282712130321076b9b2a721a797b6a2b692b682a5b295a78597a287a2a79276b997b6a2b692b6b27682a5b295a785875376b953a897b6a2b692b6b276a7b597b5b29595ba76b9a5b997b5
private theorem box11391_1_gram34_checked : box11391_1_gram34.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram28_right = true :=
  Tree.checkToFrom_close_eq box11391_1_gram34_run (by decide +kernel)

def box11391_1_gram28 : Tree 12 := .split 1 0x95ba 5 11 (-62142239410325) box11391_1_gram29 box11391_1_gram34
private theorem box11391_1_gram28_checked : box11391_1_gram28.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram20_right = true :=
  Tree.checkToFrom_split_eq box11391_1_gram28_run box11391_1_gram28_left_eq box11391_1_gram28_right_eq box11391_1_gram29_checked box11391_1_gram34_checked

def box11391_1_gram20 : Tree 12 := .split 3 0x8271875353a8 5 11 (-109603744591010) box11391_1_gram21 box11391_1_gram28
private theorem box11391_1_gram20_checked : box11391_1_gram20.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box11391_1_gram20_run box11391_1_gram20_left_eq box11391_1_gram20_right_eq box11391_1_gram21_checked box11391_1_gram28_checked

def box11391_1_gram0 : Tree 12 := .split 14 0x213040313270708181434381a2b6b276a3849384a1848143b3726172 5 10 (109603744591009) box11391_1_gram1 box11391_1_gram20
private theorem box11391_1_gram0_checked : box11391_1_gram0.checkToFrom row11391Orientation.signs (fun _ => false) box11391_1_start = true :=
  Tree.checkToFrom_split_eq box11391_1_gram0_run box11391_1_gram0_left_eq box11391_1_gram0_right_eq box11391_1_gram1_checked box11391_1_gram20_checked

def box11391_1 : CoherenceTree 12 := .box box11391_1_gram0

theorem box11391_1_checked : box11391_1.withAngles row11391Pattern row11391Orientation.signs row11391Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11391Pattern) (s := row11391Orientation.signs) (cuts := row11391Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box11391_1_gram0)
    box11391_1_start_eq box11391_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

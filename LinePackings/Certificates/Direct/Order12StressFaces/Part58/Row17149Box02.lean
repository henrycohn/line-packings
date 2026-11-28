module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17149 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17149_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17149Pattern row17149Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box17149_2_start : Option (Grid 12) := box17149_2_startRows.map Grid.ofRows
private theorem box17149_2_start_eq : (some (angleStart row17149Pattern row17149Cuts (204526754952379, 204896190859312))) = box17149_2_start := by decide +kernel

private def box17149_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_2_start.bind (run row17149Orientation.signs 10 0x74a676a44021214074a676a474a6a096764298a1))).map Grid.toRows)
private def box17149_2_gram0_run0 : Option (Grid 12) := box17149_2_gram0_run0Rows.map Grid.ofRows
private theorem box17149_2_gram0_run0_eq : (box17149_2_start.bind (run row17149Orientation.signs 10 0x74a676a44021214074a676a474a6a096764298a1)) = box17149_2_gram0_run0 := by decide +kernel

private theorem box17149_2_gram0_run : box17149_2_start.bind (run row17149Orientation.signs 10 0x74a676a44021214074a676a474a6a096764298a1) = box17149_2_gram0_run0 :=
  box17149_2_gram0_run0_eq

private def box17149_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_2_gram0_run0 0 0 4 5 (110324860391599) false).map Grid.toRows)
private def box17149_2_gram0_left : Option (Grid 12) := box17149_2_gram0_leftRows.map Grid.ofRows
private theorem box17149_2_gram0_left_eq : splitChild? row17149Orientation.signs box17149_2_gram0_run0 0 0 4 5 (110324860391599) false = box17149_2_gram0_left := by decide +kernel

private def box17149_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_2_gram0_run0 0 0 4 5 (110324860391599) true).map Grid.toRows)
private def box17149_2_gram0_right : Option (Grid 12) := box17149_2_gram0_rightRows.map Grid.ofRows
private theorem box17149_2_gram0_right_eq : splitChild? row17149Orientation.signs box17149_2_gram0_run0 0 0 4 5 (110324860391599) true = box17149_2_gram0_right := by decide +kernel

private def box17149_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_2_gram0_left.bind (run row17149Orientation.signs 10 0x74a676a474a676a474a676a474a676a474a676a4))).map Grid.toRows)
private def box17149_2_gram1_run0 : Option (Grid 12) := box17149_2_gram1_run0Rows.map Grid.ofRows
private theorem box17149_2_gram1_run0_eq : (box17149_2_gram0_left.bind (run row17149Orientation.signs 10 0x74a676a474a676a474a676a474a676a474a676a4)) = box17149_2_gram1_run0 := by decide +kernel

private theorem box17149_2_gram1_run : box17149_2_gram0_left.bind (run row17149Orientation.signs 10 0x74a676a474a676a474a676a474a676a474a676a4) = box17149_2_gram1_run0 :=
  box17149_2_gram1_run0_eq

private def box17149_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_2_gram1_run0 0 0 5 6 (113967829688948) false).map Grid.toRows)
private def box17149_2_gram1_left : Option (Grid 12) := box17149_2_gram1_leftRows.map Grid.ofRows
private theorem box17149_2_gram1_left_eq : splitChild? row17149Orientation.signs box17149_2_gram1_run0 0 0 5 6 (113967829688948) false = box17149_2_gram1_left := by decide +kernel

private def box17149_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_2_gram1_run0 0 0 5 6 (113967829688948) true).map Grid.toRows)
private def box17149_2_gram1_right : Option (Grid 12) := box17149_2_gram1_rightRows.map Grid.ofRows
private theorem box17149_2_gram1_right_eq : splitChild? row17149Orientation.signs box17149_2_gram1_run0 0 0 5 6 (113967829688948) true = box17149_2_gram1_right := by decide +kernel

private def box17149_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_2_gram1_left.bind (run row17149Orientation.signs 28 0x907676a49743976094307420431074a676a4607240729762734270424031431074a6706576a440726590329074a650969265706550627652))).map Grid.toRows)
private def box17149_2_gram2_run0 : Option (Grid 12) := box17149_2_gram2_run0Rows.map Grid.ofRows
private theorem box17149_2_gram2_run0_eq : (box17149_2_gram1_left.bind (run row17149Orientation.signs 28 0x907676a49743976094307420431074a676a4607240729762734270424031431074a6706576a440726590329074a650969265706550627652)) = box17149_2_gram2_run0 := by decide +kernel

private theorem box17149_2_gram2_run : box17149_2_gram1_left.bind (run row17149Orientation.signs 28 0x907676a49743976094307420431074a676a4607240729762734270424031431074a6706576a440726590329074a650969265706550627652) = box17149_2_gram2_run0 :=
  box17149_2_gram2_run0_eq

def box17149_2_gram2 : Tree 12 := .close 28 0x907676a49743976094307420431074a676a4607240729762734270424031431074a6706576a440726590329074a650969265706550627652
private theorem box17149_2_gram2_checked : box17149_2_gram2.checkToFrom row17149Orientation.signs (fun _ => false) box17149_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box17149_2_gram2_run (by decide +kernel)

private def box17149_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_2_gram1_right.bind (run row17149Orientation.signs 4 0x74a676a474a676a4))).map Grid.toRows)
private def box17149_2_gram3_run0 : Option (Grid 12) := box17149_2_gram3_run0Rows.map Grid.ofRows
private theorem box17149_2_gram3_run0_eq : (box17149_2_gram1_right.bind (run row17149Orientation.signs 4 0x74a676a474a676a4)) = box17149_2_gram3_run0 := by decide +kernel

private theorem box17149_2_gram3_run : box17149_2_gram1_right.bind (run row17149Orientation.signs 4 0x74a676a474a676a4) = box17149_2_gram3_run0 :=
  box17149_2_gram3_run0_eq

private def box17149_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_2_gram3_run0 0 0 4 5 (63039195157742) false).map Grid.toRows)
private def box17149_2_gram3_left : Option (Grid 12) := box17149_2_gram3_leftRows.map Grid.ofRows
private theorem box17149_2_gram3_left_eq : splitChild? row17149Orientation.signs box17149_2_gram3_run0 0 0 4 5 (63039195157742) false = box17149_2_gram3_left := by decide +kernel

private def box17149_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_2_gram3_run0 0 0 4 5 (63039195157742) true).map Grid.toRows)
private def box17149_2_gram3_right : Option (Grid 12) := box17149_2_gram3_rightRows.map Grid.ofRows
private theorem box17149_2_gram3_right_eq : splitChild? row17149Orientation.signs box17149_2_gram3_run0 0 0 4 5 (63039195157742) true = box17149_2_gram3_right := by decide +kernel

private theorem box17149_2_gram4_run : box17149_2_gram3_left.bind (run row17149Orientation.signs 0 0x0) = box17149_2_gram3_left :=
  run_from_zero row17149Orientation.signs 0 box17149_2_gram3_left

private def box17149_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_2_gram3_left 0 0 5 6 (159432010274130) false).map Grid.toRows)
private def box17149_2_gram4_left : Option (Grid 12) := box17149_2_gram4_leftRows.map Grid.ofRows
private theorem box17149_2_gram4_left_eq : splitChild? row17149Orientation.signs box17149_2_gram3_left 0 0 5 6 (159432010274130) false = box17149_2_gram4_left := by decide +kernel

private def box17149_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_2_gram3_left 0 0 5 6 (159432010274130) true).map Grid.toRows)
private def box17149_2_gram4_right : Option (Grid 12) := box17149_2_gram4_rightRows.map Grid.ofRows
private theorem box17149_2_gram4_right_eq : splitChild? row17149Orientation.signs box17149_2_gram3_left 0 0 5 6 (159432010274130) true = box17149_2_gram4_right := by decide +kernel

private def box17149_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_2_gram4_left.bind (run row17149Orientation.signs 1 0x5096))).map Grid.toRows)
private def box17149_2_gram5_run0 : Option (Grid 12) := box17149_2_gram5_run0Rows.map Grid.ofRows
private theorem box17149_2_gram5_run0_eq : (box17149_2_gram4_left.bind (run row17149Orientation.signs 1 0x5096)) = box17149_2_gram5_run0 := by decide +kernel

private theorem box17149_2_gram5_run : box17149_2_gram4_left.bind (run row17149Orientation.signs 1 0x5096) = box17149_2_gram5_run0 :=
  box17149_2_gram5_run0_eq

private def box17149_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_2_gram5_run0 0 0 4 5 (39396362540814) false).map Grid.toRows)
private def box17149_2_gram5_left : Option (Grid 12) := box17149_2_gram5_leftRows.map Grid.ofRows
private theorem box17149_2_gram5_left_eq : splitChild? row17149Orientation.signs box17149_2_gram5_run0 0 0 4 5 (39396362540814) false = box17149_2_gram5_left := by decide +kernel

private def box17149_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_2_gram5_run0 0 0 4 5 (39396362540814) true).map Grid.toRows)
private def box17149_2_gram5_right : Option (Grid 12) := box17149_2_gram5_rightRows.map Grid.ofRows
private theorem box17149_2_gram5_right_eq : splitChild? row17149Orientation.signs box17149_2_gram5_run0 0 0 4 5 (39396362540814) true = box17149_2_gram5_right := by decide +kernel

private def box17149_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_2_gram5_left.bind (run row17149Orientation.signs 27 0x705450424031431040314310403143104031431040314310407270545042403143104072403143107054504240314310407270545042))).map Grid.toRows)
private def box17149_2_gram6_run0 : Option (Grid 12) := box17149_2_gram6_run0Rows.map Grid.ofRows
private theorem box17149_2_gram6_run0_eq : (box17149_2_gram5_left.bind (run row17149Orientation.signs 27 0x705450424031431040314310403143104031431040314310407270545042403143104072403143107054504240314310407270545042)) = box17149_2_gram6_run0 := by decide +kernel

private theorem box17149_2_gram6_run : box17149_2_gram5_left.bind (run row17149Orientation.signs 27 0x705450424031431040314310403143104031431040314310407270545042403143104072403143107054504240314310407270545042) = box17149_2_gram6_run0 :=
  box17149_2_gram6_run0_eq

private def box17149_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_2_gram6_run0 0 0 5 6 (136699919981539) false).map Grid.toRows)
private def box17149_2_gram6_left : Option (Grid 12) := box17149_2_gram6_leftRows.map Grid.ofRows
private theorem box17149_2_gram6_left_eq : splitChild? row17149Orientation.signs box17149_2_gram6_run0 0 0 5 6 (136699919981539) false = box17149_2_gram6_left := by decide +kernel

private def box17149_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_2_gram6_run0 0 0 5 6 (136699919981539) true).map Grid.toRows)
private def box17149_2_gram6_right : Option (Grid 12) := box17149_2_gram6_rightRows.map Grid.ofRows
private theorem box17149_2_gram6_right_eq : splitChild? row17149Orientation.signs box17149_2_gram6_run0 0 0 5 6 (136699919981539) true = box17149_2_gram6_right := by decide +kernel

private def box17149_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_2_gram6_left.bind (run row17149Orientation.signs 10 0x4075746576a4506460724072756274a676547650))).map Grid.toRows)
private def box17149_2_gram7_run0 : Option (Grid 12) := box17149_2_gram7_run0Rows.map Grid.ofRows
private theorem box17149_2_gram7_run0_eq : (box17149_2_gram6_left.bind (run row17149Orientation.signs 10 0x4075746576a4506460724072756274a676547650)) = box17149_2_gram7_run0 := by decide +kernel

private theorem box17149_2_gram7_run : box17149_2_gram6_left.bind (run row17149Orientation.signs 10 0x4075746576a4506460724072756274a676547650) = box17149_2_gram7_run0 :=
  box17149_2_gram7_run0_eq

def box17149_2_gram7 : Tree 12 := .close 10 0x4075746576a4506460724072756274a676547650
private theorem box17149_2_gram7_checked : box17149_2_gram7.checkToFrom row17149Orientation.signs (fun _ => false) box17149_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box17149_2_gram7_run (by decide +kernel)

private def box17149_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_2_gram6_right.bind (run row17149Orientation.signs 31 0x75a4a594a954a5717451a56094605140713051205096a0647354a0724072a56260527542514270422140509674a5a254a56294526052a29650969265a564))).map Grid.toRows)
private def box17149_2_gram8_run0 : Option (Grid 12) := box17149_2_gram8_run0Rows.map Grid.ofRows
private theorem box17149_2_gram8_run0_eq : (box17149_2_gram6_right.bind (run row17149Orientation.signs 31 0x75a4a594a954a5717451a56094605140713051205096a0647354a0724072a56260527542514270422140509674a5a254a56294526052a29650969265a564)) = box17149_2_gram8_run0 := by decide +kernel

private theorem box17149_2_gram8_run : box17149_2_gram6_right.bind (run row17149Orientation.signs 31 0x75a4a594a954a5717451a56094605140713051205096a0647354a0724072a56260527542514270422140509674a5a254a56294526052a29650969265a564) = box17149_2_gram8_run0 :=
  box17149_2_gram8_run0_eq

def box17149_2_gram8 : Tree 12 := .close 31 0x75a4a594a954a5717451a56094605140713051205096a0647354a0724072a56260527542514270422140509674a5a254a56294526052a29650969265a564
private theorem box17149_2_gram8_checked : box17149_2_gram8.checkToFrom row17149Orientation.signs (fun _ => false) box17149_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box17149_2_gram8_run (by decide +kernel)

def box17149_2_gram6 : Tree 12 := .split 27 0x705450424031431040314310403143104031431040314310407270545042403143104072403143107054504240314310407270545042 5 6 (136699919981539) box17149_2_gram7 box17149_2_gram8
private theorem box17149_2_gram6_checked : box17149_2_gram6.checkToFrom row17149Orientation.signs (fun _ => false) box17149_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box17149_2_gram6_run box17149_2_gram6_left_eq box17149_2_gram6_right_eq box17149_2_gram7_checked box17149_2_gram8_checked

private theorem box17149_2_gram9_run : box17149_2_gram5_right.bind (run row17149Orientation.signs 0 0x0) = box17149_2_gram5_right :=
  run_from_zero row17149Orientation.signs 0 box17149_2_gram5_right

private def box17149_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_2_gram5_right 0 0 5 6 (136699919981539) false).map Grid.toRows)
private def box17149_2_gram9_left : Option (Grid 12) := box17149_2_gram9_leftRows.map Grid.ofRows
private theorem box17149_2_gram9_left_eq : splitChild? row17149Orientation.signs box17149_2_gram5_right 0 0 5 6 (136699919981539) false = box17149_2_gram9_left := by decide +kernel

private def box17149_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_2_gram5_right 0 0 5 6 (136699919981539) true).map Grid.toRows)
private def box17149_2_gram9_right : Option (Grid 12) := box17149_2_gram9_rightRows.map Grid.ofRows
private theorem box17149_2_gram9_right_eq : splitChild? row17149Orientation.signs box17149_2_gram5_right 0 0 5 6 (136699919981539) true = box17149_2_gram9_right := by decide +kernel

private def box17149_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_2_gram9_left.bind (run row17149Orientation.signs 28 0xa476746576a47642754274204031431040724031431074a676a47054407250424031431074a6706576a4407274a6706576a474a650967652))).map Grid.toRows)
private def box17149_2_gram10_run0 : Option (Grid 12) := box17149_2_gram10_run0Rows.map Grid.ofRows
private theorem box17149_2_gram10_run0_eq : (box17149_2_gram9_left.bind (run row17149Orientation.signs 28 0xa476746576a47642754274204031431040724031431074a676a47054407250424031431074a6706576a4407274a6706576a474a650967652)) = box17149_2_gram10_run0 := by decide +kernel

private theorem box17149_2_gram10_run : box17149_2_gram9_left.bind (run row17149Orientation.signs 28 0xa476746576a47642754274204031431040724031431074a676a47054407250424031431074a6706576a4407274a6706576a474a650967652) = box17149_2_gram10_run0 :=
  box17149_2_gram10_run0_eq

def box17149_2_gram10 : Tree 12 := .close 28 0xa476746576a47642754274204031431040724031431074a676a47054407250424031431074a6706576a4407274a6706576a474a650967652
private theorem box17149_2_gram10_checked : box17149_2_gram10.checkToFrom row17149Orientation.signs (fun _ => false) box17149_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box17149_2_gram10_run (by decide +kernel)

private def box17149_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_2_gram9_right.bind (run row17149Orientation.signs 31 0x60a4a064a0724031a2604310a064407260525042403143105096705440727062605240314310509676a460524052509674a5a5626052a29650969265a564))).map Grid.toRows)
private def box17149_2_gram11_run0 : Option (Grid 12) := box17149_2_gram11_run0Rows.map Grid.ofRows
private theorem box17149_2_gram11_run0_eq : (box17149_2_gram9_right.bind (run row17149Orientation.signs 31 0x60a4a064a0724031a2604310a064407260525042403143105096705440727062605240314310509676a460524052509674a5a5626052a29650969265a564)) = box17149_2_gram11_run0 := by decide +kernel

private theorem box17149_2_gram11_run : box17149_2_gram9_right.bind (run row17149Orientation.signs 31 0x60a4a064a0724031a2604310a064407260525042403143105096705440727062605240314310509676a460524052509674a5a5626052a29650969265a564) = box17149_2_gram11_run0 :=
  box17149_2_gram11_run0_eq

def box17149_2_gram11 : Tree 12 := .close 31 0x60a4a064a0724031a2604310a064407260525042403143105096705440727062605240314310509676a460524052509674a5a5626052a29650969265a564
private theorem box17149_2_gram11_checked : box17149_2_gram11.checkToFrom row17149Orientation.signs (fun _ => false) box17149_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box17149_2_gram11_run (by decide +kernel)

def box17149_2_gram9 : Tree 12 := .split 0 0x0 5 6 (136699919981539) box17149_2_gram10 box17149_2_gram11
private theorem box17149_2_gram9_checked : box17149_2_gram9.checkToFrom row17149Orientation.signs (fun _ => false) box17149_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box17149_2_gram9_run box17149_2_gram9_left_eq box17149_2_gram9_right_eq box17149_2_gram10_checked box17149_2_gram11_checked

def box17149_2_gram5 : Tree 12 := .split 1 0x5096 4 5 (39396362540814) box17149_2_gram6 box17149_2_gram9
private theorem box17149_2_gram5_checked : box17149_2_gram5.checkToFrom row17149Orientation.signs (fun _ => false) box17149_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box17149_2_gram5_run box17149_2_gram5_left_eq box17149_2_gram5_right_eq box17149_2_gram6_checked box17149_2_gram9_checked

private def box17149_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_2_gram4_right.bind (run row17149Orientation.signs 1 0x5096))).map Grid.toRows)
private def box17149_2_gram12_run0 : Option (Grid 12) := box17149_2_gram12_run0Rows.map Grid.ofRows
private theorem box17149_2_gram12_run0_eq : (box17149_2_gram4_right.bind (run row17149Orientation.signs 1 0x5096)) = box17149_2_gram12_run0 := by decide +kernel

private theorem box17149_2_gram12_run : box17149_2_gram4_right.bind (run row17149Orientation.signs 1 0x5096) = box17149_2_gram12_run0 :=
  box17149_2_gram12_run0_eq

private def box17149_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_2_gram12_run0 0 0 4 5 (39396362540814) false).map Grid.toRows)
private def box17149_2_gram12_left : Option (Grid 12) := box17149_2_gram12_leftRows.map Grid.ofRows
private theorem box17149_2_gram12_left_eq : splitChild? row17149Orientation.signs box17149_2_gram12_run0 0 0 4 5 (39396362540814) false = box17149_2_gram12_left := by decide +kernel

private def box17149_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_2_gram12_run0 0 0 4 5 (39396362540814) true).map Grid.toRows)
private def box17149_2_gram12_right : Option (Grid 12) := box17149_2_gram12_rightRows.map Grid.ofRows
private theorem box17149_2_gram12_right_eq : splitChild? row17149Orientation.signs box17149_2_gram12_run0 0 0 4 5 (39396362540814) true = box17149_2_gram12_right := by decide +kernel

private def box17149_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_2_gram12_left.bind (run row17149Orientation.signs 32 0xa271a26021407130731070a640a6429671a576a4a594a064735492547154a072a562605240527642504240319460a260534051407420512043105096a064605240525042403143105096a094605240525142504240319460214071304310509670546052504240314310509640726052504240314310509670546052504240314310a5644052))).map Grid.toRows)
private def box17149_2_gram13_run0 : Option (Grid 12) := box17149_2_gram13_run0Rows.map Grid.ofRows
private theorem box17149_2_gram13_run0_eq : (box17149_2_gram12_left.bind (run row17149Orientation.signs 32 0xa271a26021407130731070a640a6429671a576a4a594a064735492547154a072a562605240527642504240319460a260534051407420512043105096a064605240525042403143105096a094605240525142504240319460214071304310509670546052504240314310509640726052504240314310509670546052504240314310a5644052)) = box17149_2_gram13_run0 := by decide +kernel

private def box17149_2_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_2_gram13_run0.bind (run row17149Orientation.signs 32 0xa271a26021407130731070a640a6429671a576a4a594a064735492547154a072a562605240527642504240319460a260534051407420512043105096a0646052405250424031))).map Grid.toRows)
private def box17149_2_gram13_run32 : Option (Grid 12) := box17149_2_gram13_run32Rows.map Grid.ofRows
private theorem box17149_2_gram13_run32_eq : (box17149_2_gram13_run0.bind (run row17149Orientation.signs 32 0xa271a26021407130731070a640a6429671a576a4a594a064735492547154a072a562605240527642504240319460a260534051407420512043105096a0646052405250424031)) = box17149_2_gram13_run32 := by decide +kernel

private def box17149_2_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_2_gram13_run32.bind (run row17149Orientation.signs 3 0xa271a2602140))).map Grid.toRows)
private def box17149_2_gram13_run64 : Option (Grid 12) := box17149_2_gram13_run64Rows.map Grid.ofRows
private theorem box17149_2_gram13_run64_eq : (box17149_2_gram13_run32.bind (run row17149Orientation.signs 3 0xa271a2602140)) = box17149_2_gram13_run64 := by decide +kernel

private theorem box17149_2_gram13_run : box17149_2_gram12_left.bind (run row17149Orientation.signs 67 0xa271a26021407130731070a640a6429671a576a4a594a064735492547154a072a562605240527642504240319460a260534051407420512043105096a064605240525042403143105096a094605240525142504240319460214071304310509670546052504240314310509640726052504240314310509670546052504240314310a5644052) = box17149_2_gram13_run64 :=
  run_from_eq row17149Orientation.signs 32 35 0xa271a26021407130731070a640a6429671a576a4a594a064735492547154a072a562605240527642504240319460a260534051407420512043105096a064605240525042403143105096a094605240525142504240319460214071304310509670546052504240314310509640726052504240314310509670546052504240314310a5644052 box17149_2_gram13_run0_eq (run_from_eq row17149Orientation.signs 32 3 0xa271a26021407130731070a640a6429671a576a4a594a064735492547154a072a562605240527642504240319460a260534051407420512043105096a0646052405250424031 box17149_2_gram13_run32_eq (box17149_2_gram13_run64_eq))

def box17149_2_gram13 : Tree 12 := .close 67 0xa271a26021407130731070a640a6429671a576a4a594a064735492547154a072a562605240527642504240319460a260534051407420512043105096a064605240525042403143105096a094605240525142504240319460214071304310509670546052504240314310509640726052504240314310509670546052504240314310a5644052
private theorem box17149_2_gram13_checked : box17149_2_gram13.checkToFrom row17149Orientation.signs (fun _ => false) box17149_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box17149_2_gram13_run (by decide +kernel)

private def box17149_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_2_gram12_right.bind (run row17149Orientation.signs 6 0xa29650969265a56470546542))).map Grid.toRows)
private def box17149_2_gram14_run0 : Option (Grid 12) := box17149_2_gram14_run0Rows.map Grid.ofRows
private theorem box17149_2_gram14_run0_eq : (box17149_2_gram12_right.bind (run row17149Orientation.signs 6 0xa29650969265a56470546542)) = box17149_2_gram14_run0 := by decide +kernel

private theorem box17149_2_gram14_run : box17149_2_gram12_right.bind (run row17149Orientation.signs 6 0xa29650969265a56470546542) = box17149_2_gram14_run0 :=
  box17149_2_gram14_run0_eq

private def box17149_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_2_gram14_run0 0 0 5 6 (177905142530256) false).map Grid.toRows)
private def box17149_2_gram14_left : Option (Grid 12) := box17149_2_gram14_leftRows.map Grid.ofRows
private theorem box17149_2_gram14_left_eq : splitChild? row17149Orientation.signs box17149_2_gram14_run0 0 0 5 6 (177905142530256) false = box17149_2_gram14_left := by decide +kernel

private def box17149_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_2_gram14_run0 0 0 5 6 (177905142530256) true).map Grid.toRows)
private def box17149_2_gram14_right : Option (Grid 12) := box17149_2_gram14_rightRows.map Grid.ofRows
private theorem box17149_2_gram14_right_eq : splitChild? row17149Orientation.signs box17149_2_gram14_run0 0 0 5 6 (177905142530256) true = box17149_2_gram14_right := by decide +kernel

private def box17149_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_2_gram14_left.bind (run row17149Orientation.signs 32 0x74307310431040a674a571547054a072a562605275427342514250424031214071204310321051a940a6509674a571a4a094a2647054a0724072a562605251425042402121404296509674a5a29594659265a5626052))).map Grid.toRows)
private def box17149_2_gram15_run0 : Option (Grid 12) := box17149_2_gram15_run0Rows.map Grid.ofRows
private theorem box17149_2_gram15_run0_eq : (box17149_2_gram14_left.bind (run row17149Orientation.signs 32 0x74307310431040a674a571547054a072a562605275427342514250424031214071204310321051a940a6509674a571a4a094a2647054a0724072a562605251425042402121404296509674a5a29594659265a5626052)) = box17149_2_gram15_run0 := by decide +kernel

private def box17149_2_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_2_gram15_run0.bind (run row17149Orientation.signs 11 0x74307310431040a674a571547054a072a56260527542))).map Grid.toRows)
private def box17149_2_gram15_run32 : Option (Grid 12) := box17149_2_gram15_run32Rows.map Grid.ofRows
private theorem box17149_2_gram15_run32_eq : (box17149_2_gram15_run0.bind (run row17149Orientation.signs 11 0x74307310431040a674a571547054a072a56260527542)) = box17149_2_gram15_run32 := by decide +kernel

private theorem box17149_2_gram15_run : box17149_2_gram14_left.bind (run row17149Orientation.signs 43 0x74307310431040a674a571547054a072a562605275427342514250424031214071204310321051a940a6509674a571a4a094a2647054a0724072a562605251425042402121404296509674a5a29594659265a5626052) = box17149_2_gram15_run32 :=
  run_from_eq row17149Orientation.signs 32 11 0x74307310431040a674a571547054a072a562605275427342514250424031214071204310321051a940a6509674a571a4a094a2647054a0724072a562605251425042402121404296509674a5a29594659265a5626052 box17149_2_gram15_run0_eq (box17149_2_gram15_run32_eq)

def box17149_2_gram15 : Tree 12 := .close 43 0x74307310431040a674a571547054a072a562605275427342514250424031214071204310321051a940a6509674a571a4a094a2647054a0724072a562605251425042402121404296509674a5a29594659265a5626052
private theorem box17149_2_gram15_checked : box17149_2_gram15.checkToFrom row17149Orientation.signs (fun _ => false) box17149_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box17149_2_gram15_run (by decide +kernel)

private def box17149_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_2_gram14_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_2_gram16_run0 : Option (Grid 12) := box17149_2_gram16_run0Rows.map Grid.ofRows
private theorem box17149_2_gram16_run0_eq : (box17149_2_gram14_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_2_gram16_run0 := by decide +kernel

private theorem box17149_2_gram16_run : box17149_2_gram14_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_2_gram16_run0 :=
  box17149_2_gram16_run0_eq

def box17149_2_gram16 : Tree 12 := .close 1 0x6054
private theorem box17149_2_gram16_checked : box17149_2_gram16.checkToFrom row17149Orientation.signs (fun _ => false) box17149_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box17149_2_gram16_run (by decide +kernel)

def box17149_2_gram14 : Tree 12 := .split 6 0xa29650969265a56470546542 5 6 (177905142530256) box17149_2_gram15 box17149_2_gram16
private theorem box17149_2_gram14_checked : box17149_2_gram14.checkToFrom row17149Orientation.signs (fun _ => false) box17149_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box17149_2_gram14_run box17149_2_gram14_left_eq box17149_2_gram14_right_eq box17149_2_gram15_checked box17149_2_gram16_checked

def box17149_2_gram12 : Tree 12 := .split 1 0x5096 4 5 (39396362540814) box17149_2_gram13 box17149_2_gram14
private theorem box17149_2_gram12_checked : box17149_2_gram12.checkToFrom row17149Orientation.signs (fun _ => false) box17149_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box17149_2_gram12_run box17149_2_gram12_left_eq box17149_2_gram12_right_eq box17149_2_gram13_checked box17149_2_gram14_checked

def box17149_2_gram4 : Tree 12 := .split 0 0x0 5 6 (159432010274130) box17149_2_gram5 box17149_2_gram12
private theorem box17149_2_gram4_checked : box17149_2_gram4.checkToFrom row17149Orientation.signs (fun _ => false) box17149_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box17149_2_gram4_run box17149_2_gram4_left_eq box17149_2_gram4_right_eq box17149_2_gram5_checked box17149_2_gram12_checked

private def box17149_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_2_gram3_right.bind (run row17149Orientation.signs 2 0x50966542))).map Grid.toRows)
private def box17149_2_gram17_run0 : Option (Grid 12) := box17149_2_gram17_run0Rows.map Grid.ofRows
private theorem box17149_2_gram17_run0_eq : (box17149_2_gram3_right.bind (run row17149Orientation.signs 2 0x50966542)) = box17149_2_gram17_run0 := by decide +kernel

private theorem box17149_2_gram17_run : box17149_2_gram3_right.bind (run row17149Orientation.signs 2 0x50966542) = box17149_2_gram17_run0 :=
  box17149_2_gram17_run0_eq

private def box17149_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_2_gram17_run0 0 0 5 6 (146486229832233) false).map Grid.toRows)
private def box17149_2_gram17_left : Option (Grid 12) := box17149_2_gram17_leftRows.map Grid.ofRows
private theorem box17149_2_gram17_left_eq : splitChild? row17149Orientation.signs box17149_2_gram17_run0 0 0 5 6 (146486229832233) false = box17149_2_gram17_left := by decide +kernel

private def box17149_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_2_gram17_run0 0 0 5 6 (146486229832233) true).map Grid.toRows)
private def box17149_2_gram17_right : Option (Grid 12) := box17149_2_gram17_rightRows.map Grid.ofRows
private theorem box17149_2_gram17_right_eq : splitChild? row17149Orientation.signs box17149_2_gram17_run0 0 0 5 6 (146486229832233) true = box17149_2_gram17_right := by decide +kernel

private def box17149_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_2_gram17_left.bind (run row17149Orientation.signs 1 0x9265))).map Grid.toRows)
private def box17149_2_gram18_run0 : Option (Grid 12) := box17149_2_gram18_run0Rows.map Grid.ofRows
private theorem box17149_2_gram18_run0_eq : (box17149_2_gram17_left.bind (run row17149Orientation.signs 1 0x9265)) = box17149_2_gram18_run0 := by decide +kernel

private theorem box17149_2_gram18_run : box17149_2_gram17_left.bind (run row17149Orientation.signs 1 0x9265) = box17149_2_gram18_run0 :=
  box17149_2_gram18_run0_eq

private def box17149_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_2_gram18_run0 0 0 4 5 (86682027774670) false).map Grid.toRows)
private def box17149_2_gram18_left : Option (Grid 12) := box17149_2_gram18_leftRows.map Grid.ofRows
private theorem box17149_2_gram18_left_eq : splitChild? row17149Orientation.signs box17149_2_gram18_run0 0 0 4 5 (86682027774670) false = box17149_2_gram18_left := by decide +kernel

private def box17149_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_2_gram18_run0 0 0 4 5 (86682027774670) true).map Grid.toRows)
private def box17149_2_gram18_right : Option (Grid 12) := box17149_2_gram18_rightRows.map Grid.ofRows
private theorem box17149_2_gram18_right_eq : splitChild? row17149Orientation.signs box17149_2_gram18_run0 0 0 4 5 (86682027774670) true = box17149_2_gram18_right := by decide +kernel

private def box17149_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_2_gram18_left.bind (run row17149Orientation.signs 1 0x76a4))).map Grid.toRows)
private def box17149_2_gram19_run0 : Option (Grid 12) := box17149_2_gram19_run0Rows.map Grid.ofRows
private theorem box17149_2_gram19_run0_eq : (box17149_2_gram18_left.bind (run row17149Orientation.signs 1 0x76a4)) = box17149_2_gram19_run0 := by decide +kernel

private theorem box17149_2_gram19_run : box17149_2_gram18_left.bind (run row17149Orientation.signs 1 0x76a4) = box17149_2_gram19_run0 :=
  box17149_2_gram19_run0_eq

private def box17149_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_2_gram19_run0 0 0 5 6 (130227029760590) false).map Grid.toRows)
private def box17149_2_gram19_left : Option (Grid 12) := box17149_2_gram19_leftRows.map Grid.ofRows
private theorem box17149_2_gram19_left_eq : splitChild? row17149Orientation.signs box17149_2_gram19_run0 0 0 5 6 (130227029760590) false = box17149_2_gram19_left := by decide +kernel

private def box17149_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_2_gram19_run0 0 0 5 6 (130227029760590) true).map Grid.toRows)
private def box17149_2_gram19_right : Option (Grid 12) := box17149_2_gram19_rightRows.map Grid.ofRows
private theorem box17149_2_gram19_right_eq : splitChild? row17149Orientation.signs box17149_2_gram19_run0 0 0 5 6 (130227029760590) true = box17149_2_gram19_right := by decide +kernel

private def box17149_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_2_gram19_left.bind (run row17149Orientation.signs 32 0x90769765706576a4974390439742734294607420431074a676a43274407273424031431074a6706576a440724031431074a6706576a44072329074a6509694659265706550627652))).map Grid.toRows)
private def box17149_2_gram20_run0 : Option (Grid 12) := box17149_2_gram20_run0Rows.map Grid.ofRows
private theorem box17149_2_gram20_run0_eq : (box17149_2_gram19_left.bind (run row17149Orientation.signs 32 0x90769765706576a4974390439742734294607420431074a676a43274407273424031431074a6706576a440724031431074a6706576a44072329074a6509694659265706550627652)) = box17149_2_gram20_run0 := by decide +kernel

private def box17149_2_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_2_gram20_run0.bind (run row17149Orientation.signs 4 0x90769765706576a4))).map Grid.toRows)
private def box17149_2_gram20_run32 : Option (Grid 12) := box17149_2_gram20_run32Rows.map Grid.ofRows
private theorem box17149_2_gram20_run32_eq : (box17149_2_gram20_run0.bind (run row17149Orientation.signs 4 0x90769765706576a4)) = box17149_2_gram20_run32 := by decide +kernel

private theorem box17149_2_gram20_run : box17149_2_gram19_left.bind (run row17149Orientation.signs 36 0x90769765706576a4974390439742734294607420431074a676a43274407273424031431074a6706576a440724031431074a6706576a44072329074a6509694659265706550627652) = box17149_2_gram20_run32 :=
  run_from_eq row17149Orientation.signs 32 4 0x90769765706576a4974390439742734294607420431074a676a43274407273424031431074a6706576a440724031431074a6706576a44072329074a6509694659265706550627652 box17149_2_gram20_run0_eq (box17149_2_gram20_run32_eq)

def box17149_2_gram20 : Tree 12 := .close 36 0x90769765706576a4974390439742734294607420431074a676a43274407273424031431074a6706576a440724031431074a6706576a44072329074a6509694659265706550627652
private theorem box17149_2_gram20_checked : box17149_2_gram20.checkToFrom row17149Orientation.signs (fun _ => false) box17149_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box17149_2_gram20_run (by decide +kernel)

private def box17149_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_2_gram19_right.bind (run row17149Orientation.signs 32 0xa097976576a4a06497439043407260527342403194604310509670549783407260527342403143103210509674a5a5b470544072ba62a5626052509674a5a294b2547054a562946260524021214042965096a29594659265a564))).map Grid.toRows)
private def box17149_2_gram21_run0 : Option (Grid 12) := box17149_2_gram21_run0Rows.map Grid.ofRows
private theorem box17149_2_gram21_run0_eq : (box17149_2_gram19_right.bind (run row17149Orientation.signs 32 0xa097976576a4a06497439043407260527342403194604310509670549783407260527342403143103210509674a5a5b470544072ba62a5626052509674a5a294b2547054a562946260524021214042965096a29594659265a564)) = box17149_2_gram21_run0 := by decide +kernel

private def box17149_2_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_2_gram21_run0.bind (run row17149Orientation.signs 13 0xa097976576a4a064974390434072605273424031946043105096))).map Grid.toRows)
private def box17149_2_gram21_run32 : Option (Grid 12) := box17149_2_gram21_run32Rows.map Grid.ofRows
private theorem box17149_2_gram21_run32_eq : (box17149_2_gram21_run0.bind (run row17149Orientation.signs 13 0xa097976576a4a064974390434072605273424031946043105096)) = box17149_2_gram21_run32 := by decide +kernel

private theorem box17149_2_gram21_run : box17149_2_gram19_right.bind (run row17149Orientation.signs 45 0xa097976576a4a06497439043407260527342403194604310509670549783407260527342403143103210509674a5a5b470544072ba62a5626052509674a5a294b2547054a562946260524021214042965096a29594659265a564) = box17149_2_gram21_run32 :=
  run_from_eq row17149Orientation.signs 32 13 0xa097976576a4a06497439043407260527342403194604310509670549783407260527342403143103210509674a5a5b470544072ba62a5626052509674a5a294b2547054a562946260524021214042965096a29594659265a564 box17149_2_gram21_run0_eq (box17149_2_gram21_run32_eq)

def box17149_2_gram21 : Tree 12 := .close 45 0xa097976576a4a06497439043407260527342403194604310509670549783407260527342403143103210509674a5a5b470544072ba62a5626052509674a5a294b2547054a562946260524021214042965096a29594659265a564
private theorem box17149_2_gram21_checked : box17149_2_gram21.checkToFrom row17149Orientation.signs (fun _ => false) box17149_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box17149_2_gram21_run (by decide +kernel)

def box17149_2_gram19 : Tree 12 := .split 1 0x76a4 5 6 (130227029760590) box17149_2_gram20 box17149_2_gram21
private theorem box17149_2_gram19_checked : box17149_2_gram19.checkToFrom row17149Orientation.signs (fun _ => false) box17149_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box17149_2_gram19_run box17149_2_gram19_left_eq box17149_2_gram19_right_eq box17149_2_gram20_checked box17149_2_gram21_checked

private def box17149_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_2_gram18_right.bind (run row17149Orientation.signs 32 0x64a774a676a476427420704340727342403143107054407250424031431032107054407250424031431070544072403143107054407274a5a5b47054ba62a56274a5a294a5629465a294a564b2549452))).map Grid.toRows)
private def box17149_2_gram22_run0 : Option (Grid 12) := box17149_2_gram22_run0Rows.map Grid.ofRows
private theorem box17149_2_gram22_run0_eq : (box17149_2_gram18_right.bind (run row17149Orientation.signs 32 0x64a774a676a476427420704340727342403143107054407250424031431032107054407250424031431070544072403143107054407274a5a5b47054ba62a56274a5a294a5629465a294a564b2549452)) = box17149_2_gram22_run0 := by decide +kernel

private def box17149_2_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_2_gram22_run0.bind (run row17149Orientation.signs 8 0x64a774a676a476427420704340727342))).map Grid.toRows)
private def box17149_2_gram22_run32 : Option (Grid 12) := box17149_2_gram22_run32Rows.map Grid.ofRows
private theorem box17149_2_gram22_run32_eq : (box17149_2_gram22_run0.bind (run row17149Orientation.signs 8 0x64a774a676a476427420704340727342)) = box17149_2_gram22_run32 := by decide +kernel

private theorem box17149_2_gram22_run : box17149_2_gram18_right.bind (run row17149Orientation.signs 40 0x64a774a676a476427420704340727342403143107054407250424031431032107054407250424031431070544072403143107054407274a5a5b47054ba62a56274a5a294a5629465a294a564b2549452) = box17149_2_gram22_run32 :=
  run_from_eq row17149Orientation.signs 32 8 0x64a774a676a476427420704340727342403143107054407250424031431032107054407250424031431070544072403143107054407274a5a5b47054ba62a56274a5a294a5629465a294a564b2549452 box17149_2_gram22_run0_eq (box17149_2_gram22_run32_eq)

def box17149_2_gram22 : Tree 12 := .close 40 0x64a774a676a476427420704340727342403143107054407250424031431032107054407250424031431070544072403143107054407274a5a5b47054ba62a56274a5a294a5629465a294a564b2549452
private theorem box17149_2_gram22_checked : box17149_2_gram22.checkToFrom row17149Orientation.signs (fun _ => false) box17149_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box17149_2_gram22_run (by decide +kernel)

def box17149_2_gram18 : Tree 12 := .split 1 0x9265 4 5 (86682027774670) box17149_2_gram19 box17149_2_gram22
private theorem box17149_2_gram18_checked : box17149_2_gram18.checkToFrom row17149Orientation.signs (fun _ => false) box17149_2_gram17_left = true :=
  Tree.checkToFrom_split_eq box17149_2_gram18_run box17149_2_gram18_left_eq box17149_2_gram18_right_eq box17149_2_gram19_checked box17149_2_gram22_checked

private def box17149_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_2_gram17_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_2_gram23_run0 : Option (Grid 12) := box17149_2_gram23_run0Rows.map Grid.ofRows
private theorem box17149_2_gram23_run0_eq : (box17149_2_gram17_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_2_gram23_run0 := by decide +kernel

private theorem box17149_2_gram23_run : box17149_2_gram17_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_2_gram23_run0 :=
  box17149_2_gram23_run0_eq

def box17149_2_gram23 : Tree 12 := .close 1 0x6054
private theorem box17149_2_gram23_checked : box17149_2_gram23.checkToFrom row17149Orientation.signs (fun _ => false) box17149_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box17149_2_gram23_run (by decide +kernel)

def box17149_2_gram17 : Tree 12 := .split 2 0x50966542 5 6 (146486229832233) box17149_2_gram18 box17149_2_gram23
private theorem box17149_2_gram17_checked : box17149_2_gram17.checkToFrom row17149Orientation.signs (fun _ => false) box17149_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box17149_2_gram17_run box17149_2_gram17_left_eq box17149_2_gram17_right_eq box17149_2_gram18_checked box17149_2_gram23_checked

def box17149_2_gram3 : Tree 12 := .split 4 0x74a676a474a676a4 4 5 (63039195157742) box17149_2_gram4 box17149_2_gram17
private theorem box17149_2_gram3_checked : box17149_2_gram3.checkToFrom row17149Orientation.signs (fun _ => false) box17149_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box17149_2_gram3_run box17149_2_gram3_left_eq box17149_2_gram3_right_eq box17149_2_gram4_checked box17149_2_gram17_checked

def box17149_2_gram1 : Tree 12 := .split 10 0x74a676a474a676a474a676a474a676a474a676a4 5 6 (113967829688948) box17149_2_gram2 box17149_2_gram3
private theorem box17149_2_gram1_checked : box17149_2_gram1.checkToFrom row17149Orientation.signs (fun _ => false) box17149_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box17149_2_gram1_run box17149_2_gram1_left_eq box17149_2_gram1_right_eq box17149_2_gram2_checked box17149_2_gram3_checked

private def box17149_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_2_gram0_right.bind (run row17149Orientation.signs 25 0x742074a676a4407270424031431074a6706576a4407274a6706576a4506276426542659074a6509642b576a4765265425042))).map Grid.toRows)
private def box17149_2_gram24_run0 : Option (Grid 12) := box17149_2_gram24_run0Rows.map Grid.ofRows
private theorem box17149_2_gram24_run0_eq : (box17149_2_gram0_right.bind (run row17149Orientation.signs 25 0x742074a676a4407270424031431074a6706576a4407274a6706576a4506276426542659074a6509642b576a4765265425042)) = box17149_2_gram24_run0 := by decide +kernel

private theorem box17149_2_gram24_run : box17149_2_gram0_right.bind (run row17149Orientation.signs 25 0x742074a676a4407270424031431074a6706576a4407274a6706576a4506276426542659074a6509642b576a4765265425042) = box17149_2_gram24_run0 :=
  box17149_2_gram24_run0_eq

def box17149_2_gram24 : Tree 12 := .close 25 0x742074a676a4407270424031431074a6706576a4407274a6706576a4506276426542659074a6509642b576a4765265425042
private theorem box17149_2_gram24_checked : box17149_2_gram24.checkToFrom row17149Orientation.signs (fun _ => false) box17149_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box17149_2_gram24_run (by decide +kernel)

def box17149_2_gram0 : Tree 12 := .split 10 0x74a676a44021214074a676a474a6a096764298a1 4 5 (110324860391599) box17149_2_gram1 box17149_2_gram24
private theorem box17149_2_gram0_checked : box17149_2_gram0.checkToFrom row17149Orientation.signs (fun _ => false) box17149_2_start = true :=
  Tree.checkToFrom_split_eq box17149_2_gram0_run box17149_2_gram0_left_eq box17149_2_gram0_right_eq box17149_2_gram1_checked box17149_2_gram24_checked

def box17149_2 : CoherenceTree 12 := .box box17149_2_gram0

theorem box17149_2_checked : box17149_2.withAngles row17149Pattern row17149Orientation.signs row17149Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17149Pattern) (s := row17149Orientation.signs) (cuts := row17149Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box17149_2_gram0)
    box17149_2_start_eq box17149_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

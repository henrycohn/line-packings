module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17149 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17149_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17149Pattern row17149Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box17149_6_start : Option (Grid 12) := box17149_6_startRows.map Grid.ofRows
private theorem box17149_6_start_eq : (some (angleStart row17149Pattern row17149Cuts (206004498580110, 206373934487043))) = box17149_6_start := by decide +kernel

private def box17149_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_start.bind (run row17149Orientation.signs 6 0x402121404021a09676426590))).map Grid.toRows)
private def box17149_6_gram0_run0 : Option (Grid 12) := box17149_6_gram0_run0Rows.map Grid.ofRows
private theorem box17149_6_gram0_run0_eq : (box17149_6_start.bind (run row17149Orientation.signs 6 0x402121404021a09676426590)) = box17149_6_gram0_run0 := by decide +kernel

private theorem box17149_6_gram0_run : box17149_6_start.bind (run row17149Orientation.signs 6 0x402121404021a09676426590) = box17149_6_gram0_run0 :=
  box17149_6_gram0_run0_eq

private def box17149_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_6_gram0_run0 0 0 4 5 (113219021286510) false).map Grid.toRows)
private def box17149_6_gram0_left : Option (Grid 12) := box17149_6_gram0_leftRows.map Grid.ofRows
private theorem box17149_6_gram0_left_eq : splitChild? row17149Orientation.signs box17149_6_gram0_run0 0 0 4 5 (113219021286510) false = box17149_6_gram0_left := by decide +kernel

private def box17149_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_6_gram0_run0 0 0 4 5 (113219021286510) true).map Grid.toRows)
private def box17149_6_gram0_right : Option (Grid 12) := box17149_6_gram0_rightRows.map Grid.ofRows
private theorem box17149_6_gram0_right_eq : splitChild? row17149Orientation.signs box17149_6_gram0_run0 0 0 4 5 (113219021286510) true = box17149_6_gram0_right := by decide +kernel

private def box17149_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram0_left.bind (run row17149Orientation.signs 17 0x74a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a474a6))).map Grid.toRows)
private def box17149_6_gram1_run0 : Option (Grid 12) := box17149_6_gram1_run0Rows.map Grid.ofRows
private theorem box17149_6_gram1_run0_eq : (box17149_6_gram0_left.bind (run row17149Orientation.signs 17 0x74a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a474a6)) = box17149_6_gram1_run0 := by decide +kernel

private theorem box17149_6_gram1_run : box17149_6_gram0_left.bind (run row17149Orientation.signs 17 0x74a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a474a6) = box17149_6_gram1_run0 :=
  box17149_6_gram1_run0_eq

private def box17149_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_6_gram1_run0 0 0 5 6 (118102107965448) false).map Grid.toRows)
private def box17149_6_gram1_left : Option (Grid 12) := box17149_6_gram1_leftRows.map Grid.ofRows
private theorem box17149_6_gram1_left_eq : splitChild? row17149Orientation.signs box17149_6_gram1_run0 0 0 5 6 (118102107965448) false = box17149_6_gram1_left := by decide +kernel

private def box17149_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_6_gram1_run0 0 0 5 6 (118102107965448) true).map Grid.toRows)
private def box17149_6_gram1_right : Option (Grid 12) := box17149_6_gram1_rightRows.map Grid.ofRows
private theorem box17149_6_gram1_right_eq : splitChild? row17149Orientation.signs box17149_6_gram1_run0 0 0 5 6 (118102107965448) true = box17149_6_gram1_right := by decide +kernel

private def box17149_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram1_left.bind (run row17149Orientation.signs 32 0x90766075976576a49743507297627562704240316590946094307430431074a65096507676a46072407275627342704240316590431074a6507676a4407240313290431074a69265706576a44072659074a65096706576a450627652))).map Grid.toRows)
private def box17149_6_gram2_run0 : Option (Grid 12) := box17149_6_gram2_run0Rows.map Grid.ofRows
private theorem box17149_6_gram2_run0_eq : (box17149_6_gram1_left.bind (run row17149Orientation.signs 32 0x90766075976576a49743507297627562704240316590946094307430431074a65096507676a46072407275627342704240316590431074a6507676a4407240313290431074a69265706576a44072659074a65096706576a450627652)) = box17149_6_gram2_run0 := by decide +kernel

private def box17149_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram2_run0.bind (run row17149Orientation.signs 14 0x90766075976576a49743507297627562704240316590946094307430))).map Grid.toRows)
private def box17149_6_gram2_run32 : Option (Grid 12) := box17149_6_gram2_run32Rows.map Grid.ofRows
private theorem box17149_6_gram2_run32_eq : (box17149_6_gram2_run0.bind (run row17149Orientation.signs 14 0x90766075976576a49743507297627562704240316590946094307430)) = box17149_6_gram2_run32 := by decide +kernel

private theorem box17149_6_gram2_run : box17149_6_gram1_left.bind (run row17149Orientation.signs 46 0x90766075976576a49743507297627562704240316590946094307430431074a65096507676a46072407275627342704240316590431074a6507676a4407240313290431074a69265706576a44072659074a65096706576a450627652) = box17149_6_gram2_run32 :=
  run_from_eq row17149Orientation.signs 32 14 0x90766075976576a49743507297627562704240316590946094307430431074a65096507676a46072407275627342704240316590431074a6507676a4407240313290431074a69265706576a44072659074a65096706576a450627652 box17149_6_gram2_run0_eq (box17149_6_gram2_run32_eq)

def box17149_6_gram2 : Tree 12 := .close 46 0x90766075976576a49743507297627562704240316590946094307430431074a65096507676a46072407275627342704240316590431074a6507676a4407240313290431074a69265706576a44072659074a65096706576a450627652
private theorem box17149_6_gram2_checked : box17149_6_gram2.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box17149_6_gram2_run (by decide +kernel)

private theorem box17149_6_gram3_run : box17149_6_gram1_right.bind (run row17149Orientation.signs 0 0x0) = box17149_6_gram1_right :=
  run_from_zero row17149Orientation.signs 0 box17149_6_gram1_right

private def box17149_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_6_gram1_right 0 0 4 5 (66641564686244) false).map Grid.toRows)
private def box17149_6_gram3_left : Option (Grid 12) := box17149_6_gram3_leftRows.map Grid.ofRows
private theorem box17149_6_gram3_left_eq : splitChild? row17149Orientation.signs box17149_6_gram1_right 0 0 4 5 (66641564686244) false = box17149_6_gram3_left := by decide +kernel

private def box17149_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_6_gram1_right 0 0 4 5 (66641564686244) true).map Grid.toRows)
private def box17149_6_gram3_right : Option (Grid 12) := box17149_6_gram3_rightRows.map Grid.ofRows
private theorem box17149_6_gram3_right_eq : splitChild? row17149Orientation.signs box17149_6_gram1_right 0 0 4 5 (66641564686244) true = box17149_6_gram3_right := by decide +kernel

private theorem box17149_6_gram4_run : box17149_6_gram3_left.bind (run row17149Orientation.signs 0 0x0) = box17149_6_gram3_left :=
  run_from_zero row17149Orientation.signs 0 box17149_6_gram3_left

private def box17149_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_6_gram3_left 0 0 5 6 (162238021226245) false).map Grid.toRows)
private def box17149_6_gram4_left : Option (Grid 12) := box17149_6_gram4_leftRows.map Grid.ofRows
private theorem box17149_6_gram4_left_eq : splitChild? row17149Orientation.signs box17149_6_gram3_left 0 0 5 6 (162238021226245) false = box17149_6_gram4_left := by decide +kernel

private def box17149_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_6_gram3_left 0 0 5 6 (162238021226245) true).map Grid.toRows)
private def box17149_6_gram4_right : Option (Grid 12) := box17149_6_gram4_rightRows.map Grid.ofRows
private theorem box17149_6_gram4_right_eq : splitChild? row17149Orientation.signs box17149_6_gram3_left 0 0 5 6 (162238021226245) true = box17149_6_gram4_right := by decide +kernel

private theorem box17149_6_gram5_run : box17149_6_gram4_left.bind (run row17149Orientation.signs 0 0x0) = box17149_6_gram4_left :=
  run_from_zero row17149Orientation.signs 0 box17149_6_gram4_left

private def box17149_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_6_gram4_left 0 0 4 5 (43352836386111) false).map Grid.toRows)
private def box17149_6_gram5_left : Option (Grid 12) := box17149_6_gram5_leftRows.map Grid.ofRows
private theorem box17149_6_gram5_left_eq : splitChild? row17149Orientation.signs box17149_6_gram4_left 0 0 4 5 (43352836386111) false = box17149_6_gram5_left := by decide +kernel

private def box17149_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_6_gram4_left 0 0 4 5 (43352836386111) true).map Grid.toRows)
private def box17149_6_gram5_right : Option (Grid 12) := box17149_6_gram5_rightRows.map Grid.ofRows
private theorem box17149_6_gram5_right_eq : splitChild? row17149Orientation.signs box17149_6_gram4_left 0 0 4 5 (43352836386111) true = box17149_6_gram5_right := by decide +kernel

private theorem box17149_6_gram6_run : box17149_6_gram5_left.bind (run row17149Orientation.signs 0 0x0) = box17149_6_gram5_left :=
  run_from_zero row17149Orientation.signs 0 box17149_6_gram5_left

private def box17149_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_6_gram5_left 0 0 5 6 (140170064595846) false).map Grid.toRows)
private def box17149_6_gram6_left : Option (Grid 12) := box17149_6_gram6_leftRows.map Grid.ofRows
private theorem box17149_6_gram6_left_eq : splitChild? row17149Orientation.signs box17149_6_gram5_left 0 0 5 6 (140170064595846) false = box17149_6_gram6_left := by decide +kernel

private def box17149_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_6_gram5_left 0 0 5 6 (140170064595846) true).map Grid.toRows)
private def box17149_6_gram6_right : Option (Grid 12) := box17149_6_gram6_rightRows.map Grid.ofRows
private theorem box17149_6_gram6_right_eq : splitChild? row17149Orientation.signs box17149_6_gram5_left 0 0 5 6 (140170064595846) true = box17149_6_gram6_right := by decide +kernel

private def box17149_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram6_left.bind (run row17149Orientation.signs 30 0x70424031431074a642a6a27676a47654705440724031431074a6706576a476544072754274a676a5706576a4a564a56274a6a2965096926550627652))).map Grid.toRows)
private def box17149_6_gram7_run0 : Option (Grid 12) := box17149_6_gram7_run0Rows.map Grid.ofRows
private theorem box17149_6_gram7_run0_eq : (box17149_6_gram6_left.bind (run row17149Orientation.signs 30 0x70424031431074a642a6a27676a47654705440724031431074a6706576a476544072754274a676a5706576a4a564a56274a6a2965096926550627652)) = box17149_6_gram7_run0 := by decide +kernel

private theorem box17149_6_gram7_run : box17149_6_gram6_left.bind (run row17149Orientation.signs 30 0x70424031431074a642a6a27676a47654705440724031431074a6706576a476544072754274a676a5706576a4a564a56274a6a2965096926550627652) = box17149_6_gram7_run0 :=
  box17149_6_gram7_run0_eq

def box17149_6_gram7 : Tree 12 := .close 30 0x70424031431074a642a6a27676a47654705440724031431074a6706576a476544072754274a676a5706576a4a564a56274a6a2965096926550627652
private theorem box17149_6_gram7_checked : box17149_6_gram7.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box17149_6_gram7_run (by decide +kernel)

private def box17149_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram6_right.bind (run row17149Orientation.signs 32 0xa542a571a2712140713051204287a276507674a571a576a4a5627642754270428432a281827140312140713074204310327471547342514270424031214071304310321051a9705491434072403194602140431074a570544072a562754250424031431074a5a25470544072a5627542514274a5a2547054a5627542509674a5a254a5626052a29650969265a564))).map Grid.toRows)
private def box17149_6_gram8_run0 : Option (Grid 12) := box17149_6_gram8_run0Rows.map Grid.ofRows
private theorem box17149_6_gram8_run0_eq : (box17149_6_gram6_right.bind (run row17149Orientation.signs 32 0xa542a571a2712140713051204287a276507674a571a576a4a5627642754270428432a281827140312140713074204310327471547342514270424031214071304310321051a9705491434072403194602140431074a570544072a562754250424031431074a5a25470544072a5627542514274a5a2547054a5627542509674a5a254a5626052a29650969265a564)) = box17149_6_gram8_run0 := by decide +kernel

private def box17149_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram8_run0.bind (run row17149Orientation.signs 32 0xa542a571a2712140713051204287a276507674a571a576a4a5627642754270428432a281827140312140713074204310327471547342514270424031214071304310321051a97054914340724031))).map Grid.toRows)
private def box17149_6_gram8_run32 : Option (Grid 12) := box17149_6_gram8_run32Rows.map Grid.ofRows
private theorem box17149_6_gram8_run32_eq : (box17149_6_gram8_run0.bind (run row17149Orientation.signs 32 0xa542a571a2712140713051204287a276507674a571a576a4a5627642754270428432a281827140312140713074204310327471547342514270424031214071304310321051a97054914340724031)) = box17149_6_gram8_run32 := by decide +kernel

private def box17149_6_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram8_run32.bind (run row17149Orientation.signs 7 0xa542a571a2712140713051204287))).map Grid.toRows)
private def box17149_6_gram8_run64 : Option (Grid 12) := box17149_6_gram8_run64Rows.map Grid.ofRows
private theorem box17149_6_gram8_run64_eq : (box17149_6_gram8_run32.bind (run row17149Orientation.signs 7 0xa542a571a2712140713051204287)) = box17149_6_gram8_run64 := by decide +kernel

private theorem box17149_6_gram8_run : box17149_6_gram6_right.bind (run row17149Orientation.signs 71 0xa542a571a2712140713051204287a276507674a571a576a4a5627642754270428432a281827140312140713074204310327471547342514270424031214071304310321051a9705491434072403194602140431074a570544072a562754250424031431074a5a25470544072a5627542514274a5a2547054a5627542509674a5a254a5626052a29650969265a564) = box17149_6_gram8_run64 :=
  run_from_eq row17149Orientation.signs 32 39 0xa542a571a2712140713051204287a276507674a571a576a4a5627642754270428432a281827140312140713074204310327471547342514270424031214071304310321051a9705491434072403194602140431074a570544072a562754250424031431074a5a25470544072a5627542514274a5a2547054a5627542509674a5a254a5626052a29650969265a564 box17149_6_gram8_run0_eq (run_from_eq row17149Orientation.signs 32 7 0xa542a571a2712140713051204287a276507674a571a576a4a5627642754270428432a281827140312140713074204310327471547342514270424031214071304310321051a97054914340724031 box17149_6_gram8_run32_eq (box17149_6_gram8_run64_eq))

def box17149_6_gram8 : Tree 12 := .close 71 0xa542a571a2712140713051204287a276507674a571a576a4a5627642754270428432a281827140312140713074204310327471547342514270424031214071304310321051a9705491434072403194602140431074a570544072a562754250424031431074a5a25470544072a5627542514274a5a2547054a5627542509674a5a254a5626052a29650969265a564
private theorem box17149_6_gram8_checked : box17149_6_gram8.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box17149_6_gram8_run (by decide +kernel)

def box17149_6_gram6 : Tree 12 := .split 0 0x0 5 6 (140170064595846) box17149_6_gram7 box17149_6_gram8
private theorem box17149_6_gram6_checked : box17149_6_gram6.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box17149_6_gram6_run box17149_6_gram6_left_eq box17149_6_gram6_right_eq box17149_6_gram7_checked box17149_6_gram8_checked

private theorem box17149_6_gram9_run : box17149_6_gram5_right.bind (run row17149Orientation.signs 0 0x0) = box17149_6_gram5_right :=
  run_from_zero row17149Orientation.signs 0 box17149_6_gram5_right

private def box17149_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_6_gram5_right 0 0 5 6 (140170064595846) false).map Grid.toRows)
private def box17149_6_gram9_left : Option (Grid 12) := box17149_6_gram9_leftRows.map Grid.ofRows
private theorem box17149_6_gram9_left_eq : splitChild? row17149Orientation.signs box17149_6_gram5_right 0 0 5 6 (140170064595846) false = box17149_6_gram9_left := by decide +kernel

private def box17149_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_6_gram5_right 0 0 5 6 (140170064595846) true).map Grid.toRows)
private def box17149_6_gram9_right : Option (Grid 12) := box17149_6_gram9_rightRows.map Grid.ofRows
private theorem box17149_6_gram9_right_eq : splitChild? row17149Orientation.signs box17149_6_gram5_right 0 0 5 6 (140170064595846) true = box17149_6_gram9_right := by decide +kernel

private def box17149_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram9_left.bind (run row17149Orientation.signs 32 0x705440724031431074a676a471a4705440724031431074a676a440724031431074a6706576a44031431074a676a4407274a6706576a474a65096926550627652))).map Grid.toRows)
private def box17149_6_gram10_run0 : Option (Grid 12) := box17149_6_gram10_run0Rows.map Grid.ofRows
private theorem box17149_6_gram10_run0_eq : (box17149_6_gram9_left.bind (run row17149Orientation.signs 32 0x705440724031431074a676a471a4705440724031431074a676a440724031431074a6706576a44031431074a676a4407274a6706576a474a65096926550627652)) = box17149_6_gram10_run0 := by decide +kernel

private theorem box17149_6_gram10_run : box17149_6_gram9_left.bind (run row17149Orientation.signs 32 0x705440724031431074a676a471a4705440724031431074a676a440724031431074a6706576a44031431074a676a4407274a6706576a474a65096926550627652) = box17149_6_gram10_run0 :=
  box17149_6_gram10_run0_eq

private def box17149_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_6_gram10_run0 0 0 4 5 (54997200536177) false).map Grid.toRows)
private def box17149_6_gram10_left : Option (Grid 12) := box17149_6_gram10_leftRows.map Grid.ofRows
private theorem box17149_6_gram10_left_eq : splitChild? row17149Orientation.signs box17149_6_gram10_run0 0 0 4 5 (54997200536177) false = box17149_6_gram10_left := by decide +kernel

private def box17149_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_6_gram10_run0 0 0 4 5 (54997200536177) true).map Grid.toRows)
private def box17149_6_gram10_right : Option (Grid 12) := box17149_6_gram10_rightRows.map Grid.ofRows
private theorem box17149_6_gram10_right_eq : splitChild? row17149Orientation.signs box17149_6_gram10_run0 0 0 4 5 (54997200536177) true = box17149_6_gram10_right := by decide +kernel

private def box17149_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram10_left.bind (run row17149Orientation.signs 31 0x74a676a44072403143104031431074a6a27676a440724031431074a676a440724031431074a676a440724031431074a676a4705440729452504240314310))).map Grid.toRows)
private def box17149_6_gram11_run0 : Option (Grid 12) := box17149_6_gram11_run0Rows.map Grid.ofRows
private theorem box17149_6_gram11_run0_eq : (box17149_6_gram10_left.bind (run row17149Orientation.signs 31 0x74a676a44072403143104031431074a6a27676a440724031431074a676a440724031431074a676a440724031431074a676a4705440729452504240314310)) = box17149_6_gram11_run0 := by decide +kernel

private theorem box17149_6_gram11_run : box17149_6_gram10_left.bind (run row17149Orientation.signs 31 0x74a676a44072403143104031431074a6a27676a440724031431074a676a440724031431074a676a440724031431074a676a4705440729452504240314310) = box17149_6_gram11_run0 :=
  box17149_6_gram11_run0_eq

private def box17149_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_6_gram11_run0 0 0 5 6 (129136086280647) false).map Grid.toRows)
private def box17149_6_gram11_left : Option (Grid 12) := box17149_6_gram11_leftRows.map Grid.ofRows
private theorem box17149_6_gram11_left_eq : splitChild? row17149Orientation.signs box17149_6_gram11_run0 0 0 5 6 (129136086280647) false = box17149_6_gram11_left := by decide +kernel

private def box17149_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_6_gram11_run0 0 0 5 6 (129136086280647) true).map Grid.toRows)
private def box17149_6_gram11_right : Option (Grid 12) := box17149_6_gram11_rightRows.map Grid.ofRows
private theorem box17149_6_gram11_right_eq : splitChild? row17149Orientation.signs box17149_6_gram11_run0 0 0 5 6 (129136086280647) true = box17149_6_gram11_right := by decide +kernel

private def box17149_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram11_left.bind (run row17149Orientation.signs 9 0xa67476547420429674a594659265a564a562))).map Grid.toRows)
private def box17149_6_gram12_run0 : Option (Grid 12) := box17149_6_gram12_run0Rows.map Grid.ofRows
private theorem box17149_6_gram12_run0_eq : (box17149_6_gram11_left.bind (run row17149Orientation.signs 9 0xa67476547420429674a594659265a564a562)) = box17149_6_gram12_run0 := by decide +kernel

private theorem box17149_6_gram12_run : box17149_6_gram11_left.bind (run row17149Orientation.signs 9 0xa67476547420429674a594659265a564a562) = box17149_6_gram12_run0 :=
  box17149_6_gram12_run0_eq

def box17149_6_gram12 : Tree 12 := .close 9 0xa67476547420429674a594659265a564a562
private theorem box17149_6_gram12_checked : box17149_6_gram12.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box17149_6_gram12_run (by decide +kernel)

private def box17149_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram11_right.bind (run row17149Orientation.signs 26 0x437073407310431074a676a47654715440727042403171307420431076a574a54265a5644072a562734251424031214043103210))).map Grid.toRows)
private def box17149_6_gram13_run0 : Option (Grid 12) := box17149_6_gram13_run0Rows.map Grid.ofRows
private theorem box17149_6_gram13_run0_eq : (box17149_6_gram11_right.bind (run row17149Orientation.signs 26 0x437073407310431074a676a47654715440727042403171307420431076a574a54265a5644072a562734251424031214043103210)) = box17149_6_gram13_run0 := by decide +kernel

private theorem box17149_6_gram13_run : box17149_6_gram11_right.bind (run row17149Orientation.signs 26 0x437073407310431074a676a47654715440727042403171307420431076a574a54265a5644072a562734251424031214043103210) = box17149_6_gram13_run0 :=
  box17149_6_gram13_run0_eq

def box17149_6_gram13 : Tree 12 := .close 26 0x437073407310431074a676a47654715440727042403171307420431076a574a54265a5644072a562734251424031214043103210
private theorem box17149_6_gram13_checked : box17149_6_gram13.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box17149_6_gram13_run (by decide +kernel)

def box17149_6_gram11 : Tree 12 := .split 31 0x74a676a44072403143104031431074a6a27676a440724031431074a676a440724031431074a676a440724031431074a676a4705440729452504240314310 5 6 (129136086280647) box17149_6_gram12 box17149_6_gram13
private theorem box17149_6_gram11_checked : box17149_6_gram11.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box17149_6_gram11_run box17149_6_gram11_left_eq box17149_6_gram11_right_eq box17149_6_gram12_checked box17149_6_gram13_checked

private def box17149_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram10_right.bind (run row17149Orientation.signs 20 0x74a6a27676a440724031431074a676a440724031431074a6407276a4705450424031431074a676a4))).map Grid.toRows)
private def box17149_6_gram14_run0 : Option (Grid 12) := box17149_6_gram14_run0Rows.map Grid.ofRows
private theorem box17149_6_gram14_run0_eq : (box17149_6_gram10_right.bind (run row17149Orientation.signs 20 0x74a6a27676a440724031431074a676a440724031431074a6407276a4705450424031431074a676a4)) = box17149_6_gram14_run0 := by decide +kernel

private theorem box17149_6_gram14_run : box17149_6_gram10_right.bind (run row17149Orientation.signs 20 0x74a6a27676a440724031431074a676a440724031431074a6407276a4705450424031431074a676a4) = box17149_6_gram14_run0 :=
  box17149_6_gram14_run0_eq

private def box17149_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_6_gram14_run0 0 0 5 6 (129136086280647) false).map Grid.toRows)
private def box17149_6_gram14_left : Option (Grid 12) := box17149_6_gram14_leftRows.map Grid.ofRows
private theorem box17149_6_gram14_left_eq : splitChild? row17149Orientation.signs box17149_6_gram14_run0 0 0 5 6 (129136086280647) false = box17149_6_gram14_left := by decide +kernel

private def box17149_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_6_gram14_run0 0 0 5 6 (129136086280647) true).map Grid.toRows)
private def box17149_6_gram14_right : Option (Grid 12) := box17149_6_gram14_rightRows.map Grid.ofRows
private theorem box17149_6_gram14_right_eq : splitChild? row17149Orientation.signs box17149_6_gram14_run0 0 0 5 6 (129136086280647) true = box17149_6_gram14_right := by decide +kernel

private def box17149_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram14_left.bind (run row17149Orientation.signs 32 0x427174517540514021407130512074a64296507671a59465706576a4a56471544072a56294527642754251425042403121407420431074a6926542654072506276527342403143103210))).map Grid.toRows)
private def box17149_6_gram15_run0 : Option (Grid 12) := box17149_6_gram15_run0Rows.map Grid.ofRows
private theorem box17149_6_gram15_run0_eq : (box17149_6_gram14_left.bind (run row17149Orientation.signs 32 0x427174517540514021407130512074a64296507671a59465706576a4a56471544072a56294527642754251425042403121407420431074a6926542654072506276527342403143103210)) = box17149_6_gram15_run0 := by decide +kernel

private def box17149_6_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram15_run0.bind (run row17149Orientation.signs 5 0x42717451754051402140))).map Grid.toRows)
private def box17149_6_gram15_run32 : Option (Grid 12) := box17149_6_gram15_run32Rows.map Grid.ofRows
private theorem box17149_6_gram15_run32_eq : (box17149_6_gram15_run0.bind (run row17149Orientation.signs 5 0x42717451754051402140)) = box17149_6_gram15_run32 := by decide +kernel

private theorem box17149_6_gram15_run : box17149_6_gram14_left.bind (run row17149Orientation.signs 37 0x427174517540514021407130512074a64296507671a59465706576a4a56471544072a56294527642754251425042403121407420431074a6926542654072506276527342403143103210) = box17149_6_gram15_run32 :=
  run_from_eq row17149Orientation.signs 32 5 0x427174517540514021407130512074a64296507671a59465706576a4a56471544072a56294527642754251425042403121407420431074a6926542654072506276527342403143103210 box17149_6_gram15_run0_eq (box17149_6_gram15_run32_eq)

def box17149_6_gram15 : Tree 12 := .close 37 0x427174517540514021407130512074a64296507671a59465706576a4a56471544072a56294527642754251425042403121407420431074a6926542654072506276527342403143103210
private theorem box17149_6_gram15_checked : box17149_6_gram15.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box17149_6_gram15_run (by decide +kernel)

private def box17149_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram14_right.bind (run row17149Orientation.signs 32 0x70424271214074307130731074a571a5a5b44072ba62a562734251427042403121404310321074a5b254a25470544072a5625042429674a5a29594659265a564a562))).map Grid.toRows)
private def box17149_6_gram16_run0 : Option (Grid 12) := box17149_6_gram16_run0Rows.map Grid.ofRows
private theorem box17149_6_gram16_run0_eq : (box17149_6_gram14_right.bind (run row17149Orientation.signs 32 0x70424271214074307130731074a571a5a5b44072ba62a562734251427042403121404310321074a5b254a25470544072a5625042429674a5a29594659265a564a562)) = box17149_6_gram16_run0 := by decide +kernel

private def box17149_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram16_run0.bind (run row17149Orientation.signs 1 0x7042))).map Grid.toRows)
private def box17149_6_gram16_run32 : Option (Grid 12) := box17149_6_gram16_run32Rows.map Grid.ofRows
private theorem box17149_6_gram16_run32_eq : (box17149_6_gram16_run0.bind (run row17149Orientation.signs 1 0x7042)) = box17149_6_gram16_run32 := by decide +kernel

private theorem box17149_6_gram16_run : box17149_6_gram14_right.bind (run row17149Orientation.signs 33 0x70424271214074307130731074a571a5a5b44072ba62a562734251427042403121404310321074a5b254a25470544072a5625042429674a5a29594659265a564a562) = box17149_6_gram16_run32 :=
  run_from_eq row17149Orientation.signs 32 1 0x70424271214074307130731074a571a5a5b44072ba62a562734251427042403121404310321074a5b254a25470544072a5625042429674a5a29594659265a564a562 box17149_6_gram16_run0_eq (box17149_6_gram16_run32_eq)

def box17149_6_gram16 : Tree 12 := .close 33 0x70424271214074307130731074a571a5a5b44072ba62a562734251427042403121404310321074a5b254a25470544072a5625042429674a5a29594659265a564a562
private theorem box17149_6_gram16_checked : box17149_6_gram16.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box17149_6_gram16_run (by decide +kernel)

def box17149_6_gram14 : Tree 12 := .split 20 0x74a6a27676a440724031431074a676a440724031431074a6407276a4705450424031431074a676a4 5 6 (129136086280647) box17149_6_gram15 box17149_6_gram16
private theorem box17149_6_gram14_checked : box17149_6_gram14.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box17149_6_gram14_run box17149_6_gram14_left_eq box17149_6_gram14_right_eq box17149_6_gram15_checked box17149_6_gram16_checked

def box17149_6_gram10 : Tree 12 := .split 32 0x705440724031431074a676a471a4705440724031431074a676a440724031431074a6706576a44031431074a676a4407274a6706576a474a65096926550627652 4 5 (54997200536177) box17149_6_gram11 box17149_6_gram14
private theorem box17149_6_gram10_checked : box17149_6_gram10.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box17149_6_gram10_run box17149_6_gram10_left_eq box17149_6_gram10_right_eq box17149_6_gram11_checked box17149_6_gram14_checked

private def box17149_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram9_right.bind (run row17149Orientation.signs 32 0x509674a5a064a0724072a56260524031a2604310509674a5a0647054a072a5626052734250424031a26043105096a064a072407260524031431032105096a0947054407260525042403194604310509670544072605250424031431050967054407260525042403143105096705440726052403143105096705440726052403143105096705440726052509670546052509674a5a5626052a296509694659265a564))).map Grid.toRows)
private def box17149_6_gram17_run0 : Option (Grid 12) := box17149_6_gram17_run0Rows.map Grid.ofRows
private theorem box17149_6_gram17_run0_eq : (box17149_6_gram9_right.bind (run row17149Orientation.signs 32 0x509674a5a064a0724072a56260524031a2604310509674a5a0647054a072a5626052734250424031a26043105096a064a072407260524031431032105096a0947054407260525042403194604310509670544072605250424031431050967054407260525042403143105096705440726052403143105096705440726052403143105096705440726052509670546052509674a5a5626052a296509694659265a564)) = box17149_6_gram17_run0 := by decide +kernel

private def box17149_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram17_run0.bind (run row17149Orientation.signs 32 0x509674a5a064a0724072a56260524031a2604310509674a5a0647054a072a5626052734250424031a26043105096a064a072407260524031431032105096a09470544072605250424031946043105096705440726052504240314310509670544072))).map Grid.toRows)
private def box17149_6_gram17_run32 : Option (Grid 12) := box17149_6_gram17_run32Rows.map Grid.ofRows
private theorem box17149_6_gram17_run32_eq : (box17149_6_gram17_run0.bind (run row17149Orientation.signs 32 0x509674a5a064a0724072a56260524031a2604310509674a5a0647054a072a5626052734250424031a26043105096a064a072407260524031431032105096a09470544072605250424031946043105096705440726052504240314310509670544072)) = box17149_6_gram17_run32 := by decide +kernel

private def box17149_6_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram17_run32.bind (run row17149Orientation.signs 17 0x509674a5a064a0724072a56260524031a2604310509674a5a0647054a072a5626052))).map Grid.toRows)
private def box17149_6_gram17_run64 : Option (Grid 12) := box17149_6_gram17_run64Rows.map Grid.ofRows
private theorem box17149_6_gram17_run64_eq : (box17149_6_gram17_run32.bind (run row17149Orientation.signs 17 0x509674a5a064a0724072a56260524031a2604310509674a5a0647054a072a5626052)) = box17149_6_gram17_run64 := by decide +kernel

private theorem box17149_6_gram17_run : box17149_6_gram9_right.bind (run row17149Orientation.signs 81 0x509674a5a064a0724072a56260524031a2604310509674a5a0647054a072a5626052734250424031a26043105096a064a072407260524031431032105096a0947054407260525042403194604310509670544072605250424031431050967054407260525042403143105096705440726052403143105096705440726052403143105096705440726052509670546052509674a5a5626052a296509694659265a564) = box17149_6_gram17_run64 :=
  run_from_eq row17149Orientation.signs 32 49 0x509674a5a064a0724072a56260524031a2604310509674a5a0647054a072a5626052734250424031a26043105096a064a072407260524031431032105096a0947054407260525042403194604310509670544072605250424031431050967054407260525042403143105096705440726052403143105096705440726052403143105096705440726052509670546052509674a5a5626052a296509694659265a564 box17149_6_gram17_run0_eq (run_from_eq row17149Orientation.signs 32 17 0x509674a5a064a0724072a56260524031a2604310509674a5a0647054a072a5626052734250424031a26043105096a064a072407260524031431032105096a09470544072605250424031946043105096705440726052504240314310509670544072 box17149_6_gram17_run32_eq (box17149_6_gram17_run64_eq))

private def box17149_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_6_gram17_run64 0 0 4 5 (54997200536177) false).map Grid.toRows)
private def box17149_6_gram17_left : Option (Grid 12) := box17149_6_gram17_leftRows.map Grid.ofRows
private theorem box17149_6_gram17_left_eq : splitChild? row17149Orientation.signs box17149_6_gram17_run64 0 0 4 5 (54997200536177) false = box17149_6_gram17_left := by decide +kernel

private def box17149_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_6_gram17_run64 0 0 4 5 (54997200536177) true).map Grid.toRows)
private def box17149_6_gram17_right : Option (Grid 12) := box17149_6_gram17_rightRows.map Grid.ofRows
private theorem box17149_6_gram17_right_eq : splitChild? row17149Orientation.signs box17149_6_gram17_run64 0 0 4 5 (54997200536177) true = box17149_6_gram17_right := by decide +kernel

private def box17149_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram17_left.bind (run row17149Orientation.signs 32 0x2075706576a475a465a4a5745074407275427042504275a1a57140315140743071307310431051a974a571a5a56491434072a5625142704250424031a2602140713074204310))).map Grid.toRows)
private def box17149_6_gram18_run0 : Option (Grid 12) := box17149_6_gram18_run0Rows.map Grid.ofRows
private theorem box17149_6_gram18_run0_eq : (box17149_6_gram17_left.bind (run row17149Orientation.signs 32 0x2075706576a475a465a4a5745074407275427042504275a1a57140315140743071307310431051a974a571a5a56491434072a5625142704250424031a2602140713074204310)) = box17149_6_gram18_run0 := by decide +kernel

private def box17149_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram18_run0.bind (run row17149Orientation.signs 3 0x2075706576a4))).map Grid.toRows)
private def box17149_6_gram18_run32 : Option (Grid 12) := box17149_6_gram18_run32Rows.map Grid.ofRows
private theorem box17149_6_gram18_run32_eq : (box17149_6_gram18_run0.bind (run row17149Orientation.signs 3 0x2075706576a4)) = box17149_6_gram18_run32 := by decide +kernel

private theorem box17149_6_gram18_run : box17149_6_gram17_left.bind (run row17149Orientation.signs 35 0x2075706576a475a465a4a5745074407275427042504275a1a57140315140743071307310431051a974a571a5a56491434072a5625142704250424031a2602140713074204310) = box17149_6_gram18_run32 :=
  run_from_eq row17149Orientation.signs 32 3 0x2075706576a475a465a4a5745074407275427042504275a1a57140315140743071307310431051a974a571a5a56491434072a5625142704250424031a2602140713074204310 box17149_6_gram18_run0_eq (box17149_6_gram18_run32_eq)

def box17149_6_gram18 : Tree 12 := .close 35 0x2075706576a475a465a4a5745074407275427042504275a1a57140315140743071307310431051a974a571a5a56491434072a5625142704250424031a2602140713074204310
private theorem box17149_6_gram18_checked : box17149_6_gram18.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box17149_6_gram18_run (by decide +kernel)

private def box17149_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram17_right.bind (run row17149Orientation.signs 25 0x7052504275a1a5714031514071307310431051a950a771a5a564a0644072a56260525142704250424031a260214071304310))).map Grid.toRows)
private def box17149_6_gram19_run0 : Option (Grid 12) := box17149_6_gram19_run0Rows.map Grid.ofRows
private theorem box17149_6_gram19_run0_eq : (box17149_6_gram17_right.bind (run row17149Orientation.signs 25 0x7052504275a1a5714031514071307310431051a950a771a5a564a0644072a56260525142704250424031a260214071304310)) = box17149_6_gram19_run0 := by decide +kernel

private theorem box17149_6_gram19_run : box17149_6_gram17_right.bind (run row17149Orientation.signs 25 0x7052504275a1a5714031514071307310431051a950a771a5a564a0644072a56260525142704250424031a260214071304310) = box17149_6_gram19_run0 :=
  box17149_6_gram19_run0_eq

def box17149_6_gram19 : Tree 12 := .close 25 0x7052504275a1a5714031514071307310431051a950a771a5a564a0644072a56260525142704250424031a260214071304310
private theorem box17149_6_gram19_checked : box17149_6_gram19.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box17149_6_gram19_run (by decide +kernel)

def box17149_6_gram17 : Tree 12 := .split 81 0x509674a5a064a0724072a56260524031a2604310509674a5a0647054a072a5626052734250424031a26043105096a064a072407260524031431032105096a0947054407260525042403194604310509670544072605250424031431050967054407260525042403143105096705440726052403143105096705440726052403143105096705440726052509670546052509674a5a5626052a296509694659265a564 4 5 (54997200536177) box17149_6_gram18 box17149_6_gram19
private theorem box17149_6_gram17_checked : box17149_6_gram17.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box17149_6_gram17_run box17149_6_gram17_left_eq box17149_6_gram17_right_eq box17149_6_gram18_checked box17149_6_gram19_checked

def box17149_6_gram9 : Tree 12 := .split 0 0x0 5 6 (140170064595846) box17149_6_gram10 box17149_6_gram17
private theorem box17149_6_gram9_checked : box17149_6_gram9.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box17149_6_gram9_run box17149_6_gram9_left_eq box17149_6_gram9_right_eq box17149_6_gram10_checked box17149_6_gram17_checked

def box17149_6_gram5 : Tree 12 := .split 0 0x0 4 5 (43352836386111) box17149_6_gram6 box17149_6_gram9
private theorem box17149_6_gram5_checked : box17149_6_gram5.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box17149_6_gram5_run box17149_6_gram5_left_eq box17149_6_gram5_right_eq box17149_6_gram6_checked box17149_6_gram9_checked

private def box17149_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram4_right.bind (run row17149Orientation.signs 2 0xa2969265))).map Grid.toRows)
private def box17149_6_gram20_run0 : Option (Grid 12) := box17149_6_gram20_run0Rows.map Grid.ofRows
private theorem box17149_6_gram20_run0_eq : (box17149_6_gram4_right.bind (run row17149Orientation.signs 2 0xa2969265)) = box17149_6_gram20_run0 := by decide +kernel

private theorem box17149_6_gram20_run : box17149_6_gram4_right.bind (run row17149Orientation.signs 2 0xa2969265) = box17149_6_gram20_run0 :=
  box17149_6_gram20_run0_eq

private def box17149_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_6_gram20_run0 0 0 4 5 (43352836386111) false).map Grid.toRows)
private def box17149_6_gram20_left : Option (Grid 12) := box17149_6_gram20_leftRows.map Grid.ofRows
private theorem box17149_6_gram20_left_eq : splitChild? row17149Orientation.signs box17149_6_gram20_run0 0 0 4 5 (43352836386111) false = box17149_6_gram20_left := by decide +kernel

private def box17149_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_6_gram20_run0 0 0 4 5 (43352836386111) true).map Grid.toRows)
private def box17149_6_gram20_right : Option (Grid 12) := box17149_6_gram20_rightRows.map Grid.ofRows
private theorem box17149_6_gram20_right_eq : splitChild? row17149Orientation.signs box17149_6_gram20_run0 0 0 4 5 (43352836386111) true = box17149_6_gram20_right := by decide +kernel

private def box17149_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram20_left.bind (run row17149Orientation.signs 1 0xa564))).map Grid.toRows)
private def box17149_6_gram21_run0 : Option (Grid 12) := box17149_6_gram21_run0Rows.map Grid.ofRows
private theorem box17149_6_gram21_run0_eq : (box17149_6_gram20_left.bind (run row17149Orientation.signs 1 0xa564)) = box17149_6_gram21_run0 := by decide +kernel

private theorem box17149_6_gram21_run : box17149_6_gram20_left.bind (run row17149Orientation.signs 1 0xa564) = box17149_6_gram21_run0 :=
  box17149_6_gram21_run0_eq

private def box17149_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_6_gram21_run0 0 0 5 6 (184305977856644) false).map Grid.toRows)
private def box17149_6_gram21_left : Option (Grid 12) := box17149_6_gram21_leftRows.map Grid.ofRows
private theorem box17149_6_gram21_left_eq : splitChild? row17149Orientation.signs box17149_6_gram21_run0 0 0 5 6 (184305977856644) false = box17149_6_gram21_left := by decide +kernel

private def box17149_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_6_gram21_run0 0 0 5 6 (184305977856644) true).map Grid.toRows)
private def box17149_6_gram21_right : Option (Grid 12) := box17149_6_gram21_rightRows.map Grid.ofRows
private theorem box17149_6_gram21_right_eq : splitChild? row17149Orientation.signs box17149_6_gram21_run0 0 0 5 6 (184305977856644) true = box17149_6_gram21_right := by decide +kernel

private def box17149_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram21_left.bind (run row17149Orientation.signs 32 0x54204287509674a5a562605250428432a28182714031214071307310431050963274715470544072605275427342514250424031214071204310321051a9509674a570544072a56260527542514240312140431074a5a25470544072a562754274a571a4a2547054a562a296509674a59265a562))).map Grid.toRows)
private def box17149_6_gram22_run0 : Option (Grid 12) := box17149_6_gram22_run0Rows.map Grid.ofRows
private theorem box17149_6_gram22_run0_eq : (box17149_6_gram21_left.bind (run row17149Orientation.signs 32 0x54204287509674a5a562605250428432a28182714031214071307310431050963274715470544072605275427342514250424031214071204310321051a9509674a570544072a56260527542514240312140431074a5a25470544072a562754274a571a4a2547054a562a296509674a59265a562)) = box17149_6_gram22_run0 := by decide +kernel

private def box17149_6_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram22_run0.bind (run row17149Orientation.signs 26 0x54204287509674a5a562605250428432a28182714031214071307310431050963274715470544072605275427342514250424031))).map Grid.toRows)
private def box17149_6_gram22_run32 : Option (Grid 12) := box17149_6_gram22_run32Rows.map Grid.ofRows
private theorem box17149_6_gram22_run32_eq : (box17149_6_gram22_run0.bind (run row17149Orientation.signs 26 0x54204287509674a5a562605250428432a28182714031214071307310431050963274715470544072605275427342514250424031)) = box17149_6_gram22_run32 := by decide +kernel

private theorem box17149_6_gram22_run : box17149_6_gram21_left.bind (run row17149Orientation.signs 58 0x54204287509674a5a562605250428432a28182714031214071307310431050963274715470544072605275427342514250424031214071204310321051a9509674a570544072a56260527542514240312140431074a5a25470544072a562754274a571a4a2547054a562a296509674a59265a562) = box17149_6_gram22_run32 :=
  run_from_eq row17149Orientation.signs 32 26 0x54204287509674a5a562605250428432a28182714031214071307310431050963274715470544072605275427342514250424031214071204310321051a9509674a570544072a56260527542514240312140431074a5a25470544072a562754274a571a4a2547054a562a296509674a59265a562 box17149_6_gram22_run0_eq (box17149_6_gram22_run32_eq)

def box17149_6_gram22 : Tree 12 := .close 58 0x54204287509674a5a562605250428432a28182714031214071307310431050963274715470544072605275427342514250424031214071204310321051a9509674a570544072a56260527542514240312140431074a5a25470544072a562754274a571a4a2547054a562a296509674a59265a562
private theorem box17149_6_gram22_checked : box17149_6_gram22.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box17149_6_gram22_run (by decide +kernel)

private def box17149_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram21_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_6_gram23_run0 : Option (Grid 12) := box17149_6_gram23_run0Rows.map Grid.ofRows
private theorem box17149_6_gram23_run0_eq : (box17149_6_gram21_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_6_gram23_run0 := by decide +kernel

private theorem box17149_6_gram23_run : box17149_6_gram21_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_6_gram23_run0 :=
  box17149_6_gram23_run0_eq

def box17149_6_gram23 : Tree 12 := .close 1 0x6054
private theorem box17149_6_gram23_checked : box17149_6_gram23.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box17149_6_gram23_run (by decide +kernel)

def box17149_6_gram21 : Tree 12 := .split 1 0xa564 5 6 (184305977856644) box17149_6_gram22 box17149_6_gram23
private theorem box17149_6_gram21_checked : box17149_6_gram21.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box17149_6_gram21_run box17149_6_gram21_left_eq box17149_6_gram21_right_eq box17149_6_gram22_checked box17149_6_gram23_checked

private def box17149_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram20_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_6_gram24_run0 : Option (Grid 12) := box17149_6_gram24_run0Rows.map Grid.ofRows
private theorem box17149_6_gram24_run0_eq : (box17149_6_gram20_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_6_gram24_run0 := by decide +kernel

private theorem box17149_6_gram24_run : box17149_6_gram20_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_6_gram24_run0 :=
  box17149_6_gram24_run0_eq

def box17149_6_gram24 : Tree 12 := .close 1 0x6054
private theorem box17149_6_gram24_checked : box17149_6_gram24.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box17149_6_gram24_run (by decide +kernel)

def box17149_6_gram20 : Tree 12 := .split 2 0xa2969265 4 5 (43352836386111) box17149_6_gram21 box17149_6_gram24
private theorem box17149_6_gram20_checked : box17149_6_gram20.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box17149_6_gram20_run box17149_6_gram20_left_eq box17149_6_gram20_right_eq box17149_6_gram21_checked box17149_6_gram24_checked

def box17149_6_gram4 : Tree 12 := .split 0 0x0 5 6 (162238021226245) box17149_6_gram5 box17149_6_gram20
private theorem box17149_6_gram4_checked : box17149_6_gram4.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box17149_6_gram4_run box17149_6_gram4_left_eq box17149_6_gram4_right_eq box17149_6_gram5_checked box17149_6_gram20_checked

private theorem box17149_6_gram25_run : box17149_6_gram3_right.bind (run row17149Orientation.signs 0 0x0) = box17149_6_gram3_right :=
  run_from_zero row17149Orientation.signs 0 box17149_6_gram3_right

private def box17149_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_6_gram3_right 0 0 5 6 (146739385806800) false).map Grid.toRows)
private def box17149_6_gram25_left : Option (Grid 12) := box17149_6_gram25_leftRows.map Grid.ofRows
private theorem box17149_6_gram25_left_eq : splitChild? row17149Orientation.signs box17149_6_gram3_right 0 0 5 6 (146739385806800) false = box17149_6_gram25_left := by decide +kernel

private def box17149_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_6_gram3_right 0 0 5 6 (146739385806800) true).map Grid.toRows)
private def box17149_6_gram25_right : Option (Grid 12) := box17149_6_gram25_rightRows.map Grid.ofRows
private theorem box17149_6_gram25_right_eq : splitChild? row17149Orientation.signs box17149_6_gram3_right 0 0 5 6 (146739385806800) true = box17149_6_gram25_right := by decide +kernel

private def box17149_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram25_left.bind (run row17149Orientation.signs 1 0x7652))).map Grid.toRows)
private def box17149_6_gram26_run0 : Option (Grid 12) := box17149_6_gram26_run0Rows.map Grid.ofRows
private theorem box17149_6_gram26_run0_eq : (box17149_6_gram25_left.bind (run row17149Orientation.signs 1 0x7652)) = box17149_6_gram26_run0 := by decide +kernel

private theorem box17149_6_gram26_run : box17149_6_gram25_left.bind (run row17149Orientation.signs 1 0x7652) = box17149_6_gram26_run0 :=
  box17149_6_gram26_run0_eq

private def box17149_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_6_gram26_run0 0 0 4 5 (89930292986377) false).map Grid.toRows)
private def box17149_6_gram26_left : Option (Grid 12) := box17149_6_gram26_leftRows.map Grid.ofRows
private theorem box17149_6_gram26_left_eq : splitChild? row17149Orientation.signs box17149_6_gram26_run0 0 0 4 5 (89930292986377) false = box17149_6_gram26_left := by decide +kernel

private def box17149_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_6_gram26_run0 0 0 4 5 (89930292986377) true).map Grid.toRows)
private def box17149_6_gram26_right : Option (Grid 12) := box17149_6_gram26_rightRows.map Grid.ofRows
private theorem box17149_6_gram26_right_eq : splitChild? row17149Orientation.signs box17149_6_gram26_run0 0 0 4 5 (89930292986377) true = box17149_6_gram26_right := by decide +kernel

private def box17149_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram26_left.bind (run row17149Orientation.signs 20 0x76a474a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a474a6))).map Grid.toRows)
private def box17149_6_gram27_run0 : Option (Grid 12) := box17149_6_gram27_run0Rows.map Grid.ofRows
private theorem box17149_6_gram27_run0_eq : (box17149_6_gram26_left.bind (run row17149Orientation.signs 20 0x76a474a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a474a6)) = box17149_6_gram27_run0 := by decide +kernel

private theorem box17149_6_gram27_run : box17149_6_gram26_left.bind (run row17149Orientation.signs 20 0x76a474a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a474a6) = box17149_6_gram27_run0 :=
  box17149_6_gram27_run0_eq

private def box17149_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_6_gram27_run0 0 0 5 6 (132420746886124) false).map Grid.toRows)
private def box17149_6_gram27_left : Option (Grid 12) := box17149_6_gram27_leftRows.map Grid.ofRows
private theorem box17149_6_gram27_left_eq : splitChild? row17149Orientation.signs box17149_6_gram27_run0 0 0 5 6 (132420746886124) false = box17149_6_gram27_left := by decide +kernel

private def box17149_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_6_gram27_run0 0 0 5 6 (132420746886124) true).map Grid.toRows)
private def box17149_6_gram27_right : Option (Grid 12) := box17149_6_gram27_rightRows.map Grid.ofRows
private theorem box17149_6_gram27_right_eq : splitChild? row17149Orientation.signs box17149_6_gram27_run0 0 0 5 6 (132420746886124) true = box17149_6_gram27_right := by decide +kernel

private def box17149_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram27_left.bind (run row17149Orientation.signs 32 0x9076976576a49743904340726052974294607420431074a6507676a440727342704240317420431074a676a432747054407273424031431074a676a440724031431074a676a440724031431074a6706576a44072329074a6509694659265706550627652))).map Grid.toRows)
private def box17149_6_gram28_run0 : Option (Grid 12) := box17149_6_gram28_run0Rows.map Grid.ofRows
private theorem box17149_6_gram28_run0_eq : (box17149_6_gram27_left.bind (run row17149Orientation.signs 32 0x9076976576a49743904340726052974294607420431074a6507676a440727342704240317420431074a676a432747054407273424031431074a676a440724031431074a676a440724031431074a6706576a44072329074a6509694659265706550627652)) = box17149_6_gram28_run0 := by decide +kernel

private def box17149_6_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram28_run0.bind (run row17149Orientation.signs 18 0x9076976576a49743904340726052974294607420431074a6507676a44072734270424031))).map Grid.toRows)
private def box17149_6_gram28_run32 : Option (Grid 12) := box17149_6_gram28_run32Rows.map Grid.ofRows
private theorem box17149_6_gram28_run32_eq : (box17149_6_gram28_run0.bind (run row17149Orientation.signs 18 0x9076976576a49743904340726052974294607420431074a6507676a44072734270424031)) = box17149_6_gram28_run32 := by decide +kernel

private theorem box17149_6_gram28_run : box17149_6_gram27_left.bind (run row17149Orientation.signs 50 0x9076976576a49743904340726052974294607420431074a6507676a440727342704240317420431074a676a432747054407273424031431074a676a440724031431074a676a440724031431074a6706576a44072329074a6509694659265706550627652) = box17149_6_gram28_run32 :=
  run_from_eq row17149Orientation.signs 32 18 0x9076976576a49743904340726052974294607420431074a6507676a440727342704240317420431074a676a432747054407273424031431074a676a440724031431074a676a440724031431074a6706576a44072329074a6509694659265706550627652 box17149_6_gram28_run0_eq (box17149_6_gram28_run32_eq)

def box17149_6_gram28 : Tree 12 := .close 50 0x9076976576a49743904340726052974294607420431074a6507676a440727342704240317420431074a676a432747054407273424031431074a676a440724031431074a676a440724031431074a6706576a44072329074a6509694659265706550627652
private theorem box17149_6_gram28_checked : box17149_6_gram28.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box17149_6_gram28_run (by decide +kernel)

private def box17149_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram27_right.bind (run row17149Orientation.signs 32 0xa387a8b4a3647342843282716340324021407120431071a532744072734240312140431071a470544072ba6282a774a57065a264b254a56251424021329042965096a29594659265a564))).map Grid.toRows)
private def box17149_6_gram29_run0 : Option (Grid 12) := box17149_6_gram29_run0Rows.map Grid.ofRows
private theorem box17149_6_gram29_run0_eq : (box17149_6_gram27_right.bind (run row17149Orientation.signs 32 0xa387a8b4a3647342843282716340324021407120431071a532744072734240312140431071a470544072ba6282a774a57065a264b254a56251424021329042965096a29594659265a564)) = box17149_6_gram29_run0 := by decide +kernel

private def box17149_6_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram29_run0.bind (run row17149Orientation.signs 5 0xa387a8b4a36473428432))).map Grid.toRows)
private def box17149_6_gram29_run32 : Option (Grid 12) := box17149_6_gram29_run32Rows.map Grid.ofRows
private theorem box17149_6_gram29_run32_eq : (box17149_6_gram29_run0.bind (run row17149Orientation.signs 5 0xa387a8b4a36473428432)) = box17149_6_gram29_run32 := by decide +kernel

private theorem box17149_6_gram29_run : box17149_6_gram27_right.bind (run row17149Orientation.signs 37 0xa387a8b4a3647342843282716340324021407120431071a532744072734240312140431071a470544072ba6282a774a57065a264b254a56251424021329042965096a29594659265a564) = box17149_6_gram29_run32 :=
  run_from_eq row17149Orientation.signs 32 5 0xa387a8b4a3647342843282716340324021407120431071a532744072734240312140431071a470544072ba6282a774a57065a264b254a56251424021329042965096a29594659265a564 box17149_6_gram29_run0_eq (box17149_6_gram29_run32_eq)

def box17149_6_gram29 : Tree 12 := .close 37 0xa387a8b4a3647342843282716340324021407120431071a532744072734240312140431071a470544072ba6282a774a57065a264b254a56251424021329042965096a29594659265a564
private theorem box17149_6_gram29_checked : box17149_6_gram29.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box17149_6_gram29_run (by decide +kernel)

def box17149_6_gram27 : Tree 12 := .split 20 0x76a474a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a474a6 5 6 (132420746886124) box17149_6_gram28 box17149_6_gram29
private theorem box17149_6_gram27_checked : box17149_6_gram27.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_gram26_left = true :=
  Tree.checkToFrom_split_eq box17149_6_gram27_run box17149_6_gram27_left_eq box17149_6_gram27_right_eq box17149_6_gram28_checked box17149_6_gram29_checked

private def box17149_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram26_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_6_gram30_run0 : Option (Grid 12) := box17149_6_gram30_run0Rows.map Grid.ofRows
private theorem box17149_6_gram30_run0_eq : (box17149_6_gram26_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_6_gram30_run0 := by decide +kernel

private theorem box17149_6_gram30_run : box17149_6_gram26_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_6_gram30_run0 :=
  box17149_6_gram30_run0_eq

def box17149_6_gram30 : Tree 12 := .close 1 0x6054
private theorem box17149_6_gram30_checked : box17149_6_gram30.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box17149_6_gram30_run (by decide +kernel)

def box17149_6_gram26 : Tree 12 := .split 1 0x7652 4 5 (89930292986377) box17149_6_gram27 box17149_6_gram30
private theorem box17149_6_gram26_checked : box17149_6_gram26.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_gram25_left = true :=
  Tree.checkToFrom_split_eq box17149_6_gram26_run box17149_6_gram26_left_eq box17149_6_gram26_right_eq box17149_6_gram27_checked box17149_6_gram30_checked

private def box17149_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram25_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_6_gram31_run0 : Option (Grid 12) := box17149_6_gram31_run0Rows.map Grid.ofRows
private theorem box17149_6_gram31_run0_eq : (box17149_6_gram25_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_6_gram31_run0 := by decide +kernel

private theorem box17149_6_gram31_run : box17149_6_gram25_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_6_gram31_run0 :=
  box17149_6_gram31_run0_eq

def box17149_6_gram31 : Tree 12 := .close 1 0x6054
private theorem box17149_6_gram31_checked : box17149_6_gram31.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box17149_6_gram31_run (by decide +kernel)

def box17149_6_gram25 : Tree 12 := .split 0 0x0 5 6 (146739385806800) box17149_6_gram26 box17149_6_gram31
private theorem box17149_6_gram25_checked : box17149_6_gram25.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box17149_6_gram25_run box17149_6_gram25_left_eq box17149_6_gram25_right_eq box17149_6_gram26_checked box17149_6_gram31_checked

def box17149_6_gram3 : Tree 12 := .split 0 0x0 4 5 (66641564686244) box17149_6_gram4 box17149_6_gram25
private theorem box17149_6_gram3_checked : box17149_6_gram3.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box17149_6_gram3_run box17149_6_gram3_left_eq box17149_6_gram3_right_eq box17149_6_gram4_checked box17149_6_gram25_checked

def box17149_6_gram1 : Tree 12 := .split 17 0x74a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a474a6 5 6 (118102107965448) box17149_6_gram2 box17149_6_gram3
private theorem box17149_6_gram1_checked : box17149_6_gram1.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box17149_6_gram1_run box17149_6_gram1_left_eq box17149_6_gram1_right_eq box17149_6_gram2_checked box17149_6_gram3_checked

private def box17149_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_6_gram0_right.bind (run row17149Orientation.signs 3 0x42b5b26442b5))).map Grid.toRows)
private def box17149_6_gram32_run0 : Option (Grid 12) := box17149_6_gram32_run0Rows.map Grid.ofRows
private theorem box17149_6_gram32_run0_eq : (box17149_6_gram0_right.bind (run row17149Orientation.signs 3 0x42b5b26442b5)) = box17149_6_gram32_run0 := by decide +kernel

private theorem box17149_6_gram32_run : box17149_6_gram0_right.bind (run row17149Orientation.signs 3 0x42b5b26442b5) = box17149_6_gram32_run0 :=
  box17149_6_gram32_run0_eq

def box17149_6_gram32 : Tree 12 := .close 3 0x42b5b26442b5
private theorem box17149_6_gram32_checked : box17149_6_gram32.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box17149_6_gram32_run (by decide +kernel)

def box17149_6_gram0 : Tree 12 := .split 6 0x402121404021a09676426590 4 5 (113219021286510) box17149_6_gram1 box17149_6_gram32
private theorem box17149_6_gram0_checked : box17149_6_gram0.checkToFrom row17149Orientation.signs (fun _ => false) box17149_6_start = true :=
  Tree.checkToFrom_split_eq box17149_6_gram0_run box17149_6_gram0_left_eq box17149_6_gram0_right_eq box17149_6_gram1_checked box17149_6_gram32_checked

def box17149_6 : CoherenceTree 12 := .box box17149_6_gram0

theorem box17149_6_checked : box17149_6.withAngles row17149Pattern row17149Orientation.signs row17149Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17149Pattern) (s := row17149Orientation.signs) (cuts := row17149Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box17149_6_gram0)
    box17149_6_start_eq box17149_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

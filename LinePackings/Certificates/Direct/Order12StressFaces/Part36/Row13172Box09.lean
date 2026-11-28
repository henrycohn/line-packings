module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13172 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13172_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13172Pattern row13172Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box13172_9_start : Option (Grid 12) := box13172_9_startRows.map Grid.ofRows
private theorem box13172_9_start_eq : (some (angleStart row13172Pattern row13172Cuts (207112806300908, 207482242207841))) = box13172_9_start := by decide +kernel

private def box13172_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_start.bind (run row13172Orientation.signs 11 0xb08686b984b964b942a7a9b6b085b7a2a3726372a072))).map Grid.toRows)
private def box13172_9_gram0_run0 : Option (Grid 12) := box13172_9_gram0_run0Rows.map Grid.ofRows
private theorem box13172_9_gram0_run0_eq : (box13172_9_start.bind (run row13172Orientation.signs 11 0xb08686b984b964b942a7a9b6b085b7a2a3726372a072)) = box13172_9_gram0_run0 := by decide +kernel

private theorem box13172_9_gram0_run : box13172_9_start.bind (run row13172Orientation.signs 11 0xb08686b984b964b942a7a9b6b085b7a2a3726372a072) = box13172_9_gram0_run0 :=
  box13172_9_gram0_run0_eq

private def box13172_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_9_gram0_run0 0 0 3 4 (110813902805573) false).map Grid.toRows)
private def box13172_9_gram0_left : Option (Grid 12) := box13172_9_gram0_leftRows.map Grid.ofRows
private theorem box13172_9_gram0_left_eq : splitChild? row13172Orientation.signs box13172_9_gram0_run0 0 0 3 4 (110813902805573) false = box13172_9_gram0_left := by decide +kernel

private def box13172_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_9_gram0_run0 0 0 3 4 (110813902805573) true).map Grid.toRows)
private def box13172_9_gram0_right : Option (Grid 12) := box13172_9_gram0_rightRows.map Grid.ofRows
private theorem box13172_9_gram0_right_eq : splitChild? row13172Orientation.signs box13172_9_gram0_run0 0 0 3 4 (110813902805573) true = box13172_9_gram0_right := by decide +kernel

private def box13172_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram0_left.bind (run row13172Orientation.signs 7 0xa57454baa57454baa57454baa574))).map Grid.toRows)
private def box13172_9_gram1_run0 : Option (Grid 12) := box13172_9_gram1_run0Rows.map Grid.ofRows
private theorem box13172_9_gram1_run0_eq : (box13172_9_gram0_left.bind (run row13172Orientation.signs 7 0xa57454baa57454baa57454baa574)) = box13172_9_gram1_run0 := by decide +kernel

private theorem box13172_9_gram1_run : box13172_9_gram0_left.bind (run row13172Orientation.signs 7 0xa57454baa57454baa57454baa574) = box13172_9_gram1_run0 :=
  box13172_9_gram1_run0_eq

private def box13172_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_9_gram1_run0 0 0 3 10 (-121260085306657) false).map Grid.toRows)
private def box13172_9_gram1_left : Option (Grid 12) := box13172_9_gram1_leftRows.map Grid.ofRows
private theorem box13172_9_gram1_left_eq : splitChild? row13172Orientation.signs box13172_9_gram1_run0 0 0 3 10 (-121260085306657) false = box13172_9_gram1_left := by decide +kernel

private def box13172_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_9_gram1_run0 0 0 3 10 (-121260085306657) true).map Grid.toRows)
private def box13172_9_gram1_right : Option (Grid 12) := box13172_9_gram1_rightRows.map Grid.ofRows
private theorem box13172_9_gram1_right_eq : splitChild? row13172Orientation.signs box13172_9_gram1_run0 0 0 3 10 (-121260085306657) true = box13172_9_gram1_right := by decide +kernel

private theorem box13172_9_gram2_run : box13172_9_gram1_left.bind (run row13172Orientation.signs 0 0x0) = box13172_9_gram1_left :=
  run_from_zero row13172Orientation.signs 0 box13172_9_gram1_left

private def box13172_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_9_gram1_left 0 0 3 4 (67065654833743) false).map Grid.toRows)
private def box13172_9_gram2_left : Option (Grid 12) := box13172_9_gram2_leftRows.map Grid.ofRows
private theorem box13172_9_gram2_left_eq : splitChild? row13172Orientation.signs box13172_9_gram1_left 0 0 3 4 (67065654833743) false = box13172_9_gram2_left := by decide +kernel

private def box13172_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_9_gram1_left 0 0 3 4 (67065654833743) true).map Grid.toRows)
private def box13172_9_gram2_right : Option (Grid 12) := box13172_9_gram2_rightRows.map Grid.ofRows
private theorem box13172_9_gram2_right_eq : splitChild? row13172Orientation.signs box13172_9_gram1_left 0 0 3 4 (67065654833743) true = box13172_9_gram2_right := by decide +kernel

private def box13172_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram2_left.bind (run row13172Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13172_9_gram3_run0 : Option (Grid 12) := box13172_9_gram3_run0Rows.map Grid.ofRows
private theorem box13172_9_gram3_run0_eq : (box13172_9_gram2_left.bind (run row13172Orientation.signs 1 0x4031)) = box13172_9_gram3_run0 := by decide +kernel

private theorem box13172_9_gram3_run : box13172_9_gram2_left.bind (run row13172Orientation.signs 1 0x4031) = box13172_9_gram3_run0 :=
  box13172_9_gram3_run0_eq

private def box13172_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_9_gram3_run0 0 0 3 10 (-164371163757249) false).map Grid.toRows)
private def box13172_9_gram3_left : Option (Grid 12) := box13172_9_gram3_leftRows.map Grid.ofRows
private theorem box13172_9_gram3_left_eq : splitChild? row13172Orientation.signs box13172_9_gram3_run0 0 0 3 10 (-164371163757249) false = box13172_9_gram3_left := by decide +kernel

private def box13172_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_9_gram3_run0 0 0 3 10 (-164371163757249) true).map Grid.toRows)
private def box13172_9_gram3_right : Option (Grid 12) := box13172_9_gram3_rightRows.map Grid.ofRows
private theorem box13172_9_gram3_right_eq : splitChild? row13172Orientation.signs box13172_9_gram3_run0 0 0 3 10 (-164371163757249) true = box13172_9_gram3_right := by decide +kernel

private def box13172_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram3_left.bind (run row13172Orientation.signs 32 0x32a742a6a29672b5b7839243a372a962a27142714071324021306420a9b893b8b3a860a843a732a7a29672b542b5a8b3b783a87392437043a27142712170324074baa9b893b8b3a843a7b29672b542b532b5b385a3b45374b254a8b354b3b783a8739243324074bab3a853a8b29642b5b385a3b45374a8b354b3b783a8739243324074ba93b8b3a853a8b29642b5b385a3b4a5745374a8b354b3b783a873924374ba93b8b3a853a8b29642b5b385a3b4a5745374a8b354b3b783a87387539243427193b8b3a853a8b29642b5b385a3b4a5745374a8b354b3a873924340712170b29642b5b385a3b4537454b392437043427140713210b29642b5b385537454b392432170321093b842a6b2969286a276b385537482545483847387537043a27142714071217053745483847387537043407153a7b3a470a3a173a073a031))).map Grid.toRows)
private def box13172_9_gram4_run0 : Option (Grid 12) := box13172_9_gram4_run0Rows.map Grid.ofRows
private theorem box13172_9_gram4_run0_eq : (box13172_9_gram3_left.bind (run row13172Orientation.signs 32 0x32a742a6a29672b5b7839243a372a962a27142714071324021306420a9b893b8b3a860a843a732a7a29672b542b5a8b3b783a87392437043a27142712170324074baa9b893b8b3a843a7b29672b542b532b5b385a3b45374b254a8b354b3b783a8739243324074bab3a853a8b29642b5b385a3b45374a8b354b3b783a8739243324074ba93b8b3a853a8b29642b5b385a3b4a5745374a8b354b3b783a873924374ba93b8b3a853a8b29642b5b385a3b4a5745374a8b354b3b783a87387539243427193b8b3a853a8b29642b5b385a3b4a5745374a8b354b3a873924340712170b29642b5b385a3b4537454b392437043427140713210b29642b5b385537454b392432170321093b842a6b2969286a276b385537482545483847387537043a27142714071217053745483847387537043407153a7b3a470a3a173a073a031)) = box13172_9_gram4_run0 := by decide +kernel

private def box13172_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram4_run0.bind (run row13172Orientation.signs 32 0x32a742a6a29672b5b7839243a372a962a27142714071324021306420a9b893b8b3a860a843a732a7a29672b542b5a8b3b783a87392437043a27142712170324074baa9b893b8b3a843a7b29672b542b532b5b385a3b45374b254a8b354b3b783a8739243324074bab3a853a8b29642b5b385a3b45374a8b354b3b783a8739243324074ba93b8b3a853a8b29642b5b385a3b4a5745374a8b354b3b783a873924374ba93b8b3a853a8b29642b5b385a3b4a5745374a8b354b3b783a87387539243427193b8b3a853a8b29642b5b385a3b4a5745374a8b354b3a873924340712170b29642b5b385a3b4537454b392437043427140713210b29642b5b3855374))).map Grid.toRows)
private def box13172_9_gram4_run32 : Option (Grid 12) := box13172_9_gram4_run32Rows.map Grid.ofRows
private theorem box13172_9_gram4_run32_eq : (box13172_9_gram4_run0.bind (run row13172Orientation.signs 32 0x32a742a6a29672b5b7839243a372a962a27142714071324021306420a9b893b8b3a860a843a732a7a29672b542b5a8b3b783a87392437043a27142712170324074baa9b893b8b3a843a7b29672b542b532b5b385a3b45374b254a8b354b3b783a8739243324074bab3a853a8b29642b5b385a3b45374a8b354b3b783a8739243324074ba93b8b3a853a8b29642b5b385a3b4a5745374a8b354b3b783a873924374ba93b8b3a853a8b29642b5b385a3b4a5745374a8b354b3b783a87387539243427193b8b3a853a8b29642b5b385a3b4a5745374a8b354b3a873924340712170b29642b5b385a3b4537454b392437043427140713210b29642b5b3855374)) = box13172_9_gram4_run32 := by decide +kernel

private def box13172_9_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram4_run32.bind (run row13172Orientation.signs 32 0x32a742a6a29672b5b7839243a372a962a27142714071324021306420a9b893b8b3a860a843a732a7a29672b542b5a8b3b783a87392437043a27142712170324074baa9b893b8b3a843a7b29672b542b532b5b385a3b45374b254a8b354b3b783a8739243324074bab3a853a8b29642b5b385a3b45374a8b354b3b783a8739243324074ba93b8b3a853a8b29642b5b385a3b4a5745374a8b354b3b783a873924374ba93b8b3a853a8b29642b5b385a3b4a5745374a8b354b3b783a8738753))).map Grid.toRows)
private def box13172_9_gram4_run64 : Option (Grid 12) := box13172_9_gram4_run64Rows.map Grid.ofRows
private theorem box13172_9_gram4_run64_eq : (box13172_9_gram4_run32.bind (run row13172Orientation.signs 32 0x32a742a6a29672b5b7839243a372a962a27142714071324021306420a9b893b8b3a860a843a732a7a29672b542b5a8b3b783a87392437043a27142712170324074baa9b893b8b3a843a7b29672b542b532b5b385a3b45374b254a8b354b3b783a8739243324074bab3a853a8b29642b5b385a3b45374a8b354b3b783a8739243324074ba93b8b3a853a8b29642b5b385a3b4a5745374a8b354b3b783a873924374ba93b8b3a853a8b29642b5b385a3b4a5745374a8b354b3b783a8738753)) = box13172_9_gram4_run64 := by decide +kernel

private def box13172_9_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram4_run64.bind (run row13172Orientation.signs 32 0x32a742a6a29672b5b7839243a372a962a27142714071324021306420a9b893b8b3a860a843a732a7a29672b542b5a8b3b783a87392437043a27142712170324074baa9b893b8b3a843a7b29672b542b532b5b385a3b45374b254a8b354b3b783a8739243324074bab3a853a8b29642b5b385a3b45374a8b354b3b783a873))).map Grid.toRows)
private def box13172_9_gram4_run96 : Option (Grid 12) := box13172_9_gram4_run96Rows.map Grid.ofRows
private theorem box13172_9_gram4_run96_eq : (box13172_9_gram4_run64.bind (run row13172Orientation.signs 32 0x32a742a6a29672b5b7839243a372a962a27142714071324021306420a9b893b8b3a860a843a732a7a29672b542b5a8b3b783a87392437043a27142712170324074baa9b893b8b3a843a7b29672b542b532b5b385a3b45374b254a8b354b3b783a8739243324074bab3a853a8b29642b5b385a3b45374a8b354b3b783a873)) = box13172_9_gram4_run96 := by decide +kernel

private def box13172_9_gram4_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram4_run96.bind (run row13172Orientation.signs 31 0x32a742a6a29672b5b7839243a372a962a27142714071324021306420a9b893b8b3a860a843a732a7a29672b542b5a8b3b783a87392437043a27142712170))).map Grid.toRows)
private def box13172_9_gram4_run128 : Option (Grid 12) := box13172_9_gram4_run128Rows.map Grid.ofRows
private theorem box13172_9_gram4_run128_eq : (box13172_9_gram4_run96.bind (run row13172Orientation.signs 31 0x32a742a6a29672b5b7839243a372a962a27142714071324021306420a9b893b8b3a860a843a732a7a29672b542b5a8b3b783a87392437043a27142712170)) = box13172_9_gram4_run128 := by decide +kernel

private theorem box13172_9_gram4_run : box13172_9_gram3_left.bind (run row13172Orientation.signs 159 0x32a742a6a29672b5b7839243a372a962a27142714071324021306420a9b893b8b3a860a843a732a7a29672b542b5a8b3b783a87392437043a27142712170324074baa9b893b8b3a843a7b29672b542b532b5b385a3b45374b254a8b354b3b783a8739243324074bab3a853a8b29642b5b385a3b45374a8b354b3b783a8739243324074ba93b8b3a853a8b29642b5b385a3b4a5745374a8b354b3b783a873924374ba93b8b3a853a8b29642b5b385a3b4a5745374a8b354b3b783a87387539243427193b8b3a853a8b29642b5b385a3b4a5745374a8b354b3a873924340712170b29642b5b385a3b4537454b392437043427140713210b29642b5b385537454b392432170321093b842a6b2969286a276b385537482545483847387537043a27142714071217053745483847387537043407153a7b3a470a3a173a073a031) = box13172_9_gram4_run128 :=
  run_from_eq row13172Orientation.signs 32 127 0x32a742a6a29672b5b7839243a372a962a27142714071324021306420a9b893b8b3a860a843a732a7a29672b542b5a8b3b783a87392437043a27142712170324074baa9b893b8b3a843a7b29672b542b532b5b385a3b45374b254a8b354b3b783a8739243324074bab3a853a8b29642b5b385a3b45374a8b354b3b783a8739243324074ba93b8b3a853a8b29642b5b385a3b4a5745374a8b354b3b783a873924374ba93b8b3a853a8b29642b5b385a3b4a5745374a8b354b3b783a87387539243427193b8b3a853a8b29642b5b385a3b4a5745374a8b354b3a873924340712170b29642b5b385a3b4537454b392437043427140713210b29642b5b385537454b392432170321093b842a6b2969286a276b385537482545483847387537043a27142714071217053745483847387537043407153a7b3a470a3a173a073a031 box13172_9_gram4_run0_eq (run_from_eq row13172Orientation.signs 32 95 0x32a742a6a29672b5b7839243a372a962a27142714071324021306420a9b893b8b3a860a843a732a7a29672b542b5a8b3b783a87392437043a27142712170324074baa9b893b8b3a843a7b29672b542b532b5b385a3b45374b254a8b354b3b783a8739243324074bab3a853a8b29642b5b385a3b45374a8b354b3b783a8739243324074ba93b8b3a853a8b29642b5b385a3b4a5745374a8b354b3b783a873924374ba93b8b3a853a8b29642b5b385a3b4a5745374a8b354b3b783a87387539243427193b8b3a853a8b29642b5b385a3b4a5745374a8b354b3a873924340712170b29642b5b385a3b4537454b392437043427140713210b29642b5b3855374 box13172_9_gram4_run32_eq (run_from_eq row13172Orientation.signs 32 63 0x32a742a6a29672b5b7839243a372a962a27142714071324021306420a9b893b8b3a860a843a732a7a29672b542b5a8b3b783a87392437043a27142712170324074baa9b893b8b3a843a7b29672b542b532b5b385a3b45374b254a8b354b3b783a8739243324074bab3a853a8b29642b5b385a3b45374a8b354b3b783a8739243324074ba93b8b3a853a8b29642b5b385a3b4a5745374a8b354b3b783a873924374ba93b8b3a853a8b29642b5b385a3b4a5745374a8b354b3b783a8738753 box13172_9_gram4_run64_eq (run_from_eq row13172Orientation.signs 32 31 0x32a742a6a29672b5b7839243a372a962a27142714071324021306420a9b893b8b3a860a843a732a7a29672b542b5a8b3b783a87392437043a27142712170324074baa9b893b8b3a843a7b29672b542b532b5b385a3b45374b254a8b354b3b783a8739243324074bab3a853a8b29642b5b385a3b45374a8b354b3b783a873 box13172_9_gram4_run96_eq (box13172_9_gram4_run128_eq))))

private def box13172_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_9_gram4_run128 0 0 3 4 (41691680575920) false).map Grid.toRows)
private def box13172_9_gram4_left : Option (Grid 12) := box13172_9_gram4_leftRows.map Grid.ofRows
private theorem box13172_9_gram4_left_eq : splitChild? row13172Orientation.signs box13172_9_gram4_run128 0 0 3 4 (41691680575920) false = box13172_9_gram4_left := by decide +kernel

private def box13172_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_9_gram4_run128 0 0 3 4 (41691680575920) true).map Grid.toRows)
private def box13172_9_gram4_right : Option (Grid 12) := box13172_9_gram4_rightRows.map Grid.ofRows
private theorem box13172_9_gram4_right_eq : splitChild? row13172Orientation.signs box13172_9_gram4_run128 0 0 3 4 (41691680575920) true = box13172_9_gram4_right := by decide +kernel

private def box13172_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram4_left.bind (run row13172Orientation.signs 1 0x4320))).map Grid.toRows)
private def box13172_9_gram5_run0 : Option (Grid 12) := box13172_9_gram5_run0Rows.map Grid.ofRows
private theorem box13172_9_gram5_run0_eq : (box13172_9_gram4_left.bind (run row13172Orientation.signs 1 0x4320)) = box13172_9_gram5_run0 := by decide +kernel

private theorem box13172_9_gram5_run : box13172_9_gram4_left.bind (run row13172Orientation.signs 1 0x4320) = box13172_9_gram5_run0 :=
  box13172_9_gram5_run0_eq

def box13172_9_gram5 : Tree 12 := .close 1 0x4320
private theorem box13172_9_gram5_checked : box13172_9_gram5.checkToFrom row13172Orientation.signs (fun _ => false) box13172_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box13172_9_gram5_run (by decide +kernel)

private def box13172_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram4_right.bind (run row13172Orientation.signs 1 0x4320))).map Grid.toRows)
private def box13172_9_gram6_run0 : Option (Grid 12) := box13172_9_gram6_run0Rows.map Grid.ofRows
private theorem box13172_9_gram6_run0_eq : (box13172_9_gram4_right.bind (run row13172Orientation.signs 1 0x4320)) = box13172_9_gram6_run0 := by decide +kernel

private theorem box13172_9_gram6_run : box13172_9_gram4_right.bind (run row13172Orientation.signs 1 0x4320) = box13172_9_gram6_run0 :=
  box13172_9_gram6_run0_eq

def box13172_9_gram6 : Tree 12 := .close 1 0x4320
private theorem box13172_9_gram6_checked : box13172_9_gram6.checkToFrom row13172Orientation.signs (fun _ => false) box13172_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box13172_9_gram6_run (by decide +kernel)

def box13172_9_gram4 : Tree 12 := .split 159 0x32a742a6a29672b5b7839243a372a962a27142714071324021306420a9b893b8b3a860a843a732a7a29672b542b5a8b3b783a87392437043a27142712170324074baa9b893b8b3a843a7b29672b542b532b5b385a3b45374b254a8b354b3b783a8739243324074bab3a853a8b29642b5b385a3b45374a8b354b3b783a8739243324074ba93b8b3a853a8b29642b5b385a3b4a5745374a8b354b3b783a873924374ba93b8b3a853a8b29642b5b385a3b4a5745374a8b354b3b783a87387539243427193b8b3a853a8b29642b5b385a3b4a5745374a8b354b3a873924340712170b29642b5b385a3b4537454b392437043427140713210b29642b5b385537454b392432170321093b842a6b2969286a276b385537482545483847387537043a27142714071217053745483847387537043407153a7b3a470a3a173a073a031 3 4 (41691680575920) box13172_9_gram5 box13172_9_gram6
private theorem box13172_9_gram4_checked : box13172_9_gram4.checkToFrom row13172Orientation.signs (fun _ => false) box13172_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box13172_9_gram4_run box13172_9_gram4_left_eq box13172_9_gram4_right_eq box13172_9_gram5_checked box13172_9_gram6_checked

private def box13172_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram3_right.bind (run row13172Orientation.signs 32 0x53a8a574537454b353a8b3a7a574537454b3b78342b5b38553745483b3a853a8b2969286a574537482545483a8738473875342712170321053745483847387302130704353a770a3a073))).map Grid.toRows)
private def box13172_9_gram7_run0 : Option (Grid 12) := box13172_9_gram7_run0Rows.map Grid.ofRows
private theorem box13172_9_gram7_run0_eq : (box13172_9_gram3_right.bind (run row13172Orientation.signs 32 0x53a8a574537454b353a8b3a7a574537454b3b78342b5b38553745483b3a853a8b2969286a574537482545483a8738473875342712170321053745483847387302130704353a770a3a073)) = box13172_9_gram7_run0 := by decide +kernel

private def box13172_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram7_run0.bind (run row13172Orientation.signs 5 0x53a8a574537454b353a8))).map Grid.toRows)
private def box13172_9_gram7_run32 : Option (Grid 12) := box13172_9_gram7_run32Rows.map Grid.ofRows
private theorem box13172_9_gram7_run32_eq : (box13172_9_gram7_run0.bind (run row13172Orientation.signs 5 0x53a8a574537454b353a8)) = box13172_9_gram7_run32 := by decide +kernel

private theorem box13172_9_gram7_run : box13172_9_gram3_right.bind (run row13172Orientation.signs 37 0x53a8a574537454b353a8b3a7a574537454b3b78342b5b38553745483b3a853a8b2969286a574537482545483a8738473875342712170321053745483847387302130704353a770a3a073) = box13172_9_gram7_run32 :=
  run_from_eq row13172Orientation.signs 32 5 0x53a8a574537454b353a8b3a7a574537454b3b78342b5b38553745483b3a853a8b2969286a574537482545483a8738473875342712170321053745483847387302130704353a770a3a073 box13172_9_gram7_run0_eq (box13172_9_gram7_run32_eq)

private def box13172_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_9_gram7_run32 0 0 3 4 (45191530847828) false).map Grid.toRows)
private def box13172_9_gram7_left : Option (Grid 12) := box13172_9_gram7_leftRows.map Grid.ofRows
private theorem box13172_9_gram7_left_eq : splitChild? row13172Orientation.signs box13172_9_gram7_run32 0 0 3 4 (45191530847828) false = box13172_9_gram7_left := by decide +kernel

private def box13172_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_9_gram7_run32 0 0 3 4 (45191530847828) true).map Grid.toRows)
private def box13172_9_gram7_right : Option (Grid 12) := box13172_9_gram7_rightRows.map Grid.ofRows
private theorem box13172_9_gram7_right_eq : splitChild? row13172Orientation.signs box13172_9_gram7_run32 0 0 3 4 (45191530847828) true = box13172_9_gram7_right := by decide +kernel

private def box13172_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram7_left.bind (run row13172Orientation.signs 8 0x83755384537474835483847387538453))).map Grid.toRows)
private def box13172_9_gram8_run0 : Option (Grid 12) := box13172_9_gram8_run0Rows.map Grid.ofRows
private theorem box13172_9_gram8_run0_eq : (box13172_9_gram7_left.bind (run row13172Orientation.signs 8 0x83755384537474835483847387538453)) = box13172_9_gram8_run0 := by decide +kernel

private theorem box13172_9_gram8_run : box13172_9_gram7_left.bind (run row13172Orientation.signs 8 0x83755384537474835483847387538453) = box13172_9_gram8_run0 :=
  box13172_9_gram8_run0_eq

def box13172_9_gram8 : Tree 12 := .close 8 0x83755384537474835483847387538453
private theorem box13172_9_gram8_checked : box13172_9_gram8.checkToFrom row13172Orientation.signs (fun _ => false) box13172_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box13172_9_gram8_run (by decide +kernel)

private def box13172_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram7_right.bind (run row13172Orientation.signs 32 0x82b992b692a6b2969285b2758275b7a4a2738273b253b94395437243b352934274323240a9b842b59384537474835483a873875384535387b2965374548387539243427032409384537454838473845370434031))).map Grid.toRows)
private def box13172_9_gram9_run0 : Option (Grid 12) := box13172_9_gram9_run0Rows.map Grid.ofRows
private theorem box13172_9_gram9_run0_eq : (box13172_9_gram7_right.bind (run row13172Orientation.signs 32 0x82b992b692a6b2969285b2758275b7a4a2738273b253b94395437243b352934274323240a9b842b59384537474835483a873875384535387b2965374548387539243427032409384537454838473845370434031)) = box13172_9_gram9_run0 := by decide +kernel

private def box13172_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram9_run0.bind (run row13172Orientation.signs 10 0x82b992b692a6b2969285b2758275b7a4a2738273))).map Grid.toRows)
private def box13172_9_gram9_run32 : Option (Grid 12) := box13172_9_gram9_run32Rows.map Grid.ofRows
private theorem box13172_9_gram9_run32_eq : (box13172_9_gram9_run0.bind (run row13172Orientation.signs 10 0x82b992b692a6b2969285b2758275b7a4a2738273)) = box13172_9_gram9_run32 := by decide +kernel

private theorem box13172_9_gram9_run : box13172_9_gram7_right.bind (run row13172Orientation.signs 42 0x82b992b692a6b2969285b2758275b7a4a2738273b253b94395437243b352934274323240a9b842b59384537474835483a873875384535387b2965374548387539243427032409384537454838473845370434031) = box13172_9_gram9_run32 :=
  run_from_eq row13172Orientation.signs 32 10 0x82b992b692a6b2969285b2758275b7a4a2738273b253b94395437243b352934274323240a9b842b59384537474835483a873875384535387b2965374548387539243427032409384537454838473845370434031 box13172_9_gram9_run0_eq (box13172_9_gram9_run32_eq)

def box13172_9_gram9 : Tree 12 := .close 42 0x82b992b692a6b2969285b2758275b7a4a2738273b253b94395437243b352934274323240a9b842b59384537474835483a873875384535387b2965374548387539243427032409384537454838473845370434031
private theorem box13172_9_gram9_checked : box13172_9_gram9.checkToFrom row13172Orientation.signs (fun _ => false) box13172_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box13172_9_gram9_run (by decide +kernel)

def box13172_9_gram7 : Tree 12 := .split 37 0x53a8a574537454b353a8b3a7a574537454b3b78342b5b38553745483b3a853a8b2969286a574537482545483a8738473875342712170321053745483847387302130704353a770a3a073 3 4 (45191530847828) box13172_9_gram8 box13172_9_gram9
private theorem box13172_9_gram7_checked : box13172_9_gram7.checkToFrom row13172Orientation.signs (fun _ => false) box13172_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box13172_9_gram7_run box13172_9_gram7_left_eq box13172_9_gram7_right_eq box13172_9_gram8_checked box13172_9_gram9_checked

def box13172_9_gram3 : Tree 12 := .split 1 0x4031 3 10 (-164371163757249) box13172_9_gram4 box13172_9_gram7
private theorem box13172_9_gram3_checked : box13172_9_gram3.checkToFrom row13172Orientation.signs (fun _ => false) box13172_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box13172_9_gram3_run box13172_9_gram3_left_eq box13172_9_gram3_right_eq box13172_9_gram4_checked box13172_9_gram7_checked

private def box13172_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram2_right.bind (run row13172Orientation.signs 2 0xa0b44031))).map Grid.toRows)
private def box13172_9_gram10_run0 : Option (Grid 12) := box13172_9_gram10_run0Rows.map Grid.ofRows
private theorem box13172_9_gram10_run0_eq : (box13172_9_gram2_right.bind (run row13172Orientation.signs 2 0xa0b44031)) = box13172_9_gram10_run0 := by decide +kernel

private theorem box13172_9_gram10_run : box13172_9_gram2_right.bind (run row13172Orientation.signs 2 0xa0b44031) = box13172_9_gram10_run0 :=
  box13172_9_gram10_run0_eq

private def box13172_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_9_gram10_run0 0 0 3 10 (-156314970188545) false).map Grid.toRows)
private def box13172_9_gram10_left : Option (Grid 12) := box13172_9_gram10_leftRows.map Grid.ofRows
private theorem box13172_9_gram10_left_eq : splitChild? row13172Orientation.signs box13172_9_gram10_run0 0 0 3 10 (-156314970188545) false = box13172_9_gram10_left := by decide +kernel

private def box13172_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_9_gram10_run0 0 0 3 10 (-156314970188545) true).map Grid.toRows)
private def box13172_9_gram10_right : Option (Grid 12) := box13172_9_gram10_rightRows.map Grid.ofRows
private theorem box13172_9_gram10_right_eq : splitChild? row13172Orientation.signs box13172_9_gram10_run0 0 0 3 10 (-156314970188545) true = box13172_9_gram10_right := by decide +kernel

private def box13172_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram10_left.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_9_gram11_run0 : Option (Grid 12) := box13172_9_gram11_run0Rows.map Grid.ofRows
private theorem box13172_9_gram11_run0_eq : (box13172_9_gram10_left.bind (run row13172Orientation.signs 1 0xa043)) = box13172_9_gram11_run0 := by decide +kernel

private theorem box13172_9_gram11_run : box13172_9_gram10_left.bind (run row13172Orientation.signs 1 0xa043) = box13172_9_gram11_run0 :=
  box13172_9_gram11_run0_eq

def box13172_9_gram11 : Tree 12 := .close 1 0xa043
private theorem box13172_9_gram11_checked : box13172_9_gram11.checkToFrom row13172Orientation.signs (fun _ => false) box13172_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box13172_9_gram11_run (by decide +kernel)

private def box13172_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram10_right.bind (run row13172Orientation.signs 5 0x84703270874070a3a043))).map Grid.toRows)
private def box13172_9_gram12_run0 : Option (Grid 12) := box13172_9_gram12_run0Rows.map Grid.ofRows
private theorem box13172_9_gram12_run0_eq : (box13172_9_gram10_right.bind (run row13172Orientation.signs 5 0x84703270874070a3a043)) = box13172_9_gram12_run0 := by decide +kernel

private theorem box13172_9_gram12_run : box13172_9_gram10_right.bind (run row13172Orientation.signs 5 0x84703270874070a3a043) = box13172_9_gram12_run0 :=
  box13172_9_gram12_run0_eq

private def box13172_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_9_gram12_run0 0 0 3 4 (88939778819658) false).map Grid.toRows)
private def box13172_9_gram12_left : Option (Grid 12) := box13172_9_gram12_leftRows.map Grid.ofRows
private theorem box13172_9_gram12_left_eq : splitChild? row13172Orientation.signs box13172_9_gram12_run0 0 0 3 4 (88939778819658) false = box13172_9_gram12_left := by decide +kernel

private def box13172_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_9_gram12_run0 0 0 3 4 (88939778819658) true).map Grid.toRows)
private def box13172_9_gram12_right : Option (Grid 12) := box13172_9_gram12_rightRows.map Grid.ofRows
private theorem box13172_9_gram12_right_eq : splitChild? row13172Orientation.signs box13172_9_gram12_run0 0 0 3 4 (88939778819658) true = box13172_9_gram12_right := by decide +kernel

private def box13172_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram12_left.bind (run row13172Orientation.signs 32 0x3120219792a632a6639497837183a273924391438143a37284908170974093403240642063b9b3a732a7a29642b59785b78387539062a9b860a8b2965374a8b354b392439043324093b8b3a742b5b7838753b2969286537482545483a8738473b34142708740b340b14090b860b853a7a574548384737043b04190414031))).map Grid.toRows)
private def box13172_9_gram13_run0 : Option (Grid 12) := box13172_9_gram13_run0Rows.map Grid.ofRows
private theorem box13172_9_gram13_run0_eq : (box13172_9_gram12_left.bind (run row13172Orientation.signs 32 0x3120219792a632a6639497837183a273924391438143a37284908170974093403240642063b9b3a732a7a29642b59785b78387539062a9b860a8b2965374a8b354b392439043324093b8b3a742b5b7838753b2969286537482545483a8738473b34142708740b340b14090b860b853a7a574548384737043b04190414031)) = box13172_9_gram13_run0 := by decide +kernel

private def box13172_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram13_run0.bind (run row13172Orientation.signs 31 0x3120219792a632a6639497837183a273924391438143a37284908170974093403240642063b9b3a732a7a29642b59785b78387539062a9b860a8b2965374))).map Grid.toRows)
private def box13172_9_gram13_run32 : Option (Grid 12) := box13172_9_gram13_run32Rows.map Grid.ofRows
private theorem box13172_9_gram13_run32_eq : (box13172_9_gram13_run0.bind (run row13172Orientation.signs 31 0x3120219792a632a6639497837183a273924391438143a37284908170974093403240642063b9b3a732a7a29642b59785b78387539062a9b860a8b2965374)) = box13172_9_gram13_run32 := by decide +kernel

private theorem box13172_9_gram13_run : box13172_9_gram12_left.bind (run row13172Orientation.signs 63 0x3120219792a632a6639497837183a273924391438143a37284908170974093403240642063b9b3a732a7a29642b59785b78387539062a9b860a8b2965374a8b354b392439043324093b8b3a742b5b7838753b2969286537482545483a8738473b34142708740b340b14090b860b853a7a574548384737043b04190414031) = box13172_9_gram13_run32 :=
  run_from_eq row13172Orientation.signs 32 31 0x3120219792a632a6639497837183a273924391438143a37284908170974093403240642063b9b3a732a7a29642b59785b78387539062a9b860a8b2965374a8b354b392439043324093b8b3a742b5b7838753b2969286537482545483a8738473b34142708740b340b14090b860b853a7a574548384737043b04190414031 box13172_9_gram13_run0_eq (box13172_9_gram13_run32_eq)

def box13172_9_gram13 : Tree 12 := .close 63 0x3120219792a632a6639497837183a273924391438143a37284908170974093403240642063b9b3a732a7a29642b59785b78387539062a9b860a8b2965374a8b354b392439043324093b8b3a742b5b7838753b2969286537482545483a8738473b34142708740b340b14090b860b853a7a574548384737043b04190414031
private theorem box13172_9_gram13_checked : box13172_9_gram13.checkToFrom row13172Orientation.signs (fun _ => false) box13172_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box13172_9_gram13_run (by decide +kernel)

private def box13172_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram12_right.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_9_gram14_run0 : Option (Grid 12) := box13172_9_gram14_run0Rows.map Grid.ofRows
private theorem box13172_9_gram14_run0_eq : (box13172_9_gram12_right.bind (run row13172Orientation.signs 1 0xa043)) = box13172_9_gram14_run0 := by decide +kernel

private theorem box13172_9_gram14_run : box13172_9_gram12_right.bind (run row13172Orientation.signs 1 0xa043) = box13172_9_gram14_run0 :=
  box13172_9_gram14_run0_eq

def box13172_9_gram14 : Tree 12 := .close 1 0xa043
private theorem box13172_9_gram14_checked : box13172_9_gram14.checkToFrom row13172Orientation.signs (fun _ => false) box13172_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box13172_9_gram14_run (by decide +kernel)

def box13172_9_gram12 : Tree 12 := .split 5 0x84703270874070a3a043 3 4 (88939778819658) box13172_9_gram13 box13172_9_gram14
private theorem box13172_9_gram12_checked : box13172_9_gram12.checkToFrom row13172Orientation.signs (fun _ => false) box13172_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box13172_9_gram12_run box13172_9_gram12_left_eq box13172_9_gram12_right_eq box13172_9_gram13_checked box13172_9_gram14_checked

def box13172_9_gram10 : Tree 12 := .split 2 0xa0b44031 3 10 (-156314970188545) box13172_9_gram11 box13172_9_gram12
private theorem box13172_9_gram10_checked : box13172_9_gram10.checkToFrom row13172Orientation.signs (fun _ => false) box13172_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box13172_9_gram10_run box13172_9_gram10_left_eq box13172_9_gram10_right_eq box13172_9_gram11_checked box13172_9_gram12_checked

def box13172_9_gram2 : Tree 12 := .split 0 0x0 3 4 (67065654833743) box13172_9_gram3 box13172_9_gram10
private theorem box13172_9_gram2_checked : box13172_9_gram2.checkToFrom row13172Orientation.signs (fun _ => false) box13172_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box13172_9_gram2_run box13172_9_gram2_left_eq box13172_9_gram2_right_eq box13172_9_gram3_checked box13172_9_gram10_checked

private theorem box13172_9_gram15_run : box13172_9_gram1_right.bind (run row13172Orientation.signs 0 0x0) = box13172_9_gram1_right :=
  run_from_zero row13172Orientation.signs 0 box13172_9_gram1_right

private def box13172_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_9_gram1_right 0 0 3 4 (67065654833743) false).map Grid.toRows)
private def box13172_9_gram15_left : Option (Grid 12) := box13172_9_gram15_leftRows.map Grid.ofRows
private theorem box13172_9_gram15_left_eq : splitChild? row13172Orientation.signs box13172_9_gram1_right 0 0 3 4 (67065654833743) false = box13172_9_gram15_left := by decide +kernel

private def box13172_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_9_gram1_right 0 0 3 4 (67065654833743) true).map Grid.toRows)
private def box13172_9_gram15_right : Option (Grid 12) := box13172_9_gram15_rightRows.map Grid.ofRows
private theorem box13172_9_gram15_right_eq : splitChild? row13172Orientation.signs box13172_9_gram1_right 0 0 3 4 (67065654833743) true = box13172_9_gram15_right := by decide +kernel

private def box13172_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram15_left.bind (run row13172Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13172_9_gram16_run0 : Option (Grid 12) := box13172_9_gram16_run0Rows.map Grid.ofRows
private theorem box13172_9_gram16_run0_eq : (box13172_9_gram15_left.bind (run row13172Orientation.signs 1 0x4031)) = box13172_9_gram16_run0 := by decide +kernel

private theorem box13172_9_gram16_run : box13172_9_gram15_left.bind (run row13172Orientation.signs 1 0x4031) = box13172_9_gram16_run0 :=
  box13172_9_gram16_run0_eq

private def box13172_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_9_gram16_run0 0 0 3 10 (-78149006856065) false).map Grid.toRows)
private def box13172_9_gram16_left : Option (Grid 12) := box13172_9_gram16_leftRows.map Grid.ofRows
private theorem box13172_9_gram16_left_eq : splitChild? row13172Orientation.signs box13172_9_gram16_run0 0 0 3 10 (-78149006856065) false = box13172_9_gram16_left := by decide +kernel

private def box13172_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_9_gram16_run0 0 0 3 10 (-78149006856065) true).map Grid.toRows)
private def box13172_9_gram16_right : Option (Grid 12) := box13172_9_gram16_rightRows.map Grid.ofRows
private theorem box13172_9_gram16_right_eq : splitChild? row13172Orientation.signs box13172_9_gram16_run0 0 0 3 10 (-78149006856065) true = box13172_9_gram16_right := by decide +kernel

private def box13172_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram16_left.bind (run row13172Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box13172_9_gram17_run0 : Option (Grid 12) := box13172_9_gram17_run0Rows.map Grid.ofRows
private theorem box13172_9_gram17_run0_eq : (box13172_9_gram16_left.bind (run row13172Orientation.signs 1 0xb3a7)) = box13172_9_gram17_run0 := by decide +kernel

private theorem box13172_9_gram17_run : box13172_9_gram16_left.bind (run row13172Orientation.signs 1 0xb3a7) = box13172_9_gram17_run0 :=
  box13172_9_gram17_run0_eq

private def box13172_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_9_gram17_run0 0 0 3 4 (45191530847828) false).map Grid.toRows)
private def box13172_9_gram17_left : Option (Grid 12) := box13172_9_gram17_leftRows.map Grid.ofRows
private theorem box13172_9_gram17_left_eq : splitChild? row13172Orientation.signs box13172_9_gram17_run0 0 0 3 4 (45191530847828) false = box13172_9_gram17_left := by decide +kernel

private def box13172_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_9_gram17_run0 0 0 3 4 (45191530847828) true).map Grid.toRows)
private def box13172_9_gram17_right : Option (Grid 12) := box13172_9_gram17_rightRows.map Grid.ofRows
private theorem box13172_9_gram17_right_eq : splitChild? row13172Orientation.signs box13172_9_gram17_run0 0 0 3 4 (45191530847828) true = box13172_9_gram17_right := by decide +kernel

private def box13172_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram17_left.bind (run row13172Orientation.signs 9 0x43baa3b4b38484b384738730b3a470434031))).map Grid.toRows)
private def box13172_9_gram18_run0 : Option (Grid 12) := box13172_9_gram18_run0Rows.map Grid.ofRows
private theorem box13172_9_gram18_run0_eq : (box13172_9_gram17_left.bind (run row13172Orientation.signs 9 0x43baa3b4b38484b384738730b3a470434031)) = box13172_9_gram18_run0 := by decide +kernel

private theorem box13172_9_gram18_run : box13172_9_gram17_left.bind (run row13172Orientation.signs 9 0x43baa3b4b38484b384738730b3a470434031) = box13172_9_gram18_run0 :=
  box13172_9_gram18_run0_eq

def box13172_9_gram18 : Tree 12 := .close 9 0x43baa3b4b38484b384738730b3a470434031
private theorem box13172_9_gram18_checked : box13172_9_gram18.checkToFrom row13172Orientation.signs (fun _ => false) box13172_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box13172_9_gram18_run (by decide +kernel)

private def box13172_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram17_right.bind (run row13172Orientation.signs 26 0xa043a062a270a0b860a8a8b3b8a370a3a873b043a031a130a3b4b3a4b3a7b741b341a031b1408730b0a4a0737043b041a0414031))).map Grid.toRows)
private def box13172_9_gram19_run0 : Option (Grid 12) := box13172_9_gram19_run0Rows.map Grid.ofRows
private theorem box13172_9_gram19_run0_eq : (box13172_9_gram17_right.bind (run row13172Orientation.signs 26 0xa043a062a270a0b860a8a8b3b8a370a3a873b043a031a130a3b4b3a4b3a7b741b341a031b1408730b0a4a0737043b041a0414031)) = box13172_9_gram19_run0 := by decide +kernel

private theorem box13172_9_gram19_run : box13172_9_gram17_right.bind (run row13172Orientation.signs 26 0xa043a062a270a0b860a8a8b3b8a370a3a873b043a031a130a3b4b3a4b3a7b741b341a031b1408730b0a4a0737043b041a0414031) = box13172_9_gram19_run0 :=
  box13172_9_gram19_run0_eq

def box13172_9_gram19 : Tree 12 := .close 26 0xa043a062a270a0b860a8a8b3b8a370a3a873b043a031a130a3b4b3a4b3a7b741b341a031b1408730b0a4a0737043b041a0414031
private theorem box13172_9_gram19_checked : box13172_9_gram19.checkToFrom row13172Orientation.signs (fun _ => false) box13172_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box13172_9_gram19_run (by decide +kernel)

def box13172_9_gram17 : Tree 12 := .split 1 0xb3a7 3 4 (45191530847828) box13172_9_gram18 box13172_9_gram19
private theorem box13172_9_gram17_checked : box13172_9_gram17.checkToFrom row13172Orientation.signs (fun _ => false) box13172_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box13172_9_gram17_run box13172_9_gram17_left_eq box13172_9_gram17_right_eq box13172_9_gram18_checked box13172_9_gram19_checked

private def box13172_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram16_right.bind (run row13172Orientation.signs 5 0x4073703232a770a3a031))).map Grid.toRows)
private def box13172_9_gram20_run0 : Option (Grid 12) := box13172_9_gram20_run0Rows.map Grid.ofRows
private theorem box13172_9_gram20_run0_eq : (box13172_9_gram16_right.bind (run row13172Orientation.signs 5 0x4073703232a770a3a031)) = box13172_9_gram20_run0 := by decide +kernel

private theorem box13172_9_gram20_run : box13172_9_gram16_right.bind (run row13172Orientation.signs 5 0x4073703232a770a3a031) = box13172_9_gram20_run0 :=
  box13172_9_gram20_run0_eq

def box13172_9_gram20 : Tree 12 := .close 5 0x4073703232a770a3a031
private theorem box13172_9_gram20_checked : box13172_9_gram20.checkToFrom row13172Orientation.signs (fun _ => false) box13172_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box13172_9_gram20_run (by decide +kernel)

def box13172_9_gram16 : Tree 12 := .split 1 0x4031 3 10 (-78149006856065) box13172_9_gram17 box13172_9_gram20
private theorem box13172_9_gram16_checked : box13172_9_gram16.checkToFrom row13172Orientation.signs (fun _ => false) box13172_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box13172_9_gram16_run box13172_9_gram16_left_eq box13172_9_gram16_right_eq box13172_9_gram17_checked box13172_9_gram20_checked

private def box13172_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram15_right.bind (run row13172Orientation.signs 8 0x63b8b341b340b140a0b4b041a0414031))).map Grid.toRows)
private def box13172_9_gram21_run0 : Option (Grid 12) := box13172_9_gram21_run0Rows.map Grid.ofRows
private theorem box13172_9_gram21_run0_eq : (box13172_9_gram15_right.bind (run row13172Orientation.signs 8 0x63b8b341b340b140a0b4b041a0414031)) = box13172_9_gram21_run0 := by decide +kernel

private theorem box13172_9_gram21_run : box13172_9_gram15_right.bind (run row13172Orientation.signs 8 0x63b8b341b340b140a0b4b041a0414031) = box13172_9_gram21_run0 :=
  box13172_9_gram21_run0_eq

private def box13172_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_9_gram21_run0 0 0 3 10 (-78149006856065) false).map Grid.toRows)
private def box13172_9_gram21_left : Option (Grid 12) := box13172_9_gram21_leftRows.map Grid.ofRows
private theorem box13172_9_gram21_left_eq : splitChild? row13172Orientation.signs box13172_9_gram21_run0 0 0 3 10 (-78149006856065) false = box13172_9_gram21_left := by decide +kernel

private def box13172_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_9_gram21_run0 0 0 3 10 (-78149006856065) true).map Grid.toRows)
private def box13172_9_gram21_right : Option (Grid 12) := box13172_9_gram21_rightRows.map Grid.ofRows
private theorem box13172_9_gram21_right_eq : splitChild? row13172Orientation.signs box13172_9_gram21_run0 0 0 3 10 (-78149006856065) true = box13172_9_gram21_right := by decide +kernel

private def box13172_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram21_left.bind (run row13172Orientation.signs 2 0x3270a031))).map Grid.toRows)
private def box13172_9_gram22_run0 : Option (Grid 12) := box13172_9_gram22_run0Rows.map Grid.ofRows
private theorem box13172_9_gram22_run0_eq : (box13172_9_gram21_left.bind (run row13172Orientation.signs 2 0x3270a031)) = box13172_9_gram22_run0 := by decide +kernel

private theorem box13172_9_gram22_run : box13172_9_gram21_left.bind (run row13172Orientation.signs 2 0x3270a031) = box13172_9_gram22_run0 :=
  box13172_9_gram22_run0_eq

private def box13172_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_9_gram22_run0 0 0 3 4 (88939778819658) false).map Grid.toRows)
private def box13172_9_gram22_left : Option (Grid 12) := box13172_9_gram22_leftRows.map Grid.ofRows
private theorem box13172_9_gram22_left_eq : splitChild? row13172Orientation.signs box13172_9_gram22_run0 0 0 3 4 (88939778819658) false = box13172_9_gram22_left := by decide +kernel

private def box13172_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_9_gram22_run0 0 0 3 4 (88939778819658) true).map Grid.toRows)
private def box13172_9_gram22_right : Option (Grid 12) := box13172_9_gram22_rightRows.map Grid.ofRows
private theorem box13172_9_gram22_right_eq : splitChild? row13172Orientation.signs box13172_9_gram22_run0 0 0 3 4 (88939778819658) true = box13172_9_gram22_right := by decide +kernel

private def box13172_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram22_left.bind (run row13172Orientation.signs 32 0x321032a7219792a6a29672b5b285b8758275b7a49184a374a274748371838273b25387439243824381439172a962a271b3418490a98097804270817021709740b1a7a29672b5b7a493849084a974537454b3b78374837183a87387439243814380439062704284904270b2a453749243804390627042743284905480817097407240324042b56094507492439062973254805340324060b8b296429650749243b0439043b34154803240b140642093b860b8b3a742b55074b043b741b3415480b14090b8b29692865074825484735480847042708740a07370435043b04190414031))).map Grid.toRows)
private def box13172_9_gram23_run0 : Option (Grid 12) := box13172_9_gram23_run0Rows.map Grid.ofRows
private theorem box13172_9_gram23_run0_eq : (box13172_9_gram22_left.bind (run row13172Orientation.signs 32 0x321032a7219792a6a29672b5b285b8758275b7a49184a374a274748371838273b25387439243824381439172a962a271b3418490a98097804270817021709740b1a7a29672b5b7a493849084a974537454b3b78374837183a87387439243814380439062704284904270b2a453749243804390627042743284905480817097407240324042b56094507492439062973254805340324060b8b296429650749243b0439043b34154803240b140642093b860b8b3a742b55074b043b741b3415480b14090b8b29692865074825484735480847042708740a07370435043b04190414031)) = box13172_9_gram23_run0 := by decide +kernel

private def box13172_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram23_run0.bind (run row13172Orientation.signs 32 0x321032a7219792a6a29672b5b285b8758275b7a49184a374a274748371838273b25387439243824381439172a962a271b3418490a98097804270817021709740b1a7a29672b5b7a493849084a974537454b3b78374837183a87387439243814380439062704284904270b2a453749243804390627042743284905480817097407240324042b56094507492439062973254805340324060b8b296429650749243b043))).map Grid.toRows)
private def box13172_9_gram23_run32 : Option (Grid 12) := box13172_9_gram23_run32Rows.map Grid.ofRows
private theorem box13172_9_gram23_run32_eq : (box13172_9_gram23_run0.bind (run row13172Orientation.signs 32 0x321032a7219792a6a29672b5b285b8758275b7a49184a374a274748371838273b25387439243824381439172a962a271b3418490a98097804270817021709740b1a7a29672b5b7a493849084a974537454b3b78374837183a87387439243814380439062704284904270b2a453749243804390627042743284905480817097407240324042b56094507492439062973254805340324060b8b296429650749243b043)) = box13172_9_gram23_run32 := by decide +kernel

private def box13172_9_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram23_run32.bind (run row13172Orientation.signs 32 0x321032a7219792a6a29672b5b285b8758275b7a49184a374a274748371838273b25387439243824381439172a962a271b3418490a98097804270817021709740b1a7a29672b5b7a493849084a974537454b3b78374837183a8738743924381438043))).map Grid.toRows)
private def box13172_9_gram23_run64 : Option (Grid 12) := box13172_9_gram23_run64Rows.map Grid.ofRows
private theorem box13172_9_gram23_run64_eq : (box13172_9_gram23_run32.bind (run row13172Orientation.signs 32 0x321032a7219792a6a29672b5b285b8758275b7a49184a374a274748371838273b25387439243824381439172a962a271b3418490a98097804270817021709740b1a7a29672b5b7a493849084a974537454b3b78374837183a8738743924381438043)) = box13172_9_gram23_run64 := by decide +kernel

private def box13172_9_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram23_run64.bind (run row13172Orientation.signs 17 0x321032a7219792a6a29672b5b285b8758275b7a49184a374a274748371838273b253))).map Grid.toRows)
private def box13172_9_gram23_run96 : Option (Grid 12) := box13172_9_gram23_run96Rows.map Grid.ofRows
private theorem box13172_9_gram23_run96_eq : (box13172_9_gram23_run64.bind (run row13172Orientation.signs 17 0x321032a7219792a6a29672b5b285b8758275b7a49184a374a274748371838273b253)) = box13172_9_gram23_run96 := by decide +kernel

private theorem box13172_9_gram23_run : box13172_9_gram22_left.bind (run row13172Orientation.signs 113 0x321032a7219792a6a29672b5b285b8758275b7a49184a374a274748371838273b25387439243824381439172a962a271b3418490a98097804270817021709740b1a7a29672b5b7a493849084a974537454b3b78374837183a87387439243814380439062704284904270b2a453749243804390627042743284905480817097407240324042b56094507492439062973254805340324060b8b296429650749243b0439043b34154803240b140642093b860b8b3a742b55074b043b741b3415480b14090b8b29692865074825484735480847042708740a07370435043b04190414031) = box13172_9_gram23_run96 :=
  run_from_eq row13172Orientation.signs 32 81 0x321032a7219792a6a29672b5b285b8758275b7a49184a374a274748371838273b25387439243824381439172a962a271b3418490a98097804270817021709740b1a7a29672b5b7a493849084a974537454b3b78374837183a87387439243814380439062704284904270b2a453749243804390627042743284905480817097407240324042b56094507492439062973254805340324060b8b296429650749243b0439043b34154803240b140642093b860b8b3a742b55074b043b741b3415480b14090b8b29692865074825484735480847042708740a07370435043b04190414031 box13172_9_gram23_run0_eq (run_from_eq row13172Orientation.signs 32 49 0x321032a7219792a6a29672b5b285b8758275b7a49184a374a274748371838273b25387439243824381439172a962a271b3418490a98097804270817021709740b1a7a29672b5b7a493849084a974537454b3b78374837183a87387439243814380439062704284904270b2a453749243804390627042743284905480817097407240324042b56094507492439062973254805340324060b8b296429650749243b043 box13172_9_gram23_run32_eq (run_from_eq row13172Orientation.signs 32 17 0x321032a7219792a6a29672b5b285b8758275b7a49184a374a274748371838273b25387439243824381439172a962a271b3418490a98097804270817021709740b1a7a29672b5b7a493849084a974537454b3b78374837183a8738743924381438043 box13172_9_gram23_run64_eq (box13172_9_gram23_run96_eq)))

def box13172_9_gram23 : Tree 12 := .close 113 0x321032a7219792a6a29672b5b285b8758275b7a49184a374a274748371838273b25387439243824381439172a962a271b3418490a98097804270817021709740b1a7a29672b5b7a493849084a974537454b3b78374837183a87387439243814380439062704284904270b2a453749243804390627042743284905480817097407240324042b56094507492439062973254805340324060b8b296429650749243b0439043b34154803240b140642093b860b8b3a742b55074b043b741b3415480b14090b8b29692865074825484735480847042708740a07370435043b04190414031
private theorem box13172_9_gram23_checked : box13172_9_gram23.checkToFrom row13172Orientation.signs (fun _ => false) box13172_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box13172_9_gram23_run (by decide +kernel)

private def box13172_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram22_right.bind (run row13172Orientation.signs 18 0x40318470b140431093b890b860b8b3a7b0437043b741b3414031b1404310b04190414031))).map Grid.toRows)
private def box13172_9_gram24_run0 : Option (Grid 12) := box13172_9_gram24_run0Rows.map Grid.ofRows
private theorem box13172_9_gram24_run0_eq : (box13172_9_gram22_right.bind (run row13172Orientation.signs 18 0x40318470b140431093b890b860b8b3a7b0437043b741b3414031b1404310b04190414031)) = box13172_9_gram24_run0 := by decide +kernel

private theorem box13172_9_gram24_run : box13172_9_gram22_right.bind (run row13172Orientation.signs 18 0x40318470b140431093b890b860b8b3a7b0437043b741b3414031b1404310b04190414031) = box13172_9_gram24_run0 :=
  box13172_9_gram24_run0_eq

private def box13172_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_9_gram24_run0 0 0 3 10 (-99704546081361) false).map Grid.toRows)
private def box13172_9_gram24_left : Option (Grid 12) := box13172_9_gram24_leftRows.map Grid.ofRows
private theorem box13172_9_gram24_left_eq : splitChild? row13172Orientation.signs box13172_9_gram24_run0 0 0 3 10 (-99704546081361) false = box13172_9_gram24_left := by decide +kernel

private def box13172_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_9_gram24_run0 0 0 3 10 (-99704546081361) true).map Grid.toRows)
private def box13172_9_gram24_right : Option (Grid 12) := box13172_9_gram24_rightRows.map Grid.ofRows
private theorem box13172_9_gram24_right_eq : splitChild? row13172Orientation.signs box13172_9_gram24_run0 0 0 3 10 (-99704546081361) true = box13172_9_gram24_right := by decide +kernel

private def box13172_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram24_left.bind (run row13172Orientation.signs 24 0xa0b460a8b3a7b09690a6a0b4a8b3a87384739043b741a940874093b8b3a7b096a0b491437143b04390437043b3414310))).map Grid.toRows)
private def box13172_9_gram25_run0 : Option (Grid 12) := box13172_9_gram25_run0Rows.map Grid.ofRows
private theorem box13172_9_gram25_run0_eq : (box13172_9_gram24_left.bind (run row13172Orientation.signs 24 0xa0b460a8b3a7b09690a6a0b4a8b3a87384739043b741a940874093b8b3a7b096a0b491437143b04390437043b3414310)) = box13172_9_gram25_run0 := by decide +kernel

private theorem box13172_9_gram25_run : box13172_9_gram24_left.bind (run row13172Orientation.signs 24 0xa0b460a8b3a7b09690a6a0b4a8b3a87384739043b741a940874093b8b3a7b096a0b491437143b04390437043b3414310) = box13172_9_gram25_run0 :=
  box13172_9_gram25_run0_eq

private def box13172_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_9_gram25_run0 0 0 3 10 (-110482315694009) false).map Grid.toRows)
private def box13172_9_gram25_left : Option (Grid 12) := box13172_9_gram25_leftRows.map Grid.ofRows
private theorem box13172_9_gram25_left_eq : splitChild? row13172Orientation.signs box13172_9_gram25_run0 0 0 3 10 (-110482315694009) false = box13172_9_gram25_left := by decide +kernel

private def box13172_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_9_gram25_run0 0 0 3 10 (-110482315694009) true).map Grid.toRows)
private def box13172_9_gram25_right : Option (Grid 12) := box13172_9_gram25_rightRows.map Grid.ofRows
private theorem box13172_9_gram25_right_eq : splitChild? row13172Orientation.signs box13172_9_gram25_run0 0 0 3 10 (-110482315694009) true = box13172_9_gram25_right := by decide +kernel

private def box13172_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram25_left.bind (run row13172Orientation.signs 30 0xa29692a4a984a27384a032a08490a9804270a860a94042a6a296a08670a3a8738043906292a08490a260a94060a890a6a086a8b387a3a873a943a043))).map Grid.toRows)
private def box13172_9_gram26_run0 : Option (Grid 12) := box13172_9_gram26_run0Rows.map Grid.ofRows
private theorem box13172_9_gram26_run0_eq : (box13172_9_gram25_left.bind (run row13172Orientation.signs 30 0xa29692a4a984a27384a032a08490a9804270a860a94042a6a296a08670a3a8738043906292a08490a260a94060a890a6a086a8b387a3a873a943a043)) = box13172_9_gram26_run0 := by decide +kernel

private theorem box13172_9_gram26_run : box13172_9_gram25_left.bind (run row13172Orientation.signs 30 0xa29692a4a984a27384a032a08490a9804270a860a94042a6a296a08670a3a8738043906292a08490a260a94060a890a6a086a8b387a3a873a943a043) = box13172_9_gram26_run0 :=
  box13172_9_gram26_run0_eq

def box13172_9_gram26 : Tree 12 := .close 30 0xa29692a4a984a27384a032a08490a9804270a860a94042a6a296a08670a3a8738043906292a08490a260a94060a890a6a086a8b387a3a873a943a043
private theorem box13172_9_gram26_checked : box13172_9_gram26.checkToFrom row13172Orientation.signs (fun _ => false) box13172_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box13172_9_gram26_run (by decide +kernel)

private def box13172_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram25_right.bind (run row13172Orientation.signs 32 0x312032a7a29672b521a3b243924332a04270a9b893b8b296a29642b5b9a470a39271a031a94097409340a1302130a9b890a6b296a086a9b3a8b39783a8739143927132a097409340213074ba60a8b3a790a6a27697b4a9b3b7a387a371a370a3a031))).map Grid.toRows)
private def box13172_9_gram27_run0 : Option (Grid 12) := box13172_9_gram27_run0Rows.map Grid.ofRows
private theorem box13172_9_gram27_run0_eq : (box13172_9_gram25_right.bind (run row13172Orientation.signs 32 0x312032a7a29672b521a3b243924332a04270a9b893b8b296a29642b5b9a470a39271a031a94097409340a1302130a9b890a6b296a086a9b3a8b39783a8739143927132a097409340213074ba60a8b3a790a6a27697b4a9b3b7a387a371a370a3a031)) = box13172_9_gram27_run0 := by decide +kernel

private def box13172_9_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram27_run0.bind (run row13172Orientation.signs 17 0x312032a7a29672b521a3b243924332a04270a9b893b8b296a29642b5b9a470a39271))).map Grid.toRows)
private def box13172_9_gram27_run32 : Option (Grid 12) := box13172_9_gram27_run32Rows.map Grid.ofRows
private theorem box13172_9_gram27_run32_eq : (box13172_9_gram27_run0.bind (run row13172Orientation.signs 17 0x312032a7a29672b521a3b243924332a04270a9b893b8b296a29642b5b9a470a39271)) = box13172_9_gram27_run32 := by decide +kernel

private theorem box13172_9_gram27_run : box13172_9_gram25_right.bind (run row13172Orientation.signs 49 0x312032a7a29672b521a3b243924332a04270a9b893b8b296a29642b5b9a470a39271a031a94097409340a1302130a9b890a6b296a086a9b3a8b39783a8739143927132a097409340213074ba60a8b3a790a6a27697b4a9b3b7a387a371a370a3a031) = box13172_9_gram27_run32 :=
  run_from_eq row13172Orientation.signs 32 17 0x312032a7a29672b521a3b243924332a04270a9b893b8b296a29642b5b9a470a39271a031a94097409340a1302130a9b890a6b296a086a9b3a8b39783a8739143927132a097409340213074ba60a8b3a790a6a27697b4a9b3b7a387a371a370a3a031 box13172_9_gram27_run0_eq (box13172_9_gram27_run32_eq)

def box13172_9_gram27 : Tree 12 := .close 49 0x312032a7a29672b521a3b243924332a04270a9b893b8b296a29642b5b9a470a39271a031a94097409340a1302130a9b890a6b296a086a9b3a8b39783a8739143927132a097409340213074ba60a8b3a790a6a27697b4a9b3b7a387a371a370a3a031
private theorem box13172_9_gram27_checked : box13172_9_gram27.checkToFrom row13172Orientation.signs (fun _ => false) box13172_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box13172_9_gram27_run (by decide +kernel)

def box13172_9_gram25 : Tree 12 := .split 24 0xa0b460a8b3a7b09690a6a0b4a8b3a87384739043b741a940874093b8b3a7b096a0b491437143b04390437043b3414310 3 10 (-110482315694009) box13172_9_gram26 box13172_9_gram27
private theorem box13172_9_gram25_checked : box13172_9_gram25.checkToFrom row13172Orientation.signs (fun _ => false) box13172_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box13172_9_gram25_run box13172_9_gram25_left_eq box13172_9_gram25_right_eq box13172_9_gram26_checked box13172_9_gram27_checked

private def box13172_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram24_right.bind (run row13172Orientation.signs 32 0x409890a6a974978374838043a03184a08490a980a84097409340a13090a6a086a9b360a39783a8738743804363a084908740431063b8b3a790a6a0b4a9b370a3847390437043b341a031403187404310))).map Grid.toRows)
private def box13172_9_gram28_run0 : Option (Grid 12) := box13172_9_gram28_run0Rows.map Grid.ofRows
private theorem box13172_9_gram28_run0_eq : (box13172_9_gram24_right.bind (run row13172Orientation.signs 32 0x409890a6a974978374838043a03184a08490a980a84097409340a13090a6a086a9b360a39783a8738743804363a084908740431063b8b3a790a6a0b4a9b370a3847390437043b341a031403187404310)) = box13172_9_gram28_run0 := by decide +kernel

private def box13172_9_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram28_run0.bind (run row13172Orientation.signs 8 0x409890a6a974978374838043a03184a0))).map Grid.toRows)
private def box13172_9_gram28_run32 : Option (Grid 12) := box13172_9_gram28_run32Rows.map Grid.ofRows
private theorem box13172_9_gram28_run32_eq : (box13172_9_gram28_run0.bind (run row13172Orientation.signs 8 0x409890a6a974978374838043a03184a0)) = box13172_9_gram28_run32 := by decide +kernel

private theorem box13172_9_gram28_run : box13172_9_gram24_right.bind (run row13172Orientation.signs 40 0x409890a6a974978374838043a03184a08490a980a84097409340a13090a6a086a9b360a39783a8738743804363a084908740431063b8b3a790a6a0b4a9b370a3847390437043b341a031403187404310) = box13172_9_gram28_run32 :=
  run_from_eq row13172Orientation.signs 32 8 0x409890a6a974978374838043a03184a08490a980a84097409340a13090a6a086a9b360a39783a8738743804363a084908740431063b8b3a790a6a0b4a9b370a3847390437043b341a031403187404310 box13172_9_gram28_run0_eq (box13172_9_gram28_run32_eq)

def box13172_9_gram28 : Tree 12 := .close 40 0x409890a6a974978374838043a03184a08490a980a84097409340a13090a6a086a9b360a39783a8738743804363a084908740431063b8b3a790a6a0b4a9b370a3847390437043b341a031403187404310
private theorem box13172_9_gram28_checked : box13172_9_gram28.checkToFrom row13172Orientation.signs (fun _ => false) box13172_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box13172_9_gram28_run (by decide +kernel)

def box13172_9_gram24 : Tree 12 := .split 18 0x40318470b140431093b890b860b8b3a7b0437043b741b3414031b1404310b04190414031 3 10 (-99704546081361) box13172_9_gram25 box13172_9_gram28
private theorem box13172_9_gram24_checked : box13172_9_gram24.checkToFrom row13172Orientation.signs (fun _ => false) box13172_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box13172_9_gram24_run box13172_9_gram24_left_eq box13172_9_gram24_right_eq box13172_9_gram25_checked box13172_9_gram28_checked

def box13172_9_gram22 : Tree 12 := .split 2 0x3270a031 3 4 (88939778819658) box13172_9_gram23 box13172_9_gram24
private theorem box13172_9_gram22_checked : box13172_9_gram22.checkToFrom row13172Orientation.signs (fun _ => false) box13172_9_gram21_left = true :=
  Tree.checkToFrom_split_eq box13172_9_gram22_run box13172_9_gram22_left_eq box13172_9_gram22_right_eq box13172_9_gram23_checked box13172_9_gram24_checked

private def box13172_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram21_right.bind (run row13172Orientation.signs 9 0x321032a621a3a26363a0a230213032a7a031))).map Grid.toRows)
private def box13172_9_gram29_run0 : Option (Grid 12) := box13172_9_gram29_run0Rows.map Grid.ofRows
private theorem box13172_9_gram29_run0_eq : (box13172_9_gram21_right.bind (run row13172Orientation.signs 9 0x321032a621a3a26363a0a230213032a7a031)) = box13172_9_gram29_run0 := by decide +kernel

private theorem box13172_9_gram29_run : box13172_9_gram21_right.bind (run row13172Orientation.signs 9 0x321032a621a3a26363a0a230213032a7a031) = box13172_9_gram29_run0 :=
  box13172_9_gram29_run0_eq

def box13172_9_gram29 : Tree 12 := .close 9 0x321032a621a3a26363a0a230213032a7a031
private theorem box13172_9_gram29_checked : box13172_9_gram29.checkToFrom row13172Orientation.signs (fun _ => false) box13172_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box13172_9_gram29_run (by decide +kernel)

def box13172_9_gram21 : Tree 12 := .split 8 0x63b8b341b340b140a0b4b041a0414031 3 10 (-78149006856065) box13172_9_gram22 box13172_9_gram29
private theorem box13172_9_gram21_checked : box13172_9_gram21.checkToFrom row13172Orientation.signs (fun _ => false) box13172_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box13172_9_gram21_run box13172_9_gram21_left_eq box13172_9_gram21_right_eq box13172_9_gram22_checked box13172_9_gram29_checked

def box13172_9_gram15 : Tree 12 := .split 0 0x0 3 4 (67065654833743) box13172_9_gram16 box13172_9_gram21
private theorem box13172_9_gram15_checked : box13172_9_gram15.checkToFrom row13172Orientation.signs (fun _ => false) box13172_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box13172_9_gram15_run box13172_9_gram15_left_eq box13172_9_gram15_right_eq box13172_9_gram16_checked box13172_9_gram21_checked

def box13172_9_gram1 : Tree 12 := .split 7 0xa57454baa57454baa57454baa574 3 10 (-121260085306657) box13172_9_gram2 box13172_9_gram15
private theorem box13172_9_gram1_checked : box13172_9_gram1.checkToFrom row13172Orientation.signs (fun _ => false) box13172_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box13172_9_gram1_run box13172_9_gram1_left_eq box13172_9_gram1_right_eq box13172_9_gram2_checked box13172_9_gram15_checked

private def box13172_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_9_gram0_right.bind (run row13172Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13172_9_gram30_run0 : Option (Grid 12) := box13172_9_gram30_run0Rows.map Grid.ofRows
private theorem box13172_9_gram30_run0_eq : (box13172_9_gram0_right.bind (run row13172Orientation.signs 1 0x3041)) = box13172_9_gram30_run0 := by decide +kernel

private theorem box13172_9_gram30_run : box13172_9_gram0_right.bind (run row13172Orientation.signs 1 0x3041) = box13172_9_gram30_run0 :=
  box13172_9_gram30_run0_eq

def box13172_9_gram30 : Tree 12 := .close 1 0x3041
private theorem box13172_9_gram30_checked : box13172_9_gram30.checkToFrom row13172Orientation.signs (fun _ => false) box13172_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box13172_9_gram30_run (by decide +kernel)

def box13172_9_gram0 : Tree 12 := .split 11 0xb08686b984b964b942a7a9b6b085b7a2a3726372a072 3 4 (110813902805573) box13172_9_gram1 box13172_9_gram30
private theorem box13172_9_gram0_checked : box13172_9_gram0.checkToFrom row13172Orientation.signs (fun _ => false) box13172_9_start = true :=
  Tree.checkToFrom_split_eq box13172_9_gram0_run box13172_9_gram0_left_eq box13172_9_gram0_right_eq box13172_9_gram1_checked box13172_9_gram30_checked

def box13172_9 : CoherenceTree 12 := .box box13172_9_gram0

theorem box13172_9_checked : box13172_9.withAngles row13172Pattern row13172Orientation.signs row13172Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13172Pattern) (s := row13172Orientation.signs) (cuts := row13172Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box13172_9_gram0)
    box13172_9_start_eq box13172_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

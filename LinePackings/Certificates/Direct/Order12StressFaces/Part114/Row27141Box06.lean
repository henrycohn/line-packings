module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27141 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27141_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27141Pattern row27141Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27141_6_start : Option (Grid 12) := box27141_6_startRows.map Grid.ofRows
private theorem box27141_6_start_eq : (some (angleStart row27141Pattern row27141Cuts (206004498580110, 206373934487043))) = box27141_6_start := by decide +kernel

private def box27141_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_start.bind (run row27141Orientation.signs 8 0x321042a6a04376a298b1b04190412130))).map Grid.toRows)
private def box27141_6_gram0_run0 : Option (Grid 12) := box27141_6_gram0_run0Rows.map Grid.ofRows
private theorem box27141_6_gram0_run0_eq : (box27141_6_start.bind (run row27141Orientation.signs 8 0x321042a6a04376a298b1b04190412130)) = box27141_6_gram0_run0 := by decide +kernel

private theorem box27141_6_gram0_run : box27141_6_start.bind (run row27141Orientation.signs 8 0x321042a6a04376a298b1b04190412130) = box27141_6_gram0_run0 :=
  box27141_6_gram0_run0_eq

private def box27141_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram0_run0 0 0 1 6 (115447380884958) false).map Grid.toRows)
private def box27141_6_gram0_left : Option (Grid 12) := box27141_6_gram0_leftRows.map Grid.ofRows
private theorem box27141_6_gram0_left_eq : splitChild? row27141Orientation.signs box27141_6_gram0_run0 0 0 1 6 (115447380884958) false = box27141_6_gram0_left := by decide +kernel

private def box27141_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram0_run0 0 0 1 6 (115447380884958) true).map Grid.toRows)
private def box27141_6_gram0_right : Option (Grid 12) := box27141_6_gram0_rightRows.map Grid.ofRows
private theorem box27141_6_gram0_right_eq : splitChild? row27141Orientation.signs box27141_6_gram0_run0 0 0 1 6 (115447380884958) true = box27141_6_gram0_right := by decide +kernel

private def box27141_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram0_left.bind (run row27141Orientation.signs 2 0xa1656351))).map Grid.toRows)
private def box27141_6_gram1_run0 : Option (Grid 12) := box27141_6_gram1_run0Rows.map Grid.ofRows
private theorem box27141_6_gram1_run0_eq : (box27141_6_gram0_left.bind (run row27141Orientation.signs 2 0xa1656351)) = box27141_6_gram1_run0 := by decide +kernel

private theorem box27141_6_gram1_run : box27141_6_gram0_left.bind (run row27141Orientation.signs 2 0xa1656351) = box27141_6_gram1_run0 :=
  box27141_6_gram1_run0_eq

private def box27141_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram1_run0 0 0 4 6 (-78566518892097) false).map Grid.toRows)
private def box27141_6_gram1_left : Option (Grid 12) := box27141_6_gram1_leftRows.map Grid.ofRows
private theorem box27141_6_gram1_left_eq : splitChild? row27141Orientation.signs box27141_6_gram1_run0 0 0 4 6 (-78566518892097) false = box27141_6_gram1_left := by decide +kernel

private def box27141_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram1_run0 0 0 4 6 (-78566518892097) true).map Grid.toRows)
private def box27141_6_gram1_right : Option (Grid 12) := box27141_6_gram1_rightRows.map Grid.ofRows
private theorem box27141_6_gram1_right_eq : splitChild? row27141Orientation.signs box27141_6_gram1_run0 0 0 4 6 (-78566518892097) true = box27141_6_gram1_right := by decide +kernel

private def box27141_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram1_left.bind (run row27141Orientation.signs 6 0x64a993a4a964865363a4a694))).map Grid.toRows)
private def box27141_6_gram2_run0 : Option (Grid 12) := box27141_6_gram2_run0Rows.map Grid.ofRows
private theorem box27141_6_gram2_run0_eq : (box27141_6_gram1_left.bind (run row27141Orientation.signs 6 0x64a993a4a964865363a4a694)) = box27141_6_gram2_run0 := by decide +kernel

private theorem box27141_6_gram2_run : box27141_6_gram1_left.bind (run row27141Orientation.signs 6 0x64a993a4a964865363a4a694) = box27141_6_gram2_run0 :=
  box27141_6_gram2_run0_eq

private def box27141_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram2_run0 0 0 1 6 (69984104083915) false).map Grid.toRows)
private def box27141_6_gram2_left : Option (Grid 12) := box27141_6_gram2_leftRows.map Grid.ofRows
private theorem box27141_6_gram2_left_eq : splitChild? row27141Orientation.signs box27141_6_gram2_run0 0 0 1 6 (69984104083915) false = box27141_6_gram2_left := by decide +kernel

private def box27141_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram2_run0 0 0 1 6 (69984104083915) true).map Grid.toRows)
private def box27141_6_gram2_right : Option (Grid 12) := box27141_6_gram2_rightRows.map Grid.ofRows
private theorem box27141_6_gram2_right_eq : splitChild? row27141Orientation.signs box27141_6_gram2_run0 0 0 1 6 (69984104083915) true = box27141_6_gram2_right := by decide +kernel

private def box27141_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961))).map Grid.toRows)
private def box27141_6_gram3_run0 : Option (Grid 12) := box27141_6_gram3_run0Rows.map Grid.ofRows
private theorem box27141_6_gram3_run0_eq : (box27141_6_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961)) = box27141_6_gram3_run0 := by decide +kernel

private theorem box27141_6_gram3_run : box27141_6_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961) = box27141_6_gram3_run0 :=
  box27141_6_gram3_run0_eq

def box27141_6_gram3 : Tree 12 := .close 2 0xa694a961
private theorem box27141_6_gram3_checked : box27141_6_gram3.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box27141_6_gram3_run (by decide +kernel)

private theorem box27141_6_gram4_run : box27141_6_gram2_right.bind (run row27141Orientation.signs 0 0x0) = box27141_6_gram2_right :=
  run_from_zero row27141Orientation.signs 0 box27141_6_gram2_right

private def box27141_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram2_right 0 0 4 6 (-106114751678977) false).map Grid.toRows)
private def box27141_6_gram4_left : Option (Grid 12) := box27141_6_gram4_leftRows.map Grid.ofRows
private theorem box27141_6_gram4_left_eq : splitChild? row27141Orientation.signs box27141_6_gram2_right 0 0 4 6 (-106114751678977) false = box27141_6_gram4_left := by decide +kernel

private def box27141_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram2_right 0 0 4 6 (-106114751678977) true).map Grid.toRows)
private def box27141_6_gram4_right : Option (Grid 12) := box27141_6_gram4_rightRows.map Grid.ofRows
private theorem box27141_6_gram4_right_eq : splitChild? row27141Orientation.signs box27141_6_gram2_right 0 0 4 6 (-106114751678977) true = box27141_6_gram4_right := by decide +kernel

private def box27141_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram4_left.bind (run row27141Orientation.signs 8 0xa694a96393a663a5a36563a4a694a964))).map Grid.toRows)
private def box27141_6_gram5_run0 : Option (Grid 12) := box27141_6_gram5_run0Rows.map Grid.ofRows
private theorem box27141_6_gram5_run0_eq : (box27141_6_gram4_left.bind (run row27141Orientation.signs 8 0xa694a96393a663a5a36563a4a694a964)) = box27141_6_gram5_run0 := by decide +kernel

private theorem box27141_6_gram5_run : box27141_6_gram4_left.bind (run row27141Orientation.signs 8 0xa694a96393a663a5a36563a4a694a964) = box27141_6_gram5_run0 :=
  box27141_6_gram5_run0_eq

def box27141_6_gram5 : Tree 12 := .close 8 0xa694a96393a663a5a36563a4a694a964
private theorem box27141_6_gram5_checked : box27141_6_gram5.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box27141_6_gram5_run (by decide +kernel)

private def box27141_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram4_right.bind (run row27141Orientation.signs 32 0x21a5a1652165618452a3a27384635263216363a273826382a6328261862132a0213082a7a28732a6a263a062a861826132a0a2878653a86182618541a06454a38463a1638691216086946094a36484935463984390436394936493a46394a964))).map Grid.toRows)
private def box27141_6_gram6_run0 : Option (Grid 12) := box27141_6_gram6_run0Rows.map Grid.ofRows
private theorem box27141_6_gram6_run0_eq : (box27141_6_gram4_right.bind (run row27141Orientation.signs 32 0x21a5a1652165618452a3a27384635263216363a273826382a6328261862132a0213082a7a28732a6a263a062a861826132a0a2878653a86182618541a06454a38463a1638691216086946094a36484935463984390436394936493a46394a964)) = box27141_6_gram6_run0 := by decide +kernel

private def box27141_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram6_run0.bind (run row27141Orientation.signs 16 0x21a5a1652165618452a3a27384635263216363a273826382a6328261862132a0))).map Grid.toRows)
private def box27141_6_gram6_run32 : Option (Grid 12) := box27141_6_gram6_run32Rows.map Grid.ofRows
private theorem box27141_6_gram6_run32_eq : (box27141_6_gram6_run0.bind (run row27141Orientation.signs 16 0x21a5a1652165618452a3a27384635263216363a273826382a6328261862132a0)) = box27141_6_gram6_run32 := by decide +kernel

private theorem box27141_6_gram6_run : box27141_6_gram4_right.bind (run row27141Orientation.signs 48 0x21a5a1652165618452a3a27384635263216363a273826382a6328261862132a0213082a7a28732a6a263a062a861826132a0a2878653a86182618541a06454a38463a1638691216086946094a36484935463984390436394936493a46394a964) = box27141_6_gram6_run32 :=
  run_from_eq row27141Orientation.signs 32 16 0x21a5a1652165618452a3a27384635263216363a273826382a6328261862132a0213082a7a28732a6a263a062a861826132a0a2878653a86182618541a06454a38463a1638691216086946094a36484935463984390436394936493a46394a964 box27141_6_gram6_run0_eq (box27141_6_gram6_run32_eq)

def box27141_6_gram6 : Tree 12 := .close 48 0x21a5a1652165618452a3a27384635263216363a273826382a6328261862132a0213082a7a28732a6a263a062a861826132a0a2878653a86182618541a06454a38463a1638691216086946094a36484935463984390436394936493a46394a964
private theorem box27141_6_gram6_checked : box27141_6_gram6.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box27141_6_gram6_run (by decide +kernel)

def box27141_6_gram4 : Tree 12 := .split 0 0x0 4 6 (-106114751678977) box27141_6_gram5 box27141_6_gram6
private theorem box27141_6_gram4_checked : box27141_6_gram4.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box27141_6_gram4_run box27141_6_gram4_left_eq box27141_6_gram4_right_eq box27141_6_gram5_checked box27141_6_gram6_checked

def box27141_6_gram2 : Tree 12 := .split 6 0x64a993a4a964865363a4a694 1 6 (69984104083915) box27141_6_gram3 box27141_6_gram4
private theorem box27141_6_gram2_checked : box27141_6_gram2.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27141_6_gram2_run box27141_6_gram2_left_eq box27141_6_gram2_right_eq box27141_6_gram3_checked box27141_6_gram4_checked

private theorem box27141_6_gram7_run : box27141_6_gram1_right.bind (run row27141Orientation.signs 0 0x0) = box27141_6_gram1_right :=
  run_from_zero row27141Orientation.signs 0 box27141_6_gram1_right

private def box27141_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram1_right 0 0 1 6 (69984104083915) false).map Grid.toRows)
private def box27141_6_gram7_left : Option (Grid 12) := box27141_6_gram7_leftRows.map Grid.ofRows
private theorem box27141_6_gram7_left_eq : splitChild? row27141Orientation.signs box27141_6_gram1_right 0 0 1 6 (69984104083915) false = box27141_6_gram7_left := by decide +kernel

private def box27141_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram1_right 0 0 1 6 (69984104083915) true).map Grid.toRows)
private def box27141_6_gram7_right : Option (Grid 12) := box27141_6_gram7_rightRows.map Grid.ofRows
private theorem box27141_6_gram7_right_eq : splitChild? row27141Orientation.signs box27141_6_gram1_right 0 0 1 6 (69984104083915) true = box27141_6_gram7_right := by decide +kernel

private def box27141_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram7_left.bind (run row27141Orientation.signs 6 0xb1a5b165a165a164b691ba61))).map Grid.toRows)
private def box27141_6_gram8_run0 : Option (Grid 12) := box27141_6_gram8_run0Rows.map Grid.ofRows
private theorem box27141_6_gram8_run0_eq : (box27141_6_gram7_left.bind (run row27141Orientation.signs 6 0xb1a5b165a165a164b691ba61)) = box27141_6_gram8_run0 := by decide +kernel

private theorem box27141_6_gram8_run : box27141_6_gram7_left.bind (run row27141Orientation.signs 6 0xb1a5b165a165a164b691ba61) = box27141_6_gram8_run0 :=
  box27141_6_gram8_run0_eq

def box27141_6_gram8 : Tree 12 := .close 6 0xb1a5b165a165a164b691ba61
private theorem box27141_6_gram8_checked : box27141_6_gram8.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box27141_6_gram8_run (by decide +kernel)

private theorem box27141_6_gram9_run : box27141_6_gram7_right.bind (run row27141Orientation.signs 0 0x0) = box27141_6_gram7_right :=
  run_from_zero row27141Orientation.signs 0 box27141_6_gram7_right

private def box27141_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram7_right 0 0 4 6 (-49315313489038) false).map Grid.toRows)
private def box27141_6_gram9_left : Option (Grid 12) := box27141_6_gram9_leftRows.map Grid.ofRows
private theorem box27141_6_gram9_left_eq : splitChild? row27141Orientation.signs box27141_6_gram7_right 0 0 4 6 (-49315313489038) false = box27141_6_gram9_left := by decide +kernel

private def box27141_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram7_right 0 0 4 6 (-49315313489038) true).map Grid.toRows)
private def box27141_6_gram9_right : Option (Grid 12) := box27141_6_gram9_rightRows.map Grid.ofRows
private theorem box27141_6_gram9_right_eq : splitChild? row27141Orientation.signs box27141_6_gram7_right 0 0 4 6 (-49315313489038) true = box27141_6_gram9_right := by decide +kernel

private def box27141_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram9_left.bind (run row27141Orientation.signs 4 0x639493a463a4a964))).map Grid.toRows)
private def box27141_6_gram10_run0 : Option (Grid 12) := box27141_6_gram10_run0Rows.map Grid.ofRows
private theorem box27141_6_gram10_run0_eq : (box27141_6_gram9_left.bind (run row27141Orientation.signs 4 0x639493a463a4a964)) = box27141_6_gram10_run0 := by decide +kernel

private theorem box27141_6_gram10_run : box27141_6_gram9_left.bind (run row27141Orientation.signs 4 0x639493a463a4a964) = box27141_6_gram10_run0 :=
  box27141_6_gram10_run0_eq

private def box27141_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram10_run0 0 0 1 6 (92715742484436) false).map Grid.toRows)
private def box27141_6_gram10_left : Option (Grid 12) := box27141_6_gram10_leftRows.map Grid.ofRows
private theorem box27141_6_gram10_left_eq : splitChild? row27141Orientation.signs box27141_6_gram10_run0 0 0 1 6 (92715742484436) false = box27141_6_gram10_left := by decide +kernel

private def box27141_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram10_run0 0 0 1 6 (92715742484436) true).map Grid.toRows)
private def box27141_6_gram10_right : Option (Grid 12) := box27141_6_gram10_rightRows.map Grid.ofRows
private theorem box27141_6_gram10_right_eq : splitChild? row27141Orientation.signs box27141_6_gram10_run0 0 0 1 6 (92715742484436) true = box27141_6_gram10_right := by decide +kernel

private def box27141_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram10_left.bind (run row27141Orientation.signs 1 0x6341))).map Grid.toRows)
private def box27141_6_gram11_run0 : Option (Grid 12) := box27141_6_gram11_run0Rows.map Grid.ofRows
private theorem box27141_6_gram11_run0_eq : (box27141_6_gram10_left.bind (run row27141Orientation.signs 1 0x6341)) = box27141_6_gram11_run0 := by decide +kernel

private theorem box27141_6_gram11_run : box27141_6_gram10_left.bind (run row27141Orientation.signs 1 0x6341) = box27141_6_gram11_run0 :=
  box27141_6_gram11_run0_eq

def box27141_6_gram11 : Tree 12 := .close 1 0x6341
private theorem box27141_6_gram11_checked : box27141_6_gram11.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box27141_6_gram11_run (by decide +kernel)

private theorem box27141_6_gram12_run : box27141_6_gram10_right.bind (run row27141Orientation.signs 0 0x0) = box27141_6_gram10_right :=
  run_from_zero row27141Orientation.signs 0 box27141_6_gram10_right

private def box27141_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram10_right 0 0 4 6 (-63940916190568) false).map Grid.toRows)
private def box27141_6_gram12_left : Option (Grid 12) := box27141_6_gram12_leftRows.map Grid.ofRows
private theorem box27141_6_gram12_left_eq : splitChild? row27141Orientation.signs box27141_6_gram10_right 0 0 4 6 (-63940916190568) false = box27141_6_gram12_left := by decide +kernel

private def box27141_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram10_right 0 0 4 6 (-63940916190568) true).map Grid.toRows)
private def box27141_6_gram12_right : Option (Grid 12) := box27141_6_gram12_rightRows.map Grid.ofRows
private theorem box27141_6_gram12_right_eq : splitChild? row27141Orientation.signs box27141_6_gram10_right 0 0 4 6 (-63940916190568) true = box27141_6_gram12_right := by decide +kernel

private def box27141_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram12_left.bind (run row27141Orientation.signs 4 0x4361634163a46394))).map Grid.toRows)
private def box27141_6_gram13_run0 : Option (Grid 12) := box27141_6_gram13_run0Rows.map Grid.ofRows
private theorem box27141_6_gram13_run0_eq : (box27141_6_gram12_left.bind (run row27141Orientation.signs 4 0x4361634163a46394)) = box27141_6_gram13_run0 := by decide +kernel

private theorem box27141_6_gram13_run : box27141_6_gram12_left.bind (run row27141Orientation.signs 4 0x4361634163a46394) = box27141_6_gram13_run0 :=
  box27141_6_gram13_run0_eq

def box27141_6_gram13 : Tree 12 := .close 4 0x4361634163a46394
private theorem box27141_6_gram13_checked : box27141_6_gram13.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box27141_6_gram13_run (by decide +kernel)

private def box27141_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram12_right.bind (run row27141Orientation.signs 2 0x43616341))).map Grid.toRows)
private def box27141_6_gram14_run0 : Option (Grid 12) := box27141_6_gram14_run0Rows.map Grid.ofRows
private theorem box27141_6_gram14_run0_eq : (box27141_6_gram12_right.bind (run row27141Orientation.signs 2 0x43616341)) = box27141_6_gram14_run0 := by decide +kernel

private theorem box27141_6_gram14_run : box27141_6_gram12_right.bind (run row27141Orientation.signs 2 0x43616341) = box27141_6_gram14_run0 :=
  box27141_6_gram14_run0_eq

def box27141_6_gram14 : Tree 12 := .close 2 0x43616341
private theorem box27141_6_gram14_checked : box27141_6_gram14.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box27141_6_gram14_run (by decide +kernel)

def box27141_6_gram12 : Tree 12 := .split 0 0x0 4 6 (-63940916190568) box27141_6_gram13 box27141_6_gram14
private theorem box27141_6_gram12_checked : box27141_6_gram12.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box27141_6_gram12_run box27141_6_gram12_left_eq box27141_6_gram12_right_eq box27141_6_gram13_checked box27141_6_gram14_checked

def box27141_6_gram10 : Tree 12 := .split 4 0x639493a463a4a964 1 6 (92715742484436) box27141_6_gram11 box27141_6_gram12
private theorem box27141_6_gram10_checked : box27141_6_gram10.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box27141_6_gram10_run box27141_6_gram10_left_eq box27141_6_gram10_right_eq box27141_6_gram11_checked box27141_6_gram12_checked

private def box27141_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram9_right.bind (run row27141Orientation.signs 17 0xb640b410b064b08380616041863186b9b4a5b3a56043b6a154a163a1ba61ba41a164))).map Grid.toRows)
private def box27141_6_gram15_run0 : Option (Grid 12) := box27141_6_gram15_run0Rows.map Grid.ofRows
private theorem box27141_6_gram15_run0_eq : (box27141_6_gram9_right.bind (run row27141Orientation.signs 17 0xb640b410b064b08380616041863186b9b4a5b3a56043b6a154a163a1ba61ba41a164)) = box27141_6_gram15_run0 := by decide +kernel

private theorem box27141_6_gram15_run : box27141_6_gram9_right.bind (run row27141Orientation.signs 17 0xb640b410b064b08380616041863186b9b4a5b3a56043b6a154a163a1ba61ba41a164) = box27141_6_gram15_run0 :=
  box27141_6_gram15_run0_eq

def box27141_6_gram15 : Tree 12 := .close 17 0xb640b410b064b08380616041863186b9b4a5b3a56043b6a154a163a1ba61ba41a164
private theorem box27141_6_gram15_checked : box27141_6_gram15.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box27141_6_gram15_run (by decide +kernel)

def box27141_6_gram9 : Tree 12 := .split 0 0x0 4 6 (-49315313489038) box27141_6_gram10 box27141_6_gram15
private theorem box27141_6_gram9_checked : box27141_6_gram9.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box27141_6_gram9_run box27141_6_gram9_left_eq box27141_6_gram9_right_eq box27141_6_gram10_checked box27141_6_gram15_checked

def box27141_6_gram7 : Tree 12 := .split 0 0x0 1 6 (69984104083915) box27141_6_gram8 box27141_6_gram9
private theorem box27141_6_gram7_checked : box27141_6_gram7.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box27141_6_gram7_run box27141_6_gram7_left_eq box27141_6_gram7_right_eq box27141_6_gram8_checked box27141_6_gram9_checked

def box27141_6_gram1 : Tree 12 := .split 2 0xa1656351 4 6 (-78566518892097) box27141_6_gram2 box27141_6_gram7
private theorem box27141_6_gram1_checked : box27141_6_gram1.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27141_6_gram1_run box27141_6_gram1_left_eq box27141_6_gram1_right_eq box27141_6_gram2_checked box27141_6_gram7_checked

private def box27141_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram0_right.bind (run row27141Orientation.signs 2 0x86b9b691))).map Grid.toRows)
private def box27141_6_gram16_run0 : Option (Grid 12) := box27141_6_gram16_run0Rows.map Grid.ofRows
private theorem box27141_6_gram16_run0_eq : (box27141_6_gram0_right.bind (run row27141Orientation.signs 2 0x86b9b691)) = box27141_6_gram16_run0 := by decide +kernel

private theorem box27141_6_gram16_run : box27141_6_gram0_right.bind (run row27141Orientation.signs 2 0x86b9b691) = box27141_6_gram16_run0 :=
  box27141_6_gram16_run0_eq

private def box27141_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram16_run0 0 0 4 6 (-78566518892097) false).map Grid.toRows)
private def box27141_6_gram16_left : Option (Grid 12) := box27141_6_gram16_leftRows.map Grid.ofRows
private theorem box27141_6_gram16_left_eq : splitChild? row27141Orientation.signs box27141_6_gram16_run0 0 0 4 6 (-78566518892097) false = box27141_6_gram16_left := by decide +kernel

private def box27141_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram16_run0 0 0 4 6 (-78566518892097) true).map Grid.toRows)
private def box27141_6_gram16_right : Option (Grid 12) := box27141_6_gram16_rightRows.map Grid.ofRows
private theorem box27141_6_gram16_right_eq : splitChild? row27141Orientation.signs box27141_6_gram16_run0 0 0 4 6 (-78566518892097) true = box27141_6_gram16_right := by decide +kernel

private def box27141_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram16_left.bind (run row27141Orientation.signs 6 0x93a463a4a694a964a1646041))).map Grid.toRows)
private def box27141_6_gram17_run0 : Option (Grid 12) := box27141_6_gram17_run0Rows.map Grid.ofRows
private theorem box27141_6_gram17_run0_eq : (box27141_6_gram16_left.bind (run row27141Orientation.signs 6 0x93a463a4a694a964a1646041)) = box27141_6_gram17_run0 := by decide +kernel

private theorem box27141_6_gram17_run : box27141_6_gram16_left.bind (run row27141Orientation.signs 6 0x93a463a4a694a964a1646041) = box27141_6_gram17_run0 :=
  box27141_6_gram17_run0_eq

private def box27141_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram17_run0 0 0 4 6 (-105327318378686) false).map Grid.toRows)
private def box27141_6_gram17_left : Option (Grid 12) := box27141_6_gram17_leftRows.map Grid.ofRows
private theorem box27141_6_gram17_left_eq : splitChild? row27141Orientation.signs box27141_6_gram17_run0 0 0 4 6 (-105327318378686) false = box27141_6_gram17_left := by decide +kernel

private def box27141_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram17_run0 0 0 4 6 (-105327318378686) true).map Grid.toRows)
private def box27141_6_gram17_right : Option (Grid 12) := box27141_6_gram17_rightRows.map Grid.ofRows
private theorem box27141_6_gram17_right_eq : splitChild? row27141Orientation.signs box27141_6_gram17_run0 0 0 4 6 (-105327318378686) true = box27141_6_gram17_right := by decide +kernel

private def box27141_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram17_left.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_6_gram18_run0 : Option (Grid 12) := box27141_6_gram18_run0Rows.map Grid.ofRows
private theorem box27141_6_gram18_run0_eq : (box27141_6_gram17_left.bind (run row27141Orientation.signs 1 0x6041)) = box27141_6_gram18_run0 := by decide +kernel

private theorem box27141_6_gram18_run : box27141_6_gram17_left.bind (run row27141Orientation.signs 1 0x6041) = box27141_6_gram18_run0 :=
  box27141_6_gram18_run0_eq

def box27141_6_gram18 : Tree 12 := .close 1 0x6041
private theorem box27141_6_gram18_checked : box27141_6_gram18.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box27141_6_gram18_run (by decide +kernel)

private def box27141_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram17_right.bind (run row27141Orientation.signs 19 0x869484638694846386948463869484639843904386318694639493648493614393a46394a964))).map Grid.toRows)
private def box27141_6_gram19_run0 : Option (Grid 12) := box27141_6_gram19_run0Rows.map Grid.ofRows
private theorem box27141_6_gram19_run0_eq : (box27141_6_gram17_right.bind (run row27141Orientation.signs 19 0x869484638694846386948463869484639843904386318694639493648493614393a46394a964)) = box27141_6_gram19_run0 := by decide +kernel

private theorem box27141_6_gram19_run : box27141_6_gram17_right.bind (run row27141Orientation.signs 19 0x869484638694846386948463869484639843904386318694639493648493614393a46394a964) = box27141_6_gram19_run0 :=
  box27141_6_gram19_run0_eq

private def box27141_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram19_run0 0 0 1 6 (139912134749174) false).map Grid.toRows)
private def box27141_6_gram19_left : Option (Grid 12) := box27141_6_gram19_leftRows.map Grid.ofRows
private theorem box27141_6_gram19_left_eq : splitChild? row27141Orientation.signs box27141_6_gram19_run0 0 0 1 6 (139912134749174) false = box27141_6_gram19_left := by decide +kernel

private def box27141_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram19_run0 0 0 1 6 (139912134749174) true).map Grid.toRows)
private def box27141_6_gram19_right : Option (Grid 12) := box27141_6_gram19_rightRows.map Grid.ofRows
private theorem box27141_6_gram19_right_eq : splitChild? row27141Orientation.signs box27141_6_gram19_run0 0 0 1 6 (139912134749174) true = box27141_6_gram19_right := by decide +kernel

private def box27141_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram19_left.bind (run row27141Orientation.signs 9 0x6094906460a2a062a287a891826186312160))).map Grid.toRows)
private def box27141_6_gram20_run0 : Option (Grid 12) := box27141_6_gram20_run0Rows.map Grid.ofRows
private theorem box27141_6_gram20_run0_eq : (box27141_6_gram19_left.bind (run row27141Orientation.signs 9 0x6094906460a2a062a287a891826186312160)) = box27141_6_gram20_run0 := by decide +kernel

private theorem box27141_6_gram20_run : box27141_6_gram19_left.bind (run row27141Orientation.signs 9 0x6094906460a2a062a287a891826186312160) = box27141_6_gram20_run0 :=
  box27141_6_gram20_run0_eq

def box27141_6_gram20 : Tree 12 := .close 9 0x6094906460a2a062a287a891826186312160
private theorem box27141_6_gram20_checked : box27141_6_gram20.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box27141_6_gram20_run (by decide +kernel)

private def box27141_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram19_right.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_6_gram21_run0 : Option (Grid 12) := box27141_6_gram21_run0Rows.map Grid.ofRows
private theorem box27141_6_gram21_run0_eq : (box27141_6_gram19_right.bind (run row27141Orientation.signs 1 0x6041)) = box27141_6_gram21_run0 := by decide +kernel

private theorem box27141_6_gram21_run : box27141_6_gram19_right.bind (run row27141Orientation.signs 1 0x6041) = box27141_6_gram21_run0 :=
  box27141_6_gram21_run0_eq

def box27141_6_gram21 : Tree 12 := .close 1 0x6041
private theorem box27141_6_gram21_checked : box27141_6_gram21.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box27141_6_gram21_run (by decide +kernel)

def box27141_6_gram19 : Tree 12 := .split 19 0x869484638694846386948463869484639843904386318694639493648493614393a46394a964 1 6 (139912134749174) box27141_6_gram20 box27141_6_gram21
private theorem box27141_6_gram19_checked : box27141_6_gram19.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box27141_6_gram19_run box27141_6_gram19_left_eq box27141_6_gram19_right_eq box27141_6_gram20_checked box27141_6_gram21_checked

def box27141_6_gram17 : Tree 12 := .split 6 0x93a463a4a694a964a1646041 4 6 (-105327318378686) box27141_6_gram18 box27141_6_gram19
private theorem box27141_6_gram17_checked : box27141_6_gram17.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box27141_6_gram17_run box27141_6_gram17_left_eq box27141_6_gram17_right_eq box27141_6_gram18_checked box27141_6_gram19_checked

private theorem box27141_6_gram22_run : box27141_6_gram16_right.bind (run row27141Orientation.signs 0 0x0) = box27141_6_gram16_right :=
  run_from_zero row27141Orientation.signs 0 box27141_6_gram16_right

private def box27141_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram16_right 0 0 1 6 (160910657686000) false).map Grid.toRows)
private def box27141_6_gram22_left : Option (Grid 12) := box27141_6_gram22_leftRows.map Grid.ofRows
private theorem box27141_6_gram22_left_eq : splitChild? row27141Orientation.signs box27141_6_gram16_right 0 0 1 6 (160910657686000) false = box27141_6_gram22_left := by decide +kernel

private def box27141_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram16_right 0 0 1 6 (160910657686000) true).map Grid.toRows)
private def box27141_6_gram22_right : Option (Grid 12) := box27141_6_gram22_rightRows.map Grid.ofRows
private theorem box27141_6_gram22_right_eq : splitChild? row27141Orientation.signs box27141_6_gram16_right 0 0 1 6 (160910657686000) true = box27141_6_gram22_right := by decide +kernel

private theorem box27141_6_gram23_run : box27141_6_gram22_left.bind (run row27141Orientation.signs 0 0x0) = box27141_6_gram22_left :=
  run_from_zero row27141Orientation.signs 0 box27141_6_gram22_left

private def box27141_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram22_left 0 0 4 6 (-49315313489038) false).map Grid.toRows)
private def box27141_6_gram23_left : Option (Grid 12) := box27141_6_gram23_leftRows.map Grid.ofRows
private theorem box27141_6_gram23_left_eq : splitChild? row27141Orientation.signs box27141_6_gram22_left 0 0 4 6 (-49315313489038) false = box27141_6_gram23_left := by decide +kernel

private def box27141_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram22_left 0 0 4 6 (-49315313489038) true).map Grid.toRows)
private def box27141_6_gram23_right : Option (Grid 12) := box27141_6_gram23_rightRows.map Grid.ofRows
private theorem box27141_6_gram23_right_eq : splitChild? row27141Orientation.signs box27141_6_gram22_left 0 0 4 6 (-49315313489038) true = box27141_6_gram23_right := by decide +kernel

private def box27141_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram23_left.bind (run row27141Orientation.signs 5 0xa04193a463a4a964a164))).map Grid.toRows)
private def box27141_6_gram24_run0 : Option (Grid 12) := box27141_6_gram24_run0Rows.map Grid.ofRows
private theorem box27141_6_gram24_run0_eq : (box27141_6_gram23_left.bind (run row27141Orientation.signs 5 0xa04193a463a4a964a164)) = box27141_6_gram24_run0 := by decide +kernel

private theorem box27141_6_gram24_run : box27141_6_gram23_left.bind (run row27141Orientation.signs 5 0xa04193a463a4a964a164) = box27141_6_gram24_run0 :=
  box27141_6_gram24_run0_eq

private def box27141_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram24_run0 0 0 1 6 (138179019285479) false).map Grid.toRows)
private def box27141_6_gram24_left : Option (Grid 12) := box27141_6_gram24_leftRows.map Grid.ofRows
private theorem box27141_6_gram24_left_eq : splitChild? row27141Orientation.signs box27141_6_gram24_run0 0 0 1 6 (138179019285479) false = box27141_6_gram24_left := by decide +kernel

private def box27141_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram24_run0 0 0 1 6 (138179019285479) true).map Grid.toRows)
private def box27141_6_gram24_right : Option (Grid 12) := box27141_6_gram24_rightRows.map Grid.ofRows
private theorem box27141_6_gram24_right_eq : splitChild? row27141Orientation.signs box27141_6_gram24_run0 0 0 1 6 (138179019285479) true = box27141_6_gram24_right := by decide +kernel

private def box27141_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram24_left.bind (run row27141Orientation.signs 1 0x5061))).map Grid.toRows)
private def box27141_6_gram25_run0 : Option (Grid 12) := box27141_6_gram25_run0Rows.map Grid.ofRows
private theorem box27141_6_gram25_run0_eq : (box27141_6_gram24_left.bind (run row27141Orientation.signs 1 0x5061)) = box27141_6_gram25_run0 := by decide +kernel

private theorem box27141_6_gram25_run : box27141_6_gram24_left.bind (run row27141Orientation.signs 1 0x5061) = box27141_6_gram25_run0 :=
  box27141_6_gram25_run0_eq

private def box27141_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram25_run0 0 0 4 6 (-63940916190568) false).map Grid.toRows)
private def box27141_6_gram25_left : Option (Grid 12) := box27141_6_gram25_leftRows.map Grid.ofRows
private theorem box27141_6_gram25_left_eq : splitChild? row27141Orientation.signs box27141_6_gram25_run0 0 0 4 6 (-63940916190568) false = box27141_6_gram25_left := by decide +kernel

private def box27141_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram25_run0 0 0 4 6 (-63940916190568) true).map Grid.toRows)
private def box27141_6_gram25_right : Option (Grid 12) := box27141_6_gram25_rightRows.map Grid.ofRows
private theorem box27141_6_gram25_right_eq : splitChild? row27141Orientation.signs box27141_6_gram25_run0 0 0 4 6 (-63940916190568) true = box27141_6_gram25_right := by decide +kernel

private def box27141_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram25_left.bind (run row27141Orientation.signs 32 0x21b882a7b265b165216552a3a863a2635263b681b281826186212130321082a7216552a3a26332a02130a287a263a062b291826192a032a0a2878694a263a891826132a0325098408430a28786948094826152619840843086948094984084302130a8918091609490646094a9648493a0439043a3649364a0415041863163a46394a1645461))).map Grid.toRows)
private def box27141_6_gram26_run0 : Option (Grid 12) := box27141_6_gram26_run0Rows.map Grid.ofRows
private theorem box27141_6_gram26_run0_eq : (box27141_6_gram25_left.bind (run row27141Orientation.signs 32 0x21b882a7b265b165216552a3a863a2635263b681b281826186212130321082a7216552a3a26332a02130a287a263a062b291826192a032a0a2878694a263a891826132a0325098408430a28786948094826152619840843086948094984084302130a8918091609490646094a9648493a0439043a3649364a0415041863163a46394a1645461)) = box27141_6_gram26_run0 := by decide +kernel

private def box27141_6_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram26_run0.bind (run row27141Orientation.signs 32 0x21b882a7b265b165216552a3a863a2635263b681b281826186212130321082a7216552a3a26332a02130a287a263a062b291826192a032a0a2878694a263a891826132a03250))).map Grid.toRows)
private def box27141_6_gram26_run32 : Option (Grid 12) := box27141_6_gram26_run32Rows.map Grid.ofRows
private theorem box27141_6_gram26_run32_eq : (box27141_6_gram26_run0.bind (run row27141Orientation.signs 32 0x21b882a7b265b165216552a3a863a2635263b681b281826186212130321082a7216552a3a26332a02130a287a263a062b291826192a032a0a2878694a263a891826132a03250)) = box27141_6_gram26_run32 := by decide +kernel

private def box27141_6_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram26_run32.bind (run row27141Orientation.signs 3 0x21b882a7b265))).map Grid.toRows)
private def box27141_6_gram26_run64 : Option (Grid 12) := box27141_6_gram26_run64Rows.map Grid.ofRows
private theorem box27141_6_gram26_run64_eq : (box27141_6_gram26_run32.bind (run row27141Orientation.signs 3 0x21b882a7b265)) = box27141_6_gram26_run64 := by decide +kernel

private theorem box27141_6_gram26_run : box27141_6_gram25_left.bind (run row27141Orientation.signs 67 0x21b882a7b265b165216552a3a863a2635263b681b281826186212130321082a7216552a3a26332a02130a287a263a062b291826192a032a0a2878694a263a891826132a0325098408430a28786948094826152619840843086948094984084302130a8918091609490646094a9648493a0439043a3649364a0415041863163a46394a1645461) = box27141_6_gram26_run64 :=
  run_from_eq row27141Orientation.signs 32 35 0x21b882a7b265b165216552a3a863a2635263b681b281826186212130321082a7216552a3a26332a02130a287a263a062b291826192a032a0a2878694a263a891826132a0325098408430a28786948094826152619840843086948094984084302130a8918091609490646094a9648493a0439043a3649364a0415041863163a46394a1645461 box27141_6_gram26_run0_eq (run_from_eq row27141Orientation.signs 32 3 0x21b882a7b265b165216552a3a863a2635263b681b281826186212130321082a7216552a3a26332a02130a287a263a062b291826192a032a0a2878694a263a891826132a03250 box27141_6_gram26_run32_eq (box27141_6_gram26_run64_eq))

def box27141_6_gram26 : Tree 12 := .close 67 0x21b882a7b265b165216552a3a863a2635263b681b281826186212130321082a7216552a3a26332a02130a287a263a062b291826192a032a0a2878694a263a891826132a0325098408430a28786948094826152619840843086948094984084302130a8918091609490646094a9648493a0439043a3649364a0415041863163a46394a1645461
private theorem box27141_6_gram26_checked : box27141_6_gram26.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box27141_6_gram26_run (by decide +kernel)

private def box27141_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram25_right.bind (run row27141Orientation.signs 4 0x93a490a46394a964))).map Grid.toRows)
private def box27141_6_gram27_run0 : Option (Grid 12) := box27141_6_gram27_run0Rows.map Grid.ofRows
private theorem box27141_6_gram27_run0_eq : (box27141_6_gram25_right.bind (run row27141Orientation.signs 4 0x93a490a46394a964)) = box27141_6_gram27_run0 := by decide +kernel

private theorem box27141_6_gram27_run : box27141_6_gram25_right.bind (run row27141Orientation.signs 4 0x93a490a46394a964) = box27141_6_gram27_run0 :=
  box27141_6_gram27_run0_eq

private def box27141_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram27_run0 0 0 1 6 (126813200085218) false).map Grid.toRows)
private def box27141_6_gram27_left : Option (Grid 12) := box27141_6_gram27_leftRows.map Grid.ofRows
private theorem box27141_6_gram27_left_eq : splitChild? row27141Orientation.signs box27141_6_gram27_run0 0 0 1 6 (126813200085218) false = box27141_6_gram27_left := by decide +kernel

private def box27141_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram27_run0 0 0 1 6 (126813200085218) true).map Grid.toRows)
private def box27141_6_gram27_right : Option (Grid 12) := box27141_6_gram27_rightRows.map Grid.ofRows
private theorem box27141_6_gram27_right_eq : splitChild? row27141Orientation.signs box27141_6_gram27_run0 0 0 1 6 (126813200085218) true = box27141_6_gram27_right := by decide +kernel

private def box27141_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram27_left.bind (run row27141Orientation.signs 14 0x9864846398b186418640b1658694b654846354638653536163416041))).map Grid.toRows)
private def box27141_6_gram28_run0 : Option (Grid 12) := box27141_6_gram28_run0Rows.map Grid.ofRows
private theorem box27141_6_gram28_run0_eq : (box27141_6_gram27_left.bind (run row27141Orientation.signs 14 0x9864846398b186418640b1658694b654846354638653536163416041)) = box27141_6_gram28_run0 := by decide +kernel

private theorem box27141_6_gram28_run : box27141_6_gram27_left.bind (run row27141Orientation.signs 14 0x9864846398b186418640b1658694b654846354638653536163416041) = box27141_6_gram28_run0 :=
  box27141_6_gram28_run0_eq

def box27141_6_gram28 : Tree 12 := .close 14 0x9864846398b186418640b1658694b654846354638653536163416041
private theorem box27141_6_gram28_checked : box27141_6_gram28.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box27141_6_gram28_run (by decide +kernel)

private def box27141_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram27_right.bind (run row27141Orientation.signs 32 0xa28782618694846386948463a25392815261213082a786948463a253325084a6a891526121308694849398b150418631325063406310b165a164a064b6915461526150616041))).map Grid.toRows)
private def box27141_6_gram29_run0 : Option (Grid 12) := box27141_6_gram29_run0Rows.map Grid.ofRows
private theorem box27141_6_gram29_run0_eq : (box27141_6_gram27_right.bind (run row27141Orientation.signs 32 0xa28782618694846386948463a25392815261213082a786948463a253325084a6a891526121308694849398b150418631325063406310b165a164a064b6915461526150616041)) = box27141_6_gram29_run0 := by decide +kernel

private def box27141_6_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram29_run0.bind (run row27141Orientation.signs 3 0xa28782618694))).map Grid.toRows)
private def box27141_6_gram29_run32 : Option (Grid 12) := box27141_6_gram29_run32Rows.map Grid.ofRows
private theorem box27141_6_gram29_run32_eq : (box27141_6_gram29_run0.bind (run row27141Orientation.signs 3 0xa28782618694)) = box27141_6_gram29_run32 := by decide +kernel

private theorem box27141_6_gram29_run : box27141_6_gram27_right.bind (run row27141Orientation.signs 35 0xa28782618694846386948463a25392815261213082a786948463a253325084a6a891526121308694849398b150418631325063406310b165a164a064b6915461526150616041) = box27141_6_gram29_run32 :=
  run_from_eq row27141Orientation.signs 32 3 0xa28782618694846386948463a25392815261213082a786948463a253325084a6a891526121308694849398b150418631325063406310b165a164a064b6915461526150616041 box27141_6_gram29_run0_eq (box27141_6_gram29_run32_eq)

private def box27141_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram29_run32 0 0 4 6 (-56628114839803) false).map Grid.toRows)
private def box27141_6_gram29_left : Option (Grid 12) := box27141_6_gram29_leftRows.map Grid.ofRows
private theorem box27141_6_gram29_left_eq : splitChild? row27141Orientation.signs box27141_6_gram29_run32 0 0 4 6 (-56628114839803) false = box27141_6_gram29_left := by decide +kernel

private def box27141_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram29_run32 0 0 4 6 (-56628114839803) true).map Grid.toRows)
private def box27141_6_gram29_right : Option (Grid 12) := box27141_6_gram29_rightRows.map Grid.ofRows
private theorem box27141_6_gram29_right_eq : splitChild? row27141Orientation.signs box27141_6_gram29_run32 0 0 4 6 (-56628114839803) true = box27141_6_gram29_right := by decide +kernel

private def box27141_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram29_left.bind (run row27141Orientation.signs 18 0xa064a65363a260a2a06232a0a287a891826186946394a964a164a0648463604186316340))).map Grid.toRows)
private def box27141_6_gram30_run0 : Option (Grid 12) := box27141_6_gram30_run0Rows.map Grid.ofRows
private theorem box27141_6_gram30_run0_eq : (box27141_6_gram29_left.bind (run row27141Orientation.signs 18 0xa064a65363a260a2a06232a0a287a891826186946394a964a164a0648463604186316340)) = box27141_6_gram30_run0 := by decide +kernel

private theorem box27141_6_gram30_run : box27141_6_gram29_left.bind (run row27141Orientation.signs 18 0xa064a65363a260a2a06232a0a287a891826186946394a964a164a0648463604186316340) = box27141_6_gram30_run0 :=
  box27141_6_gram30_run0_eq

def box27141_6_gram30 : Tree 12 := .close 18 0xa064a65363a260a2a06232a0a287a891826186946394a964a164a0648463604186316340
private theorem box27141_6_gram30_checked : box27141_6_gram30.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box27141_6_gram30_run (by decide +kernel)

private def box27141_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram29_right.bind (run row27141Orientation.signs 22 0x8694846398b1864184908640b1658694639491849064b65484635463865360439062b48153616341604192a0))).map Grid.toRows)
private def box27141_6_gram31_run0 : Option (Grid 12) := box27141_6_gram31_run0Rows.map Grid.ofRows
private theorem box27141_6_gram31_run0_eq : (box27141_6_gram29_right.bind (run row27141Orientation.signs 22 0x8694846398b1864184908640b1658694639491849064b65484635463865360439062b48153616341604192a0)) = box27141_6_gram31_run0 := by decide +kernel

private theorem box27141_6_gram31_run : box27141_6_gram29_right.bind (run row27141Orientation.signs 22 0x8694846398b1864184908640b1658694639491849064b65484635463865360439062b48153616341604192a0) = box27141_6_gram31_run0 :=
  box27141_6_gram31_run0_eq

def box27141_6_gram31 : Tree 12 := .close 22 0x8694846398b1864184908640b1658694639491849064b65484635463865360439062b48153616341604192a0
private theorem box27141_6_gram31_checked : box27141_6_gram31.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box27141_6_gram31_run (by decide +kernel)

def box27141_6_gram29 : Tree 12 := .split 35 0xa28782618694846386948463a25392815261213082a786948463a253325084a6a891526121308694849398b150418631325063406310b165a164a064b6915461526150616041 4 6 (-56628114839803) box27141_6_gram30 box27141_6_gram31
private theorem box27141_6_gram29_checked : box27141_6_gram29.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram27_right = true :=
  Tree.checkToFrom_split_eq box27141_6_gram29_run box27141_6_gram29_left_eq box27141_6_gram29_right_eq box27141_6_gram30_checked box27141_6_gram31_checked

def box27141_6_gram27 : Tree 12 := .split 4 0x93a490a46394a964 1 6 (126813200085218) box27141_6_gram28 box27141_6_gram29
private theorem box27141_6_gram27_checked : box27141_6_gram27.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram25_right = true :=
  Tree.checkToFrom_split_eq box27141_6_gram27_run box27141_6_gram27_left_eq box27141_6_gram27_right_eq box27141_6_gram28_checked box27141_6_gram29_checked

def box27141_6_gram25 : Tree 12 := .split 1 0x5061 4 6 (-63940916190568) box27141_6_gram26 box27141_6_gram27
private theorem box27141_6_gram25_checked : box27141_6_gram25.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram24_left = true :=
  Tree.checkToFrom_split_eq box27141_6_gram25_run box27141_6_gram25_left_eq box27141_6_gram25_right_eq box27141_6_gram26_checked box27141_6_gram27_checked

private def box27141_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram24_right.bind (run row27141Orientation.signs 25 0xa2878261526121308694846332508694846384a6869484a3a89198b1504186316340b165a164b69154615261506163416041))).map Grid.toRows)
private def box27141_6_gram32_run0 : Option (Grid 12) := box27141_6_gram32_run0Rows.map Grid.ofRows
private theorem box27141_6_gram32_run0_eq : (box27141_6_gram24_right.bind (run row27141Orientation.signs 25 0xa2878261526121308694846332508694846384a6869484a3a89198b1504186316340b165a164b69154615261506163416041)) = box27141_6_gram32_run0 := by decide +kernel

private theorem box27141_6_gram32_run : box27141_6_gram24_right.bind (run row27141Orientation.signs 25 0xa2878261526121308694846332508694846384a6869484a3a89198b1504186316340b165a164b69154615261506163416041) = box27141_6_gram32_run0 :=
  box27141_6_gram32_run0_eq

private def box27141_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram32_run0 0 0 4 6 (-63940916190568) false).map Grid.toRows)
private def box27141_6_gram32_left : Option (Grid 12) := box27141_6_gram32_leftRows.map Grid.ofRows
private theorem box27141_6_gram32_left_eq : splitChild? row27141Orientation.signs box27141_6_gram32_run0 0 0 4 6 (-63940916190568) false = box27141_6_gram32_left := by decide +kernel

private def box27141_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram32_run0 0 0 4 6 (-63940916190568) true).map Grid.toRows)
private def box27141_6_gram32_right : Option (Grid 12) := box27141_6_gram32_rightRows.map Grid.ofRows
private theorem box27141_6_gram32_right_eq : splitChild? row27141Orientation.signs box27141_6_gram32_run0 0 0 4 6 (-63940916190568) true = box27141_6_gram32_right := by decide +kernel

private def box27141_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram32_left.bind (run row27141Orientation.signs 16 0x5210219882a792a6a9649164a863a2635263a653504354616341863132506340))).map Grid.toRows)
private def box27141_6_gram33_run0 : Option (Grid 12) := box27141_6_gram33_run0Rows.map Grid.ofRows
private theorem box27141_6_gram33_run0_eq : (box27141_6_gram32_left.bind (run row27141Orientation.signs 16 0x5210219882a792a6a9649164a863a2635263a653504354616341863132506340)) = box27141_6_gram33_run0 := by decide +kernel

private theorem box27141_6_gram33_run : box27141_6_gram32_left.bind (run row27141Orientation.signs 16 0x5210219882a792a6a9649164a863a2635263a653504354616341863132506340) = box27141_6_gram33_run0 :=
  box27141_6_gram33_run0_eq

def box27141_6_gram33 : Tree 12 := .close 16 0x5210219882a792a6a9649164a863a2635263a653504354616341863132506340
private theorem box27141_6_gram33_checked : box27141_6_gram33.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box27141_6_gram33_run (by decide +kernel)

private def box27141_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram32_right.bind (run row27141Orientation.signs 23 0xa063a65363a260a2a062638132a0a2878694846398b1a8918261a041864086949184a96480648463634186316340))).map Grid.toRows)
private def box27141_6_gram34_run0 : Option (Grid 12) := box27141_6_gram34_run0Rows.map Grid.ofRows
private theorem box27141_6_gram34_run0_eq : (box27141_6_gram32_right.bind (run row27141Orientation.signs 23 0xa063a65363a260a2a062638132a0a2878694846398b1a8918261a041864086949184a96480648463634186316340)) = box27141_6_gram34_run0 := by decide +kernel

private theorem box27141_6_gram34_run : box27141_6_gram32_right.bind (run row27141Orientation.signs 23 0xa063a65363a260a2a062638132a0a2878694846398b1a8918261a041864086949184a96480648463634186316340) = box27141_6_gram34_run0 :=
  box27141_6_gram34_run0_eq

def box27141_6_gram34 : Tree 12 := .close 23 0xa063a65363a260a2a062638132a0a2878694846398b1a8918261a041864086949184a96480648463634186316340
private theorem box27141_6_gram34_checked : box27141_6_gram34.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram32_right = true :=
  Tree.checkToFrom_close_eq box27141_6_gram34_run (by decide +kernel)

def box27141_6_gram32 : Tree 12 := .split 25 0xa2878261526121308694846332508694846384a6869484a3a89198b1504186316340b165a164b69154615261506163416041 4 6 (-63940916190568) box27141_6_gram33 box27141_6_gram34
private theorem box27141_6_gram32_checked : box27141_6_gram32.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram24_right = true :=
  Tree.checkToFrom_split_eq box27141_6_gram32_run box27141_6_gram32_left_eq box27141_6_gram32_right_eq box27141_6_gram33_checked box27141_6_gram34_checked

def box27141_6_gram24 : Tree 12 := .split 5 0xa04193a463a4a964a164 1 6 (138179019285479) box27141_6_gram25 box27141_6_gram32
private theorem box27141_6_gram24_checked : box27141_6_gram24.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram23_left = true :=
  Tree.checkToFrom_split_eq box27141_6_gram24_run box27141_6_gram24_left_eq box27141_6_gram24_right_eq box27141_6_gram25_checked box27141_6_gram32_checked

private def box27141_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram23_right.bind (run row27141Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27141_6_gram35_run0 : Option (Grid 12) := box27141_6_gram35_run0Rows.map Grid.ofRows
private theorem box27141_6_gram35_run0_eq : (box27141_6_gram23_right.bind (run row27141Orientation.signs 1 0xa964)) = box27141_6_gram35_run0 := by decide +kernel

private theorem box27141_6_gram35_run : box27141_6_gram23_right.bind (run row27141Orientation.signs 1 0xa964) = box27141_6_gram35_run0 :=
  box27141_6_gram35_run0_eq

private def box27141_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram35_run0 0 0 1 6 (138179019285479) false).map Grid.toRows)
private def box27141_6_gram35_left : Option (Grid 12) := box27141_6_gram35_leftRows.map Grid.ofRows
private theorem box27141_6_gram35_left_eq : splitChild? row27141Orientation.signs box27141_6_gram35_run0 0 0 1 6 (138179019285479) false = box27141_6_gram35_left := by decide +kernel

private def box27141_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram35_run0 0 0 1 6 (138179019285479) true).map Grid.toRows)
private def box27141_6_gram35_right : Option (Grid 12) := box27141_6_gram35_rightRows.map Grid.ofRows
private theorem box27141_6_gram35_right_eq : splitChild? row27141Orientation.signs box27141_6_gram35_run0 0 0 1 6 (138179019285479) true = box27141_6_gram35_right := by decide +kernel

private def box27141_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram35_left.bind (run row27141Orientation.signs 32 0xb691b68186409186b165918461848064846398b186b186b9b1659184846398b1b681864186b9b1658463b6818641b6408640b410b06584635061604186316043634184a363a1a891a1646310))).map Grid.toRows)
private def box27141_6_gram36_run0 : Option (Grid 12) := box27141_6_gram36_run0Rows.map Grid.ofRows
private theorem box27141_6_gram36_run0_eq : (box27141_6_gram35_left.bind (run row27141Orientation.signs 32 0xb691b68186409186b165918461848064846398b186b186b9b1659184846398b1b681864186b9b1658463b6818641b6408640b410b06584635061604186316043634184a363a1a891a1646310)) = box27141_6_gram36_run0 := by decide +kernel

private def box27141_6_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram36_run0.bind (run row27141Orientation.signs 6 0xb691b68186409186b1659184))).map Grid.toRows)
private def box27141_6_gram36_run32 : Option (Grid 12) := box27141_6_gram36_run32Rows.map Grid.ofRows
private theorem box27141_6_gram36_run32_eq : (box27141_6_gram36_run0.bind (run row27141Orientation.signs 6 0xb691b68186409186b1659184)) = box27141_6_gram36_run32 := by decide +kernel

private theorem box27141_6_gram36_run : box27141_6_gram35_left.bind (run row27141Orientation.signs 38 0xb691b68186409186b165918461848064846398b186b186b9b1659184846398b1b681864186b9b1658463b6818641b6408640b410b06584635061604186316043634184a363a1a891a1646310) = box27141_6_gram36_run32 :=
  run_from_eq row27141Orientation.signs 32 6 0xb691b68186409186b165918461848064846398b186b186b9b1659184846398b1b681864186b9b1658463b6818641b6408640b410b06584635061604186316043634184a363a1a891a1646310 box27141_6_gram36_run0_eq (box27141_6_gram36_run32_eq)

def box27141_6_gram36 : Tree 12 := .close 38 0xb691b68186409186b165918461848064846398b186b186b9b1659184846398b1b681864186b9b1658463b6818641b6408640b410b06584635061604186316043634184a363a1a891a1646310
private theorem box27141_6_gram36_checked : box27141_6_gram36.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram35_left = true :=
  Tree.checkToFrom_close_eq box27141_6_gram36_run (by decide +kernel)

private def box27141_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram35_right.bind (run row27141Orientation.signs 4 0x98b1b165b6915061))).map Grid.toRows)
private def box27141_6_gram37_run0 : Option (Grid 12) := box27141_6_gram37_run0Rows.map Grid.ofRows
private theorem box27141_6_gram37_run0_eq : (box27141_6_gram35_right.bind (run row27141Orientation.signs 4 0x98b1b165b6915061)) = box27141_6_gram37_run0 := by decide +kernel

private theorem box27141_6_gram37_run : box27141_6_gram35_right.bind (run row27141Orientation.signs 4 0x98b1b165b6915061) = box27141_6_gram37_run0 :=
  box27141_6_gram37_run0_eq

private def box27141_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram37_run0 0 0 4 6 (-34689710787508) false).map Grid.toRows)
private def box27141_6_gram37_left : Option (Grid 12) := box27141_6_gram37_leftRows.map Grid.ofRows
private theorem box27141_6_gram37_left_eq : splitChild? row27141Orientation.signs box27141_6_gram37_run0 0 0 4 6 (-34689710787508) false = box27141_6_gram37_left := by decide +kernel

private def box27141_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram37_run0 0 0 4 6 (-34689710787508) true).map Grid.toRows)
private def box27141_6_gram37_right : Option (Grid 12) := box27141_6_gram37_rightRows.map Grid.ofRows
private theorem box27141_6_gram37_right_eq : splitChild? row27141Orientation.signs box27141_6_gram37_run0 0 0 4 6 (-34689710787508) true = box27141_6_gram37_right := by decide +kernel

private def box27141_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram37_left.bind (run row27141Orientation.signs 25 0x2130869484633250869484635261213084a68694325084a6869484a3a8915041863163406310a964a1645461526163416041))).map Grid.toRows)
private def box27141_6_gram38_run0 : Option (Grid 12) := box27141_6_gram38_run0Rows.map Grid.ofRows
private theorem box27141_6_gram38_run0_eq : (box27141_6_gram37_left.bind (run row27141Orientation.signs 25 0x2130869484633250869484635261213084a68694325084a6869484a3a8915041863163406310a964a1645461526163416041)) = box27141_6_gram38_run0 := by decide +kernel

private theorem box27141_6_gram38_run : box27141_6_gram37_left.bind (run row27141Orientation.signs 25 0x2130869484633250869484635261213084a68694325084a6869484a3a8915041863163406310a964a1645461526163416041) = box27141_6_gram38_run0 :=
  box27141_6_gram38_run0_eq

private def box27141_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram38_run0 0 0 1 6 (149544838485739) false).map Grid.toRows)
private def box27141_6_gram38_left : Option (Grid 12) := box27141_6_gram38_leftRows.map Grid.ofRows
private theorem box27141_6_gram38_left_eq : splitChild? row27141Orientation.signs box27141_6_gram38_run0 0 0 1 6 (149544838485739) false = box27141_6_gram38_left := by decide +kernel

private def box27141_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram38_run0 0 0 1 6 (149544838485739) true).map Grid.toRows)
private def box27141_6_gram38_right : Option (Grid 12) := box27141_6_gram38_rightRows.map Grid.ofRows
private theorem box27141_6_gram38_right_eq : splitChild? row27141Orientation.signs box27141_6_gram38_run0 0 0 1 6 (149544838485739) true = box27141_6_gram38_right := by decide +kernel

private def box27141_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram38_left.bind (run row27141Orientation.signs 30 0x106360a26382a062863263818261325082a7a2878694a8648463a263526398b182615041325086408694918480648463546152615061634160418631))).map Grid.toRows)
private def box27141_6_gram39_run0 : Option (Grid 12) := box27141_6_gram39_run0Rows.map Grid.ofRows
private theorem box27141_6_gram39_run0_eq : (box27141_6_gram38_left.bind (run row27141Orientation.signs 30 0x106360a26382a062863263818261325082a7a2878694a8648463a263526398b182615041325086408694918480648463546152615061634160418631)) = box27141_6_gram39_run0 := by decide +kernel

private theorem box27141_6_gram39_run : box27141_6_gram38_left.bind (run row27141Orientation.signs 30 0x106360a26382a062863263818261325082a7a2878694a8648463a263526398b182615041325086408694918480648463546152615061634160418631) = box27141_6_gram39_run0 :=
  box27141_6_gram39_run0_eq

def box27141_6_gram39 : Tree 12 := .close 30 0x106360a26382a062863263818261325082a7a2878694a8648463a263526398b182615041325086408694918480648463546152615061634160418631
private theorem box27141_6_gram39_checked : box27141_6_gram39.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box27141_6_gram39_run (by decide +kernel)

private def box27141_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram38_right.bind (run row27141Orientation.signs 29 0xa287a863a2638263a65363828632325082a78694a8638463a2635263a65382615041325086406340869480648463526354615061634160418631))).map Grid.toRows)
private def box27141_6_gram40_run0 : Option (Grid 12) := box27141_6_gram40_run0Rows.map Grid.ofRows
private theorem box27141_6_gram40_run0_eq : (box27141_6_gram38_right.bind (run row27141Orientation.signs 29 0xa287a863a2638263a65363828632325082a78694a8638463a2635263a65382615041325086406340869480648463526354615061634160418631)) = box27141_6_gram40_run0 := by decide +kernel

private theorem box27141_6_gram40_run : box27141_6_gram38_right.bind (run row27141Orientation.signs 29 0xa287a863a2638263a65363828632325082a78694a8638463a2635263a65382615041325086406340869480648463526354615061634160418631) = box27141_6_gram40_run0 :=
  box27141_6_gram40_run0_eq

def box27141_6_gram40 : Tree 12 := .close 29 0xa287a863a2638263a65363828632325082a78694a8638463a2635263a65382615041325086406340869480648463526354615061634160418631
private theorem box27141_6_gram40_checked : box27141_6_gram40.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box27141_6_gram40_run (by decide +kernel)

def box27141_6_gram38 : Tree 12 := .split 25 0x2130869484633250869484635261213084a68694325084a6869484a3a8915041863163406310a964a1645461526163416041 1 6 (149544838485739) box27141_6_gram39 box27141_6_gram40
private theorem box27141_6_gram38_checked : box27141_6_gram38.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram37_left = true :=
  Tree.checkToFrom_split_eq box27141_6_gram38_run box27141_6_gram38_left_eq box27141_6_gram38_right_eq box27141_6_gram39_checked box27141_6_gram40_checked

private def box27141_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram37_right.bind (run row27141Orientation.signs 6 0x926442312130325052612130))).map Grid.toRows)
private def box27141_6_gram41_run0 : Option (Grid 12) := box27141_6_gram41_run0Rows.map Grid.ofRows
private theorem box27141_6_gram41_run0_eq : (box27141_6_gram37_right.bind (run row27141Orientation.signs 6 0x926442312130325052612130)) = box27141_6_gram41_run0 := by decide +kernel

private theorem box27141_6_gram41_run : box27141_6_gram37_right.bind (run row27141Orientation.signs 6 0x926442312130325052612130) = box27141_6_gram41_run0 :=
  box27141_6_gram41_run0_eq

private def box27141_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram41_run0 0 0 1 6 (149544838485739) false).map Grid.toRows)
private def box27141_6_gram41_left : Option (Grid 12) := box27141_6_gram41_leftRows.map Grid.ofRows
private theorem box27141_6_gram41_left_eq : splitChild? row27141Orientation.signs box27141_6_gram41_run0 0 0 1 6 (149544838485739) false = box27141_6_gram41_left := by decide +kernel

private def box27141_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram41_run0 0 0 1 6 (149544838485739) true).map Grid.toRows)
private def box27141_6_gram41_right : Option (Grid 12) := box27141_6_gram41_rightRows.map Grid.ofRows
private theorem box27141_6_gram41_right_eq : splitChild? row27141Orientation.signs box27141_6_gram41_run0 0 0 1 6 (149544838485739) true = box27141_6_gram41_right := by decide +kernel

private def box27141_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram41_left.bind (run row27141Orientation.signs 32 0xa2878296a86482648463a653a25398b186b1b6815261864153419250864021305410321086b9918490849564a3648463546321638653906254615061634160416310))).map Grid.toRows)
private def box27141_6_gram42_run0 : Option (Grid 12) := box27141_6_gram42_run0Rows.map Grid.ofRows
private theorem box27141_6_gram42_run0_eq : (box27141_6_gram41_left.bind (run row27141Orientation.signs 32 0xa2878296a86482648463a653a25398b186b1b6815261864153419250864021305410321086b9918490849564a3648463546321638653906254615061634160416310)) = box27141_6_gram42_run0 := by decide +kernel

private def box27141_6_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram42_run0.bind (run row27141Orientation.signs 1 0xa287))).map Grid.toRows)
private def box27141_6_gram42_run32 : Option (Grid 12) := box27141_6_gram42_run32Rows.map Grid.ofRows
private theorem box27141_6_gram42_run32_eq : (box27141_6_gram42_run0.bind (run row27141Orientation.signs 1 0xa287)) = box27141_6_gram42_run32 := by decide +kernel

private theorem box27141_6_gram42_run : box27141_6_gram41_left.bind (run row27141Orientation.signs 33 0xa2878296a86482648463a653a25398b186b1b6815261864153419250864021305410321086b9918490849564a3648463546321638653906254615061634160416310) = box27141_6_gram42_run32 :=
  run_from_eq row27141Orientation.signs 32 1 0xa2878296a86482648463a653a25398b186b1b6815261864153419250864021305410321086b9918490849564a3648463546321638653906254615061634160416310 box27141_6_gram42_run0_eq (box27141_6_gram42_run32_eq)

def box27141_6_gram42 : Tree 12 := .close 33 0xa2878296a86482648463a653a25398b186b1b6815261864153419250864021305410321086b9918490849564a3648463546321638653906254615061634160416310
private theorem box27141_6_gram42_checked : box27141_6_gram42.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram41_left = true :=
  Tree.checkToFrom_close_eq box27141_6_gram42_run (by decide +kernel)

private def box27141_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram41_right.bind (run row27141Orientation.signs 32 0x21b882a7a8648463a263a6538632b28153413250213086b982a7b296a3649264b654a863a26352634263a65398b154b1b4815461534132508640a3648463546352636341504186313250631086b9b165b6915461526150616041))).map Grid.toRows)
private def box27141_6_gram43_run0 : Option (Grid 12) := box27141_6_gram43_run0Rows.map Grid.ofRows
private theorem box27141_6_gram43_run0_eq : (box27141_6_gram41_right.bind (run row27141Orientation.signs 32 0x21b882a7a8648463a263a6538632b28153413250213086b982a7b296a3649264b654a863a26352634263a65398b154b1b4815461534132508640a3648463546352636341504186313250631086b9b165b6915461526150616041)) = box27141_6_gram43_run0 := by decide +kernel

private def box27141_6_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram43_run0.bind (run row27141Orientation.signs 13 0x21b882a7a8648463a263a6538632b28153413250213086b982a7))).map Grid.toRows)
private def box27141_6_gram43_run32 : Option (Grid 12) := box27141_6_gram43_run32Rows.map Grid.ofRows
private theorem box27141_6_gram43_run32_eq : (box27141_6_gram43_run0.bind (run row27141Orientation.signs 13 0x21b882a7a8648463a263a6538632b28153413250213086b982a7)) = box27141_6_gram43_run32 := by decide +kernel

private theorem box27141_6_gram43_run : box27141_6_gram41_right.bind (run row27141Orientation.signs 45 0x21b882a7a8648463a263a6538632b28153413250213086b982a7b296a3649264b654a863a26352634263a65398b154b1b4815461534132508640a3648463546352636341504186313250631086b9b165b6915461526150616041) = box27141_6_gram43_run32 :=
  run_from_eq row27141Orientation.signs 32 13 0x21b882a7a8648463a263a6538632b28153413250213086b982a7b296a3649264b654a863a26352634263a65398b154b1b4815461534132508640a3648463546352636341504186313250631086b9b165b6915461526150616041 box27141_6_gram43_run0_eq (box27141_6_gram43_run32_eq)

def box27141_6_gram43 : Tree 12 := .close 45 0x21b882a7a8648463a263a6538632b28153413250213086b982a7b296a3649264b654a863a26352634263a65398b154b1b4815461534132508640a3648463546352636341504186313250631086b9b165b6915461526150616041
private theorem box27141_6_gram43_checked : box27141_6_gram43.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram41_right = true :=
  Tree.checkToFrom_close_eq box27141_6_gram43_run (by decide +kernel)

def box27141_6_gram41 : Tree 12 := .split 6 0x926442312130325052612130 1 6 (149544838485739) box27141_6_gram42 box27141_6_gram43
private theorem box27141_6_gram41_checked : box27141_6_gram41.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram37_right = true :=
  Tree.checkToFrom_split_eq box27141_6_gram41_run box27141_6_gram41_left_eq box27141_6_gram41_right_eq box27141_6_gram42_checked box27141_6_gram43_checked

def box27141_6_gram37 : Tree 12 := .split 4 0x98b1b165b6915061 4 6 (-34689710787508) box27141_6_gram38 box27141_6_gram41
private theorem box27141_6_gram37_checked : box27141_6_gram37.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram35_right = true :=
  Tree.checkToFrom_split_eq box27141_6_gram37_run box27141_6_gram37_left_eq box27141_6_gram37_right_eq box27141_6_gram38_checked box27141_6_gram41_checked

def box27141_6_gram35 : Tree 12 := .split 1 0xa964 1 6 (138179019285479) box27141_6_gram36 box27141_6_gram37
private theorem box27141_6_gram35_checked : box27141_6_gram35.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box27141_6_gram35_run box27141_6_gram35_left_eq box27141_6_gram35_right_eq box27141_6_gram36_checked box27141_6_gram37_checked

def box27141_6_gram23 : Tree 12 := .split 0 0x0 4 6 (-49315313489038) box27141_6_gram24 box27141_6_gram35
private theorem box27141_6_gram23_checked : box27141_6_gram23.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box27141_6_gram23_run box27141_6_gram23_left_eq box27141_6_gram23_right_eq box27141_6_gram24_checked box27141_6_gram35_checked

private def box27141_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram22_right.bind (run row27141Orientation.signs 4 0x63107062b6916041))).map Grid.toRows)
private def box27141_6_gram44_run0 : Option (Grid 12) := box27141_6_gram44_run0Rows.map Grid.ofRows
private theorem box27141_6_gram44_run0_eq : (box27141_6_gram22_right.bind (run row27141Orientation.signs 4 0x63107062b6916041)) = box27141_6_gram44_run0 := by decide +kernel

private theorem box27141_6_gram44_run : box27141_6_gram22_right.bind (run row27141Orientation.signs 4 0x63107062b6916041) = box27141_6_gram44_run0 :=
  box27141_6_gram44_run0_eq

private def box27141_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram44_run0 0 0 4 6 (-47897409138089) false).map Grid.toRows)
private def box27141_6_gram44_left : Option (Grid 12) := box27141_6_gram44_leftRows.map Grid.ofRows
private theorem box27141_6_gram44_left_eq : splitChild? row27141Orientation.signs box27141_6_gram44_run0 0 0 4 6 (-47897409138089) false = box27141_6_gram44_left := by decide +kernel

private def box27141_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram44_run0 0 0 4 6 (-47897409138089) true).map Grid.toRows)
private def box27141_6_gram44_right : Option (Grid 12) := box27141_6_gram44_rightRows.map Grid.ofRows
private theorem box27141_6_gram44_right_eq : splitChild? row27141Orientation.signs box27141_6_gram44_run0 0 0 4 6 (-47897409138089) true = box27141_6_gram44_right := by decide +kernel

private def box27141_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram44_left.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_6_gram45_run0 : Option (Grid 12) := box27141_6_gram45_run0Rows.map Grid.ofRows
private theorem box27141_6_gram45_run0_eq : (box27141_6_gram44_left.bind (run row27141Orientation.signs 1 0x6041)) = box27141_6_gram45_run0 := by decide +kernel

private theorem box27141_6_gram45_run : box27141_6_gram44_left.bind (run row27141Orientation.signs 1 0x6041) = box27141_6_gram45_run0 :=
  box27141_6_gram45_run0_eq

def box27141_6_gram45 : Tree 12 := .close 1 0x6041
private theorem box27141_6_gram45_checked : box27141_6_gram45.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram44_left = true :=
  Tree.checkToFrom_close_eq box27141_6_gram45_run (by decide +kernel)

private def box27141_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram44_right.bind (run row27141Orientation.signs 1 0x6340))).map Grid.toRows)
private def box27141_6_gram46_run0 : Option (Grid 12) := box27141_6_gram46_run0Rows.map Grid.ofRows
private theorem box27141_6_gram46_run0_eq : (box27141_6_gram44_right.bind (run row27141Orientation.signs 1 0x6340)) = box27141_6_gram46_run0 := by decide +kernel

private theorem box27141_6_gram46_run : box27141_6_gram44_right.bind (run row27141Orientation.signs 1 0x6340) = box27141_6_gram46_run0 :=
  box27141_6_gram46_run0_eq

private def box27141_6_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram46_run0 0 0 1 6 (183308289014390) false).map Grid.toRows)
private def box27141_6_gram46_left : Option (Grid 12) := box27141_6_gram46_leftRows.map Grid.ofRows
private theorem box27141_6_gram46_left_eq : splitChild? row27141Orientation.signs box27141_6_gram46_run0 0 0 1 6 (183308289014390) false = box27141_6_gram46_left := by decide +kernel

private def box27141_6_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram46_run0 0 0 1 6 (183308289014390) true).map Grid.toRows)
private def box27141_6_gram46_right : Option (Grid 12) := box27141_6_gram46_rightRows.map Grid.ofRows
private theorem box27141_6_gram46_right_eq : splitChild? row27141Orientation.signs box27141_6_gram46_run0 0 0 1 6 (183308289014390) true = box27141_6_gram46_right := by decide +kernel

private def box27141_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram46_left.bind (run row27141Orientation.signs 17 0x74a67632213073204250325052633250526398b150413250b1655461526150612160))).map Grid.toRows)
private def box27141_6_gram47_run0 : Option (Grid 12) := box27141_6_gram47_run0Rows.map Grid.ofRows
private theorem box27141_6_gram47_run0_eq : (box27141_6_gram46_left.bind (run row27141Orientation.signs 17 0x74a67632213073204250325052633250526398b150413250b1655461526150612160)) = box27141_6_gram47_run0 := by decide +kernel

private theorem box27141_6_gram47_run : box27141_6_gram46_left.bind (run row27141Orientation.signs 17 0x74a67632213073204250325052633250526398b150413250b1655461526150612160) = box27141_6_gram47_run0 :=
  box27141_6_gram47_run0_eq

private def box27141_6_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram47_run0 0 0 4 6 (-33980758612034) false).map Grid.toRows)
private def box27141_6_gram47_left : Option (Grid 12) := box27141_6_gram47_leftRows.map Grid.ofRows
private theorem box27141_6_gram47_left_eq : splitChild? row27141Orientation.signs box27141_6_gram47_run0 0 0 4 6 (-33980758612034) false = box27141_6_gram47_left := by decide +kernel

private def box27141_6_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_6_gram47_run0 0 0 4 6 (-33980758612034) true).map Grid.toRows)
private def box27141_6_gram47_right : Option (Grid 12) := box27141_6_gram47_rightRows.map Grid.ofRows
private theorem box27141_6_gram47_right_eq : splitChild? row27141Orientation.signs box27141_6_gram47_run0 0 0 4 6 (-33980758612034) true = box27141_6_gram47_right := by decide +kernel

private def box27141_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram47_left.bind (run row27141Orientation.signs 19 0x70a4a074a0647064a6537462706274a042607640634074a6a0647064a6537062634160416340))).map Grid.toRows)
private def box27141_6_gram48_run0 : Option (Grid 12) := box27141_6_gram48_run0Rows.map Grid.ofRows
private theorem box27141_6_gram48_run0_eq : (box27141_6_gram47_left.bind (run row27141Orientation.signs 19 0x70a4a074a0647064a6537462706274a042607640634074a6a0647064a6537062634160416340)) = box27141_6_gram48_run0 := by decide +kernel

private theorem box27141_6_gram48_run : box27141_6_gram47_left.bind (run row27141Orientation.signs 19 0x70a4a074a0647064a6537462706274a042607640634074a6a0647064a6537062634160416340) = box27141_6_gram48_run0 :=
  box27141_6_gram48_run0_eq

def box27141_6_gram48 : Tree 12 := .close 19 0x70a4a074a0647064a6537462706274a042607640634074a6a0647064a6537062634160416340
private theorem box27141_6_gram48_checked : box27141_6_gram48.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram47_left = true :=
  Tree.checkToFrom_close_eq box27141_6_gram48_run (by decide +kernel)

private def box27141_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram47_right.bind (run row27141Orientation.signs 32 0x74624231325076402130328774a673a650a3a07282b1b281764082a774a6a276706482b1a891764074a6b2962165a9649264a1647064a2635263a653763263416340))).map Grid.toRows)
private def box27141_6_gram49_run0 : Option (Grid 12) := box27141_6_gram49_run0Rows.map Grid.ofRows
private theorem box27141_6_gram49_run0_eq : (box27141_6_gram47_right.bind (run row27141Orientation.signs 32 0x74624231325076402130328774a673a650a3a07282b1b281764082a774a6a276706482b1a891764074a6b2962165a9649264a1647064a2635263a653763263416340)) = box27141_6_gram49_run0 := by decide +kernel

private def box27141_6_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram49_run0.bind (run row27141Orientation.signs 1 0x7462))).map Grid.toRows)
private def box27141_6_gram49_run32 : Option (Grid 12) := box27141_6_gram49_run32Rows.map Grid.ofRows
private theorem box27141_6_gram49_run32_eq : (box27141_6_gram49_run0.bind (run row27141Orientation.signs 1 0x7462)) = box27141_6_gram49_run32 := by decide +kernel

private theorem box27141_6_gram49_run : box27141_6_gram47_right.bind (run row27141Orientation.signs 33 0x74624231325076402130328774a673a650a3a07282b1b281764082a774a6a276706482b1a891764074a6b2962165a9649264a1647064a2635263a653763263416340) = box27141_6_gram49_run32 :=
  run_from_eq row27141Orientation.signs 32 1 0x74624231325076402130328774a673a650a3a07282b1b281764082a774a6a276706482b1a891764074a6b2962165a9649264a1647064a2635263a653763263416340 box27141_6_gram49_run0_eq (box27141_6_gram49_run32_eq)

def box27141_6_gram49 : Tree 12 := .close 33 0x74624231325076402130328774a673a650a3a07282b1b281764082a774a6a276706482b1a891764074a6b2962165a9649264a1647064a2635263a653763263416340
private theorem box27141_6_gram49_checked : box27141_6_gram49.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram47_right = true :=
  Tree.checkToFrom_close_eq box27141_6_gram49_run (by decide +kernel)

def box27141_6_gram47 : Tree 12 := .split 17 0x74a67632213073204250325052633250526398b150413250b1655461526150612160 4 6 (-33980758612034) box27141_6_gram48 box27141_6_gram49
private theorem box27141_6_gram47_checked : box27141_6_gram47.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram46_left = true :=
  Tree.checkToFrom_split_eq box27141_6_gram47_run box27141_6_gram47_left_eq box27141_6_gram47_right_eq box27141_6_gram48_checked box27141_6_gram49_checked

private def box27141_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_6_gram46_right.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_6_gram50_run0 : Option (Grid 12) := box27141_6_gram50_run0Rows.map Grid.ofRows
private theorem box27141_6_gram50_run0_eq : (box27141_6_gram46_right.bind (run row27141Orientation.signs 1 0x6041)) = box27141_6_gram50_run0 := by decide +kernel

private theorem box27141_6_gram50_run : box27141_6_gram46_right.bind (run row27141Orientation.signs 1 0x6041) = box27141_6_gram50_run0 :=
  box27141_6_gram50_run0_eq

def box27141_6_gram50 : Tree 12 := .close 1 0x6041
private theorem box27141_6_gram50_checked : box27141_6_gram50.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram46_right = true :=
  Tree.checkToFrom_close_eq box27141_6_gram50_run (by decide +kernel)

def box27141_6_gram46 : Tree 12 := .split 1 0x6340 1 6 (183308289014390) box27141_6_gram47 box27141_6_gram50
private theorem box27141_6_gram46_checked : box27141_6_gram46.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram44_right = true :=
  Tree.checkToFrom_split_eq box27141_6_gram46_run box27141_6_gram46_left_eq box27141_6_gram46_right_eq box27141_6_gram47_checked box27141_6_gram50_checked

def box27141_6_gram44 : Tree 12 := .split 4 0x63107062b6916041 4 6 (-47897409138089) box27141_6_gram45 box27141_6_gram46
private theorem box27141_6_gram44_checked : box27141_6_gram44.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box27141_6_gram44_run box27141_6_gram44_left_eq box27141_6_gram44_right_eq box27141_6_gram45_checked box27141_6_gram46_checked

def box27141_6_gram22 : Tree 12 := .split 0 0x0 1 6 (160910657686000) box27141_6_gram23 box27141_6_gram44
private theorem box27141_6_gram22_checked : box27141_6_gram22.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box27141_6_gram22_run box27141_6_gram22_left_eq box27141_6_gram22_right_eq box27141_6_gram23_checked box27141_6_gram44_checked

def box27141_6_gram16 : Tree 12 := .split 2 0x86b9b691 4 6 (-78566518892097) box27141_6_gram17 box27141_6_gram22
private theorem box27141_6_gram16_checked : box27141_6_gram16.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27141_6_gram16_run box27141_6_gram16_left_eq box27141_6_gram16_right_eq box27141_6_gram17_checked box27141_6_gram22_checked

def box27141_6_gram0 : Tree 12 := .split 8 0x321042a6a04376a298b1b04190412130 1 6 (115447380884958) box27141_6_gram1 box27141_6_gram16
private theorem box27141_6_gram0_checked : box27141_6_gram0.checkToFrom row27141Orientation.signs (fun _ => false) box27141_6_start = true :=
  Tree.checkToFrom_split_eq box27141_6_gram0_run box27141_6_gram0_left_eq box27141_6_gram0_right_eq box27141_6_gram1_checked box27141_6_gram16_checked

def box27141_6 : CoherenceTree 12 := .box box27141_6_gram0

theorem box27141_6_checked : box27141_6.withAngles row27141Pattern row27141Orientation.signs row27141Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27141Pattern) (s := row27141Orientation.signs) (cuts := row27141Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27141_6_gram0)
    box27141_6_start_eq box27141_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27074 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27074_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27074Pattern row27074Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27074_7_start : Option (Grid 12) := box27074_7_startRows.map Grid.ofRows
private theorem box27074_7_start_eq : (some (angleStart row27074Pattern row27074Cuts (206373934487043, 206743370393976))) = box27074_7_start := by decide +kernel

private def box27074_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_7_start.bind (run row27074Orientation.signs 7 0xa253321021505021a573a0439041))).map Grid.toRows)
private def box27074_7_gram0_run0 : Option (Grid 12) := box27074_7_gram0_run0Rows.map Grid.ofRows
private theorem box27074_7_gram0_run0_eq : (box27074_7_start.bind (run row27074Orientation.signs 7 0xa253321021505021a573a0439041)) = box27074_7_gram0_run0 := by decide +kernel

private theorem box27074_7_gram0_run : box27074_7_start.bind (run row27074Orientation.signs 7 0xa253321021505021a573a0439041) = box27074_7_gram0_run0 :=
  box27074_7_gram0_run0_eq

private def box27074_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_7_gram0_run0 0 0 4 7 (-113944985933378) false).map Grid.toRows)
private def box27074_7_gram0_left : Option (Grid 12) := box27074_7_gram0_leftRows.map Grid.ofRows
private theorem box27074_7_gram0_left_eq : splitChild? row27074Orientation.signs box27074_7_gram0_run0 0 0 4 7 (-113944985933378) false = box27074_7_gram0_left := by decide +kernel

private def box27074_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_7_gram0_run0 0 0 4 7 (-113944985933378) true).map Grid.toRows)
private def box27074_7_gram0_right : Option (Grid 12) := box27074_7_gram0_rightRows.map Grid.ofRows
private theorem box27074_7_gram0_right_eq : splitChild? row27074Orientation.signs box27074_7_gram0_run0 0 0 4 7 (-113944985933378) true = box27074_7_gram0_right := by decide +kernel

private theorem box27074_7_gram1_run : box27074_7_gram0_left.bind (run row27074Orientation.signs 0 0x0) = box27074_7_gram0_left :=
  run_from_zero row27074Orientation.signs 0 box27074_7_gram0_left

private def box27074_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_7_gram0_left 0 0 0 7 (113188284582429) false).map Grid.toRows)
private def box27074_7_gram1_left : Option (Grid 12) := box27074_7_gram1_leftRows.map Grid.ofRows
private theorem box27074_7_gram1_left_eq : splitChild? row27074Orientation.signs box27074_7_gram0_left 0 0 0 7 (113188284582429) false = box27074_7_gram1_left := by decide +kernel

private def box27074_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_7_gram0_left 0 0 0 7 (113188284582429) true).map Grid.toRows)
private def box27074_7_gram1_right : Option (Grid 12) := box27074_7_gram1_rightRows.map Grid.ofRows
private theorem box27074_7_gram1_right_eq : splitChild? row27074Orientation.signs box27074_7_gram0_left 0 0 0 7 (113188284582429) true = box27074_7_gram1_right := by decide +kernel

private theorem box27074_7_gram2_run : box27074_7_gram1_left.bind (run row27074Orientation.signs 0 0x0) = box27074_7_gram1_left :=
  run_from_zero row27074Orientation.signs 0 box27074_7_gram1_left

private def box27074_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_7_gram1_left 0 0 4 7 (-160344178163677) false).map Grid.toRows)
private def box27074_7_gram2_left : Option (Grid 12) := box27074_7_gram2_leftRows.map Grid.ofRows
private theorem box27074_7_gram2_left_eq : splitChild? row27074Orientation.signs box27074_7_gram1_left 0 0 4 7 (-160344178163677) false = box27074_7_gram2_left := by decide +kernel

private def box27074_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_7_gram1_left 0 0 4 7 (-160344178163677) true).map Grid.toRows)
private def box27074_7_gram2_right : Option (Grid 12) := box27074_7_gram2_rightRows.map Grid.ofRows
private theorem box27074_7_gram2_right_eq : splitChild? row27074Orientation.signs box27074_7_gram1_left 0 0 4 7 (-160344178163677) true = box27074_7_gram2_right := by decide +kernel

private def box27074_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_7_gram2_left.bind (run row27074Orientation.signs 5 0x7430732032a770437340))).map Grid.toRows)
private def box27074_7_gram3_run0 : Option (Grid 12) := box27074_7_gram3_run0Rows.map Grid.ofRows
private theorem box27074_7_gram3_run0_eq : (box27074_7_gram2_left.bind (run row27074Orientation.signs 5 0x7430732032a770437340)) = box27074_7_gram3_run0 := by decide +kernel

private theorem box27074_7_gram3_run : box27074_7_gram2_left.bind (run row27074Orientation.signs 5 0x7430732032a770437340) = box27074_7_gram3_run0 :=
  box27074_7_gram3_run0_eq

def box27074_7_gram3 : Tree 12 := .close 5 0x7430732032a770437340
private theorem box27074_7_gram3_checked : box27074_7_gram3.checkToFrom row27074Orientation.signs (fun _ => false) box27074_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box27074_7_gram3_run (by decide +kernel)

private def box27074_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_7_gram2_right.bind (run row27074Orientation.signs 10 0x4321324021404231324042a7a2533210214042a7))).map Grid.toRows)
private def box27074_7_gram4_run0 : Option (Grid 12) := box27074_7_gram4_run0Rows.map Grid.ofRows
private theorem box27074_7_gram4_run0_eq : (box27074_7_gram2_right.bind (run row27074Orientation.signs 10 0x4321324021404231324042a7a2533210214042a7)) = box27074_7_gram4_run0 := by decide +kernel

private theorem box27074_7_gram4_run : box27074_7_gram2_right.bind (run row27074Orientation.signs 10 0x4321324021404231324042a7a2533210214042a7) = box27074_7_gram4_run0 :=
  box27074_7_gram4_run0_eq

def box27074_7_gram4 : Tree 12 := .close 10 0x4321324021404231324042a7a2533210214042a7
private theorem box27074_7_gram4_checked : box27074_7_gram4.checkToFrom row27074Orientation.signs (fun _ => false) box27074_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box27074_7_gram4_run (by decide +kernel)

def box27074_7_gram2 : Tree 12 := .split 0 0x0 4 7 (-160344178163677) box27074_7_gram3 box27074_7_gram4
private theorem box27074_7_gram2_checked : box27074_7_gram2.checkToFrom row27074Orientation.signs (fun _ => false) box27074_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27074_7_gram2_run box27074_7_gram2_left_eq box27074_7_gram2_right_eq box27074_7_gram3_checked box27074_7_gram4_checked

private def box27074_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_7_gram1_right.bind (run row27074Orientation.signs 1 0x9740))).map Grid.toRows)
private def box27074_7_gram5_run0 : Option (Grid 12) := box27074_7_gram5_run0Rows.map Grid.ofRows
private theorem box27074_7_gram5_run0_eq : (box27074_7_gram1_right.bind (run row27074Orientation.signs 1 0x9740)) = box27074_7_gram5_run0 := by decide +kernel

private theorem box27074_7_gram5_run : box27074_7_gram1_right.bind (run row27074Orientation.signs 1 0x9740) = box27074_7_gram5_run0 :=
  box27074_7_gram5_run0_eq

private def box27074_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_7_gram5_run0 0 0 4 7 (-160344178163677) false).map Grid.toRows)
private def box27074_7_gram5_left : Option (Grid 12) := box27074_7_gram5_leftRows.map Grid.ofRows
private theorem box27074_7_gram5_left_eq : splitChild? row27074Orientation.signs box27074_7_gram5_run0 0 0 4 7 (-160344178163677) false = box27074_7_gram5_left := by decide +kernel

private def box27074_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_7_gram5_run0 0 0 4 7 (-160344178163677) true).map Grid.toRows)
private def box27074_7_gram5_right : Option (Grid 12) := box27074_7_gram5_rightRows.map Grid.ofRows
private theorem box27074_7_gram5_right_eq : splitChild? row27074Orientation.signs box27074_7_gram5_run0 0 0 4 7 (-160344178163677) true = box27074_7_gram5_right := by decide +kernel

private def box27074_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_7_gram5_left.bind (run row27074Orientation.signs 3 0x732032a773a4))).map Grid.toRows)
private def box27074_7_gram6_run0 : Option (Grid 12) := box27074_7_gram6_run0Rows.map Grid.ofRows
private theorem box27074_7_gram6_run0_eq : (box27074_7_gram5_left.bind (run row27074Orientation.signs 3 0x732032a773a4)) = box27074_7_gram6_run0 := by decide +kernel

private theorem box27074_7_gram6_run : box27074_7_gram5_left.bind (run row27074Orientation.signs 3 0x732032a773a4) = box27074_7_gram6_run0 :=
  box27074_7_gram6_run0_eq

def box27074_7_gram6 : Tree 12 := .close 3 0x732032a773a4
private theorem box27074_7_gram6_checked : box27074_7_gram6.checkToFrom row27074Orientation.signs (fun _ => false) box27074_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box27074_7_gram6_run (by decide +kernel)

private def box27074_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_7_gram5_right.bind (run row27074Orientation.signs 18 0x70a47094a072907270529042504254714231a0312140429792a697a4a98142a7a1747140))).map Grid.toRows)
private def box27074_7_gram7_run0 : Option (Grid 12) := box27074_7_gram7_run0Rows.map Grid.ofRows
private theorem box27074_7_gram7_run0_eq : (box27074_7_gram5_right.bind (run row27074Orientation.signs 18 0x70a47094a072907270529042504254714231a0312140429792a697a4a98142a7a1747140)) = box27074_7_gram7_run0 := by decide +kernel

private theorem box27074_7_gram7_run : box27074_7_gram5_right.bind (run row27074Orientation.signs 18 0x70a47094a072907270529042504254714231a0312140429792a697a4a98142a7a1747140) = box27074_7_gram7_run0 :=
  box27074_7_gram7_run0_eq

def box27074_7_gram7 : Tree 12 := .close 18 0x70a47094a072907270529042504254714231a0312140429792a697a4a98142a7a1747140
private theorem box27074_7_gram7_checked : box27074_7_gram7.checkToFrom row27074Orientation.signs (fun _ => false) box27074_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box27074_7_gram7_run (by decide +kernel)

def box27074_7_gram5 : Tree 12 := .split 1 0x9740 4 7 (-160344178163677) box27074_7_gram6 box27074_7_gram7
private theorem box27074_7_gram5_checked : box27074_7_gram5.checkToFrom row27074Orientation.signs (fun _ => false) box27074_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27074_7_gram5_run box27074_7_gram5_left_eq box27074_7_gram5_right_eq box27074_7_gram6_checked box27074_7_gram7_checked

def box27074_7_gram1 : Tree 12 := .split 0 0x0 0 7 (113188284582429) box27074_7_gram2 box27074_7_gram5
private theorem box27074_7_gram1_checked : box27074_7_gram1.checkToFrom row27074Orientation.signs (fun _ => false) box27074_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27074_7_gram1_run box27074_7_gram1_left_eq box27074_7_gram1_right_eq box27074_7_gram2_checked box27074_7_gram5_checked

private def box27074_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_7_gram0_right.bind (run row27074Orientation.signs 1 0x7041))).map Grid.toRows)
private def box27074_7_gram8_run0 : Option (Grid 12) := box27074_7_gram8_run0Rows.map Grid.ofRows
private theorem box27074_7_gram8_run0_eq : (box27074_7_gram0_right.bind (run row27074Orientation.signs 1 0x7041)) = box27074_7_gram8_run0 := by decide +kernel

private theorem box27074_7_gram8_run : box27074_7_gram0_right.bind (run row27074Orientation.signs 1 0x7041) = box27074_7_gram8_run0 :=
  box27074_7_gram8_run0_eq

private def box27074_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_7_gram8_run0 0 0 0 7 (108834109830784) false).map Grid.toRows)
private def box27074_7_gram8_left : Option (Grid 12) := box27074_7_gram8_leftRows.map Grid.ofRows
private theorem box27074_7_gram8_left_eq : splitChild? row27074Orientation.signs box27074_7_gram8_run0 0 0 0 7 (108834109830784) false = box27074_7_gram8_left := by decide +kernel

private def box27074_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_7_gram8_run0 0 0 0 7 (108834109830784) true).map Grid.toRows)
private def box27074_7_gram8_right : Option (Grid 12) := box27074_7_gram8_rightRows.map Grid.ofRows
private theorem box27074_7_gram8_right_eq : splitChild? row27074Orientation.signs box27074_7_gram8_run0 0 0 0 7 (108834109830784) true = box27074_7_gram8_right := by decide +kernel

private theorem box27074_7_gram9_run : box27074_7_gram8_left.bind (run row27074Orientation.signs 0 0x0) = box27074_7_gram8_left :=
  run_from_zero row27074Orientation.signs 0 box27074_7_gram8_left

private def box27074_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_7_gram8_left 0 0 4 7 (-67545793703079) false).map Grid.toRows)
private def box27074_7_gram9_left : Option (Grid 12) := box27074_7_gram9_leftRows.map Grid.ofRows
private theorem box27074_7_gram9_left_eq : splitChild? row27074Orientation.signs box27074_7_gram8_left 0 0 4 7 (-67545793703079) false = box27074_7_gram9_left := by decide +kernel

private def box27074_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_7_gram8_left 0 0 4 7 (-67545793703079) true).map Grid.toRows)
private def box27074_7_gram9_right : Option (Grid 12) := box27074_7_gram9_rightRows.map Grid.ofRows
private theorem box27074_7_gram9_right_eq : splitChild? row27074Orientation.signs box27074_7_gram8_left 0 0 4 7 (-67545793703079) true = box27074_7_gram9_right := by decide +kernel

private theorem box27074_7_gram10_run : box27074_7_gram9_left.bind (run row27074Orientation.signs 0 0x0) = box27074_7_gram9_left :=
  run_from_zero row27074Orientation.signs 0 box27074_7_gram9_left

private def box27074_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_7_gram9_left 0 0 0 7 (64990355651782) false).map Grid.toRows)
private def box27074_7_gram10_left : Option (Grid 12) := box27074_7_gram10_leftRows.map Grid.ofRows
private theorem box27074_7_gram10_left_eq : splitChild? row27074Orientation.signs box27074_7_gram9_left 0 0 0 7 (64990355651782) false = box27074_7_gram10_left := by decide +kernel

private def box27074_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_7_gram9_left 0 0 0 7 (64990355651782) true).map Grid.toRows)
private def box27074_7_gram10_right : Option (Grid 12) := box27074_7_gram10_rightRows.map Grid.ofRows
private theorem box27074_7_gram10_right_eq : splitChild? row27074Orientation.signs box27074_7_gram9_left 0 0 0 7 (64990355651782) true = box27074_7_gram10_right := by decide +kernel

private def box27074_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_7_gram10_left.bind (run row27074Orientation.signs 7 0x31203241213042a7427032707340))).map Grid.toRows)
private def box27074_7_gram11_run0 : Option (Grid 12) := box27074_7_gram11_run0Rows.map Grid.ofRows
private theorem box27074_7_gram11_run0_eq : (box27074_7_gram10_left.bind (run row27074Orientation.signs 7 0x31203241213042a7427032707340)) = box27074_7_gram11_run0 := by decide +kernel

private theorem box27074_7_gram11_run : box27074_7_gram10_left.bind (run row27074Orientation.signs 7 0x31203241213042a7427032707340) = box27074_7_gram11_run0 :=
  box27074_7_gram11_run0_eq

def box27074_7_gram11 : Tree 12 := .close 7 0x31203241213042a7427032707340
private theorem box27074_7_gram11_checked : box27074_7_gram11.checkToFrom row27074Orientation.signs (fun _ => false) box27074_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box27074_7_gram11_run (by decide +kernel)

private def box27074_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_7_gram10_right.bind (run row27074Orientation.signs 2 0x70a4a072))).map Grid.toRows)
private def box27074_7_gram12_run0 : Option (Grid 12) := box27074_7_gram12_run0Rows.map Grid.ofRows
private theorem box27074_7_gram12_run0_eq : (box27074_7_gram10_right.bind (run row27074Orientation.signs 2 0x70a4a072)) = box27074_7_gram12_run0 := by decide +kernel

private theorem box27074_7_gram12_run : box27074_7_gram10_right.bind (run row27074Orientation.signs 2 0x70a4a072) = box27074_7_gram12_run0 :=
  box27074_7_gram12_run0_eq

def box27074_7_gram12 : Tree 12 := .close 2 0x70a4a072
private theorem box27074_7_gram12_checked : box27074_7_gram12.checkToFrom row27074Orientation.signs (fun _ => false) box27074_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box27074_7_gram12_run (by decide +kernel)

def box27074_7_gram10 : Tree 12 := .split 0 0x0 0 7 (64990355651782) box27074_7_gram11 box27074_7_gram12
private theorem box27074_7_gram10_checked : box27074_7_gram10.checkToFrom row27074Orientation.signs (fun _ => false) box27074_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box27074_7_gram10_run box27074_7_gram10_left_eq box27074_7_gram10_right_eq box27074_7_gram11_checked box27074_7_gram12_checked

private theorem box27074_7_gram13_run : box27074_7_gram9_right.bind (run row27074Orientation.signs 0 0x0) = box27074_7_gram9_right :=
  run_from_zero row27074Orientation.signs 0 box27074_7_gram9_right

private def box27074_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_7_gram9_right 0 0 0 7 (64990355651782) false).map Grid.toRows)
private def box27074_7_gram13_left : Option (Grid 12) := box27074_7_gram13_leftRows.map Grid.ofRows
private theorem box27074_7_gram13_left_eq : splitChild? row27074Orientation.signs box27074_7_gram9_right 0 0 0 7 (64990355651782) false = box27074_7_gram13_left := by decide +kernel

private def box27074_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_7_gram9_right 0 0 0 7 (64990355651782) true).map Grid.toRows)
private def box27074_7_gram13_right : Option (Grid 12) := box27074_7_gram13_rightRows.map Grid.ofRows
private theorem box27074_7_gram13_right_eq : splitChild? row27074Orientation.signs box27074_7_gram9_right 0 0 0 7 (64990355651782) true = box27074_7_gram13_right := by decide +kernel

private def box27074_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_7_gram13_left.bind (run row27074Orientation.signs 8 0x72a3a273a37273203210213032707340))).map Grid.toRows)
private def box27074_7_gram14_run0 : Option (Grid 12) := box27074_7_gram14_run0Rows.map Grid.ofRows
private theorem box27074_7_gram14_run0_eq : (box27074_7_gram13_left.bind (run row27074Orientation.signs 8 0x72a3a273a37273203210213032707340)) = box27074_7_gram14_run0 := by decide +kernel

private theorem box27074_7_gram14_run : box27074_7_gram13_left.bind (run row27074Orientation.signs 8 0x72a3a273a37273203210213032707340) = box27074_7_gram14_run0 :=
  box27074_7_gram14_run0_eq

def box27074_7_gram14 : Tree 12 := .close 8 0x72a3a273a37273203210213032707340
private theorem box27074_7_gram14_checked : box27074_7_gram14.checkToFrom row27074Orientation.signs (fun _ => false) box27074_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box27074_7_gram14_run (by decide +kernel)

private def box27074_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_7_gram13_right.bind (run row27074Orientation.signs 9 0x321080a3423142a0a1302130a07232707340))).map Grid.toRows)
private def box27074_7_gram15_run0 : Option (Grid 12) := box27074_7_gram15_run0Rows.map Grid.ofRows
private theorem box27074_7_gram15_run0_eq : (box27074_7_gram13_right.bind (run row27074Orientation.signs 9 0x321080a3423142a0a1302130a07232707340)) = box27074_7_gram15_run0 := by decide +kernel

private theorem box27074_7_gram15_run : box27074_7_gram13_right.bind (run row27074Orientation.signs 9 0x321080a3423142a0a1302130a07232707340) = box27074_7_gram15_run0 :=
  box27074_7_gram15_run0_eq

private def box27074_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_7_gram15_run0 0 0 4 7 (-44346197587930) false).map Grid.toRows)
private def box27074_7_gram15_left : Option (Grid 12) := box27074_7_gram15_leftRows.map Grid.ofRows
private theorem box27074_7_gram15_left_eq : splitChild? row27074Orientation.signs box27074_7_gram15_run0 0 0 4 7 (-44346197587930) false = box27074_7_gram15_left := by decide +kernel

private def box27074_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_7_gram15_run0 0 0 4 7 (-44346197587930) true).map Grid.toRows)
private def box27074_7_gram15_right : Option (Grid 12) := box27074_7_gram15_rightRows.map Grid.ofRows
private theorem box27074_7_gram15_right_eq : splitChild? row27074Orientation.signs box27074_7_gram15_run0 0 0 4 7 (-44346197587930) true = box27074_7_gram15_right := by decide +kernel

private def box27074_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_7_gram15_left.bind (run row27074Orientation.signs 2 0x40a770a4))).map Grid.toRows)
private def box27074_7_gram16_run0 : Option (Grid 12) := box27074_7_gram16_run0Rows.map Grid.ofRows
private theorem box27074_7_gram16_run0_eq : (box27074_7_gram15_left.bind (run row27074Orientation.signs 2 0x40a770a4)) = box27074_7_gram16_run0 := by decide +kernel

private theorem box27074_7_gram16_run : box27074_7_gram15_left.bind (run row27074Orientation.signs 2 0x40a770a4) = box27074_7_gram16_run0 :=
  box27074_7_gram16_run0_eq

def box27074_7_gram16 : Tree 12 := .close 2 0x40a770a4
private theorem box27074_7_gram16_checked : box27074_7_gram16.checkToFrom row27074Orientation.signs (fun _ => false) box27074_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box27074_7_gram16_run (by decide +kernel)

private def box27074_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_7_gram15_right.bind (run row27074Orientation.signs 32 0x4296927497819281827142317120321064a992a6a96297427142813292818271a2414231982182302130321092a6a25381438043a96292819821532182302130321092a6a25353218470a5403240214042312140541032108143804350414231502184702140a5304230321021404230213042a7804354718470327073407140))).map Grid.toRows)
private def box27074_7_gram17_run0 : Option (Grid 12) := box27074_7_gram17_run0Rows.map Grid.ofRows
private theorem box27074_7_gram17_run0_eq : (box27074_7_gram15_right.bind (run row27074Orientation.signs 32 0x4296927497819281827142317120321064a992a6a96297427142813292818271a2414231982182302130321092a6a25381438043a96292819821532182302130321092a6a25353218470a5403240214042312140541032108143804350414231502184702140a5304230321021404230213042a7804354718470327073407140)) = box27074_7_gram17_run0 := by decide +kernel

private def box27074_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_7_gram17_run0.bind (run row27074Orientation.signs 32 0x4296927497819281827142317120321064a992a6a96297427142813292818271a2414231982182302130321092a6a25381438043a96292819821532182302130))).map Grid.toRows)
private def box27074_7_gram17_run32 : Option (Grid 12) := box27074_7_gram17_run32Rows.map Grid.ofRows
private theorem box27074_7_gram17_run32_eq : (box27074_7_gram17_run0.bind (run row27074Orientation.signs 32 0x4296927497819281827142317120321064a992a6a96297427142813292818271a2414231982182302130321092a6a25381438043a96292819821532182302130)) = box27074_7_gram17_run32 := by decide +kernel

private theorem box27074_7_gram17_run : box27074_7_gram15_right.bind (run row27074Orientation.signs 64 0x4296927497819281827142317120321064a992a6a96297427142813292818271a2414231982182302130321092a6a25381438043a96292819821532182302130321092a6a25353218470a5403240214042312140541032108143804350414231502184702140a5304230321021404230213042a7804354718470327073407140) = box27074_7_gram17_run32 :=
  run_from_eq row27074Orientation.signs 32 32 0x4296927497819281827142317120321064a992a6a96297427142813292818271a2414231982182302130321092a6a25381438043a96292819821532182302130321092a6a25353218470a5403240214042312140541032108143804350414231502184702140a5304230321021404230213042a7804354718470327073407140 box27074_7_gram17_run0_eq (box27074_7_gram17_run32_eq)

def box27074_7_gram17 : Tree 12 := .close 64 0x4296927497819281827142317120321064a992a6a96297427142813292818271a2414231982182302130321092a6a25381438043a96292819821532182302130321092a6a25353218470a5403240214042312140541032108143804350414231502184702140a5304230321021404230213042a7804354718470327073407140
private theorem box27074_7_gram17_checked : box27074_7_gram17.checkToFrom row27074Orientation.signs (fun _ => false) box27074_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box27074_7_gram17_run (by decide +kernel)

def box27074_7_gram15 : Tree 12 := .split 9 0x321080a3423142a0a1302130a07232707340 4 7 (-44346197587930) box27074_7_gram16 box27074_7_gram17
private theorem box27074_7_gram15_checked : box27074_7_gram15.checkToFrom row27074Orientation.signs (fun _ => false) box27074_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box27074_7_gram15_run box27074_7_gram15_left_eq box27074_7_gram15_right_eq box27074_7_gram16_checked box27074_7_gram17_checked

def box27074_7_gram13 : Tree 12 := .split 0 0x0 0 7 (64990355651782) box27074_7_gram14 box27074_7_gram15
private theorem box27074_7_gram13_checked : box27074_7_gram13.checkToFrom row27074Orientation.signs (fun _ => false) box27074_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box27074_7_gram13_run box27074_7_gram13_left_eq box27074_7_gram13_right_eq box27074_7_gram14_checked box27074_7_gram15_checked

def box27074_7_gram9 : Tree 12 := .split 0 0x0 4 7 (-67545793703079) box27074_7_gram10 box27074_7_gram13
private theorem box27074_7_gram9_checked : box27074_7_gram9.checkToFrom row27074Orientation.signs (fun _ => false) box27074_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box27074_7_gram9_run box27074_7_gram9_left_eq box27074_7_gram9_right_eq box27074_7_gram10_checked box27074_7_gram13_checked

private theorem box27074_7_gram18_run : box27074_7_gram8_right.bind (run row27074Orientation.signs 0 0x0) = box27074_7_gram8_right :=
  run_from_zero row27074Orientation.signs 0 box27074_7_gram8_right

private def box27074_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_7_gram8_right 0 0 4 7 (-67545793703079) false).map Grid.toRows)
private def box27074_7_gram18_left : Option (Grid 12) := box27074_7_gram18_leftRows.map Grid.ofRows
private theorem box27074_7_gram18_left_eq : splitChild? row27074Orientation.signs box27074_7_gram8_right 0 0 4 7 (-67545793703079) false = box27074_7_gram18_left := by decide +kernel

private def box27074_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_7_gram8_right 0 0 4 7 (-67545793703079) true).map Grid.toRows)
private def box27074_7_gram18_right : Option (Grid 12) := box27074_7_gram18_rightRows.map Grid.ofRows
private theorem box27074_7_gram18_right_eq : splitChild? row27074Orientation.signs box27074_7_gram8_right 0 0 4 7 (-67545793703079) true = box27074_7_gram18_right := by decide +kernel

private def box27074_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_7_gram18_left.bind (run row27074Orientation.signs 20 0x40323241423121404230321042a721a7a1742150714050a770a4a041a031a130a174a07270417140))).map Grid.toRows)
private def box27074_7_gram19_run0 : Option (Grid 12) := box27074_7_gram19_run0Rows.map Grid.ofRows
private theorem box27074_7_gram19_run0_eq : (box27074_7_gram18_left.bind (run row27074Orientation.signs 20 0x40323241423121404230321042a721a7a1742150714050a770a4a041a031a130a174a07270417140)) = box27074_7_gram19_run0 := by decide +kernel

private theorem box27074_7_gram19_run : box27074_7_gram18_left.bind (run row27074Orientation.signs 20 0x40323241423121404230321042a721a7a1742150714050a770a4a041a031a130a174a07270417140) = box27074_7_gram19_run0 :=
  box27074_7_gram19_run0_eq

def box27074_7_gram19 : Tree 12 := .close 20 0x40323241423121404230321042a721a7a1742150714050a770a4a041a031a130a174a07270417140
private theorem box27074_7_gram19_checked : box27074_7_gram19.checkToFrom row27074Orientation.signs (fun _ => false) box27074_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box27074_7_gram19_run (by decide +kernel)

private def box27074_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_7_gram18_right.bind (run row27074Orientation.signs 17 0x4283a253a571a04184a0a140a130a174a04182707140a130a17480a3a07270417140))).map Grid.toRows)
private def box27074_7_gram20_run0 : Option (Grid 12) := box27074_7_gram20_run0Rows.map Grid.ofRows
private theorem box27074_7_gram20_run0_eq : (box27074_7_gram18_right.bind (run row27074Orientation.signs 17 0x4283a253a571a04184a0a140a130a174a04182707140a130a17480a3a07270417140)) = box27074_7_gram20_run0 := by decide +kernel

private theorem box27074_7_gram20_run : box27074_7_gram18_right.bind (run row27074Orientation.signs 17 0x4283a253a571a04184a0a140a130a174a04182707140a130a17480a3a07270417140) = box27074_7_gram20_run0 :=
  box27074_7_gram20_run0_eq

private def box27074_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_7_gram20_run0 0 0 0 7 (137622185509715) false).map Grid.toRows)
private def box27074_7_gram20_left : Option (Grid 12) := box27074_7_gram20_leftRows.map Grid.ofRows
private theorem box27074_7_gram20_left_eq : splitChild? row27074Orientation.signs box27074_7_gram20_run0 0 0 0 7 (137622185509715) false = box27074_7_gram20_left := by decide +kernel

private def box27074_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_7_gram20_run0 0 0 0 7 (137622185509715) true).map Grid.toRows)
private def box27074_7_gram20_right : Option (Grid 12) := box27074_7_gram20_rightRows.map Grid.ofRows
private theorem box27074_7_gram20_right_eq : splitChild? row27074Orientation.signs box27074_7_gram20_run0 0 0 0 7 (137622185509715) true = box27074_7_gram20_right := by decide +kernel

private def box27074_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_7_gram20_left.bind (run row27074Orientation.signs 32 0x5420541052a742a75087a29650a3a072807270428291a9819281a5718271982153214270714021407420321092a64296a174a9813270a3407340a140714064a992a6a1748143a962a9819281a041982184a074a021808470a270827092a6a17481438043a981a041982184a02180847082704270714092a6a17481438043a962a9819281982184a074a021808470a2708270a14092a681438043a04184a08470a270a17480a3a0724231218082707140))).map Grid.toRows)
private def box27074_7_gram21_run0 : Option (Grid 12) := box27074_7_gram21_run0Rows.map Grid.ofRows
private theorem box27074_7_gram21_run0_eq : (box27074_7_gram20_left.bind (run row27074Orientation.signs 32 0x5420541052a742a75087a29650a3a072807270428291a9819281a5718271982153214270714021407420321092a64296a174a9813270a3407340a140714064a992a6a1748143a962a9819281a041982184a074a021808470a270827092a6a17481438043a981a041982184a02180847082704270714092a6a17481438043a962a9819281982184a074a021808470a2708270a14092a681438043a04184a08470a270a17480a3a0724231218082707140)) = box27074_7_gram21_run0 := by decide +kernel

private def box27074_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_7_gram21_run0.bind (run row27074Orientation.signs 32 0x5420541052a742a75087a29650a3a072807270428291a9819281a5718271982153214270714021407420321092a64296a174a9813270a3407340a140714064a992a6a1748143a962a9819281a041982184a074a021808470a270827092a6a17481438043a981a041982184a021808470))).map Grid.toRows)
private def box27074_7_gram21_run32 : Option (Grid 12) := box27074_7_gram21_run32Rows.map Grid.ofRows
private theorem box27074_7_gram21_run32_eq : (box27074_7_gram21_run0.bind (run row27074Orientation.signs 32 0x5420541052a742a75087a29650a3a072807270428291a9819281a5718271982153214270714021407420321092a64296a174a9813270a3407340a140714064a992a6a1748143a962a9819281a041982184a074a021808470a270827092a6a17481438043a981a041982184a021808470)) = box27074_7_gram21_run32 := by decide +kernel

private def box27074_7_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_7_gram21_run32.bind (run row27074Orientation.signs 24 0x5420541052a742a75087a29650a3a072807270428291a9819281a5718271982153214270714021407420321092a64296))).map Grid.toRows)
private def box27074_7_gram21_run64 : Option (Grid 12) := box27074_7_gram21_run64Rows.map Grid.ofRows
private theorem box27074_7_gram21_run64_eq : (box27074_7_gram21_run32.bind (run row27074Orientation.signs 24 0x5420541052a742a75087a29650a3a072807270428291a9819281a5718271982153214270714021407420321092a64296)) = box27074_7_gram21_run64 := by decide +kernel

private theorem box27074_7_gram21_run : box27074_7_gram20_left.bind (run row27074Orientation.signs 88 0x5420541052a742a75087a29650a3a072807270428291a9819281a5718271982153214270714021407420321092a64296a174a9813270a3407340a140714064a992a6a1748143a962a9819281a041982184a074a021808470a270827092a6a17481438043a981a041982184a02180847082704270714092a6a17481438043a962a9819281982184a074a021808470a2708270a14092a681438043a04184a08470a270a17480a3a0724231218082707140) = box27074_7_gram21_run64 :=
  run_from_eq row27074Orientation.signs 32 56 0x5420541052a742a75087a29650a3a072807270428291a9819281a5718271982153214270714021407420321092a64296a174a9813270a3407340a140714064a992a6a1748143a962a9819281a041982184a074a021808470a270827092a6a17481438043a981a041982184a02180847082704270714092a6a17481438043a962a9819281982184a074a021808470a2708270a14092a681438043a04184a08470a270a17480a3a0724231218082707140 box27074_7_gram21_run0_eq (run_from_eq row27074Orientation.signs 32 24 0x5420541052a742a75087a29650a3a072807270428291a9819281a5718271982153214270714021407420321092a64296a174a9813270a3407340a140714064a992a6a1748143a962a9819281a041982184a074a021808470a270827092a6a17481438043a981a041982184a021808470 box27074_7_gram21_run32_eq (box27074_7_gram21_run64_eq))

def box27074_7_gram21 : Tree 12 := .close 88 0x5420541052a742a75087a29650a3a072807270428291a9819281a5718271982153214270714021407420321092a64296a174a9813270a3407340a140714064a992a6a1748143a962a9819281a041982184a074a021808470a270827092a6a17481438043a981a041982184a02180847082704270714092a6a17481438043a962a9819281982184a074a021808470a2708270a14092a681438043a04184a08470a270a17480a3a0724231218082707140
private theorem box27074_7_gram21_checked : box27074_7_gram21.checkToFrom row27074Orientation.signs (fun _ => false) box27074_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box27074_7_gram21_run (by decide +kernel)

private def box27074_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_7_gram20_right.bind (run row27074Orientation.signs 11 0x1075504154a0a530508750a3a0728571547180717140))).map Grid.toRows)
private def box27074_7_gram22_run0 : Option (Grid 12) := box27074_7_gram22_run0Rows.map Grid.ofRows
private theorem box27074_7_gram22_run0_eq : (box27074_7_gram20_right.bind (run row27074Orientation.signs 11 0x1075504154a0a530508750a3a0728571547180717140)) = box27074_7_gram22_run0 := by decide +kernel

private theorem box27074_7_gram22_run : box27074_7_gram20_right.bind (run row27074Orientation.signs 11 0x1075504154a0a530508750a3a0728571547180717140) = box27074_7_gram22_run0 :=
  box27074_7_gram22_run0_eq

def box27074_7_gram22 : Tree 12 := .close 11 0x1075504154a0a530508750a3a0728571547180717140
private theorem box27074_7_gram22_checked : box27074_7_gram22.checkToFrom row27074Orientation.signs (fun _ => false) box27074_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box27074_7_gram22_run (by decide +kernel)

def box27074_7_gram20 : Tree 12 := .split 17 0x4283a253a571a04184a0a140a130a174a04182707140a130a17480a3a07270417140 0 7 (137622185509715) box27074_7_gram21 box27074_7_gram22
private theorem box27074_7_gram20_checked : box27074_7_gram20.checkToFrom row27074Orientation.signs (fun _ => false) box27074_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box27074_7_gram20_run box27074_7_gram20_left_eq box27074_7_gram20_right_eq box27074_7_gram21_checked box27074_7_gram22_checked

def box27074_7_gram18 : Tree 12 := .split 0 0x0 4 7 (-67545793703079) box27074_7_gram19 box27074_7_gram20
private theorem box27074_7_gram18_checked : box27074_7_gram18.checkToFrom row27074Orientation.signs (fun _ => false) box27074_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box27074_7_gram18_run box27074_7_gram18_left_eq box27074_7_gram18_right_eq box27074_7_gram19_checked box27074_7_gram20_checked

def box27074_7_gram8 : Tree 12 := .split 1 0x7041 0 7 (108834109830784) box27074_7_gram9 box27074_7_gram18
private theorem box27074_7_gram8_checked : box27074_7_gram8.checkToFrom row27074Orientation.signs (fun _ => false) box27074_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27074_7_gram8_run box27074_7_gram8_left_eq box27074_7_gram8_right_eq box27074_7_gram9_checked box27074_7_gram18_checked

def box27074_7_gram0 : Tree 12 := .split 7 0xa253321021505021a573a0439041 4 7 (-113944985933378) box27074_7_gram1 box27074_7_gram8
private theorem box27074_7_gram0_checked : box27074_7_gram0.checkToFrom row27074Orientation.signs (fun _ => false) box27074_7_start = true :=
  Tree.checkToFrom_split_eq box27074_7_gram0_run box27074_7_gram0_left_eq box27074_7_gram0_right_eq box27074_7_gram1_checked box27074_7_gram8_checked

def box27074_7 : CoherenceTree 12 := .box box27074_7_gram0

theorem box27074_7_checked : box27074_7.withAngles row27074Pattern row27074Orientation.signs row27074Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27074Pattern) (s := row27074Orientation.signs) (cuts := row27074Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27074_7_gram0)
    box27074_7_start_eq box27074_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

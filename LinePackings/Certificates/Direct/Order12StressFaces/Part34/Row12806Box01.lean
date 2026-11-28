module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12806 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12806_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12806Pattern row12806Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box12806_1_start : Option (Grid 12) := box12806_1_startRows.map Grid.ofRows
private theorem box12806_1_start_eq : (some (angleStart row12806Pattern row12806Cuts (204157319045446, 204526754952379))) = box12806_1_start := by decide +kernel

private def box12806_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_1_start.bind (run row12806Orientation.signs 7 0x321021303210213032102130b1a4))).map Grid.toRows)
private def box12806_1_gram0_run0 : Option (Grid 12) := box12806_1_gram0_run0Rows.map Grid.ofRows
private theorem box12806_1_gram0_run0_eq : (box12806_1_start.bind (run row12806Orientation.signs 7 0x321021303210213032102130b1a4)) = box12806_1_gram0_run0 := by decide +kernel

private theorem box12806_1_gram0_run : box12806_1_start.bind (run row12806Orientation.signs 7 0x321021303210213032102130b1a4) = box12806_1_gram0_run0 :=
  box12806_1_gram0_run0_eq

private def box12806_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_1_gram0_run0 0 0 3 4 (109603744591009) false).map Grid.toRows)
private def box12806_1_gram0_left : Option (Grid 12) := box12806_1_gram0_leftRows.map Grid.ofRows
private theorem box12806_1_gram0_left_eq : splitChild? row12806Orientation.signs box12806_1_gram0_run0 0 0 3 4 (109603744591009) false = box12806_1_gram0_left := by decide +kernel

private def box12806_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_1_gram0_run0 0 0 3 4 (109603744591009) true).map Grid.toRows)
private def box12806_1_gram0_right : Option (Grid 12) := box12806_1_gram0_rightRows.map Grid.ofRows
private theorem box12806_1_gram0_right_eq : splitChild? row12806Orientation.signs box12806_1_gram0_run0 0 0 3 4 (109603744591009) true = box12806_1_gram0_right := by decide +kernel

private def box12806_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_1_gram0_left.bind (run row12806Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12806_1_gram1_run0 : Option (Grid 12) := box12806_1_gram1_run0Rows.map Grid.ofRows
private theorem box12806_1_gram1_run0_eq : (box12806_1_gram0_left.bind (run row12806Orientation.signs 1 0x4031)) = box12806_1_gram1_run0 := by decide +kernel

private theorem box12806_1_gram1_run : box12806_1_gram0_left.bind (run row12806Orientation.signs 1 0x4031) = box12806_1_gram1_run0 :=
  box12806_1_gram1_run0_eq

private def box12806_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_1_gram1_run0 0 0 3 11 (-109603744591010) false).map Grid.toRows)
private def box12806_1_gram1_left : Option (Grid 12) := box12806_1_gram1_leftRows.map Grid.ofRows
private theorem box12806_1_gram1_left_eq : splitChild? row12806Orientation.signs box12806_1_gram1_run0 0 0 3 11 (-109603744591010) false = box12806_1_gram1_left := by decide +kernel

private def box12806_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_1_gram1_run0 0 0 3 11 (-109603744591010) true).map Grid.toRows)
private def box12806_1_gram1_right : Option (Grid 12) := box12806_1_gram1_rightRows.map Grid.ofRows
private theorem box12806_1_gram1_right_eq : splitChild? row12806Orientation.signs box12806_1_gram1_run0 0 0 3 11 (-109603744591010) true = box12806_1_gram1_right := by decide +kernel

private theorem box12806_1_gram2_run : box12806_1_gram1_left.bind (run row12806Orientation.signs 0 0x0) = box12806_1_gram1_left :=
  run_from_zero row12806Orientation.signs 0 box12806_1_gram1_left

private def box12806_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_1_gram1_left 0 0 3 4 (62142239410324) false).map Grid.toRows)
private def box12806_1_gram2_left : Option (Grid 12) := box12806_1_gram2_leftRows.map Grid.ofRows
private theorem box12806_1_gram2_left_eq : splitChild? row12806Orientation.signs box12806_1_gram1_left 0 0 3 4 (62142239410324) false = box12806_1_gram2_left := by decide +kernel

private def box12806_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_1_gram1_left 0 0 3 4 (62142239410324) true).map Grid.toRows)
private def box12806_1_gram2_right : Option (Grid 12) := box12806_1_gram2_rightRows.map Grid.ofRows
private theorem box12806_1_gram2_right_eq : splitChild? row12806Orientation.signs box12806_1_gram1_left 0 0 3 4 (62142239410324) true = box12806_1_gram2_right := by decide +kernel

private def box12806_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_1_gram2_left.bind (run row12806Orientation.signs 2 0x81434031))).map Grid.toRows)
private def box12806_1_gram3_run0 : Option (Grid 12) := box12806_1_gram3_run0Rows.map Grid.ofRows
private theorem box12806_1_gram3_run0_eq : (box12806_1_gram2_left.bind (run row12806Orientation.signs 2 0x81434031)) = box12806_1_gram3_run0 := by decide +kernel

private theorem box12806_1_gram3_run : box12806_1_gram2_left.bind (run row12806Orientation.signs 2 0x81434031) = box12806_1_gram3_run0 :=
  box12806_1_gram3_run0_eq

private def box12806_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_1_gram3_run0 0 0 3 11 (-157065249771695) false).map Grid.toRows)
private def box12806_1_gram3_left : Option (Grid 12) := box12806_1_gram3_leftRows.map Grid.ofRows
private theorem box12806_1_gram3_left_eq : splitChild? row12806Orientation.signs box12806_1_gram3_run0 0 0 3 11 (-157065249771695) false = box12806_1_gram3_left := by decide +kernel

private def box12806_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_1_gram3_run0 0 0 3 11 (-157065249771695) true).map Grid.toRows)
private def box12806_1_gram3_right : Option (Grid 12) := box12806_1_gram3_rightRows.map Grid.ofRows
private theorem box12806_1_gram3_right_eq : splitChild? row12806Orientation.signs box12806_1_gram3_run0 0 0 3 11 (-157065249771695) true = box12806_1_gram3_right := by decide +kernel

private def box12806_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_1_gram3_left.bind (run row12806Orientation.signs 32 0xb094b08440939043905284b08490b980b0875087908570b490838753b9439052b7a185b7b0875087927684a59785938570b4a1548753b7a172a175ba85b753b451b4a154b183b173875374b1b7a1537175ba85b781b785b451b487b3b183b173b7a151ba81b7b183b04375ba74ba81b787b3b073b7a1b1837083814393b853b487b384b3b783b083))).map Grid.toRows)
private def box12806_1_gram4_run0 : Option (Grid 12) := box12806_1_gram4_run0Rows.map Grid.ofRows
private theorem box12806_1_gram4_run0_eq : (box12806_1_gram3_left.bind (run row12806Orientation.signs 32 0xb094b08440939043905284b08490b980b0875087908570b490838753b9439052b7a185b7b0875087927684a59785938570b4a1548753b7a172a175ba85b753b451b4a154b183b173875374b1b7a1537175ba85b781b785b451b487b3b183b173b7a151ba81b7b183b04375ba74ba81b787b3b073b7a1b1837083814393b853b487b384b3b783b083)) = box12806_1_gram4_run0 := by decide +kernel

private def box12806_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_1_gram4_run0.bind (run row12806Orientation.signs 32 0xb094b08440939043905284b08490b980b0875087908570b490838753b9439052b7a185b7b0875087927684a59785938570b4a1548753b7a172a175ba85b753b451b4a154b183b173))).map Grid.toRows)
private def box12806_1_gram4_run32 : Option (Grid 12) := box12806_1_gram4_run32Rows.map Grid.ofRows
private theorem box12806_1_gram4_run32_eq : (box12806_1_gram4_run0.bind (run row12806Orientation.signs 32 0xb094b08440939043905284b08490b980b0875087908570b490838753b9439052b7a185b7b0875087927684a59785938570b4a1548753b7a172a175ba85b753b451b4a154b183b173)) = box12806_1_gram4_run32 := by decide +kernel

private def box12806_1_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_1_gram4_run32.bind (run row12806Orientation.signs 4 0xb094b08440939043))).map Grid.toRows)
private def box12806_1_gram4_run64 : Option (Grid 12) := box12806_1_gram4_run64Rows.map Grid.ofRows
private theorem box12806_1_gram4_run64_eq : (box12806_1_gram4_run32.bind (run row12806Orientation.signs 4 0xb094b08440939043)) = box12806_1_gram4_run64 := by decide +kernel

private theorem box12806_1_gram4_run : box12806_1_gram3_left.bind (run row12806Orientation.signs 68 0xb094b08440939043905284b08490b980b0875087908570b490838753b9439052b7a185b7b0875087927684a59785938570b4a1548753b7a172a175ba85b753b451b4a154b183b173875374b1b7a1537175ba85b781b785b451b487b3b183b173b7a151ba81b7b183b04375ba74ba81b787b3b073b7a1b1837083814393b853b487b384b3b783b083) = box12806_1_gram4_run64 :=
  run_from_eq row12806Orientation.signs 32 36 0xb094b08440939043905284b08490b980b0875087908570b490838753b9439052b7a185b7b0875087927684a59785938570b4a1548753b7a172a175ba85b753b451b4a154b183b173875374b1b7a1537175ba85b781b785b451b487b3b183b173b7a151ba81b7b183b04375ba74ba81b787b3b073b7a1b1837083814393b853b487b384b3b783b083 box12806_1_gram4_run0_eq (run_from_eq row12806Orientation.signs 32 4 0xb094b08440939043905284b08490b980b0875087908570b490838753b9439052b7a185b7b0875087927684a59785938570b4a1548753b7a172a175ba85b753b451b4a154b183b173 box12806_1_gram4_run32_eq (box12806_1_gram4_run64_eq))

def box12806_1_gram4 : Tree 12 := .close 68 0xb094b08440939043905284b08490b980b0875087908570b490838753b9439052b7a185b7b0875087927684a59785938570b4a1548753b7a172a175ba85b753b451b4a154b183b173875374b1b7a1537175ba85b781b785b451b487b3b183b173b7a151ba81b7b183b04375ba74ba81b787b3b073b7a1b1837083814393b853b487b384b3b783b083
private theorem box12806_1_gram4_checked : box12806_1_gram4.checkToFrom row12806Orientation.signs (fun _ => false) box12806_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box12806_1_gram4_run (by decide +kernel)

private def box12806_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_1_gram3_right.bind (run row12806Orientation.signs 32 0x21a77296978595b492b487b3b983b943b2439243b3429342321085b7927642b59785938521b487b34253b243b7a172a132402130321085b721b4a15487b3b1834253b243b7a1324081b742b551b4b183b7a1b2a142ba51ba81b753b487b3b1838143b7a1b2a153baa3b484b3b183))).map Grid.toRows)
private def box12806_1_gram5_run0 : Option (Grid 12) := box12806_1_gram5_run0Rows.map Grid.ofRows
private theorem box12806_1_gram5_run0_eq : (box12806_1_gram3_right.bind (run row12806Orientation.signs 32 0x21a77296978595b492b487b3b983b943b2439243b3429342321085b7927642b59785938521b487b34253b243b7a172a132402130321085b721b4a15487b3b1834253b243b7a1324081b742b551b4b183b7a1b2a142ba51ba81b753b487b3b1838143b7a1b2a153baa3b484b3b183)) = box12806_1_gram5_run0 := by decide +kernel

private def box12806_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_1_gram5_run0.bind (run row12806Orientation.signs 23 0x21a77296978595b492b487b3b983b943b2439243b3429342321085b7927642b59785938521b487b34253b243b7a1))).map Grid.toRows)
private def box12806_1_gram5_run32 : Option (Grid 12) := box12806_1_gram5_run32Rows.map Grid.ofRows
private theorem box12806_1_gram5_run32_eq : (box12806_1_gram5_run0.bind (run row12806Orientation.signs 23 0x21a77296978595b492b487b3b983b943b2439243b3429342321085b7927642b59785938521b487b34253b243b7a1)) = box12806_1_gram5_run32 := by decide +kernel

private theorem box12806_1_gram5_run : box12806_1_gram3_right.bind (run row12806Orientation.signs 55 0x21a77296978595b492b487b3b983b943b2439243b3429342321085b7927642b59785938521b487b34253b243b7a172a132402130321085b721b4a15487b3b1834253b243b7a1324081b742b551b4b183b7a1b2a142ba51ba81b753b487b3b1838143b7a1b2a153baa3b484b3b183) = box12806_1_gram5_run32 :=
  run_from_eq row12806Orientation.signs 32 23 0x21a77296978595b492b487b3b983b943b2439243b3429342321085b7927642b59785938521b487b34253b243b7a172a132402130321085b721b4a15487b3b1834253b243b7a1324081b742b551b4b183b7a1b2a142ba51ba81b753b487b3b1838143b7a1b2a153baa3b484b3b183 box12806_1_gram5_run0_eq (box12806_1_gram5_run32_eq)

def box12806_1_gram5 : Tree 12 := .close 55 0x21a77296978595b492b487b3b983b943b2439243b3429342321085b7927642b59785938521b487b34253b243b7a172a132402130321085b721b4a15487b3b1834253b243b7a1324081b742b551b4b183b7a1b2a142ba51ba81b753b487b3b1838143b7a1b2a153baa3b484b3b183
private theorem box12806_1_gram5_checked : box12806_1_gram5.checkToFrom row12806Orientation.signs (fun _ => false) box12806_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box12806_1_gram5_run (by decide +kernel)

def box12806_1_gram3 : Tree 12 := .split 2 0x81434031 3 11 (-157065249771695) box12806_1_gram4 box12806_1_gram5
private theorem box12806_1_gram3_checked : box12806_1_gram3.checkToFrom row12806Orientation.signs (fun _ => false) box12806_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box12806_1_gram3_run box12806_1_gram3_left_eq box12806_1_gram3_right_eq box12806_1_gram4_checked box12806_1_gram5_checked

private def box12806_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_1_gram2_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_1_gram6_run0 : Option (Grid 12) := box12806_1_gram6_run0Rows.map Grid.ofRows
private theorem box12806_1_gram6_run0_eq : (box12806_1_gram2_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_1_gram6_run0 := by decide +kernel

private theorem box12806_1_gram6_run : box12806_1_gram2_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_1_gram6_run0 :=
  box12806_1_gram6_run0_eq

def box12806_1_gram6 : Tree 12 := .close 2 0x43204031
private theorem box12806_1_gram6_checked : box12806_1_gram6.checkToFrom row12806Orientation.signs (fun _ => false) box12806_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box12806_1_gram6_run (by decide +kernel)

def box12806_1_gram2 : Tree 12 := .split 0 0x0 3 4 (62142239410324) box12806_1_gram3 box12806_1_gram6
private theorem box12806_1_gram2_checked : box12806_1_gram2.checkToFrom row12806Orientation.signs (fun _ => false) box12806_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box12806_1_gram2_run box12806_1_gram2_left_eq box12806_1_gram2_right_eq box12806_1_gram3_checked box12806_1_gram6_checked

private def box12806_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_1_gram1_right.bind (run row12806Orientation.signs 1 0xb083))).map Grid.toRows)
private def box12806_1_gram7_run0 : Option (Grid 12) := box12806_1_gram7_run0Rows.map Grid.ofRows
private theorem box12806_1_gram7_run0_eq : (box12806_1_gram1_right.bind (run row12806Orientation.signs 1 0xb083)) = box12806_1_gram7_run0 := by decide +kernel

private theorem box12806_1_gram7_run : box12806_1_gram1_right.bind (run row12806Orientation.signs 1 0xb083) = box12806_1_gram7_run0 :=
  box12806_1_gram7_run0_eq

private def box12806_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_1_gram7_run0 0 0 3 11 (-62142239410325) false).map Grid.toRows)
private def box12806_1_gram7_left : Option (Grid 12) := box12806_1_gram7_leftRows.map Grid.ofRows
private theorem box12806_1_gram7_left_eq : splitChild? row12806Orientation.signs box12806_1_gram7_run0 0 0 3 11 (-62142239410325) false = box12806_1_gram7_left := by decide +kernel

private def box12806_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_1_gram7_run0 0 0 3 11 (-62142239410325) true).map Grid.toRows)
private def box12806_1_gram7_right : Option (Grid 12) := box12806_1_gram7_rightRows.map Grid.ofRows
private theorem box12806_1_gram7_right_eq : splitChild? row12806Orientation.signs box12806_1_gram7_run0 0 0 3 11 (-62142239410325) true = box12806_1_gram7_right := by decide +kernel

private theorem box12806_1_gram8_run : box12806_1_gram7_left.bind (run row12806Orientation.signs 0 0x0) = box12806_1_gram7_left :=
  run_from_zero row12806Orientation.signs 0 box12806_1_gram7_left

private def box12806_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_1_gram7_left 0 0 3 4 (62142239410324) false).map Grid.toRows)
private def box12806_1_gram8_left : Option (Grid 12) := box12806_1_gram8_leftRows.map Grid.ofRows
private theorem box12806_1_gram8_left_eq : splitChild? row12806Orientation.signs box12806_1_gram7_left 0 0 3 4 (62142239410324) false = box12806_1_gram8_left := by decide +kernel

private def box12806_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_1_gram7_left 0 0 3 4 (62142239410324) true).map Grid.toRows)
private def box12806_1_gram8_right : Option (Grid 12) := box12806_1_gram8_rightRows.map Grid.ofRows
private theorem box12806_1_gram8_right_eq : splitChild? row12806Orientation.signs box12806_1_gram7_left 0 0 3 4 (62142239410324) true = box12806_1_gram8_right := by decide +kernel

private def box12806_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_1_gram8_left.bind (run row12806Orientation.signs 24 0x312032b421b4b183b243324081b742b5b7a1b2a142ba87b3b1838143b7a1b2a121a0a0b484b3b1838143b043a0414031))).map Grid.toRows)
private def box12806_1_gram9_run0 : Option (Grid 12) := box12806_1_gram9_run0Rows.map Grid.ofRows
private theorem box12806_1_gram9_run0_eq : (box12806_1_gram8_left.bind (run row12806Orientation.signs 24 0x312032b421b4b183b243324081b742b5b7a1b2a142ba87b3b1838143b7a1b2a121a0a0b484b3b1838143b043a0414031)) = box12806_1_gram9_run0 := by decide +kernel

private theorem box12806_1_gram9_run : box12806_1_gram8_left.bind (run row12806Orientation.signs 24 0x312032b421b4b183b243324081b742b5b7a1b2a142ba87b3b1838143b7a1b2a121a0a0b484b3b1838143b043a0414031) = box12806_1_gram9_run0 :=
  box12806_1_gram9_run0_eq

def box12806_1_gram9 : Tree 12 := .close 24 0x312032b421b4b183b243324081b742b5b7a1b2a142ba87b3b1838143b7a1b2a121a0a0b484b3b1838143b043a0414031
private theorem box12806_1_gram9_checked : box12806_1_gram9.checkToFrom row12806Orientation.signs (fun _ => false) box12806_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box12806_1_gram9_run (by decide +kernel)

private def box12806_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_1_gram8_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_1_gram10_run0 : Option (Grid 12) := box12806_1_gram10_run0Rows.map Grid.ofRows
private theorem box12806_1_gram10_run0_eq : (box12806_1_gram8_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_1_gram10_run0 := by decide +kernel

private theorem box12806_1_gram10_run : box12806_1_gram8_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_1_gram10_run0 :=
  box12806_1_gram10_run0_eq

def box12806_1_gram10 : Tree 12 := .close 2 0x43204031
private theorem box12806_1_gram10_checked : box12806_1_gram10.checkToFrom row12806Orientation.signs (fun _ => false) box12806_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box12806_1_gram10_run (by decide +kernel)

def box12806_1_gram8 : Tree 12 := .split 0 0x0 3 4 (62142239410324) box12806_1_gram9 box12806_1_gram10
private theorem box12806_1_gram8_checked : box12806_1_gram8.checkToFrom row12806Orientation.signs (fun _ => false) box12806_1_gram7_left = true :=
  Tree.checkToFrom_split_eq box12806_1_gram8_run box12806_1_gram8_left_eq box12806_1_gram8_right_eq box12806_1_gram9_checked box12806_1_gram10_checked

private def box12806_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_1_gram7_right.bind (run row12806Orientation.signs 14 0x432042b532b4b24342b5b24342bab24342bab2a3b24342baa3b4b243))).map Grid.toRows)
private def box12806_1_gram11_run0 : Option (Grid 12) := box12806_1_gram11_run0Rows.map Grid.ofRows
private theorem box12806_1_gram11_run0_eq : (box12806_1_gram7_right.bind (run row12806Orientation.signs 14 0x432042b532b4b24342b5b24342bab24342bab2a3b24342baa3b4b243)) = box12806_1_gram11_run0 := by decide +kernel

private theorem box12806_1_gram11_run : box12806_1_gram7_right.bind (run row12806Orientation.signs 14 0x432042b532b4b24342b5b24342bab24342bab2a3b24342baa3b4b243) = box12806_1_gram11_run0 :=
  box12806_1_gram11_run0_eq

def box12806_1_gram11 : Tree 12 := .close 14 0x432042b532b4b24342b5b24342bab24342bab2a3b24342baa3b4b243
private theorem box12806_1_gram11_checked : box12806_1_gram11.checkToFrom row12806Orientation.signs (fun _ => false) box12806_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box12806_1_gram11_run (by decide +kernel)

def box12806_1_gram7 : Tree 12 := .split 1 0xb083 3 11 (-62142239410325) box12806_1_gram8 box12806_1_gram11
private theorem box12806_1_gram7_checked : box12806_1_gram7.checkToFrom row12806Orientation.signs (fun _ => false) box12806_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box12806_1_gram7_run box12806_1_gram7_left_eq box12806_1_gram7_right_eq box12806_1_gram8_checked box12806_1_gram11_checked

def box12806_1_gram1 : Tree 12 := .split 1 0x4031 3 11 (-109603744591010) box12806_1_gram2 box12806_1_gram7
private theorem box12806_1_gram1_checked : box12806_1_gram1.checkToFrom row12806Orientation.signs (fun _ => false) box12806_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box12806_1_gram1_run box12806_1_gram1_left_eq box12806_1_gram1_right_eq box12806_1_gram2_checked box12806_1_gram7_checked

private def box12806_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_1_gram0_right.bind (run row12806Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12806_1_gram12_run0 : Option (Grid 12) := box12806_1_gram12_run0Rows.map Grid.ofRows
private theorem box12806_1_gram12_run0_eq : (box12806_1_gram0_right.bind (run row12806Orientation.signs 1 0x3041)) = box12806_1_gram12_run0 := by decide +kernel

private theorem box12806_1_gram12_run : box12806_1_gram0_right.bind (run row12806Orientation.signs 1 0x3041) = box12806_1_gram12_run0 :=
  box12806_1_gram12_run0_eq

def box12806_1_gram12 : Tree 12 := .close 1 0x3041
private theorem box12806_1_gram12_checked : box12806_1_gram12.checkToFrom row12806Orientation.signs (fun _ => false) box12806_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box12806_1_gram12_run (by decide +kernel)

def box12806_1_gram0 : Tree 12 := .split 7 0x321021303210213032102130b1a4 3 4 (109603744591009) box12806_1_gram1 box12806_1_gram12
private theorem box12806_1_gram0_checked : box12806_1_gram0.checkToFrom row12806Orientation.signs (fun _ => false) box12806_1_start = true :=
  Tree.checkToFrom_split_eq box12806_1_gram0_run box12806_1_gram0_left_eq box12806_1_gram0_right_eq box12806_1_gram1_checked box12806_1_gram12_checked

def box12806_1 : CoherenceTree 12 := .box box12806_1_gram0

theorem box12806_1_checked : box12806_1.withAngles row12806Pattern row12806Orientation.signs row12806Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12806Pattern) (s := row12806Orientation.signs) (cuts := row12806Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box12806_1_gram0)
    box12806_1_start_eq box12806_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

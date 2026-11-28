module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.Bounds

/-! # Gram checks for row 12112 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_7_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram308_left.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_7_gram309_run0 : Option (Grid 12) := box12112_7_gram309_run0Rows.map Grid.ofRows
private theorem box12112_7_gram309_run0_eq : (box12112_7_gram308_left.bind (run row12112Orientation.signs 1 0x8652)) = box12112_7_gram309_run0 := by decide +kernel

private theorem box12112_7_gram309_run : box12112_7_gram308_left.bind (run row12112Orientation.signs 1 0x8652) = box12112_7_gram309_run0 :=
  box12112_7_gram309_run0_eq

private def box12112_7_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram309_run0 0 0 2 3 (47444141232409) false).map Grid.toRows)
private def box12112_7_gram309_left : Option (Grid 12) := box12112_7_gram309_leftRows.map Grid.ofRows
private theorem box12112_7_gram309_left_eq : splitChild? row12112Orientation.signs box12112_7_gram309_run0 0 0 2 3 (47444141232409) false = box12112_7_gram309_left := by decide +kernel

private def box12112_7_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram309_run0 0 0 2 3 (47444141232409) true).map Grid.toRows)
private def box12112_7_gram309_right : Option (Grid 12) := box12112_7_gram309_rightRows.map Grid.ofRows
private theorem box12112_7_gram309_right_eq : splitChild? row12112Orientation.signs box12112_7_gram309_run0 0 0 2 3 (47444141232409) true = box12112_7_gram309_right := by decide +kernel

private def box12112_7_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram309_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_7_gram310_run0 : Option (Grid 12) := box12112_7_gram310_run0Rows.map Grid.ofRows
private theorem box12112_7_gram310_run0_eq : (box12112_7_gram309_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_7_gram310_run0 := by decide +kernel

private theorem box12112_7_gram310_run : box12112_7_gram309_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_7_gram310_run0 :=
  box12112_7_gram310_run0_eq

private def box12112_7_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram310_run0 0 0 3 6 (36385210052191) false).map Grid.toRows)
private def box12112_7_gram310_left : Option (Grid 12) := box12112_7_gram310_leftRows.map Grid.ofRows
private theorem box12112_7_gram310_left_eq : splitChild? row12112Orientation.signs box12112_7_gram310_run0 0 0 3 6 (36385210052191) false = box12112_7_gram310_left := by decide +kernel

private def box12112_7_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram310_run0 0 0 3 6 (36385210052191) true).map Grid.toRows)
private def box12112_7_gram310_right : Option (Grid 12) := box12112_7_gram310_rightRows.map Grid.ofRows
private theorem box12112_7_gram310_right_eq : splitChild? row12112Orientation.signs box12112_7_gram310_run0 0 0 3 6 (36385210052191) true = box12112_7_gram310_right := by decide +kernel

private def box12112_7_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram310_left.bind (run row12112Orientation.signs 5 0xb2635163516265326132))).map Grid.toRows)
private def box12112_7_gram311_run0 : Option (Grid 12) := box12112_7_gram311_run0Rows.map Grid.ofRows
private theorem box12112_7_gram311_run0_eq : (box12112_7_gram310_left.bind (run row12112Orientation.signs 5 0xb2635163516265326132)) = box12112_7_gram311_run0 := by decide +kernel

private theorem box12112_7_gram311_run : box12112_7_gram310_left.bind (run row12112Orientation.signs 5 0xb2635163516265326132) = box12112_7_gram311_run0 :=
  box12112_7_gram311_run0_eq

private def box12112_7_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram311_run0 0 0 2 8 (-181778218432960) false).map Grid.toRows)
private def box12112_7_gram311_left : Option (Grid 12) := box12112_7_gram311_leftRows.map Grid.ofRows
private theorem box12112_7_gram311_left_eq : splitChild? row12112Orientation.signs box12112_7_gram311_run0 0 0 2 8 (-181778218432960) false = box12112_7_gram311_left := by decide +kernel

private def box12112_7_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram311_run0 0 0 2 8 (-181778218432960) true).map Grid.toRows)
private def box12112_7_gram311_right : Option (Grid 12) := box12112_7_gram311_rightRows.map Grid.ofRows
private theorem box12112_7_gram311_right_eq : splitChild? row12112Orientation.signs box12112_7_gram311_run0 0 0 2 8 (-181778218432960) true = box12112_7_gram311_right := by decide +kernel

private def box12112_7_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram311_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_7_gram312_run0 : Option (Grid 12) := box12112_7_gram312_run0Rows.map Grid.ofRows
private theorem box12112_7_gram312_run0_eq : (box12112_7_gram311_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_7_gram312_run0 := by decide +kernel

private theorem box12112_7_gram312_run : box12112_7_gram311_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_7_gram312_run0 :=
  box12112_7_gram312_run0_eq

def box12112_7_gram312 : Tree 12 := .close 1 0x8120
private theorem box12112_7_gram312_checked : box12112_7_gram312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram311_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram312_run (by decide +kernel)

private def box12112_7_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram311_right.bind (run row12112Orientation.signs 4 0x7285756376838632))).map Grid.toRows)
private def box12112_7_gram313_run0 : Option (Grid 12) := box12112_7_gram313_run0Rows.map Grid.ofRows
private theorem box12112_7_gram313_run0_eq : (box12112_7_gram311_right.bind (run row12112Orientation.signs 4 0x7285756376838632)) = box12112_7_gram313_run0 := by decide +kernel

private theorem box12112_7_gram313_run : box12112_7_gram311_right.bind (run row12112Orientation.signs 4 0x7285756376838632) = box12112_7_gram313_run0 :=
  box12112_7_gram313_run0_eq

private def box12112_7_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram313_run0 0 0 2 3 (32405250666184) false).map Grid.toRows)
private def box12112_7_gram313_left : Option (Grid 12) := box12112_7_gram313_leftRows.map Grid.ofRows
private theorem box12112_7_gram313_left_eq : splitChild? row12112Orientation.signs box12112_7_gram313_run0 0 0 2 3 (32405250666184) false = box12112_7_gram313_left := by decide +kernel

private def box12112_7_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram313_run0 0 0 2 3 (32405250666184) true).map Grid.toRows)
private def box12112_7_gram313_right : Option (Grid 12) := box12112_7_gram313_rightRows.map Grid.ofRows
private theorem box12112_7_gram313_right_eq : splitChild? row12112Orientation.signs box12112_7_gram313_run0 0 0 2 3 (32405250666184) true = box12112_7_gram313_right := by decide +kernel

private def box12112_7_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram313_left.bind (run row12112Orientation.signs 20 0xb263b3727285b263b37275327285b263b37275327285b263753242107285b1657283753251322130))).map Grid.toRows)
private def box12112_7_gram314_run0 : Option (Grid 12) := box12112_7_gram314_run0Rows.map Grid.ofRows
private theorem box12112_7_gram314_run0_eq : (box12112_7_gram313_left.bind (run row12112Orientation.signs 20 0xb263b3727285b263b37275327285b263b37275327285b263753242107285b1657283753251322130)) = box12112_7_gram314_run0 := by decide +kernel

private theorem box12112_7_gram314_run : box12112_7_gram313_left.bind (run row12112Orientation.signs 20 0xb263b3727285b263b37275327285b263b37275327285b263753242107285b1657283753251322130) = box12112_7_gram314_run0 :=
  box12112_7_gram314_run0_eq

private def box12112_7_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram314_run0 0 0 3 6 (24322323144044) false).map Grid.toRows)
private def box12112_7_gram314_left : Option (Grid 12) := box12112_7_gram314_leftRows.map Grid.ofRows
private theorem box12112_7_gram314_left_eq : splitChild? row12112Orientation.signs box12112_7_gram314_run0 0 0 3 6 (24322323144044) false = box12112_7_gram314_left := by decide +kernel

private def box12112_7_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram314_run0 0 0 3 6 (24322323144044) true).map Grid.toRows)
private def box12112_7_gram314_right : Option (Grid 12) := box12112_7_gram314_rightRows.map Grid.ofRows
private theorem box12112_7_gram314_right_eq : splitChild? row12112Orientation.signs box12112_7_gram314_run0 0 0 3 6 (24322323144044) true = box12112_7_gram314_right := by decide +kernel

private def box12112_7_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram314_left.bind (run row12112Orientation.signs 11 0xa285425154baa8b5b873b563b2635163b37265326132))).map Grid.toRows)
private def box12112_7_gram315_run0 : Option (Grid 12) := box12112_7_gram315_run0Rows.map Grid.ofRows
private theorem box12112_7_gram315_run0_eq : (box12112_7_gram314_left.bind (run row12112Orientation.signs 11 0xa285425154baa8b5b873b563b2635163b37265326132)) = box12112_7_gram315_run0 := by decide +kernel

private theorem box12112_7_gram315_run : box12112_7_gram314_left.bind (run row12112Orientation.signs 11 0xa285425154baa8b5b873b563b2635163b37265326132) = box12112_7_gram315_run0 :=
  box12112_7_gram315_run0_eq

private def box12112_7_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram315_run0 0 0 2 8 (-170034514266317) false).map Grid.toRows)
private def box12112_7_gram315_left : Option (Grid 12) := box12112_7_gram315_leftRows.map Grid.ofRows
private theorem box12112_7_gram315_left_eq : splitChild? row12112Orientation.signs box12112_7_gram315_run0 0 0 2 8 (-170034514266317) false = box12112_7_gram315_left := by decide +kernel

private def box12112_7_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram315_run0 0 0 2 8 (-170034514266317) true).map Grid.toRows)
private def box12112_7_gram315_right : Option (Grid 12) := box12112_7_gram315_rightRows.map Grid.ofRows
private theorem box12112_7_gram315_right_eq : splitChild? row12112Orientation.signs box12112_7_gram315_run0 0 0 2 8 (-170034514266317) true = box12112_7_gram315_right := by decide +kernel

private def box12112_7_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram315_left.bind (run row12112Orientation.signs 16 0x51bab1a5b5635163b372a172b13271327285a7b2b3727532a7b5a28572835382))).map Grid.toRows)
private def box12112_7_gram316_run0 : Option (Grid 12) := box12112_7_gram316_run0Rows.map Grid.ofRows
private theorem box12112_7_gram316_run0_eq : (box12112_7_gram315_left.bind (run row12112Orientation.signs 16 0x51bab1a5b5635163b372a172b13271327285a7b2b3727532a7b5a28572835382)) = box12112_7_gram316_run0 := by decide +kernel

private theorem box12112_7_gram316_run : box12112_7_gram315_left.bind (run row12112Orientation.signs 16 0x51bab1a5b5635163b372a172b13271327285a7b2b3727532a7b5a28572835382) = box12112_7_gram316_run0 :=
  box12112_7_gram316_run0_eq

def box12112_7_gram316 : Tree 12 := .close 16 0x51bab1a5b5635163b372a172b13271327285a7b2b3727532a7b5a28572835382
private theorem box12112_7_gram316_checked : box12112_7_gram316.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram315_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram316_run (by decide +kernel)

private def box12112_7_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram315_right.bind (run row12112Orientation.signs 17 0xb1a4b432b132a132a3414310a3b2a1724031a3b7a7b5b563b26343b2b37275327285))).map Grid.toRows)
private def box12112_7_gram317_run0 : Option (Grid 12) := box12112_7_gram317_run0Rows.map Grid.ofRows
private theorem box12112_7_gram317_run0_eq : (box12112_7_gram315_right.bind (run row12112Orientation.signs 17 0xb1a4b432b132a132a3414310a3b2a1724031a3b7a7b5b563b26343b2b37275327285)) = box12112_7_gram317_run0 := by decide +kernel

private theorem box12112_7_gram317_run : box12112_7_gram315_right.bind (run row12112Orientation.signs 17 0xb1a4b432b132a132a3414310a3b2a1724031a3b7a7b5b563b26343b2b37275327285) = box12112_7_gram317_run0 :=
  box12112_7_gram317_run0_eq

def box12112_7_gram317 : Tree 12 := .close 17 0xb1a4b432b132a132a3414310a3b2a1724031a3b7a7b5b563b26343b2b37275327285
private theorem box12112_7_gram317_checked : box12112_7_gram317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram315_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram317_run (by decide +kernel)

def box12112_7_gram315 : Tree 12 := .split 11 0xa285425154baa8b5b873b563b2635163b37265326132 2 8 (-170034514266317) box12112_7_gram316 box12112_7_gram317
private theorem box12112_7_gram315_checked : box12112_7_gram315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram314_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram315_run box12112_7_gram315_left_eq box12112_7_gram315_right_eq box12112_7_gram316_checked box12112_7_gram317_checked

private def box12112_7_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram314_right.bind (run row12112Orientation.signs 32 0xb1a4a154b4324231431054ba42964365b453645343b2b13242514031431054bab4324031431043b2b3724251403154ba9265b563b26343b29582b372425154ba9265b563b263b372b2635163b37265326132))).map Grid.toRows)
private def box12112_7_gram318_run0 : Option (Grid 12) := box12112_7_gram318_run0Rows.map Grid.ofRows
private theorem box12112_7_gram318_run0_eq : (box12112_7_gram314_right.bind (run row12112Orientation.signs 32 0xb1a4a154b4324231431054ba42964365b453645343b2b13242514031431054bab4324031431043b2b3724251403154ba9265b563b26343b29582b372425154ba9265b563b263b372b2635163b37265326132)) = box12112_7_gram318_run0 := by decide +kernel

private def box12112_7_gram318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram318_run0.bind (run row12112Orientation.signs 9 0xb1a4a154b4324231431054ba42964365b453))).map Grid.toRows)
private def box12112_7_gram318_run32 : Option (Grid 12) := box12112_7_gram318_run32Rows.map Grid.ofRows
private theorem box12112_7_gram318_run32_eq : (box12112_7_gram318_run0.bind (run row12112Orientation.signs 9 0xb1a4a154b4324231431054ba42964365b453)) = box12112_7_gram318_run32 := by decide +kernel

private theorem box12112_7_gram318_run : box12112_7_gram314_right.bind (run row12112Orientation.signs 41 0xb1a4a154b4324231431054ba42964365b453645343b2b13242514031431054bab4324031431043b2b3724251403154ba9265b563b26343b29582b372425154ba9265b563b263b372b2635163b37265326132) = box12112_7_gram318_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb1a4a154b4324231431054ba42964365b453645343b2b13242514031431054bab4324031431043b2b3724251403154ba9265b563b26343b29582b372425154ba9265b563b263b372b2635163b37265326132 box12112_7_gram318_run0_eq (box12112_7_gram318_run32_eq)

def box12112_7_gram318 : Tree 12 := .close 41 0xb1a4a154b4324231431054ba42964365b453645343b2b13242514031431054bab4324031431043b2b3724251403154ba9265b563b26343b29582b372425154ba9265b563b263b372b2635163b37265326132
private theorem box12112_7_gram318_checked : box12112_7_gram318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram314_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram318_run (by decide +kernel)

def box12112_7_gram314 : Tree 12 := .split 20 0xb263b3727285b263b37275327285b263b37275327285b263753242107285b1657283753251322130 3 6 (24322323144044) box12112_7_gram315 box12112_7_gram318
private theorem box12112_7_gram314_checked : box12112_7_gram314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram313_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram314_run box12112_7_gram314_left_eq box12112_7_gram314_right_eq box12112_7_gram315_checked box12112_7_gram318_checked

private def box12112_7_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram313_right.bind (run row12112Orientation.signs 32 0x21b7b1a57285a194b563b263b372a152a2b1a941b32175bab1a5b563b263b372b172a172a251a7217285b263b372a17275327132a2517285b2637532b3877285a1947283918375639362b162b8327632653281326132513292712130))).map Grid.toRows)
private def box12112_7_gram319_run0 : Option (Grid 12) := box12112_7_gram319_run0Rows.map Grid.ofRows
private theorem box12112_7_gram319_run0_eq : (box12112_7_gram313_right.bind (run row12112Orientation.signs 32 0x21b7b1a57285a194b563b263b372a152a2b1a941b32175bab1a5b563b263b372b172a172a251a7217285b263b372a17275327132a2517285b2637532b3877285a1947283918375639362b162b8327632653281326132513292712130)) = box12112_7_gram319_run0 := by decide +kernel

private def box12112_7_gram319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram319_run0.bind (run row12112Orientation.signs 14 0x21b7b1a57285a194b563b263b372a152a2b1a941b32175bab1a5b563))).map Grid.toRows)
private def box12112_7_gram319_run32 : Option (Grid 12) := box12112_7_gram319_run32Rows.map Grid.ofRows
private theorem box12112_7_gram319_run32_eq : (box12112_7_gram319_run0.bind (run row12112Orientation.signs 14 0x21b7b1a57285a194b563b263b372a152a2b1a941b32175bab1a5b563)) = box12112_7_gram319_run32 := by decide +kernel

private theorem box12112_7_gram319_run : box12112_7_gram313_right.bind (run row12112Orientation.signs 46 0x21b7b1a57285a194b563b263b372a152a2b1a941b32175bab1a5b563b263b372b172a172a251a7217285b263b372a17275327132a2517285b2637532b3877285a1947283918375639362b162b8327632653281326132513292712130) = box12112_7_gram319_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x21b7b1a57285a194b563b263b372a152a2b1a941b32175bab1a5b563b263b372b172a172a251a7217285b263b372a17275327132a2517285b2637532b3877285a1947283918375639362b162b8327632653281326132513292712130 box12112_7_gram319_run0_eq (box12112_7_gram319_run32_eq)

def box12112_7_gram319 : Tree 12 := .close 46 0x21b7b1a57285a194b563b263b372a152a2b1a941b32175bab1a5b563b263b372b172a172a251a7217285b263b372a17275327132a2517285b2637532b3877285a1947283918375639362b162b8327632653281326132513292712130
private theorem box12112_7_gram319_checked : box12112_7_gram319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram313_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram319_run (by decide +kernel)

def box12112_7_gram313 : Tree 12 := .split 4 0x7285756376838632 2 3 (32405250666184) box12112_7_gram314 box12112_7_gram319
private theorem box12112_7_gram313_checked : box12112_7_gram313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram311_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram313_run box12112_7_gram313_left_eq box12112_7_gram313_right_eq box12112_7_gram314_checked box12112_7_gram319_checked

def box12112_7_gram311 : Tree 12 := .split 5 0xb2635163516265326132 2 8 (-181778218432960) box12112_7_gram312 box12112_7_gram313
private theorem box12112_7_gram311_checked : box12112_7_gram311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram310_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram311_run box12112_7_gram311_left_eq box12112_7_gram311_right_eq box12112_7_gram312_checked box12112_7_gram313_checked

private def box12112_7_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram310_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132))).map Grid.toRows)
private def box12112_7_gram320_run0 : Option (Grid 12) := box12112_7_gram320_run0Rows.map Grid.ofRows
private theorem box12112_7_gram320_run0_eq : (box12112_7_gram310_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132)) = box12112_7_gram320_run0 := by decide +kernel

private theorem box12112_7_gram320_run : box12112_7_gram310_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132) = box12112_7_gram320_run0 :=
  box12112_7_gram320_run0_eq

private def box12112_7_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram320_run0 0 0 2 8 (-181778218432960) false).map Grid.toRows)
private def box12112_7_gram320_left : Option (Grid 12) := box12112_7_gram320_leftRows.map Grid.ofRows
private theorem box12112_7_gram320_left_eq : splitChild? row12112Orientation.signs box12112_7_gram320_run0 0 0 2 8 (-181778218432960) false = box12112_7_gram320_left := by decide +kernel

private def box12112_7_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram320_run0 0 0 2 8 (-181778218432960) true).map Grid.toRows)
private def box12112_7_gram320_right : Option (Grid 12) := box12112_7_gram320_rightRows.map Grid.ofRows
private theorem box12112_7_gram320_right_eq : splitChild? row12112Orientation.signs box12112_7_gram320_run0 0 0 2 8 (-181778218432960) true = box12112_7_gram320_right := by decide +kernel

private def box12112_7_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram320_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_7_gram321_run0 : Option (Grid 12) := box12112_7_gram321_run0Rows.map Grid.ofRows
private theorem box12112_7_gram321_run0_eq : (box12112_7_gram320_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_7_gram321_run0 := by decide +kernel

private theorem box12112_7_gram321_run : box12112_7_gram320_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_7_gram321_run0 :=
  box12112_7_gram321_run0_eq

def box12112_7_gram321 : Tree 12 := .close 1 0x8120
private theorem box12112_7_gram321_checked : box12112_7_gram321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram320_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram321_run (by decide +kernel)

private def box12112_7_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram320_right.bind (run row12112Orientation.signs 25 0xb263b3729172b263b3727285b263b372b263b37275327285b173b263b37275327285b263b37275327285b2637532a2857285))).map Grid.toRows)
private def box12112_7_gram322_run0 : Option (Grid 12) := box12112_7_gram322_run0Rows.map Grid.ofRows
private theorem box12112_7_gram322_run0_eq : (box12112_7_gram320_right.bind (run row12112Orientation.signs 25 0xb263b3729172b263b3727285b263b372b263b37275327285b173b263b37275327285b263b37275327285b2637532a2857285)) = box12112_7_gram322_run0 := by decide +kernel

private theorem box12112_7_gram322_run : box12112_7_gram320_right.bind (run row12112Orientation.signs 25 0xb263b3729172b263b3727285b263b372b263b37275327285b173b263b37275327285b263b37275327285b2637532a2857285) = box12112_7_gram322_run0 :=
  box12112_7_gram322_run0_eq

private def box12112_7_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram322_run0 0 0 2 3 (32405250666184) false).map Grid.toRows)
private def box12112_7_gram322_left : Option (Grid 12) := box12112_7_gram322_leftRows.map Grid.ofRows
private theorem box12112_7_gram322_left_eq : splitChild? row12112Orientation.signs box12112_7_gram322_run0 0 0 2 3 (32405250666184) false = box12112_7_gram322_left := by decide +kernel

private def box12112_7_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram322_run0 0 0 2 3 (32405250666184) true).map Grid.toRows)
private def box12112_7_gram322_right : Option (Grid 12) := box12112_7_gram322_rightRows.map Grid.ofRows
private theorem box12112_7_gram322_right_eq : splitChild? row12112Orientation.signs box12112_7_gram322_run0 0 0 2 3 (32405250666184) true = box12112_7_gram322_right := by decide +kernel

private def box12112_7_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram322_left.bind (run row12112Orientation.signs 25 0xb26376b2b372b263b372a8b57285b873b563b263b372b36275327285b263b3727532421072857283b263b372753251322130))).map Grid.toRows)
private def box12112_7_gram323_run0 : Option (Grid 12) := box12112_7_gram323_run0Rows.map Grid.ofRows
private theorem box12112_7_gram323_run0_eq : (box12112_7_gram322_left.bind (run row12112Orientation.signs 25 0xb26376b2b372b263b372a8b57285b873b563b263b372b36275327285b263b3727532421072857283b263b372753251322130)) = box12112_7_gram323_run0 := by decide +kernel

private theorem box12112_7_gram323_run : box12112_7_gram322_left.bind (run row12112Orientation.signs 25 0xb26376b2b372b263b372a8b57285b873b563b263b372b36275327285b263b3727532421072857283b263b372753251322130) = box12112_7_gram323_run0 :=
  box12112_7_gram323_run0_eq

private def box12112_7_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram323_run0 0 0 3 6 (48448096960337) false).map Grid.toRows)
private def box12112_7_gram323_left : Option (Grid 12) := box12112_7_gram323_leftRows.map Grid.ofRows
private theorem box12112_7_gram323_left_eq : splitChild? row12112Orientation.signs box12112_7_gram323_run0 0 0 3 6 (48448096960337) false = box12112_7_gram323_left := by decide +kernel

private def box12112_7_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram323_run0 0 0 3 6 (48448096960337) true).map Grid.toRows)
private def box12112_7_gram323_right : Option (Grid 12) := box12112_7_gram323_rightRows.map Grid.ofRows
private theorem box12112_7_gram323_right_eq : splitChild? row12112Orientation.signs box12112_7_gram323_run0 0 0 3 6 (48448096960337) true = box12112_7_gram323_right := by decide +kernel

private def box12112_7_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram323_left.bind (run row12112Orientation.signs 32 0x50415031403154ba51ba4365b1a4b453b372a172431054baa7b2b432b132713240314310a7b5a2857285b5637563b263a25376b2a3b243b2b3724031a8b5a3b5b873b563b26343b2b372b362425154baa3b67285b5637563b263a6b276b2b372a285b263516365326132))).map Grid.toRows)
private def box12112_7_gram324_run0 : Option (Grid 12) := box12112_7_gram324_run0Rows.map Grid.ofRows
private theorem box12112_7_gram324_run0_eq : (box12112_7_gram323_left.bind (run row12112Orientation.signs 32 0x50415031403154ba51ba4365b1a4b453b372a172431054baa7b2b432b132713240314310a7b5a2857285b5637563b263a25376b2a3b243b2b3724031a8b5a3b5b873b563b26343b2b372b362425154baa3b67285b5637563b263a6b276b2b372a285b263516365326132)) = box12112_7_gram324_run0 := by decide +kernel

private def box12112_7_gram324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram324_run0.bind (run row12112Orientation.signs 21 0x50415031403154ba51ba4365b1a4b453b372a172431054baa7b2b432b132713240314310a7b5a2857285))).map Grid.toRows)
private def box12112_7_gram324_run32 : Option (Grid 12) := box12112_7_gram324_run32Rows.map Grid.ofRows
private theorem box12112_7_gram324_run32_eq : (box12112_7_gram324_run0.bind (run row12112Orientation.signs 21 0x50415031403154ba51ba4365b1a4b453b372a172431054baa7b2b432b132713240314310a7b5a2857285)) = box12112_7_gram324_run32 := by decide +kernel

private theorem box12112_7_gram324_run : box12112_7_gram323_left.bind (run row12112Orientation.signs 53 0x50415031403154ba51ba4365b1a4b453b372a172431054baa7b2b432b132713240314310a7b5a2857285b5637563b263a25376b2a3b243b2b3724031a8b5a3b5b873b563b26343b2b372b362425154baa3b67285b5637563b263a6b276b2b372a285b263516365326132) = box12112_7_gram324_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0x50415031403154ba51ba4365b1a4b453b372a172431054baa7b2b432b132713240314310a7b5a2857285b5637563b263a25376b2a3b243b2b3724031a8b5a3b5b873b563b26343b2b372b362425154baa3b67285b5637563b263a6b276b2b372a285b263516365326132 box12112_7_gram324_run0_eq (box12112_7_gram324_run32_eq)

def box12112_7_gram324 : Tree 12 := .close 53 0x50415031403154ba51ba4365b1a4b453b372a172431054baa7b2b432b132713240314310a7b5a2857285b5637563b263a25376b2a3b243b2b3724031a8b5a3b5b873b563b26343b2b372b362425154baa3b67285b5637563b263a6b276b2b372a285b263516365326132
private theorem box12112_7_gram324_checked : box12112_7_gram324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram323_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram324_run (by decide +kernel)

private def box12112_7_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram323_right.bind (run row12112Orientation.signs 32 0x21ba21a5a285a865b1a48673b263865376b2a1b2b372b3626532b432b132a132425154baa6b8a3b8a2b8538642a5b1a5a2857285a86572b3b8738673b5637563b26351638653a6b276b2b372b362a1526532a2b8a3b65386a8b5a285728586b372b3b873b5637563b2638653b36265326132))).map Grid.toRows)
private def box12112_7_gram325_run0 : Option (Grid 12) := box12112_7_gram325_run0Rows.map Grid.ofRows
private theorem box12112_7_gram325_run0_eq : (box12112_7_gram323_right.bind (run row12112Orientation.signs 32 0x21ba21a5a285a865b1a48673b263865376b2a1b2b372b3626532b432b132a132425154baa6b8a3b8a2b8538642a5b1a5a2857285a86572b3b8738673b5637563b26351638653a6b276b2b372b362a1526532a2b8a3b65386a8b5a285728586b372b3b873b5637563b2638653b36265326132)) = box12112_7_gram325_run0 := by decide +kernel

private def box12112_7_gram325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram325_run0.bind (run row12112Orientation.signs 25 0x21ba21a5a285a865b1a48673b263865376b2a1b2b372b3626532b432b132a132425154baa6b8a3b8a2b8538642a5b1a5a285))).map Grid.toRows)
private def box12112_7_gram325_run32 : Option (Grid 12) := box12112_7_gram325_run32Rows.map Grid.ofRows
private theorem box12112_7_gram325_run32_eq : (box12112_7_gram325_run0.bind (run row12112Orientation.signs 25 0x21ba21a5a285a865b1a48673b263865376b2a1b2b372b3626532b432b132a132425154baa6b8a3b8a2b8538642a5b1a5a285)) = box12112_7_gram325_run32 := by decide +kernel

private theorem box12112_7_gram325_run : box12112_7_gram323_right.bind (run row12112Orientation.signs 57 0x21ba21a5a285a865b1a48673b263865376b2a1b2b372b3626532b432b132a132425154baa6b8a3b8a2b8538642a5b1a5a2857285a86572b3b8738673b5637563b26351638653a6b276b2b372b362a1526532a2b8a3b65386a8b5a285728586b372b3b873b5637563b2638653b36265326132) = box12112_7_gram325_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0x21ba21a5a285a865b1a48673b263865376b2a1b2b372b3626532b432b132a132425154baa6b8a3b8a2b8538642a5b1a5a2857285a86572b3b8738673b5637563b26351638653a6b276b2b372b362a1526532a2b8a3b65386a8b5a285728586b372b3b873b5637563b2638653b36265326132 box12112_7_gram325_run0_eq (box12112_7_gram325_run32_eq)

def box12112_7_gram325 : Tree 12 := .close 57 0x21ba21a5a285a865b1a48673b263865376b2a1b2b372b3626532b432b132a132425154baa6b8a3b8a2b8538642a5b1a5a2857285a86572b3b8738673b5637563b26351638653a6b276b2b372b362a1526532a2b8a3b65386a8b5a285728586b372b3b873b5637563b2638653b36265326132
private theorem box12112_7_gram325_checked : box12112_7_gram325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram323_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram325_run (by decide +kernel)

def box12112_7_gram323 : Tree 12 := .split 25 0xb26376b2b372b263b372a8b57285b873b563b263b372b36275327285b263b3727532421072857283b263b372753251322130 3 6 (48448096960337) box12112_7_gram324 box12112_7_gram325
private theorem box12112_7_gram323_checked : box12112_7_gram323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram322_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram323_run box12112_7_gram323_left_eq box12112_7_gram323_right_eq box12112_7_gram324_checked box12112_7_gram325_checked

private def box12112_7_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram322_right.bind (run row12112Orientation.signs 32 0xb1a5a194b563b3729172a152b1327132a2b1b321b1a57285a194b563b263b372b17291727132b32175bab1a57285a1949183b563b263b372936275329271a7217285a194728391837183b263b37293628152753265328132513292712130))).map Grid.toRows)
private def box12112_7_gram326_run0 : Option (Grid 12) := box12112_7_gram326_run0Rows.map Grid.ofRows
private theorem box12112_7_gram326_run0_eq : (box12112_7_gram322_right.bind (run row12112Orientation.signs 32 0xb1a5a194b563b3729172a152b1327132a2b1b321b1a57285a194b563b263b372b17291727132b32175bab1a57285a1949183b563b263b372936275329271a7217285a194728391837183b263b37293628152753265328132513292712130)) = box12112_7_gram326_run0 := by decide +kernel

private def box12112_7_gram326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram326_run0.bind (run row12112Orientation.signs 15 0xb1a5a194b563b3729172a152b1327132a2b1b321b1a57285a194b563b263))).map Grid.toRows)
private def box12112_7_gram326_run32 : Option (Grid 12) := box12112_7_gram326_run32Rows.map Grid.ofRows
private theorem box12112_7_gram326_run32_eq : (box12112_7_gram326_run0.bind (run row12112Orientation.signs 15 0xb1a5a194b563b3729172a152b1327132a2b1b321b1a57285a194b563b263)) = box12112_7_gram326_run32 := by decide +kernel

private theorem box12112_7_gram326_run : box12112_7_gram322_right.bind (run row12112Orientation.signs 47 0xb1a5a194b563b3729172a152b1327132a2b1b321b1a57285a194b563b263b372b17291727132b32175bab1a57285a1949183b563b263b372936275329271a7217285a194728391837183b263b37293628152753265328132513292712130) = box12112_7_gram326_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb1a5a194b563b3729172a152b1327132a2b1b321b1a57285a194b563b263b372b17291727132b32175bab1a57285a1949183b563b263b372936275329271a7217285a194728391837183b263b37293628152753265328132513292712130 box12112_7_gram326_run0_eq (box12112_7_gram326_run32_eq)

def box12112_7_gram326 : Tree 12 := .close 47 0xb1a5a194b563b3729172a152b1327132a2b1b321b1a57285a194b563b263b372b17291727132b32175bab1a57285a1949183b563b263b372936275329271a7217285a194728391837183b263b37293628152753265328132513292712130
private theorem box12112_7_gram326_checked : box12112_7_gram326.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram322_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram326_run (by decide +kernel)

def box12112_7_gram322 : Tree 12 := .split 25 0xb263b3729172b263b3727285b263b372b263b37275327285b173b263b37275327285b263b37275327285b2637532a2857285 2 3 (32405250666184) box12112_7_gram323 box12112_7_gram326
private theorem box12112_7_gram322_checked : box12112_7_gram322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram320_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram322_run box12112_7_gram322_left_eq box12112_7_gram322_right_eq box12112_7_gram323_checked box12112_7_gram326_checked

def box12112_7_gram320 : Tree 12 := .split 6 0x756376835163516265326132 2 8 (-181778218432960) box12112_7_gram321 box12112_7_gram322
private theorem box12112_7_gram320_checked : box12112_7_gram320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram310_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram320_run box12112_7_gram320_left_eq box12112_7_gram320_right_eq box12112_7_gram321_checked box12112_7_gram322_checked

def box12112_7_gram310 : Tree 12 := .split 2 0x72832130 3 6 (36385210052191) box12112_7_gram311 box12112_7_gram320
private theorem box12112_7_gram310_checked : box12112_7_gram310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram309_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram310_run box12112_7_gram310_left_eq box12112_7_gram310_right_eq box12112_7_gram311_checked box12112_7_gram320_checked

private def box12112_7_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram309_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_7_gram327_run0 : Option (Grid 12) := box12112_7_gram327_run0Rows.map Grid.ofRows
private theorem box12112_7_gram327_run0_eq : (box12112_7_gram309_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_7_gram327_run0 := by decide +kernel

private theorem box12112_7_gram327_run : box12112_7_gram309_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_7_gram327_run0 :=
  box12112_7_gram327_run0_eq

def box12112_7_gram327 : Tree 12 := .close 1 0x8032
private theorem box12112_7_gram327_checked : box12112_7_gram327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram309_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram327_run (by decide +kernel)

def box12112_7_gram309 : Tree 12 := .split 1 0x8652 2 3 (47444141232409) box12112_7_gram310 box12112_7_gram327
theorem box12112_7_gram309_checked : box12112_7_gram309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram308_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram309_run box12112_7_gram309_left_eq box12112_7_gram309_right_eq box12112_7_gram310_checked box12112_7_gram327_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.Bounds

/-! # Gram checks for row 12112 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_8_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram325_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12112_8_gram387_run0 : Option (Grid 12) := box12112_8_gram387_run0Rows.map Grid.ofRows
private theorem box12112_8_gram387_run0_eq : (box12112_8_gram325_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_8_gram387_run0 := by decide +kernel

private theorem box12112_8_gram387_run : box12112_8_gram325_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_8_gram387_run0 :=
  box12112_8_gram387_run0_eq

private def box12112_8_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram387_run0 0 0 2 8 (-158563993521761) false).map Grid.toRows)
private def box12112_8_gram387_left : Option (Grid 12) := box12112_8_gram387_leftRows.map Grid.ofRows
private theorem box12112_8_gram387_left_eq : splitChild? row12112Orientation.signs box12112_8_gram387_run0 0 0 2 8 (-158563993521761) false = box12112_8_gram387_left := by decide +kernel

private def box12112_8_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram387_run0 0 0 2 8 (-158563993521761) true).map Grid.toRows)
private def box12112_8_gram387_right : Option (Grid 12) := box12112_8_gram387_rightRows.map Grid.ofRows
private theorem box12112_8_gram387_right_eq : splitChild? row12112Orientation.signs box12112_8_gram387_run0 0 0 2 8 (-158563993521761) true = box12112_8_gram387_right := by decide +kernel

private theorem box12112_8_gram388_run : box12112_8_gram387_left.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram387_left :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram387_left

private def box12112_8_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram387_left 0 0 2 3 (47729622753570) false).map Grid.toRows)
private def box12112_8_gram388_left : Option (Grid 12) := box12112_8_gram388_leftRows.map Grid.ofRows
private theorem box12112_8_gram388_left_eq : splitChild? row12112Orientation.signs box12112_8_gram387_left 0 0 2 3 (47729622753570) false = box12112_8_gram388_left := by decide +kernel

private def box12112_8_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram387_left 0 0 2 3 (47729622753570) true).map Grid.toRows)
private def box12112_8_gram388_right : Option (Grid 12) := box12112_8_gram388_rightRows.map Grid.ofRows
private theorem box12112_8_gram388_right_eq : splitChild? row12112Orientation.signs box12112_8_gram387_left 0 0 2 3 (47729622753570) true = box12112_8_gram388_right := by decide +kernel

private def box12112_8_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram388_left.bind (run row12112Orientation.signs 6 0xb387b873b3627283b2632130))).map Grid.toRows)
private def box12112_8_gram389_run0 : Option (Grid 12) := box12112_8_gram389_run0Rows.map Grid.ofRows
private theorem box12112_8_gram389_run0_eq : (box12112_8_gram388_left.bind (run row12112Orientation.signs 6 0xb387b873b3627283b2632130)) = box12112_8_gram389_run0 := by decide +kernel

private theorem box12112_8_gram389_run : box12112_8_gram388_left.bind (run row12112Orientation.signs 6 0xb387b873b3627283b2632130) = box12112_8_gram389_run0 :=
  box12112_8_gram389_run0_eq

private def box12112_8_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram389_run0 0 0 3 6 (84958179441322) false).map Grid.toRows)
private def box12112_8_gram389_left : Option (Grid 12) := box12112_8_gram389_leftRows.map Grid.ofRows
private theorem box12112_8_gram389_left_eq : splitChild? row12112Orientation.signs box12112_8_gram389_run0 0 0 3 6 (84958179441322) false = box12112_8_gram389_left := by decide +kernel

private def box12112_8_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram389_run0 0 0 3 6 (84958179441322) true).map Grid.toRows)
private def box12112_8_gram389_right : Option (Grid 12) := box12112_8_gram389_rightRows.map Grid.ofRows
private theorem box12112_8_gram389_right_eq : splitChild? row12112Orientation.signs box12112_8_gram389_run0 0 0 3 6 (84958179441322) true = box12112_8_gram389_right := by decide +kernel

private def box12112_8_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram389_left.bind (run row12112Orientation.signs 9 0xb263b387b8737563b3627683b173b2636532))).map Grid.toRows)
private def box12112_8_gram390_run0 : Option (Grid 12) := box12112_8_gram390_run0Rows.map Grid.ofRows
private theorem box12112_8_gram390_run0_eq : (box12112_8_gram389_left.bind (run row12112Orientation.signs 9 0xb263b387b8737563b3627683b173b2636532)) = box12112_8_gram390_run0 := by decide +kernel

private theorem box12112_8_gram390_run : box12112_8_gram389_left.bind (run row12112Orientation.signs 9 0xb263b387b8737563b3627683b173b2636532) = box12112_8_gram390_run0 :=
  box12112_8_gram390_run0_eq

private def box12112_8_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram390_run0 0 0 2 8 (-182007169120736) false).map Grid.toRows)
private def box12112_8_gram390_left : Option (Grid 12) := box12112_8_gram390_leftRows.map Grid.ofRows
private theorem box12112_8_gram390_left_eq : splitChild? row12112Orientation.signs box12112_8_gram390_run0 0 0 2 8 (-182007169120736) false = box12112_8_gram390_left := by decide +kernel

private def box12112_8_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram390_run0 0 0 2 8 (-182007169120736) true).map Grid.toRows)
private def box12112_8_gram390_right : Option (Grid 12) := box12112_8_gram390_rightRows.map Grid.ofRows
private theorem box12112_8_gram390_right_eq : splitChild? row12112Orientation.signs box12112_8_gram390_run0 0 0 2 8 (-182007169120736) true = box12112_8_gram390_right := by decide +kernel

private def box12112_8_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram390_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_8_gram391_run0 : Option (Grid 12) := box12112_8_gram391_run0Rows.map Grid.ofRows
private theorem box12112_8_gram391_run0_eq : (box12112_8_gram390_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_8_gram391_run0 := by decide +kernel

private theorem box12112_8_gram391_run : box12112_8_gram390_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_8_gram391_run0 :=
  box12112_8_gram391_run0_eq

def box12112_8_gram391 : Tree 12 := .close 1 0x8120
private theorem box12112_8_gram391_checked : box12112_8_gram391.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram390_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram391_run (by decide +kernel)

private def box12112_8_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram390_right.bind (run row12112Orientation.signs 32 0x72857563b26376b251b2b372b362b1327285b5637563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b362b263b3727285b263b362))).map Grid.toRows)
private def box12112_8_gram392_run0 : Option (Grid 12) := box12112_8_gram392_run0Rows.map Grid.ofRows
private theorem box12112_8_gram392_run0_eq : (box12112_8_gram390_right.bind (run row12112Orientation.signs 32 0x72857563b26376b251b2b372b362b1327285b5637563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b362b263b3727285b263b362)) = box12112_8_gram392_run0 := by decide +kernel

private def box12112_8_gram392_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram392_run0.bind (run row12112Orientation.signs 32 0x72857563b26376b251b2b372b362b1327285b5637563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563))).map Grid.toRows)
private def box12112_8_gram392_run32 : Option (Grid 12) := box12112_8_gram392_run32Rows.map Grid.ofRows
private theorem box12112_8_gram392_run32_eq : (box12112_8_gram392_run0.bind (run row12112Orientation.signs 32 0x72857563b26376b251b2b372b362b1327285b5637563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563)) = box12112_8_gram392_run32 := by decide +kernel

private def box12112_8_gram392_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram392_run32.bind (run row12112Orientation.signs 3 0x72857563b263))).map Grid.toRows)
private def box12112_8_gram392_run64 : Option (Grid 12) := box12112_8_gram392_run64Rows.map Grid.ofRows
private theorem box12112_8_gram392_run64_eq : (box12112_8_gram392_run32.bind (run row12112Orientation.signs 3 0x72857563b263)) = box12112_8_gram392_run64 := by decide +kernel

private theorem box12112_8_gram392_run : box12112_8_gram390_right.bind (run row12112Orientation.signs 67 0x72857563b26376b251b2b372b362b1327285b5637563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b362b263b3727285b263b362) = box12112_8_gram392_run64 :=
  run_from_eq row12112Orientation.signs 32 35 0x72857563b26376b251b2b372b362b1327285b5637563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b362b263b3727285b263b362 box12112_8_gram392_run0_eq (run_from_eq row12112Orientation.signs 32 3 0x72857563b26376b251b2b372b362b1327285b5637563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563 box12112_8_gram392_run32_eq (box12112_8_gram392_run64_eq))

private def box12112_8_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram392_run64 0 0 2 3 (32817281340740) false).map Grid.toRows)
private def box12112_8_gram392_left : Option (Grid 12) := box12112_8_gram392_leftRows.map Grid.ofRows
private theorem box12112_8_gram392_left_eq : splitChild? row12112Orientation.signs box12112_8_gram392_run64 0 0 2 3 (32817281340740) false = box12112_8_gram392_left := by decide +kernel

private def box12112_8_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram392_run64 0 0 2 3 (32817281340740) true).map Grid.toRows)
private def box12112_8_gram392_right : Option (Grid 12) := box12112_8_gram392_rightRows.map Grid.ofRows
private theorem box12112_8_gram392_right_eq : splitChild? row12112Orientation.signs box12112_8_gram392_run64 0 0 2 3 (32817281340740) true = box12112_8_gram392_right := by decide +kernel

private def box12112_8_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram392_left.bind (run row12112Orientation.signs 32 0x21a3a253a352a132a321a3b8a2b8a8b5b583b873a253b372b362a152b5325132a3b853b8a2b8a3b7a8b5a2857285b583b873b5637563b263516376b2b372b362653261322130))).map Grid.toRows)
private def box12112_8_gram393_run0 : Option (Grid 12) := box12112_8_gram393_run0Rows.map Grid.ofRows
private theorem box12112_8_gram393_run0_eq : (box12112_8_gram392_left.bind (run row12112Orientation.signs 32 0x21a3a253a352a132a321a3b8a2b8a8b5b583b873a253b372b362a152b5325132a3b853b8a2b8a3b7a8b5a2857285b583b873b5637563b263516376b2b372b362653261322130)) = box12112_8_gram393_run0 := by decide +kernel

private def box12112_8_gram393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram393_run0.bind (run row12112Orientation.signs 3 0x21a3a253a352))).map Grid.toRows)
private def box12112_8_gram393_run32 : Option (Grid 12) := box12112_8_gram393_run32Rows.map Grid.ofRows
private theorem box12112_8_gram393_run32_eq : (box12112_8_gram393_run0.bind (run row12112Orientation.signs 3 0x21a3a253a352)) = box12112_8_gram393_run32 := by decide +kernel

private theorem box12112_8_gram393_run : box12112_8_gram392_left.bind (run row12112Orientation.signs 35 0x21a3a253a352a132a321a3b8a2b8a8b5b583b873a253b372b362a152b5325132a3b853b8a2b8a3b7a8b5a2857285b583b873b5637563b263516376b2b372b362653261322130) = box12112_8_gram393_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x21a3a253a352a132a321a3b8a2b8a8b5b583b873a253b372b362a152b5325132a3b853b8a2b8a3b7a8b5a2857285b583b873b5637563b263516376b2b372b362653261322130 box12112_8_gram393_run0_eq (box12112_8_gram393_run32_eq)

def box12112_8_gram393 : Tree 12 := .close 35 0x21a3a253a352a132a321a3b8a2b8a8b5b583b873a253b372b362a152b5325132a3b853b8a2b8a3b7a8b5a2857285b583b873b5637563b263516376b2b372b362653261322130
private theorem box12112_8_gram393_checked : box12112_8_gram393.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram392_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram393_run (by decide +kernel)

private def box12112_8_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram392_right.bind (run row12112Orientation.signs 30 0x51bab1a5a194b563b3729172a152b1327132a2b1b1a5a2857285a194b5637563b26376b2b3729172728572837183756381526532b132813251322130))).map Grid.toRows)
private def box12112_8_gram394_run0 : Option (Grid 12) := box12112_8_gram394_run0Rows.map Grid.ofRows
private theorem box12112_8_gram394_run0_eq : (box12112_8_gram392_right.bind (run row12112Orientation.signs 30 0x51bab1a5a194b563b3729172a152b1327132a2b1b1a5a2857285a194b5637563b26376b2b3729172728572837183756381526532b132813251322130)) = box12112_8_gram394_run0 := by decide +kernel

private theorem box12112_8_gram394_run : box12112_8_gram392_right.bind (run row12112Orientation.signs 30 0x51bab1a5a194b563b3729172a152b1327132a2b1b1a5a2857285a194b5637563b26376b2b3729172728572837183756381526532b132813251322130) = box12112_8_gram394_run0 :=
  box12112_8_gram394_run0_eq

def box12112_8_gram394 : Tree 12 := .close 30 0x51bab1a5a194b563b3729172a152b1327132a2b1b1a5a2857285a194b5637563b26376b2b3729172728572837183756381526532b132813251322130
private theorem box12112_8_gram394_checked : box12112_8_gram394.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram392_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram394_run (by decide +kernel)

def box12112_8_gram392 : Tree 12 := .split 67 0x72857563b26376b251b2b372b362b1327285b5637563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b372b36272857563b26376b2b372b362b263b3727285b263b362 2 3 (32817281340740) box12112_8_gram393 box12112_8_gram394
private theorem box12112_8_gram392_checked : box12112_8_gram392.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram390_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram392_run box12112_8_gram392_left_eq box12112_8_gram392_right_eq box12112_8_gram393_checked box12112_8_gram394_checked

def box12112_8_gram390 : Tree 12 := .split 9 0xb263b387b8737563b3627683b173b2636532 2 8 (-182007169120736) box12112_8_gram391 box12112_8_gram392
private theorem box12112_8_gram390_checked : box12112_8_gram390.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram389_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram390_run box12112_8_gram390_left_eq box12112_8_gram390_right_eq box12112_8_gram391_checked box12112_8_gram392_checked

private def box12112_8_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram389_right.bind (run row12112Orientation.signs 31 0x51b2b13253b8a3b7b387a28576b3b873b563b263b362b387a8b5b873b563b263b3626532b387b873b263b362b387b873b263b362b387b873b173b263b362))).map Grid.toRows)
private def box12112_8_gram395_run0 : Option (Grid 12) := box12112_8_gram395_run0Rows.map Grid.ofRows
private theorem box12112_8_gram395_run0_eq : (box12112_8_gram389_right.bind (run row12112Orientation.signs 31 0x51b2b13253b8a3b7b387a28576b3b873b563b263b362b387a8b5b873b563b263b3626532b387b873b263b362b387b873b263b362b387b873b173b263b362)) = box12112_8_gram395_run0 := by decide +kernel

private theorem box12112_8_gram395_run : box12112_8_gram389_right.bind (run row12112Orientation.signs 31 0x51b2b13253b8a3b7b387a28576b3b873b563b263b362b387a8b5b873b563b263b3626532b387b873b263b362b387b873b263b362b387b873b173b263b362) = box12112_8_gram395_run0 :=
  box12112_8_gram395_run0_eq

private def box12112_8_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram395_run0 0 0 2 8 (-182007169120736) false).map Grid.toRows)
private def box12112_8_gram395_left : Option (Grid 12) := box12112_8_gram395_leftRows.map Grid.ofRows
private theorem box12112_8_gram395_left_eq : splitChild? row12112Orientation.signs box12112_8_gram395_run0 0 0 2 8 (-182007169120736) false = box12112_8_gram395_left := by decide +kernel

private def box12112_8_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram395_run0 0 0 2 8 (-182007169120736) true).map Grid.toRows)
private def box12112_8_gram395_right : Option (Grid 12) := box12112_8_gram395_rightRows.map Grid.ofRows
private theorem box12112_8_gram395_right_eq : splitChild? row12112Orientation.signs box12112_8_gram395_run0 0 0 2 8 (-182007169120736) true = box12112_8_gram395_right := by decide +kernel

private def box12112_8_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram395_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_8_gram396_run0 : Option (Grid 12) := box12112_8_gram396_run0Rows.map Grid.ofRows
private theorem box12112_8_gram396_run0_eq : (box12112_8_gram395_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_8_gram396_run0 := by decide +kernel

private theorem box12112_8_gram396_run : box12112_8_gram395_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_8_gram396_run0 :=
  box12112_8_gram396_run0_eq

def box12112_8_gram396 : Tree 12 := .close 1 0x8120
private theorem box12112_8_gram396_checked : box12112_8_gram396.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram395_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram396_run (by decide +kernel)

private def box12112_8_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram395_right.bind (run row12112Orientation.signs 32 0xa165a194a6b3a653b3729172b3626532713261325132a3212130a3b853b8a2b832b6a8b5728575b372b3b583b873b563b263a253b372b3626532a3b853b87285b873b5637563b2636532))).map Grid.toRows)
private def box12112_8_gram397_run0 : Option (Grid 12) := box12112_8_gram397_run0Rows.map Grid.ofRows
private theorem box12112_8_gram397_run0_eq : (box12112_8_gram395_right.bind (run row12112Orientation.signs 32 0xa165a194a6b3a653b3729172b3626532713261325132a3212130a3b853b8a2b832b6a8b5728575b372b3b583b873b563b263a253b372b3626532a3b853b87285b873b5637563b2636532)) = box12112_8_gram397_run0 := by decide +kernel

private def box12112_8_gram397_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram397_run0.bind (run row12112Orientation.signs 5 0xa165a194a6b3a653b372))).map Grid.toRows)
private def box12112_8_gram397_run32 : Option (Grid 12) := box12112_8_gram397_run32Rows.map Grid.ofRows
private theorem box12112_8_gram397_run32_eq : (box12112_8_gram397_run0.bind (run row12112Orientation.signs 5 0xa165a194a6b3a653b372)) = box12112_8_gram397_run32 := by decide +kernel

private theorem box12112_8_gram397_run : box12112_8_gram395_right.bind (run row12112Orientation.signs 37 0xa165a194a6b3a653b3729172b3626532713261325132a3212130a3b853b8a2b832b6a8b5728575b372b3b583b873b563b263a253b372b3626532a3b853b87285b873b5637563b2636532) = box12112_8_gram397_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xa165a194a6b3a653b3729172b3626532713261325132a3212130a3b853b8a2b832b6a8b5728575b372b3b583b873b563b263a253b372b3626532a3b853b87285b873b5637563b2636532 box12112_8_gram397_run0_eq (box12112_8_gram397_run32_eq)

def box12112_8_gram397 : Tree 12 := .close 37 0xa165a194a6b3a653b3729172b3626532713261325132a3212130a3b853b8a2b832b6a8b5728575b372b3b583b873b563b263a253b372b3626532a3b853b87285b873b5637563b2636532
private theorem box12112_8_gram397_checked : box12112_8_gram397.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram395_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram397_run (by decide +kernel)

def box12112_8_gram395 : Tree 12 := .split 31 0x51b2b13253b8a3b7b387a28576b3b873b563b263b362b387a8b5b873b563b263b3626532b387b873b263b362b387b873b263b362b387b873b173b263b362 2 8 (-182007169120736) box12112_8_gram396 box12112_8_gram397
private theorem box12112_8_gram395_checked : box12112_8_gram395.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram389_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram395_run box12112_8_gram395_left_eq box12112_8_gram395_right_eq box12112_8_gram396_checked box12112_8_gram397_checked

def box12112_8_gram389 : Tree 12 := .split 6 0xb387b873b3627283b2632130 3 6 (84958179441322) box12112_8_gram390 box12112_8_gram395
private theorem box12112_8_gram389_checked : box12112_8_gram389.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram388_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram389_run box12112_8_gram389_left_eq box12112_8_gram389_right_eq box12112_8_gram390_checked box12112_8_gram395_checked

private def box12112_8_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram388_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_8_gram398_run0 : Option (Grid 12) := box12112_8_gram398_run0Rows.map Grid.ofRows
private theorem box12112_8_gram398_run0_eq : (box12112_8_gram388_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_8_gram398_run0 := by decide +kernel

private theorem box12112_8_gram398_run : box12112_8_gram388_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_8_gram398_run0 :=
  box12112_8_gram398_run0_eq

def box12112_8_gram398 : Tree 12 := .close 1 0x8032
private theorem box12112_8_gram398_checked : box12112_8_gram398.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram388_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram398_run (by decide +kernel)

def box12112_8_gram388 : Tree 12 := .split 0 0x0 2 3 (47729622753570) box12112_8_gram389 box12112_8_gram398
private theorem box12112_8_gram388_checked : box12112_8_gram388.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram387_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram388_run box12112_8_gram388_left_eq box12112_8_gram388_right_eq box12112_8_gram389_checked box12112_8_gram398_checked

private def box12112_8_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram387_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_8_gram399_run0 : Option (Grid 12) := box12112_8_gram399_run0Rows.map Grid.ofRows
private theorem box12112_8_gram399_run0_eq : (box12112_8_gram387_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_8_gram399_run0 := by decide +kernel

private theorem box12112_8_gram399_run : box12112_8_gram387_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_8_gram399_run0 :=
  box12112_8_gram399_run0_eq

private def box12112_8_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram399_run0 0 0 2 3 (47729622753570) false).map Grid.toRows)
private def box12112_8_gram399_left : Option (Grid 12) := box12112_8_gram399_leftRows.map Grid.ofRows
private theorem box12112_8_gram399_left_eq : splitChild? row12112Orientation.signs box12112_8_gram399_run0 0 0 2 3 (47729622753570) false = box12112_8_gram399_left := by decide +kernel

private def box12112_8_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram399_run0 0 0 2 3 (47729622753570) true).map Grid.toRows)
private def box12112_8_gram399_right : Option (Grid 12) := box12112_8_gram399_rightRows.map Grid.ofRows
private theorem box12112_8_gram399_right_eq : splitChild? row12112Orientation.signs box12112_8_gram399_run0 0 0 2 3 (47729622753570) true = box12112_8_gram399_right := by decide +kernel

private def box12112_8_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram399_left.bind (run row12112Orientation.signs 5 0xb387b873b362b2632130))).map Grid.toRows)
private def box12112_8_gram400_run0 : Option (Grid 12) := box12112_8_gram400_run0Rows.map Grid.ofRows
private theorem box12112_8_gram400_run0_eq : (box12112_8_gram399_left.bind (run row12112Orientation.signs 5 0xb387b873b362b2632130)) = box12112_8_gram400_run0 := by decide +kernel

private theorem box12112_8_gram400_run : box12112_8_gram399_left.bind (run row12112Orientation.signs 5 0xb387b873b362b2632130) = box12112_8_gram400_run0 :=
  box12112_8_gram400_run0_eq

private def box12112_8_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram400_run0 0 0 3 6 (84958179441322) false).map Grid.toRows)
private def box12112_8_gram400_left : Option (Grid 12) := box12112_8_gram400_leftRows.map Grid.ofRows
private theorem box12112_8_gram400_left_eq : splitChild? row12112Orientation.signs box12112_8_gram400_run0 0 0 3 6 (84958179441322) false = box12112_8_gram400_left := by decide +kernel

private def box12112_8_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram400_run0 0 0 3 6 (84958179441322) true).map Grid.toRows)
private def box12112_8_gram400_right : Option (Grid 12) := box12112_8_gram400_rightRows.map Grid.ofRows
private theorem box12112_8_gram400_right_eq : splitChild? row12112Orientation.signs box12112_8_gram400_run0 0 0 3 6 (84958179441322) true = box12112_8_gram400_right := by decide +kernel

private def box12112_8_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram400_left.bind (run row12112Orientation.signs 32 0xb1a5a1949172a152b532b132713251322130a2b832b6b263b372728582b372b3b8737563b263726351b2b372b362b132728576b382b3b2637263b372b36275b8728576b382b3b873b563b263b372b36275b8a8b5b873b563b263b372b362b263b372b36272857563b2637263b37272857683b1737563b26372636532))).map Grid.toRows)
private def box12112_8_gram401_run0 : Option (Grid 12) := box12112_8_gram401_run0Rows.map Grid.ofRows
private theorem box12112_8_gram401_run0_eq : (box12112_8_gram400_left.bind (run row12112Orientation.signs 32 0xb1a5a1949172a152b532b132713251322130a2b832b6b263b372728582b372b3b8737563b263726351b2b372b362b132728576b382b3b2637263b372b36275b8728576b382b3b873b563b263b372b36275b8a8b5b873b563b263b372b362b263b372b36272857563b2637263b37272857683b1737563b26372636532)) = box12112_8_gram401_run0 := by decide +kernel

private def box12112_8_gram401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram401_run0.bind (run row12112Orientation.signs 30 0xb1a5a1949172a152b532b132713251322130a2b832b6b263b372728582b372b3b8737563b263726351b2b372b362b132728576b382b3b2637263b372))).map Grid.toRows)
private def box12112_8_gram401_run32 : Option (Grid 12) := box12112_8_gram401_run32Rows.map Grid.ofRows
private theorem box12112_8_gram401_run32_eq : (box12112_8_gram401_run0.bind (run row12112Orientation.signs 30 0xb1a5a1949172a152b532b132713251322130a2b832b6b263b372728582b372b3b8737563b263726351b2b372b362b132728576b382b3b2637263b372)) = box12112_8_gram401_run32 := by decide +kernel

private theorem box12112_8_gram401_run : box12112_8_gram400_left.bind (run row12112Orientation.signs 62 0xb1a5a1949172a152b532b132713251322130a2b832b6b263b372728582b372b3b8737563b263726351b2b372b362b132728576b382b3b2637263b372b36275b8728576b382b3b873b563b263b372b36275b8a8b5b873b563b263b372b362b263b372b36272857563b2637263b37272857683b1737563b26372636532) = box12112_8_gram401_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0xb1a5a1949172a152b532b132713251322130a2b832b6b263b372728582b372b3b8737563b263726351b2b372b362b132728576b382b3b2637263b372b36275b8728576b382b3b873b563b263b372b36275b8a8b5b873b563b263b372b362b263b372b36272857563b2637263b37272857683b1737563b26372636532 box12112_8_gram401_run0_eq (box12112_8_gram401_run32_eq)

def box12112_8_gram401 : Tree 12 := .close 62 0xb1a5a1949172a152b532b132713251322130a2b832b6b263b372728582b372b3b8737563b263726351b2b372b362b132728576b382b3b2637263b372b36275b8728576b382b3b873b563b263b372b36275b8a8b5b873b563b263b372b362b263b372b36272857563b2637263b37272857683b1737563b26372636532
private theorem box12112_8_gram401_checked : box12112_8_gram401.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram400_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram401_run (by decide +kernel)

private def box12112_8_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram400_right.bind (run row12112Orientation.signs 15 0x32b6b273b372b36272857563b263b372b362728576837563b26372636532))).map Grid.toRows)
private def box12112_8_gram402_run0 : Option (Grid 12) := box12112_8_gram402_run0Rows.map Grid.ofRows
private theorem box12112_8_gram402_run0_eq : (box12112_8_gram400_right.bind (run row12112Orientation.signs 15 0x32b6b273b372b36272857563b263b372b362728576837563b26372636532)) = box12112_8_gram402_run0 := by decide +kernel

private theorem box12112_8_gram402_run : box12112_8_gram400_right.bind (run row12112Orientation.signs 15 0x32b6b273b372b36272857563b263b372b362728576837563b26372636532) = box12112_8_gram402_run0 :=
  box12112_8_gram402_run0_eq

def box12112_8_gram402 : Tree 12 := .close 15 0x32b6b273b372b36272857563b263b372b362728576837563b26372636532
private theorem box12112_8_gram402_checked : box12112_8_gram402.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram400_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram402_run (by decide +kernel)

def box12112_8_gram400 : Tree 12 := .split 5 0xb387b873b362b2632130 3 6 (84958179441322) box12112_8_gram401 box12112_8_gram402
private theorem box12112_8_gram400_checked : box12112_8_gram400.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram399_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram400_run box12112_8_gram400_left_eq box12112_8_gram400_right_eq box12112_8_gram401_checked box12112_8_gram402_checked

private def box12112_8_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram399_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_8_gram403_run0 : Option (Grid 12) := box12112_8_gram403_run0Rows.map Grid.ofRows
private theorem box12112_8_gram403_run0_eq : (box12112_8_gram399_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_8_gram403_run0 := by decide +kernel

private theorem box12112_8_gram403_run : box12112_8_gram399_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_8_gram403_run0 :=
  box12112_8_gram403_run0_eq

private def box12112_8_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram403_run0 0 0 3 6 (84958179441322) false).map Grid.toRows)
private def box12112_8_gram403_left : Option (Grid 12) := box12112_8_gram403_leftRows.map Grid.ofRows
private theorem box12112_8_gram403_left_eq : splitChild? row12112Orientation.signs box12112_8_gram403_run0 0 0 3 6 (84958179441322) false = box12112_8_gram403_left := by decide +kernel

private def box12112_8_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram403_run0 0 0 3 6 (84958179441322) true).map Grid.toRows)
private def box12112_8_gram403_right : Option (Grid 12) := box12112_8_gram403_rightRows.map Grid.ofRows
private theorem box12112_8_gram403_right_eq : splitChild? row12112Orientation.signs box12112_8_gram403_run0 0 0 3 6 (84958179441322) true = box12112_8_gram403_right := by decide +kernel

private def box12112_8_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram403_left.bind (run row12112Orientation.signs 7 0x7563726351327683516265326132))).map Grid.toRows)
private def box12112_8_gram404_run0 : Option (Grid 12) := box12112_8_gram404_run0Rows.map Grid.ofRows
private theorem box12112_8_gram404_run0_eq : (box12112_8_gram403_left.bind (run row12112Orientation.signs 7 0x7563726351327683516265326132)) = box12112_8_gram404_run0 := by decide +kernel

private theorem box12112_8_gram404_run : box12112_8_gram403_left.bind (run row12112Orientation.signs 7 0x7563726351327683516265326132) = box12112_8_gram404_run0 :=
  box12112_8_gram404_run0_eq

private def box12112_8_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram404_run0 0 0 2 8 (-135120817922786) false).map Grid.toRows)
private def box12112_8_gram404_left : Option (Grid 12) := box12112_8_gram404_leftRows.map Grid.ofRows
private theorem box12112_8_gram404_left_eq : splitChild? row12112Orientation.signs box12112_8_gram404_run0 0 0 2 8 (-135120817922786) false = box12112_8_gram404_left := by decide +kernel

private def box12112_8_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram404_run0 0 0 2 8 (-135120817922786) true).map Grid.toRows)
private def box12112_8_gram404_right : Option (Grid 12) := box12112_8_gram404_rightRows.map Grid.ofRows
private theorem box12112_8_gram404_right_eq : splitChild? row12112Orientation.signs box12112_8_gram404_run0 0 0 2 8 (-135120817922786) true = box12112_8_gram404_right := by decide +kernel

private def box12112_8_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram404_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b1627285b263752172857283))).map Grid.toRows)
private def box12112_8_gram405_run0 : Option (Grid 12) := box12112_8_gram405_run0Rows.map Grid.ofRows
private theorem box12112_8_gram405_run0_eq : (box12112_8_gram404_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b1627285b263752172857283)) = box12112_8_gram405_run0 := by decide +kernel

private theorem box12112_8_gram405_run : box12112_8_gram404_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b1627285b263752172857283) = box12112_8_gram405_run0 :=
  box12112_8_gram405_run0_eq

private def box12112_8_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram405_run0 0 0 2 3 (62641964166400) false).map Grid.toRows)
private def box12112_8_gram405_left : Option (Grid 12) := box12112_8_gram405_leftRows.map Grid.ofRows
private theorem box12112_8_gram405_left_eq : splitChild? row12112Orientation.signs box12112_8_gram405_run0 0 0 2 3 (62641964166400) false = box12112_8_gram405_left := by decide +kernel

private def box12112_8_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram405_run0 0 0 2 3 (62641964166400) true).map Grid.toRows)
private def box12112_8_gram405_right : Option (Grid 12) := box12112_8_gram405_rightRows.map Grid.ofRows
private theorem box12112_8_gram405_right_eq : splitChild? row12112Orientation.signs box12112_8_gram405_run0 0 0 2 3 (62641964166400) true = box12112_8_gram405_right := by decide +kernel

private def box12112_8_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram405_left.bind (run row12112Orientation.signs 32 0x21b7b1a57285b583b873b563b263b372a15275327132a2b172b1b321b1a57285a19472837183b563b263b372b172b362916281527532653281326132513292712130))).map Grid.toRows)
private def box12112_8_gram406_run0 : Option (Grid 12) := box12112_8_gram406_run0Rows.map Grid.ofRows
private theorem box12112_8_gram406_run0_eq : (box12112_8_gram405_left.bind (run row12112Orientation.signs 32 0x21b7b1a57285b583b873b563b263b372a15275327132a2b172b1b321b1a57285a19472837183b563b263b372b172b362916281527532653281326132513292712130)) = box12112_8_gram406_run0 := by decide +kernel

private def box12112_8_gram406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram406_run0.bind (run row12112Orientation.signs 1 0x21b7))).map Grid.toRows)
private def box12112_8_gram406_run32 : Option (Grid 12) := box12112_8_gram406_run32Rows.map Grid.ofRows
private theorem box12112_8_gram406_run32_eq : (box12112_8_gram406_run0.bind (run row12112Orientation.signs 1 0x21b7)) = box12112_8_gram406_run32 := by decide +kernel

private theorem box12112_8_gram406_run : box12112_8_gram405_left.bind (run row12112Orientation.signs 33 0x21b7b1a57285b583b873b563b263b372a15275327132a2b172b1b321b1a57285a19472837183b563b263b372b172b362916281527532653281326132513292712130) = box12112_8_gram406_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x21b7b1a57285b583b873b563b263b372a15275327132a2b172b1b321b1a57285a19472837183b563b263b372b172b362916281527532653281326132513292712130 box12112_8_gram406_run0_eq (box12112_8_gram406_run32_eq)

def box12112_8_gram406 : Tree 12 := .close 33 0x21b7b1a57285b583b873b563b263b372a15275327132a2b172b1b321b1a57285a19472837183b563b263b372b172b362916281527532653281326132513292712130
private theorem box12112_8_gram406_checked : box12112_8_gram406.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram405_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram406_run (by decide +kernel)

private def box12112_8_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram405_right.bind (run row12112Orientation.signs 23 0xb1a2a152a2b1a25151bab172a152a2b1b1a5a1947183b563b263b372b17291628152653281326132513292712130))).map Grid.toRows)
private def box12112_8_gram407_run0 : Option (Grid 12) := box12112_8_gram407_run0Rows.map Grid.ofRows
private theorem box12112_8_gram407_run0_eq : (box12112_8_gram405_right.bind (run row12112Orientation.signs 23 0xb1a2a152a2b1a25151bab172a152a2b1b1a5a1947183b563b263b372b17291628152653281326132513292712130)) = box12112_8_gram407_run0 := by decide +kernel

private theorem box12112_8_gram407_run : box12112_8_gram405_right.bind (run row12112Orientation.signs 23 0xb1a2a152a2b1a25151bab172a152a2b1b1a5a1947183b563b263b372b17291628152653281326132513292712130) = box12112_8_gram407_run0 :=
  box12112_8_gram407_run0_eq

def box12112_8_gram407 : Tree 12 := .close 23 0xb1a2a152a2b1a25151bab172a152a2b1b1a5a1947183b563b263b372b17291628152653281326132513292712130
private theorem box12112_8_gram407_checked : box12112_8_gram407.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram405_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram407_run (by decide +kernel)

def box12112_8_gram405 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b372b263b372b1627285b263752172857283 2 3 (62641964166400) box12112_8_gram406 box12112_8_gram407
private theorem box12112_8_gram405_checked : box12112_8_gram405.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram404_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram405_run box12112_8_gram405_left_eq box12112_8_gram405_right_eq box12112_8_gram406_checked box12112_8_gram407_checked

private def box12112_8_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram404_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b162b263b372b2637285))).map Grid.toRows)
private def box12112_8_gram408_run0 : Option (Grid 12) := box12112_8_gram408_run0Rows.map Grid.ofRows
private theorem box12112_8_gram408_run0_eq : (box12112_8_gram404_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b162b263b372b2637285)) = box12112_8_gram408_run0 := by decide +kernel

private theorem box12112_8_gram408_run : box12112_8_gram404_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b162b263b372b2637285) = box12112_8_gram408_run0 :=
  box12112_8_gram408_run0_eq

private def box12112_8_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram408_run0 0 0 2 3 (62641964166400) false).map Grid.toRows)
private def box12112_8_gram408_left : Option (Grid 12) := box12112_8_gram408_leftRows.map Grid.ofRows
private theorem box12112_8_gram408_left_eq : splitChild? row12112Orientation.signs box12112_8_gram408_run0 0 0 2 3 (62641964166400) false = box12112_8_gram408_left := by decide +kernel

private def box12112_8_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram408_run0 0 0 2 3 (62641964166400) true).map Grid.toRows)
private def box12112_8_gram408_right : Option (Grid 12) := box12112_8_gram408_rightRows.map Grid.ofRows
private theorem box12112_8_gram408_right_eq : splitChild? row12112Orientation.signs box12112_8_gram408_run0 0 0 2 3 (62641964166400) true = box12112_8_gram408_right := by decide +kernel

private def box12112_8_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram408_left.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b3727132a1947283916265326132513292712130))).map Grid.toRows)
private def box12112_8_gram409_run0 : Option (Grid 12) := box12112_8_gram409_run0Rows.map Grid.ofRows
private theorem box12112_8_gram409_run0_eq : (box12112_8_gram408_left.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b3727132a1947283916265326132513292712130)) = box12112_8_gram409_run0 := by decide +kernel

private theorem box12112_8_gram409_run : box12112_8_gram408_left.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b3727132a1947283916265326132513292712130) = box12112_8_gram409_run0 :=
  box12112_8_gram409_run0_eq

def box12112_8_gram409 : Tree 12 := .close 14 0x21b7b1a5b563b263b3727132a1947283916265326132513292712130
private theorem box12112_8_gram409_checked : box12112_8_gram409.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram408_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram409_run (by decide +kernel)

private def box12112_8_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram408_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b1727285b263b37275217285a19472837563b263b372916265326132513292712130))).map Grid.toRows)
private def box12112_8_gram410_run0 : Option (Grid 12) := box12112_8_gram410_run0Rows.map Grid.ofRows
private theorem box12112_8_gram410_run0_eq : (box12112_8_gram408_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b1727285b263b37275217285a19472837563b263b372916265326132513292712130)) = box12112_8_gram410_run0 := by decide +kernel

private def box12112_8_gram410_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram410_run0.bind (run row12112Orientation.signs 2 0xb1a2a152))).map Grid.toRows)
private def box12112_8_gram410_run32 : Option (Grid 12) := box12112_8_gram410_run32Rows.map Grid.ofRows
private theorem box12112_8_gram410_run32_eq : (box12112_8_gram410_run0.bind (run row12112Orientation.signs 2 0xb1a2a152)) = box12112_8_gram410_run32 := by decide +kernel

private theorem box12112_8_gram410_run : box12112_8_gram408_right.bind (run row12112Orientation.signs 34 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b1727285b263b37275217285a19472837563b263b372916265326132513292712130) = box12112_8_gram410_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b1727285b263b37275217285a19472837563b263b372916265326132513292712130 box12112_8_gram410_run0_eq (box12112_8_gram410_run32_eq)

def box12112_8_gram410 : Tree 12 := .close 34 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b1727285b263b37275217285a19472837563b263b372916265326132513292712130
private theorem box12112_8_gram410_checked : box12112_8_gram410.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram408_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram410_run (by decide +kernel)

def box12112_8_gram408 : Tree 12 := .split 9 0xb263b372b263b372b162b263b372b2637285 2 3 (62641964166400) box12112_8_gram409 box12112_8_gram410
private theorem box12112_8_gram408_checked : box12112_8_gram408.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram404_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram408_run box12112_8_gram408_left_eq box12112_8_gram408_right_eq box12112_8_gram409_checked box12112_8_gram410_checked

def box12112_8_gram404 : Tree 12 := .split 7 0x7563726351327683516265326132 2 8 (-135120817922786) box12112_8_gram405 box12112_8_gram408
private theorem box12112_8_gram404_checked : box12112_8_gram404.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram403_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram404_run box12112_8_gram404_left_eq box12112_8_gram404_right_eq box12112_8_gram405_checked box12112_8_gram408_checked

private def box12112_8_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram403_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032))).map Grid.toRows)
private def box12112_8_gram411_run0 : Option (Grid 12) := box12112_8_gram411_run0Rows.map Grid.ofRows
private theorem box12112_8_gram411_run0_eq : (box12112_8_gram403_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032)) = box12112_8_gram411_run0 := by decide +kernel

private theorem box12112_8_gram411_run : box12112_8_gram403_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032) = box12112_8_gram411_run0 :=
  box12112_8_gram411_run0_eq

private def box12112_8_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram411_run0 0 0 2 8 (-135120817922786) false).map Grid.toRows)
private def box12112_8_gram411_left : Option (Grid 12) := box12112_8_gram411_leftRows.map Grid.ofRows
private theorem box12112_8_gram411_left_eq : splitChild? row12112Orientation.signs box12112_8_gram411_run0 0 0 2 8 (-135120817922786) false = box12112_8_gram411_left := by decide +kernel

private def box12112_8_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram411_run0 0 0 2 8 (-135120817922786) true).map Grid.toRows)
private def box12112_8_gram411_right : Option (Grid 12) := box12112_8_gram411_rightRows.map Grid.ofRows
private theorem box12112_8_gram411_right_eq : splitChild? row12112Orientation.signs box12112_8_gram411_run0 0 0 2 8 (-135120817922786) true = box12112_8_gram411_right := by decide +kernel

private def box12112_8_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram411_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b362b263b372b263b372b263b372b36272857283b263))).map Grid.toRows)
private def box12112_8_gram412_run0 : Option (Grid 12) := box12112_8_gram412_run0Rows.map Grid.ofRows
private theorem box12112_8_gram412_run0_eq : (box12112_8_gram411_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b362b263b372b263b372b263b372b36272857283b263)) = box12112_8_gram412_run0 := by decide +kernel

private theorem box12112_8_gram412_run : box12112_8_gram411_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b362b263b372b263b372b263b372b36272857283b263) = box12112_8_gram412_run0 :=
  box12112_8_gram412_run0_eq

private def box12112_8_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram412_run0 0 0 2 3 (62641964166400) false).map Grid.toRows)
private def box12112_8_gram412_left : Option (Grid 12) := box12112_8_gram412_leftRows.map Grid.ofRows
private theorem box12112_8_gram412_left_eq : splitChild? row12112Orientation.signs box12112_8_gram412_run0 0 0 2 3 (62641964166400) false = box12112_8_gram412_left := by decide +kernel

private def box12112_8_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram412_run0 0 0 2 3 (62641964166400) true).map Grid.toRows)
private def box12112_8_gram412_right : Option (Grid 12) := box12112_8_gram412_rightRows.map Grid.ofRows
private theorem box12112_8_gram412_right_eq : splitChild? row12112Orientation.signs box12112_8_gram412_run0 0 0 2 3 (62641964166400) true = box12112_8_gram412_right := by decide +kernel

private def box12112_8_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram412_left.bind (run row12112Orientation.signs 22 0xb362b271b1a57285a19472b3b5837183b873b5637563b263b372b36291628152653281326132513292712130))).map Grid.toRows)
private def box12112_8_gram413_run0 : Option (Grid 12) := box12112_8_gram413_run0Rows.map Grid.ofRows
private theorem box12112_8_gram413_run0_eq : (box12112_8_gram412_left.bind (run row12112Orientation.signs 22 0xb362b271b1a57285a19472b3b5837183b873b5637563b263b372b36291628152653281326132513292712130)) = box12112_8_gram413_run0 := by decide +kernel

private theorem box12112_8_gram413_run : box12112_8_gram412_left.bind (run row12112Orientation.signs 22 0xb362b271b1a57285a19472b3b5837183b873b5637563b263b372b36291628152653281326132513292712130) = box12112_8_gram413_run0 :=
  box12112_8_gram413_run0_eq

def box12112_8_gram413 : Tree 12 := .close 22 0xb362b271b1a57285a19472b3b5837183b873b5637563b263b372b36291628152653281326132513292712130
private theorem box12112_8_gram413_checked : box12112_8_gram413.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram412_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram413_run (by decide +kernel)

private def box12112_8_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram412_right.bind (run row12112Orientation.signs 26 0x21bab263a1b2b372b172a152a2b172b1a251b1a57285a1947183b5637563b263b172b36291628152653281326132513292712130))).map Grid.toRows)
private def box12112_8_gram414_run0 : Option (Grid 12) := box12112_8_gram414_run0Rows.map Grid.ofRows
private theorem box12112_8_gram414_run0_eq : (box12112_8_gram412_right.bind (run row12112Orientation.signs 26 0x21bab263a1b2b372b172a152a2b172b1a251b1a57285a1947183b5637563b263b172b36291628152653281326132513292712130)) = box12112_8_gram414_run0 := by decide +kernel

private theorem box12112_8_gram414_run : box12112_8_gram412_right.bind (run row12112Orientation.signs 26 0x21bab263a1b2b372b172a152a2b172b1a251b1a57285a1947183b5637563b263b172b36291628152653281326132513292712130) = box12112_8_gram414_run0 :=
  box12112_8_gram414_run0_eq

def box12112_8_gram414 : Tree 12 := .close 26 0x21bab263a1b2b372b172a152a2b172b1a251b1a57285a1947183b5637563b263b172b36291628152653281326132513292712130
private theorem box12112_8_gram414_checked : box12112_8_gram414.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram412_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram414_run (by decide +kernel)

def box12112_8_gram412 : Tree 12 := .split 17 0xb263b372b263b372b263b372b362b263b372b263b372b263b372b36272857283b263 2 3 (62641964166400) box12112_8_gram413 box12112_8_gram414
private theorem box12112_8_gram412_checked : box12112_8_gram412.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram411_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram412_run box12112_8_gram412_left_eq box12112_8_gram412_right_eq box12112_8_gram413_checked box12112_8_gram414_checked

private def box12112_8_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram411_right.bind (run row12112Orientation.signs 32 0xa2b8a8b5b873b563b263b372b3627285b263b37275b87285b873b263b372b36275b87285b873b563b263b372b362b263b37275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b372b362b263b372b362b263b372b362b263b372b3627285b263))).map Grid.toRows)
private def box12112_8_gram415_run0 : Option (Grid 12) := box12112_8_gram415_run0Rows.map Grid.ofRows
private theorem box12112_8_gram415_run0_eq : (box12112_8_gram411_right.bind (run row12112Orientation.signs 32 0xa2b8a8b5b873b563b263b372b3627285b263b37275b87285b873b263b372b36275b87285b873b563b263b372b362b263b37275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b372b362b263b372b362b263b372b362b263b372b3627285b263)) = box12112_8_gram415_run0 := by decide +kernel

private def box12112_8_gram415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram415_run0.bind (run row12112Orientation.signs 20 0xa2b8a8b5b873b563b263b372b3627285b263b37275b87285b873b263b372b36275b87285b873b563))).map Grid.toRows)
private def box12112_8_gram415_run32 : Option (Grid 12) := box12112_8_gram415_run32Rows.map Grid.ofRows
private theorem box12112_8_gram415_run32_eq : (box12112_8_gram415_run0.bind (run row12112Orientation.signs 20 0xa2b8a8b5b873b563b263b372b3627285b263b37275b87285b873b263b372b36275b87285b873b563)) = box12112_8_gram415_run32 := by decide +kernel

private theorem box12112_8_gram415_run : box12112_8_gram411_right.bind (run row12112Orientation.signs 52 0xa2b8a8b5b873b563b263b372b3627285b263b37275b87285b873b263b372b36275b87285b873b563b263b372b362b263b37275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b372b362b263b372b362b263b372b362b263b372b3627285b263) = box12112_8_gram415_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0xa2b8a8b5b873b563b263b372b3627285b263b37275b87285b873b263b372b36275b87285b873b563b263b372b362b263b37275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b372b362b263b372b362b263b372b362b263b372b3627285b263 box12112_8_gram415_run0_eq (box12112_8_gram415_run32_eq)

private def box12112_8_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram415_run32 0 0 2 3 (62641964166400) false).map Grid.toRows)
private def box12112_8_gram415_left : Option (Grid 12) := box12112_8_gram415_leftRows.map Grid.ofRows
private theorem box12112_8_gram415_left_eq : splitChild? row12112Orientation.signs box12112_8_gram415_run32 0 0 2 3 (62641964166400) false = box12112_8_gram415_left := by decide +kernel

private def box12112_8_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram415_run32 0 0 2 3 (62641964166400) true).map Grid.toRows)
private def box12112_8_gram415_right : Option (Grid 12) := box12112_8_gram415_rightRows.map Grid.ofRows
private theorem box12112_8_gram415_right_eq : splitChild? row12112Orientation.signs box12112_8_gram415_run32 0 0 2 3 (62641964166400) true = box12112_8_gram415_right := by decide +kernel

private def box12112_8_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram415_left.bind (run row12112Orientation.signs 5 0xb283b873b263b372b362))).map Grid.toRows)
private def box12112_8_gram416_run0 : Option (Grid 12) := box12112_8_gram416_run0Rows.map Grid.ofRows
private theorem box12112_8_gram416_run0_eq : (box12112_8_gram415_left.bind (run row12112Orientation.signs 5 0xb283b873b263b372b362)) = box12112_8_gram416_run0 := by decide +kernel

private theorem box12112_8_gram416_run : box12112_8_gram415_left.bind (run row12112Orientation.signs 5 0xb283b873b263b372b362) = box12112_8_gram416_run0 :=
  box12112_8_gram416_run0_eq

def box12112_8_gram416 : Tree 12 := .close 5 0xb283b873b263b372b362
private theorem box12112_8_gram416_checked : box12112_8_gram416.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram415_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram416_run (by decide +kernel)

private def box12112_8_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram415_right.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a194b563b172b3629162a15265326132513292712130))).map Grid.toRows)
private def box12112_8_gram417_run0 : Option (Grid 12) := box12112_8_gram417_run0Rows.map Grid.ofRows
private theorem box12112_8_gram417_run0_eq : (box12112_8_gram415_right.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a194b563b172b3629162a15265326132513292712130)) = box12112_8_gram417_run0 := by decide +kernel

private theorem box12112_8_gram417_run : box12112_8_gram415_right.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a194b563b172b3629162a15265326132513292712130) = box12112_8_gram417_run0 :=
  box12112_8_gram417_run0_eq

def box12112_8_gram417 : Tree 12 := .close 17 0xb1a2a152a2b1a25151bab1a5a194b563b172b3629162a15265326132513292712130
private theorem box12112_8_gram417_checked : box12112_8_gram417.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram415_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram417_run (by decide +kernel)

def box12112_8_gram415 : Tree 12 := .split 52 0xa2b8a8b5b873b563b263b372b3627285b263b37275b87285b873b263b372b36275b87285b873b563b263b372b362b263b37275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b372b362b263b372b362b263b372b362b263b372b3627285b263 2 3 (62641964166400) box12112_8_gram416 box12112_8_gram417
private theorem box12112_8_gram415_checked : box12112_8_gram415.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram411_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram415_run box12112_8_gram415_left_eq box12112_8_gram415_right_eq box12112_8_gram416_checked box12112_8_gram417_checked

def box12112_8_gram411 : Tree 12 := .split 9 0xb12075637263b06376835162653261326032 2 8 (-135120817922786) box12112_8_gram412 box12112_8_gram415
private theorem box12112_8_gram411_checked : box12112_8_gram411.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram403_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram411_run box12112_8_gram411_left_eq box12112_8_gram411_right_eq box12112_8_gram412_checked box12112_8_gram415_checked

def box12112_8_gram403 : Tree 12 := .split 1 0x2130 3 6 (84958179441322) box12112_8_gram404 box12112_8_gram411
private theorem box12112_8_gram403_checked : box12112_8_gram403.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram399_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram403_run box12112_8_gram403_left_eq box12112_8_gram403_right_eq box12112_8_gram404_checked box12112_8_gram411_checked

def box12112_8_gram399 : Tree 12 := .split 1 0x6582 2 3 (47729622753570) box12112_8_gram400 box12112_8_gram403
private theorem box12112_8_gram399_checked : box12112_8_gram399.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram387_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram399_run box12112_8_gram399_left_eq box12112_8_gram399_right_eq box12112_8_gram400_checked box12112_8_gram403_checked

def box12112_8_gram387 : Tree 12 := .split 1 0x6130 2 8 (-158563993521761) box12112_8_gram388 box12112_8_gram399
theorem box12112_8_gram387_checked : box12112_8_gram387.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram325_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram387_run box12112_8_gram387_left_eq box12112_8_gram387_right_eq box12112_8_gram388_checked box12112_8_gram399_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

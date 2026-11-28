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
private def box12112_8_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram326_left.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_8_gram327_run0 : Option (Grid 12) := box12112_8_gram327_run0Rows.map Grid.ofRows
private theorem box12112_8_gram327_run0_eq : (box12112_8_gram326_left.bind (run row12112Orientation.signs 1 0x8652)) = box12112_8_gram327_run0 := by decide +kernel

private theorem box12112_8_gram327_run : box12112_8_gram326_left.bind (run row12112Orientation.signs 1 0x8652) = box12112_8_gram327_run0 :=
  box12112_8_gram327_run0_eq

private def box12112_8_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram327_run0 0 0 2 3 (47729622753570) false).map Grid.toRows)
private def box12112_8_gram327_left : Option (Grid 12) := box12112_8_gram327_leftRows.map Grid.ofRows
private theorem box12112_8_gram327_left_eq : splitChild? row12112Orientation.signs box12112_8_gram327_run0 0 0 2 3 (47729622753570) false = box12112_8_gram327_left := by decide +kernel

private def box12112_8_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram327_run0 0 0 2 3 (47729622753570) true).map Grid.toRows)
private def box12112_8_gram327_right : Option (Grid 12) := box12112_8_gram327_rightRows.map Grid.ofRows
private theorem box12112_8_gram327_right_eq : splitChild? row12112Orientation.signs box12112_8_gram327_run0 0 0 2 3 (47729622753570) true = box12112_8_gram327_right := by decide +kernel

private def box12112_8_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram327_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_8_gram328_run0 : Option (Grid 12) := box12112_8_gram328_run0Rows.map Grid.ofRows
private theorem box12112_8_gram328_run0_eq : (box12112_8_gram327_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_8_gram328_run0 := by decide +kernel

private theorem box12112_8_gram328_run : box12112_8_gram327_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_8_gram328_run0 :=
  box12112_8_gram328_run0_eq

private def box12112_8_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram328_run0 0 0 3 6 (36761313329966) false).map Grid.toRows)
private def box12112_8_gram328_left : Option (Grid 12) := box12112_8_gram328_leftRows.map Grid.ofRows
private theorem box12112_8_gram328_left_eq : splitChild? row12112Orientation.signs box12112_8_gram328_run0 0 0 3 6 (36761313329966) false = box12112_8_gram328_left := by decide +kernel

private def box12112_8_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram328_run0 0 0 3 6 (36761313329966) true).map Grid.toRows)
private def box12112_8_gram328_right : Option (Grid 12) := box12112_8_gram328_rightRows.map Grid.ofRows
private theorem box12112_8_gram328_right_eq : splitChild? row12112Orientation.signs box12112_8_gram328_run0 0 0 3 6 (36761313329966) true = box12112_8_gram328_right := by decide +kernel

private def box12112_8_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram328_left.bind (run row12112Orientation.signs 5 0xb2635163516265326132))).map Grid.toRows)
private def box12112_8_gram329_run0 : Option (Grid 12) := box12112_8_gram329_run0Rows.map Grid.ofRows
private theorem box12112_8_gram329_run0_eq : (box12112_8_gram328_left.bind (run row12112Orientation.signs 5 0xb2635163516265326132)) = box12112_8_gram329_run0 := by decide +kernel

private theorem box12112_8_gram329_run : box12112_8_gram328_left.bind (run row12112Orientation.signs 5 0xb2635163516265326132) = box12112_8_gram329_run0 :=
  box12112_8_gram329_run0_eq

private def box12112_8_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram329_run0 0 0 2 8 (-182007169120736) false).map Grid.toRows)
private def box12112_8_gram329_left : Option (Grid 12) := box12112_8_gram329_leftRows.map Grid.ofRows
private theorem box12112_8_gram329_left_eq : splitChild? row12112Orientation.signs box12112_8_gram329_run0 0 0 2 8 (-182007169120736) false = box12112_8_gram329_left := by decide +kernel

private def box12112_8_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram329_run0 0 0 2 8 (-182007169120736) true).map Grid.toRows)
private def box12112_8_gram329_right : Option (Grid 12) := box12112_8_gram329_rightRows.map Grid.ofRows
private theorem box12112_8_gram329_right_eq : splitChild? row12112Orientation.signs box12112_8_gram329_run0 0 0 2 8 (-182007169120736) true = box12112_8_gram329_right := by decide +kernel

private def box12112_8_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram329_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_8_gram330_run0 : Option (Grid 12) := box12112_8_gram330_run0Rows.map Grid.ofRows
private theorem box12112_8_gram330_run0_eq : (box12112_8_gram329_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_8_gram330_run0 := by decide +kernel

private theorem box12112_8_gram330_run : box12112_8_gram329_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_8_gram330_run0 :=
  box12112_8_gram330_run0_eq

def box12112_8_gram330 : Tree 12 := .close 1 0x8120
private theorem box12112_8_gram330_checked : box12112_8_gram330.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram329_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram330_run (by decide +kernel)

private def box12112_8_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram329_right.bind (run row12112Orientation.signs 4 0x7285756376838632))).map Grid.toRows)
private def box12112_8_gram331_run0 : Option (Grid 12) := box12112_8_gram331_run0Rows.map Grid.ofRows
private theorem box12112_8_gram331_run0_eq : (box12112_8_gram329_right.bind (run row12112Orientation.signs 4 0x7285756376838632)) = box12112_8_gram331_run0 := by decide +kernel

private theorem box12112_8_gram331_run : box12112_8_gram329_right.bind (run row12112Orientation.signs 4 0x7285756376838632) = box12112_8_gram331_run0 :=
  box12112_8_gram331_run0_eq

private def box12112_8_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram331_run0 0 0 2 3 (32817281340740) false).map Grid.toRows)
private def box12112_8_gram331_left : Option (Grid 12) := box12112_8_gram331_leftRows.map Grid.ofRows
private theorem box12112_8_gram331_left_eq : splitChild? row12112Orientation.signs box12112_8_gram331_run0 0 0 2 3 (32817281340740) false = box12112_8_gram331_left := by decide +kernel

private def box12112_8_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram331_run0 0 0 2 3 (32817281340740) true).map Grid.toRows)
private def box12112_8_gram331_right : Option (Grid 12) := box12112_8_gram331_rightRows.map Grid.ofRows
private theorem box12112_8_gram331_right_eq : splitChild? row12112Orientation.signs box12112_8_gram331_run0 0 0 2 3 (32817281340740) true = box12112_8_gram331_right := by decide +kernel

private def box12112_8_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram331_left.bind (run row12112Orientation.signs 9 0x7285b1657532421072857283753251322130))).map Grid.toRows)
private def box12112_8_gram332_run0 : Option (Grid 12) := box12112_8_gram332_run0Rows.map Grid.ofRows
private theorem box12112_8_gram332_run0_eq : (box12112_8_gram331_left.bind (run row12112Orientation.signs 9 0x7285b1657532421072857283753251322130)) = box12112_8_gram332_run0 := by decide +kernel

private theorem box12112_8_gram332_run : box12112_8_gram331_left.bind (run row12112Orientation.signs 9 0x7285b1657532421072857283753251322130) = box12112_8_gram332_run0 :=
  box12112_8_gram332_run0_eq

private def box12112_8_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram332_run0 0 0 3 6 (24712096802127) false).map Grid.toRows)
private def box12112_8_gram332_left : Option (Grid 12) := box12112_8_gram332_leftRows.map Grid.ofRows
private theorem box12112_8_gram332_left_eq : splitChild? row12112Orientation.signs box12112_8_gram332_run0 0 0 3 6 (24712096802127) false = box12112_8_gram332_left := by decide +kernel

private def box12112_8_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram332_run0 0 0 3 6 (24712096802127) true).map Grid.toRows)
private def box12112_8_gram332_right : Option (Grid 12) := box12112_8_gram332_rightRows.map Grid.ofRows
private theorem box12112_8_gram332_right_eq : splitChild? row12112Orientation.signs box12112_8_gram332_run0 0 0 3 6 (24712096802127) true = box12112_8_gram332_right := by decide +kernel

private def box12112_8_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram332_left.bind (run row12112Orientation.signs 19 0xa285b263b372425154baa8b5b873b563b263b372b263b372b263b372b2635163b37265326132))).map Grid.toRows)
private def box12112_8_gram333_run0 : Option (Grid 12) := box12112_8_gram333_run0Rows.map Grid.ofRows
private theorem box12112_8_gram333_run0_eq : (box12112_8_gram332_left.bind (run row12112Orientation.signs 19 0xa285b263b372425154baa8b5b873b563b263b372b263b372b263b372b2635163b37265326132)) = box12112_8_gram333_run0 := by decide +kernel

private theorem box12112_8_gram333_run : box12112_8_gram332_left.bind (run row12112Orientation.signs 19 0xa285b263b372425154baa8b5b873b563b263b372b263b372b263b372b2635163b37265326132) = box12112_8_gram333_run0 :=
  box12112_8_gram333_run0_eq

private def box12112_8_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram333_run0 0 0 2 8 (-170285581321249) false).map Grid.toRows)
private def box12112_8_gram333_left : Option (Grid 12) := box12112_8_gram333_leftRows.map Grid.ofRows
private theorem box12112_8_gram333_left_eq : splitChild? row12112Orientation.signs box12112_8_gram333_run0 0 0 2 8 (-170285581321249) false = box12112_8_gram333_left := by decide +kernel

private def box12112_8_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram333_run0 0 0 2 8 (-170285581321249) true).map Grid.toRows)
private def box12112_8_gram333_right : Option (Grid 12) := box12112_8_gram333_rightRows.map Grid.ofRows
private theorem box12112_8_gram333_right_eq : splitChild? row12112Orientation.signs box12112_8_gram333_run0 0 0 2 8 (-170285581321249) true = box12112_8_gram333_right := by decide +kernel

private def box12112_8_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram333_left.bind (run row12112Orientation.signs 19 0x51bab1a5b5635163b372a172b132713272857563a7b25386a7b5a28576837283b56386538632))).map Grid.toRows)
private def box12112_8_gram334_run0 : Option (Grid 12) := box12112_8_gram334_run0Rows.map Grid.ofRows
private theorem box12112_8_gram334_run0_eq : (box12112_8_gram333_left.bind (run row12112Orientation.signs 19 0x51bab1a5b5635163b372a172b132713272857563a7b25386a7b5a28576837283b56386538632)) = box12112_8_gram334_run0 := by decide +kernel

private theorem box12112_8_gram334_run : box12112_8_gram333_left.bind (run row12112Orientation.signs 19 0x51bab1a5b5635163b372a172b132713272857563a7b25386a7b5a28576837283b56386538632) = box12112_8_gram334_run0 :=
  box12112_8_gram334_run0_eq

def box12112_8_gram334 : Tree 12 := .close 19 0x51bab1a5b5635163b372a172b132713272857563a7b25386a7b5a28576837283b56386538632
private theorem box12112_8_gram334_checked : box12112_8_gram334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram333_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram334_run (by decide +kernel)

private def box12112_8_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram333_right.bind (run row12112Orientation.signs 24 0x51bab1a4b432b132a132a3414310a3b543b2b372a17271324251403154baa3b7a7b57285b563b26343b2b37275327285))).map Grid.toRows)
private def box12112_8_gram335_run0 : Option (Grid 12) := box12112_8_gram335_run0Rows.map Grid.ofRows
private theorem box12112_8_gram335_run0_eq : (box12112_8_gram333_right.bind (run row12112Orientation.signs 24 0x51bab1a4b432b132a132a3414310a3b543b2b372a17271324251403154baa3b7a7b57285b563b26343b2b37275327285)) = box12112_8_gram335_run0 := by decide +kernel

private theorem box12112_8_gram335_run : box12112_8_gram333_right.bind (run row12112Orientation.signs 24 0x51bab1a4b432b132a132a3414310a3b543b2b372a17271324251403154baa3b7a7b57285b563b26343b2b37275327285) = box12112_8_gram335_run0 :=
  box12112_8_gram335_run0_eq

def box12112_8_gram335 : Tree 12 := .close 24 0x51bab1a4b432b132a132a3414310a3b543b2b372a17271324251403154baa3b7a7b57285b563b26343b2b37275327285
private theorem box12112_8_gram335_checked : box12112_8_gram335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram333_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram335_run (by decide +kernel)

def box12112_8_gram333 : Tree 12 := .split 19 0xa285b263b372425154baa8b5b873b563b263b372b263b372b263b372b2635163b37265326132 2 8 (-170285581321249) box12112_8_gram334 box12112_8_gram335
private theorem box12112_8_gram333_checked : box12112_8_gram333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram332_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram333_run box12112_8_gram333_left_eq box12112_8_gram333_right_eq box12112_8_gram334_checked box12112_8_gram335_checked

private def box12112_8_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram332_right.bind (run row12112Orientation.signs 19 0xa285b263b372425154baa8b5b563b263b372b873b263b372b263b372b2635163b37265326132))).map Grid.toRows)
private def box12112_8_gram336_run0 : Option (Grid 12) := box12112_8_gram336_run0Rows.map Grid.ofRows
private theorem box12112_8_gram336_run0_eq : (box12112_8_gram332_right.bind (run row12112Orientation.signs 19 0xa285b263b372425154baa8b5b563b263b372b873b263b372b263b372b2635163b37265326132)) = box12112_8_gram336_run0 := by decide +kernel

private theorem box12112_8_gram336_run : box12112_8_gram332_right.bind (run row12112Orientation.signs 19 0xa285b263b372425154baa8b5b563b263b372b873b263b372b263b372b2635163b37265326132) = box12112_8_gram336_run0 :=
  box12112_8_gram336_run0_eq

private def box12112_8_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram336_run0 0 0 2 8 (-170285581321249) false).map Grid.toRows)
private def box12112_8_gram336_left : Option (Grid 12) := box12112_8_gram336_leftRows.map Grid.ofRows
private theorem box12112_8_gram336_left_eq : splitChild? row12112Orientation.signs box12112_8_gram336_run0 0 0 2 8 (-170285581321249) false = box12112_8_gram336_left := by decide +kernel

private def box12112_8_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram336_run0 0 0 2 8 (-170285581321249) true).map Grid.toRows)
private def box12112_8_gram336_right : Option (Grid 12) := box12112_8_gram336_rightRows.map Grid.ofRows
private theorem box12112_8_gram336_right_eq : splitChild? row12112Orientation.signs box12112_8_gram336_run0 0 0 2 8 (-170285581321249) true = box12112_8_gram336_right := by decide +kernel

private def box12112_8_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram336_left.bind (run row12112Orientation.signs 14 0x51bab1a5b563b372a172b1327132a28572857563a7b276b2a7b57283))).map Grid.toRows)
private def box12112_8_gram337_run0 : Option (Grid 12) := box12112_8_gram337_run0Rows.map Grid.ofRows
private theorem box12112_8_gram337_run0_eq : (box12112_8_gram336_left.bind (run row12112Orientation.signs 14 0x51bab1a5b563b372a172b1327132a28572857563a7b276b2a7b57283)) = box12112_8_gram337_run0 := by decide +kernel

private theorem box12112_8_gram337_run : box12112_8_gram336_left.bind (run row12112Orientation.signs 14 0x51bab1a5b563b372a172b1327132a28572857563a7b276b2a7b57283) = box12112_8_gram337_run0 :=
  box12112_8_gram337_run0_eq

def box12112_8_gram337 : Tree 12 := .close 14 0x51bab1a5b563b372a172b1327132a28572857563a7b276b2a7b57283
private theorem box12112_8_gram337_checked : box12112_8_gram337.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram336_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram337_run (by decide +kernel)

private def box12112_8_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram336_right.bind (run row12112Orientation.signs 21 0xb1a4b432b132a132a3414310b263a3b243b2b372a1724031a3b7a7b57285b563b26343b2b37275327285))).map Grid.toRows)
private def box12112_8_gram338_run0 : Option (Grid 12) := box12112_8_gram338_run0Rows.map Grid.ofRows
private theorem box12112_8_gram338_run0_eq : (box12112_8_gram336_right.bind (run row12112Orientation.signs 21 0xb1a4b432b132a132a3414310b263a3b243b2b372a1724031a3b7a7b57285b563b26343b2b37275327285)) = box12112_8_gram338_run0 := by decide +kernel

private theorem box12112_8_gram338_run : box12112_8_gram336_right.bind (run row12112Orientation.signs 21 0xb1a4b432b132a132a3414310b263a3b243b2b372a1724031a3b7a7b57285b563b26343b2b37275327285) = box12112_8_gram338_run0 :=
  box12112_8_gram338_run0_eq

def box12112_8_gram338 : Tree 12 := .close 21 0xb1a4b432b132a132a3414310b263a3b243b2b372a1724031a3b7a7b57285b563b26343b2b37275327285
private theorem box12112_8_gram338_checked : box12112_8_gram338.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram336_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram338_run (by decide +kernel)

def box12112_8_gram336 : Tree 12 := .split 19 0xa285b263b372425154baa8b5b563b263b372b873b263b372b263b372b2635163b37265326132 2 8 (-170285581321249) box12112_8_gram337 box12112_8_gram338
private theorem box12112_8_gram336_checked : box12112_8_gram336.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram332_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram336_run box12112_8_gram336_left_eq box12112_8_gram336_right_eq box12112_8_gram337_checked box12112_8_gram338_checked

def box12112_8_gram332 : Tree 12 := .split 9 0x7285b1657532421072857283753251322130 3 6 (24712096802127) box12112_8_gram333 box12112_8_gram336
private theorem box12112_8_gram332_checked : box12112_8_gram332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram331_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram332_run box12112_8_gram332_left_eq box12112_8_gram332_right_eq box12112_8_gram333_checked box12112_8_gram336_checked

private def box12112_8_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram331_right.bind (run row12112Orientation.signs 32 0xa16561a4a194a6b3a653b372a152a632a2b1a941b321a321a3b7a387b1a5a194b563b263b372b172a172a251a941a72172859183b263b372a1729362753271329271a2517285b263a1727532a251b3877285a19472839183718375639362b1628152b832763281326132513292712130))).map Grid.toRows)
private def box12112_8_gram339_run0 : Option (Grid 12) := box12112_8_gram339_run0Rows.map Grid.ofRows
private theorem box12112_8_gram339_run0_eq : (box12112_8_gram331_right.bind (run row12112Orientation.signs 32 0xa16561a4a194a6b3a653b372a152a632a2b1a941b321a321a3b7a387b1a5a194b563b263b372b172a172a251a941a72172859183b263b372a1729362753271329271a2517285b263a1727532a251b3877285a19472839183718375639362b1628152b832763281326132513292712130)) = box12112_8_gram339_run0 := by decide +kernel

private def box12112_8_gram339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram339_run0.bind (run row12112Orientation.signs 24 0xa16561a4a194a6b3a653b372a152a632a2b1a941b321a321a3b7a387b1a5a194b563b263b372b172a172a251a941a721))).map Grid.toRows)
private def box12112_8_gram339_run32 : Option (Grid 12) := box12112_8_gram339_run32Rows.map Grid.ofRows
private theorem box12112_8_gram339_run32_eq : (box12112_8_gram339_run0.bind (run row12112Orientation.signs 24 0xa16561a4a194a6b3a653b372a152a632a2b1a941b321a321a3b7a387b1a5a194b563b263b372b172a172a251a941a721)) = box12112_8_gram339_run32 := by decide +kernel

private theorem box12112_8_gram339_run : box12112_8_gram331_right.bind (run row12112Orientation.signs 56 0xa16561a4a194a6b3a653b372a152a632a2b1a941b321a321a3b7a387b1a5a194b563b263b372b172a172a251a941a72172859183b263b372a1729362753271329271a2517285b263a1727532a251b3877285a19472839183718375639362b1628152b832763281326132513292712130) = box12112_8_gram339_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0xa16561a4a194a6b3a653b372a152a632a2b1a941b321a321a3b7a387b1a5a194b563b263b372b172a172a251a941a72172859183b263b372a1729362753271329271a2517285b263a1727532a251b3877285a19472839183718375639362b1628152b832763281326132513292712130 box12112_8_gram339_run0_eq (box12112_8_gram339_run32_eq)

def box12112_8_gram339 : Tree 12 := .close 56 0xa16561a4a194a6b3a653b372a152a632a2b1a941b321a321a3b7a387b1a5a194b563b263b372b172a172a251a941a72172859183b263b372a1729362753271329271a2517285b263a1727532a251b3877285a19472839183718375639362b1628152b832763281326132513292712130
private theorem box12112_8_gram339_checked : box12112_8_gram339.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram331_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram339_run (by decide +kernel)

def box12112_8_gram331 : Tree 12 := .split 4 0x7285756376838632 2 3 (32817281340740) box12112_8_gram332 box12112_8_gram339
private theorem box12112_8_gram331_checked : box12112_8_gram331.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram329_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram331_run box12112_8_gram331_left_eq box12112_8_gram331_right_eq box12112_8_gram332_checked box12112_8_gram339_checked

def box12112_8_gram329 : Tree 12 := .split 5 0xb2635163516265326132 2 8 (-182007169120736) box12112_8_gram330 box12112_8_gram331
private theorem box12112_8_gram329_checked : box12112_8_gram329.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram328_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram329_run box12112_8_gram329_left_eq box12112_8_gram329_right_eq box12112_8_gram330_checked box12112_8_gram331_checked

private def box12112_8_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram328_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132))).map Grid.toRows)
private def box12112_8_gram340_run0 : Option (Grid 12) := box12112_8_gram340_run0Rows.map Grid.ofRows
private theorem box12112_8_gram340_run0_eq : (box12112_8_gram328_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132)) = box12112_8_gram340_run0 := by decide +kernel

private theorem box12112_8_gram340_run : box12112_8_gram328_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132) = box12112_8_gram340_run0 :=
  box12112_8_gram340_run0_eq

private def box12112_8_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram340_run0 0 0 2 8 (-182007169120736) false).map Grid.toRows)
private def box12112_8_gram340_left : Option (Grid 12) := box12112_8_gram340_leftRows.map Grid.ofRows
private theorem box12112_8_gram340_left_eq : splitChild? row12112Orientation.signs box12112_8_gram340_run0 0 0 2 8 (-182007169120736) false = box12112_8_gram340_left := by decide +kernel

private def box12112_8_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram340_run0 0 0 2 8 (-182007169120736) true).map Grid.toRows)
private def box12112_8_gram340_right : Option (Grid 12) := box12112_8_gram340_rightRows.map Grid.ofRows
private theorem box12112_8_gram340_right_eq : splitChild? row12112Orientation.signs box12112_8_gram340_run0 0 0 2 8 (-182007169120736) true = box12112_8_gram340_right := by decide +kernel

private def box12112_8_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram340_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_8_gram341_run0 : Option (Grid 12) := box12112_8_gram341_run0Rows.map Grid.ofRows
private theorem box12112_8_gram341_run0_eq : (box12112_8_gram340_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_8_gram341_run0 := by decide +kernel

private theorem box12112_8_gram341_run : box12112_8_gram340_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_8_gram341_run0 :=
  box12112_8_gram341_run0_eq

def box12112_8_gram341 : Tree 12 := .close 1 0x8120
private theorem box12112_8_gram341_checked : box12112_8_gram341.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram340_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram341_run (by decide +kernel)

private def box12112_8_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram340_right.bind (run row12112Orientation.signs 11 0xb173b263b3727285b263b37275327285b26375327285))).map Grid.toRows)
private def box12112_8_gram342_run0 : Option (Grid 12) := box12112_8_gram342_run0Rows.map Grid.ofRows
private theorem box12112_8_gram342_run0_eq : (box12112_8_gram340_right.bind (run row12112Orientation.signs 11 0xb173b263b3727285b263b37275327285b26375327285)) = box12112_8_gram342_run0 := by decide +kernel

private theorem box12112_8_gram342_run : box12112_8_gram340_right.bind (run row12112Orientation.signs 11 0xb173b263b3727285b263b37275327285b26375327285) = box12112_8_gram342_run0 :=
  box12112_8_gram342_run0_eq

private def box12112_8_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram342_run0 0 0 2 3 (32817281340740) false).map Grid.toRows)
private def box12112_8_gram342_left : Option (Grid 12) := box12112_8_gram342_leftRows.map Grid.ofRows
private theorem box12112_8_gram342_left_eq : splitChild? row12112Orientation.signs box12112_8_gram342_run0 0 0 2 3 (32817281340740) false = box12112_8_gram342_left := by decide +kernel

private def box12112_8_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram342_run0 0 0 2 3 (32817281340740) true).map Grid.toRows)
private def box12112_8_gram342_right : Option (Grid 12) := box12112_8_gram342_rightRows.map Grid.ofRows
private theorem box12112_8_gram342_right_eq : splitChild? row12112Orientation.signs box12112_8_gram342_run0 0 0 2 3 (32817281340740) true = box12112_8_gram342_right := by decide +kernel

private def box12112_8_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram342_left.bind (run row12112Orientation.signs 14 0x76b2b3727285b263b3727532421072857283b263b372753251322130))).map Grid.toRows)
private def box12112_8_gram343_run0 : Option (Grid 12) := box12112_8_gram343_run0Rows.map Grid.ofRows
private theorem box12112_8_gram343_run0_eq : (box12112_8_gram342_left.bind (run row12112Orientation.signs 14 0x76b2b3727285b263b3727532421072857283b263b372753251322130)) = box12112_8_gram343_run0 := by decide +kernel

private theorem box12112_8_gram343_run : box12112_8_gram342_left.bind (run row12112Orientation.signs 14 0x76b2b3727285b263b3727532421072857283b263b372753251322130) = box12112_8_gram343_run0 :=
  box12112_8_gram343_run0_eq

private def box12112_8_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram343_run0 0 0 3 6 (48810529857805) false).map Grid.toRows)
private def box12112_8_gram343_left : Option (Grid 12) := box12112_8_gram343_leftRows.map Grid.ofRows
private theorem box12112_8_gram343_left_eq : splitChild? row12112Orientation.signs box12112_8_gram343_run0 0 0 3 6 (48810529857805) false = box12112_8_gram343_left := by decide +kernel

private def box12112_8_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram343_run0 0 0 3 6 (48810529857805) true).map Grid.toRows)
private def box12112_8_gram343_right : Option (Grid 12) := box12112_8_gram343_rightRows.map Grid.ofRows
private theorem box12112_8_gram343_right_eq : splitChild? row12112Orientation.signs box12112_8_gram343_run0 0 0 3 6 (48810529857805) true = box12112_8_gram343_right := by decide +kernel

private def box12112_8_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram343_left.bind (run row12112Orientation.signs 18 0x7563b26376b2b372b362425154baa3b6a8b5b873b563b263a6b2b372b263516365326132))).map Grid.toRows)
private def box12112_8_gram344_run0 : Option (Grid 12) := box12112_8_gram344_run0Rows.map Grid.ofRows
private theorem box12112_8_gram344_run0_eq : (box12112_8_gram343_left.bind (run row12112Orientation.signs 18 0x7563b26376b2b372b362425154baa3b6a8b5b873b563b263a6b2b372b263516365326132)) = box12112_8_gram344_run0 := by decide +kernel

private theorem box12112_8_gram344_run : box12112_8_gram343_left.bind (run row12112Orientation.signs 18 0x7563b26376b2b372b362425154baa3b6a8b5b873b563b263a6b2b372b263516365326132) = box12112_8_gram344_run0 :=
  box12112_8_gram344_run0_eq

private def box12112_8_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram344_run0 0 0 2 8 (-170285581321249) false).map Grid.toRows)
private def box12112_8_gram344_left : Option (Grid 12) := box12112_8_gram344_leftRows.map Grid.ofRows
private theorem box12112_8_gram344_left_eq : splitChild? row12112Orientation.signs box12112_8_gram344_run0 0 0 2 8 (-170285581321249) false = box12112_8_gram344_left := by decide +kernel

private def box12112_8_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram344_run0 0 0 2 8 (-170285581321249) true).map Grid.toRows)
private def box12112_8_gram344_right : Option (Grid 12) := box12112_8_gram344_rightRows.map Grid.ofRows
private theorem box12112_8_gram344_right_eq : splitChild? row12112Orientation.signs box12112_8_gram344_run0 0 0 2 8 (-170285581321249) true = box12112_8_gram344_right := by decide +kernel

private def box12112_8_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram344_left.bind (run row12112Orientation.signs 12 0x51bab1a5a172b132713272857563a7b276b2a7b5a2857283))).map Grid.toRows)
private def box12112_8_gram345_run0 : Option (Grid 12) := box12112_8_gram345_run0Rows.map Grid.ofRows
private theorem box12112_8_gram345_run0_eq : (box12112_8_gram344_left.bind (run row12112Orientation.signs 12 0x51bab1a5a172b132713272857563a7b276b2a7b5a2857283)) = box12112_8_gram345_run0 := by decide +kernel

private theorem box12112_8_gram345_run : box12112_8_gram344_left.bind (run row12112Orientation.signs 12 0x51bab1a5a172b132713272857563a7b276b2a7b5a2857283) = box12112_8_gram345_run0 :=
  box12112_8_gram345_run0_eq

def box12112_8_gram345 : Tree 12 := .close 12 0x51bab1a5a172b132713272857563a7b276b2a7b5a2857283
private theorem box12112_8_gram345_checked : box12112_8_gram345.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram344_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram345_run (by decide +kernel)

private def box12112_8_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram344_right.bind (run row12112Orientation.signs 26 0xb1a4b432b132a132a3414310a285b26343b2b372a1524251403154baa2b8a8b5a3b57285b873b5637563b26376b243b2b3727285))).map Grid.toRows)
private def box12112_8_gram346_run0 : Option (Grid 12) := box12112_8_gram346_run0Rows.map Grid.ofRows
private theorem box12112_8_gram346_run0_eq : (box12112_8_gram344_right.bind (run row12112Orientation.signs 26 0xb1a4b432b132a132a3414310a285b26343b2b372a1524251403154baa2b8a8b5a3b57285b873b5637563b26376b243b2b3727285)) = box12112_8_gram346_run0 := by decide +kernel

private theorem box12112_8_gram346_run : box12112_8_gram344_right.bind (run row12112Orientation.signs 26 0xb1a4b432b132a132a3414310a285b26343b2b372a1524251403154baa2b8a8b5a3b57285b873b5637563b26376b243b2b3727285) = box12112_8_gram346_run0 :=
  box12112_8_gram346_run0_eq

def box12112_8_gram346 : Tree 12 := .close 26 0xb1a4b432b132a132a3414310a285b26343b2b372a1524251403154baa2b8a8b5a3b57285b873b5637563b26376b243b2b3727285
private theorem box12112_8_gram346_checked : box12112_8_gram346.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram344_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram346_run (by decide +kernel)

def box12112_8_gram344 : Tree 12 := .split 18 0x7563b26376b2b372b362425154baa3b6a8b5b873b563b263a6b2b372b263516365326132 2 8 (-170285581321249) box12112_8_gram345 box12112_8_gram346
private theorem box12112_8_gram344_checked : box12112_8_gram344.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram343_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram344_run box12112_8_gram344_left_eq box12112_8_gram344_right_eq box12112_8_gram345_checked box12112_8_gram346_checked

private def box12112_8_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram343_right.bind (run row12112Orientation.signs 30 0x51bab1a4b432b132a132425154baa3b8a2b842a5a285b873b563b2635163b372b362a352a152a2b8a3b6a8b57285b873b5637563b263b36265326132))).map Grid.toRows)
private def box12112_8_gram347_run0 : Option (Grid 12) := box12112_8_gram347_run0Rows.map Grid.ofRows
private theorem box12112_8_gram347_run0_eq : (box12112_8_gram343_right.bind (run row12112Orientation.signs 30 0x51bab1a4b432b132a132425154baa3b8a2b842a5a285b873b563b2635163b372b362a352a152a2b8a3b6a8b57285b873b5637563b263b36265326132)) = box12112_8_gram347_run0 := by decide +kernel

private theorem box12112_8_gram347_run : box12112_8_gram343_right.bind (run row12112Orientation.signs 30 0x51bab1a4b432b132a132425154baa3b8a2b842a5a285b873b563b2635163b372b362a352a152a2b8a3b6a8b57285b873b5637563b263b36265326132) = box12112_8_gram347_run0 :=
  box12112_8_gram347_run0_eq

def box12112_8_gram347 : Tree 12 := .close 30 0x51bab1a4b432b132a132425154baa3b8a2b842a5a285b873b563b2635163b372b362a352a152a2b8a3b6a8b57285b873b5637563b263b36265326132
private theorem box12112_8_gram347_checked : box12112_8_gram347.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram343_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram347_run (by decide +kernel)

def box12112_8_gram343 : Tree 12 := .split 14 0x76b2b3727285b263b3727532421072857283b263b372753251322130 3 6 (48810529857805) box12112_8_gram344 box12112_8_gram347
private theorem box12112_8_gram343_checked : box12112_8_gram343.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram342_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram343_run box12112_8_gram343_left_eq box12112_8_gram343_right_eq box12112_8_gram344_checked box12112_8_gram347_checked

private def box12112_8_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram342_right.bind (run row12112Orientation.signs 29 0x51bab1a5b563b372a152b132a2b1b1a5a285a194b563b263b372b1729172b13271327285b263b372753272857283b263b3727532653251322130))).map Grid.toRows)
private def box12112_8_gram348_run0 : Option (Grid 12) := box12112_8_gram348_run0Rows.map Grid.ofRows
private theorem box12112_8_gram348_run0_eq : (box12112_8_gram342_right.bind (run row12112Orientation.signs 29 0x51bab1a5b563b372a152b132a2b1b1a5a285a194b563b263b372b1729172b13271327285b263b372753272857283b263b3727532653251322130)) = box12112_8_gram348_run0 := by decide +kernel

private theorem box12112_8_gram348_run : box12112_8_gram342_right.bind (run row12112Orientation.signs 29 0x51bab1a5b563b372a152b132a2b1b1a5a285a194b563b263b372b1729172b13271327285b263b372753272857283b263b3727532653251322130) = box12112_8_gram348_run0 :=
  box12112_8_gram348_run0_eq

def box12112_8_gram348 : Tree 12 := .close 29 0x51bab1a5b563b372a152b132a2b1b1a5a285a194b563b263b372b1729172b13271327285b263b372753272857283b263b3727532653251322130
private theorem box12112_8_gram348_checked : box12112_8_gram348.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram342_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram348_run (by decide +kernel)

def box12112_8_gram342 : Tree 12 := .split 11 0xb173b263b3727285b263b37275327285b26375327285 2 3 (32817281340740) box12112_8_gram343 box12112_8_gram348
private theorem box12112_8_gram342_checked : box12112_8_gram342.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram340_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram342_run box12112_8_gram342_left_eq box12112_8_gram342_right_eq box12112_8_gram343_checked box12112_8_gram348_checked

def box12112_8_gram340 : Tree 12 := .split 6 0x756376835163516265326132 2 8 (-182007169120736) box12112_8_gram341 box12112_8_gram342
private theorem box12112_8_gram340_checked : box12112_8_gram340.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram328_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram340_run box12112_8_gram340_left_eq box12112_8_gram340_right_eq box12112_8_gram341_checked box12112_8_gram342_checked

def box12112_8_gram328 : Tree 12 := .split 2 0x72832130 3 6 (36761313329966) box12112_8_gram329 box12112_8_gram340
private theorem box12112_8_gram328_checked : box12112_8_gram328.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram327_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram328_run box12112_8_gram328_left_eq box12112_8_gram328_right_eq box12112_8_gram329_checked box12112_8_gram340_checked

private def box12112_8_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram327_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_8_gram349_run0 : Option (Grid 12) := box12112_8_gram349_run0Rows.map Grid.ofRows
private theorem box12112_8_gram349_run0_eq : (box12112_8_gram327_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_8_gram349_run0 := by decide +kernel

private theorem box12112_8_gram349_run : box12112_8_gram327_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_8_gram349_run0 :=
  box12112_8_gram349_run0_eq

def box12112_8_gram349 : Tree 12 := .close 1 0x8032
private theorem box12112_8_gram349_checked : box12112_8_gram349.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram327_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram349_run (by decide +kernel)

def box12112_8_gram327 : Tree 12 := .split 1 0x8652 2 3 (47729622753570) box12112_8_gram328 box12112_8_gram349
theorem box12112_8_gram327_checked : box12112_8_gram327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram326_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram327_run box12112_8_gram327_left_eq box12112_8_gram327_right_eq box12112_8_gram328_checked box12112_8_gram349_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

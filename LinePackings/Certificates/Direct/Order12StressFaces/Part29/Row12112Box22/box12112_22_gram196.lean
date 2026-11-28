module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

/-! # Gram checks for row 12112 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_22_gram196_run : box12112_22_gram170_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram170_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram170_right

private def box12112_22_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram170_right 0 0 2 8 (-185218842860348) false).map Grid.toRows)
private def box12112_22_gram196_left : Option (Grid 12) := box12112_22_gram196_leftRows.map Grid.ofRows
private theorem box12112_22_gram196_left_eq : splitChild? row12112Orientation.signs box12112_22_gram170_right 0 0 2 8 (-185218842860348) false = box12112_22_gram196_left := by decide +kernel

private def box12112_22_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram170_right 0 0 2 8 (-185218842860348) true).map Grid.toRows)
private def box12112_22_gram196_right : Option (Grid 12) := box12112_22_gram196_rightRows.map Grid.ofRows
private theorem box12112_22_gram196_right_eq : splitChild? row12112Orientation.signs box12112_22_gram170_right 0 0 2 8 (-185218842860348) true = box12112_22_gram196_right := by decide +kernel

private def box12112_22_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram196_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_22_gram197_run0 : Option (Grid 12) := box12112_22_gram197_run0Rows.map Grid.ofRows
private theorem box12112_22_gram197_run0_eq : (box12112_22_gram196_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_22_gram197_run0 := by decide +kernel

private theorem box12112_22_gram197_run : box12112_22_gram196_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_22_gram197_run0 :=
  box12112_22_gram197_run0_eq

def box12112_22_gram197 : Tree 12 := .close 1 0x8120
private theorem box12112_22_gram197_checked : box12112_22_gram197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram196_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram197_run (by decide +kernel)

private theorem box12112_22_gram198_run : box12112_22_gram196_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram196_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram196_right

private def box12112_22_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram196_right 0 0 2 3 (47521243267712) false).map Grid.toRows)
private def box12112_22_gram198_left : Option (Grid 12) := box12112_22_gram198_leftRows.map Grid.ofRows
private theorem box12112_22_gram198_left_eq : splitChild? row12112Orientation.signs box12112_22_gram196_right 0 0 2 3 (47521243267712) false = box12112_22_gram198_left := by decide +kernel

private def box12112_22_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram196_right 0 0 2 3 (47521243267712) true).map Grid.toRows)
private def box12112_22_gram198_right : Option (Grid 12) := box12112_22_gram198_rightRows.map Grid.ofRows
private theorem box12112_22_gram198_right_eq : splitChild? row12112Orientation.signs box12112_22_gram196_right 0 0 2 3 (47521243267712) true = box12112_22_gram198_right := by decide +kernel

private theorem box12112_22_gram199_run : box12112_22_gram198_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram198_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram198_left

private def box12112_22_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram198_left 0 0 3 6 (6571999275863) false).map Grid.toRows)
private def box12112_22_gram199_left : Option (Grid 12) := box12112_22_gram199_leftRows.map Grid.ofRows
private theorem box12112_22_gram199_left_eq : splitChild? row12112Orientation.signs box12112_22_gram198_left 0 0 3 6 (6571999275863) false = box12112_22_gram199_left := by decide +kernel

private def box12112_22_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram198_left 0 0 3 6 (6571999275863) true).map Grid.toRows)
private def box12112_22_gram199_right : Option (Grid 12) := box12112_22_gram199_rightRows.map Grid.ofRows
private theorem box12112_22_gram199_right_eq : splitChild? row12112Orientation.signs box12112_22_gram198_left 0 0 3 6 (6571999275863) true = box12112_22_gram199_right := by decide +kernel

private def box12112_22_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram199_left.bind (run row12112Orientation.signs 2 0x76838632))).map Grid.toRows)
private def box12112_22_gram200_run0 : Option (Grid 12) := box12112_22_gram200_run0Rows.map Grid.ofRows
private theorem box12112_22_gram200_run0_eq : (box12112_22_gram199_left.bind (run row12112Orientation.signs 2 0x76838632)) = box12112_22_gram200_run0 := by decide +kernel

private theorem box12112_22_gram200_run : box12112_22_gram199_left.bind (run row12112Orientation.signs 2 0x76838632) = box12112_22_gram200_run0 :=
  box12112_22_gram200_run0_eq

private def box12112_22_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram200_run0 0 0 2 8 (-173810066256402) false).map Grid.toRows)
private def box12112_22_gram200_left : Option (Grid 12) := box12112_22_gram200_leftRows.map Grid.ofRows
private theorem box12112_22_gram200_left_eq : splitChild? row12112Orientation.signs box12112_22_gram200_run0 0 0 2 8 (-173810066256402) false = box12112_22_gram200_left := by decide +kernel

private def box12112_22_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram200_run0 0 0 2 8 (-173810066256402) true).map Grid.toRows)
private def box12112_22_gram200_right : Option (Grid 12) := box12112_22_gram200_rightRows.map Grid.ofRows
private theorem box12112_22_gram200_right_eq : splitChild? row12112Orientation.signs box12112_22_gram200_run0 0 0 2 8 (-173810066256402) true = box12112_22_gram200_right := by decide +kernel

private def box12112_22_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram200_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_22_gram201_run0 : Option (Grid 12) := box12112_22_gram201_run0Rows.map Grid.ofRows
private theorem box12112_22_gram201_run0_eq : (box12112_22_gram200_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_22_gram201_run0 := by decide +kernel

private theorem box12112_22_gram201_run : box12112_22_gram200_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_22_gram201_run0 :=
  box12112_22_gram201_run0_eq

def box12112_22_gram201 : Tree 12 := .close 1 0x8120
private theorem box12112_22_gram201_checked : box12112_22_gram201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram200_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram201_run (by decide +kernel)

private def box12112_22_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram200_right.bind (run row12112Orientation.signs 4 0xb173b387b8635082))).map Grid.toRows)
private def box12112_22_gram202_run0 : Option (Grid 12) := box12112_22_gram202_run0Rows.map Grid.ofRows
private theorem box12112_22_gram202_run0_eq : (box12112_22_gram200_right.bind (run row12112Orientation.signs 4 0xb173b387b8635082)) = box12112_22_gram202_run0 := by decide +kernel

private theorem box12112_22_gram202_run : box12112_22_gram200_right.bind (run row12112Orientation.signs 4 0xb173b387b8635082) = box12112_22_gram202_run0 :=
  box12112_22_gram202_run0_eq

private def box12112_22_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram202_run0 0 0 2 3 (36508606836405) false).map Grid.toRows)
private def box12112_22_gram202_left : Option (Grid 12) := box12112_22_gram202_leftRows.map Grid.ofRows
private theorem box12112_22_gram202_left_eq : splitChild? row12112Orientation.signs box12112_22_gram202_run0 0 0 2 3 (36508606836405) false = box12112_22_gram202_left := by decide +kernel

private def box12112_22_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram202_run0 0 0 2 3 (36508606836405) true).map Grid.toRows)
private def box12112_22_gram202_right : Option (Grid 12) := box12112_22_gram202_rightRows.map Grid.ofRows
private theorem box12112_22_gram202_right_eq : splitChild? row12112Orientation.signs box12112_22_gram202_run0 0 0 2 3 (36508606836405) true = box12112_22_gram202_right := by decide +kernel

private def box12112_22_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram202_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b3729271928672858673b263b372763275327132b263b3724210728572837563b263538286326532513280322130))).map Grid.toRows)
private def box12112_22_gram203_run0 : Option (Grid 12) := box12112_22_gram203_run0Rows.map Grid.ofRows
private theorem box12112_22_gram203_run0_eq : (box12112_22_gram202_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b3729271928672858673b263b372763275327132b263b3724210728572837563b263538286326532513280322130)) = box12112_22_gram203_run0 := by decide +kernel

private theorem box12112_22_gram203_run : box12112_22_gram202_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b3729271928672858673b263b372763275327132b263b3724210728572837563b263538286326532513280322130) = box12112_22_gram203_run0 :=
  box12112_22_gram203_run0_eq

private def box12112_22_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram203_run0 0 0 3 6 (646575840793) false).map Grid.toRows)
private def box12112_22_gram203_left : Option (Grid 12) := box12112_22_gram203_leftRows.map Grid.ofRows
private theorem box12112_22_gram203_left_eq : splitChild? row12112Orientation.signs box12112_22_gram203_run0 0 0 3 6 (646575840793) false = box12112_22_gram203_left := by decide +kernel

private def box12112_22_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram203_run0 0 0 3 6 (646575840793) true).map Grid.toRows)
private def box12112_22_gram203_right : Option (Grid 12) := box12112_22_gram203_rightRows.map Grid.ofRows
private theorem box12112_22_gram203_right_eq : splitChild? row12112Orientation.signs box12112_22_gram203_run0 0 0 3 6 (646575840793) true = box12112_22_gram203_right := by decide +kernel

private def box12112_22_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram203_left.bind (run row12112Orientation.signs 32 0xa0b89365a194b863b263b3729172a051a150a0b89286a8b5a1948673b863b563b263b0639582b082b37291727632928672857563b263a05276838673516350628632653261326032))).map Grid.toRows)
private def box12112_22_gram204_run0 : Option (Grid 12) := box12112_22_gram204_run0Rows.map Grid.ofRows
private theorem box12112_22_gram204_run0_eq : (box12112_22_gram203_left.bind (run row12112Orientation.signs 32 0xa0b89365a194b863b263b3729172a051a150a0b89286a8b5a1948673b863b563b263b0639582b082b37291727632928672857563b263a05276838673516350628632653261326032)) = box12112_22_gram204_run0 := by decide +kernel

private def box12112_22_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram204_run0.bind (run row12112Orientation.signs 4 0xa0b89365a194b863))).map Grid.toRows)
private def box12112_22_gram204_run32 : Option (Grid 12) := box12112_22_gram204_run32Rows.map Grid.ofRows
private theorem box12112_22_gram204_run32_eq : (box12112_22_gram204_run0.bind (run row12112Orientation.signs 4 0xa0b89365a194b863)) = box12112_22_gram204_run32 := by decide +kernel

private theorem box12112_22_gram204_run : box12112_22_gram203_left.bind (run row12112Orientation.signs 36 0xa0b89365a194b863b263b3729172a051a150a0b89286a8b5a1948673b863b563b263b0639582b082b37291727632928672857563b263a05276838673516350628632653261326032) = box12112_22_gram204_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xa0b89365a194b863b263b3729172a051a150a0b89286a8b5a1948673b863b563b263b0639582b082b37291727632928672857563b263a05276838673516350628632653261326032 box12112_22_gram204_run0_eq (box12112_22_gram204_run32_eq)

private def box12112_22_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram204_run32 0 0 2 8 (-168105677954429) false).map Grid.toRows)
private def box12112_22_gram204_left : Option (Grid 12) := box12112_22_gram204_leftRows.map Grid.ofRows
private theorem box12112_22_gram204_left_eq : splitChild? row12112Orientation.signs box12112_22_gram204_run32 0 0 2 8 (-168105677954429) false = box12112_22_gram204_left := by decide +kernel

private def box12112_22_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram204_run32 0 0 2 8 (-168105677954429) true).map Grid.toRows)
private def box12112_22_gram204_right : Option (Grid 12) := box12112_22_gram204_rightRows.map Grid.ofRows
private theorem box12112_22_gram204_right_eq : splitChild? row12112Orientation.signs box12112_22_gram204_run32 0 0 2 8 (-168105677954429) true = box12112_22_gram204_right := by decide +kernel

private def box12112_22_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram204_left.bind (run row12112Orientation.signs 11 0x51baa1b8a8b5b1a5a194918351635382b832b1328132))).map Grid.toRows)
private def box12112_22_gram205_run0 : Option (Grid 12) := box12112_22_gram205_run0Rows.map Grid.ofRows
private theorem box12112_22_gram205_run0_eq : (box12112_22_gram204_left.bind (run row12112Orientation.signs 11 0x51baa1b8a8b5b1a5a194918351635382b832b1328132)) = box12112_22_gram205_run0 := by decide +kernel

private theorem box12112_22_gram205_run : box12112_22_gram204_left.bind (run row12112Orientation.signs 11 0x51baa1b8a8b5b1a5a194918351635382b832b1328132) = box12112_22_gram205_run0 :=
  box12112_22_gram205_run0_eq

def box12112_22_gram205 : Tree 12 := .close 11 0x51baa1b8a8b5b1a5a194918351635382b832b1328132
private theorem box12112_22_gram205_checked : box12112_22_gram205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram204_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram205_run (by decide +kernel)

private def box12112_22_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram204_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a251a150215051baa0b8a8b5b1a5a194b863b563b2635163b063b37291726532b13271329271a051a150a0b89286a8b57285b863b5637563b2635163b0635382b0825082b37286528032a051a150))).map Grid.toRows)
private def box12112_22_gram206_run0 : Option (Grid 12) := box12112_22_gram206_run0Rows.map Grid.ofRows
private theorem box12112_22_gram206_run0_eq : (box12112_22_gram204_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a251a150215051baa0b8a8b5b1a5a194b863b563b2635163b063b37291726532b13271329271a051a150a0b89286a8b57285b863b5637563b2635163b0635382b0825082b37286528032a051a150)) = box12112_22_gram206_run0 := by decide +kernel

private def box12112_22_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram206_run0.bind (run row12112Orientation.signs 10 0xb1a2a152a2b1a251a150215051baa0b8a8b5b1a5))).map Grid.toRows)
private def box12112_22_gram206_run32 : Option (Grid 12) := box12112_22_gram206_run32Rows.map Grid.ofRows
private theorem box12112_22_gram206_run32_eq : (box12112_22_gram206_run0.bind (run row12112Orientation.signs 10 0xb1a2a152a2b1a251a150215051baa0b8a8b5b1a5)) = box12112_22_gram206_run32 := by decide +kernel

private theorem box12112_22_gram206_run : box12112_22_gram204_right.bind (run row12112Orientation.signs 42 0xb1a2a152a2b1a251a150215051baa0b8a8b5b1a5a194b863b563b2635163b063b37291726532b13271329271a051a150a0b89286a8b57285b863b5637563b2635163b0635382b0825082b37286528032a051a150) = box12112_22_gram206_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb1a2a152a2b1a251a150215051baa0b8a8b5b1a5a194b863b563b2635163b063b37291726532b13271329271a051a150a0b89286a8b57285b863b5637563b2635163b0635382b0825082b37286528032a051a150 box12112_22_gram206_run0_eq (box12112_22_gram206_run32_eq)

def box12112_22_gram206 : Tree 12 := .close 42 0xb1a2a152a2b1a251a150215051baa0b8a8b5b1a5a194b863b563b2635163b063b37291726532b13271329271a051a150a0b89286a8b57285b863b5637563b2635163b0635382b0825082b37286528032a051a150
private theorem box12112_22_gram206_checked : box12112_22_gram206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram204_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram206_run (by decide +kernel)

def box12112_22_gram204 : Tree 12 := .split 36 0xa0b89365a194b863b263b3729172a051a150a0b89286a8b5a1948673b863b563b263b0639582b082b37291727632928672857563b263a05276838673516350628632653261326032 2 8 (-168105677954429) box12112_22_gram205 box12112_22_gram206
private theorem box12112_22_gram204_checked : box12112_22_gram204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram203_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram204_run box12112_22_gram204_left_eq box12112_22_gram204_right_eq box12112_22_gram205_checked box12112_22_gram206_checked

private def box12112_22_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram203_right.bind (run row12112Orientation.signs 32 0x90749054748374b2b4327432423140314321954054ba8496429643656453b43242314031431054ba43b2b43242514051431054bab4329271907142514051431054bab563b263b3729172b43242514051431054bab563b2637063b372405154ba9586928690867285b5637563b263b3727285768386737563b2635163b372906250627632653261326032))).map Grid.toRows)
private def box12112_22_gram207_run0 : Option (Grid 12) := box12112_22_gram207_run0Rows.map Grid.ofRows
private theorem box12112_22_gram207_run0_eq : (box12112_22_gram203_right.bind (run row12112Orientation.signs 32 0x90749054748374b2b4327432423140314321954054ba8496429643656453b43242314031431054ba43b2b43242514051431054bab4329271907142514051431054bab563b263b3729172b43242514051431054bab563b2637063b372405154ba9586928690867285b5637563b263b3727285768386737563b2635163b372906250627632653261326032)) = box12112_22_gram207_run0 := by decide +kernel

private def box12112_22_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram207_run0.bind (run row12112Orientation.signs 32 0x90749054748374b2b4327432423140314321954054ba8496429643656453b43242314031431054ba43b2b43242514051431054bab4329271907142514051431054bab563b263b3729172))).map Grid.toRows)
private def box12112_22_gram207_run32 : Option (Grid 12) := box12112_22_gram207_run32Rows.map Grid.ofRows
private theorem box12112_22_gram207_run32_eq : (box12112_22_gram207_run0.bind (run row12112Orientation.signs 32 0x90749054748374b2b4327432423140314321954054ba8496429643656453b43242314031431054ba43b2b43242514051431054bab4329271907142514051431054bab563b263b3729172)) = box12112_22_gram207_run32 := by decide +kernel

private def box12112_22_gram207_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram207_run32.bind (run row12112Orientation.signs 5 0x90749054748374b2b432))).map Grid.toRows)
private def box12112_22_gram207_run64 : Option (Grid 12) := box12112_22_gram207_run64Rows.map Grid.ofRows
private theorem box12112_22_gram207_run64_eq : (box12112_22_gram207_run32.bind (run row12112Orientation.signs 5 0x90749054748374b2b432)) = box12112_22_gram207_run64 := by decide +kernel

private theorem box12112_22_gram207_run : box12112_22_gram203_right.bind (run row12112Orientation.signs 69 0x90749054748374b2b4327432423140314321954054ba8496429643656453b43242314031431054ba43b2b43242514051431054bab4329271907142514051431054bab563b263b3729172b43242514051431054bab563b2637063b372405154ba9586928690867285b5637563b263b3727285768386737563b2635163b372906250627632653261326032) = box12112_22_gram207_run64 :=
  run_from_eq row12112Orientation.signs 32 37 0x90749054748374b2b4327432423140314321954054ba8496429643656453b43242314031431054ba43b2b43242514051431054bab4329271907142514051431054bab563b263b3729172b43242514051431054bab563b2637063b372405154ba9586928690867285b5637563b263b3727285768386737563b2635163b372906250627632653261326032 box12112_22_gram207_run0_eq (run_from_eq row12112Orientation.signs 32 5 0x90749054748374b2b4327432423140314321954054ba8496429643656453b43242314031431054ba43b2b43242514051431054bab4329271907142514051431054bab563b263b3729172 box12112_22_gram207_run32_eq (box12112_22_gram207_run64_eq))

def box12112_22_gram207 : Tree 12 := .close 69 0x90749054748374b2b4327432423140314321954054ba8496429643656453b43242314031431054ba43b2b43242514051431054bab4329271907142514051431054bab563b263b3729172b43242514051431054bab563b2637063b372405154ba9586928690867285b5637563b263b3727285768386737563b2635163b372906250627632653261326032
private theorem box12112_22_gram207_checked : box12112_22_gram207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram203_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram207_run (by decide +kernel)

def box12112_22_gram203 : Tree 12 := .split 32 0xb263b372b263b372b263b372b263b372b263b3729271928672858673b263b372763275327132b263b3724210728572837563b263538286326532513280322130 3 6 (646575840793) box12112_22_gram204 box12112_22_gram207
private theorem box12112_22_gram203_checked : box12112_22_gram203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram202_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram203_run box12112_22_gram203_left_eq box12112_22_gram203_right_eq box12112_22_gram204_checked box12112_22_gram207_checked

private def box12112_22_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram202_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram208_run0 : Option (Grid 12) := box12112_22_gram208_run0Rows.map Grid.ofRows
private theorem box12112_22_gram208_run0_eq : (box12112_22_gram202_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram208_run0 := by decide +kernel

private theorem box12112_22_gram208_run : box12112_22_gram202_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram208_run0 :=
  box12112_22_gram208_run0_eq

def box12112_22_gram208 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram208_checked : box12112_22_gram208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram202_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram208_run (by decide +kernel)

def box12112_22_gram202 : Tree 12 := .split 4 0xb173b387b8635082 2 3 (36508606836405) box12112_22_gram203 box12112_22_gram208
private theorem box12112_22_gram202_checked : box12112_22_gram202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram200_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram202_run box12112_22_gram202_left_eq box12112_22_gram202_right_eq box12112_22_gram203_checked box12112_22_gram208_checked

def box12112_22_gram200 : Tree 12 := .split 2 0x76838632 2 8 (-173810066256402) box12112_22_gram201 box12112_22_gram202
private theorem box12112_22_gram200_checked : box12112_22_gram200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram199_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram200_run box12112_22_gram200_left_eq box12112_22_gram200_right_eq box12112_22_gram201_checked box12112_22_gram202_checked

private def box12112_22_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram199_right.bind (run row12112Orientation.signs 1 0x7683))).map Grid.toRows)
private def box12112_22_gram209_run0 : Option (Grid 12) := box12112_22_gram209_run0Rows.map Grid.ofRows
private theorem box12112_22_gram209_run0_eq : (box12112_22_gram199_right.bind (run row12112Orientation.signs 1 0x7683)) = box12112_22_gram209_run0 := by decide +kernel

private theorem box12112_22_gram209_run : box12112_22_gram199_right.bind (run row12112Orientation.signs 1 0x7683) = box12112_22_gram209_run0 :=
  box12112_22_gram209_run0_eq

private def box12112_22_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram209_run0 0 0 2 8 (-173810066256402) false).map Grid.toRows)
private def box12112_22_gram209_left : Option (Grid 12) := box12112_22_gram209_leftRows.map Grid.ofRows
private theorem box12112_22_gram209_left_eq : splitChild? row12112Orientation.signs box12112_22_gram209_run0 0 0 2 8 (-173810066256402) false = box12112_22_gram209_left := by decide +kernel

private def box12112_22_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram209_run0 0 0 2 8 (-173810066256402) true).map Grid.toRows)
private def box12112_22_gram209_right : Option (Grid 12) := box12112_22_gram209_rightRows.map Grid.ofRows
private theorem box12112_22_gram209_right_eq : splitChild? row12112Orientation.signs box12112_22_gram209_run0 0 0 2 8 (-173810066256402) true = box12112_22_gram209_right := by decide +kernel

private def box12112_22_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram209_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_22_gram210_run0 : Option (Grid 12) := box12112_22_gram210_run0Rows.map Grid.ofRows
private theorem box12112_22_gram210_run0_eq : (box12112_22_gram209_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_22_gram210_run0 := by decide +kernel

private theorem box12112_22_gram210_run : box12112_22_gram209_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_22_gram210_run0 :=
  box12112_22_gram210_run0_eq

def box12112_22_gram210 : Tree 12 := .close 1 0x8120
private theorem box12112_22_gram210_checked : box12112_22_gram210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram209_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram210_run (by decide +kernel)

private def box12112_22_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram209_right.bind (run row12112Orientation.signs 1 0x5082))).map Grid.toRows)
private def box12112_22_gram211_run0 : Option (Grid 12) := box12112_22_gram211_run0Rows.map Grid.ofRows
private theorem box12112_22_gram211_run0_eq : (box12112_22_gram209_right.bind (run row12112Orientation.signs 1 0x5082)) = box12112_22_gram211_run0 := by decide +kernel

private theorem box12112_22_gram211_run : box12112_22_gram209_right.bind (run row12112Orientation.signs 1 0x5082) = box12112_22_gram211_run0 :=
  box12112_22_gram211_run0_eq

private def box12112_22_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram211_run0 0 0 2 3 (36508606836405) false).map Grid.toRows)
private def box12112_22_gram211_left : Option (Grid 12) := box12112_22_gram211_leftRows.map Grid.ofRows
private theorem box12112_22_gram211_left_eq : splitChild? row12112Orientation.signs box12112_22_gram211_run0 0 0 2 3 (36508606836405) false = box12112_22_gram211_left := by decide +kernel

private def box12112_22_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram211_run0 0 0 2 3 (36508606836405) true).map Grid.toRows)
private def box12112_22_gram211_right : Option (Grid 12) := box12112_22_gram211_rightRows.map Grid.ofRows
private theorem box12112_22_gram211_right_eq : splitChild? row12112Orientation.signs box12112_22_gram211_run0 0 0 2 3 (36508606836405) true = box12112_22_gram211_right := by decide +kernel

private def box12112_22_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram211_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372728575324210728572837563b26353828632653251322130))).map Grid.toRows)
private def box12112_22_gram212_run0 : Option (Grid 12) := box12112_22_gram212_run0Rows.map Grid.ofRows
private theorem box12112_22_gram212_run0_eq : (box12112_22_gram211_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372728575324210728572837563b26353828632653251322130)) = box12112_22_gram212_run0 := by decide +kernel

private theorem box12112_22_gram212_run : box12112_22_gram211_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372728575324210728572837563b26353828632653251322130) = box12112_22_gram212_run0 :=
  box12112_22_gram212_run0_eq

private def box12112_22_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram212_run0 0 0 3 6 (12497422710933) false).map Grid.toRows)
private def box12112_22_gram212_left : Option (Grid 12) := box12112_22_gram212_leftRows.map Grid.ofRows
private theorem box12112_22_gram212_left_eq : splitChild? row12112Orientation.signs box12112_22_gram212_run0 0 0 3 6 (12497422710933) false = box12112_22_gram212_left := by decide +kernel

private def box12112_22_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram212_run0 0 0 3 6 (12497422710933) true).map Grid.toRows)
private def box12112_22_gram212_right : Option (Grid 12) := box12112_22_gram212_rightRows.map Grid.ofRows
private theorem box12112_22_gram212_right_eq : splitChild? row12112Orientation.signs box12112_22_gram212_run0 0 0 3 6 (12497422710933) true = box12112_22_gram212_right := by decide +kernel

private def box12112_22_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram212_left.bind (run row12112Orientation.signs 32 0x8196917474b2b43274327431423143104296b26343b2b372b4327132645142514051431054ba928672859265b43242514051431054ba95868673b5637563b26381635163b37291727632405154ba53869286728576838673b5637563b2635163b37250628632763265326132))).map Grid.toRows)
private def box12112_22_gram213_run0 : Option (Grid 12) := box12112_22_gram213_run0Rows.map Grid.ofRows
private theorem box12112_22_gram213_run0_eq : (box12112_22_gram212_left.bind (run row12112Orientation.signs 32 0x8196917474b2b43274327431423143104296b26343b2b372b4327132645142514051431054ba928672859265b43242514051431054ba95868673b5637563b26381635163b37291727632405154ba53869286728576838673b5637563b2635163b37250628632763265326132)) = box12112_22_gram213_run0 := by decide +kernel

private def box12112_22_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram213_run0.bind (run row12112Orientation.signs 22 0x8196917474b2b43274327431423143104296b26343b2b372b4327132645142514051431054ba928672859265))).map Grid.toRows)
private def box12112_22_gram213_run32 : Option (Grid 12) := box12112_22_gram213_run32Rows.map Grid.ofRows
private theorem box12112_22_gram213_run32_eq : (box12112_22_gram213_run0.bind (run row12112Orientation.signs 22 0x8196917474b2b43274327431423143104296b26343b2b372b4327132645142514051431054ba928672859265)) = box12112_22_gram213_run32 := by decide +kernel

private theorem box12112_22_gram213_run : box12112_22_gram212_left.bind (run row12112Orientation.signs 54 0x8196917474b2b43274327431423143104296b26343b2b372b4327132645142514051431054ba928672859265b43242514051431054ba95868673b5637563b26381635163b37291727632405154ba53869286728576838673b5637563b2635163b37250628632763265326132) = box12112_22_gram213_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0x8196917474b2b43274327431423143104296b26343b2b372b4327132645142514051431054ba928672859265b43242514051431054ba95868673b5637563b26381635163b37291727632405154ba53869286728576838673b5637563b2635163b37250628632763265326132 box12112_22_gram213_run0_eq (box12112_22_gram213_run32_eq)

def box12112_22_gram213 : Tree 12 := .close 54 0x8196917474b2b43274327431423143104296b26343b2b372b4327132645142514051431054ba928672859265b43242514051431054ba95868673b5637563b26381635163b37291727632405154ba53869286728576838673b5637563b2635163b37250628632763265326132
private theorem box12112_22_gram213_checked : box12112_22_gram213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram212_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram213_run (by decide +kernel)

private def box12112_22_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram212_right.bind (run row12112Orientation.signs 32 0x81966194917474b2b4327432743142314310429643b2b37264514251405154ba72859265b5637563b263b3729172b432713242514310405154ba9586538692868673b563b26381635163b37250628652763265326132))).map Grid.toRows)
private def box12112_22_gram214_run0 : Option (Grid 12) := box12112_22_gram214_run0Rows.map Grid.ofRows
private theorem box12112_22_gram214_run0_eq : (box12112_22_gram212_right.bind (run row12112Orientation.signs 32 0x81966194917474b2b4327432743142314310429643b2b37264514251405154ba72859265b5637563b263b3729172b432713242514310405154ba9586538692868673b563b26381635163b37250628652763265326132)) = box12112_22_gram214_run0 := by decide +kernel

private def box12112_22_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram214_run0.bind (run row12112Orientation.signs 11 0x81966194917474b2b4327432743142314310429643b2))).map Grid.toRows)
private def box12112_22_gram214_run32 : Option (Grid 12) := box12112_22_gram214_run32Rows.map Grid.ofRows
private theorem box12112_22_gram214_run32_eq : (box12112_22_gram214_run0.bind (run row12112Orientation.signs 11 0x81966194917474b2b4327432743142314310429643b2)) = box12112_22_gram214_run32 := by decide +kernel

private theorem box12112_22_gram214_run : box12112_22_gram212_right.bind (run row12112Orientation.signs 43 0x81966194917474b2b4327432743142314310429643b2b37264514251405154ba72859265b5637563b263b3729172b432713242514310405154ba9586538692868673b563b26381635163b37250628652763265326132) = box12112_22_gram214_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x81966194917474b2b4327432743142314310429643b2b37264514251405154ba72859265b5637563b263b3729172b432713242514310405154ba9586538692868673b563b26381635163b37250628652763265326132 box12112_22_gram214_run0_eq (box12112_22_gram214_run32_eq)

def box12112_22_gram214 : Tree 12 := .close 43 0x81966194917474b2b4327432743142314310429643b2b37264514251405154ba72859265b5637563b263b3729172b432713242514310405154ba9586538692868673b563b26381635163b37250628652763265326132
private theorem box12112_22_gram214_checked : box12112_22_gram214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram212_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram214_run (by decide +kernel)

def box12112_22_gram212 : Tree 12 := .split 18 0xb263b372b263b372b263b372728575324210728572837563b26353828632653251322130 3 6 (12497422710933) box12112_22_gram213 box12112_22_gram214
private theorem box12112_22_gram212_checked : box12112_22_gram212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram211_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram212_run box12112_22_gram212_left_eq box12112_22_gram212_right_eq box12112_22_gram213_checked box12112_22_gram214_checked

private def box12112_22_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram211_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram215_run0 : Option (Grid 12) := box12112_22_gram215_run0Rows.map Grid.ofRows
private theorem box12112_22_gram215_run0_eq : (box12112_22_gram211_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram215_run0 := by decide +kernel

private theorem box12112_22_gram215_run : box12112_22_gram211_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram215_run0 :=
  box12112_22_gram215_run0_eq

def box12112_22_gram215 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram215_checked : box12112_22_gram215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram211_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram215_run (by decide +kernel)

def box12112_22_gram211 : Tree 12 := .split 1 0x5082 2 3 (36508606836405) box12112_22_gram212 box12112_22_gram215
private theorem box12112_22_gram211_checked : box12112_22_gram211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram209_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram211_run box12112_22_gram211_left_eq box12112_22_gram211_right_eq box12112_22_gram212_checked box12112_22_gram215_checked

def box12112_22_gram209 : Tree 12 := .split 1 0x7683 2 8 (-173810066256402) box12112_22_gram210 box12112_22_gram211
private theorem box12112_22_gram209_checked : box12112_22_gram209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram199_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram209_run box12112_22_gram209_left_eq box12112_22_gram209_right_eq box12112_22_gram210_checked box12112_22_gram211_checked

def box12112_22_gram199 : Tree 12 := .split 0 0x0 3 6 (6571999275863) box12112_22_gram200 box12112_22_gram209
private theorem box12112_22_gram199_checked : box12112_22_gram199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram198_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram199_run box12112_22_gram199_left_eq box12112_22_gram199_right_eq box12112_22_gram200_checked box12112_22_gram209_checked

private def box12112_22_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram198_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram216_run0 : Option (Grid 12) := box12112_22_gram216_run0Rows.map Grid.ofRows
private theorem box12112_22_gram216_run0_eq : (box12112_22_gram198_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram216_run0 := by decide +kernel

private theorem box12112_22_gram216_run : box12112_22_gram198_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram216_run0 :=
  box12112_22_gram216_run0_eq

def box12112_22_gram216 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram216_checked : box12112_22_gram216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram198_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram216_run (by decide +kernel)

def box12112_22_gram198 : Tree 12 := .split 0 0x0 2 3 (47521243267712) box12112_22_gram199 box12112_22_gram216
private theorem box12112_22_gram198_checked : box12112_22_gram198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram196_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram198_run box12112_22_gram198_left_eq box12112_22_gram198_right_eq box12112_22_gram199_checked box12112_22_gram216_checked

def box12112_22_gram196 : Tree 12 := .split 0 0x0 2 8 (-185218842860348) box12112_22_gram197 box12112_22_gram198
theorem box12112_22_gram196_checked : box12112_22_gram196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram170_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram196_run box12112_22_gram196_left_eq box12112_22_gram196_right_eq box12112_22_gram197_checked box12112_22_gram198_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

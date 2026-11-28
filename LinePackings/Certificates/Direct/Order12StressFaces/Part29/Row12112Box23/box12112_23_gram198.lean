module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_23_gram198_run : box12112_23_gram172_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram172_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram172_right

private def box12112_23_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram172_right 0 0 2 8 (-185448702706802) false).map Grid.toRows)
private def box12112_23_gram198_left : Option (Grid 12) := box12112_23_gram198_leftRows.map Grid.ofRows
private theorem box12112_23_gram198_left_eq : splitChild? row12112Orientation.signs box12112_23_gram172_right 0 0 2 8 (-185448702706802) false = box12112_23_gram198_left := by decide +kernel

private def box12112_23_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram172_right 0 0 2 8 (-185448702706802) true).map Grid.toRows)
private def box12112_23_gram198_right : Option (Grid 12) := box12112_23_gram198_rightRows.map Grid.ofRows
private theorem box12112_23_gram198_right_eq : splitChild? row12112Orientation.signs box12112_23_gram172_right 0 0 2 8 (-185448702706802) true = box12112_23_gram198_right := by decide +kernel

private def box12112_23_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram198_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_23_gram199_run0 : Option (Grid 12) := box12112_23_gram199_run0Rows.map Grid.ofRows
private theorem box12112_23_gram199_run0_eq : (box12112_23_gram198_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_23_gram199_run0 := by decide +kernel

private theorem box12112_23_gram199_run : box12112_23_gram198_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_23_gram199_run0 :=
  box12112_23_gram199_run0_eq

def box12112_23_gram199 : Tree 12 := .close 1 0x8120
private theorem box12112_23_gram199_checked : box12112_23_gram199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram198_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram199_run (by decide +kernel)

private theorem box12112_23_gram200_run : box12112_23_gram198_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram198_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram198_right

private def box12112_23_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram198_right 0 0 2 3 (47493810999361) false).map Grid.toRows)
private def box12112_23_gram200_left : Option (Grid 12) := box12112_23_gram200_leftRows.map Grid.ofRows
private theorem box12112_23_gram200_left_eq : splitChild? row12112Orientation.signs box12112_23_gram198_right 0 0 2 3 (47493810999361) false = box12112_23_gram200_left := by decide +kernel

private def box12112_23_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram198_right 0 0 2 3 (47493810999361) true).map Grid.toRows)
private def box12112_23_gram200_right : Option (Grid 12) := box12112_23_gram200_rightRows.map Grid.ofRows
private theorem box12112_23_gram200_right_eq : splitChild? row12112Orientation.signs box12112_23_gram198_right 0 0 2 3 (47493810999361) true = box12112_23_gram200_right := by decide +kernel

private theorem box12112_23_gram201_run : box12112_23_gram200_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram200_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram200_left

private def box12112_23_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram200_left 0 0 3 6 (7006116209494) false).map Grid.toRows)
private def box12112_23_gram201_left : Option (Grid 12) := box12112_23_gram201_leftRows.map Grid.ofRows
private theorem box12112_23_gram201_left_eq : splitChild? row12112Orientation.signs box12112_23_gram200_left 0 0 3 6 (7006116209494) false = box12112_23_gram201_left := by decide +kernel

private def box12112_23_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram200_left 0 0 3 6 (7006116209494) true).map Grid.toRows)
private def box12112_23_gram201_right : Option (Grid 12) := box12112_23_gram201_rightRows.map Grid.ofRows
private theorem box12112_23_gram201_right_eq : splitChild? row12112Orientation.signs box12112_23_gram200_left 0 0 3 6 (7006116209494) true = box12112_23_gram201_right := by decide +kernel

private def box12112_23_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram201_left.bind (run row12112Orientation.signs 2 0x7683b832))).map Grid.toRows)
private def box12112_23_gram202_run0 : Option (Grid 12) := box12112_23_gram202_run0Rows.map Grid.ofRows
private theorem box12112_23_gram202_run0_eq : (box12112_23_gram201_left.bind (run row12112Orientation.signs 2 0x7683b832)) = box12112_23_gram202_run0 := by decide +kernel

private theorem box12112_23_gram202_run : box12112_23_gram201_left.bind (run row12112Orientation.signs 2 0x7683b832) = box12112_23_gram202_run0 :=
  box12112_23_gram202_run0_eq

private def box12112_23_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram202_run0 0 0 2 8 (-174062497049349) false).map Grid.toRows)
private def box12112_23_gram202_left : Option (Grid 12) := box12112_23_gram202_leftRows.map Grid.ofRows
private theorem box12112_23_gram202_left_eq : splitChild? row12112Orientation.signs box12112_23_gram202_run0 0 0 2 8 (-174062497049349) false = box12112_23_gram202_left := by decide +kernel

private def box12112_23_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram202_run0 0 0 2 8 (-174062497049349) true).map Grid.toRows)
private def box12112_23_gram202_right : Option (Grid 12) := box12112_23_gram202_rightRows.map Grid.ofRows
private theorem box12112_23_gram202_right_eq : splitChild? row12112Orientation.signs box12112_23_gram202_run0 0 0 2 8 (-174062497049349) true = box12112_23_gram202_right := by decide +kernel

private def box12112_23_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram202_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_23_gram203_run0 : Option (Grid 12) := box12112_23_gram203_run0Rows.map Grid.ofRows
private theorem box12112_23_gram203_run0_eq : (box12112_23_gram202_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_23_gram203_run0 := by decide +kernel

private theorem box12112_23_gram203_run : box12112_23_gram202_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_23_gram203_run0 :=
  box12112_23_gram203_run0_eq

def box12112_23_gram203 : Tree 12 := .close 1 0x8120
private theorem box12112_23_gram203_checked : box12112_23_gram203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram202_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram203_run (by decide +kernel)

private def box12112_23_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram202_right.bind (run row12112Orientation.signs 3 0xb173b3875082))).map Grid.toRows)
private def box12112_23_gram204_run0 : Option (Grid 12) := box12112_23_gram204_run0Rows.map Grid.ofRows
private theorem box12112_23_gram204_run0_eq : (box12112_23_gram202_right.bind (run row12112Orientation.signs 3 0xb173b3875082)) = box12112_23_gram204_run0 := by decide +kernel

private theorem box12112_23_gram204_run : box12112_23_gram202_right.bind (run row12112Orientation.signs 3 0xb173b3875082) = box12112_23_gram204_run0 :=
  box12112_23_gram204_run0_eq

private def box12112_23_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram204_run0 0 0 2 3 (36767817250911) false).map Grid.toRows)
private def box12112_23_gram204_left : Option (Grid 12) := box12112_23_gram204_leftRows.map Grid.ofRows
private theorem box12112_23_gram204_left_eq : splitChild? row12112Orientation.signs box12112_23_gram204_run0 0 0 2 3 (36767817250911) false = box12112_23_gram204_left := by decide +kernel

private def box12112_23_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram204_run0 0 0 2 3 (36767817250911) true).map Grid.toRows)
private def box12112_23_gram204_right : Option (Grid 12) := box12112_23_gram204_rightRows.map Grid.ofRows
private theorem box12112_23_gram204_right_eq : splitChild? row12112Orientation.signs box12112_23_gram204_run0 0 0 2 3 (36767817250911) true = box12112_23_gram204_right := by decide +kernel

private def box12112_23_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram204_left.bind (run row12112Orientation.signs 29 0xa8b5b563b263b372b263b372b832b263b372b263b372b263b372b263b372b263b372728575324210728572837563b26353828632653251322130))).map Grid.toRows)
private def box12112_23_gram205_run0 : Option (Grid 12) := box12112_23_gram205_run0Rows.map Grid.ofRows
private theorem box12112_23_gram205_run0_eq : (box12112_23_gram204_left.bind (run row12112Orientation.signs 29 0xa8b5b563b263b372b263b372b832b263b372b263b372b263b372b263b372b263b372728575324210728572837563b26353828632653251322130)) = box12112_23_gram205_run0 := by decide +kernel

private theorem box12112_23_gram205_run : box12112_23_gram204_left.bind (run row12112Orientation.signs 29 0xa8b5b563b263b372b263b372b832b263b372b263b372b263b372b263b372b263b372728575324210728572837563b26353828632653251322130) = box12112_23_gram205_run0 :=
  box12112_23_gram205_run0_eq

private def box12112_23_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram205_run0 0 0 3 6 (1088028038546) false).map Grid.toRows)
private def box12112_23_gram205_left : Option (Grid 12) := box12112_23_gram205_leftRows.map Grid.ofRows
private theorem box12112_23_gram205_left_eq : splitChild? row12112Orientation.signs box12112_23_gram205_run0 0 0 3 6 (1088028038546) false = box12112_23_gram205_left := by decide +kernel

private def box12112_23_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram205_run0 0 0 3 6 (1088028038546) true).map Grid.toRows)
private def box12112_23_gram205_right : Option (Grid 12) := box12112_23_gram205_rightRows.map Grid.ofRows
private theorem box12112_23_gram205_right_eq : splitChild? row12112Orientation.signs box12112_23_gram205_run0 0 0 3 6 (1088028038546) true = box12112_23_gram205_right := by decide +kernel

private def box12112_23_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram205_left.bind (run row12112Orientation.signs 21 0x9365a194b2639582b372917292717132928672858673a085768375635163506286327632653261326032))).map Grid.toRows)
private def box12112_23_gram206_run0 : Option (Grid 12) := box12112_23_gram206_run0Rows.map Grid.ofRows
private theorem box12112_23_gram206_run0_eq : (box12112_23_gram205_left.bind (run row12112Orientation.signs 21 0x9365a194b2639582b372917292717132928672858673a085768375635163506286327632653261326032)) = box12112_23_gram206_run0 := by decide +kernel

private theorem box12112_23_gram206_run : box12112_23_gram205_left.bind (run row12112Orientation.signs 21 0x9365a194b2639582b372917292717132928672858673a085768375635163506286327632653261326032) = box12112_23_gram206_run0 :=
  box12112_23_gram206_run0_eq

private def box12112_23_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram206_run0 0 0 2 8 (-168369394220623) false).map Grid.toRows)
private def box12112_23_gram206_left : Option (Grid 12) := box12112_23_gram206_leftRows.map Grid.ofRows
private theorem box12112_23_gram206_left_eq : splitChild? row12112Orientation.signs box12112_23_gram206_run0 0 0 2 8 (-168369394220623) false = box12112_23_gram206_left := by decide +kernel

private def box12112_23_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram206_run0 0 0 2 8 (-168369394220623) true).map Grid.toRows)
private def box12112_23_gram206_right : Option (Grid 12) := box12112_23_gram206_rightRows.map Grid.ofRows
private theorem box12112_23_gram206_right_eq : splitChild? row12112Orientation.signs box12112_23_gram206_run0 0 0 2 8 (-168369394220623) true = box12112_23_gram206_right := by decide +kernel

private def box12112_23_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram206_left.bind (run row12112Orientation.signs 12 0x51baa1b8a8b5b1a5a1949183b863516353828632b1328132))).map Grid.toRows)
private def box12112_23_gram207_run0 : Option (Grid 12) := box12112_23_gram207_run0Rows.map Grid.ofRows
private theorem box12112_23_gram207_run0_eq : (box12112_23_gram206_left.bind (run row12112Orientation.signs 12 0x51baa1b8a8b5b1a5a1949183b863516353828632b1328132)) = box12112_23_gram207_run0 := by decide +kernel

private theorem box12112_23_gram207_run : box12112_23_gram206_left.bind (run row12112Orientation.signs 12 0x51baa1b8a8b5b1a5a1949183b863516353828632b1328132) = box12112_23_gram207_run0 :=
  box12112_23_gram207_run0_eq

def box12112_23_gram207 : Tree 12 := .close 12 0x51baa1b8a8b5b1a5a1949183b863516353828632b1328132
private theorem box12112_23_gram207_checked : box12112_23_gram207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram206_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram207_run (by decide +kernel)

private def box12112_23_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram206_right.bind (run row12112Orientation.signs 28 0x51bab1a5a194b5635163b37291726532b1327132a150a0b89286a8b57285b863b5637563b2635163b0635382b0825082b37286528032a051))).map Grid.toRows)
private def box12112_23_gram208_run0 : Option (Grid 12) := box12112_23_gram208_run0Rows.map Grid.ofRows
private theorem box12112_23_gram208_run0_eq : (box12112_23_gram206_right.bind (run row12112Orientation.signs 28 0x51bab1a5a194b5635163b37291726532b1327132a150a0b89286a8b57285b863b5637563b2635163b0635382b0825082b37286528032a051)) = box12112_23_gram208_run0 := by decide +kernel

private theorem box12112_23_gram208_run : box12112_23_gram206_right.bind (run row12112Orientation.signs 28 0x51bab1a5a194b5635163b37291726532b1327132a150a0b89286a8b57285b863b5637563b2635163b0635382b0825082b37286528032a051) = box12112_23_gram208_run0 :=
  box12112_23_gram208_run0_eq

def box12112_23_gram208 : Tree 12 := .close 28 0x51bab1a5a194b5635163b37291726532b1327132a150a0b89286a8b57285b863b5637563b2635163b0635382b0825082b37286528032a051
private theorem box12112_23_gram208_checked : box12112_23_gram208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram206_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram208_run (by decide +kernel)

def box12112_23_gram206 : Tree 12 := .split 21 0x9365a194b2639582b372917292717132928672858673a085768375635163506286327632653261326032 2 8 (-168369394220623) box12112_23_gram207 box12112_23_gram208
private theorem box12112_23_gram206_checked : box12112_23_gram206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram205_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram206_run box12112_23_gram206_left_eq box12112_23_gram206_right_eq box12112_23_gram207_checked box12112_23_gram208_checked

private def box12112_23_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram205_right.bind (run row12112Orientation.signs 32 0x541054ba51bab1a4b563b372b432b13242314031a1504310a0b84296a8b5b863b563b06343b264514251a05140516450a15054baa0b8b4324251a0514051a150431054bab263b082b372b43292714251a0514051431054baa0b8a194b863b563b263b063b3729172405154ba9286a8b592658673b863b563b263b372806276327132728586737563b263b37276327285a08576837563b2635163b37250627632653261326032))).map Grid.toRows)
private def box12112_23_gram209_run0 : Option (Grid 12) := box12112_23_gram209_run0Rows.map Grid.ofRows
private theorem box12112_23_gram209_run0_eq : (box12112_23_gram205_right.bind (run row12112Orientation.signs 32 0x541054ba51bab1a4b563b372b432b13242314031a1504310a0b84296a8b5b863b563b06343b264514251a05140516450a15054baa0b8b4324251a0514051a150431054bab263b082b372b43292714251a0514051431054baa0b8a194b863b563b263b063b3729172405154ba9286a8b592658673b863b563b263b372806276327132728586737563b263b37276327285a08576837563b2635163b37250627632653261326032)) = box12112_23_gram209_run0 := by decide +kernel

private def box12112_23_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram209_run0.bind (run row12112Orientation.signs 32 0x541054ba51bab1a4b563b372b432b13242314031a1504310a0b84296a8b5b863b563b06343b264514251a05140516450a15054baa0b8b4324251a0514051a150431054bab263b082b372b43292714251a0514051431054baa0b8a194b863b563b263b063b372))).map Grid.toRows)
private def box12112_23_gram209_run32 : Option (Grid 12) := box12112_23_gram209_run32Rows.map Grid.ofRows
private theorem box12112_23_gram209_run32_eq : (box12112_23_gram209_run0.bind (run row12112Orientation.signs 32 0x541054ba51bab1a4b563b372b432b13242314031a1504310a0b84296a8b5b863b563b06343b264514251a05140516450a15054baa0b8b4324251a0514051a150431054bab263b082b372b43292714251a0514051431054baa0b8a194b863b563b263b063b372)) = box12112_23_gram209_run32 := by decide +kernel

private def box12112_23_gram209_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram209_run32.bind (run row12112Orientation.signs 19 0x541054ba51bab1a4b563b372b432b13242314031a1504310a0b84296a8b5b863b563b06343b2))).map Grid.toRows)
private def box12112_23_gram209_run64 : Option (Grid 12) := box12112_23_gram209_run64Rows.map Grid.ofRows
private theorem box12112_23_gram209_run64_eq : (box12112_23_gram209_run32.bind (run row12112Orientation.signs 19 0x541054ba51bab1a4b563b372b432b13242314031a1504310a0b84296a8b5b863b563b06343b2)) = box12112_23_gram209_run64 := by decide +kernel

private theorem box12112_23_gram209_run : box12112_23_gram205_right.bind (run row12112Orientation.signs 83 0x541054ba51bab1a4b563b372b432b13242314031a1504310a0b84296a8b5b863b563b06343b264514251a05140516450a15054baa0b8b4324251a0514051a150431054bab263b082b372b43292714251a0514051431054baa0b8a194b863b563b263b063b3729172405154ba9286a8b592658673b863b563b263b372806276327132728586737563b263b37276327285a08576837563b2635163b37250627632653261326032) = box12112_23_gram209_run64 :=
  run_from_eq row12112Orientation.signs 32 51 0x541054ba51bab1a4b563b372b432b13242314031a1504310a0b84296a8b5b863b563b06343b264514251a05140516450a15054baa0b8b4324251a0514051a150431054bab263b082b372b43292714251a0514051431054baa0b8a194b863b563b263b063b3729172405154ba9286a8b592658673b863b563b263b372806276327132728586737563b263b37276327285a08576837563b2635163b37250627632653261326032 box12112_23_gram209_run0_eq (run_from_eq row12112Orientation.signs 32 19 0x541054ba51bab1a4b563b372b432b13242314031a1504310a0b84296a8b5b863b563b06343b264514251a05140516450a15054baa0b8b4324251a0514051a150431054bab263b082b372b43292714251a0514051431054baa0b8a194b863b563b263b063b372 box12112_23_gram209_run32_eq (box12112_23_gram209_run64_eq))

def box12112_23_gram209 : Tree 12 := .close 83 0x541054ba51bab1a4b563b372b432b13242314031a1504310a0b84296a8b5b863b563b06343b264514251a05140516450a15054baa0b8b4324251a0514051a150431054bab263b082b372b43292714251a0514051431054baa0b8a194b863b563b263b063b3729172405154ba9286a8b592658673b863b563b263b372806276327132728586737563b263b37276327285a08576837563b2635163b37250627632653261326032
private theorem box12112_23_gram209_checked : box12112_23_gram209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram205_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram209_run (by decide +kernel)

def box12112_23_gram205 : Tree 12 := .split 29 0xa8b5b563b263b372b263b372b832b263b372b263b372b263b372b263b372b263b372728575324210728572837563b26353828632653251322130 3 6 (1088028038546) box12112_23_gram206 box12112_23_gram209
private theorem box12112_23_gram205_checked : box12112_23_gram205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram204_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram205_run box12112_23_gram205_left_eq box12112_23_gram205_right_eq box12112_23_gram206_checked box12112_23_gram209_checked

private def box12112_23_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram204_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram210_run0 : Option (Grid 12) := box12112_23_gram210_run0Rows.map Grid.ofRows
private theorem box12112_23_gram210_run0_eq : (box12112_23_gram204_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram210_run0 := by decide +kernel

private theorem box12112_23_gram210_run : box12112_23_gram204_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram210_run0 :=
  box12112_23_gram210_run0_eq

def box12112_23_gram210 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram210_checked : box12112_23_gram210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram204_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram210_run (by decide +kernel)

def box12112_23_gram204 : Tree 12 := .split 3 0xb173b3875082 2 3 (36767817250911) box12112_23_gram205 box12112_23_gram210
private theorem box12112_23_gram204_checked : box12112_23_gram204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram202_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram204_run box12112_23_gram204_left_eq box12112_23_gram204_right_eq box12112_23_gram205_checked box12112_23_gram210_checked

def box12112_23_gram202 : Tree 12 := .split 2 0x7683b832 2 8 (-174062497049349) box12112_23_gram203 box12112_23_gram204
private theorem box12112_23_gram202_checked : box12112_23_gram202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram201_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram202_run box12112_23_gram202_left_eq box12112_23_gram202_right_eq box12112_23_gram203_checked box12112_23_gram204_checked

private def box12112_23_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram201_right.bind (run row12112Orientation.signs 1 0x7683))).map Grid.toRows)
private def box12112_23_gram211_run0 : Option (Grid 12) := box12112_23_gram211_run0Rows.map Grid.ofRows
private theorem box12112_23_gram211_run0_eq : (box12112_23_gram201_right.bind (run row12112Orientation.signs 1 0x7683)) = box12112_23_gram211_run0 := by decide +kernel

private theorem box12112_23_gram211_run : box12112_23_gram201_right.bind (run row12112Orientation.signs 1 0x7683) = box12112_23_gram211_run0 :=
  box12112_23_gram211_run0_eq

private def box12112_23_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram211_run0 0 0 2 8 (-174062497049349) false).map Grid.toRows)
private def box12112_23_gram211_left : Option (Grid 12) := box12112_23_gram211_leftRows.map Grid.ofRows
private theorem box12112_23_gram211_left_eq : splitChild? row12112Orientation.signs box12112_23_gram211_run0 0 0 2 8 (-174062497049349) false = box12112_23_gram211_left := by decide +kernel

private def box12112_23_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram211_run0 0 0 2 8 (-174062497049349) true).map Grid.toRows)
private def box12112_23_gram211_right : Option (Grid 12) := box12112_23_gram211_rightRows.map Grid.ofRows
private theorem box12112_23_gram211_right_eq : splitChild? row12112Orientation.signs box12112_23_gram211_run0 0 0 2 8 (-174062497049349) true = box12112_23_gram211_right := by decide +kernel

private def box12112_23_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram211_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_23_gram212_run0 : Option (Grid 12) := box12112_23_gram212_run0Rows.map Grid.ofRows
private theorem box12112_23_gram212_run0_eq : (box12112_23_gram211_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_23_gram212_run0 := by decide +kernel

private theorem box12112_23_gram212_run : box12112_23_gram211_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_23_gram212_run0 :=
  box12112_23_gram212_run0_eq

def box12112_23_gram212 : Tree 12 := .close 1 0x8120
private theorem box12112_23_gram212_checked : box12112_23_gram212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram211_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram212_run (by decide +kernel)

private def box12112_23_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram211_right.bind (run row12112Orientation.signs 1 0x5082))).map Grid.toRows)
private def box12112_23_gram213_run0 : Option (Grid 12) := box12112_23_gram213_run0Rows.map Grid.ofRows
private theorem box12112_23_gram213_run0_eq : (box12112_23_gram211_right.bind (run row12112Orientation.signs 1 0x5082)) = box12112_23_gram213_run0 := by decide +kernel

private theorem box12112_23_gram213_run : box12112_23_gram211_right.bind (run row12112Orientation.signs 1 0x5082) = box12112_23_gram213_run0 :=
  box12112_23_gram213_run0_eq

private def box12112_23_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram213_run0 0 0 2 3 (36767817250911) false).map Grid.toRows)
private def box12112_23_gram213_left : Option (Grid 12) := box12112_23_gram213_leftRows.map Grid.ofRows
private theorem box12112_23_gram213_left_eq : splitChild? row12112Orientation.signs box12112_23_gram213_run0 0 0 2 3 (36767817250911) false = box12112_23_gram213_left := by decide +kernel

private def box12112_23_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram213_run0 0 0 2 3 (36767817250911) true).map Grid.toRows)
private def box12112_23_gram213_right : Option (Grid 12) := box12112_23_gram213_rightRows.map Grid.ofRows
private theorem box12112_23_gram213_right_eq : splitChild? row12112Orientation.signs box12112_23_gram213_run0 0 0 2 3 (36767817250911) true = box12112_23_gram213_right := by decide +kernel

private def box12112_23_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram213_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372728575324210728572837563b26353828632653251322130))).map Grid.toRows)
private def box12112_23_gram214_run0 : Option (Grid 12) := box12112_23_gram214_run0Rows.map Grid.ofRows
private theorem box12112_23_gram214_run0_eq : (box12112_23_gram213_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372728575324210728572837563b26353828632653251322130)) = box12112_23_gram214_run0 := by decide +kernel

private theorem box12112_23_gram214_run : box12112_23_gram213_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372728575324210728572837563b26353828632653251322130) = box12112_23_gram214_run0 :=
  box12112_23_gram214_run0_eq

private def box12112_23_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram214_run0 0 0 3 6 (12924204380441) false).map Grid.toRows)
private def box12112_23_gram214_left : Option (Grid 12) := box12112_23_gram214_leftRows.map Grid.ofRows
private theorem box12112_23_gram214_left_eq : splitChild? row12112Orientation.signs box12112_23_gram214_run0 0 0 3 6 (12924204380441) false = box12112_23_gram214_left := by decide +kernel

private def box12112_23_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram214_run0 0 0 3 6 (12924204380441) true).map Grid.toRows)
private def box12112_23_gram214_right : Option (Grid 12) := box12112_23_gram214_rightRows.map Grid.ofRows
private theorem box12112_23_gram214_right_eq : splitChild? row12112Orientation.signs box12112_23_gram214_run0 0 0 3 6 (12924204380441) true = box12112_23_gram214_right := by decide +kernel

private def box12112_23_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram214_left.bind (run row12112Orientation.signs 32 0x81969174816374b29172b43274327431423143104296b26343b2b432713264514251405154ba928672859265b5637563b4324310b3724251405154ba9586728576838673b5637563b2635163b37250628632763265326132))).map Grid.toRows)
private def box12112_23_gram215_run0 : Option (Grid 12) := box12112_23_gram215_run0Rows.map Grid.ofRows
private theorem box12112_23_gram215_run0_eq : (box12112_23_gram214_left.bind (run row12112Orientation.signs 32 0x81969174816374b29172b43274327431423143104296b26343b2b432713264514251405154ba928672859265b5637563b4324310b3724251405154ba9586728576838673b5637563b2635163b37250628632763265326132)) = box12112_23_gram215_run0 := by decide +kernel

private def box12112_23_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram215_run0.bind (run row12112Orientation.signs 12 0x81969174816374b29172b43274327431423143104296b263))).map Grid.toRows)
private def box12112_23_gram215_run32 : Option (Grid 12) := box12112_23_gram215_run32Rows.map Grid.ofRows
private theorem box12112_23_gram215_run32_eq : (box12112_23_gram215_run0.bind (run row12112Orientation.signs 12 0x81969174816374b29172b43274327431423143104296b263)) = box12112_23_gram215_run32 := by decide +kernel

private theorem box12112_23_gram215_run : box12112_23_gram214_left.bind (run row12112Orientation.signs 44 0x81969174816374b29172b43274327431423143104296b26343b2b432713264514251405154ba928672859265b5637563b4324310b3724251405154ba9586728576838673b5637563b2635163b37250628632763265326132) = box12112_23_gram215_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x81969174816374b29172b43274327431423143104296b26343b2b432713264514251405154ba928672859265b5637563b4324310b3724251405154ba9586728576838673b5637563b2635163b37250628632763265326132 box12112_23_gram215_run0_eq (box12112_23_gram215_run32_eq)

def box12112_23_gram215 : Tree 12 := .close 44 0x81969174816374b29172b43274327431423143104296b26343b2b432713264514251405154ba928672859265b5637563b4324310b3724251405154ba9586728576838673b5637563b2635163b37250628632763265326132
private theorem box12112_23_gram215_checked : box12112_23_gram215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram214_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram215_run (by decide +kernel)

private def box12112_23_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram214_right.bind (run row12112Orientation.signs 32 0x81966194917474b2b43274327431423143104296926543b2b372917264514251405154bab432713242514310405154ba958692868673b563b26381635163b37250628652763265326132))).map Grid.toRows)
private def box12112_23_gram216_run0 : Option (Grid 12) := box12112_23_gram216_run0Rows.map Grid.ofRows
private theorem box12112_23_gram216_run0_eq : (box12112_23_gram214_right.bind (run row12112Orientation.signs 32 0x81966194917474b2b43274327431423143104296926543b2b372917264514251405154bab432713242514310405154ba958692868673b563b26381635163b37250628652763265326132)) = box12112_23_gram216_run0 := by decide +kernel

private def box12112_23_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram216_run0.bind (run row12112Orientation.signs 5 0x81966194917474b2b432))).map Grid.toRows)
private def box12112_23_gram216_run32 : Option (Grid 12) := box12112_23_gram216_run32Rows.map Grid.ofRows
private theorem box12112_23_gram216_run32_eq : (box12112_23_gram216_run0.bind (run row12112Orientation.signs 5 0x81966194917474b2b432)) = box12112_23_gram216_run32 := by decide +kernel

private theorem box12112_23_gram216_run : box12112_23_gram214_right.bind (run row12112Orientation.signs 37 0x81966194917474b2b43274327431423143104296926543b2b372917264514251405154bab432713242514310405154ba958692868673b563b26381635163b37250628652763265326132) = box12112_23_gram216_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x81966194917474b2b43274327431423143104296926543b2b372917264514251405154bab432713242514310405154ba958692868673b563b26381635163b37250628652763265326132 box12112_23_gram216_run0_eq (box12112_23_gram216_run32_eq)

def box12112_23_gram216 : Tree 12 := .close 37 0x81966194917474b2b43274327431423143104296926543b2b372917264514251405154bab432713242514310405154ba958692868673b563b26381635163b37250628652763265326132
private theorem box12112_23_gram216_checked : box12112_23_gram216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram214_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram216_run (by decide +kernel)

def box12112_23_gram214 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b372728575324210728572837563b26353828632653251322130 3 6 (12924204380441) box12112_23_gram215 box12112_23_gram216
private theorem box12112_23_gram214_checked : box12112_23_gram214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram213_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram214_run box12112_23_gram214_left_eq box12112_23_gram214_right_eq box12112_23_gram215_checked box12112_23_gram216_checked

private def box12112_23_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram213_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram217_run0 : Option (Grid 12) := box12112_23_gram217_run0Rows.map Grid.ofRows
private theorem box12112_23_gram217_run0_eq : (box12112_23_gram213_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram217_run0 := by decide +kernel

private theorem box12112_23_gram217_run : box12112_23_gram213_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram217_run0 :=
  box12112_23_gram217_run0_eq

def box12112_23_gram217 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram217_checked : box12112_23_gram217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram213_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram217_run (by decide +kernel)

def box12112_23_gram213 : Tree 12 := .split 1 0x5082 2 3 (36767817250911) box12112_23_gram214 box12112_23_gram217
private theorem box12112_23_gram213_checked : box12112_23_gram213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram211_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram213_run box12112_23_gram213_left_eq box12112_23_gram213_right_eq box12112_23_gram214_checked box12112_23_gram217_checked

def box12112_23_gram211 : Tree 12 := .split 1 0x7683 2 8 (-174062497049349) box12112_23_gram212 box12112_23_gram213
private theorem box12112_23_gram211_checked : box12112_23_gram211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram201_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram211_run box12112_23_gram211_left_eq box12112_23_gram211_right_eq box12112_23_gram212_checked box12112_23_gram213_checked

def box12112_23_gram201 : Tree 12 := .split 0 0x0 3 6 (7006116209494) box12112_23_gram202 box12112_23_gram211
private theorem box12112_23_gram201_checked : box12112_23_gram201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram200_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram201_run box12112_23_gram201_left_eq box12112_23_gram201_right_eq box12112_23_gram202_checked box12112_23_gram211_checked

private def box12112_23_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram200_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram218_run0 : Option (Grid 12) := box12112_23_gram218_run0Rows.map Grid.ofRows
private theorem box12112_23_gram218_run0_eq : (box12112_23_gram200_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram218_run0 := by decide +kernel

private theorem box12112_23_gram218_run : box12112_23_gram200_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram218_run0 :=
  box12112_23_gram218_run0_eq

def box12112_23_gram218 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram218_checked : box12112_23_gram218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram200_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram218_run (by decide +kernel)

def box12112_23_gram200 : Tree 12 := .split 0 0x0 2 3 (47493810999361) box12112_23_gram201 box12112_23_gram218
private theorem box12112_23_gram200_checked : box12112_23_gram200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram198_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram200_run box12112_23_gram200_left_eq box12112_23_gram200_right_eq box12112_23_gram201_checked box12112_23_gram218_checked

def box12112_23_gram198 : Tree 12 := .split 0 0x0 2 8 (-185448702706802) box12112_23_gram199 box12112_23_gram200
theorem box12112_23_gram198_checked : box12112_23_gram198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram172_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram198_run box12112_23_gram198_left_eq box12112_23_gram198_right_eq box12112_23_gram199_checked box12112_23_gram200_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

/-! # Gram checks for row 12112 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_21_gram194_run : box12112_21_gram166_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram166_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram166_right

private def box12112_21_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram166_right 0 0 2 8 (-184989043624473) false).map Grid.toRows)
private def box12112_21_gram194_left : Option (Grid 12) := box12112_21_gram194_leftRows.map Grid.ofRows
private theorem box12112_21_gram194_left_eq : splitChild? row12112Orientation.signs box12112_21_gram166_right 0 0 2 8 (-184989043624473) false = box12112_21_gram194_left := by decide +kernel

private def box12112_21_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram166_right 0 0 2 8 (-184989043624473) true).map Grid.toRows)
private def box12112_21_gram194_right : Option (Grid 12) := box12112_21_gram194_rightRows.map Grid.ofRows
private theorem box12112_21_gram194_right_eq : splitChild? row12112Orientation.signs box12112_21_gram166_right 0 0 2 8 (-184989043624473) true = box12112_21_gram194_right := by decide +kernel

private def box12112_21_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram194_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_21_gram195_run0 : Option (Grid 12) := box12112_21_gram195_run0Rows.map Grid.ofRows
private theorem box12112_21_gram195_run0_eq : (box12112_21_gram194_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_21_gram195_run0 := by decide +kernel

private theorem box12112_21_gram195_run : box12112_21_gram194_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_21_gram195_run0 :=
  box12112_21_gram195_run0_eq

def box12112_21_gram195 : Tree 12 := .close 1 0x8120
private theorem box12112_21_gram195_checked : box12112_21_gram195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram194_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram195_run (by decide +kernel)

private theorem box12112_21_gram196_run : box12112_21_gram194_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram194_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram194_right

private def box12112_21_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram194_right 0 0 2 3 (47548255356798) false).map Grid.toRows)
private def box12112_21_gram196_left : Option (Grid 12) := box12112_21_gram196_leftRows.map Grid.ofRows
private theorem box12112_21_gram196_left_eq : splitChild? row12112Orientation.signs box12112_21_gram194_right 0 0 2 3 (47548255356798) false = box12112_21_gram196_left := by decide +kernel

private def box12112_21_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram194_right 0 0 2 3 (47548255356798) true).map Grid.toRows)
private def box12112_21_gram196_right : Option (Grid 12) := box12112_21_gram196_rightRows.map Grid.ofRows
private theorem box12112_21_gram196_right_eq : splitChild? row12112Orientation.signs box12112_21_gram194_right 0 0 2 3 (47548255356798) true = box12112_21_gram196_right := by decide +kernel

private theorem box12112_21_gram197_run : box12112_21_gram196_left.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram196_left :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram196_left

private def box12112_21_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram196_left 0 0 3 6 (6139022941609) false).map Grid.toRows)
private def box12112_21_gram197_left : Option (Grid 12) := box12112_21_gram197_leftRows.map Grid.ofRows
private theorem box12112_21_gram197_left_eq : splitChild? row12112Orientation.signs box12112_21_gram196_left 0 0 3 6 (6139022941609) false = box12112_21_gram197_left := by decide +kernel

private def box12112_21_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram196_left 0 0 3 6 (6139022941609) true).map Grid.toRows)
private def box12112_21_gram197_right : Option (Grid 12) := box12112_21_gram197_rightRows.map Grid.ofRows
private theorem box12112_21_gram197_right_eq : splitChild? row12112Orientation.signs box12112_21_gram196_left 0 0 3 6 (6139022941609) true = box12112_21_gram197_right := by decide +kernel

private def box12112_21_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram197_left.bind (run row12112Orientation.signs 2 0x76838632))).map Grid.toRows)
private def box12112_21_gram198_run0 : Option (Grid 12) := box12112_21_gram198_run0Rows.map Grid.ofRows
private theorem box12112_21_gram198_run0_eq : (box12112_21_gram197_left.bind (run row12112Orientation.signs 2 0x76838632)) = box12112_21_gram198_run0 := by decide +kernel

private theorem box12112_21_gram198_run : box12112_21_gram197_left.bind (run row12112Orientation.signs 2 0x76838632) = box12112_21_gram198_run0 :=
  box12112_21_gram198_run0_eq

private def box12112_21_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram198_run0 0 0 2 8 (-173557726379322) false).map Grid.toRows)
private def box12112_21_gram198_left : Option (Grid 12) := box12112_21_gram198_leftRows.map Grid.ofRows
private theorem box12112_21_gram198_left_eq : splitChild? row12112Orientation.signs box12112_21_gram198_run0 0 0 2 8 (-173557726379322) false = box12112_21_gram198_left := by decide +kernel

private def box12112_21_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram198_run0 0 0 2 8 (-173557726379322) true).map Grid.toRows)
private def box12112_21_gram198_right : Option (Grid 12) := box12112_21_gram198_rightRows.map Grid.ofRows
private theorem box12112_21_gram198_right_eq : splitChild? row12112Orientation.signs box12112_21_gram198_run0 0 0 2 8 (-173557726379322) true = box12112_21_gram198_right := by decide +kernel

private def box12112_21_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram198_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_21_gram199_run0 : Option (Grid 12) := box12112_21_gram199_run0Rows.map Grid.ofRows
private theorem box12112_21_gram199_run0_eq : (box12112_21_gram198_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_21_gram199_run0 := by decide +kernel

private theorem box12112_21_gram199_run : box12112_21_gram198_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_21_gram199_run0 :=
  box12112_21_gram199_run0_eq

def box12112_21_gram199 : Tree 12 := .close 1 0x8120
private theorem box12112_21_gram199_checked : box12112_21_gram199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram198_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram199_run (by decide +kernel)

private def box12112_21_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram198_right.bind (run row12112Orientation.signs 4 0xb173b387b8635082))).map Grid.toRows)
private def box12112_21_gram200_run0 : Option (Grid 12) := box12112_21_gram200_run0Rows.map Grid.ofRows
private theorem box12112_21_gram200_run0_eq : (box12112_21_gram198_right.bind (run row12112Orientation.signs 4 0xb173b387b8635082)) = box12112_21_gram200_run0 := by decide +kernel

private theorem box12112_21_gram200_run : box12112_21_gram198_right.bind (run row12112Orientation.signs 4 0xb173b387b8635082) = box12112_21_gram200_run0 :=
  box12112_21_gram200_run0_eq

private def box12112_21_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram200_run0 0 0 2 3 (36249428774579) false).map Grid.toRows)
private def box12112_21_gram200_left : Option (Grid 12) := box12112_21_gram200_leftRows.map Grid.ofRows
private theorem box12112_21_gram200_left_eq : splitChild? row12112Orientation.signs box12112_21_gram200_run0 0 0 2 3 (36249428774579) false = box12112_21_gram200_left := by decide +kernel

private def box12112_21_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram200_run0 0 0 2 3 (36249428774579) true).map Grid.toRows)
private def box12112_21_gram200_right : Option (Grid 12) := box12112_21_gram200_rightRows.map Grid.ofRows
private theorem box12112_21_gram200_right_eq : splitChild? row12112Orientation.signs box12112_21_gram200_run0 0 0 2 3 (36249428774579) true = box12112_21_gram200_right := by decide +kernel

private def box12112_21_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram200_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b3724210728572837563b26353828632653251322130))).map Grid.toRows)
private def box12112_21_gram201_run0 : Option (Grid 12) := box12112_21_gram201_run0Rows.map Grid.ofRows
private theorem box12112_21_gram201_run0_eq : (box12112_21_gram200_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b3724210728572837563b26353828632653251322130)) = box12112_21_gram201_run0 := by decide +kernel

private theorem box12112_21_gram201_run : box12112_21_gram200_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b3724210728572837563b26353828632653251322130) = box12112_21_gram201_run0 :=
  box12112_21_gram201_run0_eq

private def box12112_21_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram201_run0 0 0 3 6 (206297789457) false).map Grid.toRows)
private def box12112_21_gram201_left : Option (Grid 12) := box12112_21_gram201_leftRows.map Grid.ofRows
private theorem box12112_21_gram201_left_eq : splitChild? row12112Orientation.signs box12112_21_gram201_run0 0 0 3 6 (206297789457) false = box12112_21_gram201_left := by decide +kernel

private def box12112_21_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram201_run0 0 0 3 6 (206297789457) true).map Grid.toRows)
private def box12112_21_gram201_right : Option (Grid 12) := box12112_21_gram201_rightRows.map Grid.ofRows
private theorem box12112_21_gram201_right_eq : splitChild? row12112Orientation.signs box12112_21_gram201_run0 0 0 3 6 (206297789457) true = box12112_21_gram201_right := by decide +kernel

private def box12112_21_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram201_left.bind (run row12112Orientation.signs 26 0xb26393659582b37292719286a2857285867375639172763271329286a8b5728576838673b863b5637563b3728632763265326132))).map Grid.toRows)
private def box12112_21_gram202_run0 : Option (Grid 12) := box12112_21_gram202_run0Rows.map Grid.ofRows
private theorem box12112_21_gram202_run0_eq : (box12112_21_gram201_left.bind (run row12112Orientation.signs 26 0xb26393659582b37292719286a2857285867375639172763271329286a8b5728576838673b863b5637563b3728632763265326132)) = box12112_21_gram202_run0 := by decide +kernel

private theorem box12112_21_gram202_run : box12112_21_gram201_left.bind (run row12112Orientation.signs 26 0xb26393659582b37292719286a2857285867375639172763271329286a8b5728576838673b863b5637563b3728632763265326132) = box12112_21_gram202_run0 :=
  box12112_21_gram202_run0_eq

private def box12112_21_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram202_run0 0 0 2 8 (-167842067756747) false).map Grid.toRows)
private def box12112_21_gram202_left : Option (Grid 12) := box12112_21_gram202_leftRows.map Grid.ofRows
private theorem box12112_21_gram202_left_eq : splitChild? row12112Orientation.signs box12112_21_gram202_run0 0 0 2 8 (-167842067756747) false = box12112_21_gram202_left := by decide +kernel

private def box12112_21_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram202_run0 0 0 2 8 (-167842067756747) true).map Grid.toRows)
private def box12112_21_gram202_right : Option (Grid 12) := box12112_21_gram202_rightRows.map Grid.ofRows
private theorem box12112_21_gram202_right_eq : splitChild? row12112Orientation.signs box12112_21_gram202_run0 0 0 2 8 (-167842067756747) true = box12112_21_gram202_right := by decide +kernel

private def box12112_21_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram202_left.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5a1949183b863b5638163516365825382b372a1728632b132))).map Grid.toRows)
private def box12112_21_gram203_run0 : Option (Grid 12) := box12112_21_gram203_run0Rows.map Grid.ofRows
private theorem box12112_21_gram203_run0_eq : (box12112_21_gram202_left.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5a1949183b863b5638163516365825382b372a1728632b132)) = box12112_21_gram203_run0 := by decide +kernel

private theorem box12112_21_gram203_run : box12112_21_gram202_left.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5a1949183b863b5638163516365825382b372a1728632b132) = box12112_21_gram203_run0 :=
  box12112_21_gram203_run0_eq

def box12112_21_gram203 : Tree 12 := .close 16 0x51baa1b8a8b5b1a5a1949183b863b5638163516365825382b372a1728632b132
private theorem box12112_21_gram203_checked : box12112_21_gram203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram202_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram203_run (by decide +kernel)

private def box12112_21_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram202_right.bind (run row12112Orientation.signs 21 0xb1a5b563b372b13251bab1a5a194b563b2635163b372a17291726532b1327132928672855382b3728652))).map Grid.toRows)
private def box12112_21_gram204_run0 : Option (Grid 12) := box12112_21_gram204_run0Rows.map Grid.ofRows
private theorem box12112_21_gram204_run0_eq : (box12112_21_gram202_right.bind (run row12112Orientation.signs 21 0xb1a5b563b372b13251bab1a5a194b563b2635163b372a17291726532b1327132928672855382b3728652)) = box12112_21_gram204_run0 := by decide +kernel

private theorem box12112_21_gram204_run : box12112_21_gram202_right.bind (run row12112Orientation.signs 21 0xb1a5b563b372b13251bab1a5a194b563b2635163b372a17291726532b1327132928672855382b3728652) = box12112_21_gram204_run0 :=
  box12112_21_gram204_run0_eq

def box12112_21_gram204 : Tree 12 := .close 21 0xb1a5b563b372b13251bab1a5a194b563b2635163b372a17291726532b1327132928672855382b3728652
private theorem box12112_21_gram204_checked : box12112_21_gram204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram202_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram204_run (by decide +kernel)

def box12112_21_gram202 : Tree 12 := .split 26 0xb26393659582b37292719286a2857285867375639172763271329286a8b5728576838673b863b5637563b3728632763265326132 2 8 (-167842067756747) box12112_21_gram203 box12112_21_gram204
private theorem box12112_21_gram202_checked : box12112_21_gram202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram201_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram202_run box12112_21_gram202_left_eq box12112_21_gram202_right_eq box12112_21_gram203_checked box12112_21_gram204_checked

private def box12112_21_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram201_right.bind (run row12112Orientation.signs 32 0x6194917474b2b43274326432743142314310429643b2b372b43292716451425140516450431054bab263b3729172b432713242514051431054bab43242514051431054ba92868673b563b263b3727632405154ba7285b5637563b2635163b372728576837563b263b37250627632653261326032))).map Grid.toRows)
private def box12112_21_gram205_run0 : Option (Grid 12) := box12112_21_gram205_run0Rows.map Grid.ofRows
private theorem box12112_21_gram205_run0_eq : (box12112_21_gram201_right.bind (run row12112Orientation.signs 32 0x6194917474b2b43274326432743142314310429643b2b372b43292716451425140516450431054bab263b3729172b432713242514051431054bab43242514051431054ba92868673b563b263b3727632405154ba7285b5637563b2635163b372728576837563b263b37250627632653261326032)) = box12112_21_gram205_run0 := by decide +kernel

private def box12112_21_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram205_run0.bind (run row12112Orientation.signs 26 0x6194917474b2b43274326432743142314310429643b2b372b43292716451425140516450431054bab263b3729172b43271324251))).map Grid.toRows)
private def box12112_21_gram205_run32 : Option (Grid 12) := box12112_21_gram205_run32Rows.map Grid.ofRows
private theorem box12112_21_gram205_run32_eq : (box12112_21_gram205_run0.bind (run row12112Orientation.signs 26 0x6194917474b2b43274326432743142314310429643b2b372b43292716451425140516450431054bab263b3729172b43271324251)) = box12112_21_gram205_run32 := by decide +kernel

private theorem box12112_21_gram205_run : box12112_21_gram201_right.bind (run row12112Orientation.signs 58 0x6194917474b2b43274326432743142314310429643b2b372b43292716451425140516450431054bab263b3729172b432713242514051431054bab43242514051431054ba92868673b563b263b3727632405154ba7285b5637563b2635163b372728576837563b263b37250627632653261326032) = box12112_21_gram205_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0x6194917474b2b43274326432743142314310429643b2b372b43292716451425140516450431054bab263b3729172b432713242514051431054bab43242514051431054ba92868673b563b263b3727632405154ba7285b5637563b2635163b372728576837563b263b37250627632653261326032 box12112_21_gram205_run0_eq (box12112_21_gram205_run32_eq)

def box12112_21_gram205 : Tree 12 := .close 58 0x6194917474b2b43274326432743142314310429643b2b372b43292716451425140516450431054bab263b3729172b432713242514051431054bab43242514051431054ba92868673b563b263b3727632405154ba7285b5637563b2635163b372728576837563b263b37250627632653261326032
private theorem box12112_21_gram205_checked : box12112_21_gram205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram201_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram205_run (by decide +kernel)

def box12112_21_gram201 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b372b263b3724210728572837563b26353828632653251322130 3 6 (206297789457) box12112_21_gram202 box12112_21_gram205
private theorem box12112_21_gram201_checked : box12112_21_gram201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram200_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram201_run box12112_21_gram201_left_eq box12112_21_gram201_right_eq box12112_21_gram202_checked box12112_21_gram205_checked

private def box12112_21_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram200_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram206_run0 : Option (Grid 12) := box12112_21_gram206_run0Rows.map Grid.ofRows
private theorem box12112_21_gram206_run0_eq : (box12112_21_gram200_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram206_run0 := by decide +kernel

private theorem box12112_21_gram206_run : box12112_21_gram200_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram206_run0 :=
  box12112_21_gram206_run0_eq

def box12112_21_gram206 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram206_checked : box12112_21_gram206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram200_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram206_run (by decide +kernel)

def box12112_21_gram200 : Tree 12 := .split 4 0xb173b387b8635082 2 3 (36249428774579) box12112_21_gram201 box12112_21_gram206
private theorem box12112_21_gram200_checked : box12112_21_gram200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram198_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram200_run box12112_21_gram200_left_eq box12112_21_gram200_right_eq box12112_21_gram201_checked box12112_21_gram206_checked

def box12112_21_gram198 : Tree 12 := .split 2 0x76838632 2 8 (-173557726379322) box12112_21_gram199 box12112_21_gram200
private theorem box12112_21_gram198_checked : box12112_21_gram198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram197_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram198_run box12112_21_gram198_left_eq box12112_21_gram198_right_eq box12112_21_gram199_checked box12112_21_gram200_checked

private def box12112_21_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram197_right.bind (run row12112Orientation.signs 1 0x7683))).map Grid.toRows)
private def box12112_21_gram207_run0 : Option (Grid 12) := box12112_21_gram207_run0Rows.map Grid.ofRows
private theorem box12112_21_gram207_run0_eq : (box12112_21_gram197_right.bind (run row12112Orientation.signs 1 0x7683)) = box12112_21_gram207_run0 := by decide +kernel

private theorem box12112_21_gram207_run : box12112_21_gram197_right.bind (run row12112Orientation.signs 1 0x7683) = box12112_21_gram207_run0 :=
  box12112_21_gram207_run0_eq

private def box12112_21_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram207_run0 0 0 2 8 (-173557726379322) false).map Grid.toRows)
private def box12112_21_gram207_left : Option (Grid 12) := box12112_21_gram207_leftRows.map Grid.ofRows
private theorem box12112_21_gram207_left_eq : splitChild? row12112Orientation.signs box12112_21_gram207_run0 0 0 2 8 (-173557726379322) false = box12112_21_gram207_left := by decide +kernel

private def box12112_21_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram207_run0 0 0 2 8 (-173557726379322) true).map Grid.toRows)
private def box12112_21_gram207_right : Option (Grid 12) := box12112_21_gram207_rightRows.map Grid.ofRows
private theorem box12112_21_gram207_right_eq : splitChild? row12112Orientation.signs box12112_21_gram207_run0 0 0 2 8 (-173557726379322) true = box12112_21_gram207_right := by decide +kernel

private def box12112_21_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram207_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_21_gram208_run0 : Option (Grid 12) := box12112_21_gram208_run0Rows.map Grid.ofRows
private theorem box12112_21_gram208_run0_eq : (box12112_21_gram207_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_21_gram208_run0 := by decide +kernel

private theorem box12112_21_gram208_run : box12112_21_gram207_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_21_gram208_run0 :=
  box12112_21_gram208_run0_eq

def box12112_21_gram208 : Tree 12 := .close 1 0x8120
private theorem box12112_21_gram208_checked : box12112_21_gram208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram207_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram208_run (by decide +kernel)

private def box12112_21_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram207_right.bind (run row12112Orientation.signs 1 0x5082))).map Grid.toRows)
private def box12112_21_gram209_run0 : Option (Grid 12) := box12112_21_gram209_run0Rows.map Grid.ofRows
private theorem box12112_21_gram209_run0_eq : (box12112_21_gram207_right.bind (run row12112Orientation.signs 1 0x5082)) = box12112_21_gram209_run0 := by decide +kernel

private theorem box12112_21_gram209_run : box12112_21_gram207_right.bind (run row12112Orientation.signs 1 0x5082) = box12112_21_gram209_run0 :=
  box12112_21_gram209_run0_eq

private def box12112_21_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram209_run0 0 0 2 3 (36249428774579) false).map Grid.toRows)
private def box12112_21_gram209_left : Option (Grid 12) := box12112_21_gram209_leftRows.map Grid.ofRows
private theorem box12112_21_gram209_left_eq : splitChild? row12112Orientation.signs box12112_21_gram209_run0 0 0 2 3 (36249428774579) false = box12112_21_gram209_left := by decide +kernel

private def box12112_21_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram209_run0 0 0 2 3 (36249428774579) true).map Grid.toRows)
private def box12112_21_gram209_right : Option (Grid 12) := box12112_21_gram209_rightRows.map Grid.ofRows
private theorem box12112_21_gram209_right_eq : splitChild? row12112Orientation.signs box12112_21_gram209_run0 0 0 2 3 (36249428774579) true = box12112_21_gram209_right := by decide +kernel

private def box12112_21_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram209_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372728575324210728572837563b26353828632653251322130))).map Grid.toRows)
private def box12112_21_gram210_run0 : Option (Grid 12) := box12112_21_gram210_run0Rows.map Grid.ofRows
private theorem box12112_21_gram210_run0_eq : (box12112_21_gram209_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372728575324210728572837563b26353828632653251322130)) = box12112_21_gram210_run0 := by decide +kernel

private theorem box12112_21_gram210_run : box12112_21_gram209_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372728575324210728572837563b26353828632653251322130) = box12112_21_gram210_run0 :=
  box12112_21_gram210_run0_eq

private def box12112_21_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram210_run0 0 0 3 6 (12071748093761) false).map Grid.toRows)
private def box12112_21_gram210_left : Option (Grid 12) := box12112_21_gram210_leftRows.map Grid.ofRows
private theorem box12112_21_gram210_left_eq : splitChild? row12112Orientation.signs box12112_21_gram210_run0 0 0 3 6 (12071748093761) false = box12112_21_gram210_left := by decide +kernel

private def box12112_21_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram210_run0 0 0 3 6 (12071748093761) true).map Grid.toRows)
private def box12112_21_gram210_right : Option (Grid 12) := box12112_21_gram210_rightRows.map Grid.ofRows
private theorem box12112_21_gram210_right_eq : splitChild? row12112Orientation.signs box12112_21_gram210_run0 0 0 3 6 (12071748093761) true = box12112_21_gram210_right := by decide +kernel

private def box12112_21_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram210_left.bind (run row12112Orientation.signs 32 0x8196917474b2b43274327431423143104296928692658673b26343b2b372917276326532b43271326451425140516450431054ba9586b43242514051431054ba72858673b5637563b26381635163b3727632405154ba53869286728576838673b5637563b2635163b372506286327632653261326032))).map Grid.toRows)
private def box12112_21_gram211_run0 : Option (Grid 12) := box12112_21_gram211_run0Rows.map Grid.ofRows
private theorem box12112_21_gram211_run0_eq : (box12112_21_gram210_left.bind (run row12112Orientation.signs 32 0x8196917474b2b43274327431423143104296928692658673b26343b2b372917276326532b43271326451425140516450431054ba9586b43242514051431054ba72858673b5637563b26381635163b3727632405154ba53869286728576838673b5637563b2635163b372506286327632653261326032)) = box12112_21_gram211_run0 := by decide +kernel

private def box12112_21_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram211_run0.bind (run row12112Orientation.signs 27 0x8196917474b2b43274327431423143104296928692658673b26343b2b372917276326532b43271326451425140516450431054ba9586))).map Grid.toRows)
private def box12112_21_gram211_run32 : Option (Grid 12) := box12112_21_gram211_run32Rows.map Grid.ofRows
private theorem box12112_21_gram211_run32_eq : (box12112_21_gram211_run0.bind (run row12112Orientation.signs 27 0x8196917474b2b43274327431423143104296928692658673b26343b2b372917276326532b43271326451425140516450431054ba9586)) = box12112_21_gram211_run32 := by decide +kernel

private theorem box12112_21_gram211_run : box12112_21_gram210_left.bind (run row12112Orientation.signs 59 0x8196917474b2b43274327431423143104296928692658673b26343b2b372917276326532b43271326451425140516450431054ba9586b43242514051431054ba72858673b5637563b26381635163b3727632405154ba53869286728576838673b5637563b2635163b372506286327632653261326032) = box12112_21_gram211_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0x8196917474b2b43274327431423143104296928692658673b26343b2b372917276326532b43271326451425140516450431054ba9586b43242514051431054ba72858673b5637563b26381635163b3727632405154ba53869286728576838673b5637563b2635163b372506286327632653261326032 box12112_21_gram211_run0_eq (box12112_21_gram211_run32_eq)

def box12112_21_gram211 : Tree 12 := .close 59 0x8196917474b2b43274327431423143104296928692658673b26343b2b372917276326532b43271326451425140516450431054ba9586b43242514051431054ba72858673b5637563b26381635163b3727632405154ba53869286728576838673b5637563b2635163b372506286327632653261326032
private theorem box12112_21_gram211_checked : box12112_21_gram211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram210_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram211_run (by decide +kernel)

private def box12112_21_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram210_right.bind (run row12112Orientation.signs 32 0x81966194917474b29172b4327432743142314310429692867285926586737563b263816343b2b372b432713264514251405154ba9586516376326532b432431053864251405154ba72858673b5637563b2635163b3725062763265326132))).map Grid.toRows)
private def box12112_21_gram212_run0 : Option (Grid 12) := box12112_21_gram212_run0Rows.map Grid.ofRows
private theorem box12112_21_gram212_run0_eq : (box12112_21_gram210_right.bind (run row12112Orientation.signs 32 0x81966194917474b29172b4327432743142314310429692867285926586737563b263816343b2b372b432713264514251405154ba9586516376326532b432431053864251405154ba72858673b5637563b2635163b3725062763265326132)) = box12112_21_gram212_run0 := by decide +kernel

private def box12112_21_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram212_run0.bind (run row12112Orientation.signs 15 0x81966194917474b29172b432743274314231431042969286728592658673))).map Grid.toRows)
private def box12112_21_gram212_run32 : Option (Grid 12) := box12112_21_gram212_run32Rows.map Grid.ofRows
private theorem box12112_21_gram212_run32_eq : (box12112_21_gram212_run0.bind (run row12112Orientation.signs 15 0x81966194917474b29172b432743274314231431042969286728592658673)) = box12112_21_gram212_run32 := by decide +kernel

private theorem box12112_21_gram212_run : box12112_21_gram210_right.bind (run row12112Orientation.signs 47 0x81966194917474b29172b4327432743142314310429692867285926586737563b263816343b2b372b432713264514251405154ba9586516376326532b432431053864251405154ba72858673b5637563b2635163b3725062763265326132) = box12112_21_gram212_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x81966194917474b29172b4327432743142314310429692867285926586737563b263816343b2b372b432713264514251405154ba9586516376326532b432431053864251405154ba72858673b5637563b2635163b3725062763265326132 box12112_21_gram212_run0_eq (box12112_21_gram212_run32_eq)

def box12112_21_gram212 : Tree 12 := .close 47 0x81966194917474b29172b4327432743142314310429692867285926586737563b263816343b2b372b432713264514251405154ba9586516376326532b432431053864251405154ba72858673b5637563b2635163b3725062763265326132
private theorem box12112_21_gram212_checked : box12112_21_gram212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram210_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram212_run (by decide +kernel)

def box12112_21_gram210 : Tree 12 := .split 18 0xb263b372b263b372b263b372728575324210728572837563b26353828632653251322130 3 6 (12071748093761) box12112_21_gram211 box12112_21_gram212
private theorem box12112_21_gram210_checked : box12112_21_gram210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram209_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram210_run box12112_21_gram210_left_eq box12112_21_gram210_right_eq box12112_21_gram211_checked box12112_21_gram212_checked

private def box12112_21_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram209_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram213_run0 : Option (Grid 12) := box12112_21_gram213_run0Rows.map Grid.ofRows
private theorem box12112_21_gram213_run0_eq : (box12112_21_gram209_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram213_run0 := by decide +kernel

private theorem box12112_21_gram213_run : box12112_21_gram209_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram213_run0 :=
  box12112_21_gram213_run0_eq

def box12112_21_gram213 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram213_checked : box12112_21_gram213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram209_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram213_run (by decide +kernel)

def box12112_21_gram209 : Tree 12 := .split 1 0x5082 2 3 (36249428774579) box12112_21_gram210 box12112_21_gram213
private theorem box12112_21_gram209_checked : box12112_21_gram209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram207_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram209_run box12112_21_gram209_left_eq box12112_21_gram209_right_eq box12112_21_gram210_checked box12112_21_gram213_checked

def box12112_21_gram207 : Tree 12 := .split 1 0x7683 2 8 (-173557726379322) box12112_21_gram208 box12112_21_gram209
private theorem box12112_21_gram207_checked : box12112_21_gram207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram197_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram207_run box12112_21_gram207_left_eq box12112_21_gram207_right_eq box12112_21_gram208_checked box12112_21_gram209_checked

def box12112_21_gram197 : Tree 12 := .split 0 0x0 3 6 (6139022941609) box12112_21_gram198 box12112_21_gram207
private theorem box12112_21_gram197_checked : box12112_21_gram197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram196_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram197_run box12112_21_gram197_left_eq box12112_21_gram197_right_eq box12112_21_gram198_checked box12112_21_gram207_checked

private def box12112_21_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram196_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram214_run0 : Option (Grid 12) := box12112_21_gram214_run0Rows.map Grid.ofRows
private theorem box12112_21_gram214_run0_eq : (box12112_21_gram196_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram214_run0 := by decide +kernel

private theorem box12112_21_gram214_run : box12112_21_gram196_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram214_run0 :=
  box12112_21_gram214_run0_eq

def box12112_21_gram214 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram214_checked : box12112_21_gram214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram196_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram214_run (by decide +kernel)

def box12112_21_gram196 : Tree 12 := .split 0 0x0 2 3 (47548255356798) box12112_21_gram197 box12112_21_gram214
private theorem box12112_21_gram196_checked : box12112_21_gram196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram194_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram196_run box12112_21_gram196_left_eq box12112_21_gram196_right_eq box12112_21_gram197_checked box12112_21_gram214_checked

def box12112_21_gram194 : Tree 12 := .split 0 0x0 2 8 (-184989043624473) box12112_21_gram195 box12112_21_gram196
theorem box12112_21_gram194_checked : box12112_21_gram194.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram166_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram194_run box12112_21_gram194_left_eq box12112_21_gram194_right_eq box12112_21_gram195_checked box12112_21_gram196_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9409 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9409_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9409Pattern row9409Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box9409_4_start : Option (Grid 12) := box9409_4_startRows.map Grid.ofRows
private theorem box9409_4_start_eq : (some (angleStart row9409Pattern row9409Cuts (205265626766245, 205635062673177))) = box9409_4_start := by decide +kernel

private def box9409_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_4_start.bind (run row9409Orientation.signs 1 0x3270))).map Grid.toRows)
private def box9409_4_gram0_run0 : Option (Grid 12) := box9409_4_gram0_run0Rows.map Grid.ofRows
private theorem box9409_4_gram0_run0_eq : (box9409_4_start.bind (run row9409Orientation.signs 1 0x3270)) = box9409_4_gram0_run0 := by decide +kernel

private theorem box9409_4_gram0_run : box9409_4_start.bind (run row9409Orientation.signs 1 0x3270) = box9409_4_gram0_run0 :=
  box9409_4_gram0_run0_eq

private def box9409_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_4_gram0_run0 0 0 5 6 (111770001300543) false).map Grid.toRows)
private def box9409_4_gram0_left : Option (Grid 12) := box9409_4_gram0_leftRows.map Grid.ofRows
private theorem box9409_4_gram0_left_eq : splitChild? row9409Orientation.signs box9409_4_gram0_run0 0 0 5 6 (111770001300543) false = box9409_4_gram0_left := by decide +kernel

private def box9409_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_4_gram0_run0 0 0 5 6 (111770001300543) true).map Grid.toRows)
private def box9409_4_gram0_right : Option (Grid 12) := box9409_4_gram0_rightRows.map Grid.ofRows
private theorem box9409_4_gram0_right_eq : splitChild? row9409Orientation.signs box9409_4_gram0_run0 0 0 5 6 (111770001300543) true = box9409_4_gram0_right := by decide +kernel

private def box9409_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_4_gram0_left.bind (run row9409Orientation.signs 32 0x4031438043104031431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380403143807465a265))).map Grid.toRows)
private def box9409_4_gram1_run0 : Option (Grid 12) := box9409_4_gram1_run0Rows.map Grid.ofRows
private theorem box9409_4_gram1_run0_eq : (box9409_4_gram0_left.bind (run row9409Orientation.signs 32 0x4031438043104031431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380403143807465a265)) = box9409_4_gram1_run0 := by decide +kernel

private theorem box9409_4_gram1_run : box9409_4_gram0_left.bind (run row9409Orientation.signs 32 0x4031438043104031431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380403143807465a265) = box9409_4_gram1_run0 :=
  box9409_4_gram1_run0_eq

private def box9409_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_4_gram1_run0 0 0 6 9 (-114066519206826) false).map Grid.toRows)
private def box9409_4_gram1_left : Option (Grid 12) := box9409_4_gram1_leftRows.map Grid.ofRows
private theorem box9409_4_gram1_left_eq : splitChild? row9409Orientation.signs box9409_4_gram1_run0 0 0 6 9 (-114066519206826) false = box9409_4_gram1_left := by decide +kernel

private def box9409_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_4_gram1_run0 0 0 6 9 (-114066519206826) true).map Grid.toRows)
private def box9409_4_gram1_right : Option (Grid 12) := box9409_4_gram1_rightRows.map Grid.ofRows
private theorem box9409_4_gram1_right_eq : splitChild? row9409Orientation.signs box9409_4_gram1_run0 0 0 6 9 (-114066519206826) true = box9409_4_gram1_right := by decide +kernel

private def box9409_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_4_gram1_left.bind (run row9409Orientation.signs 32 0x21848241213032102184824121303210218482412130321021848241213032102184824121303210213032102184824121303210218482412130321021848241218482a68241213086a9814332404310))).map Grid.toRows)
private def box9409_4_gram2_run0 : Option (Grid 12) := box9409_4_gram2_run0Rows.map Grid.ofRows
private theorem box9409_4_gram2_run0_eq : (box9409_4_gram1_left.bind (run row9409Orientation.signs 32 0x21848241213032102184824121303210218482412130321021848241213032102184824121303210213032102184824121303210218482412130321021848241218482a68241213086a9814332404310)) = box9409_4_gram2_run0 := by decide +kernel

private def box9409_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_4_gram2_run0.bind (run row9409Orientation.signs 8 0x21848241213032102184824121303210))).map Grid.toRows)
private def box9409_4_gram2_run32 : Option (Grid 12) := box9409_4_gram2_run32Rows.map Grid.ofRows
private theorem box9409_4_gram2_run32_eq : (box9409_4_gram2_run0.bind (run row9409Orientation.signs 8 0x21848241213032102184824121303210)) = box9409_4_gram2_run32 := by decide +kernel

private theorem box9409_4_gram2_run : box9409_4_gram1_left.bind (run row9409Orientation.signs 40 0x21848241213032102184824121303210218482412130321021848241213032102184824121303210213032102184824121303210218482412130321021848241218482a68241213086a9814332404310) = box9409_4_gram2_run32 :=
  run_from_eq row9409Orientation.signs 32 8 0x21848241213032102184824121303210218482412130321021848241213032102184824121303210213032102184824121303210218482412130321021848241218482a68241213086a9814332404310 box9409_4_gram2_run0_eq (box9409_4_gram2_run32_eq)

private def box9409_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_4_gram2_run32 0 0 5 6 (64837470614226) false).map Grid.toRows)
private def box9409_4_gram2_left : Option (Grid 12) := box9409_4_gram2_leftRows.map Grid.ofRows
private theorem box9409_4_gram2_left_eq : splitChild? row9409Orientation.signs box9409_4_gram2_run32 0 0 5 6 (64837470614226) false = box9409_4_gram2_left := by decide +kernel

private def box9409_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_4_gram2_run32 0 0 5 6 (64837470614226) true).map Grid.toRows)
private def box9409_4_gram2_right : Option (Grid 12) := box9409_4_gram2_rightRows.map Grid.ofRows
private theorem box9409_4_gram2_right_eq : splitChild? row9409Orientation.signs box9409_4_gram2_run32 0 0 5 6 (64837470614226) true = box9409_4_gram2_right := by decide +kernel

private def box9409_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_4_gram2_left.bind (run row9409Orientation.signs 12 0x8240421082a992652184814365a24382408282a9a2659265))).map Grid.toRows)
private def box9409_4_gram3_run0 : Option (Grid 12) := box9409_4_gram3_run0Rows.map Grid.ofRows
private theorem box9409_4_gram3_run0_eq : (box9409_4_gram2_left.bind (run row9409Orientation.signs 12 0x8240421082a992652184814365a24382408282a9a2659265)) = box9409_4_gram3_run0 := by decide +kernel

private theorem box9409_4_gram3_run : box9409_4_gram2_left.bind (run row9409Orientation.signs 12 0x8240421082a992652184814365a24382408282a9a2659265) = box9409_4_gram3_run0 :=
  box9409_4_gram3_run0_eq

def box9409_4_gram3 : Tree 12 := .close 12 0x8240421082a992652184814365a24382408282a9a2659265
private theorem box9409_4_gram3_checked : box9409_4_gram3.checkToFrom row9409Orientation.signs (fun _ => false) box9409_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box9409_4_gram3_run (by decide +kernel)

private def box9409_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_4_gram2_right.bind (run row9409Orientation.signs 17 0x21303210213032102130321021848241213032109765926521847432824121303210))).map Grid.toRows)
private def box9409_4_gram4_run0 : Option (Grid 12) := box9409_4_gram4_run0Rows.map Grid.ofRows
private theorem box9409_4_gram4_run0_eq : (box9409_4_gram2_right.bind (run row9409Orientation.signs 17 0x21303210213032102130321021848241213032109765926521847432824121303210)) = box9409_4_gram4_run0 := by decide +kernel

private theorem box9409_4_gram4_run : box9409_4_gram2_right.bind (run row9409Orientation.signs 17 0x21303210213032102130321021848241213032109765926521847432824121303210) = box9409_4_gram4_run0 :=
  box9409_4_gram4_run0_eq

private def box9409_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_4_gram4_run0 0 0 6 9 (-159850790940002) false).map Grid.toRows)
private def box9409_4_gram4_left : Option (Grid 12) := box9409_4_gram4_leftRows.map Grid.ofRows
private theorem box9409_4_gram4_left_eq : splitChild? row9409Orientation.signs box9409_4_gram4_run0 0 0 6 9 (-159850790940002) false = box9409_4_gram4_left := by decide +kernel

private def box9409_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_4_gram4_run0 0 0 6 9 (-159850790940002) true).map Grid.toRows)
private def box9409_4_gram4_right : Option (Grid 12) := box9409_4_gram4_rightRows.map Grid.ofRows
private theorem box9409_4_gram4_right_eq : splitChild? row9409Orientation.signs box9409_4_gram4_run0 0 0 6 9 (-159850790940002) true = box9409_4_gram4_right := by decide +kernel

private def box9409_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_4_gram4_left.bind (run row9409Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9409_4_gram5_run0 : Option (Grid 12) := box9409_4_gram5_run0Rows.map Grid.ofRows
private theorem box9409_4_gram5_run0_eq : (box9409_4_gram4_left.bind (run row9409Orientation.signs 1 0x9065)) = box9409_4_gram5_run0 := by decide +kernel

private theorem box9409_4_gram5_run : box9409_4_gram4_left.bind (run row9409Orientation.signs 1 0x9065) = box9409_4_gram5_run0 :=
  box9409_4_gram5_run0_eq

def box9409_4_gram5 : Tree 12 := .close 1 0x9065
private theorem box9409_4_gram5_checked : box9409_4_gram5.checkToFrom row9409Orientation.signs (fun _ => false) box9409_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box9409_4_gram5_run (by decide +kernel)

private def box9409_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_4_gram4_right.bind (run row9409Orientation.signs 12 0x428082a9a298824082412130321021303210217474b9b496))).map Grid.toRows)
private def box9409_4_gram6_run0 : Option (Grid 12) := box9409_4_gram6_run0Rows.map Grid.ofRows
private theorem box9409_4_gram6_run0_eq : (box9409_4_gram4_right.bind (run row9409Orientation.signs 12 0x428082a9a298824082412130321021303210217474b9b496)) = box9409_4_gram6_run0 := by decide +kernel

private theorem box9409_4_gram6_run : box9409_4_gram4_right.bind (run row9409Orientation.signs 12 0x428082a9a298824082412130321021303210217474b9b496) = box9409_4_gram6_run0 :=
  box9409_4_gram6_run0_eq

def box9409_4_gram6 : Tree 12 := .close 12 0x428082a9a298824082412130321021303210217474b9b496
private theorem box9409_4_gram6_checked : box9409_4_gram6.checkToFrom row9409Orientation.signs (fun _ => false) box9409_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box9409_4_gram6_run (by decide +kernel)

def box9409_4_gram4 : Tree 12 := .split 17 0x21303210213032102130321021848241213032109765926521847432824121303210 6 9 (-159850790940002) box9409_4_gram5 box9409_4_gram6
private theorem box9409_4_gram4_checked : box9409_4_gram4.checkToFrom row9409Orientation.signs (fun _ => false) box9409_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box9409_4_gram4_run box9409_4_gram4_left_eq box9409_4_gram4_right_eq box9409_4_gram5_checked box9409_4_gram6_checked

def box9409_4_gram2 : Tree 12 := .split 40 0x21848241213032102184824121303210218482412130321021848241213032102184824121303210213032102184824121303210218482412130321021848241218482a68241213086a9814332404310 5 6 (64837470614226) box9409_4_gram3 box9409_4_gram4
private theorem box9409_4_gram2_checked : box9409_4_gram2.checkToFrom row9409Orientation.signs (fun _ => false) box9409_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box9409_4_gram2_run box9409_4_gram2_left_eq box9409_4_gram2_right_eq box9409_4_gram3_checked box9409_4_gram4_checked

private def box9409_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_4_gram1_right.bind (run row9409Orientation.signs 32 0x40314321438021303210403143212130321021848172873221303210218481434321213032102184814343218240213032102184824121303210218482412130a4b982a6b4968694814332404310))).map Grid.toRows)
private def box9409_4_gram7_run0 : Option (Grid 12) := box9409_4_gram7_run0Rows.map Grid.ofRows
private theorem box9409_4_gram7_run0_eq : (box9409_4_gram1_right.bind (run row9409Orientation.signs 32 0x40314321438021303210403143212130321021848172873221303210218481434321213032102184814343218240213032102184824121303210218482412130a4b982a6b4968694814332404310)) = box9409_4_gram7_run0 := by decide +kernel

private def box9409_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_4_gram7_run0.bind (run row9409Orientation.signs 7 0x4031432143802130321040314321))).map Grid.toRows)
private def box9409_4_gram7_run32 : Option (Grid 12) := box9409_4_gram7_run32Rows.map Grid.ofRows
private theorem box9409_4_gram7_run32_eq : (box9409_4_gram7_run0.bind (run row9409Orientation.signs 7 0x4031432143802130321040314321)) = box9409_4_gram7_run32 := by decide +kernel

private theorem box9409_4_gram7_run : box9409_4_gram1_right.bind (run row9409Orientation.signs 39 0x40314321438021303210403143212130321021848172873221303210218481434321213032102184814343218240213032102184824121303210218482412130a4b982a6b4968694814332404310) = box9409_4_gram7_run32 :=
  run_from_eq row9409Orientation.signs 32 7 0x40314321438021303210403143212130321021848172873221303210218481434321213032102184814343218240213032102184824121303210218482412130a4b982a6b4968694814332404310 box9409_4_gram7_run0_eq (box9409_4_gram7_run32_eq)

private def box9409_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_4_gram7_run32 0 0 5 6 (64837470614226) false).map Grid.toRows)
private def box9409_4_gram7_left : Option (Grid 12) := box9409_4_gram7_leftRows.map Grid.ofRows
private theorem box9409_4_gram7_left_eq : splitChild? row9409Orientation.signs box9409_4_gram7_run32 0 0 5 6 (64837470614226) false = box9409_4_gram7_left := by decide +kernel

private def box9409_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_4_gram7_run32 0 0 5 6 (64837470614226) true).map Grid.toRows)
private def box9409_4_gram7_right : Option (Grid 12) := box9409_4_gram7_rightRows.map Grid.ofRows
private theorem box9409_4_gram7_right_eq : splitChild? row9409Orientation.signs box9409_4_gram7_run32 0 0 5 6 (64837470614226) true = box9409_4_gram7_right := by decide +kernel

private def box9409_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_4_gram7_left.bind (run row9409Orientation.signs 12 0xa480a42080a990a8a0984295a062904292a8a26560848240))).map Grid.toRows)
private def box9409_4_gram8_run0 : Option (Grid 12) := box9409_4_gram8_run0Rows.map Grid.ofRows
private theorem box9409_4_gram8_run0_eq : (box9409_4_gram7_left.bind (run row9409Orientation.signs 12 0xa480a42080a990a8a0984295a062904292a8a26560848240)) = box9409_4_gram8_run0 := by decide +kernel

private theorem box9409_4_gram8_run : box9409_4_gram7_left.bind (run row9409Orientation.signs 12 0xa480a42080a990a8a0984295a062904292a8a26560848240) = box9409_4_gram8_run0 :=
  box9409_4_gram8_run0_eq

def box9409_4_gram8 : Tree 12 := .close 12 0xa480a42080a990a8a0984295a062904292a8a26560848240
private theorem box9409_4_gram8_checked : box9409_4_gram8.checkToFrom row9409Orientation.signs (fun _ => false) box9409_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box9409_4_gram8_run (by decide +kernel)

private theorem box9409_4_gram9_run : box9409_4_gram7_right.bind (run row9409Orientation.signs 0 0x0) = box9409_4_gram7_right :=
  run_from_zero row9409Orientation.signs 0 box9409_4_gram7_right

private def box9409_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_4_gram7_right 0 0 6 9 (-68282247473650) false).map Grid.toRows)
private def box9409_4_gram9_left : Option (Grid 12) := box9409_4_gram9_leftRows.map Grid.ofRows
private theorem box9409_4_gram9_left_eq : splitChild? row9409Orientation.signs box9409_4_gram7_right 0 0 6 9 (-68282247473650) false = box9409_4_gram9_left := by decide +kernel

private def box9409_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_4_gram7_right 0 0 6 9 (-68282247473650) true).map Grid.toRows)
private def box9409_4_gram9_right : Option (Grid 12) := box9409_4_gram9_rightRows.map Grid.ofRows
private theorem box9409_4_gram9_right_eq : splitChild? row9409Orientation.signs box9409_4_gram7_right 0 0 6 9 (-68282247473650) true = box9409_4_gram9_right := by decide +kernel

private def box9409_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_4_gram9_left.bind (run row9409Orientation.signs 3 0x428082a686a9))).map Grid.toRows)
private def box9409_4_gram10_run0 : Option (Grid 12) := box9409_4_gram10_run0Rows.map Grid.ofRows
private theorem box9409_4_gram10_run0_eq : (box9409_4_gram9_left.bind (run row9409Orientation.signs 3 0x428082a686a9)) = box9409_4_gram10_run0 := by decide +kernel

private theorem box9409_4_gram10_run : box9409_4_gram9_left.bind (run row9409Orientation.signs 3 0x428082a686a9) = box9409_4_gram10_run0 :=
  box9409_4_gram10_run0_eq

def box9409_4_gram10 : Tree 12 := .close 3 0x428082a686a9
private theorem box9409_4_gram10_checked : box9409_4_gram10.checkToFrom row9409Orientation.signs (fun _ => false) box9409_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box9409_4_gram10_run (by decide +kernel)

private def box9409_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_4_gram9_right.bind (run row9409Orientation.signs 2 0x86a98694))).map Grid.toRows)
private def box9409_4_gram11_run0 : Option (Grid 12) := box9409_4_gram11_run0Rows.map Grid.ofRows
private theorem box9409_4_gram11_run0_eq : (box9409_4_gram9_right.bind (run row9409Orientation.signs 2 0x86a98694)) = box9409_4_gram11_run0 := by decide +kernel

private theorem box9409_4_gram11_run : box9409_4_gram9_right.bind (run row9409Orientation.signs 2 0x86a98694) = box9409_4_gram11_run0 :=
  box9409_4_gram11_run0_eq

def box9409_4_gram11 : Tree 12 := .close 2 0x86a98694
private theorem box9409_4_gram11_checked : box9409_4_gram11.checkToFrom row9409Orientation.signs (fun _ => false) box9409_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box9409_4_gram11_run (by decide +kernel)

def box9409_4_gram9 : Tree 12 := .split 0 0x0 6 9 (-68282247473650) box9409_4_gram10 box9409_4_gram11
private theorem box9409_4_gram9_checked : box9409_4_gram9.checkToFrom row9409Orientation.signs (fun _ => false) box9409_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box9409_4_gram9_run box9409_4_gram9_left_eq box9409_4_gram9_right_eq box9409_4_gram10_checked box9409_4_gram11_checked

def box9409_4_gram7 : Tree 12 := .split 39 0x40314321438021303210403143212130321021848172873221303210218481434321213032102184814343218240213032102184824121303210218482412130a4b982a6b4968694814332404310 5 6 (64837470614226) box9409_4_gram8 box9409_4_gram9
private theorem box9409_4_gram7_checked : box9409_4_gram7.checkToFrom row9409Orientation.signs (fun _ => false) box9409_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box9409_4_gram7_run box9409_4_gram7_left_eq box9409_4_gram7_right_eq box9409_4_gram8_checked box9409_4_gram9_checked

def box9409_4_gram1 : Tree 12 := .split 32 0x4031438043104031431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380403143807465a265 6 9 (-114066519206826) box9409_4_gram2 box9409_4_gram7
private theorem box9409_4_gram1_checked : box9409_4_gram1.checkToFrom row9409Orientation.signs (fun _ => false) box9409_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box9409_4_gram1_run box9409_4_gram1_left_eq box9409_4_gram1_right_eq box9409_4_gram2_checked box9409_4_gram7_checked

private def box9409_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_4_gram0_right.bind (run row9409Orientation.signs 18 0x403143804310403143804310403143804310403143804310a2b6b27696a5b46540314380))).map Grid.toRows)
private def box9409_4_gram12_run0 : Option (Grid 12) := box9409_4_gram12_run0Rows.map Grid.ofRows
private theorem box9409_4_gram12_run0_eq : (box9409_4_gram0_right.bind (run row9409Orientation.signs 18 0x403143804310403143804310403143804310403143804310a2b6b27696a5b46540314380)) = box9409_4_gram12_run0 := by decide +kernel

private theorem box9409_4_gram12_run : box9409_4_gram0_right.bind (run row9409Orientation.signs 18 0x403143804310403143804310403143804310403143804310a2b6b27696a5b46540314380) = box9409_4_gram12_run0 :=
  box9409_4_gram12_run0_eq

private def box9409_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_4_gram12_run0 0 0 6 9 (-84079517038379) false).map Grid.toRows)
private def box9409_4_gram12_left : Option (Grid 12) := box9409_4_gram12_leftRows.map Grid.ofRows
private theorem box9409_4_gram12_left_eq : splitChild? row9409Orientation.signs box9409_4_gram12_run0 0 0 6 9 (-84079517038379) false = box9409_4_gram12_left := by decide +kernel

private def box9409_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_4_gram12_run0 0 0 6 9 (-84079517038379) true).map Grid.toRows)
private def box9409_4_gram12_right : Option (Grid 12) := box9409_4_gram12_rightRows.map Grid.ofRows
private theorem box9409_4_gram12_right_eq : splitChild? row9409Orientation.signs box9409_4_gram12_run0 0 0 6 9 (-84079517038379) true = box9409_4_gram12_right := by decide +kernel

private def box9409_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_4_gram12_left.bind (run row9409Orientation.signs 19 0x824082a9a29882a6a26592656574865482412130321054762174213076b974b9976581433240))).map Grid.toRows)
private def box9409_4_gram13_run0 : Option (Grid 12) := box9409_4_gram13_run0Rows.map Grid.ofRows
private theorem box9409_4_gram13_run0_eq : (box9409_4_gram12_left.bind (run row9409Orientation.signs 19 0x824082a9a29882a6a26592656574865482412130321054762174213076b974b9976581433240)) = box9409_4_gram13_run0 := by decide +kernel

private theorem box9409_4_gram13_run : box9409_4_gram12_left.bind (run row9409Orientation.signs 19 0x824082a9a29882a6a26592656574865482412130321054762174213076b974b9976581433240) = box9409_4_gram13_run0 :=
  box9409_4_gram13_run0_eq

def box9409_4_gram13 : Tree 12 := .close 19 0x824082a9a29882a6a26592656574865482412130321054762174213076b974b9976581433240
private theorem box9409_4_gram13_checked : box9409_4_gram13.checkToFrom row9409Orientation.signs (fun _ => false) box9409_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box9409_4_gram13_run (by decide +kernel)

private def box9409_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_4_gram12_right.bind (run row9409Orientation.signs 23 0x8231328082402130321082a68196a2656584a2842184986482412130a4b986a982a6b49681968694916432404310))).map Grid.toRows)
private def box9409_4_gram14_run0 : Option (Grid 12) := box9409_4_gram14_run0Rows.map Grid.ofRows
private theorem box9409_4_gram14_run0_eq : (box9409_4_gram12_right.bind (run row9409Orientation.signs 23 0x8231328082402130321082a68196a2656584a2842184986482412130a4b986a982a6b49681968694916432404310)) = box9409_4_gram14_run0 := by decide +kernel

private theorem box9409_4_gram14_run : box9409_4_gram12_right.bind (run row9409Orientation.signs 23 0x8231328082402130321082a68196a2656584a2842184986482412130a4b986a982a6b49681968694916432404310) = box9409_4_gram14_run0 :=
  box9409_4_gram14_run0_eq

def box9409_4_gram14 : Tree 12 := .close 23 0x8231328082402130321082a68196a2656584a2842184986482412130a4b986a982a6b49681968694916432404310
private theorem box9409_4_gram14_checked : box9409_4_gram14.checkToFrom row9409Orientation.signs (fun _ => false) box9409_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box9409_4_gram14_run (by decide +kernel)

def box9409_4_gram12 : Tree 12 := .split 18 0x403143804310403143804310403143804310403143804310a2b6b27696a5b46540314380 6 9 (-84079517038379) box9409_4_gram13 box9409_4_gram14
private theorem box9409_4_gram12_checked : box9409_4_gram12.checkToFrom row9409Orientation.signs (fun _ => false) box9409_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box9409_4_gram12_run box9409_4_gram12_left_eq box9409_4_gram12_right_eq box9409_4_gram13_checked box9409_4_gram14_checked

def box9409_4_gram0 : Tree 12 := .split 1 0x3270 5 6 (111770001300543) box9409_4_gram1 box9409_4_gram12
private theorem box9409_4_gram0_checked : box9409_4_gram0.checkToFrom row9409Orientation.signs (fun _ => false) box9409_4_start = true :=
  Tree.checkToFrom_split_eq box9409_4_gram0_run box9409_4_gram0_left_eq box9409_4_gram0_right_eq box9409_4_gram1_checked box9409_4_gram12_checked

def box9409_4 : CoherenceTree 12 := .box box9409_4_gram0

theorem box9409_4_checked : box9409_4.withAngles row9409Pattern row9409Orientation.signs row9409Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9409Pattern) (s := row9409Orientation.signs) (cuts := row9409Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box9409_4_gram0)
    box9409_4_start_eq box9409_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

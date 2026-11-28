module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5375Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5375Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5375 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5375_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5375Pattern row5375Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box5375_7_start : Option (Grid 12) := box5375_7_startRows.map Grid.ofRows
private theorem box5375_7_start_eq : (some (angleStart row5375Pattern row5375Cuts (206373934487043, 206743370393976))) = box5375_7_start := by decide +kernel

private def box5375_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_start.bind (run row5375Orientation.signs 8 0x32612130321074a8ba875163326140315120))).map Grid.toRows)
private def box5375_7_gram0_run0 : Option (Grid 12) := box5375_7_gram0_run0Rows.map Grid.ofRows
private theorem box5375_7_gram0_run0_eq : (box5375_7_start.bind (run row5375Orientation.signs 8 0x32612130321074a8ba875163326140315120)) = box5375_7_gram0_run0 := by decide +kernel

private def box5375_7_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram0_run0.bind (run row5375Orientation.signs 1 0x3261))).map Grid.toRows)
private def box5375_7_gram0_run8 : Option (Grid 12) := box5375_7_gram0_run8Rows.map Grid.ofRows
private theorem box5375_7_gram0_run8_eq : (box5375_7_gram0_run0.bind (run row5375Orientation.signs 1 0x3261)) = box5375_7_gram0_run8 := by decide +kernel

private theorem box5375_7_gram0_run : box5375_7_start.bind (run row5375Orientation.signs 9 0x32612130321074a8ba875163326140315120) = box5375_7_gram0_run8 :=
  run_from_eq row5375Orientation.signs 8 1 0x32612130321074a8ba875163326140315120 box5375_7_gram0_run0_eq (box5375_7_gram0_run8_eq)

private def box5375_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_7_gram0_run8 0 0 6 8 (-113944985933378) false).map Grid.toRows)
private def box5375_7_gram0_left : Option (Grid 12) := box5375_7_gram0_leftRows.map Grid.ofRows
private theorem box5375_7_gram0_left_eq : splitChild? row5375Orientation.signs box5375_7_gram0_run8 0 0 6 8 (-113944985933378) false = box5375_7_gram0_left := by decide +kernel

private def box5375_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_7_gram0_run8 0 0 6 8 (-113944985933378) true).map Grid.toRows)
private def box5375_7_gram0_right : Option (Grid 12) := box5375_7_gram0_rightRows.map Grid.ofRows
private theorem box5375_7_gram0_right_eq : splitChild? row5375Orientation.signs box5375_7_gram0_run8 0 0 6 8 (-113944985933378) true = box5375_7_gram0_right := by decide +kernel

private def box5375_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram0_left.bind (run row5375Orientation.signs 8 0xa687603221303210326121303210326121303210))).map Grid.toRows)
private def box5375_7_gram1_run0 : Option (Grid 12) := box5375_7_gram1_run0Rows.map Grid.ofRows
private theorem box5375_7_gram1_run0_eq : (box5375_7_gram0_left.bind (run row5375Orientation.signs 8 0xa687603221303210326121303210326121303210)) = box5375_7_gram1_run0 := by decide +kernel

private def box5375_7_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram1_run0.bind (run row5375Orientation.signs 2 0xa6876032))).map Grid.toRows)
private def box5375_7_gram1_run8 : Option (Grid 12) := box5375_7_gram1_run8Rows.map Grid.ofRows
private theorem box5375_7_gram1_run8_eq : (box5375_7_gram1_run0.bind (run row5375Orientation.signs 2 0xa6876032)) = box5375_7_gram1_run8 := by decide +kernel

private theorem box5375_7_gram1_run : box5375_7_gram0_left.bind (run row5375Orientation.signs 10 0xa687603221303210326121303210326121303210) = box5375_7_gram1_run8 :=
  run_from_eq row5375Orientation.signs 8 2 0xa687603221303210326121303210326121303210 box5375_7_gram1_run0_eq (box5375_7_gram1_run8_eq)

private def box5375_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_7_gram1_run8 0 0 10 11 (-103916447472962) false).map Grid.toRows)
private def box5375_7_gram1_left : Option (Grid 12) := box5375_7_gram1_leftRows.map Grid.ofRows
private theorem box5375_7_gram1_left_eq : splitChild? row5375Orientation.signs box5375_7_gram1_run8 0 0 10 11 (-103916447472962) false = box5375_7_gram1_left := by decide +kernel

private def box5375_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_7_gram1_run8 0 0 10 11 (-103916447472962) true).map Grid.toRows)
private def box5375_7_gram1_right : Option (Grid 12) := box5375_7_gram1_rightRows.map Grid.ofRows
private theorem box5375_7_gram1_right_eq : splitChild? row5375Orientation.signs box5375_7_gram1_run8 0 0 10 11 (-103916447472962) true = box5375_7_gram1_right := by decide +kernel

private def box5375_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram1_left.bind (run row5375Orientation.signs 8 0x7132324142a8438782a57184a25481545142425174a854a842a551848174a4b974a854a874a5ba84a4b9b4a9b4a8))).map Grid.toRows)
private def box5375_7_gram2_run0 : Option (Grid 12) := box5375_7_gram2_run0Rows.map Grid.ofRows
private theorem box5375_7_gram2_run0_eq : (box5375_7_gram1_left.bind (run row5375Orientation.signs 8 0x7132324142a8438782a57184a25481545142425174a854a842a551848174a4b974a854a874a5ba84a4b9b4a9b4a8)) = box5375_7_gram2_run0 := by decide +kernel

private def box5375_7_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram2_run0.bind (run row5375Orientation.signs 8 0x7132324142a8438782a57184a25481545142425174a854a842a551848174))).map Grid.toRows)
private def box5375_7_gram2_run8 : Option (Grid 12) := box5375_7_gram2_run8Rows.map Grid.ofRows
private theorem box5375_7_gram2_run8_eq : (box5375_7_gram2_run0.bind (run row5375Orientation.signs 8 0x7132324142a8438782a57184a25481545142425174a854a842a551848174)) = box5375_7_gram2_run8 := by decide +kernel

private def box5375_7_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram2_run8.bind (run row5375Orientation.signs 7 0x7132324142a8438782a57184a254))).map Grid.toRows)
private def box5375_7_gram2_run16 : Option (Grid 12) := box5375_7_gram2_run16Rows.map Grid.ofRows
private theorem box5375_7_gram2_run16_eq : (box5375_7_gram2_run8.bind (run row5375Orientation.signs 7 0x7132324142a8438782a57184a254)) = box5375_7_gram2_run16 := by decide +kernel

private theorem box5375_7_gram2_run : box5375_7_gram1_left.bind (run row5375Orientation.signs 23 0x7132324142a8438782a57184a25481545142425174a854a842a551848174a4b974a854a874a5ba84a4b9b4a9b4a8) = box5375_7_gram2_run16 :=
  run_from_eq row5375Orientation.signs 8 15 0x7132324142a8438782a57184a25481545142425174a854a842a551848174a4b974a854a874a5ba84a4b9b4a9b4a8 box5375_7_gram2_run0_eq (run_from_eq row5375Orientation.signs 8 7 0x7132324142a8438782a57184a25481545142425174a854a842a551848174 box5375_7_gram2_run8_eq (box5375_7_gram2_run16_eq))

def box5375_7_gram2 : Tree 12 := .close 23 0x7132324142a8438782a57184a25481545142425174a854a842a551848174a4b974a854a874a5ba84a4b9b4a9b4a8
private theorem box5375_7_gram2_checked : box5375_7_gram2.checkToFrom row5375Orientation.signs (fun _ => false) box5375_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box5375_7_gram2_run (by decide +kernel)

private theorem box5375_7_gram3_run : box5375_7_gram1_right.bind (run row5375Orientation.signs 0 0x0) = box5375_7_gram1_right :=
  run_from_zero row5375Orientation.signs 0 box5375_7_gram1_right

private def box5375_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_7_gram1_right 0 0 6 8 (-160344178163677) false).map Grid.toRows)
private def box5375_7_gram3_left : Option (Grid 12) := box5375_7_gram3_leftRows.map Grid.ofRows
private theorem box5375_7_gram3_left_eq : splitChild? row5375Orientation.signs box5375_7_gram1_right 0 0 6 8 (-160344178163677) false = box5375_7_gram3_left := by decide +kernel

private def box5375_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_7_gram1_right 0 0 6 8 (-160344178163677) true).map Grid.toRows)
private def box5375_7_gram3_right : Option (Grid 12) := box5375_7_gram3_rightRows.map Grid.ofRows
private theorem box5375_7_gram3_right_eq : splitChild? row5375Orientation.signs box5375_7_gram1_right 0 0 6 8 (-160344178163677) true = box5375_7_gram3_right := by decide +kernel

private def box5375_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram3_left.bind (run row5375Orientation.signs 3 0x2063607276b8))).map Grid.toRows)
private def box5375_7_gram4_run0 : Option (Grid 12) := box5375_7_gram4_run0Rows.map Grid.ofRows
private theorem box5375_7_gram4_run0_eq : (box5375_7_gram3_left.bind (run row5375Orientation.signs 3 0x2063607276b8)) = box5375_7_gram4_run0 := by decide +kernel

private theorem box5375_7_gram4_run : box5375_7_gram3_left.bind (run row5375Orientation.signs 3 0x2063607276b8) = box5375_7_gram4_run0 :=
  box5375_7_gram4_run0_eq

def box5375_7_gram4 : Tree 12 := .close 3 0x2063607276b8
private theorem box5375_7_gram4_checked : box5375_7_gram4.checkToFrom row5375Orientation.signs (fun _ => false) box5375_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box5375_7_gram4_run (by decide +kernel)

private def box5375_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram3_right.bind (run row5375Orientation.signs 1 0x5062))).map Grid.toRows)
private def box5375_7_gram5_run0 : Option (Grid 12) := box5375_7_gram5_run0Rows.map Grid.ofRows
private theorem box5375_7_gram5_run0_eq : (box5375_7_gram3_right.bind (run row5375Orientation.signs 1 0x5062)) = box5375_7_gram5_run0 := by decide +kernel

private theorem box5375_7_gram5_run : box5375_7_gram3_right.bind (run row5375Orientation.signs 1 0x5062) = box5375_7_gram5_run0 :=
  box5375_7_gram5_run0_eq

private def box5375_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_7_gram5_run0 0 0 10 11 (-62531524472871) false).map Grid.toRows)
private def box5375_7_gram5_left : Option (Grid 12) := box5375_7_gram5_leftRows.map Grid.ofRows
private theorem box5375_7_gram5_left_eq : splitChild? row5375Orientation.signs box5375_7_gram5_run0 0 0 10 11 (-62531524472871) false = box5375_7_gram5_left := by decide +kernel

private def box5375_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_7_gram5_run0 0 0 10 11 (-62531524472871) true).map Grid.toRows)
private def box5375_7_gram5_right : Option (Grid 12) := box5375_7_gram5_rightRows.map Grid.ofRows
private theorem box5375_7_gram5_right_eq : splitChild? row5375Orientation.signs box5375_7_gram5_run0 0 0 10 11 (-62531524472871) true = box5375_7_gram5_right := by decide +kernel

private def box5375_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram5_left.bind (run row5375Orientation.signs 8 0x80767685807570636072806250627652605265b8b5a8b5a765a776b8b7a8))).map Grid.toRows)
private def box5375_7_gram6_run0 : Option (Grid 12) := box5375_7_gram6_run0Rows.map Grid.ofRows
private theorem box5375_7_gram6_run0_eq : (box5375_7_gram5_left.bind (run row5375Orientation.signs 8 0x80767685807570636072806250627652605265b8b5a8b5a765a776b8b7a8)) = box5375_7_gram6_run0 := by decide +kernel

private def box5375_7_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram6_run0.bind (run row5375Orientation.signs 7 0x8076768580757063607280625062))).map Grid.toRows)
private def box5375_7_gram6_run8 : Option (Grid 12) := box5375_7_gram6_run8Rows.map Grid.ofRows
private theorem box5375_7_gram6_run8_eq : (box5375_7_gram6_run0.bind (run row5375Orientation.signs 7 0x8076768580757063607280625062)) = box5375_7_gram6_run8 := by decide +kernel

private theorem box5375_7_gram6_run : box5375_7_gram5_left.bind (run row5375Orientation.signs 15 0x80767685807570636072806250627652605265b8b5a8b5a765a776b8b7a8) = box5375_7_gram6_run8 :=
  run_from_eq row5375Orientation.signs 8 7 0x80767685807570636072806250627652605265b8b5a8b5a765a776b8b7a8 box5375_7_gram6_run0_eq (box5375_7_gram6_run8_eq)

def box5375_7_gram6 : Tree 12 := .close 15 0x80767685807570636072806250627652605265b8b5a8b5a765a776b8b7a8
private theorem box5375_7_gram6_checked : box5375_7_gram6.checkToFrom row5375Orientation.signs (fun _ => false) box5375_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box5375_7_gram6_run (by decide +kernel)

private def box5375_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram5_right.bind (run row5375Orientation.signs 5 0x65a9a6b865b8b5a8b5a7))).map Grid.toRows)
private def box5375_7_gram7_run0 : Option (Grid 12) := box5375_7_gram7_run0Rows.map Grid.ofRows
private theorem box5375_7_gram7_run0_eq : (box5375_7_gram5_right.bind (run row5375Orientation.signs 5 0x65a9a6b865b8b5a8b5a7)) = box5375_7_gram7_run0 := by decide +kernel

private theorem box5375_7_gram7_run : box5375_7_gram5_right.bind (run row5375Orientation.signs 5 0x65a9a6b865b8b5a8b5a7) = box5375_7_gram7_run0 :=
  box5375_7_gram7_run0_eq

def box5375_7_gram7 : Tree 12 := .close 5 0x65a9a6b865b8b5a8b5a7
private theorem box5375_7_gram7_checked : box5375_7_gram7.checkToFrom row5375Orientation.signs (fun _ => false) box5375_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box5375_7_gram7_run (by decide +kernel)

def box5375_7_gram5 : Tree 12 := .split 1 0x5062 10 11 (-62531524472871) box5375_7_gram6 box5375_7_gram7
private theorem box5375_7_gram5_checked : box5375_7_gram5.checkToFrom row5375Orientation.signs (fun _ => false) box5375_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box5375_7_gram5_run box5375_7_gram5_left_eq box5375_7_gram5_right_eq box5375_7_gram6_checked box5375_7_gram7_checked

def box5375_7_gram3 : Tree 12 := .split 0 0x0 6 8 (-160344178163677) box5375_7_gram4 box5375_7_gram5
private theorem box5375_7_gram3_checked : box5375_7_gram3.checkToFrom row5375Orientation.signs (fun _ => false) box5375_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box5375_7_gram3_run box5375_7_gram3_left_eq box5375_7_gram3_right_eq box5375_7_gram4_checked box5375_7_gram5_checked

def box5375_7_gram1 : Tree 12 := .split 10 0xa687603221303210326121303210326121303210 10 11 (-103916447472962) box5375_7_gram2 box5375_7_gram3
private theorem box5375_7_gram1_checked : box5375_7_gram1.checkToFrom row5375Orientation.signs (fun _ => false) box5375_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box5375_7_gram1_run box5375_7_gram1_left_eq box5375_7_gram1_right_eq box5375_7_gram2_checked box5375_7_gram3_checked

private def box5375_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram0_right.bind (run row5375Orientation.signs 8 0x716360327620321060322130321076b3326121303210326121303210326121303210b376326121303210))).map Grid.toRows)
private def box5375_7_gram8_run0 : Option (Grid 12) := box5375_7_gram8_run0Rows.map Grid.ofRows
private theorem box5375_7_gram8_run0_eq : (box5375_7_gram0_right.bind (run row5375Orientation.signs 8 0x716360327620321060322130321076b3326121303210326121303210326121303210b376326121303210)) = box5375_7_gram8_run0 := by decide +kernel

private def box5375_7_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram8_run0.bind (run row5375Orientation.signs 8 0x716360327620321060322130321076b332612130321032612130))).map Grid.toRows)
private def box5375_7_gram8_run8 : Option (Grid 12) := box5375_7_gram8_run8Rows.map Grid.ofRows
private theorem box5375_7_gram8_run8_eq : (box5375_7_gram8_run0.bind (run row5375Orientation.signs 8 0x716360327620321060322130321076b332612130321032612130)) = box5375_7_gram8_run8 := by decide +kernel

private def box5375_7_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram8_run8.bind (run row5375Orientation.signs 5 0x71636032762032106032))).map Grid.toRows)
private def box5375_7_gram8_run16 : Option (Grid 12) := box5375_7_gram8_run16Rows.map Grid.ofRows
private theorem box5375_7_gram8_run16_eq : (box5375_7_gram8_run8.bind (run row5375Orientation.signs 5 0x71636032762032106032)) = box5375_7_gram8_run16 := by decide +kernel

private theorem box5375_7_gram8_run : box5375_7_gram0_right.bind (run row5375Orientation.signs 21 0x716360327620321060322130321076b3326121303210326121303210326121303210b376326121303210) = box5375_7_gram8_run16 :=
  run_from_eq row5375Orientation.signs 8 13 0x716360327620321060322130321076b3326121303210326121303210326121303210b376326121303210 box5375_7_gram8_run0_eq (run_from_eq row5375Orientation.signs 8 5 0x716360327620321060322130321076b332612130321032612130 box5375_7_gram8_run8_eq (box5375_7_gram8_run16_eq))

private def box5375_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_7_gram8_run16 0 0 10 11 (-103916447472962) false).map Grid.toRows)
private def box5375_7_gram8_left : Option (Grid 12) := box5375_7_gram8_leftRows.map Grid.ofRows
private theorem box5375_7_gram8_left_eq : splitChild? row5375Orientation.signs box5375_7_gram8_run16 0 0 10 11 (-103916447472962) false = box5375_7_gram8_left := by decide +kernel

private def box5375_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_7_gram8_run16 0 0 10 11 (-103916447472962) true).map Grid.toRows)
private def box5375_7_gram8_right : Option (Grid 12) := box5375_7_gram8_rightRows.map Grid.ofRows
private theorem box5375_7_gram8_right_eq : splitChild? row5375Orientation.signs box5375_7_gram8_run16 0 0 10 11 (-103916447472962) true = box5375_7_gram8_right := by decide +kernel

private def box5375_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram8_left.bind (run row5375Orientation.signs 8 0x53415431438751b6b1845184817481545142425174a842a551848174a4b974a854a874a5ba84a4b9b4a965b8b5a8b4a8))).map Grid.toRows)
private def box5375_7_gram9_run0 : Option (Grid 12) := box5375_7_gram9_run0Rows.map Grid.ofRows
private theorem box5375_7_gram9_run0_eq : (box5375_7_gram8_left.bind (run row5375Orientation.signs 8 0x53415431438751b6b1845184817481545142425174a842a551848174a4b974a854a874a5ba84a4b9b4a965b8b5a8b4a8)) = box5375_7_gram9_run0 := by decide +kernel

private def box5375_7_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram9_run0.bind (run row5375Orientation.signs 8 0x53415431438751b6b1845184817481545142425174a842a551848174a4b974a8))).map Grid.toRows)
private def box5375_7_gram9_run8 : Option (Grid 12) := box5375_7_gram9_run8Rows.map Grid.ofRows
private theorem box5375_7_gram9_run8_eq : (box5375_7_gram9_run0.bind (run row5375Orientation.signs 8 0x53415431438751b6b1845184817481545142425174a842a551848174a4b974a8)) = box5375_7_gram9_run8 := by decide +kernel

private def box5375_7_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram9_run8.bind (run row5375Orientation.signs 8 0x53415431438751b6b184518481748154))).map Grid.toRows)
private def box5375_7_gram9_run16 : Option (Grid 12) := box5375_7_gram9_run16Rows.map Grid.ofRows
private theorem box5375_7_gram9_run16_eq : (box5375_7_gram9_run8.bind (run row5375Orientation.signs 8 0x53415431438751b6b184518481748154)) = box5375_7_gram9_run16 := by decide +kernel

private theorem box5375_7_gram9_run : box5375_7_gram8_left.bind (run row5375Orientation.signs 24 0x53415431438751b6b1845184817481545142425174a842a551848174a4b974a854a874a5ba84a4b9b4a965b8b5a8b4a8) = box5375_7_gram9_run16 :=
  run_from_eq row5375Orientation.signs 8 16 0x53415431438751b6b1845184817481545142425174a842a551848174a4b974a854a874a5ba84a4b9b4a965b8b5a8b4a8 box5375_7_gram9_run0_eq (run_from_eq row5375Orientation.signs 8 8 0x53415431438751b6b1845184817481545142425174a842a551848174a4b974a8 box5375_7_gram9_run8_eq (box5375_7_gram9_run16_eq))

def box5375_7_gram9 : Tree 12 := .close 24 0x53415431438751b6b1845184817481545142425174a842a551848174a4b974a854a874a5ba84a4b9b4a965b8b5a8b4a8
private theorem box5375_7_gram9_checked : box5375_7_gram9.checkToFrom row5375Orientation.signs (fun _ => false) box5375_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box5375_7_gram9_run (by decide +kernel)

private theorem box5375_7_gram10_run : box5375_7_gram8_right.bind (run row5375Orientation.signs 0 0x0) = box5375_7_gram8_right :=
  run_from_zero row5375Orientation.signs 0 box5375_7_gram8_right

private def box5375_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_7_gram8_right 0 0 6 8 (-67545793703079) false).map Grid.toRows)
private def box5375_7_gram10_left : Option (Grid 12) := box5375_7_gram10_leftRows.map Grid.ofRows
private theorem box5375_7_gram10_left_eq : splitChild? row5375Orientation.signs box5375_7_gram8_right 0 0 6 8 (-67545793703079) false = box5375_7_gram10_left := by decide +kernel

private def box5375_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_7_gram8_right 0 0 6 8 (-67545793703079) true).map Grid.toRows)
private def box5375_7_gram10_right : Option (Grid 12) := box5375_7_gram10_rightRows.map Grid.ofRows
private theorem box5375_7_gram10_right_eq : splitChild? row5375Orientation.signs box5375_7_gram8_right 0 0 6 8 (-67545793703079) true = box5375_7_gram10_right := by decide +kernel

private theorem box5375_7_gram11_run : box5375_7_gram10_left.bind (run row5375Orientation.signs 0 0x0) = box5375_7_gram10_left :=
  run_from_zero row5375Orientation.signs 0 box5375_7_gram10_left

private def box5375_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_7_gram10_left 0 0 10 11 (-62531524472871) false).map Grid.toRows)
private def box5375_7_gram11_left : Option (Grid 12) := box5375_7_gram11_leftRows.map Grid.ofRows
private theorem box5375_7_gram11_left_eq : splitChild? row5375Orientation.signs box5375_7_gram10_left 0 0 10 11 (-62531524472871) false = box5375_7_gram11_left := by decide +kernel

private def box5375_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_7_gram10_left 0 0 10 11 (-62531524472871) true).map Grid.toRows)
private def box5375_7_gram11_right : Option (Grid 12) := box5375_7_gram11_rightRows.map Grid.ofRows
private theorem box5375_7_gram11_right_eq : splitChild? row5375Orientation.signs box5375_7_gram10_left 0 0 10 11 (-62531524472871) true = box5375_7_gram11_right := by decide +kernel

private def box5375_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram11_left.bind (run row5375Orientation.signs 8 0x81a6a154a17371535130a6b882b5a6855162506265b8b5a865a8a6b7a3b783b7b5a7a4b9b7a8b4a8))).map Grid.toRows)
private def box5375_7_gram12_run0 : Option (Grid 12) := box5375_7_gram12_run0Rows.map Grid.ofRows
private theorem box5375_7_gram12_run0_eq : (box5375_7_gram11_left.bind (run row5375Orientation.signs 8 0x81a6a154a17371535130a6b882b5a6855162506265b8b5a865a8a6b7a3b783b7b5a7a4b9b7a8b4a8)) = box5375_7_gram12_run0 := by decide +kernel

private def box5375_7_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram12_run0.bind (run row5375Orientation.signs 8 0x81a6a154a17371535130a6b882b5a6855162506265b8b5a8))).map Grid.toRows)
private def box5375_7_gram12_run8 : Option (Grid 12) := box5375_7_gram12_run8Rows.map Grid.ofRows
private theorem box5375_7_gram12_run8_eq : (box5375_7_gram12_run0.bind (run row5375Orientation.signs 8 0x81a6a154a17371535130a6b882b5a6855162506265b8b5a8)) = box5375_7_gram12_run8 := by decide +kernel

private def box5375_7_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram12_run8.bind (run row5375Orientation.signs 4 0x81a6a154a1737153))).map Grid.toRows)
private def box5375_7_gram12_run16 : Option (Grid 12) := box5375_7_gram12_run16Rows.map Grid.ofRows
private theorem box5375_7_gram12_run16_eq : (box5375_7_gram12_run8.bind (run row5375Orientation.signs 4 0x81a6a154a1737153)) = box5375_7_gram12_run16 := by decide +kernel

private theorem box5375_7_gram12_run : box5375_7_gram11_left.bind (run row5375Orientation.signs 20 0x81a6a154a17371535130a6b882b5a6855162506265b8b5a865a8a6b7a3b783b7b5a7a4b9b7a8b4a8) = box5375_7_gram12_run16 :=
  run_from_eq row5375Orientation.signs 8 12 0x81a6a154a17371535130a6b882b5a6855162506265b8b5a865a8a6b7a3b783b7b5a7a4b9b7a8b4a8 box5375_7_gram12_run0_eq (run_from_eq row5375Orientation.signs 8 4 0x81a6a154a17371535130a6b882b5a6855162506265b8b5a8 box5375_7_gram12_run8_eq (box5375_7_gram12_run16_eq))

private def box5375_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_7_gram12_run16 0 0 6 8 (-90745389818229) false).map Grid.toRows)
private def box5375_7_gram12_left : Option (Grid 12) := box5375_7_gram12_leftRows.map Grid.ofRows
private theorem box5375_7_gram12_left_eq : splitChild? row5375Orientation.signs box5375_7_gram12_run16 0 0 6 8 (-90745389818229) false = box5375_7_gram12_left := by decide +kernel

private def box5375_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_7_gram12_run16 0 0 6 8 (-90745389818229) true).map Grid.toRows)
private def box5375_7_gram12_right : Option (Grid 12) := box5375_7_gram12_rightRows.map Grid.ofRows
private theorem box5375_7_gram12_right_eq : splitChild? row5375Orientation.signs box5375_7_gram12_run16 0 0 6 8 (-90745389818229) true = box5375_7_gram12_right := by decide +kernel

private def box5375_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram12_left.bind (run row5375Orientation.signs 8 0x70858075506260528031837065b865a8a68780758062))).map Grid.toRows)
private def box5375_7_gram13_run0 : Option (Grid 12) := box5375_7_gram13_run0Rows.map Grid.ofRows
private theorem box5375_7_gram13_run0_eq : (box5375_7_gram12_left.bind (run row5375Orientation.signs 8 0x70858075506260528031837065b865a8a68780758062)) = box5375_7_gram13_run0 := by decide +kernel

private def box5375_7_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram13_run0.bind (run row5375Orientation.signs 3 0x708580755062))).map Grid.toRows)
private def box5375_7_gram13_run8 : Option (Grid 12) := box5375_7_gram13_run8Rows.map Grid.ofRows
private theorem box5375_7_gram13_run8_eq : (box5375_7_gram13_run0.bind (run row5375Orientation.signs 3 0x708580755062)) = box5375_7_gram13_run8 := by decide +kernel

private theorem box5375_7_gram13_run : box5375_7_gram12_left.bind (run row5375Orientation.signs 11 0x70858075506260528031837065b865a8a68780758062) = box5375_7_gram13_run8 :=
  run_from_eq row5375Orientation.signs 8 3 0x70858075506260528031837065b865a8a68780758062 box5375_7_gram13_run0_eq (box5375_7_gram13_run8_eq)

def box5375_7_gram13 : Tree 12 := .close 11 0x70858075506260528031837065b865a8a68780758062
private theorem box5375_7_gram13_checked : box5375_7_gram13.checkToFrom row5375Orientation.signs (fun _ => false) box5375_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box5375_7_gram13_run (by decide +kernel)

private def box5375_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram12_right.bind (run row5375Orientation.signs 8 0x831083a7a387a385807581625062826180318370827065b881a680758062))).map Grid.toRows)
private def box5375_7_gram14_run0 : Option (Grid 12) := box5375_7_gram14_run0Rows.map Grid.ofRows
private theorem box5375_7_gram14_run0_eq : (box5375_7_gram12_right.bind (run row5375Orientation.signs 8 0x831083a7a387a385807581625062826180318370827065b881a680758062)) = box5375_7_gram14_run0 := by decide +kernel

private def box5375_7_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram14_run0.bind (run row5375Orientation.signs 7 0x831083a7a387a385807581625062))).map Grid.toRows)
private def box5375_7_gram14_run8 : Option (Grid 12) := box5375_7_gram14_run8Rows.map Grid.ofRows
private theorem box5375_7_gram14_run8_eq : (box5375_7_gram14_run0.bind (run row5375Orientation.signs 7 0x831083a7a387a385807581625062)) = box5375_7_gram14_run8 := by decide +kernel

private theorem box5375_7_gram14_run : box5375_7_gram12_right.bind (run row5375Orientation.signs 15 0x831083a7a387a385807581625062826180318370827065b881a680758062) = box5375_7_gram14_run8 :=
  run_from_eq row5375Orientation.signs 8 7 0x831083a7a387a385807581625062826180318370827065b881a680758062 box5375_7_gram14_run0_eq (box5375_7_gram14_run8_eq)

def box5375_7_gram14 : Tree 12 := .close 15 0x831083a7a387a385807581625062826180318370827065b881a680758062
private theorem box5375_7_gram14_checked : box5375_7_gram14.checkToFrom row5375Orientation.signs (fun _ => false) box5375_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box5375_7_gram14_run (by decide +kernel)

def box5375_7_gram12 : Tree 12 := .split 20 0x81a6a154a17371535130a6b882b5a6855162506265b8b5a865a8a6b7a3b783b7b5a7a4b9b7a8b4a8 6 8 (-90745389818229) box5375_7_gram13 box5375_7_gram14
private theorem box5375_7_gram12_checked : box5375_7_gram12.checkToFrom row5375Orientation.signs (fun _ => false) box5375_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box5375_7_gram12_run box5375_7_gram12_left_eq box5375_7_gram12_right_eq box5375_7_gram13_checked box5375_7_gram14_checked

private def box5375_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram11_right.bind (run row5375Orientation.signs 8 0x4031437074504350431054b8b49540755062605265b8b5a8b5a7))).map Grid.toRows)
private def box5375_7_gram15_run0 : Option (Grid 12) := box5375_7_gram15_run0Rows.map Grid.ofRows
private theorem box5375_7_gram15_run0_eq : (box5375_7_gram11_right.bind (run row5375Orientation.signs 8 0x4031437074504350431054b8b49540755062605265b8b5a8b5a7)) = box5375_7_gram15_run0 := by decide +kernel

private def box5375_7_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram15_run0.bind (run row5375Orientation.signs 5 0x40314370745043504310))).map Grid.toRows)
private def box5375_7_gram15_run8 : Option (Grid 12) := box5375_7_gram15_run8Rows.map Grid.ofRows
private theorem box5375_7_gram15_run8_eq : (box5375_7_gram15_run0.bind (run row5375Orientation.signs 5 0x40314370745043504310)) = box5375_7_gram15_run8 := by decide +kernel

private theorem box5375_7_gram15_run : box5375_7_gram11_right.bind (run row5375Orientation.signs 13 0x4031437074504350431054b8b49540755062605265b8b5a8b5a7) = box5375_7_gram15_run8 :=
  run_from_eq row5375Orientation.signs 8 5 0x4031437074504350431054b8b49540755062605265b8b5a8b5a7 box5375_7_gram15_run0_eq (box5375_7_gram15_run8_eq)

def box5375_7_gram15 : Tree 12 := .close 13 0x4031437074504350431054b8b49540755062605265b8b5a8b5a7
private theorem box5375_7_gram15_checked : box5375_7_gram15.checkToFrom row5375Orientation.signs (fun _ => false) box5375_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box5375_7_gram15_run (by decide +kernel)

def box5375_7_gram11 : Tree 12 := .split 0 0x0 10 11 (-62531524472871) box5375_7_gram12 box5375_7_gram15
private theorem box5375_7_gram11_checked : box5375_7_gram11.checkToFrom row5375Orientation.signs (fun _ => false) box5375_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box5375_7_gram11_run box5375_7_gram11_left_eq box5375_7_gram11_right_eq box5375_7_gram12_checked box5375_7_gram15_checked

private def box5375_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram10_right.bind (run row5375Orientation.signs 1 0x8261))).map Grid.toRows)
private def box5375_7_gram16_run0 : Option (Grid 12) := box5375_7_gram16_run0Rows.map Grid.ofRows
private theorem box5375_7_gram16_run0_eq : (box5375_7_gram10_right.bind (run row5375Orientation.signs 1 0x8261)) = box5375_7_gram16_run0 := by decide +kernel

private theorem box5375_7_gram16_run : box5375_7_gram10_right.bind (run row5375Orientation.signs 1 0x8261) = box5375_7_gram16_run0 :=
  box5375_7_gram16_run0_eq

private def box5375_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_7_gram16_run0 0 0 10 11 (-62531524472871) false).map Grid.toRows)
private def box5375_7_gram16_left : Option (Grid 12) := box5375_7_gram16_leftRows.map Grid.ofRows
private theorem box5375_7_gram16_left_eq : splitChild? row5375Orientation.signs box5375_7_gram16_run0 0 0 10 11 (-62531524472871) false = box5375_7_gram16_left := by decide +kernel

private def box5375_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_7_gram16_run0 0 0 10 11 (-62531524472871) true).map Grid.toRows)
private def box5375_7_gram16_right : Option (Grid 12) := box5375_7_gram16_rightRows.map Grid.ofRows
private theorem box5375_7_gram16_right_eq : splitChild? row5375Orientation.signs box5375_7_gram16_run0 0 0 10 11 (-62531524472871) true = box5375_7_gram16_right := by decide +kernel

private def box5375_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram16_left.bind (run row5375Orientation.signs 8 0x95b782b5b5a8b5a783a597baa4b9b7a8b4a8a3b7))).map Grid.toRows)
private def box5375_7_gram17_run0 : Option (Grid 12) := box5375_7_gram17_run0Rows.map Grid.ofRows
private theorem box5375_7_gram17_run0_eq : (box5375_7_gram16_left.bind (run row5375Orientation.signs 8 0x95b782b5b5a8b5a783a597baa4b9b7a8b4a8a3b7)) = box5375_7_gram17_run0 := by decide +kernel

private def box5375_7_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram17_run0.bind (run row5375Orientation.signs 2 0x95b782b5))).map Grid.toRows)
private def box5375_7_gram17_run8 : Option (Grid 12) := box5375_7_gram17_run8Rows.map Grid.ofRows
private theorem box5375_7_gram17_run8_eq : (box5375_7_gram17_run0.bind (run row5375Orientation.signs 2 0x95b782b5)) = box5375_7_gram17_run8 := by decide +kernel

private theorem box5375_7_gram17_run : box5375_7_gram16_left.bind (run row5375Orientation.signs 10 0x95b782b5b5a8b5a783a597baa4b9b7a8b4a8a3b7) = box5375_7_gram17_run8 :=
  run_from_eq row5375Orientation.signs 8 2 0x95b782b5b5a8b5a783a597baa4b9b7a8b4a8a3b7 box5375_7_gram17_run0_eq (box5375_7_gram17_run8_eq)

private def box5375_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_7_gram17_run8 0 0 6 8 (-44346197587930) false).map Grid.toRows)
private def box5375_7_gram17_left : Option (Grid 12) := box5375_7_gram17_leftRows.map Grid.ofRows
private theorem box5375_7_gram17_left_eq : splitChild? row5375Orientation.signs box5375_7_gram17_run8 0 0 6 8 (-44346197587930) false = box5375_7_gram17_left := by decide +kernel

private def box5375_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_7_gram17_run8 0 0 6 8 (-44346197587930) true).map Grid.toRows)
private def box5375_7_gram17_right : Option (Grid 12) := box5375_7_gram17_rightRows.map Grid.ofRows
private theorem box5375_7_gram17_right_eq : splitChild? row5375Orientation.signs box5375_7_gram17_run8 0 0 6 8 (-44346197587930) true = box5375_7_gram17_right := by decide +kernel

private def box5375_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram17_left.bind (run row5375Orientation.signs 8 0x50b7b072b162b062b28682618162826565b8b1868162))).map Grid.toRows)
private def box5375_7_gram18_run0 : Option (Grid 12) := box5375_7_gram18_run0Rows.map Grid.ofRows
private theorem box5375_7_gram18_run0_eq : (box5375_7_gram17_left.bind (run row5375Orientation.signs 8 0x50b7b072b162b062b28682618162826565b8b1868162)) = box5375_7_gram18_run0 := by decide +kernel

private def box5375_7_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram18_run0.bind (run row5375Orientation.signs 3 0x50b7b072b162))).map Grid.toRows)
private def box5375_7_gram18_run8 : Option (Grid 12) := box5375_7_gram18_run8Rows.map Grid.ofRows
private theorem box5375_7_gram18_run8_eq : (box5375_7_gram18_run0.bind (run row5375Orientation.signs 3 0x50b7b072b162)) = box5375_7_gram18_run8 := by decide +kernel

private theorem box5375_7_gram18_run : box5375_7_gram17_left.bind (run row5375Orientation.signs 11 0x50b7b072b162b062b28682618162826565b8b1868162) = box5375_7_gram18_run8 :=
  run_from_eq row5375Orientation.signs 8 3 0x50b7b072b162b062b28682618162826565b8b1868162 box5375_7_gram18_run0_eq (box5375_7_gram18_run8_eq)

private def box5375_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_7_gram18_run8 0 0 10 11 (-83223985972917) false).map Grid.toRows)
private def box5375_7_gram18_left : Option (Grid 12) := box5375_7_gram18_leftRows.map Grid.ofRows
private theorem box5375_7_gram18_left_eq : splitChild? row5375Orientation.signs box5375_7_gram18_run8 0 0 10 11 (-83223985972917) false = box5375_7_gram18_left := by decide +kernel

private def box5375_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_7_gram18_run8 0 0 10 11 (-83223985972917) true).map Grid.toRows)
private def box5375_7_gram18_right : Option (Grid 12) := box5375_7_gram18_rightRows.map Grid.ofRows
private theorem box5375_7_gram18_right_eq : splitChild? row5375Orientation.signs box5375_7_gram18_run8 0 0 10 11 (-83223985972917) true = box5375_7_gram18_right := by decide +kernel

private def box5375_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram18_left.bind (run row5375Orientation.signs 8 0xb1949184816298ba98b791b782b5b18497bab7a8b5a8b4a8))).map Grid.toRows)
private def box5375_7_gram19_run0 : Option (Grid 12) := box5375_7_gram19_run0Rows.map Grid.ofRows
private theorem box5375_7_gram19_run0_eq : (box5375_7_gram18_left.bind (run row5375Orientation.signs 8 0xb1949184816298ba98b791b782b5b18497bab7a8b5a8b4a8)) = box5375_7_gram19_run0 := by decide +kernel

private def box5375_7_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram19_run0.bind (run row5375Orientation.signs 4 0xb1949184816298ba))).map Grid.toRows)
private def box5375_7_gram19_run8 : Option (Grid 12) := box5375_7_gram19_run8Rows.map Grid.ofRows
private theorem box5375_7_gram19_run8_eq : (box5375_7_gram19_run0.bind (run row5375Orientation.signs 4 0xb1949184816298ba)) = box5375_7_gram19_run8 := by decide +kernel

private theorem box5375_7_gram19_run : box5375_7_gram18_left.bind (run row5375Orientation.signs 12 0xb1949184816298ba98b791b782b5b18497bab7a8b5a8b4a8) = box5375_7_gram19_run8 :=
  run_from_eq row5375Orientation.signs 8 4 0xb1949184816298ba98b791b782b5b18497bab7a8b5a8b4a8 box5375_7_gram19_run0_eq (box5375_7_gram19_run8_eq)

def box5375_7_gram19 : Tree 12 := .close 12 0xb1949184816298ba98b791b782b5b18497bab7a8b5a8b4a8
private theorem box5375_7_gram19_checked : box5375_7_gram19.checkToFrom row5375Orientation.signs (fun _ => false) box5375_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box5375_7_gram19_run (by decide +kernel)

private def box5375_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram18_right.bind (run row5375Orientation.signs 8 0x304140b5b075506265b854b8b5a8b4a8))).map Grid.toRows)
private def box5375_7_gram20_run0 : Option (Grid 12) := box5375_7_gram20_run0Rows.map Grid.ofRows
private theorem box5375_7_gram20_run0_eq : (box5375_7_gram18_right.bind (run row5375Orientation.signs 8 0x304140b5b075506265b854b8b5a8b4a8)) = box5375_7_gram20_run0 := by decide +kernel

private theorem box5375_7_gram20_run : box5375_7_gram18_right.bind (run row5375Orientation.signs 8 0x304140b5b075506265b854b8b5a8b4a8) = box5375_7_gram20_run0 :=
  box5375_7_gram20_run0_eq

def box5375_7_gram20 : Tree 12 := .close 8 0x304140b5b075506265b854b8b5a8b4a8
private theorem box5375_7_gram20_checked : box5375_7_gram20.checkToFrom row5375Orientation.signs (fun _ => false) box5375_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box5375_7_gram20_run (by decide +kernel)

def box5375_7_gram18 : Tree 12 := .split 11 0x50b7b072b162b062b28682618162826565b8b1868162 10 11 (-83223985972917) box5375_7_gram19 box5375_7_gram20
private theorem box5375_7_gram18_checked : box5375_7_gram18.checkToFrom row5375Orientation.signs (fun _ => false) box5375_7_gram17_left = true :=
  Tree.checkToFrom_split_eq box5375_7_gram18_run box5375_7_gram18_left_eq box5375_7_gram18_right_eq box5375_7_gram19_checked box5375_7_gram20_checked

private def box5375_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram17_right.bind (run row5375Orientation.signs 8 0xb19491849153b1628162b4525142b261425193212130321042b893b792b732b791b798b6b2865186b376728551a4b184918476b3b16281628261213096ba76a832b7a68798b692b6b286a186b37676b3a1738162826196ba76a896b7a687a387b3767685a38583658265a6b865b8b186a685))).map Grid.toRows)
private def box5375_7_gram21_run0 : Option (Grid 12) := box5375_7_gram21_run0Rows.map Grid.ofRows
private theorem box5375_7_gram21_run0_eq : (box5375_7_gram17_right.bind (run row5375Orientation.signs 8 0xb19491849153b1628162b4525142b261425193212130321042b893b792b732b791b798b6b2865186b376728551a4b184918476b3b16281628261213096ba76a832b7a68798b692b6b286a186b37676b3a1738162826196ba76a896b7a687a387b3767685a38583658265a6b865b8b186a685)) = box5375_7_gram21_run0 := by decide +kernel

private def box5375_7_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram21_run0.bind (run row5375Orientation.signs 8 0xb19491849153b1628162b4525142b261425193212130321042b893b792b732b791b798b6b2865186b376728551a4b184918476b3b16281628261213096ba76a832b7a68798b692b6b286a186b37676b3a1738162826196ba76a896b7a687a387b376))).map Grid.toRows)
private def box5375_7_gram21_run8 : Option (Grid 12) := box5375_7_gram21_run8Rows.map Grid.ofRows
private theorem box5375_7_gram21_run8_eq : (box5375_7_gram21_run0.bind (run row5375Orientation.signs 8 0xb19491849153b1628162b4525142b261425193212130321042b893b792b732b791b798b6b2865186b376728551a4b184918476b3b16281628261213096ba76a832b7a68798b692b6b286a186b37676b3a1738162826196ba76a896b7a687a387b376)) = box5375_7_gram21_run8 := by decide +kernel

private def box5375_7_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram21_run8.bind (run row5375Orientation.signs 8 0xb19491849153b1628162b4525142b261425193212130321042b893b792b732b791b798b6b2865186b376728551a4b184918476b3b16281628261213096ba76a832b7a68798b692b6b286a186b37676b3a173))).map Grid.toRows)
private def box5375_7_gram21_run16 : Option (Grid 12) := box5375_7_gram21_run16Rows.map Grid.ofRows
private theorem box5375_7_gram21_run16_eq : (box5375_7_gram21_run8.bind (run row5375Orientation.signs 8 0xb19491849153b1628162b4525142b261425193212130321042b893b792b732b791b798b6b2865186b376728551a4b184918476b3b16281628261213096ba76a832b7a68798b692b6b286a186b37676b3a173)) = box5375_7_gram21_run16 := by decide +kernel

private def box5375_7_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram21_run16.bind (run row5375Orientation.signs 8 0xb19491849153b1628162b4525142b261425193212130321042b893b792b732b791b798b6b2865186b376728551a4b184918476b3b16281628261213096ba76a832b7))).map Grid.toRows)
private def box5375_7_gram21_run24 : Option (Grid 12) := box5375_7_gram21_run24Rows.map Grid.ofRows
private theorem box5375_7_gram21_run24_eq : (box5375_7_gram21_run16.bind (run row5375Orientation.signs 8 0xb19491849153b1628162b4525142b261425193212130321042b893b792b732b791b798b6b2865186b376728551a4b184918476b3b16281628261213096ba76a832b7)) = box5375_7_gram21_run24 := by decide +kernel

private def box5375_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram21_run24.bind (run row5375Orientation.signs 8 0xb19491849153b1628162b4525142b261425193212130321042b893b792b732b791b798b6b2865186b376728551a4b1849184))).map Grid.toRows)
private def box5375_7_gram21_run32 : Option (Grid 12) := box5375_7_gram21_run32Rows.map Grid.ofRows
private theorem box5375_7_gram21_run32_eq : (box5375_7_gram21_run24.bind (run row5375Orientation.signs 8 0xb19491849153b1628162b4525142b261425193212130321042b893b792b732b791b798b6b2865186b376728551a4b1849184)) = box5375_7_gram21_run32 := by decide +kernel

private def box5375_7_gram21_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram21_run32.bind (run row5375Orientation.signs 8 0xb19491849153b1628162b4525142b261425193212130321042b893b792b732b791b7))).map Grid.toRows)
private def box5375_7_gram21_run40 : Option (Grid 12) := box5375_7_gram21_run40Rows.map Grid.ofRows
private theorem box5375_7_gram21_run40_eq : (box5375_7_gram21_run32.bind (run row5375Orientation.signs 8 0xb19491849153b1628162b4525142b261425193212130321042b893b792b732b791b7)) = box5375_7_gram21_run40 := by decide +kernel

private def box5375_7_gram21_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram21_run40.bind (run row5375Orientation.signs 8 0xb19491849153b1628162b4525142b2614251))).map Grid.toRows)
private def box5375_7_gram21_run48 : Option (Grid 12) := box5375_7_gram21_run48Rows.map Grid.ofRows
private theorem box5375_7_gram21_run48_eq : (box5375_7_gram21_run40.bind (run row5375Orientation.signs 8 0xb19491849153b1628162b4525142b2614251)) = box5375_7_gram21_run48 := by decide +kernel

private def box5375_7_gram21_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram21_run48.bind (run row5375Orientation.signs 1 0xb194))).map Grid.toRows)
private def box5375_7_gram21_run56 : Option (Grid 12) := box5375_7_gram21_run56Rows.map Grid.ofRows
private theorem box5375_7_gram21_run56_eq : (box5375_7_gram21_run48.bind (run row5375Orientation.signs 1 0xb194)) = box5375_7_gram21_run56 := by decide +kernel

private theorem box5375_7_gram21_run : box5375_7_gram17_right.bind (run row5375Orientation.signs 57 0xb19491849153b1628162b4525142b261425193212130321042b893b792b732b791b798b6b2865186b376728551a4b184918476b3b16281628261213096ba76a832b7a68798b692b6b286a186b37676b3a1738162826196ba76a896b7a687a387b3767685a38583658265a6b865b8b186a685) = box5375_7_gram21_run56 :=
  run_from_eq row5375Orientation.signs 8 49 0xb19491849153b1628162b4525142b261425193212130321042b893b792b732b791b798b6b2865186b376728551a4b184918476b3b16281628261213096ba76a832b7a68798b692b6b286a186b37676b3a1738162826196ba76a896b7a687a387b3767685a38583658265a6b865b8b186a685 box5375_7_gram21_run0_eq (run_from_eq row5375Orientation.signs 8 41 0xb19491849153b1628162b4525142b261425193212130321042b893b792b732b791b798b6b2865186b376728551a4b184918476b3b16281628261213096ba76a832b7a68798b692b6b286a186b37676b3a1738162826196ba76a896b7a687a387b376 box5375_7_gram21_run8_eq (run_from_eq row5375Orientation.signs 8 33 0xb19491849153b1628162b4525142b261425193212130321042b893b792b732b791b798b6b2865186b376728551a4b184918476b3b16281628261213096ba76a832b7a68798b692b6b286a186b37676b3a173 box5375_7_gram21_run16_eq (run_from_eq row5375Orientation.signs 8 25 0xb19491849153b1628162b4525142b261425193212130321042b893b792b732b791b798b6b2865186b376728551a4b184918476b3b16281628261213096ba76a832b7 box5375_7_gram21_run24_eq (run_from_eq row5375Orientation.signs 8 17 0xb19491849153b1628162b4525142b261425193212130321042b893b792b732b791b798b6b2865186b376728551a4b1849184 box5375_7_gram21_run32_eq (run_from_eq row5375Orientation.signs 8 9 0xb19491849153b1628162b4525142b261425193212130321042b893b792b732b791b7 box5375_7_gram21_run40_eq (run_from_eq row5375Orientation.signs 8 1 0xb19491849153b1628162b4525142b2614251 box5375_7_gram21_run48_eq (box5375_7_gram21_run56_eq)))))))

def box5375_7_gram21 : Tree 12 := .close 57 0xb19491849153b1628162b4525142b261425193212130321042b893b792b732b791b798b6b2865186b376728551a4b184918476b3b16281628261213096ba76a832b7a68798b692b6b286a186b37676b3a1738162826196ba76a896b7a687a387b3767685a38583658265a6b865b8b186a685
private theorem box5375_7_gram21_checked : box5375_7_gram21.checkToFrom row5375Orientation.signs (fun _ => false) box5375_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box5375_7_gram21_run (by decide +kernel)

def box5375_7_gram17 : Tree 12 := .split 10 0x95b782b5b5a8b5a783a597baa4b9b7a8b4a8a3b7 6 8 (-44346197587930) box5375_7_gram18 box5375_7_gram21
private theorem box5375_7_gram17_checked : box5375_7_gram17.checkToFrom row5375Orientation.signs (fun _ => false) box5375_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box5375_7_gram17_run box5375_7_gram17_left_eq box5375_7_gram17_right_eq box5375_7_gram18_checked box5375_7_gram21_checked

private def box5375_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram16_right.bind (run row5375Orientation.signs 8 0x312021b6b184816282b5b495b285b5a8b5a7))).map Grid.toRows)
private def box5375_7_gram22_run0 : Option (Grid 12) := box5375_7_gram22_run0Rows.map Grid.ofRows
private theorem box5375_7_gram22_run0_eq : (box5375_7_gram16_right.bind (run row5375Orientation.signs 8 0x312021b6b184816282b5b495b285b5a8b5a7)) = box5375_7_gram22_run0 := by decide +kernel

private def box5375_7_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_7_gram22_run0.bind (run row5375Orientation.signs 1 0x3120))).map Grid.toRows)
private def box5375_7_gram22_run8 : Option (Grid 12) := box5375_7_gram22_run8Rows.map Grid.ofRows
private theorem box5375_7_gram22_run8_eq : (box5375_7_gram22_run0.bind (run row5375Orientation.signs 1 0x3120)) = box5375_7_gram22_run8 := by decide +kernel

private theorem box5375_7_gram22_run : box5375_7_gram16_right.bind (run row5375Orientation.signs 9 0x312021b6b184816282b5b495b285b5a8b5a7) = box5375_7_gram22_run8 :=
  run_from_eq row5375Orientation.signs 8 1 0x312021b6b184816282b5b495b285b5a8b5a7 box5375_7_gram22_run0_eq (box5375_7_gram22_run8_eq)

def box5375_7_gram22 : Tree 12 := .close 9 0x312021b6b184816282b5b495b285b5a8b5a7
private theorem box5375_7_gram22_checked : box5375_7_gram22.checkToFrom row5375Orientation.signs (fun _ => false) box5375_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box5375_7_gram22_run (by decide +kernel)

def box5375_7_gram16 : Tree 12 := .split 1 0x8261 10 11 (-62531524472871) box5375_7_gram17 box5375_7_gram22
private theorem box5375_7_gram16_checked : box5375_7_gram16.checkToFrom row5375Orientation.signs (fun _ => false) box5375_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box5375_7_gram16_run box5375_7_gram16_left_eq box5375_7_gram16_right_eq box5375_7_gram17_checked box5375_7_gram22_checked

def box5375_7_gram10 : Tree 12 := .split 0 0x0 6 8 (-67545793703079) box5375_7_gram11 box5375_7_gram16
private theorem box5375_7_gram10_checked : box5375_7_gram10.checkToFrom row5375Orientation.signs (fun _ => false) box5375_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box5375_7_gram10_run box5375_7_gram10_left_eq box5375_7_gram10_right_eq box5375_7_gram11_checked box5375_7_gram16_checked

def box5375_7_gram8 : Tree 12 := .split 21 0x716360327620321060322130321076b3326121303210326121303210326121303210b376326121303210 10 11 (-103916447472962) box5375_7_gram9 box5375_7_gram10
private theorem box5375_7_gram8_checked : box5375_7_gram8.checkToFrom row5375Orientation.signs (fun _ => false) box5375_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box5375_7_gram8_run box5375_7_gram8_left_eq box5375_7_gram8_right_eq box5375_7_gram9_checked box5375_7_gram10_checked

def box5375_7_gram0 : Tree 12 := .split 9 0x32612130321074a8ba875163326140315120 6 8 (-113944985933378) box5375_7_gram1 box5375_7_gram8
private theorem box5375_7_gram0_checked : box5375_7_gram0.checkToFrom row5375Orientation.signs (fun _ => false) box5375_7_start = true :=
  Tree.checkToFrom_split_eq box5375_7_gram0_run box5375_7_gram0_left_eq box5375_7_gram0_right_eq box5375_7_gram1_checked box5375_7_gram8_checked

def box5375_7 : CoherenceTree 12 := .box box5375_7_gram0

theorem box5375_7_checked : box5375_7.withAngles row5375Pattern row5375Orientation.signs row5375Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5375Pattern) (s := row5375Orientation.signs) (cuts := row5375Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box5375_7_gram0)
    box5375_7_start_eq box5375_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17549 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17549_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17549Pattern row17549Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box17549_1_start : Option (Grid 12) := box17549_1_startRows.map Grid.ofRows
private theorem box17549_1_start_eq : (some (angleStart row17549Pattern row17549Cuts (204157319045446, 204526754952379))) = box17549_1_start := by decide +kernel

private def box17549_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_1_start.bind (run row17549Orientation.signs 17 0x426521303210213032105097709564b264522130321097a5426564b2403121303210))).map Grid.toRows)
private def box17549_1_gram0_run0 : Option (Grid 12) := box17549_1_gram0_run0Rows.map Grid.ofRows
private theorem box17549_1_gram0_run0_eq : (box17549_1_start.bind (run row17549Orientation.signs 17 0x426521303210213032105097709564b264522130321097a5426564b2403121303210)) = box17549_1_gram0_run0 := by decide +kernel

private theorem box17549_1_gram0_run : box17549_1_start.bind (run row17549Orientation.signs 17 0x426521303210213032105097709564b264522130321097a5426564b2403121303210) = box17549_1_gram0_run0 :=
  box17549_1_gram0_run0_eq

private def box17549_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_1_gram0_run0 0 0 1 5 (112005162850217) false).map Grid.toRows)
private def box17549_1_gram0_left : Option (Grid 12) := box17549_1_gram0_leftRows.map Grid.ofRows
private theorem box17549_1_gram0_left_eq : splitChild? row17549Orientation.signs box17549_1_gram0_run0 0 0 1 5 (112005162850217) false = box17549_1_gram0_left := by decide +kernel

private def box17549_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_1_gram0_run0 0 0 1 5 (112005162850217) true).map Grid.toRows)
private def box17549_1_gram0_right : Option (Grid 12) := box17549_1_gram0_rightRows.map Grid.ofRows
private theorem box17549_1_gram0_right_eq : splitChild? row17549Orientation.signs box17549_1_gram0_run0 0 0 1 5 (112005162850217) true = box17549_1_gram0_right := by decide +kernel

private def box17549_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_1_gram0_left.bind (run row17549Orientation.signs 32 0x509770954265b08364b28072b062645261526052b34282b1504140314321213050977095324040314321213032405041403143213240403143212154426564b2645232104265215464b264524310426564b264524051))).map Grid.toRows)
private def box17549_1_gram1_run0 : Option (Grid 12) := box17549_1_gram1_run0Rows.map Grid.ofRows
private theorem box17549_1_gram1_run0_eq : (box17549_1_gram0_left.bind (run row17549Orientation.signs 32 0x509770954265b08364b28072b062645261526052b34282b1504140314321213050977095324040314321213032405041403143213240403143212154426564b2645232104265215464b264524310426564b264524051)) = box17549_1_gram1_run0 := by decide +kernel

private def box17549_1_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_1_gram1_run0.bind (run row17549Orientation.signs 11 0x509770954265b08364b28072b062645261526052b342))).map Grid.toRows)
private def box17549_1_gram1_run32 : Option (Grid 12) := box17549_1_gram1_run32Rows.map Grid.ofRows
private theorem box17549_1_gram1_run32_eq : (box17549_1_gram1_run0.bind (run row17549Orientation.signs 11 0x509770954265b08364b28072b062645261526052b342)) = box17549_1_gram1_run32 := by decide +kernel

private theorem box17549_1_gram1_run : box17549_1_gram0_left.bind (run row17549Orientation.signs 43 0x509770954265b08364b28072b062645261526052b34282b1504140314321213050977095324040314321213032405041403143213240403143212154426564b2645232104265215464b264524310426564b264524051) = box17549_1_gram1_run32 :=
  run_from_eq row17549Orientation.signs 32 11 0x509770954265b08364b28072b062645261526052b34282b1504140314321213050977095324040314321213032405041403143213240403143212154426564b2645232104265215464b264524310426564b264524051 box17549_1_gram1_run0_eq (box17549_1_gram1_run32_eq)

private def box17549_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_1_gram1_run32 0 0 1 2 (66352754682032) false).map Grid.toRows)
private def box17549_1_gram1_left : Option (Grid 12) := box17549_1_gram1_leftRows.map Grid.ofRows
private theorem box17549_1_gram1_left_eq : splitChild? row17549Orientation.signs box17549_1_gram1_run32 0 0 1 2 (66352754682032) false = box17549_1_gram1_left := by decide +kernel

private def box17549_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_1_gram1_run32 0 0 1 2 (66352754682032) true).map Grid.toRows)
private def box17549_1_gram1_right : Option (Grid 12) := box17549_1_gram1_rightRows.map Grid.ofRows
private theorem box17549_1_gram1_right_eq : splitChild? row17549Orientation.signs box17549_1_gram1_run32 0 0 1 2 (66352754682032) true = box17549_1_gram1_right := by decide +kernel

private def box17549_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_1_gram1_left.bind (run row17549Orientation.signs 32 0x90859875859398535342857198515341504140318521432182709160324081307130712051b621b650b6739570959175426598b3b083425364b261b28072645261526052b3425342b14285b182b1b261534150414031b5218521b32143214021b96032407120))).map Grid.toRows)
private def box17549_1_gram2_run0 : Option (Grid 12) := box17549_1_gram2_run0Rows.map Grid.ofRows
private theorem box17549_1_gram2_run0_eq : (box17549_1_gram1_left.bind (run row17549Orientation.signs 32 0x90859875859398535342857198515341504140318521432182709160324081307130712051b621b650b6739570959175426598b3b083425364b261b28072645261526052b3425342b14285b182b1b261534150414031b5218521b32143214021b96032407120)) = box17549_1_gram2_run0 := by decide +kernel

private def box17549_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_1_gram2_run0.bind (run row17549Orientation.signs 19 0x90859875859398535342857198515341504140318521432182709160324081307130712051b6))).map Grid.toRows)
private def box17549_1_gram2_run32 : Option (Grid 12) := box17549_1_gram2_run32Rows.map Grid.ofRows
private theorem box17549_1_gram2_run32_eq : (box17549_1_gram2_run0.bind (run row17549Orientation.signs 19 0x90859875859398535342857198515341504140318521432182709160324081307130712051b6)) = box17549_1_gram2_run32 := by decide +kernel

private theorem box17549_1_gram2_run : box17549_1_gram1_left.bind (run row17549Orientation.signs 51 0x90859875859398535342857198515341504140318521432182709160324081307130712051b621b650b6739570959175426598b3b083425364b261b28072645261526052b3425342b14285b182b1b261534150414031b5218521b32143214021b96032407120) = box17549_1_gram2_run32 :=
  run_from_eq row17549Orientation.signs 32 19 0x90859875859398535342857198515341504140318521432182709160324081307130712051b621b650b6739570959175426598b3b083425364b261b28072645261526052b3425342b14285b182b1b261534150414031b5218521b32143214021b96032407120 box17549_1_gram2_run0_eq (box17549_1_gram2_run32_eq)

def box17549_1_gram2 : Tree 12 := .close 51 0x90859875859398535342857198515341504140318521432182709160324081307130712051b621b650b6739570959175426598b3b083425364b261b28072645261526052b3425342b14285b182b1b261534150414031b5218521b32143214021b96032407120
private theorem box17549_1_gram2_checked : box17549_1_gram2.checkToFrom row17549Orientation.signs (fun _ => false) box17549_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box17549_1_gram2_run (by decide +kernel)

private def box17549_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_1_gram1_right.bind (run row17549Orientation.signs 7 0x652121b661b26152b26121303210))).map Grid.toRows)
private def box17549_1_gram3_run0 : Option (Grid 12) := box17549_1_gram3_run0Rows.map Grid.ofRows
private theorem box17549_1_gram3_run0_eq : (box17549_1_gram1_right.bind (run row17549Orientation.signs 7 0x652121b661b26152b26121303210)) = box17549_1_gram3_run0 := by decide +kernel

private theorem box17549_1_gram3_run : box17549_1_gram1_right.bind (run row17549Orientation.signs 7 0x652121b661b26152b26121303210) = box17549_1_gram3_run0 :=
  box17549_1_gram3_run0_eq

def box17549_1_gram3 : Tree 12 := .close 7 0x652121b661b26152b26121303210
private theorem box17549_1_gram3_checked : box17549_1_gram3.checkToFrom row17549Orientation.signs (fun _ => false) box17549_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box17549_1_gram3_run (by decide +kernel)

def box17549_1_gram1 : Tree 12 := .split 43 0x509770954265b08364b28072b062645261526052b34282b1504140314321213050977095324040314321213032405041403143213240403143212154426564b2645232104265215464b264524310426564b264524051 1 2 (66352754682032) box17549_1_gram2 box17549_1_gram3
private theorem box17549_1_gram1_checked : box17549_1_gram1.checkToFrom row17549Orientation.signs (fun _ => false) box17549_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box17549_1_gram1_run box17549_1_gram1_left_eq box17549_1_gram1_right_eq box17549_1_gram2_checked box17549_1_gram3_checked

private def box17549_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_1_gram0_right.bind (run row17549Orientation.signs 30 0x4265b56464b2645242656452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452))).map Grid.toRows)
private def box17549_1_gram4_run0 : Option (Grid 12) := box17549_1_gram4_run0Rows.map Grid.ofRows
private theorem box17549_1_gram4_run0_eq : (box17549_1_gram0_right.bind (run row17549Orientation.signs 30 0x4265b56464b2645242656452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452)) = box17549_1_gram4_run0 := by decide +kernel

private theorem box17549_1_gram4_run : box17549_1_gram0_right.bind (run row17549Orientation.signs 30 0x4265b56464b2645242656452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452) = box17549_1_gram4_run0 :=
  box17549_1_gram4_run0_eq

private def box17549_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_1_gram4_run0 0 0 1 2 (81845625570824) false).map Grid.toRows)
private def box17549_1_gram4_left : Option (Grid 12) := box17549_1_gram4_leftRows.map Grid.ofRows
private theorem box17549_1_gram4_left_eq : splitChild? row17549Orientation.signs box17549_1_gram4_run0 0 0 1 2 (81845625570824) false = box17549_1_gram4_left := by decide +kernel

private def box17549_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_1_gram4_run0 0 0 1 2 (81845625570824) true).map Grid.toRows)
private def box17549_1_gram4_right : Option (Grid 12) := box17549_1_gram4_rightRows.map Grid.ofRows
private theorem box17549_1_gram4_right_eq : splitChild? row17549Orientation.signs box17549_1_gram4_run0 0 0 1 2 (81845625570824) true = box17549_1_gram4_right := by decide +kernel

private def box17549_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_1_gram4_left.bind (run row17549Orientation.signs 9 0x4321324040314321324082b1403143213210))).map Grid.toRows)
private def box17549_1_gram5_run0 : Option (Grid 12) := box17549_1_gram5_run0Rows.map Grid.ofRows
private theorem box17549_1_gram5_run0_eq : (box17549_1_gram4_left.bind (run row17549Orientation.signs 9 0x4321324040314321324082b1403143213210)) = box17549_1_gram5_run0 := by decide +kernel

private theorem box17549_1_gram5_run : box17549_1_gram4_left.bind (run row17549Orientation.signs 9 0x4321324040314321324082b1403143213210) = box17549_1_gram5_run0 :=
  box17549_1_gram5_run0_eq

private def box17549_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_1_gram5_run0 0 0 1 5 (158265958901298) false).map Grid.toRows)
private def box17549_1_gram5_left : Option (Grid 12) := box17549_1_gram5_leftRows.map Grid.ofRows
private theorem box17549_1_gram5_left_eq : splitChild? row17549Orientation.signs box17549_1_gram5_run0 0 0 1 5 (158265958901298) false = box17549_1_gram5_left := by decide +kernel

private def box17549_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_1_gram5_run0 0 0 1 5 (158265958901298) true).map Grid.toRows)
private def box17549_1_gram5_right : Option (Grid 12) := box17549_1_gram5_rightRows.map Grid.ofRows
private theorem box17549_1_gram5_right_eq : splitChild? row17549Orientation.signs box17549_1_gram5_run0 0 0 1 5 (158265958901298) true = box17549_1_gram5_right := by decide +kernel

private def box17549_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_1_gram5_left.bind (run row17549Orientation.signs 13 0x3287739582b1534153214321213032877395b1545341b5215321))).map Grid.toRows)
private def box17549_1_gram6_run0 : Option (Grid 12) := box17549_1_gram6_run0Rows.map Grid.ofRows
private theorem box17549_1_gram6_run0_eq : (box17549_1_gram5_left.bind (run row17549Orientation.signs 13 0x3287739582b1534153214321213032877395b1545341b5215321)) = box17549_1_gram6_run0 := by decide +kernel

private theorem box17549_1_gram6_run : box17549_1_gram5_left.bind (run row17549Orientation.signs 13 0x3287739582b1534153214321213032877395b1545341b5215321) = box17549_1_gram6_run0 :=
  box17549_1_gram6_run0_eq

def box17549_1_gram6 : Tree 12 := .close 13 0x3287739582b1534153214321213032877395b1545341b5215321
private theorem box17549_1_gram6_checked : box17549_1_gram6.checkToFrom row17549Orientation.signs (fun _ => false) box17549_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box17549_1_gram6_run (by decide +kernel)

private def box17549_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_1_gram5_right.bind (run row17549Orientation.signs 21 0x73b8b795b3424321b9603240b083b342b042a341403143213240b0838072b34240314321402171202154))).map Grid.toRows)
private def box17549_1_gram7_run0 : Option (Grid 12) := box17549_1_gram7_run0Rows.map Grid.ofRows
private theorem box17549_1_gram7_run0_eq : (box17549_1_gram5_right.bind (run row17549Orientation.signs 21 0x73b8b795b3424321b9603240b083b342b042a341403143213240b0838072b34240314321402171202154)) = box17549_1_gram7_run0 := by decide +kernel

private theorem box17549_1_gram7_run : box17549_1_gram5_right.bind (run row17549Orientation.signs 21 0x73b8b795b3424321b9603240b083b342b042a341403143213240b0838072b34240314321402171202154) = box17549_1_gram7_run0 :=
  box17549_1_gram7_run0_eq

private def box17549_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_1_gram7_run0 0 0 1 2 (51661361610454) false).map Grid.toRows)
private def box17549_1_gram7_left : Option (Grid 12) := box17549_1_gram7_leftRows.map Grid.ofRows
private theorem box17549_1_gram7_left_eq : splitChild? row17549Orientation.signs box17549_1_gram7_run0 0 0 1 2 (51661361610454) false = box17549_1_gram7_left := by decide +kernel

private def box17549_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_1_gram7_run0 0 0 1 2 (51661361610454) true).map Grid.toRows)
private def box17549_1_gram7_right : Option (Grid 12) := box17549_1_gram7_rightRows.map Grid.ofRows
private theorem box17549_1_gram7_right_eq : splitChild? row17549Orientation.signs box17549_1_gram7_run0 0 0 1 2 (51661361610454) true = box17549_1_gram7_right := by decide +kernel

private def box17549_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_1_gram7_left.bind (run row17549Orientation.signs 13 0x3287739582b1532132405310b142514240314321502140214210))).map Grid.toRows)
private def box17549_1_gram8_run0 : Option (Grid 12) := box17549_1_gram8_run0Rows.map Grid.ofRows
private theorem box17549_1_gram8_run0_eq : (box17549_1_gram7_left.bind (run row17549Orientation.signs 13 0x3287739582b1532132405310b142514240314321502140214210)) = box17549_1_gram8_run0 := by decide +kernel

private theorem box17549_1_gram8_run : box17549_1_gram7_left.bind (run row17549Orientation.signs 13 0x3287739582b1532132405310b142514240314321502140214210) = box17549_1_gram8_run0 :=
  box17549_1_gram8_run0_eq

def box17549_1_gram8 : Tree 12 := .close 13 0x3287739582b1532132405310b142514240314321502140214210
private theorem box17549_1_gram8_checked : box17549_1_gram8.checkToFrom row17549Orientation.signs (fun _ => false) box17549_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box17549_1_gram8_run (by decide +kernel)

private def box17549_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_1_gram7_right.bind (run row17549Orientation.signs 32 0xb781b790b960b09797a571a49753a14370b2a372753274327032b781b021b96073b871a4b083a243a143b342b142b7327432b78173b8a3957395a37571a44253a1437182b342b142b732743271328231b3215321432153203210))).map Grid.toRows)
private def box17549_1_gram9_run0 : Option (Grid 12) := box17549_1_gram9_run0Rows.map Grid.ofRows
private theorem box17549_1_gram9_run0_eq : (box17549_1_gram7_right.bind (run row17549Orientation.signs 32 0xb781b790b960b09797a571a49753a14370b2a372753274327032b781b021b96073b871a4b083a243a143b342b142b7327432b78173b8a3957395a37571a44253a1437182b342b142b732743271328231b3215321432153203210)) = box17549_1_gram9_run0 := by decide +kernel

private def box17549_1_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_1_gram9_run0.bind (run row17549Orientation.signs 13 0xb781b790b960b09797a571a49753a14370b2a372753274327032))).map Grid.toRows)
private def box17549_1_gram9_run32 : Option (Grid 12) := box17549_1_gram9_run32Rows.map Grid.ofRows
private theorem box17549_1_gram9_run32_eq : (box17549_1_gram9_run0.bind (run row17549Orientation.signs 13 0xb781b790b960b09797a571a49753a14370b2a372753274327032)) = box17549_1_gram9_run32 := by decide +kernel

private theorem box17549_1_gram9_run : box17549_1_gram7_right.bind (run row17549Orientation.signs 45 0xb781b790b960b09797a571a49753a14370b2a372753274327032b781b021b96073b871a4b083a243a143b342b142b7327432b78173b8a3957395a37571a44253a1437182b342b142b732743271328231b3215321432153203210) = box17549_1_gram9_run32 :=
  run_from_eq row17549Orientation.signs 32 13 0xb781b790b960b09797a571a49753a14370b2a372753274327032b781b021b96073b871a4b083a243a143b342b142b7327432b78173b8a3957395a37571a44253a1437182b342b142b732743271328231b3215321432153203210 box17549_1_gram9_run0_eq (box17549_1_gram9_run32_eq)

def box17549_1_gram9 : Tree 12 := .close 45 0xb781b790b960b09797a571a49753a14370b2a372753274327032b781b021b96073b871a4b083a243a143b342b142b7327432b78173b8a3957395a37571a44253a1437182b342b142b732743271328231b3215321432153203210
private theorem box17549_1_gram9_checked : box17549_1_gram9.checkToFrom row17549Orientation.signs (fun _ => false) box17549_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box17549_1_gram9_run (by decide +kernel)

def box17549_1_gram7 : Tree 12 := .split 21 0x73b8b795b3424321b9603240b083b342b042a341403143213240b0838072b34240314321402171202154 1 2 (51661361610454) box17549_1_gram8 box17549_1_gram9
private theorem box17549_1_gram7_checked : box17549_1_gram7.checkToFrom row17549Orientation.signs (fun _ => false) box17549_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box17549_1_gram7_run box17549_1_gram7_left_eq box17549_1_gram7_right_eq box17549_1_gram8_checked box17549_1_gram9_checked

def box17549_1_gram5 : Tree 12 := .split 9 0x4321324040314321324082b1403143213210 1 5 (158265958901298) box17549_1_gram6 box17549_1_gram7
private theorem box17549_1_gram5_checked : box17549_1_gram5.checkToFrom row17549Orientation.signs (fun _ => false) box17549_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box17549_1_gram5_run box17549_1_gram5_left_eq box17549_1_gram5_right_eq box17549_1_gram6_checked box17549_1_gram7_checked

private def box17549_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_1_gram4_right.bind (run row17549Orientation.signs 17 0x814384b243b281b2b382843282b1b2818231432121303210813282b1823121303210))).map Grid.toRows)
private def box17549_1_gram10_run0 : Option (Grid 12) := box17549_1_gram10_run0Rows.map Grid.ofRows
private theorem box17549_1_gram10_run0_eq : (box17549_1_gram4_right.bind (run row17549Orientation.signs 17 0x814384b243b281b2b382843282b1b2818231432121303210813282b1823121303210)) = box17549_1_gram10_run0 := by decide +kernel

private theorem box17549_1_gram10_run : box17549_1_gram4_right.bind (run row17549Orientation.signs 17 0x814384b243b281b2b382843282b1b2818231432121303210813282b1823121303210) = box17549_1_gram10_run0 :=
  box17549_1_gram10_run0_eq

def box17549_1_gram10 : Tree 12 := .close 17 0x814384b243b281b2b382843282b1b2818231432121303210813282b1823121303210
private theorem box17549_1_gram10_checked : box17549_1_gram10.checkToFrom row17549Orientation.signs (fun _ => false) box17549_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box17549_1_gram10_run (by decide +kernel)

def box17549_1_gram4 : Tree 12 := .split 30 0x4265b56464b2645242656452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452 1 2 (81845625570824) box17549_1_gram5 box17549_1_gram10
private theorem box17549_1_gram4_checked : box17549_1_gram4.checkToFrom row17549Orientation.signs (fun _ => false) box17549_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box17549_1_gram4_run box17549_1_gram4_left_eq box17549_1_gram4_right_eq box17549_1_gram5_checked box17549_1_gram10_checked

def box17549_1_gram0 : Tree 12 := .split 17 0x426521303210213032105097709564b264522130321097a5426564b2403121303210 1 5 (112005162850217) box17549_1_gram1 box17549_1_gram4
private theorem box17549_1_gram0_checked : box17549_1_gram0.checkToFrom row17549Orientation.signs (fun _ => false) box17549_1_start = true :=
  Tree.checkToFrom_split_eq box17549_1_gram0_run box17549_1_gram0_left_eq box17549_1_gram0_right_eq box17549_1_gram1_checked box17549_1_gram4_checked

def box17549_1 : CoherenceTree 12 := .box box17549_1_gram0

theorem box17549_1_checked : box17549_1.withAngles row17549Pattern row17549Orientation.signs row17549Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17549Pattern) (s := row17549Orientation.signs) (cuts := row17549Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box17549_1_gram0)
    box17549_1_start_eq box17549_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

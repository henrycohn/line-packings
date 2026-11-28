module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5375Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5375Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5375 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5375_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5375Pattern row5375Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box5375_6_start : Option (Grid 12) := box5375_6_startRows.map Grid.ofRows
private theorem box5375_6_start_eq : (some (angleStart row5375Pattern row5375Cuts (206004498580110, 206373934487043))) = box5375_6_start := by decide +kernel

private def box5375_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_start.bind (run row5375Orientation.signs 8 0x32612130321032612130321032612130321032612130321074a8ba87b0735163326140312130))).map Grid.toRows)
private def box5375_6_gram0_run0 : Option (Grid 12) := box5375_6_gram0_run0Rows.map Grid.ofRows
private theorem box5375_6_gram0_run0_eq : (box5375_6_start.bind (run row5375Orientation.signs 8 0x32612130321032612130321032612130321032612130321074a8ba87b0735163326140312130)) = box5375_6_gram0_run0 := by decide +kernel

private def box5375_6_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram0_run0.bind (run row5375Orientation.signs 8 0x32612130321032612130321032612130321032612130))).map Grid.toRows)
private def box5375_6_gram0_run8 : Option (Grid 12) := box5375_6_gram0_run8Rows.map Grid.ofRows
private theorem box5375_6_gram0_run8_eq : (box5375_6_gram0_run0.bind (run row5375Orientation.signs 8 0x32612130321032612130321032612130321032612130)) = box5375_6_gram0_run8 := by decide +kernel

private def box5375_6_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram0_run8.bind (run row5375Orientation.signs 3 0x326121303210))).map Grid.toRows)
private def box5375_6_gram0_run16 : Option (Grid 12) := box5375_6_gram0_run16Rows.map Grid.ofRows
private theorem box5375_6_gram0_run16_eq : (box5375_6_gram0_run8.bind (run row5375Orientation.signs 3 0x326121303210)) = box5375_6_gram0_run16 := by decide +kernel

private theorem box5375_6_gram0_run : box5375_6_start.bind (run row5375Orientation.signs 19 0x32612130321032612130321032612130321032612130321074a8ba87b0735163326140312130) = box5375_6_gram0_run16 :=
  run_from_eq row5375Orientation.signs 8 11 0x32612130321032612130321032612130321032612130321074a8ba87b0735163326140312130 box5375_6_gram0_run0_eq (run_from_eq row5375Orientation.signs 8 3 0x32612130321032612130321032612130321032612130 box5375_6_gram0_run8_eq (box5375_6_gram0_run16_eq))

private def box5375_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_6_gram0_run16 0 0 6 8 (-113219021286511) false).map Grid.toRows)
private def box5375_6_gram0_left : Option (Grid 12) := box5375_6_gram0_leftRows.map Grid.ofRows
private theorem box5375_6_gram0_left_eq : splitChild? row5375Orientation.signs box5375_6_gram0_run16 0 0 6 8 (-113219021286511) false = box5375_6_gram0_left := by decide +kernel

private def box5375_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_6_gram0_run16 0 0 6 8 (-113219021286511) true).map Grid.toRows)
private def box5375_6_gram0_right : Option (Grid 12) := box5375_6_gram0_rightRows.map Grid.ofRows
private theorem box5375_6_gram0_right_eq : splitChild? row5375Orientation.signs box5375_6_gram0_run16 0 0 6 8 (-113219021286511) true = box5375_6_gram0_right := by decide +kernel

private def box5375_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram0_left.bind (run row5375Orientation.signs 5 0xa6877620603221303210))).map Grid.toRows)
private def box5375_6_gram1_run0 : Option (Grid 12) := box5375_6_gram1_run0Rows.map Grid.ofRows
private theorem box5375_6_gram1_run0_eq : (box5375_6_gram0_left.bind (run row5375Orientation.signs 5 0xa6877620603221303210)) = box5375_6_gram1_run0 := by decide +kernel

private theorem box5375_6_gram1_run : box5375_6_gram0_left.bind (run row5375Orientation.signs 5 0xa6877620603221303210) = box5375_6_gram1_run0 :=
  box5375_6_gram1_run0_eq

private def box5375_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_6_gram1_run0 0 0 10 11 (-104095320998795) false).map Grid.toRows)
private def box5375_6_gram1_left : Option (Grid 12) := box5375_6_gram1_leftRows.map Grid.ofRows
private theorem box5375_6_gram1_left_eq : splitChild? row5375Orientation.signs box5375_6_gram1_run0 0 0 10 11 (-104095320998795) false = box5375_6_gram1_left := by decide +kernel

private def box5375_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_6_gram1_run0 0 0 10 11 (-104095320998795) true).map Grid.toRows)
private def box5375_6_gram1_right : Option (Grid 12) := box5375_6_gram1_rightRows.map Grid.ofRows
private theorem box5375_6_gram1_right_eq : splitChild? row5375Orientation.signs box5375_6_gram1_run0 0 0 10 11 (-104095320998795) true = box5375_6_gram1_right := by decide +kernel

private def box5375_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram1_left.bind (run row5375Orientation.signs 8 0x654154316521213032a7438751877185518481745164a25481545142425164b874a854a865b742a5518481747163a4b976b874a864a854a8a3b774a5ba84a4b9b7a9b4a9b5a8b4a8))).map Grid.toRows)
private def box5375_6_gram2_run0 : Option (Grid 12) := box5375_6_gram2_run0Rows.map Grid.ofRows
private theorem box5375_6_gram2_run0_eq : (box5375_6_gram1_left.bind (run row5375Orientation.signs 8 0x654154316521213032a7438751877185518481745164a25481545142425164b874a854a865b742a5518481747163a4b976b874a864a854a8a3b774a5ba84a4b9b7a9b4a9b5a8b4a8)) = box5375_6_gram2_run0 := by decide +kernel

private def box5375_6_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram2_run0.bind (run row5375Orientation.signs 8 0x654154316521213032a7438751877185518481745164a25481545142425164b874a854a865b742a5518481747163a4b976b874a864a854a8))).map Grid.toRows)
private def box5375_6_gram2_run8 : Option (Grid 12) := box5375_6_gram2_run8Rows.map Grid.ofRows
private theorem box5375_6_gram2_run8_eq : (box5375_6_gram2_run0.bind (run row5375Orientation.signs 8 0x654154316521213032a7438751877185518481745164a25481545142425164b874a854a865b742a5518481747163a4b976b874a864a854a8)) = box5375_6_gram2_run8 := by decide +kernel

private def box5375_6_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram2_run8.bind (run row5375Orientation.signs 8 0x654154316521213032a7438751877185518481745164a25481545142425164b874a854a865b742a5))).map Grid.toRows)
private def box5375_6_gram2_run16 : Option (Grid 12) := box5375_6_gram2_run16Rows.map Grid.ofRows
private theorem box5375_6_gram2_run16_eq : (box5375_6_gram2_run8.bind (run row5375Orientation.signs 8 0x654154316521213032a7438751877185518481745164a25481545142425164b874a854a865b742a5)) = box5375_6_gram2_run16 := by decide +kernel

private def box5375_6_gram2_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram2_run16.bind (run row5375Orientation.signs 8 0x654154316521213032a7438751877185518481745164a254))).map Grid.toRows)
private def box5375_6_gram2_run24 : Option (Grid 12) := box5375_6_gram2_run24Rows.map Grid.ofRows
private theorem box5375_6_gram2_run24_eq : (box5375_6_gram2_run16.bind (run row5375Orientation.signs 8 0x654154316521213032a7438751877185518481745164a254)) = box5375_6_gram2_run24 := by decide +kernel

private def box5375_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram2_run24.bind (run row5375Orientation.signs 4 0x6541543165212130))).map Grid.toRows)
private def box5375_6_gram2_run32 : Option (Grid 12) := box5375_6_gram2_run32Rows.map Grid.ofRows
private theorem box5375_6_gram2_run32_eq : (box5375_6_gram2_run24.bind (run row5375Orientation.signs 4 0x6541543165212130)) = box5375_6_gram2_run32 := by decide +kernel

private theorem box5375_6_gram2_run : box5375_6_gram1_left.bind (run row5375Orientation.signs 36 0x654154316521213032a7438751877185518481745164a25481545142425164b874a854a865b742a5518481747163a4b976b874a864a854a8a3b774a5ba84a4b9b7a9b4a9b5a8b4a8) = box5375_6_gram2_run32 :=
  run_from_eq row5375Orientation.signs 8 28 0x654154316521213032a7438751877185518481745164a25481545142425164b874a854a865b742a5518481747163a4b976b874a864a854a8a3b774a5ba84a4b9b7a9b4a9b5a8b4a8 box5375_6_gram2_run0_eq (run_from_eq row5375Orientation.signs 8 20 0x654154316521213032a7438751877185518481745164a25481545142425164b874a854a865b742a5518481747163a4b976b874a864a854a8 box5375_6_gram2_run8_eq (run_from_eq row5375Orientation.signs 8 12 0x654154316521213032a7438751877185518481745164a25481545142425164b874a854a865b742a5 box5375_6_gram2_run16_eq (run_from_eq row5375Orientation.signs 8 4 0x654154316521213032a7438751877185518481745164a254 box5375_6_gram2_run24_eq (box5375_6_gram2_run32_eq))))

def box5375_6_gram2 : Tree 12 := .close 36 0x654154316521213032a7438751877185518481745164a25481545142425164b874a854a865b742a5518481747163a4b976b874a864a854a8a3b774a5ba84a4b9b7a9b4a9b5a8b4a8
private theorem box5375_6_gram2_checked : box5375_6_gram2.checkToFrom row5375Orientation.signs (fun _ => false) box5375_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box5375_6_gram2_run (by decide +kernel)

private def box5375_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram1_right.bind (run row5375Orientation.signs 1 0xb5a7))).map Grid.toRows)
private def box5375_6_gram3_run0 : Option (Grid 12) := box5375_6_gram3_run0Rows.map Grid.ofRows
private theorem box5375_6_gram3_run0_eq : (box5375_6_gram1_right.bind (run row5375Orientation.signs 1 0xb5a7)) = box5375_6_gram3_run0 := by decide +kernel

private theorem box5375_6_gram3_run : box5375_6_gram1_right.bind (run row5375Orientation.signs 1 0xb5a7) = box5375_6_gram3_run0 :=
  box5375_6_gram3_run0_eq

private def box5375_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_6_gram3_run0 0 0 6 8 (-159796477886777) false).map Grid.toRows)
private def box5375_6_gram3_left : Option (Grid 12) := box5375_6_gram3_leftRows.map Grid.ofRows
private theorem box5375_6_gram3_left_eq : splitChild? row5375Orientation.signs box5375_6_gram3_run0 0 0 6 8 (-159796477886777) false = box5375_6_gram3_left := by decide +kernel

private def box5375_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_6_gram3_run0 0 0 6 8 (-159796477886777) true).map Grid.toRows)
private def box5375_6_gram3_right : Option (Grid 12) := box5375_6_gram3_rightRows.map Grid.ofRows
private theorem box5375_6_gram3_right_eq : splitChild? row5375Orientation.signs box5375_6_gram3_run0 0 0 6 8 (-159796477886777) true = box5375_6_gram3_right := by decide +kernel

private def box5375_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram3_left.bind (run row5375Orientation.signs 3 0x2063607276b8))).map Grid.toRows)
private def box5375_6_gram4_run0 : Option (Grid 12) := box5375_6_gram4_run0Rows.map Grid.ofRows
private theorem box5375_6_gram4_run0_eq : (box5375_6_gram3_left.bind (run row5375Orientation.signs 3 0x2063607276b8)) = box5375_6_gram4_run0 := by decide +kernel

private theorem box5375_6_gram4_run : box5375_6_gram3_left.bind (run row5375Orientation.signs 3 0x2063607276b8) = box5375_6_gram4_run0 :=
  box5375_6_gram4_run0_eq

def box5375_6_gram4 : Tree 12 := .close 3 0x2063607276b8
private theorem box5375_6_gram4_checked : box5375_6_gram4.checkToFrom row5375Orientation.signs (fun _ => false) box5375_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box5375_6_gram4_run (by decide +kernel)

private def box5375_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram3_right.bind (run row5375Orientation.signs 3 0x65a7768565b8))).map Grid.toRows)
private def box5375_6_gram5_run0 : Option (Grid 12) := box5375_6_gram5_run0Rows.map Grid.ofRows
private theorem box5375_6_gram5_run0_eq : (box5375_6_gram3_right.bind (run row5375Orientation.signs 3 0x65a7768565b8)) = box5375_6_gram5_run0 := by decide +kernel

private theorem box5375_6_gram5_run : box5375_6_gram3_right.bind (run row5375Orientation.signs 3 0x65a7768565b8) = box5375_6_gram5_run0 :=
  box5375_6_gram5_run0_eq

private def box5375_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_6_gram5_run0 0 0 10 11 (-62079714542387) false).map Grid.toRows)
private def box5375_6_gram5_left : Option (Grid 12) := box5375_6_gram5_leftRows.map Grid.ofRows
private theorem box5375_6_gram5_left_eq : splitChild? row5375Orientation.signs box5375_6_gram5_run0 0 0 10 11 (-62079714542387) false = box5375_6_gram5_left := by decide +kernel

private def box5375_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_6_gram5_run0 0 0 10 11 (-62079714542387) true).map Grid.toRows)
private def box5375_6_gram5_right : Option (Grid 12) := box5375_6_gram5_rightRows.map Grid.ofRows
private theorem box5375_6_gram5_right_eq : splitChild? row5375Orientation.signs box5375_6_gram5_run0 0 0 10 11 (-62079714542387) true = box5375_6_gram5_right := by decide +kernel

private def box5375_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram5_left.bind (run row5375Orientation.signs 8 0xa085a0758075a06580625062605265b8b5a8b5a765a776b8b7a8))).map Grid.toRows)
private def box5375_6_gram6_run0 : Option (Grid 12) := box5375_6_gram6_run0Rows.map Grid.ofRows
private theorem box5375_6_gram6_run0_eq : (box5375_6_gram5_left.bind (run row5375Orientation.signs 8 0xa085a0758075a06580625062605265b8b5a8b5a765a776b8b7a8)) = box5375_6_gram6_run0 := by decide +kernel

private def box5375_6_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram6_run0.bind (run row5375Orientation.signs 5 0xa085a0758075a0658062))).map Grid.toRows)
private def box5375_6_gram6_run8 : Option (Grid 12) := box5375_6_gram6_run8Rows.map Grid.ofRows
private theorem box5375_6_gram6_run8_eq : (box5375_6_gram6_run0.bind (run row5375Orientation.signs 5 0xa085a0758075a0658062)) = box5375_6_gram6_run8 := by decide +kernel

private theorem box5375_6_gram6_run : box5375_6_gram5_left.bind (run row5375Orientation.signs 13 0xa085a0758075a06580625062605265b8b5a8b5a765a776b8b7a8) = box5375_6_gram6_run8 :=
  run_from_eq row5375Orientation.signs 8 5 0xa085a0758075a06580625062605265b8b5a8b5a765a776b8b7a8 box5375_6_gram6_run0_eq (box5375_6_gram6_run8_eq)

def box5375_6_gram6 : Tree 12 := .close 13 0xa085a0758075a06580625062605265b8b5a8b5a765a776b8b7a8
private theorem box5375_6_gram6_checked : box5375_6_gram6.checkToFrom row5375Orientation.signs (fun _ => false) box5375_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box5375_6_gram6_run (by decide +kernel)

private def box5375_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram5_right.bind (run row5375Orientation.signs 3 0x65b8b5a8b5a7))).map Grid.toRows)
private def box5375_6_gram7_run0 : Option (Grid 12) := box5375_6_gram7_run0Rows.map Grid.ofRows
private theorem box5375_6_gram7_run0_eq : (box5375_6_gram5_right.bind (run row5375Orientation.signs 3 0x65b8b5a8b5a7)) = box5375_6_gram7_run0 := by decide +kernel

private theorem box5375_6_gram7_run : box5375_6_gram5_right.bind (run row5375Orientation.signs 3 0x65b8b5a8b5a7) = box5375_6_gram7_run0 :=
  box5375_6_gram7_run0_eq

def box5375_6_gram7 : Tree 12 := .close 3 0x65b8b5a8b5a7
private theorem box5375_6_gram7_checked : box5375_6_gram7.checkToFrom row5375Orientation.signs (fun _ => false) box5375_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box5375_6_gram7_run (by decide +kernel)

def box5375_6_gram5 : Tree 12 := .split 3 0x65a7768565b8 10 11 (-62079714542387) box5375_6_gram6 box5375_6_gram7
private theorem box5375_6_gram5_checked : box5375_6_gram5.checkToFrom row5375Orientation.signs (fun _ => false) box5375_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box5375_6_gram5_run box5375_6_gram5_left_eq box5375_6_gram5_right_eq box5375_6_gram6_checked box5375_6_gram7_checked

def box5375_6_gram3 : Tree 12 := .split 1 0xb5a7 6 8 (-159796477886777) box5375_6_gram4 box5375_6_gram5
private theorem box5375_6_gram3_checked : box5375_6_gram3.checkToFrom row5375Orientation.signs (fun _ => false) box5375_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box5375_6_gram3_run box5375_6_gram3_left_eq box5375_6_gram3_right_eq box5375_6_gram4_checked box5375_6_gram5_checked

def box5375_6_gram1 : Tree 12 := .split 5 0xa6877620603221303210 10 11 (-104095320998795) box5375_6_gram2 box5375_6_gram3
private theorem box5375_6_gram1_checked : box5375_6_gram1.checkToFrom row5375Orientation.signs (fun _ => false) box5375_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box5375_6_gram1_run box5375_6_gram1_left_eq box5375_6_gram1_right_eq box5375_6_gram2_checked box5375_6_gram3_checked

private def box5375_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram0_right.bind (run row5375Orientation.signs 8 0x76b371633210b37676b3213076203210b37676b3603232612130762032106032326121303210b376326121303210))).map Grid.toRows)
private def box5375_6_gram8_run0 : Option (Grid 12) := box5375_6_gram8_run0Rows.map Grid.ofRows
private theorem box5375_6_gram8_run0_eq : (box5375_6_gram0_right.bind (run row5375Orientation.signs 8 0x76b371633210b37676b3213076203210b37676b3603232612130762032106032326121303210b376326121303210)) = box5375_6_gram8_run0 := by decide +kernel

private def box5375_6_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram8_run0.bind (run row5375Orientation.signs 8 0x76b371633210b37676b3213076203210b37676b360323261213076203210))).map Grid.toRows)
private def box5375_6_gram8_run8 : Option (Grid 12) := box5375_6_gram8_run8Rows.map Grid.ofRows
private theorem box5375_6_gram8_run8_eq : (box5375_6_gram8_run0.bind (run row5375Orientation.signs 8 0x76b371633210b37676b3213076203210b37676b360323261213076203210)) = box5375_6_gram8_run8 := by decide +kernel

private def box5375_6_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram8_run8.bind (run row5375Orientation.signs 7 0x76b371633210b37676b321307620))).map Grid.toRows)
private def box5375_6_gram8_run16 : Option (Grid 12) := box5375_6_gram8_run16Rows.map Grid.ofRows
private theorem box5375_6_gram8_run16_eq : (box5375_6_gram8_run8.bind (run row5375Orientation.signs 7 0x76b371633210b37676b321307620)) = box5375_6_gram8_run16 := by decide +kernel

private theorem box5375_6_gram8_run : box5375_6_gram0_right.bind (run row5375Orientation.signs 23 0x76b371633210b37676b3213076203210b37676b3603232612130762032106032326121303210b376326121303210) = box5375_6_gram8_run16 :=
  run_from_eq row5375Orientation.signs 8 15 0x76b371633210b37676b3213076203210b37676b3603232612130762032106032326121303210b376326121303210 box5375_6_gram8_run0_eq (run_from_eq row5375Orientation.signs 8 7 0x76b371633210b37676b3213076203210b37676b360323261213076203210 box5375_6_gram8_run8_eq (box5375_6_gram8_run16_eq))

private def box5375_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_6_gram8_run16 0 0 10 11 (-104095320998795) false).map Grid.toRows)
private def box5375_6_gram8_left : Option (Grid 12) := box5375_6_gram8_leftRows.map Grid.ofRows
private theorem box5375_6_gram8_left_eq : splitChild? row5375Orientation.signs box5375_6_gram8_run16 0 0 10 11 (-104095320998795) false = box5375_6_gram8_left := by decide +kernel

private def box5375_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_6_gram8_run16 0 0 10 11 (-104095320998795) true).map Grid.toRows)
private def box5375_6_gram8_right : Option (Grid 12) := box5375_6_gram8_rightRows.map Grid.ofRows
private theorem box5375_6_gram8_right_eq : splitChild? row5375Orientation.signs box5375_6_gram8_run16 0 0 10 11 (-104095320998795) true = box5375_6_gram8_right := by decide +kernel

private def box5375_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram8_left.bind (run row5375Orientation.signs 8 0x54314387518751b6b1847184817481545142425174a854a842a551848174a4b974a854a874a5ba84a4b9b4a965b8b5a8b4a8))).map Grid.toRows)
private def box5375_6_gram9_run0 : Option (Grid 12) := box5375_6_gram9_run0Rows.map Grid.ofRows
private theorem box5375_6_gram9_run0_eq : (box5375_6_gram8_left.bind (run row5375Orientation.signs 8 0x54314387518751b6b1847184817481545142425174a854a842a551848174a4b974a854a874a5ba84a4b9b4a965b8b5a8b4a8)) = box5375_6_gram9_run0 := by decide +kernel

private def box5375_6_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram9_run0.bind (run row5375Orientation.signs 8 0x54314387518751b6b1847184817481545142425174a854a842a551848174a4b974a8))).map Grid.toRows)
private def box5375_6_gram9_run8 : Option (Grid 12) := box5375_6_gram9_run8Rows.map Grid.ofRows
private theorem box5375_6_gram9_run8_eq : (box5375_6_gram9_run0.bind (run row5375Orientation.signs 8 0x54314387518751b6b1847184817481545142425174a854a842a551848174a4b974a8)) = box5375_6_gram9_run8 := by decide +kernel

private def box5375_6_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram9_run8.bind (run row5375Orientation.signs 8 0x54314387518751b6b1847184817481545142))).map Grid.toRows)
private def box5375_6_gram9_run16 : Option (Grid 12) := box5375_6_gram9_run16Rows.map Grid.ofRows
private theorem box5375_6_gram9_run16_eq : (box5375_6_gram9_run8.bind (run row5375Orientation.signs 8 0x54314387518751b6b1847184817481545142)) = box5375_6_gram9_run16 := by decide +kernel

private def box5375_6_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram9_run16.bind (run row5375Orientation.signs 1 0x5431))).map Grid.toRows)
private def box5375_6_gram9_run24 : Option (Grid 12) := box5375_6_gram9_run24Rows.map Grid.ofRows
private theorem box5375_6_gram9_run24_eq : (box5375_6_gram9_run16.bind (run row5375Orientation.signs 1 0x5431)) = box5375_6_gram9_run24 := by decide +kernel

private theorem box5375_6_gram9_run : box5375_6_gram8_left.bind (run row5375Orientation.signs 25 0x54314387518751b6b1847184817481545142425174a854a842a551848174a4b974a854a874a5ba84a4b9b4a965b8b5a8b4a8) = box5375_6_gram9_run24 :=
  run_from_eq row5375Orientation.signs 8 17 0x54314387518751b6b1847184817481545142425174a854a842a551848174a4b974a854a874a5ba84a4b9b4a965b8b5a8b4a8 box5375_6_gram9_run0_eq (run_from_eq row5375Orientation.signs 8 9 0x54314387518751b6b1847184817481545142425174a854a842a551848174a4b974a8 box5375_6_gram9_run8_eq (run_from_eq row5375Orientation.signs 8 1 0x54314387518751b6b1847184817481545142 box5375_6_gram9_run16_eq (box5375_6_gram9_run24_eq)))

def box5375_6_gram9 : Tree 12 := .close 25 0x54314387518751b6b1847184817481545142425174a854a842a551848174a4b974a854a874a5ba84a4b9b4a965b8b5a8b4a8
private theorem box5375_6_gram9_checked : box5375_6_gram9.checkToFrom row5375Orientation.signs (fun _ => false) box5375_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box5375_6_gram9_run (by decide +kernel)

private theorem box5375_6_gram10_run : box5375_6_gram8_right.bind (run row5375Orientation.signs 0 0x0) = box5375_6_gram8_right :=
  run_from_zero row5375Orientation.signs 0 box5375_6_gram8_right

private def box5375_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_6_gram8_right 0 0 6 8 (-66641564686245) false).map Grid.toRows)
private def box5375_6_gram10_left : Option (Grid 12) := box5375_6_gram10_leftRows.map Grid.ofRows
private theorem box5375_6_gram10_left_eq : splitChild? row5375Orientation.signs box5375_6_gram8_right 0 0 6 8 (-66641564686245) false = box5375_6_gram10_left := by decide +kernel

private def box5375_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_6_gram8_right 0 0 6 8 (-66641564686245) true).map Grid.toRows)
private def box5375_6_gram10_right : Option (Grid 12) := box5375_6_gram10_rightRows.map Grid.ofRows
private theorem box5375_6_gram10_right_eq : splitChild? row5375Orientation.signs box5375_6_gram8_right 0 0 6 8 (-66641564686245) true = box5375_6_gram10_right := by decide +kernel

private theorem box5375_6_gram11_run : box5375_6_gram10_left.bind (run row5375Orientation.signs 0 0x0) = box5375_6_gram10_left :=
  run_from_zero row5375Orientation.signs 0 box5375_6_gram10_left

private def box5375_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_6_gram10_left 0 0 10 11 (-62079714542387) false).map Grid.toRows)
private def box5375_6_gram11_left : Option (Grid 12) := box5375_6_gram11_leftRows.map Grid.ofRows
private theorem box5375_6_gram11_left_eq : splitChild? row5375Orientation.signs box5375_6_gram10_left 0 0 10 11 (-62079714542387) false = box5375_6_gram11_left := by decide +kernel

private def box5375_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_6_gram10_left 0 0 10 11 (-62079714542387) true).map Grid.toRows)
private def box5375_6_gram11_right : Option (Grid 12) := box5375_6_gram11_rightRows.map Grid.ofRows
private theorem box5375_6_gram11_right_eq : splitChild? row5375Orientation.signs box5375_6_gram10_left 0 0 10 11 (-62079714542387) true = box5375_6_gram11_right := by decide +kernel

private def box5375_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram11_left.bind (run row5375Orientation.signs 8 0xb18481a6a154a17371535130a6b882b5a6855162506265b8b5a8a6b7a3b783b7b5a7a4b9b7a8b4a8))).map Grid.toRows)
private def box5375_6_gram12_run0 : Option (Grid 12) := box5375_6_gram12_run0Rows.map Grid.ofRows
private theorem box5375_6_gram12_run0_eq : (box5375_6_gram11_left.bind (run row5375Orientation.signs 8 0xb18481a6a154a17371535130a6b882b5a6855162506265b8b5a8a6b7a3b783b7b5a7a4b9b7a8b4a8)) = box5375_6_gram12_run0 := by decide +kernel

private def box5375_6_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram12_run0.bind (run row5375Orientation.signs 8 0xb18481a6a154a17371535130a6b882b5a6855162506265b8))).map Grid.toRows)
private def box5375_6_gram12_run8 : Option (Grid 12) := box5375_6_gram12_run8Rows.map Grid.ofRows
private theorem box5375_6_gram12_run8_eq : (box5375_6_gram12_run0.bind (run row5375Orientation.signs 8 0xb18481a6a154a17371535130a6b882b5a6855162506265b8)) = box5375_6_gram12_run8 := by decide +kernel

private def box5375_6_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram12_run8.bind (run row5375Orientation.signs 4 0xb18481a6a154a173))).map Grid.toRows)
private def box5375_6_gram12_run16 : Option (Grid 12) := box5375_6_gram12_run16Rows.map Grid.ofRows
private theorem box5375_6_gram12_run16_eq : (box5375_6_gram12_run8.bind (run row5375Orientation.signs 4 0xb18481a6a154a173)) = box5375_6_gram12_run16 := by decide +kernel

private theorem box5375_6_gram12_run : box5375_6_gram11_left.bind (run row5375Orientation.signs 20 0xb18481a6a154a17371535130a6b882b5a6855162506265b8b5a8a6b7a3b783b7b5a7a4b9b7a8b4a8) = box5375_6_gram12_run16 :=
  run_from_eq row5375Orientation.signs 8 12 0xb18481a6a154a17371535130a6b882b5a6855162506265b8b5a8a6b7a3b783b7b5a7a4b9b7a8b4a8 box5375_6_gram12_run0_eq (run_from_eq row5375Orientation.signs 8 4 0xb18481a6a154a17371535130a6b882b5a6855162506265b8 box5375_6_gram12_run8_eq (box5375_6_gram12_run16_eq))

private def box5375_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_6_gram12_run16 0 0 6 8 (-89930292986378) false).map Grid.toRows)
private def box5375_6_gram12_left : Option (Grid 12) := box5375_6_gram12_leftRows.map Grid.ofRows
private theorem box5375_6_gram12_left_eq : splitChild? row5375Orientation.signs box5375_6_gram12_run16 0 0 6 8 (-89930292986378) false = box5375_6_gram12_left := by decide +kernel

private def box5375_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_6_gram12_run16 0 0 6 8 (-89930292986378) true).map Grid.toRows)
private def box5375_6_gram12_right : Option (Grid 12) := box5375_6_gram12_rightRows.map Grid.ofRows
private theorem box5375_6_gram12_right_eq : splitChild? row5375Orientation.signs box5375_6_gram12_run16 0 0 6 8 (-89930292986378) true = box5375_6_gram12_right := by decide +kernel

private def box5375_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram12_left.bind (run row5375Orientation.signs 8 0x70858075506260528031837065b865a850b7b08780758062))).map Grid.toRows)
private def box5375_6_gram13_run0 : Option (Grid 12) := box5375_6_gram13_run0Rows.map Grid.ofRows
private theorem box5375_6_gram13_run0_eq : (box5375_6_gram12_left.bind (run row5375Orientation.signs 8 0x70858075506260528031837065b865a850b7b08780758062)) = box5375_6_gram13_run0 := by decide +kernel

private def box5375_6_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram13_run0.bind (run row5375Orientation.signs 4 0x7085807550626052))).map Grid.toRows)
private def box5375_6_gram13_run8 : Option (Grid 12) := box5375_6_gram13_run8Rows.map Grid.ofRows
private theorem box5375_6_gram13_run8_eq : (box5375_6_gram13_run0.bind (run row5375Orientation.signs 4 0x7085807550626052)) = box5375_6_gram13_run8 := by decide +kernel

private theorem box5375_6_gram13_run : box5375_6_gram12_left.bind (run row5375Orientation.signs 12 0x70858075506260528031837065b865a850b7b08780758062) = box5375_6_gram13_run8 :=
  run_from_eq row5375Orientation.signs 8 4 0x70858075506260528031837065b865a850b7b08780758062 box5375_6_gram13_run0_eq (box5375_6_gram13_run8_eq)

def box5375_6_gram13 : Tree 12 := .close 12 0x70858075506260528031837065b865a850b7b08780758062
private theorem box5375_6_gram13_checked : box5375_6_gram13.checkToFrom row5375Orientation.signs (fun _ => false) box5375_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box5375_6_gram13_run (by decide +kernel)

private def box5375_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram12_right.bind (run row5375Orientation.signs 8 0xa1b6b1a6a186a154a621a120a0b75187b08781a6a285a08580758265658280628261))).map Grid.toRows)
private def box5375_6_gram14_run0 : Option (Grid 12) := box5375_6_gram14_run0Rows.map Grid.ofRows
private theorem box5375_6_gram14_run0_eq : (box5375_6_gram12_right.bind (run row5375Orientation.signs 8 0xa1b6b1a6a186a154a621a120a0b75187b08781a6a285a08580758265658280628261)) = box5375_6_gram14_run0 := by decide +kernel

private def box5375_6_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram14_run0.bind (run row5375Orientation.signs 8 0xa1b6b1a6a186a154a621a120a0b75187b087))).map Grid.toRows)
private def box5375_6_gram14_run8 : Option (Grid 12) := box5375_6_gram14_run8Rows.map Grid.ofRows
private theorem box5375_6_gram14_run8_eq : (box5375_6_gram14_run0.bind (run row5375Orientation.signs 8 0xa1b6b1a6a186a154a621a120a0b75187b087)) = box5375_6_gram14_run8 := by decide +kernel

private def box5375_6_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram14_run8.bind (run row5375Orientation.signs 1 0xa1b6))).map Grid.toRows)
private def box5375_6_gram14_run16 : Option (Grid 12) := box5375_6_gram14_run16Rows.map Grid.ofRows
private theorem box5375_6_gram14_run16_eq : (box5375_6_gram14_run8.bind (run row5375Orientation.signs 1 0xa1b6)) = box5375_6_gram14_run16 := by decide +kernel

private theorem box5375_6_gram14_run : box5375_6_gram12_right.bind (run row5375Orientation.signs 17 0xa1b6b1a6a186a154a621a120a0b75187b08781a6a285a08580758265658280628261) = box5375_6_gram14_run16 :=
  run_from_eq row5375Orientation.signs 8 9 0xa1b6b1a6a186a154a621a120a0b75187b08781a6a285a08580758265658280628261 box5375_6_gram14_run0_eq (run_from_eq row5375Orientation.signs 8 1 0xa1b6b1a6a186a154a621a120a0b75187b087 box5375_6_gram14_run8_eq (box5375_6_gram14_run16_eq))

def box5375_6_gram14 : Tree 12 := .close 17 0xa1b6b1a6a186a154a621a120a0b75187b08781a6a285a08580758265658280628261
private theorem box5375_6_gram14_checked : box5375_6_gram14.checkToFrom row5375Orientation.signs (fun _ => false) box5375_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box5375_6_gram14_run (by decide +kernel)

def box5375_6_gram12 : Tree 12 := .split 20 0xb18481a6a154a17371535130a6b882b5a6855162506265b8b5a8a6b7a3b783b7b5a7a4b9b7a8b4a8 6 8 (-89930292986378) box5375_6_gram13 box5375_6_gram14
private theorem box5375_6_gram12_checked : box5375_6_gram12.checkToFrom row5375Orientation.signs (fun _ => false) box5375_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box5375_6_gram12_run box5375_6_gram12_left_eq box5375_6_gram12_right_eq box5375_6_gram13_checked box5375_6_gram14_checked

private def box5375_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram11_right.bind (run row5375Orientation.signs 8 0x4031437074504350431054b8b49540755062605265b8b5a8b5a7))).map Grid.toRows)
private def box5375_6_gram15_run0 : Option (Grid 12) := box5375_6_gram15_run0Rows.map Grid.ofRows
private theorem box5375_6_gram15_run0_eq : (box5375_6_gram11_right.bind (run row5375Orientation.signs 8 0x4031437074504350431054b8b49540755062605265b8b5a8b5a7)) = box5375_6_gram15_run0 := by decide +kernel

private def box5375_6_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram15_run0.bind (run row5375Orientation.signs 5 0x40314370745043504310))).map Grid.toRows)
private def box5375_6_gram15_run8 : Option (Grid 12) := box5375_6_gram15_run8Rows.map Grid.ofRows
private theorem box5375_6_gram15_run8_eq : (box5375_6_gram15_run0.bind (run row5375Orientation.signs 5 0x40314370745043504310)) = box5375_6_gram15_run8 := by decide +kernel

private theorem box5375_6_gram15_run : box5375_6_gram11_right.bind (run row5375Orientation.signs 13 0x4031437074504350431054b8b49540755062605265b8b5a8b5a7) = box5375_6_gram15_run8 :=
  run_from_eq row5375Orientation.signs 8 5 0x4031437074504350431054b8b49540755062605265b8b5a8b5a7 box5375_6_gram15_run0_eq (box5375_6_gram15_run8_eq)

def box5375_6_gram15 : Tree 12 := .close 13 0x4031437074504350431054b8b49540755062605265b8b5a8b5a7
private theorem box5375_6_gram15_checked : box5375_6_gram15.checkToFrom row5375Orientation.signs (fun _ => false) box5375_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box5375_6_gram15_run (by decide +kernel)

def box5375_6_gram11 : Tree 12 := .split 0 0x0 10 11 (-62079714542387) box5375_6_gram12 box5375_6_gram15
private theorem box5375_6_gram11_checked : box5375_6_gram11.checkToFrom row5375Orientation.signs (fun _ => false) box5375_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box5375_6_gram11_run box5375_6_gram11_left_eq box5375_6_gram11_right_eq box5375_6_gram12_checked box5375_6_gram15_checked

private def box5375_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram10_right.bind (run row5375Orientation.signs 1 0x8261))).map Grid.toRows)
private def box5375_6_gram16_run0 : Option (Grid 12) := box5375_6_gram16_run0Rows.map Grid.ofRows
private theorem box5375_6_gram16_run0_eq : (box5375_6_gram10_right.bind (run row5375Orientation.signs 1 0x8261)) = box5375_6_gram16_run0 := by decide +kernel

private theorem box5375_6_gram16_run : box5375_6_gram10_right.bind (run row5375Orientation.signs 1 0x8261) = box5375_6_gram16_run0 :=
  box5375_6_gram16_run0_eq

private def box5375_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_6_gram16_run0 0 0 10 11 (-62079714542387) false).map Grid.toRows)
private def box5375_6_gram16_left : Option (Grid 12) := box5375_6_gram16_leftRows.map Grid.ofRows
private theorem box5375_6_gram16_left_eq : splitChild? row5375Orientation.signs box5375_6_gram16_run0 0 0 10 11 (-62079714542387) false = box5375_6_gram16_left := by decide +kernel

private def box5375_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_6_gram16_run0 0 0 10 11 (-62079714542387) true).map Grid.toRows)
private def box5375_6_gram16_right : Option (Grid 12) := box5375_6_gram16_rightRows.map Grid.ofRows
private theorem box5375_6_gram16_right_eq : splitChild? row5375Orientation.signs box5375_6_gram16_run0 0 0 10 11 (-62079714542387) true = box5375_6_gram16_right := by decide +kernel

private def box5375_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram16_left.bind (run row5375Orientation.signs 8 0x82b5b5a8b5a783a597baa4b965b8b7a8b5a8b4a8a3b7))).map Grid.toRows)
private def box5375_6_gram17_run0 : Option (Grid 12) := box5375_6_gram17_run0Rows.map Grid.ofRows
private theorem box5375_6_gram17_run0_eq : (box5375_6_gram16_left.bind (run row5375Orientation.signs 8 0x82b5b5a8b5a783a597baa4b965b8b7a8b5a8b4a8a3b7)) = box5375_6_gram17_run0 := by decide +kernel

private def box5375_6_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram17_run0.bind (run row5375Orientation.signs 3 0x82b5b5a8b5a7))).map Grid.toRows)
private def box5375_6_gram17_run8 : Option (Grid 12) := box5375_6_gram17_run8Rows.map Grid.ofRows
private theorem box5375_6_gram17_run8_eq : (box5375_6_gram17_run0.bind (run row5375Orientation.signs 3 0x82b5b5a8b5a7)) = box5375_6_gram17_run8 := by decide +kernel

private theorem box5375_6_gram17_run : box5375_6_gram16_left.bind (run row5375Orientation.signs 11 0x82b5b5a8b5a783a597baa4b965b8b7a8b5a8b4a8a3b7) = box5375_6_gram17_run8 :=
  run_from_eq row5375Orientation.signs 8 3 0x82b5b5a8b5a783a597baa4b965b8b7a8b5a8b4a8a3b7 box5375_6_gram17_run0_eq (box5375_6_gram17_run8_eq)

private def box5375_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_6_gram17_run8 0 0 6 8 (-43352836386112) false).map Grid.toRows)
private def box5375_6_gram17_left : Option (Grid 12) := box5375_6_gram17_leftRows.map Grid.ofRows
private theorem box5375_6_gram17_left_eq : splitChild? row5375Orientation.signs box5375_6_gram17_run8 0 0 6 8 (-43352836386112) false = box5375_6_gram17_left := by decide +kernel

private def box5375_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_6_gram17_run8 0 0 6 8 (-43352836386112) true).map Grid.toRows)
private def box5375_6_gram17_right : Option (Grid 12) := box5375_6_gram17_rightRows.map Grid.ofRows
private theorem box5375_6_gram17_right_eq : splitChild? row5375Orientation.signs box5375_6_gram17_run8 0 0 6 8 (-43352836386112) true = box5375_6_gram17_right := by decide +kernel

private def box5375_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram17_left.bind (run row5375Orientation.signs 8 0x512050b75163b072b162b06265b8b286b186a68581628261))).map Grid.toRows)
private def box5375_6_gram18_run0 : Option (Grid 12) := box5375_6_gram18_run0Rows.map Grid.ofRows
private theorem box5375_6_gram18_run0_eq : (box5375_6_gram17_left.bind (run row5375Orientation.signs 8 0x512050b75163b072b162b06265b8b286b186a68581628261)) = box5375_6_gram18_run0 := by decide +kernel

private def box5375_6_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram18_run0.bind (run row5375Orientation.signs 4 0x512050b75163b072))).map Grid.toRows)
private def box5375_6_gram18_run8 : Option (Grid 12) := box5375_6_gram18_run8Rows.map Grid.ofRows
private theorem box5375_6_gram18_run8_eq : (box5375_6_gram18_run0.bind (run row5375Orientation.signs 4 0x512050b75163b072)) = box5375_6_gram18_run8 := by decide +kernel

private theorem box5375_6_gram18_run : box5375_6_gram17_left.bind (run row5375Orientation.signs 12 0x512050b75163b072b162b06265b8b286b186a68581628261) = box5375_6_gram18_run8 :=
  run_from_eq row5375Orientation.signs 8 4 0x512050b75163b072b162b06265b8b286b186a68581628261 box5375_6_gram18_run0_eq (box5375_6_gram18_run8_eq)

private def box5375_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_6_gram18_run8 0 0 10 11 (-83087517770591) false).map Grid.toRows)
private def box5375_6_gram18_left : Option (Grid 12) := box5375_6_gram18_leftRows.map Grid.ofRows
private theorem box5375_6_gram18_left_eq : splitChild? row5375Orientation.signs box5375_6_gram18_run8 0 0 10 11 (-83087517770591) false = box5375_6_gram18_left := by decide +kernel

private def box5375_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_6_gram18_run8 0 0 10 11 (-83087517770591) true).map Grid.toRows)
private def box5375_6_gram18_right : Option (Grid 12) := box5375_6_gram18_rightRows.map Grid.ofRows
private theorem box5375_6_gram18_right_eq : splitChild? row5375Orientation.signs box5375_6_gram18_run8 0 0 10 11 (-83087517770591) true = box5375_6_gram18_right := by decide +kernel

private def box5375_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram18_left.bind (run row5375Orientation.signs 8 0x9184816298ba98b791b782b5b18497bab7a8b5a8b4a8))).map Grid.toRows)
private def box5375_6_gram19_run0 : Option (Grid 12) := box5375_6_gram19_run0Rows.map Grid.ofRows
private theorem box5375_6_gram19_run0_eq : (box5375_6_gram18_left.bind (run row5375Orientation.signs 8 0x9184816298ba98b791b782b5b18497bab7a8b5a8b4a8)) = box5375_6_gram19_run0 := by decide +kernel

private def box5375_6_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram19_run0.bind (run row5375Orientation.signs 3 0x9184816298ba))).map Grid.toRows)
private def box5375_6_gram19_run8 : Option (Grid 12) := box5375_6_gram19_run8Rows.map Grid.ofRows
private theorem box5375_6_gram19_run8_eq : (box5375_6_gram19_run0.bind (run row5375Orientation.signs 3 0x9184816298ba)) = box5375_6_gram19_run8 := by decide +kernel

private theorem box5375_6_gram19_run : box5375_6_gram18_left.bind (run row5375Orientation.signs 11 0x9184816298ba98b791b782b5b18497bab7a8b5a8b4a8) = box5375_6_gram19_run8 :=
  run_from_eq row5375Orientation.signs 8 3 0x9184816298ba98b791b782b5b18497bab7a8b5a8b4a8 box5375_6_gram19_run0_eq (box5375_6_gram19_run8_eq)

def box5375_6_gram19 : Tree 12 := .close 11 0x9184816298ba98b791b782b5b18497bab7a8b5a8b4a8
private theorem box5375_6_gram19_checked : box5375_6_gram19.checkToFrom row5375Orientation.signs (fun _ => false) box5375_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box5375_6_gram19_run (by decide +kernel)

private def box5375_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram18_right.bind (run row5375Orientation.signs 8 0xa196a18681b5b184a15491548154a1737153516296ba95baa6b865b854b8b5a8b4a8a3b7))).map Grid.toRows)
private def box5375_6_gram20_run0 : Option (Grid 12) := box5375_6_gram20_run0Rows.map Grid.ofRows
private theorem box5375_6_gram20_run0_eq : (box5375_6_gram18_right.bind (run row5375Orientation.signs 8 0xa196a18681b5b184a15491548154a1737153516296ba95baa6b865b854b8b5a8b4a8a3b7)) = box5375_6_gram20_run0 := by decide +kernel

private def box5375_6_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram20_run0.bind (run row5375Orientation.signs 8 0xa196a18681b5b184a15491548154a17371535162))).map Grid.toRows)
private def box5375_6_gram20_run8 : Option (Grid 12) := box5375_6_gram20_run8Rows.map Grid.ofRows
private theorem box5375_6_gram20_run8_eq : (box5375_6_gram20_run0.bind (run row5375Orientation.signs 8 0xa196a18681b5b184a15491548154a17371535162)) = box5375_6_gram20_run8 := by decide +kernel

private def box5375_6_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram20_run8.bind (run row5375Orientation.signs 2 0xa196a186))).map Grid.toRows)
private def box5375_6_gram20_run16 : Option (Grid 12) := box5375_6_gram20_run16Rows.map Grid.ofRows
private theorem box5375_6_gram20_run16_eq : (box5375_6_gram20_run8.bind (run row5375Orientation.signs 2 0xa196a186)) = box5375_6_gram20_run16 := by decide +kernel

private theorem box5375_6_gram20_run : box5375_6_gram18_right.bind (run row5375Orientation.signs 18 0xa196a18681b5b184a15491548154a1737153516296ba95baa6b865b854b8b5a8b4a8a3b7) = box5375_6_gram20_run16 :=
  run_from_eq row5375Orientation.signs 8 10 0xa196a18681b5b184a15491548154a1737153516296ba95baa6b865b854b8b5a8b4a8a3b7 box5375_6_gram20_run0_eq (run_from_eq row5375Orientation.signs 8 2 0xa196a18681b5b184a15491548154a17371535162 box5375_6_gram20_run8_eq (box5375_6_gram20_run16_eq))

def box5375_6_gram20 : Tree 12 := .close 18 0xa196a18681b5b184a15491548154a1737153516296ba95baa6b865b854b8b5a8b4a8a3b7
private theorem box5375_6_gram20_checked : box5375_6_gram20.checkToFrom row5375Orientation.signs (fun _ => false) box5375_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box5375_6_gram20_run (by decide +kernel)

def box5375_6_gram18 : Tree 12 := .split 12 0x512050b75163b072b162b06265b8b286b186a68581628261 10 11 (-83087517770591) box5375_6_gram19 box5375_6_gram20
private theorem box5375_6_gram18_checked : box5375_6_gram18.checkToFrom row5375Orientation.signs (fun _ => false) box5375_6_gram17_left = true :=
  Tree.checkToFrom_split_eq box5375_6_gram18_run box5375_6_gram18_left_eq box5375_6_gram18_right_eq box5375_6_gram19_checked box5375_6_gram20_checked

private def box5375_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram17_right.bind (run row5375Orientation.signs 8 0x723171b02130321071bab1a932b791b7a1b621b6a186b37672858265b1949184a15476b37063b2539172b072b1628162b062514260328261425121305120321042b876a865a892b732b750b7a68798b692b6b286b37676b3a17370638162b06260328261213096ba76a896b732b7a687a387b3767685a38583658265b0728162b062a6b865b8b286b186a68582658261))).map Grid.toRows)
private def box5375_6_gram21_run0 : Option (Grid 12) := box5375_6_gram21_run0Rows.map Grid.ofRows
private theorem box5375_6_gram21_run0_eq : (box5375_6_gram17_right.bind (run row5375Orientation.signs 8 0x723171b02130321071bab1a932b791b7a1b621b6a186b37672858265b1949184a15476b37063b2539172b072b1628162b062514260328261425121305120321042b876a865a892b732b750b7a68798b692b6b286b37676b3a17370638162b06260328261213096ba76a896b732b7a687a387b3767685a38583658265b0728162b062a6b865b8b286b186a68582658261)) = box5375_6_gram21_run0 := by decide +kernel

private def box5375_6_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram21_run0.bind (run row5375Orientation.signs 8 0x723171b02130321071bab1a932b791b7a1b621b6a186b37672858265b1949184a15476b37063b2539172b072b1628162b062514260328261425121305120321042b876a865a892b732b750b7a68798b692b6b286b37676b3a17370638162b06260328261213096ba76a896b732b7a687a387b3767685a38583658265b0728162))).map Grid.toRows)
private def box5375_6_gram21_run8 : Option (Grid 12) := box5375_6_gram21_run8Rows.map Grid.ofRows
private theorem box5375_6_gram21_run8_eq : (box5375_6_gram21_run0.bind (run row5375Orientation.signs 8 0x723171b02130321071bab1a932b791b7a1b621b6a186b37672858265b1949184a15476b37063b2539172b072b1628162b062514260328261425121305120321042b876a865a892b732b750b7a68798b692b6b286b37676b3a17370638162b06260328261213096ba76a896b732b7a687a387b3767685a38583658265b0728162)) = box5375_6_gram21_run8 := by decide +kernel

private def box5375_6_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram21_run8.bind (run row5375Orientation.signs 8 0x723171b02130321071bab1a932b791b7a1b621b6a186b37672858265b1949184a15476b37063b2539172b072b1628162b062514260328261425121305120321042b876a865a892b732b750b7a68798b692b6b286b37676b3a17370638162b06260328261213096ba76a896b732b7a687))).map Grid.toRows)
private def box5375_6_gram21_run16 : Option (Grid 12) := box5375_6_gram21_run16Rows.map Grid.ofRows
private theorem box5375_6_gram21_run16_eq : (box5375_6_gram21_run8.bind (run row5375Orientation.signs 8 0x723171b02130321071bab1a932b791b7a1b621b6a186b37672858265b1949184a15476b37063b2539172b072b1628162b062514260328261425121305120321042b876a865a892b732b750b7a68798b692b6b286b37676b3a17370638162b06260328261213096ba76a896b732b7a687)) = box5375_6_gram21_run16 := by decide +kernel

private def box5375_6_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram21_run16.bind (run row5375Orientation.signs 8 0x723171b02130321071bab1a932b791b7a1b621b6a186b37672858265b1949184a15476b37063b2539172b072b1628162b062514260328261425121305120321042b876a865a892b732b750b7a68798b692b6b286b37676b3a17370638162b062))).map Grid.toRows)
private def box5375_6_gram21_run24 : Option (Grid 12) := box5375_6_gram21_run24Rows.map Grid.ofRows
private theorem box5375_6_gram21_run24_eq : (box5375_6_gram21_run16.bind (run row5375Orientation.signs 8 0x723171b02130321071bab1a932b791b7a1b621b6a186b37672858265b1949184a15476b37063b2539172b072b1628162b062514260328261425121305120321042b876a865a892b732b750b7a68798b692b6b286b37676b3a17370638162b062)) = box5375_6_gram21_run24 := by decide +kernel

private def box5375_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram21_run24.bind (run row5375Orientation.signs 8 0x723171b02130321071bab1a932b791b7a1b621b6a186b37672858265b1949184a15476b37063b2539172b072b1628162b062514260328261425121305120321042b876a865a892b732b750b7a68798b6))).map Grid.toRows)
private def box5375_6_gram21_run32 : Option (Grid 12) := box5375_6_gram21_run32Rows.map Grid.ofRows
private theorem box5375_6_gram21_run32_eq : (box5375_6_gram21_run24.bind (run row5375Orientation.signs 8 0x723171b02130321071bab1a932b791b7a1b621b6a186b37672858265b1949184a15476b37063b2539172b072b1628162b062514260328261425121305120321042b876a865a892b732b750b7a68798b6)) = box5375_6_gram21_run32 := by decide +kernel

private def box5375_6_gram21_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram21_run32.bind (run row5375Orientation.signs 8 0x723171b02130321071bab1a932b791b7a1b621b6a186b37672858265b1949184a15476b37063b2539172b072b1628162b0625142603282614251213051203210))).map Grid.toRows)
private def box5375_6_gram21_run40 : Option (Grid 12) := box5375_6_gram21_run40Rows.map Grid.ofRows
private theorem box5375_6_gram21_run40_eq : (box5375_6_gram21_run32.bind (run row5375Orientation.signs 8 0x723171b02130321071bab1a932b791b7a1b621b6a186b37672858265b1949184a15476b37063b2539172b072b1628162b0625142603282614251213051203210)) = box5375_6_gram21_run40 := by decide +kernel

private def box5375_6_gram21_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram21_run40.bind (run row5375Orientation.signs 8 0x723171b02130321071bab1a932b791b7a1b621b6a186b37672858265b1949184a15476b37063b2539172b072b1628162))).map Grid.toRows)
private def box5375_6_gram21_run48 : Option (Grid 12) := box5375_6_gram21_run48Rows.map Grid.ofRows
private theorem box5375_6_gram21_run48_eq : (box5375_6_gram21_run40.bind (run row5375Orientation.signs 8 0x723171b02130321071bab1a932b791b7a1b621b6a186b37672858265b1949184a15476b37063b2539172b072b1628162)) = box5375_6_gram21_run48 := by decide +kernel

private def box5375_6_gram21_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram21_run48.bind (run row5375Orientation.signs 8 0x723171b02130321071bab1a932b791b7a1b621b6a186b37672858265b1949184))).map Grid.toRows)
private def box5375_6_gram21_run56 : Option (Grid 12) := box5375_6_gram21_run56Rows.map Grid.ofRows
private theorem box5375_6_gram21_run56_eq : (box5375_6_gram21_run48.bind (run row5375Orientation.signs 8 0x723171b02130321071bab1a932b791b7a1b621b6a186b37672858265b1949184)) = box5375_6_gram21_run56 := by decide +kernel

private def box5375_6_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram21_run56.bind (run row5375Orientation.signs 8 0x723171b02130321071bab1a932b791b7))).map Grid.toRows)
private def box5375_6_gram21_run64 : Option (Grid 12) := box5375_6_gram21_run64Rows.map Grid.ofRows
private theorem box5375_6_gram21_run64_eq : (box5375_6_gram21_run56.bind (run row5375Orientation.signs 8 0x723171b02130321071bab1a932b791b7)) = box5375_6_gram21_run64 := by decide +kernel

private theorem box5375_6_gram21_run : box5375_6_gram17_right.bind (run row5375Orientation.signs 72 0x723171b02130321071bab1a932b791b7a1b621b6a186b37672858265b1949184a15476b37063b2539172b072b1628162b062514260328261425121305120321042b876a865a892b732b750b7a68798b692b6b286b37676b3a17370638162b06260328261213096ba76a896b732b7a687a387b3767685a38583658265b0728162b062a6b865b8b286b186a68582658261) = box5375_6_gram21_run64 :=
  run_from_eq row5375Orientation.signs 8 64 0x723171b02130321071bab1a932b791b7a1b621b6a186b37672858265b1949184a15476b37063b2539172b072b1628162b062514260328261425121305120321042b876a865a892b732b750b7a68798b692b6b286b37676b3a17370638162b06260328261213096ba76a896b732b7a687a387b3767685a38583658265b0728162b062a6b865b8b286b186a68582658261 box5375_6_gram21_run0_eq (run_from_eq row5375Orientation.signs 8 56 0x723171b02130321071bab1a932b791b7a1b621b6a186b37672858265b1949184a15476b37063b2539172b072b1628162b062514260328261425121305120321042b876a865a892b732b750b7a68798b692b6b286b37676b3a17370638162b06260328261213096ba76a896b732b7a687a387b3767685a38583658265b0728162 box5375_6_gram21_run8_eq (run_from_eq row5375Orientation.signs 8 48 0x723171b02130321071bab1a932b791b7a1b621b6a186b37672858265b1949184a15476b37063b2539172b072b1628162b062514260328261425121305120321042b876a865a892b732b750b7a68798b692b6b286b37676b3a17370638162b06260328261213096ba76a896b732b7a687 box5375_6_gram21_run16_eq (run_from_eq row5375Orientation.signs 8 40 0x723171b02130321071bab1a932b791b7a1b621b6a186b37672858265b1949184a15476b37063b2539172b072b1628162b062514260328261425121305120321042b876a865a892b732b750b7a68798b692b6b286b37676b3a17370638162b062 box5375_6_gram21_run24_eq (run_from_eq row5375Orientation.signs 8 32 0x723171b02130321071bab1a932b791b7a1b621b6a186b37672858265b1949184a15476b37063b2539172b072b1628162b062514260328261425121305120321042b876a865a892b732b750b7a68798b6 box5375_6_gram21_run32_eq (run_from_eq row5375Orientation.signs 8 24 0x723171b02130321071bab1a932b791b7a1b621b6a186b37672858265b1949184a15476b37063b2539172b072b1628162b0625142603282614251213051203210 box5375_6_gram21_run40_eq (run_from_eq row5375Orientation.signs 8 16 0x723171b02130321071bab1a932b791b7a1b621b6a186b37672858265b1949184a15476b37063b2539172b072b1628162 box5375_6_gram21_run48_eq (run_from_eq row5375Orientation.signs 8 8 0x723171b02130321071bab1a932b791b7a1b621b6a186b37672858265b1949184 box5375_6_gram21_run56_eq (box5375_6_gram21_run64_eq))))))))

def box5375_6_gram21 : Tree 12 := .close 72 0x723171b02130321071bab1a932b791b7a1b621b6a186b37672858265b1949184a15476b37063b2539172b072b1628162b062514260328261425121305120321042b876a865a892b732b750b7a68798b692b6b286b37676b3a17370638162b06260328261213096ba76a896b732b7a687a387b3767685a38583658265b0728162b062a6b865b8b286b186a68582658261
private theorem box5375_6_gram21_checked : box5375_6_gram21.checkToFrom row5375Orientation.signs (fun _ => false) box5375_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box5375_6_gram21_run (by decide +kernel)

def box5375_6_gram17 : Tree 12 := .split 11 0x82b5b5a8b5a783a597baa4b965b8b7a8b5a8b4a8a3b7 6 8 (-43352836386112) box5375_6_gram18 box5375_6_gram21
private theorem box5375_6_gram17_checked : box5375_6_gram17.checkToFrom row5375Orientation.signs (fun _ => false) box5375_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box5375_6_gram17_run box5375_6_gram17_left_eq box5375_6_gram17_right_eq box5375_6_gram18_checked box5375_6_gram21_checked

private def box5375_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram16_right.bind (run row5375Orientation.signs 8 0x312021b6b184816282b5b495b285b5a8b5a7))).map Grid.toRows)
private def box5375_6_gram22_run0 : Option (Grid 12) := box5375_6_gram22_run0Rows.map Grid.ofRows
private theorem box5375_6_gram22_run0_eq : (box5375_6_gram16_right.bind (run row5375Orientation.signs 8 0x312021b6b184816282b5b495b285b5a8b5a7)) = box5375_6_gram22_run0 := by decide +kernel

private def box5375_6_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_6_gram22_run0.bind (run row5375Orientation.signs 1 0x3120))).map Grid.toRows)
private def box5375_6_gram22_run8 : Option (Grid 12) := box5375_6_gram22_run8Rows.map Grid.ofRows
private theorem box5375_6_gram22_run8_eq : (box5375_6_gram22_run0.bind (run row5375Orientation.signs 1 0x3120)) = box5375_6_gram22_run8 := by decide +kernel

private theorem box5375_6_gram22_run : box5375_6_gram16_right.bind (run row5375Orientation.signs 9 0x312021b6b184816282b5b495b285b5a8b5a7) = box5375_6_gram22_run8 :=
  run_from_eq row5375Orientation.signs 8 1 0x312021b6b184816282b5b495b285b5a8b5a7 box5375_6_gram22_run0_eq (box5375_6_gram22_run8_eq)

def box5375_6_gram22 : Tree 12 := .close 9 0x312021b6b184816282b5b495b285b5a8b5a7
private theorem box5375_6_gram22_checked : box5375_6_gram22.checkToFrom row5375Orientation.signs (fun _ => false) box5375_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box5375_6_gram22_run (by decide +kernel)

def box5375_6_gram16 : Tree 12 := .split 1 0x8261 10 11 (-62079714542387) box5375_6_gram17 box5375_6_gram22
private theorem box5375_6_gram16_checked : box5375_6_gram16.checkToFrom row5375Orientation.signs (fun _ => false) box5375_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box5375_6_gram16_run box5375_6_gram16_left_eq box5375_6_gram16_right_eq box5375_6_gram17_checked box5375_6_gram22_checked

def box5375_6_gram10 : Tree 12 := .split 0 0x0 6 8 (-66641564686245) box5375_6_gram11 box5375_6_gram16
private theorem box5375_6_gram10_checked : box5375_6_gram10.checkToFrom row5375Orientation.signs (fun _ => false) box5375_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box5375_6_gram10_run box5375_6_gram10_left_eq box5375_6_gram10_right_eq box5375_6_gram11_checked box5375_6_gram16_checked

def box5375_6_gram8 : Tree 12 := .split 23 0x76b371633210b37676b3213076203210b37676b3603232612130762032106032326121303210b376326121303210 10 11 (-104095320998795) box5375_6_gram9 box5375_6_gram10
private theorem box5375_6_gram8_checked : box5375_6_gram8.checkToFrom row5375Orientation.signs (fun _ => false) box5375_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box5375_6_gram8_run box5375_6_gram8_left_eq box5375_6_gram8_right_eq box5375_6_gram9_checked box5375_6_gram10_checked

def box5375_6_gram0 : Tree 12 := .split 19 0x32612130321032612130321032612130321032612130321074a8ba87b0735163326140312130 6 8 (-113219021286511) box5375_6_gram1 box5375_6_gram8
private theorem box5375_6_gram0_checked : box5375_6_gram0.checkToFrom row5375Orientation.signs (fun _ => false) box5375_6_start = true :=
  Tree.checkToFrom_split_eq box5375_6_gram0_run box5375_6_gram0_left_eq box5375_6_gram0_right_eq box5375_6_gram1_checked box5375_6_gram8_checked

def box5375_6 : CoherenceTree 12 := .box box5375_6_gram0

theorem box5375_6_checked : box5375_6.withAngles row5375Pattern row5375Orientation.signs row5375Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5375Pattern) (s := row5375Orientation.signs) (cuts := row5375Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box5375_6_gram0)
    box5375_6_start_eq box5375_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

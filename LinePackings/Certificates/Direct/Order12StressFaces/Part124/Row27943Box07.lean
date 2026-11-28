module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27943 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27943_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27943Pattern row27943Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27943_7_start : Option (Grid 12) := box27943_7_startRows.map Grid.ofRows
private theorem box27943_7_start_eq : (some (angleStart row27943Pattern row27943Cuts (206373934487043, 206743370393976))) = box27943_7_start := by decide +kernel

private def box27943_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_7_start.bind (run row27943Orientation.signs 11 0x32102130321021303210213063a996a5ba95a395b781))).map Grid.toRows)
private def box27943_7_gram0_run0 : Option (Grid 12) := box27943_7_gram0_run0Rows.map Grid.ofRows
private theorem box27943_7_gram0_run0_eq : (box27943_7_start.bind (run row27943Orientation.signs 11 0x32102130321021303210213063a996a5ba95a395b781)) = box27943_7_gram0_run0 := by decide +kernel

private theorem box27943_7_gram0_run : box27943_7_start.bind (run row27943Orientation.signs 11 0x32102130321021303210213063a996a5ba95a395b781) = box27943_7_gram0_run0 :=
  box27943_7_gram0_run0_eq

private def box27943_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_7_gram0_run0 0 0 3 11 (-113944985933378) false).map Grid.toRows)
private def box27943_7_gram0_left : Option (Grid 12) := box27943_7_gram0_leftRows.map Grid.ofRows
private theorem box27943_7_gram0_left_eq : splitChild? row27943Orientation.signs box27943_7_gram0_run0 0 0 3 11 (-113944985933378) false = box27943_7_gram0_left := by decide +kernel

private def box27943_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_7_gram0_run0 0 0 3 11 (-113944985933378) true).map Grid.toRows)
private def box27943_7_gram0_right : Option (Grid 12) := box27943_7_gram0_rightRows.map Grid.ofRows
private theorem box27943_7_gram0_right_eq : splitChild? row27943Orientation.signs box27943_7_gram0_run0 0 0 3 11 (-113944985933378) true = box27943_7_gram0_right := by decide +kernel

private def box27943_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_7_gram0_left.bind (run row27943Orientation.signs 1 0xb1a3))).map Grid.toRows)
private def box27943_7_gram1_run0 : Option (Grid 12) := box27943_7_gram1_run0Rows.map Grid.ofRows
private theorem box27943_7_gram1_run0_eq : (box27943_7_gram0_left.bind (run row27943Orientation.signs 1 0xb1a3)) = box27943_7_gram1_run0 := by decide +kernel

private theorem box27943_7_gram1_run : box27943_7_gram0_left.bind (run row27943Orientation.signs 1 0xb1a3) = box27943_7_gram1_run0 :=
  box27943_7_gram1_run0_eq

private def box27943_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_7_gram1_run0 0 0 1 11 (76138765002352) false).map Grid.toRows)
private def box27943_7_gram1_left : Option (Grid 12) := box27943_7_gram1_leftRows.map Grid.ofRows
private theorem box27943_7_gram1_left_eq : splitChild? row27943Orientation.signs box27943_7_gram1_run0 0 0 1 11 (76138765002352) false = box27943_7_gram1_left := by decide +kernel

private def box27943_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_7_gram1_run0 0 0 1 11 (76138765002352) true).map Grid.toRows)
private def box27943_7_gram1_right : Option (Grid 12) := box27943_7_gram1_rightRows.map Grid.ofRows
private theorem box27943_7_gram1_right_eq : splitChild? row27943Orientation.signs box27943_7_gram1_run0 0 0 1 11 (76138765002352) true = box27943_7_gram1_right := by decide +kernel

private theorem box27943_7_gram2_run : box27943_7_gram1_left.bind (run row27943Orientation.signs 0 0x0) = box27943_7_gram1_left :=
  run_from_zero row27943Orientation.signs 0 box27943_7_gram1_left

private def box27943_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_7_gram1_left 0 0 3 11 (-160344178163677) false).map Grid.toRows)
private def box27943_7_gram2_left : Option (Grid 12) := box27943_7_gram2_leftRows.map Grid.ofRows
private theorem box27943_7_gram2_left_eq : splitChild? row27943Orientation.signs box27943_7_gram1_left 0 0 3 11 (-160344178163677) false = box27943_7_gram2_left := by decide +kernel

private def box27943_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_7_gram1_left 0 0 3 11 (-160344178163677) true).map Grid.toRows)
private def box27943_7_gram2_right : Option (Grid 12) := box27943_7_gram2_rightRows.map Grid.ofRows
private theorem box27943_7_gram2_right_eq : splitChild? row27943Orientation.signs box27943_7_gram1_left 0 0 3 11 (-160344178163677) true = box27943_7_gram2_right := by decide +kernel

private theorem box27943_7_gram3_run : box27943_7_gram2_left.bind (run row27943Orientation.signs 0 0x0) = box27943_7_gram2_left :=
  run_from_zero row27943Orientation.signs 0 box27943_7_gram2_left

private def box27943_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_7_gram2_left 0 0 1 11 (47161013687959) false).map Grid.toRows)
private def box27943_7_gram3_left : Option (Grid 12) := box27943_7_gram3_leftRows.map Grid.ofRows
private theorem box27943_7_gram3_left_eq : splitChild? row27943Orientation.signs box27943_7_gram2_left 0 0 1 11 (47161013687959) false = box27943_7_gram3_left := by decide +kernel

private def box27943_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_7_gram2_left 0 0 1 11 (47161013687959) true).map Grid.toRows)
private def box27943_7_gram3_right : Option (Grid 12) := box27943_7_gram3_rightRows.map Grid.ofRows
private theorem box27943_7_gram3_right_eq : splitChild? row27943Orientation.signs box27943_7_gram2_left 0 0 1 11 (47161013687959) true = box27943_7_gram3_right := by decide +kernel

private def box27943_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_7_gram3_left.bind (run row27943Orientation.signs 3 0x63b161b553b1))).map Grid.toRows)
private def box27943_7_gram4_run0 : Option (Grid 12) := box27943_7_gram4_run0Rows.map Grid.ofRows
private theorem box27943_7_gram4_run0_eq : (box27943_7_gram3_left.bind (run row27943Orientation.signs 3 0x63b161b553b1)) = box27943_7_gram4_run0 := by decide +kernel

private theorem box27943_7_gram4_run : box27943_7_gram3_left.bind (run row27943Orientation.signs 3 0x63b161b553b1) = box27943_7_gram4_run0 :=
  box27943_7_gram4_run0_eq

private def box27943_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_7_gram4_run0 0 0 3 11 (-183543774278827) false).map Grid.toRows)
private def box27943_7_gram4_left : Option (Grid 12) := box27943_7_gram4_leftRows.map Grid.ofRows
private theorem box27943_7_gram4_left_eq : splitChild? row27943Orientation.signs box27943_7_gram4_run0 0 0 3 11 (-183543774278827) false = box27943_7_gram4_left := by decide +kernel

private def box27943_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_7_gram4_run0 0 0 3 11 (-183543774278827) true).map Grid.toRows)
private def box27943_7_gram4_right : Option (Grid 12) := box27943_7_gram4_rightRows.map Grid.ofRows
private theorem box27943_7_gram4_right_eq : splitChild? row27943Orientation.signs box27943_7_gram4_run0 0 0 3 11 (-183543774278827) true = box27943_7_gram4_right := by decide +kernel

private def box27943_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_7_gram4_left.bind (run row27943Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27943_7_gram5_run0 : Option (Grid 12) := box27943_7_gram5_run0Rows.map Grid.ofRows
private theorem box27943_7_gram5_run0_eq : (box27943_7_gram4_left.bind (run row27943Orientation.signs 1 0xb031)) = box27943_7_gram5_run0 := by decide +kernel

private theorem box27943_7_gram5_run : box27943_7_gram4_left.bind (run row27943Orientation.signs 1 0xb031) = box27943_7_gram5_run0 :=
  box27943_7_gram5_run0_eq

def box27943_7_gram5 : Tree 12 := .close 1 0xb031
private theorem box27943_7_gram5_checked : box27943_7_gram5.checkToFrom row27943Orientation.signs (fun _ => false) box27943_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box27943_7_gram5_run (by decide +kernel)

private def box27943_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_7_gram4_right.bind (run row27943Orientation.signs 32 0xa53232b15231213032b992a692b3a25332b1b3212130321032a6a25352b132b192812130321032a69283a25321b0321063b9b0838091968121b09183b08382b1809198b391b3))).map Grid.toRows)
private def box27943_7_gram6_run0 : Option (Grid 12) := box27943_7_gram6_run0Rows.map Grid.ofRows
private theorem box27943_7_gram6_run0_eq : (box27943_7_gram4_right.bind (run row27943Orientation.signs 32 0xa53232b15231213032b992a692b3a25332b1b3212130321032a6a25352b132b192812130321032a69283a25321b0321063b9b0838091968121b09183b08382b1809198b391b3)) = box27943_7_gram6_run0 := by decide +kernel

private def box27943_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_7_gram6_run0.bind (run row27943Orientation.signs 3 0xa53232b15231))).map Grid.toRows)
private def box27943_7_gram6_run32 : Option (Grid 12) := box27943_7_gram6_run32Rows.map Grid.ofRows
private theorem box27943_7_gram6_run32_eq : (box27943_7_gram6_run0.bind (run row27943Orientation.signs 3 0xa53232b15231)) = box27943_7_gram6_run32 := by decide +kernel

private theorem box27943_7_gram6_run : box27943_7_gram4_right.bind (run row27943Orientation.signs 35 0xa53232b15231213032b992a692b3a25332b1b3212130321032a6a25352b132b192812130321032a69283a25321b0321063b9b0838091968121b09183b08382b1809198b391b3) = box27943_7_gram6_run32 :=
  run_from_eq row27943Orientation.signs 32 3 0xa53232b15231213032b992a692b3a25332b1b3212130321032a6a25352b132b192812130321032a69283a25321b0321063b9b0838091968121b09183b08382b1809198b391b3 box27943_7_gram6_run0_eq (box27943_7_gram6_run32_eq)

def box27943_7_gram6 : Tree 12 := .close 35 0xa53232b15231213032b992a692b3a25332b1b3212130321032a6a25352b132b192812130321032a69283a25321b0321063b9b0838091968121b09183b08382b1809198b391b3
private theorem box27943_7_gram6_checked : box27943_7_gram6.checkToFrom row27943Orientation.signs (fun _ => false) box27943_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box27943_7_gram6_run (by decide +kernel)

def box27943_7_gram4 : Tree 12 := .split 3 0x63b161b553b1 3 11 (-183543774278827) box27943_7_gram5 box27943_7_gram6
private theorem box27943_7_gram4_checked : box27943_7_gram4.checkToFrom row27943Orientation.signs (fun _ => false) box27943_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box27943_7_gram4_run box27943_7_gram4_left_eq box27943_7_gram4_right_eq box27943_7_gram5_checked box27943_7_gram6_checked

private def box27943_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_7_gram3_right.bind (run row27943Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27943_7_gram7_run0 : Option (Grid 12) := box27943_7_gram7_run0Rows.map Grid.ofRows
private theorem box27943_7_gram7_run0_eq : (box27943_7_gram3_right.bind (run row27943Orientation.signs 1 0xb031)) = box27943_7_gram7_run0 := by decide +kernel

private theorem box27943_7_gram7_run : box27943_7_gram3_right.bind (run row27943Orientation.signs 1 0xb031) = box27943_7_gram7_run0 :=
  box27943_7_gram7_run0_eq

def box27943_7_gram7 : Tree 12 := .close 1 0xb031
private theorem box27943_7_gram7_checked : box27943_7_gram7.checkToFrom row27943Orientation.signs (fun _ => false) box27943_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box27943_7_gram7_run (by decide +kernel)

def box27943_7_gram3 : Tree 12 := .split 0 0x0 1 11 (47161013687959) box27943_7_gram4 box27943_7_gram7
private theorem box27943_7_gram3_checked : box27943_7_gram3.checkToFrom row27943Orientation.signs (fun _ => false) box27943_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box27943_7_gram3_run box27943_7_gram3_left_eq box27943_7_gram3_right_eq box27943_7_gram4_checked box27943_7_gram7_checked

private def box27943_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_7_gram2_right.bind (run row27943Orientation.signs 3 0xa89373b898b3))).map Grid.toRows)
private def box27943_7_gram8_run0 : Option (Grid 12) := box27943_7_gram8_run0Rows.map Grid.ofRows
private theorem box27943_7_gram8_run0_eq : (box27943_7_gram2_right.bind (run row27943Orientation.signs 3 0xa89373b898b3)) = box27943_7_gram8_run0 := by decide +kernel

private theorem box27943_7_gram8_run : box27943_7_gram2_right.bind (run row27943Orientation.signs 3 0xa89373b898b3) = box27943_7_gram8_run0 :=
  box27943_7_gram8_run0_eq

private def box27943_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_7_gram8_run0 0 0 1 11 (48642683237566) false).map Grid.toRows)
private def box27943_7_gram8_left : Option (Grid 12) := box27943_7_gram8_leftRows.map Grid.ofRows
private theorem box27943_7_gram8_left_eq : splitChild? row27943Orientation.signs box27943_7_gram8_run0 0 0 1 11 (48642683237566) false = box27943_7_gram8_left := by decide +kernel

private def box27943_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_7_gram8_run0 0 0 1 11 (48642683237566) true).map Grid.toRows)
private def box27943_7_gram8_right : Option (Grid 12) := box27943_7_gram8_rightRows.map Grid.ofRows
private theorem box27943_7_gram8_right_eq : splitChild? row27943Orientation.signs box27943_7_gram8_run0 0 0 1 11 (48642683237566) true = box27943_7_gram8_right := by decide +kernel

private def box27943_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_7_gram8_left.bind (run row27943Orientation.signs 2 0x61b585b1))).map Grid.toRows)
private def box27943_7_gram9_run0 : Option (Grid 12) := box27943_7_gram9_run0Rows.map Grid.ofRows
private theorem box27943_7_gram9_run0_eq : (box27943_7_gram8_left.bind (run row27943Orientation.signs 2 0x61b585b1)) = box27943_7_gram9_run0 := by decide +kernel

private theorem box27943_7_gram9_run : box27943_7_gram8_left.bind (run row27943Orientation.signs 2 0x61b585b1) = box27943_7_gram9_run0 :=
  box27943_7_gram9_run0_eq

private def box27943_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_7_gram9_run0 0 0 3 11 (-137144582048528) false).map Grid.toRows)
private def box27943_7_gram9_left : Option (Grid 12) := box27943_7_gram9_leftRows.map Grid.ofRows
private theorem box27943_7_gram9_left_eq : splitChild? row27943Orientation.signs box27943_7_gram9_run0 0 0 3 11 (-137144582048528) false = box27943_7_gram9_left := by decide +kernel

private def box27943_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_7_gram9_run0 0 0 3 11 (-137144582048528) true).map Grid.toRows)
private def box27943_7_gram9_right : Option (Grid 12) := box27943_7_gram9_rightRows.map Grid.ofRows
private theorem box27943_7_gram9_right_eq : splitChild? row27943Orientation.signs box27943_7_gram9_run0 0 0 3 11 (-137144582048528) true = box27943_7_gram9_right := by decide +kernel

private def box27943_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_7_gram9_left.bind (run row27943Orientation.signs 9 0xa253321021b0b08363b99685809398b3b031))).map Grid.toRows)
private def box27943_7_gram10_run0 : Option (Grid 12) := box27943_7_gram10_run0Rows.map Grid.ofRows
private theorem box27943_7_gram10_run0_eq : (box27943_7_gram9_left.bind (run row27943Orientation.signs 9 0xa253321021b0b08363b99685809398b3b031)) = box27943_7_gram10_run0 := by decide +kernel

private theorem box27943_7_gram10_run : box27943_7_gram9_left.bind (run row27943Orientation.signs 9 0xa253321021b0b08363b99685809398b3b031) = box27943_7_gram10_run0 :=
  box27943_7_gram10_run0_eq

private def box27943_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_7_gram10_run0 0 0 1 11 (34894642355173) false).map Grid.toRows)
private def box27943_7_gram10_left : Option (Grid 12) := box27943_7_gram10_leftRows.map Grid.ofRows
private theorem box27943_7_gram10_left_eq : splitChild? row27943Orientation.signs box27943_7_gram10_run0 0 0 1 11 (34894642355173) false = box27943_7_gram10_left := by decide +kernel

private def box27943_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_7_gram10_run0 0 0 1 11 (34894642355173) true).map Grid.toRows)
private def box27943_7_gram10_right : Option (Grid 12) := box27943_7_gram10_rightRows.map Grid.ofRows
private theorem box27943_7_gram10_right_eq : splitChild? row27943Orientation.signs box27943_7_gram10_run0 0 0 1 11 (34894642355173) true = box27943_7_gram10_right := by decide +kernel

private def box27943_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_7_gram10_left.bind (run row27943Orientation.signs 30 0x312032b992a5a25352b1b2612130321032b992a592b352b1b2612130321032b992a69283a25382b152b1213032a661b59685a25385b163b152b121b0))).map Grid.toRows)
private def box27943_7_gram11_run0 : Option (Grid 12) := box27943_7_gram11_run0Rows.map Grid.ofRows
private theorem box27943_7_gram11_run0_eq : (box27943_7_gram10_left.bind (run row27943Orientation.signs 30 0x312032b992a5a25352b1b2612130321032b992a592b352b1b2612130321032b992a69283a25382b152b1213032a661b59685a25385b163b152b121b0)) = box27943_7_gram11_run0 := by decide +kernel

private theorem box27943_7_gram11_run : box27943_7_gram10_left.bind (run row27943Orientation.signs 30 0x312032b992a5a25352b1b2612130321032b992a592b352b1b2612130321032b992a69283a25382b152b1213032a661b59685a25385b163b152b121b0) = box27943_7_gram11_run0 :=
  box27943_7_gram11_run0_eq

def box27943_7_gram11 : Tree 12 := .close 30 0x312032b992a5a25352b1b2612130321032b992a592b352b1b2612130321032b992a69283a25382b152b1213032a661b59685a25385b163b152b121b0
private theorem box27943_7_gram11_checked : box27943_7_gram11.checkToFrom row27943Orientation.signs (fun _ => false) box27943_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box27943_7_gram11_run (by decide +kernel)

private def box27943_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_7_gram10_right.bind (run row27943Orientation.signs 21 0x312032b992a692b39683a25386b163b152b19281b261213092a632a661b59685638591b385b163b182b1))).map Grid.toRows)
private def box27943_7_gram12_run0 : Option (Grid 12) := box27943_7_gram12_run0Rows.map Grid.ofRows
private theorem box27943_7_gram12_run0_eq : (box27943_7_gram10_right.bind (run row27943Orientation.signs 21 0x312032b992a692b39683a25386b163b152b19281b261213092a632a661b59685638591b385b163b182b1)) = box27943_7_gram12_run0 := by decide +kernel

private theorem box27943_7_gram12_run : box27943_7_gram10_right.bind (run row27943Orientation.signs 21 0x312032b992a692b39683a25386b163b152b19281b261213092a632a661b59685638591b385b163b182b1) = box27943_7_gram12_run0 :=
  box27943_7_gram12_run0_eq

def box27943_7_gram12 : Tree 12 := .close 21 0x312032b992a692b39683a25386b163b152b19281b261213092a632a661b59685638591b385b163b182b1
private theorem box27943_7_gram12_checked : box27943_7_gram12.checkToFrom row27943Orientation.signs (fun _ => false) box27943_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box27943_7_gram12_run (by decide +kernel)

def box27943_7_gram10 : Tree 12 := .split 9 0xa253321021b0b08363b99685809398b3b031 1 11 (34894642355173) box27943_7_gram11 box27943_7_gram12
private theorem box27943_7_gram10_checked : box27943_7_gram10.checkToFrom row27943Orientation.signs (fun _ => false) box27943_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box27943_7_gram10_run box27943_7_gram10_left_eq box27943_7_gram10_right_eq box27943_7_gram11_checked box27943_7_gram12_checked

private def box27943_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_7_gram9_right.bind (run row27943Orientation.signs 7 0xb083603163b9809391b8968598b3))).map Grid.toRows)
private def box27943_7_gram13_run0 : Option (Grid 12) := box27943_7_gram13_run0Rows.map Grid.ofRows
private theorem box27943_7_gram13_run0_eq : (box27943_7_gram9_right.bind (run row27943Orientation.signs 7 0xb083603163b9809391b8968598b3)) = box27943_7_gram13_run0 := by decide +kernel

private theorem box27943_7_gram13_run : box27943_7_gram9_right.bind (run row27943Orientation.signs 7 0xb083603163b9809391b8968598b3) = box27943_7_gram13_run0 :=
  box27943_7_gram13_run0_eq

private def box27943_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_7_gram13_run0 0 0 1 11 (34894642355173) false).map Grid.toRows)
private def box27943_7_gram13_left : Option (Grid 12) := box27943_7_gram13_leftRows.map Grid.ofRows
private theorem box27943_7_gram13_left_eq : splitChild? row27943Orientation.signs box27943_7_gram13_run0 0 0 1 11 (34894642355173) false = box27943_7_gram13_left := by decide +kernel

private def box27943_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_7_gram13_run0 0 0 1 11 (34894642355173) true).map Grid.toRows)
private def box27943_7_gram13_right : Option (Grid 12) := box27943_7_gram13_rightRows.map Grid.ofRows
private theorem box27943_7_gram13_right_eq : splitChild? row27943Orientation.signs box27943_7_gram13_run0 0 0 1 11 (34894642355173) true = box27943_7_gram13_right := by decide +kernel

private def box27943_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_7_gram13_left.bind (run row27943Orientation.signs 26 0x3210218771a4a193a7637382a362763282b132b17681b2612130632032108193a25363b152b132b160b1b26121b061b591b3b031))).map Grid.toRows)
private def box27943_7_gram14_run0 : Option (Grid 12) := box27943_7_gram14_run0Rows.map Grid.ofRows
private theorem box27943_7_gram14_run0_eq : (box27943_7_gram13_left.bind (run row27943Orientation.signs 26 0x3210218771a4a193a7637382a362763282b132b17681b2612130632032108193a25363b152b132b160b1b26121b061b591b3b031)) = box27943_7_gram14_run0 := by decide +kernel

private theorem box27943_7_gram14_run : box27943_7_gram13_left.bind (run row27943Orientation.signs 26 0x3210218771a4a193a7637382a362763282b132b17681b2612130632032108193a25363b152b132b160b1b26121b061b591b3b031) = box27943_7_gram14_run0 :=
  box27943_7_gram14_run0_eq

def box27943_7_gram14 : Tree 12 := .close 26 0x3210218771a4a193a7637382a362763282b132b17681b2612130632032108193a25363b152b132b160b1b26121b061b591b3b031
private theorem box27943_7_gram14_checked : box27943_7_gram14.checkToFrom row27943Orientation.signs (fun _ => false) box27943_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box27943_7_gram14_run (by decide +kernel)

private def box27943_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_7_gram13_right.bind (run row27943Orientation.signs 25 0x218771a4a76376b27382a162a7b182b1b781b2612130a3b9a1b632a67184a2b3ba638163a15386b1635163b961b5968585b1))).map Grid.toRows)
private def box27943_7_gram15_run0 : Option (Grid 12) := box27943_7_gram15_run0Rows.map Grid.ofRows
private theorem box27943_7_gram15_run0_eq : (box27943_7_gram13_right.bind (run row27943Orientation.signs 25 0x218771a4a76376b27382a162a7b182b1b781b2612130a3b9a1b632a67184a2b3ba638163a15386b1635163b961b5968585b1)) = box27943_7_gram15_run0 := by decide +kernel

private theorem box27943_7_gram15_run : box27943_7_gram13_right.bind (run row27943Orientation.signs 25 0x218771a4a76376b27382a162a7b182b1b781b2612130a3b9a1b632a67184a2b3ba638163a15386b1635163b961b5968585b1) = box27943_7_gram15_run0 :=
  box27943_7_gram15_run0_eq

def box27943_7_gram15 : Tree 12 := .close 25 0x218771a4a76376b27382a162a7b182b1b781b2612130a3b9a1b632a67184a2b3ba638163a15386b1635163b961b5968585b1
private theorem box27943_7_gram15_checked : box27943_7_gram15.checkToFrom row27943Orientation.signs (fun _ => false) box27943_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box27943_7_gram15_run (by decide +kernel)

def box27943_7_gram13 : Tree 12 := .split 7 0xb083603163b9809391b8968598b3 1 11 (34894642355173) box27943_7_gram14 box27943_7_gram15
private theorem box27943_7_gram13_checked : box27943_7_gram13.checkToFrom row27943Orientation.signs (fun _ => false) box27943_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box27943_7_gram13_run box27943_7_gram13_left_eq box27943_7_gram13_right_eq box27943_7_gram14_checked box27943_7_gram15_checked

def box27943_7_gram9 : Tree 12 := .split 2 0x61b585b1 3 11 (-137144582048528) box27943_7_gram10 box27943_7_gram13
private theorem box27943_7_gram9_checked : box27943_7_gram9.checkToFrom row27943Orientation.signs (fun _ => false) box27943_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box27943_7_gram9_run box27943_7_gram9_left_eq box27943_7_gram9_right_eq box27943_7_gram10_checked box27943_7_gram13_checked

private def box27943_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_7_gram8_right.bind (run row27943Orientation.signs 32 0xa53252b1523153212130321032a6a395a563a2b152b15361213063b932a6a39596b3ba63a563a253a153ba81b36153615261635163b961b59685a853985385b1))).map Grid.toRows)
private def box27943_7_gram16_run0 : Option (Grid 12) := box27943_7_gram16_run0Rows.map Grid.ofRows
private theorem box27943_7_gram16_run0_eq : (box27943_7_gram8_right.bind (run row27943Orientation.signs 32 0xa53252b1523153212130321032a6a395a563a2b152b15361213063b932a6a39596b3ba63a563a253a153ba81b36153615261635163b961b59685a853985385b1)) = box27943_7_gram16_run0 := by decide +kernel

private theorem box27943_7_gram16_run : box27943_7_gram8_right.bind (run row27943Orientation.signs 32 0xa53252b1523153212130321032a6a395a563a2b152b15361213063b932a6a39596b3ba63a563a253a153ba81b36153615261635163b961b59685a853985385b1) = box27943_7_gram16_run0 :=
  box27943_7_gram16_run0_eq

def box27943_7_gram16 : Tree 12 := .close 32 0xa53252b1523153212130321032a6a395a563a2b152b15361213063b932a6a39596b3ba63a563a253a153ba81b36153615261635163b961b59685a853985385b1
private theorem box27943_7_gram16_checked : box27943_7_gram16.checkToFrom row27943Orientation.signs (fun _ => false) box27943_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box27943_7_gram16_run (by decide +kernel)

def box27943_7_gram8 : Tree 12 := .split 3 0xa89373b898b3 1 11 (48642683237566) box27943_7_gram9 box27943_7_gram16
private theorem box27943_7_gram8_checked : box27943_7_gram8.checkToFrom row27943Orientation.signs (fun _ => false) box27943_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box27943_7_gram8_run box27943_7_gram8_left_eq box27943_7_gram8_right_eq box27943_7_gram9_checked box27943_7_gram16_checked

def box27943_7_gram2 : Tree 12 := .split 0 0x0 3 11 (-160344178163677) box27943_7_gram3 box27943_7_gram8
private theorem box27943_7_gram2_checked : box27943_7_gram2.checkToFrom row27943Orientation.signs (fun _ => false) box27943_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27943_7_gram2_run box27943_7_gram2_left_eq box27943_7_gram2_right_eq box27943_7_gram3_checked box27943_7_gram8_checked

private def box27943_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_7_gram1_right.bind (run row27943Orientation.signs 16 0x819691b396839863985385b163b1b36163b961b5b165968363b1b38161b598b1))).map Grid.toRows)
private def box27943_7_gram17_run0 : Option (Grid 12) := box27943_7_gram17_run0Rows.map Grid.ofRows
private theorem box27943_7_gram17_run0_eq : (box27943_7_gram1_right.bind (run row27943Orientation.signs 16 0x819691b396839863985385b163b1b36163b961b5b165968363b1b38161b598b1)) = box27943_7_gram17_run0 := by decide +kernel

private theorem box27943_7_gram17_run : box27943_7_gram1_right.bind (run row27943Orientation.signs 16 0x819691b396839863985385b163b1b36163b961b5b165968363b1b38161b598b1) = box27943_7_gram17_run0 :=
  box27943_7_gram17_run0_eq

def box27943_7_gram17 : Tree 12 := .close 16 0x819691b396839863985385b163b1b36163b961b5b165968363b1b38161b598b1
private theorem box27943_7_gram17_checked : box27943_7_gram17.checkToFrom row27943Orientation.signs (fun _ => false) box27943_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box27943_7_gram17_run (by decide +kernel)

def box27943_7_gram1 : Tree 12 := .split 1 0xb1a3 1 11 (76138765002352) box27943_7_gram2 box27943_7_gram17
private theorem box27943_7_gram1_checked : box27943_7_gram1.checkToFrom row27943Orientation.signs (fun _ => false) box27943_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27943_7_gram1_run box27943_7_gram1_left_eq box27943_7_gram1_right_eq box27943_7_gram2_checked box27943_7_gram17_checked

private def box27943_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_7_gram0_right.bind (run row27943Orientation.signs 3 0x859398b3b093))).map Grid.toRows)
private def box27943_7_gram18_run0 : Option (Grid 12) := box27943_7_gram18_run0Rows.map Grid.ofRows
private theorem box27943_7_gram18_run0_eq : (box27943_7_gram0_right.bind (run row27943Orientation.signs 3 0x859398b3b093)) = box27943_7_gram18_run0 := by decide +kernel

private theorem box27943_7_gram18_run : box27943_7_gram0_right.bind (run row27943Orientation.signs 3 0x859398b3b093) = box27943_7_gram18_run0 :=
  box27943_7_gram18_run0_eq

private def box27943_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_7_gram18_run0 0 0 1 11 (80074197697831) false).map Grid.toRows)
private def box27943_7_gram18_left : Option (Grid 12) := box27943_7_gram18_leftRows.map Grid.ofRows
private theorem box27943_7_gram18_left_eq : splitChild? row27943Orientation.signs box27943_7_gram18_run0 0 0 1 11 (80074197697831) false = box27943_7_gram18_left := by decide +kernel

private def box27943_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_7_gram18_run0 0 0 1 11 (80074197697831) true).map Grid.toRows)
private def box27943_7_gram18_right : Option (Grid 12) := box27943_7_gram18_rightRows.map Grid.ofRows
private theorem box27943_7_gram18_right_eq : splitChild? row27943Orientation.signs box27943_7_gram18_run0 0 0 1 11 (80074197697831) true = box27943_7_gram18_right := by decide +kernel

private theorem box27943_7_gram19_run : box27943_7_gram18_left.bind (run row27943Orientation.signs 0 0x0) = box27943_7_gram18_left :=
  run_from_zero row27943Orientation.signs 0 box27943_7_gram18_left

private def box27943_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_7_gram18_left 0 0 3 11 (-67545793703079) false).map Grid.toRows)
private def box27943_7_gram19_left : Option (Grid 12) := box27943_7_gram19_leftRows.map Grid.ofRows
private theorem box27943_7_gram19_left_eq : splitChild? row27943Orientation.signs box27943_7_gram18_left 0 0 3 11 (-67545793703079) false = box27943_7_gram19_left := by decide +kernel

private def box27943_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_7_gram18_left 0 0 3 11 (-67545793703079) true).map Grid.toRows)
private def box27943_7_gram19_right : Option (Grid 12) := box27943_7_gram19_rightRows.map Grid.ofRows
private theorem box27943_7_gram19_right_eq : splitChild? row27943Orientation.signs box27943_7_gram18_left 0 0 3 11 (-67545793703079) true = box27943_7_gram19_right := by decide +kernel

private def box27943_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_7_gram19_left.bind (run row27943Orientation.signs 2 0x63b998b3))).map Grid.toRows)
private def box27943_7_gram20_run0 : Option (Grid 12) := box27943_7_gram20_run0Rows.map Grid.ofRows
private theorem box27943_7_gram20_run0_eq : (box27943_7_gram19_left.bind (run row27943Orientation.signs 2 0x63b998b3)) = box27943_7_gram20_run0 := by decide +kernel

private theorem box27943_7_gram20_run : box27943_7_gram19_left.bind (run row27943Orientation.signs 2 0x63b998b3) = box27943_7_gram20_run0 :=
  box27943_7_gram20_run0_eq

private def box27943_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_7_gram20_run0 0 0 1 11 (50610399585305) false).map Grid.toRows)
private def box27943_7_gram20_left : Option (Grid 12) := box27943_7_gram20_leftRows.map Grid.ofRows
private theorem box27943_7_gram20_left_eq : splitChild? row27943Orientation.signs box27943_7_gram20_run0 0 0 1 11 (50610399585305) false = box27943_7_gram20_left := by decide +kernel

private def box27943_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_7_gram20_run0 0 0 1 11 (50610399585305) true).map Grid.toRows)
private def box27943_7_gram20_right : Option (Grid 12) := box27943_7_gram20_rightRows.map Grid.ofRows
private theorem box27943_7_gram20_right_eq : splitChild? row27943Orientation.signs box27943_7_gram20_run0 0 0 1 11 (50610399585305) true = box27943_7_gram20_right := by decide +kernel

private def box27943_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_7_gram20_left.bind (run row27943Orientation.signs 2 0x61b5b051))).map Grid.toRows)
private def box27943_7_gram21_run0 : Option (Grid 12) := box27943_7_gram21_run0Rows.map Grid.ofRows
private theorem box27943_7_gram21_run0_eq : (box27943_7_gram20_left.bind (run row27943Orientation.signs 2 0x61b5b051)) = box27943_7_gram21_run0 := by decide +kernel

private theorem box27943_7_gram21_run : box27943_7_gram20_left.bind (run row27943Orientation.signs 2 0x61b5b051) = box27943_7_gram21_run0 :=
  box27943_7_gram21_run0_eq

private def box27943_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_7_gram21_run0 0 0 3 11 (-90745389818229) false).map Grid.toRows)
private def box27943_7_gram21_left : Option (Grid 12) := box27943_7_gram21_leftRows.map Grid.ofRows
private theorem box27943_7_gram21_left_eq : splitChild? row27943Orientation.signs box27943_7_gram21_run0 0 0 3 11 (-90745389818229) false = box27943_7_gram21_left := by decide +kernel

private def box27943_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_7_gram21_run0 0 0 3 11 (-90745389818229) true).map Grid.toRows)
private def box27943_7_gram21_right : Option (Grid 12) := box27943_7_gram21_rightRows.map Grid.ofRows
private theorem box27943_7_gram21_right_eq : splitChild? row27943Orientation.signs box27943_7_gram21_run0 0 0 3 11 (-90745389818229) true = box27943_7_gram21_right := by decide +kernel

private def box27943_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_7_gram21_left.bind (run row27943Orientation.signs 19 0xba93ba53a362a2315321213063203210a3b9a1b663b5ba53a15332b160b121b063b960b2b031))).map Grid.toRows)
private def box27943_7_gram22_run0 : Option (Grid 12) := box27943_7_gram22_run0Rows.map Grid.ofRows
private theorem box27943_7_gram22_run0_eq : (box27943_7_gram21_left.bind (run row27943Orientation.signs 19 0xba93ba53a362a2315321213063203210a3b9a1b663b5ba53a15332b160b121b063b960b2b031)) = box27943_7_gram22_run0 := by decide +kernel

private theorem box27943_7_gram22_run : box27943_7_gram21_left.bind (run row27943Orientation.signs 19 0xba93ba53a362a2315321213063203210a3b9a1b663b5ba53a15332b160b121b063b960b2b031) = box27943_7_gram22_run0 :=
  box27943_7_gram22_run0_eq

def box27943_7_gram22 : Tree 12 := .close 19 0xba93ba53a362a2315321213063203210a3b9a1b663b5ba53a15332b160b121b063b960b2b031
private theorem box27943_7_gram22_checked : box27943_7_gram22.checkToFrom row27943Orientation.signs (fun _ => false) box27943_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box27943_7_gram22_run (by decide +kernel)

private def box27943_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_7_gram21_right.bind (run row27943Orientation.signs 5 0x632063b560b232b1b031))).map Grid.toRows)
private def box27943_7_gram23_run0 : Option (Grid 12) := box27943_7_gram23_run0Rows.map Grid.ofRows
private theorem box27943_7_gram23_run0_eq : (box27943_7_gram21_right.bind (run row27943Orientation.signs 5 0x632063b560b232b1b031)) = box27943_7_gram23_run0 := by decide +kernel

private theorem box27943_7_gram23_run : box27943_7_gram21_right.bind (run row27943Orientation.signs 5 0x632063b560b232b1b031) = box27943_7_gram23_run0 :=
  box27943_7_gram23_run0_eq

def box27943_7_gram23 : Tree 12 := .close 5 0x632063b560b232b1b031
private theorem box27943_7_gram23_checked : box27943_7_gram23.checkToFrom row27943Orientation.signs (fun _ => false) box27943_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box27943_7_gram23_run (by decide +kernel)

def box27943_7_gram21 : Tree 12 := .split 2 0x61b5b051 3 11 (-90745389818229) box27943_7_gram22 box27943_7_gram23
private theorem box27943_7_gram21_checked : box27943_7_gram21.checkToFrom row27943Orientation.signs (fun _ => false) box27943_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box27943_7_gram21_run box27943_7_gram21_left_eq box27943_7_gram21_right_eq box27943_7_gram22_checked box27943_7_gram23_checked

private def box27943_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_7_gram20_right.bind (run row27943Orientation.signs 4 0x81b58593985385b1))).map Grid.toRows)
private def box27943_7_gram24_run0 : Option (Grid 12) := box27943_7_gram24_run0Rows.map Grid.ofRows
private theorem box27943_7_gram24_run0_eq : (box27943_7_gram20_right.bind (run row27943Orientation.signs 4 0x81b58593985385b1)) = box27943_7_gram24_run0 := by decide +kernel

private theorem box27943_7_gram24_run : box27943_7_gram20_right.bind (run row27943Orientation.signs 4 0x81b58593985385b1) = box27943_7_gram24_run0 :=
  box27943_7_gram24_run0_eq

def box27943_7_gram24 : Tree 12 := .close 4 0x81b58593985385b1
private theorem box27943_7_gram24_checked : box27943_7_gram24.checkToFrom row27943Orientation.signs (fun _ => false) box27943_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box27943_7_gram24_run (by decide +kernel)

def box27943_7_gram20 : Tree 12 := .split 2 0x63b998b3 1 11 (50610399585305) box27943_7_gram21 box27943_7_gram24
private theorem box27943_7_gram20_checked : box27943_7_gram20.checkToFrom row27943Orientation.signs (fun _ => false) box27943_7_gram19_left = true :=
  Tree.checkToFrom_split_eq box27943_7_gram20_run box27943_7_gram20_left_eq box27943_7_gram20_right_eq box27943_7_gram21_checked box27943_7_gram24_checked

private def box27943_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_7_gram19_right.bind (run row27943Orientation.signs 6 0x53212130321052b321b332b1))).map Grid.toRows)
private def box27943_7_gram25_run0 : Option (Grid 12) := box27943_7_gram25_run0Rows.map Grid.ofRows
private theorem box27943_7_gram25_run0_eq : (box27943_7_gram19_right.bind (run row27943Orientation.signs 6 0x53212130321052b321b332b1)) = box27943_7_gram25_run0 := by decide +kernel

private theorem box27943_7_gram25_run : box27943_7_gram19_right.bind (run row27943Orientation.signs 6 0x53212130321052b321b332b1) = box27943_7_gram25_run0 :=
  box27943_7_gram25_run0_eq

def box27943_7_gram25 : Tree 12 := .close 6 0x53212130321052b321b332b1
private theorem box27943_7_gram25_checked : box27943_7_gram25.checkToFrom row27943Orientation.signs (fun _ => false) box27943_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box27943_7_gram25_run (by decide +kernel)

def box27943_7_gram19 : Tree 12 := .split 0 0x0 3 11 (-67545793703079) box27943_7_gram20 box27943_7_gram25
private theorem box27943_7_gram19_checked : box27943_7_gram19.checkToFrom row27943Orientation.signs (fun _ => false) box27943_7_gram18_left = true :=
  Tree.checkToFrom_split_eq box27943_7_gram19_run box27943_7_gram19_left_eq box27943_7_gram19_right_eq box27943_7_gram20_checked box27943_7_gram25_checked

private def box27943_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_7_gram18_right.bind (run row27943Orientation.signs 1 0x81b5))).map Grid.toRows)
private def box27943_7_gram26_run0 : Option (Grid 12) := box27943_7_gram26_run0Rows.map Grid.ofRows
private theorem box27943_7_gram26_run0_eq : (box27943_7_gram18_right.bind (run row27943Orientation.signs 1 0x81b5)) = box27943_7_gram26_run0 := by decide +kernel

private theorem box27943_7_gram26_run : box27943_7_gram18_right.bind (run row27943Orientation.signs 1 0x81b5) = box27943_7_gram26_run0 :=
  box27943_7_gram26_run0_eq

def box27943_7_gram26 : Tree 12 := .close 1 0x81b5
private theorem box27943_7_gram26_checked : box27943_7_gram26.checkToFrom row27943Orientation.signs (fun _ => false) box27943_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box27943_7_gram26_run (by decide +kernel)

def box27943_7_gram18 : Tree 12 := .split 3 0x859398b3b093 1 11 (80074197697831) box27943_7_gram19 box27943_7_gram26
private theorem box27943_7_gram18_checked : box27943_7_gram18.checkToFrom row27943Orientation.signs (fun _ => false) box27943_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27943_7_gram18_run box27943_7_gram18_left_eq box27943_7_gram18_right_eq box27943_7_gram19_checked box27943_7_gram26_checked

def box27943_7_gram0 : Tree 12 := .split 11 0x32102130321021303210213063a996a5ba95a395b781 3 11 (-113944985933378) box27943_7_gram1 box27943_7_gram18
private theorem box27943_7_gram0_checked : box27943_7_gram0.checkToFrom row27943Orientation.signs (fun _ => false) box27943_7_start = true :=
  Tree.checkToFrom_split_eq box27943_7_gram0_run box27943_7_gram0_left_eq box27943_7_gram0_right_eq box27943_7_gram1_checked box27943_7_gram18_checked

def box27943_7 : CoherenceTree 12 := .box box27943_7_gram0

theorem box27943_7_checked : box27943_7.withAngles row27943Pattern row27943Orientation.signs row27943Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27943Pattern) (s := row27943Orientation.signs) (cuts := row27943Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27943_7_gram0)
    box27943_7_start_eq box27943_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

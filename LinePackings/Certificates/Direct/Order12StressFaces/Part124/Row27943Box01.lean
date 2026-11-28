module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27943 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27943_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27943Pattern row27943Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27943_1_start : Option (Grid 12) := box27943_1_startRows.map Grid.ofRows
private theorem box27943_1_start_eq : (some (angleStart row27943Pattern row27943Cuts (204157319045446, 204526754952379))) = box27943_1_start := by decide +kernel

private def box27943_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_1_start.bind (run row27943Orientation.signs 14 0xa25321303210213032102130321091a3a093213063a996a5ba95a395))).map Grid.toRows)
private def box27943_1_gram0_run0 : Option (Grid 12) := box27943_1_gram0_run0Rows.map Grid.ofRows
private theorem box27943_1_gram0_run0_eq : (box27943_1_start.bind (run row27943Orientation.signs 14 0xa25321303210213032102130321091a3a093213063a996a5ba95a395)) = box27943_1_gram0_run0 := by decide +kernel

private theorem box27943_1_gram0_run : box27943_1_start.bind (run row27943Orientation.signs 14 0xa25321303210213032102130321091a3a093213063a996a5ba95a395) = box27943_1_gram0_run0 :=
  box27943_1_gram0_run0_eq

private def box27943_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_1_gram0_run0 0 0 3 11 (-109603744591010) false).map Grid.toRows)
private def box27943_1_gram0_left : Option (Grid 12) := box27943_1_gram0_leftRows.map Grid.ofRows
private theorem box27943_1_gram0_left_eq : splitChild? row27943Orientation.signs box27943_1_gram0_run0 0 0 3 11 (-109603744591010) false = box27943_1_gram0_left := by decide +kernel

private def box27943_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_1_gram0_run0 0 0 3 11 (-109603744591010) true).map Grid.toRows)
private def box27943_1_gram0_right : Option (Grid 12) := box27943_1_gram0_rightRows.map Grid.ofRows
private theorem box27943_1_gram0_right_eq : splitChild? row27943Orientation.signs box27943_1_gram0_run0 0 0 3 11 (-109603744591010) true = box27943_1_gram0_right := by decide +kernel

private def box27943_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_1_gram0_left.bind (run row27943Orientation.signs 1 0x63b5))).map Grid.toRows)
private def box27943_1_gram1_run0 : Option (Grid 12) := box27943_1_gram1_run0Rows.map Grid.ofRows
private theorem box27943_1_gram1_run0_eq : (box27943_1_gram0_left.bind (run row27943Orientation.signs 1 0x63b5)) = box27943_1_gram1_run0 := by decide +kernel

private theorem box27943_1_gram1_run : box27943_1_gram0_left.bind (run row27943Orientation.signs 1 0x63b5) = box27943_1_gram1_run0 :=
  box27943_1_gram1_run0_eq

private def box27943_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_1_gram1_run0 0 0 1 11 (72093249488219) false).map Grid.toRows)
private def box27943_1_gram1_left : Option (Grid 12) := box27943_1_gram1_leftRows.map Grid.ofRows
private theorem box27943_1_gram1_left_eq : splitChild? row27943Orientation.signs box27943_1_gram1_run0 0 0 1 11 (72093249488219) false = box27943_1_gram1_left := by decide +kernel

private def box27943_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_1_gram1_run0 0 0 1 11 (72093249488219) true).map Grid.toRows)
private def box27943_1_gram1_right : Option (Grid 12) := box27943_1_gram1_rightRows.map Grid.ofRows
private theorem box27943_1_gram1_right_eq : splitChild? row27943Orientation.signs box27943_1_gram1_run0 0 0 1 11 (72093249488219) true = box27943_1_gram1_right := by decide +kernel

private theorem box27943_1_gram2_run : box27943_1_gram1_left.bind (run row27943Orientation.signs 0 0x0) = box27943_1_gram1_left :=
  run_from_zero row27943Orientation.signs 0 box27943_1_gram1_left

private def box27943_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_1_gram1_left 0 0 3 11 (-157065249771695) false).map Grid.toRows)
private def box27943_1_gram2_left : Option (Grid 12) := box27943_1_gram2_leftRows.map Grid.ofRows
private theorem box27943_1_gram2_left_eq : splitChild? row27943Orientation.signs box27943_1_gram1_left 0 0 3 11 (-157065249771695) false = box27943_1_gram2_left := by decide +kernel

private def box27943_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_1_gram1_left 0 0 3 11 (-157065249771695) true).map Grid.toRows)
private def box27943_1_gram2_right : Option (Grid 12) := box27943_1_gram2_rightRows.map Grid.ofRows
private theorem box27943_1_gram2_right_eq : splitChild? row27943Orientation.signs box27943_1_gram1_left 0 0 3 11 (-157065249771695) true = box27943_1_gram2_right := by decide +kernel

private def box27943_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_1_gram2_left.bind (run row27943Orientation.signs 2 0x809398b3))).map Grid.toRows)
private def box27943_1_gram3_run0 : Option (Grid 12) := box27943_1_gram3_run0Rows.map Grid.ofRows
private theorem box27943_1_gram3_run0_eq : (box27943_1_gram2_left.bind (run row27943Orientation.signs 2 0x809398b3)) = box27943_1_gram3_run0 := by decide +kernel

private theorem box27943_1_gram3_run : box27943_1_gram2_left.bind (run row27943Orientation.signs 2 0x809398b3) = box27943_1_gram3_run0 :=
  box27943_1_gram3_run0_eq

private def box27943_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_1_gram3_run0 0 0 1 11 (43386991858929) false).map Grid.toRows)
private def box27943_1_gram3_left : Option (Grid 12) := box27943_1_gram3_leftRows.map Grid.ofRows
private theorem box27943_1_gram3_left_eq : splitChild? row27943Orientation.signs box27943_1_gram3_run0 0 0 1 11 (43386991858929) false = box27943_1_gram3_left := by decide +kernel

private def box27943_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_1_gram3_run0 0 0 1 11 (43386991858929) true).map Grid.toRows)
private def box27943_1_gram3_right : Option (Grid 12) := box27943_1_gram3_rightRows.map Grid.ofRows
private theorem box27943_1_gram3_right_eq : splitChild? row27943Orientation.signs box27943_1_gram3_run0 0 0 1 11 (43386991858929) true = box27943_1_gram3_right := by decide +kernel

private def box27943_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_1_gram3_left.bind (run row27943Orientation.signs 3 0x63b161b585b1))).map Grid.toRows)
private def box27943_1_gram4_run0 : Option (Grid 12) := box27943_1_gram4_run0Rows.map Grid.ofRows
private theorem box27943_1_gram4_run0_eq : (box27943_1_gram3_left.bind (run row27943Orientation.signs 3 0x63b161b585b1)) = box27943_1_gram4_run0 := by decide +kernel

private theorem box27943_1_gram4_run : box27943_1_gram3_left.bind (run row27943Orientation.signs 3 0x63b161b585b1) = box27943_1_gram4_run0 :=
  box27943_1_gram4_run0_eq

private def box27943_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_1_gram4_run0 0 0 3 11 (-180796002362037) false).map Grid.toRows)
private def box27943_1_gram4_left : Option (Grid 12) := box27943_1_gram4_leftRows.map Grid.ofRows
private theorem box27943_1_gram4_left_eq : splitChild? row27943Orientation.signs box27943_1_gram4_run0 0 0 3 11 (-180796002362037) false = box27943_1_gram4_left := by decide +kernel

private def box27943_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_1_gram4_run0 0 0 3 11 (-180796002362037) true).map Grid.toRows)
private def box27943_1_gram4_right : Option (Grid 12) := box27943_1_gram4_rightRows.map Grid.ofRows
private theorem box27943_1_gram4_right_eq : splitChild? row27943Orientation.signs box27943_1_gram4_run0 0 0 3 11 (-180796002362037) true = box27943_1_gram4_right := by decide +kernel

private def box27943_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_1_gram4_left.bind (run row27943Orientation.signs 16 0xba31ba21b3212130321021ba32a6a39595b3a1b3b1a3a25363b153b132b1ba31))).map Grid.toRows)
private def box27943_1_gram5_run0 : Option (Grid 12) := box27943_1_gram5_run0Rows.map Grid.ofRows
private theorem box27943_1_gram5_run0_eq : (box27943_1_gram4_left.bind (run row27943Orientation.signs 16 0xba31ba21b3212130321021ba32a6a39595b3a1b3b1a3a25363b153b132b1ba31)) = box27943_1_gram5_run0 := by decide +kernel

private theorem box27943_1_gram5_run : box27943_1_gram4_left.bind (run row27943Orientation.signs 16 0xba31ba21b3212130321021ba32a6a39595b3a1b3b1a3a25363b153b132b1ba31) = box27943_1_gram5_run0 :=
  box27943_1_gram5_run0_eq

def box27943_1_gram5 : Tree 12 := .close 16 0xba31ba21b3212130321021ba32a6a39595b3a1b3b1a3a25363b153b132b1ba31
private theorem box27943_1_gram5_checked : box27943_1_gram5.checkToFrom row27943Orientation.signs (fun _ => false) box27943_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box27943_1_gram5_run (by decide +kernel)

private def box27943_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_1_gram4_right.bind (run row27943Orientation.signs 25 0x312032b992a5b26552a3a253925352312130321092a632a6a25352b12130321063b932a6968121b063b9968598b391b3b083))).map Grid.toRows)
private def box27943_1_gram6_run0 : Option (Grid 12) := box27943_1_gram6_run0Rows.map Grid.ofRows
private theorem box27943_1_gram6_run0_eq : (box27943_1_gram4_right.bind (run row27943Orientation.signs 25 0x312032b992a5b26552a3a253925352312130321092a632a6a25352b12130321063b932a6968121b063b9968598b391b3b083)) = box27943_1_gram6_run0 := by decide +kernel

private theorem box27943_1_gram6_run : box27943_1_gram4_right.bind (run row27943Orientation.signs 25 0x312032b992a5b26552a3a253925352312130321092a632a6a25352b12130321063b932a6968121b063b9968598b391b3b083) = box27943_1_gram6_run0 :=
  box27943_1_gram6_run0_eq

def box27943_1_gram6 : Tree 12 := .close 25 0x312032b992a5b26552a3a253925352312130321092a632a6a25352b12130321063b932a6968121b063b9968598b391b3b083
private theorem box27943_1_gram6_checked : box27943_1_gram6.checkToFrom row27943Orientation.signs (fun _ => false) box27943_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box27943_1_gram6_run (by decide +kernel)

def box27943_1_gram4 : Tree 12 := .split 3 0x63b161b585b1 3 11 (-180796002362037) box27943_1_gram5 box27943_1_gram6
private theorem box27943_1_gram4_checked : box27943_1_gram4.checkToFrom row27943Orientation.signs (fun _ => false) box27943_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box27943_1_gram4_run box27943_1_gram4_left_eq box27943_1_gram4_right_eq box27943_1_gram5_checked box27943_1_gram6_checked

private def box27943_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_1_gram3_right.bind (run row27943Orientation.signs 9 0x31b8819698b561b5968591b3985385b153b1))).map Grid.toRows)
private def box27943_1_gram7_run0 : Option (Grid 12) := box27943_1_gram7_run0Rows.map Grid.ofRows
private theorem box27943_1_gram7_run0_eq : (box27943_1_gram3_right.bind (run row27943Orientation.signs 9 0x31b8819698b561b5968591b3985385b153b1)) = box27943_1_gram7_run0 := by decide +kernel

private theorem box27943_1_gram7_run : box27943_1_gram3_right.bind (run row27943Orientation.signs 9 0x31b8819698b561b5968591b3985385b153b1) = box27943_1_gram7_run0 :=
  box27943_1_gram7_run0_eq

def box27943_1_gram7 : Tree 12 := .close 9 0x31b8819698b561b5968591b3985385b153b1
private theorem box27943_1_gram7_checked : box27943_1_gram7.checkToFrom row27943Orientation.signs (fun _ => false) box27943_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box27943_1_gram7_run (by decide +kernel)

def box27943_1_gram3 : Tree 12 := .split 2 0x809398b3 1 11 (43386991858929) box27943_1_gram4 box27943_1_gram7
private theorem box27943_1_gram3_checked : box27943_1_gram3.checkToFrom row27943Orientation.signs (fun _ => false) box27943_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box27943_1_gram3_run box27943_1_gram3_left_eq box27943_1_gram3_right_eq box27943_1_gram4_checked box27943_1_gram7_checked

private theorem box27943_1_gram8_run : box27943_1_gram2_right.bind (run row27943Orientation.signs 0 0x0) = box27943_1_gram2_right :=
  run_from_zero row27943Orientation.signs 0 box27943_1_gram2_right

private def box27943_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_1_gram2_right 0 0 1 11 (43386991858929) false).map Grid.toRows)
private def box27943_1_gram8_left : Option (Grid 12) := box27943_1_gram8_leftRows.map Grid.ofRows
private theorem box27943_1_gram8_left_eq : splitChild? row27943Orientation.signs box27943_1_gram2_right 0 0 1 11 (43386991858929) false = box27943_1_gram8_left := by decide +kernel

private def box27943_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_1_gram2_right 0 0 1 11 (43386991858929) true).map Grid.toRows)
private def box27943_1_gram8_right : Option (Grid 12) := box27943_1_gram8_rightRows.map Grid.ofRows
private theorem box27943_1_gram8_right_eq : splitChild? row27943Orientation.signs box27943_1_gram2_right 0 0 1 11 (43386991858929) true = box27943_1_gram8_right := by decide +kernel

private def box27943_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_1_gram8_left.bind (run row27943Orientation.signs 2 0x61b585b1))).map Grid.toRows)
private def box27943_1_gram9_run0 : Option (Grid 12) := box27943_1_gram9_run0Rows.map Grid.ofRows
private theorem box27943_1_gram9_run0_eq : (box27943_1_gram8_left.bind (run row27943Orientation.signs 2 0x61b585b1)) = box27943_1_gram9_run0 := by decide +kernel

private theorem box27943_1_gram9_run : box27943_1_gram8_left.bind (run row27943Orientation.signs 2 0x61b585b1) = box27943_1_gram9_run0 :=
  box27943_1_gram9_run0_eq

private def box27943_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_1_gram9_run0 0 0 3 11 (-133334497181353) false).map Grid.toRows)
private def box27943_1_gram9_left : Option (Grid 12) := box27943_1_gram9_leftRows.map Grid.ofRows
private theorem box27943_1_gram9_left_eq : splitChild? row27943Orientation.signs box27943_1_gram9_run0 0 0 3 11 (-133334497181353) false = box27943_1_gram9_left := by decide +kernel

private def box27943_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_1_gram9_run0 0 0 3 11 (-133334497181353) true).map Grid.toRows)
private def box27943_1_gram9_right : Option (Grid 12) := box27943_1_gram9_rightRows.map Grid.ofRows
private theorem box27943_1_gram9_right_eq : splitChild? row27943Orientation.signs box27943_1_gram9_run0 0 0 3 11 (-133334497181353) true = box27943_1_gram9_right := by decide +kernel

private def box27943_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_1_gram9_left.bind (run row27943Orientation.signs 27 0x312032b992a592b352a35263a253523121306320321032b992a69283a25382b152b16031213063b932a69685859363b9968598b363b1))).map Grid.toRows)
private def box27943_1_gram10_run0 : Option (Grid 12) := box27943_1_gram10_run0Rows.map Grid.ofRows
private theorem box27943_1_gram10_run0_eq : (box27943_1_gram9_left.bind (run row27943Orientation.signs 27 0x312032b992a592b352a35263a253523121306320321032b992a69283a25382b152b16031213063b932a69685859363b9968598b363b1)) = box27943_1_gram10_run0 := by decide +kernel

private theorem box27943_1_gram10_run : box27943_1_gram9_left.bind (run row27943Orientation.signs 27 0x312032b992a592b352a35263a253523121306320321032b992a69283a25382b152b16031213063b932a69685859363b9968598b363b1) = box27943_1_gram10_run0 :=
  box27943_1_gram10_run0_eq

def box27943_1_gram10 : Tree 12 := .close 27 0x312032b992a592b352a35263a253523121306320321032b992a69283a25382b152b16031213063b932a69685859363b9968598b363b1
private theorem box27943_1_gram10_checked : box27943_1_gram10.checkToFrom row27943Orientation.signs (fun _ => false) box27943_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box27943_1_gram10_run (by decide +kernel)

private def box27943_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_1_gram9_right.bind (run row27943Orientation.signs 14 0x52a352636320321032b121b0b0316031b08363b5809363b9968598b3))).map Grid.toRows)
private def box27943_1_gram11_run0 : Option (Grid 12) := box27943_1_gram11_run0Rows.map Grid.ofRows
private theorem box27943_1_gram11_run0_eq : (box27943_1_gram9_right.bind (run row27943Orientation.signs 14 0x52a352636320321032b121b0b0316031b08363b5809363b9968598b3)) = box27943_1_gram11_run0 := by decide +kernel

private theorem box27943_1_gram11_run : box27943_1_gram9_right.bind (run row27943Orientation.signs 14 0x52a352636320321032b121b0b0316031b08363b5809363b9968598b3) = box27943_1_gram11_run0 :=
  box27943_1_gram11_run0_eq

def box27943_1_gram11 : Tree 12 := .close 14 0x52a352636320321032b121b0b0316031b08363b5809363b9968598b3
private theorem box27943_1_gram11_checked : box27943_1_gram11.checkToFrom row27943Orientation.signs (fun _ => false) box27943_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box27943_1_gram11_run (by decide +kernel)

def box27943_1_gram9 : Tree 12 := .split 2 0x61b585b1 3 11 (-133334497181353) box27943_1_gram10 box27943_1_gram11
private theorem box27943_1_gram9_checked : box27943_1_gram9.checkToFrom row27943Orientation.signs (fun _ => false) box27943_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box27943_1_gram9_run box27943_1_gram9_left_eq box27943_1_gram9_right_eq box27943_1_gram10_checked box27943_1_gram11_checked

private def box27943_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_1_gram8_right.bind (run row27943Orientation.signs 9 0x312032a6a2b3ba63635163b961b5968585b1))).map Grid.toRows)
private def box27943_1_gram12_run0 : Option (Grid 12) := box27943_1_gram12_run0Rows.map Grid.ofRows
private theorem box27943_1_gram12_run0_eq : (box27943_1_gram8_right.bind (run row27943Orientation.signs 9 0x312032a6a2b3ba63635163b961b5968585b1)) = box27943_1_gram12_run0 := by decide +kernel

private theorem box27943_1_gram12_run : box27943_1_gram8_right.bind (run row27943Orientation.signs 9 0x312032a6a2b3ba63635163b961b5968585b1) = box27943_1_gram12_run0 :=
  box27943_1_gram12_run0_eq

def box27943_1_gram12 : Tree 12 := .close 9 0x312032a6a2b3ba63635163b961b5968585b1
private theorem box27943_1_gram12_checked : box27943_1_gram12.checkToFrom row27943Orientation.signs (fun _ => false) box27943_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box27943_1_gram12_run (by decide +kernel)

def box27943_1_gram8 : Tree 12 := .split 0 0x0 1 11 (43386991858929) box27943_1_gram9 box27943_1_gram12
private theorem box27943_1_gram8_checked : box27943_1_gram8.checkToFrom row27943Orientation.signs (fun _ => false) box27943_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box27943_1_gram8_run box27943_1_gram8_left_eq box27943_1_gram8_right_eq box27943_1_gram9_checked box27943_1_gram12_checked

def box27943_1_gram2 : Tree 12 := .split 0 0x0 3 11 (-157065249771695) box27943_1_gram3 box27943_1_gram8
private theorem box27943_1_gram2_checked : box27943_1_gram2.checkToFrom row27943Orientation.signs (fun _ => false) box27943_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27943_1_gram2_run box27943_1_gram2_left_eq box27943_1_gram2_right_eq box27943_1_gram3_checked box27943_1_gram8_checked

private def box27943_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_1_gram1_right.bind (run row27943Orientation.signs 25 0x10b5b165b0a350a3ba63a563a06260b1b36153616351b051603163b961b5a095b1659683b36150616351603161b5b1a398b1))).map Grid.toRows)
private def box27943_1_gram13_run0 : Option (Grid 12) := box27943_1_gram13_run0Rows.map Grid.ofRows
private theorem box27943_1_gram13_run0_eq : (box27943_1_gram1_right.bind (run row27943Orientation.signs 25 0x10b5b165b0a350a3ba63a563a06260b1b36153616351b051603163b961b5a095b1659683b36150616351603161b5b1a398b1)) = box27943_1_gram13_run0 := by decide +kernel

private theorem box27943_1_gram13_run : box27943_1_gram1_right.bind (run row27943Orientation.signs 25 0x10b5b165b0a350a3ba63a563a06260b1b36153616351b051603163b961b5a095b1659683b36150616351603161b5b1a398b1) = box27943_1_gram13_run0 :=
  box27943_1_gram13_run0_eq

def box27943_1_gram13 : Tree 12 := .close 25 0x10b5b165b0a350a3ba63a563a06260b1b36153616351b051603163b961b5a095b1659683b36150616351603161b5b1a398b1
private theorem box27943_1_gram13_checked : box27943_1_gram13.checkToFrom row27943Orientation.signs (fun _ => false) box27943_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box27943_1_gram13_run (by decide +kernel)

def box27943_1_gram1 : Tree 12 := .split 1 0x63b5 1 11 (72093249488219) box27943_1_gram2 box27943_1_gram13
private theorem box27943_1_gram1_checked : box27943_1_gram1.checkToFrom row27943Orientation.signs (fun _ => false) box27943_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27943_1_gram1_run box27943_1_gram1_left_eq box27943_1_gram1_right_eq box27943_1_gram2_checked box27943_1_gram13_checked

private def box27943_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_1_gram0_right.bind (run row27943Orientation.signs 3 0x859363b898b3))).map Grid.toRows)
private def box27943_1_gram14_run0 : Option (Grid 12) := box27943_1_gram14_run0Rows.map Grid.ofRows
private theorem box27943_1_gram14_run0_eq : (box27943_1_gram0_right.bind (run row27943Orientation.signs 3 0x859363b898b3)) = box27943_1_gram14_run0 := by decide +kernel

private theorem box27943_1_gram14_run : box27943_1_gram0_right.bind (run row27943Orientation.signs 3 0x859363b898b3) = box27943_1_gram14_run0 :=
  box27943_1_gram14_run0_eq

private def box27943_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_1_gram14_run0 0 0 1 11 (74027429013814) false).map Grid.toRows)
private def box27943_1_gram14_left : Option (Grid 12) := box27943_1_gram14_leftRows.map Grid.ofRows
private theorem box27943_1_gram14_left_eq : splitChild? row27943Orientation.signs box27943_1_gram14_run0 0 0 1 11 (74027429013814) false = box27943_1_gram14_left := by decide +kernel

private def box27943_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_1_gram14_run0 0 0 1 11 (74027429013814) true).map Grid.toRows)
private def box27943_1_gram14_right : Option (Grid 12) := box27943_1_gram14_rightRows.map Grid.ofRows
private theorem box27943_1_gram14_right_eq : splitChild? row27943Orientation.signs box27943_1_gram14_run0 0 0 1 11 (74027429013814) true = box27943_1_gram14_right := by decide +kernel

private def box27943_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_1_gram14_left.bind (run row27943Orientation.signs 2 0x635161b5))).map Grid.toRows)
private def box27943_1_gram15_run0 : Option (Grid 12) := box27943_1_gram15_run0Rows.map Grid.ofRows
private theorem box27943_1_gram15_run0_eq : (box27943_1_gram14_left.bind (run row27943Orientation.signs 2 0x635161b5)) = box27943_1_gram15_run0 := by decide +kernel

private theorem box27943_1_gram15_run : box27943_1_gram14_left.bind (run row27943Orientation.signs 2 0x635161b5) = box27943_1_gram15_run0 :=
  box27943_1_gram15_run0_eq

private def box27943_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_1_gram15_run0 0 0 3 11 (-65838525519983) false).map Grid.toRows)
private def box27943_1_gram15_left : Option (Grid 12) := box27943_1_gram15_leftRows.map Grid.ofRows
private theorem box27943_1_gram15_left_eq : splitChild? row27943Orientation.signs box27943_1_gram15_run0 0 0 3 11 (-65838525519983) false = box27943_1_gram15_left := by decide +kernel

private def box27943_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_1_gram15_run0 0 0 3 11 (-65838525519983) true).map Grid.toRows)
private def box27943_1_gram15_right : Option (Grid 12) := box27943_1_gram15_rightRows.map Grid.ofRows
private theorem box27943_1_gram15_right_eq : splitChild? row27943Orientation.signs box27943_1_gram15_run0 0 0 3 11 (-65838525519983) true = box27943_1_gram15_right := by decide +kernel

private def box27943_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_1_gram15_left.bind (run row27943Orientation.signs 9 0x65316130631061b5b1656153603163b563b9))).map Grid.toRows)
private def box27943_1_gram16_run0 : Option (Grid 12) := box27943_1_gram16_run0Rows.map Grid.ofRows
private theorem box27943_1_gram16_run0_eq : (box27943_1_gram15_left.bind (run row27943Orientation.signs 9 0x65316130631061b5b1656153603163b563b9)) = box27943_1_gram16_run0 := by decide +kernel

private theorem box27943_1_gram16_run : box27943_1_gram15_left.bind (run row27943Orientation.signs 9 0x65316130631061b5b1656153603163b563b9) = box27943_1_gram16_run0 :=
  box27943_1_gram16_run0_eq

def box27943_1_gram16 : Tree 12 := .close 9 0x65316130631061b5b1656153603163b563b9
private theorem box27943_1_gram16_checked : box27943_1_gram16.checkToFrom row27943Orientation.signs (fun _ => false) box27943_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box27943_1_gram16_run (by decide +kernel)

private def box27943_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_1_gram15_right.bind (run row27943Orientation.signs 2 0x53b663b5))).map Grid.toRows)
private def box27943_1_gram17_run0 : Option (Grid 12) := box27943_1_gram17_run0Rows.map Grid.ofRows
private theorem box27943_1_gram17_run0_eq : (box27943_1_gram15_right.bind (run row27943Orientation.signs 2 0x53b663b5)) = box27943_1_gram17_run0 := by decide +kernel

private theorem box27943_1_gram17_run : box27943_1_gram15_right.bind (run row27943Orientation.signs 2 0x53b663b5) = box27943_1_gram17_run0 :=
  box27943_1_gram17_run0_eq

def box27943_1_gram17 : Tree 12 := .close 2 0x53b663b5
private theorem box27943_1_gram17_checked : box27943_1_gram17.checkToFrom row27943Orientation.signs (fun _ => false) box27943_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box27943_1_gram17_run (by decide +kernel)

def box27943_1_gram15 : Tree 12 := .split 2 0x635161b5 3 11 (-65838525519983) box27943_1_gram16 box27943_1_gram17
private theorem box27943_1_gram15_checked : box27943_1_gram15.checkToFrom row27943Orientation.signs (fun _ => false) box27943_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box27943_1_gram15_run box27943_1_gram15_left_eq box27943_1_gram15_right_eq box27943_1_gram16_checked box27943_1_gram17_checked

private def box27943_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_1_gram14_right.bind (run row27943Orientation.signs 1 0x81b5))).map Grid.toRows)
private def box27943_1_gram18_run0 : Option (Grid 12) := box27943_1_gram18_run0Rows.map Grid.ofRows
private theorem box27943_1_gram18_run0_eq : (box27943_1_gram14_right.bind (run row27943Orientation.signs 1 0x81b5)) = box27943_1_gram18_run0 := by decide +kernel

private theorem box27943_1_gram18_run : box27943_1_gram14_right.bind (run row27943Orientation.signs 1 0x81b5) = box27943_1_gram18_run0 :=
  box27943_1_gram18_run0_eq

def box27943_1_gram18 : Tree 12 := .close 1 0x81b5
private theorem box27943_1_gram18_checked : box27943_1_gram18.checkToFrom row27943Orientation.signs (fun _ => false) box27943_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box27943_1_gram18_run (by decide +kernel)

def box27943_1_gram14 : Tree 12 := .split 3 0x859363b898b3 1 11 (74027429013814) box27943_1_gram15 box27943_1_gram18
private theorem box27943_1_gram14_checked : box27943_1_gram14.checkToFrom row27943Orientation.signs (fun _ => false) box27943_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27943_1_gram14_run box27943_1_gram14_left_eq box27943_1_gram14_right_eq box27943_1_gram15_checked box27943_1_gram18_checked

def box27943_1_gram0 : Tree 12 := .split 14 0xa25321303210213032102130321091a3a093213063a996a5ba95a395 3 11 (-109603744591010) box27943_1_gram1 box27943_1_gram14
private theorem box27943_1_gram0_checked : box27943_1_gram0.checkToFrom row27943Orientation.signs (fun _ => false) box27943_1_start = true :=
  Tree.checkToFrom_split_eq box27943_1_gram0_run box27943_1_gram0_left_eq box27943_1_gram0_right_eq box27943_1_gram1_checked box27943_1_gram14_checked

def box27943_1 : CoherenceTree 12 := .box box27943_1_gram0

theorem box27943_1_checked : box27943_1.withAngles row27943Pattern row27943Orientation.signs row27943Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27943Pattern) (s := row27943Orientation.signs) (cuts := row27943Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27943_1_gram0)
    box27943_1_start_eq box27943_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

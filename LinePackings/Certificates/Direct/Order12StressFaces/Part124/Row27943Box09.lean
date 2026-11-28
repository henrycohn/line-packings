module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27943 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27943_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27943Pattern row27943Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27943_9_start : Option (Grid 12) := box27943_9_startRows.map Grid.ofRows
private theorem box27943_9_start_eq : (some (angleStart row27943Pattern row27943Cuts (207112806300908, 207482242207841))) = box27943_9_start := by decide +kernel

private def box27943_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_9_start.bind (run row27943Orientation.signs 9 0x3210a0932130321063a996a5ba95a395b781))).map Grid.toRows)
private def box27943_9_gram0_run0 : Option (Grid 12) := box27943_9_gram0_run0Rows.map Grid.ofRows
private theorem box27943_9_gram0_run0_eq : (box27943_9_start.bind (run row27943Orientation.signs 9 0x3210a0932130321063a996a5ba95a395b781)) = box27943_9_gram0_run0 := by decide +kernel

private theorem box27943_9_gram0_run : box27943_9_start.bind (run row27943Orientation.signs 9 0x3210a0932130321063a996a5ba95a395b781) = box27943_9_gram0_run0 :=
  box27943_9_gram0_run0_eq

private def box27943_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_9_gram0_run0 0 0 3 11 (-115399824534878) false).map Grid.toRows)
private def box27943_9_gram0_left : Option (Grid 12) := box27943_9_gram0_leftRows.map Grid.ofRows
private theorem box27943_9_gram0_left_eq : splitChild? row27943Orientation.signs box27943_9_gram0_run0 0 0 3 11 (-115399824534878) false = box27943_9_gram0_left := by decide +kernel

private def box27943_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_9_gram0_run0 0 0 3 11 (-115399824534878) true).map Grid.toRows)
private def box27943_9_gram0_right : Option (Grid 12) := box27943_9_gram0_rightRows.map Grid.ofRows
private theorem box27943_9_gram0_right_eq : splitChild? row27943Orientation.signs box27943_9_gram0_run0 0 0 3 11 (-115399824534878) true = box27943_9_gram0_right := by decide +kernel

private def box27943_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_9_gram0_left.bind (run row27943Orientation.signs 1 0xb1a3))).map Grid.toRows)
private def box27943_9_gram1_run0 : Option (Grid 12) := box27943_9_gram1_run0Rows.map Grid.ofRows
private theorem box27943_9_gram1_run0_eq : (box27943_9_gram0_left.bind (run row27943Orientation.signs 1 0xb1a3)) = box27943_9_gram1_run0 := by decide +kernel

private theorem box27943_9_gram1_run : box27943_9_gram0_left.bind (run row27943Orientation.signs 1 0xb1a3) = box27943_9_gram1_run0 :=
  box27943_9_gram1_run0_eq

private def box27943_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_9_gram1_run0 0 0 1 11 (77802163295540) false).map Grid.toRows)
private def box27943_9_gram1_left : Option (Grid 12) := box27943_9_gram1_leftRows.map Grid.ofRows
private theorem box27943_9_gram1_left_eq : splitChild? row27943Orientation.signs box27943_9_gram1_run0 0 0 1 11 (77802163295540) false = box27943_9_gram1_left := by decide +kernel

private def box27943_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_9_gram1_run0 0 0 1 11 (77802163295540) true).map Grid.toRows)
private def box27943_9_gram1_right : Option (Grid 12) := box27943_9_gram1_rightRows.map Grid.ofRows
private theorem box27943_9_gram1_right_eq : splitChild? row27943Orientation.signs box27943_9_gram1_run0 0 0 1 11 (77802163295540) true = box27943_9_gram1_right := by decide +kernel

private theorem box27943_9_gram2_run : box27943_9_gram1_left.bind (run row27943Orientation.signs 0 0x0) = box27943_9_gram1_left :=
  run_from_zero row27943Orientation.signs 0 box27943_9_gram1_left

private def box27943_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_9_gram1_left 0 0 3 11 (-161441033371360) false).map Grid.toRows)
private def box27943_9_gram2_left : Option (Grid 12) := box27943_9_gram2_leftRows.map Grid.ofRows
private theorem box27943_9_gram2_left_eq : splitChild? row27943Orientation.signs box27943_9_gram1_left 0 0 3 11 (-161441033371360) false = box27943_9_gram2_left := by decide +kernel

private def box27943_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_9_gram1_left 0 0 3 11 (-161441033371360) true).map Grid.toRows)
private def box27943_9_gram2_right : Option (Grid 12) := box27943_9_gram2_rightRows.map Grid.ofRows
private theorem box27943_9_gram2_right_eq : splitChild? row27943Orientation.signs box27943_9_gram1_left 0 0 3 11 (-161441033371360) true = box27943_9_gram2_right := by decide +kernel

private def box27943_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_9_gram2_left.bind (run row27943Orientation.signs 2 0x809398b3))).map Grid.toRows)
private def box27943_9_gram3_run0 : Option (Grid 12) := box27943_9_gram3_run0Rows.map Grid.ofRows
private theorem box27943_9_gram3_run0_eq : (box27943_9_gram2_left.bind (run row27943Orientation.signs 2 0x809398b3)) = box27943_9_gram3_run0 := by decide +kernel

private theorem box27943_9_gram3_run : box27943_9_gram2_left.bind (run row27943Orientation.signs 2 0x809398b3) = box27943_9_gram3_run0 :=
  box27943_9_gram3_run0_eq

private def box27943_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_9_gram3_run0 0 0 1 11 (47052741117340) false).map Grid.toRows)
private def box27943_9_gram3_left : Option (Grid 12) := box27943_9_gram3_leftRows.map Grid.ofRows
private theorem box27943_9_gram3_left_eq : splitChild? row27943Orientation.signs box27943_9_gram3_run0 0 0 1 11 (47052741117340) false = box27943_9_gram3_left := by decide +kernel

private def box27943_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_9_gram3_run0 0 0 1 11 (47052741117340) true).map Grid.toRows)
private def box27943_9_gram3_right : Option (Grid 12) := box27943_9_gram3_rightRows.map Grid.ofRows
private theorem box27943_9_gram3_right_eq : splitChild? row27943Orientation.signs box27943_9_gram3_run0 0 0 1 11 (47052741117340) true = box27943_9_gram3_right := by decide +kernel

private def box27943_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_9_gram3_left.bind (run row27943Orientation.signs 5 0x63b161b5a39553b1b031))).map Grid.toRows)
private def box27943_9_gram4_run0 : Option (Grid 12) := box27943_9_gram4_run0Rows.map Grid.ofRows
private theorem box27943_9_gram4_run0_eq : (box27943_9_gram3_left.bind (run row27943Orientation.signs 5 0x63b161b5a39553b1b031)) = box27943_9_gram4_run0 := by decide +kernel

private theorem box27943_9_gram4_run : box27943_9_gram3_left.bind (run row27943Orientation.signs 5 0x63b161b5a39553b1b031) = box27943_9_gram4_run0 :=
  box27943_9_gram4_run0_eq

private def box27943_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_9_gram4_run0 0 0 3 11 (-184461637789601) false).map Grid.toRows)
private def box27943_9_gram4_left : Option (Grid 12) := box27943_9_gram4_leftRows.map Grid.ofRows
private theorem box27943_9_gram4_left_eq : splitChild? row27943Orientation.signs box27943_9_gram4_run0 0 0 3 11 (-184461637789601) false = box27943_9_gram4_left := by decide +kernel

private def box27943_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_9_gram4_run0 0 0 3 11 (-184461637789601) true).map Grid.toRows)
private def box27943_9_gram4_right : Option (Grid 12) := box27943_9_gram4_rightRows.map Grid.ofRows
private theorem box27943_9_gram4_right_eq : splitChild? row27943Orientation.signs box27943_9_gram4_run0 0 0 3 11 (-184461637789601) true = box27943_9_gram4_right := by decide +kernel

private def box27943_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_9_gram4_left.bind (run row27943Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27943_9_gram5_run0 : Option (Grid 12) := box27943_9_gram5_run0Rows.map Grid.ofRows
private theorem box27943_9_gram5_run0_eq : (box27943_9_gram4_left.bind (run row27943Orientation.signs 1 0xb031)) = box27943_9_gram5_run0 := by decide +kernel

private theorem box27943_9_gram5_run : box27943_9_gram4_left.bind (run row27943Orientation.signs 1 0xb031) = box27943_9_gram5_run0 :=
  box27943_9_gram5_run0_eq

def box27943_9_gram5 : Tree 12 := .close 1 0xb031
private theorem box27943_9_gram5_checked : box27943_9_gram5.checkToFrom row27943Orientation.signs (fun _ => false) box27943_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box27943_9_gram5_run (by decide +kernel)

private def box27943_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_9_gram4_right.bind (run row27943Orientation.signs 28 0x5321213032b992b352a332b1b231b321213092a632a6a25352b132b12130321032a6a25332b121b063b9b08380b18091968198b391b3b083))).map Grid.toRows)
private def box27943_9_gram6_run0 : Option (Grid 12) := box27943_9_gram6_run0Rows.map Grid.ofRows
private theorem box27943_9_gram6_run0_eq : (box27943_9_gram4_right.bind (run row27943Orientation.signs 28 0x5321213032b992b352a332b1b231b321213092a632a6a25352b132b12130321032a6a25332b121b063b9b08380b18091968198b391b3b083)) = box27943_9_gram6_run0 := by decide +kernel

private theorem box27943_9_gram6_run : box27943_9_gram4_right.bind (run row27943Orientation.signs 28 0x5321213032b992b352a332b1b231b321213092a632a6a25352b132b12130321032a6a25332b121b063b9b08380b18091968198b391b3b083) = box27943_9_gram6_run0 :=
  box27943_9_gram6_run0_eq

def box27943_9_gram6 : Tree 12 := .close 28 0x5321213032b992b352a332b1b231b321213092a632a6a25352b132b12130321032a6a25332b121b063b9b08380b18091968198b391b3b083
private theorem box27943_9_gram6_checked : box27943_9_gram6.checkToFrom row27943Orientation.signs (fun _ => false) box27943_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box27943_9_gram6_run (by decide +kernel)

def box27943_9_gram4 : Tree 12 := .split 5 0x63b161b5a39553b1b031 3 11 (-184461637789601) box27943_9_gram5 box27943_9_gram6
private theorem box27943_9_gram4_checked : box27943_9_gram4.checkToFrom row27943Orientation.signs (fun _ => false) box27943_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box27943_9_gram4_run box27943_9_gram4_left_eq box27943_9_gram4_right_eq box27943_9_gram5_checked box27943_9_gram6_checked

private def box27943_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_9_gram3_right.bind (run row27943Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27943_9_gram7_run0 : Option (Grid 12) := box27943_9_gram7_run0Rows.map Grid.ofRows
private theorem box27943_9_gram7_run0_eq : (box27943_9_gram3_right.bind (run row27943Orientation.signs 1 0xb031)) = box27943_9_gram7_run0 := by decide +kernel

private theorem box27943_9_gram7_run : box27943_9_gram3_right.bind (run row27943Orientation.signs 1 0xb031) = box27943_9_gram7_run0 :=
  box27943_9_gram7_run0_eq

def box27943_9_gram7 : Tree 12 := .close 1 0xb031
private theorem box27943_9_gram7_checked : box27943_9_gram7.checkToFrom row27943Orientation.signs (fun _ => false) box27943_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box27943_9_gram7_run (by decide +kernel)

def box27943_9_gram3 : Tree 12 := .split 2 0x809398b3 1 11 (47052741117340) box27943_9_gram4 box27943_9_gram7
private theorem box27943_9_gram3_checked : box27943_9_gram3.checkToFrom row27943Orientation.signs (fun _ => false) box27943_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box27943_9_gram3_run box27943_9_gram3_left_eq box27943_9_gram3_right_eq box27943_9_gram4_checked box27943_9_gram7_checked

private def box27943_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_9_gram2_right.bind (run row27943Orientation.signs 2 0xa89398b3))).map Grid.toRows)
private def box27943_9_gram8_run0 : Option (Grid 12) := box27943_9_gram8_run0Rows.map Grid.ofRows
private theorem box27943_9_gram8_run0_eq : (box27943_9_gram2_right.bind (run row27943Orientation.signs 2 0xa89398b3)) = box27943_9_gram8_run0 := by decide +kernel

private theorem box27943_9_gram8_run : box27943_9_gram2_right.bind (run row27943Orientation.signs 2 0xa89398b3) = box27943_9_gram8_run0 :=
  box27943_9_gram8_run0_eq

private def box27943_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_9_gram8_run0 0 0 1 11 (50559785078727) false).map Grid.toRows)
private def box27943_9_gram8_left : Option (Grid 12) := box27943_9_gram8_leftRows.map Grid.ofRows
private theorem box27943_9_gram8_left_eq : splitChild? row27943Orientation.signs box27943_9_gram8_run0 0 0 1 11 (50559785078727) false = box27943_9_gram8_left := by decide +kernel

private def box27943_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_9_gram8_run0 0 0 1 11 (50559785078727) true).map Grid.toRows)
private def box27943_9_gram8_right : Option (Grid 12) := box27943_9_gram8_rightRows.map Grid.ofRows
private theorem box27943_9_gram8_right_eq : splitChild? row27943Orientation.signs box27943_9_gram8_run0 0 0 1 11 (50559785078727) true = box27943_9_gram8_right := by decide +kernel

private def box27943_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_9_gram8_left.bind (run row27943Orientation.signs 2 0x61b585b1))).map Grid.toRows)
private def box27943_9_gram9_run0 : Option (Grid 12) := box27943_9_gram9_run0Rows.map Grid.ofRows
private theorem box27943_9_gram9_run0_eq : (box27943_9_gram8_left.bind (run row27943Orientation.signs 2 0x61b585b1)) = box27943_9_gram9_run0 := by decide +kernel

private theorem box27943_9_gram9_run : box27943_9_gram8_left.bind (run row27943Orientation.signs 2 0x61b585b1) = box27943_9_gram9_run0 :=
  box27943_9_gram9_run0_eq

private def box27943_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_9_gram9_run0 0 0 3 11 (-138420428953119) false).map Grid.toRows)
private def box27943_9_gram9_left : Option (Grid 12) := box27943_9_gram9_leftRows.map Grid.ofRows
private theorem box27943_9_gram9_left_eq : splitChild? row27943Orientation.signs box27943_9_gram9_run0 0 0 3 11 (-138420428953119) false = box27943_9_gram9_left := by decide +kernel

private def box27943_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_9_gram9_run0 0 0 3 11 (-138420428953119) true).map Grid.toRows)
private def box27943_9_gram9_right : Option (Grid 12) := box27943_9_gram9_rightRows.map Grid.ofRows
private theorem box27943_9_gram9_right_eq : splitChild? row27943Orientation.signs box27943_9_gram9_run0 0 0 3 11 (-138420428953119) true = box27943_9_gram9_right := by decide +kernel

private def box27943_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_9_gram9_left.bind (run row27943Orientation.signs 8 0xa253321021b0b083809373b898b3b031))).map Grid.toRows)
private def box27943_9_gram10_run0 : Option (Grid 12) := box27943_9_gram10_run0Rows.map Grid.ofRows
private theorem box27943_9_gram10_run0_eq : (box27943_9_gram9_left.bind (run row27943Orientation.signs 8 0xa253321021b0b083809373b898b3b031)) = box27943_9_gram10_run0 := by decide +kernel

private theorem box27943_9_gram10_run : box27943_9_gram9_left.bind (run row27943Orientation.signs 8 0xa253321021b0b083809373b898b3b031) = box27943_9_gram10_run0 :=
  box27943_9_gram10_run0_eq

private def box27943_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_9_gram10_run0 0 0 1 11 (36938595970320) false).map Grid.toRows)
private def box27943_9_gram10_left : Option (Grid 12) := box27943_9_gram10_leftRows.map Grid.ofRows
private theorem box27943_9_gram10_left_eq : splitChild? row27943Orientation.signs box27943_9_gram10_run0 0 0 1 11 (36938595970320) false = box27943_9_gram10_left := by decide +kernel

private def box27943_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_9_gram10_run0 0 0 1 11 (36938595970320) true).map Grid.toRows)
private def box27943_9_gram10_right : Option (Grid 12) := box27943_9_gram10_rightRows.map Grid.ofRows
private theorem box27943_9_gram10_right_eq : splitChild? row27943Orientation.signs box27943_9_gram10_run0 0 0 1 11 (36938595970320) true = box27943_9_gram10_right := by decide +kernel

private def box27943_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_9_gram10_left.bind (run row27943Orientation.signs 32 0x218771a4a1938193a76391b2a362763282b1b2619231632121306320321032b992a58193a26391b252b1b26160212130321032b992a59283a25382b152b1b2612130321032b992a692b39283a25382b152b1b2612130321032a6a25363b152b121b0321063b961b59685b08385b180b1b03121b0))).map Grid.toRows)
private def box27943_9_gram11_run0 : Option (Grid 12) := box27943_9_gram11_run0Rows.map Grid.ofRows
private theorem box27943_9_gram11_run0_eq : (box27943_9_gram10_left.bind (run row27943Orientation.signs 32 0x218771a4a1938193a76391b2a362763282b1b2619231632121306320321032b992a58193a26391b252b1b26160212130321032b992a59283a25382b152b1b2612130321032b992a692b39283a25382b152b1b2612130321032a6a25363b152b121b0321063b961b59685b08385b180b1b03121b0)) = box27943_9_gram11_run0 := by decide +kernel

private def box27943_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_9_gram11_run0.bind (run row27943Orientation.signs 26 0x218771a4a1938193a76391b2a362763282b1b2619231632121306320321032b992a58193a26391b252b1b26160212130321032b9))).map Grid.toRows)
private def box27943_9_gram11_run32 : Option (Grid 12) := box27943_9_gram11_run32Rows.map Grid.ofRows
private theorem box27943_9_gram11_run32_eq : (box27943_9_gram11_run0.bind (run row27943Orientation.signs 26 0x218771a4a1938193a76391b2a362763282b1b2619231632121306320321032b992a58193a26391b252b1b26160212130321032b9)) = box27943_9_gram11_run32 := by decide +kernel

private theorem box27943_9_gram11_run : box27943_9_gram10_left.bind (run row27943Orientation.signs 58 0x218771a4a1938193a76391b2a362763282b1b2619231632121306320321032b992a58193a26391b252b1b26160212130321032b992a59283a25382b152b1b2612130321032b992a692b39283a25382b152b1b2612130321032a6a25363b152b121b0321063b961b59685b08385b180b1b03121b0) = box27943_9_gram11_run32 :=
  run_from_eq row27943Orientation.signs 32 26 0x218771a4a1938193a76391b2a362763282b1b2619231632121306320321032b992a58193a26391b252b1b26160212130321032b992a59283a25382b152b1b2612130321032b992a692b39283a25382b152b1b2612130321032a6a25363b152b121b0321063b961b59685b08385b180b1b03121b0 box27943_9_gram11_run0_eq (box27943_9_gram11_run32_eq)

def box27943_9_gram11 : Tree 12 := .close 58 0x218771a4a1938193a76391b2a362763282b1b2619231632121306320321032b992a58193a26391b252b1b26160212130321032b992a59283a25382b152b1b2612130321032b992a692b39283a25382b152b1b2612130321032a6a25363b152b121b0321063b961b59685b08385b180b1b03121b0
private theorem box27943_9_gram11_checked : box27943_9_gram11.checkToFrom row27943Orientation.signs (fun _ => false) box27943_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box27943_9_gram11_run (by decide +kernel)

private def box27943_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_9_gram10_right.bind (run row27943Orientation.signs 32 0x321032b9218792a671a49283a763a16282b17681b261a2b0a740213063b932a6a09596b3a2b3ba638163a06263b160b1ba81b0615061603163b973b861b5a895968585b1b781b031))).map Grid.toRows)
private def box27943_9_gram12_run0 : Option (Grid 12) := box27943_9_gram12_run0Rows.map Grid.ofRows
private theorem box27943_9_gram12_run0_eq : (box27943_9_gram10_right.bind (run row27943Orientation.signs 32 0x321032b9218792a671a49283a763a16282b17681b261a2b0a740213063b932a6a09596b3a2b3ba638163a06263b160b1ba81b0615061603163b973b861b5a895968585b1b781b031)) = box27943_9_gram12_run0 := by decide +kernel

private def box27943_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_9_gram12_run0.bind (run row27943Orientation.signs 4 0x321032b9218792a6))).map Grid.toRows)
private def box27943_9_gram12_run32 : Option (Grid 12) := box27943_9_gram12_run32Rows.map Grid.ofRows
private theorem box27943_9_gram12_run32_eq : (box27943_9_gram12_run0.bind (run row27943Orientation.signs 4 0x321032b9218792a6)) = box27943_9_gram12_run32 := by decide +kernel

private theorem box27943_9_gram12_run : box27943_9_gram10_right.bind (run row27943Orientation.signs 36 0x321032b9218792a671a49283a763a16282b17681b261a2b0a740213063b932a6a09596b3a2b3ba638163a06263b160b1ba81b0615061603163b973b861b5a895968585b1b781b031) = box27943_9_gram12_run32 :=
  run_from_eq row27943Orientation.signs 32 4 0x321032b9218792a671a49283a763a16282b17681b261a2b0a740213063b932a6a09596b3a2b3ba638163a06263b160b1ba81b0615061603163b973b861b5a895968585b1b781b031 box27943_9_gram12_run0_eq (box27943_9_gram12_run32_eq)

def box27943_9_gram12 : Tree 12 := .close 36 0x321032b9218792a671a49283a763a16282b17681b261a2b0a740213063b932a6a09596b3a2b3ba638163a06263b160b1ba81b0615061603163b973b861b5a895968585b1b781b031
private theorem box27943_9_gram12_checked : box27943_9_gram12.checkToFrom row27943Orientation.signs (fun _ => false) box27943_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box27943_9_gram12_run (by decide +kernel)

def box27943_9_gram10 : Tree 12 := .split 8 0xa253321021b0b083809373b898b3b031 1 11 (36938595970320) box27943_9_gram11 box27943_9_gram12
private theorem box27943_9_gram10_checked : box27943_9_gram10.checkToFrom row27943Orientation.signs (fun _ => false) box27943_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box27943_9_gram10_run box27943_9_gram10_left_eq box27943_9_gram10_right_eq box27943_9_gram11_checked box27943_9_gram12_checked

private def box27943_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_9_gram9_right.bind (run row27943Orientation.signs 6 0xb083603163b99685809398b3))).map Grid.toRows)
private def box27943_9_gram13_run0 : Option (Grid 12) := box27943_9_gram13_run0Rows.map Grid.ofRows
private theorem box27943_9_gram13_run0_eq : (box27943_9_gram9_right.bind (run row27943Orientation.signs 6 0xb083603163b99685809398b3)) = box27943_9_gram13_run0 := by decide +kernel

private theorem box27943_9_gram13_run : box27943_9_gram9_right.bind (run row27943Orientation.signs 6 0xb083603163b99685809398b3) = box27943_9_gram13_run0 :=
  box27943_9_gram13_run0_eq

private def box27943_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_9_gram13_run0 0 0 1 11 (36938595970320) false).map Grid.toRows)
private def box27943_9_gram13_left : Option (Grid 12) := box27943_9_gram13_leftRows.map Grid.ofRows
private theorem box27943_9_gram13_left_eq : splitChild? row27943Orientation.signs box27943_9_gram13_run0 0 0 1 11 (36938595970320) false = box27943_9_gram13_left := by decide +kernel

private def box27943_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_9_gram13_run0 0 0 1 11 (36938595970320) true).map Grid.toRows)
private def box27943_9_gram13_right : Option (Grid 12) := box27943_9_gram13_rightRows.map Grid.ofRows
private theorem box27943_9_gram13_right_eq : splitChild? row27943Orientation.signs box27943_9_gram13_run0 0 0 1 11 (36938595970320) true = box27943_9_gram13_right := by decide +kernel

private def box27943_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_9_gram13_left.bind (run row27943Orientation.signs 32 0xba93ba5353a2a362a53253216320321032b952a992a5a2635263923121306320321032b952a992a5a2635263a253923121306320321091b3928363b152b132b160b1b26121b091b861b5b031))).map Grid.toRows)
private def box27943_9_gram14_run0 : Option (Grid 12) := box27943_9_gram14_run0Rows.map Grid.ofRows
private theorem box27943_9_gram14_run0_eq : (box27943_9_gram13_left.bind (run row27943Orientation.signs 32 0xba93ba5353a2a362a53253216320321032b952a992a5a2635263923121306320321032b952a992a5a2635263a253923121306320321091b3928363b152b132b160b1b26121b091b861b5b031)) = box27943_9_gram14_run0 := by decide +kernel

private def box27943_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_9_gram14_run0.bind (run row27943Orientation.signs 6 0xba93ba5353a2a362a5325321))).map Grid.toRows)
private def box27943_9_gram14_run32 : Option (Grid 12) := box27943_9_gram14_run32Rows.map Grid.ofRows
private theorem box27943_9_gram14_run32_eq : (box27943_9_gram14_run0.bind (run row27943Orientation.signs 6 0xba93ba5353a2a362a5325321)) = box27943_9_gram14_run32 := by decide +kernel

private theorem box27943_9_gram14_run : box27943_9_gram13_left.bind (run row27943Orientation.signs 38 0xba93ba5353a2a362a53253216320321032b952a992a5a2635263923121306320321032b952a992a5a2635263a253923121306320321091b3928363b152b132b160b1b26121b091b861b5b031) = box27943_9_gram14_run32 :=
  run_from_eq row27943Orientation.signs 32 6 0xba93ba5353a2a362a53253216320321032b952a992a5a2635263923121306320321032b952a992a5a2635263a253923121306320321091b3928363b152b132b160b1b26121b091b861b5b031 box27943_9_gram14_run0_eq (box27943_9_gram14_run32_eq)

def box27943_9_gram14 : Tree 12 := .close 38 0xba93ba5353a2a362a53253216320321032b952a992a5a2635263923121306320321032b952a992a5a2635263a253923121306320321091b3928363b152b132b160b1b26121b091b861b5b031
private theorem box27943_9_gram14_checked : box27943_9_gram14.checkToFrom row27943Orientation.signs (fun _ => false) box27943_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box27943_9_gram14_run (by decide +kernel)

private def box27943_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_9_gram13_right.bind (run row27943Orientation.signs 32 0xa174a76373827182a162763282b1b261a2b0ba902130321032a6a395a0959083a563816376b2a06286b1a2b180b1b261b05160212130a3b932a6a2b3ba638163a1535361b06150616351603163b973b861b5968586b185b1))).map Grid.toRows)
private def box27943_9_gram15_run0 : Option (Grid 12) := box27943_9_gram15_run0Rows.map Grid.ofRows
private theorem box27943_9_gram15_run0_eq : (box27943_9_gram13_right.bind (run row27943Orientation.signs 32 0xa174a76373827182a162763282b1b261a2b0ba902130321032a6a395a0959083a563816376b2a06286b1a2b180b1b261b05160212130a3b932a6a2b3ba638163a1535361b06150616351603163b973b861b5968586b185b1)) = box27943_9_gram15_run0 := by decide +kernel

private def box27943_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_9_gram15_run0.bind (run row27943Orientation.signs 12 0xa174a76373827182a162763282b1b261a2b0ba9021303210))).map Grid.toRows)
private def box27943_9_gram15_run32 : Option (Grid 12) := box27943_9_gram15_run32Rows.map Grid.ofRows
private theorem box27943_9_gram15_run32_eq : (box27943_9_gram15_run0.bind (run row27943Orientation.signs 12 0xa174a76373827182a162763282b1b261a2b0ba9021303210)) = box27943_9_gram15_run32 := by decide +kernel

private theorem box27943_9_gram15_run : box27943_9_gram13_right.bind (run row27943Orientation.signs 44 0xa174a76373827182a162763282b1b261a2b0ba902130321032a6a395a0959083a563816376b2a06286b1a2b180b1b261b05160212130a3b932a6a2b3ba638163a1535361b06150616351603163b973b861b5968586b185b1) = box27943_9_gram15_run32 :=
  run_from_eq row27943Orientation.signs 32 12 0xa174a76373827182a162763282b1b261a2b0ba902130321032a6a395a0959083a563816376b2a06286b1a2b180b1b261b05160212130a3b932a6a2b3ba638163a1535361b06150616351603163b973b861b5968586b185b1 box27943_9_gram15_run0_eq (box27943_9_gram15_run32_eq)

def box27943_9_gram15 : Tree 12 := .close 44 0xa174a76373827182a162763282b1b261a2b0ba902130321032a6a395a0959083a563816376b2a06286b1a2b180b1b261b05160212130a3b932a6a2b3ba638163a1535361b06150616351603163b973b861b5968586b185b1
private theorem box27943_9_gram15_checked : box27943_9_gram15.checkToFrom row27943Orientation.signs (fun _ => false) box27943_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box27943_9_gram15_run (by decide +kernel)

def box27943_9_gram13 : Tree 12 := .split 6 0xb083603163b99685809398b3 1 11 (36938595970320) box27943_9_gram14 box27943_9_gram15
private theorem box27943_9_gram13_checked : box27943_9_gram13.checkToFrom row27943Orientation.signs (fun _ => false) box27943_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box27943_9_gram13_run box27943_9_gram13_left_eq box27943_9_gram13_right_eq box27943_9_gram14_checked box27943_9_gram15_checked

def box27943_9_gram9 : Tree 12 := .split 2 0x61b585b1 3 11 (-138420428953119) box27943_9_gram10 box27943_9_gram13
private theorem box27943_9_gram9_checked : box27943_9_gram9.checkToFrom row27943Orientation.signs (fun _ => false) box27943_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box27943_9_gram9_run box27943_9_gram9_left_eq box27943_9_gram9_right_eq box27943_9_gram10_checked box27943_9_gram13_checked

private def box27943_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_9_gram8_right.bind (run row27943Orientation.signs 32 0x218771a4a7638163a753a162753252b182612130321032a676817581a2b02130321063b9a395a095ba63a5638163a062b3613261b051602121b063b99653a253ba81b36153615261b06150616351603163b973b8a1b661b59685a853985385b1b781b031))).map Grid.toRows)
private def box27943_9_gram16_run0 : Option (Grid 12) := box27943_9_gram16_run0Rows.map Grid.ofRows
private theorem box27943_9_gram16_run0_eq : (box27943_9_gram8_right.bind (run row27943Orientation.signs 32 0x218771a4a7638163a753a162753252b182612130321032a676817581a2b02130321063b9a395a095ba63a5638163a062b3613261b051602121b063b99653a253ba81b36153615261b06150616351603163b973b8a1b661b59685a853985385b1b781b031)) = box27943_9_gram16_run0 := by decide +kernel

private def box27943_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_9_gram16_run0.bind (run row27943Orientation.signs 18 0x218771a4a7638163a753a162753252b182612130321032a676817581a2b02130321063b9))).map Grid.toRows)
private def box27943_9_gram16_run32 : Option (Grid 12) := box27943_9_gram16_run32Rows.map Grid.ofRows
private theorem box27943_9_gram16_run32_eq : (box27943_9_gram16_run0.bind (run row27943Orientation.signs 18 0x218771a4a7638163a753a162753252b182612130321032a676817581a2b02130321063b9)) = box27943_9_gram16_run32 := by decide +kernel

private theorem box27943_9_gram16_run : box27943_9_gram8_right.bind (run row27943Orientation.signs 50 0x218771a4a7638163a753a162753252b182612130321032a676817581a2b02130321063b9a395a095ba63a5638163a062b3613261b051602121b063b99653a253ba81b36153615261b06150616351603163b973b8a1b661b59685a853985385b1b781b031) = box27943_9_gram16_run32 :=
  run_from_eq row27943Orientation.signs 32 18 0x218771a4a7638163a753a162753252b182612130321032a676817581a2b02130321063b9a395a095ba63a5638163a062b3613261b051602121b063b99653a253ba81b36153615261b06150616351603163b973b8a1b661b59685a853985385b1b781b031 box27943_9_gram16_run0_eq (box27943_9_gram16_run32_eq)

def box27943_9_gram16 : Tree 12 := .close 50 0x218771a4a7638163a753a162753252b182612130321032a676817581a2b02130321063b9a395a095ba63a5638163a062b3613261b051602121b063b99653a253ba81b36153615261b06150616351603163b973b8a1b661b59685a853985385b1b781b031
private theorem box27943_9_gram16_checked : box27943_9_gram16.checkToFrom row27943Orientation.signs (fun _ => false) box27943_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box27943_9_gram16_run (by decide +kernel)

def box27943_9_gram8 : Tree 12 := .split 2 0xa89398b3 1 11 (50559785078727) box27943_9_gram9 box27943_9_gram16
private theorem box27943_9_gram8_checked : box27943_9_gram8.checkToFrom row27943Orientation.signs (fun _ => false) box27943_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27943_9_gram8_run box27943_9_gram8_left_eq box27943_9_gram8_right_eq box27943_9_gram9_checked box27943_9_gram16_checked

def box27943_9_gram2 : Tree 12 := .split 0 0x0 3 11 (-161441033371360) box27943_9_gram3 box27943_9_gram8
private theorem box27943_9_gram2_checked : box27943_9_gram2.checkToFrom row27943Orientation.signs (fun _ => false) box27943_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27943_9_gram2_run box27943_9_gram2_left_eq box27943_9_gram2_right_eq box27943_9_gram3_checked box27943_9_gram8_checked

private def box27943_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_9_gram1_right.bind (run row27943Orientation.signs 17 0x9183986391638163985385b163b163b961b5b16591b3968363b1b38181b561b598b1))).map Grid.toRows)
private def box27943_9_gram17_run0 : Option (Grid 12) := box27943_9_gram17_run0Rows.map Grid.ofRows
private theorem box27943_9_gram17_run0_eq : (box27943_9_gram1_right.bind (run row27943Orientation.signs 17 0x9183986391638163985385b163b163b961b5b16591b3968363b1b38181b561b598b1)) = box27943_9_gram17_run0 := by decide +kernel

private theorem box27943_9_gram17_run : box27943_9_gram1_right.bind (run row27943Orientation.signs 17 0x9183986391638163985385b163b163b961b5b16591b3968363b1b38181b561b598b1) = box27943_9_gram17_run0 :=
  box27943_9_gram17_run0_eq

def box27943_9_gram17 : Tree 12 := .close 17 0x9183986391638163985385b163b163b961b5b16591b3968363b1b38181b561b598b1
private theorem box27943_9_gram17_checked : box27943_9_gram17.checkToFrom row27943Orientation.signs (fun _ => false) box27943_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box27943_9_gram17_run (by decide +kernel)

def box27943_9_gram1 : Tree 12 := .split 1 0xb1a3 1 11 (77802163295540) box27943_9_gram2 box27943_9_gram17
private theorem box27943_9_gram1_checked : box27943_9_gram1.checkToFrom row27943Orientation.signs (fun _ => false) box27943_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27943_9_gram1_run box27943_9_gram1_left_eq box27943_9_gram1_right_eq box27943_9_gram2_checked box27943_9_gram17_checked

private def box27943_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_9_gram0_right.bind (run row27943Orientation.signs 3 0x859398b3b093))).map Grid.toRows)
private def box27943_9_gram18_run0 : Option (Grid 12) := box27943_9_gram18_run0Rows.map Grid.ofRows
private theorem box27943_9_gram18_run0_eq : (box27943_9_gram0_right.bind (run row27943Orientation.signs 3 0x859398b3b093)) = box27943_9_gram18_run0 := by decide +kernel

private theorem box27943_9_gram18_run : box27943_9_gram0_right.bind (run row27943Orientation.signs 3 0x859398b3b093) = box27943_9_gram18_run0 :=
  box27943_9_gram18_run0_eq

private def box27943_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_9_gram18_run0 0 0 1 11 (82122047508234) false).map Grid.toRows)
private def box27943_9_gram18_left : Option (Grid 12) := box27943_9_gram18_leftRows.map Grid.ofRows
private theorem box27943_9_gram18_left_eq : splitChild? row27943Orientation.signs box27943_9_gram18_run0 0 0 1 11 (82122047508234) false = box27943_9_gram18_left := by decide +kernel

private def box27943_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_9_gram18_run0 0 0 1 11 (82122047508234) true).map Grid.toRows)
private def box27943_9_gram18_right : Option (Grid 12) := box27943_9_gram18_rightRows.map Grid.ofRows
private theorem box27943_9_gram18_right_eq : splitChild? row27943Orientation.signs box27943_9_gram18_run0 0 0 1 11 (82122047508234) true = box27943_9_gram18_right := by decide +kernel

private def box27943_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_9_gram18_left.bind (run row27943Orientation.signs 2 0x635161b5))).map Grid.toRows)
private def box27943_9_gram19_run0 : Option (Grid 12) := box27943_9_gram19_run0Rows.map Grid.ofRows
private theorem box27943_9_gram19_run0_eq : (box27943_9_gram18_left.bind (run row27943Orientation.signs 2 0x635161b5)) = box27943_9_gram19_run0 := by decide +kernel

private theorem box27943_9_gram19_run : box27943_9_gram18_left.bind (run row27943Orientation.signs 2 0x635161b5) = box27943_9_gram19_run0 :=
  box27943_9_gram19_run0_eq

private def box27943_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_9_gram19_run0 0 0 3 11 (-69358615698396) false).map Grid.toRows)
private def box27943_9_gram19_left : Option (Grid 12) := box27943_9_gram19_leftRows.map Grid.ofRows
private theorem box27943_9_gram19_left_eq : splitChild? row27943Orientation.signs box27943_9_gram19_run0 0 0 3 11 (-69358615698396) false = box27943_9_gram19_left := by decide +kernel

private def box27943_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_9_gram19_run0 0 0 3 11 (-69358615698396) true).map Grid.toRows)
private def box27943_9_gram19_right : Option (Grid 12) := box27943_9_gram19_rightRows.map Grid.ofRows
private theorem box27943_9_gram19_right_eq : splitChild? row27943Orientation.signs box27943_9_gram19_run0 0 0 3 11 (-69358615698396) true = box27943_9_gram19_right := by decide +kernel

private def box27943_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_9_gram19_left.bind (run row27943Orientation.signs 2 0x63b998b3))).map Grid.toRows)
private def box27943_9_gram20_run0 : Option (Grid 12) := box27943_9_gram20_run0Rows.map Grid.ofRows
private theorem box27943_9_gram20_run0_eq : (box27943_9_gram19_left.bind (run row27943Orientation.signs 2 0x63b998b3)) = box27943_9_gram20_run0 := by decide +kernel

private theorem box27943_9_gram20_run : box27943_9_gram19_left.bind (run row27943Orientation.signs 2 0x63b998b3) = box27943_9_gram20_run0 :=
  box27943_9_gram20_run0_eq

private def box27943_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_9_gram20_run0 0 0 1 11 (52719727185074) false).map Grid.toRows)
private def box27943_9_gram20_left : Option (Grid 12) := box27943_9_gram20_leftRows.map Grid.ofRows
private theorem box27943_9_gram20_left_eq : splitChild? row27943Orientation.signs box27943_9_gram20_run0 0 0 1 11 (52719727185074) false = box27943_9_gram20_left := by decide +kernel

private def box27943_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_9_gram20_run0 0 0 1 11 (52719727185074) true).map Grid.toRows)
private def box27943_9_gram20_right : Option (Grid 12) := box27943_9_gram20_rightRows.map Grid.ofRows
private theorem box27943_9_gram20_right_eq : splitChild? row27943Orientation.signs box27943_9_gram20_run0 0 0 1 11 (52719727185074) true = box27943_9_gram20_right := by decide +kernel

private def box27943_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_9_gram20_left.bind (run row27943Orientation.signs 1 0xb051))).map Grid.toRows)
private def box27943_9_gram21_run0 : Option (Grid 12) := box27943_9_gram21_run0Rows.map Grid.ofRows
private theorem box27943_9_gram21_run0_eq : (box27943_9_gram20_left.bind (run row27943Orientation.signs 1 0xb051)) = box27943_9_gram21_run0 := by decide +kernel

private theorem box27943_9_gram21_run : box27943_9_gram20_left.bind (run row27943Orientation.signs 1 0xb051) = box27943_9_gram21_run0 :=
  box27943_9_gram21_run0_eq

private def box27943_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_9_gram21_run0 0 0 3 11 (-92379220116637) false).map Grid.toRows)
private def box27943_9_gram21_left : Option (Grid 12) := box27943_9_gram21_leftRows.map Grid.ofRows
private theorem box27943_9_gram21_left_eq : splitChild? row27943Orientation.signs box27943_9_gram21_run0 0 0 3 11 (-92379220116637) false = box27943_9_gram21_left := by decide +kernel

private def box27943_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_9_gram21_run0 0 0 3 11 (-92379220116637) true).map Grid.toRows)
private def box27943_9_gram21_right : Option (Grid 12) := box27943_9_gram21_rightRows.map Grid.ofRows
private theorem box27943_9_gram21_right_eq : splitChild? row27943Orientation.signs box27943_9_gram21_run0 0 0 3 11 (-92379220116637) true = box27943_9_gram21_right := by decide +kernel

private def box27943_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_9_gram21_left.bind (run row27943Orientation.signs 17 0x65b36320321032b1603121b063b5b03163b99685b08385b18031819391b391b898b3))).map Grid.toRows)
private def box27943_9_gram22_run0 : Option (Grid 12) := box27943_9_gram22_run0Rows.map Grid.ofRows
private theorem box27943_9_gram22_run0_eq : (box27943_9_gram21_left.bind (run row27943Orientation.signs 17 0x65b36320321032b1603121b063b5b03163b99685b08385b18031819391b391b898b3)) = box27943_9_gram22_run0 := by decide +kernel

private theorem box27943_9_gram22_run : box27943_9_gram21_left.bind (run row27943Orientation.signs 17 0x65b36320321032b1603121b063b5b03163b99685b08385b18031819391b391b898b3) = box27943_9_gram22_run0 :=
  box27943_9_gram22_run0_eq

def box27943_9_gram22 : Tree 12 := .close 17 0x65b36320321032b1603121b063b5b03163b99685b08385b18031819391b391b898b3
private theorem box27943_9_gram22_checked : box27943_9_gram22.checkToFrom row27943Orientation.signs (fun _ => false) box27943_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box27943_9_gram22_run (by decide +kernel)

private def box27943_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_9_gram21_right.bind (run row27943Orientation.signs 7 0x6320321063b521b360b232b1b031))).map Grid.toRows)
private def box27943_9_gram23_run0 : Option (Grid 12) := box27943_9_gram23_run0Rows.map Grid.ofRows
private theorem box27943_9_gram23_run0_eq : (box27943_9_gram21_right.bind (run row27943Orientation.signs 7 0x6320321063b521b360b232b1b031)) = box27943_9_gram23_run0 := by decide +kernel

private theorem box27943_9_gram23_run : box27943_9_gram21_right.bind (run row27943Orientation.signs 7 0x6320321063b521b360b232b1b031) = box27943_9_gram23_run0 :=
  box27943_9_gram23_run0_eq

def box27943_9_gram23 : Tree 12 := .close 7 0x6320321063b521b360b232b1b031
private theorem box27943_9_gram23_checked : box27943_9_gram23.checkToFrom row27943Orientation.signs (fun _ => false) box27943_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box27943_9_gram23_run (by decide +kernel)

def box27943_9_gram21 : Tree 12 := .split 1 0xb051 3 11 (-92379220116637) box27943_9_gram22 box27943_9_gram23
private theorem box27943_9_gram21_checked : box27943_9_gram21.checkToFrom row27943Orientation.signs (fun _ => false) box27943_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box27943_9_gram21_run box27943_9_gram21_left_eq box27943_9_gram21_right_eq box27943_9_gram22_checked box27943_9_gram23_checked

private def box27943_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_9_gram20_right.bind (run row27943Orientation.signs 4 0x81b58593985385b1))).map Grid.toRows)
private def box27943_9_gram24_run0 : Option (Grid 12) := box27943_9_gram24_run0Rows.map Grid.ofRows
private theorem box27943_9_gram24_run0_eq : (box27943_9_gram20_right.bind (run row27943Orientation.signs 4 0x81b58593985385b1)) = box27943_9_gram24_run0 := by decide +kernel

private theorem box27943_9_gram24_run : box27943_9_gram20_right.bind (run row27943Orientation.signs 4 0x81b58593985385b1) = box27943_9_gram24_run0 :=
  box27943_9_gram24_run0_eq

def box27943_9_gram24 : Tree 12 := .close 4 0x81b58593985385b1
private theorem box27943_9_gram24_checked : box27943_9_gram24.checkToFrom row27943Orientation.signs (fun _ => false) box27943_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box27943_9_gram24_run (by decide +kernel)

def box27943_9_gram20 : Tree 12 := .split 2 0x63b998b3 1 11 (52719727185074) box27943_9_gram21 box27943_9_gram24
private theorem box27943_9_gram20_checked : box27943_9_gram20.checkToFrom row27943Orientation.signs (fun _ => false) box27943_9_gram19_left = true :=
  Tree.checkToFrom_split_eq box27943_9_gram20_run box27943_9_gram20_left_eq box27943_9_gram20_right_eq box27943_9_gram21_checked box27943_9_gram24_checked

private def box27943_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_9_gram19_right.bind (run row27943Orientation.signs 3 0x53b663b563b8))).map Grid.toRows)
private def box27943_9_gram25_run0 : Option (Grid 12) := box27943_9_gram25_run0Rows.map Grid.ofRows
private theorem box27943_9_gram25_run0_eq : (box27943_9_gram19_right.bind (run row27943Orientation.signs 3 0x53b663b563b8)) = box27943_9_gram25_run0 := by decide +kernel

private theorem box27943_9_gram25_run : box27943_9_gram19_right.bind (run row27943Orientation.signs 3 0x53b663b563b8) = box27943_9_gram25_run0 :=
  box27943_9_gram25_run0_eq

def box27943_9_gram25 : Tree 12 := .close 3 0x53b663b563b8
private theorem box27943_9_gram25_checked : box27943_9_gram25.checkToFrom row27943Orientation.signs (fun _ => false) box27943_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box27943_9_gram25_run (by decide +kernel)

def box27943_9_gram19 : Tree 12 := .split 2 0x635161b5 3 11 (-69358615698396) box27943_9_gram20 box27943_9_gram25
private theorem box27943_9_gram19_checked : box27943_9_gram19.checkToFrom row27943Orientation.signs (fun _ => false) box27943_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box27943_9_gram19_run box27943_9_gram19_left_eq box27943_9_gram19_right_eq box27943_9_gram20_checked box27943_9_gram25_checked

private def box27943_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_9_gram18_right.bind (run row27943Orientation.signs 1 0x81b5))).map Grid.toRows)
private def box27943_9_gram26_run0 : Option (Grid 12) := box27943_9_gram26_run0Rows.map Grid.ofRows
private theorem box27943_9_gram26_run0_eq : (box27943_9_gram18_right.bind (run row27943Orientation.signs 1 0x81b5)) = box27943_9_gram26_run0 := by decide +kernel

private theorem box27943_9_gram26_run : box27943_9_gram18_right.bind (run row27943Orientation.signs 1 0x81b5) = box27943_9_gram26_run0 :=
  box27943_9_gram26_run0_eq

def box27943_9_gram26 : Tree 12 := .close 1 0x81b5
private theorem box27943_9_gram26_checked : box27943_9_gram26.checkToFrom row27943Orientation.signs (fun _ => false) box27943_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box27943_9_gram26_run (by decide +kernel)

def box27943_9_gram18 : Tree 12 := .split 3 0x859398b3b093 1 11 (82122047508234) box27943_9_gram19 box27943_9_gram26
private theorem box27943_9_gram18_checked : box27943_9_gram18.checkToFrom row27943Orientation.signs (fun _ => false) box27943_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27943_9_gram18_run box27943_9_gram18_left_eq box27943_9_gram18_right_eq box27943_9_gram19_checked box27943_9_gram26_checked

def box27943_9_gram0 : Tree 12 := .split 9 0x3210a0932130321063a996a5ba95a395b781 3 11 (-115399824534878) box27943_9_gram1 box27943_9_gram18
private theorem box27943_9_gram0_checked : box27943_9_gram0.checkToFrom row27943Orientation.signs (fun _ => false) box27943_9_start = true :=
  Tree.checkToFrom_split_eq box27943_9_gram0_run box27943_9_gram0_left_eq box27943_9_gram0_right_eq box27943_9_gram1_checked box27943_9_gram18_checked

def box27943_9 : CoherenceTree 12 := .box box27943_9_gram0

theorem box27943_9_checked : box27943_9.withAngles row27943Pattern row27943Orientation.signs row27943Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27943Pattern) (s := row27943Orientation.signs) (cuts := row27943Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27943_9_gram0)
    box27943_9_start_eq box27943_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

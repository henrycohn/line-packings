module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27943 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27943_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27943Pattern row27943Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27943_8_start : Option (Grid 12) := box27943_8_startRows.map Grid.ofRows
private theorem box27943_8_start_eq : (some (angleStart row27943Pattern row27943Cuts (206743370393976, 207112806300908))) = box27943_8_start := by decide +kernel

private def box27943_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_8_start.bind (run row27943Orientation.signs 13 0x21303210213032102130321091a3a093213063a996a5ba95a395))).map Grid.toRows)
private def box27943_8_gram0_run0 : Option (Grid 12) := box27943_8_gram0_run0Rows.map Grid.ofRows
private theorem box27943_8_gram0_run0_eq : (box27943_8_start.bind (run row27943Orientation.signs 13 0x21303210213032102130321091a3a093213063a996a5ba95a395)) = box27943_8_gram0_run0 := by decide +kernel

private theorem box27943_8_gram0_run : box27943_8_start.bind (run row27943Orientation.signs 13 0x21303210213032102130321091a3a093213063a996a5ba95a395) = box27943_8_gram0_run0 :=
  box27943_8_gram0_run0_eq

private def box27943_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_8_gram0_run0 0 0 3 11 (-114671920349500) false).map Grid.toRows)
private def box27943_8_gram0_left : Option (Grid 12) := box27943_8_gram0_leftRows.map Grid.ofRows
private theorem box27943_8_gram0_left_eq : splitChild? row27943Orientation.signs box27943_8_gram0_run0 0 0 3 11 (-114671920349500) false = box27943_8_gram0_left := by decide +kernel

private def box27943_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_8_gram0_run0 0 0 3 11 (-114671920349500) true).map Grid.toRows)
private def box27943_8_gram0_right : Option (Grid 12) := box27943_8_gram0_rightRows.map Grid.ofRows
private theorem box27943_8_gram0_right_eq : splitChild? row27943Orientation.signs box27943_8_gram0_run0 0 0 3 11 (-114671920349500) true = box27943_8_gram0_right := by decide +kernel

private def box27943_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_8_gram0_left.bind (run row27943Orientation.signs 1 0xb1a3))).map Grid.toRows)
private def box27943_8_gram1_run0 : Option (Grid 12) := box27943_8_gram1_run0Rows.map Grid.ofRows
private theorem box27943_8_gram1_run0_eq : (box27943_8_gram0_left.bind (run row27943Orientation.signs 1 0xb1a3)) = box27943_8_gram1_run0 := by decide +kernel

private theorem box27943_8_gram1_run : box27943_8_gram0_left.bind (run row27943Orientation.signs 1 0xb1a3) = box27943_8_gram1_run0 :=
  box27943_8_gram1_run0_eq

private def box27943_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_8_gram1_run0 0 0 1 11 (76947473778658) false).map Grid.toRows)
private def box27943_8_gram1_left : Option (Grid 12) := box27943_8_gram1_leftRows.map Grid.ofRows
private theorem box27943_8_gram1_left_eq : splitChild? row27943Orientation.signs box27943_8_gram1_run0 0 0 1 11 (76947473778658) false = box27943_8_gram1_left := by decide +kernel

private def box27943_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_8_gram1_run0 0 0 1 11 (76947473778658) true).map Grid.toRows)
private def box27943_8_gram1_right : Option (Grid 12) := box27943_8_gram1_rightRows.map Grid.ofRows
private theorem box27943_8_gram1_right_eq : splitChild? row27943Orientation.signs box27943_8_gram1_run0 0 0 1 11 (76947473778658) true = box27943_8_gram1_right := by decide +kernel

private theorem box27943_8_gram2_run : box27943_8_gram1_left.bind (run row27943Orientation.signs 0 0x0) = box27943_8_gram1_left :=
  run_from_zero row27943Orientation.signs 0 box27943_8_gram1_left

private def box27943_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_8_gram1_left 0 0 3 11 (-160892363325204) false).map Grid.toRows)
private def box27943_8_gram2_left : Option (Grid 12) := box27943_8_gram2_leftRows.map Grid.ofRows
private theorem box27943_8_gram2_left_eq : splitChild? row27943Orientation.signs box27943_8_gram1_left 0 0 3 11 (-160892363325204) false = box27943_8_gram2_left := by decide +kernel

private def box27943_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_8_gram1_left 0 0 3 11 (-160892363325204) true).map Grid.toRows)
private def box27943_8_gram2_right : Option (Grid 12) := box27943_8_gram2_rightRows.map Grid.ofRows
private theorem box27943_8_gram2_right_eq : splitChild? row27943Orientation.signs box27943_8_gram1_left 0 0 3 11 (-160892363325204) true = box27943_8_gram2_right := by decide +kernel

private def box27943_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_8_gram2_left.bind (run row27943Orientation.signs 2 0x809398b3))).map Grid.toRows)
private def box27943_8_gram3_run0 : Option (Grid 12) := box27943_8_gram3_run0Rows.map Grid.ofRows
private theorem box27943_8_gram3_run0_eq : (box27943_8_gram2_left.bind (run row27943Orientation.signs 2 0x809398b3)) = box27943_8_gram3_run0 := by decide +kernel

private theorem box27943_8_gram3_run : box27943_8_gram2_left.bind (run row27943Orientation.signs 2 0x809398b3) = box27943_8_gram3_run0 :=
  box27943_8_gram3_run0_eq

private def box27943_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_8_gram3_run0 0 0 1 11 (47107688760818) false).map Grid.toRows)
private def box27943_8_gram3_left : Option (Grid 12) := box27943_8_gram3_leftRows.map Grid.ofRows
private theorem box27943_8_gram3_left_eq : splitChild? row27943Orientation.signs box27943_8_gram3_run0 0 0 1 11 (47107688760818) false = box27943_8_gram3_left := by decide +kernel

private def box27943_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_8_gram3_run0 0 0 1 11 (47107688760818) true).map Grid.toRows)
private def box27943_8_gram3_right : Option (Grid 12) := box27943_8_gram3_rightRows.map Grid.ofRows
private theorem box27943_8_gram3_right_eq : splitChild? row27943Orientation.signs box27943_8_gram3_run0 0 0 1 11 (47107688760818) true = box27943_8_gram3_right := by decide +kernel

private def box27943_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_8_gram3_left.bind (run row27943Orientation.signs 5 0x63b161b5a39553b1b031))).map Grid.toRows)
private def box27943_8_gram4_run0 : Option (Grid 12) := box27943_8_gram4_run0Rows.map Grid.ofRows
private theorem box27943_8_gram4_run0_eq : (box27943_8_gram3_left.bind (run row27943Orientation.signs 5 0x63b161b5a39553b1b031)) = box27943_8_gram4_run0 := by decide +kernel

private theorem box27943_8_gram4_run : box27943_8_gram3_left.bind (run row27943Orientation.signs 5 0x63b161b5a39553b1b031) = box27943_8_gram4_run0 :=
  box27943_8_gram4_run0_eq

private def box27943_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_8_gram4_run0 0 0 3 11 (-184002584813056) false).map Grid.toRows)
private def box27943_8_gram4_left : Option (Grid 12) := box27943_8_gram4_leftRows.map Grid.ofRows
private theorem box27943_8_gram4_left_eq : splitChild? row27943Orientation.signs box27943_8_gram4_run0 0 0 3 11 (-184002584813056) false = box27943_8_gram4_left := by decide +kernel

private def box27943_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_8_gram4_run0 0 0 3 11 (-184002584813056) true).map Grid.toRows)
private def box27943_8_gram4_right : Option (Grid 12) := box27943_8_gram4_rightRows.map Grid.ofRows
private theorem box27943_8_gram4_right_eq : splitChild? row27943Orientation.signs box27943_8_gram4_run0 0 0 3 11 (-184002584813056) true = box27943_8_gram4_right := by decide +kernel

private def box27943_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_8_gram4_left.bind (run row27943Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27943_8_gram5_run0 : Option (Grid 12) := box27943_8_gram5_run0Rows.map Grid.ofRows
private theorem box27943_8_gram5_run0_eq : (box27943_8_gram4_left.bind (run row27943Orientation.signs 1 0xb031)) = box27943_8_gram5_run0 := by decide +kernel

private theorem box27943_8_gram5_run : box27943_8_gram4_left.bind (run row27943Orientation.signs 1 0xb031) = box27943_8_gram5_run0 :=
  box27943_8_gram5_run0_eq

def box27943_8_gram5 : Tree 12 := .close 1 0xb031
private theorem box27943_8_gram5_checked : box27943_8_gram5.checkToFrom row27943Orientation.signs (fun _ => false) box27943_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box27943_8_gram5_run (by decide +kernel)

private def box27943_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_8_gram4_right.bind (run row27943Orientation.signs 32 0x321032b921b5b26592b352a3b193a26391b2a362b13232b1b2315231b321213032b992a692b3a25352b132b19281213092a632a6a25382b19681321021b063b98193b08380b18091968198b391b3b083))).map Grid.toRows)
private def box27943_8_gram6_run0 : Option (Grid 12) := box27943_8_gram6_run0Rows.map Grid.ofRows
private theorem box27943_8_gram6_run0_eq : (box27943_8_gram4_right.bind (run row27943Orientation.signs 32 0x321032b921b5b26592b352a3b193a26391b2a362b13232b1b2315231b321213032b992a692b3a25352b132b19281213092a632a6a25382b19681321021b063b98193b08380b18091968198b391b3b083)) = box27943_8_gram6_run0 := by decide +kernel

private def box27943_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_8_gram6_run0.bind (run row27943Orientation.signs 8 0x321032b921b5b26592b352a3b193a263))).map Grid.toRows)
private def box27943_8_gram6_run32 : Option (Grid 12) := box27943_8_gram6_run32Rows.map Grid.ofRows
private theorem box27943_8_gram6_run32_eq : (box27943_8_gram6_run0.bind (run row27943Orientation.signs 8 0x321032b921b5b26592b352a3b193a263)) = box27943_8_gram6_run32 := by decide +kernel

private theorem box27943_8_gram6_run : box27943_8_gram4_right.bind (run row27943Orientation.signs 40 0x321032b921b5b26592b352a3b193a26391b2a362b13232b1b2315231b321213032b992a692b3a25352b132b19281213092a632a6a25382b19681321021b063b98193b08380b18091968198b391b3b083) = box27943_8_gram6_run32 :=
  run_from_eq row27943Orientation.signs 32 8 0x321032b921b5b26592b352a3b193a26391b2a362b13232b1b2315231b321213032b992a692b3a25352b132b19281213092a632a6a25382b19681321021b063b98193b08380b18091968198b391b3b083 box27943_8_gram6_run0_eq (box27943_8_gram6_run32_eq)

def box27943_8_gram6 : Tree 12 := .close 40 0x321032b921b5b26592b352a3b193a26391b2a362b13232b1b2315231b321213032b992a692b3a25352b132b19281213092a632a6a25382b19681321021b063b98193b08380b18091968198b391b3b083
private theorem box27943_8_gram6_checked : box27943_8_gram6.checkToFrom row27943Orientation.signs (fun _ => false) box27943_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box27943_8_gram6_run (by decide +kernel)

def box27943_8_gram4 : Tree 12 := .split 5 0x63b161b5a39553b1b031 3 11 (-184002584813056) box27943_8_gram5 box27943_8_gram6
private theorem box27943_8_gram4_checked : box27943_8_gram4.checkToFrom row27943Orientation.signs (fun _ => false) box27943_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box27943_8_gram4_run box27943_8_gram4_left_eq box27943_8_gram4_right_eq box27943_8_gram5_checked box27943_8_gram6_checked

private def box27943_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_8_gram3_right.bind (run row27943Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27943_8_gram7_run0 : Option (Grid 12) := box27943_8_gram7_run0Rows.map Grid.ofRows
private theorem box27943_8_gram7_run0_eq : (box27943_8_gram3_right.bind (run row27943Orientation.signs 1 0xb031)) = box27943_8_gram7_run0 := by decide +kernel

private theorem box27943_8_gram7_run : box27943_8_gram3_right.bind (run row27943Orientation.signs 1 0xb031) = box27943_8_gram7_run0 :=
  box27943_8_gram7_run0_eq

def box27943_8_gram7 : Tree 12 := .close 1 0xb031
private theorem box27943_8_gram7_checked : box27943_8_gram7.checkToFrom row27943Orientation.signs (fun _ => false) box27943_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box27943_8_gram7_run (by decide +kernel)

def box27943_8_gram3 : Tree 12 := .split 2 0x809398b3 1 11 (47107688760818) box27943_8_gram4 box27943_8_gram7
private theorem box27943_8_gram3_checked : box27943_8_gram3.checkToFrom row27943Orientation.signs (fun _ => false) box27943_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box27943_8_gram3_run box27943_8_gram3_left_eq box27943_8_gram3_right_eq box27943_8_gram4_checked box27943_8_gram7_checked

private def box27943_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_8_gram2_right.bind (run row27943Orientation.signs 2 0xa89398b3))).map Grid.toRows)
private def box27943_8_gram8_run0 : Option (Grid 12) := box27943_8_gram8_run0Rows.map Grid.ofRows
private theorem box27943_8_gram8_run0_eq : (box27943_8_gram2_right.bind (run row27943Orientation.signs 2 0xa89398b3)) = box27943_8_gram8_run0 := by decide +kernel

private theorem box27943_8_gram8_run : box27943_8_gram2_right.bind (run row27943Orientation.signs 2 0xa89398b3) = box27943_8_gram8_run0 :=
  box27943_8_gram8_run0_eq

private def box27943_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_8_gram8_run0 0 0 1 11 (49589254088375) false).map Grid.toRows)
private def box27943_8_gram8_left : Option (Grid 12) := box27943_8_gram8_leftRows.map Grid.ofRows
private theorem box27943_8_gram8_left_eq : splitChild? row27943Orientation.signs box27943_8_gram8_run0 0 0 1 11 (49589254088375) false = box27943_8_gram8_left := by decide +kernel

private def box27943_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_8_gram8_run0 0 0 1 11 (49589254088375) true).map Grid.toRows)
private def box27943_8_gram8_right : Option (Grid 12) := box27943_8_gram8_rightRows.map Grid.ofRows
private theorem box27943_8_gram8_right_eq : splitChild? row27943Orientation.signs box27943_8_gram8_run0 0 0 1 11 (49589254088375) true = box27943_8_gram8_right := by decide +kernel

private def box27943_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_8_gram8_left.bind (run row27943Orientation.signs 2 0x61b585b1))).map Grid.toRows)
private def box27943_8_gram9_run0 : Option (Grid 12) := box27943_8_gram9_run0Rows.map Grid.ofRows
private theorem box27943_8_gram9_run0_eq : (box27943_8_gram8_left.bind (run row27943Orientation.signs 2 0x61b585b1)) = box27943_8_gram9_run0 := by decide +kernel

private theorem box27943_8_gram9_run : box27943_8_gram8_left.bind (run row27943Orientation.signs 2 0x61b585b1) = box27943_8_gram9_run0 :=
  box27943_8_gram9_run0_eq

private def box27943_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_8_gram9_run0 0 0 3 11 (-137782141837352) false).map Grid.toRows)
private def box27943_8_gram9_left : Option (Grid 12) := box27943_8_gram9_leftRows.map Grid.ofRows
private theorem box27943_8_gram9_left_eq : splitChild? row27943Orientation.signs box27943_8_gram9_run0 0 0 3 11 (-137782141837352) false = box27943_8_gram9_left := by decide +kernel

private def box27943_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_8_gram9_run0 0 0 3 11 (-137782141837352) true).map Grid.toRows)
private def box27943_8_gram9_right : Option (Grid 12) := box27943_8_gram9_rightRows.map Grid.ofRows
private theorem box27943_8_gram9_right_eq : splitChild? row27943Orientation.signs box27943_8_gram9_run0 0 0 3 11 (-137782141837352) true = box27943_8_gram9_right := by decide +kernel

private def box27943_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_8_gram9_left.bind (run row27943Orientation.signs 7 0x321021b0b083809398b391b3b031))).map Grid.toRows)
private def box27943_8_gram10_run0 : Option (Grid 12) := box27943_8_gram10_run0Rows.map Grid.ofRows
private theorem box27943_8_gram10_run0_eq : (box27943_8_gram9_left.bind (run row27943Orientation.signs 7 0x321021b0b083809398b391b3b031)) = box27943_8_gram10_run0 := by decide +kernel

private theorem box27943_8_gram10_run : box27943_8_gram9_left.bind (run row27943Orientation.signs 7 0x321021b0b083809398b391b3b031) = box27943_8_gram10_run0 :=
  box27943_8_gram10_run0_eq

private def box27943_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_8_gram10_run0 0 0 1 11 (35910144243233) false).map Grid.toRows)
private def box27943_8_gram10_left : Option (Grid 12) := box27943_8_gram10_leftRows.map Grid.ofRows
private theorem box27943_8_gram10_left_eq : splitChild? row27943Orientation.signs box27943_8_gram10_run0 0 0 1 11 (35910144243233) false = box27943_8_gram10_left := by decide +kernel

private def box27943_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_8_gram10_run0 0 0 1 11 (35910144243233) true).map Grid.toRows)
private def box27943_8_gram10_right : Option (Grid 12) := box27943_8_gram10_rightRows.map Grid.ofRows
private theorem box27943_8_gram10_right_eq : splitChild? row27943Orientation.signs box27943_8_gram10_run0 0 0 1 11 (35910144243233) true = box27943_8_gram10_right := by decide +kernel

private def box27943_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_8_gram10_left.bind (run row27943Orientation.signs 32 0x321032b992a5a2635231632121306320321032b992a592b3a25352b1b26160212130321032b992a692b3a2539281b2612130321032a69283a25363b182b152b121b0321063b991b661b59685b08385b180b1b03121b0))).map Grid.toRows)
private def box27943_8_gram11_run0 : Option (Grid 12) := box27943_8_gram11_run0Rows.map Grid.ofRows
private theorem box27943_8_gram11_run0_eq : (box27943_8_gram10_left.bind (run row27943Orientation.signs 32 0x321032b992a5a2635231632121306320321032b992a592b3a25352b1b26160212130321032b992a692b3a2539281b2612130321032a69283a25363b182b152b121b0321063b991b661b59685b08385b180b1b03121b0)) = box27943_8_gram11_run0 := by decide +kernel

private def box27943_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_8_gram11_run0.bind (run row27943Orientation.signs 11 0x321032b992a5a2635231632121306320321032b992a5))).map Grid.toRows)
private def box27943_8_gram11_run32 : Option (Grid 12) := box27943_8_gram11_run32Rows.map Grid.ofRows
private theorem box27943_8_gram11_run32_eq : (box27943_8_gram11_run0.bind (run row27943Orientation.signs 11 0x321032b992a5a2635231632121306320321032b992a5)) = box27943_8_gram11_run32 := by decide +kernel

private theorem box27943_8_gram11_run : box27943_8_gram10_left.bind (run row27943Orientation.signs 43 0x321032b992a5a2635231632121306320321032b992a592b3a25352b1b26160212130321032b992a692b3a2539281b2612130321032a69283a25363b182b152b121b0321063b991b661b59685b08385b180b1b03121b0) = box27943_8_gram11_run32 :=
  run_from_eq row27943Orientation.signs 32 11 0x321032b992a5a2635231632121306320321032b992a592b3a25352b1b26160212130321032b992a692b3a2539281b2612130321032a69283a25363b182b152b121b0321063b991b661b59685b08385b180b1b03121b0 box27943_8_gram11_run0_eq (box27943_8_gram11_run32_eq)

def box27943_8_gram11 : Tree 12 := .close 43 0x321032b992a5a2635231632121306320321032b992a592b3a25352b1b26160212130321032b992a692b3a2539281b2612130321032a69283a25363b182b152b121b0321063b991b661b59685b08385b180b1b03121b0
private theorem box27943_8_gram11_checked : box27943_8_gram11.checkToFrom row27943Orientation.signs (fun _ => false) box27943_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box27943_8_gram11_run (by decide +kernel)

private def box27943_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_8_gram10_right.bind (run row27943Orientation.signs 29 0x218771a4a7638163a162763286b1a2b182b132b17681b2612130a1b632a6ba95a2b3ba63a563816363b1ba8163b973b861b5a895968585b1b781))).map Grid.toRows)
private def box27943_8_gram12_run0 : Option (Grid 12) := box27943_8_gram12_run0Rows.map Grid.ofRows
private theorem box27943_8_gram12_run0_eq : (box27943_8_gram10_right.bind (run row27943Orientation.signs 29 0x218771a4a7638163a162763286b1a2b182b132b17681b2612130a1b632a6ba95a2b3ba63a563816363b1ba8163b973b861b5a895968585b1b781)) = box27943_8_gram12_run0 := by decide +kernel

private theorem box27943_8_gram12_run : box27943_8_gram10_right.bind (run row27943Orientation.signs 29 0x218771a4a7638163a162763286b1a2b182b132b17681b2612130a1b632a6ba95a2b3ba63a563816363b1ba8163b973b861b5a895968585b1b781) = box27943_8_gram12_run0 :=
  box27943_8_gram12_run0_eq

def box27943_8_gram12 : Tree 12 := .close 29 0x218771a4a7638163a162763286b1a2b182b132b17681b2612130a1b632a6ba95a2b3ba63a563816363b1ba8163b973b861b5a895968585b1b781
private theorem box27943_8_gram12_checked : box27943_8_gram12.checkToFrom row27943Orientation.signs (fun _ => false) box27943_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box27943_8_gram12_run (by decide +kernel)

def box27943_8_gram10 : Tree 12 := .split 7 0x321021b0b083809398b391b3b031 1 11 (35910144243233) box27943_8_gram11 box27943_8_gram12
private theorem box27943_8_gram10_checked : box27943_8_gram10.checkToFrom row27943Orientation.signs (fun _ => false) box27943_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box27943_8_gram10_run box27943_8_gram10_left_eq box27943_8_gram10_right_eq box27943_8_gram11_checked box27943_8_gram12_checked

private def box27943_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_8_gram9_right.bind (run row27943Orientation.signs 6 0xb083603163b98093968598b3))).map Grid.toRows)
private def box27943_8_gram13_run0 : Option (Grid 12) := box27943_8_gram13_run0Rows.map Grid.ofRows
private theorem box27943_8_gram13_run0_eq : (box27943_8_gram9_right.bind (run row27943Orientation.signs 6 0xb083603163b98093968598b3)) = box27943_8_gram13_run0 := by decide +kernel

private theorem box27943_8_gram13_run : box27943_8_gram9_right.bind (run row27943Orientation.signs 6 0xb083603163b98093968598b3) = box27943_8_gram13_run0 :=
  box27943_8_gram13_run0_eq

private def box27943_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_8_gram13_run0 0 0 1 11 (35910144243233) false).map Grid.toRows)
private def box27943_8_gram13_left : Option (Grid 12) := box27943_8_gram13_leftRows.map Grid.ofRows
private theorem box27943_8_gram13_left_eq : splitChild? row27943Orientation.signs box27943_8_gram13_run0 0 0 1 11 (35910144243233) false = box27943_8_gram13_left := by decide +kernel

private def box27943_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_8_gram13_run0 0 0 1 11 (35910144243233) true).map Grid.toRows)
private def box27943_8_gram13_right : Option (Grid 12) := box27943_8_gram13_rightRows.map Grid.ofRows
private theorem box27943_8_gram13_right_eq : splitChild? row27943Orientation.signs box27943_8_gram13_run0 0 0 1 11 (35910144243233) true = box27943_8_gram13_right := by decide +kernel

private def box27943_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_8_gram13_left.bind (run row27943Orientation.signs 31 0x21b5b26552a3a5935263a253a362532121306320321032b952a992a55263a253923121306320321091b3928363b152b132b160b1b26121b091b861b5b031))).map Grid.toRows)
private def box27943_8_gram14_run0 : Option (Grid 12) := box27943_8_gram14_run0Rows.map Grid.ofRows
private theorem box27943_8_gram14_run0_eq : (box27943_8_gram13_left.bind (run row27943Orientation.signs 31 0x21b5b26552a3a5935263a253a362532121306320321032b952a992a55263a253923121306320321091b3928363b152b132b160b1b26121b091b861b5b031)) = box27943_8_gram14_run0 := by decide +kernel

private theorem box27943_8_gram14_run : box27943_8_gram13_left.bind (run row27943Orientation.signs 31 0x21b5b26552a3a5935263a253a362532121306320321032b952a992a55263a253923121306320321091b3928363b152b132b160b1b26121b091b861b5b031) = box27943_8_gram14_run0 :=
  box27943_8_gram14_run0_eq

def box27943_8_gram14 : Tree 12 := .close 31 0x21b5b26552a3a5935263a253a362532121306320321032b952a992a55263a253923121306320321091b3928363b152b132b160b1b26121b091b861b5b031
private theorem box27943_8_gram14_checked : box27943_8_gram14.checkToFrom row27943Orientation.signs (fun _ => false) box27943_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box27943_8_gram14_run (by decide +kernel)

private def box27943_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_8_gram13_right.bind (run row27943Orientation.signs 32 0x3210218732a671a4a763816376b2a16286b1a2b182b1b261a740213032a6a395a095a2b3ba63a563a163536150616351603163b973b861b5968581b385b1b781))).map Grid.toRows)
private def box27943_8_gram15_run0 : Option (Grid 12) := box27943_8_gram15_run0Rows.map Grid.ofRows
private theorem box27943_8_gram15_run0_eq : (box27943_8_gram13_right.bind (run row27943Orientation.signs 32 0x3210218732a671a4a763816376b2a16286b1a2b182b1b261a740213032a6a395a095a2b3ba63a563a163536150616351603163b973b861b5968581b385b1b781)) = box27943_8_gram15_run0 := by decide +kernel

private theorem box27943_8_gram15_run : box27943_8_gram13_right.bind (run row27943Orientation.signs 32 0x3210218732a671a4a763816376b2a16286b1a2b182b1b261a740213032a6a395a095a2b3ba63a563a163536150616351603163b973b861b5968581b385b1b781) = box27943_8_gram15_run0 :=
  box27943_8_gram15_run0_eq

def box27943_8_gram15 : Tree 12 := .close 32 0x3210218732a671a4a763816376b2a16286b1a2b182b1b261a740213032a6a395a095a2b3ba63a563a163536150616351603163b973b861b5968581b385b1b781
private theorem box27943_8_gram15_checked : box27943_8_gram15.checkToFrom row27943Orientation.signs (fun _ => false) box27943_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box27943_8_gram15_run (by decide +kernel)

def box27943_8_gram13 : Tree 12 := .split 6 0xb083603163b98093968598b3 1 11 (35910144243233) box27943_8_gram14 box27943_8_gram15
private theorem box27943_8_gram13_checked : box27943_8_gram13.checkToFrom row27943Orientation.signs (fun _ => false) box27943_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box27943_8_gram13_run box27943_8_gram13_left_eq box27943_8_gram13_right_eq box27943_8_gram14_checked box27943_8_gram15_checked

def box27943_8_gram9 : Tree 12 := .split 2 0x61b585b1 3 11 (-137782141837352) box27943_8_gram10 box27943_8_gram13
private theorem box27943_8_gram9_checked : box27943_8_gram9.checkToFrom row27943Orientation.signs (fun _ => false) box27943_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box27943_8_gram9_run box27943_8_gram9_left_eq box27943_8_gram9_right_eq box27943_8_gram10_checked box27943_8_gram13_checked

private def box27943_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_8_gram8_right.bind (run row27943Orientation.signs 32 0x218771a4a763a162826176212130321032a6a2b17681213063b932a6a3957184ba638163a253a153ba818461b36153615261635163b973b861b59685a853985385b1b781))).map Grid.toRows)
private def box27943_8_gram16_run0 : Option (Grid 12) := box27943_8_gram16_run0Rows.map Grid.ofRows
private theorem box27943_8_gram16_run0_eq : (box27943_8_gram8_right.bind (run row27943Orientation.signs 32 0x218771a4a763a162826176212130321032a6a2b17681213063b932a6a3957184ba638163a253a153ba818461b36153615261635163b973b861b59685a853985385b1b781)) = box27943_8_gram16_run0 := by decide +kernel

private def box27943_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_8_gram16_run0.bind (run row27943Orientation.signs 2 0x218771a4))).map Grid.toRows)
private def box27943_8_gram16_run32 : Option (Grid 12) := box27943_8_gram16_run32Rows.map Grid.ofRows
private theorem box27943_8_gram16_run32_eq : (box27943_8_gram16_run0.bind (run row27943Orientation.signs 2 0x218771a4)) = box27943_8_gram16_run32 := by decide +kernel

private theorem box27943_8_gram16_run : box27943_8_gram8_right.bind (run row27943Orientation.signs 34 0x218771a4a763a162826176212130321032a6a2b17681213063b932a6a3957184ba638163a253a153ba818461b36153615261635163b973b861b59685a853985385b1b781) = box27943_8_gram16_run32 :=
  run_from_eq row27943Orientation.signs 32 2 0x218771a4a763a162826176212130321032a6a2b17681213063b932a6a3957184ba638163a253a153ba818461b36153615261635163b973b861b59685a853985385b1b781 box27943_8_gram16_run0_eq (box27943_8_gram16_run32_eq)

def box27943_8_gram16 : Tree 12 := .close 34 0x218771a4a763a162826176212130321032a6a2b17681213063b932a6a3957184ba638163a253a153ba818461b36153615261635163b973b861b59685a853985385b1b781
private theorem box27943_8_gram16_checked : box27943_8_gram16.checkToFrom row27943Orientation.signs (fun _ => false) box27943_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box27943_8_gram16_run (by decide +kernel)

def box27943_8_gram8 : Tree 12 := .split 2 0xa89398b3 1 11 (49589254088375) box27943_8_gram9 box27943_8_gram16
private theorem box27943_8_gram8_checked : box27943_8_gram8.checkToFrom row27943Orientation.signs (fun _ => false) box27943_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27943_8_gram8_run box27943_8_gram8_left_eq box27943_8_gram8_right_eq box27943_8_gram9_checked box27943_8_gram16_checked

def box27943_8_gram2 : Tree 12 := .split 0 0x0 3 11 (-160892363325204) box27943_8_gram3 box27943_8_gram8
private theorem box27943_8_gram2_checked : box27943_8_gram2.checkToFrom row27943Orientation.signs (fun _ => false) box27943_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27943_8_gram2_run box27943_8_gram2_left_eq box27943_8_gram2_right_eq box27943_8_gram3_checked box27943_8_gram8_checked

private def box27943_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_8_gram1_right.bind (run row27943Orientation.signs 16 0xb9839863985363b18561b361536163b961b5b165968363b1b38181b561b598b1))).map Grid.toRows)
private def box27943_8_gram17_run0 : Option (Grid 12) := box27943_8_gram17_run0Rows.map Grid.ofRows
private theorem box27943_8_gram17_run0_eq : (box27943_8_gram1_right.bind (run row27943Orientation.signs 16 0xb9839863985363b18561b361536163b961b5b165968363b1b38181b561b598b1)) = box27943_8_gram17_run0 := by decide +kernel

private theorem box27943_8_gram17_run : box27943_8_gram1_right.bind (run row27943Orientation.signs 16 0xb9839863985363b18561b361536163b961b5b165968363b1b38181b561b598b1) = box27943_8_gram17_run0 :=
  box27943_8_gram17_run0_eq

def box27943_8_gram17 : Tree 12 := .close 16 0xb9839863985363b18561b361536163b961b5b165968363b1b38181b561b598b1
private theorem box27943_8_gram17_checked : box27943_8_gram17.checkToFrom row27943Orientation.signs (fun _ => false) box27943_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box27943_8_gram17_run (by decide +kernel)

def box27943_8_gram1 : Tree 12 := .split 1 0xb1a3 1 11 (76947473778658) box27943_8_gram2 box27943_8_gram17
private theorem box27943_8_gram1_checked : box27943_8_gram1.checkToFrom row27943Orientation.signs (fun _ => false) box27943_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27943_8_gram1_run box27943_8_gram1_left_eq box27943_8_gram1_right_eq box27943_8_gram2_checked box27943_8_gram17_checked

private def box27943_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_8_gram0_right.bind (run row27943Orientation.signs 3 0x859398b3b093))).map Grid.toRows)
private def box27943_8_gram18_run0 : Option (Grid 12) := box27943_8_gram18_run0Rows.map Grid.ofRows
private theorem box27943_8_gram18_run0_eq : (box27943_8_gram0_right.bind (run row27943Orientation.signs 3 0x859398b3b093)) = box27943_8_gram18_run0 := by decide +kernel

private theorem box27943_8_gram18_run : box27943_8_gram0_right.bind (run row27943Orientation.signs 3 0x859398b3b093) = box27943_8_gram18_run0 :=
  box27943_8_gram18_run0_eq

private def box27943_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_8_gram18_run0 0 0 1 11 (81095965986927) false).map Grid.toRows)
private def box27943_8_gram18_left : Option (Grid 12) := box27943_8_gram18_leftRows.map Grid.ofRows
private theorem box27943_8_gram18_left_eq : splitChild? row27943Orientation.signs box27943_8_gram18_run0 0 0 1 11 (81095965986927) false = box27943_8_gram18_left := by decide +kernel

private def box27943_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_8_gram18_run0 0 0 1 11 (81095965986927) true).map Grid.toRows)
private def box27943_8_gram18_right : Option (Grid 12) := box27943_8_gram18_rightRows.map Grid.ofRows
private theorem box27943_8_gram18_right_eq : splitChild? row27943Orientation.signs box27943_8_gram18_run0 0 0 1 11 (81095965986927) true = box27943_8_gram18_right := by decide +kernel

private theorem box27943_8_gram19_run : box27943_8_gram18_left.bind (run row27943Orientation.signs 0 0x0) = box27943_8_gram18_left :=
  run_from_zero row27943Orientation.signs 0 box27943_8_gram18_left

private def box27943_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_8_gram18_left 0 0 3 11 (-68451477373796) false).map Grid.toRows)
private def box27943_8_gram19_left : Option (Grid 12) := box27943_8_gram19_leftRows.map Grid.ofRows
private theorem box27943_8_gram19_left_eq : splitChild? row27943Orientation.signs box27943_8_gram18_left 0 0 3 11 (-68451477373796) false = box27943_8_gram19_left := by decide +kernel

private def box27943_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_8_gram18_left 0 0 3 11 (-68451477373796) true).map Grid.toRows)
private def box27943_8_gram19_right : Option (Grid 12) := box27943_8_gram19_rightRows.map Grid.ofRows
private theorem box27943_8_gram19_right_eq : splitChild? row27943Orientation.signs box27943_8_gram18_left 0 0 3 11 (-68451477373796) true = box27943_8_gram19_right := by decide +kernel

private def box27943_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_8_gram19_left.bind (run row27943Orientation.signs 2 0x63b998b3))).map Grid.toRows)
private def box27943_8_gram20_run0 : Option (Grid 12) := box27943_8_gram20_run0Rows.map Grid.ofRows
private theorem box27943_8_gram20_run0_eq : (box27943_8_gram19_left.bind (run row27943Orientation.signs 2 0x63b998b3)) = box27943_8_gram20_run0 := by decide +kernel

private theorem box27943_8_gram20_run : box27943_8_gram19_left.bind (run row27943Orientation.signs 2 0x63b998b3) = box27943_8_gram20_run0 :=
  box27943_8_gram20_run0_eq

private def box27943_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_8_gram20_run0 0 0 1 11 (51663500192509) false).map Grid.toRows)
private def box27943_8_gram20_left : Option (Grid 12) := box27943_8_gram20_leftRows.map Grid.ofRows
private theorem box27943_8_gram20_left_eq : splitChild? row27943Orientation.signs box27943_8_gram20_run0 0 0 1 11 (51663500192509) false = box27943_8_gram20_left := by decide +kernel

private def box27943_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_8_gram20_run0 0 0 1 11 (51663500192509) true).map Grid.toRows)
private def box27943_8_gram20_right : Option (Grid 12) := box27943_8_gram20_rightRows.map Grid.ofRows
private theorem box27943_8_gram20_right_eq : splitChild? row27943Orientation.signs box27943_8_gram20_run0 0 0 1 11 (51663500192509) true = box27943_8_gram20_right := by decide +kernel

private def box27943_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_8_gram20_left.bind (run row27943Orientation.signs 3 0x61b585b1b051))).map Grid.toRows)
private def box27943_8_gram21_run0 : Option (Grid 12) := box27943_8_gram21_run0Rows.map Grid.ofRows
private theorem box27943_8_gram21_run0_eq : (box27943_8_gram20_left.bind (run row27943Orientation.signs 3 0x61b585b1b051)) = box27943_8_gram21_run0 := by decide +kernel

private theorem box27943_8_gram21_run : box27943_8_gram20_left.bind (run row27943Orientation.signs 3 0x61b585b1b051) = box27943_8_gram21_run0 :=
  box27943_8_gram21_run0_eq

private def box27943_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_8_gram21_run0 0 0 3 11 (-91561698861648) false).map Grid.toRows)
private def box27943_8_gram21_left : Option (Grid 12) := box27943_8_gram21_leftRows.map Grid.ofRows
private theorem box27943_8_gram21_left_eq : splitChild? row27943Orientation.signs box27943_8_gram21_run0 0 0 3 11 (-91561698861648) false = box27943_8_gram21_left := by decide +kernel

private def box27943_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_8_gram21_run0 0 0 3 11 (-91561698861648) true).map Grid.toRows)
private def box27943_8_gram21_right : Option (Grid 12) := box27943_8_gram21_rightRows.map Grid.ofRows
private theorem box27943_8_gram21_right_eq : splitChild? row27943Orientation.signs box27943_8_gram21_run0 0 0 3 11 (-91561698861648) true = box27943_8_gram21_right := by decide +kernel

private def box27943_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_8_gram21_left.bind (run row27943Orientation.signs 12 0x65b36320321063b532b160b121b063b9968598b360b2b031))).map Grid.toRows)
private def box27943_8_gram22_run0 : Option (Grid 12) := box27943_8_gram22_run0Rows.map Grid.ofRows
private theorem box27943_8_gram22_run0_eq : (box27943_8_gram21_left.bind (run row27943Orientation.signs 12 0x65b36320321063b532b160b121b063b9968598b360b2b031)) = box27943_8_gram22_run0 := by decide +kernel

private theorem box27943_8_gram22_run : box27943_8_gram21_left.bind (run row27943Orientation.signs 12 0x65b36320321063b532b160b121b063b9968598b360b2b031) = box27943_8_gram22_run0 :=
  box27943_8_gram22_run0_eq

def box27943_8_gram22 : Tree 12 := .close 12 0x65b36320321063b532b160b121b063b9968598b360b2b031
private theorem box27943_8_gram22_checked : box27943_8_gram22.checkToFrom row27943Orientation.signs (fun _ => false) box27943_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box27943_8_gram22_run (by decide +kernel)

private def box27943_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_8_gram21_right.bind (run row27943Orientation.signs 5 0x632063b560b232b1b031))).map Grid.toRows)
private def box27943_8_gram23_run0 : Option (Grid 12) := box27943_8_gram23_run0Rows.map Grid.ofRows
private theorem box27943_8_gram23_run0_eq : (box27943_8_gram21_right.bind (run row27943Orientation.signs 5 0x632063b560b232b1b031)) = box27943_8_gram23_run0 := by decide +kernel

private theorem box27943_8_gram23_run : box27943_8_gram21_right.bind (run row27943Orientation.signs 5 0x632063b560b232b1b031) = box27943_8_gram23_run0 :=
  box27943_8_gram23_run0_eq

def box27943_8_gram23 : Tree 12 := .close 5 0x632063b560b232b1b031
private theorem box27943_8_gram23_checked : box27943_8_gram23.checkToFrom row27943Orientation.signs (fun _ => false) box27943_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box27943_8_gram23_run (by decide +kernel)

def box27943_8_gram21 : Tree 12 := .split 3 0x61b585b1b051 3 11 (-91561698861648) box27943_8_gram22 box27943_8_gram23
private theorem box27943_8_gram21_checked : box27943_8_gram21.checkToFrom row27943Orientation.signs (fun _ => false) box27943_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box27943_8_gram21_run box27943_8_gram21_left_eq box27943_8_gram21_right_eq box27943_8_gram22_checked box27943_8_gram23_checked

private def box27943_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_8_gram20_right.bind (run row27943Orientation.signs 4 0x81b58593985385b1))).map Grid.toRows)
private def box27943_8_gram24_run0 : Option (Grid 12) := box27943_8_gram24_run0Rows.map Grid.ofRows
private theorem box27943_8_gram24_run0_eq : (box27943_8_gram20_right.bind (run row27943Orientation.signs 4 0x81b58593985385b1)) = box27943_8_gram24_run0 := by decide +kernel

private theorem box27943_8_gram24_run : box27943_8_gram20_right.bind (run row27943Orientation.signs 4 0x81b58593985385b1) = box27943_8_gram24_run0 :=
  box27943_8_gram24_run0_eq

def box27943_8_gram24 : Tree 12 := .close 4 0x81b58593985385b1
private theorem box27943_8_gram24_checked : box27943_8_gram24.checkToFrom row27943Orientation.signs (fun _ => false) box27943_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box27943_8_gram24_run (by decide +kernel)

def box27943_8_gram20 : Tree 12 := .split 2 0x63b998b3 1 11 (51663500192509) box27943_8_gram21 box27943_8_gram24
private theorem box27943_8_gram20_checked : box27943_8_gram20.checkToFrom row27943Orientation.signs (fun _ => false) box27943_8_gram19_left = true :=
  Tree.checkToFrom_split_eq box27943_8_gram20_run box27943_8_gram20_left_eq box27943_8_gram20_right_eq box27943_8_gram21_checked box27943_8_gram24_checked

private def box27943_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_8_gram19_right.bind (run row27943Orientation.signs 7 0x32b132512130321052b321b332b1))).map Grid.toRows)
private def box27943_8_gram25_run0 : Option (Grid 12) := box27943_8_gram25_run0Rows.map Grid.ofRows
private theorem box27943_8_gram25_run0_eq : (box27943_8_gram19_right.bind (run row27943Orientation.signs 7 0x32b132512130321052b321b332b1)) = box27943_8_gram25_run0 := by decide +kernel

private theorem box27943_8_gram25_run : box27943_8_gram19_right.bind (run row27943Orientation.signs 7 0x32b132512130321052b321b332b1) = box27943_8_gram25_run0 :=
  box27943_8_gram25_run0_eq

def box27943_8_gram25 : Tree 12 := .close 7 0x32b132512130321052b321b332b1
private theorem box27943_8_gram25_checked : box27943_8_gram25.checkToFrom row27943Orientation.signs (fun _ => false) box27943_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box27943_8_gram25_run (by decide +kernel)

def box27943_8_gram19 : Tree 12 := .split 0 0x0 3 11 (-68451477373796) box27943_8_gram20 box27943_8_gram25
private theorem box27943_8_gram19_checked : box27943_8_gram19.checkToFrom row27943Orientation.signs (fun _ => false) box27943_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box27943_8_gram19_run box27943_8_gram19_left_eq box27943_8_gram19_right_eq box27943_8_gram20_checked box27943_8_gram25_checked

private def box27943_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_8_gram18_right.bind (run row27943Orientation.signs 1 0x81b5))).map Grid.toRows)
private def box27943_8_gram26_run0 : Option (Grid 12) := box27943_8_gram26_run0Rows.map Grid.ofRows
private theorem box27943_8_gram26_run0_eq : (box27943_8_gram18_right.bind (run row27943Orientation.signs 1 0x81b5)) = box27943_8_gram26_run0 := by decide +kernel

private theorem box27943_8_gram26_run : box27943_8_gram18_right.bind (run row27943Orientation.signs 1 0x81b5) = box27943_8_gram26_run0 :=
  box27943_8_gram26_run0_eq

def box27943_8_gram26 : Tree 12 := .close 1 0x81b5
private theorem box27943_8_gram26_checked : box27943_8_gram26.checkToFrom row27943Orientation.signs (fun _ => false) box27943_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box27943_8_gram26_run (by decide +kernel)

def box27943_8_gram18 : Tree 12 := .split 3 0x859398b3b093 1 11 (81095965986927) box27943_8_gram19 box27943_8_gram26
private theorem box27943_8_gram18_checked : box27943_8_gram18.checkToFrom row27943Orientation.signs (fun _ => false) box27943_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27943_8_gram18_run box27943_8_gram18_left_eq box27943_8_gram18_right_eq box27943_8_gram19_checked box27943_8_gram26_checked

def box27943_8_gram0 : Tree 12 := .split 13 0x21303210213032102130321091a3a093213063a996a5ba95a395 3 11 (-114671920349500) box27943_8_gram1 box27943_8_gram18
private theorem box27943_8_gram0_checked : box27943_8_gram0.checkToFrom row27943Orientation.signs (fun _ => false) box27943_8_start = true :=
  Tree.checkToFrom_split_eq box27943_8_gram0_run box27943_8_gram0_left_eq box27943_8_gram0_right_eq box27943_8_gram1_checked box27943_8_gram18_checked

def box27943_8 : CoherenceTree 12 := .box box27943_8_gram0

theorem box27943_8_checked : box27943_8.withAngles row27943Pattern row27943Orientation.signs row27943Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27943Pattern) (s := row27943Orientation.signs) (cuts := row27943Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27943_8_gram0)
    box27943_8_start_eq box27943_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

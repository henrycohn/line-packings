module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27662 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27662_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27662Pattern row27662Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27662_3_start : Option (Grid 12) := box27662_3_startRows.map Grid.ofRows
private theorem box27662_3_start_eq : (some (angleStart row27662Pattern row27662Cuts (204896190859312, 205265626766245))) = box27662_3_start := by decide +kernel

private def box27662_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_3_start.bind (run row27662Orientation.signs 11 0x3210b27676b22150b27697b4a152a052502143909240))).map Grid.toRows)
private def box27662_3_gram0_run0 : Option (Grid 12) := box27662_3_gram0_run0Rows.map Grid.ofRows
private theorem box27662_3_gram0_run0_eq : (box27662_3_start.bind (run row27662Orientation.signs 11 0x3210b27676b22150b27697b4a152a052502143909240)) = box27662_3_gram0_run0 := by decide +kernel

private theorem box27662_3_gram0_run : box27662_3_start.bind (run row27662Orientation.signs 11 0x3210b27676b22150b27697b4a152a052502143909240) = box27662_3_gram0_run0 :=
  box27662_3_gram0_run0_eq

private def box27662_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_3_gram0_run0 0 0 1 7 (-111046945961444) false).map Grid.toRows)
private def box27662_3_gram0_left : Option (Grid 12) := box27662_3_gram0_leftRows.map Grid.ofRows
private theorem box27662_3_gram0_left_eq : splitChild? row27662Orientation.signs box27662_3_gram0_run0 0 0 1 7 (-111046945961444) false = box27662_3_gram0_left := by decide +kernel

private def box27662_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_3_gram0_run0 0 0 1 7 (-111046945961444) true).map Grid.toRows)
private def box27662_3_gram0_right : Option (Grid 12) := box27662_3_gram0_rightRows.map Grid.ofRows
private theorem box27662_3_gram0_right_eq : splitChild? row27662Orientation.signs box27662_3_gram0_run0 0 0 1 7 (-111046945961444) true = box27662_3_gram0_right := by decide +kernel

private def box27662_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_3_gram0_left.bind (run row27662Orientation.signs 32 0x21baa1b8b1a8b2a6a175b193a2839173ba82b352a781a231a3217321532121303210b5a8b2a671a5a28385a2ba82a15232a1a281a2312130321032a12130321032a121b7a287b187a1759174a7818271))).map Grid.toRows)
private def box27662_3_gram1_run0 : Option (Grid 12) := box27662_3_gram1_run0Rows.map Grid.ofRows
private theorem box27662_3_gram1_run0_eq : (box27662_3_gram0_left.bind (run row27662Orientation.signs 32 0x21baa1b8b1a8b2a6a175b193a2839173ba82b352a781a231a3217321532121303210b5a8b2a671a5a28385a2ba82a15232a1a281a2312130321032a12130321032a121b7a287b187a1759174a7818271)) = box27662_3_gram1_run0 := by decide +kernel

private def box27662_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_3_gram1_run0.bind (run row27662Orientation.signs 8 0x21baa1b8b1a8b2a6a175b193a2839173))).map Grid.toRows)
private def box27662_3_gram1_run32 : Option (Grid 12) := box27662_3_gram1_run32Rows.map Grid.ofRows
private theorem box27662_3_gram1_run32_eq : (box27662_3_gram1_run0.bind (run row27662Orientation.signs 8 0x21baa1b8b1a8b2a6a175b193a2839173)) = box27662_3_gram1_run32 := by decide +kernel

private theorem box27662_3_gram1_run : box27662_3_gram0_left.bind (run row27662Orientation.signs 40 0x21baa1b8b1a8b2a6a175b193a2839173ba82b352a781a231a3217321532121303210b5a8b2a671a5a28385a2ba82a15232a1a281a2312130321032a12130321032a121b7a287b187a1759174a7818271) = box27662_3_gram1_run32 :=
  run_from_eq row27662Orientation.signs 32 8 0x21baa1b8b1a8b2a6a175b193a2839173ba82b352a781a231a3217321532121303210b5a8b2a671a5a28385a2ba82a15232a1a281a2312130321032a12130321032a121b7a287b187a1759174a7818271 box27662_3_gram1_run0_eq (box27662_3_gram1_run32_eq)

def box27662_3_gram1 : Tree 12 := .close 40 0x21baa1b8b1a8b2a6a175b193a2839173ba82b352a781a231a3217321532121303210b5a8b2a671a5a28385a2ba82a15232a1a281a2312130321032a12130321032a121b7a287b187a1759174a7818271
private theorem box27662_3_gram1_checked : box27662_3_gram1.checkToFrom row27662Orientation.signs (fun _ => false) box27662_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box27662_3_gram1_run (by decide +kernel)

private def box27662_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_3_gram0_right.bind (run row27662Orientation.signs 1 0x9574))).map Grid.toRows)
private def box27662_3_gram2_run0 : Option (Grid 12) := box27662_3_gram2_run0Rows.map Grid.ofRows
private theorem box27662_3_gram2_run0_eq : (box27662_3_gram0_right.bind (run row27662Orientation.signs 1 0x9574)) = box27662_3_gram2_run0 := by decide +kernel

private theorem box27662_3_gram2_run : box27662_3_gram0_right.bind (run row27662Orientation.signs 1 0x9574) = box27662_3_gram2_run0 :=
  box27662_3_gram2_run0_eq

private def box27662_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_3_gram2_run0 0 0 3 7 (112023800580294) false).map Grid.toRows)
private def box27662_3_gram2_left : Option (Grid 12) := box27662_3_gram2_leftRows.map Grid.ofRows
private theorem box27662_3_gram2_left_eq : splitChild? row27662Orientation.signs box27662_3_gram2_run0 0 0 3 7 (112023800580294) false = box27662_3_gram2_left := by decide +kernel

private def box27662_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_3_gram2_run0 0 0 3 7 (112023800580294) true).map Grid.toRows)
private def box27662_3_gram2_right : Option (Grid 12) := box27662_3_gram2_rightRows.map Grid.ofRows
private theorem box27662_3_gram2_right_eq : splitChild? row27662Orientation.signs box27662_3_gram2_run0 0 0 3 7 (112023800580294) true = box27662_3_gram2_right := by decide +kernel

private def box27662_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_3_gram2_left.bind (run row27662Orientation.signs 5 0xba73b3a7a78373a8a753))).map Grid.toRows)
private def box27662_3_gram3_run0 : Option (Grid 12) := box27662_3_gram3_run0Rows.map Grid.ofRows
private theorem box27662_3_gram3_run0_eq : (box27662_3_gram2_left.bind (run row27662Orientation.signs 5 0xba73b3a7a78373a8a753)) = box27662_3_gram3_run0 := by decide +kernel

private theorem box27662_3_gram3_run : box27662_3_gram2_left.bind (run row27662Orientation.signs 5 0xba73b3a7a78373a8a753) = box27662_3_gram3_run0 :=
  box27662_3_gram3_run0_eq

private def box27662_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_3_gram3_run0 0 0 1 7 (-63937605559043) false).map Grid.toRows)
private def box27662_3_gram3_left : Option (Grid 12) := box27662_3_gram3_leftRows.map Grid.ofRows
private theorem box27662_3_gram3_left_eq : splitChild? row27662Orientation.signs box27662_3_gram3_run0 0 0 1 7 (-63937605559043) false = box27662_3_gram3_left := by decide +kernel

private def box27662_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_3_gram3_run0 0 0 1 7 (-63937605559043) true).map Grid.toRows)
private def box27662_3_gram3_right : Option (Grid 12) := box27662_3_gram3_rightRows.map Grid.ofRows
private theorem box27662_3_gram3_right_eq : splitChild? row27662Orientation.signs box27662_3_gram3_run0 0 0 1 7 (-63937605559043) true = box27662_3_gram3_right := by decide +kernel

private theorem box27662_3_gram4_run : box27662_3_gram3_left.bind (run row27662Orientation.signs 0 0x0) = box27662_3_gram3_left :=
  run_from_zero row27662Orientation.signs 0 box27662_3_gram3_left

private def box27662_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_3_gram3_left 0 0 3 7 (73483438680812) false).map Grid.toRows)
private def box27662_3_gram4_left : Option (Grid 12) := box27662_3_gram4_leftRows.map Grid.ofRows
private theorem box27662_3_gram4_left_eq : splitChild? row27662Orientation.signs box27662_3_gram3_left 0 0 3 7 (73483438680812) false = box27662_3_gram4_left := by decide +kernel

private def box27662_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_3_gram3_left 0 0 3 7 (73483438680812) true).map Grid.toRows)
private def box27662_3_gram4_right : Option (Grid 12) := box27662_3_gram4_rightRows.map Grid.ofRows
private theorem box27662_3_gram4_right_eq : splitChild? row27662Orientation.signs box27662_3_gram3_left 0 0 3 7 (73483438680812) true = box27662_3_gram4_right := by decide +kernel

private def box27662_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_3_gram4_left.bind (run row27662Orientation.signs 10 0xa051a0315031502153a7a175a783a073a7537031))).map Grid.toRows)
private def box27662_3_gram5_run0 : Option (Grid 12) := box27662_3_gram5_run0Rows.map Grid.ofRows
private theorem box27662_3_gram5_run0_eq : (box27662_3_gram4_left.bind (run row27662Orientation.signs 10 0xa051a0315031502153a7a175a783a073a7537031)) = box27662_3_gram5_run0 := by decide +kernel

private theorem box27662_3_gram5_run : box27662_3_gram4_left.bind (run row27662Orientation.signs 10 0xa051a0315031502153a7a175a783a073a7537031) = box27662_3_gram5_run0 :=
  box27662_3_gram5_run0_eq

def box27662_3_gram5 : Tree 12 := .close 10 0xa051a0315031502153a7a175a783a073a7537031
private theorem box27662_3_gram5_checked : box27662_3_gram5.checkToFrom row27662Orientation.signs (fun _ => false) box27662_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box27662_3_gram5_run (by decide +kernel)

private def box27662_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_3_gram4_right.bind (run row27662Orientation.signs 1 0xba73))).map Grid.toRows)
private def box27662_3_gram6_run0 : Option (Grid 12) := box27662_3_gram6_run0Rows.map Grid.ofRows
private theorem box27662_3_gram6_run0_eq : (box27662_3_gram4_right.bind (run row27662Orientation.signs 1 0xba73)) = box27662_3_gram6_run0 := by decide +kernel

private theorem box27662_3_gram6_run : box27662_3_gram4_right.bind (run row27662Orientation.signs 1 0xba73) = box27662_3_gram6_run0 :=
  box27662_3_gram6_run0_eq

private def box27662_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_3_gram6_run0 0 0 1 7 (-87492275760244) false).map Grid.toRows)
private def box27662_3_gram6_left : Option (Grid 12) := box27662_3_gram6_leftRows.map Grid.ofRows
private theorem box27662_3_gram6_left_eq : splitChild? row27662Orientation.signs box27662_3_gram6_run0 0 0 1 7 (-87492275760244) false = box27662_3_gram6_left := by decide +kernel

private def box27662_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_3_gram6_run0 0 0 1 7 (-87492275760244) true).map Grid.toRows)
private def box27662_3_gram6_right : Option (Grid 12) := box27662_3_gram6_rightRows.map Grid.ofRows
private theorem box27662_3_gram6_right_eq : splitChild? row27662Orientation.signs box27662_3_gram6_run0 0 0 1 7 (-87492275760244) true = box27662_3_gram6_right := by decide +kernel

private def box27662_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_3_gram6_left.bind (run row27662Orientation.signs 32 0xb395b39495a3b493a9539541a931b521b32153214350954054302130321043b991b8b4a8b1a8b3a7b2a6a475a175b193a253b352ba81a781a481ba71a971a75121303210a1b8b1a7a175a984b193a7539753b352a781ba7153215021954021303210a1b8b1935043b352502121303210a9b8b5a8b1a7a475a175a78185718541984021303210a1b8b1a7b187a175b1939173217380735471437132717031))).map Grid.toRows)
private def box27662_3_gram7_run0 : Option (Grid 12) := box27662_3_gram7_run0Rows.map Grid.ofRows
private theorem box27662_3_gram7_run0_eq : (box27662_3_gram6_left.bind (run row27662Orientation.signs 32 0xb395b39495a3b493a9539541a931b521b32153214350954054302130321043b991b8b4a8b1a8b3a7b2a6a475a175b193a253b352ba81a781a481ba71a971a75121303210a1b8b1a7a175a984b193a7539753b352a781ba7153215021954021303210a1b8b1935043b352502121303210a9b8b5a8b1a7a475a175a78185718541984021303210a1b8b1a7b187a175b1939173217380735471437132717031)) = box27662_3_gram7_run0 := by decide +kernel

private def box27662_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_3_gram7_run0.bind (run row27662Orientation.signs 32 0xb395b39495a3b493a9539541a931b521b32153214350954054302130321043b991b8b4a8b1a8b3a7b2a6a475a175b193a253b352ba81a781a481ba71a971a75121303210a1b8b1a7a175a984b193a7539753b352a781ba71532150219540))).map Grid.toRows)
private def box27662_3_gram7_run32 : Option (Grid 12) := box27662_3_gram7_run32Rows.map Grid.ofRows
private theorem box27662_3_gram7_run32_eq : (box27662_3_gram7_run0.bind (run row27662Orientation.signs 32 0xb395b39495a3b493a9539541a931b521b32153214350954054302130321043b991b8b4a8b1a8b3a7b2a6a475a175b193a253b352ba81a781a481ba71a971a75121303210a1b8b1a7a175a984b193a7539753b352a781ba71532150219540)) = box27662_3_gram7_run32 := by decide +kernel

private def box27662_3_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_3_gram7_run32.bind (run row27662Orientation.signs 15 0xb395b39495a3b493a9539541a931b521b321532143509540543021303210))).map Grid.toRows)
private def box27662_3_gram7_run64 : Option (Grid 12) := box27662_3_gram7_run64Rows.map Grid.ofRows
private theorem box27662_3_gram7_run64_eq : (box27662_3_gram7_run32.bind (run row27662Orientation.signs 15 0xb395b39495a3b493a9539541a931b521b321532143509540543021303210)) = box27662_3_gram7_run64 := by decide +kernel

private theorem box27662_3_gram7_run : box27662_3_gram6_left.bind (run row27662Orientation.signs 79 0xb395b39495a3b493a9539541a931b521b32153214350954054302130321043b991b8b4a8b1a8b3a7b2a6a475a175b193a253b352ba81a781a481ba71a971a75121303210a1b8b1a7a175a984b193a7539753b352a781ba7153215021954021303210a1b8b1935043b352502121303210a9b8b5a8b1a7a475a175a78185718541984021303210a1b8b1a7b187a175b1939173217380735471437132717031) = box27662_3_gram7_run64 :=
  run_from_eq row27662Orientation.signs 32 47 0xb395b39495a3b493a9539541a931b521b32153214350954054302130321043b991b8b4a8b1a8b3a7b2a6a475a175b193a253b352ba81a781a481ba71a971a75121303210a1b8b1a7a175a984b193a7539753b352a781ba7153215021954021303210a1b8b1935043b352502121303210a9b8b5a8b1a7a475a175a78185718541984021303210a1b8b1a7b187a175b1939173217380735471437132717031 box27662_3_gram7_run0_eq (run_from_eq row27662Orientation.signs 32 15 0xb395b39495a3b493a9539541a931b521b32153214350954054302130321043b991b8b4a8b1a8b3a7b2a6a475a175b193a253b352ba81a781a481ba71a971a75121303210a1b8b1a7a175a984b193a7539753b352a781ba71532150219540 box27662_3_gram7_run32_eq (box27662_3_gram7_run64_eq))

def box27662_3_gram7 : Tree 12 := .close 79 0xb395b39495a3b493a9539541a931b521b32153214350954054302130321043b991b8b4a8b1a8b3a7b2a6a475a175b193a253b352ba81a781a481ba71a971a75121303210a1b8b1a7a175a984b193a7539753b352a781ba7153215021954021303210a1b8b1935043b352502121303210a9b8b5a8b1a7a475a175a78185718541984021303210a1b8b1a7b187a175b1939173217380735471437132717031
private theorem box27662_3_gram7_checked : box27662_3_gram7.checkToFrom row27662Orientation.signs (fun _ => false) box27662_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box27662_3_gram7_run (by decide +kernel)

private def box27662_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_3_gram6_right.bind (run row27662Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box27662_3_gram8_run0 : Option (Grid 12) := box27662_3_gram8_run0Rows.map Grid.ofRows
private theorem box27662_3_gram8_run0_eq : (box27662_3_gram6_right.bind (run row27662Orientation.signs 2 0x85415471)) = box27662_3_gram8_run0 := by decide +kernel

private theorem box27662_3_gram8_run : box27662_3_gram6_right.bind (run row27662Orientation.signs 2 0x85415471) = box27662_3_gram8_run0 :=
  box27662_3_gram8_run0_eq

private def box27662_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_3_gram8_run0 0 0 3 7 (92753619630553) false).map Grid.toRows)
private def box27662_3_gram8_left : Option (Grid 12) := box27662_3_gram8_leftRows.map Grid.ofRows
private theorem box27662_3_gram8_left_eq : splitChild? row27662Orientation.signs box27662_3_gram8_run0 0 0 3 7 (92753619630553) false = box27662_3_gram8_left := by decide +kernel

private def box27662_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_3_gram8_run0 0 0 3 7 (92753619630553) true).map Grid.toRows)
private def box27662_3_gram8_right : Option (Grid 12) := box27662_3_gram8_rightRows.map Grid.ofRows
private theorem box27662_3_gram8_right_eq : splitChild? row27662Orientation.signs box27662_3_gram8_run0 0 0 3 7 (92753619630553) true = box27662_3_gram8_right := by decide +kernel

private def box27662_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_3_gram8_left.bind (run row27662Orientation.signs 11 0x8043437143b9b4a8b3a7a475ba738073a75353717031))).map Grid.toRows)
private def box27662_3_gram9_run0 : Option (Grid 12) := box27662_3_gram9_run0Rows.map Grid.ofRows
private theorem box27662_3_gram9_run0_eq : (box27662_3_gram8_left.bind (run row27662Orientation.signs 11 0x8043437143b9b4a8b3a7a475ba738073a75353717031)) = box27662_3_gram9_run0 := by decide +kernel

private theorem box27662_3_gram9_run : box27662_3_gram8_left.bind (run row27662Orientation.signs 11 0x8043437143b9b4a8b3a7a475ba738073a75353717031) = box27662_3_gram9_run0 :=
  box27662_3_gram9_run0_eq

def box27662_3_gram9 : Tree 12 := .close 11 0x8043437143b9b4a8b3a7a475ba738073a75353717031
private theorem box27662_3_gram9_checked : box27662_3_gram9.checkToFrom row27662Orientation.signs (fun _ => false) box27662_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box27662_3_gram9_run (by decide +kernel)

private def box27662_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_3_gram8_right.bind (run row27662Orientation.signs 10 0x50212130a9b895419840a7839173807332717031))).map Grid.toRows)
private def box27662_3_gram10_run0 : Option (Grid 12) := box27662_3_gram10_run0Rows.map Grid.ofRows
private theorem box27662_3_gram10_run0_eq : (box27662_3_gram8_right.bind (run row27662Orientation.signs 10 0x50212130a9b895419840a7839173807332717031)) = box27662_3_gram10_run0 := by decide +kernel

private theorem box27662_3_gram10_run : box27662_3_gram8_right.bind (run row27662Orientation.signs 10 0x50212130a9b895419840a7839173807332717031) = box27662_3_gram10_run0 :=
  box27662_3_gram10_run0_eq

private def box27662_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_3_gram10_run0 0 0 1 7 (-75714940659644) false).map Grid.toRows)
private def box27662_3_gram10_left : Option (Grid 12) := box27662_3_gram10_leftRows.map Grid.ofRows
private theorem box27662_3_gram10_left_eq : splitChild? row27662Orientation.signs box27662_3_gram10_run0 0 0 1 7 (-75714940659644) false = box27662_3_gram10_left := by decide +kernel

private def box27662_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_3_gram10_run0 0 0 1 7 (-75714940659644) true).map Grid.toRows)
private def box27662_3_gram10_right : Option (Grid 12) := box27662_3_gram10_rightRows.map Grid.ofRows
private theorem box27662_3_gram10_right_eq : splitChild? row27662Orientation.signs box27662_3_gram10_run0 0 0 1 7 (-75714940659644) true = box27662_3_gram10_right := by decide +kernel

private def box27662_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_3_gram10_left.bind (run row27662Orientation.signs 20 0xb39595a3b593a953a97197419540a930b5a8b3a7a175ba739173a073a75350438571547153714371))).map Grid.toRows)
private def box27662_3_gram11_run0 : Option (Grid 12) := box27662_3_gram11_run0Rows.map Grid.ofRows
private theorem box27662_3_gram11_run0_eq : (box27662_3_gram10_left.bind (run row27662Orientation.signs 20 0xb39595a3b593a953a97197419540a930b5a8b3a7a175ba739173a073a75350438571547153714371)) = box27662_3_gram11_run0 := by decide +kernel

private theorem box27662_3_gram11_run : box27662_3_gram10_left.bind (run row27662Orientation.signs 20 0xb39595a3b593a953a97197419540a930b5a8b3a7a175ba739173a073a75350438571547153714371) = box27662_3_gram11_run0 :=
  box27662_3_gram11_run0_eq

def box27662_3_gram11 : Tree 12 := .close 20 0xb39595a3b593a953a97197419540a930b5a8b3a7a175ba739173a073a75350438571547153714371
private theorem box27662_3_gram11_checked : box27662_3_gram11.checkToFrom row27662Orientation.signs (fun _ => false) box27662_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box27662_3_gram11_run (by decide +kernel)

private def box27662_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_3_gram10_right.bind (run row27662Orientation.signs 9 0x43b9b4a8b3a7a475ba73a753547153714371))).map Grid.toRows)
private def box27662_3_gram12_run0 : Option (Grid 12) := box27662_3_gram12_run0Rows.map Grid.ofRows
private theorem box27662_3_gram12_run0_eq : (box27662_3_gram10_right.bind (run row27662Orientation.signs 9 0x43b9b4a8b3a7a475ba73a753547153714371)) = box27662_3_gram12_run0 := by decide +kernel

private theorem box27662_3_gram12_run : box27662_3_gram10_right.bind (run row27662Orientation.signs 9 0x43b9b4a8b3a7a475ba73a753547153714371) = box27662_3_gram12_run0 :=
  box27662_3_gram12_run0_eq

def box27662_3_gram12 : Tree 12 := .close 9 0x43b9b4a8b3a7a475ba73a753547153714371
private theorem box27662_3_gram12_checked : box27662_3_gram12.checkToFrom row27662Orientation.signs (fun _ => false) box27662_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box27662_3_gram12_run (by decide +kernel)

def box27662_3_gram10 : Tree 12 := .split 10 0x50212130a9b895419840a7839173807332717031 1 7 (-75714940659644) box27662_3_gram11 box27662_3_gram12
private theorem box27662_3_gram10_checked : box27662_3_gram10.checkToFrom row27662Orientation.signs (fun _ => false) box27662_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box27662_3_gram10_run box27662_3_gram10_left_eq box27662_3_gram10_right_eq box27662_3_gram11_checked box27662_3_gram12_checked

def box27662_3_gram8 : Tree 12 := .split 2 0x85415471 3 7 (92753619630553) box27662_3_gram9 box27662_3_gram10
private theorem box27662_3_gram8_checked : box27662_3_gram8.checkToFrom row27662Orientation.signs (fun _ => false) box27662_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box27662_3_gram8_run box27662_3_gram8_left_eq box27662_3_gram8_right_eq box27662_3_gram9_checked box27662_3_gram10_checked

def box27662_3_gram6 : Tree 12 := .split 1 0xba73 1 7 (-87492275760244) box27662_3_gram7 box27662_3_gram8
private theorem box27662_3_gram6_checked : box27662_3_gram6.checkToFrom row27662Orientation.signs (fun _ => false) box27662_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box27662_3_gram6_run box27662_3_gram6_left_eq box27662_3_gram6_right_eq box27662_3_gram7_checked box27662_3_gram8_checked

def box27662_3_gram4 : Tree 12 := .split 0 0x0 3 7 (73483438680812) box27662_3_gram5 box27662_3_gram6
private theorem box27662_3_gram4_checked : box27662_3_gram4.checkToFrom row27662Orientation.signs (fun _ => false) box27662_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box27662_3_gram4_run box27662_3_gram4_left_eq box27662_3_gram4_right_eq box27662_3_gram5_checked box27662_3_gram6_checked

private def box27662_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_3_gram3_right.bind (run row27662Orientation.signs 32 0x73a8a3b773b5b395b375b394b593a7539543ba71b4715471b3715371a7517341954043b9a1b8b5a8b4a8a475b194b1747154a7835043ba718571b4715471b371507173417031b4a8a475a175b194b1747154a7839143b4715471734143b9b4a8a475b194b174715491435471854143b9b4a8a47571545471))).map Grid.toRows)
private def box27662_3_gram13_run0 : Option (Grid 12) := box27662_3_gram13_run0Rows.map Grid.ofRows
private theorem box27662_3_gram13_run0_eq : (box27662_3_gram3_right.bind (run row27662Orientation.signs 32 0x73a8a3b773b5b395b375b394b593a7539543ba71b4715471b3715371a7517341954043b9a1b8b5a8b4a8a475b194b1747154a7835043ba718571b4715471b371507173417031b4a8a475a175b194b1747154a7839143b4715471734143b9b4a8a475b194b174715491435471854143b9b4a8a47571545471)) = box27662_3_gram13_run0 := by decide +kernel

private def box27662_3_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_3_gram13_run0.bind (run row27662Orientation.signs 28 0x73a8a3b773b5b395b375b394b593a7539543ba71b4715471b3715371a7517341954043b9a1b8b5a8b4a8a475b194b1747154a7835043ba71))).map Grid.toRows)
private def box27662_3_gram13_run32 : Option (Grid 12) := box27662_3_gram13_run32Rows.map Grid.ofRows
private theorem box27662_3_gram13_run32_eq : (box27662_3_gram13_run0.bind (run row27662Orientation.signs 28 0x73a8a3b773b5b395b375b394b593a7539543ba71b4715471b3715371a7517341954043b9a1b8b5a8b4a8a475b194b1747154a7835043ba71)) = box27662_3_gram13_run32 := by decide +kernel

private theorem box27662_3_gram13_run : box27662_3_gram3_right.bind (run row27662Orientation.signs 60 0x73a8a3b773b5b395b375b394b593a7539543ba71b4715471b3715371a7517341954043b9a1b8b5a8b4a8a475b194b1747154a7835043ba718571b4715471b371507173417031b4a8a475a175b194b1747154a7839143b4715471734143b9b4a8a475b194b174715491435471854143b9b4a8a47571545471) = box27662_3_gram13_run32 :=
  run_from_eq row27662Orientation.signs 32 28 0x73a8a3b773b5b395b375b394b593a7539543ba71b4715471b3715371a7517341954043b9a1b8b5a8b4a8a475b194b1747154a7835043ba718571b4715471b371507173417031b4a8a475a175b194b1747154a7839143b4715471734143b9b4a8a475b194b174715491435471854143b9b4a8a47571545471 box27662_3_gram13_run0_eq (box27662_3_gram13_run32_eq)

def box27662_3_gram13 : Tree 12 := .close 60 0x73a8a3b773b5b395b375b394b593a7539543ba71b4715471b3715371a7517341954043b9a1b8b5a8b4a8a475b194b1747154a7835043ba718571b4715471b371507173417031b4a8a475a175b194b1747154a7839143b4715471734143b9b4a8a475b194b174715491435471854143b9b4a8a47571545471
private theorem box27662_3_gram13_checked : box27662_3_gram13.checkToFrom row27662Orientation.signs (fun _ => false) box27662_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box27662_3_gram13_run (by decide +kernel)

def box27662_3_gram3 : Tree 12 := .split 5 0xba73b3a7a78373a8a753 1 7 (-63937605559043) box27662_3_gram4 box27662_3_gram13
private theorem box27662_3_gram3_checked : box27662_3_gram3.checkToFrom row27662Orientation.signs (fun _ => false) box27662_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box27662_3_gram3_run box27662_3_gram3_left_eq box27662_3_gram3_right_eq box27662_3_gram4_checked box27662_3_gram13_checked

private def box27662_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_3_gram2_right.bind (run row27662Orientation.signs 10 0x73955021954021305021b397327595735473a753))).map Grid.toRows)
private def box27662_3_gram14_run0 : Option (Grid 12) := box27662_3_gram14_run0Rows.map Grid.ofRows
private theorem box27662_3_gram14_run0_eq : (box27662_3_gram2_right.bind (run row27662Orientation.signs 10 0x73955021954021305021b397327595735473a753)) = box27662_3_gram14_run0 := by decide +kernel

private theorem box27662_3_gram14_run : box27662_3_gram2_right.bind (run row27662Orientation.signs 10 0x73955021954021305021b397327595735473a753) = box27662_3_gram14_run0 :=
  box27662_3_gram14_run0_eq

private def box27662_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_3_gram14_run0 0 0 1 7 (-63937605559043) false).map Grid.toRows)
private def box27662_3_gram14_left : Option (Grid 12) := box27662_3_gram14_leftRows.map Grid.ofRows
private theorem box27662_3_gram14_left_eq : splitChild? row27662Orientation.signs box27662_3_gram14_run0 0 0 1 7 (-63937605559043) false = box27662_3_gram14_left := by decide +kernel

private def box27662_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_3_gram14_run0 0 0 1 7 (-63937605559043) true).map Grid.toRows)
private def box27662_3_gram14_right : Option (Grid 12) := box27662_3_gram14_rightRows.map Grid.ofRows
private theorem box27662_3_gram14_right_eq : splitChild? row27662Orientation.signs box27662_3_gram14_run0 0 0 1 7 (-63937605559043) true = box27662_3_gram14_right := by decide +kernel

private def box27662_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_3_gram14_left.bind (run row27662Orientation.signs 32 0x71522130321052b9b5a892b7b2a695739753a25392538532ba217321532121303210b19782739753a25371329541732153212130321021303210a175b1939173217382713271))).map Grid.toRows)
private def box27662_3_gram15_run0 : Option (Grid 12) := box27662_3_gram15_run0Rows.map Grid.ofRows
private theorem box27662_3_gram15_run0_eq : (box27662_3_gram14_left.bind (run row27662Orientation.signs 32 0x71522130321052b9b5a892b7b2a695739753a25392538532ba217321532121303210b19782739753a25371329541732153212130321021303210a175b1939173217382713271)) = box27662_3_gram15_run0 := by decide +kernel

private def box27662_3_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_3_gram15_run0.bind (run row27662Orientation.signs 3 0x715221303210))).map Grid.toRows)
private def box27662_3_gram15_run32 : Option (Grid 12) := box27662_3_gram15_run32Rows.map Grid.ofRows
private theorem box27662_3_gram15_run32_eq : (box27662_3_gram15_run0.bind (run row27662Orientation.signs 3 0x715221303210)) = box27662_3_gram15_run32 := by decide +kernel

private theorem box27662_3_gram15_run : box27662_3_gram14_left.bind (run row27662Orientation.signs 35 0x71522130321052b9b5a892b7b2a695739753a25392538532ba217321532121303210b19782739753a25371329541732153212130321021303210a175b1939173217382713271) = box27662_3_gram15_run32 :=
  run_from_eq row27662Orientation.signs 32 3 0x71522130321052b9b5a892b7b2a695739753a25392538532ba217321532121303210b19782739753a25371329541732153212130321021303210a175b1939173217382713271 box27662_3_gram15_run0_eq (box27662_3_gram15_run32_eq)

def box27662_3_gram15 : Tree 12 := .close 35 0x71522130321052b9b5a892b7b2a695739753a25392538532ba217321532121303210b19782739753a25371329541732153212130321021303210a175b1939173217382713271
private theorem box27662_3_gram15_checked : box27662_3_gram15.checkToFrom row27662Orientation.signs (fun _ => false) box27662_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box27662_3_gram15_run (by decide +kernel)

private def box27662_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_3_gram14_right.bind (run row27662Orientation.signs 32 0xb175b1947154b5935471b3215321b490954021303210b5a8b4a8b497b197b097ba75a475b17571547054b593b0839573a45380435043b062b3526052857154714371b27132714051974153414390954021303210b5a8b197b27671549143504376b2b581ba71857154714371b27132714051973150212130b197b187a475a1757154b193975391435043547143713271854195407154504354714371))).map Grid.toRows)
private def box27662_3_gram16_run0 : Option (Grid 12) := box27662_3_gram16_run0Rows.map Grid.ofRows
private theorem box27662_3_gram16_run0_eq : (box27662_3_gram14_right.bind (run row27662Orientation.signs 32 0xb175b1947154b5935471b3215321b490954021303210b5a8b4a8b497b197b097ba75a475b17571547054b593b0839573a45380435043b062b3526052857154714371b27132714051974153414390954021303210b5a8b197b27671549143504376b2b581ba71857154714371b27132714051973150212130b197b187a475a1757154b193975391435043547143713271854195407154504354714371)) = box27662_3_gram16_run0 := by decide +kernel

private def box27662_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_3_gram16_run0.bind (run row27662Orientation.signs 32 0xb175b1947154b5935471b3215321b490954021303210b5a8b4a8b497b197b097ba75a475b17571547054b593b0839573a45380435043b062b3526052857154714371b27132714051974153414390954021303210b5a8b197b2767154))).map Grid.toRows)
private def box27662_3_gram16_run32 : Option (Grid 12) := box27662_3_gram16_run32Rows.map Grid.ofRows
private theorem box27662_3_gram16_run32_eq : (box27662_3_gram16_run0.bind (run row27662Orientation.signs 32 0xb175b1947154b5935471b3215321b490954021303210b5a8b4a8b497b197b097ba75a475b17571547054b593b0839573a45380435043b062b3526052857154714371b27132714051974153414390954021303210b5a8b197b2767154)) = box27662_3_gram16_run32 := by decide +kernel

private def box27662_3_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_3_gram16_run32.bind (run row27662Orientation.signs 14 0xb175b1947154b5935471b3215321b490954021303210b5a8b4a8b497))).map Grid.toRows)
private def box27662_3_gram16_run64 : Option (Grid 12) := box27662_3_gram16_run64Rows.map Grid.ofRows
private theorem box27662_3_gram16_run64_eq : (box27662_3_gram16_run32.bind (run row27662Orientation.signs 14 0xb175b1947154b5935471b3215321b490954021303210b5a8b4a8b497)) = box27662_3_gram16_run64 := by decide +kernel

private theorem box27662_3_gram16_run : box27662_3_gram14_right.bind (run row27662Orientation.signs 78 0xb175b1947154b5935471b3215321b490954021303210b5a8b4a8b497b197b097ba75a475b17571547054b593b0839573a45380435043b062b3526052857154714371b27132714051974153414390954021303210b5a8b197b27671549143504376b2b581ba71857154714371b27132714051973150212130b197b187a475a1757154b193975391435043547143713271854195407154504354714371) = box27662_3_gram16_run64 :=
  run_from_eq row27662Orientation.signs 32 46 0xb175b1947154b5935471b3215321b490954021303210b5a8b4a8b497b197b097ba75a475b17571547054b593b0839573a45380435043b062b3526052857154714371b27132714051974153414390954021303210b5a8b197b27671549143504376b2b581ba71857154714371b27132714051973150212130b197b187a475a1757154b193975391435043547143713271854195407154504354714371 box27662_3_gram16_run0_eq (run_from_eq row27662Orientation.signs 32 14 0xb175b1947154b5935471b3215321b490954021303210b5a8b4a8b497b197b097ba75a475b17571547054b593b0839573a45380435043b062b3526052857154714371b27132714051974153414390954021303210b5a8b197b2767154 box27662_3_gram16_run32_eq (box27662_3_gram16_run64_eq))

def box27662_3_gram16 : Tree 12 := .close 78 0xb175b1947154b5935471b3215321b490954021303210b5a8b4a8b497b197b097ba75a475b17571547054b593b0839573a45380435043b062b3526052857154714371b27132714051974153414390954021303210b5a8b197b27671549143504376b2b581ba71857154714371b27132714051973150212130b197b187a475a1757154b193975391435043547143713271854195407154504354714371
private theorem box27662_3_gram16_checked : box27662_3_gram16.checkToFrom row27662Orientation.signs (fun _ => false) box27662_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box27662_3_gram16_run (by decide +kernel)

def box27662_3_gram14 : Tree 12 := .split 10 0x73955021954021305021b397327595735473a753 1 7 (-63937605559043) box27662_3_gram15 box27662_3_gram16
private theorem box27662_3_gram14_checked : box27662_3_gram14.checkToFrom row27662Orientation.signs (fun _ => false) box27662_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box27662_3_gram14_run box27662_3_gram14_left_eq box27662_3_gram14_right_eq box27662_3_gram15_checked box27662_3_gram16_checked

def box27662_3_gram2 : Tree 12 := .split 1 0x9574 3 7 (112023800580294) box27662_3_gram3 box27662_3_gram14
private theorem box27662_3_gram2_checked : box27662_3_gram2.checkToFrom row27662Orientation.signs (fun _ => false) box27662_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27662_3_gram2_run box27662_3_gram2_left_eq box27662_3_gram2_right_eq box27662_3_gram3_checked box27662_3_gram14_checked

def box27662_3_gram0 : Tree 12 := .split 11 0x3210b27676b22150b27697b4a152a052502143909240 1 7 (-111046945961444) box27662_3_gram1 box27662_3_gram2
private theorem box27662_3_gram0_checked : box27662_3_gram0.checkToFrom row27662Orientation.signs (fun _ => false) box27662_3_start = true :=
  Tree.checkToFrom_split_eq box27662_3_gram0_run box27662_3_gram0_left_eq box27662_3_gram0_right_eq box27662_3_gram1_checked box27662_3_gram2_checked

def box27662_3 : CoherenceTree 12 := .box box27662_3_gram0

theorem box27662_3_checked : box27662_3.withAngles row27662Pattern row27662Orientation.signs row27662Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27662Pattern) (s := row27662Orientation.signs) (cuts := row27662Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27662_3_gram0)
    box27662_3_start_eq box27662_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30316 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30316_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30316Pattern row30316Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box30316_10_start : Option (Grid 12) := box30316_10_startRows.map Grid.ofRows
private theorem box30316_10_start_eq : (some (angleStart row30316Pattern row30316Cuts (207482242207841, 207851678114774))) = box30316_10_start := by decide +kernel

private def box30316_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_10_start.bind (run row30316Orientation.signs 13 0xa3b8b4a885a6ba65b265a26565baba6565baba6565ba61a5ba65))).map Grid.toRows)
private def box30316_10_gram0_run0 : Option (Grid 12) := box30316_10_gram0_run0Rows.map Grid.ofRows
private theorem box30316_10_gram0_run0_eq : (box30316_10_start.bind (run row30316Orientation.signs 13 0xa3b8b4a885a6ba65b265a26565baba6565baba6565ba61a5ba65)) = box30316_10_gram0_run0 := by decide +kernel

private theorem box30316_10_gram0_run : box30316_10_start.bind (run row30316Orientation.signs 13 0xa3b8b4a885a6ba65b265a26565baba6565baba6565ba61a5ba65) = box30316_10_gram0_run0 :=
  box30316_10_gram0_run0_eq

private def box30316_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_10_gram0_run0 0 0 9 10 (121774800885895) false).map Grid.toRows)
private def box30316_10_gram0_left : Option (Grid 12) := box30316_10_gram0_leftRows.map Grid.ofRows
private theorem box30316_10_gram0_left_eq : splitChild? row30316Orientation.signs box30316_10_gram0_run0 0 0 9 10 (121774800885895) false = box30316_10_gram0_left := by decide +kernel

private def box30316_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_10_gram0_run0 0 0 9 10 (121774800885895) true).map Grid.toRows)
private def box30316_10_gram0_right : Option (Grid 12) := box30316_10_gram0_rightRows.map Grid.ofRows
private theorem box30316_10_gram0_right_eq : splitChild? row30316Orientation.signs box30316_10_gram0_run0 0 0 9 10 (121774800885895) true = box30316_10_gram0_right := by decide +kernel

private def box30316_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_10_gram0_left.bind (run row30316Orientation.signs 32 0x213031ba32a993a7a195b1a4219492a3a29391a2a492a392a93242a12130321031ba21ba42a932a993a7ba65b265a265b1a4a293a392a932b4a142513120321065ba42ba31ba21ba93a7a697b5a654a696a592a5ba65b265a265b1a4a293b1a2a392a97264a1b2a142513120321065ba54ba61ba31ba21baa69796a592a5ba65b265a265b1a26152312065ba21ba64b996a7a69796a5a295b1a4b19491a2))).map Grid.toRows)
private def box30316_10_gram1_run0 : Option (Grid 12) := box30316_10_gram1_run0Rows.map Grid.ofRows
private theorem box30316_10_gram1_run0_eq : (box30316_10_gram0_left.bind (run row30316Orientation.signs 32 0x213031ba32a993a7a195b1a4219492a3a29391a2a492a392a93242a12130321031ba21ba42a932a993a7ba65b265a265b1a4a293a392a932b4a142513120321065ba42ba31ba21ba93a7a697b5a654a696a592a5ba65b265a265b1a4a293b1a2a392a97264a1b2a142513120321065ba54ba61ba31ba21baa69796a592a5ba65b265a265b1a26152312065ba21ba64b996a7a69796a5a295b1a4b19491a2)) = box30316_10_gram1_run0 := by decide +kernel

private def box30316_10_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_10_gram1_run0.bind (run row30316Orientation.signs 32 0x213031ba32a993a7a195b1a4219492a3a29391a2a492a392a93242a12130321031ba21ba42a932a993a7ba65b265a265b1a4a293a392a932b4a142513120321065ba42ba31ba21ba93a7a697b5a654a696a592a5ba65b265a265b1a4a293))).map Grid.toRows)
private def box30316_10_gram1_run32 : Option (Grid 12) := box30316_10_gram1_run32Rows.map Grid.ofRows
private theorem box30316_10_gram1_run32_eq : (box30316_10_gram1_run0.bind (run row30316Orientation.signs 32 0x213031ba32a993a7a195b1a4219492a3a29391a2a492a392a93242a12130321031ba21ba42a932a993a7ba65b265a265b1a4a293a392a932b4a142513120321065ba42ba31ba21ba93a7a697b5a654a696a592a5ba65b265a265b1a4a293)) = box30316_10_gram1_run32 := by decide +kernel

private def box30316_10_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_10_gram1_run32.bind (run row30316Orientation.signs 15 0x213031ba32a993a7a195b1a4219492a3a29391a2a492a392a93242a12130))).map Grid.toRows)
private def box30316_10_gram1_run64 : Option (Grid 12) := box30316_10_gram1_run64Rows.map Grid.ofRows
private theorem box30316_10_gram1_run64_eq : (box30316_10_gram1_run32.bind (run row30316Orientation.signs 15 0x213031ba32a993a7a195b1a4219492a3a29391a2a492a392a93242a12130)) = box30316_10_gram1_run64 := by decide +kernel

private theorem box30316_10_gram1_run : box30316_10_gram0_left.bind (run row30316Orientation.signs 79 0x213031ba32a993a7a195b1a4219492a3a29391a2a492a392a93242a12130321031ba21ba42a932a993a7ba65b265a265b1a4a293a392a932b4a142513120321065ba42ba31ba21ba93a7a697b5a654a696a592a5ba65b265a265b1a4a293b1a2a392a97264a1b2a142513120321065ba54ba61ba31ba21baa69796a592a5ba65b265a265b1a26152312065ba21ba64b996a7a69796a5a295b1a4b19491a2) = box30316_10_gram1_run64 :=
  run_from_eq row30316Orientation.signs 32 47 0x213031ba32a993a7a195b1a4219492a3a29391a2a492a392a93242a12130321031ba21ba42a932a993a7ba65b265a265b1a4a293a392a932b4a142513120321065ba42ba31ba21ba93a7a697b5a654a696a592a5ba65b265a265b1a4a293b1a2a392a97264a1b2a142513120321065ba54ba61ba31ba21baa69796a592a5ba65b265a265b1a26152312065ba21ba64b996a7a69796a5a295b1a4b19491a2 box30316_10_gram1_run0_eq (run_from_eq row30316Orientation.signs 32 15 0x213031ba32a993a7a195b1a4219492a3a29391a2a492a392a93242a12130321031ba21ba42a932a993a7ba65b265a265b1a4a293a392a932b4a142513120321065ba42ba31ba21ba93a7a697b5a654a696a592a5ba65b265a265b1a4a293 box30316_10_gram1_run32_eq (box30316_10_gram1_run64_eq))

def box30316_10_gram1 : Tree 12 := .close 79 0x213031ba32a993a7a195b1a4219492a3a29391a2a492a392a93242a12130321031ba21ba42a932a993a7ba65b265a265b1a4a293a392a932b4a142513120321065ba42ba31ba21ba93a7a697b5a654a696a592a5ba65b265a265b1a4a293b1a2a392a97264a1b2a142513120321065ba54ba61ba31ba21baa69796a592a5ba65b265a265b1a26152312065ba21ba64b996a7a69796a5a295b1a4b19491a2
private theorem box30316_10_gram1_checked : box30316_10_gram1.checkToFrom row30316Orientation.signs (fun _ => false) box30316_10_gram0_left = true :=
  Tree.checkToFrom_close_eq box30316_10_gram1_run (by decide +kernel)

private def box30316_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_10_gram0_right.bind (run row30316Orientation.signs 14 0xb1a253b1b2a13120a2b3321031ba21bab1a4b19496bab4a998a491a4))).map Grid.toRows)
private def box30316_10_gram2_run0 : Option (Grid 12) := box30316_10_gram2_run0Rows.map Grid.ofRows
private theorem box30316_10_gram2_run0_eq : (box30316_10_gram0_right.bind (run row30316Orientation.signs 14 0xb1a253b1b2a13120a2b3321031ba21bab1a4b19496bab4a998a491a4)) = box30316_10_gram2_run0 := by decide +kernel

private theorem box30316_10_gram2_run : box30316_10_gram0_right.bind (run row30316Orientation.signs 14 0xb1a253b1b2a13120a2b3321031ba21bab1a4b19496bab4a998a491a4) = box30316_10_gram2_run0 :=
  box30316_10_gram2_run0_eq

private def box30316_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_10_gram2_run0 0 0 8 9 (75395234716850) false).map Grid.toRows)
private def box30316_10_gram2_left : Option (Grid 12) := box30316_10_gram2_leftRows.map Grid.ofRows
private theorem box30316_10_gram2_left_eq : splitChild? row30316Orientation.signs box30316_10_gram2_run0 0 0 8 9 (75395234716850) false = box30316_10_gram2_left := by decide +kernel

private def box30316_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_10_gram2_run0 0 0 8 9 (75395234716850) true).map Grid.toRows)
private def box30316_10_gram2_right : Option (Grid 12) := box30316_10_gram2_rightRows.map Grid.ofRows
private theorem box30316_10_gram2_right_eq : splitChild? row30316Orientation.signs box30316_10_gram2_run0 0 0 8 9 (75395234716850) true = box30316_10_gram2_right := by decide +kernel

private def box30316_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_10_gram2_left.bind (run row30316Orientation.signs 24 0x54ba31ba21bab498a39893a7a195a9b498b4b1a4a2b3b498a39898b4321031ba21bab498a39898b4b1a4b49898b4b498))).map Grid.toRows)
private def box30316_10_gram3_run0 : Option (Grid 12) := box30316_10_gram3_run0Rows.map Grid.ofRows
private theorem box30316_10_gram3_run0_eq : (box30316_10_gram2_left.bind (run row30316Orientation.signs 24 0x54ba31ba21bab498a39893a7a195a9b498b4b1a4a2b3b498a39898b4321031ba21bab498a39898b4b1a4b49898b4b498)) = box30316_10_gram3_run0 := by decide +kernel

private theorem box30316_10_gram3_run : box30316_10_gram2_left.bind (run row30316Orientation.signs 24 0x54ba31ba21bab498a39893a7a195a9b498b4b1a4a2b3b498a39898b4321031ba21bab498a39898b4b1a4b49898b4b498) = box30316_10_gram3_run0 :=
  box30316_10_gram3_run0_eq

private def box30316_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_10_gram3_run0 0 0 9 10 (159315534756105) false).map Grid.toRows)
private def box30316_10_gram3_left : Option (Grid 12) := box30316_10_gram3_leftRows.map Grid.ofRows
private theorem box30316_10_gram3_left_eq : splitChild? row30316Orientation.signs box30316_10_gram3_run0 0 0 9 10 (159315534756105) false = box30316_10_gram3_left := by decide +kernel

private def box30316_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_10_gram3_run0 0 0 9 10 (159315534756105) true).map Grid.toRows)
private def box30316_10_gram3_right : Option (Grid 12) := box30316_10_gram3_rightRows.map Grid.ofRows
private theorem box30316_10_gram3_right_eq : splitChild? row30316Orientation.signs box30316_10_gram3_run0 0 0 9 10 (159315534756105) true = box30316_10_gram3_right := by decide +kernel

private def box30316_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_10_gram3_left.bind (run row30316Orientation.signs 32 0x615265b1b56161a0a0b3b062b052a0b150b1b2a1a195b165b1a49154b0625062b2a160a15461612021baa195b1659154a0b3a293a392b062b032a032b2a160a154616120321031ba21ba54a6b165a0b3a293a392b062b032a03264a1b2a160a16120321031ba21bab165a0b3a293a392b062b032a032b2a160a16120321031ba21baa0b3a293b1a2a392b062b032a0326032b2a13120321031ba21ba639761b596a5b1a461a4a293a073b1a2a3927032b2a13120321064ba31ba21ba64b9b49893a7a697a19598b4b1a4a2b37293b1a2a392b2a131203210))).map Grid.toRows)
private def box30316_10_gram4_run0 : Option (Grid 12) := box30316_10_gram4_run0Rows.map Grid.ofRows
private theorem box30316_10_gram4_run0_eq : (box30316_10_gram3_left.bind (run row30316Orientation.signs 32 0x615265b1b56161a0a0b3b062b052a0b150b1b2a1a195b165b1a49154b0625062b2a160a15461612021baa195b1659154a0b3a293a392b062b032a032b2a160a154616120321031ba21ba54a6b165a0b3a293a392b062b032a03264a1b2a160a16120321031ba21bab165a0b3a293a392b062b032a032b2a160a16120321031ba21baa0b3a293b1a2a392b062b032a0326032b2a13120321031ba21ba639761b596a5b1a461a4a293a073b1a2a3927032b2a13120321064ba31ba21ba64b9b49893a7a697a19598b4b1a4a2b37293b1a2a392b2a131203210)) = box30316_10_gram4_run0 := by decide +kernel

private def box30316_10_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_10_gram4_run0.bind (run row30316Orientation.signs 32 0x615265b1b56161a0a0b3b062b052a0b150b1b2a1a195b165b1a49154b0625062b2a160a15461612021baa195b1659154a0b3a293a392b062b032a032b2a160a154616120321031ba21ba54a6b165a0b3a293a392b062b032a03264a1b2a160a16120321031ba21bab165a0b3a293a392b062b032a032b2a160a16120321031ba21baa0b3a293b1a2a392b062b032a0326032b2a131203210))).map Grid.toRows)
private def box30316_10_gram4_run32 : Option (Grid 12) := box30316_10_gram4_run32Rows.map Grid.ofRows
private theorem box30316_10_gram4_run32_eq : (box30316_10_gram4_run0.bind (run row30316Orientation.signs 32 0x615265b1b56161a0a0b3b062b052a0b150b1b2a1a195b165b1a49154b0625062b2a160a15461612021baa195b1659154a0b3a293a392b062b032a032b2a160a154616120321031ba21ba54a6b165a0b3a293a392b062b032a03264a1b2a160a16120321031ba21bab165a0b3a293a392b062b032a032b2a160a16120321031ba21baa0b3a293b1a2a392b062b032a0326032b2a131203210)) = box30316_10_gram4_run32 := by decide +kernel

private def box30316_10_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_10_gram4_run32.bind (run row30316Orientation.signs 32 0x615265b1b56161a0a0b3b062b052a0b150b1b2a1a195b165b1a49154b0625062b2a160a15461612021baa195b1659154a0b3a293a392b062b032a032b2a160a154616120321031ba21ba54a6b165a0b3a293a392b062b032))).map Grid.toRows)
private def box30316_10_gram4_run64 : Option (Grid 12) := box30316_10_gram4_run64Rows.map Grid.ofRows
private theorem box30316_10_gram4_run64_eq : (box30316_10_gram4_run32.bind (run row30316Orientation.signs 32 0x615265b1b56161a0a0b3b062b052a0b150b1b2a1a195b165b1a49154b0625062b2a160a15461612021baa195b1659154a0b3a293a392b062b032a032b2a160a154616120321031ba21ba54a6b165a0b3a293a392b062b032)) = box30316_10_gram4_run64 := by decide +kernel

private def box30316_10_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_10_gram4_run64.bind (run row30316Orientation.signs 12 0x615265b1b56161a0a0b3b062b052a0b150b1b2a1a195b165))).map Grid.toRows)
private def box30316_10_gram4_run96 : Option (Grid 12) := box30316_10_gram4_run96Rows.map Grid.ofRows
private theorem box30316_10_gram4_run96_eq : (box30316_10_gram4_run64.bind (run row30316Orientation.signs 12 0x615265b1b56161a0a0b3b062b052a0b150b1b2a1a195b165)) = box30316_10_gram4_run96 := by decide +kernel

private theorem box30316_10_gram4_run : box30316_10_gram3_left.bind (run row30316Orientation.signs 108 0x615265b1b56161a0a0b3b062b052a0b150b1b2a1a195b165b1a49154b0625062b2a160a15461612021baa195b1659154a0b3a293a392b062b032a032b2a160a154616120321031ba21ba54a6b165a0b3a293a392b062b032a03264a1b2a160a16120321031ba21bab165a0b3a293a392b062b032a032b2a160a16120321031ba21baa0b3a293b1a2a392b062b032a0326032b2a13120321031ba21ba639761b596a5b1a461a4a293a073b1a2a3927032b2a13120321064ba31ba21ba64b9b49893a7a697a19598b4b1a4a2b37293b1a2a392b2a131203210) = box30316_10_gram4_run96 :=
  run_from_eq row30316Orientation.signs 32 76 0x615265b1b56161a0a0b3b062b052a0b150b1b2a1a195b165b1a49154b0625062b2a160a15461612021baa195b1659154a0b3a293a392b062b032a032b2a160a154616120321031ba21ba54a6b165a0b3a293a392b062b032a03264a1b2a160a16120321031ba21bab165a0b3a293a392b062b032a032b2a160a16120321031ba21baa0b3a293b1a2a392b062b032a0326032b2a13120321031ba21ba639761b596a5b1a461a4a293a073b1a2a3927032b2a13120321064ba31ba21ba64b9b49893a7a697a19598b4b1a4a2b37293b1a2a392b2a131203210 box30316_10_gram4_run0_eq (run_from_eq row30316Orientation.signs 32 44 0x615265b1b56161a0a0b3b062b052a0b150b1b2a1a195b165b1a49154b0625062b2a160a15461612021baa195b1659154a0b3a293a392b062b032a032b2a160a154616120321031ba21ba54a6b165a0b3a293a392b062b032a03264a1b2a160a16120321031ba21bab165a0b3a293a392b062b032a032b2a160a16120321031ba21baa0b3a293b1a2a392b062b032a0326032b2a131203210 box30316_10_gram4_run32_eq (run_from_eq row30316Orientation.signs 32 12 0x615265b1b56161a0a0b3b062b052a0b150b1b2a1a195b165b1a49154b0625062b2a160a15461612021baa195b1659154a0b3a293a392b062b032a032b2a160a154616120321031ba21ba54a6b165a0b3a293a392b062b032 box30316_10_gram4_run64_eq (box30316_10_gram4_run96_eq)))

def box30316_10_gram4 : Tree 12 := .close 108 0x615265b1b56161a0a0b3b062b052a0b150b1b2a1a195b165b1a49154b0625062b2a160a15461612021baa195b1659154a0b3a293a392b062b032a032b2a160a154616120321031ba21ba54a6b165a0b3a293a392b062b032a03264a1b2a160a16120321031ba21bab165a0b3a293a392b062b032a032b2a160a16120321031ba21baa0b3a293b1a2a392b062b032a0326032b2a13120321031ba21ba639761b596a5b1a461a4a293a073b1a2a3927032b2a13120321064ba31ba21ba64b9b49893a7a697a19598b4b1a4a2b37293b1a2a392b2a131203210
private theorem box30316_10_gram4_checked : box30316_10_gram4.checkToFrom row30316Orientation.signs (fun _ => false) box30316_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box30316_10_gram4_run (by decide +kernel)

private def box30316_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_10_gram3_right.bind (run row30316Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30316_10_gram5_run0 : Option (Grid 12) := box30316_10_gram5_run0Rows.map Grid.ofRows
private theorem box30316_10_gram5_run0_eq : (box30316_10_gram3_right.bind (run row30316Orientation.signs 1 0xa098)) = box30316_10_gram5_run0 := by decide +kernel

private theorem box30316_10_gram5_run : box30316_10_gram3_right.bind (run row30316Orientation.signs 1 0xa098) = box30316_10_gram5_run0 :=
  box30316_10_gram5_run0_eq

def box30316_10_gram5 : Tree 12 := .close 1 0xa098
private theorem box30316_10_gram5_checked : box30316_10_gram5.checkToFrom row30316Orientation.signs (fun _ => false) box30316_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box30316_10_gram5_run (by decide +kernel)

def box30316_10_gram3 : Tree 12 := .split 24 0x54ba31ba21bab498a39893a7a195a9b498b4b1a4a2b3b498a39898b4321031ba21bab498a39898b4b1a4b49898b4b498 9 10 (159315534756105) box30316_10_gram4 box30316_10_gram5
private theorem box30316_10_gram3_checked : box30316_10_gram3.checkToFrom row30316Orientation.signs (fun _ => false) box30316_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box30316_10_gram3_run box30316_10_gram3_left_eq box30316_10_gram3_right_eq box30316_10_gram4_checked box30316_10_gram5_checked

private def box30316_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_10_gram2_right.bind (run row30316Orientation.signs 32 0xb65161a061b5a195b165a065b1a49154a0b3b59350b1b4a1b0a160a15461a06153206120321053a993a7b0a661b5a195b165a065b1a4a0b3b593a98391a2b062b052a0b150b1b2a160a1504161203120b4a953a993a754a640a661b5a195b265b165a0b3b593a293a98391a2b062b032a0b164a1b2a160a16120321064ba54ba31ba21bab4a953a993a7b165b1a4a0b3a293a983a073b062b0327032603264a1b2a161203120321031ba21bab4a993a761b5b1a4a2937293a9836032b2a13120321063ba53ba61ba31ba21baa398539893a7a697a195a983))).map Grid.toRows)
private def box30316_10_gram6_run0 : Option (Grid 12) := box30316_10_gram6_run0Rows.map Grid.ofRows
private theorem box30316_10_gram6_run0_eq : (box30316_10_gram2_right.bind (run row30316Orientation.signs 32 0xb65161a061b5a195b165a065b1a49154a0b3b59350b1b4a1b0a160a15461a06153206120321053a993a7b0a661b5a195b165a065b1a4a0b3b593a98391a2b062b052a0b150b1b2a160a1504161203120b4a953a993a754a640a661b5a195b265b165a0b3b593a293a98391a2b062b032a0b164a1b2a160a16120321064ba54ba31ba21bab4a953a993a7b165b1a4a0b3a293a983a073b062b0327032603264a1b2a161203120321031ba21bab4a993a761b5b1a4a2937293a9836032b2a13120321063ba53ba61ba31ba21baa398539893a7a697a195a983)) = box30316_10_gram6_run0 := by decide +kernel

private def box30316_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_10_gram6_run0.bind (run row30316Orientation.signs 32 0xb65161a061b5a195b165a065b1a49154a0b3b59350b1b4a1b0a160a15461a06153206120321053a993a7b0a661b5a195b165a065b1a4a0b3b593a98391a2b062b052a0b150b1b2a160a1504161203120b4a953a993a754a640a661b5a195b265b165a0b3b593a293a98391a2b062b032a0b164a1b2a160a16120321064ba54ba31ba21bab4a953a993a7b165b1a4a0b3a293a983a073b062))).map Grid.toRows)
private def box30316_10_gram6_run32 : Option (Grid 12) := box30316_10_gram6_run32Rows.map Grid.ofRows
private theorem box30316_10_gram6_run32_eq : (box30316_10_gram6_run0.bind (run row30316Orientation.signs 32 0xb65161a061b5a195b165a065b1a49154a0b3b59350b1b4a1b0a160a15461a06153206120321053a993a7b0a661b5a195b165a065b1a4a0b3b593a98391a2b062b052a0b150b1b2a160a1504161203120b4a953a993a754a640a661b5a195b265b165a0b3b593a293a98391a2b062b032a0b164a1b2a160a16120321064ba54ba31ba21bab4a953a993a7b165b1a4a0b3a293a983a073b062)) = box30316_10_gram6_run32 := by decide +kernel

private def box30316_10_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_10_gram6_run32.bind (run row30316Orientation.signs 32 0xb65161a061b5a195b165a065b1a49154a0b3b59350b1b4a1b0a160a15461a06153206120321053a993a7b0a661b5a195b165a065b1a4a0b3b593a98391a2b062b052a0b150b1b2a160a1504161203120b4a953a993a754a6))).map Grid.toRows)
private def box30316_10_gram6_run64 : Option (Grid 12) := box30316_10_gram6_run64Rows.map Grid.ofRows
private theorem box30316_10_gram6_run64_eq : (box30316_10_gram6_run32.bind (run row30316Orientation.signs 32 0xb65161a061b5a195b165a065b1a49154a0b3b59350b1b4a1b0a160a15461a06153206120321053a993a7b0a661b5a195b165a065b1a4a0b3b593a98391a2b062b052a0b150b1b2a160a1504161203120b4a953a993a754a6)) = box30316_10_gram6_run64 := by decide +kernel

private def box30316_10_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_10_gram6_run64.bind (run row30316Orientation.signs 12 0xb65161a061b5a195b165a065b1a49154a0b3b59350b1b4a1))).map Grid.toRows)
private def box30316_10_gram6_run96 : Option (Grid 12) := box30316_10_gram6_run96Rows.map Grid.ofRows
private theorem box30316_10_gram6_run96_eq : (box30316_10_gram6_run64.bind (run row30316Orientation.signs 12 0xb65161a061b5a195b165a065b1a49154a0b3b59350b1b4a1)) = box30316_10_gram6_run96 := by decide +kernel

private theorem box30316_10_gram6_run : box30316_10_gram2_right.bind (run row30316Orientation.signs 108 0xb65161a061b5a195b165a065b1a49154a0b3b59350b1b4a1b0a160a15461a06153206120321053a993a7b0a661b5a195b165a065b1a4a0b3b593a98391a2b062b052a0b150b1b2a160a1504161203120b4a953a993a754a640a661b5a195b265b165a0b3b593a293a98391a2b062b032a0b164a1b2a160a16120321064ba54ba31ba21bab4a953a993a7b165b1a4a0b3a293a983a073b062b0327032603264a1b2a161203120321031ba21bab4a993a761b5b1a4a2937293a9836032b2a13120321063ba53ba61ba31ba21baa398539893a7a697a195a983) = box30316_10_gram6_run96 :=
  run_from_eq row30316Orientation.signs 32 76 0xb65161a061b5a195b165a065b1a49154a0b3b59350b1b4a1b0a160a15461a06153206120321053a993a7b0a661b5a195b165a065b1a4a0b3b593a98391a2b062b052a0b150b1b2a160a1504161203120b4a953a993a754a640a661b5a195b265b165a0b3b593a293a98391a2b062b032a0b164a1b2a160a16120321064ba54ba31ba21bab4a953a993a7b165b1a4a0b3a293a983a073b062b0327032603264a1b2a161203120321031ba21bab4a993a761b5b1a4a2937293a9836032b2a13120321063ba53ba61ba31ba21baa398539893a7a697a195a983 box30316_10_gram6_run0_eq (run_from_eq row30316Orientation.signs 32 44 0xb65161a061b5a195b165a065b1a49154a0b3b59350b1b4a1b0a160a15461a06153206120321053a993a7b0a661b5a195b165a065b1a4a0b3b593a98391a2b062b052a0b150b1b2a160a1504161203120b4a953a993a754a640a661b5a195b265b165a0b3b593a293a98391a2b062b032a0b164a1b2a160a16120321064ba54ba31ba21bab4a953a993a7b165b1a4a0b3a293a983a073b062 box30316_10_gram6_run32_eq (run_from_eq row30316Orientation.signs 32 12 0xb65161a061b5a195b165a065b1a49154a0b3b59350b1b4a1b0a160a15461a06153206120321053a993a7b0a661b5a195b165a065b1a4a0b3b593a98391a2b062b052a0b150b1b2a160a1504161203120b4a953a993a754a6 box30316_10_gram6_run64_eq (box30316_10_gram6_run96_eq)))

def box30316_10_gram6 : Tree 12 := .close 108 0xb65161a061b5a195b165a065b1a49154a0b3b59350b1b4a1b0a160a15461a06153206120321053a993a7b0a661b5a195b165a065b1a4a0b3b593a98391a2b062b052a0b150b1b2a160a1504161203120b4a953a993a754a640a661b5a195b265b165a0b3b593a293a98391a2b062b032a0b164a1b2a160a16120321064ba54ba31ba21bab4a953a993a7b165b1a4a0b3a293a983a073b062b0327032603264a1b2a161203120321031ba21bab4a993a761b5b1a4a2937293a9836032b2a13120321063ba53ba61ba31ba21baa398539893a7a697a195a983
private theorem box30316_10_gram6_checked : box30316_10_gram6.checkToFrom row30316Orientation.signs (fun _ => false) box30316_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box30316_10_gram6_run (by decide +kernel)

def box30316_10_gram2 : Tree 12 := .split 14 0xb1a253b1b2a13120a2b3321031ba21bab1a4b19496bab4a998a491a4 8 9 (75395234716850) box30316_10_gram3 box30316_10_gram6
private theorem box30316_10_gram2_checked : box30316_10_gram2.checkToFrom row30316Orientation.signs (fun _ => false) box30316_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box30316_10_gram2_run box30316_10_gram2_left_eq box30316_10_gram2_right_eq box30316_10_gram3_checked box30316_10_gram6_checked

def box30316_10_gram0 : Tree 12 := .split 13 0xa3b8b4a885a6ba65b265a26565baba6565baba6565ba61a5ba65 9 10 (121774800885895) box30316_10_gram1 box30316_10_gram2
private theorem box30316_10_gram0_checked : box30316_10_gram0.checkToFrom row30316Orientation.signs (fun _ => false) box30316_10_start = true :=
  Tree.checkToFrom_split_eq box30316_10_gram0_run box30316_10_gram0_left_eq box30316_10_gram0_right_eq box30316_10_gram1_checked box30316_10_gram2_checked

def box30316_10 : CoherenceTree 12 := .box box30316_10_gram0

theorem box30316_10_checked : box30316_10.withAngles row30316Pattern row30316Orientation.signs row30316Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30316Pattern) (s := row30316Orientation.signs) (cuts := row30316Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box30316_10_gram0)
    box30316_10_start_eq box30316_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30316 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30316_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30316Pattern row30316Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box30316_9_start : Option (Grid 12) := box30316_9_startRows.map Grid.ofRows
private theorem box30316_9_start_eq : (some (angleStart row30316Pattern row30316Cuts (207112806300908, 207482242207841))) = box30316_9_start := by decide +kernel

private def box30316_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_9_start.bind (run row30316Orientation.signs 19 0xa3b8b4a885a686b5ba65b265a265a97265ba85a686b5ba6565ba85a686b5ba6565ba61a5ba65))).map Grid.toRows)
private def box30316_9_gram0_run0 : Option (Grid 12) := box30316_9_gram0_run0Rows.map Grid.ofRows
private theorem box30316_9_gram0_run0_eq : (box30316_9_start.bind (run row30316Orientation.signs 19 0xa3b8b4a885a686b5ba65b265a265a97265ba85a686b5ba6565ba85a686b5ba6565ba61a5ba65)) = box30316_9_gram0_run0 := by decide +kernel

private theorem box30316_9_gram0_run : box30316_9_start.bind (run row30316Orientation.signs 19 0xa3b8b4a885a686b5ba65b265a265a97265ba85a686b5ba6565ba85a686b5ba6565ba61a5ba65) = box30316_9_gram0_run0 :=
  box30316_9_gram0_run0_eq

private def box30316_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_9_gram0_run0 0 0 9 10 (120678584854528) false).map Grid.toRows)
private def box30316_9_gram0_left : Option (Grid 12) := box30316_9_gram0_leftRows.map Grid.ofRows
private theorem box30316_9_gram0_left_eq : splitChild? row30316Orientation.signs box30316_9_gram0_run0 0 0 9 10 (120678584854528) false = box30316_9_gram0_left := by decide +kernel

private def box30316_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_9_gram0_run0 0 0 9 10 (120678584854528) true).map Grid.toRows)
private def box30316_9_gram0_right : Option (Grid 12) := box30316_9_gram0_rightRows.map Grid.ofRows
private theorem box30316_9_gram0_right_eq : splitChild? row30316Orientation.signs box30316_9_gram0_run0 0 0 9 10 (120678584854528) true = box30316_9_gram0_right := by decide +kernel

private def box30316_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_9_gram0_left.bind (run row30316Orientation.signs 32 0x3120321031ba32a9a195b1a4219492a3a29393a291a2a492a392a93242a121303120321031ba42a932a993a72194a29391a2a392a93242a1425121303120321054ba31ba21ba42a932a993a7a265b1a4a293a392a932b4a1321065ba31ba21ba32a993a7a69754a696a592a5ba65b265a265b165b1a4a293a392a972b4a164a16120321065ba42ba31ba21ba93a7a69761b596a592a5ba65b265a265b1a461a4a293b1a2a392a9726032b4a13120321065ba31ba21ba64b963a993a7a69796a592a5ba65b265a265b1a4a293b1a2a392a972b4a1b2a13120321065ba31ba21baa69796a592a5ba65b265a265b1a2a3923120321065ba31ba21ba61a964a896a7a6974297b2a696a592a5a295b1a4b19491a2))).map Grid.toRows)
private def box30316_9_gram1_run0 : Option (Grid 12) := box30316_9_gram1_run0Rows.map Grid.ofRows
private theorem box30316_9_gram1_run0_eq : (box30316_9_gram0_left.bind (run row30316Orientation.signs 32 0x3120321031ba32a9a195b1a4219492a3a29393a291a2a492a392a93242a121303120321031ba42a932a993a72194a29391a2a392a93242a1425121303120321054ba31ba21ba42a932a993a7a265b1a4a293a392a932b4a1321065ba31ba21ba32a993a7a69754a696a592a5ba65b265a265b165b1a4a293a392a972b4a164a16120321065ba42ba31ba21ba93a7a69761b596a592a5ba65b265a265b1a461a4a293b1a2a392a9726032b4a13120321065ba31ba21ba64b963a993a7a69796a592a5ba65b265a265b1a4a293b1a2a392a972b4a1b2a13120321065ba31ba21baa69796a592a5ba65b265a265b1a2a3923120321065ba31ba21ba61a964a896a7a6974297b2a696a592a5a295b1a4b19491a2)) = box30316_9_gram1_run0 := by decide +kernel

private def box30316_9_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_9_gram1_run0.bind (run row30316Orientation.signs 32 0x3120321031ba32a9a195b1a4219492a3a29393a291a2a492a392a93242a121303120321031ba42a932a993a72194a29391a2a392a93242a1425121303120321054ba31ba21ba42a932a993a7a265b1a4a293a392a932b4a1321065ba31ba21ba32a993a7a69754a696a592a5ba65b265a265b165b1a4a293a392a972b4a164a16120321065ba42ba31ba21ba93a7a69761b596a592a5ba65b265a265b1a461a4a293b1a2a392a9726032b4a13120321065ba31ba21ba64b963a993a7a69796a592a5ba65b265a265b1a4a293b1a2a392a972))).map Grid.toRows)
private def box30316_9_gram1_run32 : Option (Grid 12) := box30316_9_gram1_run32Rows.map Grid.ofRows
private theorem box30316_9_gram1_run32_eq : (box30316_9_gram1_run0.bind (run row30316Orientation.signs 32 0x3120321031ba32a9a195b1a4219492a3a29393a291a2a492a392a93242a121303120321031ba42a932a993a72194a29391a2a392a93242a1425121303120321054ba31ba21ba42a932a993a7a265b1a4a293a392a932b4a1321065ba31ba21ba32a993a7a69754a696a592a5ba65b265a265b165b1a4a293a392a972b4a164a16120321065ba42ba31ba21ba93a7a69761b596a592a5ba65b265a265b1a461a4a293b1a2a392a9726032b4a13120321065ba31ba21ba64b963a993a7a69796a592a5ba65b265a265b1a4a293b1a2a392a972)) = box30316_9_gram1_run32 := by decide +kernel

private def box30316_9_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_9_gram1_run32.bind (run row30316Orientation.signs 32 0x3120321031ba32a9a195b1a4219492a3a29393a291a2a492a392a93242a121303120321031ba42a932a993a72194a29391a2a392a93242a1425121303120321054ba31ba21ba42a932a993a7a265b1a4a293a392a932b4a1321065ba31ba21ba32a993a7a69754a696a592a5ba65b265a265b165b1a4a293a392a972b4a164a16120321065ba42ba31ba21ba93a7a69761b5))).map Grid.toRows)
private def box30316_9_gram1_run64 : Option (Grid 12) := box30316_9_gram1_run64Rows.map Grid.ofRows
private theorem box30316_9_gram1_run64_eq : (box30316_9_gram1_run32.bind (run row30316Orientation.signs 32 0x3120321031ba32a9a195b1a4219492a3a29393a291a2a492a392a93242a121303120321031ba42a932a993a72194a29391a2a392a93242a1425121303120321054ba31ba21ba42a932a993a7a265b1a4a293a392a932b4a1321065ba31ba21ba32a993a7a69754a696a592a5ba65b265a265b165b1a4a293a392a972b4a164a16120321065ba42ba31ba21ba93a7a69761b5)) = box30316_9_gram1_run64 := by decide +kernel

private def box30316_9_gram1_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_9_gram1_run64.bind (run row30316Orientation.signs 32 0x3120321031ba32a9a195b1a4219492a3a29393a291a2a492a392a93242a121303120321031ba42a932a993a72194a29391a2a392a93242a1425121303120321054ba31ba21ba42a932a993a7a265b1a4a293))).map Grid.toRows)
private def box30316_9_gram1_run96 : Option (Grid 12) := box30316_9_gram1_run96Rows.map Grid.ofRows
private theorem box30316_9_gram1_run96_eq : (box30316_9_gram1_run64.bind (run row30316Orientation.signs 32 0x3120321031ba32a9a195b1a4219492a3a29393a291a2a492a392a93242a121303120321031ba42a932a993a72194a29391a2a392a93242a1425121303120321054ba31ba21ba42a932a993a7a265b1a4a293)) = box30316_9_gram1_run96 := by decide +kernel

private def box30316_9_gram1_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_9_gram1_run96.bind (run row30316Orientation.signs 9 0x3120321031ba32a9a195b1a4219492a3a293))).map Grid.toRows)
private def box30316_9_gram1_run128 : Option (Grid 12) := box30316_9_gram1_run128Rows.map Grid.ofRows
private theorem box30316_9_gram1_run128_eq : (box30316_9_gram1_run96.bind (run row30316Orientation.signs 9 0x3120321031ba32a9a195b1a4219492a3a293)) = box30316_9_gram1_run128 := by decide +kernel

private theorem box30316_9_gram1_run : box30316_9_gram0_left.bind (run row30316Orientation.signs 137 0x3120321031ba32a9a195b1a4219492a3a29393a291a2a492a392a93242a121303120321031ba42a932a993a72194a29391a2a392a93242a1425121303120321054ba31ba21ba42a932a993a7a265b1a4a293a392a932b4a1321065ba31ba21ba32a993a7a69754a696a592a5ba65b265a265b165b1a4a293a392a972b4a164a16120321065ba42ba31ba21ba93a7a69761b596a592a5ba65b265a265b1a461a4a293b1a2a392a9726032b4a13120321065ba31ba21ba64b963a993a7a69796a592a5ba65b265a265b1a4a293b1a2a392a972b4a1b2a13120321065ba31ba21baa69796a592a5ba65b265a265b1a2a3923120321065ba31ba21ba61a964a896a7a6974297b2a696a592a5a295b1a4b19491a2) = box30316_9_gram1_run128 :=
  run_from_eq row30316Orientation.signs 32 105 0x3120321031ba32a9a195b1a4219492a3a29393a291a2a492a392a93242a121303120321031ba42a932a993a72194a29391a2a392a93242a1425121303120321054ba31ba21ba42a932a993a7a265b1a4a293a392a932b4a1321065ba31ba21ba32a993a7a69754a696a592a5ba65b265a265b165b1a4a293a392a972b4a164a16120321065ba42ba31ba21ba93a7a69761b596a592a5ba65b265a265b1a461a4a293b1a2a392a9726032b4a13120321065ba31ba21ba64b963a993a7a69796a592a5ba65b265a265b1a4a293b1a2a392a972b4a1b2a13120321065ba31ba21baa69796a592a5ba65b265a265b1a2a3923120321065ba31ba21ba61a964a896a7a6974297b2a696a592a5a295b1a4b19491a2 box30316_9_gram1_run0_eq (run_from_eq row30316Orientation.signs 32 73 0x3120321031ba32a9a195b1a4219492a3a29393a291a2a492a392a93242a121303120321031ba42a932a993a72194a29391a2a392a93242a1425121303120321054ba31ba21ba42a932a993a7a265b1a4a293a392a932b4a1321065ba31ba21ba32a993a7a69754a696a592a5ba65b265a265b165b1a4a293a392a972b4a164a16120321065ba42ba31ba21ba93a7a69761b596a592a5ba65b265a265b1a461a4a293b1a2a392a9726032b4a13120321065ba31ba21ba64b963a993a7a69796a592a5ba65b265a265b1a4a293b1a2a392a972 box30316_9_gram1_run32_eq (run_from_eq row30316Orientation.signs 32 41 0x3120321031ba32a9a195b1a4219492a3a29393a291a2a492a392a93242a121303120321031ba42a932a993a72194a29391a2a392a93242a1425121303120321054ba31ba21ba42a932a993a7a265b1a4a293a392a932b4a1321065ba31ba21ba32a993a7a69754a696a592a5ba65b265a265b165b1a4a293a392a972b4a164a16120321065ba42ba31ba21ba93a7a69761b5 box30316_9_gram1_run64_eq (run_from_eq row30316Orientation.signs 32 9 0x3120321031ba32a9a195b1a4219492a3a29393a291a2a492a392a93242a121303120321031ba42a932a993a72194a29391a2a392a93242a1425121303120321054ba31ba21ba42a932a993a7a265b1a4a293 box30316_9_gram1_run96_eq (box30316_9_gram1_run128_eq))))

def box30316_9_gram1 : Tree 12 := .close 137 0x3120321031ba32a9a195b1a4219492a3a29393a291a2a492a392a93242a121303120321031ba42a932a993a72194a29391a2a392a93242a1425121303120321054ba31ba21ba42a932a993a7a265b1a4a293a392a932b4a1321065ba31ba21ba32a993a7a69754a696a592a5ba65b265a265b165b1a4a293a392a972b4a164a16120321065ba42ba31ba21ba93a7a69761b596a592a5ba65b265a265b1a461a4a293b1a2a392a9726032b4a13120321065ba31ba21ba64b963a993a7a69796a592a5ba65b265a265b1a4a293b1a2a392a972b4a1b2a13120321065ba31ba21baa69796a592a5ba65b265a265b1a2a3923120321065ba31ba21ba61a964a896a7a6974297b2a696a592a5a295b1a4b19491a2
private theorem box30316_9_gram1_checked : box30316_9_gram1.checkToFrom row30316Orientation.signs (fun _ => false) box30316_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box30316_9_gram1_run (by decide +kernel)

private def box30316_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_9_gram0_right.bind (run row30316Orientation.signs 11 0x53b1b1a2b2a131ba21bab1a4b19496bab4a998a491a4))).map Grid.toRows)
private def box30316_9_gram2_run0 : Option (Grid 12) := box30316_9_gram2_run0Rows.map Grid.ofRows
private theorem box30316_9_gram2_run0_eq : (box30316_9_gram0_right.bind (run row30316Orientation.signs 11 0x53b1b1a2b2a131ba21bab1a4b19496bab4a998a491a4)) = box30316_9_gram2_run0 := by decide +kernel

private theorem box30316_9_gram2_run : box30316_9_gram0_right.bind (run row30316Orientation.signs 11 0x53b1b1a2b2a131ba21bab1a4b19496bab4a998a491a4) = box30316_9_gram2_run0 :=
  box30316_9_gram2_run0_eq

private def box30316_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_9_gram2_run0 0 0 8 9 (75586144343453) false).map Grid.toRows)
private def box30316_9_gram2_left : Option (Grid 12) := box30316_9_gram2_leftRows.map Grid.ofRows
private theorem box30316_9_gram2_left_eq : splitChild? row30316Orientation.signs box30316_9_gram2_run0 0 0 8 9 (75586144343453) false = box30316_9_gram2_left := by decide +kernel

private def box30316_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_9_gram2_run0 0 0 8 9 (75586144343453) true).map Grid.toRows)
private def box30316_9_gram2_right : Option (Grid 12) := box30316_9_gram2_rightRows.map Grid.ofRows
private theorem box30316_9_gram2_right_eq : splitChild? row30316Orientation.signs box30316_9_gram2_run0 0 0 8 9 (75586144343453) true = box30316_9_gram2_right := by decide +kernel

private def box30316_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_9_gram2_left.bind (run row30316Orientation.signs 4 0xb49898b454bab498))).map Grid.toRows)
private def box30316_9_gram3_run0 : Option (Grid 12) := box30316_9_gram3_run0Rows.map Grid.ofRows
private theorem box30316_9_gram3_run0_eq : (box30316_9_gram2_left.bind (run row30316Orientation.signs 4 0xb49898b454bab498)) = box30316_9_gram3_run0 := by decide +kernel

private theorem box30316_9_gram3_run : box30316_9_gram2_left.bind (run row30316Orientation.signs 4 0xb49898b454bab498) = box30316_9_gram3_run0 :=
  box30316_9_gram3_run0_eq

private def box30316_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_9_gram3_run0 0 0 9 10 (162097764214511) false).map Grid.toRows)
private def box30316_9_gram3_left : Option (Grid 12) := box30316_9_gram3_leftRows.map Grid.ofRows
private theorem box30316_9_gram3_left_eq : splitChild? row30316Orientation.signs box30316_9_gram3_run0 0 0 9 10 (162097764214511) false = box30316_9_gram3_left := by decide +kernel

private def box30316_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_9_gram3_run0 0 0 9 10 (162097764214511) true).map Grid.toRows)
private def box30316_9_gram3_right : Option (Grid 12) := box30316_9_gram3_rightRows.map Grid.ofRows
private theorem box30316_9_gram3_right_eq : splitChild? row30316Orientation.signs box30316_9_gram3_run0 0 0 9 10 (162097764214511) true = box30316_9_gram3_right := by decide +kernel

private def box30316_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_9_gram3_left.bind (run row30316Orientation.signs 32 0xb1a23120321021baa2937293b2a142513120321031ba21baa293a392321031ba21ba93a7b1a4a293a39264a1b2a13120321061ba31ba21ba93a7a697a19598b4))).map Grid.toRows)
private def box30316_9_gram4_run0 : Option (Grid 12) := box30316_9_gram4_run0Rows.map Grid.ofRows
private theorem box30316_9_gram4_run0_eq : (box30316_9_gram3_left.bind (run row30316Orientation.signs 32 0xb1a23120321021baa2937293b2a142513120321031ba21baa293a392321031ba21ba93a7b1a4a293a39264a1b2a13120321061ba31ba21ba93a7a697a19598b4)) = box30316_9_gram4_run0 := by decide +kernel

private theorem box30316_9_gram4_run : box30316_9_gram3_left.bind (run row30316Orientation.signs 32 0xb1a23120321021baa2937293b2a142513120321031ba21baa293a392321031ba21ba93a7b1a4a293a39264a1b2a13120321061ba31ba21ba93a7a697a19598b4) = box30316_9_gram4_run0 :=
  box30316_9_gram4_run0_eq

private def box30316_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_9_gram4_run0 0 0 9 10 (141388174534519) false).map Grid.toRows)
private def box30316_9_gram4_left : Option (Grid 12) := box30316_9_gram4_leftRows.map Grid.ofRows
private theorem box30316_9_gram4_left_eq : splitChild? row30316Orientation.signs box30316_9_gram4_run0 0 0 9 10 (141388174534519) false = box30316_9_gram4_left := by decide +kernel

private def box30316_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_9_gram4_run0 0 0 9 10 (141388174534519) true).map Grid.toRows)
private def box30316_9_gram4_right : Option (Grid 12) := box30316_9_gram4_rightRows.map Grid.ofRows
private theorem box30316_9_gram4_right_eq : splitChild? row30316Orientation.signs box30316_9_gram4_run0 0 0 9 10 (141388174534519) true = box30316_9_gram4_right := by decide +kernel

private def box30316_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_9_gram4_left.bind (run row30316Orientation.signs 32 0x615265b1b561612061b5b165b1a4b593536260a1a02121306120321031ba21ba93a753a7639761b5a195b1a4a0b3a293a073b1a291a2a392b062b03270326032b2a13120321061ba31ba21ba75a963a993a796a592a5a195a29391a2a392))).map Grid.toRows)
private def box30316_9_gram5_run0 : Option (Grid 12) := box30316_9_gram5_run0Rows.map Grid.ofRows
private theorem box30316_9_gram5_run0_eq : (box30316_9_gram4_left.bind (run row30316Orientation.signs 32 0x615265b1b561612061b5b165b1a4b593536260a1a02121306120321031ba21ba93a753a7639761b5a195b1a4a0b3a293a073b1a291a2a392b062b03270326032b2a13120321061ba31ba21ba75a963a993a796a592a5a195a29391a2a392)) = box30316_9_gram5_run0 := by decide +kernel

private def box30316_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_9_gram5_run0.bind (run row30316Orientation.signs 15 0x615265b1b561612061b5b165b1a4b593536260a1a02121306120321031ba))).map Grid.toRows)
private def box30316_9_gram5_run32 : Option (Grid 12) := box30316_9_gram5_run32Rows.map Grid.ofRows
private theorem box30316_9_gram5_run32_eq : (box30316_9_gram5_run0.bind (run row30316Orientation.signs 15 0x615265b1b561612061b5b165b1a4b593536260a1a02121306120321031ba)) = box30316_9_gram5_run32 := by decide +kernel

private theorem box30316_9_gram5_run : box30316_9_gram4_left.bind (run row30316Orientation.signs 47 0x615265b1b561612061b5b165b1a4b593536260a1a02121306120321031ba21ba93a753a7639761b5a195b1a4a0b3a293a073b1a291a2a392b062b03270326032b2a13120321061ba31ba21ba75a963a993a796a592a5a195a29391a2a392) = box30316_9_gram5_run32 :=
  run_from_eq row30316Orientation.signs 32 15 0x615265b1b561612061b5b165b1a4b593536260a1a02121306120321031ba21ba93a753a7639761b5a195b1a4a0b3a293a073b1a291a2a392b062b03270326032b2a13120321061ba31ba21ba75a963a993a796a592a5a195a29391a2a392 box30316_9_gram5_run0_eq (box30316_9_gram5_run32_eq)

def box30316_9_gram5 : Tree 12 := .close 47 0x615265b1b561612061b5b165b1a4b593536260a1a02121306120321031ba21ba93a753a7639761b5a195b1a4a0b3a293a073b1a291a2a392b062b03270326032b2a13120321061ba31ba21ba75a963a993a796a592a5a195a29391a2a392
private theorem box30316_9_gram5_checked : box30316_9_gram5.checkToFrom row30316Orientation.signs (fun _ => false) box30316_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box30316_9_gram5_run (by decide +kernel)

private def box30316_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_9_gram4_right.bind (run row30316Orientation.signs 32 0xb32131b0b1302130b310321031ba21bab1a4b0a4a0b3a073a392b0624062b03270326032b2a142a1403121303120321064ba63ba42ba31ba21ba4398a697a19591a4a293a392))).map Grid.toRows)
private def box30316_9_gram6_run0 : Option (Grid 12) := box30316_9_gram6_run0Rows.map Grid.ofRows
private theorem box30316_9_gram6_run0_eq : (box30316_9_gram4_right.bind (run row30316Orientation.signs 32 0xb32131b0b1302130b310321031ba21bab1a4b0a4a0b3a073a392b0624062b03270326032b2a142a1403121303120321064ba63ba42ba31ba21ba4398a697a19591a4a293a392)) = box30316_9_gram6_run0 := by decide +kernel

private def box30316_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_9_gram6_run0.bind (run row30316Orientation.signs 3 0xb32131b0b130))).map Grid.toRows)
private def box30316_9_gram6_run32 : Option (Grid 12) := box30316_9_gram6_run32Rows.map Grid.ofRows
private theorem box30316_9_gram6_run32_eq : (box30316_9_gram6_run0.bind (run row30316Orientation.signs 3 0xb32131b0b130)) = box30316_9_gram6_run32 := by decide +kernel

private theorem box30316_9_gram6_run : box30316_9_gram4_right.bind (run row30316Orientation.signs 35 0xb32131b0b1302130b310321031ba21bab1a4b0a4a0b3a073a392b0624062b03270326032b2a142a1403121303120321064ba63ba42ba31ba21ba4398a697a19591a4a293a392) = box30316_9_gram6_run32 :=
  run_from_eq row30316Orientation.signs 32 3 0xb32131b0b1302130b310321031ba21bab1a4b0a4a0b3a073a392b0624062b03270326032b2a142a1403121303120321064ba63ba42ba31ba21ba4398a697a19591a4a293a392 box30316_9_gram6_run0_eq (box30316_9_gram6_run32_eq)

def box30316_9_gram6 : Tree 12 := .close 35 0xb32131b0b1302130b310321031ba21bab1a4b0a4a0b3a073a392b0624062b03270326032b2a142a1403121303120321064ba63ba42ba31ba21ba4398a697a19591a4a293a392
private theorem box30316_9_gram6_checked : box30316_9_gram6.checkToFrom row30316Orientation.signs (fun _ => false) box30316_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box30316_9_gram6_run (by decide +kernel)

def box30316_9_gram4 : Tree 12 := .split 32 0xb1a23120321021baa2937293b2a142513120321031ba21baa293a392321031ba21ba93a7b1a4a293a39264a1b2a13120321061ba31ba21ba93a7a697a19598b4 9 10 (141388174534519) box30316_9_gram5 box30316_9_gram6
private theorem box30316_9_gram4_checked : box30316_9_gram4.checkToFrom row30316Orientation.signs (fun _ => false) box30316_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box30316_9_gram4_run box30316_9_gram4_left_eq box30316_9_gram4_right_eq box30316_9_gram5_checked box30316_9_gram6_checked

private def box30316_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_9_gram3_right.bind (run row30316Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30316_9_gram7_run0 : Option (Grid 12) := box30316_9_gram7_run0Rows.map Grid.ofRows
private theorem box30316_9_gram7_run0_eq : (box30316_9_gram3_right.bind (run row30316Orientation.signs 1 0xa098)) = box30316_9_gram7_run0 := by decide +kernel

private theorem box30316_9_gram7_run : box30316_9_gram3_right.bind (run row30316Orientation.signs 1 0xa098) = box30316_9_gram7_run0 :=
  box30316_9_gram7_run0_eq

def box30316_9_gram7 : Tree 12 := .close 1 0xa098
private theorem box30316_9_gram7_checked : box30316_9_gram7.checkToFrom row30316Orientation.signs (fun _ => false) box30316_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box30316_9_gram7_run (by decide +kernel)

def box30316_9_gram3 : Tree 12 := .split 4 0xb49898b454bab498 9 10 (162097764214511) box30316_9_gram4 box30316_9_gram7
private theorem box30316_9_gram3_checked : box30316_9_gram3.checkToFrom row30316Orientation.signs (fun _ => false) box30316_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box30316_9_gram3_run box30316_9_gram3_left_eq box30316_9_gram3_right_eq box30316_9_gram4_checked box30316_9_gram7_checked

private def box30316_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_9_gram2_right.bind (run row30316Orientation.signs 32 0x31ba21bab4a953a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21bab4a953a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195b265b1a4b593b1a291a2a293a983b2a1321031ba21ba53a993a7a195b265b593a293a98391a2b2a1321021bab4a953a993a7b265b593a293a983b1a2b2a1321031ba21ba53a993a7b265b1a4b593a293a983b2a13120321021bab4a953a993a7a293a98393a7a983b2a13120321053ba61ba31baa398539893a7a697a195a983))).map Grid.toRows)
private def box30316_9_gram8_run0 : Option (Grid 12) := box30316_9_gram8_run0Rows.map Grid.ofRows
private theorem box30316_9_gram8_run0_eq : (box30316_9_gram2_right.bind (run row30316Orientation.signs 32 0x31ba21bab4a953a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21bab4a953a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195b265b1a4b593b1a291a2a293a983b2a1321031ba21ba53a993a7a195b265b593a293a98391a2b2a1321021bab4a953a993a7b265b593a293a983b1a2b2a1321031ba21ba53a993a7b265b1a4b593a293a983b2a13120321021bab4a953a993a7a293a98393a7a983b2a13120321053ba61ba31baa398539893a7a697a195a983)) = box30316_9_gram8_run0 := by decide +kernel

private def box30316_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_9_gram8_run0.bind (run row30316Orientation.signs 32 0x31ba21bab4a953a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21bab4a953a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195b265b1a4b593b1a291a2a293a983b2a1321031ba21ba53a993a7a195b265b593a293a98391a2b2a1321021bab4a953a993a7b265b593a293a983b1a2b2a13210))).map Grid.toRows)
private def box30316_9_gram8_run32 : Option (Grid 12) := box30316_9_gram8_run32Rows.map Grid.ofRows
private theorem box30316_9_gram8_run32_eq : (box30316_9_gram8_run0.bind (run row30316Orientation.signs 32 0x31ba21bab4a953a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21bab4a953a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195b265b1a4b593b1a291a2a293a983b2a1321031ba21ba53a993a7a195b265b593a293a98391a2b2a1321021bab4a953a993a7b265b593a293a983b1a2b2a13210)) = box30316_9_gram8_run32 := by decide +kernel

private def box30316_9_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_9_gram8_run32.bind (run row30316Orientation.signs 32 0x31ba21bab4a953a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21bab4a953a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195))).map Grid.toRows)
private def box30316_9_gram8_run64 : Option (Grid 12) := box30316_9_gram8_run64Rows.map Grid.ofRows
private theorem box30316_9_gram8_run64_eq : (box30316_9_gram8_run32.bind (run row30316Orientation.signs 32 0x31ba21bab4a953a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21bab4a953a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195)) = box30316_9_gram8_run64 := by decide +kernel

private def box30316_9_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_9_gram8_run64.bind (run row30316Orientation.signs 27 0x31ba21bab4a953a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195b265b1a4b593a293a98391a2b2a13210))).map Grid.toRows)
private def box30316_9_gram8_run96 : Option (Grid 12) := box30316_9_gram8_run96Rows.map Grid.ofRows
private theorem box30316_9_gram8_run96_eq : (box30316_9_gram8_run64.bind (run row30316Orientation.signs 27 0x31ba21bab4a953a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195b265b1a4b593a293a98391a2b2a13210)) = box30316_9_gram8_run96 := by decide +kernel

private theorem box30316_9_gram8_run : box30316_9_gram2_right.bind (run row30316Orientation.signs 123 0x31ba21bab4a953a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21bab4a953a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195b265b1a4b593b1a291a2a293a983b2a1321031ba21ba53a993a7a195b265b593a293a98391a2b2a1321021bab4a953a993a7b265b593a293a983b1a2b2a1321031ba21ba53a993a7b265b1a4b593a293a983b2a13120321021bab4a953a993a7a293a98393a7a983b2a13120321053ba61ba31baa398539893a7a697a195a983) = box30316_9_gram8_run96 :=
  run_from_eq row30316Orientation.signs 32 91 0x31ba21bab4a953a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21bab4a953a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195b265b1a4b593b1a291a2a293a983b2a1321031ba21ba53a993a7a195b265b593a293a98391a2b2a1321021bab4a953a993a7b265b593a293a983b1a2b2a1321031ba21ba53a993a7b265b1a4b593a293a983b2a13120321021bab4a953a993a7a293a98393a7a983b2a13120321053ba61ba31baa398539893a7a697a195a983 box30316_9_gram8_run0_eq (run_from_eq row30316Orientation.signs 32 59 0x31ba21bab4a953a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21bab4a953a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195b265b1a4b593b1a291a2a293a983b2a1321031ba21ba53a993a7a195b265b593a293a98391a2b2a1321021bab4a953a993a7b265b593a293a983b1a2b2a13210 box30316_9_gram8_run32_eq (run_from_eq row30316Orientation.signs 32 27 0x31ba21bab4a953a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21bab4a953a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195 box30316_9_gram8_run64_eq (box30316_9_gram8_run96_eq)))

private def box30316_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_9_gram8_run96 0 0 8 9 (101720513084222) false).map Grid.toRows)
private def box30316_9_gram8_left : Option (Grid 12) := box30316_9_gram8_leftRows.map Grid.ofRows
private theorem box30316_9_gram8_left_eq : splitChild? row30316Orientation.signs box30316_9_gram8_run96 0 0 8 9 (101720513084222) false = box30316_9_gram8_left := by decide +kernel

private def box30316_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_9_gram8_run96 0 0 8 9 (101720513084222) true).map Grid.toRows)
private def box30316_9_gram8_right : Option (Grid 12) := box30316_9_gram8_rightRows.map Grid.ofRows
private theorem box30316_9_gram8_right_eq : splitChild? row30316Orientation.signs box30316_9_gram8_run96 0 0 8 9 (101720513084222) true = box30316_9_gram8_right := by decide +kernel

private def box30316_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_9_gram8_left.bind (run row30316Orientation.signs 32 0xb65161a061b5a195b1659154a0b3b593b0a1546153206120b05250b160a1a0615041612040a6a0b160a154a6a195b165b1a4a0b391a2b062b03264a160a16120321054ba31ba21baa195b1a4a0b3b593b293a29391a2b06260a16120321031ba21ba93a761b5a195b265b1a4a0b3b593b293a293a983a07391a2b062b03270326032b2a1321031ba21ba64b953a9b498b398539893a7639796a5a195b265b1a4b593a2937293a98391a2b2a131203210))).map Grid.toRows)
private def box30316_9_gram9_run0 : Option (Grid 12) := box30316_9_gram9_run0Rows.map Grid.ofRows
private theorem box30316_9_gram9_run0_eq : (box30316_9_gram8_left.bind (run row30316Orientation.signs 32 0xb65161a061b5a195b1659154a0b3b593b0a1546153206120b05250b160a1a0615041612040a6a0b160a154a6a195b165b1a4a0b391a2b062b03264a160a16120321054ba31ba21baa195b1a4a0b3b593b293a29391a2b06260a16120321031ba21ba93a761b5a195b265b1a4a0b3b593b293a293a983a07391a2b062b03270326032b2a1321031ba21ba64b953a9b498b398539893a7639796a5a195b265b1a4b593a2937293a98391a2b2a131203210)) = box30316_9_gram9_run0 := by decide +kernel

private def box30316_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_9_gram9_run0.bind (run row30316Orientation.signs 32 0xb65161a061b5a195b1659154a0b3b593b0a1546153206120b05250b160a1a0615041612040a6a0b160a154a6a195b165b1a4a0b391a2b062b03264a160a16120321054ba31ba21baa195b1a4a0b3b593b293a29391a2b06260a16120321031ba21ba93a761b5a195b265b1a4a0b3b593))).map Grid.toRows)
private def box30316_9_gram9_run32 : Option (Grid 12) := box30316_9_gram9_run32Rows.map Grid.ofRows
private theorem box30316_9_gram9_run32_eq : (box30316_9_gram9_run0.bind (run row30316Orientation.signs 32 0xb65161a061b5a195b1659154a0b3b593b0a1546153206120b05250b160a1a0615041612040a6a0b160a154a6a195b165b1a4a0b391a2b062b03264a160a16120321054ba31ba21baa195b1a4a0b3b593b293a29391a2b06260a16120321031ba21ba93a761b5a195b265b1a4a0b3b593)) = box30316_9_gram9_run32 := by decide +kernel

private def box30316_9_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_9_gram9_run32.bind (run row30316Orientation.signs 24 0xb65161a061b5a195b1659154a0b3b593b0a1546153206120b05250b160a1a0615041612040a6a0b160a154a6a195b165))).map Grid.toRows)
private def box30316_9_gram9_run64 : Option (Grid 12) := box30316_9_gram9_run64Rows.map Grid.ofRows
private theorem box30316_9_gram9_run64_eq : (box30316_9_gram9_run32.bind (run row30316Orientation.signs 24 0xb65161a061b5a195b1659154a0b3b593b0a1546153206120b05250b160a1a0615041612040a6a0b160a154a6a195b165)) = box30316_9_gram9_run64 := by decide +kernel

private theorem box30316_9_gram9_run : box30316_9_gram8_left.bind (run row30316Orientation.signs 88 0xb65161a061b5a195b1659154a0b3b593b0a1546153206120b05250b160a1a0615041612040a6a0b160a154a6a195b165b1a4a0b391a2b062b03264a160a16120321054ba31ba21baa195b1a4a0b3b593b293a29391a2b06260a16120321031ba21ba93a761b5a195b265b1a4a0b3b593b293a293a983a07391a2b062b03270326032b2a1321031ba21ba64b953a9b498b398539893a7639796a5a195b265b1a4b593a2937293a98391a2b2a131203210) = box30316_9_gram9_run64 :=
  run_from_eq row30316Orientation.signs 32 56 0xb65161a061b5a195b1659154a0b3b593b0a1546153206120b05250b160a1a0615041612040a6a0b160a154a6a195b165b1a4a0b391a2b062b03264a160a16120321054ba31ba21baa195b1a4a0b3b593b293a29391a2b06260a16120321031ba21ba93a761b5a195b265b1a4a0b3b593b293a293a983a07391a2b062b03270326032b2a1321031ba21ba64b953a9b498b398539893a7639796a5a195b265b1a4b593a2937293a98391a2b2a131203210 box30316_9_gram9_run0_eq (run_from_eq row30316Orientation.signs 32 24 0xb65161a061b5a195b1659154a0b3b593b0a1546153206120b05250b160a1a0615041612040a6a0b160a154a6a195b165b1a4a0b391a2b062b03264a160a16120321054ba31ba21baa195b1a4a0b3b593b293a29391a2b06260a16120321031ba21ba93a761b5a195b265b1a4a0b3b593 box30316_9_gram9_run32_eq (box30316_9_gram9_run64_eq))

def box30316_9_gram9 : Tree 12 := .close 88 0xb65161a061b5a195b1659154a0b3b593b0a1546153206120b05250b160a1a0615041612040a6a0b160a154a6a195b165b1a4a0b391a2b062b03264a160a16120321054ba31ba21baa195b1a4a0b3b593b293a29391a2b06260a16120321031ba21ba93a761b5a195b265b1a4a0b3b593b293a293a983a07391a2b062b03270326032b2a1321031ba21ba64b953a9b498b398539893a7639796a5a195b265b1a4b593a2937293a98391a2b2a131203210
private theorem box30316_9_gram9_checked : box30316_9_gram9.checkToFrom row30316Orientation.signs (fun _ => false) box30316_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box30316_9_gram9_run (by decide +kernel)

private def box30316_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_9_gram8_right.bind (run row30316Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30316_9_gram10_run0 : Option (Grid 12) := box30316_9_gram10_run0Rows.map Grid.ofRows
private theorem box30316_9_gram10_run0_eq : (box30316_9_gram8_right.bind (run row30316Orientation.signs 1 0xa098)) = box30316_9_gram10_run0 := by decide +kernel

private theorem box30316_9_gram10_run : box30316_9_gram8_right.bind (run row30316Orientation.signs 1 0xa098) = box30316_9_gram10_run0 :=
  box30316_9_gram10_run0_eq

def box30316_9_gram10 : Tree 12 := .close 1 0xa098
private theorem box30316_9_gram10_checked : box30316_9_gram10.checkToFrom row30316Orientation.signs (fun _ => false) box30316_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box30316_9_gram10_run (by decide +kernel)

def box30316_9_gram8 : Tree 12 := .split 123 0x31ba21bab4a953a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21bab4a953a993a7a195b265b1a4b593a293a98391a2b2a1321031ba21ba53a993a7a195b265b1a4b593b1a291a2a293a983b2a1321031ba21ba53a993a7a195b265b593a293a98391a2b2a1321021bab4a953a993a7b265b593a293a983b1a2b2a1321031ba21ba53a993a7b265b1a4b593a293a983b2a13120321021bab4a953a993a7a293a98393a7a983b2a13120321053ba61ba31baa398539893a7a697a195a983 8 9 (101720513084222) box30316_9_gram9 box30316_9_gram10
private theorem box30316_9_gram8_checked : box30316_9_gram8.checkToFrom row30316Orientation.signs (fun _ => false) box30316_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box30316_9_gram8_run box30316_9_gram8_left_eq box30316_9_gram8_right_eq box30316_9_gram9_checked box30316_9_gram10_checked

def box30316_9_gram2 : Tree 12 := .split 11 0x53b1b1a2b2a131ba21bab1a4b19496bab4a998a491a4 8 9 (75586144343453) box30316_9_gram3 box30316_9_gram8
private theorem box30316_9_gram2_checked : box30316_9_gram2.checkToFrom row30316Orientation.signs (fun _ => false) box30316_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box30316_9_gram2_run box30316_9_gram2_left_eq box30316_9_gram2_right_eq box30316_9_gram3_checked box30316_9_gram8_checked

def box30316_9_gram0 : Tree 12 := .split 19 0xa3b8b4a885a686b5ba65b265a265a97265ba85a686b5ba6565ba85a686b5ba6565ba61a5ba65 9 10 (120678584854528) box30316_9_gram1 box30316_9_gram2
private theorem box30316_9_gram0_checked : box30316_9_gram0.checkToFrom row30316Orientation.signs (fun _ => false) box30316_9_start = true :=
  Tree.checkToFrom_split_eq box30316_9_gram0_run box30316_9_gram0_left_eq box30316_9_gram0_right_eq box30316_9_gram1_checked box30316_9_gram2_checked

def box30316_9 : CoherenceTree 12 := .box box30316_9_gram0

theorem box30316_9_checked : box30316_9.withAngles row30316Pattern row30316Orientation.signs row30316Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30316Pattern) (s := row30316Orientation.signs) (cuts := row30316Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box30316_9_gram0)
    box30316_9_start_eq box30316_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box09.Bounds

/-! # Gram checks for row 5674 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram3_left.bind (run row5674Orientation.signs 2 0x74989874))).map Grid.toRows)
private def box5674_9_gram4_run0 : Option (Grid 12) := box5674_9_gram4_run0Rows.map Grid.ofRows
private theorem box5674_9_gram4_run0_eq : (box5674_9_gram3_left.bind (run row5674Orientation.signs 2 0x74989874)) = box5674_9_gram4_run0 := by decide +kernel

private theorem box5674_9_gram4_run : box5674_9_gram3_left.bind (run row5674Orientation.signs 2 0x74989874) = box5674_9_gram4_run0 :=
  box5674_9_gram4_run0_eq

private def box5674_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram4_run0 0 0 1 9 (65390315839521) false).map Grid.toRows)
private def box5674_9_gram4_left : Option (Grid 12) := box5674_9_gram4_leftRows.map Grid.ofRows
private theorem box5674_9_gram4_left_eq : splitChild? row5674Orientation.signs box5674_9_gram4_run0 0 0 1 9 (65390315839521) false = box5674_9_gram4_left := by decide +kernel

private def box5674_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram4_run0 0 0 1 9 (65390315839521) true).map Grid.toRows)
private def box5674_9_gram4_right : Option (Grid 12) := box5674_9_gram4_rightRows.map Grid.ofRows
private theorem box5674_9_gram4_right_eq : splitChild? row5674Orientation.signs box5674_9_gram4_run0 0 0 1 9 (65390315839521) true = box5674_9_gram4_right := by decide +kernel

private def box5674_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram4_left.bind (run row5674Orientation.signs 8 0x819498747498987474989874749898747231749871949874))).map Grid.toRows)
private def box5674_9_gram5_run0 : Option (Grid 12) := box5674_9_gram5_run0Rows.map Grid.ofRows
private theorem box5674_9_gram5_run0_eq : (box5674_9_gram4_left.bind (run row5674Orientation.signs 8 0x819498747498987474989874749898747231749871949874)) = box5674_9_gram5_run0 := by decide +kernel

private def box5674_9_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram5_run0.bind (run row5674Orientation.signs 4 0x8194987474989874))).map Grid.toRows)
private def box5674_9_gram5_run8 : Option (Grid 12) := box5674_9_gram5_run8Rows.map Grid.ofRows
private theorem box5674_9_gram5_run8_eq : (box5674_9_gram5_run0.bind (run row5674Orientation.signs 4 0x8194987474989874)) = box5674_9_gram5_run8 := by decide +kernel

private theorem box5674_9_gram5_run : box5674_9_gram4_left.bind (run row5674Orientation.signs 12 0x819498747498987474989874749898747231749871949874) = box5674_9_gram5_run8 :=
  run_from_eq row5674Orientation.signs 8 4 0x819498747498987474989874749898747231749871949874 box5674_9_gram5_run0_eq (box5674_9_gram5_run8_eq)

private def box5674_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram5_run8 0 0 3 9 (-168056585588213) false).map Grid.toRows)
private def box5674_9_gram5_left : Option (Grid 12) := box5674_9_gram5_leftRows.map Grid.ofRows
private theorem box5674_9_gram5_left_eq : splitChild? row5674Orientation.signs box5674_9_gram5_run8 0 0 3 9 (-168056585588213) false = box5674_9_gram5_left := by decide +kernel

private def box5674_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram5_run8 0 0 3 9 (-168056585588213) true).map Grid.toRows)
private def box5674_9_gram5_right : Option (Grid 12) := box5674_9_gram5_rightRows.map Grid.ofRows
private theorem box5674_9_gram5_right_eq : splitChild? row5674Orientation.signs box5674_9_gram5_run8 0 0 3 9 (-168056585588213) true = box5674_9_gram5_right := by decide +kernel

private def box5674_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram5_left.bind (run row5674Orientation.signs 1 0x7394))).map Grid.toRows)
private def box5674_9_gram6_run0 : Option (Grid 12) := box5674_9_gram6_run0Rows.map Grid.ofRows
private theorem box5674_9_gram6_run0_eq : (box5674_9_gram5_left.bind (run row5674Orientation.signs 1 0x7394)) = box5674_9_gram6_run0 := by decide +kernel

private theorem box5674_9_gram6_run : box5674_9_gram5_left.bind (run row5674Orientation.signs 1 0x7394) = box5674_9_gram6_run0 :=
  box5674_9_gram6_run0_eq

def box5674_9_gram6 : Tree 12 := .close 1 0x7394
private theorem box5674_9_gram6_checked : box5674_9_gram6.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram6_run (by decide +kernel)

private def box5674_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram5_right.bind (run row5674Orientation.signs 8 0xb498a295b93295b88297b2939063b932))).map Grid.toRows)
private def box5674_9_gram7_run0 : Option (Grid 12) := box5674_9_gram7_run0Rows.map Grid.ofRows
private theorem box5674_9_gram7_run0_eq : (box5674_9_gram5_right.bind (run row5674Orientation.signs 8 0xb498a295b93295b88297b2939063b932)) = box5674_9_gram7_run0 := by decide +kernel

private theorem box5674_9_gram7_run : box5674_9_gram5_right.bind (run row5674Orientation.signs 8 0xb498a295b93295b88297b2939063b932) = box5674_9_gram7_run0 :=
  box5674_9_gram7_run0_eq

private def box5674_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram7_run0 0 0 7 9 (-184461637789601) false).map Grid.toRows)
private def box5674_9_gram7_left : Option (Grid 12) := box5674_9_gram7_leftRows.map Grid.ofRows
private theorem box5674_9_gram7_left_eq : splitChild? row5674Orientation.signs box5674_9_gram7_run0 0 0 7 9 (-184461637789601) false = box5674_9_gram7_left := by decide +kernel

private def box5674_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram7_run0 0 0 7 9 (-184461637789601) true).map Grid.toRows)
private def box5674_9_gram7_right : Option (Grid 12) := box5674_9_gram7_rightRows.map Grid.ofRows
private theorem box5674_9_gram7_right_eq : splitChild? row5674Orientation.signs box5674_9_gram7_run0 0 0 7 9 (-184461637789601) true = box5674_9_gram7_right := by decide +kernel

private def box5674_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram7_left.bind (run row5674Orientation.signs 1 0x9074))).map Grid.toRows)
private def box5674_9_gram8_run0 : Option (Grid 12) := box5674_9_gram8_run0Rows.map Grid.ofRows
private theorem box5674_9_gram8_run0_eq : (box5674_9_gram7_left.bind (run row5674Orientation.signs 1 0x9074)) = box5674_9_gram8_run0 := by decide +kernel

private theorem box5674_9_gram8_run : box5674_9_gram7_left.bind (run row5674Orientation.signs 1 0x9074) = box5674_9_gram8_run0 :=
  box5674_9_gram8_run0_eq

def box5674_9_gram8 : Tree 12 := .close 1 0x9074
private theorem box5674_9_gram8_checked : box5674_9_gram8.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram8_run (by decide +kernel)

private def box5674_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram7_right.bind (run row5674Orientation.signs 3 0xa397b396b184))).map Grid.toRows)
private def box5674_9_gram9_run0 : Option (Grid 12) := box5674_9_gram9_run0Rows.map Grid.ofRows
private theorem box5674_9_gram9_run0_eq : (box5674_9_gram7_right.bind (run row5674Orientation.signs 3 0xa397b396b184)) = box5674_9_gram9_run0 := by decide +kernel

private theorem box5674_9_gram9_run : box5674_9_gram7_right.bind (run row5674Orientation.signs 3 0xa397b396b184) = box5674_9_gram9_run0 :=
  box5674_9_gram9_run0_eq

private def box5674_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram9_run0 0 0 1 9 (44353861350717) false).map Grid.toRows)
private def box5674_9_gram9_left : Option (Grid 12) := box5674_9_gram9_leftRows.map Grid.ofRows
private theorem box5674_9_gram9_left_eq : splitChild? row5674Orientation.signs box5674_9_gram9_run0 0 0 1 9 (44353861350717) false = box5674_9_gram9_left := by decide +kernel

private def box5674_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram9_run0 0 0 1 9 (44353861350717) true).map Grid.toRows)
private def box5674_9_gram9_right : Option (Grid 12) := box5674_9_gram9_rightRows.map Grid.ofRows
private theorem box5674_9_gram9_right_eq : splitChild? row5674Orientation.signs box5674_9_gram9_run0 0 0 1 9 (44353861350717) true = box5674_9_gram9_right := by decide +kernel

private def box5674_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram9_left.bind (run row5674Orientation.signs 8 0x30b1b031b198b396b162b062b932b291b961b986b18486919870b4988194b932809198708092b1628091804182b68194b2a3ba93b9328691b291829140919261))).map Grid.toRows)
private def box5674_9_gram10_run0 : Option (Grid 12) := box5674_9_gram10_run0Rows.map Grid.ofRows
private theorem box5674_9_gram10_run0_eq : (box5674_9_gram9_left.bind (run row5674Orientation.signs 8 0x30b1b031b198b396b162b062b932b291b961b986b18486919870b4988194b932809198708092b1628091804182b68194b2a3ba93b9328691b291829140919261)) = box5674_9_gram10_run0 := by decide +kernel

private def box5674_9_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram10_run0.bind (run row5674Orientation.signs 8 0x30b1b031b198b396b162b062b932b291b961b986b18486919870b4988194b932809198708092b1628091804182b68194))).map Grid.toRows)
private def box5674_9_gram10_run8 : Option (Grid 12) := box5674_9_gram10_run8Rows.map Grid.ofRows
private theorem box5674_9_gram10_run8_eq : (box5674_9_gram10_run0.bind (run row5674Orientation.signs 8 0x30b1b031b198b396b162b062b932b291b961b986b18486919870b4988194b932809198708092b1628091804182b68194)) = box5674_9_gram10_run8 := by decide +kernel

private def box5674_9_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram10_run8.bind (run row5674Orientation.signs 8 0x30b1b031b198b396b162b062b932b291b961b986b18486919870b4988194b932))).map Grid.toRows)
private def box5674_9_gram10_run16 : Option (Grid 12) := box5674_9_gram10_run16Rows.map Grid.ofRows
private theorem box5674_9_gram10_run16_eq : (box5674_9_gram10_run8.bind (run row5674Orientation.signs 8 0x30b1b031b198b396b162b062b932b291b961b986b18486919870b4988194b932)) = box5674_9_gram10_run16 := by decide +kernel

private def box5674_9_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram10_run16.bind (run row5674Orientation.signs 8 0x30b1b031b198b396b162b062b932b291))).map Grid.toRows)
private def box5674_9_gram10_run24 : Option (Grid 12) := box5674_9_gram10_run24Rows.map Grid.ofRows
private theorem box5674_9_gram10_run24_eq : (box5674_9_gram10_run16.bind (run row5674Orientation.signs 8 0x30b1b031b198b396b162b062b932b291)) = box5674_9_gram10_run24 := by decide +kernel

private theorem box5674_9_gram10_run : box5674_9_gram9_left.bind (run row5674Orientation.signs 32 0x30b1b031b198b396b162b062b932b291b961b986b18486919870b4988194b932809198708092b1628091804182b68194b2a3ba93b9328691b291829140919261) = box5674_9_gram10_run24 :=
  run_from_eq row5674Orientation.signs 8 24 0x30b1b031b198b396b162b062b932b291b961b986b18486919870b4988194b932809198708092b1628091804182b68194b2a3ba93b9328691b291829140919261 box5674_9_gram10_run0_eq (run_from_eq row5674Orientation.signs 8 16 0x30b1b031b198b396b162b062b932b291b961b986b18486919870b4988194b932809198708092b1628091804182b68194 box5674_9_gram10_run8_eq (run_from_eq row5674Orientation.signs 8 8 0x30b1b031b198b396b162b062b932b291b961b986b18486919870b4988194b932 box5674_9_gram10_run16_eq (box5674_9_gram10_run24_eq)))

def box5674_9_gram10 : Tree 12 := .close 32 0x30b1b031b198b396b162b062b932b291b961b986b18486919870b4988194b932809198708092b1628091804182b68194b2a3ba93b9328691b291829140919261
private theorem box5674_9_gram10_checked : box5674_9_gram10.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram10_run (by decide +kernel)

private def box5674_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram9_right.bind (run row5674Orientation.signs 8 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91a295b184a2b3a1b3b2a395a2b162a132ba91b498b396a2b3a1b3b932ba91b184b2a3a132b498b396ba91a291a295b184a1b3b162b932a132a291403195b8b498b396a1b3b2a3ba93a193b162b9324391b291))).map Grid.toRows)
private def box5674_9_gram11_run0 : Option (Grid 12) := box5674_9_gram11_run0Rows.map Grid.ofRows
private theorem box5674_9_gram11_run0_eq : (box5674_9_gram9_right.bind (run row5674Orientation.signs 8 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91a295b184a2b3a1b3b2a395a2b162a132ba91b498b396a2b3a1b3b932ba91b184b2a3a132b498b396ba91a291a295b184a1b3b162b932a132a291403195b8b498b396a1b3b2a3ba93a193b162b9324391b291)) = box5674_9_gram11_run0 := by decide +kernel

private def box5674_9_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram11_run0.bind (run row5674Orientation.signs 8 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91a295b184a2b3a1b3b2a395a2b162a132ba91b498b396a2b3a1b3b932ba91b184b2a3a132b498b396ba91a291a295b184a1b3b162b932a132a291403195b8b498b396))).map Grid.toRows)
private def box5674_9_gram11_run8 : Option (Grid 12) := box5674_9_gram11_run8Rows.map Grid.ofRows
private theorem box5674_9_gram11_run8_eq : (box5674_9_gram11_run0.bind (run row5674Orientation.signs 8 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91a295b184a2b3a1b3b2a395a2b162a132ba91b498b396a2b3a1b3b932ba91b184b2a3a132b498b396ba91a291a295b184a1b3b162b932a132a291403195b8b498b396)) = box5674_9_gram11_run8 := by decide +kernel

private def box5674_9_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram11_run8.bind (run row5674Orientation.signs 8 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91a295b184a2b3a1b3b2a395a2b162a132ba91b498b396a2b3a1b3b932ba91b184b2a3a132b498b396ba91a291a295b184a1b3))).map Grid.toRows)
private def box5674_9_gram11_run16 : Option (Grid 12) := box5674_9_gram11_run16Rows.map Grid.ofRows
private theorem box5674_9_gram11_run16_eq : (box5674_9_gram11_run8.bind (run row5674Orientation.signs 8 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91a295b184a2b3a1b3b2a395a2b162a132ba91b498b396a2b3a1b3b932ba91b184b2a3a132b498b396ba91a291a295b184a1b3)) = box5674_9_gram11_run16 := by decide +kernel

private def box5674_9_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram11_run16.bind (run row5674Orientation.signs 8 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91a295b184a2b3a1b3b2a395a2b162a132ba91b498b396a2b3a1b3b932ba91b184b2a3))).map Grid.toRows)
private def box5674_9_gram11_run24 : Option (Grid 12) := box5674_9_gram11_run24Rows.map Grid.ofRows
private theorem box5674_9_gram11_run24_eq : (box5674_9_gram11_run16.bind (run row5674Orientation.signs 8 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91a295b184a2b3a1b3b2a395a2b162a132ba91b498b396a2b3a1b3b932ba91b184b2a3)) = box5674_9_gram11_run24 := by decide +kernel

private def box5674_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram11_run24.bind (run row5674Orientation.signs 8 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91a295b184a2b3a1b3b2a395a2b162a132ba91))).map Grid.toRows)
private def box5674_9_gram11_run32 : Option (Grid 12) := box5674_9_gram11_run32Rows.map Grid.ofRows
private theorem box5674_9_gram11_run32_eq : (box5674_9_gram11_run24.bind (run row5674Orientation.signs 8 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91a295b184a2b3a1b3b2a395a2b162a132ba91)) = box5674_9_gram11_run32 := by decide +kernel

private def box5674_9_gram11_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram11_run32.bind (run row5674Orientation.signs 8 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91a295))).map Grid.toRows)
private def box5674_9_gram11_run40 : Option (Grid 12) := box5674_9_gram11_run40Rows.map Grid.ofRows
private theorem box5674_9_gram11_run40_eq : (box5674_9_gram11_run32.bind (run row5674Orientation.signs 8 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91a295)) = box5674_9_gram11_run40 := by decide +kernel

private def box5674_9_gram11_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram11_run40.bind (run row5674Orientation.signs 8 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b932a132ba91b498b396a295a2b3))).map Grid.toRows)
private def box5674_9_gram11_run48 : Option (Grid 12) := box5674_9_gram11_run48Rows.map Grid.ofRows
private theorem box5674_9_gram11_run48_eq : (box5674_9_gram11_run40.bind (run row5674Orientation.signs 8 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b932a132ba91b498b396a295a2b3)) = box5674_9_gram11_run48 := by decide +kernel

private def box5674_9_gram11_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram11_run48.bind (run row5674Orientation.signs 8 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a3))).map Grid.toRows)
private def box5674_9_gram11_run56 : Option (Grid 12) := box5674_9_gram11_run56Rows.map Grid.ofRows
private theorem box5674_9_gram11_run56_eq : (box5674_9_gram11_run48.bind (run row5674Orientation.signs 8 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a3)) = box5674_9_gram11_run56 := by decide +kernel

private def box5674_9_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram11_run56.bind (run row5674Orientation.signs 8 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132))).map Grid.toRows)
private def box5674_9_gram11_run64 : Option (Grid 12) := box5674_9_gram11_run64Rows.map Grid.ofRows
private theorem box5674_9_gram11_run64_eq : (box5674_9_gram11_run56.bind (run row5674Orientation.signs 8 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132)) = box5674_9_gram11_run64 := by decide +kernel

private def box5674_9_gram11_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram11_run64.bind (run row5674Orientation.signs 8 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295))).map Grid.toRows)
private def box5674_9_gram11_run72 : Option (Grid 12) := box5674_9_gram11_run72Rows.map Grid.ofRows
private theorem box5674_9_gram11_run72_eq : (box5674_9_gram11_run64.bind (run row5674Orientation.signs 8 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295)) = box5674_9_gram11_run72 := by decide +kernel

private def box5674_9_gram11_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram11_run72.bind (run row5674Orientation.signs 8 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a3))).map Grid.toRows)
private def box5674_9_gram11_run80 : Option (Grid 12) := box5674_9_gram11_run80Rows.map Grid.ofRows
private theorem box5674_9_gram11_run80_eq : (box5674_9_gram11_run72.bind (run row5674Orientation.signs 8 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a3)) = box5674_9_gram11_run80 := by decide +kernel

private def box5674_9_gram11_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram11_run80.bind (run row5674Orientation.signs 8 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132))).map Grid.toRows)
private def box5674_9_gram11_run88 : Option (Grid 12) := box5674_9_gram11_run88Rows.map Grid.ofRows
private theorem box5674_9_gram11_run88_eq : (box5674_9_gram11_run80.bind (run row5674Orientation.signs 8 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132)) = box5674_9_gram11_run88 := by decide +kernel

private def box5674_9_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram11_run88.bind (run row5674Orientation.signs 7 0xb396a2b3b2a3b932ba91b396a295))).map Grid.toRows)
private def box5674_9_gram11_run96 : Option (Grid 12) := box5674_9_gram11_run96Rows.map Grid.ofRows
private theorem box5674_9_gram11_run96_eq : (box5674_9_gram11_run88.bind (run row5674Orientation.signs 7 0xb396a2b3b2a3b932ba91b396a295)) = box5674_9_gram11_run96 := by decide +kernel

private theorem box5674_9_gram11_run : box5674_9_gram9_right.bind (run row5674Orientation.signs 103 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91a295b184a2b3a1b3b2a395a2b162a132ba91b498b396a2b3a1b3b932ba91b184b2a3a132b498b396ba91a291a295b184a1b3b162b932a132a291403195b8b498b396a1b3b2a3ba93a193b162b9324391b291) = box5674_9_gram11_run96 :=
  run_from_eq row5674Orientation.signs 8 95 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91a295b184a2b3a1b3b2a395a2b162a132ba91b498b396a2b3a1b3b932ba91b184b2a3a132b498b396ba91a291a295b184a1b3b162b932a132a291403195b8b498b396a1b3b2a3ba93a193b162b9324391b291 box5674_9_gram11_run0_eq (run_from_eq row5674Orientation.signs 8 87 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91a295b184a2b3a1b3b2a395a2b162a132ba91b498b396a2b3a1b3b932ba91b184b2a3a132b498b396ba91a291a295b184a1b3b162b932a132a291403195b8b498b396 box5674_9_gram11_run8_eq (run_from_eq row5674Orientation.signs 8 79 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91a295b184a2b3a1b3b2a395a2b162a132ba91b498b396a2b3a1b3b932ba91b184b2a3a132b498b396ba91a291a295b184a1b3 box5674_9_gram11_run16_eq (run_from_eq row5674Orientation.signs 8 71 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91a295b184a2b3a1b3b2a395a2b162a132ba91b498b396a2b3a1b3b932ba91b184b2a3 box5674_9_gram11_run24_eq (run_from_eq row5674Orientation.signs 8 63 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91a295b184a2b3a1b3b2a395a2b162a132ba91 box5674_9_gram11_run32_eq (run_from_eq row5674Orientation.signs 8 55 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91a295 box5674_9_gram11_run40_eq (run_from_eq row5674Orientation.signs 8 47 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b932a132ba91b498b396a295a2b3 box5674_9_gram11_run48_eq (run_from_eq row5674Orientation.signs 8 39 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a3 box5674_9_gram11_run56_eq (run_from_eq row5674Orientation.signs 8 31 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132 box5674_9_gram11_run64_eq (run_from_eq row5674Orientation.signs 8 23 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295 box5674_9_gram11_run72_eq (run_from_eq row5674Orientation.signs 8 15 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a3 box5674_9_gram11_run80_eq (run_from_eq row5674Orientation.signs 8 7 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132 box5674_9_gram11_run88_eq (box5674_9_gram11_run96_eq))))))))))))

private def box5674_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram11_run96 0 0 3 9 (-148343757278399) false).map Grid.toRows)
private def box5674_9_gram11_left : Option (Grid 12) := box5674_9_gram11_leftRows.map Grid.ofRows
private theorem box5674_9_gram11_left_eq : splitChild? row5674Orientation.signs box5674_9_gram11_run96 0 0 3 9 (-148343757278399) false = box5674_9_gram11_left := by decide +kernel

private def box5674_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram11_run96 0 0 3 9 (-148343757278399) true).map Grid.toRows)
private def box5674_9_gram11_right : Option (Grid 12) := box5674_9_gram11_rightRows.map Grid.ofRows
private theorem box5674_9_gram11_right_eq : splitChild? row5674Orientation.signs box5674_9_gram11_run96 0 0 3 9 (-148343757278399) true = box5674_9_gram11_right := by decide +kernel

private def box5674_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram11_left.bind (run row5674Orientation.signs 8 0x62b1b26121306120321021b6b184b1622190b430b3969063b062439140919031))).map Grid.toRows)
private def box5674_9_gram12_run0 : Option (Grid 12) := box5674_9_gram12_run0Rows.map Grid.ofRows
private theorem box5674_9_gram12_run0_eq : (box5674_9_gram11_left.bind (run row5674Orientation.signs 8 0x62b1b26121306120321021b6b184b1622190b430b3969063b062439140919031)) = box5674_9_gram12_run0 := by decide +kernel

private def box5674_9_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram12_run0.bind (run row5674Orientation.signs 8 0x62b1b26121306120321021b6b184b162))).map Grid.toRows)
private def box5674_9_gram12_run8 : Option (Grid 12) := box5674_9_gram12_run8Rows.map Grid.ofRows
private theorem box5674_9_gram12_run8_eq : (box5674_9_gram12_run0.bind (run row5674Orientation.signs 8 0x62b1b26121306120321021b6b184b162)) = box5674_9_gram12_run8 := by decide +kernel

private theorem box5674_9_gram12_run : box5674_9_gram11_left.bind (run row5674Orientation.signs 16 0x62b1b26121306120321021b6b184b1622190b430b3969063b062439140919031) = box5674_9_gram12_run8 :=
  run_from_eq row5674Orientation.signs 8 8 0x62b1b26121306120321021b6b184b1622190b430b3969063b062439140919031 box5674_9_gram12_run0_eq (box5674_9_gram12_run8_eq)

def box5674_9_gram12 : Tree 12 := .close 16 0x62b1b26121306120321021b6b184b1622190b430b3969063b062439140919031
private theorem box5674_9_gram12_checked : box5674_9_gram12.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram12_run (by decide +kernel)

private def box5674_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram11_right.bind (run row5674Orientation.signs 8 0xba32321021b6329692a5a295b184a2b3b2a3ba9395a2b932b470213074a9a397b3963296a295a2b3b2a3ba93b793a49395a2b062b932))).map Grid.toRows)
private def box5674_9_gram13_run0 : Option (Grid 12) := box5674_9_gram13_run0Rows.map Grid.ofRows
private theorem box5674_9_gram13_run0_eq : (box5674_9_gram11_right.bind (run row5674Orientation.signs 8 0xba32321021b6329692a5a295b184a2b3b2a3ba9395a2b932b470213074a9a397b3963296a295a2b3b2a3ba93b793a49395a2b062b932)) = box5674_9_gram13_run0 := by decide +kernel

private def box5674_9_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram13_run0.bind (run row5674Orientation.signs 8 0xba32321021b6329692a5a295b184a2b3b2a3ba9395a2b932b470213074a9a397b3963296a295))).map Grid.toRows)
private def box5674_9_gram13_run8 : Option (Grid 12) := box5674_9_gram13_run8Rows.map Grid.ofRows
private theorem box5674_9_gram13_run8_eq : (box5674_9_gram13_run0.bind (run row5674Orientation.signs 8 0xba32321021b6329692a5a295b184a2b3b2a3ba9395a2b932b470213074a9a397b3963296a295)) = box5674_9_gram13_run8 := by decide +kernel

private def box5674_9_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram13_run8.bind (run row5674Orientation.signs 8 0xba32321021b6329692a5a295b184a2b3b2a3ba9395a2))).map Grid.toRows)
private def box5674_9_gram13_run16 : Option (Grid 12) := box5674_9_gram13_run16Rows.map Grid.ofRows
private theorem box5674_9_gram13_run16_eq : (box5674_9_gram13_run8.bind (run row5674Orientation.signs 8 0xba32321021b6329692a5a295b184a2b3b2a3ba9395a2)) = box5674_9_gram13_run16 := by decide +kernel

private def box5674_9_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram13_run16.bind (run row5674Orientation.signs 3 0xba32321021b6))).map Grid.toRows)
private def box5674_9_gram13_run24 : Option (Grid 12) := box5674_9_gram13_run24Rows.map Grid.ofRows
private theorem box5674_9_gram13_run24_eq : (box5674_9_gram13_run16.bind (run row5674Orientation.signs 3 0xba32321021b6)) = box5674_9_gram13_run24 := by decide +kernel

private theorem box5674_9_gram13_run : box5674_9_gram11_right.bind (run row5674Orientation.signs 27 0xba32321021b6329692a5a295b184a2b3b2a3ba9395a2b932b470213074a9a397b3963296a295a2b3b2a3ba93b793a49395a2b062b932) = box5674_9_gram13_run24 :=
  run_from_eq row5674Orientation.signs 8 19 0xba32321021b6329692a5a295b184a2b3b2a3ba9395a2b932b470213074a9a397b3963296a295a2b3b2a3ba93b793a49395a2b062b932 box5674_9_gram13_run0_eq (run_from_eq row5674Orientation.signs 8 11 0xba32321021b6329692a5a295b184a2b3b2a3ba9395a2b932b470213074a9a397b3963296a295 box5674_9_gram13_run8_eq (run_from_eq row5674Orientation.signs 8 3 0xba32321021b6329692a5a295b184a2b3b2a3ba9395a2 box5674_9_gram13_run16_eq (box5674_9_gram13_run24_eq)))

def box5674_9_gram13 : Tree 12 := .close 27 0xba32321021b6329692a5a295b184a2b3b2a3ba9395a2b932b470213074a9a397b3963296a295a2b3b2a3ba93b793a49395a2b062b932
private theorem box5674_9_gram13_checked : box5674_9_gram13.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram13_run (by decide +kernel)

def box5674_9_gram11 : Tree 12 := .split 103 0xb396a2b3b2a3b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b498b396a295b184a2b3a1b3b2a395a2b932a132ba91b498b396a295a2b3a1b3b2a395a2b162b932a132ba91a295b184a2b3a1b3b2a395a2b162a132ba91b498b396a2b3a1b3b932ba91b184b2a3a132b498b396ba91a291a295b184a1b3b162b932a132a291403195b8b498b396a1b3b2a3ba93a193b162b9324391b291 3 9 (-148343757278399) box5674_9_gram12 box5674_9_gram13
private theorem box5674_9_gram11_checked : box5674_9_gram11.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram11_run box5674_9_gram11_left_eq box5674_9_gram11_right_eq box5674_9_gram12_checked box5674_9_gram13_checked

def box5674_9_gram9 : Tree 12 := .split 3 0xa397b396b184 1 9 (44353861350717) box5674_9_gram10 box5674_9_gram11
private theorem box5674_9_gram9_checked : box5674_9_gram9.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram9_run box5674_9_gram9_left_eq box5674_9_gram9_right_eq box5674_9_gram10_checked box5674_9_gram11_checked

def box5674_9_gram7 : Tree 12 := .split 8 0xb498a295b93295b88297b2939063b932 7 9 (-184461637789601) box5674_9_gram8 box5674_9_gram9
private theorem box5674_9_gram7_checked : box5674_9_gram7.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram7_run box5674_9_gram7_left_eq box5674_9_gram7_right_eq box5674_9_gram8_checked box5674_9_gram9_checked

def box5674_9_gram5 : Tree 12 := .split 12 0x819498747498987474989874749898747231749871949874 3 9 (-168056585588213) box5674_9_gram6 box5674_9_gram7
private theorem box5674_9_gram5_checked : box5674_9_gram5.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram5_run box5674_9_gram5_left_eq box5674_9_gram5_right_eq box5674_9_gram6_checked box5674_9_gram7_checked

private def box5674_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram4_right.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_9_gram14_run0 : Option (Grid 12) := box5674_9_gram14_run0Rows.map Grid.ofRows
private theorem box5674_9_gram14_run0_eq : (box5674_9_gram4_right.bind (run row5674Orientation.signs 1 0x9031)) = box5674_9_gram14_run0 := by decide +kernel

private theorem box5674_9_gram14_run : box5674_9_gram4_right.bind (run row5674Orientation.signs 1 0x9031) = box5674_9_gram14_run0 :=
  box5674_9_gram14_run0_eq

private def box5674_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram14_run0 0 0 3 9 (-157893239755260) false).map Grid.toRows)
private def box5674_9_gram14_left : Option (Grid 12) := box5674_9_gram14_leftRows.map Grid.ofRows
private theorem box5674_9_gram14_left_eq : splitChild? row5674Orientation.signs box5674_9_gram14_run0 0 0 3 9 (-157893239755260) false = box5674_9_gram14_left := by decide +kernel

private def box5674_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram14_run0 0 0 3 9 (-157893239755260) true).map Grid.toRows)
private def box5674_9_gram14_right : Option (Grid 12) := box5674_9_gram14_rightRows.map Grid.ofRows
private theorem box5674_9_gram14_right_eq : splitChild? row5674Orientation.signs box5674_9_gram14_run0 0 0 3 9 (-157893239755260) true = box5674_9_gram14_right := by decide +kernel

private def box5674_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram14_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_9_gram15_run0 : Option (Grid 12) := box5674_9_gram15_run0Rows.map Grid.ofRows
private theorem box5674_9_gram15_run0_eq : (box5674_9_gram14_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_9_gram15_run0 := by decide +kernel

private theorem box5674_9_gram15_run : box5674_9_gram14_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_9_gram15_run0 :=
  box5674_9_gram15_run0_eq

def box5674_9_gram15 : Tree 12 := .close 1 0x9031
private theorem box5674_9_gram15_checked : box5674_9_gram15.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram15_run (by decide +kernel)

private def box5674_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram14_right.bind (run row5674Orientation.signs 8 0xb396a295a1b3b2a3ba93b162b932a29195b8b396a295a1b3b2a3ba93b162b93295b8b396a295b2a3ba93b93295b8a2959874b2a3ba93749095b8b396a2959874a293a193b93240917490a397b2939063))).map Grid.toRows)
private def box5674_9_gram16_run0 : Option (Grid 12) := box5674_9_gram16_run0Rows.map Grid.ofRows
private theorem box5674_9_gram16_run0_eq : (box5674_9_gram14_right.bind (run row5674Orientation.signs 8 0xb396a295a1b3b2a3ba93b162b932a29195b8b396a295a1b3b2a3ba93b162b93295b8b396a295b2a3ba93b93295b8a2959874b2a3ba93749095b8b396a2959874a293a193b93240917490a397b2939063)) = box5674_9_gram16_run0 := by decide +kernel

private def box5674_9_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram16_run0.bind (run row5674Orientation.signs 8 0xb396a295a1b3b2a3ba93b162b932a29195b8b396a295a1b3b2a3ba93b162b93295b8b396a295b2a3ba93b93295b8a2959874b2a3ba93749095b8b396a2959874))).map Grid.toRows)
private def box5674_9_gram16_run8 : Option (Grid 12) := box5674_9_gram16_run8Rows.map Grid.ofRows
private theorem box5674_9_gram16_run8_eq : (box5674_9_gram16_run0.bind (run row5674Orientation.signs 8 0xb396a295a1b3b2a3ba93b162b932a29195b8b396a295a1b3b2a3ba93b162b93295b8b396a295b2a3ba93b93295b8a2959874b2a3ba93749095b8b396a2959874)) = box5674_9_gram16_run8 := by decide +kernel

private def box5674_9_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram16_run8.bind (run row5674Orientation.signs 8 0xb396a295a1b3b2a3ba93b162b932a29195b8b396a295a1b3b2a3ba93b162b93295b8b396a295b2a3ba93b93295b8a295))).map Grid.toRows)
private def box5674_9_gram16_run16 : Option (Grid 12) := box5674_9_gram16_run16Rows.map Grid.ofRows
private theorem box5674_9_gram16_run16_eq : (box5674_9_gram16_run8.bind (run row5674Orientation.signs 8 0xb396a295a1b3b2a3ba93b162b932a29195b8b396a295a1b3b2a3ba93b162b93295b8b396a295b2a3ba93b93295b8a295)) = box5674_9_gram16_run16 := by decide +kernel

private def box5674_9_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram16_run16.bind (run row5674Orientation.signs 8 0xb396a295a1b3b2a3ba93b162b932a29195b8b396a295a1b3b2a3ba93b162b932))).map Grid.toRows)
private def box5674_9_gram16_run24 : Option (Grid 12) := box5674_9_gram16_run24Rows.map Grid.ofRows
private theorem box5674_9_gram16_run24_eq : (box5674_9_gram16_run16.bind (run row5674Orientation.signs 8 0xb396a295a1b3b2a3ba93b162b932a29195b8b396a295a1b3b2a3ba93b162b932)) = box5674_9_gram16_run24 := by decide +kernel

private def box5674_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram16_run24.bind (run row5674Orientation.signs 8 0xb396a295a1b3b2a3ba93b162b932a291))).map Grid.toRows)
private def box5674_9_gram16_run32 : Option (Grid 12) := box5674_9_gram16_run32Rows.map Grid.ofRows
private theorem box5674_9_gram16_run32_eq : (box5674_9_gram16_run24.bind (run row5674Orientation.signs 8 0xb396a295a1b3b2a3ba93b162b932a291)) = box5674_9_gram16_run32 := by decide +kernel

private theorem box5674_9_gram16_run : box5674_9_gram14_right.bind (run row5674Orientation.signs 40 0xb396a295a1b3b2a3ba93b162b932a29195b8b396a295a1b3b2a3ba93b162b93295b8b396a295b2a3ba93b93295b8a2959874b2a3ba93749095b8b396a2959874a293a193b93240917490a397b2939063) = box5674_9_gram16_run32 :=
  run_from_eq row5674Orientation.signs 8 32 0xb396a295a1b3b2a3ba93b162b932a29195b8b396a295a1b3b2a3ba93b162b93295b8b396a295b2a3ba93b93295b8a2959874b2a3ba93749095b8b396a2959874a293a193b93240917490a397b2939063 box5674_9_gram16_run0_eq (run_from_eq row5674Orientation.signs 8 24 0xb396a295a1b3b2a3ba93b162b932a29195b8b396a295a1b3b2a3ba93b162b93295b8b396a295b2a3ba93b93295b8a2959874b2a3ba93749095b8b396a2959874 box5674_9_gram16_run8_eq (run_from_eq row5674Orientation.signs 8 16 0xb396a295a1b3b2a3ba93b162b932a29195b8b396a295a1b3b2a3ba93b162b93295b8b396a295b2a3ba93b93295b8a295 box5674_9_gram16_run16_eq (run_from_eq row5674Orientation.signs 8 8 0xb396a295a1b3b2a3ba93b162b932a29195b8b396a295a1b3b2a3ba93b162b932 box5674_9_gram16_run24_eq (box5674_9_gram16_run32_eq))))

private def box5674_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram16_run32 0 0 7 9 (-184461637789601) false).map Grid.toRows)
private def box5674_9_gram16_left : Option (Grid 12) := box5674_9_gram16_leftRows.map Grid.ofRows
private theorem box5674_9_gram16_left_eq : splitChild? row5674Orientation.signs box5674_9_gram16_run32 0 0 7 9 (-184461637789601) false = box5674_9_gram16_left := by decide +kernel

private def box5674_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram16_run32 0 0 7 9 (-184461637789601) true).map Grid.toRows)
private def box5674_9_gram16_right : Option (Grid 12) := box5674_9_gram16_rightRows.map Grid.ofRows
private theorem box5674_9_gram16_right_eq : splitChild? row5674Orientation.signs box5674_9_gram16_run32 0 0 7 9 (-184461637789601) true = box5674_9_gram16_right := by decide +kernel

private def box5674_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram16_left.bind (run row5674Orientation.signs 1 0x9074))).map Grid.toRows)
private def box5674_9_gram17_run0 : Option (Grid 12) := box5674_9_gram17_run0Rows.map Grid.ofRows
private theorem box5674_9_gram17_run0_eq : (box5674_9_gram16_left.bind (run row5674Orientation.signs 1 0x9074)) = box5674_9_gram17_run0 := by decide +kernel

private theorem box5674_9_gram17_run : box5674_9_gram16_left.bind (run row5674Orientation.signs 1 0x9074) = box5674_9_gram17_run0 :=
  box5674_9_gram17_run0_eq

def box5674_9_gram17 : Tree 12 := .close 1 0x9074
private theorem box5674_9_gram17_checked : box5674_9_gram17.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram17_run (by decide +kernel)

private def box5674_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram16_right.bind (run row5674Orientation.signs 8 0x219692a5a2b3b2a3a3b2b3a2ba32213032bab2a5a295a2b3b2a3a3b295a2b3a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932a2b3b2a3ba93a293b932a397b396b2a3ba93b932a291))).map Grid.toRows)
private def box5674_9_gram18_run0 : Option (Grid 12) := box5674_9_gram18_run0Rows.map Grid.ofRows
private theorem box5674_9_gram18_run0_eq : (box5674_9_gram16_right.bind (run row5674Orientation.signs 8 0x219692a5a2b3b2a3a3b2b3a2ba32213032bab2a5a295a2b3b2a3a3b295a2b3a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932a2b3b2a3ba93a293b932a397b396b2a3ba93b932a291)) = box5674_9_gram18_run0 := by decide +kernel

private def box5674_9_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram18_run0.bind (run row5674Orientation.signs 8 0x219692a5a2b3b2a3a3b2b3a2ba32213032bab2a5a295a2b3b2a3a3b295a2b3a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932a2b3b2a3ba93))).map Grid.toRows)
private def box5674_9_gram18_run8 : Option (Grid 12) := box5674_9_gram18_run8Rows.map Grid.ofRows
private theorem box5674_9_gram18_run8_eq : (box5674_9_gram18_run0.bind (run row5674Orientation.signs 8 0x219692a5a2b3b2a3a3b2b3a2ba32213032bab2a5a295a2b3b2a3a3b295a2b3a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932a2b3b2a3ba93)) = box5674_9_gram18_run8 := by decide +kernel

private def box5674_9_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram18_run8.bind (run row5674Orientation.signs 8 0x219692a5a2b3b2a3a3b2b3a2ba32213032bab2a5a295a2b3b2a3a3b295a2b3a2ba52a295a2b3b2a395a2ba52b396a295))).map Grid.toRows)
private def box5674_9_gram18_run16 : Option (Grid 12) := box5674_9_gram18_run16Rows.map Grid.ofRows
private theorem box5674_9_gram18_run16_eq : (box5674_9_gram18_run8.bind (run row5674Orientation.signs 8 0x219692a5a2b3b2a3a3b2b3a2ba32213032bab2a5a295a2b3b2a3a3b295a2b3a2ba52a295a2b3b2a395a2ba52b396a295)) = box5674_9_gram18_run16 := by decide +kernel

private def box5674_9_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram18_run16.bind (run row5674Orientation.signs 8 0x219692a5a2b3b2a3a3b2b3a2ba32213032bab2a5a295a2b3b2a3a3b295a2b3a2))).map Grid.toRows)
private def box5674_9_gram18_run24 : Option (Grid 12) := box5674_9_gram18_run24Rows.map Grid.ofRows
private theorem box5674_9_gram18_run24_eq : (box5674_9_gram18_run16.bind (run row5674Orientation.signs 8 0x219692a5a2b3b2a3a3b2b3a2ba32213032bab2a5a295a2b3b2a3a3b295a2b3a2)) = box5674_9_gram18_run24 := by decide +kernel

private def box5674_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram18_run24.bind (run row5674Orientation.signs 8 0x219692a5a2b3b2a3a3b2b3a2ba322130))).map Grid.toRows)
private def box5674_9_gram18_run32 : Option (Grid 12) := box5674_9_gram18_run32Rows.map Grid.ofRows
private theorem box5674_9_gram18_run32_eq : (box5674_9_gram18_run24.bind (run row5674Orientation.signs 8 0x219692a5a2b3b2a3a3b2b3a2ba322130)) = box5674_9_gram18_run32 := by decide +kernel

private theorem box5674_9_gram18_run : box5674_9_gram16_right.bind (run row5674Orientation.signs 40 0x219692a5a2b3b2a3a3b2b3a2ba32213032bab2a5a295a2b3b2a3a3b295a2b3a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932a2b3b2a3ba93a293b932a397b396b2a3ba93b932a291) = box5674_9_gram18_run32 :=
  run_from_eq row5674Orientation.signs 8 32 0x219692a5a2b3b2a3a3b2b3a2ba32213032bab2a5a295a2b3b2a3a3b295a2b3a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932a2b3b2a3ba93a293b932a397b396b2a3ba93b932a291 box5674_9_gram18_run0_eq (run_from_eq row5674Orientation.signs 8 24 0x219692a5a2b3b2a3a3b2b3a2ba32213032bab2a5a295a2b3b2a3a3b295a2b3a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932a2b3b2a3ba93 box5674_9_gram18_run8_eq (run_from_eq row5674Orientation.signs 8 16 0x219692a5a2b3b2a3a3b2b3a2ba32213032bab2a5a295a2b3b2a3a3b295a2b3a2ba52a295a2b3b2a395a2ba52b396a295 box5674_9_gram18_run16_eq (run_from_eq row5674Orientation.signs 8 8 0x219692a5a2b3b2a3a3b2b3a2ba32213032bab2a5a295a2b3b2a3a3b295a2b3a2 box5674_9_gram18_run24_eq (box5674_9_gram18_run32_eq))))

def box5674_9_gram18 : Tree 12 := .close 40 0x219692a5a2b3b2a3a3b2b3a2ba32213032bab2a5a295a2b3b2a3a3b295a2b3a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932a2b3b2a3ba93a293b932a397b396b2a3ba93b932a291
private theorem box5674_9_gram18_checked : box5674_9_gram18.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram18_run (by decide +kernel)

def box5674_9_gram16 : Tree 12 := .split 40 0xb396a295a1b3b2a3ba93b162b932a29195b8b396a295a1b3b2a3ba93b162b93295b8b396a295b2a3ba93b93295b8a2959874b2a3ba93749095b8b396a2959874a293a193b93240917490a397b2939063 7 9 (-184461637789601) box5674_9_gram17 box5674_9_gram18
private theorem box5674_9_gram16_checked : box5674_9_gram16.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram16_run box5674_9_gram16_left_eq box5674_9_gram16_right_eq box5674_9_gram17_checked box5674_9_gram18_checked

def box5674_9_gram14 : Tree 12 := .split 1 0x9031 3 9 (-157893239755260) box5674_9_gram15 box5674_9_gram16
private theorem box5674_9_gram14_checked : box5674_9_gram14.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram14_run box5674_9_gram14_left_eq box5674_9_gram14_right_eq box5674_9_gram15_checked box5674_9_gram16_checked

def box5674_9_gram4 : Tree 12 := .split 2 0x74989874 1 9 (65390315839521) box5674_9_gram5 box5674_9_gram14
theorem box5674_9_gram4_checked : box5674_9_gram4.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram4_run box5674_9_gram4_left_eq box5674_9_gram4_right_eq box5674_9_gram5_checked box5674_9_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

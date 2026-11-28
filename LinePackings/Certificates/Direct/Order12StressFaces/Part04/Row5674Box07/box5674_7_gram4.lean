module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box07.Bounds

/-! # Gram checks for row 5674 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram3_left.bind (run row5674Orientation.signs 2 0x74a998a7))).map Grid.toRows)
private def box5674_7_gram4_run0 : Option (Grid 12) := box5674_7_gram4_run0Rows.map Grid.ofRows
private theorem box5674_7_gram4_run0_eq : (box5674_7_gram3_left.bind (run row5674Orientation.signs 2 0x74a998a7)) = box5674_7_gram4_run0 := by decide +kernel

private theorem box5674_7_gram4_run : box5674_7_gram3_left.bind (run row5674Orientation.signs 2 0x74a998a7) = box5674_7_gram4_run0 :=
  box5674_7_gram4_run0_eq

private def box5674_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram4_run0 0 0 1 9 (63942655578427) false).map Grid.toRows)
private def box5674_7_gram4_left : Option (Grid 12) := box5674_7_gram4_leftRows.map Grid.ofRows
private theorem box5674_7_gram4_left_eq : splitChild? row5674Orientation.signs box5674_7_gram4_run0 0 0 1 9 (63942655578427) false = box5674_7_gram4_left := by decide +kernel

private def box5674_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram4_run0 0 0 1 9 (63942655578427) true).map Grid.toRows)
private def box5674_7_gram4_right : Option (Grid 12) := box5674_7_gram4_rightRows.map Grid.ofRows
private theorem box5674_7_gram4_right_eq : splitChild? row5674Orientation.signs box5674_7_gram4_run0 0 0 1 9 (63942655578427) true = box5674_7_gram4_right := by decide +kernel

private def box5674_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram4_left.bind (run row5674Orientation.signs 1 0x8194))).map Grid.toRows)
private def box5674_7_gram5_run0 : Option (Grid 12) := box5674_7_gram5_run0Rows.map Grid.ofRows
private theorem box5674_7_gram5_run0_eq : (box5674_7_gram4_left.bind (run row5674Orientation.signs 1 0x8194)) = box5674_7_gram5_run0 := by decide +kernel

private theorem box5674_7_gram5_run : box5674_7_gram4_left.bind (run row5674Orientation.signs 1 0x8194) = box5674_7_gram5_run0 :=
  box5674_7_gram5_run0_eq

private def box5674_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram5_run0 0 0 3 9 (-167382825374790) false).map Grid.toRows)
private def box5674_7_gram5_left : Option (Grid 12) := box5674_7_gram5_leftRows.map Grid.ofRows
private theorem box5674_7_gram5_left_eq : splitChild? row5674Orientation.signs box5674_7_gram5_run0 0 0 3 9 (-167382825374790) false = box5674_7_gram5_left := by decide +kernel

private def box5674_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram5_run0 0 0 3 9 (-167382825374790) true).map Grid.toRows)
private def box5674_7_gram5_right : Option (Grid 12) := box5674_7_gram5_rightRows.map Grid.ofRows
private theorem box5674_7_gram5_right_eq : splitChild? row5674Orientation.signs box5674_7_gram5_run0 0 0 3 9 (-167382825374790) true = box5674_7_gram5_right := by decide +kernel

private def box5674_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram5_left.bind (run row5674Orientation.signs 1 0x7394))).map Grid.toRows)
private def box5674_7_gram6_run0 : Option (Grid 12) := box5674_7_gram6_run0Rows.map Grid.ofRows
private theorem box5674_7_gram6_run0_eq : (box5674_7_gram5_left.bind (run row5674Orientation.signs 1 0x7394)) = box5674_7_gram6_run0 := by decide +kernel

private theorem box5674_7_gram6_run : box5674_7_gram5_left.bind (run row5674Orientation.signs 1 0x7394) = box5674_7_gram6_run0 :=
  box5674_7_gram6_run0_eq

def box5674_7_gram6 : Tree 12 := .close 1 0x7394
private theorem box5674_7_gram6_checked : box5674_7_gram6.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram6_run (by decide +kernel)

private def box5674_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram5_right.bind (run row5674Orientation.signs 8 0xb396a29595b8b932b263b396b932b2939063))).map Grid.toRows)
private def box5674_7_gram7_run0 : Option (Grid 12) := box5674_7_gram7_run0Rows.map Grid.ofRows
private theorem box5674_7_gram7_run0_eq : (box5674_7_gram5_right.bind (run row5674Orientation.signs 8 0xb396a29595b8b932b263b396b932b2939063)) = box5674_7_gram7_run0 := by decide +kernel

private def box5674_7_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram7_run0.bind (run row5674Orientation.signs 1 0xb396))).map Grid.toRows)
private def box5674_7_gram7_run8 : Option (Grid 12) := box5674_7_gram7_run8Rows.map Grid.ofRows
private theorem box5674_7_gram7_run8_eq : (box5674_7_gram7_run0.bind (run row5674Orientation.signs 1 0xb396)) = box5674_7_gram7_run8 := by decide +kernel

private theorem box5674_7_gram7_run : box5674_7_gram5_right.bind (run row5674Orientation.signs 9 0xb396a29595b8b932b263b396b932b2939063) = box5674_7_gram7_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0xb396a29595b8b932b263b396b932b2939063 box5674_7_gram7_run0_eq (box5674_7_gram7_run8_eq)

private def box5674_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram7_run8 0 0 7 9 (-183543774278827) false).map Grid.toRows)
private def box5674_7_gram7_left : Option (Grid 12) := box5674_7_gram7_leftRows.map Grid.ofRows
private theorem box5674_7_gram7_left_eq : splitChild? row5674Orientation.signs box5674_7_gram7_run8 0 0 7 9 (-183543774278827) false = box5674_7_gram7_left := by decide +kernel

private def box5674_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram7_run8 0 0 7 9 (-183543774278827) true).map Grid.toRows)
private def box5674_7_gram7_right : Option (Grid 12) := box5674_7_gram7_rightRows.map Grid.ofRows
private theorem box5674_7_gram7_right_eq : splitChild? row5674Orientation.signs box5674_7_gram7_run8 0 0 7 9 (-183543774278827) true = box5674_7_gram7_right := by decide +kernel

private def box5674_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram7_left.bind (run row5674Orientation.signs 1 0x9074))).map Grid.toRows)
private def box5674_7_gram8_run0 : Option (Grid 12) := box5674_7_gram8_run0Rows.map Grid.ofRows
private theorem box5674_7_gram8_run0_eq : (box5674_7_gram7_left.bind (run row5674Orientation.signs 1 0x9074)) = box5674_7_gram8_run0 := by decide +kernel

private theorem box5674_7_gram8_run : box5674_7_gram7_left.bind (run row5674Orientation.signs 1 0x9074) = box5674_7_gram8_run0 :=
  box5674_7_gram8_run0_eq

def box5674_7_gram8 : Tree 12 := .close 1 0x9074
private theorem box5674_7_gram8_checked : box5674_7_gram8.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram8_run (by decide +kernel)

private def box5674_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram7_right.bind (run row5674Orientation.signs 8 0xb498b396a295b793b93295b8b2a3ba93b932b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396b2a3ba93b932b2a3ba93b396b932a193a39782977293b263))).map Grid.toRows)
private def box5674_7_gram9_run0 : Option (Grid 12) := box5674_7_gram9_run0Rows.map Grid.ofRows
private theorem box5674_7_gram9_run0_eq : (box5674_7_gram7_right.bind (run row5674Orientation.signs 8 0xb498b396a295b793b93295b8b2a3ba93b932b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396b2a3ba93b932b2a3ba93b396b932a193a39782977293b263)) = box5674_7_gram9_run0 := by decide +kernel

private def box5674_7_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram9_run0.bind (run row5674Orientation.signs 8 0xb498b396a295b793b93295b8b2a3ba93b932b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396b2a3ba93b932b2a3))).map Grid.toRows)
private def box5674_7_gram9_run8 : Option (Grid 12) := box5674_7_gram9_run8Rows.map Grid.ofRows
private theorem box5674_7_gram9_run8_eq : (box5674_7_gram9_run0.bind (run row5674Orientation.signs 8 0xb498b396a295b793b93295b8b2a3ba93b932b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396b2a3ba93b932b2a3)) = box5674_7_gram9_run8 := by decide +kernel

private def box5674_7_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram9_run8.bind (run row5674Orientation.signs 8 0xb498b396a295b793b93295b8b2a3ba93b932b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396a295b2a3))).map Grid.toRows)
private def box5674_7_gram9_run16 : Option (Grid 12) := box5674_7_gram9_run16Rows.map Grid.ofRows
private theorem box5674_7_gram9_run16_eq : (box5674_7_gram9_run8.bind (run row5674Orientation.signs 8 0xb498b396a295b793b93295b8b2a3ba93b932b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396a295b2a3)) = box5674_7_gram9_run16 := by decide +kernel

private def box5674_7_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram9_run16.bind (run row5674Orientation.signs 8 0xb498b396a295b793b93295b8b2a3ba93b932b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396))).map Grid.toRows)
private def box5674_7_gram9_run24 : Option (Grid 12) := box5674_7_gram9_run24Rows.map Grid.ofRows
private theorem box5674_7_gram9_run24_eq : (box5674_7_gram9_run16.bind (run row5674Orientation.signs 8 0xb498b396a295b793b93295b8b2a3ba93b932b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396)) = box5674_7_gram9_run24 := by decide +kernel

private def box5674_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram9_run24.bind (run row5674Orientation.signs 8 0xb498b396a295b793b93295b8b2a3ba93b932b396a295b2a3ba93b932))).map Grid.toRows)
private def box5674_7_gram9_run32 : Option (Grid 12) := box5674_7_gram9_run32Rows.map Grid.ofRows
private theorem box5674_7_gram9_run32_eq : (box5674_7_gram9_run24.bind (run row5674Orientation.signs 8 0xb498b396a295b793b93295b8b2a3ba93b932b396a295b2a3ba93b932)) = box5674_7_gram9_run32 := by decide +kernel

private def box5674_7_gram9_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram9_run32.bind (run row5674Orientation.signs 6 0xb498b396a295b793b93295b8))).map Grid.toRows)
private def box5674_7_gram9_run40 : Option (Grid 12) := box5674_7_gram9_run40Rows.map Grid.ofRows
private theorem box5674_7_gram9_run40_eq : (box5674_7_gram9_run32.bind (run row5674Orientation.signs 6 0xb498b396a295b793b93295b8)) = box5674_7_gram9_run40 := by decide +kernel

private theorem box5674_7_gram9_run : box5674_7_gram7_right.bind (run row5674Orientation.signs 46 0xb498b396a295b793b93295b8b2a3ba93b932b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396b2a3ba93b932b2a3ba93b396b932a193a39782977293b263) = box5674_7_gram9_run40 :=
  run_from_eq row5674Orientation.signs 8 38 0xb498b396a295b793b93295b8b2a3ba93b932b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396b2a3ba93b932b2a3ba93b396b932a193a39782977293b263 box5674_7_gram9_run0_eq (run_from_eq row5674Orientation.signs 8 30 0xb498b396a295b793b93295b8b2a3ba93b932b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396b2a3ba93b932b2a3 box5674_7_gram9_run8_eq (run_from_eq row5674Orientation.signs 8 22 0xb498b396a295b793b93295b8b2a3ba93b932b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396a295b2a3 box5674_7_gram9_run16_eq (run_from_eq row5674Orientation.signs 8 14 0xb498b396a295b793b93295b8b2a3ba93b932b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396 box5674_7_gram9_run24_eq (run_from_eq row5674Orientation.signs 8 6 0xb498b396a295b793b93295b8b2a3ba93b932b396a295b2a3ba93b932 box5674_7_gram9_run32_eq (box5674_7_gram9_run40_eq)))))

private def box5674_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram9_run40 0 0 1 9 (42544628525603) false).map Grid.toRows)
private def box5674_7_gram9_left : Option (Grid 12) := box5674_7_gram9_leftRows.map Grid.ofRows
private theorem box5674_7_gram9_left_eq : splitChild? row5674Orientation.signs box5674_7_gram9_run40 0 0 1 9 (42544628525603) false = box5674_7_gram9_left := by decide +kernel

private def box5674_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram9_run40 0 0 1 9 (42544628525603) true).map Grid.toRows)
private def box5674_7_gram9_right : Option (Grid 12) := box5674_7_gram9_rightRows.map Grid.ofRows
private theorem box5674_7_gram9_right_eq : splitChild? row5674Orientation.signs box5674_7_gram9_run40 0 0 1 9 (42544628525603) true = box5674_7_gram9_right := by decide +kernel

private def box5674_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram9_left.bind (run row5674Orientation.signs 8 0xba52ba32b291a291b961926121303210219882b6b986a295a1948194b184a492b43286919870427072a995b87498429881948092b1628291809198708092829180918041403181944391429140919261))).map Grid.toRows)
private def box5674_7_gram10_run0 : Option (Grid 12) := box5674_7_gram10_run0Rows.map Grid.ofRows
private theorem box5674_7_gram10_run0_eq : (box5674_7_gram9_left.bind (run row5674Orientation.signs 8 0xba52ba32b291a291b961926121303210219882b6b986a295a1948194b184a492b43286919870427072a995b87498429881948092b1628291809198708092829180918041403181944391429140919261)) = box5674_7_gram10_run0 := by decide +kernel

private def box5674_7_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram10_run0.bind (run row5674Orientation.signs 8 0xba52ba32b291a291b961926121303210219882b6b986a295a1948194b184a492b43286919870427072a995b87498429881948092b16282918091987080928291))).map Grid.toRows)
private def box5674_7_gram10_run8 : Option (Grid 12) := box5674_7_gram10_run8Rows.map Grid.ofRows
private theorem box5674_7_gram10_run8_eq : (box5674_7_gram10_run0.bind (run row5674Orientation.signs 8 0xba52ba32b291a291b961926121303210219882b6b986a295a1948194b184a492b43286919870427072a995b87498429881948092b16282918091987080928291)) = box5674_7_gram10_run8 := by decide +kernel

private def box5674_7_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram10_run8.bind (run row5674Orientation.signs 8 0xba52ba32b291a291b961926121303210219882b6b986a295a1948194b184a492b43286919870427072a995b874984298))).map Grid.toRows)
private def box5674_7_gram10_run16 : Option (Grid 12) := box5674_7_gram10_run16Rows.map Grid.ofRows
private theorem box5674_7_gram10_run16_eq : (box5674_7_gram10_run8.bind (run row5674Orientation.signs 8 0xba52ba32b291a291b961926121303210219882b6b986a295a1948194b184a492b43286919870427072a995b874984298)) = box5674_7_gram10_run16 := by decide +kernel

private def box5674_7_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram10_run16.bind (run row5674Orientation.signs 8 0xba52ba32b291a291b961926121303210219882b6b986a295a1948194b184a492))).map Grid.toRows)
private def box5674_7_gram10_run24 : Option (Grid 12) := box5674_7_gram10_run24Rows.map Grid.ofRows
private theorem box5674_7_gram10_run24_eq : (box5674_7_gram10_run16.bind (run row5674Orientation.signs 8 0xba52ba32b291a291b961926121303210219882b6b986a295a1948194b184a492)) = box5674_7_gram10_run24 := by decide +kernel

private def box5674_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram10_run24.bind (run row5674Orientation.signs 8 0xba52ba32b291a291b961926121303210))).map Grid.toRows)
private def box5674_7_gram10_run32 : Option (Grid 12) := box5674_7_gram10_run32Rows.map Grid.ofRows
private theorem box5674_7_gram10_run32_eq : (box5674_7_gram10_run24.bind (run row5674Orientation.signs 8 0xba52ba32b291a291b961926121303210)) = box5674_7_gram10_run32 := by decide +kernel

private theorem box5674_7_gram10_run : box5674_7_gram9_left.bind (run row5674Orientation.signs 40 0xba52ba32b291a291b961926121303210219882b6b986a295a1948194b184a492b43286919870427072a995b87498429881948092b1628291809198708092829180918041403181944391429140919261) = box5674_7_gram10_run32 :=
  run_from_eq row5674Orientation.signs 8 32 0xba52ba32b291a291b961926121303210219882b6b986a295a1948194b184a492b43286919870427072a995b87498429881948092b1628291809198708092829180918041403181944391429140919261 box5674_7_gram10_run0_eq (run_from_eq row5674Orientation.signs 8 24 0xba52ba32b291a291b961926121303210219882b6b986a295a1948194b184a492b43286919870427072a995b87498429881948092b16282918091987080928291 box5674_7_gram10_run8_eq (run_from_eq row5674Orientation.signs 8 16 0xba52ba32b291a291b961926121303210219882b6b986a295a1948194b184a492b43286919870427072a995b874984298 box5674_7_gram10_run16_eq (run_from_eq row5674Orientation.signs 8 8 0xba52ba32b291a291b961926121303210219882b6b986a295a1948194b184a492 box5674_7_gram10_run24_eq (box5674_7_gram10_run32_eq))))

def box5674_7_gram10 : Tree 12 := .close 40 0xba52ba32b291a291b961926121303210219882b6b986a295a1948194b184a492b43286919870427072a995b87498429881948092b1628291809198708092829180918041403181944391429140919261
private theorem box5674_7_gram10_checked : box5674_7_gram10.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram10_run (by decide +kernel)

private def box5674_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram9_right.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b470b396b184a2b3a1b3b2a3b793b162b062b932a132ba91a2917490b470b2a3b062a132a2914031b184a1b3b2a3ba93a193b1624391))).map Grid.toRows)
private def box5674_7_gram11_run0 : Option (Grid 12) := box5674_7_gram11_run0Rows.map Grid.ofRows
private theorem box5674_7_gram11_run0_eq : (box5674_7_gram9_right.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b470b396b184a2b3a1b3b2a3b793b162b062b932a132ba91a2917490b470b2a3b062a132a2914031b184a1b3b2a3ba93a193b1624391)) = box5674_7_gram11_run0 := by decide +kernel

private def box5674_7_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram11_run0.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b470b396b184a2b3a1b3b2a3b793b162b062b932a132ba91a2917490b470b2a3b062a132a291))).map Grid.toRows)
private def box5674_7_gram11_run8 : Option (Grid 12) := box5674_7_gram11_run8Rows.map Grid.ofRows
private theorem box5674_7_gram11_run8_eq : (box5674_7_gram11_run0.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b470b396b184a2b3a1b3b2a3b793b162b062b932a132ba91a2917490b470b2a3b062a132a291)) = box5674_7_gram11_run8 := by decide +kernel

private def box5674_7_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram11_run8.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b470b396b184a2b3a1b3b2a3b793b162b062b932a132))).map Grid.toRows)
private def box5674_7_gram11_run16 : Option (Grid 12) := box5674_7_gram11_run16Rows.map Grid.ofRows
private theorem box5674_7_gram11_run16_eq : (box5674_7_gram11_run8.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b470b396b184a2b3a1b3b2a3b793b162b062b932a132)) = box5674_7_gram11_run16 := by decide +kernel

private def box5674_7_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram11_run16.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b470b396b184))).map Grid.toRows)
private def box5674_7_gram11_run24 : Option (Grid 12) := box5674_7_gram11_run24Rows.map Grid.ofRows
private theorem box5674_7_gram11_run24_eq : (box5674_7_gram11_run16.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b470b396b184)) = box5674_7_gram11_run24 := by decide +kernel

private def box5674_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram11_run24.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2b932ba91b396a295b184a2b3a1b3b2a3))).map Grid.toRows)
private def box5674_7_gram11_run32 : Option (Grid 12) := box5674_7_gram11_run32Rows.map Grid.ofRows
private theorem box5674_7_gram11_run32_eq : (box5674_7_gram11_run24.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2b932ba91b396a295b184a2b3a1b3b2a3)) = box5674_7_gram11_run32 := by decide +kernel

private def box5674_7_gram11_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram11_run32.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2))).map Grid.toRows)
private def box5674_7_gram11_run40 : Option (Grid 12) := box5674_7_gram11_run40Rows.map Grid.ofRows
private theorem box5674_7_gram11_run40_eq : (box5674_7_gram11_run32.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2)) = box5674_7_gram11_run40 := by decide +kernel

private def box5674_7_gram11_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram11_run40.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a3))).map Grid.toRows)
private def box5674_7_gram11_run48 : Option (Grid 12) := box5674_7_gram11_run48Rows.map Grid.ofRows
private theorem box5674_7_gram11_run48_eq : (box5674_7_gram11_run40.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a3)) = box5674_7_gram11_run48 := by decide +kernel

private def box5674_7_gram11_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram11_run48.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3))).map Grid.toRows)
private def box5674_7_gram11_run56 : Option (Grid 12) := box5674_7_gram11_run56Rows.map Grid.ofRows
private theorem box5674_7_gram11_run56_eq : (box5674_7_gram11_run48.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3)) = box5674_7_gram11_run56 := by decide +kernel

private def box5674_7_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram11_run56.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295))).map Grid.toRows)
private def box5674_7_gram11_run64 : Option (Grid 12) := box5674_7_gram11_run64Rows.map Grid.ofRows
private theorem box5674_7_gram11_run64_eq : (box5674_7_gram11_run56.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295)) = box5674_7_gram11_run64 := by decide +kernel

private def box5674_7_gram11_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram11_run64.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52b396))).map Grid.toRows)
private def box5674_7_gram11_run72 : Option (Grid 12) := box5674_7_gram11_run72Rows.map Grid.ofRows
private theorem box5674_7_gram11_run72_eq : (box5674_7_gram11_run64.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52b396)) = box5674_7_gram11_run72 := by decide +kernel

private def box5674_7_gram11_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram11_run72.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162))).map Grid.toRows)
private def box5674_7_gram11_run80 : Option (Grid 12) := box5674_7_gram11_run80Rows.map Grid.ofRows
private theorem box5674_7_gram11_run80_eq : (box5674_7_gram11_run72.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162)) = box5674_7_gram11_run80 := by decide +kernel

private def box5674_7_gram11_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram11_run80.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba))).map Grid.toRows)
private def box5674_7_gram11_run88 : Option (Grid 12) := box5674_7_gram11_run88Rows.map Grid.ofRows
private theorem box5674_7_gram11_run88_eq : (box5674_7_gram11_run80.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba)) = box5674_7_gram11_run88 := by decide +kernel

private def box5674_7_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram11_run88.bind (run row5674Orientation.signs 2 0x329692a5))).map Grid.toRows)
private def box5674_7_gram11_run96 : Option (Grid 12) := box5674_7_gram11_run96Rows.map Grid.ofRows
private theorem box5674_7_gram11_run96_eq : (box5674_7_gram11_run88.bind (run row5674Orientation.signs 2 0x329692a5)) = box5674_7_gram11_run96 := by decide +kernel

private theorem box5674_7_gram11_run : box5674_7_gram9_right.bind (run row5674Orientation.signs 98 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b470b396b184a2b3a1b3b2a3b793b162b062b932a132ba91a2917490b470b2a3b062a132a2914031b184a1b3b2a3ba93a193b1624391) = box5674_7_gram11_run96 :=
  run_from_eq row5674Orientation.signs 8 90 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b470b396b184a2b3a1b3b2a3b793b162b062b932a132ba91a2917490b470b2a3b062a132a2914031b184a1b3b2a3ba93a193b1624391 box5674_7_gram11_run0_eq (run_from_eq row5674Orientation.signs 8 82 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b470b396b184a2b3a1b3b2a3b793b162b062b932a132ba91a2917490b470b2a3b062a132a291 box5674_7_gram11_run8_eq (run_from_eq row5674Orientation.signs 8 74 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b470b396b184a2b3a1b3b2a3b793b162b062b932a132 box5674_7_gram11_run16_eq (run_from_eq row5674Orientation.signs 8 66 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b470b396b184 box5674_7_gram11_run24_eq (run_from_eq row5674Orientation.signs 8 58 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2b932ba91b396a295b184a2b3a1b3b2a3 box5674_7_gram11_run32_eq (run_from_eq row5674Orientation.signs 8 50 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2 box5674_7_gram11_run40_eq (run_from_eq row5674Orientation.signs 8 42 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a3 box5674_7_gram11_run48_eq (run_from_eq row5674Orientation.signs 8 34 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3 box5674_7_gram11_run56_eq (run_from_eq row5674Orientation.signs 8 26 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295 box5674_7_gram11_run64_eq (run_from_eq row5674Orientation.signs 8 18 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52b396 box5674_7_gram11_run72_eq (run_from_eq row5674Orientation.signs 8 10 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162 box5674_7_gram11_run80_eq (run_from_eq row5674Orientation.signs 8 2 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba box5674_7_gram11_run88_eq (box5674_7_gram11_run96_eq))))))))))))

def box5674_7_gram11 : Tree 12 := .close 98 0x329692a5a2b3b2a3a3b2b3a2ba329521213032ba51a9a295a2b351b3b2a395a2b3a2b162ba52a132a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2b932ba91b396a295b184a2b3a1b3b2a395a2b162b932a132ba91b470b396b184a2b3a1b3b2a3b793b162b062b932a132ba91a2917490b470b2a3b062a132a2914031b184a1b3b2a3ba93a193b1624391
private theorem box5674_7_gram11_checked : box5674_7_gram11.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box5674_7_gram11_run (by decide +kernel)

def box5674_7_gram9 : Tree 12 := .split 46 0xb498b396a295b793b93295b8b2a3ba93b932b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396a295b2a3ba93b93295b8b396b2a3ba93b932b2a3ba93b396b932a193a39782977293b263 1 9 (42544628525603) box5674_7_gram10 box5674_7_gram11
private theorem box5674_7_gram9_checked : box5674_7_gram9.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram9_run box5674_7_gram9_left_eq box5674_7_gram9_right_eq box5674_7_gram10_checked box5674_7_gram11_checked

def box5674_7_gram7 : Tree 12 := .split 9 0xb396a29595b8b932b263b396b932b2939063 7 9 (-183543774278827) box5674_7_gram8 box5674_7_gram9
private theorem box5674_7_gram7_checked : box5674_7_gram7.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram7_run box5674_7_gram7_left_eq box5674_7_gram7_right_eq box5674_7_gram8_checked box5674_7_gram9_checked

def box5674_7_gram5 : Tree 12 := .split 1 0x8194 3 9 (-167382825374790) box5674_7_gram6 box5674_7_gram7
private theorem box5674_7_gram5_checked : box5674_7_gram5.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box5674_7_gram5_run box5674_7_gram5_left_eq box5674_7_gram5_right_eq box5674_7_gram6_checked box5674_7_gram7_checked

private theorem box5674_7_gram12_run : box5674_7_gram4_right.bind (run row5674Orientation.signs 0 0x0) = box5674_7_gram4_right :=
  run_from_zero row5674Orientation.signs 0 box5674_7_gram4_right

private def box5674_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram4_right 0 0 3 9 (-157746075917059) false).map Grid.toRows)
private def box5674_7_gram12_left : Option (Grid 12) := box5674_7_gram12_leftRows.map Grid.ofRows
private theorem box5674_7_gram12_left_eq : splitChild? row5674Orientation.signs box5674_7_gram4_right 0 0 3 9 (-157746075917059) false = box5674_7_gram12_left := by decide +kernel

private def box5674_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram4_right 0 0 3 9 (-157746075917059) true).map Grid.toRows)
private def box5674_7_gram12_right : Option (Grid 12) := box5674_7_gram12_rightRows.map Grid.ofRows
private theorem box5674_7_gram12_right_eq : splitChild? row5674Orientation.signs box5674_7_gram4_right 0 0 3 9 (-157746075917059) true = box5674_7_gram12_right := by decide +kernel

private def box5674_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram12_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_7_gram13_run0 : Option (Grid 12) := box5674_7_gram13_run0Rows.map Grid.ofRows
private theorem box5674_7_gram13_run0_eq : (box5674_7_gram12_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_7_gram13_run0 := by decide +kernel

private theorem box5674_7_gram13_run : box5674_7_gram12_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_7_gram13_run0 :=
  box5674_7_gram13_run0_eq

def box5674_7_gram13 : Tree 12 := .close 1 0x9031
private theorem box5674_7_gram13_checked : box5674_7_gram13.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram13_run (by decide +kernel)

private def box5674_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram12_right.bind (run row5674Orientation.signs 8 0xa291b396a1b3b162b932b2a3ba93b932b396a295b2a3ba93a293a193b93295b8a397b396b293b932))).map Grid.toRows)
private def box5674_7_gram14_run0 : Option (Grid 12) := box5674_7_gram14_run0Rows.map Grid.ofRows
private theorem box5674_7_gram14_run0_eq : (box5674_7_gram12_right.bind (run row5674Orientation.signs 8 0xa291b396a1b3b162b932b2a3ba93b932b396a295b2a3ba93a293a193b93295b8a397b396b293b932)) = box5674_7_gram14_run0 := by decide +kernel

private def box5674_7_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram14_run0.bind (run row5674Orientation.signs 8 0xa291b396a1b3b162b932b2a3ba93b932b396a295b2a3ba93))).map Grid.toRows)
private def box5674_7_gram14_run8 : Option (Grid 12) := box5674_7_gram14_run8Rows.map Grid.ofRows
private theorem box5674_7_gram14_run8_eq : (box5674_7_gram14_run0.bind (run row5674Orientation.signs 8 0xa291b396a1b3b162b932b2a3ba93b932b396a295b2a3ba93)) = box5674_7_gram14_run8 := by decide +kernel

private def box5674_7_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram14_run8.bind (run row5674Orientation.signs 4 0xa291b396a1b3b162))).map Grid.toRows)
private def box5674_7_gram14_run16 : Option (Grid 12) := box5674_7_gram14_run16Rows.map Grid.ofRows
private theorem box5674_7_gram14_run16_eq : (box5674_7_gram14_run8.bind (run row5674Orientation.signs 4 0xa291b396a1b3b162)) = box5674_7_gram14_run16 := by decide +kernel

private theorem box5674_7_gram14_run : box5674_7_gram12_right.bind (run row5674Orientation.signs 20 0xa291b396a1b3b162b932b2a3ba93b932b396a295b2a3ba93a293a193b93295b8a397b396b293b932) = box5674_7_gram14_run16 :=
  run_from_eq row5674Orientation.signs 8 12 0xa291b396a1b3b162b932b2a3ba93b932b396a295b2a3ba93a293a193b93295b8a397b396b293b932 box5674_7_gram14_run0_eq (run_from_eq row5674Orientation.signs 8 4 0xa291b396a1b3b162b932b2a3ba93b932b396a295b2a3ba93 box5674_7_gram14_run8_eq (box5674_7_gram14_run16_eq))

private def box5674_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram14_run16 0 0 7 9 (-183543774278827) false).map Grid.toRows)
private def box5674_7_gram14_left : Option (Grid 12) := box5674_7_gram14_leftRows.map Grid.ofRows
private theorem box5674_7_gram14_left_eq : splitChild? row5674Orientation.signs box5674_7_gram14_run16 0 0 7 9 (-183543774278827) false = box5674_7_gram14_left := by decide +kernel

private def box5674_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram14_run16 0 0 7 9 (-183543774278827) true).map Grid.toRows)
private def box5674_7_gram14_right : Option (Grid 12) := box5674_7_gram14_rightRows.map Grid.ofRows
private theorem box5674_7_gram14_right_eq : splitChild? row5674Orientation.signs box5674_7_gram14_run16 0 0 7 9 (-183543774278827) true = box5674_7_gram14_right := by decide +kernel

private def box5674_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram14_left.bind (run row5674Orientation.signs 1 0x9074))).map Grid.toRows)
private def box5674_7_gram15_run0 : Option (Grid 12) := box5674_7_gram15_run0Rows.map Grid.ofRows
private theorem box5674_7_gram15_run0_eq : (box5674_7_gram14_left.bind (run row5674Orientation.signs 1 0x9074)) = box5674_7_gram15_run0 := by decide +kernel

private theorem box5674_7_gram15_run : box5674_7_gram14_left.bind (run row5674Orientation.signs 1 0x9074) = box5674_7_gram15_run0 :=
  box5674_7_gram15_run0_eq

def box5674_7_gram15 : Tree 12 := .close 1 0x9074
private theorem box5674_7_gram15_checked : box5674_7_gram15.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram15_run (by decide +kernel)

private def box5674_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram14_right.bind (run row5674Orientation.signs 8 0x937272a992a5a295a2b3b2a395a2b3a2ba52a295a2b3b2a395a2ba52a2b3b2a3ba93a397a2b3ba937293))).map Grid.toRows)
private def box5674_7_gram16_run0 : Option (Grid 12) := box5674_7_gram16_run0Rows.map Grid.ofRows
private theorem box5674_7_gram16_run0_eq : (box5674_7_gram14_right.bind (run row5674Orientation.signs 8 0x937272a992a5a295a2b3b2a395a2b3a2ba52a295a2b3b2a395a2ba52a2b3b2a3ba93a397a2b3ba937293)) = box5674_7_gram16_run0 := by decide +kernel

private def box5674_7_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram16_run0.bind (run row5674Orientation.signs 8 0x937272a992a5a295a2b3b2a395a2b3a2ba52a295a2b3b2a395a2))).map Grid.toRows)
private def box5674_7_gram16_run8 : Option (Grid 12) := box5674_7_gram16_run8Rows.map Grid.ofRows
private theorem box5674_7_gram16_run8_eq : (box5674_7_gram16_run0.bind (run row5674Orientation.signs 8 0x937272a992a5a295a2b3b2a395a2b3a2ba52a295a2b3b2a395a2)) = box5674_7_gram16_run8 := by decide +kernel

private def box5674_7_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram16_run8.bind (run row5674Orientation.signs 5 0x937272a992a5a295a2b3))).map Grid.toRows)
private def box5674_7_gram16_run16 : Option (Grid 12) := box5674_7_gram16_run16Rows.map Grid.ofRows
private theorem box5674_7_gram16_run16_eq : (box5674_7_gram16_run8.bind (run row5674Orientation.signs 5 0x937272a992a5a295a2b3)) = box5674_7_gram16_run16 := by decide +kernel

private theorem box5674_7_gram16_run : box5674_7_gram14_right.bind (run row5674Orientation.signs 21 0x937272a992a5a295a2b3b2a395a2b3a2ba52a295a2b3b2a395a2ba52a2b3b2a3ba93a397a2b3ba937293) = box5674_7_gram16_run16 :=
  run_from_eq row5674Orientation.signs 8 13 0x937272a992a5a295a2b3b2a395a2b3a2ba52a295a2b3b2a395a2ba52a2b3b2a3ba93a397a2b3ba937293 box5674_7_gram16_run0_eq (run_from_eq row5674Orientation.signs 8 5 0x937272a992a5a295a2b3b2a395a2b3a2ba52a295a2b3b2a395a2 box5674_7_gram16_run8_eq (box5674_7_gram16_run16_eq))

def box5674_7_gram16 : Tree 12 := .close 21 0x937272a992a5a295a2b3b2a395a2b3a2ba52a295a2b3b2a395a2ba52a2b3b2a3ba93a397a2b3ba937293
private theorem box5674_7_gram16_checked : box5674_7_gram16.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box5674_7_gram16_run (by decide +kernel)

def box5674_7_gram14 : Tree 12 := .split 20 0xa291b396a1b3b162b932b2a3ba93b932b396a295b2a3ba93a293a193b93295b8a397b396b293b932 7 9 (-183543774278827) box5674_7_gram15 box5674_7_gram16
private theorem box5674_7_gram14_checked : box5674_7_gram14.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram14_run box5674_7_gram14_left_eq box5674_7_gram14_right_eq box5674_7_gram15_checked box5674_7_gram16_checked

def box5674_7_gram12 : Tree 12 := .split 0 0x0 3 9 (-157746075917059) box5674_7_gram13 box5674_7_gram14
private theorem box5674_7_gram12_checked : box5674_7_gram12.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram12_run box5674_7_gram12_left_eq box5674_7_gram12_right_eq box5674_7_gram13_checked box5674_7_gram14_checked

def box5674_7_gram4 : Tree 12 := .split 2 0x74a998a7 1 9 (63942655578427) box5674_7_gram5 box5674_7_gram12
theorem box5674_7_gram4_checked : box5674_7_gram4.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box5674_7_gram4_run box5674_7_gram4_left_eq box5674_7_gram4_right_eq box5674_7_gram5_checked box5674_7_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

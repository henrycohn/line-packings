module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box02.Bounds

/-! # Gram checks for row 13231 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box13231_2_gram27_run : box13231_2_gram1_right.bind (run row13231Orientation.signs 0 0x0) = box13231_2_gram1_right :=
  run_from_zero row13231Orientation.signs 0 box13231_2_gram1_right

private def box13231_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram1_right 0 0 3 4 (63039195157742) false).map Grid.toRows)
private def box13231_2_gram27_left : Option (Grid 12) := box13231_2_gram27_leftRows.map Grid.ofRows
private theorem box13231_2_gram27_left_eq : splitChild? row13231Orientation.signs box13231_2_gram1_right 0 0 3 4 (63039195157742) false = box13231_2_gram27_left := by decide +kernel

private def box13231_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram1_right 0 0 3 4 (63039195157742) true).map Grid.toRows)
private def box13231_2_gram27_right : Option (Grid 12) := box13231_2_gram27_rightRows.map Grid.ofRows
private theorem box13231_2_gram27_right_eq : splitChild? row13231Orientation.signs box13231_2_gram1_right 0 0 3 4 (63039195157742) true = box13231_2_gram27_right := by decide +kernel

private def box13231_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram27_left.bind (run row13231Orientation.signs 1 0x54b3))).map Grid.toRows)
private def box13231_2_gram28_run0 : Option (Grid 12) := box13231_2_gram28_run0Rows.map Grid.ofRows
private theorem box13231_2_gram28_run0_eq : (box13231_2_gram27_left.bind (run row13231Orientation.signs 1 0x54b3)) = box13231_2_gram28_run0 := by decide +kernel

private theorem box13231_2_gram28_run : box13231_2_gram27_left.bind (run row13231Orientation.signs 1 0x54b3) = box13231_2_gram28_run0 :=
  box13231_2_gram28_run0_eq

private def box13231_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram28_run0 0 0 4 7 (-59873630852592) false).map Grid.toRows)
private def box13231_2_gram28_left : Option (Grid 12) := box13231_2_gram28_leftRows.map Grid.ofRows
private theorem box13231_2_gram28_left_eq : splitChild? row13231Orientation.signs box13231_2_gram28_run0 0 0 4 7 (-59873630852592) false = box13231_2_gram28_left := by decide +kernel

private def box13231_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram28_run0 0 0 4 7 (-59873630852592) true).map Grid.toRows)
private def box13231_2_gram28_right : Option (Grid 12) := box13231_2_gram28_rightRows.map Grid.ofRows
private theorem box13231_2_gram28_right_eq : splitChild? row13231Orientation.signs box13231_2_gram28_run0 0 0 4 7 (-59873630852592) true = box13231_2_gram28_right := by decide +kernel

private def box13231_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram28_left.bind (run row13231Orientation.signs 3 0xa9b7b1a7ba74))).map Grid.toRows)
private def box13231_2_gram29_run0 : Option (Grid 12) := box13231_2_gram29_run0Rows.map Grid.ofRows
private theorem box13231_2_gram29_run0_eq : (box13231_2_gram28_left.bind (run row13231Orientation.signs 3 0xa9b7b1a7ba74)) = box13231_2_gram29_run0 := by decide +kernel

private theorem box13231_2_gram29_run : box13231_2_gram28_left.bind (run row13231Orientation.signs 3 0xa9b7b1a7ba74) = box13231_2_gram29_run0 :=
  box13231_2_gram29_run0_eq

private def box13231_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram29_run0 0 0 3 4 (39396362540814) false).map Grid.toRows)
private def box13231_2_gram29_left : Option (Grid 12) := box13231_2_gram29_leftRows.map Grid.ofRows
private theorem box13231_2_gram29_left_eq : splitChild? row13231Orientation.signs box13231_2_gram29_run0 0 0 3 4 (39396362540814) false = box13231_2_gram29_left := by decide +kernel

private def box13231_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram29_run0 0 0 3 4 (39396362540814) true).map Grid.toRows)
private def box13231_2_gram29_right : Option (Grid 12) := box13231_2_gram29_rightRows.map Grid.ofRows
private theorem box13231_2_gram29_right_eq : splitChild? row13231Orientation.signs box13231_2_gram29_run0 0 0 3 4 (39396362540814) true = box13231_2_gram29_right := by decide +kernel

private def box13231_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram29_left.bind (run row13231Orientation.signs 20 0x70435043407193747183a0738143704390315120a3b493845384705454b384738453754350434031))).map Grid.toRows)
private def box13231_2_gram30_run0 : Option (Grid 12) := box13231_2_gram30_run0Rows.map Grid.ofRows
private theorem box13231_2_gram30_run0_eq : (box13231_2_gram29_left.bind (run row13231Orientation.signs 20 0x70435043407193747183a0738143704390315120a3b493845384705454b384738453754350434031)) = box13231_2_gram30_run0 := by decide +kernel

private theorem box13231_2_gram30_run : box13231_2_gram29_left.bind (run row13231Orientation.signs 20 0x70435043407193747183a0738143704390315120a3b493845384705454b384738453754350434031) = box13231_2_gram30_run0 :=
  box13231_2_gram30_run0_eq

private def box13231_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram30_run0 0 0 4 7 (-81933681316945) false).map Grid.toRows)
private def box13231_2_gram30_left : Option (Grid 12) := box13231_2_gram30_leftRows.map Grid.ofRows
private theorem box13231_2_gram30_left_eq : splitChild? row13231Orientation.signs box13231_2_gram30_run0 0 0 4 7 (-81933681316945) false = box13231_2_gram30_left := by decide +kernel

private def box13231_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram30_run0 0 0 4 7 (-81933681316945) true).map Grid.toRows)
private def box13231_2_gram30_right : Option (Grid 12) := box13231_2_gram30_rightRows.map Grid.ofRows
private theorem box13231_2_gram30_right_eq : splitChild? row13231Orientation.signs box13231_2_gram30_run0 0 0 4 7 (-81933681316945) true = box13231_2_gram30_right := by decide +kernel

private def box13231_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram30_left.bind (run row13231Orientation.signs 11 0x538454b3a5b7b3a7b0a792a6a394ba74a974b1745174))).map Grid.toRows)
private def box13231_2_gram31_run0 : Option (Grid 12) := box13231_2_gram31_run0Rows.map Grid.ofRows
private theorem box13231_2_gram31_run0_eq : (box13231_2_gram30_left.bind (run row13231Orientation.signs 11 0x538454b3a5b7b3a7b0a792a6a394ba74a974b1745174)) = box13231_2_gram31_run0 := by decide +kernel

private theorem box13231_2_gram31_run : box13231_2_gram30_left.bind (run row13231Orientation.signs 11 0x538454b3a5b7b3a7b0a792a6a394ba74a974b1745174) = box13231_2_gram31_run0 :=
  box13231_2_gram31_run0_eq

private def box13231_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram31_run0 0 0 3 4 (27574946232350) false).map Grid.toRows)
private def box13231_2_gram31_left : Option (Grid 12) := box13231_2_gram31_leftRows.map Grid.ofRows
private theorem box13231_2_gram31_left_eq : splitChild? row13231Orientation.signs box13231_2_gram31_run0 0 0 3 4 (27574946232350) false = box13231_2_gram31_left := by decide +kernel

private def box13231_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram31_run0 0 0 3 4 (27574946232350) true).map Grid.toRows)
private def box13231_2_gram31_right : Option (Grid 12) := box13231_2_gram31_rightRows.map Grid.ofRows
private theorem box13231_2_gram31_right_eq : splitChild? row13231Orientation.signs box13231_2_gram31_run0 0 0 3 4 (27574946232350) true = box13231_2_gram31_right := by decide +kernel

private def box13231_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram31_left.bind (run row13231Orientation.signs 32 0xa096a97460a39043605265a1a0714071612063b9a5b7b697b6a4639461949384a354a15454b371838453b94397437543914381435143704350436052907164a8a5b7b3a793845384a35454b3847384537543914350434031))).map Grid.toRows)
private def box13231_2_gram32_run0 : Option (Grid 12) := box13231_2_gram32_run0Rows.map Grid.ofRows
private theorem box13231_2_gram32_run0_eq : (box13231_2_gram31_left.bind (run row13231Orientation.signs 32 0xa096a97460a39043605265a1a0714071612063b9a5b7b697b6a4639461949384a354a15454b371838453b94397437543914381435143704350436052907164a8a5b7b3a793845384a35454b3847384537543914350434031)) = box13231_2_gram32_run0 := by decide +kernel

private def box13231_2_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram32_run0.bind (run row13231Orientation.signs 12 0xa096a97460a39043605265a1a0714071612063b9a5b7b697))).map Grid.toRows)
private def box13231_2_gram32_run32 : Option (Grid 12) := box13231_2_gram32_run32Rows.map Grid.ofRows
private theorem box13231_2_gram32_run32_eq : (box13231_2_gram32_run0.bind (run row13231Orientation.signs 12 0xa096a97460a39043605265a1a0714071612063b9a5b7b697)) = box13231_2_gram32_run32 := by decide +kernel

private theorem box13231_2_gram32_run : box13231_2_gram31_left.bind (run row13231Orientation.signs 44 0xa096a97460a39043605265a1a0714071612063b9a5b7b697b6a4639461949384a354a15454b371838453b94397437543914381435143704350436052907164a8a5b7b3a793845384a35454b3847384537543914350434031) = box13231_2_gram32_run32 :=
  run_from_eq row13231Orientation.signs 32 12 0xa096a97460a39043605265a1a0714071612063b9a5b7b697b6a4639461949384a354a15454b371838453b94397437543914381435143704350436052907164a8a5b7b3a793845384a35454b3847384537543914350434031 box13231_2_gram32_run0_eq (box13231_2_gram32_run32_eq)

def box13231_2_gram32 : Tree 12 := .close 44 0xa096a97460a39043605265a1a0714071612063b9a5b7b697b6a4639461949384a354a15454b371838453b94397437543914381435143704350436052907164a8a5b7b3a793845384a35454b3847384537543914350434031
private theorem box13231_2_gram32_checked : box13231_2_gram32.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram31_left = true :=
  Tree.checkToFrom_close_eq box13231_2_gram32_run (by decide +kernel)

private def box13231_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram31_right.bind (run row13231Orientation.signs 19 0xa29692b3b943a251b2502150a5b7b3a7a1b49384a354847384537543b1435143b04350434031))).map Grid.toRows)
private def box13231_2_gram33_run0 : Option (Grid 12) := box13231_2_gram33_run0Rows.map Grid.ofRows
private theorem box13231_2_gram33_run0_eq : (box13231_2_gram31_right.bind (run row13231Orientation.signs 19 0xa29692b3b943a251b2502150a5b7b3a7a1b49384a354847384537543b1435143b04350434031)) = box13231_2_gram33_run0 := by decide +kernel

private theorem box13231_2_gram33_run : box13231_2_gram31_right.bind (run row13231Orientation.signs 19 0xa29692b3b943a251b2502150a5b7b3a7a1b49384a354847384537543b1435143b04350434031) = box13231_2_gram33_run0 :=
  box13231_2_gram33_run0_eq

def box13231_2_gram33 : Tree 12 := .close 19 0xa29692b3b943a251b2502150a5b7b3a7a1b49384a354847384537543b1435143b04350434031
private theorem box13231_2_gram33_checked : box13231_2_gram33.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram31_right = true :=
  Tree.checkToFrom_close_eq box13231_2_gram33_run (by decide +kernel)

def box13231_2_gram31 : Tree 12 := .split 11 0x538454b3a5b7b3a7b0a792a6a394ba74a974b1745174 3 4 (27574946232350) box13231_2_gram32 box13231_2_gram33
private theorem box13231_2_gram31_checked : box13231_2_gram31.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram30_left = true :=
  Tree.checkToFrom_split_eq box13231_2_gram31_run box13231_2_gram31_left_eq box13231_2_gram31_right_eq box13231_2_gram32_checked box13231_2_gram33_checked

private def box13231_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram30_right.bind (run row13231Orientation.signs 28 0x90a6a096a974a0747483845397437043605290714071403190a643855384a974937453749174a07454838473974371437043504360524071))).map Grid.toRows)
private def box13231_2_gram34_run0 : Option (Grid 12) := box13231_2_gram34_run0Rows.map Grid.ofRows
private theorem box13231_2_gram34_run0_eq : (box13231_2_gram30_right.bind (run row13231Orientation.signs 28 0x90a6a096a974a0747483845397437043605290714071403190a643855384a974937453749174a07454838473974371437043504360524071)) = box13231_2_gram34_run0 := by decide +kernel

private theorem box13231_2_gram34_run : box13231_2_gram30_right.bind (run row13231Orientation.signs 28 0x90a6a096a974a0747483845397437043605290714071403190a643855384a974937453749174a07454838473974371437043504360524071) = box13231_2_gram34_run0 :=
  box13231_2_gram34_run0_eq

def box13231_2_gram34 : Tree 12 := .close 28 0x90a6a096a974a0747483845397437043605290714071403190a643855384a974937453749174a07454838473974371437043504360524071
private theorem box13231_2_gram34_checked : box13231_2_gram34.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram30_right = true :=
  Tree.checkToFrom_close_eq box13231_2_gram34_run (by decide +kernel)

def box13231_2_gram30 : Tree 12 := .split 20 0x70435043407193747183a0738143704390315120a3b493845384705454b384738453754350434031 4 7 (-81933681316945) box13231_2_gram31 box13231_2_gram34
private theorem box13231_2_gram30_checked : box13231_2_gram30.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram29_left = true :=
  Tree.checkToFrom_split_eq box13231_2_gram30_run box13231_2_gram30_left_eq box13231_2_gram30_right_eq box13231_2_gram31_checked box13231_2_gram34_checked

private def box13231_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram29_right.bind (run row13231Orientation.signs 8 0xa3545140a5b7845375435043b0414031))).map Grid.toRows)
private def box13231_2_gram35_run0 : Option (Grid 12) := box13231_2_gram35_run0Rows.map Grid.ofRows
private theorem box13231_2_gram35_run0_eq : (box13231_2_gram29_right.bind (run row13231Orientation.signs 8 0xa3545140a5b7845375435043b0414031)) = box13231_2_gram35_run0 := by decide +kernel

private theorem box13231_2_gram35_run : box13231_2_gram29_right.bind (run row13231Orientation.signs 8 0xa3545140a5b7845375435043b0414031) = box13231_2_gram35_run0 :=
  box13231_2_gram35_run0_eq

private def box13231_2_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram35_run0 0 0 4 7 (-81933681316945) false).map Grid.toRows)
private def box13231_2_gram35_left : Option (Grid 12) := box13231_2_gram35_leftRows.map Grid.ofRows
private theorem box13231_2_gram35_left_eq : splitChild? row13231Orientation.signs box13231_2_gram35_run0 0 0 4 7 (-81933681316945) false = box13231_2_gram35_left := by decide +kernel

private def box13231_2_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram35_run0 0 0 4 7 (-81933681316945) true).map Grid.toRows)
private def box13231_2_gram35_right : Option (Grid 12) := box13231_2_gram35_rightRows.map Grid.ofRows
private theorem box13231_2_gram35_right_eq : splitChild? row13231Orientation.signs box13231_2_gram35_run0 0 0 4 7 (-81933681316945) true = box13231_2_gram35_right := by decide +kernel

private def box13231_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram35_left.bind (run row13231Orientation.signs 32 0x321032ba32b9219792a6a29672b592b3b25372a1a25172a03240214042a6a2969285a0b495a4b254825454b35143b0434250504342512150a5b7b3a7a35454b3754351435043b3a7a35454b3a5b7b3a7a3b4a1b49384ba74a974b374a374b17491748473754371437043))).map Grid.toRows)
private def box13231_2_gram36_run0 : Option (Grid 12) := box13231_2_gram36_run0Rows.map Grid.ofRows
private theorem box13231_2_gram36_run0_eq : (box13231_2_gram35_left.bind (run row13231Orientation.signs 32 0x321032ba32b9219792a6a29672b592b3b25372a1a25172a03240214042a6a2969285a0b495a4b254825454b35143b0434250504342512150a5b7b3a7a35454b3754351435043b3a7a35454b3a5b7b3a7a3b4a1b49384ba74a974b374a374b17491748473754371437043)) = box13231_2_gram36_run0 := by decide +kernel

private def box13231_2_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram36_run0.bind (run row13231Orientation.signs 21 0x321032ba32b9219792a6a29672b592b3b25372a1a25172a03240214042a6a2969285a0b495a4b2548254))).map Grid.toRows)
private def box13231_2_gram36_run32 : Option (Grid 12) := box13231_2_gram36_run32Rows.map Grid.ofRows
private theorem box13231_2_gram36_run32_eq : (box13231_2_gram36_run0.bind (run row13231Orientation.signs 21 0x321032ba32b9219792a6a29672b592b3b25372a1a25172a03240214042a6a2969285a0b495a4b2548254)) = box13231_2_gram36_run32 := by decide +kernel

private theorem box13231_2_gram36_run : box13231_2_gram35_left.bind (run row13231Orientation.signs 53 0x321032ba32b9219792a6a29672b592b3b25372a1a25172a03240214042a6a2969285a0b495a4b254825454b35143b0434250504342512150a5b7b3a7a35454b3754351435043b3a7a35454b3a5b7b3a7a3b4a1b49384ba74a974b374a374b17491748473754371437043) = box13231_2_gram36_run32 :=
  run_from_eq row13231Orientation.signs 32 21 0x321032ba32b9219792a6a29672b592b3b25372a1a25172a03240214042a6a2969285a0b495a4b254825454b35143b0434250504342512150a5b7b3a7a35454b3754351435043b3a7a35454b3a5b7b3a7a3b4a1b49384ba74a974b374a374b17491748473754371437043 box13231_2_gram36_run0_eq (box13231_2_gram36_run32_eq)

def box13231_2_gram36 : Tree 12 := .close 53 0x321032ba32b9219792a6a29672b592b3b25372a1a25172a03240214042a6a2969285a0b495a4b254825454b35143b0434250504342512150a5b7b3a7a35454b3754351435043b3a7a35454b3a5b7b3a7a3b4a1b49384ba74a974b374a374b17491748473754371437043
private theorem box13231_2_gram36_checked : box13231_2_gram36.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram35_left = true :=
  Tree.checkToFrom_close_eq box13231_2_gram36_run (by decide +kernel)

private def box13231_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram35_right.bind (run row13231Orientation.signs 31 0x92a6a285825492b3b25342503240a5b742a6a29692b34251b2502150b94375435143b0435043b3a7a3945384937454b3b3a7a3949384ba74a974a3748473))).map Grid.toRows)
private def box13231_2_gram37_run0 : Option (Grid 12) := box13231_2_gram37_run0Rows.map Grid.ofRows
private theorem box13231_2_gram37_run0_eq : (box13231_2_gram35_right.bind (run row13231Orientation.signs 31 0x92a6a285825492b3b25342503240a5b742a6a29692b34251b2502150b94375435143b0435043b3a7a3945384937454b3b3a7a3949384ba74a974a3748473)) = box13231_2_gram37_run0 := by decide +kernel

private theorem box13231_2_gram37_run : box13231_2_gram35_right.bind (run row13231Orientation.signs 31 0x92a6a285825492b3b25342503240a5b742a6a29692b34251b2502150b94375435143b0435043b3a7a3945384937454b3b3a7a3949384ba74a974a3748473) = box13231_2_gram37_run0 :=
  box13231_2_gram37_run0_eq

def box13231_2_gram37 : Tree 12 := .close 31 0x92a6a285825492b3b25342503240a5b742a6a29692b34251b2502150b94375435143b0435043b3a7a3945384937454b3b3a7a3949384ba74a974a3748473
private theorem box13231_2_gram37_checked : box13231_2_gram37.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram35_right = true :=
  Tree.checkToFrom_close_eq box13231_2_gram37_run (by decide +kernel)

def box13231_2_gram35 : Tree 12 := .split 8 0xa3545140a5b7845375435043b0414031 4 7 (-81933681316945) box13231_2_gram36 box13231_2_gram37
private theorem box13231_2_gram35_checked : box13231_2_gram35.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram29_right = true :=
  Tree.checkToFrom_split_eq box13231_2_gram35_run box13231_2_gram35_left_eq box13231_2_gram35_right_eq box13231_2_gram36_checked box13231_2_gram37_checked

def box13231_2_gram29 : Tree 12 := .split 3 0xa9b7b1a7ba74 3 4 (39396362540814) box13231_2_gram30 box13231_2_gram35
private theorem box13231_2_gram29_checked : box13231_2_gram29.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram28_left = true :=
  Tree.checkToFrom_split_eq box13231_2_gram29_run box13231_2_gram29_left_eq box13231_2_gram29_right_eq box13231_2_gram30_checked box13231_2_gram35_checked

private def box13231_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram28_right.bind (run row13231Orientation.signs 3 0xba7474baba74))).map Grid.toRows)
private def box13231_2_gram38_run0 : Option (Grid 12) := box13231_2_gram38_run0Rows.map Grid.ofRows
private theorem box13231_2_gram38_run0_eq : (box13231_2_gram28_right.bind (run row13231Orientation.signs 3 0xba7474baba74)) = box13231_2_gram38_run0 := by decide +kernel

private theorem box13231_2_gram38_run : box13231_2_gram28_right.bind (run row13231Orientation.signs 3 0xba7474baba74) = box13231_2_gram38_run0 :=
  box13231_2_gram38_run0_eq

def box13231_2_gram38 : Tree 12 := .close 3 0xba7474baba74
private theorem box13231_2_gram38_checked : box13231_2_gram38.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram28_right = true :=
  Tree.checkToFrom_close_eq box13231_2_gram38_run (by decide +kernel)

def box13231_2_gram28 : Tree 12 := .split 1 0x54b3 4 7 (-59873630852592) box13231_2_gram29 box13231_2_gram38
private theorem box13231_2_gram28_checked : box13231_2_gram28.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram27_left = true :=
  Tree.checkToFrom_split_eq box13231_2_gram28_run box13231_2_gram28_left_eq box13231_2_gram28_right_eq box13231_2_gram29_checked box13231_2_gram38_checked

private theorem box13231_2_gram39_run : box13231_2_gram27_right.bind (run row13231Orientation.signs 0 0x0) = box13231_2_gram27_right :=
  run_from_zero row13231Orientation.signs 0 box13231_2_gram27_right

private def box13231_2_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram27_right 0 0 4 7 (-59873630852592) false).map Grid.toRows)
private def box13231_2_gram39_left : Option (Grid 12) := box13231_2_gram39_leftRows.map Grid.ofRows
private theorem box13231_2_gram39_left_eq : splitChild? row13231Orientation.signs box13231_2_gram27_right 0 0 4 7 (-59873630852592) false = box13231_2_gram39_left := by decide +kernel

private def box13231_2_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram27_right 0 0 4 7 (-59873630852592) true).map Grid.toRows)
private def box13231_2_gram39_right : Option (Grid 12) := box13231_2_gram39_rightRows.map Grid.ofRows
private theorem box13231_2_gram39_right_eq : splitChild? row13231Orientation.signs box13231_2_gram27_right 0 0 4 7 (-59873630852592) true = box13231_2_gram39_right := by decide +kernel

private def box13231_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram39_left.bind (run row13231Orientation.signs 4 0xb041a9b7b1a7ba74))).map Grid.toRows)
private def box13231_2_gram40_run0 : Option (Grid 12) := box13231_2_gram40_run0Rows.map Grid.ofRows
private theorem box13231_2_gram40_run0_eq : (box13231_2_gram39_left.bind (run row13231Orientation.signs 4 0xb041a9b7b1a7ba74)) = box13231_2_gram40_run0 := by decide +kernel

private theorem box13231_2_gram40_run : box13231_2_gram39_left.bind (run row13231Orientation.signs 4 0xb041a9b7b1a7ba74) = box13231_2_gram40_run0 :=
  box13231_2_gram40_run0_eq

private def box13231_2_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram40_run0 0 0 3 4 (86682027774670) false).map Grid.toRows)
private def box13231_2_gram40_left : Option (Grid 12) := box13231_2_gram40_leftRows.map Grid.ofRows
private theorem box13231_2_gram40_left_eq : splitChild? row13231Orientation.signs box13231_2_gram40_run0 0 0 3 4 (86682027774670) false = box13231_2_gram40_left := by decide +kernel

private def box13231_2_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram40_run0 0 0 3 4 (86682027774670) true).map Grid.toRows)
private def box13231_2_gram40_right : Option (Grid 12) := box13231_2_gram40_rightRows.map Grid.ofRows
private theorem box13231_2_gram40_right_eq : splitChild? row13231Orientation.signs box13231_2_gram40_run0 0 0 3 4 (86682027774670) true = box13231_2_gram40_right := by decide +kernel

private def box13231_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram40_left.bind (run row13231Orientation.signs 6 0x72304210b043704390414031))).map Grid.toRows)
private def box13231_2_gram41_run0 : Option (Grid 12) := box13231_2_gram41_run0Rows.map Grid.ofRows
private theorem box13231_2_gram41_run0_eq : (box13231_2_gram40_left.bind (run row13231Orientation.signs 6 0x72304210b043704390414031)) = box13231_2_gram41_run0 := by decide +kernel

private theorem box13231_2_gram41_run : box13231_2_gram40_left.bind (run row13231Orientation.signs 6 0x72304210b043704390414031) = box13231_2_gram41_run0 :=
  box13231_2_gram41_run0_eq

private def box13231_2_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram41_run0 0 0 4 7 (-81933681316945) false).map Grid.toRows)
private def box13231_2_gram41_left : Option (Grid 12) := box13231_2_gram41_leftRows.map Grid.ofRows
private theorem box13231_2_gram41_left_eq : splitChild? row13231Orientation.signs box13231_2_gram41_run0 0 0 4 7 (-81933681316945) false = box13231_2_gram41_left := by decide +kernel

private def box13231_2_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram41_run0 0 0 4 7 (-81933681316945) true).map Grid.toRows)
private def box13231_2_gram41_right : Option (Grid 12) := box13231_2_gram41_rightRows.map Grid.ofRows
private theorem box13231_2_gram41_right_eq : splitChild? row13231Orientation.signs box13231_2_gram41_run0 0 0 4 7 (-81933681316945) true = box13231_2_gram41_right := by decide +kernel

private def box13231_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram41_left.bind (run row13231Orientation.signs 8 0x54b3649792a6a296a3b4b9a4ba74a974))).map Grid.toRows)
private def box13231_2_gram42_run0 : Option (Grid 12) := box13231_2_gram42_run0Rows.map Grid.ofRows
private theorem box13231_2_gram42_run0_eq : (box13231_2_gram41_left.bind (run row13231Orientation.signs 8 0x54b3649792a6a296a3b4b9a4ba74a974)) = box13231_2_gram42_run0 := by decide +kernel

private theorem box13231_2_gram42_run : box13231_2_gram41_left.bind (run row13231Orientation.signs 8 0x54b3649792a6a296a3b4b9a4ba74a974) = box13231_2_gram42_run0 :=
  box13231_2_gram42_run0_eq

private def box13231_2_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram42_run0 0 0 3 4 (74860611466206) false).map Grid.toRows)
private def box13231_2_gram42_left : Option (Grid 12) := box13231_2_gram42_leftRows.map Grid.ofRows
private theorem box13231_2_gram42_left_eq : splitChild? row13231Orientation.signs box13231_2_gram42_run0 0 0 3 4 (74860611466206) false = box13231_2_gram42_left := by decide +kernel

private def box13231_2_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram42_run0 0 0 3 4 (74860611466206) true).map Grid.toRows)
private def box13231_2_gram42_right : Option (Grid 12) := box13231_2_gram42_rightRows.map Grid.ofRows
private theorem box13231_2_gram42_right_eq : splitChild? row13231Orientation.signs box13231_2_gram42_run0 0 0 3 4 (74860611466206) true = box13231_2_gram42_right := by decide +kernel

private def box13231_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram42_left.bind (run row13231Orientation.signs 27 0x321032ba21a7a296a3b4a1b4a2b392b3b253b14332b072a032a0b2507230b3a7a0b4a3949384a374b07484737143b043704350434031))).map Grid.toRows)
private def box13231_2_gram43_run0 : Option (Grid 12) := box13231_2_gram43_run0Rows.map Grid.ofRows
private theorem box13231_2_gram43_run0_eq : (box13231_2_gram42_left.bind (run row13231Orientation.signs 27 0x321032ba21a7a296a3b4a1b4a2b392b3b253b14332b072a032a0b2507230b3a7a0b4a3949384a374b07484737143b043704350434031)) = box13231_2_gram43_run0 := by decide +kernel

private theorem box13231_2_gram43_run : box13231_2_gram42_left.bind (run row13231Orientation.signs 27 0x321032ba21a7a296a3b4a1b4a2b392b3b253b14332b072a032a0b2507230b3a7a0b4a3949384a374b07484737143b043704350434031) = box13231_2_gram43_run0 :=
  box13231_2_gram43_run0_eq

def box13231_2_gram43 : Tree 12 := .close 27 0x321032ba21a7a296a3b4a1b4a2b392b3b253b14332b072a032a0b2507230b3a7a0b4a3949384a374b07484737143b043704350434031
private theorem box13231_2_gram43_checked : box13231_2_gram43.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram42_left = true :=
  Tree.checkToFrom_close_eq box13231_2_gram43_run (by decide +kernel)

private def box13231_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram42_right.bind (run row13231Orientation.signs 32 0x409290525042927142507240213054203210219792a642a6a29695b354b3927172a0a23072304210b3a7a3b4a0b49384b374a3749174b074907484737143b043704350434031))).map Grid.toRows)
private def box13231_2_gram44_run0 : Option (Grid 12) := box13231_2_gram44_run0Rows.map Grid.ofRows
private theorem box13231_2_gram44_run0_eq : (box13231_2_gram42_right.bind (run row13231Orientation.signs 32 0x409290525042927142507240213054203210219792a642a6a29695b354b3927172a0a23072304210b3a7a3b4a0b49384b374a3749174b074907484737143b043704350434031)) = box13231_2_gram44_run0 := by decide +kernel

private def box13231_2_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram44_run0.bind (run row13231Orientation.signs 3 0x409290525042))).map Grid.toRows)
private def box13231_2_gram44_run32 : Option (Grid 12) := box13231_2_gram44_run32Rows.map Grid.ofRows
private theorem box13231_2_gram44_run32_eq : (box13231_2_gram44_run0.bind (run row13231Orientation.signs 3 0x409290525042)) = box13231_2_gram44_run32 := by decide +kernel

private theorem box13231_2_gram44_run : box13231_2_gram42_right.bind (run row13231Orientation.signs 35 0x409290525042927142507240213054203210219792a642a6a29695b354b3927172a0a23072304210b3a7a3b4a0b49384b374a3749174b074907484737143b043704350434031) = box13231_2_gram44_run32 :=
  run_from_eq row13231Orientation.signs 32 3 0x409290525042927142507240213054203210219792a642a6a29695b354b3927172a0a23072304210b3a7a3b4a0b49384b374a3749174b074907484737143b043704350434031 box13231_2_gram44_run0_eq (box13231_2_gram44_run32_eq)

def box13231_2_gram44 : Tree 12 := .close 35 0x409290525042927142507240213054203210219792a642a6a29695b354b3927172a0a23072304210b3a7a3b4a0b49384b374a3749174b074907484737143b043704350434031
private theorem box13231_2_gram44_checked : box13231_2_gram44.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram42_right = true :=
  Tree.checkToFrom_close_eq box13231_2_gram44_run (by decide +kernel)

def box13231_2_gram42 : Tree 12 := .split 8 0x54b3649792a6a296a3b4b9a4ba74a974 3 4 (74860611466206) box13231_2_gram43 box13231_2_gram44
private theorem box13231_2_gram42_checked : box13231_2_gram42.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram41_left = true :=
  Tree.checkToFrom_split_eq box13231_2_gram42_run box13231_2_gram42_left_eq box13231_2_gram42_right_eq box13231_2_gram43_checked box13231_2_gram44_checked

private def box13231_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram41_right.bind (run row13231Orientation.signs 32 0xa294a2b392b342b3b253324042a6a2964253927172a03240b3a742a6a296a394a374937454b3927172a0934092a6a296a3b4a0b4ba74a9749174b074907471437043))).map Grid.toRows)
private def box13231_2_gram45_run0 : Option (Grid 12) := box13231_2_gram45_run0Rows.map Grid.ofRows
private theorem box13231_2_gram45_run0_eq : (box13231_2_gram41_right.bind (run row13231Orientation.signs 32 0xa294a2b392b342b3b253324042a6a2964253927172a03240b3a742a6a296a394a374937454b3927172a0934092a6a296a3b4a0b4ba74a9749174b074907471437043)) = box13231_2_gram45_run0 := by decide +kernel

private def box13231_2_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram45_run0.bind (run row13231Orientation.signs 1 0xa294))).map Grid.toRows)
private def box13231_2_gram45_run32 : Option (Grid 12) := box13231_2_gram45_run32Rows.map Grid.ofRows
private theorem box13231_2_gram45_run32_eq : (box13231_2_gram45_run0.bind (run row13231Orientation.signs 1 0xa294)) = box13231_2_gram45_run32 := by decide +kernel

private theorem box13231_2_gram45_run : box13231_2_gram41_right.bind (run row13231Orientation.signs 33 0xa294a2b392b342b3b253324042a6a2964253927172a03240b3a742a6a296a394a374937454b3927172a0934092a6a296a3b4a0b4ba74a9749174b074907471437043) = box13231_2_gram45_run32 :=
  run_from_eq row13231Orientation.signs 32 1 0xa294a2b392b342b3b253324042a6a2964253927172a03240b3a742a6a296a394a374937454b3927172a0934092a6a296a3b4a0b4ba74a9749174b074907471437043 box13231_2_gram45_run0_eq (box13231_2_gram45_run32_eq)

def box13231_2_gram45 : Tree 12 := .close 33 0xa294a2b392b342b3b253324042a6a2964253927172a03240b3a742a6a296a394a374937454b3927172a0934092a6a296a3b4a0b4ba74a9749174b074907471437043
private theorem box13231_2_gram45_checked : box13231_2_gram45.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram41_right = true :=
  Tree.checkToFrom_close_eq box13231_2_gram45_run (by decide +kernel)

def box13231_2_gram41 : Tree 12 := .split 6 0x72304210b043704390414031 4 7 (-81933681316945) box13231_2_gram42 box13231_2_gram45
private theorem box13231_2_gram41_checked : box13231_2_gram41.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram40_left = true :=
  Tree.checkToFrom_split_eq box13231_2_gram41_run box13231_2_gram41_left_eq box13231_2_gram41_right_eq box13231_2_gram42_checked box13231_2_gram45_checked

private def box13231_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram40_right.bind (run row13231Orientation.signs 10 0x4031431070838043403143108473403143104031))).map Grid.toRows)
private def box13231_2_gram46_run0 : Option (Grid 12) := box13231_2_gram46_run0Rows.map Grid.ofRows
private theorem box13231_2_gram46_run0_eq : (box13231_2_gram40_right.bind (run row13231Orientation.signs 10 0x4031431070838043403143108473403143104031)) = box13231_2_gram46_run0 := by decide +kernel

private theorem box13231_2_gram46_run : box13231_2_gram40_right.bind (run row13231Orientation.signs 10 0x4031431070838043403143108473403143104031) = box13231_2_gram46_run0 :=
  box13231_2_gram46_run0_eq

private def box13231_2_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram46_run0 0 0 4 7 (-81933681316945) false).map Grid.toRows)
private def box13231_2_gram46_left : Option (Grid 12) := box13231_2_gram46_leftRows.map Grid.ofRows
private theorem box13231_2_gram46_left_eq : splitChild? row13231Orientation.signs box13231_2_gram46_run0 0 0 4 7 (-81933681316945) false = box13231_2_gram46_left := by decide +kernel

private def box13231_2_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram46_run0 0 0 4 7 (-81933681316945) true).map Grid.toRows)
private def box13231_2_gram46_right : Option (Grid 12) := box13231_2_gram46_rightRows.map Grid.ofRows
private theorem box13231_2_gram46_right_eq : splitChild? row13231Orientation.signs box13231_2_gram46_run0 0 0 4 7 (-81933681316945) true = box13231_2_gram46_right := by decide +kernel

private def box13231_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram46_left.bind (run row13231Orientation.signs 19 0x9721213072103210219792a672a0a2307230a296a0b4ba74a974a37491747143b04370434310))).map Grid.toRows)
private def box13231_2_gram47_run0 : Option (Grid 12) := box13231_2_gram47_run0Rows.map Grid.ofRows
private theorem box13231_2_gram47_run0_eq : (box13231_2_gram46_left.bind (run row13231Orientation.signs 19 0x9721213072103210219792a672a0a2307230a296a0b4ba74a974a37491747143b04370434310)) = box13231_2_gram47_run0 := by decide +kernel

private theorem box13231_2_gram47_run : box13231_2_gram46_left.bind (run row13231Orientation.signs 19 0x9721213072103210219792a672a0a2307230a296a0b4ba74a974a37491747143b04370434310) = box13231_2_gram47_run0 :=
  box13231_2_gram47_run0_eq

def box13231_2_gram47 : Tree 12 := .close 19 0x9721213072103210219792a672a0a2307230a296a0b4ba74a974a37491747143b04370434310
private theorem box13231_2_gram47_checked : box13231_2_gram47.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram46_left = true :=
  Tree.checkToFrom_close_eq box13231_2_gram47_run (by decide +kernel)

private def box13231_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram46_right.bind (run row13231Orientation.signs 17 0x3120219792a69174714372a0a2307230a296a0b4a3949384a974b0748473b0437043))).map Grid.toRows)
private def box13231_2_gram48_run0 : Option (Grid 12) := box13231_2_gram48_run0Rows.map Grid.ofRows
private theorem box13231_2_gram48_run0_eq : (box13231_2_gram46_right.bind (run row13231Orientation.signs 17 0x3120219792a69174714372a0a2307230a296a0b4a3949384a974b0748473b0437043)) = box13231_2_gram48_run0 := by decide +kernel

private theorem box13231_2_gram48_run : box13231_2_gram46_right.bind (run row13231Orientation.signs 17 0x3120219792a69174714372a0a2307230a296a0b4a3949384a974b0748473b0437043) = box13231_2_gram48_run0 :=
  box13231_2_gram48_run0_eq

def box13231_2_gram48 : Tree 12 := .close 17 0x3120219792a69174714372a0a2307230a296a0b4a3949384a974b0748473b0437043
private theorem box13231_2_gram48_checked : box13231_2_gram48.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram46_right = true :=
  Tree.checkToFrom_close_eq box13231_2_gram48_run (by decide +kernel)

def box13231_2_gram46 : Tree 12 := .split 10 0x4031431070838043403143108473403143104031 4 7 (-81933681316945) box13231_2_gram47 box13231_2_gram48
private theorem box13231_2_gram46_checked : box13231_2_gram46.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram40_right = true :=
  Tree.checkToFrom_split_eq box13231_2_gram46_run box13231_2_gram46_left_eq box13231_2_gram46_right_eq box13231_2_gram47_checked box13231_2_gram48_checked

def box13231_2_gram40 : Tree 12 := .split 4 0xb041a9b7b1a7ba74 3 4 (86682027774670) box13231_2_gram41 box13231_2_gram46
private theorem box13231_2_gram40_checked : box13231_2_gram40.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram39_left = true :=
  Tree.checkToFrom_split_eq box13231_2_gram40_run box13231_2_gram40_left_eq box13231_2_gram40_right_eq box13231_2_gram41_checked box13231_2_gram46_checked

private def box13231_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram39_right.bind (run row13231Orientation.signs 3 0xba7474baba74))).map Grid.toRows)
private def box13231_2_gram49_run0 : Option (Grid 12) := box13231_2_gram49_run0Rows.map Grid.ofRows
private theorem box13231_2_gram49_run0_eq : (box13231_2_gram39_right.bind (run row13231Orientation.signs 3 0xba7474baba74)) = box13231_2_gram49_run0 := by decide +kernel

private theorem box13231_2_gram49_run : box13231_2_gram39_right.bind (run row13231Orientation.signs 3 0xba7474baba74) = box13231_2_gram49_run0 :=
  box13231_2_gram49_run0_eq

def box13231_2_gram49 : Tree 12 := .close 3 0xba7474baba74
private theorem box13231_2_gram49_checked : box13231_2_gram49.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram39_right = true :=
  Tree.checkToFrom_close_eq box13231_2_gram49_run (by decide +kernel)

def box13231_2_gram39 : Tree 12 := .split 0 0x0 4 7 (-59873630852592) box13231_2_gram40 box13231_2_gram49
private theorem box13231_2_gram39_checked : box13231_2_gram39.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram27_right = true :=
  Tree.checkToFrom_split_eq box13231_2_gram39_run box13231_2_gram39_left_eq box13231_2_gram39_right_eq box13231_2_gram40_checked box13231_2_gram49_checked

def box13231_2_gram27 : Tree 12 := .split 0 0x0 3 4 (63039195157742) box13231_2_gram28 box13231_2_gram39
theorem box13231_2_gram27_checked : box13231_2_gram27.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box13231_2_gram27_run box13231_2_gram27_left_eq box13231_2_gram27_right_eq box13231_2_gram28_checked box13231_2_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

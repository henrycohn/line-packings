module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27020 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27020_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27020Pattern row27020Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box27020_5_start : Option (Grid 12) := box27020_5_startRows.map Grid.ofRows
private theorem box27020_5_start_eq : (some (angleStart row27020Pattern row27020Cuts (205635062673177, 206004498580110))) = box27020_5_start := by decide +kernel

private def box27020_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_5_start.bind (run row27020Orientation.signs 18 0x93413210b495749591542150541050415021215054917395b195719592759154a1525491))).map Grid.toRows)
private def box27020_5_gram0_run0 : Option (Grid 12) := box27020_5_gram0_run0Rows.map Grid.ofRows
private theorem box27020_5_gram0_run0_eq : (box27020_5_start.bind (run row27020Orientation.signs 18 0x93413210b495749591542150541050415021215054917395b195719592759154a1525491)) = box27020_5_gram0_run0 := by decide +kernel

private theorem box27020_5_gram0_run : box27020_5_start.bind (run row27020Orientation.signs 18 0x93413210b495749591542150541050415021215054917395b195719592759154a1525491) = box27020_5_gram0_run0 :=
  box27020_5_gram0_run0_eq

private def box27020_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_5_gram0_run0 0 0 1 7 (-112963037633473) false).map Grid.toRows)
private def box27020_5_gram0_left : Option (Grid 12) := box27020_5_gram0_leftRows.map Grid.ofRows
private theorem box27020_5_gram0_left_eq : splitChild? row27020Orientation.signs box27020_5_gram0_run0 0 0 1 7 (-112963037633473) false = box27020_5_gram0_left := by decide +kernel

private def box27020_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_5_gram0_run0 0 0 1 7 (-112963037633473) true).map Grid.toRows)
private def box27020_5_gram0_right : Option (Grid 12) := box27020_5_gram0_rightRows.map Grid.ofRows
private theorem box27020_5_gram0_right_eq : splitChild? row27020Orientation.signs box27020_5_gram0_run0 0 0 1 7 (-112963037633473) true = box27020_5_gram0_right := by decide +kernel

private def box27020_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_5_gram0_left.bind (run row27020Orientation.signs 32 0xa192913292a1a29193412130321021a992b63295b25392539143935293412130321092b63295b2539143b372935293417341213032103295b394b2539143745193412130b4953295b394914393415410b597b38791439352934173415021321092a621a5a175975391439352745196a7a28792a6a28671a5a7818271))).map Grid.toRows)
private def box27020_5_gram1_run0 : Option (Grid 12) := box27020_5_gram1_run0Rows.map Grid.ofRows
private theorem box27020_5_gram1_run0_eq : (box27020_5_gram0_left.bind (run row27020Orientation.signs 32 0xa192913292a1a29193412130321021a992b63295b25392539143935293412130321092b63295b2539143b372935293417341213032103295b394b2539143745193412130b4953295b394914393415410b597b38791439352934173415021321092a621a5a175975391439352745196a7a28792a6a28671a5a7818271)) = box27020_5_gram1_run0 := by decide +kernel

private def box27020_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_5_gram1_run0.bind (run row27020Orientation.signs 30 0xa192913292a1a29193412130321021a992b63295b25392539143935293412130321092b63295b2539143b372935293417341213032103295b394b253))).map Grid.toRows)
private def box27020_5_gram1_run32 : Option (Grid 12) := box27020_5_gram1_run32Rows.map Grid.ofRows
private theorem box27020_5_gram1_run32_eq : (box27020_5_gram1_run0.bind (run row27020Orientation.signs 30 0xa192913292a1a29193412130321021a992b63295b25392539143935293412130321092b63295b2539143b372935293417341213032103295b394b253)) = box27020_5_gram1_run32 := by decide +kernel

private theorem box27020_5_gram1_run : box27020_5_gram0_left.bind (run row27020Orientation.signs 62 0xa192913292a1a29193412130321021a992b63295b25392539143935293412130321092b63295b2539143b372935293417341213032103295b394b2539143745193412130b4953295b394914393415410b597b38791439352934173415021321092a621a5a175975391439352745196a7a28792a6a28671a5a7818271) = box27020_5_gram1_run32 :=
  run_from_eq row27020Orientation.signs 32 30 0xa192913292a1a29193412130321021a992b63295b25392539143935293412130321092b63295b2539143b372935293417341213032103295b394b2539143745193412130b4953295b394914393415410b597b38791439352934173415021321092a621a5a175975391439352745196a7a28792a6a28671a5a7818271 box27020_5_gram1_run0_eq (box27020_5_gram1_run32_eq)

def box27020_5_gram1 : Tree 12 := .close 62 0xa192913292a1a29193412130321021a992b63295b25392539143935293412130321092b63295b2539143b372935293417341213032103295b394b2539143745193412130b4953295b394914393415410b597b38791439352934173415021321092a621a5a175975391439352745196a7a28792a6a28671a5a7818271
private theorem box27020_5_gram1_checked : box27020_5_gram1.checkToFrom row27020Orientation.signs (fun _ => false) box27020_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box27020_5_gram1_run (by decide +kernel)

private theorem box27020_5_gram2_run : box27020_5_gram0_right.bind (run row27020Orientation.signs 0 0x0) = box27020_5_gram0_right :=
  run_from_zero row27020Orientation.signs 0 box27020_5_gram0_right

private def box27020_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_5_gram0_right 0 0 3 7 (100682575136051) false).map Grid.toRows)
private def box27020_5_gram2_left : Option (Grid 12) := box27020_5_gram2_leftRows.map Grid.ofRows
private theorem box27020_5_gram2_left_eq : splitChild? row27020Orientation.signs box27020_5_gram0_right 0 0 3 7 (100682575136051) false = box27020_5_gram2_left := by decide +kernel

private def box27020_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_5_gram0_right 0 0 3 7 (100682575136051) true).map Grid.toRows)
private def box27020_5_gram2_right : Option (Grid 12) := box27020_5_gram2_rightRows.map Grid.ofRows
private theorem box27020_5_gram2_right_eq : splitChild? row27020Orientation.signs box27020_5_gram0_right 0 0 3 7 (100682575136051) true = box27020_5_gram2_right := by decide +kernel

private def box27020_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_5_gram2_left.bind (run row27020Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27020_5_gram3_run0 : Option (Grid 12) := box27020_5_gram3_run0Rows.map Grid.ofRows
private theorem box27020_5_gram3_run0_eq : (box27020_5_gram2_left.bind (run row27020Orientation.signs 1 0xb387)) = box27020_5_gram3_run0 := by decide +kernel

private theorem box27020_5_gram3_run : box27020_5_gram2_left.bind (run row27020Orientation.signs 1 0xb387) = box27020_5_gram3_run0 :=
  box27020_5_gram3_run0_eq

private def box27020_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_5_gram3_run0 0 0 1 7 (-66442307160155) false).map Grid.toRows)
private def box27020_5_gram3_left : Option (Grid 12) := box27020_5_gram3_leftRows.map Grid.ofRows
private theorem box27020_5_gram3_left_eq : splitChild? row27020Orientation.signs box27020_5_gram3_run0 0 0 1 7 (-66442307160155) false = box27020_5_gram3_left := by decide +kernel

private def box27020_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_5_gram3_run0 0 0 1 7 (-66442307160155) true).map Grid.toRows)
private def box27020_5_gram3_right : Option (Grid 12) := box27020_5_gram3_rightRows.map Grid.ofRows
private theorem box27020_5_gram3_right_eq : splitChild? row27020Orientation.signs box27020_5_gram3_run0 0 0 1 7 (-66442307160155) true = box27020_5_gram3_right := by decide +kernel

private def box27020_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_5_gram3_left.bind (run row27020Orientation.signs 6 0x96a7b187b286a78182717451))).map Grid.toRows)
private def box27020_5_gram4_run0 : Option (Grid 12) := box27020_5_gram4_run0Rows.map Grid.ofRows
private theorem box27020_5_gram4_run0_eq : (box27020_5_gram3_left.bind (run row27020Orientation.signs 6 0x96a7b187b286a78182717451)) = box27020_5_gram4_run0 := by decide +kernel

private theorem box27020_5_gram4_run : box27020_5_gram3_left.bind (run row27020Orientation.signs 6 0x96a7b187b286a78182717451) = box27020_5_gram4_run0 :=
  box27020_5_gram4_run0_eq

private def box27020_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_5_gram4_run0 0 0 3 7 (59833064686868) false).map Grid.toRows)
private def box27020_5_gram4_left : Option (Grid 12) := box27020_5_gram4_leftRows.map Grid.ofRows
private theorem box27020_5_gram4_left_eq : splitChild? row27020Orientation.signs box27020_5_gram4_run0 0 0 3 7 (59833064686868) false = box27020_5_gram4_left := by decide +kernel

private def box27020_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_5_gram4_run0 0 0 3 7 (59833064686868) true).map Grid.toRows)
private def box27020_5_gram4_right : Option (Grid 12) := box27020_5_gram4_rightRows.map Grid.ofRows
private theorem box27020_5_gram4_right_eq : splitChild? row27020Orientation.signs box27020_5_gram4_run0 0 0 3 7 (59833064686868) true = box27020_5_gram4_right := by decide +kernel

private theorem box27020_5_gram5_run : box27020_5_gram4_left.bind (run row27020Orientation.signs 0 0x0) = box27020_5_gram4_left :=
  run_from_zero row27020Orientation.signs 0 box27020_5_gram4_left

private def box27020_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_5_gram4_left 0 0 1 7 (-89702672396814) false).map Grid.toRows)
private def box27020_5_gram5_left : Option (Grid 12) := box27020_5_gram5_leftRows.map Grid.ofRows
private theorem box27020_5_gram5_left_eq : splitChild? row27020Orientation.signs box27020_5_gram4_left 0 0 1 7 (-89702672396814) false = box27020_5_gram5_left := by decide +kernel

private def box27020_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_5_gram4_left 0 0 1 7 (-89702672396814) true).map Grid.toRows)
private def box27020_5_gram5_right : Option (Grid 12) := box27020_5_gram5_rightRows.map Grid.ofRows
private theorem box27020_5_gram5_right_eq : splitChild? row27020Orientation.signs box27020_5_gram4_left 0 0 1 7 (-89702672396814) true = box27020_5_gram5_right := by decide +kernel

private def box27020_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_5_gram5_left.bind (run row27020Orientation.signs 6 0x92a696a7b187a286a7818271))).map Grid.toRows)
private def box27020_5_gram6_run0 : Option (Grid 12) := box27020_5_gram6_run0Rows.map Grid.ofRows
private theorem box27020_5_gram6_run0_eq : (box27020_5_gram5_left.bind (run row27020Orientation.signs 6 0x92a696a7b187a286a7818271)) = box27020_5_gram6_run0 := by decide +kernel

private theorem box27020_5_gram6_run : box27020_5_gram5_left.bind (run row27020Orientation.signs 6 0x92a696a7b187a286a7818271) = box27020_5_gram6_run0 :=
  box27020_5_gram6_run0_eq

private def box27020_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_5_gram6_run0 0 0 3 7 (39408309462277) false).map Grid.toRows)
private def box27020_5_gram6_left : Option (Grid 12) := box27020_5_gram6_leftRows.map Grid.ofRows
private theorem box27020_5_gram6_left_eq : splitChild? row27020Orientation.signs box27020_5_gram6_run0 0 0 3 7 (39408309462277) false = box27020_5_gram6_left := by decide +kernel

private def box27020_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_5_gram6_run0 0 0 3 7 (39408309462277) true).map Grid.toRows)
private def box27020_5_gram6_right : Option (Grid 12) := box27020_5_gram6_rightRows.map Grid.ofRows
private theorem box27020_5_gram6_right_eq : splitChild? row27020Orientation.signs box27020_5_gram6_run0 0 0 3 7 (39408309462277) true = box27020_5_gram6_right := by decide +kernel

private def box27020_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_5_gram6_left.bind (run row27020Orientation.signs 26 0x32b7b394b453b25393525491b471b37193415341327092b7b597b387b286b1749174827397539352b47154715371974174317031))).map Grid.toRows)
private def box27020_5_gram7_run0 : Option (Grid 12) := box27020_5_gram7_run0Rows.map Grid.ofRows
private theorem box27020_5_gram7_run0_eq : (box27020_5_gram6_left.bind (run row27020Orientation.signs 26 0x32b7b394b453b25393525491b471b37193415341327092b7b597b387b286b1749174827397539352b47154715371974174317031)) = box27020_5_gram7_run0 := by decide +kernel

private theorem box27020_5_gram7_run : box27020_5_gram6_left.bind (run row27020Orientation.signs 26 0x32b7b394b453b25393525491b471b37193415341327092b7b597b387b286b1749174827397539352b47154715371974174317031) = box27020_5_gram7_run0 :=
  box27020_5_gram7_run0_eq

def box27020_5_gram7 : Tree 12 := .close 26 0x32b7b394b453b25393525491b471b37193415341327092b7b597b387b286b1749174827397539352b47154715371974174317031
private theorem box27020_5_gram7_checked : box27020_5_gram7.checkToFrom row27020Orientation.signs (fun _ => false) box27020_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box27020_5_gram7_run (by decide +kernel)

private def box27020_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_5_gram6_right.bind (run row27020Orientation.signs 28 0x312032b721b7b394b2539352934192b6b394b17491749753b253935292b6b394b253b471b37197419341b597b17491749753935253717431))).map Grid.toRows)
private def box27020_5_gram8_run0 : Option (Grid 12) := box27020_5_gram8_run0Rows.map Grid.ofRows
private theorem box27020_5_gram8_run0_eq : (box27020_5_gram6_right.bind (run row27020Orientation.signs 28 0x312032b721b7b394b2539352934192b6b394b17491749753b253935292b6b394b253b471b37197419341b597b17491749753935253717431)) = box27020_5_gram8_run0 := by decide +kernel

private theorem box27020_5_gram8_run : box27020_5_gram6_right.bind (run row27020Orientation.signs 28 0x312032b721b7b394b2539352934192b6b394b17491749753b253935292b6b394b253b471b37197419341b597b17491749753935253717431) = box27020_5_gram8_run0 :=
  box27020_5_gram8_run0_eq

def box27020_5_gram8 : Tree 12 := .close 28 0x312032b721b7b394b2539352934192b6b394b17491749753b253935292b6b394b253b471b37197419341b597b17491749753935253717431
private theorem box27020_5_gram8_checked : box27020_5_gram8.checkToFrom row27020Orientation.signs (fun _ => false) box27020_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box27020_5_gram8_run (by decide +kernel)

def box27020_5_gram6 : Tree 12 := .split 6 0x92a696a7b187a286a7818271 3 7 (39408309462277) box27020_5_gram7 box27020_5_gram8
private theorem box27020_5_gram6_checked : box27020_5_gram6.checkToFrom row27020Orientation.signs (fun _ => false) box27020_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box27020_5_gram6_run box27020_5_gram6_left_eq box27020_5_gram6_right_eq box27020_5_gram7_checked box27020_5_gram8_checked

private def box27020_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_5_gram5_right.bind (run row27020Orientation.signs 20 0x732032b7b394b2539352b471b37193415341327092b7b597b1749174547197517451974174317031))).map Grid.toRows)
private def box27020_5_gram9_run0 : Option (Grid 12) := box27020_5_gram9_run0Rows.map Grid.ofRows
private theorem box27020_5_gram9_run0_eq : (box27020_5_gram5_right.bind (run row27020Orientation.signs 20 0x732032b7b394b2539352b471b37193415341327092b7b597b1749174547197517451974174317031)) = box27020_5_gram9_run0 := by decide +kernel

private theorem box27020_5_gram9_run : box27020_5_gram5_right.bind (run row27020Orientation.signs 20 0x732032b7b394b2539352b471b37193415341327092b7b597b1749174547197517451974174317031) = box27020_5_gram9_run0 :=
  box27020_5_gram9_run0_eq

def box27020_5_gram9 : Tree 12 := .close 20 0x732032b7b394b2539352b471b37193415341327092b7b597b1749174547197517451974174317031
private theorem box27020_5_gram9_checked : box27020_5_gram9.checkToFrom row27020Orientation.signs (fun _ => false) box27020_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box27020_5_gram9_run (by decide +kernel)

def box27020_5_gram5 : Tree 12 := .split 0 0x0 1 7 (-89702672396814) box27020_5_gram6 box27020_5_gram9
private theorem box27020_5_gram5_checked : box27020_5_gram5.checkToFrom row27020Orientation.signs (fun _ => false) box27020_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box27020_5_gram5_run box27020_5_gram5_left_eq box27020_5_gram5_right_eq box27020_5_gram6_checked box27020_5_gram9_checked

private def box27020_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_5_gram4_right.bind (run row27020Orientation.signs 3 0xb375b5979753))).map Grid.toRows)
private def box27020_5_gram10_run0 : Option (Grid 12) := box27020_5_gram10_run0Rows.map Grid.ofRows
private theorem box27020_5_gram10_run0_eq : (box27020_5_gram4_right.bind (run row27020Orientation.signs 3 0xb375b5979753)) = box27020_5_gram10_run0 := by decide +kernel

private theorem box27020_5_gram10_run : box27020_5_gram4_right.bind (run row27020Orientation.signs 3 0xb375b5979753) = box27020_5_gram10_run0 :=
  box27020_5_gram10_run0_eq

private def box27020_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_5_gram10_run0 0 0 1 7 (-89702672396814) false).map Grid.toRows)
private def box27020_5_gram10_left : Option (Grid 12) := box27020_5_gram10_leftRows.map Grid.ofRows
private theorem box27020_5_gram10_left_eq : splitChild? row27020Orientation.signs box27020_5_gram10_run0 0 0 1 7 (-89702672396814) false = box27020_5_gram10_left := by decide +kernel

private def box27020_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_5_gram10_run0 0 0 1 7 (-89702672396814) true).map Grid.toRows)
private def box27020_5_gram10_right : Option (Grid 12) := box27020_5_gram10_rightRows.map Grid.ofRows
private theorem box27020_5_gram10_right_eq : splitChild? row27020Orientation.signs box27020_5_gram10_run0 0 0 1 7 (-89702672396814) true = box27020_5_gram10_right := by decide +kernel

private def box27020_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_5_gram10_left.bind (run row27020Orientation.signs 32 0x312032b7b394b453b35293525271934153212130321032b7b394b573b4539143b3529352934192b6b495b394b573b2539143b35293529341213092b6b394b25391439352934192b6b495b394b573b2539143b352935293413210b59792b6b495b3949753b2539143b3729352934121305410321092b6b4959154b253502121305410321050415021213096a7a7815471327174517431))).map Grid.toRows)
private def box27020_5_gram11_run0 : Option (Grid 12) := box27020_5_gram11_run0Rows.map Grid.ofRows
private theorem box27020_5_gram11_run0_eq : (box27020_5_gram10_left.bind (run row27020Orientation.signs 32 0x312032b7b394b453b35293525271934153212130321032b7b394b573b4539143b3529352934192b6b495b394b573b2539143b35293529341213092b6b394b25391439352934192b6b495b394b573b2539143b352935293413210b59792b6b495b3949753b2539143b3729352934121305410321092b6b4959154b253502121305410321050415021213096a7a7815471327174517431)) = box27020_5_gram11_run0 := by decide +kernel

private def box27020_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_5_gram11_run0.bind (run row27020Orientation.signs 32 0x312032b7b394b453b35293525271934153212130321032b7b394b573b4539143b3529352934192b6b495b394b573b2539143b35293529341213092b6b394b25391439352934192b6b495b394b573b2539143b3529352))).map Grid.toRows)
private def box27020_5_gram11_run32 : Option (Grid 12) := box27020_5_gram11_run32Rows.map Grid.ofRows
private theorem box27020_5_gram11_run32_eq : (box27020_5_gram11_run0.bind (run row27020Orientation.signs 32 0x312032b7b394b453b35293525271934153212130321032b7b394b573b4539143b3529352934192b6b495b394b573b2539143b35293529341213092b6b394b25391439352934192b6b495b394b573b2539143b3529352)) = box27020_5_gram11_run32 := by decide +kernel

private def box27020_5_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_5_gram11_run32.bind (run row27020Orientation.signs 11 0x312032b7b394b453b352935252719341532121303210))).map Grid.toRows)
private def box27020_5_gram11_run64 : Option (Grid 12) := box27020_5_gram11_run64Rows.map Grid.ofRows
private theorem box27020_5_gram11_run64_eq : (box27020_5_gram11_run32.bind (run row27020Orientation.signs 11 0x312032b7b394b453b352935252719341532121303210)) = box27020_5_gram11_run64 := by decide +kernel

private theorem box27020_5_gram11_run : box27020_5_gram10_left.bind (run row27020Orientation.signs 75 0x312032b7b394b453b35293525271934153212130321032b7b394b573b4539143b3529352934192b6b495b394b573b2539143b35293529341213092b6b394b25391439352934192b6b495b394b573b2539143b352935293413210b59792b6b495b3949753b2539143b3729352934121305410321092b6b4959154b253502121305410321050415021213096a7a7815471327174517431) = box27020_5_gram11_run64 :=
  run_from_eq row27020Orientation.signs 32 43 0x312032b7b394b453b35293525271934153212130321032b7b394b573b4539143b3529352934192b6b495b394b573b2539143b35293529341213092b6b394b25391439352934192b6b495b394b573b2539143b352935293413210b59792b6b495b3949753b2539143b3729352934121305410321092b6b4959154b253502121305410321050415021213096a7a7815471327174517431 box27020_5_gram11_run0_eq (run_from_eq row27020Orientation.signs 32 11 0x312032b7b394b453b35293525271934153212130321032b7b394b573b4539143b3529352934192b6b495b394b573b2539143b35293529341213092b6b394b25391439352934192b6b495b394b573b2539143b3529352 box27020_5_gram11_run32_eq (box27020_5_gram11_run64_eq))

def box27020_5_gram11 : Tree 12 := .close 75 0x312032b7b394b453b35293525271934153212130321032b7b394b573b4539143b3529352934192b6b495b394b573b2539143b35293529341213092b6b394b25391439352934192b6b495b394b573b2539143b352935293413210b59792b6b495b3949753b2539143b3729352934121305410321092b6b4959154b253502121305410321050415021213096a7a7815471327174517431
private theorem box27020_5_gram11_checked : box27020_5_gram11.checkToFrom row27020Orientation.signs (fun _ => false) box27020_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box27020_5_gram11_run (by decide +kernel)

private def box27020_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_5_gram10_right.bind (run row27020Orientation.signs 4 0xb253b17554717431))).map Grid.toRows)
private def box27020_5_gram12_run0 : Option (Grid 12) := box27020_5_gram12_run0Rows.map Grid.ofRows
private theorem box27020_5_gram12_run0_eq : (box27020_5_gram10_right.bind (run row27020Orientation.signs 4 0xb253b17554717431)) = box27020_5_gram12_run0 := by decide +kernel

private theorem box27020_5_gram12_run : box27020_5_gram10_right.bind (run row27020Orientation.signs 4 0xb253b17554717431) = box27020_5_gram12_run0 :=
  box27020_5_gram12_run0_eq

private def box27020_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_5_gram12_run0 0 0 3 7 (80257819911459) false).map Grid.toRows)
private def box27020_5_gram12_left : Option (Grid 12) := box27020_5_gram12_leftRows.map Grid.ofRows
private theorem box27020_5_gram12_left_eq : splitChild? row27020Orientation.signs box27020_5_gram12_run0 0 0 3 7 (80257819911459) false = box27020_5_gram12_left := by decide +kernel

private def box27020_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_5_gram12_run0 0 0 3 7 (80257819911459) true).map Grid.toRows)
private def box27020_5_gram12_right : Option (Grid 12) := box27020_5_gram12_rightRows.map Grid.ofRows
private theorem box27020_5_gram12_right_eq : splitChild? row27020Orientation.signs box27020_5_gram12_run0 0 0 3 7 (80257819911459) true = box27020_5_gram12_right := by decide +kernel

private def box27020_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_5_gram12_left.bind (run row27020Orientation.signs 23 0x54b0b450b540b597b053b072b3525491b281b371b0519741534150413270b387b174917482738173547174317031))).map Grid.toRows)
private def box27020_5_gram13_run0 : Option (Grid 12) := box27020_5_gram13_run0Rows.map Grid.ofRows
private theorem box27020_5_gram13_run0_eq : (box27020_5_gram12_left.bind (run row27020Orientation.signs 23 0x54b0b450b540b597b053b072b3525491b281b371b0519741534150413270b387b174917482738173547174317031)) = box27020_5_gram13_run0 := by decide +kernel

private theorem box27020_5_gram13_run : box27020_5_gram12_left.bind (run row27020Orientation.signs 23 0x54b0b450b540b597b053b072b3525491b281b371b0519741534150413270b387b174917482738173547174317031) = box27020_5_gram13_run0 :=
  box27020_5_gram13_run0_eq

def box27020_5_gram13 : Tree 12 := .close 23 0x54b0b450b540b597b053b072b3525491b281b371b0519741534150413270b387b174917482738173547174317031
private theorem box27020_5_gram13_checked : box27020_5_gram13.checkToFrom row27020Orientation.signs (fun _ => false) box27020_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box27020_5_gram13_run (by decide +kernel)

private def box27020_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_5_gram12_right.bind (run row27020Orientation.signs 32 0x9062605265429042643292715271504190319721902154b0b5403240423021306320321064b960b832b7b59792b696b5b3949174b5739753b4539253b053b35293525491b281b051934150415021214021303210b59792b696b532b5b3949174b5739753b4534253b072b3529352934142312130321042b7b59792b6917442839753b253b37293525491b2812180b450843096a792b6b375b0759174827381738073a7539753b253b072b3715371327174317031))).map Grid.toRows)
private def box27020_5_gram14_run0 : Option (Grid 12) := box27020_5_gram14_run0Rows.map Grid.ofRows
private theorem box27020_5_gram14_run0_eq : (box27020_5_gram12_right.bind (run row27020Orientation.signs 32 0x9062605265429042643292715271504190319721902154b0b5403240423021306320321064b960b832b7b59792b696b5b3949174b5739753b4539253b053b35293525491b281b051934150415021214021303210b59792b696b532b5b3949174b5739753b4534253b072b3529352934142312130321042b7b59792b6917442839753b253b37293525491b2812180b450843096a792b6b375b0759174827381738073a7539753b253b072b3715371327174317031)) = box27020_5_gram14_run0 := by decide +kernel

private def box27020_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_5_gram14_run0.bind (run row27020Orientation.signs 32 0x9062605265429042643292715271504190319721902154b0b5403240423021306320321064b960b832b7b59792b696b5b3949174b5739753b4539253b053b35293525491b281b051934150415021214021303210b59792b696b532b5b3949174b5739753b4534253b072b3529352934142312130))).map Grid.toRows)
private def box27020_5_gram14_run32 : Option (Grid 12) := box27020_5_gram14_run32Rows.map Grid.ofRows
private theorem box27020_5_gram14_run32_eq : (box27020_5_gram14_run0.bind (run row27020Orientation.signs 32 0x9062605265429042643292715271504190319721902154b0b5403240423021306320321064b960b832b7b59792b696b5b3949174b5739753b4539253b053b35293525491b281b051934150415021214021303210b59792b696b532b5b3949174b5739753b4534253b072b3529352934142312130)) = box27020_5_gram14_run32 := by decide +kernel

private def box27020_5_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_5_gram14_run32.bind (run row27020Orientation.signs 26 0x9062605265429042643292715271504190319721902154b0b5403240423021306320321064b960b832b7b59792b696b5b3949174))).map Grid.toRows)
private def box27020_5_gram14_run64 : Option (Grid 12) := box27020_5_gram14_run64Rows.map Grid.ofRows
private theorem box27020_5_gram14_run64_eq : (box27020_5_gram14_run32.bind (run row27020Orientation.signs 26 0x9062605265429042643292715271504190319721902154b0b5403240423021306320321064b960b832b7b59792b696b5b3949174)) = box27020_5_gram14_run64 := by decide +kernel

private theorem box27020_5_gram14_run : box27020_5_gram12_right.bind (run row27020Orientation.signs 90 0x9062605265429042643292715271504190319721902154b0b5403240423021306320321064b960b832b7b59792b696b5b3949174b5739753b4539253b053b35293525491b281b051934150415021214021303210b59792b696b532b5b3949174b5739753b4534253b072b3529352934142312130321042b7b59792b6917442839753b253b37293525491b2812180b450843096a792b6b375b0759174827381738073a7539753b253b072b3715371327174317031) = box27020_5_gram14_run64 :=
  run_from_eq row27020Orientation.signs 32 58 0x9062605265429042643292715271504190319721902154b0b5403240423021306320321064b960b832b7b59792b696b5b3949174b5739753b4539253b053b35293525491b281b051934150415021214021303210b59792b696b532b5b3949174b5739753b4534253b072b3529352934142312130321042b7b59792b6917442839753b253b37293525491b2812180b450843096a792b6b375b0759174827381738073a7539753b253b072b3715371327174317031 box27020_5_gram14_run0_eq (run_from_eq row27020Orientation.signs 32 26 0x9062605265429042643292715271504190319721902154b0b5403240423021306320321064b960b832b7b59792b696b5b3949174b5739753b4539253b053b35293525491b281b051934150415021214021303210b59792b696b532b5b3949174b5739753b4534253b072b3529352934142312130 box27020_5_gram14_run32_eq (box27020_5_gram14_run64_eq))

def box27020_5_gram14 : Tree 12 := .close 90 0x9062605265429042643292715271504190319721902154b0b5403240423021306320321064b960b832b7b59792b696b5b3949174b5739753b4539253b053b35293525491b281b051934150415021214021303210b59792b696b532b5b3949174b5739753b4534253b072b3529352934142312130321042b7b59792b6917442839753b253b37293525491b2812180b450843096a792b6b375b0759174827381738073a7539753b253b072b3715371327174317031
private theorem box27020_5_gram14_checked : box27020_5_gram14.checkToFrom row27020Orientation.signs (fun _ => false) box27020_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box27020_5_gram14_run (by decide +kernel)

def box27020_5_gram12 : Tree 12 := .split 4 0xb253b17554717431 3 7 (80257819911459) box27020_5_gram13 box27020_5_gram14
private theorem box27020_5_gram12_checked : box27020_5_gram12.checkToFrom row27020Orientation.signs (fun _ => false) box27020_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box27020_5_gram12_run box27020_5_gram12_left_eq box27020_5_gram12_right_eq box27020_5_gram13_checked box27020_5_gram14_checked

def box27020_5_gram10 : Tree 12 := .split 3 0xb375b5979753 1 7 (-89702672396814) box27020_5_gram11 box27020_5_gram12
private theorem box27020_5_gram10_checked : box27020_5_gram10.checkToFrom row27020Orientation.signs (fun _ => false) box27020_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box27020_5_gram10_run box27020_5_gram10_left_eq box27020_5_gram10_right_eq box27020_5_gram11_checked box27020_5_gram12_checked

def box27020_5_gram4 : Tree 12 := .split 6 0x96a7b187b286a78182717451 3 7 (59833064686868) box27020_5_gram5 box27020_5_gram10
private theorem box27020_5_gram4_checked : box27020_5_gram4.checkToFrom row27020Orientation.signs (fun _ => false) box27020_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box27020_5_gram4_run box27020_5_gram4_left_eq box27020_5_gram4_right_eq box27020_5_gram5_checked box27020_5_gram10_checked

private def box27020_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_5_gram3_right.bind (run row27020Orientation.signs 32 0xb253b394b450b072b075b2537031b3947341b4507495b07242103210b25370315021b394b45021505410b075b072734150212150b2537052745150417031b597b3945491937197519341734191757451))).map Grid.toRows)
private def box27020_5_gram15_run0 : Option (Grid 12) := box27020_5_gram15_run0Rows.map Grid.ofRows
private theorem box27020_5_gram15_run0_eq : (box27020_5_gram3_right.bind (run row27020Orientation.signs 32 0xb253b394b450b072b075b2537031b3947341b4507495b07242103210b25370315021b394b45021505410b075b072734150212150b2537052745150417031b597b3945491937197519341734191757451)) = box27020_5_gram15_run0 := by decide +kernel

private def box27020_5_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_5_gram15_run0.bind (run row27020Orientation.signs 8 0xb253b394b450b072b075b2537031b394))).map Grid.toRows)
private def box27020_5_gram15_run32 : Option (Grid 12) := box27020_5_gram15_run32Rows.map Grid.ofRows
private theorem box27020_5_gram15_run32_eq : (box27020_5_gram15_run0.bind (run row27020Orientation.signs 8 0xb253b394b450b072b075b2537031b394)) = box27020_5_gram15_run32 := by decide +kernel

private theorem box27020_5_gram15_run : box27020_5_gram3_right.bind (run row27020Orientation.signs 40 0xb253b394b450b072b075b2537031b3947341b4507495b07242103210b25370315021b394b45021505410b075b072734150212150b2537052745150417031b597b3945491937197519341734191757451) = box27020_5_gram15_run32 :=
  run_from_eq row27020Orientation.signs 32 8 0xb253b394b450b072b075b2537031b3947341b4507495b07242103210b25370315021b394b45021505410b075b072734150212150b2537052745150417031b597b3945491937197519341734191757451 box27020_5_gram15_run0_eq (box27020_5_gram15_run32_eq)

private def box27020_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_5_gram15_run32 0 0 3 7 (62682177745543) false).map Grid.toRows)
private def box27020_5_gram15_left : Option (Grid 12) := box27020_5_gram15_leftRows.map Grid.ofRows
private theorem box27020_5_gram15_left_eq : splitChild? row27020Orientation.signs box27020_5_gram15_run32 0 0 3 7 (62682177745543) false = box27020_5_gram15_left := by decide +kernel

private def box27020_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_5_gram15_run32 0 0 3 7 (62682177745543) true).map Grid.toRows)
private def box27020_5_gram15_right : Option (Grid 12) := box27020_5_gram15_rightRows.map Grid.ofRows
private theorem box27020_5_gram15_right_eq : splitChild? row27020Orientation.signs box27020_5_gram15_run32 0 0 3 7 (62682177745543) true = box27020_5_gram15_right := by decide +kernel

private def box27020_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_5_gram15_left.bind (run row27020Orientation.signs 3 0x417371437431))).map Grid.toRows)
private def box27020_5_gram16_run0 : Option (Grid 12) := box27020_5_gram16_run0Rows.map Grid.ofRows
private theorem box27020_5_gram16_run0_eq : (box27020_5_gram15_left.bind (run row27020Orientation.signs 3 0x417371437431)) = box27020_5_gram16_run0 := by decide +kernel

private theorem box27020_5_gram16_run : box27020_5_gram15_left.bind (run row27020Orientation.signs 3 0x417371437431) = box27020_5_gram16_run0 :=
  box27020_5_gram16_run0_eq

def box27020_5_gram16 : Tree 12 := .close 3 0x417371437431
private theorem box27020_5_gram16_checked : box27020_5_gram16.checkToFrom row27020Orientation.signs (fun _ => false) box27020_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box27020_5_gram16_run (by decide +kernel)

private def box27020_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_5_gram15_right.bind (run row27020Orientation.signs 29 0x21404230321021b7b175b1943254b453b2534253b3524231213042b732b5b394b2539371975193415341b450b0759174b372b072547174317031))).map Grid.toRows)
private def box27020_5_gram17_run0 : Option (Grid 12) := box27020_5_gram17_run0Rows.map Grid.ofRows
private theorem box27020_5_gram17_run0_eq : (box27020_5_gram15_right.bind (run row27020Orientation.signs 29 0x21404230321021b7b175b1943254b453b2534253b3524231213042b732b5b394b2539371975193415341b450b0759174b372b072547174317031)) = box27020_5_gram17_run0 := by decide +kernel

private theorem box27020_5_gram17_run : box27020_5_gram15_right.bind (run row27020Orientation.signs 29 0x21404230321021b7b175b1943254b453b2534253b3524231213042b732b5b394b2539371975193415341b450b0759174b372b072547174317031) = box27020_5_gram17_run0 :=
  box27020_5_gram17_run0_eq

def box27020_5_gram17 : Tree 12 := .close 29 0x21404230321021b7b175b1943254b453b2534253b3524231213042b732b5b394b2539371975193415341b450b0759174b372b072547174317031
private theorem box27020_5_gram17_checked : box27020_5_gram17.checkToFrom row27020Orientation.signs (fun _ => false) box27020_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box27020_5_gram17_run (by decide +kernel)

def box27020_5_gram15 : Tree 12 := .split 40 0xb253b394b450b072b075b2537031b3947341b4507495b07242103210b25370315021b394b45021505410b075b072734150212150b2537052745150417031b597b3945491937197519341734191757451 3 7 (62682177745543) box27020_5_gram16 box27020_5_gram17
private theorem box27020_5_gram15_checked : box27020_5_gram15.checkToFrom row27020Orientation.signs (fun _ => false) box27020_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box27020_5_gram15_run box27020_5_gram15_left_eq box27020_5_gram15_right_eq box27020_5_gram16_checked box27020_5_gram17_checked

def box27020_5_gram3 : Tree 12 := .split 1 0xb387 1 7 (-66442307160155) box27020_5_gram4 box27020_5_gram15
private theorem box27020_5_gram3_checked : box27020_5_gram3.checkToFrom row27020Orientation.signs (fun _ => false) box27020_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box27020_5_gram3_run box27020_5_gram3_left_eq box27020_5_gram3_right_eq box27020_5_gram4_checked box27020_5_gram15_checked

private def box27020_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_5_gram2_right.bind (run row27020Orientation.signs 5 0xb37596a7b597a7539753))).map Grid.toRows)
private def box27020_5_gram18_run0 : Option (Grid 12) := box27020_5_gram18_run0Rows.map Grid.ofRows
private theorem box27020_5_gram18_run0_eq : (box27020_5_gram2_right.bind (run row27020Orientation.signs 5 0xb37596a7b597a7539753)) = box27020_5_gram18_run0 := by decide +kernel

private theorem box27020_5_gram18_run : box27020_5_gram2_right.bind (run row27020Orientation.signs 5 0xb37596a7b597a7539753) = box27020_5_gram18_run0 :=
  box27020_5_gram18_run0_eq

private def box27020_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_5_gram18_run0 0 0 1 7 (-66442307160155) false).map Grid.toRows)
private def box27020_5_gram18_left : Option (Grid 12) := box27020_5_gram18_leftRows.map Grid.ofRows
private theorem box27020_5_gram18_left_eq : splitChild? row27020Orientation.signs box27020_5_gram18_run0 0 0 1 7 (-66442307160155) false = box27020_5_gram18_left := by decide +kernel

private def box27020_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_5_gram18_run0 0 0 1 7 (-66442307160155) true).map Grid.toRows)
private def box27020_5_gram18_right : Option (Grid 12) := box27020_5_gram18_rightRows.map Grid.ofRows
private theorem box27020_5_gram18_right_eq : splitChild? row27020Orientation.signs box27020_5_gram18_run0 0 0 1 7 (-66442307160155) true = box27020_5_gram18_right := by decide +kernel

private def box27020_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_5_gram18_left.bind (run row27020Orientation.signs 20 0x3194935291522130328792b682b6b253b372b2817321532121303210827373412130b17532717451))).map Grid.toRows)
private def box27020_5_gram19_run0 : Option (Grid 12) := box27020_5_gram19_run0Rows.map Grid.ofRows
private theorem box27020_5_gram19_run0_eq : (box27020_5_gram18_left.bind (run row27020Orientation.signs 20 0x3194935291522130328792b682b6b253b372b2817321532121303210827373412130b17532717451)) = box27020_5_gram19_run0 := by decide +kernel

private theorem box27020_5_gram19_run : box27020_5_gram18_left.bind (run row27020Orientation.signs 20 0x3194935291522130328792b682b6b253b372b2817321532121303210827373412130b17532717451) = box27020_5_gram19_run0 :=
  box27020_5_gram19_run0_eq

def box27020_5_gram19 : Tree 12 := .close 20 0x3194935291522130328792b682b6b253b372b2817321532121303210827373412130b17532717451
private theorem box27020_5_gram19_checked : box27020_5_gram19.checkToFrom row27020Orientation.signs (fun _ => false) box27020_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box27020_5_gram19_run (by decide +kernel)

private def box27020_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_5_gram18_right.bind (run row27020Orientation.signs 13 0x2150321050212150b375b1755041b59792535491975193419175))).map Grid.toRows)
private def box27020_5_gram20_run0 : Option (Grid 12) := box27020_5_gram20_run0Rows.map Grid.ofRows
private theorem box27020_5_gram20_run0_eq : (box27020_5_gram18_right.bind (run row27020Orientation.signs 13 0x2150321050212150b375b1755041b59792535491975193419175)) = box27020_5_gram20_run0 := by decide +kernel

private theorem box27020_5_gram20_run : box27020_5_gram18_right.bind (run row27020Orientation.signs 13 0x2150321050212150b375b1755041b59792535491975193419175) = box27020_5_gram20_run0 :=
  box27020_5_gram20_run0_eq

private def box27020_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_5_gram20_run0 0 0 3 7 (141532085585234) false).map Grid.toRows)
private def box27020_5_gram20_left : Option (Grid 12) := box27020_5_gram20_leftRows.map Grid.ofRows
private theorem box27020_5_gram20_left_eq : splitChild? row27020Orientation.signs box27020_5_gram20_run0 0 0 3 7 (141532085585234) false = box27020_5_gram20_left := by decide +kernel

private def box27020_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_5_gram20_run0 0 0 3 7 (141532085585234) true).map Grid.toRows)
private def box27020_5_gram20_right : Option (Grid 12) := box27020_5_gram20_rightRows.map Grid.ofRows
private theorem box27020_5_gram20_right_eq : splitChild? row27020Orientation.signs box27020_5_gram20_run0 0 0 3 7 (141532085585234) true = box27020_5_gram20_right := by decide +kernel

private def box27020_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_5_gram20_left.bind (run row27020Orientation.signs 31 0x321021b7328782b6b182b281827121303210328782b6b175b253b3722130328782b6b375b253b372b59732959753b253b372935292b6b253b372b2818273))).map Grid.toRows)
private def box27020_5_gram21_run0 : Option (Grid 12) := box27020_5_gram21_run0Rows.map Grid.ofRows
private theorem box27020_5_gram21_run0_eq : (box27020_5_gram20_left.bind (run row27020Orientation.signs 31 0x321021b7328782b6b182b281827121303210328782b6b175b253b3722130328782b6b375b253b372b59732959753b253b372935292b6b253b372b2818273)) = box27020_5_gram21_run0 := by decide +kernel

private theorem box27020_5_gram21_run : box27020_5_gram20_left.bind (run row27020Orientation.signs 31 0x321021b7328782b6b182b281827121303210328782b6b175b253b3722130328782b6b375b253b372b59732959753b253b372935292b6b253b372b2818273) = box27020_5_gram21_run0 :=
  box27020_5_gram21_run0_eq

def box27020_5_gram21 : Tree 12 := .close 31 0x321021b7328782b6b182b281827121303210328782b6b175b253b3722130328782b6b375b253b372b59732959753b253b372935292b6b253b372b2818273
private theorem box27020_5_gram21_checked : box27020_5_gram21.checkToFrom row27020Orientation.signs (fun _ => false) box27020_5_gram20_left = true :=
  Tree.checkToFrom_close_eq box27020_5_gram21_run (by decide +kernel)

private def box27020_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_5_gram20_right.bind (run row27020Orientation.signs 10 0x91439372917292719721213092b7937532759753))).map Grid.toRows)
private def box27020_5_gram22_run0 : Option (Grid 12) := box27020_5_gram22_run0Rows.map Grid.ofRows
private theorem box27020_5_gram22_run0_eq : (box27020_5_gram20_right.bind (run row27020Orientation.signs 10 0x91439372917292719721213092b7937532759753)) = box27020_5_gram22_run0 := by decide +kernel

private theorem box27020_5_gram22_run : box27020_5_gram20_right.bind (run row27020Orientation.signs 10 0x91439372917292719721213092b7937532759753) = box27020_5_gram22_run0 :=
  box27020_5_gram22_run0_eq

def box27020_5_gram22 : Tree 12 := .close 10 0x91439372917292719721213092b7937532759753
private theorem box27020_5_gram22_checked : box27020_5_gram22.checkToFrom row27020Orientation.signs (fun _ => false) box27020_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box27020_5_gram22_run (by decide +kernel)

def box27020_5_gram20 : Tree 12 := .split 13 0x2150321050212150b375b1755041b59792535491975193419175 3 7 (141532085585234) box27020_5_gram21 box27020_5_gram22
private theorem box27020_5_gram20_checked : box27020_5_gram20.checkToFrom row27020Orientation.signs (fun _ => false) box27020_5_gram18_right = true :=
  Tree.checkToFrom_split_eq box27020_5_gram20_run box27020_5_gram20_left_eq box27020_5_gram20_right_eq box27020_5_gram21_checked box27020_5_gram22_checked

def box27020_5_gram18 : Tree 12 := .split 5 0xb37596a7b597a7539753 1 7 (-66442307160155) box27020_5_gram19 box27020_5_gram20
private theorem box27020_5_gram18_checked : box27020_5_gram18.checkToFrom row27020Orientation.signs (fun _ => false) box27020_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box27020_5_gram18_run box27020_5_gram18_left_eq box27020_5_gram18_right_eq box27020_5_gram19_checked box27020_5_gram20_checked

def box27020_5_gram2 : Tree 12 := .split 0 0x0 3 7 (100682575136051) box27020_5_gram3 box27020_5_gram18
private theorem box27020_5_gram2_checked : box27020_5_gram2.checkToFrom row27020Orientation.signs (fun _ => false) box27020_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27020_5_gram2_run box27020_5_gram2_left_eq box27020_5_gram2_right_eq box27020_5_gram3_checked box27020_5_gram18_checked

def box27020_5_gram0 : Tree 12 := .split 18 0x93413210b495749591542150541050415021215054917395b195719592759154a1525491 1 7 (-112963037633473) box27020_5_gram1 box27020_5_gram2
private theorem box27020_5_gram0_checked : box27020_5_gram0.checkToFrom row27020Orientation.signs (fun _ => false) box27020_5_start = true :=
  Tree.checkToFrom_split_eq box27020_5_gram0_run box27020_5_gram0_left_eq box27020_5_gram0_right_eq box27020_5_gram1_checked box27020_5_gram2_checked

def box27020_5 : CoherenceTree 12 := .box box27020_5_gram0

theorem box27020_5_checked : box27020_5.withAngles row27020Pattern row27020Orientation.signs row27020Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27020Pattern) (s := row27020Orientation.signs) (cuts := row27020Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27020_5_gram0)
    box27020_5_start_eq box27020_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9517Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9517Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9517 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9517_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9517Pattern row9517Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box9517_15_start : Option (Grid 12) := box9517_15_startRows.map Grid.ofRows
private theorem box9517_15_start_eq : (some (angleStart row9517Pattern row9517Cuts (209329421742506, 209698857649439))) = box9517_15_start := by decide +kernel

private def box9517_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_15_start.bind (run row9517Orientation.signs 12 0x97a5403175ba92baba7575bab49885b7b2a5ba7550424371))).map Grid.toRows)
private def box9517_15_gram0_run0 : Option (Grid 12) := box9517_15_gram0_run0Rows.map Grid.ofRows
private theorem box9517_15_gram0_run0_eq : (box9517_15_start.bind (run row9517Orientation.signs 12 0x97a5403175ba92baba7575bab49885b7b2a5ba7550424371)) = box9517_15_gram0_run0 := by decide +kernel

private theorem box9517_15_gram0_run : box9517_15_start.bind (run row9517Orientation.signs 12 0x97a5403175ba92baba7575bab49885b7b2a5ba7550424371) = box9517_15_gram0_run0 :=
  box9517_15_gram0_run0_eq

private def box9517_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_15_gram0_run0 0 0 6 9 (-121726370613166) false).map Grid.toRows)
private def box9517_15_gram0_left : Option (Grid 12) := box9517_15_gram0_leftRows.map Grid.ofRows
private theorem box9517_15_gram0_left_eq : splitChild? row9517Orientation.signs box9517_15_gram0_run0 0 0 6 9 (-121726370613166) false = box9517_15_gram0_left := by decide +kernel

private def box9517_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_15_gram0_run0 0 0 6 9 (-121726370613166) true).map Grid.toRows)
private def box9517_15_gram0_right : Option (Grid 12) := box9517_15_gram0_rightRows.map Grid.ofRows
private theorem box9517_15_gram0_right_eq : splitChild? row9517Orientation.signs box9517_15_gram0_run0 0 0 6 9 (-121726370613166) true = box9517_15_gram0_right := by decide +kernel

private def box9517_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_15_gram0_left.bind (run row9517Orientation.signs 32 0x9083938290829280321092ba82b990b7b2969276b9a597a5ba752184708396b2ba92819290429341403143802140431092ba87b982b972b975a9b09890b792b682b6b2969176b9a597a5ba759765986496b265b2ba92b062904240314380431092ba75a9b09892b6b296b9a597a5ba759765b0846084986496b265b2ba9240314380431092ba75a9b48792b6b296b9a597a5ba75976596b265b2ba92904240314380431092ba75a992b6b296b9a597a5ba75976596b265b2ba9240314380431092ba75a992b6b296b9a597a5ba759765746565b2ba92b062964240314380431092ba75a992b6b296b9a597a5ba75ba92964240314380431092ba75a992b6b29697a5ba75ba92964240314380431092ba75a997a5ba75ba9240314380431086b975a997b6b296926440314380))).map Grid.toRows)
private def box9517_15_gram1_run0 : Option (Grid 12) := box9517_15_gram1_run0Rows.map Grid.ofRows
private theorem box9517_15_gram1_run0_eq : (box9517_15_gram0_left.bind (run row9517Orientation.signs 32 0x9083938290829280321092ba82b990b7b2969276b9a597a5ba752184708396b2ba92819290429341403143802140431092ba87b982b972b975a9b09890b792b682b6b2969176b9a597a5ba759765986496b265b2ba92b062904240314380431092ba75a9b09892b6b296b9a597a5ba759765b0846084986496b265b2ba9240314380431092ba75a9b48792b6b296b9a597a5ba75976596b265b2ba92904240314380431092ba75a992b6b296b9a597a5ba75976596b265b2ba9240314380431092ba75a992b6b296b9a597a5ba759765746565b2ba92b062964240314380431092ba75a992b6b296b9a597a5ba75ba92964240314380431092ba75a992b6b29697a5ba75ba92964240314380431092ba75a997a5ba75ba9240314380431086b975a997b6b296926440314380)) = box9517_15_gram1_run0 := by decide +kernel

private def box9517_15_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_15_gram1_run0.bind (run row9517Orientation.signs 32 0x9083938290829280321092ba82b990b7b2969276b9a597a5ba752184708396b2ba92819290429341403143802140431092ba87b982b972b975a9b09890b792b682b6b2969176b9a597a5ba759765986496b265b2ba92b062904240314380431092ba75a9b09892b6b296b9a597a5ba759765b0846084986496b265b2ba9240314380431092ba75a9b48792b6b296b9a597a5ba75976596b265b2ba92904240314380431092ba75a992b6b296b9a597a5ba75976596b265b2ba9240314380431092ba75a992b6b296b9a597a5ba759765746565b2ba92b062964240314380431092ba75a992b6b296b9a597a5))).map Grid.toRows)
private def box9517_15_gram1_run32 : Option (Grid 12) := box9517_15_gram1_run32Rows.map Grid.ofRows
private theorem box9517_15_gram1_run32_eq : (box9517_15_gram1_run0.bind (run row9517Orientation.signs 32 0x9083938290829280321092ba82b990b7b2969276b9a597a5ba752184708396b2ba92819290429341403143802140431092ba87b982b972b975a9b09890b792b682b6b2969176b9a597a5ba759765986496b265b2ba92b062904240314380431092ba75a9b09892b6b296b9a597a5ba759765b0846084986496b265b2ba9240314380431092ba75a9b48792b6b296b9a597a5ba75976596b265b2ba92904240314380431092ba75a992b6b296b9a597a5ba75976596b265b2ba9240314380431092ba75a992b6b296b9a597a5ba759765746565b2ba92b062964240314380431092ba75a992b6b296b9a597a5)) = box9517_15_gram1_run32 := by decide +kernel

private def box9517_15_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_15_gram1_run32.bind (run row9517Orientation.signs 32 0x9083938290829280321092ba82b990b7b2969276b9a597a5ba752184708396b2ba92819290429341403143802140431092ba87b982b972b975a9b09890b792b682b6b2969176b9a597a5ba759765986496b265b2ba92b062904240314380431092ba75a9b09892b6b296b9a597a5ba759765b0846084986496b265b2ba9240314380431092ba75a9b48792b6b296b9a597a5ba75976596b265b2ba92904240314380431092ba75a992b6b296))).map Grid.toRows)
private def box9517_15_gram1_run64 : Option (Grid 12) := box9517_15_gram1_run64Rows.map Grid.ofRows
private theorem box9517_15_gram1_run64_eq : (box9517_15_gram1_run32.bind (run row9517Orientation.signs 32 0x9083938290829280321092ba82b990b7b2969276b9a597a5ba752184708396b2ba92819290429341403143802140431092ba87b982b972b975a9b09890b792b682b6b2969176b9a597a5ba759765986496b265b2ba92b062904240314380431092ba75a9b09892b6b296b9a597a5ba759765b0846084986496b265b2ba9240314380431092ba75a9b48792b6b296b9a597a5ba75976596b265b2ba92904240314380431092ba75a992b6b296)) = box9517_15_gram1_run64 := by decide +kernel

private def box9517_15_gram1_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_15_gram1_run64.bind (run row9517Orientation.signs 32 0x9083938290829280321092ba82b990b7b2969276b9a597a5ba752184708396b2ba92819290429341403143802140431092ba87b982b972b975a9b09890b792b682b6b2969176b9a597a5ba759765986496b265b2ba92b062904240314380431092ba75a9b09892b6b296b9a5))).map Grid.toRows)
private def box9517_15_gram1_run96 : Option (Grid 12) := box9517_15_gram1_run96Rows.map Grid.ofRows
private theorem box9517_15_gram1_run96_eq : (box9517_15_gram1_run64.bind (run row9517Orientation.signs 32 0x9083938290829280321092ba82b990b7b2969276b9a597a5ba752184708396b2ba92819290429341403143802140431092ba87b982b972b975a9b09890b792b682b6b2969176b9a597a5ba759765986496b265b2ba92b062904240314380431092ba75a9b09892b6b296b9a5)) = box9517_15_gram1_run96 := by decide +kernel

private def box9517_15_gram1_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_15_gram1_run96.bind (run row9517Orientation.signs 22 0x9083938290829280321092ba82b990b7b2969276b9a597a5ba752184708396b2ba9281929042934140314380))).map Grid.toRows)
private def box9517_15_gram1_run128 : Option (Grid 12) := box9517_15_gram1_run128Rows.map Grid.ofRows
private theorem box9517_15_gram1_run128_eq : (box9517_15_gram1_run96.bind (run row9517Orientation.signs 22 0x9083938290829280321092ba82b990b7b2969276b9a597a5ba752184708396b2ba9281929042934140314380)) = box9517_15_gram1_run128 := by decide +kernel

private theorem box9517_15_gram1_run : box9517_15_gram0_left.bind (run row9517Orientation.signs 150 0x9083938290829280321092ba82b990b7b2969276b9a597a5ba752184708396b2ba92819290429341403143802140431092ba87b982b972b975a9b09890b792b682b6b2969176b9a597a5ba759765986496b265b2ba92b062904240314380431092ba75a9b09892b6b296b9a597a5ba759765b0846084986496b265b2ba9240314380431092ba75a9b48792b6b296b9a597a5ba75976596b265b2ba92904240314380431092ba75a992b6b296b9a597a5ba75976596b265b2ba9240314380431092ba75a992b6b296b9a597a5ba759765746565b2ba92b062964240314380431092ba75a992b6b296b9a597a5ba75ba92964240314380431092ba75a992b6b29697a5ba75ba92964240314380431092ba75a997a5ba75ba9240314380431086b975a997b6b296926440314380) = box9517_15_gram1_run128 :=
  run_from_eq row9517Orientation.signs 32 118 0x9083938290829280321092ba82b990b7b2969276b9a597a5ba752184708396b2ba92819290429341403143802140431092ba87b982b972b975a9b09890b792b682b6b2969176b9a597a5ba759765986496b265b2ba92b062904240314380431092ba75a9b09892b6b296b9a597a5ba759765b0846084986496b265b2ba9240314380431092ba75a9b48792b6b296b9a597a5ba75976596b265b2ba92904240314380431092ba75a992b6b296b9a597a5ba75976596b265b2ba9240314380431092ba75a992b6b296b9a597a5ba759765746565b2ba92b062964240314380431092ba75a992b6b296b9a597a5ba75ba92964240314380431092ba75a992b6b29697a5ba75ba92964240314380431092ba75a997a5ba75ba9240314380431086b975a997b6b296926440314380 box9517_15_gram1_run0_eq (run_from_eq row9517Orientation.signs 32 86 0x9083938290829280321092ba82b990b7b2969276b9a597a5ba752184708396b2ba92819290429341403143802140431092ba87b982b972b975a9b09890b792b682b6b2969176b9a597a5ba759765986496b265b2ba92b062904240314380431092ba75a9b09892b6b296b9a597a5ba759765b0846084986496b265b2ba9240314380431092ba75a9b48792b6b296b9a597a5ba75976596b265b2ba92904240314380431092ba75a992b6b296b9a597a5ba75976596b265b2ba9240314380431092ba75a992b6b296b9a597a5ba759765746565b2ba92b062964240314380431092ba75a992b6b296b9a597a5 box9517_15_gram1_run32_eq (run_from_eq row9517Orientation.signs 32 54 0x9083938290829280321092ba82b990b7b2969276b9a597a5ba752184708396b2ba92819290429341403143802140431092ba87b982b972b975a9b09890b792b682b6b2969176b9a597a5ba759765986496b265b2ba92b062904240314380431092ba75a9b09892b6b296b9a597a5ba759765b0846084986496b265b2ba9240314380431092ba75a9b48792b6b296b9a597a5ba75976596b265b2ba92904240314380431092ba75a992b6b296 box9517_15_gram1_run64_eq (run_from_eq row9517Orientation.signs 32 22 0x9083938290829280321092ba82b990b7b2969276b9a597a5ba752184708396b2ba92819290429341403143802140431092ba87b982b972b975a9b09890b792b682b6b2969176b9a597a5ba759765986496b265b2ba92b062904240314380431092ba75a9b09892b6b296b9a5 box9517_15_gram1_run96_eq (box9517_15_gram1_run128_eq))))

def box9517_15_gram1 : Tree 12 := .close 150 0x9083938290829280321092ba82b990b7b2969276b9a597a5ba752184708396b2ba92819290429341403143802140431092ba87b982b972b975a9b09890b792b682b6b2969176b9a597a5ba759765986496b265b2ba92b062904240314380431092ba75a9b09892b6b296b9a597a5ba759765b0846084986496b265b2ba9240314380431092ba75a9b48792b6b296b9a597a5ba75976596b265b2ba92904240314380431092ba75a992b6b296b9a597a5ba75976596b265b2ba9240314380431092ba75a992b6b296b9a597a5ba759765746565b2ba92b062964240314380431092ba75a992b6b296b9a597a5ba75ba92964240314380431092ba75a992b6b29697a5ba75ba92964240314380431092ba75a997a5ba75ba9240314380431086b975a997b6b296926440314380
private theorem box9517_15_gram1_checked : box9517_15_gram1.checkToFrom row9517Orientation.signs (fun _ => false) box9517_15_gram0_left = true :=
  Tree.checkToFrom_close_eq box9517_15_gram1_run (by decide +kernel)

private def box9517_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_15_gram0_right.bind (run row9517Orientation.signs 7 0x4031438043104031438040314380))).map Grid.toRows)
private def box9517_15_gram2_run0 : Option (Grid 12) := box9517_15_gram2_run0Rows.map Grid.ofRows
private theorem box9517_15_gram2_run0_eq : (box9517_15_gram0_right.bind (run row9517Orientation.signs 7 0x4031438043104031438040314380)) = box9517_15_gram2_run0 := by decide +kernel

private theorem box9517_15_gram2_run : box9517_15_gram0_right.bind (run row9517Orientation.signs 7 0x4031438043104031438040314380) = box9517_15_gram2_run0 :=
  box9517_15_gram2_run0_eq

private def box9517_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_15_gram2_run0 0 0 5 6 (100550768615032) false).map Grid.toRows)
private def box9517_15_gram2_left : Option (Grid 12) := box9517_15_gram2_leftRows.map Grid.ofRows
private theorem box9517_15_gram2_left_eq : splitChild? row9517Orientation.signs box9517_15_gram2_run0 0 0 5 6 (100550768615032) false = box9517_15_gram2_left := by decide +kernel

private def box9517_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_15_gram2_run0 0 0 5 6 (100550768615032) true).map Grid.toRows)
private def box9517_15_gram2_right : Option (Grid 12) := box9517_15_gram2_rightRows.map Grid.ofRows
private theorem box9517_15_gram2_right_eq : splitChild? row9517Orientation.signs box9517_15_gram2_run0 0 0 5 6 (100550768615032) true = box9517_15_gram2_right := by decide +kernel

private def box9517_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_15_gram2_left.bind (run row9517Orientation.signs 9 0x40314380214040314310b265403143804310))).map Grid.toRows)
private def box9517_15_gram3_run0 : Option (Grid 12) := box9517_15_gram3_run0Rows.map Grid.ofRows
private theorem box9517_15_gram3_run0_eq : (box9517_15_gram2_left.bind (run row9517Orientation.signs 9 0x40314380214040314310b265403143804310)) = box9517_15_gram3_run0 := by decide +kernel

private theorem box9517_15_gram3_run : box9517_15_gram2_left.bind (run row9517Orientation.signs 9 0x40314380214040314310b265403143804310) = box9517_15_gram3_run0 :=
  box9517_15_gram3_run0_eq

private def box9517_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_15_gram3_run0 0 0 6 9 (-77740127095029) false).map Grid.toRows)
private def box9517_15_gram3_left : Option (Grid 12) := box9517_15_gram3_leftRows.map Grid.ofRows
private theorem box9517_15_gram3_left_eq : splitChild? row9517Orientation.signs box9517_15_gram3_run0 0 0 6 9 (-77740127095029) false = box9517_15_gram3_left := by decide +kernel

private def box9517_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_15_gram3_run0 0 0 6 9 (-77740127095029) true).map Grid.toRows)
private def box9517_15_gram3_right : Option (Grid 12) := box9517_15_gram3_rightRows.map Grid.ofRows
private theorem box9517_15_gram3_right_eq : splitChild? row9517Orientation.signs box9517_15_gram3_run0 0 0 6 9 (-77740127095029) true = box9517_15_gram3_right := by decide +kernel

private theorem box9517_15_gram4_run : box9517_15_gram3_left.bind (run row9517Orientation.signs 0 0x0) = box9517_15_gram3_left :=
  run_from_zero row9517Orientation.signs 0 box9517_15_gram3_left

private def box9517_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_15_gram3_left 0 0 5 6 (65213570284317) false).map Grid.toRows)
private def box9517_15_gram4_left : Option (Grid 12) := box9517_15_gram4_leftRows.map Grid.ofRows
private theorem box9517_15_gram4_left_eq : splitChild? row9517Orientation.signs box9517_15_gram3_left 0 0 5 6 (65213570284317) false = box9517_15_gram4_left := by decide +kernel

private def box9517_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_15_gram3_left 0 0 5 6 (65213570284317) true).map Grid.toRows)
private def box9517_15_gram4_right : Option (Grid 12) := box9517_15_gram4_rightRows.map Grid.ofRows
private theorem box9517_15_gram4_right_eq : splitChild? row9517Orientation.signs box9517_15_gram3_left 0 0 5 6 (65213570284317) true = box9517_15_gram4_right := by decide +kernel

private def box9517_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_15_gram4_left.bind (run row9517Orientation.signs 1 0xb652))).map Grid.toRows)
private def box9517_15_gram5_run0 : Option (Grid 12) := box9517_15_gram5_run0Rows.map Grid.ofRows
private theorem box9517_15_gram5_run0_eq : (box9517_15_gram4_left.bind (run row9517Orientation.signs 1 0xb652)) = box9517_15_gram5_run0 := by decide +kernel

private theorem box9517_15_gram5_run : box9517_15_gram4_left.bind (run row9517Orientation.signs 1 0xb652) = box9517_15_gram5_run0 :=
  box9517_15_gram5_run0_eq

def box9517_15_gram5 : Tree 12 := .close 1 0xb652
private theorem box9517_15_gram5_checked : box9517_15_gram5.checkToFrom row9517Orientation.signs (fun _ => false) box9517_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box9517_15_gram5_run (by decide +kernel)

private def box9517_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_15_gram4_right.bind (run row9517Orientation.signs 2 0xb4877465))).map Grid.toRows)
private def box9517_15_gram6_run0 : Option (Grid 12) := box9517_15_gram6_run0Rows.map Grid.ofRows
private theorem box9517_15_gram6_run0_eq : (box9517_15_gram4_right.bind (run row9517Orientation.signs 2 0xb4877465)) = box9517_15_gram6_run0 := by decide +kernel

private theorem box9517_15_gram6_run : box9517_15_gram4_right.bind (run row9517Orientation.signs 2 0xb4877465) = box9517_15_gram6_run0 :=
  box9517_15_gram6_run0_eq

private def box9517_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_15_gram6_run0 0 0 6 9 (-99733248854098) false).map Grid.toRows)
private def box9517_15_gram6_left : Option (Grid 12) := box9517_15_gram6_leftRows.map Grid.ofRows
private theorem box9517_15_gram6_left_eq : splitChild? row9517Orientation.signs box9517_15_gram6_run0 0 0 6 9 (-99733248854098) false = box9517_15_gram6_left := by decide +kernel

private def box9517_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_15_gram6_run0 0 0 6 9 (-99733248854098) true).map Grid.toRows)
private def box9517_15_gram6_right : Option (Grid 12) := box9517_15_gram6_rightRows.map Grid.ofRows
private theorem box9517_15_gram6_right_eq : splitChild? row9517Orientation.signs box9517_15_gram6_run0 0 0 6 9 (-99733248854098) true = box9517_15_gram6_right := by decide +kernel

private def box9517_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_15_gram6_left.bind (run row9517Orientation.signs 4 0x75a997a575a99765))).map Grid.toRows)
private def box9517_15_gram7_run0 : Option (Grid 12) := box9517_15_gram7_run0Rows.map Grid.ofRows
private theorem box9517_15_gram7_run0_eq : (box9517_15_gram6_left.bind (run row9517Orientation.signs 4 0x75a997a575a99765)) = box9517_15_gram7_run0 := by decide +kernel

private theorem box9517_15_gram7_run : box9517_15_gram6_left.bind (run row9517Orientation.signs 4 0x75a997a575a99765) = box9517_15_gram7_run0 :=
  box9517_15_gram7_run0_eq

private def box9517_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_15_gram7_run0 0 0 5 6 (82882169449674) false).map Grid.toRows)
private def box9517_15_gram7_left : Option (Grid 12) := box9517_15_gram7_leftRows.map Grid.ofRows
private theorem box9517_15_gram7_left_eq : splitChild? row9517Orientation.signs box9517_15_gram7_run0 0 0 5 6 (82882169449674) false = box9517_15_gram7_left := by decide +kernel

private def box9517_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_15_gram7_run0 0 0 5 6 (82882169449674) true).map Grid.toRows)
private def box9517_15_gram7_right : Option (Grid 12) := box9517_15_gram7_rightRows.map Grid.ofRows
private theorem box9517_15_gram7_right_eq : splitChild? row9517Orientation.signs box9517_15_gram7_run0 0 0 5 6 (82882169449674) true = box9517_15_gram7_right := by decide +kernel

private def box9517_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_15_gram7_left.bind (run row9517Orientation.signs 18 0x92ba86b9b9a5ba75ba9292ba75a997a5ba75ba9275a997a575a997a575a997a5b2659265))).map Grid.toRows)
private def box9517_15_gram8_run0 : Option (Grid 12) := box9517_15_gram8_run0Rows.map Grid.ofRows
private theorem box9517_15_gram8_run0_eq : (box9517_15_gram7_left.bind (run row9517Orientation.signs 18 0x92ba86b9b9a5ba75ba9292ba75a997a5ba75ba9275a997a575a997a575a997a5b2659265)) = box9517_15_gram8_run0 := by decide +kernel

private theorem box9517_15_gram8_run : box9517_15_gram7_left.bind (run row9517Orientation.signs 18 0x92ba86b9b9a5ba75ba9292ba75a997a5ba75ba9275a997a575a997a575a997a5b2659265) = box9517_15_gram8_run0 :=
  box9517_15_gram8_run0_eq

private def box9517_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_15_gram8_run0 0 0 6 9 (-110729809733632) false).map Grid.toRows)
private def box9517_15_gram8_left : Option (Grid 12) := box9517_15_gram8_leftRows.map Grid.ofRows
private theorem box9517_15_gram8_left_eq : splitChild? row9517Orientation.signs box9517_15_gram8_run0 0 0 6 9 (-110729809733632) false = box9517_15_gram8_left := by decide +kernel

private def box9517_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_15_gram8_run0 0 0 6 9 (-110729809733632) true).map Grid.toRows)
private def box9517_15_gram8_right : Option (Grid 12) := box9517_15_gram8_rightRows.map Grid.ofRows
private theorem box9517_15_gram8_right_eq : splitChild? row9517Orientation.signs box9517_15_gram8_run0 0 0 6 9 (-110729809733632) true = box9517_15_gram8_right := by decide +kernel

private def box9517_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_15_gram8_left.bind (run row9517Orientation.signs 10 0x40b8b496b9a5ba92b092b052904242b6b4969265))).map Grid.toRows)
private def box9517_15_gram9_run0 : Option (Grid 12) := box9517_15_gram9_run0Rows.map Grid.ofRows
private theorem box9517_15_gram9_run0_eq : (box9517_15_gram8_left.bind (run row9517Orientation.signs 10 0x40b8b496b9a5ba92b092b052904242b6b4969265)) = box9517_15_gram9_run0 := by decide +kernel

private theorem box9517_15_gram9_run : box9517_15_gram8_left.bind (run row9517Orientation.signs 10 0x40b8b496b9a5ba92b092b052904242b6b4969265) = box9517_15_gram9_run0 :=
  box9517_15_gram9_run0_eq

def box9517_15_gram9 : Tree 12 := .close 10 0x40b8b496b9a5ba92b092b052904242b6b4969265
private theorem box9517_15_gram9_checked : box9517_15_gram9.checkToFrom row9517Orientation.signs (fun _ => false) box9517_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box9517_15_gram9_run (by decide +kernel)

private def box9517_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_15_gram8_right.bind (run row9517Orientation.signs 22 0x40828042823140314380213043103210819621844082824186b982b982b642b6b4968196b965926586949164))).map Grid.toRows)
private def box9517_15_gram10_run0 : Option (Grid 12) := box9517_15_gram10_run0Rows.map Grid.ofRows
private theorem box9517_15_gram10_run0_eq : (box9517_15_gram8_right.bind (run row9517Orientation.signs 22 0x40828042823140314380213043103210819621844082824186b982b982b642b6b4968196b965926586949164)) = box9517_15_gram10_run0 := by decide +kernel

private theorem box9517_15_gram10_run : box9517_15_gram8_right.bind (run row9517Orientation.signs 22 0x40828042823140314380213043103210819621844082824186b982b982b642b6b4968196b965926586949164) = box9517_15_gram10_run0 :=
  box9517_15_gram10_run0_eq

def box9517_15_gram10 : Tree 12 := .close 22 0x40828042823140314380213043103210819621844082824186b982b982b642b6b4968196b965926586949164
private theorem box9517_15_gram10_checked : box9517_15_gram10.checkToFrom row9517Orientation.signs (fun _ => false) box9517_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box9517_15_gram10_run (by decide +kernel)

def box9517_15_gram8 : Tree 12 := .split 18 0x92ba86b9b9a5ba75ba9292ba75a997a5ba75ba9275a997a575a997a575a997a5b2659265 6 9 (-110729809733632) box9517_15_gram9 box9517_15_gram10
private theorem box9517_15_gram8_checked : box9517_15_gram8.checkToFrom row9517Orientation.signs (fun _ => false) box9517_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box9517_15_gram8_run box9517_15_gram8_left_eq box9517_15_gram8_right_eq box9517_15_gram9_checked box9517_15_gram10_checked

private def box9517_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_15_gram7_right.bind (run row9517Orientation.signs 7 0x95a797a575a997a575a997a59765))).map Grid.toRows)
private def box9517_15_gram11_run0 : Option (Grid 12) := box9517_15_gram11_run0Rows.map Grid.ofRows
private theorem box9517_15_gram11_run0_eq : (box9517_15_gram7_right.bind (run row9517Orientation.signs 7 0x95a797a575a997a575a997a59765)) = box9517_15_gram11_run0 := by decide +kernel

private theorem box9517_15_gram11_run : box9517_15_gram7_right.bind (run row9517Orientation.signs 7 0x95a797a575a997a575a997a59765) = box9517_15_gram11_run0 :=
  box9517_15_gram11_run0_eq

def box9517_15_gram11 : Tree 12 := .close 7 0x95a797a575a997a575a997a59765
private theorem box9517_15_gram11_checked : box9517_15_gram11.checkToFrom row9517Orientation.signs (fun _ => false) box9517_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box9517_15_gram11_run (by decide +kernel)

def box9517_15_gram7 : Tree 12 := .split 4 0x75a997a575a99765 5 6 (82882169449674) box9517_15_gram8 box9517_15_gram11
private theorem box9517_15_gram7_checked : box9517_15_gram7.checkToFrom row9517Orientation.signs (fun _ => false) box9517_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box9517_15_gram7_run box9517_15_gram7_left_eq box9517_15_gram7_right_eq box9517_15_gram8_checked box9517_15_gram11_checked

private def box9517_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_15_gram6_right.bind (run row9517Orientation.signs 4 0x819686b986949164))).map Grid.toRows)
private def box9517_15_gram12_run0 : Option (Grid 12) := box9517_15_gram12_run0Rows.map Grid.ofRows
private theorem box9517_15_gram12_run0_eq : (box9517_15_gram6_right.bind (run row9517Orientation.signs 4 0x819686b986949164)) = box9517_15_gram12_run0 := by decide +kernel

private theorem box9517_15_gram12_run : box9517_15_gram6_right.bind (run row9517Orientation.signs 4 0x819686b986949164) = box9517_15_gram12_run0 :=
  box9517_15_gram12_run0_eq

private def box9517_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_15_gram12_run0 0 0 5 6 (82882169449674) false).map Grid.toRows)
private def box9517_15_gram12_left : Option (Grid 12) := box9517_15_gram12_leftRows.map Grid.ofRows
private theorem box9517_15_gram12_left_eq : splitChild? row9517Orientation.signs box9517_15_gram12_run0 0 0 5 6 (82882169449674) false = box9517_15_gram12_left := by decide +kernel

private def box9517_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_15_gram12_run0 0 0 5 6 (82882169449674) true).map Grid.toRows)
private def box9517_15_gram12_right : Option (Grid 12) := box9517_15_gram12_rightRows.map Grid.ofRows
private theorem box9517_15_gram12_right_eq : splitChild? row9517Orientation.signs box9517_15_gram12_run0 0 0 5 6 (82882169449674) true = box9517_15_gram12_right := by decide +kernel

private def box9517_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_15_gram12_left.bind (run row9517Orientation.signs 17 0x40834382408280428231403143212130321082b6218486b982b642b6b496b965b265))).map Grid.toRows)
private def box9517_15_gram13_run0 : Option (Grid 12) := box9517_15_gram13_run0Rows.map Grid.ofRows
private theorem box9517_15_gram13_run0_eq : (box9517_15_gram12_left.bind (run row9517Orientation.signs 17 0x40834382408280428231403143212130321082b6218486b982b642b6b496b965b265)) = box9517_15_gram13_run0 := by decide +kernel

private theorem box9517_15_gram13_run : box9517_15_gram12_left.bind (run row9517Orientation.signs 17 0x40834382408280428231403143212130321082b6218486b982b642b6b496b965b265) = box9517_15_gram13_run0 :=
  box9517_15_gram13_run0_eq

def box9517_15_gram13 : Tree 12 := .close 17 0x40834382408280428231403143212130321082b6218486b982b642b6b496b965b265
private theorem box9517_15_gram13_checked : box9517_15_gram13.checkToFrom row9517Orientation.signs (fun _ => false) box9517_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box9517_15_gram13_run (by decide +kernel)

private def box9517_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_15_gram12_right.bind (run row9517Orientation.signs 32 0x40b8b06260324031438032104365218482314031438021303210218481435362634282312130321043652184536263428231321021846052504242b6b496b48782b67465b265))).map Grid.toRows)
private def box9517_15_gram14_run0 : Option (Grid 12) := box9517_15_gram14_run0Rows.map Grid.ofRows
private theorem box9517_15_gram14_run0_eq : (box9517_15_gram12_right.bind (run row9517Orientation.signs 32 0x40b8b06260324031438032104365218482314031438021303210218481435362634282312130321043652184536263428231321021846052504242b6b496b48782b67465b265)) = box9517_15_gram14_run0 := by decide +kernel

private def box9517_15_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_15_gram14_run0.bind (run row9517Orientation.signs 3 0x40b8b0626032))).map Grid.toRows)
private def box9517_15_gram14_run32 : Option (Grid 12) := box9517_15_gram14_run32Rows.map Grid.ofRows
private theorem box9517_15_gram14_run32_eq : (box9517_15_gram14_run0.bind (run row9517Orientation.signs 3 0x40b8b0626032)) = box9517_15_gram14_run32 := by decide +kernel

private theorem box9517_15_gram14_run : box9517_15_gram12_right.bind (run row9517Orientation.signs 35 0x40b8b06260324031438032104365218482314031438021303210218481435362634282312130321043652184536263428231321021846052504242b6b496b48782b67465b265) = box9517_15_gram14_run32 :=
  run_from_eq row9517Orientation.signs 32 3 0x40b8b06260324031438032104365218482314031438021303210218481435362634282312130321043652184536263428231321021846052504242b6b496b48782b67465b265 box9517_15_gram14_run0_eq (box9517_15_gram14_run32_eq)

def box9517_15_gram14 : Tree 12 := .close 35 0x40b8b06260324031438032104365218482314031438021303210218481435362634282312130321043652184536263428231321021846052504242b6b496b48782b67465b265
private theorem box9517_15_gram14_checked : box9517_15_gram14.checkToFrom row9517Orientation.signs (fun _ => false) box9517_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box9517_15_gram14_run (by decide +kernel)

def box9517_15_gram12 : Tree 12 := .split 4 0x819686b986949164 5 6 (82882169449674) box9517_15_gram13 box9517_15_gram14
private theorem box9517_15_gram12_checked : box9517_15_gram12.checkToFrom row9517Orientation.signs (fun _ => false) box9517_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box9517_15_gram12_run box9517_15_gram12_left_eq box9517_15_gram12_right_eq box9517_15_gram13_checked box9517_15_gram14_checked

def box9517_15_gram6 : Tree 12 := .split 2 0xb4877465 6 9 (-99733248854098) box9517_15_gram7 box9517_15_gram12
private theorem box9517_15_gram6_checked : box9517_15_gram6.checkToFrom row9517Orientation.signs (fun _ => false) box9517_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box9517_15_gram6_run box9517_15_gram6_left_eq box9517_15_gram6_right_eq box9517_15_gram7_checked box9517_15_gram12_checked

def box9517_15_gram4 : Tree 12 := .split 0 0x0 5 6 (65213570284317) box9517_15_gram5 box9517_15_gram6
private theorem box9517_15_gram4_checked : box9517_15_gram4.checkToFrom row9517Orientation.signs (fun _ => false) box9517_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box9517_15_gram4_run box9517_15_gram4_left_eq box9517_15_gram4_right_eq box9517_15_gram5_checked box9517_15_gram6_checked

private def box9517_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_15_gram3_right.bind (run row9517Orientation.signs 19 0x82404210218340834382408282312130321082b6819621849864816386b9639882b686949364))).map Grid.toRows)
private def box9517_15_gram15_run0 : Option (Grid 12) := box9517_15_gram15_run0Rows.map Grid.ofRows
private theorem box9517_15_gram15_run0_eq : (box9517_15_gram3_right.bind (run row9517Orientation.signs 19 0x82404210218340834382408282312130321082b6819621849864816386b9639882b686949364)) = box9517_15_gram15_run0 := by decide +kernel

private theorem box9517_15_gram15_run : box9517_15_gram3_right.bind (run row9517Orientation.signs 19 0x82404210218340834382408282312130321082b6819621849864816386b9639882b686949364) = box9517_15_gram15_run0 :=
  box9517_15_gram15_run0_eq

def box9517_15_gram15 : Tree 12 := .close 19 0x82404210218340834382408282312130321082b6819621849864816386b9639882b686949364
private theorem box9517_15_gram15_checked : box9517_15_gram15.checkToFrom row9517Orientation.signs (fun _ => false) box9517_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box9517_15_gram15_run (by decide +kernel)

def box9517_15_gram3 : Tree 12 := .split 9 0x40314380214040314310b265403143804310 6 9 (-77740127095029) box9517_15_gram4 box9517_15_gram15
private theorem box9517_15_gram3_checked : box9517_15_gram3.checkToFrom row9517Orientation.signs (fun _ => false) box9517_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box9517_15_gram3_run box9517_15_gram3_left_eq box9517_15_gram3_right_eq box9517_15_gram4_checked box9517_15_gram15_checked

private def box9517_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_15_gram2_right.bind (run row9517Orientation.signs 22 0x8430431040b8b0757083b062403143806084876486544031438054b6b2544371b48774656052403143804310))).map Grid.toRows)
private def box9517_15_gram16_run0 : Option (Grid 12) := box9517_15_gram16_run0Rows.map Grid.ofRows
private theorem box9517_15_gram16_run0_eq : (box9517_15_gram2_right.bind (run row9517Orientation.signs 22 0x8430431040b8b0757083b062403143806084876486544031438054b6b2544371b48774656052403143804310)) = box9517_15_gram16_run0 := by decide +kernel

private theorem box9517_15_gram16_run : box9517_15_gram2_right.bind (run row9517Orientation.signs 22 0x8430431040b8b0757083b062403143806084876486544031438054b6b2544371b48774656052403143804310) = box9517_15_gram16_run0 :=
  box9517_15_gram16_run0_eq

def box9517_15_gram16 : Tree 12 := .close 22 0x8430431040b8b0757083b062403143806084876486544031438054b6b2544371b48774656052403143804310
private theorem box9517_15_gram16_checked : box9517_15_gram16.checkToFrom row9517Orientation.signs (fun _ => false) box9517_15_gram2_right = true :=
  Tree.checkToFrom_close_eq box9517_15_gram16_run (by decide +kernel)

def box9517_15_gram2 : Tree 12 := .split 7 0x4031438043104031438040314380 5 6 (100550768615032) box9517_15_gram3 box9517_15_gram16
private theorem box9517_15_gram2_checked : box9517_15_gram2.checkToFrom row9517Orientation.signs (fun _ => false) box9517_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box9517_15_gram2_run box9517_15_gram2_left_eq box9517_15_gram2_right_eq box9517_15_gram3_checked box9517_15_gram16_checked

def box9517_15_gram0 : Tree 12 := .split 12 0x97a5403175ba92baba7575bab49885b7b2a5ba7550424371 6 9 (-121726370613166) box9517_15_gram1 box9517_15_gram2
private theorem box9517_15_gram0_checked : box9517_15_gram0.checkToFrom row9517Orientation.signs (fun _ => false) box9517_15_start = true :=
  Tree.checkToFrom_split_eq box9517_15_gram0_run box9517_15_gram0_left_eq box9517_15_gram0_right_eq box9517_15_gram1_checked box9517_15_gram2_checked

def box9517_15 : CoherenceTree 12 := .box box9517_15_gram0

theorem box9517_15_checked : box9517_15.withAngles row9517Pattern row9517Orientation.signs row9517Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9517Pattern) (s := row9517Orientation.signs) (cuts := row9517Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box9517_15_gram0)
    box9517_15_start_eq box9517_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

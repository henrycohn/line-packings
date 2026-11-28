module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

/-! # Gram checks for row 30328 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_16_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram202_left.bind (run row30328Orientation.signs 6 0x6120a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_16_gram203_run0 : Option (Grid 12) := box30328_16_gram203_run0Rows.map Grid.ofRows
private theorem box30328_16_gram203_run0_eq : (box30328_16_gram202_left.bind (run row30328Orientation.signs 6 0x6120a0b5b0a5b052a0512150)) = box30328_16_gram203_run0 := by decide +kernel

private theorem box30328_16_gram203_run : box30328_16_gram202_left.bind (run row30328Orientation.signs 6 0x6120a0b5b0a5b052a0512150) = box30328_16_gram203_run0 :=
  box30328_16_gram203_run0_eq

private def box30328_16_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram203_run0 0 0 0 7 (45318166141760) false).map Grid.toRows)
private def box30328_16_gram203_left : Option (Grid 12) := box30328_16_gram203_leftRows.map Grid.ofRows
private theorem box30328_16_gram203_left_eq : splitChild? row30328Orientation.signs box30328_16_gram203_run0 0 0 0 7 (45318166141760) false = box30328_16_gram203_left := by decide +kernel

private def box30328_16_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram203_run0 0 0 0 7 (45318166141760) true).map Grid.toRows)
private def box30328_16_gram203_right : Option (Grid 12) := box30328_16_gram203_rightRows.map Grid.ofRows
private theorem box30328_16_gram203_right_eq : splitChild? row30328Orientation.signs box30328_16_gram203_run0 0 0 0 7 (45318166141760) true = box30328_16_gram203_right := by decide +kernel

private def box30328_16_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram203_left.bind (run row30328Orientation.signs 32 0x97a29762a2b172b1927176b0a1b091b071b0b9a097a0b2a072a0ba70a270b170217021ba90a79276907697a2b0a290a270a2a0726072a0b1b071ba2176b0a1b0b2a072a0ba70a270b170217092a672b571a5a672a0726072b052b271b071a051ba21a1b071b072a0ba70a67072b571a5b0a5a0726072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0712072b571a5b0a5a072b052b271a051a1b072a0712072b5a072b052b27172a0a07272a07120))).map Grid.toRows)
private def box30328_16_gram204_run0 : Option (Grid 12) := box30328_16_gram204_run0Rows.map Grid.ofRows
private theorem box30328_16_gram204_run0_eq : (box30328_16_gram203_left.bind (run row30328Orientation.signs 32 0x97a29762a2b172b1927176b0a1b091b071b0b9a097a0b2a072a0ba70a270b170217021ba90a79276907697a2b0a290a270a2a0726072a0b1b071ba2176b0a1b0b2a072a0ba70a270b170217092a672b571a5a672a0726072b052b271b071a051ba21a1b071b072a0ba70a67072b571a5b0a5a0726072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0712072b571a5b0a5a072b052b271a051a1b072a0712072b5a072b052b27172a0a07272a07120)) = box30328_16_gram204_run0 := by decide +kernel

private def box30328_16_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram204_run0.bind (run row30328Orientation.signs 32 0x97a29762a2b172b1927176b0a1b091b071b0b9a097a0b2a072a0ba70a270b170217021ba90a79276907697a2b0a290a270a2a0726072a0b1b071ba2176b0a1b0b2a072a0ba70a270b170217092a672b571a5a672a0726072b052b271b071a051ba21a1b071b072a0ba70a67072b571a5b0a5a0726072b052b271a051))).map Grid.toRows)
private def box30328_16_gram204_run32 : Option (Grid 12) := box30328_16_gram204_run32Rows.map Grid.ofRows
private theorem box30328_16_gram204_run32_eq : (box30328_16_gram204_run0.bind (run row30328Orientation.signs 32 0x97a29762a2b172b1927176b0a1b091b071b0b9a097a0b2a072a0ba70a270b170217021ba90a79276907697a2b0a290a270a2a0726072a0b1b071ba2176b0a1b0b2a072a0ba70a270b170217092a672b571a5a672a0726072b052b271b071a051ba21a1b071b072a0ba70a67072b571a5b0a5a0726072b052b271a051)) = box30328_16_gram204_run32 := by decide +kernel

private def box30328_16_gram204_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram204_run32.bind (run row30328Orientation.signs 30 0x97a29762a2b172b1927176b0a1b091b071b0b9a097a0b2a072a0ba70a270b170217021ba90a79276907697a2b0a290a270a2a0726072a0b1b071ba21))).map Grid.toRows)
private def box30328_16_gram204_run64 : Option (Grid 12) := box30328_16_gram204_run64Rows.map Grid.ofRows
private theorem box30328_16_gram204_run64_eq : (box30328_16_gram204_run32.bind (run row30328Orientation.signs 30 0x97a29762a2b172b1927176b0a1b091b071b0b9a097a0b2a072a0ba70a270b170217021ba90a79276907697a2b0a290a270a2a0726072a0b1b071ba21)) = box30328_16_gram204_run64 := by decide +kernel

private theorem box30328_16_gram204_run : box30328_16_gram203_left.bind (run row30328Orientation.signs 94 0x97a29762a2b172b1927176b0a1b091b071b0b9a097a0b2a072a0ba70a270b170217021ba90a79276907697a2b0a290a270a2a0726072a0b1b071ba2176b0a1b0b2a072a0ba70a270b170217092a672b571a5a672a0726072b052b271b071a051ba21a1b071b072a0ba70a67072b571a5b0a5a0726072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0712072b571a5b0a5a072b052b271a051a1b072a0712072b5a072b052b27172a0a07272a07120) = box30328_16_gram204_run64 :=
  run_from_eq row30328Orientation.signs 32 62 0x97a29762a2b172b1927176b0a1b091b071b0b9a097a0b2a072a0ba70a270b170217021ba90a79276907697a2b0a290a270a2a0726072a0b1b071ba2176b0a1b0b2a072a0ba70a270b170217092a672b571a5a672a0726072b052b271b071a051ba21a1b071b072a0ba70a67072b571a5b0a5a0726072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0712072b571a5b0a5a072b052b271a051a1b072a0712072b5a072b052b27172a0a07272a07120 box30328_16_gram204_run0_eq (run_from_eq row30328Orientation.signs 32 30 0x97a29762a2b172b1927176b0a1b091b071b0b9a097a0b2a072a0ba70a270b170217021ba90a79276907697a2b0a290a270a2a0726072a0b1b071ba2176b0a1b0b2a072a0ba70a270b170217092a672b571a5a672a0726072b052b271b071a051ba21a1b071b072a0ba70a67072b571a5b0a5a0726072b052b271a051 box30328_16_gram204_run32_eq (box30328_16_gram204_run64_eq))

def box30328_16_gram204 : Tree 12 := .close 94 0x97a29762a2b172b1927176b0a1b091b071b0b9a097a0b2a072a0ba70a270b170217021ba90a79276907697a2b0a290a270a2a0726072a0b1b071ba2176b0a1b0b2a072a0ba70a270b170217092a672b571a5a672a0726072b052b271b071a051ba21a1b071b072a0ba70a67072b571a5b0a5a0726072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0712072b571a5b0a5a072b052b271a051a1b072a0712072b5a072b052b27172a0a07272a07120
private theorem box30328_16_gram204_checked : box30328_16_gram204.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram203_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram204_run (by decide +kernel)

private theorem box30328_16_gram205_run : box30328_16_gram203_right.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram203_right :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram203_right

private def box30328_16_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram203_right 0 0 5 7 (-185323202973695) false).map Grid.toRows)
private def box30328_16_gram205_left : Option (Grid 12) := box30328_16_gram205_leftRows.map Grid.ofRows
private theorem box30328_16_gram205_left_eq : splitChild? row30328Orientation.signs box30328_16_gram203_right 0 0 5 7 (-185323202973695) false = box30328_16_gram205_left := by decide +kernel

private def box30328_16_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram203_right 0 0 5 7 (-185323202973695) true).map Grid.toRows)
private def box30328_16_gram205_right : Option (Grid 12) := box30328_16_gram205_rightRows.map Grid.ofRows
private theorem box30328_16_gram205_right_eq : splitChild? row30328Orientation.signs box30328_16_gram203_right 0 0 5 7 (-185323202973695) true = box30328_16_gram205_right := by decide +kernel

private def box30328_16_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram205_left.bind (run row30328Orientation.signs 32 0x92a6a672a072b052b071a051a6b0a1b071b0b2a072a0a0726072b052b071a051a1b071b0b2a072a072b571a5a072b052b071a051a1b071b0b2a072a071a5b0a5b0a2a072a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_16_gram206_run0 : Option (Grid 12) := box30328_16_gram206_run0Rows.map Grid.ofRows
private theorem box30328_16_gram206_run0_eq : (box30328_16_gram205_left.bind (run row30328Orientation.signs 32 0x92a6a672a072b052b071a051a6b0a1b071b0b2a072a0a0726072b052b071a051a1b071b0b2a072a072b571a5a072b052b071a051a1b071b0b2a072a071a5b0a5b0a2a072a05172b5a1b5b2a5ba75)) = box30328_16_gram206_run0 := by decide +kernel

private def box30328_16_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram206_run0.bind (run row30328Orientation.signs 7 0x92a6a672a072b052b071a051a6b0))).map Grid.toRows)
private def box30328_16_gram206_run32 : Option (Grid 12) := box30328_16_gram206_run32Rows.map Grid.ofRows
private theorem box30328_16_gram206_run32_eq : (box30328_16_gram206_run0.bind (run row30328Orientation.signs 7 0x92a6a672a072b052b071a051a6b0)) = box30328_16_gram206_run32 := by decide +kernel

private theorem box30328_16_gram206_run : box30328_16_gram205_left.bind (run row30328Orientation.signs 39 0x92a6a672a072b052b071a051a6b0a1b071b0b2a072a0a0726072b052b071a051a1b071b0b2a072a072b571a5a072b052b071a051a1b071b0b2a072a071a5b0a5b0a2a072a05172b5a1b5b2a5ba75) = box30328_16_gram206_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x92a6a672a072b052b071a051a6b0a1b071b0b2a072a0a0726072b052b071a051a1b071b0b2a072a072b571a5a072b052b071a051a1b071b0b2a072a071a5b0a5b0a2a072a05172b5a1b5b2a5ba75 box30328_16_gram206_run0_eq (box30328_16_gram206_run32_eq)

private def box30328_16_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram206_run32 0 0 0 5 (172297390731938) false).map Grid.toRows)
private def box30328_16_gram206_left : Option (Grid 12) := box30328_16_gram206_leftRows.map Grid.ofRows
private theorem box30328_16_gram206_left_eq : splitChild? row30328Orientation.signs box30328_16_gram206_run32 0 0 0 5 (172297390731938) false = box30328_16_gram206_left := by decide +kernel

private def box30328_16_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram206_run32 0 0 0 5 (172297390731938) true).map Grid.toRows)
private def box30328_16_gram206_right : Option (Grid 12) := box30328_16_gram206_rightRows.map Grid.ofRows
private theorem box30328_16_gram206_right_eq : splitChild? row30328Orientation.signs box30328_16_gram206_run32 0 0 0 5 (172297390731938) true = box30328_16_gram206_right := by decide +kernel

private def box30328_16_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram206_left.bind (run row30328Orientation.signs 32 0x61a9a672a172917261727162a2b1b26172617621a6b076b072a0ba7061a9a0b5b0a5b1a2a672a172917261726072b052a2b1b271a051a6b076b0a1b071b097a072a0ba70a270b17092a690a2a0726072b052b071a051ba21a6b0a1b071b0b2a072a02150))).map Grid.toRows)
private def box30328_16_gram207_run0 : Option (Grid 12) := box30328_16_gram207_run0Rows.map Grid.ofRows
private theorem box30328_16_gram207_run0_eq : (box30328_16_gram206_left.bind (run row30328Orientation.signs 32 0x61a9a672a172917261727162a2b1b26172617621a6b076b072a0ba7061a9a0b5b0a5b1a2a672a172917261726072b052a2b1b271a051a6b076b0a1b071b097a072a0ba70a270b17092a690a2a0726072b052b071a051ba21a6b0a1b071b0b2a072a02150)) = box30328_16_gram207_run0 := by decide +kernel

private def box30328_16_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram207_run0.bind (run row30328Orientation.signs 18 0x61a9a672a172917261727162a2b1b26172617621a6b076b072a0ba7061a9a0b5b0a5b1a2))).map Grid.toRows)
private def box30328_16_gram207_run32 : Option (Grid 12) := box30328_16_gram207_run32Rows.map Grid.ofRows
private theorem box30328_16_gram207_run32_eq : (box30328_16_gram207_run0.bind (run row30328Orientation.signs 18 0x61a9a672a172917261727162a2b1b26172617621a6b076b072a0ba7061a9a0b5b0a5b1a2)) = box30328_16_gram207_run32 := by decide +kernel

private theorem box30328_16_gram207_run : box30328_16_gram206_left.bind (run row30328Orientation.signs 50 0x61a9a672a172917261727162a2b1b26172617621a6b076b072a0ba7061a9a0b5b0a5b1a2a672a172917261726072b052a2b1b271a051a6b076b0a1b071b097a072a0ba70a270b17092a690a2a0726072b052b071a051ba21a6b0a1b071b0b2a072a02150) = box30328_16_gram207_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x61a9a672a172917261727162a2b1b26172617621a6b076b072a0ba7061a9a0b5b0a5b1a2a672a172917261726072b052a2b1b271a051a6b076b0a1b071b097a072a0ba70a270b17092a690a2a0726072b052b071a051ba21a6b0a1b071b0b2a072a02150 box30328_16_gram207_run0_eq (box30328_16_gram207_run32_eq)

def box30328_16_gram207 : Tree 12 := .close 50 0x61a9a672a172917261727162a2b1b26172617621a6b076b072a0ba7061a9a0b5b0a5b1a2a672a172917261726072b052a2b1b271a051a6b076b0a1b071b097a072a0ba70a270b17092a690a2a0726072b052b071a051ba21a6b0a1b071b0b2a072a02150
private theorem box30328_16_gram207_checked : box30328_16_gram207.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram206_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram207_run (by decide +kernel)

private def box30328_16_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram206_right.bind (run row30328Orientation.signs 32 0x762176b072a061a92176b0a571a2b0a2a672a172a07260727152a2b1b2617261a0517621b2a072a061a9a6b0a1b0a0b5b1a5b0a5917261726072b05272b1a051ba21a1b071b0b2a072a0a2b5a0b5b0a597a2b1a2b052a2b1b271a051ba21a1b071b072a02150))).map Grid.toRows)
private def box30328_16_gram208_run0 : Option (Grid 12) := box30328_16_gram208_run0Rows.map Grid.ofRows
private theorem box30328_16_gram208_run0_eq : (box30328_16_gram206_right.bind (run row30328Orientation.signs 32 0x762176b072a061a92176b0a571a2b0a2a672a172a07260727152a2b1b2617261a0517621b2a072a061a9a6b0a1b0a0b5b1a5b0a5917261726072b05272b1a051ba21a1b071b0b2a072a0a2b5a0b5b0a597a2b1a2b052a2b1b271a051ba21a1b071b072a02150)) = box30328_16_gram208_run0 := by decide +kernel

private def box30328_16_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram208_run0.bind (run row30328Orientation.signs 19 0x762176b072a061a92176b0a571a2b0a2a672a172a07260727152a2b1b2617261a0517621b2a0))).map Grid.toRows)
private def box30328_16_gram208_run32 : Option (Grid 12) := box30328_16_gram208_run32Rows.map Grid.ofRows
private theorem box30328_16_gram208_run32_eq : (box30328_16_gram208_run0.bind (run row30328Orientation.signs 19 0x762176b072a061a92176b0a571a2b0a2a672a172a07260727152a2b1b2617261a0517621b2a0)) = box30328_16_gram208_run32 := by decide +kernel

private theorem box30328_16_gram208_run : box30328_16_gram206_right.bind (run row30328Orientation.signs 51 0x762176b072a061a92176b0a571a2b0a2a672a172a07260727152a2b1b2617261a0517621b2a072a061a9a6b0a1b0a0b5b1a5b0a5917261726072b05272b1a051ba21a1b071b0b2a072a0a2b5a0b5b0a597a2b1a2b052a2b1b271a051ba21a1b071b072a02150) = box30328_16_gram208_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x762176b072a061a92176b0a571a2b0a2a672a172a07260727152a2b1b2617261a0517621b2a072a061a9a6b0a1b0a0b5b1a5b0a5917261726072b05272b1a051ba21a1b071b0b2a072a0a2b5a0b5b0a597a2b1a2b052a2b1b271a051ba21a1b071b072a02150 box30328_16_gram208_run0_eq (box30328_16_gram208_run32_eq)

def box30328_16_gram208 : Tree 12 := .close 51 0x762176b072a061a92176b0a571a2b0a2a672a172a07260727152a2b1b2617261a0517621b2a072a061a9a6b0a1b0a0b5b1a5b0a5917261726072b05272b1a051ba21a1b071b0b2a072a0a2b5a0b5b0a597a2b1a2b052a2b1b271a051ba21a1b071b072a02150
private theorem box30328_16_gram208_checked : box30328_16_gram208.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram206_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram208_run (by decide +kernel)

def box30328_16_gram206 : Tree 12 := .split 39 0x92a6a672a072b052b071a051a6b0a1b071b0b2a072a0a0726072b052b071a051a1b071b0b2a072a072b571a5a072b052b071a051a1b071b0b2a072a071a5b0a5b0a2a072a05172b5a1b5b2a5ba75 0 5 (172297390731938) box30328_16_gram207 box30328_16_gram208
private theorem box30328_16_gram206_checked : box30328_16_gram206.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram205_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram206_run box30328_16_gram206_left_eq box30328_16_gram206_right_eq box30328_16_gram207_checked box30328_16_gram208_checked

private def box30328_16_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram205_right.bind (run row30328Orientation.signs 32 0xa432a461436163416431316064a961a963b843b831b742968673917261726072a451a6b076b0a1b071b097a072a032a0ba70b3706370b170b310421031b792a68765b3a290a2a6726572a3726372a0726072b052b071a051a6b0a1b071b0b2a072a032a0b370a370a270b17072b571a565b2a0726072b052b271b071a051a1b071b072a0217072b571a5a072b052b271b071a051a1b072a092a671a5b0a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_16_gram209_run0 : Option (Grid 12) := box30328_16_gram209_run0Rows.map Grid.ofRows
private theorem box30328_16_gram209_run0_eq : (box30328_16_gram205_right.bind (run row30328Orientation.signs 32 0xa432a461436163416431316064a961a963b843b831b742968673917261726072a451a6b076b0a1b071b097a072a032a0ba70b3706370b170b310421031b792a68765b3a290a2a6726572a3726372a0726072b052b071a051a6b0a1b071b0b2a072a032a0b370a370a270b17072b571a565b2a0726072b052b271b071a051a1b071b072a0217072b571a5a072b052b271b071a051a1b072a092a671a5b0a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75)) = box30328_16_gram209_run0 := by decide +kernel

private def box30328_16_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram209_run0.bind (run row30328Orientation.signs 32 0xa432a461436163416431316064a961a963b843b831b742968673917261726072a451a6b076b0a1b071b097a072a032a0ba70b3706370b170b310421031b792a68765b3a290a2a6726572a3726372a0726072b052b071a051a6b0a1b071b0b2a072a032a0b370a370a270b17072b571a565b2))).map Grid.toRows)
private def box30328_16_gram209_run32 : Option (Grid 12) := box30328_16_gram209_run32Rows.map Grid.ofRows
private theorem box30328_16_gram209_run32_eq : (box30328_16_gram209_run0.bind (run row30328Orientation.signs 32 0xa432a461436163416431316064a961a963b843b831b742968673917261726072a451a6b076b0a1b071b097a072a032a0ba70b3706370b170b310421031b792a68765b3a290a2a6726572a3726372a0726072b052b071a051a6b0a1b071b0b2a072a032a0b370a370a270b17072b571a565b2)) = box30328_16_gram209_run32 := by decide +kernel

private def box30328_16_gram209_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram209_run32.bind (run row30328Orientation.signs 25 0xa432a461436163416431316064a961a963b843b831b742968673917261726072a451a6b076b0a1b071b097a072a032a0ba70))).map Grid.toRows)
private def box30328_16_gram209_run64 : Option (Grid 12) := box30328_16_gram209_run64Rows.map Grid.ofRows
private theorem box30328_16_gram209_run64_eq : (box30328_16_gram209_run32.bind (run row30328Orientation.signs 25 0xa432a461436163416431316064a961a963b843b831b742968673917261726072a451a6b076b0a1b071b097a072a032a0ba70)) = box30328_16_gram209_run64 := by decide +kernel

private theorem box30328_16_gram209_run : box30328_16_gram205_right.bind (run row30328Orientation.signs 89 0xa432a461436163416431316064a961a963b843b831b742968673917261726072a451a6b076b0a1b071b097a072a032a0ba70b3706370b170b310421031b792a68765b3a290a2a6726572a3726372a0726072b052b071a051a6b0a1b071b0b2a072a032a0b370a370a270b17072b571a565b2a0726072b052b271b071a051a1b071b072a0217072b571a5a072b052b271b071a051a1b072a092a671a5b0a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75) = box30328_16_gram209_run64 :=
  run_from_eq row30328Orientation.signs 32 57 0xa432a461436163416431316064a961a963b843b831b742968673917261726072a451a6b076b0a1b071b097a072a032a0ba70b3706370b170b310421031b792a68765b3a290a2a6726572a3726372a0726072b052b071a051a6b0a1b071b0b2a072a032a0b370a370a270b17072b571a565b2a0726072b052b271b071a051a1b071b072a0217072b571a5a072b052b271b071a051a1b072a092a671a5b0a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75 box30328_16_gram209_run0_eq (run_from_eq row30328Orientation.signs 32 25 0xa432a461436163416431316064a961a963b843b831b742968673917261726072a451a6b076b0a1b071b097a072a032a0ba70b3706370b170b310421031b792a68765b3a290a2a6726572a3726372a0726072b052b071a051a6b0a1b071b0b2a072a032a0b370a370a270b17072b571a565b2 box30328_16_gram209_run32_eq (box30328_16_gram209_run64_eq))

def box30328_16_gram209 : Tree 12 := .close 89 0xa432a461436163416431316064a961a963b843b831b742968673917261726072a451a6b076b0a1b071b097a072a032a0ba70b3706370b170b310421031b792a68765b3a290a2a6726572a3726372a0726072b052b071a051a6b0a1b071b0b2a072a032a0b370a370a270b17072b571a565b2a0726072b052b271b071a051a1b071b072a0217072b571a5a072b052b271b071a051a1b072a092a671a5b0a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75
private theorem box30328_16_gram209_checked : box30328_16_gram209.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram205_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram209_run (by decide +kernel)

def box30328_16_gram205 : Tree 12 := .split 0 0x0 5 7 (-185323202973695) box30328_16_gram206 box30328_16_gram209
private theorem box30328_16_gram205_checked : box30328_16_gram205.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram203_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram205_run box30328_16_gram205_left_eq box30328_16_gram205_right_eq box30328_16_gram206_checked box30328_16_gram209_checked

def box30328_16_gram203 : Tree 12 := .split 6 0x6120a0b5b0a5b052a0512150 0 7 (45318166141760) box30328_16_gram204 box30328_16_gram205
theorem box30328_16_gram203_checked : box30328_16_gram203.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram202_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram203_run box30328_16_gram203_left_eq box30328_16_gram203_right_eq box30328_16_gram204_checked box30328_16_gram205_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

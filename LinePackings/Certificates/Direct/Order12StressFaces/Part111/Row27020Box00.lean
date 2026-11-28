module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27020 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27020_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27020Pattern row27020Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27020_0_start : Option (Grid 12) := box27020_0_startRows.map Grid.ofRows
private theorem box27020_0_start_eq : (some (angleStart row27020Pattern row27020Cuts (203787883138514, 204157319045446))) = box27020_0_start := by decide +kernel

private def box27020_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_start.bind (run row27020Orientation.signs 25 0x9154549193412150541050415021215091545491504150212150541091545491b195927591545043a1526152549150212150))).map Grid.toRows)
private def box27020_0_gram0_run0 : Option (Grid 12) := box27020_0_gram0_run0Rows.map Grid.ofRows
private theorem box27020_0_gram0_run0_eq : (box27020_0_start.bind (run row27020Orientation.signs 25 0x9154549193412150541050415021215091545491504150212150541091545491b195927591545043a1526152549150212150)) = box27020_0_gram0_run0 := by decide +kernel

private theorem box27020_0_gram0_run : box27020_0_start.bind (run row27020Orientation.signs 25 0x9154549193412150541050415021215091545491504150212150541091545491b195927591545043a1526152549150212150) = box27020_0_gram0_run0 :=
  box27020_0_gram0_run0_eq

private def box27020_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_0_gram0_run0 0 0 1 7 (-108883598559678) false).map Grid.toRows)
private def box27020_0_gram0_left : Option (Grid 12) := box27020_0_gram0_leftRows.map Grid.ofRows
private theorem box27020_0_gram0_left_eq : splitChild? row27020Orientation.signs box27020_0_gram0_run0 0 0 1 7 (-108883598559678) false = box27020_0_gram0_left := by decide +kernel

private def box27020_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_0_gram0_run0 0 0 1 7 (-108883598559678) true).map Grid.toRows)
private def box27020_0_gram0_right : Option (Grid 12) := box27020_0_gram0_rightRows.map Grid.ofRows
private theorem box27020_0_gram0_right_eq : splitChild? row27020Orientation.signs box27020_0_gram0_run0 0 0 1 7 (-108883598559678) true = box27020_0_gram0_right := by decide +kernel

private def box27020_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram0_left.bind (run row27020Orientation.signs 8 0x92a696a7b187a2869253a78182713210))).map Grid.toRows)
private def box27020_0_gram1_run0 : Option (Grid 12) := box27020_0_gram1_run0Rows.map Grid.ofRows
private theorem box27020_0_gram1_run0_eq : (box27020_0_gram0_left.bind (run row27020Orientation.signs 8 0x92a696a7b187a2869253a78182713210)) = box27020_0_gram1_run0 := by decide +kernel

private theorem box27020_0_gram1_run : box27020_0_gram0_left.bind (run row27020Orientation.signs 8 0x92a696a7b187a2869253a78182713210) = box27020_0_gram1_run0 :=
  box27020_0_gram1_run0_eq

private def box27020_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_0_gram1_run0 0 0 3 7 (75175653335461) false).map Grid.toRows)
private def box27020_0_gram1_left : Option (Grid 12) := box27020_0_gram1_leftRows.map Grid.ofRows
private theorem box27020_0_gram1_left_eq : splitChild? row27020Orientation.signs box27020_0_gram1_run0 0 0 3 7 (75175653335461) false = box27020_0_gram1_left := by decide +kernel

private def box27020_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_0_gram1_run0 0 0 3 7 (75175653335461) true).map Grid.toRows)
private def box27020_0_gram1_right : Option (Grid 12) := box27020_0_gram1_rightRows.map Grid.ofRows
private theorem box27020_0_gram1_right_eq : splitChild? row27020Orientation.signs box27020_0_gram1_run0 0 0 3 7 (75175653335461) true = box27020_0_gram1_right := by decide +kernel

private def box27020_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram1_left.bind (run row27020Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27020_0_gram2_run0 : Option (Grid 12) := box27020_0_gram2_run0Rows.map Grid.ofRows
private theorem box27020_0_gram2_run0_eq : (box27020_0_gram1_left.bind (run row27020Orientation.signs 1 0xb387)) = box27020_0_gram2_run0 := by decide +kernel

private theorem box27020_0_gram2_run : box27020_0_gram1_left.bind (run row27020Orientation.signs 1 0xb387) = box27020_0_gram2_run0 :=
  box27020_0_gram2_run0_eq

private def box27020_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_0_gram2_run0 0 0 1 7 (-156520458802562) false).map Grid.toRows)
private def box27020_0_gram2_left : Option (Grid 12) := box27020_0_gram2_leftRows.map Grid.ofRows
private theorem box27020_0_gram2_left_eq : splitChild? row27020Orientation.signs box27020_0_gram2_run0 0 0 1 7 (-156520458802562) false = box27020_0_gram2_left := by decide +kernel

private def box27020_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_0_gram2_run0 0 0 1 7 (-156520458802562) true).map Grid.toRows)
private def box27020_0_gram2_right : Option (Grid 12) := box27020_0_gram2_rightRows.map Grid.ofRows
private theorem box27020_0_gram2_right_eq : splitChild? row27020Orientation.signs box27020_0_gram2_run0 0 0 1 7 (-156520458802562) true = box27020_0_gram2_right := by decide +kernel

private def box27020_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram2_left.bind (run row27020Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27020_0_gram3_run0 : Option (Grid 12) := box27020_0_gram3_run0Rows.map Grid.ofRows
private theorem box27020_0_gram3_run0_eq : (box27020_0_gram2_left.bind (run row27020Orientation.signs 2 0x31203271)) = box27020_0_gram3_run0 := by decide +kernel

private theorem box27020_0_gram3_run : box27020_0_gram2_left.bind (run row27020Orientation.signs 2 0x31203271) = box27020_0_gram3_run0 :=
  box27020_0_gram3_run0_eq

def box27020_0_gram3 : Tree 12 := .close 2 0x31203271
private theorem box27020_0_gram3_checked : box27020_0_gram3.checkToFrom row27020Orientation.signs (fun _ => false) box27020_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box27020_0_gram3_run (by decide +kernel)

private def box27020_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram2_right.bind (run row27020Orientation.signs 2 0xa1757451))).map Grid.toRows)
private def box27020_0_gram4_run0 : Option (Grid 12) := box27020_0_gram4_run0Rows.map Grid.ofRows
private theorem box27020_0_gram4_run0_eq : (box27020_0_gram2_right.bind (run row27020Orientation.signs 2 0xa1757451)) = box27020_0_gram4_run0 := by decide +kernel

private theorem box27020_0_gram4_run : box27020_0_gram2_right.bind (run row27020Orientation.signs 2 0xa1757451) = box27020_0_gram4_run0 :=
  box27020_0_gram4_run0_eq

private def box27020_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_0_gram4_run0 0 0 3 7 (44392765704685) false).map Grid.toRows)
private def box27020_0_gram4_left : Option (Grid 12) := box27020_0_gram4_leftRows.map Grid.ofRows
private theorem box27020_0_gram4_left_eq : splitChild? row27020Orientation.signs box27020_0_gram4_run0 0 0 3 7 (44392765704685) false = box27020_0_gram4_left := by decide +kernel

private def box27020_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_0_gram4_run0 0 0 3 7 (44392765704685) true).map Grid.toRows)
private def box27020_0_gram4_right : Option (Grid 12) := box27020_0_gram4_rightRows.map Grid.ofRows
private theorem box27020_0_gram4_right_eq : splitChild? row27020Orientation.signs box27020_0_gram4_run0 0 0 3 7 (44392765704685) true = box27020_0_gram4_right := by decide +kernel

private def box27020_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram4_left.bind (run row27020Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27020_0_gram5_run0 : Option (Grid 12) := box27020_0_gram5_run0Rows.map Grid.ofRows
private theorem box27020_0_gram5_run0_eq : (box27020_0_gram4_left.bind (run row27020Orientation.signs 1 0xb387)) = box27020_0_gram5_run0 := by decide +kernel

private theorem box27020_0_gram5_run : box27020_0_gram4_left.bind (run row27020Orientation.signs 1 0xb387) = box27020_0_gram5_run0 :=
  box27020_0_gram5_run0_eq

private def box27020_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_0_gram5_run0 0 0 1 7 (-132702028681120) false).map Grid.toRows)
private def box27020_0_gram5_left : Option (Grid 12) := box27020_0_gram5_leftRows.map Grid.ofRows
private theorem box27020_0_gram5_left_eq : splitChild? row27020Orientation.signs box27020_0_gram5_run0 0 0 1 7 (-132702028681120) false = box27020_0_gram5_left := by decide +kernel

private def box27020_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_0_gram5_run0 0 0 1 7 (-132702028681120) true).map Grid.toRows)
private def box27020_0_gram5_right : Option (Grid 12) := box27020_0_gram5_rightRows.map Grid.ofRows
private theorem box27020_0_gram5_right_eq : splitChild? row27020Orientation.signs box27020_0_gram5_run0 0 0 1 7 (-132702028681120) true = box27020_0_gram5_right := by decide +kernel

private def box27020_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram5_left.bind (run row27020Orientation.signs 10 0x319491a29352a28792a6a286a1752173a7818271))).map Grid.toRows)
private def box27020_0_gram6_run0 : Option (Grid 12) := box27020_0_gram6_run0Rows.map Grid.ofRows
private theorem box27020_0_gram6_run0_eq : (box27020_0_gram5_left.bind (run row27020Orientation.signs 10 0x319491a29352a28792a6a286a1752173a7818271)) = box27020_0_gram6_run0 := by decide +kernel

private theorem box27020_0_gram6_run : box27020_0_gram5_left.bind (run row27020Orientation.signs 10 0x319491a29352a28792a6a286a1752173a7818271) = box27020_0_gram6_run0 :=
  box27020_0_gram6_run0_eq

def box27020_0_gram6 : Tree 12 := .close 10 0x319491a29352a28792a6a286a1752173a7818271
private theorem box27020_0_gram6_checked : box27020_0_gram6.checkToFrom row27020Orientation.signs (fun _ => false) box27020_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box27020_0_gram6_run (by decide +kernel)

private def box27020_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram5_right.bind (run row27020Orientation.signs 32 0x5041502154b0b5402130321032b7b394b573b073b453b053b372b07293527032b05193415021213032b792b6b394b174b573b453b25391435491934196a7b597b394915497539352b47154715371974174317031))).map Grid.toRows)
private def box27020_0_gram7_run0 : Option (Grid 12) := box27020_0_gram7_run0Rows.map Grid.ofRows
private theorem box27020_0_gram7_run0_eq : (box27020_0_gram5_right.bind (run row27020Orientation.signs 32 0x5041502154b0b5402130321032b7b394b573b073b453b053b372b07293527032b05193415021213032b792b6b394b174b573b453b25391435491934196a7b597b394915497539352b47154715371974174317031)) = box27020_0_gram7_run0 := by decide +kernel

private def box27020_0_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram7_run0.bind (run row27020Orientation.signs 10 0x5041502154b0b5402130321032b7b394b573b073))).map Grid.toRows)
private def box27020_0_gram7_run32 : Option (Grid 12) := box27020_0_gram7_run32Rows.map Grid.ofRows
private theorem box27020_0_gram7_run32_eq : (box27020_0_gram7_run0.bind (run row27020Orientation.signs 10 0x5041502154b0b5402130321032b7b394b573b073)) = box27020_0_gram7_run32 := by decide +kernel

private theorem box27020_0_gram7_run : box27020_0_gram5_right.bind (run row27020Orientation.signs 42 0x5041502154b0b5402130321032b7b394b573b073b453b053b372b07293527032b05193415021213032b792b6b394b174b573b453b25391435491934196a7b597b394915497539352b47154715371974174317031) = box27020_0_gram7_run32 :=
  run_from_eq row27020Orientation.signs 32 10 0x5041502154b0b5402130321032b7b394b573b073b453b053b372b07293527032b05193415021213032b792b6b394b174b573b453b25391435491934196a7b597b394915497539352b47154715371974174317031 box27020_0_gram7_run0_eq (box27020_0_gram7_run32_eq)

def box27020_0_gram7 : Tree 12 := .close 42 0x5041502154b0b5402130321032b7b394b573b073b453b053b372b07293527032b05193415021213032b792b6b394b174b573b453b25391435491934196a7b597b394915497539352b47154715371974174317031
private theorem box27020_0_gram7_checked : box27020_0_gram7.checkToFrom row27020Orientation.signs (fun _ => false) box27020_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box27020_0_gram7_run (by decide +kernel)

def box27020_0_gram5 : Tree 12 := .split 1 0xb387 1 7 (-132702028681120) box27020_0_gram6 box27020_0_gram7
private theorem box27020_0_gram5_checked : box27020_0_gram5.checkToFrom row27020Orientation.signs (fun _ => false) box27020_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box27020_0_gram5_run box27020_0_gram5_left_eq box27020_0_gram5_right_eq box27020_0_gram6_checked box27020_0_gram7_checked

private def box27020_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram4_right.bind (run row27020Orientation.signs 32 0x321021a932b792b6b3949253914393529681a28193412130321061b892b6b495b195b573b173b2539143b35293529681934121305410321061b8b59792a6b394b573b17397539143b3529352b281a2819341502121303210b597b495b573827397539143b3529352b28121303210b597217397533271))).map Grid.toRows)
private def box27020_0_gram8_run0 : Option (Grid 12) := box27020_0_gram8_run0Rows.map Grid.ofRows
private theorem box27020_0_gram8_run0_eq : (box27020_0_gram4_right.bind (run row27020Orientation.signs 32 0x321021a932b792b6b3949253914393529681a28193412130321061b892b6b495b195b573b173b2539143b35293529681934121305410321061b8b59792a6b394b573b17397539143b3529352b281a2819341502121303210b597b495b573827397539143b3529352b28121303210b597217397533271)) = box27020_0_gram8_run0 := by decide +kernel

private def box27020_0_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram8_run0.bind (run row27020Orientation.signs 27 0x321021a932b792b6b3949253914393529681a28193412130321061b892b6b495b195b573b173b2539143b35293529681934121305410))).map Grid.toRows)
private def box27020_0_gram8_run32 : Option (Grid 12) := box27020_0_gram8_run32Rows.map Grid.ofRows
private theorem box27020_0_gram8_run32_eq : (box27020_0_gram8_run0.bind (run row27020Orientation.signs 27 0x321021a932b792b6b3949253914393529681a28193412130321061b892b6b495b195b573b173b2539143b35293529681934121305410)) = box27020_0_gram8_run32 := by decide +kernel

private theorem box27020_0_gram8_run : box27020_0_gram4_right.bind (run row27020Orientation.signs 59 0x321021a932b792b6b3949253914393529681a28193412130321061b892b6b495b195b573b173b2539143b35293529681934121305410321061b8b59792a6b394b573b17397539143b3529352b281a2819341502121303210b597b495b573827397539143b3529352b28121303210b597217397533271) = box27020_0_gram8_run32 :=
  run_from_eq row27020Orientation.signs 32 27 0x321021a932b792b6b3949253914393529681a28193412130321061b892b6b495b195b573b173b2539143b35293529681934121305410321061b8b59792a6b394b573b17397539143b3529352b281a2819341502121303210b597b495b573827397539143b3529352b28121303210b597217397533271 box27020_0_gram8_run0_eq (box27020_0_gram8_run32_eq)

def box27020_0_gram8 : Tree 12 := .close 59 0x321021a932b792b6b3949253914393529681a28193412130321061b892b6b495b195b573b173b2539143b35293529681934121305410321061b8b59792a6b394b573b17397539143b3529352b281a2819341502121303210b597b495b573827397539143b3529352b28121303210b597217397533271
private theorem box27020_0_gram8_checked : box27020_0_gram8.checkToFrom row27020Orientation.signs (fun _ => false) box27020_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box27020_0_gram8_run (by decide +kernel)

def box27020_0_gram4 : Tree 12 := .split 2 0xa1757451 3 7 (44392765704685) box27020_0_gram5 box27020_0_gram8
private theorem box27020_0_gram4_checked : box27020_0_gram4.checkToFrom row27020Orientation.signs (fun _ => false) box27020_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box27020_0_gram4_run box27020_0_gram4_left_eq box27020_0_gram4_right_eq box27020_0_gram5_checked box27020_0_gram8_checked

def box27020_0_gram2 : Tree 12 := .split 1 0xb387 1 7 (-156520458802562) box27020_0_gram3 box27020_0_gram4
private theorem box27020_0_gram2_checked : box27020_0_gram2.checkToFrom row27020Orientation.signs (fun _ => false) box27020_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box27020_0_gram2_run box27020_0_gram2_left_eq box27020_0_gram2_right_eq box27020_0_gram3_checked box27020_0_gram4_checked

private def box27020_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram1_right.bind (run row27020Orientation.signs 7 0x3194935291522130321021733271))).map Grid.toRows)
private def box27020_0_gram9_run0 : Option (Grid 12) := box27020_0_gram9_run0Rows.map Grid.ofRows
private theorem box27020_0_gram9_run0_eq : (box27020_0_gram1_right.bind (run row27020Orientation.signs 7 0x3194935291522130321021733271)) = box27020_0_gram9_run0 := by decide +kernel

private theorem box27020_0_gram9_run : box27020_0_gram1_right.bind (run row27020Orientation.signs 7 0x3194935291522130321021733271) = box27020_0_gram9_run0 :=
  box27020_0_gram9_run0_eq

def box27020_0_gram9 : Tree 12 := .close 7 0x3194935291522130321021733271
private theorem box27020_0_gram9_checked : box27020_0_gram9.checkToFrom row27020Orientation.signs (fun _ => false) box27020_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box27020_0_gram9_run (by decide +kernel)

def box27020_0_gram1 : Tree 12 := .split 8 0x92a696a7b187a2869253a78182713210 3 7 (75175653335461) box27020_0_gram2 box27020_0_gram9
private theorem box27020_0_gram1_checked : box27020_0_gram1.checkToFrom row27020Orientation.signs (fun _ => false) box27020_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27020_0_gram1_run box27020_0_gram1_left_eq box27020_0_gram1_right_eq box27020_0_gram2_checked box27020_0_gram9_checked

private def box27020_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram0_right.bind (run row27020Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27020_0_gram10_run0 : Option (Grid 12) := box27020_0_gram10_run0Rows.map Grid.ofRows
private theorem box27020_0_gram10_run0_eq : (box27020_0_gram0_right.bind (run row27020Orientation.signs 1 0x3210)) = box27020_0_gram10_run0 := by decide +kernel

private theorem box27020_0_gram10_run : box27020_0_gram0_right.bind (run row27020Orientation.signs 1 0x3210) = box27020_0_gram10_run0 :=
  box27020_0_gram10_run0_eq

private def box27020_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_0_gram10_run0 0 0 3 7 (102021719629092) false).map Grid.toRows)
private def box27020_0_gram10_left : Option (Grid 12) := box27020_0_gram10_leftRows.map Grid.ofRows
private theorem box27020_0_gram10_left_eq : splitChild? row27020Orientation.signs box27020_0_gram10_run0 0 0 3 7 (102021719629092) false = box27020_0_gram10_left := by decide +kernel

private def box27020_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_0_gram10_run0 0 0 3 7 (102021719629092) true).map Grid.toRows)
private def box27020_0_gram10_right : Option (Grid 12) := box27020_0_gram10_rightRows.map Grid.ofRows
private theorem box27020_0_gram10_right_eq : splitChild? row27020Orientation.signs box27020_0_gram10_run0 0 0 3 7 (102021719629092) true = box27020_0_gram10_right := by decide +kernel

private def box27020_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram10_left.bind (run row27020Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27020_0_gram11_run0 : Option (Grid 12) := box27020_0_gram11_run0Rows.map Grid.ofRows
private theorem box27020_0_gram11_run0_eq : (box27020_0_gram10_left.bind (run row27020Orientation.signs 1 0xb387)) = box27020_0_gram11_run0 := by decide +kernel

private theorem box27020_0_gram11_run : box27020_0_gram10_left.bind (run row27020Orientation.signs 1 0xb387) = box27020_0_gram11_run0 :=
  box27020_0_gram11_run0_eq

private def box27020_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_0_gram11_run0 0 0 1 7 (-61246738316794) false).map Grid.toRows)
private def box27020_0_gram11_left : Option (Grid 12) := box27020_0_gram11_leftRows.map Grid.ofRows
private theorem box27020_0_gram11_left_eq : splitChild? row27020Orientation.signs box27020_0_gram11_run0 0 0 1 7 (-61246738316794) false = box27020_0_gram11_left := by decide +kernel

private def box27020_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_0_gram11_run0 0 0 1 7 (-61246738316794) true).map Grid.toRows)
private def box27020_0_gram11_right : Option (Grid 12) := box27020_0_gram11_rightRows.map Grid.ofRows
private theorem box27020_0_gram11_right_eq : splitChild? row27020Orientation.signs box27020_0_gram11_run0 0 0 1 7 (-61246738316794) true = box27020_0_gram11_right := by decide +kernel

private def box27020_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram11_left.bind (run row27020Orientation.signs 3 0xb18782717451))).map Grid.toRows)
private def box27020_0_gram12_run0 : Option (Grid 12) := box27020_0_gram12_run0Rows.map Grid.ofRows
private theorem box27020_0_gram12_run0_eq : (box27020_0_gram11_left.bind (run row27020Orientation.signs 3 0xb18782717451)) = box27020_0_gram12_run0 := by decide +kernel

private theorem box27020_0_gram12_run : box27020_0_gram11_left.bind (run row27020Orientation.signs 3 0xb18782717451) = box27020_0_gram12_run0 :=
  box27020_0_gram12_run0_eq

private def box27020_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_0_gram12_run0 0 0 3 7 (57815798851501) false).map Grid.toRows)
private def box27020_0_gram12_left : Option (Grid 12) := box27020_0_gram12_leftRows.map Grid.ofRows
private theorem box27020_0_gram12_left_eq : splitChild? row27020Orientation.signs box27020_0_gram12_run0 0 0 3 7 (57815798851501) false = box27020_0_gram12_left := by decide +kernel

private def box27020_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_0_gram12_run0 0 0 3 7 (57815798851501) true).map Grid.toRows)
private def box27020_0_gram12_right : Option (Grid 12) := box27020_0_gram12_rightRows.map Grid.ofRows
private theorem box27020_0_gram12_right_eq : splitChild? row27020Orientation.signs box27020_0_gram12_run0 0 0 3 7 (57815798851501) true = box27020_0_gram12_right := by decide +kernel

private def box27020_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram12_left.bind (run row27020Orientation.signs 1 0xb495))).map Grid.toRows)
private def box27020_0_gram13_run0 : Option (Grid 12) := box27020_0_gram13_run0Rows.map Grid.ofRows
private theorem box27020_0_gram13_run0_eq : (box27020_0_gram12_left.bind (run row27020Orientation.signs 1 0xb495)) = box27020_0_gram13_run0 := by decide +kernel

private theorem box27020_0_gram13_run : box27020_0_gram12_left.bind (run row27020Orientation.signs 1 0xb495) = box27020_0_gram13_run0 :=
  box27020_0_gram13_run0_eq

private def box27020_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_0_gram13_run0 0 0 1 7 (-85065168438236) false).map Grid.toRows)
private def box27020_0_gram13_left : Option (Grid 12) := box27020_0_gram13_leftRows.map Grid.ofRows
private theorem box27020_0_gram13_left_eq : splitChild? row27020Orientation.signs box27020_0_gram13_run0 0 0 1 7 (-85065168438236) false = box27020_0_gram13_left := by decide +kernel

private def box27020_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_0_gram13_run0 0 0 1 7 (-85065168438236) true).map Grid.toRows)
private def box27020_0_gram13_right : Option (Grid 12) := box27020_0_gram13_rightRows.map Grid.ofRows
private theorem box27020_0_gram13_right_eq : splitChild? row27020Orientation.signs box27020_0_gram13_run0 0 0 1 7 (-85065168438236) true = box27020_0_gram13_right := by decide +kernel

private def box27020_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram13_left.bind (run row27020Orientation.signs 32 0x312032b721b7b394b174b253935274519341b450321092b7b597b39491549753b07293525491b281b450215092b79753b072b281b0519741934153415041b597b187b17491545471827174317031))).map Grid.toRows)
private def box27020_0_gram14_run0 : Option (Grid 12) := box27020_0_gram14_run0Rows.map Grid.ofRows
private theorem box27020_0_gram14_run0_eq : (box27020_0_gram13_left.bind (run row27020Orientation.signs 32 0x312032b721b7b394b174b253935274519341b450321092b7b597b39491549753b07293525491b281b450215092b79753b072b281b0519741934153415041b597b187b17491545471827174317031)) = box27020_0_gram14_run0 := by decide +kernel

private def box27020_0_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram14_run0.bind (run row27020Orientation.signs 7 0x312032b721b7b394b174b2539352))).map Grid.toRows)
private def box27020_0_gram14_run32 : Option (Grid 12) := box27020_0_gram14_run32Rows.map Grid.ofRows
private theorem box27020_0_gram14_run32_eq : (box27020_0_gram14_run0.bind (run row27020Orientation.signs 7 0x312032b721b7b394b174b2539352)) = box27020_0_gram14_run32 := by decide +kernel

private theorem box27020_0_gram14_run : box27020_0_gram13_left.bind (run row27020Orientation.signs 39 0x312032b721b7b394b174b253935274519341b450321092b7b597b39491549753b07293525491b281b450215092b79753b072b281b0519741934153415041b597b187b17491545471827174317031) = box27020_0_gram14_run32 :=
  run_from_eq row27020Orientation.signs 32 7 0x312032b721b7b394b174b253935274519341b450321092b7b597b39491549753b07293525491b281b450215092b79753b072b281b0519741934153415041b597b187b17491545471827174317031 box27020_0_gram14_run0_eq (box27020_0_gram14_run32_eq)

def box27020_0_gram14 : Tree 12 := .close 39 0x312032b721b7b394b174b253935274519341b450321092b7b597b39491549753b07293525491b281b450215092b79753b072b281b0519741934153415041b597b187b17491545471827174317031
private theorem box27020_0_gram14_checked : box27020_0_gram14.checkToFrom row27020Orientation.signs (fun _ => false) box27020_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box27020_0_gram14_run (by decide +kernel)

private def box27020_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram13_right.bind (run row27020Orientation.signs 16 0x92b7925397b1b2819741934153413270b1749174547197517451974174317031))).map Grid.toRows)
private def box27020_0_gram15_run0 : Option (Grid 12) := box27020_0_gram15_run0Rows.map Grid.ofRows
private theorem box27020_0_gram15_run0_eq : (box27020_0_gram13_right.bind (run row27020Orientation.signs 16 0x92b7925397b1b2819741934153413270b1749174547197517451974174317031)) = box27020_0_gram15_run0 := by decide +kernel

private theorem box27020_0_gram15_run : box27020_0_gram13_right.bind (run row27020Orientation.signs 16 0x92b7925397b1b2819741934153413270b1749174547197517451974174317031) = box27020_0_gram15_run0 :=
  box27020_0_gram15_run0_eq

def box27020_0_gram15 : Tree 12 := .close 16 0x92b7925397b1b2819741934153413270b1749174547197517451974174317031
private theorem box27020_0_gram15_checked : box27020_0_gram15.checkToFrom row27020Orientation.signs (fun _ => false) box27020_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box27020_0_gram15_run (by decide +kernel)

def box27020_0_gram13 : Tree 12 := .split 1 0xb495 1 7 (-85065168438236) box27020_0_gram14 box27020_0_gram15
private theorem box27020_0_gram13_checked : box27020_0_gram13.checkToFrom row27020Orientation.signs (fun _ => false) box27020_0_gram12_left = true :=
  Tree.checkToFrom_split_eq box27020_0_gram13_run box27020_0_gram13_left_eq box27020_0_gram13_right_eq box27020_0_gram14_checked box27020_0_gram15_checked

private def box27020_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram12_right.bind (run row27020Orientation.signs 3 0xb375b5979753))).map Grid.toRows)
private def box27020_0_gram16_run0 : Option (Grid 12) := box27020_0_gram16_run0Rows.map Grid.ofRows
private theorem box27020_0_gram16_run0_eq : (box27020_0_gram12_right.bind (run row27020Orientation.signs 3 0xb375b5979753)) = box27020_0_gram16_run0 := by decide +kernel

private theorem box27020_0_gram16_run : box27020_0_gram12_right.bind (run row27020Orientation.signs 3 0xb375b5979753) = box27020_0_gram16_run0 :=
  box27020_0_gram16_run0_eq

private def box27020_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_0_gram16_run0 0 0 1 7 (-85065168438236) false).map Grid.toRows)
private def box27020_0_gram16_left : Option (Grid 12) := box27020_0_gram16_leftRows.map Grid.ofRows
private theorem box27020_0_gram16_left_eq : splitChild? row27020Orientation.signs box27020_0_gram16_run0 0 0 1 7 (-85065168438236) false = box27020_0_gram16_left := by decide +kernel

private def box27020_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_0_gram16_run0 0 0 1 7 (-85065168438236) true).map Grid.toRows)
private def box27020_0_gram16_right : Option (Grid 12) := box27020_0_gram16_rightRows.map Grid.ofRows
private theorem box27020_0_gram16_right_eq : splitChild? row27020Orientation.signs box27020_0_gram16_run0 0 0 1 7 (-85065168438236) true = box27020_0_gram16_right := by decide +kernel

private def box27020_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram16_left.bind (run row27020Orientation.signs 10 0x32102150504196a7b187a7815471827174517431))).map Grid.toRows)
private def box27020_0_gram17_run0 : Option (Grid 12) := box27020_0_gram17_run0Rows.map Grid.ofRows
private theorem box27020_0_gram17_run0_eq : (box27020_0_gram16_left.bind (run row27020Orientation.signs 10 0x32102150504196a7b187a7815471827174517431)) = box27020_0_gram17_run0 := by decide +kernel

private theorem box27020_0_gram17_run : box27020_0_gram16_left.bind (run row27020Orientation.signs 10 0x32102150504196a7b187a7815471827174517431) = box27020_0_gram17_run0 :=
  box27020_0_gram17_run0_eq

private def box27020_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_0_gram17_run0 0 0 3 7 (79918759240296) false).map Grid.toRows)
private def box27020_0_gram17_left : Option (Grid 12) := box27020_0_gram17_leftRows.map Grid.ofRows
private theorem box27020_0_gram17_left_eq : splitChild? row27020Orientation.signs box27020_0_gram17_run0 0 0 3 7 (79918759240296) false = box27020_0_gram17_left := by decide +kernel

private def box27020_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_0_gram17_run0 0 0 3 7 (79918759240296) true).map Grid.toRows)
private def box27020_0_gram17_right : Option (Grid 12) := box27020_0_gram17_rightRows.map Grid.ofRows
private theorem box27020_0_gram17_right_eq : splitChild? row27020Orientation.signs box27020_0_gram17_run0 0 0 3 7 (79918759240296) true = box27020_0_gram17_right := by decide +kernel

private def box27020_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram17_left.bind (run row27020Orientation.signs 32 0x30b770b4b3949354b054b453b372b072935270425042b2818271324142315421502121304210321042b732b7b597b394b1749753b453b253b35293525491934121303210b59792b632b5b39491749753b453b253b3529352934121803210b59792b6b3949174b57382739753b253b35293525491b4712180321092b6b394b1749174b5738273b1739753b253b3529352b471934121803210b597b38792b6b375b174917482738173217380739753b2535471537174317031))).map Grid.toRows)
private def box27020_0_gram18_run0 : Option (Grid 12) := box27020_0_gram18_run0Rows.map Grid.ofRows
private theorem box27020_0_gram18_run0_eq : (box27020_0_gram17_left.bind (run row27020Orientation.signs 32 0x30b770b4b3949354b054b453b372b072935270425042b2818271324142315421502121304210321042b732b7b597b394b1749753b453b253b35293525491934121303210b59792b632b5b39491749753b453b253b3529352934121803210b59792b6b3949174b57382739753b253b35293525491b4712180321092b6b394b1749174b5738273b1739753b253b3529352b471934121803210b597b38792b6b375b174917482738173217380739753b2535471537174317031)) = box27020_0_gram18_run0 := by decide +kernel

private def box27020_0_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram18_run0.bind (run row27020Orientation.signs 32 0x30b770b4b3949354b054b453b372b072935270425042b2818271324142315421502121304210321042b732b7b597b394b1749753b453b253b35293525491934121303210b59792b632b5b39491749753b453b253b3529352934121803210b59792b6b3949174b57382739753b253b35293525491b4712180))).map Grid.toRows)
private def box27020_0_gram18_run32 : Option (Grid 12) := box27020_0_gram18_run32Rows.map Grid.ofRows
private theorem box27020_0_gram18_run32_eq : (box27020_0_gram18_run0.bind (run row27020Orientation.signs 32 0x30b770b4b3949354b054b453b372b072935270425042b2818271324142315421502121304210321042b732b7b597b394b1749753b453b253b35293525491934121303210b59792b632b5b39491749753b453b253b3529352934121803210b59792b6b3949174b57382739753b253b35293525491b4712180)) = box27020_0_gram18_run32 := by decide +kernel

private def box27020_0_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram18_run32.bind (run row27020Orientation.signs 28 0x30b770b4b3949354b054b453b372b072935270425042b2818271324142315421502121304210321042b732b7b597b394b1749753b453b253))).map Grid.toRows)
private def box27020_0_gram18_run64 : Option (Grid 12) := box27020_0_gram18_run64Rows.map Grid.ofRows
private theorem box27020_0_gram18_run64_eq : (box27020_0_gram18_run32.bind (run row27020Orientation.signs 28 0x30b770b4b3949354b054b453b372b072935270425042b2818271324142315421502121304210321042b732b7b597b394b1749753b453b253)) = box27020_0_gram18_run64 := by decide +kernel

private theorem box27020_0_gram18_run : box27020_0_gram17_left.bind (run row27020Orientation.signs 92 0x30b770b4b3949354b054b453b372b072935270425042b2818271324142315421502121304210321042b732b7b597b394b1749753b453b253b35293525491934121303210b59792b632b5b39491749753b453b253b3529352934121803210b59792b6b3949174b57382739753b253b35293525491b4712180321092b6b394b1749174b5738273b1739753b253b3529352b471934121803210b597b38792b6b375b174917482738173217380739753b2535471537174317031) = box27020_0_gram18_run64 :=
  run_from_eq row27020Orientation.signs 32 60 0x30b770b4b3949354b054b453b372b072935270425042b2818271324142315421502121304210321042b732b7b597b394b1749753b453b253b35293525491934121303210b59792b632b5b39491749753b453b253b3529352934121803210b59792b6b3949174b57382739753b253b35293525491b4712180321092b6b394b1749174b5738273b1739753b253b3529352b471934121803210b597b38792b6b375b174917482738173217380739753b2535471537174317031 box27020_0_gram18_run0_eq (run_from_eq row27020Orientation.signs 32 28 0x30b770b4b3949354b054b453b372b072935270425042b2818271324142315421502121304210321042b732b7b597b394b1749753b453b253b35293525491934121303210b59792b632b5b39491749753b453b253b3529352934121803210b59792b6b3949174b57382739753b253b35293525491b4712180 box27020_0_gram18_run32_eq (box27020_0_gram18_run64_eq))

def box27020_0_gram18 : Tree 12 := .close 92 0x30b770b4b3949354b054b453b372b072935270425042b2818271324142315421502121304210321042b732b7b597b394b1749753b453b253b35293525491934121303210b59792b632b5b39491749753b453b253b3529352934121803210b59792b6b3949174b57382739753b253b35293525491b4712180321092b6b394b1749174b5738273b1739753b253b3529352b471934121803210b597b38792b6b375b174917482738173217380739753b2535471537174317031
private theorem box27020_0_gram18_checked : box27020_0_gram18.checkToFrom row27020Orientation.signs (fun _ => false) box27020_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box27020_0_gram18_run (by decide +kernel)

private def box27020_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram17_right.bind (run row27020Orientation.signs 22 0x32b7b3949354b453b3529352b47153212130321092b6b182b372b28121303210b37582732173547132717431))).map Grid.toRows)
private def box27020_0_gram19_run0 : Option (Grid 12) := box27020_0_gram19_run0Rows.map Grid.ofRows
private theorem box27020_0_gram19_run0_eq : (box27020_0_gram17_right.bind (run row27020Orientation.signs 22 0x32b7b3949354b453b3529352b47153212130321092b6b182b372b28121303210b37582732173547132717431)) = box27020_0_gram19_run0 := by decide +kernel

private theorem box27020_0_gram19_run : box27020_0_gram17_right.bind (run row27020Orientation.signs 22 0x32b7b3949354b453b3529352b47153212130321092b6b182b372b28121303210b37582732173547132717431) = box27020_0_gram19_run0 :=
  box27020_0_gram19_run0_eq

def box27020_0_gram19 : Tree 12 := .close 22 0x32b7b3949354b453b3529352b47153212130321092b6b182b372b28121303210b37582732173547132717431
private theorem box27020_0_gram19_checked : box27020_0_gram19.checkToFrom row27020Orientation.signs (fun _ => false) box27020_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box27020_0_gram19_run (by decide +kernel)

def box27020_0_gram17 : Tree 12 := .split 10 0x32102150504196a7b187a7815471827174517431 3 7 (79918759240296) box27020_0_gram18 box27020_0_gram19
private theorem box27020_0_gram17_checked : box27020_0_gram17.checkToFrom row27020Orientation.signs (fun _ => false) box27020_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box27020_0_gram17_run box27020_0_gram17_left_eq box27020_0_gram17_right_eq box27020_0_gram18_checked box27020_0_gram19_checked

private def box27020_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram16_right.bind (run row27020Orientation.signs 1 0xb253))).map Grid.toRows)
private def box27020_0_gram20_run0 : Option (Grid 12) := box27020_0_gram20_run0Rows.map Grid.ofRows
private theorem box27020_0_gram20_run0_eq : (box27020_0_gram16_right.bind (run row27020Orientation.signs 1 0xb253)) = box27020_0_gram20_run0 := by decide +kernel

private theorem box27020_0_gram20_run : box27020_0_gram16_right.bind (run row27020Orientation.signs 1 0xb253) = box27020_0_gram20_run0 :=
  box27020_0_gram20_run0_eq

private def box27020_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_0_gram20_run0 0 0 3 7 (79918759240296) false).map Grid.toRows)
private def box27020_0_gram20_left : Option (Grid 12) := box27020_0_gram20_leftRows.map Grid.ofRows
private theorem box27020_0_gram20_left_eq : splitChild? row27020Orientation.signs box27020_0_gram20_run0 0 0 3 7 (79918759240296) false = box27020_0_gram20_left := by decide +kernel

private def box27020_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_0_gram20_run0 0 0 3 7 (79918759240296) true).map Grid.toRows)
private def box27020_0_gram20_right : Option (Grid 12) := box27020_0_gram20_rightRows.map Grid.ofRows
private theorem box27020_0_gram20_right_eq : splitChild? row27020Orientation.signs box27020_0_gram20_run0 0 0 3 7 (79918759240296) true = box27020_0_gram20_right := by decide +kernel

private def box27020_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram20_left.bind (run row27020Orientation.signs 20 0x32b7b394b453b253b35293525491b37193413270b45092b7b387b075b1749174b072974174317031))).map Grid.toRows)
private def box27020_0_gram21_run0 : Option (Grid 12) := box27020_0_gram21_run0Rows.map Grid.ofRows
private theorem box27020_0_gram21_run0_eq : (box27020_0_gram20_left.bind (run row27020Orientation.signs 20 0x32b7b394b453b253b35293525491b37193413270b45092b7b387b075b1749174b072974174317031)) = box27020_0_gram21_run0 := by decide +kernel

private theorem box27020_0_gram21_run : box27020_0_gram20_left.bind (run row27020Orientation.signs 20 0x32b7b394b453b253b35293525491b37193413270b45092b7b387b075b1749174b072974174317031) = box27020_0_gram21_run0 :=
  box27020_0_gram21_run0_eq

def box27020_0_gram21 : Tree 12 := .close 20 0x32b7b394b453b253b35293525491b37193413270b45092b7b387b075b1749174b072974174317031
private theorem box27020_0_gram21_checked : box27020_0_gram21.checkToFrom row27020Orientation.signs (fun _ => false) box27020_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box27020_0_gram21_run (by decide +kernel)

private def box27020_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram20_right.bind (run row27020Orientation.signs 22 0x74207042423121304210321042b7328782b6b2532180b450b597b375b075827380739753b072537174317031))).map Grid.toRows)
private def box27020_0_gram22_run0 : Option (Grid 12) := box27020_0_gram22_run0Rows.map Grid.ofRows
private theorem box27020_0_gram22_run0_eq : (box27020_0_gram20_right.bind (run row27020Orientation.signs 22 0x74207042423121304210321042b7328782b6b2532180b450b597b375b075827380739753b072537174317031)) = box27020_0_gram22_run0 := by decide +kernel

private theorem box27020_0_gram22_run : box27020_0_gram20_right.bind (run row27020Orientation.signs 22 0x74207042423121304210321042b7328782b6b2532180b450b597b375b075827380739753b072537174317031) = box27020_0_gram22_run0 :=
  box27020_0_gram22_run0_eq

def box27020_0_gram22 : Tree 12 := .close 22 0x74207042423121304210321042b7328782b6b2532180b450b597b375b075827380739753b072537174317031
private theorem box27020_0_gram22_checked : box27020_0_gram22.checkToFrom row27020Orientation.signs (fun _ => false) box27020_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box27020_0_gram22_run (by decide +kernel)

def box27020_0_gram20 : Tree 12 := .split 1 0xb253 3 7 (79918759240296) box27020_0_gram21 box27020_0_gram22
private theorem box27020_0_gram20_checked : box27020_0_gram20.checkToFrom row27020Orientation.signs (fun _ => false) box27020_0_gram16_right = true :=
  Tree.checkToFrom_split_eq box27020_0_gram20_run box27020_0_gram20_left_eq box27020_0_gram20_right_eq box27020_0_gram21_checked box27020_0_gram22_checked

def box27020_0_gram16 : Tree 12 := .split 3 0xb375b5979753 1 7 (-85065168438236) box27020_0_gram17 box27020_0_gram20
private theorem box27020_0_gram16_checked : box27020_0_gram16.checkToFrom row27020Orientation.signs (fun _ => false) box27020_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box27020_0_gram16_run box27020_0_gram16_left_eq box27020_0_gram16_right_eq box27020_0_gram17_checked box27020_0_gram20_checked

def box27020_0_gram12 : Tree 12 := .split 3 0xb18782717451 3 7 (57815798851501) box27020_0_gram13 box27020_0_gram16
private theorem box27020_0_gram12_checked : box27020_0_gram12.checkToFrom row27020Orientation.signs (fun _ => false) box27020_0_gram11_left = true :=
  Tree.checkToFrom_split_eq box27020_0_gram12_run box27020_0_gram12_left_eq box27020_0_gram12_right_eq box27020_0_gram13_checked box27020_0_gram16_checked

private def box27020_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram11_right.bind (run row27020Orientation.signs 11 0x21507410b1757052745150417031b597549197519175))).map Grid.toRows)
private def box27020_0_gram23_run0 : Option (Grid 12) := box27020_0_gram23_run0Rows.map Grid.ofRows
private theorem box27020_0_gram23_run0_eq : (box27020_0_gram11_right.bind (run row27020Orientation.signs 11 0x21507410b1757052745150417031b597549197519175)) = box27020_0_gram23_run0 := by decide +kernel

private theorem box27020_0_gram23_run : box27020_0_gram11_right.bind (run row27020Orientation.signs 11 0x21507410b1757052745150417031b597549197519175) = box27020_0_gram23_run0 :=
  box27020_0_gram23_run0_eq

private def box27020_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_0_gram23_run0 0 0 3 7 (59401792283900) false).map Grid.toRows)
private def box27020_0_gram23_left : Option (Grid 12) := box27020_0_gram23_leftRows.map Grid.ofRows
private theorem box27020_0_gram23_left_eq : splitChild? row27020Orientation.signs box27020_0_gram23_run0 0 0 3 7 (59401792283900) false = box27020_0_gram23_left := by decide +kernel

private def box27020_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_0_gram23_run0 0 0 3 7 (59401792283900) true).map Grid.toRows)
private def box27020_0_gram23_right : Option (Grid 12) := box27020_0_gram23_rightRows.map Grid.ofRows
private theorem box27020_0_gram23_right_eq : splitChild? row27020Orientation.signs box27020_0_gram23_run0 0 0 3 7 (59401792283900) true = box27020_0_gram23_right := by decide +kernel

private def box27020_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram23_left.bind (run row27020Orientation.signs 3 0x714373417431))).map Grid.toRows)
private def box27020_0_gram24_run0 : Option (Grid 12) := box27020_0_gram24_run0Rows.map Grid.ofRows
private theorem box27020_0_gram24_run0_eq : (box27020_0_gram23_left.bind (run row27020Orientation.signs 3 0x714373417431)) = box27020_0_gram24_run0 := by decide +kernel

private theorem box27020_0_gram24_run : box27020_0_gram23_left.bind (run row27020Orientation.signs 3 0x714373417431) = box27020_0_gram24_run0 :=
  box27020_0_gram24_run0_eq

def box27020_0_gram24 : Tree 12 := .close 3 0x714373417431
private theorem box27020_0_gram24_checked : box27020_0_gram24.checkToFrom row27020Orientation.signs (fun _ => false) box27020_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box27020_0_gram24_run (by decide +kernel)

private def box27020_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram23_right.bind (run row27020Orientation.signs 27 0x4072705270425042549142313250215042b791743254b28142515041b45042b782b6b495b072b2815471827174317410b07582737031))).map Grid.toRows)
private def box27020_0_gram25_run0 : Option (Grid 12) := box27020_0_gram25_run0Rows.map Grid.ofRows
private theorem box27020_0_gram25_run0_eq : (box27020_0_gram23_right.bind (run row27020Orientation.signs 27 0x4072705270425042549142313250215042b791743254b28142515041b45042b782b6b495b072b2815471827174317410b07582737031)) = box27020_0_gram25_run0 := by decide +kernel

private theorem box27020_0_gram25_run : box27020_0_gram23_right.bind (run row27020Orientation.signs 27 0x4072705270425042549142313250215042b791743254b28142515041b45042b782b6b495b072b2815471827174317410b07582737031) = box27020_0_gram25_run0 :=
  box27020_0_gram25_run0_eq

def box27020_0_gram25 : Tree 12 := .close 27 0x4072705270425042549142313250215042b791743254b28142515041b45042b782b6b495b072b2815471827174317410b07582737031
private theorem box27020_0_gram25_checked : box27020_0_gram25.checkToFrom row27020Orientation.signs (fun _ => false) box27020_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box27020_0_gram25_run (by decide +kernel)

def box27020_0_gram23 : Tree 12 := .split 11 0x21507410b1757052745150417031b597549197519175 3 7 (59401792283900) box27020_0_gram24 box27020_0_gram25
private theorem box27020_0_gram23_checked : box27020_0_gram23.checkToFrom row27020Orientation.signs (fun _ => false) box27020_0_gram11_right = true :=
  Tree.checkToFrom_split_eq box27020_0_gram23_run box27020_0_gram23_left_eq box27020_0_gram23_right_eq box27020_0_gram24_checked box27020_0_gram25_checked

def box27020_0_gram11 : Tree 12 := .split 1 0xb387 1 7 (-61246738316794) box27020_0_gram12 box27020_0_gram23
private theorem box27020_0_gram11_checked : box27020_0_gram11.checkToFrom row27020Orientation.signs (fun _ => false) box27020_0_gram10_left = true :=
  Tree.checkToFrom_split_eq box27020_0_gram11_run box27020_0_gram11_left_eq box27020_0_gram11_right_eq box27020_0_gram12_checked box27020_0_gram23_checked

private def box27020_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram10_right.bind (run row27020Orientation.signs 4 0xb37596a7b597a753))).map Grid.toRows)
private def box27020_0_gram26_run0 : Option (Grid 12) := box27020_0_gram26_run0Rows.map Grid.ofRows
private theorem box27020_0_gram26_run0_eq : (box27020_0_gram10_right.bind (run row27020Orientation.signs 4 0xb37596a7b597a753)) = box27020_0_gram26_run0 := by decide +kernel

private theorem box27020_0_gram26_run : box27020_0_gram10_right.bind (run row27020Orientation.signs 4 0xb37596a7b597a753) = box27020_0_gram26_run0 :=
  box27020_0_gram26_run0_eq

private def box27020_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_0_gram26_run0 0 0 1 7 (-61246738316794) false).map Grid.toRows)
private def box27020_0_gram26_left : Option (Grid 12) := box27020_0_gram26_leftRows.map Grid.ofRows
private theorem box27020_0_gram26_left_eq : splitChild? row27020Orientation.signs box27020_0_gram26_run0 0 0 1 7 (-61246738316794) false = box27020_0_gram26_left := by decide +kernel

private def box27020_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_0_gram26_run0 0 0 1 7 (-61246738316794) true).map Grid.toRows)
private def box27020_0_gram26_right : Option (Grid 12) := box27020_0_gram26_rightRows.map Grid.ofRows
private theorem box27020_0_gram26_right_eq : splitChild? row27020Orientation.signs box27020_0_gram26_run0 0 0 1 7 (-61246738316794) true = box27020_0_gram26_right := by decide +kernel

private def box27020_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram26_left.bind (run row27020Orientation.signs 25 0x31949352915253212130328792b682b6b253b3727321532121303210b253b372b28182717321213032102130b187b1753271))).map Grid.toRows)
private def box27020_0_gram27_run0 : Option (Grid 12) := box27020_0_gram27_run0Rows.map Grid.ofRows
private theorem box27020_0_gram27_run0_eq : (box27020_0_gram26_left.bind (run row27020Orientation.signs 25 0x31949352915253212130328792b682b6b253b3727321532121303210b253b372b28182717321213032102130b187b1753271)) = box27020_0_gram27_run0 := by decide +kernel

private theorem box27020_0_gram27_run : box27020_0_gram26_left.bind (run row27020Orientation.signs 25 0x31949352915253212130328792b682b6b253b3727321532121303210b253b372b28182717321213032102130b187b1753271) = box27020_0_gram27_run0 :=
  box27020_0_gram27_run0_eq

def box27020_0_gram27 : Tree 12 := .close 25 0x31949352915253212130328792b682b6b253b3727321532121303210b253b372b28182717321213032102130b187b1753271
private theorem box27020_0_gram27_checked : box27020_0_gram27.checkToFrom row27020Orientation.signs (fun _ => false) box27020_0_gram26_left = true :=
  Tree.checkToFrom_close_eq box27020_0_gram27_run (by decide +kernel)

private def box27020_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram26_right.bind (run row27020Orientation.signs 8 0x2150b375b1755041b597549191759751))).map Grid.toRows)
private def box27020_0_gram28_run0 : Option (Grid 12) := box27020_0_gram28_run0Rows.map Grid.ofRows
private theorem box27020_0_gram28_run0_eq : (box27020_0_gram26_right.bind (run row27020Orientation.signs 8 0x2150b375b1755041b597549191759751)) = box27020_0_gram28_run0 := by decide +kernel

private theorem box27020_0_gram28_run : box27020_0_gram26_right.bind (run row27020Orientation.signs 8 0x2150b375b1755041b597549191759751) = box27020_0_gram28_run0 :=
  box27020_0_gram28_run0_eq

private def box27020_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_0_gram28_run0 0 0 3 7 (146227640406683) false).map Grid.toRows)
private def box27020_0_gram28_left : Option (Grid 12) := box27020_0_gram28_leftRows.map Grid.ofRows
private theorem box27020_0_gram28_left_eq : splitChild? row27020Orientation.signs box27020_0_gram28_run0 0 0 3 7 (146227640406683) false = box27020_0_gram28_left := by decide +kernel

private def box27020_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_0_gram28_run0 0 0 3 7 (146227640406683) true).map Grid.toRows)
private def box27020_0_gram28_right : Option (Grid 12) := box27020_0_gram28_rightRows.map Grid.ofRows
private theorem box27020_0_gram28_right_eq : splitChild? row27020Orientation.signs box27020_0_gram28_run0 0 0 3 7 (146227640406683) true = box27020_0_gram28_right := by decide +kernel

private def box27020_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram28_left.bind (run row27020Orientation.signs 10 0xb286b28182712130328782b6b253b372b2818273))).map Grid.toRows)
private def box27020_0_gram29_run0 : Option (Grid 12) := box27020_0_gram29_run0Rows.map Grid.ofRows
private theorem box27020_0_gram29_run0_eq : (box27020_0_gram28_left.bind (run row27020Orientation.signs 10 0xb286b28182712130328782b6b253b372b2818273)) = box27020_0_gram29_run0 := by decide +kernel

private theorem box27020_0_gram29_run : box27020_0_gram28_left.bind (run row27020Orientation.signs 10 0xb286b28182712130328782b6b253b372b2818273) = box27020_0_gram29_run0 :=
  box27020_0_gram29_run0_eq

def box27020_0_gram29 : Tree 12 := .close 10 0xb286b28182712130328782b6b253b372b2818273
private theorem box27020_0_gram29_checked : box27020_0_gram29.checkToFrom row27020Orientation.signs (fun _ => false) box27020_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box27020_0_gram29_run (by decide +kernel)

private def box27020_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_0_gram28_right.bind (run row27020Orientation.signs 5 0xb862b281827121303275))).map Grid.toRows)
private def box27020_0_gram30_run0 : Option (Grid 12) := box27020_0_gram30_run0Rows.map Grid.ofRows
private theorem box27020_0_gram30_run0_eq : (box27020_0_gram28_right.bind (run row27020Orientation.signs 5 0xb862b281827121303275)) = box27020_0_gram30_run0 := by decide +kernel

private theorem box27020_0_gram30_run : box27020_0_gram28_right.bind (run row27020Orientation.signs 5 0xb862b281827121303275) = box27020_0_gram30_run0 :=
  box27020_0_gram30_run0_eq

def box27020_0_gram30 : Tree 12 := .close 5 0xb862b281827121303275
private theorem box27020_0_gram30_checked : box27020_0_gram30.checkToFrom row27020Orientation.signs (fun _ => false) box27020_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box27020_0_gram30_run (by decide +kernel)

def box27020_0_gram28 : Tree 12 := .split 8 0x2150b375b1755041b597549191759751 3 7 (146227640406683) box27020_0_gram29 box27020_0_gram30
private theorem box27020_0_gram28_checked : box27020_0_gram28.checkToFrom row27020Orientation.signs (fun _ => false) box27020_0_gram26_right = true :=
  Tree.checkToFrom_split_eq box27020_0_gram28_run box27020_0_gram28_left_eq box27020_0_gram28_right_eq box27020_0_gram29_checked box27020_0_gram30_checked

def box27020_0_gram26 : Tree 12 := .split 4 0xb37596a7b597a753 1 7 (-61246738316794) box27020_0_gram27 box27020_0_gram28
private theorem box27020_0_gram26_checked : box27020_0_gram26.checkToFrom row27020Orientation.signs (fun _ => false) box27020_0_gram10_right = true :=
  Tree.checkToFrom_split_eq box27020_0_gram26_run box27020_0_gram26_left_eq box27020_0_gram26_right_eq box27020_0_gram27_checked box27020_0_gram28_checked

def box27020_0_gram10 : Tree 12 := .split 1 0x3210 3 7 (102021719629092) box27020_0_gram11 box27020_0_gram26
private theorem box27020_0_gram10_checked : box27020_0_gram10.checkToFrom row27020Orientation.signs (fun _ => false) box27020_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27020_0_gram10_run box27020_0_gram10_left_eq box27020_0_gram10_right_eq box27020_0_gram11_checked box27020_0_gram26_checked

def box27020_0_gram0 : Tree 12 := .split 25 0x9154549193412150541050415021215091545491504150212150541091545491b195927591545043a1526152549150212150 1 7 (-108883598559678) box27020_0_gram1 box27020_0_gram10
private theorem box27020_0_gram0_checked : box27020_0_gram0.checkToFrom row27020Orientation.signs (fun _ => false) box27020_0_start = true :=
  Tree.checkToFrom_split_eq box27020_0_gram0_run box27020_0_gram0_left_eq box27020_0_gram0_right_eq box27020_0_gram1_checked box27020_0_gram10_checked

def box27020_0 : CoherenceTree 12 := .box box27020_0_gram0

theorem box27020_0_checked : box27020_0.withAngles row27020Pattern row27020Orientation.signs row27020Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27020Pattern) (s := row27020Orientation.signs) (cuts := row27020Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27020_0_gram0)
    box27020_0_start_eq box27020_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

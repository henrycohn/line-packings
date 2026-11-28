module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11138 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11138_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11138Pattern row11138Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box11138_13_start : Option (Grid 12) := box11138_13_startRows.map Grid.ofRows
private theorem box11138_13_start_eq : (some (angleStart row11138Pattern row11138Cuts (208590549928640, 208959985835573))) = box11138_13_start := by decide +kernel

private def box11138_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_start.bind (run row11138Orientation.signs 2 0xa0427261))).map Grid.toRows)
private def box11138_13_gram0_run0 : Option (Grid 12) := box11138_13_gram0_run0Rows.map Grid.ofRows
private theorem box11138_13_gram0_run0_eq : (box11138_13_start.bind (run row11138Orientation.signs 2 0xa0427261)) = box11138_13_gram0_run0 := by decide +kernel

private theorem box11138_13_gram0_run : box11138_13_start.bind (run row11138Orientation.signs 2 0xa0427261) = box11138_13_gram0_run0 :=
  box11138_13_gram0_run0_eq

private def box11138_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram0_run0 0 0 4 7 (-129809955329371) false).map Grid.toRows)
private def box11138_13_gram0_left : Option (Grid 12) := box11138_13_gram0_leftRows.map Grid.ofRows
private theorem box11138_13_gram0_left_eq : splitChild? row11138Orientation.signs box11138_13_gram0_run0 0 0 4 7 (-129809955329371) false = box11138_13_gram0_left := by decide +kernel

private def box11138_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram0_run0 0 0 4 7 (-129809955329371) true).map Grid.toRows)
private def box11138_13_gram0_right : Option (Grid 12) := box11138_13_gram0_rightRows.map Grid.ofRows
private theorem box11138_13_gram0_right_eq : splitChild? row11138Orientation.signs box11138_13_gram0_run0 0 0 4 7 (-129809955329371) true = box11138_13_gram0_right := by decide +kernel

private theorem box11138_13_gram1_run : box11138_13_gram0_left.bind (run row11138Orientation.signs 0 0x0) = box11138_13_gram0_left :=
  run_from_zero row11138Orientation.signs 0 box11138_13_gram0_left

private def box11138_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram0_left 0 0 3 4 (72107562703706) false).map Grid.toRows)
private def box11138_13_gram1_left : Option (Grid 12) := box11138_13_gram1_leftRows.map Grid.ofRows
private theorem box11138_13_gram1_left_eq : splitChild? row11138Orientation.signs box11138_13_gram0_left 0 0 3 4 (72107562703706) false = box11138_13_gram1_left := by decide +kernel

private def box11138_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram0_left 0 0 3 4 (72107562703706) true).map Grid.toRows)
private def box11138_13_gram1_right : Option (Grid 12) := box11138_13_gram1_rightRows.map Grid.ofRows
private theorem box11138_13_gram1_right_eq : splitChild? row11138Orientation.signs box11138_13_gram0_left 0 0 3 4 (72107562703706) true = box11138_13_gram1_right := by decide +kernel

private def box11138_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram1_left.bind (run row11138Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11138_13_gram2_run0 : Option (Grid 12) := box11138_13_gram2_run0Rows.map Grid.ofRows
private theorem box11138_13_gram2_run0_eq : (box11138_13_gram1_left.bind (run row11138Orientation.signs 1 0x3210)) = box11138_13_gram2_run0 := by decide +kernel

private theorem box11138_13_gram2_run : box11138_13_gram1_left.bind (run row11138Orientation.signs 1 0x3210) = box11138_13_gram2_run0 :=
  box11138_13_gram2_run0_eq

private def box11138_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram2_run0 0 0 4 7 (-169384970582472) false).map Grid.toRows)
private def box11138_13_gram2_left : Option (Grid 12) := box11138_13_gram2_leftRows.map Grid.ofRows
private theorem box11138_13_gram2_left_eq : splitChild? row11138Orientation.signs box11138_13_gram2_run0 0 0 4 7 (-169384970582472) false = box11138_13_gram2_left := by decide +kernel

private def box11138_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram2_run0 0 0 4 7 (-169384970582472) true).map Grid.toRows)
private def box11138_13_gram2_right : Option (Grid 12) := box11138_13_gram2_rightRows.map Grid.ofRows
private theorem box11138_13_gram2_right_eq : splitChild? row11138Orientation.signs box11138_13_gram2_run0 0 0 4 7 (-169384970582472) true = box11138_13_gram2_right := by decide +kernel

private def box11138_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram2_left.bind (run row11138Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11138_13_gram3_run0 : Option (Grid 12) := box11138_13_gram3_run0Rows.map Grid.ofRows
private theorem box11138_13_gram3_run0_eq : (box11138_13_gram2_left.bind (run row11138Orientation.signs 1 0x7041)) = box11138_13_gram3_run0 := by decide +kernel

private theorem box11138_13_gram3_run : box11138_13_gram2_left.bind (run row11138Orientation.signs 1 0x7041) = box11138_13_gram3_run0 :=
  box11138_13_gram3_run0_eq

def box11138_13_gram3 : Tree 12 := .close 1 0x7041
private theorem box11138_13_gram3_checked : box11138_13_gram3.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box11138_13_gram3_run (by decide +kernel)

private theorem box11138_13_gram4_run : box11138_13_gram2_right.bind (run row11138Orientation.signs 0 0x0) = box11138_13_gram2_right :=
  run_from_zero row11138Orientation.signs 0 box11138_13_gram2_right

private def box11138_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram2_right 0 0 3 4 (49894927403017) false).map Grid.toRows)
private def box11138_13_gram4_left : Option (Grid 12) := box11138_13_gram4_leftRows.map Grid.ofRows
private theorem box11138_13_gram4_left_eq : splitChild? row11138Orientation.signs box11138_13_gram2_right 0 0 3 4 (49894927403017) false = box11138_13_gram4_left := by decide +kernel

private def box11138_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram2_right 0 0 3 4 (49894927403017) true).map Grid.toRows)
private def box11138_13_gram4_right : Option (Grid 12) := box11138_13_gram4_rightRows.map Grid.ofRows
private theorem box11138_13_gram4_right_eq : splitChild? row11138Orientation.signs box11138_13_gram2_right 0 0 3 4 (49894927403017) true = box11138_13_gram4_right := by decide +kernel

private def box11138_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram4_left.bind (run row11138Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11138_13_gram5_run0 : Option (Grid 12) := box11138_13_gram5_run0Rows.map Grid.ofRows
private theorem box11138_13_gram5_run0_eq : (box11138_13_gram4_left.bind (run row11138Orientation.signs 2 0x32404031)) = box11138_13_gram5_run0 := by decide +kernel

private theorem box11138_13_gram5_run : box11138_13_gram4_left.bind (run row11138Orientation.signs 2 0x32404031) = box11138_13_gram5_run0 :=
  box11138_13_gram5_run0_eq

private def box11138_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram5_run0 0 0 4 7 (-149597462955922) false).map Grid.toRows)
private def box11138_13_gram5_left : Option (Grid 12) := box11138_13_gram5_leftRows.map Grid.ofRows
private theorem box11138_13_gram5_left_eq : splitChild? row11138Orientation.signs box11138_13_gram5_run0 0 0 4 7 (-149597462955922) false = box11138_13_gram5_left := by decide +kernel

private def box11138_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram5_run0 0 0 4 7 (-149597462955922) true).map Grid.toRows)
private def box11138_13_gram5_right : Option (Grid 12) := box11138_13_gram5_rightRows.map Grid.ofRows
private theorem box11138_13_gram5_right_eq : splitChild? row11138Orientation.signs box11138_13_gram5_run0 0 0 4 7 (-149597462955922) true = box11138_13_gram5_right := by decide +kernel

private def box11138_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram5_left.bind (run row11138Orientation.signs 8 0x84a7a964a86363a763a4a67497648473))).map Grid.toRows)
private def box11138_13_gram6_run0 : Option (Grid 12) := box11138_13_gram6_run0Rows.map Grid.ofRows
private theorem box11138_13_gram6_run0_eq : (box11138_13_gram5_left.bind (run row11138Orientation.signs 8 0x84a7a964a86363a763a4a67497648473)) = box11138_13_gram6_run0 := by decide +kernel

private theorem box11138_13_gram6_run : box11138_13_gram5_left.bind (run row11138Orientation.signs 8 0x84a7a964a86363a763a4a67497648473) = box11138_13_gram6_run0 :=
  box11138_13_gram6_run0_eq

private def box11138_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram6_run0 0 0 3 4 (38788609752672) false).map Grid.toRows)
private def box11138_13_gram6_left : Option (Grid 12) := box11138_13_gram6_leftRows.map Grid.ofRows
private theorem box11138_13_gram6_left_eq : splitChild? row11138Orientation.signs box11138_13_gram6_run0 0 0 3 4 (38788609752672) false = box11138_13_gram6_left := by decide +kernel

private def box11138_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram6_run0 0 0 3 4 (38788609752672) true).map Grid.toRows)
private def box11138_13_gram6_right : Option (Grid 12) := box11138_13_gram6_rightRows.map Grid.ofRows
private theorem box11138_13_gram6_right_eq : splitChild? row11138Orientation.signs box11138_13_gram6_run0 0 0 3 4 (38788609752672) true = box11138_13_gram6_right := by decide +kernel

private def box11138_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram6_left.bind (run row11138Orientation.signs 4 0xa843324084734031))).map Grid.toRows)
private def box11138_13_gram7_run0 : Option (Grid 12) := box11138_13_gram7_run0Rows.map Grid.ofRows
private theorem box11138_13_gram7_run0_eq : (box11138_13_gram6_left.bind (run row11138Orientation.signs 4 0xa843324084734031)) = box11138_13_gram7_run0 := by decide +kernel

private theorem box11138_13_gram7_run : box11138_13_gram6_left.bind (run row11138Orientation.signs 4 0xa843324084734031) = box11138_13_gram7_run0 :=
  box11138_13_gram7_run0_eq

private def box11138_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram7_run0 0 0 4 7 (-159491216769197) false).map Grid.toRows)
private def box11138_13_gram7_left : Option (Grid 12) := box11138_13_gram7_leftRows.map Grid.ofRows
private theorem box11138_13_gram7_left_eq : splitChild? row11138Orientation.signs box11138_13_gram7_run0 0 0 4 7 (-159491216769197) false = box11138_13_gram7_left := by decide +kernel

private def box11138_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram7_run0 0 0 4 7 (-159491216769197) true).map Grid.toRows)
private def box11138_13_gram7_right : Option (Grid 12) := box11138_13_gram7_rightRows.map Grid.ofRows
private theorem box11138_13_gram7_right_eq : splitChild? row11138Orientation.signs box11138_13_gram7_run0 0 0 4 7 (-159491216769197) true = box11138_13_gram7_right := by decide +kernel

private def box11138_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram7_left.bind (run row11138Orientation.signs 32 0xb843b342b4324230321084b998a732b4b394b384a864b493b243213084b998a793a7a397a38732b4b394b384a864b493b24384b998a793a7a397b384a964b49384b9b39898a793a7a674a374937497648473))).map Grid.toRows)
private def box11138_13_gram8_run0 : Option (Grid 12) := box11138_13_gram8_run0Rows.map Grid.ofRows
private theorem box11138_13_gram8_run0_eq : (box11138_13_gram7_left.bind (run row11138Orientation.signs 32 0xb843b342b4324230321084b998a732b4b394b384a864b493b243213084b998a793a7a397a38732b4b394b384a864b493b24384b998a793a7a397b384a964b49384b9b39898a793a7a674a374937497648473)) = box11138_13_gram8_run0 := by decide +kernel

private def box11138_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram8_run0.bind (run row11138Orientation.signs 9 0xb843b342b4324230321084b998a732b4b394))).map Grid.toRows)
private def box11138_13_gram8_run32 : Option (Grid 12) := box11138_13_gram8_run32Rows.map Grid.ofRows
private theorem box11138_13_gram8_run32_eq : (box11138_13_gram8_run0.bind (run row11138Orientation.signs 9 0xb843b342b4324230321084b998a732b4b394)) = box11138_13_gram8_run32 := by decide +kernel

private theorem box11138_13_gram8_run : box11138_13_gram7_left.bind (run row11138Orientation.signs 41 0xb843b342b4324230321084b998a732b4b394b384a864b493b243213084b998a793a7a397a38732b4b394b384a864b493b24384b998a793a7a397b384a964b49384b9b39898a793a7a674a374937497648473) = box11138_13_gram8_run32 :=
  run_from_eq row11138Orientation.signs 32 9 0xb843b342b4324230321084b998a732b4b394b384a864b493b243213084b998a793a7a397a38732b4b394b384a864b493b24384b998a793a7a397b384a964b49384b9b39898a793a7a674a374937497648473 box11138_13_gram8_run0_eq (box11138_13_gram8_run32_eq)

def box11138_13_gram8 : Tree 12 := .close 41 0xb843b342b4324230321084b998a732b4b394b384a864b493b243213084b998a793a7a397a38732b4b394b384a864b493b24384b998a793a7a397b384a964b49384b9b39898a793a7a674a374937497648473
private theorem box11138_13_gram8_checked : box11138_13_gram8.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box11138_13_gram8_run (by decide +kernel)

private def box11138_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram7_right.bind (run row11138Orientation.signs 32 0xb432321032b4b384b493213084b998a793a7a38732b4b384a864b493a843b24384b998a793a7a387b384a864b49384b9b39898a7a964a8649364a84384b998a763a4a974a67493749764))).map Grid.toRows)
private def box11138_13_gram9_run0 : Option (Grid 12) := box11138_13_gram9_run0Rows.map Grid.ofRows
private theorem box11138_13_gram9_run0_eq : (box11138_13_gram7_right.bind (run row11138Orientation.signs 32 0xb432321032b4b384b493213084b998a793a7a38732b4b384a864b493a843b24384b998a793a7a387b384a864b49384b9b39898a7a964a8649364a84384b998a763a4a974a67493749764)) = box11138_13_gram9_run0 := by decide +kernel

private def box11138_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram9_run0.bind (run row11138Orientation.signs 5 0xb432321032b4b384b493))).map Grid.toRows)
private def box11138_13_gram9_run32 : Option (Grid 12) := box11138_13_gram9_run32Rows.map Grid.ofRows
private theorem box11138_13_gram9_run32_eq : (box11138_13_gram9_run0.bind (run row11138Orientation.signs 5 0xb432321032b4b384b493)) = box11138_13_gram9_run32 := by decide +kernel

private theorem box11138_13_gram9_run : box11138_13_gram7_right.bind (run row11138Orientation.signs 37 0xb432321032b4b384b493213084b998a793a7a38732b4b384a864b493a843b24384b998a793a7a387b384a864b49384b9b39898a7a964a8649364a84384b998a763a4a974a67493749764) = box11138_13_gram9_run32 :=
  run_from_eq row11138Orientation.signs 32 5 0xb432321032b4b384b493213084b998a793a7a38732b4b384a864b493a843b24384b998a793a7a387b384a864b49384b9b39898a7a964a8649364a84384b998a763a4a974a67493749764 box11138_13_gram9_run0_eq (box11138_13_gram9_run32_eq)

def box11138_13_gram9 : Tree 12 := .close 37 0xb432321032b4b384b493213084b998a793a7a38732b4b384a864b493a843b24384b998a793a7a387b384a864b49384b9b39898a7a964a8649364a84384b998a763a4a974a67493749764
private theorem box11138_13_gram9_checked : box11138_13_gram9.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box11138_13_gram9_run (by decide +kernel)

def box11138_13_gram7 : Tree 12 := .split 4 0xa843324084734031 4 7 (-159491216769197) box11138_13_gram8 box11138_13_gram9
private theorem box11138_13_gram7_checked : box11138_13_gram7.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box11138_13_gram7_run box11138_13_gram7_left_eq box11138_13_gram7_right_eq box11138_13_gram8_checked box11138_13_gram9_checked

private def box11138_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram6_right.bind (run row11138Orientation.signs 32 0x42b8b497b2a5b493b783b34293b8ba97b493b783b243b342b39898a7b493a843b2438243b34284b9b39898a7b4938273a843b243a243324084b9b39898a7937493648473a8434031))).map Grid.toRows)
private def box11138_13_gram10_run0 : Option (Grid 12) := box11138_13_gram10_run0Rows.map Grid.ofRows
private theorem box11138_13_gram10_run0_eq : (box11138_13_gram6_right.bind (run row11138Orientation.signs 32 0x42b8b497b2a5b493b783b34293b8ba97b493b783b243b342b39898a7b493a843b2438243b34284b9b39898a7b4938273a843b243a243324084b9b39898a7937493648473a8434031)) = box11138_13_gram10_run0 := by decide +kernel

private def box11138_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram10_run0.bind (run row11138Orientation.signs 4 0x42b8b497b2a5b493))).map Grid.toRows)
private def box11138_13_gram10_run32 : Option (Grid 12) := box11138_13_gram10_run32Rows.map Grid.ofRows
private theorem box11138_13_gram10_run32_eq : (box11138_13_gram10_run0.bind (run row11138Orientation.signs 4 0x42b8b497b2a5b493)) = box11138_13_gram10_run32 := by decide +kernel

private theorem box11138_13_gram10_run : box11138_13_gram6_right.bind (run row11138Orientation.signs 36 0x42b8b497b2a5b493b783b34293b8ba97b493b783b243b342b39898a7b493a843b2438243b34284b9b39898a7b4938273a843b243a243324084b9b39898a7937493648473a8434031) = box11138_13_gram10_run32 :=
  run_from_eq row11138Orientation.signs 32 4 0x42b8b497b2a5b493b783b34293b8ba97b493b783b243b342b39898a7b493a843b2438243b34284b9b39898a7b4938273a843b243a243324084b9b39898a7937493648473a8434031 box11138_13_gram10_run0_eq (box11138_13_gram10_run32_eq)

def box11138_13_gram10 : Tree 12 := .close 36 0x42b8b497b2a5b493b783b34293b8ba97b493b783b243b342b39898a7b493a843b2438243b34284b9b39898a7b4938273a843b243a243324084b9b39898a7937493648473a8434031
private theorem box11138_13_gram10_checked : box11138_13_gram10.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box11138_13_gram10_run (by decide +kernel)

def box11138_13_gram6 : Tree 12 := .split 8 0x84a7a964a86363a763a4a67497648473 3 4 (38788609752672) box11138_13_gram7 box11138_13_gram10
private theorem box11138_13_gram6_checked : box11138_13_gram6.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box11138_13_gram6_run box11138_13_gram6_left_eq box11138_13_gram6_right_eq box11138_13_gram7_checked box11138_13_gram10_checked

private def box11138_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram5_right.bind (run row11138Orientation.signs 5 0xb4a9a964827372a4a674))).map Grid.toRows)
private def box11138_13_gram11_run0 : Option (Grid 12) := box11138_13_gram11_run0Rows.map Grid.ofRows
private theorem box11138_13_gram11_run0_eq : (box11138_13_gram5_right.bind (run row11138Orientation.signs 5 0xb4a9a964827372a4a674)) = box11138_13_gram11_run0 := by decide +kernel

private theorem box11138_13_gram11_run : box11138_13_gram5_right.bind (run row11138Orientation.signs 5 0xb4a9a964827372a4a674) = box11138_13_gram11_run0 :=
  box11138_13_gram11_run0_eq

private def box11138_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram11_run0 0 0 3 4 (38788609752672) false).map Grid.toRows)
private def box11138_13_gram11_left : Option (Grid 12) := box11138_13_gram11_leftRows.map Grid.ofRows
private theorem box11138_13_gram11_left_eq : splitChild? row11138Orientation.signs box11138_13_gram11_run0 0 0 3 4 (38788609752672) false = box11138_13_gram11_left := by decide +kernel

private def box11138_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram11_run0 0 0 3 4 (38788609752672) true).map Grid.toRows)
private def box11138_13_gram11_right : Option (Grid 12) := box11138_13_gram11_rightRows.map Grid.ofRows
private theorem box11138_13_gram11_right_eq : splitChild? row11138Orientation.signs box11138_13_gram11_run0 0 0 3 4 (38788609752672) true = box11138_13_gram11_right := by decide +kernel

private def box11138_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram11_left.bind (run row11138Orientation.signs 7 0xa843847384a79364a863637463a4))).map Grid.toRows)
private def box11138_13_gram12_run0 : Option (Grid 12) := box11138_13_gram12_run0Rows.map Grid.ofRows
private theorem box11138_13_gram12_run0_eq : (box11138_13_gram11_left.bind (run row11138Orientation.signs 7 0xa843847384a79364a863637463a4)) = box11138_13_gram12_run0 := by decide +kernel

private theorem box11138_13_gram12_run : box11138_13_gram11_left.bind (run row11138Orientation.signs 7 0xa843847384a79364a863637463a4) = box11138_13_gram12_run0 :=
  box11138_13_gram12_run0_eq

private def box11138_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram12_run0 0 0 4 7 (-139703709142647) false).map Grid.toRows)
private def box11138_13_gram12_left : Option (Grid 12) := box11138_13_gram12_leftRows.map Grid.ofRows
private theorem box11138_13_gram12_left_eq : splitChild? row11138Orientation.signs box11138_13_gram12_run0 0 0 4 7 (-139703709142647) false = box11138_13_gram12_left := by decide +kernel

private def box11138_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram12_run0 0 0 4 7 (-139703709142647) true).map Grid.toRows)
private def box11138_13_gram12_right : Option (Grid 12) := box11138_13_gram12_rightRows.map Grid.ofRows
private theorem box11138_13_gram12_right_eq : splitChild? row11138Orientation.signs box11138_13_gram12_run0 0 0 4 7 (-139703709142647) true = box11138_13_gram12_right := by decide +kernel

private def box11138_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram12_left.bind (run row11138Orientation.signs 23 0xb2a5b284ba93b493a24382433210a39782b4b384b284a964b49382432130b39898a73284a6749374976482648473))).map Grid.toRows)
private def box11138_13_gram13_run0 : Option (Grid 12) := box11138_13_gram13_run0Rows.map Grid.ofRows
private theorem box11138_13_gram13_run0_eq : (box11138_13_gram12_left.bind (run row11138Orientation.signs 23 0xb2a5b284ba93b493a24382433210a39782b4b384b284a964b49382432130b39898a73284a6749374976482648473)) = box11138_13_gram13_run0 := by decide +kernel

private theorem box11138_13_gram13_run : box11138_13_gram12_left.bind (run row11138Orientation.signs 23 0xb2a5b284ba93b493a24382433210a39782b4b384b284a964b49382432130b39898a73284a6749374976482648473) = box11138_13_gram13_run0 :=
  box11138_13_gram13_run0_eq

def box11138_13_gram13 : Tree 12 := .close 23 0xb2a5b284ba93b493a24382433210a39782b4b384b284a964b49382432130b39898a73284a6749374976482648473
private theorem box11138_13_gram13_checked : box11138_13_gram13.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box11138_13_gram13_run (by decide +kernel)

private def box11138_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram12_right.bind (run row11138Orientation.signs 12 0x42b8b2a5ba93b493b243a2438243a397b384937497648473))).map Grid.toRows)
private def box11138_13_gram14_run0 : Option (Grid 12) := box11138_13_gram14_run0Rows.map Grid.ofRows
private theorem box11138_13_gram14_run0_eq : (box11138_13_gram12_right.bind (run row11138Orientation.signs 12 0x42b8b2a5ba93b493b243a2438243a397b384937497648473)) = box11138_13_gram14_run0 := by decide +kernel

private theorem box11138_13_gram14_run : box11138_13_gram12_right.bind (run row11138Orientation.signs 12 0x42b8b2a5ba93b493b243a2438243a397b384937497648473) = box11138_13_gram14_run0 :=
  box11138_13_gram14_run0_eq

def box11138_13_gram14 : Tree 12 := .close 12 0x42b8b2a5ba93b493b243a2438243a397b384937497648473
private theorem box11138_13_gram14_checked : box11138_13_gram14.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box11138_13_gram14_run (by decide +kernel)

def box11138_13_gram12 : Tree 12 := .split 7 0xa843847384a79364a863637463a4 4 7 (-139703709142647) box11138_13_gram13 box11138_13_gram14
private theorem box11138_13_gram12_checked : box11138_13_gram12.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box11138_13_gram12_run box11138_13_gram12_left_eq box11138_13_gram12_right_eq box11138_13_gram13_checked box11138_13_gram14_checked

private def box11138_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram11_right.bind (run row11138Orientation.signs 10 0x824384a7a872824384a7a863a243634232404031))).map Grid.toRows)
private def box11138_13_gram15_run0 : Option (Grid 12) := box11138_13_gram15_run0Rows.map Grid.ofRows
private theorem box11138_13_gram15_run0_eq : (box11138_13_gram11_right.bind (run row11138Orientation.signs 10 0x824384a7a872824384a7a863a243634232404031)) = box11138_13_gram15_run0 := by decide +kernel

private theorem box11138_13_gram15_run : box11138_13_gram11_right.bind (run row11138Orientation.signs 10 0x824384a7a872824384a7a863a243634232404031) = box11138_13_gram15_run0 :=
  box11138_13_gram15_run0_eq

private def box11138_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram15_run0 0 0 4 7 (-139703709142647) false).map Grid.toRows)
private def box11138_13_gram15_left : Option (Grid 12) := box11138_13_gram15_leftRows.map Grid.ofRows
private theorem box11138_13_gram15_left_eq : splitChild? row11138Orientation.signs box11138_13_gram15_run0 0 0 4 7 (-139703709142647) false = box11138_13_gram15_left := by decide +kernel

private def box11138_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram15_run0 0 0 4 7 (-139703709142647) true).map Grid.toRows)
private def box11138_13_gram15_right : Option (Grid 12) := box11138_13_gram15_rightRows.map Grid.ofRows
private theorem box11138_13_gram15_right_eq : splitChild? row11138Orientation.signs box11138_13_gram15_run0 0 0 4 7 (-139703709142647) true = box11138_13_gram15_right := by decide +kernel

private def box11138_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram15_left.bind (run row11138Orientation.signs 32 0xb394b384b493b482b34284b982b992b8b39898a7428692767284a8648264b493a843b243824384b9b4a9b39898a786a7a9649364a84384b998a763a4a674937497648473a872))).map Grid.toRows)
private def box11138_13_gram16_run0 : Option (Grid 12) := box11138_13_gram16_run0Rows.map Grid.ofRows
private theorem box11138_13_gram16_run0_eq : (box11138_13_gram15_left.bind (run row11138Orientation.signs 32 0xb394b384b493b482b34284b982b992b8b39898a7428692767284a8648264b493a843b243824384b9b4a9b39898a786a7a9649364a84384b998a763a4a674937497648473a872)) = box11138_13_gram16_run0 := by decide +kernel

private def box11138_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram16_run0.bind (run row11138Orientation.signs 3 0xb394b384b493))).map Grid.toRows)
private def box11138_13_gram16_run32 : Option (Grid 12) := box11138_13_gram16_run32Rows.map Grid.ofRows
private theorem box11138_13_gram16_run32_eq : (box11138_13_gram16_run0.bind (run row11138Orientation.signs 3 0xb394b384b493)) = box11138_13_gram16_run32 := by decide +kernel

private theorem box11138_13_gram16_run : box11138_13_gram15_left.bind (run row11138Orientation.signs 35 0xb394b384b493b482b34284b982b992b8b39898a7428692767284a8648264b493a843b243824384b9b4a9b39898a786a7a9649364a84384b998a763a4a674937497648473a872) = box11138_13_gram16_run32 :=
  run_from_eq row11138Orientation.signs 32 3 0xb394b384b493b482b34284b982b992b8b39898a7428692767284a8648264b493a843b243824384b9b4a9b39898a786a7a9649364a84384b998a763a4a674937497648473a872 box11138_13_gram16_run0_eq (box11138_13_gram16_run32_eq)

def box11138_13_gram16 : Tree 12 := .close 35 0xb394b384b493b482b34284b982b992b8b39898a7428692767284a8648264b493a843b243824384b9b4a9b39898a786a7a9649364a84384b998a763a4a674937497648473a872
private theorem box11138_13_gram16_checked : box11138_13_gram16.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box11138_13_gram16_run (by decide +kernel)

private def box11138_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram15_right.bind (run row11138Orientation.signs 15 0x42b8b49898a74286a964a864a843b2438243b384a674a374976482648473))).map Grid.toRows)
private def box11138_13_gram17_run0 : Option (Grid 12) := box11138_13_gram17_run0Rows.map Grid.ofRows
private theorem box11138_13_gram17_run0_eq : (box11138_13_gram15_right.bind (run row11138Orientation.signs 15 0x42b8b49898a74286a964a864a843b2438243b384a674a374976482648473)) = box11138_13_gram17_run0 := by decide +kernel

private theorem box11138_13_gram17_run : box11138_13_gram15_right.bind (run row11138Orientation.signs 15 0x42b8b49898a74286a964a864a843b2438243b384a674a374976482648473) = box11138_13_gram17_run0 :=
  box11138_13_gram17_run0_eq

def box11138_13_gram17 : Tree 12 := .close 15 0x42b8b49898a74286a964a864a843b2438243b384a674a374976482648473
private theorem box11138_13_gram17_checked : box11138_13_gram17.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box11138_13_gram17_run (by decide +kernel)

def box11138_13_gram15 : Tree 12 := .split 10 0x824384a7a872824384a7a863a243634232404031 4 7 (-139703709142647) box11138_13_gram16 box11138_13_gram17
private theorem box11138_13_gram15_checked : box11138_13_gram15.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box11138_13_gram15_run box11138_13_gram15_left_eq box11138_13_gram15_right_eq box11138_13_gram16_checked box11138_13_gram17_checked

def box11138_13_gram11 : Tree 12 := .split 5 0xb4a9a964827372a4a674 3 4 (38788609752672) box11138_13_gram12 box11138_13_gram15
private theorem box11138_13_gram11_checked : box11138_13_gram11.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box11138_13_gram11_run box11138_13_gram11_left_eq box11138_13_gram11_right_eq box11138_13_gram12_checked box11138_13_gram15_checked

def box11138_13_gram5 : Tree 12 := .split 2 0x32404031 4 7 (-149597462955922) box11138_13_gram6 box11138_13_gram11
private theorem box11138_13_gram5_checked : box11138_13_gram5.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box11138_13_gram5_run box11138_13_gram5_left_eq box11138_13_gram5_right_eq box11138_13_gram6_checked box11138_13_gram11_checked

private def box11138_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram4_right.bind (run row11138Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11138_13_gram18_run0 : Option (Grid 12) := box11138_13_gram18_run0Rows.map Grid.ofRows
private theorem box11138_13_gram18_run0_eq : (box11138_13_gram4_right.bind (run row11138Orientation.signs 1 0x4031)) = box11138_13_gram18_run0 := by decide +kernel

private theorem box11138_13_gram18_run : box11138_13_gram4_right.bind (run row11138Orientation.signs 1 0x4031) = box11138_13_gram18_run0 :=
  box11138_13_gram18_run0_eq

private def box11138_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram18_run0 0 0 4 7 (-149597462955922) false).map Grid.toRows)
private def box11138_13_gram18_left : Option (Grid 12) := box11138_13_gram18_leftRows.map Grid.ofRows
private theorem box11138_13_gram18_left_eq : splitChild? row11138Orientation.signs box11138_13_gram18_run0 0 0 4 7 (-149597462955922) false = box11138_13_gram18_left := by decide +kernel

private def box11138_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram18_run0 0 0 4 7 (-149597462955922) true).map Grid.toRows)
private def box11138_13_gram18_right : Option (Grid 12) := box11138_13_gram18_rightRows.map Grid.ofRows
private theorem box11138_13_gram18_right_eq : splitChild? row11138Orientation.signs box11138_13_gram18_run0 0 0 4 7 (-149597462955922) true = box11138_13_gram18_right := by decide +kernel

private def box11138_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram18_left.bind (run row11138Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11138_13_gram19_run0 : Option (Grid 12) := box11138_13_gram19_run0Rows.map Grid.ofRows
private theorem box11138_13_gram19_run0_eq : (box11138_13_gram18_left.bind (run row11138Orientation.signs 1 0x7043)) = box11138_13_gram19_run0 := by decide +kernel

private theorem box11138_13_gram19_run : box11138_13_gram18_left.bind (run row11138Orientation.signs 1 0x7043) = box11138_13_gram19_run0 :=
  box11138_13_gram19_run0_eq

def box11138_13_gram19 : Tree 12 := .close 1 0x7043
private theorem box11138_13_gram19_checked : box11138_13_gram19.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box11138_13_gram19_run (by decide +kernel)

private def box11138_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram18_right.bind (run row11138Orientation.signs 16 0x84b998a7a863924363423240b4a984a793a7a96463a75476a674937491749764))).map Grid.toRows)
private def box11138_13_gram20_run0 : Option (Grid 12) := box11138_13_gram20_run0Rows.map Grid.ofRows
private theorem box11138_13_gram20_run0_eq : (box11138_13_gram18_right.bind (run row11138Orientation.signs 16 0x84b998a7a863924363423240b4a984a793a7a96463a75476a674937491749764)) = box11138_13_gram20_run0 := by decide +kernel

private theorem box11138_13_gram20_run : box11138_13_gram18_right.bind (run row11138Orientation.signs 16 0x84b998a7a863924363423240b4a984a793a7a96463a75476a674937491749764) = box11138_13_gram20_run0 :=
  box11138_13_gram20_run0_eq

private def box11138_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram20_run0 0 0 3 4 (61001245053361) false).map Grid.toRows)
private def box11138_13_gram20_left : Option (Grid 12) := box11138_13_gram20_leftRows.map Grid.ofRows
private theorem box11138_13_gram20_left_eq : splitChild? row11138Orientation.signs box11138_13_gram20_run0 0 0 3 4 (61001245053361) false = box11138_13_gram20_left := by decide +kernel

private def box11138_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram20_run0 0 0 3 4 (61001245053361) true).map Grid.toRows)
private def box11138_13_gram20_right : Option (Grid 12) := box11138_13_gram20_rightRows.map Grid.ofRows
private theorem box11138_13_gram20_right_eq : splitChild? row11138Orientation.signs box11138_13_gram20_run0 0 0 3 4 (61001245053361) true = box11138_13_gram20_right := by decide +kernel

private def box11138_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram20_left.bind (run row11138Orientation.signs 32 0x43b993b8b39898a7b394a843b482843282b5b243854054a353b8b39898a784625362b34265a3b493b24393408240324053b8b398906263425042a8408540934098a7928642866084846253629062a84082409286608465a38273904380435362906284b998a786a765a3a863536250626342534282403240427660a4936472a384738273a243a043804340313240))).map Grid.toRows)
private def box11138_13_gram21_run0 : Option (Grid 12) := box11138_13_gram21_run0Rows.map Grid.ofRows
private theorem box11138_13_gram21_run0_eq : (box11138_13_gram20_left.bind (run row11138Orientation.signs 32 0x43b993b8b39898a7b394a843b482843282b5b243854054a353b8b39898a784625362b34265a3b493b24393408240324053b8b398906263425042a8408540934098a7928642866084846253629062a84082409286608465a38273904380435362906284b998a786a765a3a863536250626342534282403240427660a4936472a384738273a243a043804340313240)) = box11138_13_gram21_run0 := by decide +kernel

private def box11138_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram21_run0.bind (run row11138Orientation.signs 32 0x43b993b8b39898a7b394a843b482843282b5b243854054a353b8b39898a784625362b34265a3b493b24393408240324053b8b398906263425042a8408540934098a7928642866084846253629062))).map Grid.toRows)
private def box11138_13_gram21_run32 : Option (Grid 12) := box11138_13_gram21_run32Rows.map Grid.ofRows
private theorem box11138_13_gram21_run32_eq : (box11138_13_gram21_run0.bind (run row11138Orientation.signs 32 0x43b993b8b39898a7b394a843b482843282b5b243854054a353b8b39898a784625362b34265a3b493b24393408240324053b8b398906263425042a8408540934098a7928642866084846253629062)) = box11138_13_gram21_run32 := by decide +kernel

private def box11138_13_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram21_run32.bind (run row11138Orientation.signs 7 0x43b993b8b39898a7b394a843b482))).map Grid.toRows)
private def box11138_13_gram21_run64 : Option (Grid 12) := box11138_13_gram21_run64Rows.map Grid.ofRows
private theorem box11138_13_gram21_run64_eq : (box11138_13_gram21_run32.bind (run row11138Orientation.signs 7 0x43b993b8b39898a7b394a843b482)) = box11138_13_gram21_run64 := by decide +kernel

private theorem box11138_13_gram21_run : box11138_13_gram20_left.bind (run row11138Orientation.signs 71 0x43b993b8b39898a7b394a843b482843282b5b243854054a353b8b39898a784625362b34265a3b493b24393408240324053b8b398906263425042a8408540934098a7928642866084846253629062a84082409286608465a38273904380435362906284b998a786a765a3a863536250626342534282403240427660a4936472a384738273a243a043804340313240) = box11138_13_gram21_run64 :=
  run_from_eq row11138Orientation.signs 32 39 0x43b993b8b39898a7b394a843b482843282b5b243854054a353b8b39898a784625362b34265a3b493b24393408240324053b8b398906263425042a8408540934098a7928642866084846253629062a84082409286608465a38273904380435362906284b998a786a765a3a863536250626342534282403240427660a4936472a384738273a243a043804340313240 box11138_13_gram21_run0_eq (run_from_eq row11138Orientation.signs 32 7 0x43b993b8b39898a7b394a843b482843282b5b243854054a353b8b39898a784625362b34265a3b493b24393408240324053b8b398906263425042a8408540934098a7928642866084846253629062 box11138_13_gram21_run32_eq (box11138_13_gram21_run64_eq))

def box11138_13_gram21 : Tree 12 := .close 71 0x43b993b8b39898a7b394a843b482843282b5b243854054a353b8b39898a784625362b34265a3b493b24393408240324053b8b398906263425042a8408540934098a7928642866084846253629062a84082409286608465a38273904380435362906284b998a786a765a3a863536250626342534282403240427660a4936472a384738273a243a043804340313240
private theorem box11138_13_gram21_checked : box11138_13_gram21.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box11138_13_gram21_run (by decide +kernel)

private def box11138_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram20_right.bind (run row11138Orientation.signs 32 0x42b8b497b493b7834263b342634282403240b39898a7b49382734263b2436342a840324084b9b39898a7a09742769374936472a38473a863a043904380437043906263426032934140313240))).map Grid.toRows)
private def box11138_13_gram22_run0 : Option (Grid 12) := box11138_13_gram22_run0Rows.map Grid.ofRows
private theorem box11138_13_gram22_run0_eq : (box11138_13_gram20_right.bind (run row11138Orientation.signs 32 0x42b8b497b493b7834263b342634282403240b39898a7b49382734263b2436342a840324084b9b39898a7a09742769374936472a38473a863a043904380437043906263426032934140313240)) = box11138_13_gram22_run0 := by decide +kernel

private def box11138_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram22_run0.bind (run row11138Orientation.signs 6 0x42b8b497b493b7834263b342))).map Grid.toRows)
private def box11138_13_gram22_run32 : Option (Grid 12) := box11138_13_gram22_run32Rows.map Grid.ofRows
private theorem box11138_13_gram22_run32_eq : (box11138_13_gram22_run0.bind (run row11138Orientation.signs 6 0x42b8b497b493b7834263b342)) = box11138_13_gram22_run32 := by decide +kernel

private theorem box11138_13_gram22_run : box11138_13_gram20_right.bind (run row11138Orientation.signs 38 0x42b8b497b493b7834263b342634282403240b39898a7b49382734263b2436342a840324084b9b39898a7a09742769374936472a38473a863a043904380437043906263426032934140313240) = box11138_13_gram22_run32 :=
  run_from_eq row11138Orientation.signs 32 6 0x42b8b497b493b7834263b342634282403240b39898a7b49382734263b2436342a840324084b9b39898a7a09742769374936472a38473a863a043904380437043906263426032934140313240 box11138_13_gram22_run0_eq (box11138_13_gram22_run32_eq)

def box11138_13_gram22 : Tree 12 := .close 38 0x42b8b497b493b7834263b342634282403240b39898a7b49382734263b2436342a840324084b9b39898a7a09742769374936472a38473a863a043904380437043906263426032934140313240
private theorem box11138_13_gram22_checked : box11138_13_gram22.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box11138_13_gram22_run (by decide +kernel)

def box11138_13_gram20 : Tree 12 := .split 16 0x84b998a7a863924363423240b4a984a793a7a96463a75476a674937491749764 3 4 (61001245053361) box11138_13_gram21 box11138_13_gram22
private theorem box11138_13_gram20_checked : box11138_13_gram20.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box11138_13_gram20_run box11138_13_gram20_left_eq box11138_13_gram20_right_eq box11138_13_gram21_checked box11138_13_gram22_checked

def box11138_13_gram18 : Tree 12 := .split 1 0x4031 4 7 (-149597462955922) box11138_13_gram19 box11138_13_gram20
private theorem box11138_13_gram18_checked : box11138_13_gram18.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box11138_13_gram18_run box11138_13_gram18_left_eq box11138_13_gram18_right_eq box11138_13_gram19_checked box11138_13_gram20_checked

def box11138_13_gram4 : Tree 12 := .split 0 0x0 3 4 (49894927403017) box11138_13_gram5 box11138_13_gram18
private theorem box11138_13_gram4_checked : box11138_13_gram4.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box11138_13_gram4_run box11138_13_gram4_left_eq box11138_13_gram4_right_eq box11138_13_gram5_checked box11138_13_gram18_checked

def box11138_13_gram2 : Tree 12 := .split 1 0x3210 4 7 (-169384970582472) box11138_13_gram3 box11138_13_gram4
private theorem box11138_13_gram2_checked : box11138_13_gram2.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box11138_13_gram2_run box11138_13_gram2_left_eq box11138_13_gram2_right_eq box11138_13_gram3_checked box11138_13_gram4_checked

private def box11138_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram1_right.bind (run row11138Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11138_13_gram23_run0 : Option (Grid 12) := box11138_13_gram23_run0Rows.map Grid.ofRows
private theorem box11138_13_gram23_run0_eq : (box11138_13_gram1_right.bind (run row11138Orientation.signs 1 0x7043)) = box11138_13_gram23_run0 := by decide +kernel

private theorem box11138_13_gram23_run : box11138_13_gram1_right.bind (run row11138Orientation.signs 1 0x7043) = box11138_13_gram23_run0 :=
  box11138_13_gram23_run0_eq

def box11138_13_gram23 : Tree 12 := .close 1 0x7043
private theorem box11138_13_gram23_checked : box11138_13_gram23.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box11138_13_gram23_run (by decide +kernel)

def box11138_13_gram1 : Tree 12 := .split 0 0x0 3 4 (72107562703706) box11138_13_gram2 box11138_13_gram23
private theorem box11138_13_gram1_checked : box11138_13_gram1.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box11138_13_gram1_run box11138_13_gram1_left_eq box11138_13_gram1_right_eq box11138_13_gram2_checked box11138_13_gram23_checked

private theorem box11138_13_gram24_run : box11138_13_gram0_right.bind (run row11138Orientation.signs 0 0x0) = box11138_13_gram0_right :=
  run_from_zero row11138Orientation.signs 0 box11138_13_gram0_right

private def box11138_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram0_right 0 0 3 4 (105097415515507) false).map Grid.toRows)
private def box11138_13_gram24_left : Option (Grid 12) := box11138_13_gram24_leftRows.map Grid.ofRows
private theorem box11138_13_gram24_left_eq : splitChild? row11138Orientation.signs box11138_13_gram0_right 0 0 3 4 (105097415515507) false = box11138_13_gram24_left := by decide +kernel

private def box11138_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram0_right 0 0 3 4 (105097415515507) true).map Grid.toRows)
private def box11138_13_gram24_right : Option (Grid 12) := box11138_13_gram24_rightRows.map Grid.ofRows
private theorem box11138_13_gram24_right_eq : splitChild? row11138Orientation.signs box11138_13_gram0_right 0 0 3 4 (105097415515507) true = box11138_13_gram24_right := by decide +kernel

private def box11138_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram24_left.bind (run row11138Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11138_13_gram25_run0 : Option (Grid 12) := box11138_13_gram25_run0Rows.map Grid.ofRows
private theorem box11138_13_gram25_run0_eq : (box11138_13_gram24_left.bind (run row11138Orientation.signs 1 0x3210)) = box11138_13_gram25_run0 := by decide +kernel

private theorem box11138_13_gram25_run : box11138_13_gram24_left.bind (run row11138Orientation.signs 1 0x3210) = box11138_13_gram25_run0 :=
  box11138_13_gram25_run0_eq

private def box11138_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram25_run0 0 0 4 7 (-90234940076270) false).map Grid.toRows)
private def box11138_13_gram25_left : Option (Grid 12) := box11138_13_gram25_leftRows.map Grid.ofRows
private theorem box11138_13_gram25_left_eq : splitChild? row11138Orientation.signs box11138_13_gram25_run0 0 0 4 7 (-90234940076270) false = box11138_13_gram25_left := by decide +kernel

private def box11138_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram25_run0 0 0 4 7 (-90234940076270) true).map Grid.toRows)
private def box11138_13_gram25_right : Option (Grid 12) := box11138_13_gram25_rightRows.map Grid.ofRows
private theorem box11138_13_gram25_right_eq : splitChild? row11138Orientation.signs box11138_13_gram25_run0 0 0 4 7 (-90234940076270) true = box11138_13_gram25_right := by decide +kernel

private theorem box11138_13_gram26_run : box11138_13_gram25_left.bind (run row11138Orientation.signs 0 0x0) = box11138_13_gram25_left :=
  run_from_zero row11138Orientation.signs 0 box11138_13_gram25_left

private def box11138_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram25_left 0 0 3 4 (66389853808917) false).map Grid.toRows)
private def box11138_13_gram26_left : Option (Grid 12) := box11138_13_gram26_leftRows.map Grid.ofRows
private theorem box11138_13_gram26_left_eq : splitChild? row11138Orientation.signs box11138_13_gram25_left 0 0 3 4 (66389853808917) false = box11138_13_gram26_left := by decide +kernel

private def box11138_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram25_left 0 0 3 4 (66389853808917) true).map Grid.toRows)
private def box11138_13_gram26_right : Option (Grid 12) := box11138_13_gram26_rightRows.map Grid.ofRows
private theorem box11138_13_gram26_right_eq : splitChild? row11138Orientation.signs box11138_13_gram25_left 0 0 3 4 (66389853808917) true = box11138_13_gram26_right := by decide +kernel

private def box11138_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram26_left.bind (run row11138Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11138_13_gram27_run0 : Option (Grid 12) := box11138_13_gram27_run0Rows.map Grid.ofRows
private theorem box11138_13_gram27_run0_eq : (box11138_13_gram26_left.bind (run row11138Orientation.signs 1 0x4031)) = box11138_13_gram27_run0 := by decide +kernel

private theorem box11138_13_gram27_run : box11138_13_gram26_left.bind (run row11138Orientation.signs 1 0x4031) = box11138_13_gram27_run0 :=
  box11138_13_gram27_run0_eq

private def box11138_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram27_run0 0 0 4 7 (-110022447702821) false).map Grid.toRows)
private def box11138_13_gram27_left : Option (Grid 12) := box11138_13_gram27_leftRows.map Grid.ofRows
private theorem box11138_13_gram27_left_eq : splitChild? row11138Orientation.signs box11138_13_gram27_run0 0 0 4 7 (-110022447702821) false = box11138_13_gram27_left := by decide +kernel

private def box11138_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram27_run0 0 0 4 7 (-110022447702821) true).map Grid.toRows)
private def box11138_13_gram27_right : Option (Grid 12) := box11138_13_gram27_rightRows.map Grid.ofRows
private theorem box11138_13_gram27_right_eq : splitChild? row11138Orientation.signs box11138_13_gram27_run0 0 0 4 7 (-110022447702821) true = box11138_13_gram27_right := by decide +kernel

private def box11138_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram27_left.bind (run row11138Orientation.signs 4 0xa296a964a6749764))).map Grid.toRows)
private def box11138_13_gram28_run0 : Option (Grid 12) := box11138_13_gram28_run0Rows.map Grid.ofRows
private theorem box11138_13_gram28_run0_eq : (box11138_13_gram27_left.bind (run row11138Orientation.signs 4 0xa296a964a6749764)) = box11138_13_gram28_run0 := by decide +kernel

private theorem box11138_13_gram28_run : box11138_13_gram27_left.bind (run row11138Orientation.signs 4 0xa296a964a6749764) = box11138_13_gram28_run0 :=
  box11138_13_gram28_run0_eq

private def box11138_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram28_run0 0 0 3 4 (47036072955622) false).map Grid.toRows)
private def box11138_13_gram28_left : Option (Grid 12) := box11138_13_gram28_leftRows.map Grid.ofRows
private theorem box11138_13_gram28_left_eq : splitChild? row11138Orientation.signs box11138_13_gram28_run0 0 0 3 4 (47036072955622) false = box11138_13_gram28_left := by decide +kernel

private def box11138_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram28_run0 0 0 3 4 (47036072955622) true).map Grid.toRows)
private def box11138_13_gram28_right : Option (Grid 12) := box11138_13_gram28_rightRows.map Grid.ofRows
private theorem box11138_13_gram28_right_eq : splitChild? row11138Orientation.signs box11138_13_gram28_run0 0 0 3 4 (47036072955622) true = box11138_13_gram28_right := by decide +kernel

private def box11138_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram28_left.bind (run row11138Orientation.signs 20 0x427672433210327421303297726492a372a3a2433210213032a9a397937493646374324063a44031))).map Grid.toRows)
private def box11138_13_gram29_run0 : Option (Grid 12) := box11138_13_gram29_run0Rows.map Grid.ofRows
private theorem box11138_13_gram29_run0_eq : (box11138_13_gram28_left.bind (run row11138Orientation.signs 20 0x427672433210327421303297726492a372a3a2433210213032a9a397937493646374324063a44031)) = box11138_13_gram29_run0 := by decide +kernel

private theorem box11138_13_gram29_run : box11138_13_gram28_left.bind (run row11138Orientation.signs 20 0x427672433210327421303297726492a372a3a2433210213032a9a397937493646374324063a44031) = box11138_13_gram29_run0 :=
  box11138_13_gram29_run0_eq

def box11138_13_gram29 : Tree 12 := .close 20 0x427672433210327421303297726492a372a3a2433210213032a9a397937493646374324063a44031
private theorem box11138_13_gram29_checked : box11138_13_gram29.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box11138_13_gram29_run (by decide +kernel)

private def box11138_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram28_right.bind (run row11138Orientation.signs 13 0x84a78273a863937263424276927472a3324063a49374a0434031))).map Grid.toRows)
private def box11138_13_gram30_run0 : Option (Grid 12) := box11138_13_gram30_run0Rows.map Grid.ofRows
private theorem box11138_13_gram30_run0_eq : (box11138_13_gram28_right.bind (run row11138Orientation.signs 13 0x84a78273a863937263424276927472a3324063a49374a0434031)) = box11138_13_gram30_run0 := by decide +kernel

private theorem box11138_13_gram30_run : box11138_13_gram28_right.bind (run row11138Orientation.signs 13 0x84a78273a863937263424276927472a3324063a49374a0434031) = box11138_13_gram30_run0 :=
  box11138_13_gram30_run0_eq

private def box11138_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram30_run0 0 0 4 7 (-119916201516096) false).map Grid.toRows)
private def box11138_13_gram30_left : Option (Grid 12) := box11138_13_gram30_leftRows.map Grid.ofRows
private theorem box11138_13_gram30_left_eq : splitChild? row11138Orientation.signs box11138_13_gram30_run0 0 0 4 7 (-119916201516096) false = box11138_13_gram30_left := by decide +kernel

private def box11138_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram30_run0 0 0 4 7 (-119916201516096) true).map Grid.toRows)
private def box11138_13_gram30_right : Option (Grid 12) := box11138_13_gram30_rightRows.map Grid.ofRows
private theorem box11138_13_gram30_right_eq : splitChild? row11138Orientation.signs box11138_13_gram30_run0 0 0 4 7 (-119916201516096) true = box11138_13_gram30_right := by decide +kernel

private def box11138_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram30_left.bind (run row11138Orientation.signs 32 0xb394b384b493b4828462b34293428240b39898a793a7a3874286a8648264a863b2438243804384626342934082403240b4a9b39898a786a742869074a964a8649364826470838473a86382438043906286a784a763a460a4a6749764))).map Grid.toRows)
private def box11138_13_gram31_run0 : Option (Grid 12) := box11138_13_gram31_run0Rows.map Grid.ofRows
private theorem box11138_13_gram31_run0_eq : (box11138_13_gram30_left.bind (run row11138Orientation.signs 32 0xb394b384b493b4828462b34293428240b39898a793a7a3874286a8648264a863b2438243804384626342934082403240b4a9b39898a786a742869074a964a8649364826470838473a86382438043906286a784a763a460a4a6749764)) = box11138_13_gram31_run0 := by decide +kernel

private def box11138_13_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram31_run0.bind (run row11138Orientation.signs 14 0xb394b384b493b4828462b34293428240b39898a793a7a3874286a864))).map Grid.toRows)
private def box11138_13_gram31_run32 : Option (Grid 12) := box11138_13_gram31_run32Rows.map Grid.ofRows
private theorem box11138_13_gram31_run32_eq : (box11138_13_gram31_run0.bind (run row11138Orientation.signs 14 0xb394b384b493b4828462b34293428240b39898a793a7a3874286a864)) = box11138_13_gram31_run32 := by decide +kernel

private theorem box11138_13_gram31_run : box11138_13_gram30_left.bind (run row11138Orientation.signs 46 0xb394b384b493b4828462b34293428240b39898a793a7a3874286a8648264a863b2438243804384626342934082403240b4a9b39898a786a742869074a964a8649364826470838473a86382438043906286a784a763a460a4a6749764) = box11138_13_gram31_run32 :=
  run_from_eq row11138Orientation.signs 32 14 0xb394b384b493b4828462b34293428240b39898a793a7a3874286a8648264a863b2438243804384626342934082403240b4a9b39898a786a742869074a964a8649364826470838473a86382438043906286a784a763a460a4a6749764 box11138_13_gram31_run0_eq (box11138_13_gram31_run32_eq)

def box11138_13_gram31 : Tree 12 := .close 46 0xb394b384b493b4828462b34293428240b39898a793a7a3874286a8648264a863b2438243804384626342934082403240b4a9b39898a786a742869074a964a8649364826470838473a86382438043906286a784a763a460a4a6749764
private theorem box11138_13_gram31_checked : box11138_13_gram31.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box11138_13_gram31_run (by decide +kernel)

private def box11138_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram30_right.bind (run row11138Orientation.signs 5 0x72644283847382737243))).map Grid.toRows)
private def box11138_13_gram32_run0 : Option (Grid 12) := box11138_13_gram32_run0Rows.map Grid.ofRows
private theorem box11138_13_gram32_run0_eq : (box11138_13_gram30_right.bind (run row11138Orientation.signs 5 0x72644283847382737243)) = box11138_13_gram32_run0 := by decide +kernel

private theorem box11138_13_gram32_run : box11138_13_gram30_right.bind (run row11138Orientation.signs 5 0x72644283847382737243) = box11138_13_gram32_run0 :=
  box11138_13_gram32_run0_eq

def box11138_13_gram32 : Tree 12 := .close 5 0x72644283847382737243
private theorem box11138_13_gram32_checked : box11138_13_gram32.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box11138_13_gram32_run (by decide +kernel)

def box11138_13_gram30 : Tree 12 := .split 13 0x84a78273a863937263424276927472a3324063a49374a0434031 4 7 (-119916201516096) box11138_13_gram31 box11138_13_gram32
private theorem box11138_13_gram30_checked : box11138_13_gram30.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box11138_13_gram30_run box11138_13_gram30_left_eq box11138_13_gram30_right_eq box11138_13_gram31_checked box11138_13_gram32_checked

def box11138_13_gram28 : Tree 12 := .split 4 0xa296a964a6749764 3 4 (47036072955622) box11138_13_gram29 box11138_13_gram30
private theorem box11138_13_gram28_checked : box11138_13_gram28.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram27_left = true :=
  Tree.checkToFrom_split_eq box11138_13_gram28_run box11138_13_gram28_left_eq box11138_13_gram28_right_eq box11138_13_gram29_checked box11138_13_gram30_checked

private def box11138_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram27_right.bind (run row11138Orientation.signs 20 0x327432644273724332102196327672a461a49274a17472642140a197427663a472a4a67491749764))).map Grid.toRows)
private def box11138_13_gram33_run0 : Option (Grid 12) := box11138_13_gram33_run0Rows.map Grid.ofRows
private theorem box11138_13_gram33_run0_eq : (box11138_13_gram27_right.bind (run row11138Orientation.signs 20 0x327432644273724332102196327672a461a49274a17472642140a197427663a472a4a67491749764)) = box11138_13_gram33_run0 := by decide +kernel

private theorem box11138_13_gram33_run : box11138_13_gram27_right.bind (run row11138Orientation.signs 20 0x327432644273724332102196327672a461a49274a17472642140a197427663a472a4a67491749764) = box11138_13_gram33_run0 :=
  box11138_13_gram33_run0_eq

def box11138_13_gram33 : Tree 12 := .close 20 0x327432644273724332102196327672a461a49274a17472642140a197427663a472a4a67491749764
private theorem box11138_13_gram33_checked : box11138_13_gram33.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box11138_13_gram33_run (by decide +kernel)

def box11138_13_gram27 : Tree 12 := .split 1 0x4031 4 7 (-110022447702821) box11138_13_gram28 box11138_13_gram33
private theorem box11138_13_gram27_checked : box11138_13_gram27.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram26_left = true :=
  Tree.checkToFrom_split_eq box11138_13_gram27_run box11138_13_gram27_left_eq box11138_13_gram27_right_eq box11138_13_gram28_checked box11138_13_gram33_checked

private def box11138_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram26_right.bind (run row11138Orientation.signs 5 0x427672a33240a0434031))).map Grid.toRows)
private def box11138_13_gram34_run0 : Option (Grid 12) := box11138_13_gram34_run0Rows.map Grid.ofRows
private theorem box11138_13_gram34_run0_eq : (box11138_13_gram26_right.bind (run row11138Orientation.signs 5 0x427672a33240a0434031)) = box11138_13_gram34_run0 := by decide +kernel

private theorem box11138_13_gram34_run : box11138_13_gram26_right.bind (run row11138Orientation.signs 5 0x427672a33240a0434031) = box11138_13_gram34_run0 :=
  box11138_13_gram34_run0_eq

private def box11138_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram34_run0 0 0 4 7 (-110022447702821) false).map Grid.toRows)
private def box11138_13_gram34_left : Option (Grid 12) := box11138_13_gram34_leftRows.map Grid.ofRows
private theorem box11138_13_gram34_left_eq : splitChild? row11138Orientation.signs box11138_13_gram34_run0 0 0 4 7 (-110022447702821) false = box11138_13_gram34_left := by decide +kernel

private def box11138_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram34_run0 0 0 4 7 (-110022447702821) true).map Grid.toRows)
private def box11138_13_gram34_right : Option (Grid 12) := box11138_13_gram34_rightRows.map Grid.ofRows
private theorem box11138_13_gram34_right_eq : splitChild? row11138Orientation.signs box11138_13_gram34_run0 0 0 4 7 (-110022447702821) true = box11138_13_gram34_right := by decide +kernel

private def box11138_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram34_left.bind (run row11138Orientation.signs 8 0x93a7a964906260a4a674937492749764))).map Grid.toRows)
private def box11138_13_gram35_run0 : Option (Grid 12) := box11138_13_gram35_run0Rows.map Grid.ofRows
private theorem box11138_13_gram35_run0_eq : (box11138_13_gram34_left.bind (run row11138Orientation.signs 8 0x93a7a964906260a4a674937492749764)) = box11138_13_gram35_run0 := by decide +kernel

private theorem box11138_13_gram35_run : box11138_13_gram34_left.bind (run row11138Orientation.signs 8 0x93a7a964906260a4a674937492749764) = box11138_13_gram35_run0 :=
  box11138_13_gram35_run0_eq

private def box11138_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram35_run0 0 0 3 4 (85743634662212) false).map Grid.toRows)
private def box11138_13_gram35_left : Option (Grid 12) := box11138_13_gram35_leftRows.map Grid.ofRows
private theorem box11138_13_gram35_left_eq : splitChild? row11138Orientation.signs box11138_13_gram35_run0 0 0 3 4 (85743634662212) false = box11138_13_gram35_left := by decide +kernel

private def box11138_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram35_run0 0 0 3 4 (85743634662212) true).map Grid.toRows)
private def box11138_13_gram35_right : Option (Grid 12) := box11138_13_gram35_rightRows.map Grid.ofRows
private theorem box11138_13_gram35_right_eq : splitChild? row11138Orientation.signs box11138_13_gram35_run0 0 0 3 4 (85743634662212) true = box11138_13_gram35_right := by decide +kernel

private def box11138_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram35_left.bind (run row11138Orientation.signs 32 0x42b8b497b7838462b342b4908240b39898a7b4938273a863b243b0438462b0629062b052b34263425042b2438240b3984276726472a3b4938273924380439340324084b9b39898a74276726472a3a863904390625062634293403240427660a4907472a384739243a043704240313240))).map Grid.toRows)
private def box11138_13_gram36_run0 : Option (Grid 12) := box11138_13_gram36_run0Rows.map Grid.ofRows
private theorem box11138_13_gram36_run0_eq : (box11138_13_gram35_left.bind (run row11138Orientation.signs 32 0x42b8b497b7838462b342b4908240b39898a7b4938273a863b243b0438462b0629062b052b34263425042b2438240b3984276726472a3b4938273924380439340324084b9b39898a74276726472a3a863904390625062634293403240427660a4907472a384739243a043704240313240)) = box11138_13_gram36_run0 := by decide +kernel

private def box11138_13_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram36_run0.bind (run row11138Orientation.signs 24 0x42b8b497b7838462b342b4908240b39898a7b4938273a863b243b0438462b0629062b052b34263425042b2438240b398))).map Grid.toRows)
private def box11138_13_gram36_run32 : Option (Grid 12) := box11138_13_gram36_run32Rows.map Grid.ofRows
private theorem box11138_13_gram36_run32_eq : (box11138_13_gram36_run0.bind (run row11138Orientation.signs 24 0x42b8b497b7838462b342b4908240b39898a7b4938273a863b243b0438462b0629062b052b34263425042b2438240b398)) = box11138_13_gram36_run32 := by decide +kernel

private theorem box11138_13_gram36_run : box11138_13_gram35_left.bind (run row11138Orientation.signs 56 0x42b8b497b7838462b342b4908240b39898a7b4938273a863b243b0438462b0629062b052b34263425042b2438240b3984276726472a3b4938273924380439340324084b9b39898a74276726472a3a863904390625062634293403240427660a4907472a384739243a043704240313240) = box11138_13_gram36_run32 :=
  run_from_eq row11138Orientation.signs 32 24 0x42b8b497b7838462b342b4908240b39898a7b4938273a863b243b0438462b0629062b052b34263425042b2438240b3984276726472a3b4938273924380439340324084b9b39898a74276726472a3a863904390625062634293403240427660a4907472a384739243a043704240313240 box11138_13_gram36_run0_eq (box11138_13_gram36_run32_eq)

def box11138_13_gram36 : Tree 12 := .close 56 0x42b8b497b7838462b342b4908240b39898a7b4938273a863b243b0438462b0629062b052b34263425042b2438240b3984276726472a3b4938273924380439340324084b9b39898a74276726472a3a863904390625062634293403240427660a4907472a384739243a043704240313240
private theorem box11138_13_gram36_checked : box11138_13_gram36.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram35_left = true :=
  Tree.checkToFrom_close_eq box11138_13_gram36_run (by decide +kernel)

private def box11138_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram35_right.bind (run row11138Orientation.signs 32 0x42b8b497b783b342b4938273b243b342726193403240b39898a7427672a3b493a863b243214390439062634293408240324084b9b39898a786a7427660a49374907472a390a384738273a8639243a043634240313240))).map Grid.toRows)
private def box11138_13_gram37_run0 : Option (Grid 12) := box11138_13_gram37_run0Rows.map Grid.ofRows
private theorem box11138_13_gram37_run0_eq : (box11138_13_gram35_right.bind (run row11138Orientation.signs 32 0x42b8b497b783b342b4938273b243b342726193403240b39898a7427672a3b493a863b243214390439062634293408240324084b9b39898a786a7427660a49374907472a390a384738273a8639243a043634240313240)) = box11138_13_gram37_run0 := by decide +kernel

private def box11138_13_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram37_run0.bind (run row11138Orientation.signs 11 0x42b8b497b783b342b4938273b243b342726193403240))).map Grid.toRows)
private def box11138_13_gram37_run32 : Option (Grid 12) := box11138_13_gram37_run32Rows.map Grid.ofRows
private theorem box11138_13_gram37_run32_eq : (box11138_13_gram37_run0.bind (run row11138Orientation.signs 11 0x42b8b497b783b342b4938273b243b342726193403240)) = box11138_13_gram37_run32 := by decide +kernel

private theorem box11138_13_gram37_run : box11138_13_gram35_right.bind (run row11138Orientation.signs 43 0x42b8b497b783b342b4938273b243b342726193403240b39898a7427672a3b493a863b243214390439062634293408240324084b9b39898a786a7427660a49374907472a390a384738273a8639243a043634240313240) = box11138_13_gram37_run32 :=
  run_from_eq row11138Orientation.signs 32 11 0x42b8b497b783b342b4938273b243b342726193403240b39898a7427672a3b493a863b243214390439062634293408240324084b9b39898a786a7427660a49374907472a390a384738273a8639243a043634240313240 box11138_13_gram37_run0_eq (box11138_13_gram37_run32_eq)

def box11138_13_gram37 : Tree 12 := .close 43 0x42b8b497b783b342b4938273b243b342726193403240b39898a7427672a3b493a863b243214390439062634293408240324084b9b39898a786a7427660a49374907472a390a384738273a8639243a043634240313240
private theorem box11138_13_gram37_checked : box11138_13_gram37.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram35_right = true :=
  Tree.checkToFrom_close_eq box11138_13_gram37_run (by decide +kernel)

def box11138_13_gram35 : Tree 12 := .split 8 0x93a7a964906260a4a674937492749764 3 4 (85743634662212) box11138_13_gram36 box11138_13_gram37
private theorem box11138_13_gram35_checked : box11138_13_gram35.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram34_left = true :=
  Tree.checkToFrom_split_eq box11138_13_gram35_run box11138_13_gram35_left_eq box11138_13_gram35_right_eq box11138_13_gram36_checked box11138_13_gram37_checked

private def box11138_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram34_right.bind (run row11138Orientation.signs 10 0x427672a460a49274726493a29341a2764276a674))).map Grid.toRows)
private def box11138_13_gram38_run0 : Option (Grid 12) := box11138_13_gram38_run0Rows.map Grid.ofRows
private theorem box11138_13_gram38_run0_eq : (box11138_13_gram34_right.bind (run row11138Orientation.signs 10 0x427672a460a49274726493a29341a2764276a674)) = box11138_13_gram38_run0 := by decide +kernel

private theorem box11138_13_gram38_run : box11138_13_gram34_right.bind (run row11138Orientation.signs 10 0x427672a460a49274726493a29341a2764276a674) = box11138_13_gram38_run0 :=
  box11138_13_gram38_run0_eq

private def box11138_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram38_run0 0 0 3 4 (85743634662212) false).map Grid.toRows)
private def box11138_13_gram38_left : Option (Grid 12) := box11138_13_gram38_leftRows.map Grid.ofRows
private theorem box11138_13_gram38_left_eq : splitChild? row11138Orientation.signs box11138_13_gram38_run0 0 0 3 4 (85743634662212) false = box11138_13_gram38_left := by decide +kernel

private def box11138_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram38_run0 0 0 3 4 (85743634662212) true).map Grid.toRows)
private def box11138_13_gram38_right : Option (Grid 12) := box11138_13_gram38_rightRows.map Grid.ofRows
private theorem box11138_13_gram38_right_eq : splitChild? row11138Orientation.signs box11138_13_gram38_run0 0 0 3 4 (85743634662212) true = box11138_13_gram38_right := by decide +kernel

private def box11138_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram38_left.bind (run row11138Orientation.signs 12 0x8743843084a780737043a872704272a48273724340313240))).map Grid.toRows)
private def box11138_13_gram39_run0 : Option (Grid 12) := box11138_13_gram39_run0Rows.map Grid.ofRows
private theorem box11138_13_gram39_run0_eq : (box11138_13_gram38_left.bind (run row11138Orientation.signs 12 0x8743843084a780737043a872704272a48273724340313240)) = box11138_13_gram39_run0 := by decide +kernel

private theorem box11138_13_gram39_run : box11138_13_gram38_left.bind (run row11138Orientation.signs 12 0x8743843084a780737043a872704272a48273724340313240) = box11138_13_gram39_run0 :=
  box11138_13_gram39_run0_eq

def box11138_13_gram39 : Tree 12 := .close 12 0x8743843084a780737043a872704272a48273724340313240
private theorem box11138_13_gram39_checked : box11138_13_gram39.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram38_left = true :=
  Tree.checkToFrom_close_eq box11138_13_gram39_run (by decide +kernel)

private def box11138_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram38_right.bind (run row11138Orientation.signs 32 0x60a4827365a254a250a2a37290626342a042a6328432a964a26472648273427660a49274726472a36342324086a784a7427672a49074a863a0439062634240313240))).map Grid.toRows)
private def box11138_13_gram40_run0 : Option (Grid 12) := box11138_13_gram40_run0Rows.map Grid.ofRows
private theorem box11138_13_gram40_run0_eq : (box11138_13_gram38_right.bind (run row11138Orientation.signs 32 0x60a4827365a254a250a2a37290626342a042a6328432a964a26472648273427660a49274726472a36342324086a784a7427672a49074a863a0439062634240313240)) = box11138_13_gram40_run0 := by decide +kernel

private def box11138_13_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram40_run0.bind (run row11138Orientation.signs 1 0x60a4))).map Grid.toRows)
private def box11138_13_gram40_run32 : Option (Grid 12) := box11138_13_gram40_run32Rows.map Grid.ofRows
private theorem box11138_13_gram40_run32_eq : (box11138_13_gram40_run0.bind (run row11138Orientation.signs 1 0x60a4)) = box11138_13_gram40_run32 := by decide +kernel

private theorem box11138_13_gram40_run : box11138_13_gram38_right.bind (run row11138Orientation.signs 33 0x60a4827365a254a250a2a37290626342a042a6328432a964a26472648273427660a49274726472a36342324086a784a7427672a49074a863a0439062634240313240) = box11138_13_gram40_run32 :=
  run_from_eq row11138Orientation.signs 32 1 0x60a4827365a254a250a2a37290626342a042a6328432a964a26472648273427660a49274726472a36342324086a784a7427672a49074a863a0439062634240313240 box11138_13_gram40_run0_eq (box11138_13_gram40_run32_eq)

private def box11138_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram40_run32 0 0 4 7 (-100128693889546) false).map Grid.toRows)
private def box11138_13_gram40_left : Option (Grid 12) := box11138_13_gram40_leftRows.map Grid.ofRows
private theorem box11138_13_gram40_left_eq : splitChild? row11138Orientation.signs box11138_13_gram40_run32 0 0 4 7 (-100128693889546) false = box11138_13_gram40_left := by decide +kernel

private def box11138_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_13_gram40_run32 0 0 4 7 (-100128693889546) true).map Grid.toRows)
private def box11138_13_gram40_right : Option (Grid 12) := box11138_13_gram40_rightRows.map Grid.ofRows
private theorem box11138_13_gram40_right_eq : splitChild? row11138Orientation.signs box11138_13_gram40_run32 0 0 4 7 (-100128693889546) true = box11138_13_gram40_right := by decide +kernel

private def box11138_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram40_left.bind (run row11138Orientation.signs 32 0x73b8b794b394b493b482b34293408240324084b9b39898a793a7427682b5a96472a3b4938073a863b243a37284629062704285409340824084b9b4a9b39898a786a793a75086a27660a4a974a67492749074976472648073a8729062704293408240))).map Grid.toRows)
private def box11138_13_gram41_run0 : Option (Grid 12) := box11138_13_gram41_run0Rows.map Grid.ofRows
private theorem box11138_13_gram41_run0_eq : (box11138_13_gram40_left.bind (run row11138Orientation.signs 32 0x73b8b794b394b493b482b34293408240324084b9b39898a793a7427682b5a96472a3b4938073a863b243a37284629062704285409340824084b9b4a9b39898a786a793a75086a27660a4a974a67492749074976472648073a8729062704293408240)) = box11138_13_gram41_run0 := by decide +kernel

private def box11138_13_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram41_run0.bind (run row11138Orientation.signs 17 0x73b8b794b394b493b482b34293408240324084b9b39898a793a7427682b5a96472a3))).map Grid.toRows)
private def box11138_13_gram41_run32 : Option (Grid 12) := box11138_13_gram41_run32Rows.map Grid.ofRows
private theorem box11138_13_gram41_run32_eq : (box11138_13_gram41_run0.bind (run row11138Orientation.signs 17 0x73b8b794b394b493b482b34293408240324084b9b39898a793a7427682b5a96472a3)) = box11138_13_gram41_run32 := by decide +kernel

private theorem box11138_13_gram41_run : box11138_13_gram40_left.bind (run row11138Orientation.signs 49 0x73b8b794b394b493b482b34293408240324084b9b39898a793a7427682b5a96472a3b4938073a863b243a37284629062704285409340824084b9b4a9b39898a786a793a75086a27660a4a974a67492749074976472648073a8729062704293408240) = box11138_13_gram41_run32 :=
  run_from_eq row11138Orientation.signs 32 17 0x73b8b794b394b493b482b34293408240324084b9b39898a793a7427682b5a96472a3b4938073a863b243a37284629062704285409340824084b9b4a9b39898a786a793a75086a27660a4a974a67492749074976472648073a8729062704293408240 box11138_13_gram41_run0_eq (box11138_13_gram41_run32_eq)

def box11138_13_gram41 : Tree 12 := .close 49 0x73b8b794b394b493b482b34293408240324084b9b39898a793a7427682b5a96472a3b4938073a863b243a37284629062704285409340824084b9b4a9b39898a786a793a75086a27660a4a974a67492749074976472648073a8729062704293408240
private theorem box11138_13_gram41_checked : box11138_13_gram41.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram40_left = true :=
  Tree.checkToFrom_close_eq box11138_13_gram41_run (by decide +kernel)

private def box11138_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram40_right.bind (run row11138Orientation.signs 2 0xa065a674))).map Grid.toRows)
private def box11138_13_gram42_run0 : Option (Grid 12) := box11138_13_gram42_run0Rows.map Grid.ofRows
private theorem box11138_13_gram42_run0_eq : (box11138_13_gram40_right.bind (run row11138Orientation.signs 2 0xa065a674)) = box11138_13_gram42_run0 := by decide +kernel

private theorem box11138_13_gram42_run : box11138_13_gram40_right.bind (run row11138Orientation.signs 2 0xa065a674) = box11138_13_gram42_run0 :=
  box11138_13_gram42_run0_eq

def box11138_13_gram42 : Tree 12 := .close 2 0xa065a674
private theorem box11138_13_gram42_checked : box11138_13_gram42.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram40_right = true :=
  Tree.checkToFrom_close_eq box11138_13_gram42_run (by decide +kernel)

def box11138_13_gram40 : Tree 12 := .split 33 0x60a4827365a254a250a2a37290626342a042a6328432a964a26472648273427660a49274726472a36342324086a784a7427672a49074a863a0439062634240313240 4 7 (-100128693889546) box11138_13_gram41 box11138_13_gram42
private theorem box11138_13_gram40_checked : box11138_13_gram40.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram38_right = true :=
  Tree.checkToFrom_split_eq box11138_13_gram40_run box11138_13_gram40_left_eq box11138_13_gram40_right_eq box11138_13_gram41_checked box11138_13_gram42_checked

def box11138_13_gram38 : Tree 12 := .split 10 0x427672a460a49274726493a29341a2764276a674 3 4 (85743634662212) box11138_13_gram39 box11138_13_gram40
private theorem box11138_13_gram38_checked : box11138_13_gram38.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram34_right = true :=
  Tree.checkToFrom_split_eq box11138_13_gram38_run box11138_13_gram38_left_eq box11138_13_gram38_right_eq box11138_13_gram39_checked box11138_13_gram40_checked

def box11138_13_gram34 : Tree 12 := .split 5 0x427672a33240a0434031 4 7 (-110022447702821) box11138_13_gram35 box11138_13_gram38
private theorem box11138_13_gram34_checked : box11138_13_gram34.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram26_right = true :=
  Tree.checkToFrom_split_eq box11138_13_gram34_run box11138_13_gram34_left_eq box11138_13_gram34_right_eq box11138_13_gram35_checked box11138_13_gram38_checked

def box11138_13_gram26 : Tree 12 := .split 0 0x0 3 4 (66389853808917) box11138_13_gram27 box11138_13_gram34
private theorem box11138_13_gram26_checked : box11138_13_gram26.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box11138_13_gram26_run box11138_13_gram26_left_eq box11138_13_gram26_right_eq box11138_13_gram27_checked box11138_13_gram34_checked

private def box11138_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram25_right.bind (run row11138Orientation.signs 2 0xa065a674))).map Grid.toRows)
private def box11138_13_gram43_run0 : Option (Grid 12) := box11138_13_gram43_run0Rows.map Grid.ofRows
private theorem box11138_13_gram43_run0_eq : (box11138_13_gram25_right.bind (run row11138Orientation.signs 2 0xa065a674)) = box11138_13_gram43_run0 := by decide +kernel

private theorem box11138_13_gram43_run : box11138_13_gram25_right.bind (run row11138Orientation.signs 2 0xa065a674) = box11138_13_gram43_run0 :=
  box11138_13_gram43_run0_eq

def box11138_13_gram43 : Tree 12 := .close 2 0xa065a674
private theorem box11138_13_gram43_checked : box11138_13_gram43.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box11138_13_gram43_run (by decide +kernel)

def box11138_13_gram25 : Tree 12 := .split 1 0x3210 4 7 (-90234940076270) box11138_13_gram26 box11138_13_gram43
private theorem box11138_13_gram25_checked : box11138_13_gram25.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box11138_13_gram25_run box11138_13_gram25_left_eq box11138_13_gram25_right_eq box11138_13_gram26_checked box11138_13_gram43_checked

private def box11138_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_13_gram24_right.bind (run row11138Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11138_13_gram44_run0 : Option (Grid 12) := box11138_13_gram44_run0Rows.map Grid.ofRows
private theorem box11138_13_gram44_run0_eq : (box11138_13_gram24_right.bind (run row11138Orientation.signs 1 0x3041)) = box11138_13_gram44_run0 := by decide +kernel

private theorem box11138_13_gram44_run : box11138_13_gram24_right.bind (run row11138Orientation.signs 1 0x3041) = box11138_13_gram44_run0 :=
  box11138_13_gram44_run0_eq

def box11138_13_gram44 : Tree 12 := .close 1 0x3041
private theorem box11138_13_gram44_checked : box11138_13_gram44.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box11138_13_gram44_run (by decide +kernel)

def box11138_13_gram24 : Tree 12 := .split 0 0x0 3 4 (105097415515507) box11138_13_gram25 box11138_13_gram44
private theorem box11138_13_gram24_checked : box11138_13_gram24.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box11138_13_gram24_run box11138_13_gram24_left_eq box11138_13_gram24_right_eq box11138_13_gram25_checked box11138_13_gram44_checked

def box11138_13_gram0 : Tree 12 := .split 2 0xa0427261 4 7 (-129809955329371) box11138_13_gram1 box11138_13_gram24
private theorem box11138_13_gram0_checked : box11138_13_gram0.checkToFrom row11138Orientation.signs (fun _ => false) box11138_13_start = true :=
  Tree.checkToFrom_split_eq box11138_13_gram0_run box11138_13_gram0_left_eq box11138_13_gram0_right_eq box11138_13_gram1_checked box11138_13_gram24_checked

def box11138_13 : CoherenceTree 12 := .box box11138_13_gram0

theorem box11138_13_checked : box11138_13.withAngles row11138Pattern row11138Orientation.signs row11138Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11138Pattern) (s := row11138Orientation.signs) (cuts := row11138Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box11138_13_gram0)
    box11138_13_start_eq box11138_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

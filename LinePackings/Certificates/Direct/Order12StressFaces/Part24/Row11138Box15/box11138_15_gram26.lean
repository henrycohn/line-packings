module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box15.Bounds

/-! # Gram checks for row 11138 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11138_15_gram26_run : box11138_15_gram0_right.bind (run row11138Orientation.signs 0 0x0) = box11138_15_gram0_right :=
  run_from_zero row11138Orientation.signs 0 box11138_15_gram0_right

private def box11138_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram0_right 0 0 3 4 (105118430348348) false).map Grid.toRows)
private def box11138_15_gram26_left : Option (Grid 12) := box11138_15_gram26_leftRows.map Grid.ofRows
private theorem box11138_15_gram26_left_eq : splitChild? row11138Orientation.signs box11138_15_gram0_right 0 0 3 4 (105118430348348) false = box11138_15_gram26_left := by decide +kernel

private def box11138_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram0_right 0 0 3 4 (105118430348348) true).map Grid.toRows)
private def box11138_15_gram26_right : Option (Grid 12) := box11138_15_gram26_rightRows.map Grid.ofRows
private theorem box11138_15_gram26_right_eq : splitChild? row11138Orientation.signs box11138_15_gram0_right 0 0 3 4 (105118430348348) true = box11138_15_gram26_right := by decide +kernel

private def box11138_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram26_left.bind (run row11138Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11138_15_gram27_run0 : Option (Grid 12) := box11138_15_gram27_run0Rows.map Grid.ofRows
private theorem box11138_15_gram27_run0_eq : (box11138_15_gram26_left.bind (run row11138Orientation.signs 1 0x3210)) = box11138_15_gram27_run0 := by decide +kernel

private theorem box11138_15_gram27_run : box11138_15_gram26_left.bind (run row11138Orientation.signs 1 0x3210) = box11138_15_gram27_run0 :=
  box11138_15_gram27_run0_eq

private def box11138_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram27_run0 0 0 4 7 (-95511047994403) false).map Grid.toRows)
private def box11138_15_gram27_left : Option (Grid 12) := box11138_15_gram27_leftRows.map Grid.ofRows
private theorem box11138_15_gram27_left_eq : splitChild? row11138Orientation.signs box11138_15_gram27_run0 0 0 4 7 (-95511047994403) false = box11138_15_gram27_left := by decide +kernel

private def box11138_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram27_run0 0 0 4 7 (-95511047994403) true).map Grid.toRows)
private def box11138_15_gram27_right : Option (Grid 12) := box11138_15_gram27_rightRows.map Grid.ofRows
private theorem box11138_15_gram27_right_eq : splitChild? row11138Orientation.signs box11138_15_gram27_run0 0 0 4 7 (-95511047994403) true = box11138_15_gram27_right := by decide +kernel

private theorem box11138_15_gram28_run : box11138_15_gram27_left.bind (run row11138Orientation.signs 0 0x0) = box11138_15_gram27_left :=
  run_from_zero row11138Orientation.signs 0 box11138_15_gram27_left

private def box11138_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram27_left 0 0 3 4 (67497401150975) false).map Grid.toRows)
private def box11138_15_gram28_left : Option (Grid 12) := box11138_15_gram28_leftRows.map Grid.ofRows
private theorem box11138_15_gram28_left_eq : splitChild? row11138Orientation.signs box11138_15_gram27_left 0 0 3 4 (67497401150975) false = box11138_15_gram28_left := by decide +kernel

private def box11138_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram27_left 0 0 3 4 (67497401150975) true).map Grid.toRows)
private def box11138_15_gram28_right : Option (Grid 12) := box11138_15_gram28_rightRows.map Grid.ofRows
private theorem box11138_15_gram28_right_eq : splitChild? row11138Orientation.signs box11138_15_gram27_left 0 0 3 4 (67497401150975) true = box11138_15_gram28_right := by decide +kernel

private theorem box11138_15_gram29_run : box11138_15_gram28_left.bind (run row11138Orientation.signs 0 0x0) = box11138_15_gram28_left :=
  run_from_zero row11138Orientation.signs 0 box11138_15_gram28_left

private def box11138_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram28_left 0 0 4 7 (-114542349603576) false).map Grid.toRows)
private def box11138_15_gram29_left : Option (Grid 12) := box11138_15_gram29_leftRows.map Grid.ofRows
private theorem box11138_15_gram29_left_eq : splitChild? row11138Orientation.signs box11138_15_gram28_left 0 0 4 7 (-114542349603576) false = box11138_15_gram29_left := by decide +kernel

private def box11138_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram28_left 0 0 4 7 (-114542349603576) true).map Grid.toRows)
private def box11138_15_gram29_right : Option (Grid 12) := box11138_15_gram29_rightRows.map Grid.ofRows
private theorem box11138_15_gram29_right_eq : splitChild? row11138Orientation.signs box11138_15_gram28_left 0 0 4 7 (-114542349603576) true = box11138_15_gram29_right := by decide +kernel

private def box11138_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram29_left.bind (run row11138Orientation.signs 2 0xa964a674))).map Grid.toRows)
private def box11138_15_gram30_run0 : Option (Grid 12) := box11138_15_gram30_run0Rows.map Grid.ofRows
private theorem box11138_15_gram30_run0_eq : (box11138_15_gram29_left.bind (run row11138Orientation.signs 2 0xa964a674)) = box11138_15_gram30_run0 := by decide +kernel

private theorem box11138_15_gram30_run : box11138_15_gram29_left.bind (run row11138Orientation.signs 2 0xa964a674) = box11138_15_gram30_run0 :=
  box11138_15_gram30_run0_eq

private def box11138_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram30_run0 0 0 3 4 (48686886552288) false).map Grid.toRows)
private def box11138_15_gram30_left : Option (Grid 12) := box11138_15_gram30_leftRows.map Grid.ofRows
private theorem box11138_15_gram30_left_eq : splitChild? row11138Orientation.signs box11138_15_gram30_run0 0 0 3 4 (48686886552288) false = box11138_15_gram30_left := by decide +kernel

private def box11138_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram30_run0 0 0 3 4 (48686886552288) true).map Grid.toRows)
private def box11138_15_gram30_right : Option (Grid 12) := box11138_15_gram30_rightRows.map Grid.ofRows
private theorem box11138_15_gram30_right_eq : splitChild? row11138Orientation.signs box11138_15_gram30_run0 0 0 3 4 (48686886552288) true = box11138_15_gram30_right := by decide +kernel

private def box11138_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram30_left.bind (run row11138Orientation.signs 6 0x936432106374214063a44031))).map Grid.toRows)
private def box11138_15_gram31_run0 : Option (Grid 12) := box11138_15_gram31_run0Rows.map Grid.ofRows
private theorem box11138_15_gram31_run0_eq : (box11138_15_gram30_left.bind (run row11138Orientation.signs 6 0x936432106374214063a44031)) = box11138_15_gram31_run0 := by decide +kernel

private theorem box11138_15_gram31_run : box11138_15_gram30_left.bind (run row11138Orientation.signs 6 0x936432106374214063a44031) = box11138_15_gram31_run0 :=
  box11138_15_gram31_run0_eq

private def box11138_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram31_run0 0 0 4 7 (-124058000408162) false).map Grid.toRows)
private def box11138_15_gram31_left : Option (Grid 12) := box11138_15_gram31_leftRows.map Grid.ofRows
private theorem box11138_15_gram31_left_eq : splitChild? row11138Orientation.signs box11138_15_gram31_run0 0 0 4 7 (-124058000408162) false = box11138_15_gram31_left := by decide +kernel

private def box11138_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram31_run0 0 0 4 7 (-124058000408162) true).map Grid.toRows)
private def box11138_15_gram31_right : Option (Grid 12) := box11138_15_gram31_rightRows.map Grid.ofRows
private theorem box11138_15_gram31_right_eq : splitChild? row11138Orientation.signs box11138_15_gram31_run0 0 0 4 7 (-124058000408162) true = box11138_15_gram31_right := by decide +kernel

private def box11138_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram31_left.bind (run row11138Orientation.signs 25 0x42b8b2a5ba93b493b243a24382433210b384b49384738273213032a9b39884a7a397a296a9649873a8636394a67493749764))).map Grid.toRows)
private def box11138_15_gram32_run0 : Option (Grid 12) := box11138_15_gram32_run0Rows.map Grid.ofRows
private theorem box11138_15_gram32_run0_eq : (box11138_15_gram31_left.bind (run row11138Orientation.signs 25 0x42b8b2a5ba93b493b243a24382433210b384b49384738273213032a9b39884a7a397a296a9649873a8636394a67493749764)) = box11138_15_gram32_run0 := by decide +kernel

private theorem box11138_15_gram32_run : box11138_15_gram31_left.bind (run row11138Orientation.signs 25 0x42b8b2a5ba93b493b243a24382433210b384b49384738273213032a9b39884a7a397a296a9649873a8636394a67493749764) = box11138_15_gram32_run0 :=
  box11138_15_gram32_run0_eq

def box11138_15_gram32 : Tree 12 := .close 25 0x42b8b2a5ba93b493b243a24382433210b384b49384738273213032a9b39884a7a397a296a9649873a8636394a67493749764
private theorem box11138_15_gram32_checked : box11138_15_gram32.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box11138_15_gram32_run (by decide +kernel)

private def box11138_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram31_right.bind (run row11138Orientation.signs 18 0x724343212130321042763274726472437261213032a9a397a296427672a4a67493749764))).map Grid.toRows)
private def box11138_15_gram33_run0 : Option (Grid 12) := box11138_15_gram33_run0Rows.map Grid.ofRows
private theorem box11138_15_gram33_run0_eq : (box11138_15_gram31_right.bind (run row11138Orientation.signs 18 0x724343212130321042763274726472437261213032a9a397a296427672a4a67493749764)) = box11138_15_gram33_run0 := by decide +kernel

private theorem box11138_15_gram33_run : box11138_15_gram31_right.bind (run row11138Orientation.signs 18 0x724343212130321042763274726472437261213032a9a397a296427672a4a67493749764) = box11138_15_gram33_run0 :=
  box11138_15_gram33_run0_eq

def box11138_15_gram33 : Tree 12 := .close 18 0x724343212130321042763274726472437261213032a9a397a296427672a4a67493749764
private theorem box11138_15_gram33_checked : box11138_15_gram33.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box11138_15_gram33_run (by decide +kernel)

def box11138_15_gram31 : Tree 12 := .split 6 0x936432106374214063a44031 4 7 (-124058000408162) box11138_15_gram32 box11138_15_gram33
private theorem box11138_15_gram31_checked : box11138_15_gram31.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box11138_15_gram31_run box11138_15_gram31_left_eq box11138_15_gram31_right_eq box11138_15_gram32_checked box11138_15_gram33_checked

private def box11138_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram30_right.bind (run row11138Orientation.signs 12 0x82738043634284a74276b25472a3a86363423240a0434031))).map Grid.toRows)
private def box11138_15_gram34_run0 : Option (Grid 12) := box11138_15_gram34_run0Rows.map Grid.ofRows
private theorem box11138_15_gram34_run0_eq : (box11138_15_gram30_right.bind (run row11138Orientation.signs 12 0x82738043634284a74276b25472a3a86363423240a0434031)) = box11138_15_gram34_run0 := by decide +kernel

private theorem box11138_15_gram34_run : box11138_15_gram30_right.bind (run row11138Orientation.signs 12 0x82738043634284a74276b25472a3a86363423240a0434031) = box11138_15_gram34_run0 :=
  box11138_15_gram34_run0_eq

private def box11138_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram34_run0 0 0 4 7 (-124058000408162) false).map Grid.toRows)
private def box11138_15_gram34_left : Option (Grid 12) := box11138_15_gram34_leftRows.map Grid.ofRows
private theorem box11138_15_gram34_left_eq : splitChild? row11138Orientation.signs box11138_15_gram34_run0 0 0 4 7 (-124058000408162) false = box11138_15_gram34_left := by decide +kernel

private def box11138_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram34_run0 0 0 4 7 (-124058000408162) true).map Grid.toRows)
private def box11138_15_gram34_right : Option (Grid 12) := box11138_15_gram34_rightRows.map Grid.ofRows
private theorem box11138_15_gram34_right_eq : splitChild? row11138Orientation.signs box11138_15_gram34_run0 0 0 4 7 (-124058000408162) true = box11138_15_gram34_right := by decide +kernel

private def box11138_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram34_left.bind (run row11138Orientation.signs 22 0xb043b398b0838043934084b9b4a9b39898a793a7a964a8639062506263a460a4a67493749274976472648473))).map Grid.toRows)
private def box11138_15_gram35_run0 : Option (Grid 12) := box11138_15_gram35_run0Rows.map Grid.ofRows
private theorem box11138_15_gram35_run0_eq : (box11138_15_gram34_left.bind (run row11138Orientation.signs 22 0xb043b398b0838043934084b9b4a9b39898a793a7a964a8639062506263a460a4a67493749274976472648473)) = box11138_15_gram35_run0 := by decide +kernel

private theorem box11138_15_gram35_run : box11138_15_gram34_left.bind (run row11138Orientation.signs 22 0xb043b398b0838043934084b9b4a9b39898a793a7a964a8639062506263a460a4a67493749274976472648473) = box11138_15_gram35_run0 :=
  box11138_15_gram35_run0_eq

private def box11138_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram35_run0 0 0 3 4 (58092143851631) false).map Grid.toRows)
private def box11138_15_gram35_left : Option (Grid 12) := box11138_15_gram35_leftRows.map Grid.ofRows
private theorem box11138_15_gram35_left_eq : splitChild? row11138Orientation.signs box11138_15_gram35_run0 0 0 3 4 (58092143851631) false = box11138_15_gram35_left := by decide +kernel

private def box11138_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram35_run0 0 0 3 4 (58092143851631) true).map Grid.toRows)
private def box11138_15_gram35_right : Option (Grid 12) := box11138_15_gram35_rightRows.map Grid.ofRows
private theorem box11138_15_gram35_right_eq : splitChild? row11138Orientation.signs box11138_15_gram35_run0 0 0 3 4 (58092143851631) true = box11138_15_gram35_right := by decide +kernel

private def box11138_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram35_left.bind (run row11138Orientation.signs 10 0x2084826480438462824084208264847380434031))).map Grid.toRows)
private def box11138_15_gram36_run0 : Option (Grid 12) := box11138_15_gram36_run0Rows.map Grid.ofRows
private theorem box11138_15_gram36_run0_eq : (box11138_15_gram35_left.bind (run row11138Orientation.signs 10 0x2084826480438462824084208264847380434031)) = box11138_15_gram36_run0 := by decide +kernel

private theorem box11138_15_gram36_run : box11138_15_gram35_left.bind (run row11138Orientation.signs 10 0x2084826480438462824084208264847380434031) = box11138_15_gram36_run0 :=
  box11138_15_gram36_run0_eq

def box11138_15_gram36 : Tree 12 := .close 10 0x2084826480438462824084208264847380434031
private theorem box11138_15_gram36_checked : box11138_15_gram36.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box11138_15_gram36_run (by decide +kernel)

private def box11138_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram35_right.bind (run row11138Orientation.signs 32 0x42b3b493b483b243b482b342b49093408240324084b982b992b8b398b09898a793a7a38742869074a864b49370838273b2438243804384629062b052504293408240324084b9b39898a786a760a4937484738273a863b2439243a04390438043634240313240))).map Grid.toRows)
private def box11138_15_gram37_run0 : Option (Grid 12) := box11138_15_gram37_run0Rows.map Grid.ofRows
private theorem box11138_15_gram37_run0_eq : (box11138_15_gram35_right.bind (run row11138Orientation.signs 32 0x42b3b493b483b243b482b342b49093408240324084b982b992b8b398b09898a793a7a38742869074a864b49370838273b2438243804384629062b052504293408240324084b9b39898a786a760a4937484738273a863b2439243a04390438043634240313240)) = box11138_15_gram37_run0 := by decide +kernel

private def box11138_15_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram37_run0.bind (run row11138Orientation.signs 19 0x42b3b493b483b243b482b342b49093408240324084b982b992b8b398b09898a793a7a3874286))).map Grid.toRows)
private def box11138_15_gram37_run32 : Option (Grid 12) := box11138_15_gram37_run32Rows.map Grid.ofRows
private theorem box11138_15_gram37_run32_eq : (box11138_15_gram37_run0.bind (run row11138Orientation.signs 19 0x42b3b493b483b243b482b342b49093408240324084b982b992b8b398b09898a793a7a3874286)) = box11138_15_gram37_run32 := by decide +kernel

private theorem box11138_15_gram37_run : box11138_15_gram35_right.bind (run row11138Orientation.signs 51 0x42b3b493b483b243b482b342b49093408240324084b982b992b8b398b09898a793a7a38742869074a864b49370838273b2438243804384629062b052504293408240324084b9b39898a786a760a4937484738273a863b2439243a04390438043634240313240) = box11138_15_gram37_run32 :=
  run_from_eq row11138Orientation.signs 32 19 0x42b3b493b483b243b482b342b49093408240324084b982b992b8b398b09898a793a7a38742869074a864b49370838273b2438243804384629062b052504293408240324084b9b39898a786a760a4937484738273a863b2439243a04390438043634240313240 box11138_15_gram37_run0_eq (box11138_15_gram37_run32_eq)

def box11138_15_gram37 : Tree 12 := .close 51 0x42b3b493b483b243b482b342b49093408240324084b982b992b8b398b09898a793a7a38742869074a864b49370838273b2438243804384629062b052504293408240324084b9b39898a786a760a4937484738273a863b2439243a04390438043634240313240
private theorem box11138_15_gram37_checked : box11138_15_gram37.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram35_right = true :=
  Tree.checkToFrom_close_eq box11138_15_gram37_run (by decide +kernel)

def box11138_15_gram35 : Tree 12 := .split 22 0xb043b398b0838043934084b9b4a9b39898a793a7a964a8639062506263a460a4a67493749274976472648473 3 4 (58092143851631) box11138_15_gram36 box11138_15_gram37
private theorem box11138_15_gram35_checked : box11138_15_gram35.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram34_left = true :=
  Tree.checkToFrom_split_eq box11138_15_gram35_run box11138_15_gram35_left_eq box11138_15_gram35_right_eq box11138_15_gram36_checked box11138_15_gram37_checked

private def box11138_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram34_right.bind (run row11138Orientation.signs 21 0x42b8b2a8b49898a7a2964286ba64a964a86482648243a87284328240324086a7a6749764826472648473))).map Grid.toRows)
private def box11138_15_gram38_run0 : Option (Grid 12) := box11138_15_gram38_run0Rows.map Grid.ofRows
private theorem box11138_15_gram38_run0_eq : (box11138_15_gram34_right.bind (run row11138Orientation.signs 21 0x42b8b2a8b49898a7a2964286ba64a964a86482648243a87284328240324086a7a6749764826472648473)) = box11138_15_gram38_run0 := by decide +kernel

private theorem box11138_15_gram38_run : box11138_15_gram34_right.bind (run row11138Orientation.signs 21 0x42b8b2a8b49898a7a2964286ba64a964a86482648243a87284328240324086a7a6749764826472648473) = box11138_15_gram38_run0 :=
  box11138_15_gram38_run0_eq

def box11138_15_gram38 : Tree 12 := .close 21 0x42b8b2a8b49898a7a2964286ba64a964a86482648243a87284328240324086a7a6749764826472648473
private theorem box11138_15_gram38_checked : box11138_15_gram38.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram34_right = true :=
  Tree.checkToFrom_close_eq box11138_15_gram38_run (by decide +kernel)

def box11138_15_gram34 : Tree 12 := .split 12 0x82738043634284a74276b25472a3a86363423240a0434031 4 7 (-124058000408162) box11138_15_gram35 box11138_15_gram38
private theorem box11138_15_gram34_checked : box11138_15_gram34.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram30_right = true :=
  Tree.checkToFrom_split_eq box11138_15_gram34_run box11138_15_gram34_left_eq box11138_15_gram34_right_eq box11138_15_gram35_checked box11138_15_gram38_checked

def box11138_15_gram30 : Tree 12 := .split 2 0xa964a674 3 4 (48686886552288) box11138_15_gram31 box11138_15_gram34
private theorem box11138_15_gram30_checked : box11138_15_gram30.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram29_left = true :=
  Tree.checkToFrom_split_eq box11138_15_gram30_run box11138_15_gram30_left_eq box11138_15_gram30_right_eq box11138_15_gram31_checked box11138_15_gram34_checked

private def box11138_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram29_right.bind (run row11138Orientation.signs 12 0x72a4427672a47264427672a4427672a4427672a4427672a4))).map Grid.toRows)
private def box11138_15_gram39_run0 : Option (Grid 12) := box11138_15_gram39_run0Rows.map Grid.ofRows
private theorem box11138_15_gram39_run0_eq : (box11138_15_gram29_right.bind (run row11138Orientation.signs 12 0x72a4427672a47264427672a4427672a4427672a4427672a4)) = box11138_15_gram39_run0 := by decide +kernel

private theorem box11138_15_gram39_run : box11138_15_gram29_right.bind (run row11138Orientation.signs 12 0x72a4427672a47264427672a4427672a4427672a4427672a4) = box11138_15_gram39_run0 :=
  box11138_15_gram39_run0_eq

private def box11138_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram39_run0 0 0 3 4 (48686886552288) false).map Grid.toRows)
private def box11138_15_gram39_left : Option (Grid 12) := box11138_15_gram39_leftRows.map Grid.ofRows
private theorem box11138_15_gram39_left_eq : splitChild? row11138Orientation.signs box11138_15_gram39_run0 0 0 3 4 (48686886552288) false = box11138_15_gram39_left := by decide +kernel

private def box11138_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram39_run0 0 0 3 4 (48686886552288) true).map Grid.toRows)
private def box11138_15_gram39_right : Option (Grid 12) := box11138_15_gram39_rightRows.map Grid.ofRows
private theorem box11138_15_gram39_right_eq : splitChild? row11138Orientation.signs box11138_15_gram39_run0 0 0 3 4 (48686886552288) true = box11138_15_gram39_right := by decide +kernel

private def box11138_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram39_left.bind (run row11138Orientation.signs 2 0x31203274))).map Grid.toRows)
private def box11138_15_gram40_run0 : Option (Grid 12) := box11138_15_gram40_run0Rows.map Grid.ofRows
private theorem box11138_15_gram40_run0_eq : (box11138_15_gram39_left.bind (run row11138Orientation.signs 2 0x31203274)) = box11138_15_gram40_run0 := by decide +kernel

private theorem box11138_15_gram40_run : box11138_15_gram39_left.bind (run row11138Orientation.signs 2 0x31203274) = box11138_15_gram40_run0 :=
  box11138_15_gram40_run0_eq

def box11138_15_gram40 : Tree 12 := .close 2 0x31203274
private theorem box11138_15_gram40_checked : box11138_15_gram40.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram39_left = true :=
  Tree.checkToFrom_close_eq box11138_15_gram40_run (by decide +kernel)

private def box11138_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram39_right.bind (run row11138Orientation.signs 6 0x307440a3a073704370424031))).map Grid.toRows)
private def box11138_15_gram41_run0 : Option (Grid 12) := box11138_15_gram41_run0Rows.map Grid.ofRows
private theorem box11138_15_gram41_run0_eq : (box11138_15_gram39_right.bind (run row11138Orientation.signs 6 0x307440a3a073704370424031)) = box11138_15_gram41_run0 := by decide +kernel

private theorem box11138_15_gram41_run : box11138_15_gram39_right.bind (run row11138Orientation.signs 6 0x307440a3a073704370424031) = box11138_15_gram41_run0 :=
  box11138_15_gram41_run0_eq

def box11138_15_gram41 : Tree 12 := .close 6 0x307440a3a073704370424031
private theorem box11138_15_gram41_checked : box11138_15_gram41.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram39_right = true :=
  Tree.checkToFrom_close_eq box11138_15_gram41_run (by decide +kernel)

def box11138_15_gram39 : Tree 12 := .split 12 0x72a4427672a47264427672a4427672a4427672a4427672a4 3 4 (48686886552288) box11138_15_gram40 box11138_15_gram41
private theorem box11138_15_gram39_checked : box11138_15_gram39.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram29_right = true :=
  Tree.checkToFrom_split_eq box11138_15_gram39_run box11138_15_gram39_left_eq box11138_15_gram39_right_eq box11138_15_gram40_checked box11138_15_gram41_checked

def box11138_15_gram29 : Tree 12 := .split 0 0x0 4 7 (-114542349603576) box11138_15_gram30 box11138_15_gram39
private theorem box11138_15_gram29_checked : box11138_15_gram29.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box11138_15_gram29_run box11138_15_gram29_left_eq box11138_15_gram29_right_eq box11138_15_gram30_checked box11138_15_gram39_checked

private def box11138_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram28_right.bind (run row11138Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11138_15_gram42_run0 : Option (Grid 12) := box11138_15_gram42_run0Rows.map Grid.ofRows
private theorem box11138_15_gram42_run0_eq : (box11138_15_gram28_right.bind (run row11138Orientation.signs 1 0x4031)) = box11138_15_gram42_run0 := by decide +kernel

private theorem box11138_15_gram42_run : box11138_15_gram28_right.bind (run row11138Orientation.signs 1 0x4031) = box11138_15_gram42_run0 :=
  box11138_15_gram42_run0_eq

private def box11138_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram42_run0 0 0 4 7 (-114542349603576) false).map Grid.toRows)
private def box11138_15_gram42_left : Option (Grid 12) := box11138_15_gram42_leftRows.map Grid.ofRows
private theorem box11138_15_gram42_left_eq : splitChild? row11138Orientation.signs box11138_15_gram42_run0 0 0 4 7 (-114542349603576) false = box11138_15_gram42_left := by decide +kernel

private def box11138_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram42_run0 0 0 4 7 (-114542349603576) true).map Grid.toRows)
private def box11138_15_gram42_right : Option (Grid 12) := box11138_15_gram42_rightRows.map Grid.ofRows
private theorem box11138_15_gram42_right_eq : splitChild? row11138Orientation.signs box11138_15_gram42_run0 0 0 4 7 (-114542349603576) true = box11138_15_gram42_right := by decide +kernel

private def box11138_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram42_left.bind (run row11138Orientation.signs 6 0x93a7a96463a7a67493749764))).map Grid.toRows)
private def box11138_15_gram43_run0 : Option (Grid 12) := box11138_15_gram43_run0Rows.map Grid.ofRows
private theorem box11138_15_gram43_run0_eq : (box11138_15_gram42_left.bind (run row11138Orientation.signs 6 0x93a7a96463a7a67493749764)) = box11138_15_gram43_run0 := by decide +kernel

private theorem box11138_15_gram43_run : box11138_15_gram42_left.bind (run row11138Orientation.signs 6 0x93a7a96463a7a67493749764) = box11138_15_gram43_run0 :=
  box11138_15_gram43_run0_eq

private def box11138_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram43_run0 0 0 3 4 (86307915749661) false).map Grid.toRows)
private def box11138_15_gram43_left : Option (Grid 12) := box11138_15_gram43_leftRows.map Grid.ofRows
private theorem box11138_15_gram43_left_eq : splitChild? row11138Orientation.signs box11138_15_gram43_run0 0 0 3 4 (86307915749661) false = box11138_15_gram43_left := by decide +kernel

private def box11138_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram43_run0 0 0 3 4 (86307915749661) true).map Grid.toRows)
private def box11138_15_gram43_right : Option (Grid 12) := box11138_15_gram43_rightRows.map Grid.ofRows
private theorem box11138_15_gram43_right_eq : splitChild? row11138Orientation.signs box11138_15_gram43_run0 0 0 3 4 (86307915749661) true = box11138_15_gram43_right := by decide +kernel

private def box11138_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram43_left.bind (run row11138Orientation.signs 32 0xb476b694b783b483b342b497b783b243b342b490b39898a7b493a863b243b043b062b052b34263425042427672a3b493b24393403240b398b697427672a3b4939062934084b9b39898a7a863924390439062506263423240427660a472a384739243a04340313240))).map Grid.toRows)
private def box11138_15_gram44_run0 : Option (Grid 12) := box11138_15_gram44_run0Rows.map Grid.ofRows
private theorem box11138_15_gram44_run0_eq : (box11138_15_gram43_left.bind (run row11138Orientation.signs 32 0xb476b694b783b483b342b497b783b243b342b490b39898a7b493a863b243b043b062b052b34263425042427672a3b493b24393403240b398b697427672a3b4939062934084b9b39898a7a863924390439062506263423240427660a472a384739243a04340313240)) = box11138_15_gram44_run0 := by decide +kernel

private def box11138_15_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram44_run0.bind (run row11138Orientation.signs 20 0xb476b694b783b483b342b497b783b243b342b490b39898a7b493a863b243b043b062b052b3426342))).map Grid.toRows)
private def box11138_15_gram44_run32 : Option (Grid 12) := box11138_15_gram44_run32Rows.map Grid.ofRows
private theorem box11138_15_gram44_run32_eq : (box11138_15_gram44_run0.bind (run row11138Orientation.signs 20 0xb476b694b783b483b342b497b783b243b342b490b39898a7b493a863b243b043b062b052b3426342)) = box11138_15_gram44_run32 := by decide +kernel

private theorem box11138_15_gram44_run : box11138_15_gram43_left.bind (run row11138Orientation.signs 52 0xb476b694b783b483b342b497b783b243b342b490b39898a7b493a863b243b043b062b052b34263425042427672a3b493b24393403240b398b697427672a3b4939062934084b9b39898a7a863924390439062506263423240427660a472a384739243a04340313240) = box11138_15_gram44_run32 :=
  run_from_eq row11138Orientation.signs 32 20 0xb476b694b783b483b342b497b783b243b342b490b39898a7b493a863b243b043b062b052b34263425042427672a3b493b24393403240b398b697427672a3b4939062934084b9b39898a7a863924390439062506263423240427660a472a384739243a04340313240 box11138_15_gram44_run0_eq (box11138_15_gram44_run32_eq)

def box11138_15_gram44 : Tree 12 := .close 52 0xb476b694b783b483b342b497b783b243b342b490b39898a7b493a863b243b043b062b052b34263425042427672a3b493b24393403240b398b697427672a3b4939062934084b9b39898a7a863924390439062506263423240427660a472a384739243a04340313240
private theorem box11138_15_gram44_checked : box11138_15_gram44.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram43_left = true :=
  Tree.checkToFrom_close_eq box11138_15_gram44_run (by decide +kernel)

private def box11138_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram43_right.bind (run row11138Orientation.signs 29 0x42b8b497b783b3423240b39898a793a7a3874276b284a86472a3b4938273b24382403240b498b39898a786a7b3749374a8648473827340313240))).map Grid.toRows)
private def box11138_15_gram45_run0 : Option (Grid 12) := box11138_15_gram45_run0Rows.map Grid.ofRows
private theorem box11138_15_gram45_run0_eq : (box11138_15_gram43_right.bind (run row11138Orientation.signs 29 0x42b8b497b783b3423240b39898a793a7a3874276b284a86472a3b4938273b24382403240b498b39898a786a7b3749374a8648473827340313240)) = box11138_15_gram45_run0 := by decide +kernel

private theorem box11138_15_gram45_run : box11138_15_gram43_right.bind (run row11138Orientation.signs 29 0x42b8b497b783b3423240b39898a793a7a3874276b284a86472a3b4938273b24382403240b498b39898a786a7b3749374a8648473827340313240) = box11138_15_gram45_run0 :=
  box11138_15_gram45_run0_eq

def box11138_15_gram45 : Tree 12 := .close 29 0x42b8b497b783b3423240b39898a793a7a3874276b284a86472a3b4938273b24382403240b498b39898a786a7b3749374a8648473827340313240
private theorem box11138_15_gram45_checked : box11138_15_gram45.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram43_right = true :=
  Tree.checkToFrom_close_eq box11138_15_gram45_run (by decide +kernel)

def box11138_15_gram43 : Tree 12 := .split 6 0x93a7a96463a7a67493749764 3 4 (86307915749661) box11138_15_gram44 box11138_15_gram45
private theorem box11138_15_gram43_checked : box11138_15_gram43.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram42_left = true :=
  Tree.checkToFrom_split_eq box11138_15_gram43_run box11138_15_gram43_left_eq box11138_15_gram43_right_eq box11138_15_gram44_checked box11138_15_gram45_checked

private def box11138_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram42_right.bind (run row11138Orientation.signs 13 0x84a74276827393a2a964a264726472a3a86363423240a6749374))).map Grid.toRows)
private def box11138_15_gram46_run0 : Option (Grid 12) := box11138_15_gram46_run0Rows.map Grid.ofRows
private theorem box11138_15_gram46_run0_eq : (box11138_15_gram42_right.bind (run row11138Orientation.signs 13 0x84a74276827393a2a964a264726472a3a86363423240a6749374)) = box11138_15_gram46_run0 := by decide +kernel

private theorem box11138_15_gram46_run : box11138_15_gram42_right.bind (run row11138Orientation.signs 13 0x84a74276827393a2a964a264726472a3a86363423240a6749374) = box11138_15_gram46_run0 :=
  box11138_15_gram46_run0_eq

private def box11138_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram46_run0 0 0 3 4 (86307915749661) false).map Grid.toRows)
private def box11138_15_gram46_left : Option (Grid 12) := box11138_15_gram46_leftRows.map Grid.ofRows
private theorem box11138_15_gram46_left_eq : splitChild? row11138Orientation.signs box11138_15_gram46_run0 0 0 3 4 (86307915749661) false = box11138_15_gram46_left := by decide +kernel

private def box11138_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram46_run0 0 0 3 4 (86307915749661) true).map Grid.toRows)
private def box11138_15_gram46_right : Option (Grid 12) := box11138_15_gram46_rightRows.map Grid.ofRows
private theorem box11138_15_gram46_right_eq : splitChild? row11138Orientation.signs box11138_15_gram46_run0 0 0 3 4 (86307915749661) true = box11138_15_gram46_right := by decide +kernel

private def box11138_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram46_left.bind (run row11138Orientation.signs 27 0x84a7427672a460a49274a8728240a04284328240324084a7427672a4a26472648273a87282403240427672a47264a043846240318240))).map Grid.toRows)
private def box11138_15_gram47_run0 : Option (Grid 12) := box11138_15_gram47_run0Rows.map Grid.ofRows
private theorem box11138_15_gram47_run0_eq : (box11138_15_gram46_left.bind (run row11138Orientation.signs 27 0x84a7427672a460a49274a8728240a04284328240324084a7427672a4a26472648273a87282403240427672a47264a043846240318240)) = box11138_15_gram47_run0 := by decide +kernel

private theorem box11138_15_gram47_run : box11138_15_gram46_left.bind (run row11138Orientation.signs 27 0x84a7427672a460a49274a8728240a04284328240324084a7427672a4a26472648273a87282403240427672a47264a043846240318240) = box11138_15_gram47_run0 :=
  box11138_15_gram47_run0_eq

private def box11138_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram47_run0 0 0 4 7 (-105026698798990) false).map Grid.toRows)
private def box11138_15_gram47_left : Option (Grid 12) := box11138_15_gram47_leftRows.map Grid.ofRows
private theorem box11138_15_gram47_left_eq : splitChild? row11138Orientation.signs box11138_15_gram47_run0 0 0 4 7 (-105026698798990) false = box11138_15_gram47_left := by decide +kernel

private def box11138_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram47_run0 0 0 4 7 (-105026698798990) true).map Grid.toRows)
private def box11138_15_gram47_right : Option (Grid 12) := box11138_15_gram47_rightRows.map Grid.ofRows
private theorem box11138_15_gram47_right_eq : splitChild? row11138Orientation.signs box11138_15_gram47_run0 0 0 4 7 (-105026698798990) true = box11138_15_gram47_right := by decide +kernel

private def box11138_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram47_left.bind (run row11138Orientation.signs 32 0x40b8b497b783b052b342b39898a7508693a4b493b243804365a2a87250629340824085b984b9b4a9b39898a795a793a795a675a660a4a094a964a264804365a2a87290629340824084b998a786a760a4a974a67492749764a2647264a87290628240))).map Grid.toRows)
private def box11138_15_gram48_run0 : Option (Grid 12) := box11138_15_gram48_run0Rows.map Grid.ofRows
private theorem box11138_15_gram48_run0_eq : (box11138_15_gram47_left.bind (run row11138Orientation.signs 32 0x40b8b497b783b052b342b39898a7508693a4b493b243804365a2a87250629340824085b984b9b4a9b39898a795a793a795a675a660a4a094a964a264804365a2a87290629340824084b998a786a760a4a974a67492749764a2647264a87290628240)) = box11138_15_gram48_run0 := by decide +kernel

private def box11138_15_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram48_run0.bind (run row11138Orientation.signs 17 0x40b8b497b783b052b342b39898a7508693a4b493b243804365a2a872506293408240))).map Grid.toRows)
private def box11138_15_gram48_run32 : Option (Grid 12) := box11138_15_gram48_run32Rows.map Grid.ofRows
private theorem box11138_15_gram48_run32_eq : (box11138_15_gram48_run0.bind (run row11138Orientation.signs 17 0x40b8b497b783b052b342b39898a7508693a4b493b243804365a2a872506293408240)) = box11138_15_gram48_run32 := by decide +kernel

private theorem box11138_15_gram48_run : box11138_15_gram47_left.bind (run row11138Orientation.signs 49 0x40b8b497b783b052b342b39898a7508693a4b493b243804365a2a87250629340824085b984b9b4a9b39898a795a793a795a675a660a4a094a964a264804365a2a87290629340824084b998a786a760a4a974a67492749764a2647264a87290628240) = box11138_15_gram48_run32 :=
  run_from_eq row11138Orientation.signs 32 17 0x40b8b497b783b052b342b39898a7508693a4b493b243804365a2a87250629340824085b984b9b4a9b39898a795a793a795a675a660a4a094a964a264804365a2a87290629340824084b998a786a760a4a974a67492749764a2647264a87290628240 box11138_15_gram48_run0_eq (box11138_15_gram48_run32_eq)

def box11138_15_gram48 : Tree 12 := .close 49 0x40b8b497b783b052b342b39898a7508693a4b493b243804365a2a87250629340824085b984b9b4a9b39898a795a793a795a675a660a4a094a964a264804365a2a87290629340824084b998a786a760a4a974a67492749764a2647264a87290628240
private theorem box11138_15_gram48_checked : box11138_15_gram48.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram47_left = true :=
  Tree.checkToFrom_close_eq box11138_15_gram48_run (by decide +kernel)

private def box11138_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram47_right.bind (run row11138Orientation.signs 4 0x4283847382737243))).map Grid.toRows)
private def box11138_15_gram49_run0 : Option (Grid 12) := box11138_15_gram49_run0Rows.map Grid.ofRows
private theorem box11138_15_gram49_run0_eq : (box11138_15_gram47_right.bind (run row11138Orientation.signs 4 0x4283847382737243)) = box11138_15_gram49_run0 := by decide +kernel

private theorem box11138_15_gram49_run : box11138_15_gram47_right.bind (run row11138Orientation.signs 4 0x4283847382737243) = box11138_15_gram49_run0 :=
  box11138_15_gram49_run0_eq

def box11138_15_gram49 : Tree 12 := .close 4 0x4283847382737243
private theorem box11138_15_gram49_checked : box11138_15_gram49.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram47_right = true :=
  Tree.checkToFrom_close_eq box11138_15_gram49_run (by decide +kernel)

def box11138_15_gram47 : Tree 12 := .split 27 0x84a7427672a460a49274a8728240a04284328240324084a7427672a4a26472648273a87282403240427672a47264a043846240318240 4 7 (-105026698798990) box11138_15_gram48 box11138_15_gram49
private theorem box11138_15_gram47_checked : box11138_15_gram47.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram46_left = true :=
  Tree.checkToFrom_split_eq box11138_15_gram47_run box11138_15_gram47_left_eq box11138_15_gram47_right_eq box11138_15_gram48_checked box11138_15_gram49_checked

private def box11138_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram46_right.bind (run row11138Orientation.signs 24 0x60a4a26490626342a042a6323240427672a460a49274a2647264a863427672a46342a0423240427672a4427672a44031))).map Grid.toRows)
private def box11138_15_gram50_run0 : Option (Grid 12) := box11138_15_gram50_run0Rows.map Grid.ofRows
private theorem box11138_15_gram50_run0_eq : (box11138_15_gram46_right.bind (run row11138Orientation.signs 24 0x60a4a26490626342a042a6323240427672a460a49274a2647264a863427672a46342a0423240427672a4427672a44031)) = box11138_15_gram50_run0 := by decide +kernel

private theorem box11138_15_gram50_run : box11138_15_gram46_right.bind (run row11138Orientation.signs 24 0x60a4a26490626342a042a6323240427672a460a49274a2647264a863427672a46342a0423240427672a4427672a44031) = box11138_15_gram50_run0 :=
  box11138_15_gram50_run0_eq

private def box11138_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram50_run0 0 0 4 7 (-105026698798990) false).map Grid.toRows)
private def box11138_15_gram50_left : Option (Grid 12) := box11138_15_gram50_leftRows.map Grid.ofRows
private theorem box11138_15_gram50_left_eq : splitChild? row11138Orientation.signs box11138_15_gram50_run0 0 0 4 7 (-105026698798990) false = box11138_15_gram50_left := by decide +kernel

private def box11138_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_15_gram50_run0 0 0 4 7 (-105026698798990) true).map Grid.toRows)
private def box11138_15_gram50_right : Option (Grid 12) := box11138_15_gram50_rightRows.map Grid.ofRows
private theorem box11138_15_gram50_right_eq : splitChild? row11138Orientation.signs box11138_15_gram50_run0 0 0 4 7 (-105026698798990) true = box11138_15_gram50_right := by decide +kernel

private def box11138_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram50_left.bind (run row11138Orientation.signs 32 0x40b8b497b783b352b052b39893a7a39753865086b24365a250a2934085b984b995b8b39898a793a795a660a4a094a964a264b493a863536290628540934084b9b39898a786a793a763a792a660a4a974a674907497648473807365a254a250a290625342a042704250429340))).map Grid.toRows)
private def box11138_15_gram51_run0 : Option (Grid 12) := box11138_15_gram51_run0Rows.map Grid.ofRows
private theorem box11138_15_gram51_run0_eq : (box11138_15_gram50_left.bind (run row11138Orientation.signs 32 0x40b8b497b783b352b052b39893a7a39753865086b24365a250a2934085b984b995b8b39898a793a795a660a4a094a964a264b493a863536290628540934084b9b39898a786a793a763a792a660a4a974a674907497648473807365a254a250a290625342a042704250429340)) = box11138_15_gram51_run0 := by decide +kernel

private def box11138_15_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram51_run0.bind (run row11138Orientation.signs 22 0x40b8b497b783b352b052b39893a7a39753865086b24365a250a2934085b984b995b8b39898a793a795a660a4))).map Grid.toRows)
private def box11138_15_gram51_run32 : Option (Grid 12) := box11138_15_gram51_run32Rows.map Grid.ofRows
private theorem box11138_15_gram51_run32_eq : (box11138_15_gram51_run0.bind (run row11138Orientation.signs 22 0x40b8b497b783b352b052b39893a7a39753865086b24365a250a2934085b984b995b8b39898a793a795a660a4)) = box11138_15_gram51_run32 := by decide +kernel

private theorem box11138_15_gram51_run : box11138_15_gram50_left.bind (run row11138Orientation.signs 54 0x40b8b497b783b352b052b39893a7a39753865086b24365a250a2934085b984b995b8b39898a793a795a660a4a094a964a264b493a863536290628540934084b9b39898a786a793a763a792a660a4a974a674907497648473807365a254a250a290625342a042704250429340) = box11138_15_gram51_run32 :=
  run_from_eq row11138Orientation.signs 32 22 0x40b8b497b783b352b052b39893a7a39753865086b24365a250a2934085b984b995b8b39898a793a795a660a4a094a964a264b493a863536290628540934084b9b39898a786a793a763a792a660a4a974a674907497648473807365a254a250a290625342a042704250429340 box11138_15_gram51_run0_eq (box11138_15_gram51_run32_eq)

def box11138_15_gram51 : Tree 12 := .close 54 0x40b8b497b783b352b052b39893a7a39753865086b24365a250a2934085b984b995b8b39898a793a795a660a4a094a964a264b493a863536290628540934084b9b39898a786a793a763a792a660a4a974a674907497648473807365a254a250a290625342a042704250429340
private theorem box11138_15_gram51_checked : box11138_15_gram51.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram50_left = true :=
  Tree.checkToFrom_close_eq box11138_15_gram51_run (by decide +kernel)

private def box11138_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram50_right.bind (run row11138Orientation.signs 2 0xa065a674))).map Grid.toRows)
private def box11138_15_gram52_run0 : Option (Grid 12) := box11138_15_gram52_run0Rows.map Grid.ofRows
private theorem box11138_15_gram52_run0_eq : (box11138_15_gram50_right.bind (run row11138Orientation.signs 2 0xa065a674)) = box11138_15_gram52_run0 := by decide +kernel

private theorem box11138_15_gram52_run : box11138_15_gram50_right.bind (run row11138Orientation.signs 2 0xa065a674) = box11138_15_gram52_run0 :=
  box11138_15_gram52_run0_eq

def box11138_15_gram52 : Tree 12 := .close 2 0xa065a674
private theorem box11138_15_gram52_checked : box11138_15_gram52.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram50_right = true :=
  Tree.checkToFrom_close_eq box11138_15_gram52_run (by decide +kernel)

def box11138_15_gram50 : Tree 12 := .split 24 0x60a4a26490626342a042a6323240427672a460a49274a2647264a863427672a46342a0423240427672a4427672a44031 4 7 (-105026698798990) box11138_15_gram51 box11138_15_gram52
private theorem box11138_15_gram50_checked : box11138_15_gram50.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram46_right = true :=
  Tree.checkToFrom_split_eq box11138_15_gram50_run box11138_15_gram50_left_eq box11138_15_gram50_right_eq box11138_15_gram51_checked box11138_15_gram52_checked

def box11138_15_gram46 : Tree 12 := .split 13 0x84a74276827393a2a964a264726472a3a86363423240a6749374 3 4 (86307915749661) box11138_15_gram47 box11138_15_gram50
private theorem box11138_15_gram46_checked : box11138_15_gram46.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram42_right = true :=
  Tree.checkToFrom_split_eq box11138_15_gram46_run box11138_15_gram46_left_eq box11138_15_gram46_right_eq box11138_15_gram47_checked box11138_15_gram50_checked

def box11138_15_gram42 : Tree 12 := .split 1 0x4031 4 7 (-114542349603576) box11138_15_gram43 box11138_15_gram46
private theorem box11138_15_gram42_checked : box11138_15_gram42.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box11138_15_gram42_run box11138_15_gram42_left_eq box11138_15_gram42_right_eq box11138_15_gram43_checked box11138_15_gram46_checked

def box11138_15_gram28 : Tree 12 := .split 0 0x0 3 4 (67497401150975) box11138_15_gram29 box11138_15_gram42
private theorem box11138_15_gram28_checked : box11138_15_gram28.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram27_left = true :=
  Tree.checkToFrom_split_eq box11138_15_gram28_run box11138_15_gram28_left_eq box11138_15_gram28_right_eq box11138_15_gram29_checked box11138_15_gram42_checked

private def box11138_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram27_right.bind (run row11138Orientation.signs 2 0xa065a674))).map Grid.toRows)
private def box11138_15_gram53_run0 : Option (Grid 12) := box11138_15_gram53_run0Rows.map Grid.ofRows
private theorem box11138_15_gram53_run0_eq : (box11138_15_gram27_right.bind (run row11138Orientation.signs 2 0xa065a674)) = box11138_15_gram53_run0 := by decide +kernel

private theorem box11138_15_gram53_run : box11138_15_gram27_right.bind (run row11138Orientation.signs 2 0xa065a674) = box11138_15_gram53_run0 :=
  box11138_15_gram53_run0_eq

def box11138_15_gram53 : Tree 12 := .close 2 0xa065a674
private theorem box11138_15_gram53_checked : box11138_15_gram53.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box11138_15_gram53_run (by decide +kernel)

def box11138_15_gram27 : Tree 12 := .split 1 0x3210 4 7 (-95511047994403) box11138_15_gram28 box11138_15_gram53
private theorem box11138_15_gram27_checked : box11138_15_gram27.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box11138_15_gram27_run box11138_15_gram27_left_eq box11138_15_gram27_right_eq box11138_15_gram28_checked box11138_15_gram53_checked

private def box11138_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_15_gram26_right.bind (run row11138Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11138_15_gram54_run0 : Option (Grid 12) := box11138_15_gram54_run0Rows.map Grid.ofRows
private theorem box11138_15_gram54_run0_eq : (box11138_15_gram26_right.bind (run row11138Orientation.signs 1 0x3041)) = box11138_15_gram54_run0 := by decide +kernel

private theorem box11138_15_gram54_run : box11138_15_gram26_right.bind (run row11138Orientation.signs 1 0x3041) = box11138_15_gram54_run0 :=
  box11138_15_gram54_run0_eq

def box11138_15_gram54 : Tree 12 := .close 1 0x3041
private theorem box11138_15_gram54_checked : box11138_15_gram54.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram26_right = true :=
  Tree.checkToFrom_close_eq box11138_15_gram54_run (by decide +kernel)

def box11138_15_gram26 : Tree 12 := .split 0 0x0 3 4 (105118430348348) box11138_15_gram27 box11138_15_gram54
theorem box11138_15_gram26_checked : box11138_15_gram26.checkToFrom row11138Orientation.signs (fun _ => false) box11138_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box11138_15_gram26_run box11138_15_gram26_left_eq box11138_15_gram26_right_eq box11138_15_gram27_checked box11138_15_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box11.Bounds

/-! # Gram checks for row 8141 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram0_left.bind (run row8141Orientation.signs 1 0x76b9))).map Grid.toRows)
private def box8141_11_gram1_run0 : Option (Grid 12) := box8141_11_gram1_run0Rows.map Grid.ofRows
private theorem box8141_11_gram1_run0_eq : (box8141_11_gram0_left.bind (run row8141Orientation.signs 1 0x76b9)) = box8141_11_gram1_run0 := by decide +kernel

private theorem box8141_11_gram1_run : box8141_11_gram0_left.bind (run row8141Orientation.signs 1 0x76b9) = box8141_11_gram1_run0 :=
  box8141_11_gram1_run0_eq

private def box8141_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram1_run0 0 0 1 7 (81316881719244) false).map Grid.toRows)
private def box8141_11_gram1_left : Option (Grid 12) := box8141_11_gram1_leftRows.map Grid.ofRows
private theorem box8141_11_gram1_left_eq : splitChild? row8141Orientation.signs box8141_11_gram1_run0 0 0 1 7 (81316881719244) false = box8141_11_gram1_left := by decide +kernel

private def box8141_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram1_run0 0 0 1 7 (81316881719244) true).map Grid.toRows)
private def box8141_11_gram1_right : Option (Grid 12) := box8141_11_gram1_rightRows.map Grid.ofRows
private theorem box8141_11_gram1_right_eq : splitChild? row8141Orientation.signs box8141_11_gram1_run0 0 0 1 7 (81316881719244) true = box8141_11_gram1_right := by decide +kernel

private def box8141_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram1_left.bind (run row8141Orientation.signs 6 0x96b7321076b996b740717031))).map Grid.toRows)
private def box8141_11_gram2_run0 : Option (Grid 12) := box8141_11_gram2_run0Rows.map Grid.ofRows
private theorem box8141_11_gram2_run0_eq : (box8141_11_gram1_left.bind (run row8141Orientation.signs 6 0x96b7321076b996b740717031)) = box8141_11_gram2_run0 := by decide +kernel

private theorem box8141_11_gram2_run : box8141_11_gram1_left.bind (run row8141Orientation.signs 6 0x96b7321076b996b740717031) = box8141_11_gram2_run0 :=
  box8141_11_gram2_run0_eq

private def box8141_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram2_run0 0 0 1 9 (80830035565225) false).map Grid.toRows)
private def box8141_11_gram2_left : Option (Grid 12) := box8141_11_gram2_leftRows.map Grid.ofRows
private theorem box8141_11_gram2_left_eq : splitChild? row8141Orientation.signs box8141_11_gram2_run0 0 0 1 9 (80830035565225) false = box8141_11_gram2_left := by decide +kernel

private def box8141_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram2_run0 0 0 1 9 (80830035565225) true).map Grid.toRows)
private def box8141_11_gram2_right : Option (Grid 12) := box8141_11_gram2_rightRows.map Grid.ofRows
private theorem box8141_11_gram2_right_eq : splitChild? row8141Orientation.signs box8141_11_gram2_run0 0 0 1 9 (80830035565225) true = box8141_11_gram2_right := by decide +kernel

private def box8141_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram2_left.bind (run row8141Orientation.signs 3 0x109390419031))).map Grid.toRows)
private def box8141_11_gram3_run0 : Option (Grid 12) := box8141_11_gram3_run0Rows.map Grid.ofRows
private theorem box8141_11_gram3_run0_eq : (box8141_11_gram2_left.bind (run row8141Orientation.signs 3 0x109390419031)) = box8141_11_gram3_run0 := by decide +kernel

private theorem box8141_11_gram3_run : box8141_11_gram2_left.bind (run row8141Orientation.signs 3 0x109390419031) = box8141_11_gram3_run0 :=
  box8141_11_gram3_run0_eq

def box8141_11_gram3 : Tree 12 := .close 3 0x109390419031
private theorem box8141_11_gram3_checked : box8141_11_gram3.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box8141_11_gram3_run (by decide +kernel)

private def box8141_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram2_right.bind (run row8141Orientation.signs 1 0xb194))).map Grid.toRows)
private def box8141_11_gram4_run0 : Option (Grid 12) := box8141_11_gram4_run0Rows.map Grid.ofRows
private theorem box8141_11_gram4_run0_eq : (box8141_11_gram2_right.bind (run row8141Orientation.signs 1 0xb194)) = box8141_11_gram4_run0 := by decide +kernel

private theorem box8141_11_gram4_run : box8141_11_gram2_right.bind (run row8141Orientation.signs 1 0xb194) = box8141_11_gram4_run0 :=
  box8141_11_gram4_run0_eq

private def box8141_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram4_run0 0 0 1 7 (53406426062171) false).map Grid.toRows)
private def box8141_11_gram4_left : Option (Grid 12) := box8141_11_gram4_leftRows.map Grid.ofRows
private theorem box8141_11_gram4_left_eq : splitChild? row8141Orientation.signs box8141_11_gram4_run0 0 0 1 7 (53406426062171) false = box8141_11_gram4_left := by decide +kernel

private def box8141_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram4_run0 0 0 1 7 (53406426062171) true).map Grid.toRows)
private def box8141_11_gram4_right : Option (Grid 12) := box8141_11_gram4_rightRows.map Grid.ofRows
private theorem box8141_11_gram4_right_eq : splitChild? row8141Orientation.signs box8141_11_gram4_run0 0 0 1 7 (53406426062171) true = box8141_11_gram4_right := by decide +kernel

private def box8141_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram4_left.bind (run row8141Orientation.signs 11 0x97b67691967176b996b776b996b7967176b996b1b197))).map Grid.toRows)
private def box8141_11_gram5_run0 : Option (Grid 12) := box8141_11_gram5_run0Rows.map Grid.ofRows
private theorem box8141_11_gram5_run0_eq : (box8141_11_gram4_left.bind (run row8141Orientation.signs 11 0x97b67691967176b996b776b996b7967176b996b1b197)) = box8141_11_gram5_run0 := by decide +kernel

private theorem box8141_11_gram5_run : box8141_11_gram4_left.bind (run row8141Orientation.signs 11 0x97b67691967176b996b776b996b7967176b996b1b197) = box8141_11_gram5_run0 :=
  box8141_11_gram5_run0_eq

def box8141_11_gram5 : Tree 12 := .close 11 0x97b67691967176b996b776b996b7967176b996b1b197
private theorem box8141_11_gram5_checked : box8141_11_gram5.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box8141_11_gram5_run (by decide +kernel)

private def box8141_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram4_right.bind (run row8141Orientation.signs 5 0x7240b173907340717031))).map Grid.toRows)
private def box8141_11_gram6_run0 : Option (Grid 12) := box8141_11_gram6_run0Rows.map Grid.ofRows
private theorem box8141_11_gram6_run0_eq : (box8141_11_gram4_right.bind (run row8141Orientation.signs 5 0x7240b173907340717031)) = box8141_11_gram6_run0 := by decide +kernel

private theorem box8141_11_gram6_run : box8141_11_gram4_right.bind (run row8141Orientation.signs 5 0x7240b173907340717031) = box8141_11_gram6_run0 :=
  box8141_11_gram6_run0_eq

private def box8141_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram6_run0 0 0 1 9 (101459875748052) false).map Grid.toRows)
private def box8141_11_gram6_left : Option (Grid 12) := box8141_11_gram6_leftRows.map Grid.ofRows
private theorem box8141_11_gram6_left_eq : splitChild? row8141Orientation.signs box8141_11_gram6_run0 0 0 1 9 (101459875748052) false = box8141_11_gram6_left := by decide +kernel

private def box8141_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram6_run0 0 0 1 9 (101459875748052) true).map Grid.toRows)
private def box8141_11_gram6_right : Option (Grid 12) := box8141_11_gram6_rightRows.map Grid.ofRows
private theorem box8141_11_gram6_right_eq : splitChild? row8141Orientation.signs box8141_11_gram6_run0 0 0 1 9 (101459875748052) true = box8141_11_gram6_right := by decide +kernel

private def box8141_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram6_left.bind (run row8141Orientation.signs 4 0x1073709190419031))).map Grid.toRows)
private def box8141_11_gram7_run0 : Option (Grid 12) := box8141_11_gram7_run0Rows.map Grid.ofRows
private theorem box8141_11_gram7_run0_eq : (box8141_11_gram6_left.bind (run row8141Orientation.signs 4 0x1073709190419031)) = box8141_11_gram7_run0 := by decide +kernel

private theorem box8141_11_gram7_run : box8141_11_gram6_left.bind (run row8141Orientation.signs 4 0x1073709190419031) = box8141_11_gram7_run0 :=
  box8141_11_gram7_run0_eq

def box8141_11_gram7 : Tree 12 := .close 4 0x1073709190419031
private theorem box8141_11_gram7_checked : box8141_11_gram7.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box8141_11_gram7_run (by decide +kernel)

private def box8141_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram6_right.bind (run row8141Orientation.signs 7 0x72b6b2a5a28582b6b27676b1b198))).map Grid.toRows)
private def box8141_11_gram8_run0 : Option (Grid 12) := box8141_11_gram8_run0Rows.map Grid.ofRows
private theorem box8141_11_gram8_run0_eq : (box8141_11_gram6_right.bind (run row8141Orientation.signs 7 0x72b6b2a5a28582b6b27676b1b198)) = box8141_11_gram8_run0 := by decide +kernel

private theorem box8141_11_gram8_run : box8141_11_gram6_right.bind (run row8141Orientation.signs 7 0x72b6b2a5a28582b6b27676b1b198) = box8141_11_gram8_run0 :=
  box8141_11_gram8_run0_eq

private def box8141_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram8_run0 0 0 1 7 (67361653890707) false).map Grid.toRows)
private def box8141_11_gram8_left : Option (Grid 12) := box8141_11_gram8_leftRows.map Grid.ofRows
private theorem box8141_11_gram8_left_eq : splitChild? row8141Orientation.signs box8141_11_gram8_run0 0 0 1 7 (67361653890707) false = box8141_11_gram8_left := by decide +kernel

private def box8141_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram8_run0 0 0 1 7 (67361653890707) true).map Grid.toRows)
private def box8141_11_gram8_right : Option (Grid 12) := box8141_11_gram8_rightRows.map Grid.ofRows
private theorem box8141_11_gram8_right_eq : splitChild? row8141Orientation.signs box8141_11_gram8_run0 0 0 1 7 (67361653890707) true = box8141_11_gram8_right := by decide +kernel

private def box8141_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram8_left.bind (run row8141Orientation.signs 32 0x605265919671519091305198509896b760b7b09780956194617498645092806276b17491809170919671907160719031509896b791b790b782b6b27692a5b17396b176b15091b071904180419031b321217072403240214051b9b197b1739073b06280624371607140717031))).map Grid.toRows)
private def box8141_11_gram9_run0 : Option (Grid 12) := box8141_11_gram9_run0Rows.map Grid.ofRows
private theorem box8141_11_gram9_run0_eq : (box8141_11_gram8_left.bind (run row8141Orientation.signs 32 0x605265919671519091305198509896b760b7b09780956194617498645092806276b17491809170919671907160719031509896b791b790b782b6b27692a5b17396b176b15091b071904180419031b321217072403240214051b9b197b1739073b06280624371607140717031)) = box8141_11_gram9_run0 := by decide +kernel

private def box8141_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram9_run0.bind (run row8141Orientation.signs 22 0x605265919671519091305198509896b760b7b09780956194617498645092806276b174918091709196719071))).map Grid.toRows)
private def box8141_11_gram9_run32 : Option (Grid 12) := box8141_11_gram9_run32Rows.map Grid.ofRows
private theorem box8141_11_gram9_run32_eq : (box8141_11_gram9_run0.bind (run row8141Orientation.signs 22 0x605265919671519091305198509896b760b7b09780956194617498645092806276b174918091709196719071)) = box8141_11_gram9_run32 := by decide +kernel

private theorem box8141_11_gram9_run : box8141_11_gram8_left.bind (run row8141Orientation.signs 54 0x605265919671519091305198509896b760b7b09780956194617498645092806276b17491809170919671907160719031509896b791b790b782b6b27692a5b17396b176b15091b071904180419031b321217072403240214051b9b197b1739073b06280624371607140717031) = box8141_11_gram9_run32 :=
  run_from_eq row8141Orientation.signs 32 22 0x605265919671519091305198509896b760b7b09780956194617498645092806276b17491809170919671907160719031509896b791b790b782b6b27692a5b17396b176b15091b071904180419031b321217072403240214051b9b197b1739073b06280624371607140717031 box8141_11_gram9_run0_eq (box8141_11_gram9_run32_eq)

def box8141_11_gram9 : Tree 12 := .close 54 0x605265919671519091305198509896b760b7b09780956194617498645092806276b17491809170919671907160719031509896b791b790b782b6b27692a5b17396b176b15091b071904180419031b321217072403240214051b9b197b1739073b06280624371607140717031
private theorem box8141_11_gram9_checked : box8141_11_gram9.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box8141_11_gram9_run (by decide +kernel)

private def box8141_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram8_right.bind (run row8141Orientation.signs 24 0xb194b173b370b471b071b194b47151b8b194b473b173b370b097b07190312140b19881749043b0624371607140717031))).map Grid.toRows)
private def box8141_11_gram10_run0 : Option (Grid 12) := box8141_11_gram10_run0Rows.map Grid.ofRows
private theorem box8141_11_gram10_run0_eq : (box8141_11_gram8_right.bind (run row8141Orientation.signs 24 0xb194b173b370b471b071b194b47151b8b194b473b173b370b097b07190312140b19881749043b0624371607140717031)) = box8141_11_gram10_run0 := by decide +kernel

private theorem box8141_11_gram10_run : box8141_11_gram8_right.bind (run row8141Orientation.signs 24 0xb194b173b370b471b071b194b47151b8b194b473b173b370b097b07190312140b19881749043b0624371607140717031) = box8141_11_gram10_run0 :=
  box8141_11_gram10_run0_eq

private def box8141_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram10_run0 0 0 1 9 (111774795839466) false).map Grid.toRows)
private def box8141_11_gram10_left : Option (Grid 12) := box8141_11_gram10_leftRows.map Grid.ofRows
private theorem box8141_11_gram10_left_eq : splitChild? row8141Orientation.signs box8141_11_gram10_run0 0 0 1 9 (111774795839466) false = box8141_11_gram10_left := by decide +kernel

private def box8141_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram10_run0 0 0 1 9 (111774795839466) true).map Grid.toRows)
private def box8141_11_gram10_right : Option (Grid 12) := box8141_11_gram10_rightRows.map Grid.ofRows
private theorem box8141_11_gram10_right_eq : splitChild? row8141Orientation.signs box8141_11_gram10_run0 0 0 1 9 (111774795839466) true = box8141_11_gram10_right := by decide +kernel

private def box8141_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram10_left.bind (run row8141Orientation.signs 4 0x1073709190419031))).map Grid.toRows)
private def box8141_11_gram11_run0 : Option (Grid 12) := box8141_11_gram11_run0Rows.map Grid.ofRows
private theorem box8141_11_gram11_run0_eq : (box8141_11_gram10_left.bind (run row8141Orientation.signs 4 0x1073709190419031)) = box8141_11_gram11_run0 := by decide +kernel

private theorem box8141_11_gram11_run : box8141_11_gram10_left.bind (run row8141Orientation.signs 4 0x1073709190419031) = box8141_11_gram11_run0 :=
  box8141_11_gram11_run0_eq

def box8141_11_gram11 : Tree 12 := .close 4 0x1073709190419031
private theorem box8141_11_gram11_checked : box8141_11_gram11.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box8141_11_gram11_run (by decide +kernel)

private def box8141_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram10_right.bind (run row8141Orientation.signs 20 0x519872b6b2a5a285a18498648164964182b6b276619496b776b16194724096b7b19476b1b491b471))).map Grid.toRows)
private def box8141_11_gram12_run0 : Option (Grid 12) := box8141_11_gram12_run0Rows.map Grid.ofRows
private theorem box8141_11_gram12_run0_eq : (box8141_11_gram10_right.bind (run row8141Orientation.signs 20 0x519872b6b2a5a285a18498648164964182b6b276619496b776b16194724096b7b19476b1b491b471)) = box8141_11_gram12_run0 := by decide +kernel

private theorem box8141_11_gram12_run : box8141_11_gram10_right.bind (run row8141Orientation.signs 20 0x519872b6b2a5a285a18498648164964182b6b276619496b776b16194724096b7b19476b1b491b471) = box8141_11_gram12_run0 :=
  box8141_11_gram12_run0_eq

private def box8141_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram12_run0 0 0 1 7 (74339267804975) false).map Grid.toRows)
private def box8141_11_gram12_left : Option (Grid 12) := box8141_11_gram12_leftRows.map Grid.ofRows
private theorem box8141_11_gram12_left_eq : splitChild? row8141Orientation.signs box8141_11_gram12_run0 0 0 1 7 (74339267804975) false = box8141_11_gram12_left := by decide +kernel

private def box8141_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram12_run0 0 0 1 7 (74339267804975) true).map Grid.toRows)
private def box8141_11_gram12_right : Option (Grid 12) := box8141_11_gram12_rightRows.map Grid.ofRows
private theorem box8141_11_gram12_right_eq : splitChild? row8141Orientation.signs box8141_11_gram12_run0 0 0 1 7 (74339267804975) true = box8141_11_gram12_right := by decide +kernel

private def box8141_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram12_left.bind (run row8141Orientation.signs 32 0xa684a47272b1a671a271b261427021707240a1b874a872b6a486a1b5b2a5a68461748764a6b176b1a2b14071b26121707240b197a487a1b561748764b17376b1749140717031))).map Grid.toRows)
private def box8141_11_gram13_run0 : Option (Grid 12) := box8141_11_gram13_run0Rows.map Grid.ofRows
private theorem box8141_11_gram13_run0_eq : (box8141_11_gram12_left.bind (run row8141Orientation.signs 32 0xa684a47272b1a671a271b261427021707240a1b874a872b6a486a1b5b2a5a68461748764a6b176b1a2b14071b26121707240b197a487a1b561748764b17376b1749140717031)) = box8141_11_gram13_run0 := by decide +kernel

private def box8141_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram13_run0.bind (run row8141Orientation.signs 3 0xa684a47272b1))).map Grid.toRows)
private def box8141_11_gram13_run32 : Option (Grid 12) := box8141_11_gram13_run32Rows.map Grid.ofRows
private theorem box8141_11_gram13_run32_eq : (box8141_11_gram13_run0.bind (run row8141Orientation.signs 3 0xa684a47272b1)) = box8141_11_gram13_run32 := by decide +kernel

private theorem box8141_11_gram13_run : box8141_11_gram12_left.bind (run row8141Orientation.signs 35 0xa684a47272b1a671a271b261427021707240a1b874a872b6a486a1b5b2a5a68461748764a6b176b1a2b14071b26121707240b197a487a1b561748764b17376b1749140717031) = box8141_11_gram13_run32 :=
  run_from_eq row8141Orientation.signs 32 3 0xa684a47272b1a671a271b261427021707240a1b874a872b6a486a1b5b2a5a68461748764a6b176b1a2b14071b26121707240b197a487a1b561748764b17376b1749140717031 box8141_11_gram13_run0_eq (box8141_11_gram13_run32_eq)

def box8141_11_gram13 : Tree 12 := .close 35 0xa684a47272b1a671a271b261427021707240a1b874a872b6a486a1b5b2a5a68461748764a6b176b1a2b14071b26121707240b197a487a1b561748764b17376b1749140717031
private theorem box8141_11_gram13_checked : box8141_11_gram13.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box8141_11_gram13_run (by decide +kernel)

private def box8141_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram12_right.bind (run row8141Orientation.signs 18 0x219551b2b2619241217072b6b2a5a271217072b6b2a5a27121707240a1b5b17340717031))).map Grid.toRows)
private def box8141_11_gram14_run0 : Option (Grid 12) := box8141_11_gram14_run0Rows.map Grid.ofRows
private theorem box8141_11_gram14_run0_eq : (box8141_11_gram12_right.bind (run row8141Orientation.signs 18 0x219551b2b2619241217072b6b2a5a271217072b6b2a5a27121707240a1b5b17340717031)) = box8141_11_gram14_run0 := by decide +kernel

private theorem box8141_11_gram14_run : box8141_11_gram12_right.bind (run row8141Orientation.signs 18 0x219551b2b2619241217072b6b2a5a271217072b6b2a5a27121707240a1b5b17340717031) = box8141_11_gram14_run0 :=
  box8141_11_gram14_run0_eq

def box8141_11_gram14 : Tree 12 := .close 18 0x219551b2b2619241217072b6b2a5a271217072b6b2a5a27121707240a1b5b17340717031
private theorem box8141_11_gram14_checked : box8141_11_gram14.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box8141_11_gram14_run (by decide +kernel)

def box8141_11_gram12 : Tree 12 := .split 20 0x519872b6b2a5a285a18498648164964182b6b276619496b776b16194724096b7b19476b1b491b471 1 7 (74339267804975) box8141_11_gram13 box8141_11_gram14
private theorem box8141_11_gram12_checked : box8141_11_gram12.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box8141_11_gram12_run box8141_11_gram12_left_eq box8141_11_gram12_right_eq box8141_11_gram13_checked box8141_11_gram14_checked

def box8141_11_gram10 : Tree 12 := .split 24 0xb194b173b370b471b071b194b47151b8b194b473b173b370b097b07190312140b19881749043b0624371607140717031 1 9 (111774795839466) box8141_11_gram11 box8141_11_gram12
private theorem box8141_11_gram10_checked : box8141_11_gram10.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box8141_11_gram10_run box8141_11_gram10_left_eq box8141_11_gram10_right_eq box8141_11_gram11_checked box8141_11_gram12_checked

def box8141_11_gram8 : Tree 12 := .split 7 0x72b6b2a5a28582b6b27676b1b198 1 7 (67361653890707) box8141_11_gram9 box8141_11_gram10
private theorem box8141_11_gram8_checked : box8141_11_gram8.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box8141_11_gram8_run box8141_11_gram8_left_eq box8141_11_gram8_right_eq box8141_11_gram9_checked box8141_11_gram10_checked

def box8141_11_gram6 : Tree 12 := .split 5 0x7240b173907340717031 1 9 (101459875748052) box8141_11_gram7 box8141_11_gram8
private theorem box8141_11_gram6_checked : box8141_11_gram6.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box8141_11_gram6_run box8141_11_gram6_left_eq box8141_11_gram6_right_eq box8141_11_gram7_checked box8141_11_gram8_checked

def box8141_11_gram4 : Tree 12 := .split 1 0xb194 1 7 (53406426062171) box8141_11_gram5 box8141_11_gram6
private theorem box8141_11_gram4_checked : box8141_11_gram4.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box8141_11_gram4_run box8141_11_gram4_left_eq box8141_11_gram4_right_eq box8141_11_gram5_checked box8141_11_gram6_checked

def box8141_11_gram2 : Tree 12 := .split 6 0x96b7321076b996b740717031 1 9 (80830035565225) box8141_11_gram3 box8141_11_gram4
private theorem box8141_11_gram2_checked : box8141_11_gram2.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box8141_11_gram2_run box8141_11_gram2_left_eq box8141_11_gram2_right_eq box8141_11_gram3_checked box8141_11_gram4_checked

private def box8141_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram1_right.bind (run row8141Orientation.signs 7 0x76b996b776b996b776b996b78174))).map Grid.toRows)
private def box8141_11_gram15_run0 : Option (Grid 12) := box8141_11_gram15_run0Rows.map Grid.ofRows
private theorem box8141_11_gram15_run0_eq : (box8141_11_gram1_right.bind (run row8141Orientation.signs 7 0x76b996b776b996b776b996b78174)) = box8141_11_gram15_run0 := by decide +kernel

private theorem box8141_11_gram15_run : box8141_11_gram1_right.bind (run row8141Orientation.signs 7 0x76b996b776b996b776b996b78174) = box8141_11_gram15_run0 :=
  box8141_11_gram15_run0_eq

private def box8141_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram15_run0 0 0 1 9 (80830035565225) false).map Grid.toRows)
private def box8141_11_gram15_left : Option (Grid 12) := box8141_11_gram15_leftRows.map Grid.ofRows
private theorem box8141_11_gram15_left_eq : splitChild? row8141Orientation.signs box8141_11_gram15_run0 0 0 1 9 (80830035565225) false = box8141_11_gram15_left := by decide +kernel

private def box8141_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram15_run0 0 0 1 9 (80830035565225) true).map Grid.toRows)
private def box8141_11_gram15_right : Option (Grid 12) := box8141_11_gram15_rightRows.map Grid.ofRows
private theorem box8141_11_gram15_right_eq : splitChild? row8141Orientation.signs box8141_11_gram15_run0 0 0 1 9 (80830035565225) true = box8141_11_gram15_right := by decide +kernel

private def box8141_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram15_left.bind (run row8141Orientation.signs 9 0x109393419041403143104031431040919031))).map Grid.toRows)
private def box8141_11_gram16_run0 : Option (Grid 12) := box8141_11_gram16_run0Rows.map Grid.ofRows
private theorem box8141_11_gram16_run0_eq : (box8141_11_gram15_left.bind (run row8141Orientation.signs 9 0x109393419041403143104031431040919031)) = box8141_11_gram16_run0 := by decide +kernel

private theorem box8141_11_gram16_run : box8141_11_gram15_left.bind (run row8141Orientation.signs 9 0x109393419041403143104031431040919031) = box8141_11_gram16_run0 :=
  box8141_11_gram16_run0_eq

def box8141_11_gram16 : Tree 12 := .close 9 0x109393419041403143104031431040919031
private theorem box8141_11_gram16_checked : box8141_11_gram16.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box8141_11_gram16_run (by decide +kernel)

private def box8141_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram15_right.bind (run row8141Orientation.signs 2 0xb198b194))).map Grid.toRows)
private def box8141_11_gram17_run0 : Option (Grid 12) := box8141_11_gram17_run0Rows.map Grid.ofRows
private theorem box8141_11_gram17_run0_eq : (box8141_11_gram15_right.bind (run row8141Orientation.signs 2 0xb198b194)) = box8141_11_gram17_run0 := by decide +kernel

private theorem box8141_11_gram17_run : box8141_11_gram15_right.bind (run row8141Orientation.signs 2 0xb198b194) = box8141_11_gram17_run0 :=
  box8141_11_gram17_run0_eq

private def box8141_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram17_run0 0 0 1 7 (105368160772697) false).map Grid.toRows)
private def box8141_11_gram17_left : Option (Grid 12) := box8141_11_gram17_leftRows.map Grid.ofRows
private theorem box8141_11_gram17_left_eq : splitChild? row8141Orientation.signs box8141_11_gram17_run0 0 0 1 7 (105368160772697) false = box8141_11_gram17_left := by decide +kernel

private def box8141_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram17_run0 0 0 1 7 (105368160772697) true).map Grid.toRows)
private def box8141_11_gram17_right : Option (Grid 12) := box8141_11_gram17_rightRows.map Grid.ofRows
private theorem box8141_11_gram17_right_eq : splitChild? row8141Orientation.signs box8141_11_gram17_run0 0 0 1 7 (105368160772697) true = box8141_11_gram17_right := by decide +kernel

private def box8141_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram17_left.bind (run row8141Orientation.signs 12 0x3210b061904180414031214051b8b1734371607140717031))).map Grid.toRows)
private def box8141_11_gram18_run0 : Option (Grid 12) := box8141_11_gram18_run0Rows.map Grid.ofRows
private theorem box8141_11_gram18_run0_eq : (box8141_11_gram17_left.bind (run row8141Orientation.signs 12 0x3210b061904180414031214051b8b1734371607140717031)) = box8141_11_gram18_run0 := by decide +kernel

private theorem box8141_11_gram18_run : box8141_11_gram17_left.bind (run row8141Orientation.signs 12 0x3210b061904180414031214051b8b1734371607140717031) = box8141_11_gram18_run0 :=
  box8141_11_gram18_run0_eq

private def box8141_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram18_run0 0 0 1 9 (101459875748052) false).map Grid.toRows)
private def box8141_11_gram18_left : Option (Grid 12) := box8141_11_gram18_leftRows.map Grid.ofRows
private theorem box8141_11_gram18_left_eq : splitChild? row8141Orientation.signs box8141_11_gram18_run0 0 0 1 9 (101459875748052) false = box8141_11_gram18_left := by decide +kernel

private def box8141_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram18_run0 0 0 1 9 (101459875748052) true).map Grid.toRows)
private def box8141_11_gram18_right : Option (Grid 12) := box8141_11_gram18_rightRows.map Grid.ofRows
private theorem box8141_11_gram18_right_eq : splitChild? row8141Orientation.signs box8141_11_gram18_run0 0 0 1 9 (101459875748052) true = box8141_11_gram18_right := by decide +kernel

private def box8141_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram18_left.bind (run row8141Orientation.signs 32 0x219551b292b1b26151902190b2a592a590859864b17396b1a2b180919641b32121903210a9b8a1b8b198509890b7a1b5619498648164b173806296b182913291b0716071b2619251964151902190b37076b9b1985198509890b7619498648164b17396b1b071925151902190b370b1985198509890b781b561949864b173b071b37096b7b0858041519076b950b8b198b098b09781948074809140919641924190419031))).map Grid.toRows)
private def box8141_11_gram19_run0 : Option (Grid 12) := box8141_11_gram19_run0Rows.map Grid.ofRows
private theorem box8141_11_gram19_run0_eq : (box8141_11_gram18_left.bind (run row8141Orientation.signs 32 0x219551b292b1b26151902190b2a592a590859864b17396b1a2b180919641b32121903210a9b8a1b8b198509890b7a1b5619498648164b173806296b182913291b0716071b2619251964151902190b37076b9b1985198509890b7619498648164b17396b1b071925151902190b370b1985198509890b781b561949864b173b071b37096b7b0858041519076b950b8b198b098b09781948074809140919641924190419031)) = box8141_11_gram19_run0 := by decide +kernel

private def box8141_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram19_run0.bind (run row8141Orientation.signs 32 0x219551b292b1b26151902190b2a592a590859864b17396b1a2b180919641b32121903210a9b8a1b8b198509890b7a1b5619498648164b173806296b182913291b0716071b2619251964151902190b37076b9b1985198509890b7619498648164b17396b1))).map Grid.toRows)
private def box8141_11_gram19_run32 : Option (Grid 12) := box8141_11_gram19_run32Rows.map Grid.ofRows
private theorem box8141_11_gram19_run32_eq : (box8141_11_gram19_run0.bind (run row8141Orientation.signs 32 0x219551b292b1b26151902190b2a592a590859864b17396b1a2b180919641b32121903210a9b8a1b8b198509890b7a1b5619498648164b173806296b182913291b0716071b2619251964151902190b37076b9b1985198509890b7619498648164b17396b1)) = box8141_11_gram19_run32 := by decide +kernel

private def box8141_11_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram19_run32.bind (run row8141Orientation.signs 18 0x219551b292b1b26151902190b2a592a590859864b17396b1a2b180919641b32121903210))).map Grid.toRows)
private def box8141_11_gram19_run64 : Option (Grid 12) := box8141_11_gram19_run64Rows.map Grid.ofRows
private theorem box8141_11_gram19_run64_eq : (box8141_11_gram19_run32.bind (run row8141Orientation.signs 18 0x219551b292b1b26151902190b2a592a590859864b17396b1a2b180919641b32121903210)) = box8141_11_gram19_run64 := by decide +kernel

private theorem box8141_11_gram19_run : box8141_11_gram18_left.bind (run row8141Orientation.signs 82 0x219551b292b1b26151902190b2a592a590859864b17396b1a2b180919641b32121903210a9b8a1b8b198509890b7a1b5619498648164b173806296b182913291b0716071b2619251964151902190b37076b9b1985198509890b7619498648164b17396b1b071925151902190b370b1985198509890b781b561949864b173b071b37096b7b0858041519076b950b8b198b098b09781948074809140919641924190419031) = box8141_11_gram19_run64 :=
  run_from_eq row8141Orientation.signs 32 50 0x219551b292b1b26151902190b2a592a590859864b17396b1a2b180919641b32121903210a9b8a1b8b198509890b7a1b5619498648164b173806296b182913291b0716071b2619251964151902190b37076b9b1985198509890b7619498648164b17396b1b071925151902190b370b1985198509890b781b561949864b173b071b37096b7b0858041519076b950b8b198b098b09781948074809140919641924190419031 box8141_11_gram19_run0_eq (run_from_eq row8141Orientation.signs 32 18 0x219551b292b1b26151902190b2a592a590859864b17396b1a2b180919641b32121903210a9b8a1b8b198509890b7a1b5619498648164b173806296b182913291b0716071b2619251964151902190b37076b9b1985198509890b7619498648164b17396b1 box8141_11_gram19_run32_eq (box8141_11_gram19_run64_eq))

def box8141_11_gram19 : Tree 12 := .close 82 0x219551b292b1b26151902190b2a592a590859864b17396b1a2b180919641b32121903210a9b8a1b8b198509890b7a1b5619498648164b173806296b182913291b0716071b2619251964151902190b37076b9b1985198509890b7619498648164b17396b1b071925151902190b370b1985198509890b781b561949864b173b071b37096b7b0858041519076b950b8b198b098b09781948074809140919641924190419031
private theorem box8141_11_gram19_checked : box8141_11_gram19.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box8141_11_gram19_run (by decide +kernel)

private theorem box8141_11_gram20_run : box8141_11_gram18_right.bind (run row8141Orientation.signs 0 0x0) = box8141_11_gram18_right :=
  run_from_zero row8141Orientation.signs 0 box8141_11_gram18_right

private def box8141_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram18_right 0 0 1 7 (93342521245970) false).map Grid.toRows)
private def box8141_11_gram20_left : Option (Grid 12) := box8141_11_gram20_leftRows.map Grid.ofRows
private theorem box8141_11_gram20_left_eq : splitChild? row8141Orientation.signs box8141_11_gram18_right 0 0 1 7 (93342521245970) false = box8141_11_gram20_left := by decide +kernel

private def box8141_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram18_right 0 0 1 7 (93342521245970) true).map Grid.toRows)
private def box8141_11_gram20_right : Option (Grid 12) := box8141_11_gram20_rightRows.map Grid.ofRows
private theorem box8141_11_gram20_right_eq : splitChild? row8141Orientation.signs box8141_11_gram18_right 0 0 1 7 (93342521245970) true = box8141_11_gram20_right := by decide +kernel

private def box8141_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram20_left.bind (run row8141Orientation.signs 30 0x72b6b471b194b473b173b370b071b194b473b173b37051b8b085b173b062b2a5a28582b6b2766071904180417240b073724376b14371807140717031))).map Grid.toRows)
private def box8141_11_gram21_run0 : Option (Grid 12) := box8141_11_gram21_run0Rows.map Grid.ofRows
private theorem box8141_11_gram21_run0_eq : (box8141_11_gram20_left.bind (run row8141Orientation.signs 30 0x72b6b471b194b473b173b370b071b194b473b173b37051b8b085b173b062b2a5a28582b6b2766071904180417240b073724376b14371807140717031)) = box8141_11_gram21_run0 := by decide +kernel

private theorem box8141_11_gram21_run : box8141_11_gram20_left.bind (run row8141Orientation.signs 30 0x72b6b471b194b473b173b370b071b194b473b173b37051b8b085b173b062b2a5a28582b6b2766071904180417240b073724376b14371807140717031) = box8141_11_gram21_run0 :=
  box8141_11_gram21_run0_eq

private def box8141_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram21_run0 0 0 1 9 (111774795839466) false).map Grid.toRows)
private def box8141_11_gram21_left : Option (Grid 12) := box8141_11_gram21_leftRows.map Grid.ofRows
private theorem box8141_11_gram21_left_eq : splitChild? row8141Orientation.signs box8141_11_gram21_run0 0 0 1 9 (111774795839466) false = box8141_11_gram21_left := by decide +kernel

private def box8141_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram21_run0 0 0 1 9 (111774795839466) true).map Grid.toRows)
private def box8141_11_gram21_right : Option (Grid 12) := box8141_11_gram21_rightRows.map Grid.ofRows
private theorem box8141_11_gram21_right_eq : splitChild? row8141Orientation.signs box8141_11_gram21_run0 0 0 1 9 (111774795839466) true = box8141_11_gram21_right := by decide +kernel

private def box8141_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram21_left.bind (run row8141Orientation.signs 32 0x219551b292b1b2612170724074a872b6b2a5a2b1219087b9a1b8b198b276a1b59864816476b1925196415190b19851986194986496b140919641904190312170))).map Grid.toRows)
private def box8141_11_gram22_run0 : Option (Grid 12) := box8141_11_gram22_run0Rows.map Grid.ofRows
private theorem box8141_11_gram22_run0_eq : (box8141_11_gram21_left.bind (run row8141Orientation.signs 32 0x219551b292b1b2612170724074a872b6b2a5a2b1219087b9a1b8b198b276a1b59864816476b1925196415190b19851986194986496b140919641904190312170)) = box8141_11_gram22_run0 := by decide +kernel

private theorem box8141_11_gram22_run : box8141_11_gram21_left.bind (run row8141Orientation.signs 32 0x219551b292b1b2612170724074a872b6b2a5a2b1219087b9a1b8b198b276a1b59864816476b1925196415190b19851986194986496b140919641904190312170) = box8141_11_gram22_run0 :=
  box8141_11_gram22_run0_eq

def box8141_11_gram22 : Tree 12 := .close 32 0x219551b292b1b2612170724074a872b6b2a5a2b1219087b9a1b8b198b276a1b59864816476b1925196415190b19851986194986496b140919641904190312170
private theorem box8141_11_gram22_checked : box8141_11_gram22.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box8141_11_gram22_run (by decide +kernel)

private def box8141_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram21_right.bind (run row8141Orientation.signs 4 0x619496b1b194b491))).map Grid.toRows)
private def box8141_11_gram23_run0 : Option (Grid 12) := box8141_11_gram23_run0Rows.map Grid.ofRows
private theorem box8141_11_gram23_run0_eq : (box8141_11_gram21_right.bind (run row8141Orientation.signs 4 0x619496b1b194b491)) = box8141_11_gram23_run0 := by decide +kernel

private theorem box8141_11_gram23_run : box8141_11_gram21_right.bind (run row8141Orientation.signs 4 0x619496b1b194b491) = box8141_11_gram23_run0 :=
  box8141_11_gram23_run0_eq

private def box8141_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram23_run0 0 0 1 7 (87329701482607) false).map Grid.toRows)
private def box8141_11_gram23_left : Option (Grid 12) := box8141_11_gram23_leftRows.map Grid.ofRows
private theorem box8141_11_gram23_left_eq : splitChild? row8141Orientation.signs box8141_11_gram23_run0 0 0 1 7 (87329701482607) false = box8141_11_gram23_left := by decide +kernel

private def box8141_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram23_run0 0 0 1 7 (87329701482607) true).map Grid.toRows)
private def box8141_11_gram23_right : Option (Grid 12) := box8141_11_gram23_rightRows.map Grid.ofRows
private theorem box8141_11_gram23_right_eq : splitChild? row8141Orientation.signs box8141_11_gram23_run0 0 0 1 7 (87329701482607) true = box8141_11_gram23_right := by decide +kernel

private def box8141_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram23_left.bind (run row8141Orientation.signs 32 0x50b25092b072b26192412170721090b772b621b6b2a592a5ba52b052a2b1a971b2612170a1b872b6a1b5b2a5816451b2a271b261217072b6b2a5a285619450b896b782b6b276a1b5806276b15190724051b850b890b7b1738091b371b07190718071607140717031))).map Grid.toRows)
private def box8141_11_gram24_run0 : Option (Grid 12) := box8141_11_gram24_run0Rows.map Grid.ofRows
private theorem box8141_11_gram24_run0_eq : (box8141_11_gram23_left.bind (run row8141Orientation.signs 32 0x50b25092b072b26192412170721090b772b621b6b2a592a5ba52b052a2b1a971b2612170a1b872b6a1b5b2a5816451b2a271b261217072b6b2a5a285619450b896b782b6b276a1b5806276b15190724051b850b890b7b1738091b371b07190718071607140717031)) = box8141_11_gram24_run0 := by decide +kernel

private def box8141_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram24_run0.bind (run row8141Orientation.signs 20 0x50b25092b072b26192412170721090b772b621b6b2a592a5ba52b052a2b1a971b2612170a1b872b6))).map Grid.toRows)
private def box8141_11_gram24_run32 : Option (Grid 12) := box8141_11_gram24_run32Rows.map Grid.ofRows
private theorem box8141_11_gram24_run32_eq : (box8141_11_gram24_run0.bind (run row8141Orientation.signs 20 0x50b25092b072b26192412170721090b772b621b6b2a592a5ba52b052a2b1a971b2612170a1b872b6)) = box8141_11_gram24_run32 := by decide +kernel

private theorem box8141_11_gram24_run : box8141_11_gram23_left.bind (run row8141Orientation.signs 52 0x50b25092b072b26192412170721090b772b621b6b2a592a5ba52b052a2b1a971b2612170a1b872b6a1b5b2a5816451b2a271b261217072b6b2a5a285619450b896b782b6b276a1b5806276b15190724051b850b890b7b1738091b371b07190718071607140717031) = box8141_11_gram24_run32 :=
  run_from_eq row8141Orientation.signs 32 20 0x50b25092b072b26192412170721090b772b621b6b2a592a5ba52b052a2b1a971b2612170a1b872b6a1b5b2a5816451b2a271b261217072b6b2a5a285619450b896b782b6b276a1b5806276b15190724051b850b890b7b1738091b371b07190718071607140717031 box8141_11_gram24_run0_eq (box8141_11_gram24_run32_eq)

def box8141_11_gram24 : Tree 12 := .close 52 0x50b25092b072b26192412170721090b772b621b6b2a592a5ba52b052a2b1a971b2612170a1b872b6a1b5b2a5816451b2a271b261217072b6b2a5a285619450b896b782b6b276a1b5806276b15190724051b850b890b7b1738091b371b07190718071607140717031
private theorem box8141_11_gram24_checked : box8141_11_gram24.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box8141_11_gram24_run (by decide +kernel)

private def box8141_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram23_right.bind (run row8141Orientation.signs 30 0x50b25092b072b26192412170721072b621b6b2a592a5a2b1a971b261a1b8a1b58164619496b151902170724051b850b890b7b197b071907140717031))).map Grid.toRows)
private def box8141_11_gram25_run0 : Option (Grid 12) := box8141_11_gram25_run0Rows.map Grid.ofRows
private theorem box8141_11_gram25_run0_eq : (box8141_11_gram23_right.bind (run row8141Orientation.signs 30 0x50b25092b072b26192412170721072b621b6b2a592a5a2b1a971b261a1b8a1b58164619496b151902170724051b850b890b7b197b071907140717031)) = box8141_11_gram25_run0 := by decide +kernel

private theorem box8141_11_gram25_run : box8141_11_gram23_right.bind (run row8141Orientation.signs 30 0x50b25092b072b26192412170721072b621b6b2a592a5a2b1a971b261a1b8a1b58164619496b151902170724051b850b890b7b197b071907140717031) = box8141_11_gram25_run0 :=
  box8141_11_gram25_run0_eq

def box8141_11_gram25 : Tree 12 := .close 30 0x50b25092b072b26192412170721072b621b6b2a592a5a2b1a971b261a1b8a1b58164619496b151902170724051b850b890b7b197b071907140717031
private theorem box8141_11_gram25_checked : box8141_11_gram25.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box8141_11_gram25_run (by decide +kernel)

def box8141_11_gram23 : Tree 12 := .split 4 0x619496b1b194b491 1 7 (87329701482607) box8141_11_gram24 box8141_11_gram25
private theorem box8141_11_gram23_checked : box8141_11_gram23.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box8141_11_gram23_run box8141_11_gram23_left_eq box8141_11_gram23_right_eq box8141_11_gram24_checked box8141_11_gram25_checked

def box8141_11_gram21 : Tree 12 := .split 30 0x72b6b471b194b473b173b370b071b194b473b173b37051b8b085b173b062b2a5a28582b6b2766071904180417240b073724376b14371807140717031 1 9 (111774795839466) box8141_11_gram22 box8141_11_gram23
private theorem box8141_11_gram21_checked : box8141_11_gram21.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box8141_11_gram21_run box8141_11_gram21_left_eq box8141_11_gram21_right_eq box8141_11_gram22_checked box8141_11_gram23_checked

private def box8141_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram20_right.bind (run row8141Orientation.signs 32 0x6194b17396b1b371b194b470b370b071b173b370b085b062b2a5a28582b6b2766071724050b876b180414031b197b09781748074724343719071407174317031))).map Grid.toRows)
private def box8141_11_gram26_run0 : Option (Grid 12) := box8141_11_gram26_run0Rows.map Grid.ofRows
private theorem box8141_11_gram26_run0_eq : (box8141_11_gram20_right.bind (run row8141Orientation.signs 32 0x6194b17396b1b371b194b470b370b071b173b370b085b062b2a5a28582b6b2766071724050b876b180414031b197b09781748074724343719071407174317031)) = box8141_11_gram26_run0 := by decide +kernel

private theorem box8141_11_gram26_run : box8141_11_gram20_right.bind (run row8141Orientation.signs 32 0x6194b17396b1b371b194b470b370b071b173b370b085b062b2a5a28582b6b2766071724050b876b180414031b197b09781748074724343719071407174317031) = box8141_11_gram26_run0 :=
  box8141_11_gram26_run0_eq

private def box8141_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram26_run0 0 0 1 9 (111774795839466) false).map Grid.toRows)
private def box8141_11_gram26_left : Option (Grid 12) := box8141_11_gram26_leftRows.map Grid.ofRows
private theorem box8141_11_gram26_left_eq : splitChild? row8141Orientation.signs box8141_11_gram26_run0 0 0 1 9 (111774795839466) false = box8141_11_gram26_left := by decide +kernel

private def box8141_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram26_run0 0 0 1 9 (111774795839466) true).map Grid.toRows)
private def box8141_11_gram26_right : Option (Grid 12) := box8141_11_gram26_rightRows.map Grid.ofRows
private theorem box8141_11_gram26_right_eq : splitChild? row8141Orientation.signs box8141_11_gram26_run0 0 0 1 9 (111774795839466) true = box8141_11_gram26_right := by decide +kernel

private def box8141_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram26_left.bind (run row8141Orientation.signs 32 0x219551b2b16292b1b261519021707240509872b642b621b6b2a5a243b4918091a471a3714371321074b9a1b874a8b19890b7a1b5a1848164217087b9a49851986194986496b1b491726196419031))).map Grid.toRows)
private def box8141_11_gram27_run0 : Option (Grid 12) := box8141_11_gram27_run0Rows.map Grid.ofRows
private theorem box8141_11_gram27_run0_eq : (box8141_11_gram26_left.bind (run row8141Orientation.signs 32 0x219551b2b16292b1b261519021707240509872b642b621b6b2a5a243b4918091a471a3714371321074b9a1b874a8b19890b7a1b5a1848164217087b9a49851986194986496b1b491726196419031)) = box8141_11_gram27_run0 := by decide +kernel

private def box8141_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram27_run0.bind (run row8141Orientation.signs 7 0x219551b2b16292b1b26151902170))).map Grid.toRows)
private def box8141_11_gram27_run32 : Option (Grid 12) := box8141_11_gram27_run32Rows.map Grid.ofRows
private theorem box8141_11_gram27_run32_eq : (box8141_11_gram27_run0.bind (run row8141Orientation.signs 7 0x219551b2b16292b1b26151902170)) = box8141_11_gram27_run32 := by decide +kernel

private theorem box8141_11_gram27_run : box8141_11_gram26_left.bind (run row8141Orientation.signs 39 0x219551b2b16292b1b261519021707240509872b642b621b6b2a5a243b4918091a471a3714371321074b9a1b874a8b19890b7a1b5a1848164217087b9a49851986194986496b1b491726196419031) = box8141_11_gram27_run32 :=
  run_from_eq row8141Orientation.signs 32 7 0x219551b2b16292b1b261519021707240509872b642b621b6b2a5a243b4918091a471a3714371321074b9a1b874a8b19890b7a1b5a1848164217087b9a49851986194986496b1b491726196419031 box8141_11_gram27_run0_eq (box8141_11_gram27_run32_eq)

def box8141_11_gram27 : Tree 12 := .close 39 0x219551b2b16292b1b261519021707240509872b642b621b6b2a5a243b4918091a471a3714371321074b9a1b874a8b19890b7a1b5a1848164217087b9a49851986194986496b1b491726196419031
private theorem box8141_11_gram27_checked : box8141_11_gram27.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram26_left = true :=
  Tree.checkToFrom_close_eq box8141_11_gram27_run (by decide +kernel)

private def box8141_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram26_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_11_gram28_run0 : Option (Grid 12) := box8141_11_gram28_run0Rows.map Grid.ofRows
private theorem box8141_11_gram28_run0_eq : (box8141_11_gram26_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_11_gram28_run0 := by decide +kernel

private theorem box8141_11_gram28_run : box8141_11_gram26_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_11_gram28_run0 :=
  box8141_11_gram28_run0_eq

def box8141_11_gram28 : Tree 12 := .close 1 0x9071
private theorem box8141_11_gram28_checked : box8141_11_gram28.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box8141_11_gram28_run (by decide +kernel)

def box8141_11_gram26 : Tree 12 := .split 32 0x6194b17396b1b371b194b470b370b071b173b370b085b062b2a5a28582b6b2766071724050b876b180414031b197b09781748074724343719071407174317031 1 9 (111774795839466) box8141_11_gram27 box8141_11_gram28
private theorem box8141_11_gram26_checked : box8141_11_gram26.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box8141_11_gram26_run box8141_11_gram26_left_eq box8141_11_gram26_right_eq box8141_11_gram27_checked box8141_11_gram28_checked

def box8141_11_gram20 : Tree 12 := .split 0 0x0 1 7 (93342521245970) box8141_11_gram21 box8141_11_gram26
private theorem box8141_11_gram20_checked : box8141_11_gram20.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box8141_11_gram20_run box8141_11_gram20_left_eq box8141_11_gram20_right_eq box8141_11_gram21_checked box8141_11_gram26_checked

def box8141_11_gram18 : Tree 12 := .split 12 0x3210b061904180414031214051b8b1734371607140717031 1 9 (101459875748052) box8141_11_gram19 box8141_11_gram20
private theorem box8141_11_gram18_checked : box8141_11_gram18.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box8141_11_gram18_run box8141_11_gram18_left_eq box8141_11_gram18_right_eq box8141_11_gram19_checked box8141_11_gram20_checked

private def box8141_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram17_right.bind (run row8141Orientation.signs 1 0x1073))).map Grid.toRows)
private def box8141_11_gram29_run0 : Option (Grid 12) := box8141_11_gram29_run0Rows.map Grid.ofRows
private theorem box8141_11_gram29_run0_eq : (box8141_11_gram17_right.bind (run row8141Orientation.signs 1 0x1073)) = box8141_11_gram29_run0 := by decide +kernel

private theorem box8141_11_gram29_run : box8141_11_gram17_right.bind (run row8141Orientation.signs 1 0x1073) = box8141_11_gram29_run0 :=
  box8141_11_gram29_run0_eq

def box8141_11_gram29 : Tree 12 := .close 1 0x1073
private theorem box8141_11_gram29_checked : box8141_11_gram29.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box8141_11_gram29_run (by decide +kernel)

def box8141_11_gram17 : Tree 12 := .split 2 0xb198b194 1 7 (105368160772697) box8141_11_gram18 box8141_11_gram29
private theorem box8141_11_gram17_checked : box8141_11_gram17.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box8141_11_gram17_run box8141_11_gram17_left_eq box8141_11_gram17_right_eq box8141_11_gram18_checked box8141_11_gram29_checked

def box8141_11_gram15 : Tree 12 := .split 7 0x76b996b776b996b776b996b78174 1 9 (80830035565225) box8141_11_gram16 box8141_11_gram17
private theorem box8141_11_gram15_checked : box8141_11_gram15.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box8141_11_gram15_run box8141_11_gram15_left_eq box8141_11_gram15_right_eq box8141_11_gram16_checked box8141_11_gram17_checked

def box8141_11_gram1 : Tree 12 := .split 1 0x76b9 1 7 (81316881719244) box8141_11_gram2 box8141_11_gram15
theorem box8141_11_gram1_checked : box8141_11_gram1.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box8141_11_gram1_run box8141_11_gram1_left_eq box8141_11_gram1_right_eq box8141_11_gram2_checked box8141_11_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

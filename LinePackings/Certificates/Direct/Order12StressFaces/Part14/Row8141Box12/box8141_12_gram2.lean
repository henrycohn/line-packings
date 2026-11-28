module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box12.Bounds

/-! # Gram checks for row 8141 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram1_left.bind (run row8141Orientation.signs 10 0x96b776b996b7321076b996b776b996b740717031))).map Grid.toRows)
private def box8141_12_gram2_run0 : Option (Grid 12) := box8141_12_gram2_run0Rows.map Grid.ofRows
private theorem box8141_12_gram2_run0_eq : (box8141_12_gram1_left.bind (run row8141Orientation.signs 10 0x96b776b996b7321076b996b776b996b740717031)) = box8141_12_gram2_run0 := by decide +kernel

private theorem box8141_12_gram2_run : box8141_12_gram1_left.bind (run row8141Orientation.signs 10 0x96b776b996b7321076b996b776b996b740717031) = box8141_12_gram2_run0 :=
  box8141_12_gram2_run0_eq

private def box8141_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram2_run0 0 0 1 9 (82366402390429) false).map Grid.toRows)
private def box8141_12_gram2_left : Option (Grid 12) := box8141_12_gram2_leftRows.map Grid.ofRows
private theorem box8141_12_gram2_left_eq : splitChild? row8141Orientation.signs box8141_12_gram2_run0 0 0 1 9 (82366402390429) false = box8141_12_gram2_left := by decide +kernel

private def box8141_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram2_run0 0 0 1 9 (82366402390429) true).map Grid.toRows)
private def box8141_12_gram2_right : Option (Grid 12) := box8141_12_gram2_rightRows.map Grid.ofRows
private theorem box8141_12_gram2_right_eq : splitChild? row8141Orientation.signs box8141_12_gram2_run0 0 0 1 9 (82366402390429) true = box8141_12_gram2_right := by decide +kernel

private def box8141_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram2_left.bind (run row8141Orientation.signs 8 0x40919071407170419130409190419031))).map Grid.toRows)
private def box8141_12_gram3_run0 : Option (Grid 12) := box8141_12_gram3_run0Rows.map Grid.ofRows
private theorem box8141_12_gram3_run0_eq : (box8141_12_gram2_left.bind (run row8141Orientation.signs 8 0x40919071407170419130409190419031)) = box8141_12_gram3_run0 := by decide +kernel

private theorem box8141_12_gram3_run : box8141_12_gram2_left.bind (run row8141Orientation.signs 8 0x40919071407170419130409190419031) = box8141_12_gram3_run0 :=
  box8141_12_gram3_run0_eq

def box8141_12_gram3 : Tree 12 := .close 8 0x40919071407170419130409190419031
private theorem box8141_12_gram3_checked : box8141_12_gram3.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box8141_12_gram3_run (by decide +kernel)

private def box8141_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram2_right.bind (run row8141Orientation.signs 3 0xb198b1945194))).map Grid.toRows)
private def box8141_12_gram4_run0 : Option (Grid 12) := box8141_12_gram4_run0Rows.map Grid.ofRows
private theorem box8141_12_gram4_run0_eq : (box8141_12_gram2_right.bind (run row8141Orientation.signs 3 0xb198b1945194)) = box8141_12_gram4_run0 := by decide +kernel

private theorem box8141_12_gram4_run : box8141_12_gram2_right.bind (run row8141Orientation.signs 3 0xb198b1945194) = box8141_12_gram4_run0 :=
  box8141_12_gram4_run0_eq

private def box8141_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram4_run0 0 0 1 7 (54158841499624) false).map Grid.toRows)
private def box8141_12_gram4_left : Option (Grid 12) := box8141_12_gram4_leftRows.map Grid.ofRows
private theorem box8141_12_gram4_left_eq : splitChild? row8141Orientation.signs box8141_12_gram4_run0 0 0 1 7 (54158841499624) false = box8141_12_gram4_left := by decide +kernel

private def box8141_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram4_run0 0 0 1 7 (54158841499624) true).map Grid.toRows)
private def box8141_12_gram4_right : Option (Grid 12) := box8141_12_gram4_rightRows.map Grid.ofRows
private theorem box8141_12_gram4_right_eq : splitChild? row8141Orientation.signs box8141_12_gram4_run0 0 0 1 7 (54158841499624) true = box8141_12_gram4_right := by decide +kernel

private def box8141_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram4_left.bind (run row8141Orientation.signs 17 0x976176b996b761977196917661947691967176b996b776b996b7967176b996b1b197))).map Grid.toRows)
private def box8141_12_gram5_run0 : Option (Grid 12) := box8141_12_gram5_run0Rows.map Grid.ofRows
private theorem box8141_12_gram5_run0_eq : (box8141_12_gram4_left.bind (run row8141Orientation.signs 17 0x976176b996b761977196917661947691967176b996b776b996b7967176b996b1b197)) = box8141_12_gram5_run0 := by decide +kernel

private theorem box8141_12_gram5_run : box8141_12_gram4_left.bind (run row8141Orientation.signs 17 0x976176b996b761977196917661947691967176b996b776b996b7967176b996b1b197) = box8141_12_gram5_run0 :=
  box8141_12_gram5_run0_eq

def box8141_12_gram5 : Tree 12 := .close 17 0x976176b996b761977196917661947691967176b996b776b996b7967176b996b1b197
private theorem box8141_12_gram5_checked : box8141_12_gram5.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box8141_12_gram5_run (by decide +kernel)

private def box8141_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram4_right.bind (run row8141Orientation.signs 9 0xb2a5a28582b6b27680417240907340717031))).map Grid.toRows)
private def box8141_12_gram6_run0 : Option (Grid 12) := box8141_12_gram6_run0Rows.map Grid.ofRows
private theorem box8141_12_gram6_run0_eq : (box8141_12_gram4_right.bind (run row8141Orientation.signs 9 0xb2a5a28582b6b27680417240907340717031)) = box8141_12_gram6_run0 := by decide +kernel

private theorem box8141_12_gram6_run : box8141_12_gram4_right.bind (run row8141Orientation.signs 9 0xb2a5a28582b6b27680417240907340717031) = box8141_12_gram6_run0 :=
  box8141_12_gram6_run0_eq

private def box8141_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram6_run0 0 0 1 9 (102585388128840) false).map Grid.toRows)
private def box8141_12_gram6_left : Option (Grid 12) := box8141_12_gram6_leftRows.map Grid.ofRows
private theorem box8141_12_gram6_left_eq : splitChild? row8141Orientation.signs box8141_12_gram6_run0 0 0 1 9 (102585388128840) false = box8141_12_gram6_left := by decide +kernel

private def box8141_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram6_run0 0 0 1 9 (102585388128840) true).map Grid.toRows)
private def box8141_12_gram6_right : Option (Grid 12) := box8141_12_gram6_rightRows.map Grid.ofRows
private theorem box8141_12_gram6_right_eq : splitChild? row8141Orientation.signs box8141_12_gram6_run0 0 0 1 9 (102585388128840) true = box8141_12_gram6_right := by decide +kernel

private def box8141_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram6_left.bind (run row8141Orientation.signs 4 0x1073709190419031))).map Grid.toRows)
private def box8141_12_gram7_run0 : Option (Grid 12) := box8141_12_gram7_run0Rows.map Grid.ofRows
private theorem box8141_12_gram7_run0_eq : (box8141_12_gram6_left.bind (run row8141Orientation.signs 4 0x1073709190419031)) = box8141_12_gram7_run0 := by decide +kernel

private theorem box8141_12_gram7_run : box8141_12_gram6_left.bind (run row8141Orientation.signs 4 0x1073709190419031) = box8141_12_gram7_run0 :=
  box8141_12_gram7_run0_eq

def box8141_12_gram7 : Tree 12 := .close 4 0x1073709190419031
private theorem box8141_12_gram7_checked : box8141_12_gram7.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box8141_12_gram7_run (by decide +kernel)

private theorem box8141_12_gram8_run : box8141_12_gram6_right.bind (run row8141Orientation.signs 0 0x0) = box8141_12_gram6_right :=
  run_from_zero row8141Orientation.signs 0 box8141_12_gram6_right

private def box8141_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram6_right 0 0 1 7 (67944181507207) false).map Grid.toRows)
private def box8141_12_gram8_left : Option (Grid 12) := box8141_12_gram8_leftRows.map Grid.ofRows
private theorem box8141_12_gram8_left_eq : splitChild? row8141Orientation.signs box8141_12_gram6_right 0 0 1 7 (67944181507207) false = box8141_12_gram8_left := by decide +kernel

private def box8141_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram6_right 0 0 1 7 (67944181507207) true).map Grid.toRows)
private def box8141_12_gram8_right : Option (Grid 12) := box8141_12_gram8_rightRows.map Grid.ofRows
private theorem box8141_12_gram8_right_eq : splitChild? row8141Orientation.signs box8141_12_gram6_right 0 0 1 7 (67944181507207) true = box8141_12_gram8_right := by decide +kernel

private def box8141_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram8_left.bind (run row8141Orientation.signs 32 0x60526591607151905198509896b76197809561949864506276919671607176b9509896b76194617498647691749180919671903196b793b791b781966194b17376b19071b37051b996b790b7b17376b1b071b32132402140b197b1739073b06280624371607140717031))).map Grid.toRows)
private def box8141_12_gram9_run0 : Option (Grid 12) := box8141_12_gram9_run0Rows.map Grid.ofRows
private theorem box8141_12_gram9_run0_eq : (box8141_12_gram8_left.bind (run row8141Orientation.signs 32 0x60526591607151905198509896b76197809561949864506276919671607176b9509896b76194617498647691749180919671903196b793b791b781966194b17376b19071b37051b996b790b7b17376b1b071b32132402140b197b1739073b06280624371607140717031)) = box8141_12_gram9_run0 := by decide +kernel

private def box8141_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram9_run0.bind (run row8141Orientation.signs 21 0x60526591607151905198509896b76197809561949864506276919671607176b9509896b7619461749864))).map Grid.toRows)
private def box8141_12_gram9_run32 : Option (Grid 12) := box8141_12_gram9_run32Rows.map Grid.ofRows
private theorem box8141_12_gram9_run32_eq : (box8141_12_gram9_run0.bind (run row8141Orientation.signs 21 0x60526591607151905198509896b76197809561949864506276919671607176b9509896b7619461749864)) = box8141_12_gram9_run32 := by decide +kernel

private theorem box8141_12_gram9_run : box8141_12_gram8_left.bind (run row8141Orientation.signs 53 0x60526591607151905198509896b76197809561949864506276919671607176b9509896b76194617498647691749180919671903196b793b791b781966194b17376b19071b37051b996b790b7b17376b1b071b32132402140b197b1739073b06280624371607140717031) = box8141_12_gram9_run32 :=
  run_from_eq row8141Orientation.signs 32 21 0x60526591607151905198509896b76197809561949864506276919671607176b9509896b76194617498647691749180919671903196b793b791b781966194b17376b19071b37051b996b790b7b17376b1b071b32132402140b197b1739073b06280624371607140717031 box8141_12_gram9_run0_eq (box8141_12_gram9_run32_eq)

def box8141_12_gram9 : Tree 12 := .close 53 0x60526591607151905198509896b76197809561949864506276919671607176b9509896b76194617498647691749180919671903196b793b791b781966194b17376b19071b37051b996b790b7b17376b1b071b32132402140b197b1739073b06280624371607140717031
private theorem box8141_12_gram9_checked : box8141_12_gram9.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box8141_12_gram9_run (by decide +kernel)

private def box8141_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram8_right.bind (run row8141Orientation.signs 19 0x51b8b173b071b370b085b1738091904190312140b19881749043b06280624371607140717031))).map Grid.toRows)
private def box8141_12_gram10_run0 : Option (Grid 12) := box8141_12_gram10_run0Rows.map Grid.ofRows
private theorem box8141_12_gram10_run0_eq : (box8141_12_gram8_right.bind (run row8141Orientation.signs 19 0x51b8b173b071b370b085b1738091904190312140b19881749043b06280624371607140717031)) = box8141_12_gram10_run0 := by decide +kernel

private theorem box8141_12_gram10_run : box8141_12_gram8_right.bind (run row8141Orientation.signs 19 0x51b8b173b071b370b085b1738091904190312140b19881749043b06280624371607140717031) = box8141_12_gram10_run0 :=
  box8141_12_gram10_run0_eq

private def box8141_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram10_run0 0 0 1 9 (112694880998045) false).map Grid.toRows)
private def box8141_12_gram10_left : Option (Grid 12) := box8141_12_gram10_leftRows.map Grid.ofRows
private theorem box8141_12_gram10_left_eq : splitChild? row8141Orientation.signs box8141_12_gram10_run0 0 0 1 9 (112694880998045) false = box8141_12_gram10_left := by decide +kernel

private def box8141_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram10_run0 0 0 1 9 (112694880998045) true).map Grid.toRows)
private def box8141_12_gram10_right : Option (Grid 12) := box8141_12_gram10_rightRows.map Grid.ofRows
private theorem box8141_12_gram10_right_eq : splitChild? row8141Orientation.signs box8141_12_gram10_run0 0 0 1 9 (112694880998045) true = box8141_12_gram10_right := by decide +kernel

private def box8141_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram10_left.bind (run row8141Orientation.signs 9 0x1093907190b7b071b197b194b47374914391))).map Grid.toRows)
private def box8141_12_gram11_run0 : Option (Grid 12) := box8141_12_gram11_run0Rows.map Grid.ofRows
private theorem box8141_12_gram11_run0_eq : (box8141_12_gram10_left.bind (run row8141Orientation.signs 9 0x1093907190b7b071b197b194b47374914391)) = box8141_12_gram11_run0 := by decide +kernel

private theorem box8141_12_gram11_run : box8141_12_gram10_left.bind (run row8141Orientation.signs 9 0x1093907190b7b071b197b194b47374914391) = box8141_12_gram11_run0 :=
  box8141_12_gram11_run0_eq

def box8141_12_gram11 : Tree 12 := .close 9 0x1093907190b7b071b197b194b47374914391
private theorem box8141_12_gram11_checked : box8141_12_gram11.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box8141_12_gram11_run (by decide +kernel)

private def box8141_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram10_right.bind (run row8141Orientation.signs 20 0xb194b491b471b194b471b173b370b071b194b471b194b473b173b370b071b194b473b1739031b370))).map Grid.toRows)
private def box8141_12_gram12_run0 : Option (Grid 12) := box8141_12_gram12_run0Rows.map Grid.ofRows
private theorem box8141_12_gram12_run0_eq : (box8141_12_gram10_right.bind (run row8141Orientation.signs 20 0xb194b491b471b194b471b173b370b071b194b471b194b473b173b370b071b194b473b1739031b370)) = box8141_12_gram12_run0 := by decide +kernel

private theorem box8141_12_gram12_run : box8141_12_gram10_right.bind (run row8141Orientation.signs 20 0xb194b491b471b194b471b173b370b071b194b471b194b473b173b370b071b194b473b1739031b370) = box8141_12_gram12_run0 :=
  box8141_12_gram12_run0_eq

private def box8141_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram12_run0 0 0 1 7 (74836851510998) false).map Grid.toRows)
private def box8141_12_gram12_left : Option (Grid 12) := box8141_12_gram12_leftRows.map Grid.ofRows
private theorem box8141_12_gram12_left_eq : splitChild? row8141Orientation.signs box8141_12_gram12_run0 0 0 1 7 (74836851510998) false = box8141_12_gram12_left := by decide +kernel

private def box8141_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram12_run0 0 0 1 7 (74836851510998) true).map Grid.toRows)
private def box8141_12_gram12_right : Option (Grid 12) := box8141_12_gram12_rightRows.map Grid.ofRows
private theorem box8141_12_gram12_right_eq : splitChild? row8141Orientation.signs box8141_12_gram12_run0 0 0 1 7 (74836851510998) true = box8141_12_gram12_right := by decide +kernel

private def box8141_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram12_left.bind (run row8141Orientation.signs 32 0x87a0874074a880a78764a05276b1a2b1ba71407121707240a1b874a8509872b6b276a1b5b2a5a2856194a184876481648062506276b18091724074b9519896b790b78276619460749864876496b176b1b491b0714071724096b7b197b17376b1749140717031))).map Grid.toRows)
private def box8141_12_gram13_run0 : Option (Grid 12) := box8141_12_gram13_run0Rows.map Grid.ofRows
private theorem box8141_12_gram13_run0_eq : (box8141_12_gram12_left.bind (run row8141Orientation.signs 32 0x87a0874074a880a78764a05276b1a2b1ba71407121707240a1b874a8509872b6b276a1b5b2a5a2856194a184876481648062506276b18091724074b9519896b790b78276619460749864876496b176b1b491b0714071724096b7b197b17376b1749140717031)) = box8141_12_gram13_run0 := by decide +kernel

private def box8141_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram13_run0.bind (run row8141Orientation.signs 19 0x87a0874074a880a78764a05276b1a2b1ba71407121707240a1b874a8509872b6b276a1b5b2a5))).map Grid.toRows)
private def box8141_12_gram13_run32 : Option (Grid 12) := box8141_12_gram13_run32Rows.map Grid.ofRows
private theorem box8141_12_gram13_run32_eq : (box8141_12_gram13_run0.bind (run row8141Orientation.signs 19 0x87a0874074a880a78764a05276b1a2b1ba71407121707240a1b874a8509872b6b276a1b5b2a5)) = box8141_12_gram13_run32 := by decide +kernel

private theorem box8141_12_gram13_run : box8141_12_gram12_left.bind (run row8141Orientation.signs 51 0x87a0874074a880a78764a05276b1a2b1ba71407121707240a1b874a8509872b6b276a1b5b2a5a2856194a184876481648062506276b18091724074b9519896b790b78276619460749864876496b176b1b491b0714071724096b7b197b17376b1749140717031) = box8141_12_gram13_run32 :=
  run_from_eq row8141Orientation.signs 32 19 0x87a0874074a880a78764a05276b1a2b1ba71407121707240a1b874a8509872b6b276a1b5b2a5a2856194a184876481648062506276b18091724074b9519896b790b78276619460749864876496b176b1b491b0714071724096b7b197b17376b1749140717031 box8141_12_gram13_run0_eq (box8141_12_gram13_run32_eq)

def box8141_12_gram13 : Tree 12 := .close 51 0x87a0874074a880a78764a05276b1a2b1ba71407121707240a1b874a8509872b6b276a1b5b2a5a2856194a184876481648062506276b18091724074b9519896b790b78276619460749864876496b176b1b491b0714071724096b7b197b17376b1749140717031
private theorem box8141_12_gram13_checked : box8141_12_gram13.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box8141_12_gram13_run (by decide +kernel)

private def box8141_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram12_right.bind (run row8141Orientation.signs 12 0x96b7a28576b182b6b2766194724096b7b17376b140717031))).map Grid.toRows)
private def box8141_12_gram14_run0 : Option (Grid 12) := box8141_12_gram14_run0Rows.map Grid.ofRows
private theorem box8141_12_gram14_run0_eq : (box8141_12_gram12_right.bind (run row8141Orientation.signs 12 0x96b7a28576b182b6b2766194724096b7b17376b140717031)) = box8141_12_gram14_run0 := by decide +kernel

private theorem box8141_12_gram14_run : box8141_12_gram12_right.bind (run row8141Orientation.signs 12 0x96b7a28576b182b6b2766194724096b7b17376b140717031) = box8141_12_gram14_run0 :=
  box8141_12_gram14_run0_eq

private def box8141_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram14_run0 0 0 1 9 (117749627432648) false).map Grid.toRows)
private def box8141_12_gram14_left : Option (Grid 12) := box8141_12_gram14_leftRows.map Grid.ofRows
private theorem box8141_12_gram14_left_eq : splitChild? row8141Orientation.signs box8141_12_gram14_run0 0 0 1 9 (117749627432648) false = box8141_12_gram14_left := by decide +kernel

private def box8141_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram14_run0 0 0 1 9 (117749627432648) true).map Grid.toRows)
private def box8141_12_gram14_right : Option (Grid 12) := box8141_12_gram14_rightRows.map Grid.ofRows
private theorem box8141_12_gram14_right_eq : splitChild? row8141Orientation.signs box8141_12_gram14_run0 0 0 1 9 (117749627432648) true = box8141_12_gram14_right := by decide +kernel

private def box8141_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram14_left.bind (run row8141Orientation.signs 32 0x62a882a772b68276a2b5b2a5a295876492434391ba71a6719371a27121707240324074b9a9b8a1b874a893b772b6b276a1b5b2a5a18498648764816476b1b491b37143714071724074b95198b197619496749864b4917491409196419031))).map Grid.toRows)
private def box8141_12_gram15_run0 : Option (Grid 12) := box8141_12_gram15_run0Rows.map Grid.ofRows
private theorem box8141_12_gram15_run0_eq : (box8141_12_gram14_left.bind (run row8141Orientation.signs 32 0x62a882a772b68276a2b5b2a5a295876492434391ba71a6719371a27121707240324074b9a9b8a1b874a893b772b6b276a1b5b2a5a18498648764816476b1b491b37143714071724074b95198b197619496749864b4917491409196419031)) = box8141_12_gram15_run0 := by decide +kernel

private def box8141_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram15_run0.bind (run row8141Orientation.signs 15 0x62a882a772b68276a2b5b2a5a295876492434391ba71a6719371a2712170))).map Grid.toRows)
private def box8141_12_gram15_run32 : Option (Grid 12) := box8141_12_gram15_run32Rows.map Grid.ofRows
private theorem box8141_12_gram15_run32_eq : (box8141_12_gram15_run0.bind (run row8141Orientation.signs 15 0x62a882a772b68276a2b5b2a5a295876492434391ba71a6719371a2712170)) = box8141_12_gram15_run32 := by decide +kernel

private theorem box8141_12_gram15_run : box8141_12_gram14_left.bind (run row8141Orientation.signs 47 0x62a882a772b68276a2b5b2a5a295876492434391ba71a6719371a27121707240324074b9a9b8a1b874a893b772b6b276a1b5b2a5a18498648764816476b1b491b37143714071724074b95198b197619496749864b4917491409196419031) = box8141_12_gram15_run32 :=
  run_from_eq row8141Orientation.signs 32 15 0x62a882a772b68276a2b5b2a5a295876492434391ba71a6719371a27121707240324074b9a9b8a1b874a893b772b6b276a1b5b2a5a18498648764816476b1b491b37143714071724074b95198b197619496749864b4917491409196419031 box8141_12_gram15_run0_eq (box8141_12_gram15_run32_eq)

def box8141_12_gram15 : Tree 12 := .close 47 0x62a882a772b68276a2b5b2a5a295876492434391ba71a6719371a27121707240324074b9a9b8a1b874a893b772b6b276a1b5b2a5a18498648764816476b1b491b37143714071724074b95198b197619496749864b4917491409196419031
private theorem box8141_12_gram15_checked : box8141_12_gram15.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box8141_12_gram15_run (by decide +kernel)

private def box8141_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram14_right.bind (run row8141Orientation.signs 5 0x51989864816496416194))).map Grid.toRows)
private def box8141_12_gram16_run0 : Option (Grid 12) := box8141_12_gram16_run0Rows.map Grid.ofRows
private theorem box8141_12_gram16_run0_eq : (box8141_12_gram14_right.bind (run row8141Orientation.signs 5 0x51989864816496416194)) = box8141_12_gram16_run0 := by decide +kernel

private theorem box8141_12_gram16_run : box8141_12_gram14_right.bind (run row8141Orientation.signs 5 0x51989864816496416194) = box8141_12_gram16_run0 :=
  box8141_12_gram16_run0_eq

private def box8141_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram16_run0 0 0 1 7 (78283186512894) false).map Grid.toRows)
private def box8141_12_gram16_left : Option (Grid 12) := box8141_12_gram16_leftRows.map Grid.ofRows
private theorem box8141_12_gram16_left_eq : splitChild? row8141Orientation.signs box8141_12_gram16_run0 0 0 1 7 (78283186512894) false = box8141_12_gram16_left := by decide +kernel

private def box8141_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram16_run0 0 0 1 7 (78283186512894) true).map Grid.toRows)
private def box8141_12_gram16_right : Option (Grid 12) := box8141_12_gram16_rightRows.map Grid.ofRows
private theorem box8141_12_gram16_right_eq : splitChild? row8141Orientation.signs box8141_12_gram16_run0 0 0 1 7 (78283186512894) true = box8141_12_gram16_right := by decide +kernel

private def box8141_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram16_left.bind (run row8141Orientation.signs 19 0x219551b2b2619241217072b6b2a5a271217072b6b2a5a2712170724072b6a1b5b2a540717031))).map Grid.toRows)
private def box8141_12_gram17_run0 : Option (Grid 12) := box8141_12_gram17_run0Rows.map Grid.ofRows
private theorem box8141_12_gram17_run0_eq : (box8141_12_gram16_left.bind (run row8141Orientation.signs 19 0x219551b2b2619241217072b6b2a5a271217072b6b2a5a2712170724072b6a1b5b2a540717031)) = box8141_12_gram17_run0 := by decide +kernel

private theorem box8141_12_gram17_run : box8141_12_gram16_left.bind (run row8141Orientation.signs 19 0x219551b2b2619241217072b6b2a5a271217072b6b2a5a2712170724072b6a1b5b2a540717031) = box8141_12_gram17_run0 :=
  box8141_12_gram17_run0_eq

def box8141_12_gram17 : Tree 12 := .close 19 0x219551b2b2619241217072b6b2a5a271217072b6b2a5a2712170724072b6a1b5b2a540717031
private theorem box8141_12_gram17_checked : box8141_12_gram17.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box8141_12_gram17_run (by decide +kernel)

private def box8141_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram16_right.bind (run row8141Orientation.signs 21 0x219551b2b2619241217072b6b2a5a271217072b6a1b5b2a5a27121707240b19772b6a1b5b2a540717031))).map Grid.toRows)
private def box8141_12_gram18_run0 : Option (Grid 12) := box8141_12_gram18_run0Rows.map Grid.ofRows
private theorem box8141_12_gram18_run0_eq : (box8141_12_gram16_right.bind (run row8141Orientation.signs 21 0x219551b2b2619241217072b6b2a5a271217072b6a1b5b2a5a27121707240b19772b6a1b5b2a540717031)) = box8141_12_gram18_run0 := by decide +kernel

private theorem box8141_12_gram18_run : box8141_12_gram16_right.bind (run row8141Orientation.signs 21 0x219551b2b2619241217072b6b2a5a271217072b6a1b5b2a5a27121707240b19772b6a1b5b2a540717031) = box8141_12_gram18_run0 :=
  box8141_12_gram18_run0_eq

def box8141_12_gram18 : Tree 12 := .close 21 0x219551b2b2619241217072b6b2a5a271217072b6a1b5b2a5a27121707240b19772b6a1b5b2a540717031
private theorem box8141_12_gram18_checked : box8141_12_gram18.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box8141_12_gram18_run (by decide +kernel)

def box8141_12_gram16 : Tree 12 := .split 5 0x51989864816496416194 1 7 (78283186512894) box8141_12_gram17 box8141_12_gram18
private theorem box8141_12_gram16_checked : box8141_12_gram16.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box8141_12_gram16_run box8141_12_gram16_left_eq box8141_12_gram16_right_eq box8141_12_gram17_checked box8141_12_gram18_checked

def box8141_12_gram14 : Tree 12 := .split 12 0x96b7a28576b182b6b2766194724096b7b17376b140717031 1 9 (117749627432648) box8141_12_gram15 box8141_12_gram16
private theorem box8141_12_gram14_checked : box8141_12_gram14.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box8141_12_gram14_run box8141_12_gram14_left_eq box8141_12_gram14_right_eq box8141_12_gram15_checked box8141_12_gram16_checked

def box8141_12_gram12 : Tree 12 := .split 20 0xb194b491b471b194b471b173b370b071b194b471b194b473b173b370b071b194b473b1739031b370 1 7 (74836851510998) box8141_12_gram13 box8141_12_gram14
private theorem box8141_12_gram12_checked : box8141_12_gram12.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box8141_12_gram12_run box8141_12_gram12_left_eq box8141_12_gram12_right_eq box8141_12_gram13_checked box8141_12_gram14_checked

def box8141_12_gram10 : Tree 12 := .split 19 0x51b8b173b071b370b085b1738091904190312140b19881749043b06280624371607140717031 1 9 (112694880998045) box8141_12_gram11 box8141_12_gram12
private theorem box8141_12_gram10_checked : box8141_12_gram10.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box8141_12_gram10_run box8141_12_gram10_left_eq box8141_12_gram10_right_eq box8141_12_gram11_checked box8141_12_gram12_checked

def box8141_12_gram8 : Tree 12 := .split 0 0x0 1 7 (67944181507207) box8141_12_gram9 box8141_12_gram10
private theorem box8141_12_gram8_checked : box8141_12_gram8.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box8141_12_gram8_run box8141_12_gram8_left_eq box8141_12_gram8_right_eq box8141_12_gram9_checked box8141_12_gram10_checked

def box8141_12_gram6 : Tree 12 := .split 9 0xb2a5a28582b6b27680417240907340717031 1 9 (102585388128840) box8141_12_gram7 box8141_12_gram8
private theorem box8141_12_gram6_checked : box8141_12_gram6.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box8141_12_gram6_run box8141_12_gram6_left_eq box8141_12_gram6_right_eq box8141_12_gram7_checked box8141_12_gram8_checked

def box8141_12_gram4 : Tree 12 := .split 3 0xb198b1945194 1 7 (54158841499624) box8141_12_gram5 box8141_12_gram6
private theorem box8141_12_gram4_checked : box8141_12_gram4.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box8141_12_gram4_run box8141_12_gram4_left_eq box8141_12_gram4_right_eq box8141_12_gram5_checked box8141_12_gram6_checked

def box8141_12_gram2 : Tree 12 := .split 10 0x96b776b996b7321076b996b776b996b740717031 1 9 (82366402390429) box8141_12_gram3 box8141_12_gram4
theorem box8141_12_gram2_checked : box8141_12_gram2.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box8141_12_gram2_run box8141_12_gram2_left_eq box8141_12_gram2_right_eq box8141_12_gram3_checked box8141_12_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

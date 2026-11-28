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
private theorem box8141_12_gram41_run : box8141_12_gram40_left.bind (run row8141Orientation.signs 0 0x0) = box8141_12_gram40_left :=
  run_from_zero row8141Orientation.signs 0 box8141_12_gram40_left

private def box8141_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram40_left 0 0 1 9 (143023359605661) false).map Grid.toRows)
private def box8141_12_gram41_left : Option (Grid 12) := box8141_12_gram41_leftRows.map Grid.ofRows
private theorem box8141_12_gram41_left_eq : splitChild? row8141Orientation.signs box8141_12_gram40_left 0 0 1 9 (143023359605661) false = box8141_12_gram41_left := by decide +kernel

private def box8141_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram40_left 0 0 1 9 (143023359605661) true).map Grid.toRows)
private def box8141_12_gram41_right : Option (Grid 12) := box8141_12_gram41_rightRows.map Grid.ofRows
private theorem box8141_12_gram41_right_eq : splitChild? row8141Orientation.signs box8141_12_gram40_left 0 0 1 9 (143023359605661) true = box8141_12_gram41_right := by decide +kernel

private def box8141_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram41_left.bind (run row8141Orientation.signs 1 0xb194))).map Grid.toRows)
private def box8141_12_gram42_run0 : Option (Grid 12) := box8141_12_gram42_run0Rows.map Grid.ofRows
private theorem box8141_12_gram42_run0_eq : (box8141_12_gram41_left.bind (run row8141Orientation.signs 1 0xb194)) = box8141_12_gram42_run0 := by decide +kernel

private theorem box8141_12_gram42_run : box8141_12_gram41_left.bind (run row8141Orientation.signs 1 0xb194) = box8141_12_gram42_run0 :=
  box8141_12_gram42_run0_eq

private def box8141_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram42_run0 0 0 1 7 (38828327265841) false).map Grid.toRows)
private def box8141_12_gram42_left : Option (Grid 12) := box8141_12_gram42_leftRows.map Grid.ofRows
private theorem box8141_12_gram42_left_eq : splitChild? row8141Orientation.signs box8141_12_gram42_run0 0 0 1 7 (38828327265841) false = box8141_12_gram42_left := by decide +kernel

private def box8141_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram42_run0 0 0 1 7 (38828327265841) true).map Grid.toRows)
private def box8141_12_gram42_right : Option (Grid 12) := box8141_12_gram42_rightRows.map Grid.ofRows
private theorem box8141_12_gram42_right_eq : splitChild? row8141Orientation.signs box8141_12_gram42_run0 0 0 1 7 (38828327265841) true = box8141_12_gram42_right := by decide +kernel

private def box8141_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram42_left.bind (run row8141Orientation.signs 19 0x769196b79176619476b996b7967176b996b761947691967176b996b7617496b176b1b1977491))).map Grid.toRows)
private def box8141_12_gram43_run0 : Option (Grid 12) := box8141_12_gram43_run0Rows.map Grid.ofRows
private theorem box8141_12_gram43_run0_eq : (box8141_12_gram42_left.bind (run row8141Orientation.signs 19 0x769196b79176619476b996b7967176b996b761947691967176b996b7617496b176b1b1977491)) = box8141_12_gram43_run0 := by decide +kernel

private theorem box8141_12_gram43_run : box8141_12_gram42_left.bind (run row8141Orientation.signs 19 0x769196b79176619476b996b7967176b996b761947691967176b996b7617496b176b1b1977491) = box8141_12_gram43_run0 :=
  box8141_12_gram43_run0_eq

def box8141_12_gram43 : Tree 12 := .close 19 0x769196b79176619476b996b7967176b996b761947691967176b996b7617496b176b1b1977491
private theorem box8141_12_gram43_checked : box8141_12_gram43.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram42_left = true :=
  Tree.checkToFrom_close_eq box8141_12_gram43_run (by decide +kernel)

private def box8141_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram42_right.bind (run row8141Orientation.signs 7 0x96b776b1b198b197817440717031))).map Grid.toRows)
private def box8141_12_gram44_run0 : Option (Grid 12) := box8141_12_gram44_run0Rows.map Grid.ofRows
private theorem box8141_12_gram44_run0_eq : (box8141_12_gram42_right.bind (run row8141Orientation.signs 7 0x96b776b1b198b197817440717031)) = box8141_12_gram44_run0 := by decide +kernel

private theorem box8141_12_gram44_run : box8141_12_gram42_right.bind (run row8141Orientation.signs 7 0x96b776b1b198b197817440717031) = box8141_12_gram44_run0 :=
  box8141_12_gram44_run0_eq

private def box8141_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram44_run0 0 0 1 9 (132913866736456) false).map Grid.toRows)
private def box8141_12_gram44_left : Option (Grid 12) := box8141_12_gram44_leftRows.map Grid.ofRows
private theorem box8141_12_gram44_left_eq : splitChild? row8141Orientation.signs box8141_12_gram44_run0 0 0 1 9 (132913866736456) false = box8141_12_gram44_left := by decide +kernel

private def box8141_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram44_run0 0 0 1 9 (132913866736456) true).map Grid.toRows)
private def box8141_12_gram44_right : Option (Grid 12) := box8141_12_gram44_rightRows.map Grid.ofRows
private theorem box8141_12_gram44_right_eq : splitChild? row8141Orientation.signs box8141_12_gram44_run0 0 0 1 9 (132913866736456) true = box8141_12_gram44_right := by decide +kernel

private def box8141_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram44_left.bind (run row8141Orientation.signs 32 0x72a882a7a29772b68276b2a592a5a295876492637691637187b976b9a9b896b7a29772b69286b2a5a2856194986496717240324076b9a9b896b782b6b2766374986476b19671437140716370724076b9b1979674617460747491))).map Grid.toRows)
private def box8141_12_gram45_run0 : Option (Grid 12) := box8141_12_gram45_run0Rows.map Grid.ofRows
private theorem box8141_12_gram45_run0_eq : (box8141_12_gram44_left.bind (run row8141Orientation.signs 32 0x72a882a7a29772b68276b2a592a5a295876492637691637187b976b9a9b896b7a29772b69286b2a5a2856194986496717240324076b9a9b896b782b6b2766374986476b19671437140716370724076b9b1979674617460747491)) = box8141_12_gram45_run0 := by decide +kernel

private def box8141_12_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram45_run0.bind (run row8141Orientation.signs 13 0x72a882a7a29772b68276b2a592a5a295876492637691637187b9))).map Grid.toRows)
private def box8141_12_gram45_run32 : Option (Grid 12) := box8141_12_gram45_run32Rows.map Grid.ofRows
private theorem box8141_12_gram45_run32_eq : (box8141_12_gram45_run0.bind (run row8141Orientation.signs 13 0x72a882a7a29772b68276b2a592a5a295876492637691637187b9)) = box8141_12_gram45_run32 := by decide +kernel

private theorem box8141_12_gram45_run : box8141_12_gram44_left.bind (run row8141Orientation.signs 45 0x72a882a7a29772b68276b2a592a5a295876492637691637187b976b9a9b896b7a29772b69286b2a5a2856194986496717240324076b9a9b896b782b6b2766374986476b19671437140716370724076b9b1979674617460747491) = box8141_12_gram45_run32 :=
  run_from_eq row8141Orientation.signs 32 13 0x72a882a7a29772b68276b2a592a5a295876492637691637187b976b9a9b896b7a29772b69286b2a5a2856194986496717240324076b9a9b896b782b6b2766374986476b19671437140716370724076b9b1979674617460747491 box8141_12_gram45_run0_eq (box8141_12_gram45_run32_eq)

def box8141_12_gram45 : Tree 12 := .close 45 0x72a882a7a29772b68276b2a592a5a295876492637691637187b976b9a9b896b7a29772b69286b2a5a2856194986496717240324076b9a9b896b782b6b2766374986476b19671437140716370724076b9b1979674617460747491
private theorem box8141_12_gram45_checked : box8141_12_gram45.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram44_left = true :=
  Tree.checkToFrom_close_eq box8141_12_gram45_run (by decide +kernel)

private def box8141_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram44_right.bind (run row8141Orientation.signs 32 0x519896b782b68196b276619481646174986496b176b196b7617476b151b9b197b1946370b49696b776b1b1942130b496724096b7607476b14071b1979674a1747491))).map Grid.toRows)
private def box8141_12_gram46_run0 : Option (Grid 12) := box8141_12_gram46_run0Rows.map Grid.ofRows
private theorem box8141_12_gram46_run0_eq : (box8141_12_gram44_right.bind (run row8141Orientation.signs 32 0x519896b782b68196b276619481646174986496b176b196b7617476b151b9b197b1946370b49696b776b1b1942130b496724096b7607476b14071b1979674a1747491)) = box8141_12_gram46_run0 := by decide +kernel

private def box8141_12_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram46_run0.bind (run row8141Orientation.signs 1 0x5198))).map Grid.toRows)
private def box8141_12_gram46_run32 : Option (Grid 12) := box8141_12_gram46_run32Rows.map Grid.ofRows
private theorem box8141_12_gram46_run32_eq : (box8141_12_gram46_run0.bind (run row8141Orientation.signs 1 0x5198)) = box8141_12_gram46_run32 := by decide +kernel

private theorem box8141_12_gram46_run : box8141_12_gram44_right.bind (run row8141Orientation.signs 33 0x519896b782b68196b276619481646174986496b176b196b7617476b151b9b197b1946370b49696b776b1b1942130b496724096b7607476b14071b1979674a1747491) = box8141_12_gram46_run32 :=
  run_from_eq row8141Orientation.signs 32 1 0x519896b782b68196b276619481646174986496b176b196b7617476b151b9b197b1946370b49696b776b1b1942130b496724096b7607476b14071b1979674a1747491 box8141_12_gram46_run0_eq (box8141_12_gram46_run32_eq)

private def box8141_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram46_run32 0 0 1 7 (44948410156533) false).map Grid.toRows)
private def box8141_12_gram46_left : Option (Grid 12) := box8141_12_gram46_leftRows.map Grid.ofRows
private theorem box8141_12_gram46_left_eq : splitChild? row8141Orientation.signs box8141_12_gram46_run32 0 0 1 7 (44948410156533) false = box8141_12_gram46_left := by decide +kernel

private def box8141_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram46_run32 0 0 1 7 (44948410156533) true).map Grid.toRows)
private def box8141_12_gram46_right : Option (Grid 12) := box8141_12_gram46_rightRows.map Grid.ofRows
private theorem box8141_12_gram46_right_eq : splitChild? row8141Orientation.signs box8141_12_gram46_run32 0 0 1 7 (44948410156533) true = box8141_12_gram46_right := by decide +kernel

private def box8141_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram46_left.bind (run row8141Orientation.signs 32 0x72a5a295926396716371a2712170756072403240652076b9a9b8a1b8509896b7a1b5986481648064506276b1907180716071b19772b6b2a5a28561946374907474919671437140717031))).map Grid.toRows)
private def box8141_12_gram47_run0 : Option (Grid 12) := box8141_12_gram47_run0Rows.map Grid.ofRows
private theorem box8141_12_gram47_run0_eq : (box8141_12_gram46_left.bind (run row8141Orientation.signs 32 0x72a5a295926396716371a2712170756072403240652076b9a9b8a1b8509896b7a1b5986481648064506276b1907180716071b19772b6b2a5a28561946374907474919671437140717031)) = box8141_12_gram47_run0 := by decide +kernel

private def box8141_12_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram47_run0.bind (run row8141Orientation.signs 5 0x72a5a295926396716371))).map Grid.toRows)
private def box8141_12_gram47_run32 : Option (Grid 12) := box8141_12_gram47_run32Rows.map Grid.ofRows
private theorem box8141_12_gram47_run32_eq : (box8141_12_gram47_run0.bind (run row8141Orientation.signs 5 0x72a5a295926396716371)) = box8141_12_gram47_run32 := by decide +kernel

private theorem box8141_12_gram47_run : box8141_12_gram46_left.bind (run row8141Orientation.signs 37 0x72a5a295926396716371a2712170756072403240652076b9a9b8a1b8509896b7a1b5986481648064506276b1907180716071b19772b6b2a5a28561946374907474919671437140717031) = box8141_12_gram47_run32 :=
  run_from_eq row8141Orientation.signs 32 5 0x72a5a295926396716371a2712170756072403240652076b9a9b8a1b8509896b7a1b5986481648064506276b1907180716071b19772b6b2a5a28561946374907474919671437140717031 box8141_12_gram47_run0_eq (box8141_12_gram47_run32_eq)

def box8141_12_gram47 : Tree 12 := .close 37 0x72a5a295926396716371a2712170756072403240652076b9a9b8a1b8509896b7a1b5986481648064506276b1907180716071b19772b6b2a5a28561946374907474919671437140717031
private theorem box8141_12_gram47_checked : box8141_12_gram47.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram46_left = true :=
  Tree.checkToFrom_close_eq box8141_12_gram47_run (by decide +kernel)

private def box8141_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram46_right.bind (run row8141Orientation.signs 32 0xb2a5a295ba52ba71a271924121707240a9b8a1b874a872b6b276a1b5b2a598648164a1b276b196712170724087b9a2b8519896b7a29772b6b2768276b2a592a5619461749864876476b19671a271407121707240a9b896b7b19772b6a1b5b2a5a28561946174986496b176b1749140717031))).map Grid.toRows)
private def box8141_12_gram48_run0 : Option (Grid 12) := box8141_12_gram48_run0Rows.map Grid.ofRows
private theorem box8141_12_gram48_run0_eq : (box8141_12_gram46_right.bind (run row8141Orientation.signs 32 0xb2a5a295ba52ba71a271924121707240a9b8a1b874a872b6b276a1b5b2a598648164a1b276b196712170724087b9a2b8519896b7a29772b6b2768276b2a592a5619461749864876476b19671a271407121707240a9b896b7b19772b6a1b5b2a5a28561946174986496b176b1749140717031)) = box8141_12_gram48_run0 := by decide +kernel

private def box8141_12_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram48_run0.bind (run row8141Orientation.signs 25 0xb2a5a295ba52ba71a271924121707240a9b8a1b874a872b6b276a1b5b2a598648164a1b276b196712170724087b9a2b85198))).map Grid.toRows)
private def box8141_12_gram48_run32 : Option (Grid 12) := box8141_12_gram48_run32Rows.map Grid.ofRows
private theorem box8141_12_gram48_run32_eq : (box8141_12_gram48_run0.bind (run row8141Orientation.signs 25 0xb2a5a295ba52ba71a271924121707240a9b8a1b874a872b6b276a1b5b2a598648164a1b276b196712170724087b9a2b85198)) = box8141_12_gram48_run32 := by decide +kernel

private theorem box8141_12_gram48_run : box8141_12_gram46_right.bind (run row8141Orientation.signs 57 0xb2a5a295ba52ba71a271924121707240a9b8a1b874a872b6b276a1b5b2a598648164a1b276b196712170724087b9a2b8519896b7a29772b6b2768276b2a592a5619461749864876476b19671a271407121707240a9b896b7b19772b6a1b5b2a5a28561946174986496b176b1749140717031) = box8141_12_gram48_run32 :=
  run_from_eq row8141Orientation.signs 32 25 0xb2a5a295ba52ba71a271924121707240a9b8a1b874a872b6b276a1b5b2a598648164a1b276b196712170724087b9a2b8519896b7a29772b6b2768276b2a592a5619461749864876476b19671a271407121707240a9b896b7b19772b6a1b5b2a5a28561946174986496b176b1749140717031 box8141_12_gram48_run0_eq (box8141_12_gram48_run32_eq)

def box8141_12_gram48 : Tree 12 := .close 57 0xb2a5a295ba52ba71a271924121707240a9b8a1b874a872b6b276a1b5b2a598648164a1b276b196712170724087b9a2b8519896b7a29772b6b2768276b2a592a5619461749864876476b19671a271407121707240a9b896b7b19772b6a1b5b2a5a28561946174986496b176b1749140717031
private theorem box8141_12_gram48_checked : box8141_12_gram48.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram46_right = true :=
  Tree.checkToFrom_close_eq box8141_12_gram48_run (by decide +kernel)

def box8141_12_gram46 : Tree 12 := .split 33 0x519896b782b68196b276619481646174986496b176b196b7617476b151b9b197b1946370b49696b776b1b1942130b496724096b7607476b14071b1979674a1747491 1 7 (44948410156533) box8141_12_gram47 box8141_12_gram48
private theorem box8141_12_gram46_checked : box8141_12_gram46.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram44_right = true :=
  Tree.checkToFrom_split_eq box8141_12_gram46_run box8141_12_gram46_left_eq box8141_12_gram46_right_eq box8141_12_gram47_checked box8141_12_gram48_checked

def box8141_12_gram44 : Tree 12 := .split 7 0x96b776b1b198b197817440717031 1 9 (132913866736456) box8141_12_gram45 box8141_12_gram46
private theorem box8141_12_gram44_checked : box8141_12_gram44.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram42_right = true :=
  Tree.checkToFrom_split_eq box8141_12_gram44_run box8141_12_gram44_left_eq box8141_12_gram44_right_eq box8141_12_gram45_checked box8141_12_gram46_checked

def box8141_12_gram42 : Tree 12 := .split 1 0xb194 1 7 (38828327265841) box8141_12_gram43 box8141_12_gram44
private theorem box8141_12_gram42_checked : box8141_12_gram42.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram41_left = true :=
  Tree.checkToFrom_split_eq box8141_12_gram42_run box8141_12_gram42_left_eq box8141_12_gram42_right_eq box8141_12_gram43_checked box8141_12_gram44_checked

private theorem box8141_12_gram49_run : box8141_12_gram41_right.bind (run row8141Orientation.signs 0 0x0) = box8141_12_gram41_right :=
  run_from_zero row8141Orientation.signs 0 box8141_12_gram41_right

private def box8141_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram41_right 0 0 1 7 (38828327265841) false).map Grid.toRows)
private def box8141_12_gram49_left : Option (Grid 12) := box8141_12_gram49_leftRows.map Grid.ofRows
private theorem box8141_12_gram49_left_eq : splitChild? row8141Orientation.signs box8141_12_gram41_right 0 0 1 7 (38828327265841) false = box8141_12_gram49_left := by decide +kernel

private def box8141_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram41_right 0 0 1 7 (38828327265841) true).map Grid.toRows)
private def box8141_12_gram49_right : Option (Grid 12) := box8141_12_gram49_rightRows.map Grid.ofRows
private theorem box8141_12_gram49_right_eq : splitChild? row8141Orientation.signs box8141_12_gram41_right 0 0 1 7 (38828327265841) true = box8141_12_gram49_right := by decide +kernel

private def box8141_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram49_left.bind (run row8141Orientation.signs 1 0xb197))).map Grid.toRows)
private def box8141_12_gram50_run0 : Option (Grid 12) := box8141_12_gram50_run0Rows.map Grid.ofRows
private theorem box8141_12_gram50_run0_eq : (box8141_12_gram49_left.bind (run row8141Orientation.signs 1 0xb197)) = box8141_12_gram50_run0 := by decide +kernel

private theorem box8141_12_gram50_run : box8141_12_gram49_left.bind (run row8141Orientation.signs 1 0xb197) = box8141_12_gram50_run0 :=
  box8141_12_gram50_run0_eq

private def box8141_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram50_run0 0 0 1 9 (153132852474866) false).map Grid.toRows)
private def box8141_12_gram50_left : Option (Grid 12) := box8141_12_gram50_leftRows.map Grid.ofRows
private theorem box8141_12_gram50_left_eq : splitChild? row8141Orientation.signs box8141_12_gram50_run0 0 0 1 9 (153132852474866) false = box8141_12_gram50_left := by decide +kernel

private def box8141_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram50_run0 0 0 1 9 (153132852474866) true).map Grid.toRows)
private def box8141_12_gram50_right : Option (Grid 12) := box8141_12_gram50_rightRows.map Grid.ofRows
private theorem box8141_12_gram50_right_eq : splitChild? row8141Orientation.signs box8141_12_gram50_run0 0 0 1 9 (153132852474866) true = box8141_12_gram50_right := by decide +kernel

private def box8141_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram50_left.bind (run row8141Orientation.signs 32 0x64a8a671a184a1746174816474a8a48676b1a67187b9a1b88196a1b56194a1849864816476b19671519896b7819661949864816476b1967196b7617496b176b151b9b197b194b49696b776b1b194))).map Grid.toRows)
private def box8141_12_gram51_run0 : Option (Grid 12) := box8141_12_gram51_run0Rows.map Grid.ofRows
private theorem box8141_12_gram51_run0_eq : (box8141_12_gram50_left.bind (run row8141Orientation.signs 32 0x64a8a671a184a1746174816474a8a48676b1a67187b9a1b88196a1b56194a1849864816476b19671519896b7819661949864816476b1967196b7617496b176b151b9b197b194b49696b776b1b194)) = box8141_12_gram51_run0 := by decide +kernel

private def box8141_12_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram51_run0.bind (run row8141Orientation.signs 7 0x64a8a671a184a1746174816474a8))).map Grid.toRows)
private def box8141_12_gram51_run32 : Option (Grid 12) := box8141_12_gram51_run32Rows.map Grid.ofRows
private theorem box8141_12_gram51_run32_eq : (box8141_12_gram51_run0.bind (run row8141Orientation.signs 7 0x64a8a671a184a1746174816474a8)) = box8141_12_gram51_run32 := by decide +kernel

private theorem box8141_12_gram51_run : box8141_12_gram50_left.bind (run row8141Orientation.signs 39 0x64a8a671a184a1746174816474a8a48676b1a67187b9a1b88196a1b56194a1849864816476b19671519896b7819661949864816476b1967196b7617496b176b151b9b197b194b49696b776b1b194) = box8141_12_gram51_run32 :=
  run_from_eq row8141Orientation.signs 32 7 0x64a8a671a184a1746174816474a8a48676b1a67187b9a1b88196a1b56194a1849864816476b19671519896b7819661949864816476b1967196b7617496b176b151b9b197b194b49696b776b1b194 box8141_12_gram51_run0_eq (box8141_12_gram51_run32_eq)

def box8141_12_gram51 : Tree 12 := .close 39 0x64a8a671a184a1746174816474a8a48676b1a67187b9a1b88196a1b56194a1849864816476b19671519896b7819661949864816476b1967196b7617496b176b151b9b197b194b49696b776b1b194
private theorem box8141_12_gram51_checked : box8141_12_gram51.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram50_left = true :=
  Tree.checkToFrom_close_eq box8141_12_gram51_run (by decide +kernel)

private def box8141_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram50_right.bind (run row8141Orientation.signs 10 0x617476b1b194b471b194b49696b776b1b197b194))).map Grid.toRows)
private def box8141_12_gram52_run0 : Option (Grid 12) := box8141_12_gram52_run0Rows.map Grid.ofRows
private theorem box8141_12_gram52_run0_eq : (box8141_12_gram50_right.bind (run row8141Orientation.signs 10 0x617476b1b194b471b194b49696b776b1b197b194)) = box8141_12_gram52_run0 := by decide +kernel

private theorem box8141_12_gram52_run : box8141_12_gram50_right.bind (run row8141Orientation.signs 10 0x617476b1b194b471b194b49696b776b1b197b194) = box8141_12_gram52_run0 :=
  box8141_12_gram52_run0_eq

private def box8141_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram52_run0 0 0 1 7 (32708244375149) false).map Grid.toRows)
private def box8141_12_gram52_left : Option (Grid 12) := box8141_12_gram52_leftRows.map Grid.ofRows
private theorem box8141_12_gram52_left_eq : splitChild? row8141Orientation.signs box8141_12_gram52_run0 0 0 1 7 (32708244375149) false = box8141_12_gram52_left := by decide +kernel

private def box8141_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram52_run0 0 0 1 7 (32708244375149) true).map Grid.toRows)
private def box8141_12_gram52_right : Option (Grid 12) := box8141_12_gram52_rightRows.map Grid.ofRows
private theorem box8141_12_gram52_right_eq : splitChild? row8141Orientation.signs box8141_12_gram52_run0 0 0 1 7 (32708244375149) true = box8141_12_gram52_right := by decide +kernel

private def box8141_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram52_left.bind (run row8141Orientation.signs 32 0x74b6b4a6a68476a1ba71a671a170b496a486a176a684a1746174a074a06276b1a671a2716071726121303210a1b896b772b621b6a486a1b5b2a5a6846174816476b1ba71a671a271a1b88196a486a1b5b194a684a174a671b496a486a1b5a684617476b1a671213051b896b7a486a1b5b1946174816476b1a671b471724032407230b197a1b56174a17376b1437140717031))).map Grid.toRows)
private def box8141_12_gram53_run0 : Option (Grid 12) := box8141_12_gram53_run0Rows.map Grid.ofRows
private theorem box8141_12_gram53_run0_eq : (box8141_12_gram52_left.bind (run row8141Orientation.signs 32 0x74b6b4a6a68476a1ba71a671a170b496a486a176a684a1746174a074a06276b1a671a2716071726121303210a1b896b772b621b6a486a1b5b2a5a6846174816476b1ba71a671a271a1b88196a486a1b5b194a684a174a671b496a486a1b5a684617476b1a671213051b896b7a486a1b5b1946174816476b1a671b471724032407230b197a1b56174a17376b1437140717031)) = box8141_12_gram53_run0 := by decide +kernel

private def box8141_12_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram53_run0.bind (run row8141Orientation.signs 32 0x74b6b4a6a68476a1ba71a671a170b496a486a176a684a1746174a074a06276b1a671a2716071726121303210a1b896b772b621b6a486a1b5b2a5a6846174816476b1ba71a671a271a1b88196a486a1b5b194))).map Grid.toRows)
private def box8141_12_gram53_run32 : Option (Grid 12) := box8141_12_gram53_run32Rows.map Grid.ofRows
private theorem box8141_12_gram53_run32_eq : (box8141_12_gram53_run0.bind (run row8141Orientation.signs 32 0x74b6b4a6a68476a1ba71a671a170b496a486a176a684a1746174a074a06276b1a671a2716071726121303210a1b896b772b621b6a486a1b5b2a5a6846174816476b1ba71a671a271a1b88196a486a1b5b194)) = box8141_12_gram53_run32 := by decide +kernel

private def box8141_12_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram53_run32.bind (run row8141Orientation.signs 9 0x74b6b4a6a68476a1ba71a671a170b496a486))).map Grid.toRows)
private def box8141_12_gram53_run64 : Option (Grid 12) := box8141_12_gram53_run64Rows.map Grid.ofRows
private theorem box8141_12_gram53_run64_eq : (box8141_12_gram53_run32.bind (run row8141Orientation.signs 9 0x74b6b4a6a68476a1ba71a671a170b496a486)) = box8141_12_gram53_run64 := by decide +kernel

private theorem box8141_12_gram53_run : box8141_12_gram52_left.bind (run row8141Orientation.signs 73 0x74b6b4a6a68476a1ba71a671a170b496a486a176a684a1746174a074a06276b1a671a2716071726121303210a1b896b772b621b6a486a1b5b2a5a6846174816476b1ba71a671a271a1b88196a486a1b5b194a684a174a671b496a486a1b5a684617476b1a671213051b896b7a486a1b5b1946174816476b1a671b471724032407230b197a1b56174a17376b1437140717031) = box8141_12_gram53_run64 :=
  run_from_eq row8141Orientation.signs 32 41 0x74b6b4a6a68476a1ba71a671a170b496a486a176a684a1746174a074a06276b1a671a2716071726121303210a1b896b772b621b6a486a1b5b2a5a6846174816476b1ba71a671a271a1b88196a486a1b5b194a684a174a671b496a486a1b5a684617476b1a671213051b896b7a486a1b5b1946174816476b1a671b471724032407230b197a1b56174a17376b1437140717031 box8141_12_gram53_run0_eq (run_from_eq row8141Orientation.signs 32 9 0x74b6b4a6a68476a1ba71a671a170b496a486a176a684a1746174a074a06276b1a671a2716071726121303210a1b896b772b621b6a486a1b5b2a5a6846174816476b1ba71a671a271a1b88196a486a1b5b194 box8141_12_gram53_run32_eq (box8141_12_gram53_run64_eq))

def box8141_12_gram53 : Tree 12 := .close 73 0x74b6b4a6a68476a1ba71a671a170b496a486a176a684a1746174a074a06276b1a671a2716071726121303210a1b896b772b621b6a486a1b5b2a5a6846174816476b1ba71a671a271a1b88196a486a1b5b194a684a174a671b496a486a1b5a684617476b1a671213051b896b7a486a1b5b1946174816476b1a671b471724032407230b197a1b56174a17376b1437140717031
private theorem box8141_12_gram53_checked : box8141_12_gram53.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram52_left = true :=
  Tree.checkToFrom_close_eq box8141_12_gram53_run (by decide +kernel)

private def box8141_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram52_right.bind (run row8141Orientation.signs 32 0xa684a671a470a170a486a062a671a271a0716071a1b8a684a17472b68196a486a684a671a486a1b5b2a5a285a684a671213051b896b782b6a486b2768164a07376b1a671a1b5b194a374617476b1b4717240324051b8b1978164437140717031))).map Grid.toRows)
private def box8141_12_gram54_run0 : Option (Grid 12) := box8141_12_gram54_run0Rows.map Grid.ofRows
private theorem box8141_12_gram54_run0_eq : (box8141_12_gram52_right.bind (run row8141Orientation.signs 32 0xa684a671a470a170a486a062a671a271a0716071a1b8a684a17472b68196a486a684a671a486a1b5b2a5a285a684a671213051b896b782b6a486b2768164a07376b1a671a1b5b194a374617476b1b4717240324051b8b1978164437140717031)) = box8141_12_gram54_run0 := by decide +kernel

private def box8141_12_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram54_run0.bind (run row8141Orientation.signs 16 0xa684a671a470a170a486a062a671a271a0716071a1b8a684a17472b68196a486))).map Grid.toRows)
private def box8141_12_gram54_run32 : Option (Grid 12) := box8141_12_gram54_run32Rows.map Grid.ofRows
private theorem box8141_12_gram54_run32_eq : (box8141_12_gram54_run0.bind (run row8141Orientation.signs 16 0xa684a671a470a170a486a062a671a271a0716071a1b8a684a17472b68196a486)) = box8141_12_gram54_run32 := by decide +kernel

private theorem box8141_12_gram54_run : box8141_12_gram52_right.bind (run row8141Orientation.signs 48 0xa684a671a470a170a486a062a671a271a0716071a1b8a684a17472b68196a486a684a671a486a1b5b2a5a285a684a671213051b896b782b6a486b2768164a07376b1a671a1b5b194a374617476b1b4717240324051b8b1978164437140717031) = box8141_12_gram54_run32 :=
  run_from_eq row8141Orientation.signs 32 16 0xa684a671a470a170a486a062a671a271a0716071a1b8a684a17472b68196a486a684a671a486a1b5b2a5a285a684a671213051b896b782b6a486b2768164a07376b1a671a1b5b194a374617476b1b4717240324051b8b1978164437140717031 box8141_12_gram54_run0_eq (box8141_12_gram54_run32_eq)

def box8141_12_gram54 : Tree 12 := .close 48 0xa684a671a470a170a486a062a671a271a0716071a1b8a684a17472b68196a486a684a671a486a1b5b2a5a285a684a671213051b896b782b6a486b2768164a07376b1a671a1b5b194a374617476b1b4717240324051b8b1978164437140717031
private theorem box8141_12_gram54_checked : box8141_12_gram54.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram52_right = true :=
  Tree.checkToFrom_close_eq box8141_12_gram54_run (by decide +kernel)

def box8141_12_gram52 : Tree 12 := .split 10 0x617476b1b194b471b194b49696b776b1b197b194 1 7 (32708244375149) box8141_12_gram53 box8141_12_gram54
private theorem box8141_12_gram52_checked : box8141_12_gram52.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram50_right = true :=
  Tree.checkToFrom_split_eq box8141_12_gram52_run box8141_12_gram52_left_eq box8141_12_gram52_right_eq box8141_12_gram53_checked box8141_12_gram54_checked

def box8141_12_gram50 : Tree 12 := .split 1 0xb197 1 9 (153132852474866) box8141_12_gram51 box8141_12_gram52
private theorem box8141_12_gram50_checked : box8141_12_gram50.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram49_left = true :=
  Tree.checkToFrom_split_eq box8141_12_gram50_run box8141_12_gram50_left_eq box8141_12_gram50_right_eq box8141_12_gram51_checked box8141_12_gram52_checked

private def box8141_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram49_right.bind (run row8141Orientation.signs 9 0xb071b194b06272402140b197607140717031))).map Grid.toRows)
private def box8141_12_gram55_run0 : Option (Grid 12) := box8141_12_gram55_run0Rows.map Grid.ofRows
private theorem box8141_12_gram55_run0_eq : (box8141_12_gram49_right.bind (run row8141Orientation.signs 9 0xb071b194b06272402140b197607140717031)) = box8141_12_gram55_run0 := by decide +kernel

private theorem box8141_12_gram55_run : box8141_12_gram49_right.bind (run row8141Orientation.signs 9 0xb071b194b06272402140b197607140717031) = box8141_12_gram55_run0 :=
  box8141_12_gram55_run0_eq

private def box8141_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram55_run0 0 0 1 9 (153132852474866) false).map Grid.toRows)
private def box8141_12_gram55_left : Option (Grid 12) := box8141_12_gram55_leftRows.map Grid.ofRows
private theorem box8141_12_gram55_left_eq : splitChild? row8141Orientation.signs box8141_12_gram55_run0 0 0 1 9 (153132852474866) false = box8141_12_gram55_left := by decide +kernel

private def box8141_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram55_run0 0 0 1 9 (153132852474866) true).map Grid.toRows)
private def box8141_12_gram55_right : Option (Grid 12) := box8141_12_gram55_rightRows.map Grid.ofRows
private theorem box8141_12_gram55_right_eq : splitChild? row8141Orientation.signs box8141_12_gram55_run0 0 0 1 9 (153132852474866) true = box8141_12_gram55_right := by decide +kernel

private def box8141_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram55_left.bind (run row8141Orientation.signs 11 0xb194617476b1b471b194b471b49696b776b1b194b470))).map Grid.toRows)
private def box8141_12_gram56_run0 : Option (Grid 12) := box8141_12_gram56_run0Rows.map Grid.ofRows
private theorem box8141_12_gram56_run0_eq : (box8141_12_gram55_left.bind (run row8141Orientation.signs 11 0xb194617476b1b471b194b471b49696b776b1b194b470)) = box8141_12_gram56_run0 := by decide +kernel

private theorem box8141_12_gram56_run : box8141_12_gram55_left.bind (run row8141Orientation.signs 11 0xb194617476b1b471b194b471b49696b776b1b194b470) = box8141_12_gram56_run0 :=
  box8141_12_gram56_run0_eq

private def box8141_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram56_run0 0 0 1 7 (44948410156533) false).map Grid.toRows)
private def box8141_12_gram56_left : Option (Grid 12) := box8141_12_gram56_leftRows.map Grid.ofRows
private theorem box8141_12_gram56_left_eq : splitChild? row8141Orientation.signs box8141_12_gram56_run0 0 0 1 7 (44948410156533) false = box8141_12_gram56_left := by decide +kernel

private def box8141_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram56_run0 0 0 1 7 (44948410156533) true).map Grid.toRows)
private def box8141_12_gram56_right : Option (Grid 12) := box8141_12_gram56_rightRows.map Grid.ofRows
private theorem box8141_12_gram56_right_eq : splitChild? row8141Orientation.signs box8141_12_gram56_run0 0 0 1 7 (44948410156533) true = box8141_12_gram56_right := by decide +kernel

private def box8141_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram56_left.bind (run row8141Orientation.signs 28 0x217072b6b2a5a285a1848164819682b56194617450b896b7b2768064806276b1b071607163707240b19782b6b276617476b1607140717031))).map Grid.toRows)
private def box8141_12_gram57_run0 : Option (Grid 12) := box8141_12_gram57_run0Rows.map Grid.ofRows
private theorem box8141_12_gram57_run0_eq : (box8141_12_gram56_left.bind (run row8141Orientation.signs 28 0x217072b6b2a5a285a1848164819682b56194617450b896b7b2768064806276b1b071607163707240b19782b6b276617476b1607140717031)) = box8141_12_gram57_run0 := by decide +kernel

private theorem box8141_12_gram57_run : box8141_12_gram56_left.bind (run row8141Orientation.signs 28 0x217072b6b2a5a285a1848164819682b56194617450b896b7b2768064806276b1b071607163707240b19782b6b276617476b1607140717031) = box8141_12_gram57_run0 :=
  box8141_12_gram57_run0_eq

private def box8141_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram57_run0 0 0 1 9 (148078106040263) false).map Grid.toRows)
private def box8141_12_gram57_left : Option (Grid 12) := box8141_12_gram57_leftRows.map Grid.ofRows
private theorem box8141_12_gram57_left_eq : splitChild? row8141Orientation.signs box8141_12_gram57_run0 0 0 1 9 (148078106040263) false = box8141_12_gram57_left := by decide +kernel

private def box8141_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram57_run0 0 0 1 9 (148078106040263) true).map Grid.toRows)
private def box8141_12_gram57_right : Option (Grid 12) := box8141_12_gram57_rightRows.map Grid.ofRows
private theorem box8141_12_gram57_right_eq : splitChild? row8141Orientation.signs box8141_12_gram57_run0 0 0 1 9 (148078106040263) true = box8141_12_gram57_right := by decide +kernel

private def box8141_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram57_left.bind (run row8141Orientation.signs 32 0x729592639253536263717540724032405420531074a865985198509896b790b78076809590856174986487648164806492638062506276b15491967163714371b0716071407151b95098b1976194617474919371907180719041))).map Grid.toRows)
private def box8141_12_gram58_run0 : Option (Grid 12) := box8141_12_gram58_run0Rows.map Grid.ofRows
private theorem box8141_12_gram58_run0_eq : (box8141_12_gram57_left.bind (run row8141Orientation.signs 32 0x729592639253536263717540724032405420531074a865985198509896b790b78076809590856174986487648164806492638062506276b15491967163714371b0716071407151b95098b1976194617474919371907180719041)) = box8141_12_gram58_run0 := by decide +kernel

private def box8141_12_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram58_run0.bind (run row8141Orientation.signs 13 0x729592639253536263717540724032405420531074a865985198))).map Grid.toRows)
private def box8141_12_gram58_run32 : Option (Grid 12) := box8141_12_gram58_run32Rows.map Grid.ofRows
private theorem box8141_12_gram58_run32_eq : (box8141_12_gram58_run0.bind (run row8141Orientation.signs 13 0x729592639253536263717540724032405420531074a865985198)) = box8141_12_gram58_run32 := by decide +kernel

private theorem box8141_12_gram58_run : box8141_12_gram57_left.bind (run row8141Orientation.signs 45 0x729592639253536263717540724032405420531074a865985198509896b790b78076809590856174986487648164806492638062506276b15491967163714371b0716071407151b95098b1976194617474919371907180719041) = box8141_12_gram58_run32 :=
  run_from_eq row8141Orientation.signs 32 13 0x729592639253536263717540724032405420531074a865985198509896b790b78076809590856174986487648164806492638062506276b15491967163714371b0716071407151b95098b1976194617474919371907180719041 box8141_12_gram58_run0_eq (box8141_12_gram58_run32_eq)

def box8141_12_gram58 : Tree 12 := .close 45 0x729592639253536263717540724032405420531074a865985198509896b790b78076809590856174986487648164806492638062506276b15491967163714371b0716071407151b95098b1976194617474919371907180719041
private theorem box8141_12_gram58_checked : box8141_12_gram58.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram57_left = true :=
  Tree.checkToFrom_close_eq box8141_12_gram58_run (by decide +kernel)

private def box8141_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram57_right.bind (run row8141Orientation.signs 8 0x64a8a671a1b8a1b551b276b151b8b197))).map Grid.toRows)
private def box8141_12_gram59_run0 : Option (Grid 12) := box8141_12_gram59_run0Rows.map Grid.ofRows
private theorem box8141_12_gram59_run0_eq : (box8141_12_gram57_right.bind (run row8141Orientation.signs 8 0x64a8a671a1b8a1b551b276b151b8b197)) = box8141_12_gram59_run0 := by decide +kernel

private theorem box8141_12_gram59_run : box8141_12_gram57_right.bind (run row8141Orientation.signs 8 0x64a8a671a1b8a1b551b276b151b8b197) = box8141_12_gram59_run0 :=
  box8141_12_gram59_run0_eq

def box8141_12_gram59 : Tree 12 := .close 8 0x64a8a671a1b8a1b551b276b151b8b197
private theorem box8141_12_gram59_checked : box8141_12_gram59.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram57_right = true :=
  Tree.checkToFrom_close_eq box8141_12_gram59_run (by decide +kernel)

def box8141_12_gram57 : Tree 12 := .split 28 0x217072b6b2a5a285a1848164819682b56194617450b896b7b2768064806276b1b071607163707240b19782b6b276617476b1607140717031 1 9 (148078106040263) box8141_12_gram58 box8141_12_gram59
private theorem box8141_12_gram57_checked : box8141_12_gram57.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram56_left = true :=
  Tree.checkToFrom_split_eq box8141_12_gram57_run box8141_12_gram57_left_eq box8141_12_gram57_right_eq box8141_12_gram58_checked box8141_12_gram59_checked

private def box8141_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram56_right.bind (run row8141Orientation.signs 27 0x219551b29241217072b621b6b2a5a271a1b551b2217051b872b6b276b2a5a285816476b17240b19782b6b276617476b1749140717031))).map Grid.toRows)
private def box8141_12_gram60_run0 : Option (Grid 12) := box8141_12_gram60_run0Rows.map Grid.ofRows
private theorem box8141_12_gram60_run0_eq : (box8141_12_gram56_right.bind (run row8141Orientation.signs 27 0x219551b29241217072b621b6b2a5a271a1b551b2217051b872b6b276b2a5a285816476b17240b19782b6b276617476b1749140717031)) = box8141_12_gram60_run0 := by decide +kernel

private theorem box8141_12_gram60_run : box8141_12_gram56_right.bind (run row8141Orientation.signs 27 0x219551b29241217072b621b6b2a5a271a1b551b2217051b872b6b276b2a5a285816476b17240b19782b6b276617476b1749140717031) = box8141_12_gram60_run0 :=
  box8141_12_gram60_run0_eq

def box8141_12_gram60 : Tree 12 := .close 27 0x219551b29241217072b621b6b2a5a271a1b551b2217051b872b6b276b2a5a285816476b17240b19782b6b276617476b1749140717031
private theorem box8141_12_gram60_checked : box8141_12_gram60.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram56_right = true :=
  Tree.checkToFrom_close_eq box8141_12_gram60_run (by decide +kernel)

def box8141_12_gram56 : Tree 12 := .split 11 0xb194617476b1b471b194b471b49696b776b1b194b470 1 7 (44948410156533) box8141_12_gram57 box8141_12_gram60
private theorem box8141_12_gram56_checked : box8141_12_gram56.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram55_left = true :=
  Tree.checkToFrom_split_eq box8141_12_gram56_run box8141_12_gram56_left_eq box8141_12_gram56_right_eq box8141_12_gram57_checked box8141_12_gram60_checked

private def box8141_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram55_right.bind (run row8141Orientation.signs 17 0x92a5a285b1946174b4915491509151b882b6b27676b1b194b470b071b19774919071))).map Grid.toRows)
private def box8141_12_gram61_run0 : Option (Grid 12) := box8141_12_gram61_run0Rows.map Grid.ofRows
private theorem box8141_12_gram61_run0_eq : (box8141_12_gram55_right.bind (run row8141Orientation.signs 17 0x92a5a285b1946174b4915491509151b882b6b27676b1b194b470b071b19774919071)) = box8141_12_gram61_run0 := by decide +kernel

private theorem box8141_12_gram61_run : box8141_12_gram55_right.bind (run row8141Orientation.signs 17 0x92a5a285b1946174b4915491509151b882b6b27676b1b194b470b071b19774919071) = box8141_12_gram61_run0 :=
  box8141_12_gram61_run0_eq

private def box8141_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram61_run0 0 0 1 7 (44948410156533) false).map Grid.toRows)
private def box8141_12_gram61_left : Option (Grid 12) := box8141_12_gram61_leftRows.map Grid.ofRows
private theorem box8141_12_gram61_left_eq : splitChild? row8141Orientation.signs box8141_12_gram61_run0 0 0 1 7 (44948410156533) false = box8141_12_gram61_left := by decide +kernel

private def box8141_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_12_gram61_run0 0 0 1 7 (44948410156533) true).map Grid.toRows)
private def box8141_12_gram61_right : Option (Grid 12) := box8141_12_gram61_rightRows.map Grid.ofRows
private theorem box8141_12_gram61_right_eq : splitChild? row8141Orientation.signs box8141_12_gram61_run0 0 0 1 7 (44948410156533) true = box8141_12_gram61_right := by decide +kernel

private def box8141_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram61_left.bind (run row8141Orientation.signs 32 0x2195926351b26371b261519021703240509896b721b68076b2a5a2957295967461749263506276b1637143716071407163707540324074a8509896b790b7b1978076b194617487648062506276b17491b47193714371b0719071607140717031))).map Grid.toRows)
private def box8141_12_gram62_run0 : Option (Grid 12) := box8141_12_gram62_run0Rows.map Grid.ofRows
private theorem box8141_12_gram62_run0_eq : (box8141_12_gram61_left.bind (run row8141Orientation.signs 32 0x2195926351b26371b261519021703240509896b721b68076b2a5a2957295967461749263506276b1637143716071407163707540324074a8509896b790b7b1978076b194617487648062506276b17491b47193714371b0719071607140717031)) = box8141_12_gram62_run0 := by decide +kernel

private def box8141_12_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram62_run0.bind (run row8141Orientation.signs 16 0x2195926351b26371b261519021703240509896b721b68076b2a5a29572959674))).map Grid.toRows)
private def box8141_12_gram62_run32 : Option (Grid 12) := box8141_12_gram62_run32Rows.map Grid.ofRows
private theorem box8141_12_gram62_run32_eq : (box8141_12_gram62_run0.bind (run row8141Orientation.signs 16 0x2195926351b26371b261519021703240509896b721b68076b2a5a29572959674)) = box8141_12_gram62_run32 := by decide +kernel

private theorem box8141_12_gram62_run : box8141_12_gram61_left.bind (run row8141Orientation.signs 48 0x2195926351b26371b261519021703240509896b721b68076b2a5a2957295967461749263506276b1637143716071407163707540324074a8509896b790b7b1978076b194617487648062506276b17491b47193714371b0719071607140717031) = box8141_12_gram62_run32 :=
  run_from_eq row8141Orientation.signs 32 16 0x2195926351b26371b261519021703240509896b721b68076b2a5a2957295967461749263506276b1637143716071407163707540324074a8509896b790b7b1978076b194617487648062506276b17491b47193714371b0719071607140717031 box8141_12_gram62_run0_eq (box8141_12_gram62_run32_eq)

def box8141_12_gram62 : Tree 12 := .close 48 0x2195926351b26371b261519021703240509896b721b68076b2a5a2957295967461749263506276b1637143716071407163707540324074a8509896b790b7b1978076b194617487648062506276b17491b47193714371b0719071607140717031
private theorem box8141_12_gram62_checked : box8141_12_gram62.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram61_left = true :=
  Tree.checkToFrom_close_eq box8141_12_gram62_run (by decide +kernel)

private def box8141_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_12_gram61_right.bind (run row8141Orientation.signs 9 0x605265b150915190b1975062907160717031))).map Grid.toRows)
private def box8141_12_gram63_run0 : Option (Grid 12) := box8141_12_gram63_run0Rows.map Grid.ofRows
private theorem box8141_12_gram63_run0_eq : (box8141_12_gram61_right.bind (run row8141Orientation.signs 9 0x605265b150915190b1975062907160717031)) = box8141_12_gram63_run0 := by decide +kernel

private theorem box8141_12_gram63_run : box8141_12_gram61_right.bind (run row8141Orientation.signs 9 0x605265b150915190b1975062907160717031) = box8141_12_gram63_run0 :=
  box8141_12_gram63_run0_eq

def box8141_12_gram63 : Tree 12 := .close 9 0x605265b150915190b1975062907160717031
private theorem box8141_12_gram63_checked : box8141_12_gram63.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram61_right = true :=
  Tree.checkToFrom_close_eq box8141_12_gram63_run (by decide +kernel)

def box8141_12_gram61 : Tree 12 := .split 17 0x92a5a285b1946174b4915491509151b882b6b27676b1b194b470b071b19774919071 1 7 (44948410156533) box8141_12_gram62 box8141_12_gram63
private theorem box8141_12_gram61_checked : box8141_12_gram61.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram55_right = true :=
  Tree.checkToFrom_split_eq box8141_12_gram61_run box8141_12_gram61_left_eq box8141_12_gram61_right_eq box8141_12_gram62_checked box8141_12_gram63_checked

def box8141_12_gram55 : Tree 12 := .split 9 0xb071b194b06272402140b197607140717031 1 9 (153132852474866) box8141_12_gram56 box8141_12_gram61
private theorem box8141_12_gram55_checked : box8141_12_gram55.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram49_right = true :=
  Tree.checkToFrom_split_eq box8141_12_gram55_run box8141_12_gram55_left_eq box8141_12_gram55_right_eq box8141_12_gram56_checked box8141_12_gram61_checked

def box8141_12_gram49 : Tree 12 := .split 0 0x0 1 7 (38828327265841) box8141_12_gram50 box8141_12_gram55
private theorem box8141_12_gram49_checked : box8141_12_gram49.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram41_right = true :=
  Tree.checkToFrom_split_eq box8141_12_gram49_run box8141_12_gram49_left_eq box8141_12_gram49_right_eq box8141_12_gram50_checked box8141_12_gram55_checked

def box8141_12_gram41 : Tree 12 := .split 0 0x0 1 9 (143023359605661) box8141_12_gram42 box8141_12_gram49
theorem box8141_12_gram41_checked : box8141_12_gram41.checkToFrom row8141Orientation.signs (fun _ => false) box8141_12_gram40_left = true :=
  Tree.checkToFrom_split_eq box8141_12_gram41_run box8141_12_gram41_left_eq box8141_12_gram41_right_eq box8141_12_gram42_checked box8141_12_gram49_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

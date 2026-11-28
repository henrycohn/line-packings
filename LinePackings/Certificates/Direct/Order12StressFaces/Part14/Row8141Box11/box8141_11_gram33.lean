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
private theorem box8141_11_gram33_run : box8141_11_gram32_left.bind (run row8141Orientation.signs 0 0x0) = box8141_11_gram32_left :=
  run_from_zero row8141Orientation.signs 0 box8141_11_gram32_left

private def box8141_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram32_left 0 0 1 9 (142719556113707) false).map Grid.toRows)
private def box8141_11_gram33_left : Option (Grid 12) := box8141_11_gram33_leftRows.map Grid.ofRows
private theorem box8141_11_gram33_left_eq : splitChild? row8141Orientation.signs box8141_11_gram32_left 0 0 1 9 (142719556113707) false = box8141_11_gram33_left := by decide +kernel

private def box8141_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram32_left 0 0 1 9 (142719556113707) true).map Grid.toRows)
private def box8141_11_gram33_right : Option (Grid 12) := box8141_11_gram33_rightRows.map Grid.ofRows
private theorem box8141_11_gram33_right_eq : splitChild? row8141Orientation.signs box8141_11_gram32_left 0 0 1 9 (142719556113707) true = box8141_11_gram33_right := by decide +kernel

private def box8141_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram33_left.bind (run row8141Orientation.signs 1 0xb194))).map Grid.toRows)
private def box8141_11_gram34_run0 : Option (Grid 12) := box8141_11_gram34_run0Rows.map Grid.ofRows
private theorem box8141_11_gram34_run0_eq : (box8141_11_gram33_left.bind (run row8141Orientation.signs 1 0xb194)) = box8141_11_gram34_run0 := by decide +kernel

private theorem box8141_11_gram34_run : box8141_11_gram33_left.bind (run row8141Orientation.signs 1 0xb194) = box8141_11_gram34_run0 :=
  box8141_11_gram34_run0_eq

private def box8141_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram34_run0 0 0 1 7 (38016008727246) false).map Grid.toRows)
private def box8141_11_gram34_left : Option (Grid 12) := box8141_11_gram34_leftRows.map Grid.ofRows
private theorem box8141_11_gram34_left_eq : splitChild? row8141Orientation.signs box8141_11_gram34_run0 0 0 1 7 (38016008727246) false = box8141_11_gram34_left := by decide +kernel

private def box8141_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram34_run0 0 0 1 7 (38016008727246) true).map Grid.toRows)
private def box8141_11_gram34_right : Option (Grid 12) := box8141_11_gram34_rightRows.map Grid.ofRows
private theorem box8141_11_gram34_right_eq : splitChild? row8141Orientation.signs box8141_11_gram34_run0 0 0 1 7 (38016008727246) true = box8141_11_gram34_right := by decide +kernel

private def box8141_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram34_left.bind (run row8141Orientation.signs 14 0x97b67691967176b996b7619476b996b7967176b996b796b176b1b197))).map Grid.toRows)
private def box8141_11_gram35_run0 : Option (Grid 12) := box8141_11_gram35_run0Rows.map Grid.ofRows
private theorem box8141_11_gram35_run0_eq : (box8141_11_gram34_left.bind (run row8141Orientation.signs 14 0x97b67691967176b996b7619476b996b7967176b996b796b176b1b197)) = box8141_11_gram35_run0 := by decide +kernel

private theorem box8141_11_gram35_run : box8141_11_gram34_left.bind (run row8141Orientation.signs 14 0x97b67691967176b996b7619476b996b7967176b996b796b176b1b197) = box8141_11_gram35_run0 :=
  box8141_11_gram35_run0_eq

def box8141_11_gram35 : Tree 12 := .close 14 0x97b67691967176b996b7619476b996b7967176b996b796b176b1b197
private theorem box8141_11_gram35_checked : box8141_11_gram35.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram34_left = true :=
  Tree.checkToFrom_close_eq box8141_11_gram35_run (by decide +kernel)

private def box8141_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram34_right.bind (run row8141Orientation.signs 10 0xb2a5a28596b782b6b27676b17240b19740717031))).map Grid.toRows)
private def box8141_11_gram36_run0 : Option (Grid 12) := box8141_11_gram36_run0Rows.map Grid.ofRows
private theorem box8141_11_gram36_run0_eq : (box8141_11_gram34_right.bind (run row8141Orientation.signs 10 0xb2a5a28596b782b6b27676b17240b19740717031)) = box8141_11_gram36_run0 := by decide +kernel

private theorem box8141_11_gram36_run : box8141_11_gram34_right.bind (run row8141Orientation.signs 10 0xb2a5a28596b782b6b27676b17240b19740717031) = box8141_11_gram36_run0 :=
  box8141_11_gram36_run0_eq

private def box8141_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram36_run0 0 0 1 9 (132404636022293) false).map Grid.toRows)
private def box8141_11_gram36_left : Option (Grid 12) := box8141_11_gram36_leftRows.map Grid.ofRows
private theorem box8141_11_gram36_left_eq : splitChild? row8141Orientation.signs box8141_11_gram36_run0 0 0 1 9 (132404636022293) false = box8141_11_gram36_left := by decide +kernel

private def box8141_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram36_run0 0 0 1 9 (132404636022293) true).map Grid.toRows)
private def box8141_11_gram36_right : Option (Grid 12) := box8141_11_gram36_rightRows.map Grid.ofRows
private theorem box8141_11_gram36_right_eq : splitChild? row8141Orientation.signs box8141_11_gram36_run0 0 0 1 9 (132404636022293) true = box8141_11_gram36_right := by decide +kernel

private def box8141_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram36_left.bind (run row8141Orientation.signs 32 0x72a5a29592637562653263715361724076b975b9a9b874a8b598519896b7a29772b6619498648764816453629671637192407240324076b9a9b8659896b763746174986476b1967143714071637076b951b9b197967461746074b173b372749190719041))).map Grid.toRows)
private def box8141_11_gram37_run0 : Option (Grid 12) := box8141_11_gram37_run0Rows.map Grid.ofRows
private theorem box8141_11_gram37_run0_eq : (box8141_11_gram36_left.bind (run row8141Orientation.signs 32 0x72a5a29592637562653263715361724076b975b9a9b874a8b598519896b7a29772b6619498648764816453629671637192407240324076b9a9b8659896b763746174986476b1967143714071637076b951b9b197967461746074b173b372749190719041)) = box8141_11_gram37_run0 := by decide +kernel

private def box8141_11_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram37_run0.bind (run row8141Orientation.signs 18 0x72a5a29592637562653263715361724076b975b9a9b874a8b598519896b7a29772b66194))).map Grid.toRows)
private def box8141_11_gram37_run32 : Option (Grid 12) := box8141_11_gram37_run32Rows.map Grid.ofRows
private theorem box8141_11_gram37_run32_eq : (box8141_11_gram37_run0.bind (run row8141Orientation.signs 18 0x72a5a29592637562653263715361724076b975b9a9b874a8b598519896b7a29772b66194)) = box8141_11_gram37_run32 := by decide +kernel

private theorem box8141_11_gram37_run : box8141_11_gram36_left.bind (run row8141Orientation.signs 50 0x72a5a29592637562653263715361724076b975b9a9b874a8b598519896b7a29772b6619498648764816453629671637192407240324076b9a9b8659896b763746174986476b1967143714071637076b951b9b197967461746074b173b372749190719041) = box8141_11_gram37_run32 :=
  run_from_eq row8141Orientation.signs 32 18 0x72a5a29592637562653263715361724076b975b9a9b874a8b598519896b7a29772b6619498648764816453629671637192407240324076b9a9b8659896b763746174986476b1967143714071637076b951b9b197967461746074b173b372749190719041 box8141_11_gram37_run0_eq (box8141_11_gram37_run32_eq)

def box8141_11_gram37 : Tree 12 := .close 50 0x72a5a29592637562653263715361724076b975b9a9b874a8b598519896b7a29772b6619498648764816453629671637192407240324076b9a9b8659896b763746174986476b1967143714071637076b951b9b197967461746074b173b372749190719041
private theorem box8141_11_gram37_checked : box8141_11_gram37.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box8141_11_gram37_run (by decide +kernel)

private def box8141_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram36_right.bind (run row8141Orientation.signs 32 0xa864a472a642a6714271a470724076b9a1b874a896b7a486a2b5a68461748164a472a172a162a062a67142712170724076b9a1b874a896b7a29772b6b276a1b5b2a592a5a684a18461742174816460714071724087b976b9a9b874a8a498519896b7a29772b68196b2a592a5a28561949864967187b976b9a9b896b782b56194986476b1967196b7b276617496b176b151b9b197b194b496724096b776b14071b197b194b4927491))).map Grid.toRows)
private def box8141_11_gram38_run0 : Option (Grid 12) := box8141_11_gram38_run0Rows.map Grid.ofRows
private theorem box8141_11_gram38_run0_eq : (box8141_11_gram36_right.bind (run row8141Orientation.signs 32 0xa864a472a642a6714271a470724076b9a1b874a896b7a486a2b5a68461748164a472a172a162a062a67142712170724076b9a1b874a896b7a29772b6b276a1b5b2a592a5a684a18461742174816460714071724087b976b9a9b874a8a498519896b7a29772b68196b2a592a5a28561949864967187b976b9a9b896b782b56194986476b1967196b7b276617496b176b151b9b197b194b496724096b776b14071b197b194b4927491)) = box8141_11_gram38_run0 := by decide +kernel

private def box8141_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram38_run0.bind (run row8141Orientation.signs 32 0xa864a472a642a6714271a470724076b9a1b874a896b7a486a2b5a68461748164a472a172a162a062a67142712170724076b9a1b874a896b7a29772b6b276a1b5b2a592a5a684a18461742174816460714071724087b976b9a9b874a8a498519896b7a29772b68196))).map Grid.toRows)
private def box8141_11_gram38_run32 : Option (Grid 12) := box8141_11_gram38_run32Rows.map Grid.ofRows
private theorem box8141_11_gram38_run32_eq : (box8141_11_gram38_run0.bind (run row8141Orientation.signs 32 0xa864a472a642a6714271a470724076b9a1b874a896b7a486a2b5a68461748164a472a172a162a062a67142712170724076b9a1b874a896b7a29772b6b276a1b5b2a592a5a684a18461742174816460714071724087b976b9a9b874a8a498519896b7a29772b68196)) = box8141_11_gram38_run32 := by decide +kernel

private def box8141_11_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram38_run32.bind (run row8141Orientation.signs 20 0xa864a472a642a6714271a470724076b9a1b874a896b7a486a2b5a68461748164a472a172a162a062))).map Grid.toRows)
private def box8141_11_gram38_run64 : Option (Grid 12) := box8141_11_gram38_run64Rows.map Grid.ofRows
private theorem box8141_11_gram38_run64_eq : (box8141_11_gram38_run32.bind (run row8141Orientation.signs 20 0xa864a472a642a6714271a470724076b9a1b874a896b7a486a2b5a68461748164a472a172a162a062)) = box8141_11_gram38_run64 := by decide +kernel

private theorem box8141_11_gram38_run : box8141_11_gram36_right.bind (run row8141Orientation.signs 84 0xa864a472a642a6714271a470724076b9a1b874a896b7a486a2b5a68461748164a472a172a162a062a67142712170724076b9a1b874a896b7a29772b6b276a1b5b2a592a5a684a18461742174816460714071724087b976b9a9b874a8a498519896b7a29772b68196b2a592a5a28561949864967187b976b9a9b896b782b56194986476b1967196b7b276617496b176b151b9b197b194b496724096b776b14071b197b194b4927491) = box8141_11_gram38_run64 :=
  run_from_eq row8141Orientation.signs 32 52 0xa864a472a642a6714271a470724076b9a1b874a896b7a486a2b5a68461748164a472a172a162a062a67142712170724076b9a1b874a896b7a29772b6b276a1b5b2a592a5a684a18461742174816460714071724087b976b9a9b874a8a498519896b7a29772b68196b2a592a5a28561949864967187b976b9a9b896b782b56194986476b1967196b7b276617496b176b151b9b197b194b496724096b776b14071b197b194b4927491 box8141_11_gram38_run0_eq (run_from_eq row8141Orientation.signs 32 20 0xa864a472a642a6714271a470724076b9a1b874a896b7a486a2b5a68461748164a472a172a162a062a67142712170724076b9a1b874a896b7a29772b6b276a1b5b2a592a5a684a18461742174816460714071724087b976b9a9b874a8a498519896b7a29772b68196 box8141_11_gram38_run32_eq (box8141_11_gram38_run64_eq))

def box8141_11_gram38 : Tree 12 := .close 84 0xa864a472a642a6714271a470724076b9a1b874a896b7a486a2b5a68461748164a472a172a162a062a67142712170724076b9a1b874a896b7a29772b6b276a1b5b2a592a5a684a18461742174816460714071724087b976b9a9b874a8a498519896b7a29772b68196b2a592a5a28561949864967187b976b9a9b896b782b56194986476b1967196b7b276617496b176b151b9b197b194b496724096b776b14071b197b194b4927491
private theorem box8141_11_gram38_checked : box8141_11_gram38.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box8141_11_gram38_run (by decide +kernel)

def box8141_11_gram36 : Tree 12 := .split 10 0xb2a5a28596b782b6b27676b17240b19740717031 1 9 (132404636022293) box8141_11_gram37 box8141_11_gram38
private theorem box8141_11_gram36_checked : box8141_11_gram36.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram34_right = true :=
  Tree.checkToFrom_split_eq box8141_11_gram36_run box8141_11_gram36_left_eq box8141_11_gram36_right_eq box8141_11_gram37_checked box8141_11_gram38_checked

def box8141_11_gram34 : Tree 12 := .split 1 0xb194 1 7 (38016008727246) box8141_11_gram35 box8141_11_gram36
private theorem box8141_11_gram34_checked : box8141_11_gram34.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram33_left = true :=
  Tree.checkToFrom_split_eq box8141_11_gram34_run box8141_11_gram34_left_eq box8141_11_gram34_right_eq box8141_11_gram35_checked box8141_11_gram36_checked

private theorem box8141_11_gram39_run : box8141_11_gram33_right.bind (run row8141Orientation.signs 0 0x0) = box8141_11_gram33_right :=
  run_from_zero row8141Orientation.signs 0 box8141_11_gram33_right

private def box8141_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram33_right 0 0 1 7 (38016008727246) false).map Grid.toRows)
private def box8141_11_gram39_left : Option (Grid 12) := box8141_11_gram39_leftRows.map Grid.ofRows
private theorem box8141_11_gram39_left_eq : splitChild? row8141Orientation.signs box8141_11_gram33_right 0 0 1 7 (38016008727246) false = box8141_11_gram39_left := by decide +kernel

private def box8141_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram33_right 0 0 1 7 (38016008727246) true).map Grid.toRows)
private def box8141_11_gram39_right : Option (Grid 12) := box8141_11_gram39_rightRows.map Grid.ofRows
private theorem box8141_11_gram39_right_eq : splitChild? row8141Orientation.signs box8141_11_gram33_right 0 0 1 7 (38016008727246) true = box8141_11_gram39_right := by decide +kernel

private def box8141_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram39_left.bind (run row8141Orientation.signs 1 0xa173))).map Grid.toRows)
private def box8141_11_gram40_run0 : Option (Grid 12) := box8141_11_gram40_run0Rows.map Grid.ofRows
private theorem box8141_11_gram40_run0_eq : (box8141_11_gram39_left.bind (run row8141Orientation.signs 1 0xa173)) = box8141_11_gram40_run0 := by decide +kernel

private theorem box8141_11_gram40_run : box8141_11_gram39_left.bind (run row8141Orientation.signs 1 0xa173) = box8141_11_gram40_run0 :=
  box8141_11_gram40_run0_eq

private def box8141_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram40_run0 0 0 1 9 (153034476205121) false).map Grid.toRows)
private def box8141_11_gram40_left : Option (Grid 12) := box8141_11_gram40_leftRows.map Grid.ofRows
private theorem box8141_11_gram40_left_eq : splitChild? row8141Orientation.signs box8141_11_gram40_run0 0 0 1 9 (153034476205121) false = box8141_11_gram40_left := by decide +kernel

private def box8141_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram40_run0 0 0 1 9 (153034476205121) true).map Grid.toRows)
private def box8141_11_gram40_right : Option (Grid 12) := box8141_11_gram40_rightRows.map Grid.ofRows
private theorem box8141_11_gram40_right_eq : splitChild? row8141Orientation.signs box8141_11_gram40_run0 0 0 1 9 (153034476205121) true = box8141_11_gram40_right := by decide +kernel

private def box8141_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram40_left.bind (run row8141Orientation.signs 23 0x64a8a671a187a184816487b9a1b88196a1b561948164519896b76194986476b1967196b7617476b151b9b197b194))).map Grid.toRows)
private def box8141_11_gram41_run0 : Option (Grid 12) := box8141_11_gram41_run0Rows.map Grid.ofRows
private theorem box8141_11_gram41_run0_eq : (box8141_11_gram40_left.bind (run row8141Orientation.signs 23 0x64a8a671a187a184816487b9a1b88196a1b561948164519896b76194986476b1967196b7617476b151b9b197b194)) = box8141_11_gram41_run0 := by decide +kernel

private theorem box8141_11_gram41_run : box8141_11_gram40_left.bind (run row8141Orientation.signs 23 0x64a8a671a187a184816487b9a1b88196a1b561948164519896b76194986476b1967196b7617476b151b9b197b194) = box8141_11_gram41_run0 :=
  box8141_11_gram41_run0_eq

def box8141_11_gram41 : Tree 12 := .close 23 0x64a8a671a187a184816487b9a1b88196a1b561948164519896b76194986476b1967196b7617476b151b9b197b194
private theorem box8141_11_gram41_checked : box8141_11_gram41.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram40_left = true :=
  Tree.checkToFrom_close_eq box8141_11_gram41_run (by decide +kernel)

private def box8141_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram40_right.bind (run row8141Orientation.signs 32 0x51b8a486a1b5b194a6846174816476b1a671b496a486a684617476b1a67196b7a486b194617476b1a671617476b151b8b471a1b5b194617476b1b471b1946174b49696b776b1b197b1945194))).map Grid.toRows)
private def box8141_11_gram42_run0 : Option (Grid 12) := box8141_11_gram42_run0Rows.map Grid.ofRows
private theorem box8141_11_gram42_run0_eq : (box8141_11_gram40_right.bind (run row8141Orientation.signs 32 0x51b8a486a1b5b194a6846174816476b1a671b496a486a684617476b1a67196b7a486b194617476b1a671617476b151b8b471a1b5b194617476b1b471b1946174b49696b776b1b197b1945194)) = box8141_11_gram42_run0 := by decide +kernel

private def box8141_11_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram42_run0.bind (run row8141Orientation.signs 6 0x51b8a486a1b5b194a6846174))).map Grid.toRows)
private def box8141_11_gram42_run32 : Option (Grid 12) := box8141_11_gram42_run32Rows.map Grid.ofRows
private theorem box8141_11_gram42_run32_eq : (box8141_11_gram42_run0.bind (run row8141Orientation.signs 6 0x51b8a486a1b5b194a6846174)) = box8141_11_gram42_run32 := by decide +kernel

private theorem box8141_11_gram42_run : box8141_11_gram40_right.bind (run row8141Orientation.signs 38 0x51b8a486a1b5b194a6846174816476b1a671b496a486a684617476b1a67196b7a486b194617476b1a671617476b151b8b471a1b5b194617476b1b471b1946174b49696b776b1b197b1945194) = box8141_11_gram42_run32 :=
  run_from_eq row8141Orientation.signs 32 6 0x51b8a486a1b5b194a6846174816476b1a671b496a486a684617476b1a67196b7a486b194617476b1a671617476b151b8b471a1b5b194617476b1b471b1946174b49696b776b1b197b1945194 box8141_11_gram42_run0_eq (box8141_11_gram42_run32_eq)

private def box8141_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram42_run32 0 0 1 7 (31755989566172) false).map Grid.toRows)
private def box8141_11_gram42_left : Option (Grid 12) := box8141_11_gram42_leftRows.map Grid.ofRows
private theorem box8141_11_gram42_left_eq : splitChild? row8141Orientation.signs box8141_11_gram42_run32 0 0 1 7 (31755989566172) false = box8141_11_gram42_left := by decide +kernel

private def box8141_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram42_run32 0 0 1 7 (31755989566172) true).map Grid.toRows)
private def box8141_11_gram42_right : Option (Grid 12) := box8141_11_gram42_rightRows.map Grid.ofRows
private theorem box8141_11_gram42_right_eq : splitChild? row8141Orientation.signs box8141_11_gram42_run32 0 0 1 7 (31755989566172) true = box8141_11_gram42_right := by decide +kernel

private def box8141_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram42_left.bind (run row8141Orientation.signs 8 0x64a8a671a1b8819696b776b1b197a173))).map Grid.toRows)
private def box8141_11_gram43_run0 : Option (Grid 12) := box8141_11_gram43_run0Rows.map Grid.ofRows
private theorem box8141_11_gram43_run0_eq : (box8141_11_gram42_left.bind (run row8141Orientation.signs 8 0x64a8a671a1b8819696b776b1b197a173)) = box8141_11_gram43_run0 := by decide +kernel

private theorem box8141_11_gram43_run : box8141_11_gram42_left.bind (run row8141Orientation.signs 8 0x64a8a671a1b8819696b776b1b197a173) = box8141_11_gram43_run0 :=
  box8141_11_gram43_run0_eq

def box8141_11_gram43 : Tree 12 := .close 8 0x64a8a671a1b8819696b776b1b197a173
private theorem box8141_11_gram43_checked : box8141_11_gram43.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram42_left = true :=
  Tree.checkToFrom_close_eq box8141_11_gram43_run (by decide +kernel)

private def box8141_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram42_right.bind (run row8141Orientation.signs 32 0xa184a174a4708170874087b980a7a486a684a0628062a671a271a071a1b872b621b68196a486b2a5a285b194a684a1749864876481648064a0736071213096b7a48682b5b2a5a285a684617476b1a671b471a486b2768276a1b5b194a684a3746174876476b1a671b4717240324051b8b197a486a1b5a68496746174816476b17491a671437140717031))).map Grid.toRows)
private def box8141_11_gram44_run0 : Option (Grid 12) := box8141_11_gram44_run0Rows.map Grid.ofRows
private theorem box8141_11_gram44_run0_eq : (box8141_11_gram42_right.bind (run row8141Orientation.signs 32 0xa184a174a4708170874087b980a7a486a684a0628062a671a271a071a1b872b621b68196a486b2a5a285b194a684a1749864876481648064a0736071213096b7a48682b5b2a5a285a684617476b1a671b471a486b2768276a1b5b194a684a3746174876476b1a671b4717240324051b8b197a486a1b5a68496746174816476b17491a671437140717031)) = box8141_11_gram44_run0 := by decide +kernel

private def box8141_11_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram44_run0.bind (run row8141Orientation.signs 32 0xa184a174a4708170874087b980a7a486a684a0628062a671a271a071a1b872b621b68196a486b2a5a285b194a684a1749864876481648064a0736071213096b7a48682b5b2a5a285a684))).map Grid.toRows)
private def box8141_11_gram44_run32 : Option (Grid 12) := box8141_11_gram44_run32Rows.map Grid.ofRows
private theorem box8141_11_gram44_run32_eq : (box8141_11_gram44_run0.bind (run row8141Orientation.signs 32 0xa184a174a4708170874087b980a7a486a684a0628062a671a271a071a1b872b621b68196a486b2a5a285b194a684a1749864876481648064a0736071213096b7a48682b5b2a5a285a684)) = box8141_11_gram44_run32 := by decide +kernel

private def box8141_11_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram44_run32.bind (run row8141Orientation.signs 5 0xa184a174a47081708740))).map Grid.toRows)
private def box8141_11_gram44_run64 : Option (Grid 12) := box8141_11_gram44_run64Rows.map Grid.ofRows
private theorem box8141_11_gram44_run64_eq : (box8141_11_gram44_run32.bind (run row8141Orientation.signs 5 0xa184a174a47081708740)) = box8141_11_gram44_run64 := by decide +kernel

private theorem box8141_11_gram44_run : box8141_11_gram42_right.bind (run row8141Orientation.signs 69 0xa184a174a4708170874087b980a7a486a684a0628062a671a271a071a1b872b621b68196a486b2a5a285b194a684a1749864876481648064a0736071213096b7a48682b5b2a5a285a684617476b1a671b471a486b2768276a1b5b194a684a3746174876476b1a671b4717240324051b8b197a486a1b5a68496746174816476b17491a671437140717031) = box8141_11_gram44_run64 :=
  run_from_eq row8141Orientation.signs 32 37 0xa184a174a4708170874087b980a7a486a684a0628062a671a271a071a1b872b621b68196a486b2a5a285b194a684a1749864876481648064a0736071213096b7a48682b5b2a5a285a684617476b1a671b471a486b2768276a1b5b194a684a3746174876476b1a671b4717240324051b8b197a486a1b5a68496746174816476b17491a671437140717031 box8141_11_gram44_run0_eq (run_from_eq row8141Orientation.signs 32 5 0xa184a174a4708170874087b980a7a486a684a0628062a671a271a071a1b872b621b68196a486b2a5a285b194a684a1749864876481648064a0736071213096b7a48682b5b2a5a285a684 box8141_11_gram44_run32_eq (box8141_11_gram44_run64_eq))

def box8141_11_gram44 : Tree 12 := .close 69 0xa184a174a4708170874087b980a7a486a684a0628062a671a271a071a1b872b621b68196a486b2a5a285b194a684a1749864876481648064a0736071213096b7a48682b5b2a5a285a684617476b1a671b471a486b2768276a1b5b194a684a3746174876476b1a671b4717240324051b8b197a486a1b5a68496746174816476b17491a671437140717031
private theorem box8141_11_gram44_checked : box8141_11_gram44.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram42_right = true :=
  Tree.checkToFrom_close_eq box8141_11_gram44_run (by decide +kernel)

def box8141_11_gram42 : Tree 12 := .split 38 0x51b8a486a1b5b194a6846174816476b1a671b496a486a684617476b1a67196b7a486b194617476b1a671617476b151b8b471a1b5b194617476b1b471b1946174b49696b776b1b197b1945194 1 7 (31755989566172) box8141_11_gram43 box8141_11_gram44
private theorem box8141_11_gram42_checked : box8141_11_gram42.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram40_right = true :=
  Tree.checkToFrom_split_eq box8141_11_gram42_run box8141_11_gram42_left_eq box8141_11_gram42_right_eq box8141_11_gram43_checked box8141_11_gram44_checked

def box8141_11_gram40 : Tree 12 := .split 1 0xa173 1 9 (153034476205121) box8141_11_gram41 box8141_11_gram42
private theorem box8141_11_gram40_checked : box8141_11_gram40.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram39_left = true :=
  Tree.checkToFrom_split_eq box8141_11_gram40_run box8141_11_gram40_left_eq box8141_11_gram40_right_eq box8141_11_gram41_checked box8141_11_gram42_checked

private def box8141_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram39_right.bind (run row8141Orientation.signs 6 0x72402140b197607140717031))).map Grid.toRows)
private def box8141_11_gram45_run0 : Option (Grid 12) := box8141_11_gram45_run0Rows.map Grid.ofRows
private theorem box8141_11_gram45_run0_eq : (box8141_11_gram39_right.bind (run row8141Orientation.signs 6 0x72402140b197607140717031)) = box8141_11_gram45_run0 := by decide +kernel

private theorem box8141_11_gram45_run : box8141_11_gram39_right.bind (run row8141Orientation.signs 6 0x72402140b197607140717031) = box8141_11_gram45_run0 :=
  box8141_11_gram45_run0_eq

private def box8141_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram45_run0 0 0 1 9 (153034476205121) false).map Grid.toRows)
private def box8141_11_gram45_left : Option (Grid 12) := box8141_11_gram45_leftRows.map Grid.ofRows
private theorem box8141_11_gram45_left_eq : splitChild? row8141Orientation.signs box8141_11_gram45_run0 0 0 1 9 (153034476205121) false = box8141_11_gram45_left := by decide +kernel

private def box8141_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram45_run0 0 0 1 9 (153034476205121) true).map Grid.toRows)
private def box8141_11_gram45_right : Option (Grid 12) := box8141_11_gram45_rightRows.map Grid.ofRows
private theorem box8141_11_gram45_right_eq : splitChild? row8141Orientation.signs box8141_11_gram45_run0 0 0 1 9 (153034476205121) true = box8141_11_gram45_right := by decide +kernel

private def box8141_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram45_left.bind (run row8141Orientation.signs 15 0x82b5b2a5a2856174b27676b1b194b471b194b49696b782b6b27676b1b194))).map Grid.toRows)
private def box8141_11_gram46_run0 : Option (Grid 12) := box8141_11_gram46_run0Rows.map Grid.ofRows
private theorem box8141_11_gram46_run0_eq : (box8141_11_gram45_left.bind (run row8141Orientation.signs 15 0x82b5b2a5a2856174b27676b1b194b471b194b49696b782b6b27676b1b194)) = box8141_11_gram46_run0 := by decide +kernel

private theorem box8141_11_gram46_run : box8141_11_gram45_left.bind (run row8141Orientation.signs 15 0x82b5b2a5a2856174b27676b1b194b471b194b49696b782b6b27676b1b194) = box8141_11_gram46_run0 :=
  box8141_11_gram46_run0_eq

private def box8141_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram46_run0 0 0 1 7 (44276027888320) false).map Grid.toRows)
private def box8141_11_gram46_left : Option (Grid 12) := box8141_11_gram46_leftRows.map Grid.ofRows
private theorem box8141_11_gram46_left_eq : splitChild? row8141Orientation.signs box8141_11_gram46_run0 0 0 1 7 (44276027888320) false = box8141_11_gram46_left := by decide +kernel

private def box8141_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram46_run0 0 0 1 7 (44276027888320) true).map Grid.toRows)
private def box8141_11_gram46_right : Option (Grid 12) := box8141_11_gram46_rightRows.map Grid.ofRows
private theorem box8141_11_gram46_right_eq : splitChild? row8141Orientation.signs box8141_11_gram46_run0 0 0 1 7 (44276027888320) true = box8141_11_gram46_right := by decide +kernel

private def box8141_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram46_left.bind (run row8141Orientation.signs 32 0x50b25092b0729072b062b26192415021217090b772b621b6b2a592a5a295926351b2b06263716071a9b8a2b896b782b5b2a5a28561946174986476b1217096b782b672b6b276b2a5a2856194617476b1904163707240324051b896b7b197617476b193714371607140717031))).map Grid.toRows)
private def box8141_11_gram47_run0 : Option (Grid 12) := box8141_11_gram47_run0Rows.map Grid.ofRows
private theorem box8141_11_gram47_run0_eq : (box8141_11_gram46_left.bind (run row8141Orientation.signs 32 0x50b25092b0729072b062b26192415021217090b772b621b6b2a592a5a295926351b2b06263716071a9b8a2b896b782b5b2a5a28561946174986476b1217096b782b672b6b276b2a5a2856194617476b1904163707240324051b896b7b197617476b193714371607140717031)) = box8141_11_gram47_run0 := by decide +kernel

private def box8141_11_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram47_run0.bind (run row8141Orientation.signs 22 0x50b25092b0729072b062b26192415021217090b772b621b6b2a592a5a295926351b2b06263716071a9b8a2b8))).map Grid.toRows)
private def box8141_11_gram47_run32 : Option (Grid 12) := box8141_11_gram47_run32Rows.map Grid.ofRows
private theorem box8141_11_gram47_run32_eq : (box8141_11_gram47_run0.bind (run row8141Orientation.signs 22 0x50b25092b0729072b062b26192415021217090b772b621b6b2a592a5a295926351b2b06263716071a9b8a2b8)) = box8141_11_gram47_run32 := by decide +kernel

private theorem box8141_11_gram47_run : box8141_11_gram46_left.bind (run row8141Orientation.signs 54 0x50b25092b0729072b062b26192415021217090b772b621b6b2a592a5a295926351b2b06263716071a9b8a2b896b782b5b2a5a28561946174986476b1217096b782b672b6b276b2a5a2856194617476b1904163707240324051b896b7b197617476b193714371607140717031) = box8141_11_gram47_run32 :=
  run_from_eq row8141Orientation.signs 32 22 0x50b25092b0729072b062b26192415021217090b772b621b6b2a592a5a295926351b2b06263716071a9b8a2b896b782b5b2a5a28561946174986476b1217096b782b672b6b276b2a5a2856194617476b1904163707240324051b896b7b197617476b193714371607140717031 box8141_11_gram47_run0_eq (box8141_11_gram47_run32_eq)

def box8141_11_gram47 : Tree 12 := .close 54 0x50b25092b0729072b062b26192415021217090b772b621b6b2a592a5a295926351b2b06263716071a9b8a2b896b782b5b2a5a28561946174986476b1217096b782b672b6b276b2a5a2856194617476b1904163707240324051b896b7b197617476b193714371607140717031
private theorem box8141_11_gram47_checked : box8141_11_gram47.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram46_left = true :=
  Tree.checkToFrom_close_eq box8141_11_gram47_run (by decide +kernel)

private def box8141_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram46_right.bind (run row8141Orientation.signs 32 0x50b25092b0729052b26192415021217090b772b621b6b2a592a5617451b276b1a271b276a1b551b2b0622170724051b8b19772b6b2a5a2858164607140717031))).map Grid.toRows)
private def box8141_11_gram48_run0 : Option (Grid 12) := box8141_11_gram48_run0Rows.map Grid.ofRows
private theorem box8141_11_gram48_run0_eq : (box8141_11_gram46_right.bind (run row8141Orientation.signs 32 0x50b25092b0729052b26192415021217090b772b621b6b2a592a5617451b276b1a271b276a1b551b2b0622170724051b8b19772b6b2a5a2858164607140717031)) = box8141_11_gram48_run0 := by decide +kernel

private theorem box8141_11_gram48_run : box8141_11_gram46_right.bind (run row8141Orientation.signs 32 0x50b25092b0729052b26192415021217090b772b621b6b2a592a5617451b276b1a271b276a1b551b2b0622170724051b8b19772b6b2a5a2858164607140717031) = box8141_11_gram48_run0 :=
  box8141_11_gram48_run0_eq

def box8141_11_gram48 : Tree 12 := .close 32 0x50b25092b0729052b26192415021217090b772b621b6b2a592a5617451b276b1a271b276a1b551b2b0622170724051b8b19772b6b2a5a2858164607140717031
private theorem box8141_11_gram48_checked : box8141_11_gram48.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box8141_11_gram48_run (by decide +kernel)

def box8141_11_gram46 : Tree 12 := .split 15 0x82b5b2a5a2856174b27676b1b194b471b194b49696b782b6b27676b1b194 1 7 (44276027888320) box8141_11_gram47 box8141_11_gram48
private theorem box8141_11_gram46_checked : box8141_11_gram46.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram45_left = true :=
  Tree.checkToFrom_split_eq box8141_11_gram46_run box8141_11_gram46_left_eq box8141_11_gram46_right_eq box8141_11_gram47_checked box8141_11_gram48_checked

private def box8141_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram45_right.bind (run row8141Orientation.signs 32 0x219551b2b2619241217072b621b6b2a5a271217072b6b2a5a271217072b6b2a5a271217072b621b6a1b5b2a5a28551b882b5b2a5a285816482b6b276617476b1b194b471b194b470b197b097b06274919071))).map Grid.toRows)
private def box8141_11_gram49_run0 : Option (Grid 12) := box8141_11_gram49_run0Rows.map Grid.ofRows
private theorem box8141_11_gram49_run0_eq : (box8141_11_gram45_right.bind (run row8141Orientation.signs 32 0x219551b2b2619241217072b621b6b2a5a271217072b6b2a5a271217072b6b2a5a271217072b621b6a1b5b2a5a28551b882b5b2a5a285816482b6b276617476b1b194b471b194b470b197b097b06274919071)) = box8141_11_gram49_run0 := by decide +kernel

private def box8141_11_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram49_run0.bind (run row8141Orientation.signs 9 0x219551b2b2619241217072b621b6b2a5a271))).map Grid.toRows)
private def box8141_11_gram49_run32 : Option (Grid 12) := box8141_11_gram49_run32Rows.map Grid.ofRows
private theorem box8141_11_gram49_run32_eq : (box8141_11_gram49_run0.bind (run row8141Orientation.signs 9 0x219551b2b2619241217072b621b6b2a5a271)) = box8141_11_gram49_run32 := by decide +kernel

private theorem box8141_11_gram49_run : box8141_11_gram45_right.bind (run row8141Orientation.signs 41 0x219551b2b2619241217072b621b6b2a5a271217072b6b2a5a271217072b6b2a5a271217072b621b6a1b5b2a5a28551b882b5b2a5a285816482b6b276617476b1b194b471b194b470b197b097b06274919071) = box8141_11_gram49_run32 :=
  run_from_eq row8141Orientation.signs 32 9 0x219551b2b2619241217072b621b6b2a5a271217072b6b2a5a271217072b6b2a5a271217072b621b6a1b5b2a5a28551b882b5b2a5a285816482b6b276617476b1b194b471b194b470b197b097b06274919071 box8141_11_gram49_run0_eq (box8141_11_gram49_run32_eq)

def box8141_11_gram49 : Tree 12 := .close 41 0x219551b2b2619241217072b621b6b2a5a271217072b6b2a5a271217072b6b2a5a271217072b621b6a1b5b2a5a28551b882b5b2a5a285816482b6b276617476b1b194b471b194b470b197b097b06274919071
private theorem box8141_11_gram49_checked : box8141_11_gram49.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box8141_11_gram49_run (by decide +kernel)

def box8141_11_gram45 : Tree 12 := .split 6 0x72402140b197607140717031 1 9 (153034476205121) box8141_11_gram46 box8141_11_gram49
private theorem box8141_11_gram45_checked : box8141_11_gram45.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram39_right = true :=
  Tree.checkToFrom_split_eq box8141_11_gram45_run box8141_11_gram45_left_eq box8141_11_gram45_right_eq box8141_11_gram46_checked box8141_11_gram49_checked

def box8141_11_gram39 : Tree 12 := .split 0 0x0 1 7 (38016008727246) box8141_11_gram40 box8141_11_gram45
private theorem box8141_11_gram39_checked : box8141_11_gram39.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram33_right = true :=
  Tree.checkToFrom_split_eq box8141_11_gram39_run box8141_11_gram39_left_eq box8141_11_gram39_right_eq box8141_11_gram40_checked box8141_11_gram45_checked

def box8141_11_gram33 : Tree 12 := .split 0 0x0 1 9 (142719556113707) box8141_11_gram34 box8141_11_gram39
theorem box8141_11_gram33_checked : box8141_11_gram33.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram32_left = true :=
  Tree.checkToFrom_split_eq box8141_11_gram33_run box8141_11_gram33_left_eq box8141_11_gram33_right_eq box8141_11_gram34_checked box8141_11_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

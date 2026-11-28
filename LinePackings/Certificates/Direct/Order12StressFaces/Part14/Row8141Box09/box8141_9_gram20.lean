module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box09.Bounds

/-! # Gram checks for row 8141 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8141_9_gram20_run : box8141_9_gram0_right.bind (run row8141Orientation.signs 0 0x0) = box8141_9_gram0_right :=
  run_from_zero row8141Orientation.signs 0 box8141_9_gram0_right

private def box8141_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram0_right 0 0 1 7 (75559968362276) false).map Grid.toRows)
private def box8141_9_gram20_left : Option (Grid 12) := box8141_9_gram20_leftRows.map Grid.ofRows
private theorem box8141_9_gram20_left_eq : splitChild? row8141Orientation.signs box8141_9_gram0_right 0 0 1 7 (75559968362276) false = box8141_9_gram20_left := by decide +kernel

private def box8141_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram0_right 0 0 1 7 (75559968362276) true).map Grid.toRows)
private def box8141_9_gram20_right : Option (Grid 12) := box8141_9_gram20_rightRows.map Grid.ofRows
private theorem box8141_9_gram20_right_eq : splitChild? row8141Orientation.signs box8141_9_gram0_right 0 0 1 7 (75559968362276) true = box8141_9_gram20_right := by decide +kernel

private def box8141_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram20_left.bind (run row8141Orientation.signs 2 0x321076b9))).map Grid.toRows)
private def box8141_9_gram21_run0 : Option (Grid 12) := box8141_9_gram21_run0Rows.map Grid.ofRows
private theorem box8141_9_gram21_run0_eq : (box8141_9_gram20_left.bind (run row8141Orientation.signs 2 0x321076b9)) = box8141_9_gram21_run0 := by decide +kernel

private theorem box8141_9_gram21_run : box8141_9_gram20_left.bind (run row8141Orientation.signs 2 0x321076b9) = box8141_9_gram21_run0 :=
  box8141_9_gram21_run0_eq

private def box8141_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram21_run0 0 0 1 9 (163579963012862) false).map Grid.toRows)
private def box8141_9_gram21_left : Option (Grid 12) := box8141_9_gram21_leftRows.map Grid.ofRows
private theorem box8141_9_gram21_left_eq : splitChild? row8141Orientation.signs box8141_9_gram21_run0 0 0 1 9 (163579963012862) false = box8141_9_gram21_left := by decide +kernel

private def box8141_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram21_run0 0 0 1 9 (163579963012862) true).map Grid.toRows)
private def box8141_9_gram21_right : Option (Grid 12) := box8141_9_gram21_rightRows.map Grid.ofRows
private theorem box8141_9_gram21_right_eq : splitChild? row8141Orientation.signs box8141_9_gram21_run0 0 0 1 9 (163579963012862) true = box8141_9_gram21_right := by decide +kernel

private theorem box8141_9_gram22_run : box8141_9_gram21_left.bind (run row8141Orientation.signs 0 0x0) = box8141_9_gram21_left :=
  run_from_zero row8141Orientation.signs 0 box8141_9_gram21_left

private def box8141_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram21_left 0 0 1 7 (49438687612095) false).map Grid.toRows)
private def box8141_9_gram22_left : Option (Grid 12) := box8141_9_gram22_leftRows.map Grid.ofRows
private theorem box8141_9_gram22_left_eq : splitChild? row8141Orientation.signs box8141_9_gram21_left 0 0 1 7 (49438687612095) false = box8141_9_gram22_left := by decide +kernel

private def box8141_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram21_left 0 0 1 7 (49438687612095) true).map Grid.toRows)
private def box8141_9_gram22_right : Option (Grid 12) := box8141_9_gram22_rightRows.map Grid.ofRows
private theorem box8141_9_gram22_right_eq : splitChild? row8141Orientation.signs box8141_9_gram21_left 0 0 1 7 (49438687612095) true = box8141_9_gram22_right := by decide +kernel

private def box8141_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram22_left.bind (run row8141Orientation.signs 8 0xb2a5a28582b6b2767240214040717031))).map Grid.toRows)
private def box8141_9_gram23_run0 : Option (Grid 12) := box8141_9_gram23_run0Rows.map Grid.ofRows
private theorem box8141_9_gram23_run0_eq : (box8141_9_gram22_left.bind (run row8141Orientation.signs 8 0xb2a5a28582b6b2767240214040717031)) = box8141_9_gram23_run0 := by decide +kernel

private theorem box8141_9_gram23_run : box8141_9_gram22_left.bind (run row8141Orientation.signs 8 0xb2a5a28582b6b2767240214040717031) = box8141_9_gram23_run0 :=
  box8141_9_gram23_run0_eq

private def box8141_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram23_run0 0 0 1 9 (142156290578297) false).map Grid.toRows)
private def box8141_9_gram23_left : Option (Grid 12) := box8141_9_gram23_leftRows.map Grid.ofRows
private theorem box8141_9_gram23_left_eq : splitChild? row8141Orientation.signs box8141_9_gram23_run0 0 0 1 9 (142156290578297) false = box8141_9_gram23_left := by decide +kernel

private def box8141_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram23_run0 0 0 1 9 (142156290578297) true).map Grid.toRows)
private def box8141_9_gram23_right : Option (Grid 12) := box8141_9_gram23_rightRows.map Grid.ofRows
private theorem box8141_9_gram23_right_eq : splitChild? row8141Orientation.signs box8141_9_gram23_run0 0 0 1 9 (142156290578297) true = box8141_9_gram23_right := by decide +kernel

private def box8141_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram23_left.bind (run row8141Orientation.signs 5 0xb3988371b198b1948194))).map Grid.toRows)
private def box8141_9_gram24_run0 : Option (Grid 12) := box8141_9_gram24_run0Rows.map Grid.ofRows
private theorem box8141_9_gram24_run0_eq : (box8141_9_gram23_left.bind (run row8141Orientation.signs 5 0xb3988371b198b1948194)) = box8141_9_gram24_run0 := by decide +kernel

private theorem box8141_9_gram24_run : box8141_9_gram23_left.bind (run row8141Orientation.signs 5 0xb3988371b198b1948194) = box8141_9_gram24_run0 :=
  box8141_9_gram24_run0_eq

private def box8141_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram24_run0 0 0 1 7 (36378047237004) false).map Grid.toRows)
private def box8141_9_gram24_left : Option (Grid 12) := box8141_9_gram24_leftRows.map Grid.ofRows
private theorem box8141_9_gram24_left_eq : splitChild? row8141Orientation.signs box8141_9_gram24_run0 0 0 1 7 (36378047237004) false = box8141_9_gram24_left := by decide +kernel

private def box8141_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram24_run0 0 0 1 7 (36378047237004) true).map Grid.toRows)
private def box8141_9_gram24_right : Option (Grid 12) := box8141_9_gram24_rightRows.map Grid.ofRows
private theorem box8141_9_gram24_right_eq : splitChild? row8141Orientation.signs box8141_9_gram24_run0 0 0 1 7 (36378047237004) true = box8141_9_gram24_right := by decide +kernel

private def box8141_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram24_left.bind (run row8141Orientation.signs 32 0xb276b2a5a295a27492637691637172616321632076b9a9b8a4b874a8b598a49896b772b6b896b4966194986496716071213085ba87b976b9a9b8b59896b761749864769196713240431076b996b796b176b143714071b19774917031))).map Grid.toRows)
private def box8141_9_gram25_run0 : Option (Grid 12) := box8141_9_gram25_run0Rows.map Grid.ofRows
private theorem box8141_9_gram25_run0_eq : (box8141_9_gram24_left.bind (run row8141Orientation.signs 32 0xb276b2a5a295a27492637691637172616321632076b9a9b8a4b874a8b598a49896b772b6b896b4966194986496716071213085ba87b976b9a9b8b59896b761749864769196713240431076b996b796b176b143714071b19774917031)) = box8141_9_gram25_run0 := by decide +kernel

private def box8141_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram25_run0.bind (run row8141Orientation.signs 14 0xb276b2a5a295a27492637691637172616321632076b9a9b8a4b874a8))).map Grid.toRows)
private def box8141_9_gram25_run32 : Option (Grid 12) := box8141_9_gram25_run32Rows.map Grid.ofRows
private theorem box8141_9_gram25_run32_eq : (box8141_9_gram25_run0.bind (run row8141Orientation.signs 14 0xb276b2a5a295a27492637691637172616321632076b9a9b8a4b874a8)) = box8141_9_gram25_run32 := by decide +kernel

private theorem box8141_9_gram25_run : box8141_9_gram24_left.bind (run row8141Orientation.signs 46 0xb276b2a5a295a27492637691637172616321632076b9a9b8a4b874a8b598a49896b772b6b896b4966194986496716071213085ba87b976b9a9b8b59896b761749864769196713240431076b996b796b176b143714071b19774917031) = box8141_9_gram25_run32 :=
  run_from_eq row8141Orientation.signs 32 14 0xb276b2a5a295a27492637691637172616321632076b9a9b8a4b874a8b598a49896b772b6b896b4966194986496716071213085ba87b976b9a9b8b59896b761749864769196713240431076b996b796b176b143714071b19774917031 box8141_9_gram25_run0_eq (box8141_9_gram25_run32_eq)

def box8141_9_gram25 : Tree 12 := .close 46 0xb276b2a5a295a27492637691637172616321632076b9a9b8a4b874a8b598a49896b772b6b896b4966194986496716071213085ba87b976b9a9b8b59896b761749864769196713240431076b996b796b176b143714071b19774917031
private theorem box8141_9_gram25_checked : box8141_9_gram25.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box8141_9_gram25_run (by decide +kernel)

private def box8141_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram24_right.bind (run row8141Orientation.signs 32 0x7642427172417421217076b974b996b7b49772b62174b46270429671b471b27142717421217076b996b772b6b276b2a56174217476b19671a2b872b6b27682b5b2a5a2856174b17376b1b37082b6b2766174b17396b176b1b071b32172403240b197b173b0624371607140717031))).map Grid.toRows)
private def box8141_9_gram26_run0 : Option (Grid 12) := box8141_9_gram26_run0Rows.map Grid.ofRows
private theorem box8141_9_gram26_run0_eq : (box8141_9_gram24_right.bind (run row8141Orientation.signs 32 0x7642427172417421217076b974b996b7b49772b62174b46270429671b471b27142717421217076b996b772b6b276b2a56174217476b19671a2b872b6b27682b5b2a5a2856174b17376b1b37082b6b2766174b17396b176b1b071b32172403240b197b173b0624371607140717031)) = box8141_9_gram26_run0 := by decide +kernel

private def box8141_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram26_run0.bind (run row8141Orientation.signs 23 0x7642427172417421217076b974b996b7b49772b62174b46270429671b471b27142717421217076b996b772b6b276))).map Grid.toRows)
private def box8141_9_gram26_run32 : Option (Grid 12) := box8141_9_gram26_run32Rows.map Grid.ofRows
private theorem box8141_9_gram26_run32_eq : (box8141_9_gram26_run0.bind (run row8141Orientation.signs 23 0x7642427172417421217076b974b996b7b49772b62174b46270429671b471b27142717421217076b996b772b6b276)) = box8141_9_gram26_run32 := by decide +kernel

private theorem box8141_9_gram26_run : box8141_9_gram24_right.bind (run row8141Orientation.signs 55 0x7642427172417421217076b974b996b7b49772b62174b46270429671b471b27142717421217076b996b772b6b276b2a56174217476b19671a2b872b6b27682b5b2a5a2856174b17376b1b37082b6b2766174b17396b176b1b071b32172403240b197b173b0624371607140717031) = box8141_9_gram26_run32 :=
  run_from_eq row8141Orientation.signs 32 23 0x7642427172417421217076b974b996b7b49772b62174b46270429671b471b27142717421217076b996b772b6b276b2a56174217476b19671a2b872b6b27682b5b2a5a2856174b17376b1b37082b6b2766174b17396b176b1b071b32172403240b197b173b0624371607140717031 box8141_9_gram26_run0_eq (box8141_9_gram26_run32_eq)

def box8141_9_gram26 : Tree 12 := .close 55 0x7642427172417421217076b974b996b7b49772b62174b46270429671b471b27142717421217076b996b772b6b276b2a56174217476b19671a2b872b6b27682b5b2a5a2856174b17376b1b37082b6b2766174b17396b176b1b071b32172403240b197b173b0624371607140717031
private theorem box8141_9_gram26_checked : box8141_9_gram26.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box8141_9_gram26_run (by decide +kernel)

def box8141_9_gram24 : Tree 12 := .split 5 0xb3988371b198b1948194 1 7 (36378047237004) box8141_9_gram25 box8141_9_gram26
private theorem box8141_9_gram24_checked : box8141_9_gram24.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram23_left = true :=
  Tree.checkToFrom_split_eq box8141_9_gram24_run box8141_9_gram24_left_eq box8141_9_gram24_right_eq box8141_9_gram25_checked box8141_9_gram26_checked

private def box8141_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram23_right.bind (run row8141Orientation.signs 1 0xb194))).map Grid.toRows)
private def box8141_9_gram27_run0 : Option (Grid 12) := box8141_9_gram27_run0Rows.map Grid.ofRows
private theorem box8141_9_gram27_run0_eq : (box8141_9_gram23_right.bind (run row8141Orientation.signs 1 0xb194)) = box8141_9_gram27_run0 := by decide +kernel

private theorem box8141_9_gram27_run : box8141_9_gram23_right.bind (run row8141Orientation.signs 1 0xb194) = box8141_9_gram27_run0 :=
  box8141_9_gram27_run0_eq

private def box8141_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram27_run0 0 0 1 7 (36378047237004) false).map Grid.toRows)
private def box8141_9_gram27_left : Option (Grid 12) := box8141_9_gram27_leftRows.map Grid.ofRows
private theorem box8141_9_gram27_left_eq : splitChild? row8141Orientation.signs box8141_9_gram27_run0 0 0 1 7 (36378047237004) false = box8141_9_gram27_left := by decide +kernel

private def box8141_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram27_run0 0 0 1 7 (36378047237004) true).map Grid.toRows)
private def box8141_9_gram27_right : Option (Grid 12) := box8141_9_gram27_rightRows.map Grid.ofRows
private theorem box8141_9_gram27_right_eq : splitChild? row8141Orientation.signs box8141_9_gram27_run0 0 0 1 7 (36378047237004) true = box8141_9_gram27_right := by decide +kernel

private def box8141_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram27_left.bind (run row8141Orientation.signs 5 0x21303240a17343714071))).map Grid.toRows)
private def box8141_9_gram28_run0 : Option (Grid 12) := box8141_9_gram28_run0Rows.map Grid.ofRows
private theorem box8141_9_gram28_run0_eq : (box8141_9_gram27_left.bind (run row8141Orientation.signs 5 0x21303240a17343714071)) = box8141_9_gram28_run0 := by decide +kernel

private theorem box8141_9_gram28_run : box8141_9_gram27_left.bind (run row8141Orientation.signs 5 0x21303240a17343714071) = box8141_9_gram28_run0 :=
  box8141_9_gram28_run0_eq

private def box8141_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram28_run0 0 0 1 9 (152868126795579) false).map Grid.toRows)
private def box8141_9_gram28_left : Option (Grid 12) := box8141_9_gram28_leftRows.map Grid.ofRows
private theorem box8141_9_gram28_left_eq : splitChild? row8141Orientation.signs box8141_9_gram28_run0 0 0 1 9 (152868126795579) false = box8141_9_gram28_left := by decide +kernel

private def box8141_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram28_run0 0 0 1 9 (152868126795579) true).map Grid.toRows)
private def box8141_9_gram28_right : Option (Grid 12) := box8141_9_gram28_rightRows.map Grid.ofRows
private theorem box8141_9_gram28_right_eq : splitChild? row8141Orientation.signs box8141_9_gram28_run0 0 0 1 9 (152868126795579) true = box8141_9_gram28_right := by decide +kernel

private def box8141_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram28_left.bind (run row8141Orientation.signs 23 0x64a8a67176b9a1b896b7a195a184967176b9519896b7819661949864816476b1967196b7617476b151b9b197b194))).map Grid.toRows)
private def box8141_9_gram29_run0 : Option (Grid 12) := box8141_9_gram29_run0Rows.map Grid.ofRows
private theorem box8141_9_gram29_run0_eq : (box8141_9_gram28_left.bind (run row8141Orientation.signs 23 0x64a8a67176b9a1b896b7a195a184967176b9519896b7819661949864816476b1967196b7617476b151b9b197b194)) = box8141_9_gram29_run0 := by decide +kernel

private theorem box8141_9_gram29_run : box8141_9_gram28_left.bind (run row8141Orientation.signs 23 0x64a8a67176b9a1b896b7a195a184967176b9519896b7819661949864816476b1967196b7617476b151b9b197b194) = box8141_9_gram29_run0 :=
  box8141_9_gram29_run0_eq

def box8141_9_gram29 : Tree 12 := .close 23 0x64a8a67176b9a1b896b7a195a184967176b9519896b7819661949864816476b1967196b7617476b151b9b197b194
private theorem box8141_9_gram29_checked : box8141_9_gram29.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram28_left = true :=
  Tree.checkToFrom_close_eq box8141_9_gram29_run (by decide +kernel)

private def box8141_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram28_right.bind (run row8141Orientation.signs 32 0x72b621b6a486b2a5a684a671a2717261a1b8a486a684a17461742174816476b1a67172b6a486b2a5a285b194a684a1746174a486a684a67182b6b496a486b276a1b5a68476b1a6717261519896b78196a48661749864816476b1a67151b896b7b1946174816476b1b471a1b5b194617476b1b471b1946174b49676b196b7617476b151b8b197))).map Grid.toRows)
private def box8141_9_gram30_run0 : Option (Grid 12) := box8141_9_gram30_run0Rows.map Grid.ofRows
private theorem box8141_9_gram30_run0_eq : (box8141_9_gram28_right.bind (run row8141Orientation.signs 32 0x72b621b6a486b2a5a684a671a2717261a1b8a486a684a17461742174816476b1a67172b6a486b2a5a285b194a684a1746174a486a684a67182b6b496a486b276a1b5a68476b1a6717261519896b78196a48661749864816476b1a67151b896b7b1946174816476b1b471a1b5b194617476b1b471b1946174b49676b196b7617476b151b8b197)) = box8141_9_gram30_run0 := by decide +kernel

private def box8141_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram30_run0.bind (run row8141Orientation.signs 32 0x72b621b6a486b2a5a684a671a2717261a1b8a486a684a17461742174816476b1a67172b6a486b2a5a285b194a684a1746174a486a684a67182b6b496a486b276a1b5a68476b1))).map Grid.toRows)
private def box8141_9_gram30_run32 : Option (Grid 12) := box8141_9_gram30_run32Rows.map Grid.ofRows
private theorem box8141_9_gram30_run32_eq : (box8141_9_gram30_run0.bind (run row8141Orientation.signs 32 0x72b621b6a486b2a5a684a671a2717261a1b8a486a684a17461742174816476b1a67172b6a486b2a5a285b194a684a1746174a486a684a67182b6b496a486b276a1b5a68476b1)) = box8141_9_gram30_run32 := by decide +kernel

private def box8141_9_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram30_run32.bind (run row8141Orientation.signs 3 0x72b621b6a486))).map Grid.toRows)
private def box8141_9_gram30_run64 : Option (Grid 12) := box8141_9_gram30_run64Rows.map Grid.ofRows
private theorem box8141_9_gram30_run64_eq : (box8141_9_gram30_run32.bind (run row8141Orientation.signs 3 0x72b621b6a486)) = box8141_9_gram30_run64 := by decide +kernel

private theorem box8141_9_gram30_run : box8141_9_gram28_right.bind (run row8141Orientation.signs 67 0x72b621b6a486b2a5a684a671a2717261a1b8a486a684a17461742174816476b1a67172b6a486b2a5a285b194a684a1746174a486a684a67182b6b496a486b276a1b5a68476b1a6717261519896b78196a48661749864816476b1a67151b896b7b1946174816476b1b471a1b5b194617476b1b471b1946174b49676b196b7617476b151b8b197) = box8141_9_gram30_run64 :=
  run_from_eq row8141Orientation.signs 32 35 0x72b621b6a486b2a5a684a671a2717261a1b8a486a684a17461742174816476b1a67172b6a486b2a5a285b194a684a1746174a486a684a67182b6b496a486b276a1b5a68476b1a6717261519896b78196a48661749864816476b1a67151b896b7b1946174816476b1b471a1b5b194617476b1b471b1946174b49676b196b7617476b151b8b197 box8141_9_gram30_run0_eq (run_from_eq row8141Orientation.signs 32 3 0x72b621b6a486b2a5a684a671a2717261a1b8a486a684a17461742174816476b1a67172b6a486b2a5a285b194a684a1746174a486a684a67182b6b496a486b276a1b5a68476b1 box8141_9_gram30_run32_eq (box8141_9_gram30_run64_eq))

private def box8141_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram30_run64 0 0 1 7 (29847727049459) false).map Grid.toRows)
private def box8141_9_gram30_left : Option (Grid 12) := box8141_9_gram30_leftRows.map Grid.ofRows
private theorem box8141_9_gram30_left_eq : splitChild? row8141Orientation.signs box8141_9_gram30_run64 0 0 1 7 (29847727049459) false = box8141_9_gram30_left := by decide +kernel

private def box8141_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram30_run64 0 0 1 7 (29847727049459) true).map Grid.toRows)
private def box8141_9_gram30_right : Option (Grid 12) := box8141_9_gram30_rightRows.map Grid.ofRows
private theorem box8141_9_gram30_right_eq : splitChild? row8141Orientation.signs box8141_9_gram30_run64 0 0 1 7 (29847727049459) true = box8141_9_gram30_right := by decide +kernel

private def box8141_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram30_left.bind (run row8141Orientation.signs 2 0x64a8a671))).map Grid.toRows)
private def box8141_9_gram31_run0 : Option (Grid 12) := box8141_9_gram31_run0Rows.map Grid.ofRows
private theorem box8141_9_gram31_run0_eq : (box8141_9_gram30_left.bind (run row8141Orientation.signs 2 0x64a8a671)) = box8141_9_gram31_run0 := by decide +kernel

private theorem box8141_9_gram31_run : box8141_9_gram30_left.bind (run row8141Orientation.signs 2 0x64a8a671) = box8141_9_gram31_run0 :=
  box8141_9_gram31_run0_eq

def box8141_9_gram31 : Tree 12 := .close 2 0x64a8a671
private theorem box8141_9_gram31_checked : box8141_9_gram31.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box8141_9_gram31_run (by decide +kernel)

private def box8141_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram30_right.bind (run row8141Orientation.signs 18 0x10a7a17670a4a684a174a074a173a062a34276b14371a271607140717261703121303210))).map Grid.toRows)
private def box8141_9_gram32_run0 : Option (Grid 12) := box8141_9_gram32_run0Rows.map Grid.ofRows
private theorem box8141_9_gram32_run0_eq : (box8141_9_gram30_right.bind (run row8141Orientation.signs 18 0x10a7a17670a4a684a174a074a173a062a34276b14371a271607140717261703121303210)) = box8141_9_gram32_run0 := by decide +kernel

private theorem box8141_9_gram32_run : box8141_9_gram30_right.bind (run row8141Orientation.signs 18 0x10a7a17670a4a684a174a074a173a062a34276b14371a271607140717261703121303210) = box8141_9_gram32_run0 :=
  box8141_9_gram32_run0_eq

def box8141_9_gram32 : Tree 12 := .close 18 0x10a7a17670a4a684a174a074a173a062a34276b14371a271607140717261703121303210
private theorem box8141_9_gram32_checked : box8141_9_gram32.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box8141_9_gram32_run (by decide +kernel)

def box8141_9_gram30 : Tree 12 := .split 67 0x72b621b6a486b2a5a684a671a2717261a1b8a486a684a17461742174816476b1a67172b6a486b2a5a285b194a684a1746174a486a684a67182b6b496a486b276a1b5a68476b1a6717261519896b78196a48661749864816476b1a67151b896b7b1946174816476b1b471a1b5b194617476b1b471b1946174b49676b196b7617476b151b8b197 1 7 (29847727049459) box8141_9_gram31 box8141_9_gram32
private theorem box8141_9_gram30_checked : box8141_9_gram30.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram28_right = true :=
  Tree.checkToFrom_split_eq box8141_9_gram30_run box8141_9_gram30_left_eq box8141_9_gram30_right_eq box8141_9_gram31_checked box8141_9_gram32_checked

def box8141_9_gram28 : Tree 12 := .split 5 0x21303240a17343714071 1 9 (152868126795579) box8141_9_gram29 box8141_9_gram30
private theorem box8141_9_gram28_checked : box8141_9_gram28.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram27_left = true :=
  Tree.checkToFrom_split_eq box8141_9_gram28_run box8141_9_gram28_left_eq box8141_9_gram28_right_eq box8141_9_gram29_checked box8141_9_gram30_checked

private def box8141_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram27_right.bind (run row8141Orientation.signs 32 0x764276b142717421217072b6b2a5a295b16292412170a29772b6b2a592a52174a29772b6b2a592a5a29772b6b2a592a5a28582b5b2a5a28582b6b27676b17240b19740717031))).map Grid.toRows)
private def box8141_9_gram33_run0 : Option (Grid 12) := box8141_9_gram33_run0Rows.map Grid.ofRows
private theorem box8141_9_gram33_run0_eq : (box8141_9_gram27_right.bind (run row8141Orientation.signs 32 0x764276b142717421217072b6b2a5a295b16292412170a29772b6b2a592a52174a29772b6b2a592a5a29772b6b2a592a5a28582b5b2a5a28582b6b27676b17240b19740717031)) = box8141_9_gram33_run0 := by decide +kernel

private def box8141_9_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram33_run0.bind (run row8141Orientation.signs 3 0x764276b14271))).map Grid.toRows)
private def box8141_9_gram33_run32 : Option (Grid 12) := box8141_9_gram33_run32Rows.map Grid.ofRows
private theorem box8141_9_gram33_run32_eq : (box8141_9_gram33_run0.bind (run row8141Orientation.signs 3 0x764276b14271)) = box8141_9_gram33_run32 := by decide +kernel

private theorem box8141_9_gram33_run : box8141_9_gram27_right.bind (run row8141Orientation.signs 35 0x764276b142717421217072b6b2a5a295b16292412170a29772b6b2a592a52174a29772b6b2a592a5a29772b6b2a592a5a28582b5b2a5a28582b6b27676b17240b19740717031) = box8141_9_gram33_run32 :=
  run_from_eq row8141Orientation.signs 32 3 0x764276b142717421217072b6b2a5a295b16292412170a29772b6b2a592a52174a29772b6b2a592a5a29772b6b2a592a5a28582b5b2a5a28582b6b27676b17240b19740717031 box8141_9_gram33_run0_eq (box8141_9_gram33_run32_eq)

def box8141_9_gram33 : Tree 12 := .close 35 0x764276b142717421217072b6b2a5a295b16292412170a29772b6b2a592a52174a29772b6b2a592a5a29772b6b2a592a5a28582b5b2a5a28582b6b27676b17240b19740717031
private theorem box8141_9_gram33_checked : box8141_9_gram33.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box8141_9_gram33_run (by decide +kernel)

def box8141_9_gram27 : Tree 12 := .split 1 0xb194 1 7 (36378047237004) box8141_9_gram28 box8141_9_gram33
private theorem box8141_9_gram27_checked : box8141_9_gram27.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram23_right = true :=
  Tree.checkToFrom_split_eq box8141_9_gram27_run box8141_9_gram27_left_eq box8141_9_gram27_right_eq box8141_9_gram28_checked box8141_9_gram33_checked

def box8141_9_gram23 : Tree 12 := .split 8 0xb2a5a28582b6b2767240214040717031 1 9 (142156290578297) box8141_9_gram24 box8141_9_gram27
private theorem box8141_9_gram23_checked : box8141_9_gram23.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box8141_9_gram23_run box8141_9_gram23_left_eq box8141_9_gram23_right_eq box8141_9_gram24_checked box8141_9_gram27_checked

private def box8141_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram22_right.bind (run row8141Orientation.signs 10 0x72b6b2a5a285213082b6b2767240817440717031))).map Grid.toRows)
private def box8141_9_gram34_run0 : Option (Grid 12) := box8141_9_gram34_run0Rows.map Grid.ofRows
private theorem box8141_9_gram34_run0_eq : (box8141_9_gram22_right.bind (run row8141Orientation.signs 10 0x72b6b2a5a285213082b6b2767240817440717031)) = box8141_9_gram34_run0 := by decide +kernel

private theorem box8141_9_gram34_run : box8141_9_gram22_right.bind (run row8141Orientation.signs 10 0x72b6b2a5a285213082b6b2767240817440717031) = box8141_9_gram34_run0 :=
  box8141_9_gram34_run0_eq

private def box8141_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram34_run0 0 0 1 9 (142156290578297) false).map Grid.toRows)
private def box8141_9_gram34_left : Option (Grid 12) := box8141_9_gram34_leftRows.map Grid.ofRows
private theorem box8141_9_gram34_left_eq : splitChild? row8141Orientation.signs box8141_9_gram34_run0 0 0 1 9 (142156290578297) false = box8141_9_gram34_left := by decide +kernel

private def box8141_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram34_run0 0 0 1 9 (142156290578297) true).map Grid.toRows)
private def box8141_9_gram34_right : Option (Grid 12) := box8141_9_gram34_rightRows.map Grid.ofRows
private theorem box8141_9_gram34_right_eq : splitChild? row8141Orientation.signs box8141_9_gram34_run0 0 0 1 9 (142156290578297) true = box8141_9_gram34_right := by decide +kernel

private def box8141_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram34_left.bind (run row8141Orientation.signs 4 0x76b1b173b198b194))).map Grid.toRows)
private def box8141_9_gram35_run0 : Option (Grid 12) := box8141_9_gram35_run0Rows.map Grid.ofRows
private theorem box8141_9_gram35_run0_eq : (box8141_9_gram34_left.bind (run row8141Orientation.signs 4 0x76b1b173b198b194)) = box8141_9_gram35_run0 := by decide +kernel

private theorem box8141_9_gram35_run : box8141_9_gram34_left.bind (run row8141Orientation.signs 4 0x76b1b173b198b194) = box8141_9_gram35_run0 :=
  box8141_9_gram35_run0_eq

private def box8141_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram35_run0 0 0 1 7 (62499327987185) false).map Grid.toRows)
private def box8141_9_gram35_left : Option (Grid 12) := box8141_9_gram35_leftRows.map Grid.ofRows
private theorem box8141_9_gram35_left_eq : splitChild? row8141Orientation.signs box8141_9_gram35_run0 0 0 1 7 (62499327987185) false = box8141_9_gram35_left := by decide +kernel

private def box8141_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram35_run0 0 0 1 7 (62499327987185) true).map Grid.toRows)
private def box8141_9_gram35_right : Option (Grid 12) := box8141_9_gram35_rightRows.map Grid.ofRows
private theorem box8141_9_gram35_right_eq : splitChild? row8141Orientation.signs box8141_9_gram35_run0 0 0 1 7 (62499327987185) true = box8141_9_gram35_right := by decide +kernel

private def box8141_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram35_left.bind (run row8141Orientation.signs 32 0xb974b472b4624271b2617421217072b621b6b2a5a295b1739241b3212170a29772b6b2a592a5b1622170a2b8a29772b6b27682b5b2a592a5a28576b182b6b276b194b473b173b37276b172403240b173b372437140717031))).map Grid.toRows)
private def box8141_9_gram36_run0 : Option (Grid 12) := box8141_9_gram36_run0Rows.map Grid.ofRows
private theorem box8141_9_gram36_run0_eq : (box8141_9_gram35_left.bind (run row8141Orientation.signs 32 0xb974b472b4624271b2617421217072b621b6b2a5a295b1739241b3212170a29772b6b2a592a5b1622170a2b8a29772b6b27682b5b2a592a5a28576b182b6b276b194b473b173b37276b172403240b173b372437140717031)) = box8141_9_gram36_run0 := by decide +kernel

private def box8141_9_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram36_run0.bind (run row8141Orientation.signs 12 0xb974b472b4624271b2617421217072b621b6b2a5a295b173))).map Grid.toRows)
private def box8141_9_gram36_run32 : Option (Grid 12) := box8141_9_gram36_run32Rows.map Grid.ofRows
private theorem box8141_9_gram36_run32_eq : (box8141_9_gram36_run0.bind (run row8141Orientation.signs 12 0xb974b472b4624271b2617421217072b621b6b2a5a295b173)) = box8141_9_gram36_run32 := by decide +kernel

private theorem box8141_9_gram36_run : box8141_9_gram35_left.bind (run row8141Orientation.signs 44 0xb974b472b4624271b2617421217072b621b6b2a5a295b1739241b3212170a29772b6b2a592a5b1622170a2b8a29772b6b27682b5b2a592a5a28576b182b6b276b194b473b173b37276b172403240b173b372437140717031) = box8141_9_gram36_run32 :=
  run_from_eq row8141Orientation.signs 32 12 0xb974b472b4624271b2617421217072b621b6b2a5a295b1739241b3212170a29772b6b2a592a5b1622170a2b8a29772b6b27682b5b2a592a5a28576b182b6b276b194b473b173b37276b172403240b173b372437140717031 box8141_9_gram36_run0_eq (box8141_9_gram36_run32_eq)

def box8141_9_gram36 : Tree 12 := .close 44 0xb974b472b4624271b2617421217072b621b6b2a5a295b1739241b3212170a29772b6b2a592a5b1622170a2b8a29772b6b27682b5b2a592a5a28576b182b6b276b194b473b173b37276b172403240b173b372437140717031
private theorem box8141_9_gram36_checked : box8141_9_gram36.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box8141_9_gram36_run (by decide +kernel)

private def box8141_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram35_right.bind (run row8141Orientation.signs 32 0x219551b2b2619241217072b6b2a5b173a271b321217072b6a1b5b2a5a285b194b173b471b321217051b882b6b276b194b473b17376b1b37072403240b197b0624371b071607140717031))).map Grid.toRows)
private def box8141_9_gram37_run0 : Option (Grid 12) := box8141_9_gram37_run0Rows.map Grid.ofRows
private theorem box8141_9_gram37_run0_eq : (box8141_9_gram35_right.bind (run row8141Orientation.signs 32 0x219551b2b2619241217072b6b2a5b173a271b321217072b6a1b5b2a5a285b194b173b471b321217051b882b6b276b194b473b17376b1b37072403240b197b0624371b071607140717031)) = box8141_9_gram37_run0 := by decide +kernel

private def box8141_9_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram37_run0.bind (run row8141Orientation.signs 5 0x219551b2b26192412170))).map Grid.toRows)
private def box8141_9_gram37_run32 : Option (Grid 12) := box8141_9_gram37_run32Rows.map Grid.ofRows
private theorem box8141_9_gram37_run32_eq : (box8141_9_gram37_run0.bind (run row8141Orientation.signs 5 0x219551b2b26192412170)) = box8141_9_gram37_run32 := by decide +kernel

private theorem box8141_9_gram37_run : box8141_9_gram35_right.bind (run row8141Orientation.signs 37 0x219551b2b2619241217072b6b2a5b173a271b321217072b6a1b5b2a5a285b194b173b471b321217051b882b6b276b194b473b17376b1b37072403240b197b0624371b071607140717031) = box8141_9_gram37_run32 :=
  run_from_eq row8141Orientation.signs 32 5 0x219551b2b2619241217072b6b2a5b173a271b321217072b6a1b5b2a5a285b194b173b471b321217051b882b6b276b194b473b17376b1b37072403240b197b0624371b071607140717031 box8141_9_gram37_run0_eq (box8141_9_gram37_run32_eq)

def box8141_9_gram37 : Tree 12 := .close 37 0x219551b2b2619241217072b6b2a5b173a271b321217072b6a1b5b2a5a285b194b173b471b321217051b882b6b276b194b473b17376b1b37072403240b197b0624371b071607140717031
private theorem box8141_9_gram37_checked : box8141_9_gram37.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box8141_9_gram37_run (by decide +kernel)

def box8141_9_gram35 : Tree 12 := .split 4 0x76b1b173b198b194 1 7 (62499327987185) box8141_9_gram36 box8141_9_gram37
private theorem box8141_9_gram35_checked : box8141_9_gram35.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram34_left = true :=
  Tree.checkToFrom_split_eq box8141_9_gram35_run box8141_9_gram35_left_eq box8141_9_gram35_right_eq box8141_9_gram36_checked box8141_9_gram37_checked

private def box8141_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram34_right.bind (run row8141Orientation.signs 4 0xa1b551b8b197b194))).map Grid.toRows)
private def box8141_9_gram38_run0 : Option (Grid 12) := box8141_9_gram38_run0Rows.map Grid.ofRows
private theorem box8141_9_gram38_run0_eq : (box8141_9_gram34_right.bind (run row8141Orientation.signs 4 0xa1b551b8b197b194)) = box8141_9_gram38_run0 := by decide +kernel

private theorem box8141_9_gram38_run : box8141_9_gram34_right.bind (run row8141Orientation.signs 4 0xa1b551b8b197b194) = box8141_9_gram38_run0 :=
  box8141_9_gram38_run0_eq

private def box8141_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram38_run0 0 0 1 7 (62499327987185) false).map Grid.toRows)
private def box8141_9_gram38_left : Option (Grid 12) := box8141_9_gram38_leftRows.map Grid.ofRows
private theorem box8141_9_gram38_left_eq : splitChild? row8141Orientation.signs box8141_9_gram38_run0 0 0 1 7 (62499327987185) false = box8141_9_gram38_left := by decide +kernel

private def box8141_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram38_run0 0 0 1 7 (62499327987185) true).map Grid.toRows)
private def box8141_9_gram38_right : Option (Grid 12) := box8141_9_gram38_rightRows.map Grid.ofRows
private theorem box8141_9_gram38_right_eq : splitChild? row8141Orientation.signs box8141_9_gram38_run0 0 0 1 7 (62499327987185) true = box8141_9_gram38_right := by decide +kernel

private def box8141_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram38_left.bind (run row8141Orientation.signs 15 0x219551b2b162b2619241217072b621b6b2a5a27121707240b19740717031))).map Grid.toRows)
private def box8141_9_gram39_run0 : Option (Grid 12) := box8141_9_gram39_run0Rows.map Grid.ofRows
private theorem box8141_9_gram39_run0_eq : (box8141_9_gram38_left.bind (run row8141Orientation.signs 15 0x219551b2b162b2619241217072b621b6b2a5a27121707240b19740717031)) = box8141_9_gram39_run0 := by decide +kernel

private theorem box8141_9_gram39_run : box8141_9_gram38_left.bind (run row8141Orientation.signs 15 0x219551b2b162b2619241217072b621b6b2a5a27121707240b19740717031) = box8141_9_gram39_run0 :=
  box8141_9_gram39_run0_eq

def box8141_9_gram39 : Tree 12 := .close 15 0x219551b2b162b2619241217072b621b6b2a5a27121707240b19740717031
private theorem box8141_9_gram39_checked : box8141_9_gram39.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram38_left = true :=
  Tree.checkToFrom_close_eq box8141_9_gram39_run (by decide +kernel)

private def box8141_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram38_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_9_gram40_run0 : Option (Grid 12) := box8141_9_gram40_run0Rows.map Grid.ofRows
private theorem box8141_9_gram40_run0_eq : (box8141_9_gram38_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_9_gram40_run0 := by decide +kernel

private theorem box8141_9_gram40_run : box8141_9_gram38_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_9_gram40_run0 :=
  box8141_9_gram40_run0_eq

def box8141_9_gram40 : Tree 12 := .close 1 0x9071
private theorem box8141_9_gram40_checked : box8141_9_gram40.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram38_right = true :=
  Tree.checkToFrom_close_eq box8141_9_gram40_run (by decide +kernel)

def box8141_9_gram38 : Tree 12 := .split 4 0xa1b551b8b197b194 1 7 (62499327987185) box8141_9_gram39 box8141_9_gram40
private theorem box8141_9_gram38_checked : box8141_9_gram38.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram34_right = true :=
  Tree.checkToFrom_split_eq box8141_9_gram38_run box8141_9_gram38_left_eq box8141_9_gram38_right_eq box8141_9_gram39_checked box8141_9_gram40_checked

def box8141_9_gram34 : Tree 12 := .split 10 0x72b6b2a5a285213082b6b2767240817440717031 1 9 (142156290578297) box8141_9_gram35 box8141_9_gram38
private theorem box8141_9_gram34_checked : box8141_9_gram34.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box8141_9_gram34_run box8141_9_gram34_left_eq box8141_9_gram34_right_eq box8141_9_gram35_checked box8141_9_gram38_checked

def box8141_9_gram22 : Tree 12 := .split 0 0x0 1 7 (49438687612095) box8141_9_gram23 box8141_9_gram34
private theorem box8141_9_gram22_checked : box8141_9_gram22.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram21_left = true :=
  Tree.checkToFrom_split_eq box8141_9_gram22_run box8141_9_gram22_left_eq box8141_9_gram22_right_eq box8141_9_gram23_checked box8141_9_gram34_checked

private def box8141_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram21_right.bind (run row8141Orientation.signs 1 0x9041))).map Grid.toRows)
private def box8141_9_gram41_run0 : Option (Grid 12) := box8141_9_gram41_run0Rows.map Grid.ofRows
private theorem box8141_9_gram41_run0_eq : (box8141_9_gram21_right.bind (run row8141Orientation.signs 1 0x9041)) = box8141_9_gram41_run0 := by decide +kernel

private theorem box8141_9_gram41_run : box8141_9_gram21_right.bind (run row8141Orientation.signs 1 0x9041) = box8141_9_gram41_run0 :=
  box8141_9_gram41_run0_eq

private def box8141_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram41_run0 0 0 1 7 (46670766193303) false).map Grid.toRows)
private def box8141_9_gram41_left : Option (Grid 12) := box8141_9_gram41_leftRows.map Grid.ofRows
private theorem box8141_9_gram41_left_eq : splitChild? row8141Orientation.signs box8141_9_gram41_run0 0 0 1 7 (46670766193303) false = box8141_9_gram41_left := by decide +kernel

private def box8141_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram41_run0 0 0 1 7 (46670766193303) true).map Grid.toRows)
private def box8141_9_gram41_right : Option (Grid 12) := box8141_9_gram41_rightRows.map Grid.ofRows
private theorem box8141_9_gram41_right_eq : splitChild? row8141Orientation.signs box8141_9_gram41_run0 0 0 1 7 (46670766193303) true = box8141_9_gram41_right := by decide +kernel

private theorem box8141_9_gram42_run : box8141_9_gram41_left.bind (run row8141Orientation.signs 0 0x0) = box8141_9_gram41_left :=
  run_from_zero row8141Orientation.signs 0 box8141_9_gram41_left

private def box8141_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram41_left 0 0 1 9 (185003635447427) false).map Grid.toRows)
private def box8141_9_gram42_left : Option (Grid 12) := box8141_9_gram42_leftRows.map Grid.ofRows
private theorem box8141_9_gram42_left_eq : splitChild? row8141Orientation.signs box8141_9_gram41_left 0 0 1 9 (185003635447427) false = box8141_9_gram42_left := by decide +kernel

private def box8141_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram41_left 0 0 1 9 (185003635447427) true).map Grid.toRows)
private def box8141_9_gram42_right : Option (Grid 12) := box8141_9_gram42_rightRows.map Grid.ofRows
private theorem box8141_9_gram42_right_eq : splitChild? row8141Orientation.signs box8141_9_gram41_left 0 0 1 9 (185003635447427) true = box8141_9_gram42_right := by decide +kernel

private theorem box8141_9_gram43_run : box8141_9_gram42_left.bind (run row8141Orientation.signs 0 0x0) = box8141_9_gram42_left :=
  run_from_zero row8141Orientation.signs 0 box8141_9_gram42_left

private def box8141_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram42_left 0 0 1 7 (34994086527608) false).map Grid.toRows)
private def box8141_9_gram43_left : Option (Grid 12) := box8141_9_gram43_leftRows.map Grid.ofRows
private theorem box8141_9_gram43_left_eq : splitChild? row8141Orientation.signs box8141_9_gram42_left 0 0 1 7 (34994086527608) false = box8141_9_gram43_left := by decide +kernel

private def box8141_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram42_left 0 0 1 7 (34994086527608) true).map Grid.toRows)
private def box8141_9_gram43_right : Option (Grid 12) := box8141_9_gram43_rightRows.map Grid.ofRows
private theorem box8141_9_gram43_right_eq : splitChild? row8141Orientation.signs box8141_9_gram42_left 0 0 1 7 (34994086527608) true = box8141_9_gram43_right := by decide +kernel

private def box8141_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram43_left.bind (run row8141Orientation.signs 9 0xb2a5a28582b6b27676b17240b19740717031))).map Grid.toRows)
private def box8141_9_gram44_run0 : Option (Grid 12) := box8141_9_gram44_run0Rows.map Grid.ofRows
private theorem box8141_9_gram44_run0_eq : (box8141_9_gram43_left.bind (run row8141Orientation.signs 9 0xb2a5a28582b6b27676b17240b19740717031)) = box8141_9_gram44_run0 := by decide +kernel

private theorem box8141_9_gram44_run : box8141_9_gram43_left.bind (run row8141Orientation.signs 9 0xb2a5a28582b6b27676b17240b19740717031) = box8141_9_gram44_run0 :=
  box8141_9_gram44_run0_eq

private def box8141_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram44_run0 0 0 1 9 (174291799230144) false).map Grid.toRows)
private def box8141_9_gram44_left : Option (Grid 12) := box8141_9_gram44_leftRows.map Grid.ofRows
private theorem box8141_9_gram44_left_eq : splitChild? row8141Orientation.signs box8141_9_gram44_run0 0 0 1 9 (174291799230144) false = box8141_9_gram44_left := by decide +kernel

private def box8141_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram44_run0 0 0 1 9 (174291799230144) true).map Grid.toRows)
private def box8141_9_gram44_right : Option (Grid 12) := box8141_9_gram44_rightRows.map Grid.ofRows
private theorem box8141_9_gram44_right_eq : splitChild? row8141Orientation.signs box8141_9_gram44_run0 0 0 1 9 (174291799230144) true = box8141_9_gram44_right := by decide +kernel

private def box8141_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram44_left.bind (run row8141Orientation.signs 32 0xb2a5a2959263ba52a9716371a271b2616321213063203210a1b896b721b6a1b5b2a56174816451b276b1a2716071b26172612130321074a872b621b6a1b5b2a5a285b1946174876476b1b47151b882b681b5b1948164b471b261b496617476b151b896b7b194617476b1b496b194213096b7b49676b13240431096b7b1946174b49276b143719240b194749193719031))).map Grid.toRows)
private def box8141_9_gram45_run0 : Option (Grid 12) := box8141_9_gram45_run0Rows.map Grid.ofRows
private theorem box8141_9_gram45_run0_eq : (box8141_9_gram44_left.bind (run row8141Orientation.signs 32 0xb2a5a2959263ba52a9716371a271b2616321213063203210a1b896b721b6a1b5b2a56174816451b276b1a2716071b26172612130321074a872b621b6a1b5b2a5a285b1946174876476b1b47151b882b681b5b1948164b471b261b496617476b151b896b7b194617476b1b496b194213096b7b49676b13240431096b7b1946174b49276b143719240b194749193719031)) = box8141_9_gram45_run0 := by decide +kernel

private def box8141_9_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram45_run0.bind (run row8141Orientation.signs 32 0xb2a5a2959263ba52a9716371a271b2616321213063203210a1b896b721b6a1b5b2a56174816451b276b1a2716071b26172612130321074a872b621b6a1b5b2a5a285b1946174876476b1b47151b882b6))).map Grid.toRows)
private def box8141_9_gram45_run32 : Option (Grid 12) := box8141_9_gram45_run32Rows.map Grid.ofRows
private theorem box8141_9_gram45_run32_eq : (box8141_9_gram45_run0.bind (run row8141Orientation.signs 32 0xb2a5a2959263ba52a9716371a271b2616321213063203210a1b896b721b6a1b5b2a56174816451b276b1a2716071b26172612130321074a872b621b6a1b5b2a5a285b1946174876476b1b47151b882b6)) = box8141_9_gram45_run32 := by decide +kernel

private def box8141_9_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram45_run32.bind (run row8141Orientation.signs 8 0xb2a5a2959263ba52a9716371a271b261))).map Grid.toRows)
private def box8141_9_gram45_run64 : Option (Grid 12) := box8141_9_gram45_run64Rows.map Grid.ofRows
private theorem box8141_9_gram45_run64_eq : (box8141_9_gram45_run32.bind (run row8141Orientation.signs 8 0xb2a5a2959263ba52a9716371a271b261)) = box8141_9_gram45_run64 := by decide +kernel

private theorem box8141_9_gram45_run : box8141_9_gram44_left.bind (run row8141Orientation.signs 72 0xb2a5a2959263ba52a9716371a271b2616321213063203210a1b896b721b6a1b5b2a56174816451b276b1a2716071b26172612130321074a872b621b6a1b5b2a5a285b1946174876476b1b47151b882b681b5b1948164b471b261b496617476b151b896b7b194617476b1b496b194213096b7b49676b13240431096b7b1946174b49276b143719240b194749193719031) = box8141_9_gram45_run64 :=
  run_from_eq row8141Orientation.signs 32 40 0xb2a5a2959263ba52a9716371a271b2616321213063203210a1b896b721b6a1b5b2a56174816451b276b1a2716071b26172612130321074a872b621b6a1b5b2a5a285b1946174876476b1b47151b882b681b5b1948164b471b261b496617476b151b896b7b194617476b1b496b194213096b7b49676b13240431096b7b1946174b49276b143719240b194749193719031 box8141_9_gram45_run0_eq (run_from_eq row8141Orientation.signs 32 8 0xb2a5a2959263ba52a9716371a271b2616321213063203210a1b896b721b6a1b5b2a56174816451b276b1a2716071b26172612130321074a872b621b6a1b5b2a5a285b1946174876476b1b47151b882b6 box8141_9_gram45_run32_eq (box8141_9_gram45_run64_eq))

def box8141_9_gram45 : Tree 12 := .close 72 0xb2a5a2959263ba52a9716371a271b2616321213063203210a1b896b721b6a1b5b2a56174816451b276b1a2716071b26172612130321074a872b621b6a1b5b2a5a285b1946174876476b1b47151b882b681b5b1948164b471b261b496617476b151b896b7b194617476b1b496b194213096b7b49676b13240431096b7b1946174b49276b143719240b194749193719031
private theorem box8141_9_gram45_checked : box8141_9_gram45.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram44_left = true :=
  Tree.checkToFrom_close_eq box8141_9_gram45_run (by decide +kernel)

private def box8141_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram44_right.bind (run row8141Orientation.signs 1 0x9031))).map Grid.toRows)
private def box8141_9_gram46_run0 : Option (Grid 12) := box8141_9_gram46_run0Rows.map Grid.ofRows
private theorem box8141_9_gram46_run0_eq : (box8141_9_gram44_right.bind (run row8141Orientation.signs 1 0x9031)) = box8141_9_gram46_run0 := by decide +kernel

private theorem box8141_9_gram46_run : box8141_9_gram44_right.bind (run row8141Orientation.signs 1 0x9031) = box8141_9_gram46_run0 :=
  box8141_9_gram46_run0_eq

def box8141_9_gram46 : Tree 12 := .close 1 0x9031
private theorem box8141_9_gram46_checked : box8141_9_gram46.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram44_right = true :=
  Tree.checkToFrom_close_eq box8141_9_gram46_run (by decide +kernel)

def box8141_9_gram44 : Tree 12 := .split 9 0xb2a5a28582b6b27676b17240b19740717031 1 9 (174291799230144) box8141_9_gram45 box8141_9_gram46
private theorem box8141_9_gram44_checked : box8141_9_gram44.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram43_left = true :=
  Tree.checkToFrom_split_eq box8141_9_gram44_run box8141_9_gram44_left_eq box8141_9_gram44_right_eq box8141_9_gram45_checked box8141_9_gram46_checked

private def box8141_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram43_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_9_gram47_run0 : Option (Grid 12) := box8141_9_gram47_run0Rows.map Grid.ofRows
private theorem box8141_9_gram47_run0_eq : (box8141_9_gram43_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_9_gram47_run0 := by decide +kernel

private theorem box8141_9_gram47_run : box8141_9_gram43_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_9_gram47_run0 :=
  box8141_9_gram47_run0_eq

def box8141_9_gram47 : Tree 12 := .close 1 0x9071
private theorem box8141_9_gram47_checked : box8141_9_gram47.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram43_right = true :=
  Tree.checkToFrom_close_eq box8141_9_gram47_run (by decide +kernel)

def box8141_9_gram43 : Tree 12 := .split 0 0x0 1 7 (34994086527608) box8141_9_gram44 box8141_9_gram47
private theorem box8141_9_gram43_checked : box8141_9_gram43.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram42_left = true :=
  Tree.checkToFrom_split_eq box8141_9_gram43_run box8141_9_gram43_left_eq box8141_9_gram43_right_eq box8141_9_gram44_checked box8141_9_gram47_checked

private def box8141_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram42_right.bind (run row8141Orientation.signs 1 0x9031))).map Grid.toRows)
private def box8141_9_gram48_run0 : Option (Grid 12) := box8141_9_gram48_run0Rows.map Grid.ofRows
private theorem box8141_9_gram48_run0_eq : (box8141_9_gram42_right.bind (run row8141Orientation.signs 1 0x9031)) = box8141_9_gram48_run0 := by decide +kernel

private theorem box8141_9_gram48_run : box8141_9_gram42_right.bind (run row8141Orientation.signs 1 0x9031) = box8141_9_gram48_run0 :=
  box8141_9_gram48_run0_eq

def box8141_9_gram48 : Tree 12 := .close 1 0x9031
private theorem box8141_9_gram48_checked : box8141_9_gram48.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram42_right = true :=
  Tree.checkToFrom_close_eq box8141_9_gram48_run (by decide +kernel)

def box8141_9_gram42 : Tree 12 := .split 0 0x0 1 9 (185003635447427) box8141_9_gram43 box8141_9_gram48
private theorem box8141_9_gram42_checked : box8141_9_gram42.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram41_left = true :=
  Tree.checkToFrom_split_eq box8141_9_gram42_run box8141_9_gram42_left_eq box8141_9_gram42_right_eq box8141_9_gram43_checked box8141_9_gram48_checked

private def box8141_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram41_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_9_gram49_run0 : Option (Grid 12) := box8141_9_gram49_run0Rows.map Grid.ofRows
private theorem box8141_9_gram49_run0_eq : (box8141_9_gram41_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_9_gram49_run0 := by decide +kernel

private theorem box8141_9_gram49_run : box8141_9_gram41_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_9_gram49_run0 :=
  box8141_9_gram49_run0_eq

def box8141_9_gram49 : Tree 12 := .close 1 0x9071
private theorem box8141_9_gram49_checked : box8141_9_gram49.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram41_right = true :=
  Tree.checkToFrom_close_eq box8141_9_gram49_run (by decide +kernel)

def box8141_9_gram41 : Tree 12 := .split 1 0x9041 1 7 (46670766193303) box8141_9_gram42 box8141_9_gram49
private theorem box8141_9_gram41_checked : box8141_9_gram41.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram21_right = true :=
  Tree.checkToFrom_split_eq box8141_9_gram41_run box8141_9_gram41_left_eq box8141_9_gram41_right_eq box8141_9_gram42_checked box8141_9_gram49_checked

def box8141_9_gram21 : Tree 12 := .split 2 0x321076b9 1 9 (163579963012862) box8141_9_gram22 box8141_9_gram41
private theorem box8141_9_gram21_checked : box8141_9_gram21.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box8141_9_gram21_run box8141_9_gram21_left_eq box8141_9_gram21_right_eq box8141_9_gram22_checked box8141_9_gram41_checked

private def box8141_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram20_right.bind (run row8141Orientation.signs 3 0x321076b92140))).map Grid.toRows)
private def box8141_9_gram50_run0 : Option (Grid 12) := box8141_9_gram50_run0Rows.map Grid.ofRows
private theorem box8141_9_gram50_run0_eq : (box8141_9_gram20_right.bind (run row8141Orientation.signs 3 0x321076b92140)) = box8141_9_gram50_run0 := by decide +kernel

private theorem box8141_9_gram50_run : box8141_9_gram20_right.bind (run row8141Orientation.signs 3 0x321076b92140) = box8141_9_gram50_run0 :=
  box8141_9_gram50_run0_eq

private def box8141_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram50_run0 0 0 1 7 (101681249112457) false).map Grid.toRows)
private def box8141_9_gram50_left : Option (Grid 12) := box8141_9_gram50_leftRows.map Grid.ofRows
private theorem box8141_9_gram50_left_eq : splitChild? row8141Orientation.signs box8141_9_gram50_run0 0 0 1 7 (101681249112457) false = box8141_9_gram50_left := by decide +kernel

private def box8141_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram50_run0 0 0 1 7 (101681249112457) true).map Grid.toRows)
private def box8141_9_gram50_right : Option (Grid 12) := box8141_9_gram50_rightRows.map Grid.ofRows
private theorem box8141_9_gram50_right_eq : splitChild? row8141Orientation.signs box8141_9_gram50_run0 0 0 1 7 (101681249112457) true = box8141_9_gram50_right := by decide +kernel

private def box8141_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram50_left.bind (run row8141Orientation.signs 9 0xb2a5a28582b6b27672407243437140717031))).map Grid.toRows)
private def box8141_9_gram51_run0 : Option (Grid 12) := box8141_9_gram51_run0Rows.map Grid.ofRows
private theorem box8141_9_gram51_run0_eq : (box8141_9_gram50_left.bind (run row8141Orientation.signs 9 0xb2a5a28582b6b27672407243437140717031)) = box8141_9_gram51_run0 := by decide +kernel

private theorem box8141_9_gram51_run : box8141_9_gram50_left.bind (run row8141Orientation.signs 9 0xb2a5a28582b6b27672407243437140717031) = box8141_9_gram51_run0 :=
  box8141_9_gram51_run0_eq

private def box8141_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram51_run0 0 0 1 9 (144104447582484) false).map Grid.toRows)
private def box8141_9_gram51_left : Option (Grid 12) := box8141_9_gram51_leftRows.map Grid.ofRows
private theorem box8141_9_gram51_left_eq : splitChild? row8141Orientation.signs box8141_9_gram51_run0 0 0 1 9 (144104447582484) false = box8141_9_gram51_left := by decide +kernel

private def box8141_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram51_run0 0 0 1 9 (144104447582484) true).map Grid.toRows)
private def box8141_9_gram51_right : Option (Grid 12) := box8141_9_gram51_rightRows.map Grid.ofRows
private theorem box8141_9_gram51_right_eq : splitChild? row8141Orientation.signs box8141_9_gram51_run0 0 0 1 9 (144104447582484) true = box8141_9_gram51_right := by decide +kernel

private theorem box8141_9_gram52_run : box8141_9_gram51_left.bind (run row8141Orientation.signs 0 0x0) = box8141_9_gram51_left :=
  run_from_zero row8141Orientation.signs 0 box8141_9_gram51_left

private def box8141_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram51_left 0 0 1 7 (88620608737366) false).map Grid.toRows)
private def box8141_9_gram52_left : Option (Grid 12) := box8141_9_gram52_leftRows.map Grid.ofRows
private theorem box8141_9_gram52_left_eq : splitChild? row8141Orientation.signs box8141_9_gram51_left 0 0 1 7 (88620608737366) false = box8141_9_gram52_left := by decide +kernel

private def box8141_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_9_gram51_left 0 0 1 7 (88620608737366) true).map Grid.toRows)
private def box8141_9_gram52_right : Option (Grid 12) := box8141_9_gram52_rightRows.map Grid.ofRows
private theorem box8141_9_gram52_right_eq : splitChild? row8141Orientation.signs box8141_9_gram51_left 0 0 1 7 (88620608737366) true = box8141_9_gram52_right := by decide +kernel

private def box8141_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram52_left.bind (run row8141Orientation.signs 32 0x219551b2b162b2619241217072b6b2a5b173a271b370217072b6a1b5b2a5a285b173b07182b6b276b394b19476b1b470724051b8b197b097b06243719071607140717031))).map Grid.toRows)
private def box8141_9_gram53_run0 : Option (Grid 12) := box8141_9_gram53_run0Rows.map Grid.ofRows
private theorem box8141_9_gram53_run0_eq : (box8141_9_gram52_left.bind (run row8141Orientation.signs 32 0x219551b2b162b2619241217072b6b2a5b173a271b370217072b6a1b5b2a5a285b173b07182b6b276b394b19476b1b470724051b8b197b097b06243719071607140717031)) = box8141_9_gram53_run0 := by decide +kernel

private def box8141_9_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram53_run0.bind (run row8141Orientation.signs 2 0x219551b2))).map Grid.toRows)
private def box8141_9_gram53_run32 : Option (Grid 12) := box8141_9_gram53_run32Rows.map Grid.ofRows
private theorem box8141_9_gram53_run32_eq : (box8141_9_gram53_run0.bind (run row8141Orientation.signs 2 0x219551b2)) = box8141_9_gram53_run32 := by decide +kernel

private theorem box8141_9_gram53_run : box8141_9_gram52_left.bind (run row8141Orientation.signs 34 0x219551b2b162b2619241217072b6b2a5b173a271b370217072b6a1b5b2a5a285b173b07182b6b276b394b19476b1b470724051b8b197b097b06243719071607140717031) = box8141_9_gram53_run32 :=
  run_from_eq row8141Orientation.signs 32 2 0x219551b2b162b2619241217072b6b2a5b173a271b370217072b6a1b5b2a5a285b173b07182b6b276b394b19476b1b470724051b8b197b097b06243719071607140717031 box8141_9_gram53_run0_eq (box8141_9_gram53_run32_eq)

def box8141_9_gram53 : Tree 12 := .close 34 0x219551b2b162b2619241217072b6b2a5b173a271b370217072b6a1b5b2a5a285b173b07182b6b276b394b19476b1b470724051b8b197b097b06243719071607140717031
private theorem box8141_9_gram53_checked : box8141_9_gram53.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram52_left = true :=
  Tree.checkToFrom_close_eq box8141_9_gram53_run (by decide +kernel)

private def box8141_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram52_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_9_gram54_run0 : Option (Grid 12) := box8141_9_gram54_run0Rows.map Grid.ofRows
private theorem box8141_9_gram54_run0_eq : (box8141_9_gram52_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_9_gram54_run0 := by decide +kernel

private theorem box8141_9_gram54_run : box8141_9_gram52_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_9_gram54_run0 :=
  box8141_9_gram54_run0_eq

def box8141_9_gram54 : Tree 12 := .close 1 0x9071
private theorem box8141_9_gram54_checked : box8141_9_gram54.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram52_right = true :=
  Tree.checkToFrom_close_eq box8141_9_gram54_run (by decide +kernel)

def box8141_9_gram52 : Tree 12 := .split 0 0x0 1 7 (88620608737366) box8141_9_gram53 box8141_9_gram54
private theorem box8141_9_gram52_checked : box8141_9_gram52.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram51_left = true :=
  Tree.checkToFrom_split_eq box8141_9_gram52_run box8141_9_gram52_left_eq box8141_9_gram52_right_eq box8141_9_gram53_checked box8141_9_gram54_checked

private def box8141_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram51_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_9_gram55_run0 : Option (Grid 12) := box8141_9_gram55_run0Rows.map Grid.ofRows
private theorem box8141_9_gram55_run0_eq : (box8141_9_gram51_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_9_gram55_run0 := by decide +kernel

private theorem box8141_9_gram55_run : box8141_9_gram51_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_9_gram55_run0 :=
  box8141_9_gram55_run0_eq

def box8141_9_gram55 : Tree 12 := .close 1 0x9071
private theorem box8141_9_gram55_checked : box8141_9_gram55.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram51_right = true :=
  Tree.checkToFrom_close_eq box8141_9_gram55_run (by decide +kernel)

def box8141_9_gram51 : Tree 12 := .split 9 0xb2a5a28582b6b27672407243437140717031 1 9 (144104447582484) box8141_9_gram52 box8141_9_gram55
private theorem box8141_9_gram51_checked : box8141_9_gram51.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram50_left = true :=
  Tree.checkToFrom_split_eq box8141_9_gram51_run box8141_9_gram51_left_eq box8141_9_gram51_right_eq box8141_9_gram52_checked box8141_9_gram55_checked

private def box8141_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_9_gram50_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_9_gram56_run0 : Option (Grid 12) := box8141_9_gram56_run0Rows.map Grid.ofRows
private theorem box8141_9_gram56_run0_eq : (box8141_9_gram50_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_9_gram56_run0 := by decide +kernel

private theorem box8141_9_gram56_run : box8141_9_gram50_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_9_gram56_run0 :=
  box8141_9_gram56_run0_eq

def box8141_9_gram56 : Tree 12 := .close 1 0x9071
private theorem box8141_9_gram56_checked : box8141_9_gram56.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram50_right = true :=
  Tree.checkToFrom_close_eq box8141_9_gram56_run (by decide +kernel)

def box8141_9_gram50 : Tree 12 := .split 3 0x321076b92140 1 7 (101681249112457) box8141_9_gram51 box8141_9_gram56
private theorem box8141_9_gram50_checked : box8141_9_gram50.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box8141_9_gram50_run box8141_9_gram50_left_eq box8141_9_gram50_right_eq box8141_9_gram51_checked box8141_9_gram56_checked

def box8141_9_gram20 : Tree 12 := .split 0 0x0 1 7 (75559968362276) box8141_9_gram21 box8141_9_gram50
theorem box8141_9_gram20_checked : box8141_9_gram20.checkToFrom row8141Orientation.signs (fun _ => false) box8141_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box8141_9_gram20_run box8141_9_gram20_left_eq box8141_9_gram20_right_eq box8141_9_gram21_checked box8141_9_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

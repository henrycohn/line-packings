module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box13.Bounds

/-! # Gram checks for row 23830 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23830_13_gram58_run : box23830_13_gram57_left.bind (run row23830Orientation.signs 0 0x0) = box23830_13_gram57_left :=
  run_from_zero row23830Orientation.signs 0 box23830_13_gram57_left

private def box23830_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram57_left 0 0 1 11 (103042240583208) false).map Grid.toRows)
private def box23830_13_gram58_left : Option (Grid 12) := box23830_13_gram58_leftRows.map Grid.ofRows
private theorem box23830_13_gram58_left_eq : splitChild? row23830Orientation.signs box23830_13_gram57_left 0 0 1 11 (103042240583208) false = box23830_13_gram58_left := by decide +kernel

private def box23830_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram57_left 0 0 1 11 (103042240583208) true).map Grid.toRows)
private def box23830_13_gram58_right : Option (Grid 12) := box23830_13_gram58_rightRows.map Grid.ofRows
private theorem box23830_13_gram58_right_eq : splitChild? row23830Orientation.signs box23830_13_gram57_left 0 0 1 11 (103042240583208) true = box23830_13_gram58_right := by decide +kernel

private def box23830_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram58_left.bind (run row23830Orientation.signs 4 0x86b9b69054b1b051))).map Grid.toRows)
private def box23830_13_gram59_run0 : Option (Grid 12) := box23830_13_gram59_run0Rows.map Grid.ofRows
private theorem box23830_13_gram59_run0_eq : (box23830_13_gram58_left.bind (run row23830Orientation.signs 4 0x86b9b69054b1b051)) = box23830_13_gram59_run0 := by decide +kernel

private theorem box23830_13_gram59_run : box23830_13_gram58_left.bind (run row23830Orientation.signs 4 0x86b9b69054b1b051) = box23830_13_gram59_run0 :=
  box23830_13_gram59_run0_eq

private def box23830_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram59_run0 0 0 0 5 (176737634209115) false).map Grid.toRows)
private def box23830_13_gram59_left : Option (Grid 12) := box23830_13_gram59_leftRows.map Grid.ofRows
private theorem box23830_13_gram59_left_eq : splitChild? row23830Orientation.signs box23830_13_gram59_run0 0 0 0 5 (176737634209115) false = box23830_13_gram59_left := by decide +kernel

private def box23830_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram59_run0 0 0 0 5 (176737634209115) true).map Grid.toRows)
private def box23830_13_gram59_right : Option (Grid 12) := box23830_13_gram59_rightRows.map Grid.ofRows
private theorem box23830_13_gram59_right_eq : splitChild? row23830Orientation.signs box23830_13_gram59_run0 0 0 0 5 (176737634209115) true = box23830_13_gram59_right := by decide +kernel

private def box23830_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram59_left.bind (run row23830Orientation.signs 24 0x3210a37275327032432121303210a243a372425143212130321021303210a39421304310321073854251405121505310))).map Grid.toRows)
private def box23830_13_gram60_run0 : Option (Grid 12) := box23830_13_gram60_run0Rows.map Grid.ofRows
private theorem box23830_13_gram60_run0_eq : (box23830_13_gram59_left.bind (run row23830Orientation.signs 24 0x3210a37275327032432121303210a243a372425143212130321021303210a39421304310321073854251405121505310)) = box23830_13_gram60_run0 := by decide +kernel

private theorem box23830_13_gram60_run : box23830_13_gram59_left.bind (run row23830Orientation.signs 24 0x3210a37275327032432121303210a243a372425143212130321021303210a39421304310321073854251405121505310) = box23830_13_gram60_run0 :=
  box23830_13_gram60_run0_eq

private def box23830_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram60_run0 0 0 1 11 (97659387120288) false).map Grid.toRows)
private def box23830_13_gram60_left : Option (Grid 12) := box23830_13_gram60_leftRows.map Grid.ofRows
private theorem box23830_13_gram60_left_eq : splitChild? row23830Orientation.signs box23830_13_gram60_run0 0 0 1 11 (97659387120288) false = box23830_13_gram60_left := by decide +kernel

private def box23830_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram60_run0 0 0 1 11 (97659387120288) true).map Grid.toRows)
private def box23830_13_gram60_right : Option (Grid 12) := box23830_13_gram60_rightRows.map Grid.ofRows
private theorem box23830_13_gram60_right_eq : splitChild? row23830Orientation.signs box23830_13_gram60_run0 0 0 1 11 (97659387120288) true = box23830_13_gram60_right := by decide +kernel

private def box23830_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram60_left.bind (run row23830Orientation.signs 16 0x742073854253a2437532432194b064b0435142514051b690738585b154b1b051))).map Grid.toRows)
private def box23830_13_gram61_run0 : Option (Grid 12) := box23830_13_gram61_run0Rows.map Grid.ofRows
private theorem box23830_13_gram61_run0_eq : (box23830_13_gram60_left.bind (run row23830Orientation.signs 16 0x742073854253a2437532432194b064b0435142514051b690738585b154b1b051)) = box23830_13_gram61_run0 := by decide +kernel

private theorem box23830_13_gram61_run : box23830_13_gram60_left.bind (run row23830Orientation.signs 16 0x742073854253a2437532432194b064b0435142514051b690738585b154b1b051) = box23830_13_gram61_run0 :=
  box23830_13_gram61_run0_eq

private def box23830_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram61_run0 0 0 0 5 (171367242271372) false).map Grid.toRows)
private def box23830_13_gram61_left : Option (Grid 12) := box23830_13_gram61_leftRows.map Grid.ofRows
private theorem box23830_13_gram61_left_eq : splitChild? row23830Orientation.signs box23830_13_gram61_run0 0 0 0 5 (171367242271372) false = box23830_13_gram61_left := by decide +kernel

private def box23830_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram61_run0 0 0 0 5 (171367242271372) true).map Grid.toRows)
private def box23830_13_gram61_right : Option (Grid 12) := box23830_13_gram61_rightRows.map Grid.ofRows
private theorem box23830_13_gram61_right_eq : splitChild? row23830Orientation.signs box23830_13_gram61_run0 0 0 0 5 (171367242271372) true = box23830_13_gram61_right := by decide +kernel

private def box23830_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram61_left.bind (run row23830Orientation.signs 32 0x60a4a07264b0b690a296a2439243a0439043a372a072607276527052753243514251b05173214321502194b0213053207120321076a4a24365b24351b2514251b051405121505310))).map Grid.toRows)
private def box23830_13_gram62_run0 : Option (Grid 12) := box23830_13_gram62_run0Rows.map Grid.ofRows
private theorem box23830_13_gram62_run0_eq : (box23830_13_gram61_left.bind (run row23830Orientation.signs 32 0x60a4a07264b0b690a296a2439243a0439043a372a072607276527052753243514251b05173214321502194b0213053207120321076a4a24365b24351b2514251b051405121505310)) = box23830_13_gram62_run0 := by decide +kernel

private def box23830_13_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram62_run0.bind (run row23830Orientation.signs 4 0x60a4a07264b0b690))).map Grid.toRows)
private def box23830_13_gram62_run32 : Option (Grid 12) := box23830_13_gram62_run32Rows.map Grid.ofRows
private theorem box23830_13_gram62_run32_eq : (box23830_13_gram62_run0.bind (run row23830Orientation.signs 4 0x60a4a07264b0b690)) = box23830_13_gram62_run32 := by decide +kernel

private theorem box23830_13_gram62_run : box23830_13_gram61_left.bind (run row23830Orientation.signs 36 0x60a4a07264b0b690a296a2439243a0439043a372a072607276527052753243514251b05173214321502194b0213053207120321076a4a24365b24351b2514251b051405121505310) = box23830_13_gram62_run32 :=
  run_from_eq row23830Orientation.signs 32 4 0x60a4a07264b0b690a296a2439243a0439043a372a072607276527052753243514251b05173214321502194b0213053207120321076a4a24365b24351b2514251b051405121505310 box23830_13_gram62_run0_eq (box23830_13_gram62_run32_eq)

def box23830_13_gram62 : Tree 12 := .close 36 0x60a4a07264b0b690a296a2439243a0439043a372a072607276527052753243514251b05173214321502194b0213053207120321076a4a24365b24351b2514251b051405121505310
private theorem box23830_13_gram62_checked : box23830_13_gram62.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram61_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram62_run (by decide +kernel)

private def box23830_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram61_right.bind (run row23830Orientation.signs 32 0x946242519240213064a742a774a692a6a296a27676a490437652753294b064b0b690a94092407420321064a774a6738576a44253904365b2a0726072705276427532743285b1b251425194b064b0b690213074203210738576a442538153a2439043a3727532743243514251b051405121505310))).map Grid.toRows)
private def box23830_13_gram63_run0 : Option (Grid 12) := box23830_13_gram63_run0Rows.map Grid.ofRows
private theorem box23830_13_gram63_run0_eq : (box23830_13_gram61_right.bind (run row23830Orientation.signs 32 0x946242519240213064a742a774a692a6a296a27676a490437652753294b064b0b690a94092407420321064a774a6738576a44253904365b2a0726072705276427532743285b1b251425194b064b0b690213074203210738576a442538153a2439043a3727532743243514251b051405121505310)) = box23830_13_gram63_run0 := by decide +kernel

private def box23830_13_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram63_run0.bind (run row23830Orientation.signs 26 0x946242519240213064a742a774a692a6a296a27676a490437652753294b064b0b690a94092407420321064a774a6738576a44253))).map Grid.toRows)
private def box23830_13_gram63_run32 : Option (Grid 12) := box23830_13_gram63_run32Rows.map Grid.ofRows
private theorem box23830_13_gram63_run32_eq : (box23830_13_gram63_run0.bind (run row23830Orientation.signs 26 0x946242519240213064a742a774a692a6a296a27676a490437652753294b064b0b690a94092407420321064a774a6738576a44253)) = box23830_13_gram63_run32 := by decide +kernel

private theorem box23830_13_gram63_run : box23830_13_gram61_right.bind (run row23830Orientation.signs 58 0x946242519240213064a742a774a692a6a296a27676a490437652753294b064b0b690a94092407420321064a774a6738576a44253904365b2a0726072705276427532743285b1b251425194b064b0b690213074203210738576a442538153a2439043a3727532743243514251b051405121505310) = box23830_13_gram63_run32 :=
  run_from_eq row23830Orientation.signs 32 26 0x946242519240213064a742a774a692a6a296a27676a490437652753294b064b0b690a94092407420321064a774a6738576a44253904365b2a0726072705276427532743285b1b251425194b064b0b690213074203210738576a442538153a2439043a3727532743243514251b051405121505310 box23830_13_gram63_run0_eq (box23830_13_gram63_run32_eq)

def box23830_13_gram63 : Tree 12 := .close 58 0x946242519240213064a742a774a692a6a296a27676a490437652753294b064b0b690a94092407420321064a774a6738576a44253904365b2a0726072705276427532743285b1b251425194b064b0b690213074203210738576a442538153a2439043a3727532743243514251b051405121505310
private theorem box23830_13_gram63_checked : box23830_13_gram63.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram61_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram63_run (by decide +kernel)

def box23830_13_gram61 : Tree 12 := .split 16 0x742073854253a2437532432194b064b0435142514051b690738585b154b1b051 0 5 (171367242271372) box23830_13_gram62 box23830_13_gram63
private theorem box23830_13_gram61_checked : box23830_13_gram61.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram60_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram61_run box23830_13_gram61_left_eq box23830_13_gram61_right_eq box23830_13_gram62_checked box23830_13_gram63_checked

private def box23830_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram60_right.bind (run row23830Orientation.signs 32 0x94a6a943a372a342a3b0ba40a296a940a072a296a940a243a372a0729240a243a37294b064b0431073854253a243a3727532435142514051b690b3107385a24354b142b1b251b051))).map Grid.toRows)
private def box23830_13_gram64_run0 : Option (Grid 12) := box23830_13_gram64_run0Rows.map Grid.ofRows
private theorem box23830_13_gram64_run0_eq : (box23830_13_gram60_right.bind (run row23830Orientation.signs 32 0x94a6a943a372a342a3b0ba40a296a940a072a296a940a243a372a0729240a243a37294b064b0431073854253a243a3727532435142514051b690b3107385a24354b142b1b251b051)) = box23830_13_gram64_run0 := by decide +kernel

private def box23830_13_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram64_run0.bind (run row23830Orientation.signs 4 0x94a6a943a372a342))).map Grid.toRows)
private def box23830_13_gram64_run32 : Option (Grid 12) := box23830_13_gram64_run32Rows.map Grid.ofRows
private theorem box23830_13_gram64_run32_eq : (box23830_13_gram64_run0.bind (run row23830Orientation.signs 4 0x94a6a943a372a342)) = box23830_13_gram64_run32 := by decide +kernel

private theorem box23830_13_gram64_run : box23830_13_gram60_right.bind (run row23830Orientation.signs 36 0x94a6a943a372a342a3b0ba40a296a940a072a296a940a243a372a0729240a243a37294b064b0431073854253a243a3727532435142514051b690b3107385a24354b142b1b251b051) = box23830_13_gram64_run32 :=
  run_from_eq row23830Orientation.signs 32 4 0x94a6a943a372a342a3b0ba40a296a940a072a296a940a243a372a0729240a243a37294b064b0431073854253a243a3727532435142514051b690b3107385a24354b142b1b251b051 box23830_13_gram64_run0_eq (box23830_13_gram64_run32_eq)

def box23830_13_gram64 : Tree 12 := .close 36 0x94a6a943a372a342a3b0ba40a296a940a072a296a940a243a372a0729240a243a37294b064b0431073854253a243a3727532435142514051b690b3107385a24354b142b1b251b051
private theorem box23830_13_gram64_checked : box23830_13_gram64.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram60_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram64_run (by decide +kernel)

def box23830_13_gram60 : Tree 12 := .split 24 0x3210a37275327032432121303210a243a372425143212130321021303210a39421304310321073854251405121505310 1 11 (97659387120288) box23830_13_gram61 box23830_13_gram64
private theorem box23830_13_gram60_checked : box23830_13_gram60.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram59_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram60_run box23830_13_gram60_left_eq box23830_13_gram60_right_eq box23830_13_gram61_checked box23830_13_gram64_checked

private def box23830_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram59_right.bind (run row23830Orientation.signs 1 0x5310))).map Grid.toRows)
private def box23830_13_gram65_run0 : Option (Grid 12) := box23830_13_gram65_run0Rows.map Grid.ofRows
private theorem box23830_13_gram65_run0_eq : (box23830_13_gram59_right.bind (run row23830Orientation.signs 1 0x5310)) = box23830_13_gram65_run0 := by decide +kernel

private theorem box23830_13_gram65_run : box23830_13_gram59_right.bind (run row23830Orientation.signs 1 0x5310) = box23830_13_gram65_run0 :=
  box23830_13_gram65_run0_eq

private def box23830_13_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram65_run0 0 0 1 11 (97659387120288) false).map Grid.toRows)
private def box23830_13_gram65_left : Option (Grid 12) := box23830_13_gram65_leftRows.map Grid.ofRows
private theorem box23830_13_gram65_left_eq : splitChild? row23830Orientation.signs box23830_13_gram65_run0 0 0 1 11 (97659387120288) false = box23830_13_gram65_left := by decide +kernel

private def box23830_13_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram65_run0 0 0 1 11 (97659387120288) true).map Grid.toRows)
private def box23830_13_gram65_right : Option (Grid 12) := box23830_13_gram65_rightRows.map Grid.ofRows
private theorem box23830_13_gram65_right_eq : splitChild? row23830Orientation.signs box23830_13_gram65_run0 0 0 1 11 (97659387120288) true = box23830_13_gram65_right := by decide +kernel

private def box23830_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram65_left.bind (run row23830Orientation.signs 21 0x94b064b0b690649032407420738542539043703294b032404253904394b0324042534351405154b1b051))).map Grid.toRows)
private def box23830_13_gram66_run0 : Option (Grid 12) := box23830_13_gram66_run0Rows.map Grid.ofRows
private theorem box23830_13_gram66_run0_eq : (box23830_13_gram65_left.bind (run row23830Orientation.signs 21 0x94b064b0b690649032407420738542539043703294b032404253904394b0324042534351405154b1b051)) = box23830_13_gram66_run0 := by decide +kernel

private theorem box23830_13_gram66_run : box23830_13_gram65_left.bind (run row23830Orientation.signs 21 0x94b064b0b690649032407420738542539043703294b032404253904394b0324042534351405154b1b051) = box23830_13_gram66_run0 :=
  box23830_13_gram66_run0_eq

private def box23830_13_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram66_run0 0 0 0 5 (182108026146858) false).map Grid.toRows)
private def box23830_13_gram66_left : Option (Grid 12) := box23830_13_gram66_leftRows.map Grid.ofRows
private theorem box23830_13_gram66_left_eq : splitChild? row23830Orientation.signs box23830_13_gram66_run0 0 0 0 5 (182108026146858) false = box23830_13_gram66_left := by decide +kernel

private def box23830_13_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram66_run0 0 0 0 5 (182108026146858) true).map Grid.toRows)
private def box23830_13_gram66_right : Option (Grid 12) := box23830_13_gram66_rightRows.map Grid.ofRows
private theorem box23830_13_gram66_right_eq : splitChild? row23830Orientation.signs box23830_13_gram66_run0 0 0 0 5 (182108026146858) true = box23830_13_gram66_right := by decide +kernel

private def box23830_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram66_left.bind (run row23830Orientation.signs 32 0x71868176867576a465b261b2657261727642713286b164b061b0b690b640742064a774a6738576a442539043607270527642753274327032869194b064b091b061b0b690742071203210738576a498b342539043b3514351b251b0514051325021505310))).map Grid.toRows)
private def box23830_13_gram67_run0 : Option (Grid 12) := box23830_13_gram67_run0Rows.map Grid.ofRows
private theorem box23830_13_gram67_run0_eq : (box23830_13_gram66_left.bind (run row23830Orientation.signs 32 0x71868176867576a465b261b2657261727642713286b164b061b0b690b640742064a774a6738576a442539043607270527642753274327032869194b064b091b061b0b690742071203210738576a498b342539043b3514351b251b0514051325021505310)) = box23830_13_gram67_run0 := by decide +kernel

private def box23830_13_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram67_run0.bind (run row23830Orientation.signs 18 0x71868176867576a465b261b2657261727642713286b164b061b0b690b640742064a774a6))).map Grid.toRows)
private def box23830_13_gram67_run32 : Option (Grid 12) := box23830_13_gram67_run32Rows.map Grid.ofRows
private theorem box23830_13_gram67_run32_eq : (box23830_13_gram67_run0.bind (run row23830Orientation.signs 18 0x71868176867576a465b261b2657261727642713286b164b061b0b690b640742064a774a6)) = box23830_13_gram67_run32 := by decide +kernel

private theorem box23830_13_gram67_run : box23830_13_gram66_left.bind (run row23830Orientation.signs 50 0x71868176867576a465b261b2657261727642713286b164b061b0b690b640742064a774a6738576a442539043607270527642753274327032869194b064b091b061b0b690742071203210738576a498b342539043b3514351b251b0514051325021505310) = box23830_13_gram67_run32 :=
  run_from_eq row23830Orientation.signs 32 18 0x71868176867576a465b261b2657261727642713286b164b061b0b690b640742064a774a6738576a442539043607270527642753274327032869194b064b091b061b0b690742071203210738576a498b342539043b3514351b251b0514051325021505310 box23830_13_gram67_run0_eq (box23830_13_gram67_run32_eq)

def box23830_13_gram67 : Tree 12 := .close 50 0x71868176867576a465b261b2657261727642713286b164b061b0b690b640742064a774a6738576a442539043607270527642753274327032869194b064b091b061b0b690742071203210738576a498b342539043b3514351b251b0514051325021505310
private theorem box23830_13_gram67_checked : box23830_13_gram67.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram66_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram67_run (by decide +kernel)

private def box23830_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram66_right.bind (run row23830Orientation.signs 32 0x907697a476a46094a9647642972194b064b091b0b6909240742064a774a676a4425390436072705276427532743294b064b0b6906490742071203210738576a44253705390437532743243514251b051405121505310))).map Grid.toRows)
private def box23830_13_gram68_run0 : Option (Grid 12) := box23830_13_gram68_run0Rows.map Grid.ofRows
private theorem box23830_13_gram68_run0_eq : (box23830_13_gram66_right.bind (run row23830Orientation.signs 32 0x907697a476a46094a9647642972194b064b091b0b6909240742064a774a676a4425390436072705276427532743294b064b0b6906490742071203210738576a44253705390437532743243514251b051405121505310)) = box23830_13_gram68_run0 := by decide +kernel

private def box23830_13_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram68_run0.bind (run row23830Orientation.signs 11 0x907697a476a46094a9647642972194b064b091b0b690))).map Grid.toRows)
private def box23830_13_gram68_run32 : Option (Grid 12) := box23830_13_gram68_run32Rows.map Grid.ofRows
private theorem box23830_13_gram68_run32_eq : (box23830_13_gram68_run0.bind (run row23830Orientation.signs 11 0x907697a476a46094a9647642972194b064b091b0b690)) = box23830_13_gram68_run32 := by decide +kernel

private theorem box23830_13_gram68_run : box23830_13_gram66_right.bind (run row23830Orientation.signs 43 0x907697a476a46094a9647642972194b064b091b0b6909240742064a774a676a4425390436072705276427532743294b064b0b6906490742071203210738576a44253705390437532743243514251b051405121505310) = box23830_13_gram68_run32 :=
  run_from_eq row23830Orientation.signs 32 11 0x907697a476a46094a9647642972194b064b091b0b6909240742064a774a676a4425390436072705276427532743294b064b0b6906490742071203210738576a44253705390437532743243514251b051405121505310 box23830_13_gram68_run0_eq (box23830_13_gram68_run32_eq)

def box23830_13_gram68 : Tree 12 := .close 43 0x907697a476a46094a9647642972194b064b091b0b6909240742064a774a676a4425390436072705276427532743294b064b0b6906490742071203210738576a44253705390437532743243514251b051405121505310
private theorem box23830_13_gram68_checked : box23830_13_gram68.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram66_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram68_run (by decide +kernel)

def box23830_13_gram66 : Tree 12 := .split 21 0x94b064b0b690649032407420738542539043703294b032404253904394b0324042534351405154b1b051 0 5 (182108026146858) box23830_13_gram67 box23830_13_gram68
private theorem box23830_13_gram66_checked : box23830_13_gram66.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram65_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram66_run box23830_13_gram66_left_eq box23830_13_gram66_right_eq box23830_13_gram67_checked box23830_13_gram68_checked

private def box23830_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram65_right.bind (run row23830Orientation.signs 19 0xa243a37294b032404253a2439043a37294b03240a3944253904394b043514051738554b1b051))).map Grid.toRows)
private def box23830_13_gram69_run0 : Option (Grid 12) := box23830_13_gram69_run0Rows.map Grid.ofRows
private theorem box23830_13_gram69_run0_eq : (box23830_13_gram65_right.bind (run row23830Orientation.signs 19 0xa243a37294b032404253a2439043a37294b03240a3944253904394b043514051738554b1b051)) = box23830_13_gram69_run0 := by decide +kernel

private theorem box23830_13_gram69_run : box23830_13_gram65_right.bind (run row23830Orientation.signs 19 0xa243a37294b032404253a2439043a37294b03240a3944253904394b043514051738554b1b051) = box23830_13_gram69_run0 :=
  box23830_13_gram69_run0_eq

private def box23830_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram69_run0 0 0 0 5 (182108026146858) false).map Grid.toRows)
private def box23830_13_gram69_left : Option (Grid 12) := box23830_13_gram69_leftRows.map Grid.ofRows
private theorem box23830_13_gram69_left_eq : splitChild? row23830Orientation.signs box23830_13_gram69_run0 0 0 0 5 (182108026146858) false = box23830_13_gram69_left := by decide +kernel

private def box23830_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram69_run0 0 0 0 5 (182108026146858) true).map Grid.toRows)
private def box23830_13_gram69_right : Option (Grid 12) := box23830_13_gram69_rightRows.map Grid.ofRows
private theorem box23830_13_gram69_right_eq : splitChild? row23830Orientation.signs box23830_13_gram69_run0 0 0 0 5 (182108026146858) true = box23830_13_gram69_right := by decide +kernel

private def box23830_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram69_left.bind (run row23830Orientation.signs 32 0xa942a2b1a1b0ba60a960ba40924042a794a674a692a6a296a27676a460a4a094a964a164904361b26172a072764294b064b0b690a9409240742064a774a676a44253a2439043a372a0727642743294b064b0b69074207120321073854253a2439043a372713270324351b2514251b0514051325021505310))).map Grid.toRows)
private def box23830_13_gram70_run0 : Option (Grid 12) := box23830_13_gram70_run0Rows.map Grid.ofRows
private theorem box23830_13_gram70_run0_eq : (box23830_13_gram69_left.bind (run row23830Orientation.signs 32 0xa942a2b1a1b0ba60a960ba40924042a794a674a692a6a296a27676a460a4a094a964a164904361b26172a072764294b064b0b690a9409240742064a774a676a44253a2439043a372a0727642743294b064b0b69074207120321073854253a2439043a372713270324351b2514251b0514051325021505310)) = box23830_13_gram70_run0 := by decide +kernel

private def box23830_13_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram70_run0.bind (run row23830Orientation.signs 28 0xa942a2b1a1b0ba60a960ba40924042a794a674a692a6a296a27676a460a4a094a964a164904361b26172a072764294b064b0b690a9409240))).map Grid.toRows)
private def box23830_13_gram70_run32 : Option (Grid 12) := box23830_13_gram70_run32Rows.map Grid.ofRows
private theorem box23830_13_gram70_run32_eq : (box23830_13_gram70_run0.bind (run row23830Orientation.signs 28 0xa942a2b1a1b0ba60a960ba40924042a794a674a692a6a296a27676a460a4a094a964a164904361b26172a072764294b064b0b690a9409240)) = box23830_13_gram70_run32 := by decide +kernel

private theorem box23830_13_gram70_run : box23830_13_gram69_left.bind (run row23830Orientation.signs 60 0xa942a2b1a1b0ba60a960ba40924042a794a674a692a6a296a27676a460a4a094a964a164904361b26172a072764294b064b0b690a9409240742064a774a676a44253a2439043a372a0727642743294b064b0b69074207120321073854253a2439043a372713270324351b2514251b0514051325021505310) = box23830_13_gram70_run32 :=
  run_from_eq row23830Orientation.signs 32 28 0xa942a2b1a1b0ba60a960ba40924042a794a674a692a6a296a27676a460a4a094a964a164904361b26172a072764294b064b0b690a9409240742064a774a676a44253a2439043a372a0727642743294b064b0b69074207120321073854253a2439043a372713270324351b2514251b0514051325021505310 box23830_13_gram70_run0_eq (box23830_13_gram70_run32_eq)

def box23830_13_gram70 : Tree 12 := .close 60 0xa942a2b1a1b0ba60a960ba40924042a794a674a692a6a296a27676a460a4a094a964a164904361b26172a072764294b064b0b690a9409240742064a774a676a44253a2439043a372a0727642743294b064b0b69074207120321073854253a2439043a372713270324351b2514251b0514051325021505310
private theorem box23830_13_gram70_checked : box23830_13_gram70.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram69_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram70_run (by decide +kernel)

private def box23830_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram69_right.bind (run row23830Orientation.signs 32 0x964064a774a676a460a4a094a964a072764264b0b690742064a774a6a29676a44253a2439043a372764294b064b0b69092407420321073854253a243904370324351b0514051325021505310))).map Grid.toRows)
private def box23830_13_gram71_run0 : Option (Grid 12) := box23830_13_gram71_run0Rows.map Grid.ofRows
private theorem box23830_13_gram71_run0_eq : (box23830_13_gram69_right.bind (run row23830Orientation.signs 32 0x964064a774a676a460a4a094a964a072764264b0b690742064a774a6a29676a44253a2439043a372764294b064b0b69092407420321073854253a243904370324351b0514051325021505310)) = box23830_13_gram71_run0 := by decide +kernel

private def box23830_13_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram71_run0.bind (run row23830Orientation.signs 6 0x964064a774a676a460a4a094))).map Grid.toRows)
private def box23830_13_gram71_run32 : Option (Grid 12) := box23830_13_gram71_run32Rows.map Grid.ofRows
private theorem box23830_13_gram71_run32_eq : (box23830_13_gram71_run0.bind (run row23830Orientation.signs 6 0x964064a774a676a460a4a094)) = box23830_13_gram71_run32 := by decide +kernel

private theorem box23830_13_gram71_run : box23830_13_gram69_right.bind (run row23830Orientation.signs 38 0x964064a774a676a460a4a094a964a072764264b0b690742064a774a6a29676a44253a2439043a372764294b064b0b69092407420321073854253a243904370324351b0514051325021505310) = box23830_13_gram71_run32 :=
  run_from_eq row23830Orientation.signs 32 6 0x964064a774a676a460a4a094a964a072764264b0b690742064a774a6a29676a44253a2439043a372764294b064b0b69092407420321073854253a243904370324351b0514051325021505310 box23830_13_gram71_run0_eq (box23830_13_gram71_run32_eq)

def box23830_13_gram71 : Tree 12 := .close 38 0x964064a774a676a460a4a094a964a072764264b0b690742064a774a6a29676a44253a2439043a372764294b064b0b69092407420321073854253a243904370324351b0514051325021505310
private theorem box23830_13_gram71_checked : box23830_13_gram71.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram69_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram71_run (by decide +kernel)

def box23830_13_gram69 : Tree 12 := .split 19 0xa243a37294b032404253a2439043a37294b03240a3944253904394b043514051738554b1b051 0 5 (182108026146858) box23830_13_gram70 box23830_13_gram71
private theorem box23830_13_gram69_checked : box23830_13_gram69.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram65_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram69_run box23830_13_gram69_left_eq box23830_13_gram69_right_eq box23830_13_gram70_checked box23830_13_gram71_checked

def box23830_13_gram65 : Tree 12 := .split 1 0x5310 1 11 (97659387120288) box23830_13_gram66 box23830_13_gram69
private theorem box23830_13_gram65_checked : box23830_13_gram65.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram59_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram65_run box23830_13_gram65_left_eq box23830_13_gram65_right_eq box23830_13_gram66_checked box23830_13_gram69_checked

def box23830_13_gram59 : Tree 12 := .split 4 0x86b9b69054b1b051 0 5 (176737634209115) box23830_13_gram60 box23830_13_gram65
private theorem box23830_13_gram59_checked : box23830_13_gram59.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram58_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram59_run box23830_13_gram59_left_eq box23830_13_gram59_right_eq box23830_13_gram60_checked box23830_13_gram65_checked

private def box23830_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram58_right.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_13_gram72_run0 : Option (Grid 12) := box23830_13_gram72_run0Rows.map Grid.ofRows
private theorem box23830_13_gram72_run0_eq : (box23830_13_gram58_right.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_13_gram72_run0 := by decide +kernel

private theorem box23830_13_gram72_run : box23830_13_gram58_right.bind (run row23830Orientation.signs 1 0x54b1) = box23830_13_gram72_run0 :=
  box23830_13_gram72_run0_eq

private def box23830_13_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram72_run0 0 0 0 5 (176737634209115) false).map Grid.toRows)
private def box23830_13_gram72_left : Option (Grid 12) := box23830_13_gram72_leftRows.map Grid.ofRows
private theorem box23830_13_gram72_left_eq : splitChild? row23830Orientation.signs box23830_13_gram72_run0 0 0 0 5 (176737634209115) false = box23830_13_gram72_left := by decide +kernel

private def box23830_13_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram72_run0 0 0 0 5 (176737634209115) true).map Grid.toRows)
private def box23830_13_gram72_right : Option (Grid 12) := box23830_13_gram72_rightRows.map Grid.ofRows
private theorem box23830_13_gram72_right_eq : splitChild? row23830Orientation.signs box23830_13_gram72_run0 0 0 0 5 (176737634209115) true = box23830_13_gram72_right := by decide +kernel

private def box23830_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram72_left.bind (run row23830Orientation.signs 24 0x3210a3722130321073857053a243a3727532425121303210a243a372213032107385a394703243514251405121505310))).map Grid.toRows)
private def box23830_13_gram73_run0 : Option (Grid 12) := box23830_13_gram73_run0Rows.map Grid.ofRows
private theorem box23830_13_gram73_run0_eq : (box23830_13_gram72_left.bind (run row23830Orientation.signs 24 0x3210a3722130321073857053a243a3727532425121303210a243a372213032107385a394703243514251405121505310)) = box23830_13_gram73_run0 := by decide +kernel

private theorem box23830_13_gram73_run : box23830_13_gram72_left.bind (run row23830Orientation.signs 24 0x3210a3722130321073857053a243a3727532425121303210a243a372213032107385a394703243514251405121505310) = box23830_13_gram73_run0 :=
  box23830_13_gram73_run0_eq

private def box23830_13_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram73_run0 0 0 1 11 (108425094046128) false).map Grid.toRows)
private def box23830_13_gram73_left : Option (Grid 12) := box23830_13_gram73_leftRows.map Grid.ofRows
private theorem box23830_13_gram73_left_eq : splitChild? row23830Orientation.signs box23830_13_gram73_run0 0 0 1 11 (108425094046128) false = box23830_13_gram73_left := by decide +kernel

private def box23830_13_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram73_run0 0 0 1 11 (108425094046128) true).map Grid.toRows)
private def box23830_13_gram73_right : Option (Grid 12) := box23830_13_gram73_rightRows.map Grid.ofRows
private theorem box23830_13_gram73_right_eq : splitChild? row23830Orientation.signs box23830_13_gram73_run0 0 0 1 11 (108425094046128) true = box23830_13_gram73_right := by decide +kernel

private def box23830_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram73_left.bind (run row23830Orientation.signs 26 0x60a4a094a043a072a962a342a3b092a6a296ba40a9409240a07294b064b0a243a372435142514051b321b690a24354b1b251b051))).map Grid.toRows)
private def box23830_13_gram74_run0 : Option (Grid 12) := box23830_13_gram74_run0Rows.map Grid.ofRows
private theorem box23830_13_gram74_run0_eq : (box23830_13_gram73_left.bind (run row23830Orientation.signs 26 0x60a4a094a043a072a962a342a3b092a6a296ba40a9409240a07294b064b0a243a372435142514051b321b690a24354b1b251b051)) = box23830_13_gram74_run0 := by decide +kernel

private theorem box23830_13_gram74_run : box23830_13_gram73_left.bind (run row23830Orientation.signs 26 0x60a4a094a043a072a962a342a3b092a6a296ba40a9409240a07294b064b0a243a372435142514051b321b690a24354b1b251b051) = box23830_13_gram74_run0 :=
  box23830_13_gram74_run0_eq

def box23830_13_gram74 : Tree 12 := .close 26 0x60a4a094a043a072a962a342a3b092a6a296ba40a9409240a07294b064b0a243a372435142514051b321b690a24354b1b251b051
private theorem box23830_13_gram74_checked : box23830_13_gram74.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram73_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram74_run (by decide +kernel)

private def box23830_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram73_right.bind (run row23830Orientation.signs 30 0x60a4a043a372a072a342a3b064a0ba40a296a243a372a07264b0b690a9409240a2439043a372a07243514251405194b0b310a24354b142b1b251b051))).map Grid.toRows)
private def box23830_13_gram75_run0 : Option (Grid 12) := box23830_13_gram75_run0Rows.map Grid.ofRows
private theorem box23830_13_gram75_run0_eq : (box23830_13_gram73_right.bind (run row23830Orientation.signs 30 0x60a4a043a372a072a342a3b064a0ba40a296a243a372a07264b0b690a9409240a2439043a372a07243514251405194b0b310a24354b142b1b251b051)) = box23830_13_gram75_run0 := by decide +kernel

private theorem box23830_13_gram75_run : box23830_13_gram73_right.bind (run row23830Orientation.signs 30 0x60a4a043a372a072a342a3b064a0ba40a296a243a372a07264b0b690a9409240a2439043a372a07243514251405194b0b310a24354b142b1b251b051) = box23830_13_gram75_run0 :=
  box23830_13_gram75_run0_eq

def box23830_13_gram75 : Tree 12 := .close 30 0x60a4a043a372a072a342a3b064a0ba40a296a243a372a07264b0b690a9409240a2439043a372a07243514251405194b0b310a24354b142b1b251b051
private theorem box23830_13_gram75_checked : box23830_13_gram75.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram73_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram75_run (by decide +kernel)

def box23830_13_gram73 : Tree 12 := .split 24 0x3210a3722130321073857053a243a3727532425121303210a243a372213032107385a394703243514251405121505310 1 11 (108425094046128) box23830_13_gram74 box23830_13_gram75
private theorem box23830_13_gram73_checked : box23830_13_gram73.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram72_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram73_run box23830_13_gram73_left_eq box23830_13_gram73_right_eq box23830_13_gram74_checked box23830_13_gram75_checked

private def box23830_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram72_right.bind (run row23830Orientation.signs 20 0xa372a243a3723210a243a372213032104253a243a3727032213032107385a3944351425121505310))).map Grid.toRows)
private def box23830_13_gram76_run0 : Option (Grid 12) := box23830_13_gram76_run0Rows.map Grid.ofRows
private theorem box23830_13_gram76_run0_eq : (box23830_13_gram72_right.bind (run row23830Orientation.signs 20 0xa372a243a3723210a243a372213032104253a243a3727032213032107385a3944351425121505310)) = box23830_13_gram76_run0 := by decide +kernel

private theorem box23830_13_gram76_run : box23830_13_gram72_right.bind (run row23830Orientation.signs 20 0xa372a243a3723210a243a372213032104253a243a3727032213032107385a3944351425121505310) = box23830_13_gram76_run0 :=
  box23830_13_gram76_run0_eq

private def box23830_13_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram76_run0 0 0 1 11 (108425094046128) false).map Grid.toRows)
private def box23830_13_gram76_left : Option (Grid 12) := box23830_13_gram76_leftRows.map Grid.ofRows
private theorem box23830_13_gram76_left_eq : splitChild? row23830Orientation.signs box23830_13_gram76_run0 0 0 1 11 (108425094046128) false = box23830_13_gram76_left := by decide +kernel

private def box23830_13_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram76_run0 0 0 1 11 (108425094046128) true).map Grid.toRows)
private def box23830_13_gram76_right : Option (Grid 12) := box23830_13_gram76_rightRows.map Grid.ofRows
private theorem box23830_13_gram76_right_eq : splitChild? row23830Orientation.signs box23830_13_gram76_run0 0 0 1 11 (108425094046128) true = box23830_13_gram76_right := by decide +kernel

private def box23830_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram76_left.bind (run row23830Orientation.signs 11 0xa243a37294b04253a24343514051b690425354b1b051))).map Grid.toRows)
private def box23830_13_gram77_run0 : Option (Grid 12) := box23830_13_gram77_run0Rows.map Grid.ofRows
private theorem box23830_13_gram77_run0_eq : (box23830_13_gram76_left.bind (run row23830Orientation.signs 11 0xa243a37294b04253a24343514051b690425354b1b051)) = box23830_13_gram77_run0 := by decide +kernel

private theorem box23830_13_gram77_run : box23830_13_gram76_left.bind (run row23830Orientation.signs 11 0xa243a37294b04253a24343514051b690425354b1b051) = box23830_13_gram77_run0 :=
  box23830_13_gram77_run0_eq

private def box23830_13_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram77_run0 0 0 0 5 (182108026146858) false).map Grid.toRows)
private def box23830_13_gram77_left : Option (Grid 12) := box23830_13_gram77_leftRows.map Grid.ofRows
private theorem box23830_13_gram77_left_eq : splitChild? row23830Orientation.signs box23830_13_gram77_run0 0 0 0 5 (182108026146858) false = box23830_13_gram77_left := by decide +kernel

private def box23830_13_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram77_run0 0 0 0 5 (182108026146858) true).map Grid.toRows)
private def box23830_13_gram77_right : Option (Grid 12) := box23830_13_gram77_rightRows.map Grid.ofRows
private theorem box23830_13_gram77_right_eq : splitChild? row23830Orientation.signs box23830_13_gram77_run0 0 0 0 5 (182108026146858) true = box23830_13_gram77_right := by decide +kernel

private def box23830_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram77_left.bind (run row23830Orientation.signs 32 0x40a6a09660a4a094a9649043a07294b064b064a0a940a243904360b2a372a07270527532703294b064b0b69032107385a243904360b2a37275324351b2514251b0514051325021505310))).map Grid.toRows)
private def box23830_13_gram78_run0 : Option (Grid 12) := box23830_13_gram78_run0Rows.map Grid.ofRows
private theorem box23830_13_gram78_run0_eq : (box23830_13_gram77_left.bind (run row23830Orientation.signs 32 0x40a6a09660a4a094a9649043a07294b064b064a0a940a243904360b2a372a07270527532703294b064b0b69032107385a243904360b2a37275324351b2514251b0514051325021505310)) = box23830_13_gram78_run0 := by decide +kernel

private def box23830_13_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram78_run0.bind (run row23830Orientation.signs 5 0x40a6a09660a4a094a964))).map Grid.toRows)
private def box23830_13_gram78_run32 : Option (Grid 12) := box23830_13_gram78_run32Rows.map Grid.ofRows
private theorem box23830_13_gram78_run32_eq : (box23830_13_gram78_run0.bind (run row23830Orientation.signs 5 0x40a6a09660a4a094a964)) = box23830_13_gram78_run32 := by decide +kernel

private theorem box23830_13_gram78_run : box23830_13_gram77_left.bind (run row23830Orientation.signs 37 0x40a6a09660a4a094a9649043a07294b064b064a0a940a243904360b2a372a07270527532703294b064b0b69032107385a243904360b2a37275324351b2514251b0514051325021505310) = box23830_13_gram78_run32 :=
  run_from_eq row23830Orientation.signs 32 5 0x40a6a09660a4a094a9649043a07294b064b064a0a940a243904360b2a372a07270527532703294b064b0b69032107385a243904360b2a37275324351b2514251b0514051325021505310 box23830_13_gram78_run0_eq (box23830_13_gram78_run32_eq)

def box23830_13_gram78 : Tree 12 := .close 37 0x40a6a09660a4a094a9649043a07294b064b064a0a940a243904360b2a372a07270527532703294b064b0b69032107385a243904360b2a37275324351b2514251b0514051325021505310
private theorem box23830_13_gram78_checked : box23830_13_gram78.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram77_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram78_run (by decide +kernel)

private def box23830_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram77_right.bind (run row23830Orientation.signs 32 0x20a6a296a09660a4a964a06460b2a072a0b164b064a0b690ba60ba40a9409240a1b4a164a243904361b260b2a372a0727052753294b064b061b0b690ba4032107385a243904360b2a372a07270324351b2514251b0514051325021505310))).map Grid.toRows)
private def box23830_13_gram79_run0 : Option (Grid 12) := box23830_13_gram79_run0Rows.map Grid.ofRows
private theorem box23830_13_gram79_run0_eq : (box23830_13_gram77_right.bind (run row23830Orientation.signs 32 0x20a6a296a09660a4a964a06460b2a072a0b164b064a0b690ba60ba40a9409240a1b4a164a243904361b260b2a372a0727052753294b064b061b0b690ba4032107385a243904360b2a372a07270324351b2514251b0514051325021505310)) = box23830_13_gram79_run0 := by decide +kernel

private def box23830_13_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram79_run0.bind (run row23830Orientation.signs 15 0x20a6a296a09660a4a964a06460b2a072a0b164b064a0b690ba60ba40a940))).map Grid.toRows)
private def box23830_13_gram79_run32 : Option (Grid 12) := box23830_13_gram79_run32Rows.map Grid.ofRows
private theorem box23830_13_gram79_run32_eq : (box23830_13_gram79_run0.bind (run row23830Orientation.signs 15 0x20a6a296a09660a4a964a06460b2a072a0b164b064a0b690ba60ba40a940)) = box23830_13_gram79_run32 := by decide +kernel

private theorem box23830_13_gram79_run : box23830_13_gram77_right.bind (run row23830Orientation.signs 47 0x20a6a296a09660a4a964a06460b2a072a0b164b064a0b690ba60ba40a9409240a1b4a164a243904361b260b2a372a0727052753294b064b061b0b690ba4032107385a243904360b2a372a07270324351b2514251b0514051325021505310) = box23830_13_gram79_run32 :=
  run_from_eq row23830Orientation.signs 32 15 0x20a6a296a09660a4a964a06460b2a072a0b164b064a0b690ba60ba40a9409240a1b4a164a243904361b260b2a372a0727052753294b064b061b0b690ba4032107385a243904360b2a372a07270324351b2514251b0514051325021505310 box23830_13_gram79_run0_eq (box23830_13_gram79_run32_eq)

def box23830_13_gram79 : Tree 12 := .close 47 0x20a6a296a09660a4a964a06460b2a072a0b164b064a0b690ba60ba40a9409240a1b4a164a243904361b260b2a372a0727052753294b064b061b0b690ba4032107385a243904360b2a372a07270324351b2514251b0514051325021505310
private theorem box23830_13_gram79_checked : box23830_13_gram79.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram77_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram79_run (by decide +kernel)

def box23830_13_gram77 : Tree 12 := .split 11 0xa243a37294b04253a24343514051b690425354b1b051 0 5 (182108026146858) box23830_13_gram78 box23830_13_gram79
private theorem box23830_13_gram77_checked : box23830_13_gram77.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram76_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram77_run box23830_13_gram77_left_eq box23830_13_gram77_right_eq box23830_13_gram78_checked box23830_13_gram79_checked

private def box23830_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram76_right.bind (run row23830Orientation.signs 32 0x40a6a09660a4a094a964a07264a0a940a296a072a0b1ba40a940a296a1b4a243a372a072ba40a940a296a243a372a072a9409240a243a372a07294b064b04253a243904343514051b690425354b1b051))).map Grid.toRows)
private def box23830_13_gram80_run0 : Option (Grid 12) := box23830_13_gram80_run0Rows.map Grid.ofRows
private theorem box23830_13_gram80_run0_eq : (box23830_13_gram76_right.bind (run row23830Orientation.signs 32 0x40a6a09660a4a094a964a07264a0a940a296a072a0b1ba40a940a296a1b4a243a372a072ba40a940a296a243a372a072a9409240a243a372a07294b064b04253a243904343514051b690425354b1b051)) = box23830_13_gram80_run0 := by decide +kernel

private def box23830_13_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram80_run0.bind (run row23830Orientation.signs 8 0x40a6a09660a4a094a964a07264a0a940))).map Grid.toRows)
private def box23830_13_gram80_run32 : Option (Grid 12) := box23830_13_gram80_run32Rows.map Grid.ofRows
private theorem box23830_13_gram80_run32_eq : (box23830_13_gram80_run0.bind (run row23830Orientation.signs 8 0x40a6a09660a4a094a964a07264a0a940)) = box23830_13_gram80_run32 := by decide +kernel

private theorem box23830_13_gram80_run : box23830_13_gram76_right.bind (run row23830Orientation.signs 40 0x40a6a09660a4a094a964a07264a0a940a296a072a0b1ba40a940a296a1b4a243a372a072ba40a940a296a243a372a072a9409240a243a372a07294b064b04253a243904343514051b690425354b1b051) = box23830_13_gram80_run32 :=
  run_from_eq row23830Orientation.signs 32 8 0x40a6a09660a4a094a964a07264a0a940a296a072a0b1ba40a940a296a1b4a243a372a072ba40a940a296a243a372a072a9409240a243a372a07294b064b04253a243904343514051b690425354b1b051 box23830_13_gram80_run0_eq (box23830_13_gram80_run32_eq)

def box23830_13_gram80 : Tree 12 := .close 40 0x40a6a09660a4a094a964a07264a0a940a296a072a0b1ba40a940a296a1b4a243a372a072ba40a940a296a243a372a072a9409240a243a372a07294b064b04253a243904343514051b690425354b1b051
private theorem box23830_13_gram80_checked : box23830_13_gram80.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram76_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram80_run (by decide +kernel)

def box23830_13_gram76 : Tree 12 := .split 20 0xa372a243a3723210a243a372213032104253a243a3727032213032107385a3944351425121505310 1 11 (108425094046128) box23830_13_gram77 box23830_13_gram80
private theorem box23830_13_gram76_checked : box23830_13_gram76.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram72_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram76_run box23830_13_gram76_left_eq box23830_13_gram76_right_eq box23830_13_gram77_checked box23830_13_gram80_checked

def box23830_13_gram72 : Tree 12 := .split 1 0x54b1 0 5 (176737634209115) box23830_13_gram73 box23830_13_gram76
private theorem box23830_13_gram72_checked : box23830_13_gram72.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram58_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram72_run box23830_13_gram72_left_eq box23830_13_gram72_right_eq box23830_13_gram73_checked box23830_13_gram76_checked

def box23830_13_gram58 : Tree 12 := .split 0 0x0 1 11 (103042240583208) box23830_13_gram59 box23830_13_gram72
theorem box23830_13_gram58_checked : box23830_13_gram58.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram57_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram58_run box23830_13_gram58_left_eq box23830_13_gram58_right_eq box23830_13_gram59_checked box23830_13_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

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
private theorem box23830_13_gram81_run : box23830_13_gram57_right.bind (run row23830Orientation.signs 0 0x0) = box23830_13_gram57_right :=
  run_from_zero row23830Orientation.signs 0 box23830_13_gram57_right

private def box23830_13_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram57_right 0 0 1 11 (103042240583208) false).map Grid.toRows)
private def box23830_13_gram81_left : Option (Grid 12) := box23830_13_gram81_leftRows.map Grid.ofRows
private theorem box23830_13_gram81_left_eq : splitChild? row23830Orientation.signs box23830_13_gram57_right 0 0 1 11 (103042240583208) false = box23830_13_gram81_left := by decide +kernel

private def box23830_13_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram57_right 0 0 1 11 (103042240583208) true).map Grid.toRows)
private def box23830_13_gram81_right : Option (Grid 12) := box23830_13_gram81_rightRows.map Grid.ofRows
private theorem box23830_13_gram81_right_eq : splitChild? row23830Orientation.signs box23830_13_gram57_right 0 0 1 11 (103042240583208) true = box23830_13_gram81_right := by decide +kernel

private theorem box23830_13_gram82_run : box23830_13_gram81_left.bind (run row23830Orientation.signs 0 0x0) = box23830_13_gram81_left :=
  run_from_zero row23830Orientation.signs 0 box23830_13_gram81_left

private def box23830_13_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram81_left 0 0 0 5 (198219201960087) false).map Grid.toRows)
private def box23830_13_gram82_left : Option (Grid 12) := box23830_13_gram82_leftRows.map Grid.ofRows
private theorem box23830_13_gram82_left_eq : splitChild? row23830Orientation.signs box23830_13_gram81_left 0 0 0 5 (198219201960087) false = box23830_13_gram82_left := by decide +kernel

private def box23830_13_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram81_left 0 0 0 5 (198219201960087) true).map Grid.toRows)
private def box23830_13_gram82_right : Option (Grid 12) := box23830_13_gram82_rightRows.map Grid.ofRows
private theorem box23830_13_gram82_right_eq : splitChild? row23830Orientation.signs box23830_13_gram81_left 0 0 0 5 (198219201960087) true = box23830_13_gram82_right := by decide +kernel

private def box23830_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram82_left.bind (run row23830Orientation.signs 1 0x5310))).map Grid.toRows)
private def box23830_13_gram83_run0 : Option (Grid 12) := box23830_13_gram83_run0Rows.map Grid.ofRows
private theorem box23830_13_gram83_run0_eq : (box23830_13_gram82_left.bind (run row23830Orientation.signs 1 0x5310)) = box23830_13_gram83_run0 := by decide +kernel

private theorem box23830_13_gram83_run : box23830_13_gram82_left.bind (run row23830Orientation.signs 1 0x5310) = box23830_13_gram83_run0 :=
  box23830_13_gram83_run0_eq

private def box23830_13_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram83_run0 0 0 1 11 (97659387120288) false).map Grid.toRows)
private def box23830_13_gram83_left : Option (Grid 12) := box23830_13_gram83_leftRows.map Grid.ofRows
private theorem box23830_13_gram83_left_eq : splitChild? row23830Orientation.signs box23830_13_gram83_run0 0 0 1 11 (97659387120288) false = box23830_13_gram83_left := by decide +kernel

private def box23830_13_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram83_run0 0 0 1 11 (97659387120288) true).map Grid.toRows)
private def box23830_13_gram83_right : Option (Grid 12) := box23830_13_gram83_rightRows.map Grid.ofRows
private theorem box23830_13_gram83_right_eq : splitChild? row23830Orientation.signs box23830_13_gram83_run0 0 0 1 11 (97659387120288) true = box23830_13_gram83_right := by decide +kernel

private def box23830_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram83_left.bind (run row23830Orientation.signs 19 0x738576a494b064b0b6903240742042539043703294b03240425390434351405194b054b1b051))).map Grid.toRows)
private def box23830_13_gram84_run0 : Option (Grid 12) := box23830_13_gram84_run0Rows.map Grid.ofRows
private theorem box23830_13_gram84_run0_eq : (box23830_13_gram83_left.bind (run row23830Orientation.signs 19 0x738576a494b064b0b6903240742042539043703294b03240425390434351405194b054b1b051)) = box23830_13_gram84_run0 := by decide +kernel

private theorem box23830_13_gram84_run : box23830_13_gram83_left.bind (run row23830Orientation.signs 19 0x738576a494b064b0b6903240742042539043703294b03240425390434351405194b054b1b051) = box23830_13_gram84_run0 :=
  box23830_13_gram84_run0_eq

private def box23830_13_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram84_run0 0 0 0 5 (192848810022344) false).map Grid.toRows)
private def box23830_13_gram84_left : Option (Grid 12) := box23830_13_gram84_leftRows.map Grid.ofRows
private theorem box23830_13_gram84_left_eq : splitChild? row23830Orientation.signs box23830_13_gram84_run0 0 0 0 5 (192848810022344) false = box23830_13_gram84_left := by decide +kernel

private def box23830_13_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram84_run0 0 0 0 5 (192848810022344) true).map Grid.toRows)
private def box23830_13_gram84_right : Option (Grid 12) := box23830_13_gram84_rightRows.map Grid.ofRows
private theorem box23830_13_gram84_right_eq : splitChild? row23830Orientation.signs box23830_13_gram84_run0 0 0 0 5 (192848810022344) true = box23830_13_gram84_right := by decide +kernel

private def box23830_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram84_left.bind (run row23830Orientation.signs 32 0x8176867576a4716465b261b265726172764286b164b061b0b690b640742064a774a676a4425390436072705276427532743294b064b0b690649074207120321086b9738542537053904375324351b251b051405121505310))).map Grid.toRows)
private def box23830_13_gram85_run0 : Option (Grid 12) := box23830_13_gram85_run0Rows.map Grid.ofRows
private theorem box23830_13_gram85_run0_eq : (box23830_13_gram84_left.bind (run row23830Orientation.signs 32 0x8176867576a4716465b261b265726172764286b164b061b0b690b640742064a774a676a4425390436072705276427532743294b064b0b690649074207120321086b9738542537053904375324351b251b051405121505310)) = box23830_13_gram85_run0 := by decide +kernel

private def box23830_13_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram85_run0.bind (run row23830Orientation.signs 12 0x8176867576a4716465b261b265726172764286b164b061b0))).map Grid.toRows)
private def box23830_13_gram85_run32 : Option (Grid 12) := box23830_13_gram85_run32Rows.map Grid.ofRows
private theorem box23830_13_gram85_run32_eq : (box23830_13_gram85_run0.bind (run row23830Orientation.signs 12 0x8176867576a4716465b261b265726172764286b164b061b0)) = box23830_13_gram85_run32 := by decide +kernel

private theorem box23830_13_gram85_run : box23830_13_gram84_left.bind (run row23830Orientation.signs 44 0x8176867576a4716465b261b265726172764286b164b061b0b690b640742064a774a676a4425390436072705276427532743294b064b0b690649074207120321086b9738542537053904375324351b251b051405121505310) = box23830_13_gram85_run32 :=
  run_from_eq row23830Orientation.signs 32 12 0x8176867576a4716465b261b265726172764286b164b061b0b690b640742064a774a676a4425390436072705276427532743294b064b0b690649074207120321086b9738542537053904375324351b251b051405121505310 box23830_13_gram85_run0_eq (box23830_13_gram85_run32_eq)

def box23830_13_gram85 : Tree 12 := .close 44 0x8176867576a4716465b261b265726172764286b164b061b0b690b640742064a774a676a4425390436072705276427532743294b064b0b690649074207120321086b9738542537053904375324351b251b051405121505310
private theorem box23830_13_gram85_checked : box23830_13_gram85.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram84_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram85_run (by decide +kernel)

private def box23830_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram84_right.bind (run row23830Orientation.signs 26 0x64a774a676a4764264b0b690742064a774a676a4425390437642743294b064b0b690649032407420425390434351b05140515310))).map Grid.toRows)
private def box23830_13_gram86_run0 : Option (Grid 12) := box23830_13_gram86_run0Rows.map Grid.ofRows
private theorem box23830_13_gram86_run0_eq : (box23830_13_gram84_right.bind (run row23830Orientation.signs 26 0x64a774a676a4764264b0b690742064a774a676a4425390437642743294b064b0b690649032407420425390434351b05140515310)) = box23830_13_gram86_run0 := by decide +kernel

private theorem box23830_13_gram86_run : box23830_13_gram84_right.bind (run row23830Orientation.signs 26 0x64a774a676a4764264b0b690742064a774a676a4425390437642743294b064b0b690649032407420425390434351b05140515310) = box23830_13_gram86_run0 :=
  box23830_13_gram86_run0_eq

def box23830_13_gram86 : Tree 12 := .close 26 0x64a774a676a4764264b0b690742064a774a676a4425390437642743294b064b0b690649032407420425390434351b05140515310
private theorem box23830_13_gram86_checked : box23830_13_gram86.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram84_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram86_run (by decide +kernel)

def box23830_13_gram84 : Tree 12 := .split 19 0x738576a494b064b0b6903240742042539043703294b03240425390434351405194b054b1b051 0 5 (192848810022344) box23830_13_gram85 box23830_13_gram86
private theorem box23830_13_gram84_checked : box23830_13_gram84.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram83_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram84_run box23830_13_gram84_left_eq box23830_13_gram84_right_eq box23830_13_gram85_checked box23830_13_gram86_checked

private def box23830_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram83_right.bind (run row23830Orientation.signs 18 0xa243703294b0324042539043a37294b03240a394425390434351405194b0738554b1b051))).map Grid.toRows)
private def box23830_13_gram87_run0 : Option (Grid 12) := box23830_13_gram87_run0Rows.map Grid.ofRows
private theorem box23830_13_gram87_run0_eq : (box23830_13_gram83_right.bind (run row23830Orientation.signs 18 0xa243703294b0324042539043a37294b03240a394425390434351405194b0738554b1b051)) = box23830_13_gram87_run0 := by decide +kernel

private theorem box23830_13_gram87_run : box23830_13_gram83_right.bind (run row23830Orientation.signs 18 0xa243703294b0324042539043a37294b03240a394425390434351405194b0738554b1b051) = box23830_13_gram87_run0 :=
  box23830_13_gram87_run0_eq

private def box23830_13_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram87_run0 0 0 0 5 (192848810022344) false).map Grid.toRows)
private def box23830_13_gram87_left : Option (Grid 12) := box23830_13_gram87_leftRows.map Grid.ofRows
private theorem box23830_13_gram87_left_eq : splitChild? row23830Orientation.signs box23830_13_gram87_run0 0 0 0 5 (192848810022344) false = box23830_13_gram87_left := by decide +kernel

private def box23830_13_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram87_run0 0 0 0 5 (192848810022344) true).map Grid.toRows)
private def box23830_13_gram87_right : Option (Grid 12) := box23830_13_gram87_rightRows.map Grid.ofRows
private theorem box23830_13_gram87_right_eq : splitChild? row23830Orientation.signs box23830_13_gram87_run0 0 0 0 5 (192848810022344) true = box23830_13_gram87_right := by decide +kernel

private def box23830_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram87_left.bind (run row23830Orientation.signs 32 0x7640742064a742a774a670a6a296a27676a460a4a094a964a072764294b064b0b690a940742064a774a6a29676a44253a2439043a372a072764294b064b0b69064909240742032104253a2439043a37243514251b0514051325021505310))).map Grid.toRows)
private def box23830_13_gram88_run0 : Option (Grid 12) := box23830_13_gram88_run0Rows.map Grid.ofRows
private theorem box23830_13_gram88_run0_eq : (box23830_13_gram87_left.bind (run row23830Orientation.signs 32 0x7640742064a742a774a670a6a296a27676a460a4a094a964a072764294b064b0b690a940742064a774a6a29676a44253a2439043a372a072764294b064b0b69064909240742032104253a2439043a37243514251b0514051325021505310)) = box23830_13_gram88_run0 := by decide +kernel

private def box23830_13_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram88_run0.bind (run row23830Orientation.signs 15 0x7640742064a742a774a670a6a296a27676a460a4a094a964a072764294b0))).map Grid.toRows)
private def box23830_13_gram88_run32 : Option (Grid 12) := box23830_13_gram88_run32Rows.map Grid.ofRows
private theorem box23830_13_gram88_run32_eq : (box23830_13_gram88_run0.bind (run row23830Orientation.signs 15 0x7640742064a742a774a670a6a296a27676a460a4a094a964a072764294b0)) = box23830_13_gram88_run32 := by decide +kernel

private theorem box23830_13_gram88_run : box23830_13_gram87_left.bind (run row23830Orientation.signs 47 0x7640742064a742a774a670a6a296a27676a460a4a094a964a072764294b064b0b690a940742064a774a6a29676a44253a2439043a372a072764294b064b0b69064909240742032104253a2439043a37243514251b0514051325021505310) = box23830_13_gram88_run32 :=
  run_from_eq row23830Orientation.signs 32 15 0x7640742064a742a774a670a6a296a27676a460a4a094a964a072764294b064b0b690a940742064a774a6a29676a44253a2439043a372a072764294b064b0b69064909240742032104253a2439043a37243514251b0514051325021505310 box23830_13_gram88_run0_eq (box23830_13_gram88_run32_eq)

def box23830_13_gram88 : Tree 12 := .close 47 0x7640742064a742a774a670a6a296a27676a460a4a094a964a072764294b064b0b690a940742064a774a6a29676a44253a2439043a372a072764294b064b0b69064909240742032104253a2439043a37243514251b0514051325021505310
private theorem box23830_13_gram88_checked : box23830_13_gram88.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram87_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram88_run (by decide +kernel)

private def box23830_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram87_right.bind (run row23830Orientation.signs 32 0x90649043604294b064b0b69064a774a676a460a4a094a964a072764264b0b690742064a774a6a29676a44253a2439043a372764294b064b0b6906490924074203210425390434351b051405121505310))).map Grid.toRows)
private def box23830_13_gram89_run0 : Option (Grid 12) := box23830_13_gram89_run0Rows.map Grid.ofRows
private theorem box23830_13_gram89_run0_eq : (box23830_13_gram87_right.bind (run row23830Orientation.signs 32 0x90649043604294b064b0b69064a774a676a460a4a094a964a072764264b0b690742064a774a6a29676a44253a2439043a372764294b064b0b6906490924074203210425390434351b051405121505310)) = box23830_13_gram89_run0 := by decide +kernel

private def box23830_13_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram89_run0.bind (run row23830Orientation.signs 8 0x90649043604294b064b0b69064a774a6))).map Grid.toRows)
private def box23830_13_gram89_run32 : Option (Grid 12) := box23830_13_gram89_run32Rows.map Grid.ofRows
private theorem box23830_13_gram89_run32_eq : (box23830_13_gram89_run0.bind (run row23830Orientation.signs 8 0x90649043604294b064b0b69064a774a6)) = box23830_13_gram89_run32 := by decide +kernel

private theorem box23830_13_gram89_run : box23830_13_gram87_right.bind (run row23830Orientation.signs 40 0x90649043604294b064b0b69064a774a676a460a4a094a964a072764264b0b690742064a774a6a29676a44253a2439043a372764294b064b0b6906490924074203210425390434351b051405121505310) = box23830_13_gram89_run32 :=
  run_from_eq row23830Orientation.signs 32 8 0x90649043604294b064b0b69064a774a676a460a4a094a964a072764264b0b690742064a774a6a29676a44253a2439043a372764294b064b0b6906490924074203210425390434351b051405121505310 box23830_13_gram89_run0_eq (box23830_13_gram89_run32_eq)

def box23830_13_gram89 : Tree 12 := .close 40 0x90649043604294b064b0b69064a774a676a460a4a094a964a072764264b0b690742064a774a6a29676a44253a2439043a372764294b064b0b6906490924074203210425390434351b051405121505310
private theorem box23830_13_gram89_checked : box23830_13_gram89.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram87_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram89_run (by decide +kernel)

def box23830_13_gram87 : Tree 12 := .split 18 0xa243703294b0324042539043a37294b03240a394425390434351405194b0738554b1b051 0 5 (192848810022344) box23830_13_gram88 box23830_13_gram89
private theorem box23830_13_gram87_checked : box23830_13_gram87.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram83_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram87_run box23830_13_gram87_left_eq box23830_13_gram87_right_eq box23830_13_gram88_checked box23830_13_gram89_checked

def box23830_13_gram83 : Tree 12 := .split 1 0x5310 1 11 (97659387120288) box23830_13_gram84 box23830_13_gram87
private theorem box23830_13_gram83_checked : box23830_13_gram83.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram82_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram83_run box23830_13_gram83_left_eq box23830_13_gram83_right_eq box23830_13_gram84_checked box23830_13_gram87_checked

private def box23830_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram82_right.bind (run row23830Orientation.signs 1 0x5310))).map Grid.toRows)
private def box23830_13_gram90_run0 : Option (Grid 12) := box23830_13_gram90_run0Rows.map Grid.ofRows
private theorem box23830_13_gram90_run0_eq : (box23830_13_gram82_right.bind (run row23830Orientation.signs 1 0x5310)) = box23830_13_gram90_run0 := by decide +kernel

private theorem box23830_13_gram90_run : box23830_13_gram82_right.bind (run row23830Orientation.signs 1 0x5310) = box23830_13_gram90_run0 :=
  box23830_13_gram90_run0_eq

private def box23830_13_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram90_run0 0 0 1 11 (97659387120288) false).map Grid.toRows)
private def box23830_13_gram90_left : Option (Grid 12) := box23830_13_gram90_leftRows.map Grid.ofRows
private theorem box23830_13_gram90_left_eq : splitChild? row23830Orientation.signs box23830_13_gram90_run0 0 0 1 11 (97659387120288) false = box23830_13_gram90_left := by decide +kernel

private def box23830_13_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram90_run0 0 0 1 11 (97659387120288) true).map Grid.toRows)
private def box23830_13_gram90_right : Option (Grid 12) := box23830_13_gram90_rightRows.map Grid.ofRows
private theorem box23830_13_gram90_right_eq : splitChild? row23830Orientation.signs box23830_13_gram90_run0 0 0 1 11 (97659387120288) true = box23830_13_gram90_right := by decide +kernel

private def box23830_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram90_left.bind (run row23830Orientation.signs 18 0x703294b03240825342539043a37294b032407385a394425390434351405194b054b1b051))).map Grid.toRows)
private def box23830_13_gram91_run0 : Option (Grid 12) := box23830_13_gram91_run0Rows.map Grid.ofRows
private theorem box23830_13_gram91_run0_eq : (box23830_13_gram90_left.bind (run row23830Orientation.signs 18 0x703294b03240825342539043a37294b032407385a394425390434351405194b054b1b051)) = box23830_13_gram91_run0 := by decide +kernel

private theorem box23830_13_gram91_run : box23830_13_gram90_left.bind (run row23830Orientation.signs 18 0x703294b03240825342539043a37294b032407385a394425390434351405194b054b1b051) = box23830_13_gram91_run0 :=
  box23830_13_gram91_run0_eq

private def box23830_13_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram91_run0 0 0 0 5 (203589593897830) false).map Grid.toRows)
private def box23830_13_gram91_left : Option (Grid 12) := box23830_13_gram91_leftRows.map Grid.ofRows
private theorem box23830_13_gram91_left_eq : splitChild? row23830Orientation.signs box23830_13_gram91_run0 0 0 0 5 (203589593897830) false = box23830_13_gram91_left := by decide +kernel

private def box23830_13_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram91_run0 0 0 0 5 (203589593897830) true).map Grid.toRows)
private def box23830_13_gram91_right : Option (Grid 12) := box23830_13_gram91_rightRows.map Grid.ofRows
private theorem box23830_13_gram91_right_eq : splitChild? row23830Orientation.signs box23830_13_gram91_run0 0 0 0 5 (203589593897830) true = box23830_13_gram91_right := by decide +kernel

private def box23830_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram91_left.bind (run row23830Orientation.signs 32 0x60a4a094a964a072a296a27676a4764264b0b6909240742064a774a676a4425390437642743294b064b0b69064903240742073854253904375324351b05140515310))).map Grid.toRows)
private def box23830_13_gram92_run0 : Option (Grid 12) := box23830_13_gram92_run0Rows.map Grid.ofRows
private theorem box23830_13_gram92_run0_eq : (box23830_13_gram91_left.bind (run row23830Orientation.signs 32 0x60a4a094a964a072a296a27676a4764264b0b6909240742064a774a676a4425390437642743294b064b0b69064903240742073854253904375324351b05140515310)) = box23830_13_gram92_run0 := by decide +kernel

private def box23830_13_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram92_run0.bind (run row23830Orientation.signs 1 0x60a4))).map Grid.toRows)
private def box23830_13_gram92_run32 : Option (Grid 12) := box23830_13_gram92_run32Rows.map Grid.ofRows
private theorem box23830_13_gram92_run32_eq : (box23830_13_gram92_run0.bind (run row23830Orientation.signs 1 0x60a4)) = box23830_13_gram92_run32 := by decide +kernel

private theorem box23830_13_gram92_run : box23830_13_gram91_left.bind (run row23830Orientation.signs 33 0x60a4a094a964a072a296a27676a4764264b0b6909240742064a774a676a4425390437642743294b064b0b69064903240742073854253904375324351b05140515310) = box23830_13_gram92_run32 :=
  run_from_eq row23830Orientation.signs 32 1 0x60a4a094a964a072a296a27676a4764264b0b6909240742064a774a676a4425390437642743294b064b0b69064903240742073854253904375324351b05140515310 box23830_13_gram92_run0_eq (box23830_13_gram92_run32_eq)

def box23830_13_gram92 : Tree 12 := .close 33 0x60a4a094a964a072a296a27676a4764264b0b6909240742064a774a676a4425390437642743294b064b0b69064903240742073854253904375324351b05140515310
private theorem box23830_13_gram92_checked : box23830_13_gram92.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram91_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram92_run (by decide +kernel)

private def box23830_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram91_right.bind (run row23830Orientation.signs 32 0x80a7a08770a6a875a8b4a5b480b476a460a4a094a072ba60a960ba40a094a964a2439043a07270527642753285b194b0b690649084307420a29680b4ba94a394a964a24392439043a37294b064b0b690649032408430a296738580b442538053a24392439043753284324351b05140515310))).map Grid.toRows)
private def box23830_13_gram93_run0 : Option (Grid 12) := box23830_13_gram93_run0Rows.map Grid.ofRows
private theorem box23830_13_gram93_run0_eq : (box23830_13_gram91_right.bind (run row23830Orientation.signs 32 0x80a7a08770a6a875a8b4a5b480b476a460a4a094a072ba60a960ba40a094a964a2439043a07270527642753285b194b0b690649084307420a29680b4ba94a394a964a24392439043a37294b064b0b690649032408430a296738580b442538053a24392439043753284324351b05140515310)) = box23830_13_gram93_run0 := by decide +kernel

private def box23830_13_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram93_run0.bind (run row23830Orientation.signs 25 0x80a7a08770a6a875a8b4a5b480b476a460a4a094a072ba60a960ba40a094a964a2439043a07270527642753285b194b0b690))).map Grid.toRows)
private def box23830_13_gram93_run32 : Option (Grid 12) := box23830_13_gram93_run32Rows.map Grid.ofRows
private theorem box23830_13_gram93_run32_eq : (box23830_13_gram93_run0.bind (run row23830Orientation.signs 25 0x80a7a08770a6a875a8b4a5b480b476a460a4a094a072ba60a960ba40a094a964a2439043a07270527642753285b194b0b690)) = box23830_13_gram93_run32 := by decide +kernel

private theorem box23830_13_gram93_run : box23830_13_gram91_right.bind (run row23830Orientation.signs 57 0x80a7a08770a6a875a8b4a5b480b476a460a4a094a072ba60a960ba40a094a964a2439043a07270527642753285b194b0b690649084307420a29680b4ba94a394a964a24392439043a37294b064b0b690649032408430a296738580b442538053a24392439043753284324351b05140515310) = box23830_13_gram93_run32 :=
  run_from_eq row23830Orientation.signs 32 25 0x80a7a08770a6a875a8b4a5b480b476a460a4a094a072ba60a960ba40a094a964a2439043a07270527642753285b194b0b690649084307420a29680b4ba94a394a964a24392439043a37294b064b0b690649032408430a296738580b442538053a24392439043753284324351b05140515310 box23830_13_gram93_run0_eq (box23830_13_gram93_run32_eq)

def box23830_13_gram93 : Tree 12 := .close 57 0x80a7a08770a6a875a8b4a5b480b476a460a4a094a072ba60a960ba40a094a964a2439043a07270527642753285b194b0b690649084307420a29680b4ba94a394a964a24392439043a37294b064b0b690649032408430a296738580b442538053a24392439043753284324351b05140515310
private theorem box23830_13_gram93_checked : box23830_13_gram93.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram91_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram93_run (by decide +kernel)

def box23830_13_gram91 : Tree 12 := .split 18 0x703294b03240825342539043a37294b032407385a394425390434351405194b054b1b051 0 5 (203589593897830) box23830_13_gram92 box23830_13_gram93
private theorem box23830_13_gram91_checked : box23830_13_gram91.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram90_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram91_run box23830_13_gram91_left_eq box23830_13_gram91_right_eq box23830_13_gram92_checked box23830_13_gram93_checked

private def box23830_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram90_right.bind (run row23830Orientation.signs 18 0x3240ba944253a372a243a372703294b03240a394425390434351405194b0738554b1b051))).map Grid.toRows)
private def box23830_13_gram94_run0 : Option (Grid 12) := box23830_13_gram94_run0Rows.map Grid.ofRows
private theorem box23830_13_gram94_run0_eq : (box23830_13_gram90_right.bind (run row23830Orientation.signs 18 0x3240ba944253a372a243a372703294b03240a394425390434351405194b0738554b1b051)) = box23830_13_gram94_run0 := by decide +kernel

private theorem box23830_13_gram94_run : box23830_13_gram90_right.bind (run row23830Orientation.signs 18 0x3240ba944253a372a243a372703294b03240a394425390434351405194b0738554b1b051) = box23830_13_gram94_run0 :=
  box23830_13_gram94_run0_eq

private def box23830_13_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram94_run0 0 0 0 5 (203589593897830) false).map Grid.toRows)
private def box23830_13_gram94_left : Option (Grid 12) := box23830_13_gram94_leftRows.map Grid.ofRows
private theorem box23830_13_gram94_left_eq : splitChild? row23830Orientation.signs box23830_13_gram94_run0 0 0 0 5 (203589593897830) false = box23830_13_gram94_left := by decide +kernel

private def box23830_13_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram94_run0 0 0 0 5 (203589593897830) true).map Grid.toRows)
private def box23830_13_gram94_right : Option (Grid 12) := box23830_13_gram94_rightRows.map Grid.ofRows
private theorem box23830_13_gram94_right_eq : splitChild? row23830Orientation.signs box23830_13_gram94_run0 0 0 0 5 (203589593897830) true = box23830_13_gram94_right := by decide +kernel

private def box23830_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram94_left.bind (run row23830Orientation.signs 32 0xa09660a4a094a072a960a940a296a27676a49043a0727642a0b194b064b0b6906490ba409240742074a6a29676a4a1644253a24392439043a372a07270527642753294b064b061b0b69064903240742073854253a243904375324351b05140515310))).map Grid.toRows)
private def box23830_13_gram95_run0 : Option (Grid 12) := box23830_13_gram95_run0Rows.map Grid.ofRows
private theorem box23830_13_gram95_run0_eq : (box23830_13_gram94_left.bind (run row23830Orientation.signs 32 0xa09660a4a094a072a960a940a296a27676a49043a0727642a0b194b064b0b6906490ba409240742074a6a29676a4a1644253a24392439043a372a07270527642753294b064b061b0b69064903240742073854253a243904375324351b05140515310)) = box23830_13_gram95_run0 := by decide +kernel

private def box23830_13_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram95_run0.bind (run row23830Orientation.signs 17 0xa09660a4a094a072a960a940a296a27676a49043a0727642a0b194b064b0b6906490))).map Grid.toRows)
private def box23830_13_gram95_run32 : Option (Grid 12) := box23830_13_gram95_run32Rows.map Grid.ofRows
private theorem box23830_13_gram95_run32_eq : (box23830_13_gram95_run0.bind (run row23830Orientation.signs 17 0xa09660a4a094a072a960a940a296a27676a49043a0727642a0b194b064b0b6906490)) = box23830_13_gram95_run32 := by decide +kernel

private theorem box23830_13_gram95_run : box23830_13_gram94_left.bind (run row23830Orientation.signs 49 0xa09660a4a094a072a960a940a296a27676a49043a0727642a0b194b064b0b6906490ba409240742074a6a29676a4a1644253a24392439043a372a07270527642753294b064b061b0b69064903240742073854253a243904375324351b05140515310) = box23830_13_gram95_run32 :=
  run_from_eq row23830Orientation.signs 32 17 0xa09660a4a094a072a960a940a296a27676a49043a0727642a0b194b064b0b6906490ba409240742074a6a29676a4a1644253a24392439043a372a07270527642753294b064b061b0b69064903240742073854253a243904375324351b05140515310 box23830_13_gram95_run0_eq (box23830_13_gram95_run32_eq)

def box23830_13_gram95 : Tree 12 := .close 49 0xa09660a4a094a072a960a940a296a27676a49043a0727642a0b194b064b0b6906490ba409240742074a6a29676a4a1644253a24392439043a372a07270527642753294b064b061b0b69064903240742073854253a243904375324351b05140515310
private theorem box23830_13_gram95_checked : box23830_13_gram95.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram94_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram95_run (by decide +kernel)

private def box23830_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram94_right.bind (run row23830Orientation.signs 32 0xa096a0b460a4a094a072ba60a960a940a296a243a372a072a0b194b064b0b690ba409240a2967385a194a1644253a24392439043a372a0727052753294b064b091b061b0b6906490324073854253a243904375324351b05140515310))).map Grid.toRows)
private def box23830_13_gram96_run0 : Option (Grid 12) := box23830_13_gram96_run0Rows.map Grid.ofRows
private theorem box23830_13_gram96_run0_eq : (box23830_13_gram94_right.bind (run row23830Orientation.signs 32 0xa096a0b460a4a094a072ba60a960a940a296a243a372a072a0b194b064b0b690ba409240a2967385a194a1644253a24392439043a372a0727052753294b064b091b061b0b6906490324073854253a243904375324351b05140515310)) = box23830_13_gram96_run0 := by decide +kernel

private def box23830_13_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram96_run0.bind (run row23830Orientation.signs 14 0xa096a0b460a4a094a072ba60a960a940a296a243a372a072a0b194b0))).map Grid.toRows)
private def box23830_13_gram96_run32 : Option (Grid 12) := box23830_13_gram96_run32Rows.map Grid.ofRows
private theorem box23830_13_gram96_run32_eq : (box23830_13_gram96_run0.bind (run row23830Orientation.signs 14 0xa096a0b460a4a094a072ba60a960a940a296a243a372a072a0b194b0)) = box23830_13_gram96_run32 := by decide +kernel

private theorem box23830_13_gram96_run : box23830_13_gram94_right.bind (run row23830Orientation.signs 46 0xa096a0b460a4a094a072ba60a960a940a296a243a372a072a0b194b064b0b690ba409240a2967385a194a1644253a24392439043a372a0727052753294b064b091b061b0b6906490324073854253a243904375324351b05140515310) = box23830_13_gram96_run32 :=
  run_from_eq row23830Orientation.signs 32 14 0xa096a0b460a4a094a072ba60a960a940a296a243a372a072a0b194b064b0b690ba409240a2967385a194a1644253a24392439043a372a0727052753294b064b091b061b0b6906490324073854253a243904375324351b05140515310 box23830_13_gram96_run0_eq (box23830_13_gram96_run32_eq)

def box23830_13_gram96 : Tree 12 := .close 46 0xa096a0b460a4a094a072ba60a960a940a296a243a372a072a0b194b064b0b690ba409240a2967385a194a1644253a24392439043a372a0727052753294b064b091b061b0b6906490324073854253a243904375324351b05140515310
private theorem box23830_13_gram96_checked : box23830_13_gram96.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram94_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram96_run (by decide +kernel)

def box23830_13_gram94 : Tree 12 := .split 18 0x3240ba944253a372a243a372703294b03240a394425390434351405194b0738554b1b051 0 5 (203589593897830) box23830_13_gram95 box23830_13_gram96
private theorem box23830_13_gram94_checked : box23830_13_gram94.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram90_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram94_run box23830_13_gram94_left_eq box23830_13_gram94_right_eq box23830_13_gram95_checked box23830_13_gram96_checked

def box23830_13_gram90 : Tree 12 := .split 1 0x5310 1 11 (97659387120288) box23830_13_gram91 box23830_13_gram94
private theorem box23830_13_gram90_checked : box23830_13_gram90.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram82_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram90_run box23830_13_gram90_left_eq box23830_13_gram90_right_eq box23830_13_gram91_checked box23830_13_gram94_checked

def box23830_13_gram82 : Tree 12 := .split 0 0x0 0 5 (198219201960087) box23830_13_gram83 box23830_13_gram90
private theorem box23830_13_gram82_checked : box23830_13_gram82.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram81_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram82_run box23830_13_gram82_left_eq box23830_13_gram82_right_eq box23830_13_gram83_checked box23830_13_gram90_checked

private def box23830_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram81_right.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_13_gram97_run0 : Option (Grid 12) := box23830_13_gram97_run0Rows.map Grid.ofRows
private theorem box23830_13_gram97_run0_eq : (box23830_13_gram81_right.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_13_gram97_run0 := by decide +kernel

private theorem box23830_13_gram97_run : box23830_13_gram81_right.bind (run row23830Orientation.signs 1 0x54b1) = box23830_13_gram97_run0 :=
  box23830_13_gram97_run0_eq

private def box23830_13_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram97_run0 0 0 0 5 (198219201960087) false).map Grid.toRows)
private def box23830_13_gram97_left : Option (Grid 12) := box23830_13_gram97_leftRows.map Grid.ofRows
private theorem box23830_13_gram97_left_eq : splitChild? row23830Orientation.signs box23830_13_gram97_run0 0 0 0 5 (198219201960087) false = box23830_13_gram97_left := by decide +kernel

private def box23830_13_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram97_run0 0 0 0 5 (198219201960087) true).map Grid.toRows)
private def box23830_13_gram97_right : Option (Grid 12) := box23830_13_gram97_rightRows.map Grid.ofRows
private theorem box23830_13_gram97_right_eq : splitChild? row23830Orientation.signs box23830_13_gram97_run0 0 0 0 5 (198219201960087) true = box23830_13_gram97_right := by decide +kernel

private def box23830_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram97_left.bind (run row23830Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box23830_13_gram98_run0 : Option (Grid 12) := box23830_13_gram98_run0Rows.map Grid.ofRows
private theorem box23830_13_gram98_run0_eq : (box23830_13_gram97_left.bind (run row23830Orientation.signs 2 0x73855310)) = box23830_13_gram98_run0 := by decide +kernel

private theorem box23830_13_gram98_run : box23830_13_gram97_left.bind (run row23830Orientation.signs 2 0x73855310) = box23830_13_gram98_run0 :=
  box23830_13_gram98_run0_eq

private def box23830_13_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram98_run0 0 0 1 11 (108425094046128) false).map Grid.toRows)
private def box23830_13_gram98_left : Option (Grid 12) := box23830_13_gram98_leftRows.map Grid.ofRows
private theorem box23830_13_gram98_left_eq : splitChild? row23830Orientation.signs box23830_13_gram98_run0 0 0 1 11 (108425094046128) false = box23830_13_gram98_left := by decide +kernel

private def box23830_13_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram98_run0 0 0 1 11 (108425094046128) true).map Grid.toRows)
private def box23830_13_gram98_right : Option (Grid 12) := box23830_13_gram98_rightRows.map Grid.ofRows
private theorem box23830_13_gram98_right_eq : splitChild? row23830Orientation.signs box23830_13_gram98_run0 0 0 1 11 (108425094046128) true = box23830_13_gram98_right := by decide +kernel

private def box23830_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram98_left.bind (run row23830Orientation.signs 20 0xa243a37294b0b6904253a2439043a37294b03240a3944253904394b090434351405194b054b1b051))).map Grid.toRows)
private def box23830_13_gram99_run0 : Option (Grid 12) := box23830_13_gram99_run0Rows.map Grid.ofRows
private theorem box23830_13_gram99_run0_eq : (box23830_13_gram98_left.bind (run row23830Orientation.signs 20 0xa243a37294b0b6904253a2439043a37294b03240a3944253904394b090434351405194b054b1b051)) = box23830_13_gram99_run0 := by decide +kernel

private theorem box23830_13_gram99_run : box23830_13_gram98_left.bind (run row23830Orientation.signs 20 0xa243a37294b0b6904253a2439043a37294b03240a3944253904394b090434351405194b054b1b051) = box23830_13_gram99_run0 :=
  box23830_13_gram99_run0_eq

private def box23830_13_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram99_run0 0 0 0 5 (192848810022344) false).map Grid.toRows)
private def box23830_13_gram99_left : Option (Grid 12) := box23830_13_gram99_leftRows.map Grid.ofRows
private theorem box23830_13_gram99_left_eq : splitChild? row23830Orientation.signs box23830_13_gram99_run0 0 0 0 5 (192848810022344) false = box23830_13_gram99_left := by decide +kernel

private def box23830_13_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram99_run0 0 0 0 5 (192848810022344) true).map Grid.toRows)
private def box23830_13_gram99_right : Option (Grid 12) := box23830_13_gram99_rightRows.map Grid.ofRows
private theorem box23830_13_gram99_right_eq : splitChild? row23830Orientation.signs box23830_13_gram99_run0 0 0 0 5 (192848810022344) true = box23830_13_gram99_right := by decide +kernel

private def box23830_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram99_left.bind (run row23830Orientation.signs 32 0x20a6a296a09660a4a964a0649043a072a0b194b064b0b690ba40a94064a774a676a4a164a2439243904360b2a372a072764294b064b061b0b6907420321073854253a243904360b2a372753270324351b2514251b0514051325021505310))).map Grid.toRows)
private def box23830_13_gram100_run0 : Option (Grid 12) := box23830_13_gram100_run0Rows.map Grid.ofRows
private theorem box23830_13_gram100_run0_eq : (box23830_13_gram99_left.bind (run row23830Orientation.signs 32 0x20a6a296a09660a4a964a0649043a072a0b194b064b0b690ba40a94064a774a676a4a164a2439243904360b2a372a072764294b064b061b0b6907420321073854253a243904360b2a372753270324351b2514251b0514051325021505310)) = box23830_13_gram100_run0 := by decide +kernel

private def box23830_13_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram100_run0.bind (run row23830Orientation.signs 15 0x20a6a296a09660a4a964a0649043a072a0b194b064b0b690ba40a94064a7))).map Grid.toRows)
private def box23830_13_gram100_run32 : Option (Grid 12) := box23830_13_gram100_run32Rows.map Grid.ofRows
private theorem box23830_13_gram100_run32_eq : (box23830_13_gram100_run0.bind (run row23830Orientation.signs 15 0x20a6a296a09660a4a964a0649043a072a0b194b064b0b690ba40a94064a7)) = box23830_13_gram100_run32 := by decide +kernel

private theorem box23830_13_gram100_run : box23830_13_gram99_left.bind (run row23830Orientation.signs 47 0x20a6a296a09660a4a964a0649043a072a0b194b064b0b690ba40a94064a774a676a4a164a2439243904360b2a372a072764294b064b061b0b6907420321073854253a243904360b2a372753270324351b2514251b0514051325021505310) = box23830_13_gram100_run32 :=
  run_from_eq row23830Orientation.signs 32 15 0x20a6a296a09660a4a964a0649043a072a0b194b064b0b690ba40a94064a774a676a4a164a2439243904360b2a372a072764294b064b061b0b6907420321073854253a243904360b2a372753270324351b2514251b0514051325021505310 box23830_13_gram100_run0_eq (box23830_13_gram100_run32_eq)

def box23830_13_gram100 : Tree 12 := .close 47 0x20a6a296a09660a4a964a0649043a072a0b194b064b0b690ba40a94064a774a676a4a164a2439243904360b2a372a072764294b064b061b0b6907420321073854253a243904360b2a372753270324351b2514251b0514051325021505310
private theorem box23830_13_gram100_checked : box23830_13_gram100.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram99_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram100_run (by decide +kernel)

private def box23830_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram99_right.bind (run row23830Orientation.signs 21 0x94a664b0b690a940904360b2a07294b0b690a2439043a37270324351b2514251b0514051325021505310))).map Grid.toRows)
private def box23830_13_gram101_run0 : Option (Grid 12) := box23830_13_gram101_run0Rows.map Grid.ofRows
private theorem box23830_13_gram101_run0_eq : (box23830_13_gram99_right.bind (run row23830Orientation.signs 21 0x94a664b0b690a940904360b2a07294b0b690a2439043a37270324351b2514251b0514051325021505310)) = box23830_13_gram101_run0 := by decide +kernel

private theorem box23830_13_gram101_run : box23830_13_gram99_right.bind (run row23830Orientation.signs 21 0x94a664b0b690a940904360b2a07294b0b690a2439043a37270324351b2514251b0514051325021505310) = box23830_13_gram101_run0 :=
  box23830_13_gram101_run0_eq

def box23830_13_gram101 : Tree 12 := .close 21 0x94a664b0b690a940904360b2a07294b0b690a2439043a37270324351b2514251b0514051325021505310
private theorem box23830_13_gram101_checked : box23830_13_gram101.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram99_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram101_run (by decide +kernel)

def box23830_13_gram99 : Tree 12 := .split 20 0xa243a37294b0b6904253a2439043a37294b03240a3944253904394b090434351405194b054b1b051 0 5 (192848810022344) box23830_13_gram100 box23830_13_gram101
private theorem box23830_13_gram99_checked : box23830_13_gram99.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram98_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram99_run box23830_13_gram99_left_eq box23830_13_gram99_right_eq box23830_13_gram100_checked box23830_13_gram101_checked

private def box23830_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram98_right.bind (run row23830Orientation.signs 20 0xa07294b0a2439043a372a243a37294b032404253a243a37270323240a39442534351405154b1b051))).map Grid.toRows)
private def box23830_13_gram102_run0 : Option (Grid 12) := box23830_13_gram102_run0Rows.map Grid.ofRows
private theorem box23830_13_gram102_run0_eq : (box23830_13_gram98_right.bind (run row23830Orientation.signs 20 0xa07294b0a2439043a372a243a37294b032404253a243a37270323240a39442534351405154b1b051)) = box23830_13_gram102_run0 := by decide +kernel

private theorem box23830_13_gram102_run : box23830_13_gram98_right.bind (run row23830Orientation.signs 20 0xa07294b0a2439043a372a243a37294b032404253a243a37270323240a39442534351405154b1b051) = box23830_13_gram102_run0 :=
  box23830_13_gram102_run0_eq

private def box23830_13_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram102_run0 0 0 0 5 (192848810022344) false).map Grid.toRows)
private def box23830_13_gram102_left : Option (Grid 12) := box23830_13_gram102_leftRows.map Grid.ofRows
private theorem box23830_13_gram102_left_eq : splitChild? row23830Orientation.signs box23830_13_gram102_run0 0 0 0 5 (192848810022344) false = box23830_13_gram102_left := by decide +kernel

private def box23830_13_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram102_run0 0 0 0 5 (192848810022344) true).map Grid.toRows)
private def box23830_13_gram102_right : Option (Grid 12) := box23830_13_gram102_rightRows.map Grid.ofRows
private theorem box23830_13_gram102_right_eq : splitChild? row23830Orientation.signs box23830_13_gram102_run0 0 0 0 5 (192848810022344) true = box23830_13_gram102_right := by decide +kernel

private def box23830_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram102_left.bind (run row23830Orientation.signs 29 0x60a4a072a0b164b0b690a296a1b4a164a2439243904361b260b294b064b061b0b690ba40a9403210425390434351b251b0514051325021505310))).map Grid.toRows)
private def box23830_13_gram103_run0 : Option (Grid 12) := box23830_13_gram103_run0Rows.map Grid.ofRows
private theorem box23830_13_gram103_run0_eq : (box23830_13_gram102_left.bind (run row23830Orientation.signs 29 0x60a4a072a0b164b0b690a296a1b4a164a2439243904361b260b294b064b061b0b690ba40a9403210425390434351b251b0514051325021505310)) = box23830_13_gram103_run0 := by decide +kernel

private theorem box23830_13_gram103_run : box23830_13_gram102_left.bind (run row23830Orientation.signs 29 0x60a4a072a0b164b0b690a296a1b4a164a2439243904361b260b294b064b061b0b690ba40a9403210425390434351b251b0514051325021505310) = box23830_13_gram103_run0 :=
  box23830_13_gram103_run0_eq

def box23830_13_gram103 : Tree 12 := .close 29 0x60a4a072a0b164b0b690a296a1b4a164a2439243904361b260b294b064b061b0b690ba40a9403210425390434351b251b0514051325021505310
private theorem box23830_13_gram103_checked : box23830_13_gram103.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram102_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram103_run (by decide +kernel)

private def box23830_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram102_right.bind (run row23830Orientation.signs 31 0x60a4a072a0b164b0b690ba40a296a164a243904360b2a372a07294b064b061b0b690a940924032104253a243904370324351b2514251b051405121505310))).map Grid.toRows)
private def box23830_13_gram104_run0 : Option (Grid 12) := box23830_13_gram104_run0Rows.map Grid.ofRows
private theorem box23830_13_gram104_run0_eq : (box23830_13_gram102_right.bind (run row23830Orientation.signs 31 0x60a4a072a0b164b0b690ba40a296a164a243904360b2a372a07294b064b061b0b690a940924032104253a243904370324351b2514251b051405121505310)) = box23830_13_gram104_run0 := by decide +kernel

private theorem box23830_13_gram104_run : box23830_13_gram102_right.bind (run row23830Orientation.signs 31 0x60a4a072a0b164b0b690ba40a296a164a243904360b2a372a07294b064b061b0b690a940924032104253a243904370324351b2514251b051405121505310) = box23830_13_gram104_run0 :=
  box23830_13_gram104_run0_eq

def box23830_13_gram104 : Tree 12 := .close 31 0x60a4a072a0b164b0b690ba40a296a164a243904360b2a372a07294b064b061b0b690a940924032104253a243904370324351b2514251b051405121505310
private theorem box23830_13_gram104_checked : box23830_13_gram104.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram102_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram104_run (by decide +kernel)

def box23830_13_gram102 : Tree 12 := .split 20 0xa07294b0a2439043a372a243a37294b032404253a243a37270323240a39442534351405154b1b051 0 5 (192848810022344) box23830_13_gram103 box23830_13_gram104
private theorem box23830_13_gram102_checked : box23830_13_gram102.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram98_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram102_run box23830_13_gram102_left_eq box23830_13_gram102_right_eq box23830_13_gram103_checked box23830_13_gram104_checked

def box23830_13_gram98 : Tree 12 := .split 2 0x73855310 1 11 (108425094046128) box23830_13_gram99 box23830_13_gram102
private theorem box23830_13_gram98_checked : box23830_13_gram98.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram97_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram98_run box23830_13_gram98_left_eq box23830_13_gram98_right_eq box23830_13_gram99_checked box23830_13_gram102_checked

private def box23830_13_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram97_right.bind (run row23830Orientation.signs 11 0x3240738580b4a3948453425380534351b05140515310))).map Grid.toRows)
private def box23830_13_gram105_run0 : Option (Grid 12) := box23830_13_gram105_run0Rows.map Grid.ofRows
private theorem box23830_13_gram105_run0_eq : (box23830_13_gram97_right.bind (run row23830Orientation.signs 11 0x3240738580b4a3948453425380534351b05140515310)) = box23830_13_gram105_run0 := by decide +kernel

private theorem box23830_13_gram105_run : box23830_13_gram97_right.bind (run row23830Orientation.signs 11 0x3240738580b4a3948453425380534351b05140515310) = box23830_13_gram105_run0 :=
  box23830_13_gram105_run0_eq

private def box23830_13_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram105_run0 0 0 1 11 (108425094046128) false).map Grid.toRows)
private def box23830_13_gram105_left : Option (Grid 12) := box23830_13_gram105_leftRows.map Grid.ofRows
private theorem box23830_13_gram105_left_eq : splitChild? row23830Orientation.signs box23830_13_gram105_run0 0 0 1 11 (108425094046128) false = box23830_13_gram105_left := by decide +kernel

private def box23830_13_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram105_run0 0 0 1 11 (108425094046128) true).map Grid.toRows)
private def box23830_13_gram105_right : Option (Grid 12) := box23830_13_gram105_rightRows.map Grid.ofRows
private theorem box23830_13_gram105_right_eq : splitChild? row23830Orientation.signs box23830_13_gram105_run0 0 0 1 11 (108425094046128) true = box23830_13_gram105_right := by decide +kernel

private def box23830_13_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram105_left.bind (run row23830Orientation.signs 32 0x40a6a09660a4a07264b0b6a064a0b690a960ba40a940a2439043a072604294b064b064a0b690a340a240a394a294a0949043a07294b0a960a094a243a9609043a372a072a0b194b0ba407385a1b4a0b1ba40a1b4a9644253a2439043a372a0727532703294b06490ba40a2439043a372a072924032407385ba944253a243a3727532703294b032404253a2439043a3724351405194b03240425354b1b051))).map Grid.toRows)
private def box23830_13_gram106_run0 : Option (Grid 12) := box23830_13_gram106_run0Rows.map Grid.ofRows
private theorem box23830_13_gram106_run0_eq : (box23830_13_gram105_left.bind (run row23830Orientation.signs 32 0x40a6a09660a4a07264b0b6a064a0b690a960ba40a940a2439043a072604294b064b064a0b690a340a240a394a294a0949043a07294b0a960a094a243a9609043a372a072a0b194b0ba407385a1b4a0b1ba40a1b4a9644253a2439043a372a0727532703294b06490ba40a2439043a372a072924032407385ba944253a243a3727532703294b032404253a2439043a3724351405194b03240425354b1b051)) = box23830_13_gram106_run0 := by decide +kernel

private def box23830_13_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram106_run0.bind (run row23830Orientation.signs 32 0x40a6a09660a4a07264b0b6a064a0b690a960ba40a940a2439043a072604294b064b064a0b690a340a240a394a294a0949043a07294b0a960a094a243a9609043a372a072a0b194b0ba407385a1b4a0b1ba40a1b4a9644253a2439043a372))).map Grid.toRows)
private def box23830_13_gram106_run32 : Option (Grid 12) := box23830_13_gram106_run32Rows.map Grid.ofRows
private theorem box23830_13_gram106_run32_eq : (box23830_13_gram106_run0.bind (run row23830Orientation.signs 32 0x40a6a09660a4a07264b0b6a064a0b690a960ba40a940a2439043a072604294b064b064a0b690a340a240a394a294a0949043a07294b0a960a094a243a9609043a372a072a0b194b0ba407385a1b4a0b1ba40a1b4a9644253a2439043a372)) = box23830_13_gram106_run32 := by decide +kernel

private def box23830_13_gram106_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram106_run32.bind (run row23830Orientation.signs 15 0x40a6a09660a4a07264b0b6a064a0b690a960ba40a940a2439043a0726042))).map Grid.toRows)
private def box23830_13_gram106_run64 : Option (Grid 12) := box23830_13_gram106_run64Rows.map Grid.ofRows
private theorem box23830_13_gram106_run64_eq : (box23830_13_gram106_run32.bind (run row23830Orientation.signs 15 0x40a6a09660a4a07264b0b6a064a0b690a960ba40a940a2439043a0726042)) = box23830_13_gram106_run64 := by decide +kernel

private theorem box23830_13_gram106_run : box23830_13_gram105_left.bind (run row23830Orientation.signs 79 0x40a6a09660a4a07264b0b6a064a0b690a960ba40a940a2439043a072604294b064b064a0b690a340a240a394a294a0949043a07294b0a960a094a243a9609043a372a072a0b194b0ba407385a1b4a0b1ba40a1b4a9644253a2439043a372a0727532703294b06490ba40a2439043a372a072924032407385ba944253a243a3727532703294b032404253a2439043a3724351405194b03240425354b1b051) = box23830_13_gram106_run64 :=
  run_from_eq row23830Orientation.signs 32 47 0x40a6a09660a4a07264b0b6a064a0b690a960ba40a940a2439043a072604294b064b064a0b690a340a240a394a294a0949043a07294b0a960a094a243a9609043a372a072a0b194b0ba407385a1b4a0b1ba40a1b4a9644253a2439043a372a0727532703294b06490ba40a2439043a372a072924032407385ba944253a243a3727532703294b032404253a2439043a3724351405194b03240425354b1b051 box23830_13_gram106_run0_eq (run_from_eq row23830Orientation.signs 32 15 0x40a6a09660a4a07264b0b6a064a0b690a960ba40a940a2439043a072604294b064b064a0b690a340a240a394a294a0949043a07294b0a960a094a243a9609043a372a072a0b194b0ba407385a1b4a0b1ba40a1b4a9644253a2439043a372 box23830_13_gram106_run32_eq (box23830_13_gram106_run64_eq))

def box23830_13_gram106 : Tree 12 := .close 79 0x40a6a09660a4a07264b0b6a064a0b690a960ba40a940a2439043a072604294b064b064a0b690a340a240a394a294a0949043a07294b0a960a094a243a9609043a372a072a0b194b0ba407385a1b4a0b1ba40a1b4a9644253a2439043a372a0727532703294b06490ba40a2439043a372a072924032407385ba944253a243a3727532703294b032404253a2439043a3724351405194b03240425354b1b051
private theorem box23830_13_gram106_checked : box23830_13_gram106.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram105_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram106_run (by decide +kernel)

private def box23830_13_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram105_right.bind (run row23830Orientation.signs 32 0x40a6a09660a4a072a940a240a296a094a07264a0a960a940a296a094a072a960a940a243a372a072a0b1ba4092407385a243a372a0727532703232407385ba94a194a9644253a243a372753294b064b0b6906490324090834253a243a372435140513240a1b498b380b3425354b1b351b051))).map Grid.toRows)
private def box23830_13_gram107_run0 : Option (Grid 12) := box23830_13_gram107_run0Rows.map Grid.ofRows
private theorem box23830_13_gram107_run0_eq : (box23830_13_gram105_right.bind (run row23830Orientation.signs 32 0x40a6a09660a4a072a940a240a296a094a07264a0a960a940a296a094a072a960a940a243a372a072a0b1ba4092407385a243a372a0727532703232407385ba94a194a9644253a243a372753294b064b0b6906490324090834253a243a372435140513240a1b498b380b3425354b1b351b051)) = box23830_13_gram107_run0 := by decide +kernel

private def box23830_13_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram107_run0.bind (run row23830Orientation.signs 25 0x40a6a09660a4a072a940a240a296a094a07264a0a960a940a296a094a072a960a940a243a372a072a0b1ba4092407385a243))).map Grid.toRows)
private def box23830_13_gram107_run32 : Option (Grid 12) := box23830_13_gram107_run32Rows.map Grid.ofRows
private theorem box23830_13_gram107_run32_eq : (box23830_13_gram107_run0.bind (run row23830Orientation.signs 25 0x40a6a09660a4a072a940a240a296a094a07264a0a960a940a296a094a072a960a940a243a372a072a0b1ba4092407385a243)) = box23830_13_gram107_run32 := by decide +kernel

private theorem box23830_13_gram107_run : box23830_13_gram105_right.bind (run row23830Orientation.signs 57 0x40a6a09660a4a072a940a240a296a094a07264a0a960a940a296a094a072a960a940a243a372a072a0b1ba4092407385a243a372a0727532703232407385ba94a194a9644253a243a372753294b064b0b6906490324090834253a243a372435140513240a1b498b380b3425354b1b351b051) = box23830_13_gram107_run32 :=
  run_from_eq row23830Orientation.signs 32 25 0x40a6a09660a4a072a940a240a296a094a07264a0a960a940a296a094a072a960a940a243a372a072a0b1ba4092407385a243a372a0727532703232407385ba94a194a9644253a243a372753294b064b0b6906490324090834253a243a372435140513240a1b498b380b3425354b1b351b051 box23830_13_gram107_run0_eq (box23830_13_gram107_run32_eq)

def box23830_13_gram107 : Tree 12 := .close 57 0x40a6a09660a4a072a940a240a296a094a07264a0a960a940a296a094a072a960a940a243a372a072a0b1ba4092407385a243a372a0727532703232407385ba94a194a9644253a243a372753294b064b0b6906490324090834253a243a372435140513240a1b498b380b3425354b1b351b051
private theorem box23830_13_gram107_checked : box23830_13_gram107.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram105_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram107_run (by decide +kernel)

def box23830_13_gram105 : Tree 12 := .split 11 0x3240738580b4a3948453425380534351b05140515310 1 11 (108425094046128) box23830_13_gram106 box23830_13_gram107
private theorem box23830_13_gram105_checked : box23830_13_gram105.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram97_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram105_run box23830_13_gram105_left_eq box23830_13_gram105_right_eq box23830_13_gram106_checked box23830_13_gram107_checked

def box23830_13_gram97 : Tree 12 := .split 1 0x54b1 0 5 (198219201960087) box23830_13_gram98 box23830_13_gram105
private theorem box23830_13_gram97_checked : box23830_13_gram97.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram81_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram97_run box23830_13_gram97_left_eq box23830_13_gram97_right_eq box23830_13_gram98_checked box23830_13_gram105_checked

def box23830_13_gram81 : Tree 12 := .split 0 0x0 1 11 (103042240583208) box23830_13_gram82 box23830_13_gram97
theorem box23830_13_gram81_checked : box23830_13_gram81.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram57_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram81_run box23830_13_gram81_left_eq box23830_13_gram81_right_eq box23830_13_gram82_checked box23830_13_gram97_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

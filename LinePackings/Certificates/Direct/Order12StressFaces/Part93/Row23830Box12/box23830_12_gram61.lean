module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box12.Bounds

/-! # Gram checks for row 23830 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23830_12_gram61_run : box23830_12_gram41_right.bind (run row23830Orientation.signs 0 0x0) = box23830_12_gram41_right :=
  run_from_zero row23830Orientation.signs 0 box23830_12_gram41_right

private def box23830_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram41_right 0 0 1 11 (102827631686452) false).map Grid.toRows)
private def box23830_12_gram61_left : Option (Grid 12) := box23830_12_gram61_leftRows.map Grid.ofRows
private theorem box23830_12_gram61_left_eq : splitChild? row23830Orientation.signs box23830_12_gram41_right 0 0 1 11 (102827631686452) false = box23830_12_gram61_left := by decide +kernel

private def box23830_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram41_right 0 0 1 11 (102827631686452) true).map Grid.toRows)
private def box23830_12_gram61_right : Option (Grid 12) := box23830_12_gram61_rightRows.map Grid.ofRows
private theorem box23830_12_gram61_right_eq : splitChild? row23830Orientation.signs box23830_12_gram41_right 0 0 1 11 (102827631686452) true = box23830_12_gram61_right := by decide +kernel

private def box23830_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram61_left.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_12_gram62_run0 : Option (Grid 12) := box23830_12_gram62_run0Rows.map Grid.ofRows
private theorem box23830_12_gram62_run0_eq : (box23830_12_gram61_left.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_12_gram62_run0 := by decide +kernel

private theorem box23830_12_gram62_run : box23830_12_gram61_left.bind (run row23830Orientation.signs 1 0x54b1) = box23830_12_gram62_run0 :=
  box23830_12_gram62_run0_eq

private def box23830_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram62_run0 0 0 0 5 (197849766060296) false).map Grid.toRows)
private def box23830_12_gram62_left : Option (Grid 12) := box23830_12_gram62_leftRows.map Grid.ofRows
private theorem box23830_12_gram62_left_eq : splitChild? row23830Orientation.signs box23830_12_gram62_run0 0 0 0 5 (197849766060296) false = box23830_12_gram62_left := by decide +kernel

private def box23830_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram62_run0 0 0 0 5 (197849766060296) true).map Grid.toRows)
private def box23830_12_gram62_right : Option (Grid 12) := box23830_12_gram62_rightRows.map Grid.ofRows
private theorem box23830_12_gram62_right_eq : splitChild? row23830Orientation.signs box23830_12_gram62_run0 0 0 0 5 (197849766060296) true = box23830_12_gram62_right := by decide +kernel

private def box23830_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram62_left.bind (run row23830Orientation.signs 12 0x904394b0904394b0904394b032104351b051405121505310))).map Grid.toRows)
private def box23830_12_gram63_run0 : Option (Grid 12) := box23830_12_gram63_run0Rows.map Grid.ofRows
private theorem box23830_12_gram63_run0_eq : (box23830_12_gram62_left.bind (run row23830Orientation.signs 12 0x904394b0904394b0904394b032104351b051405121505310)) = box23830_12_gram63_run0 := by decide +kernel

private theorem box23830_12_gram63_run : box23830_12_gram62_left.bind (run row23830Orientation.signs 12 0x904394b0904394b0904394b032104351b051405121505310) = box23830_12_gram63_run0 :=
  box23830_12_gram63_run0_eq

private def box23830_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram63_run0 0 0 1 11 (97381955243452) false).map Grid.toRows)
private def box23830_12_gram63_left : Option (Grid 12) := box23830_12_gram63_leftRows.map Grid.ofRows
private theorem box23830_12_gram63_left_eq : splitChild? row23830Orientation.signs box23830_12_gram63_run0 0 0 1 11 (97381955243452) false = box23830_12_gram63_left := by decide +kernel

private def box23830_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram63_run0 0 0 1 11 (97381955243452) true).map Grid.toRows)
private def box23830_12_gram63_right : Option (Grid 12) := box23830_12_gram63_rightRows.map Grid.ofRows
private theorem box23830_12_gram63_right_eq : splitChild? row23830Orientation.signs box23830_12_gram63_run0 0 0 1 11 (97381955243452) true = box23830_12_gram63_right := by decide +kernel

private def box23830_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram63_left.bind (run row23830Orientation.signs 32 0xa09660a4a094a072a960a940a27676a4a094a964a07264a774a6a296a27676a47642703264b0b69064a774a6738576a490437642753294b064b0b6906490742074a676a442539043764294b064b0b690649092403240742074a676a442539043764294b064b0b6906490324074204253904370324351405194b032407385425354b1b051))).map Grid.toRows)
private def box23830_12_gram64_run0 : Option (Grid 12) := box23830_12_gram64_run0Rows.map Grid.ofRows
private theorem box23830_12_gram64_run0_eq : (box23830_12_gram63_left.bind (run row23830Orientation.signs 32 0xa09660a4a094a072a960a940a27676a4a094a964a07264a774a6a296a27676a47642703264b0b69064a774a6738576a490437642753294b064b0b6906490742074a676a442539043764294b064b0b690649092403240742074a676a442539043764294b064b0b6906490324074204253904370324351405194b032407385425354b1b051)) = box23830_12_gram64_run0 := by decide +kernel

private def box23830_12_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram64_run0.bind (run row23830Orientation.signs 32 0xa09660a4a094a072a960a940a27676a4a094a964a07264a774a6a296a27676a47642703264b0b69064a774a6738576a490437642753294b064b0b6906490742074a676a4))).map Grid.toRows)
private def box23830_12_gram64_run32 : Option (Grid 12) := box23830_12_gram64_run32Rows.map Grid.ofRows
private theorem box23830_12_gram64_run32_eq : (box23830_12_gram64_run0.bind (run row23830Orientation.signs 32 0xa09660a4a094a072a960a940a27676a4a094a964a07264a774a6a296a27676a47642703264b0b69064a774a6738576a490437642753294b064b0b6906490742074a676a4)) = box23830_12_gram64_run32 := by decide +kernel

private def box23830_12_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram64_run32.bind (run row23830Orientation.signs 2 0xa09660a4))).map Grid.toRows)
private def box23830_12_gram64_run64 : Option (Grid 12) := box23830_12_gram64_run64Rows.map Grid.ofRows
private theorem box23830_12_gram64_run64_eq : (box23830_12_gram64_run32.bind (run row23830Orientation.signs 2 0xa09660a4)) = box23830_12_gram64_run64 := by decide +kernel

private theorem box23830_12_gram64_run : box23830_12_gram63_left.bind (run row23830Orientation.signs 66 0xa09660a4a094a072a960a940a27676a4a094a964a07264a774a6a296a27676a47642703264b0b69064a774a6738576a490437642753294b064b0b6906490742074a676a442539043764294b064b0b690649092403240742074a676a442539043764294b064b0b6906490324074204253904370324351405194b032407385425354b1b051) = box23830_12_gram64_run64 :=
  run_from_eq row23830Orientation.signs 32 34 0xa09660a4a094a072a960a940a27676a4a094a964a07264a774a6a296a27676a47642703264b0b69064a774a6738576a490437642753294b064b0b6906490742074a676a442539043764294b064b0b690649092403240742074a676a442539043764294b064b0b6906490324074204253904370324351405194b032407385425354b1b051 box23830_12_gram64_run0_eq (run_from_eq row23830Orientation.signs 32 2 0xa09660a4a094a072a960a940a27676a4a094a964a07264a774a6a296a27676a47642703264b0b69064a774a6738576a490437642753294b064b0b6906490742074a676a4 box23830_12_gram64_run32_eq (box23830_12_gram64_run64_eq))

def box23830_12_gram64 : Tree 12 := .close 66 0xa09660a4a094a072a960a940a27676a4a094a964a07264a774a6a296a27676a47642703264b0b69064a774a6738576a490437642753294b064b0b6906490742074a676a442539043764294b064b0b690649092403240742074a676a442539043764294b064b0b6906490324074204253904370324351405194b032407385425354b1b051
private theorem box23830_12_gram64_checked : box23830_12_gram64.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram63_left = true :=
  Tree.checkToFrom_close_eq box23830_12_gram64_run (by decide +kernel)

private def box23830_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram63_right.bind (run row23830Orientation.signs 32 0xa1b4a072ba40a296a964a164a243a372a07264b061b0b6909240a296a2439043a37294b0a243a37264909240324073854253a2439043a3727532703294b03240ba94a394425390434351405194b0738554b1b051))).map Grid.toRows)
private def box23830_12_gram65_run0 : Option (Grid 12) := box23830_12_gram65_run0Rows.map Grid.ofRows
private theorem box23830_12_gram65_run0_eq : (box23830_12_gram63_right.bind (run row23830Orientation.signs 32 0xa1b4a072ba40a296a964a164a243a372a07264b061b0b6909240a296a2439043a37294b0a243a37264909240324073854253a2439043a3727532703294b03240ba94a394425390434351405194b0738554b1b051)) = box23830_12_gram65_run0 := by decide +kernel

private def box23830_12_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram65_run0.bind (run row23830Orientation.signs 10 0xa1b4a072ba40a296a964a164a243a372a07264b0))).map Grid.toRows)
private def box23830_12_gram65_run32 : Option (Grid 12) := box23830_12_gram65_run32Rows.map Grid.ofRows
private theorem box23830_12_gram65_run32_eq : (box23830_12_gram65_run0.bind (run row23830Orientation.signs 10 0xa1b4a072ba40a296a964a164a243a372a07264b0)) = box23830_12_gram65_run32 := by decide +kernel

private theorem box23830_12_gram65_run : box23830_12_gram63_right.bind (run row23830Orientation.signs 42 0xa1b4a072ba40a296a964a164a243a372a07264b061b0b6909240a296a2439043a37294b0a243a37264909240324073854253a2439043a3727532703294b03240ba94a394425390434351405194b0738554b1b051) = box23830_12_gram65_run32 :=
  run_from_eq row23830Orientation.signs 32 10 0xa1b4a072ba40a296a964a164a243a372a07264b061b0b6909240a296a2439043a37294b0a243a37264909240324073854253a2439043a3727532703294b03240ba94a394425390434351405194b0738554b1b051 box23830_12_gram65_run0_eq (box23830_12_gram65_run32_eq)

private def box23830_12_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram65_run32 0 0 0 5 (192479374126124) false).map Grid.toRows)
private def box23830_12_gram65_left : Option (Grid 12) := box23830_12_gram65_leftRows.map Grid.ofRows
private theorem box23830_12_gram65_left_eq : splitChild? row23830Orientation.signs box23830_12_gram65_run32 0 0 0 5 (192479374126124) false = box23830_12_gram65_left := by decide +kernel

private def box23830_12_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram65_run32 0 0 0 5 (192479374126124) true).map Grid.toRows)
private def box23830_12_gram65_right : Option (Grid 12) := box23830_12_gram65_rightRows.map Grid.ofRows
private theorem box23830_12_gram65_right_eq : splitChild? row23830Orientation.signs box23830_12_gram65_run32 0 0 0 5 (192479374126124) true = box23830_12_gram65_right := by decide +kernel

private def box23830_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram65_left.bind (run row23830Orientation.signs 32 0xa094a964a072a2b194b064b0b690ba60ba4064a774a6a29676a4a1649043a0727642a0b194b064b0b6906490ba40924074204253a24390434351b251b051405121505310))).map Grid.toRows)
private def box23830_12_gram66_run0 : Option (Grid 12) := box23830_12_gram66_run0Rows.map Grid.ofRows
private theorem box23830_12_gram66_run0_eq : (box23830_12_gram65_left.bind (run row23830Orientation.signs 32 0xa094a964a072a2b194b064b0b690ba60ba4064a774a6a29676a4a1649043a0727642a0b194b064b0b6906490ba40924074204253a24390434351b251b051405121505310)) = box23830_12_gram66_run0 := by decide +kernel

private def box23830_12_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram66_run0.bind (run row23830Orientation.signs 2 0xa094a964))).map Grid.toRows)
private def box23830_12_gram66_run32 : Option (Grid 12) := box23830_12_gram66_run32Rows.map Grid.ofRows
private theorem box23830_12_gram66_run32_eq : (box23830_12_gram66_run0.bind (run row23830Orientation.signs 2 0xa094a964)) = box23830_12_gram66_run32 := by decide +kernel

private theorem box23830_12_gram66_run : box23830_12_gram65_left.bind (run row23830Orientation.signs 34 0xa094a964a072a2b194b064b0b690ba60ba4064a774a6a29676a4a1649043a0727642a0b194b064b0b6906490ba40924074204253a24390434351b251b051405121505310) = box23830_12_gram66_run32 :=
  run_from_eq row23830Orientation.signs 32 2 0xa094a964a072a2b194b064b0b690ba60ba4064a774a6a29676a4a1649043a0727642a0b194b064b0b6906490ba40924074204253a24390434351b251b051405121505310 box23830_12_gram66_run0_eq (box23830_12_gram66_run32_eq)

def box23830_12_gram66 : Tree 12 := .close 34 0xa094a964a072a2b194b064b0b690ba60ba4064a774a6a29676a4a1649043a0727642a0b194b064b0b6906490ba40924074204253a24390434351b251b051405121505310
private theorem box23830_12_gram66_checked : box23830_12_gram66.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram65_left = true :=
  Tree.checkToFrom_close_eq box23830_12_gram66_run (by decide +kernel)

private def box23830_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram65_right.bind (run row23830Orientation.signs 32 0xa06464a3a372a07263426042a271a23164b0b690634071ba73b864a774a6a296a375a5b4a1b4b7a476a4a3949043764294b064b0b6906490ba60a960ba409240b72074207120321042539043a0b1b3514351b251b05140512150ba405310))).map Grid.toRows)
private def box23830_12_gram67_run0 : Option (Grid 12) := box23830_12_gram67_run0Rows.map Grid.ofRows
private theorem box23830_12_gram67_run0_eq : (box23830_12_gram65_right.bind (run row23830Orientation.signs 32 0xa06464a3a372a07263426042a271a23164b0b690634071ba73b864a774a6a296a375a5b4a1b4b7a476a4a3949043764294b064b0b6906490ba60a960ba409240b72074207120321042539043a0b1b3514351b251b05140512150ba405310)) = box23830_12_gram67_run0 := by decide +kernel

private def box23830_12_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram67_run0.bind (run row23830Orientation.signs 15 0xa06464a3a372a07263426042a271a23164b0b690634071ba73b864a774a6))).map Grid.toRows)
private def box23830_12_gram67_run32 : Option (Grid 12) := box23830_12_gram67_run32Rows.map Grid.ofRows
private theorem box23830_12_gram67_run32_eq : (box23830_12_gram67_run0.bind (run row23830Orientation.signs 15 0xa06464a3a372a07263426042a271a23164b0b690634071ba73b864a774a6)) = box23830_12_gram67_run32 := by decide +kernel

private theorem box23830_12_gram67_run : box23830_12_gram65_right.bind (run row23830Orientation.signs 47 0xa06464a3a372a07263426042a271a23164b0b690634071ba73b864a774a6a296a375a5b4a1b4b7a476a4a3949043764294b064b0b6906490ba60a960ba409240b72074207120321042539043a0b1b3514351b251b05140512150ba405310) = box23830_12_gram67_run32 :=
  run_from_eq row23830Orientation.signs 32 15 0xa06464a3a372a07263426042a271a23164b0b690634071ba73b864a774a6a296a375a5b4a1b4b7a476a4a3949043764294b064b0b6906490ba60a960ba409240b72074207120321042539043a0b1b3514351b251b05140512150ba405310 box23830_12_gram67_run0_eq (box23830_12_gram67_run32_eq)

def box23830_12_gram67 : Tree 12 := .close 47 0xa06464a3a372a07263426042a271a23164b0b690634071ba73b864a774a6a296a375a5b4a1b4b7a476a4a3949043764294b064b0b6906490ba60a960ba409240b72074207120321042539043a0b1b3514351b251b05140512150ba405310
private theorem box23830_12_gram67_checked : box23830_12_gram67.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram65_right = true :=
  Tree.checkToFrom_close_eq box23830_12_gram67_run (by decide +kernel)

def box23830_12_gram65 : Tree 12 := .split 42 0xa1b4a072ba40a296a964a164a243a372a07264b061b0b6909240a296a2439043a37294b0a243a37264909240324073854253a2439043a3727532703294b03240ba94a394425390434351405194b0738554b1b051 0 5 (192479374126124) box23830_12_gram66 box23830_12_gram67
private theorem box23830_12_gram65_checked : box23830_12_gram65.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram63_right = true :=
  Tree.checkToFrom_split_eq box23830_12_gram65_run box23830_12_gram65_left_eq box23830_12_gram65_right_eq box23830_12_gram66_checked box23830_12_gram67_checked

def box23830_12_gram63 : Tree 12 := .split 12 0x904394b0904394b0904394b032104351b051405121505310 1 11 (97381955243452) box23830_12_gram64 box23830_12_gram65
private theorem box23830_12_gram63_checked : box23830_12_gram63.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram62_left = true :=
  Tree.checkToFrom_split_eq box23830_12_gram63_run box23830_12_gram63_left_eq box23830_12_gram63_right_eq box23830_12_gram64_checked box23830_12_gram65_checked

private def box23830_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram62_right.bind (run row23830Orientation.signs 9 0x3240a3944253904394b04351b05140515310))).map Grid.toRows)
private def box23830_12_gram68_run0 : Option (Grid 12) := box23830_12_gram68_run0Rows.map Grid.ofRows
private theorem box23830_12_gram68_run0_eq : (box23830_12_gram62_right.bind (run row23830Orientation.signs 9 0x3240a3944253904394b04351b05140515310)) = box23830_12_gram68_run0 := by decide +kernel

private theorem box23830_12_gram68_run : box23830_12_gram62_right.bind (run row23830Orientation.signs 9 0x3240a3944253904394b04351b05140515310) = box23830_12_gram68_run0 :=
  box23830_12_gram68_run0_eq

private def box23830_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram68_run0 0 0 1 11 (97381955243452) false).map Grid.toRows)
private def box23830_12_gram68_left : Option (Grid 12) := box23830_12_gram68_leftRows.map Grid.ofRows
private theorem box23830_12_gram68_left_eq : splitChild? row23830Orientation.signs box23830_12_gram68_run0 0 0 1 11 (97381955243452) false = box23830_12_gram68_left := by decide +kernel

private def box23830_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram68_run0 0 0 1 11 (97381955243452) true).map Grid.toRows)
private def box23830_12_gram68_right : Option (Grid 12) := box23830_12_gram68_rightRows.map Grid.ofRows
private theorem box23830_12_gram68_right_eq : splitChild? row23830Orientation.signs box23830_12_gram68_run0 0 0 1 11 (97381955243452) true = box23830_12_gram68_right := by decide +kernel

private def box23830_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram68_left.bind (run row23830Orientation.signs 32 0x74a676a474a676a474a6764264b061b0b69064907420712076a442532153904394b064b0b690649032407420904394b04253904370324351405194b0738554b1b051))).map Grid.toRows)
private def box23830_12_gram69_run0 : Option (Grid 12) := box23830_12_gram69_run0Rows.map Grid.ofRows
private theorem box23830_12_gram69_run0_eq : (box23830_12_gram68_left.bind (run row23830Orientation.signs 32 0x74a676a474a676a474a6764264b061b0b69064907420712076a442532153904394b064b0b690649032407420904394b04253904370324351405194b0738554b1b051)) = box23830_12_gram69_run0 := by decide +kernel

private def box23830_12_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram69_run0.bind (run row23830Orientation.signs 1 0x74a6))).map Grid.toRows)
private def box23830_12_gram69_run32 : Option (Grid 12) := box23830_12_gram69_run32Rows.map Grid.ofRows
private theorem box23830_12_gram69_run32_eq : (box23830_12_gram69_run0.bind (run row23830Orientation.signs 1 0x74a6)) = box23830_12_gram69_run32 := by decide +kernel

private theorem box23830_12_gram69_run : box23830_12_gram68_left.bind (run row23830Orientation.signs 33 0x74a676a474a676a474a6764264b061b0b69064907420712076a442532153904394b064b0b690649032407420904394b04253904370324351405194b0738554b1b051) = box23830_12_gram69_run32 :=
  run_from_eq row23830Orientation.signs 32 1 0x74a676a474a676a474a6764264b061b0b69064907420712076a442532153904394b064b0b690649032407420904394b04253904370324351405194b0738554b1b051 box23830_12_gram69_run0_eq (box23830_12_gram69_run32_eq)

private def box23830_12_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram69_run32 0 0 0 5 (203220157994468) false).map Grid.toRows)
private def box23830_12_gram69_left : Option (Grid 12) := box23830_12_gram69_leftRows.map Grid.ofRows
private theorem box23830_12_gram69_left_eq : splitChild? row23830Orientation.signs box23830_12_gram69_run32 0 0 0 5 (203220157994468) false = box23830_12_gram69_left := by decide +kernel

private def box23830_12_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram69_run32 0 0 0 5 (203220157994468) true).map Grid.toRows)
private def box23830_12_gram69_right : Option (Grid 12) := box23830_12_gram69_rightRows.map Grid.ofRows
private theorem box23830_12_gram69_right_eq : splitChild? row23830Orientation.signs box23830_12_gram69_run32 0 0 0 5 (203220157994468) true = box23830_12_gram69_right := by decide +kernel

private def box23830_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram69_left.bind (run row23830Orientation.signs 32 0xb37673856375b76576a473a4a3946394a964b76294b064b0b69064a774a676a49043764285b194b064b0b6906490742042538153904365b2b3514351b251b051405121505310))).map Grid.toRows)
private def box23830_12_gram70_run0 : Option (Grid 12) := box23830_12_gram70_run0Rows.map Grid.ofRows
private theorem box23830_12_gram70_run0_eq : (box23830_12_gram69_left.bind (run row23830Orientation.signs 32 0xb37673856375b76576a473a4a3946394a964b76294b064b0b69064a774a676a49043764285b194b064b0b6906490742042538153904365b2b3514351b251b051405121505310)) = box23830_12_gram70_run0 := by decide +kernel

private def box23830_12_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram70_run0.bind (run row23830Orientation.signs 3 0xb37673856375))).map Grid.toRows)
private def box23830_12_gram70_run32 : Option (Grid 12) := box23830_12_gram70_run32Rows.map Grid.ofRows
private theorem box23830_12_gram70_run32_eq : (box23830_12_gram70_run0.bind (run row23830Orientation.signs 3 0xb37673856375)) = box23830_12_gram70_run32 := by decide +kernel

private theorem box23830_12_gram70_run : box23830_12_gram69_left.bind (run row23830Orientation.signs 35 0xb37673856375b76576a473a4a3946394a964b76294b064b0b69064a774a676a49043764285b194b064b0b6906490742042538153904365b2b3514351b251b051405121505310) = box23830_12_gram70_run32 :=
  run_from_eq row23830Orientation.signs 32 3 0xb37673856375b76576a473a4a3946394a964b76294b064b0b69064a774a676a49043764285b194b064b0b6906490742042538153904365b2b3514351b251b051405121505310 box23830_12_gram70_run0_eq (box23830_12_gram70_run32_eq)

def box23830_12_gram70 : Tree 12 := .close 35 0xb37673856375b76576a473a4a3946394a964b76294b064b0b69064a774a676a49043764285b194b064b0b6906490742042538153904365b2b3514351b251b051405121505310
private theorem box23830_12_gram70_checked : box23830_12_gram70.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram69_left = true :=
  Tree.checkToFrom_close_eq box23830_12_gram70_run (by decide +kernel)

private def box23830_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram69_right.bind (run row23830Orientation.signs 32 0x608770868076867580b476a460a4a0947094a964974365b26572a0729762764285b194b0649092408430742086b964a774a6a296738580b476a442538153a243924390437642753285b1a34194b064b0b690649032408430742074a676a4a16498b380b3425381538053904361727132b3514351b251b051405121505310))).map Grid.toRows)
private def box23830_12_gram71_run0 : Option (Grid 12) := box23830_12_gram71_run0Rows.map Grid.ofRows
private theorem box23830_12_gram71_run0_eq : (box23830_12_gram69_right.bind (run row23830Orientation.signs 32 0x608770868076867580b476a460a4a0947094a964974365b26572a0729762764285b194b0649092408430742086b964a774a6a296738580b476a442538153a243924390437642753285b1a34194b064b0b690649032408430742074a676a4a16498b380b3425381538053904361727132b3514351b251b051405121505310)) = box23830_12_gram71_run0 := by decide +kernel

private def box23830_12_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram71_run0.bind (run row23830Orientation.signs 31 0x608770868076867580b476a460a4a0947094a964974365b26572a0729762764285b194b0649092408430742086b964a774a6a296738580b476a442538153))).map Grid.toRows)
private def box23830_12_gram71_run32 : Option (Grid 12) := box23830_12_gram71_run32Rows.map Grid.ofRows
private theorem box23830_12_gram71_run32_eq : (box23830_12_gram71_run0.bind (run row23830Orientation.signs 31 0x608770868076867580b476a460a4a0947094a964974365b26572a0729762764285b194b0649092408430742086b964a774a6a296738580b476a442538153)) = box23830_12_gram71_run32 := by decide +kernel

private theorem box23830_12_gram71_run : box23830_12_gram69_right.bind (run row23830Orientation.signs 63 0x608770868076867580b476a460a4a0947094a964974365b26572a0729762764285b194b0649092408430742086b964a774a6a296738580b476a442538153a243924390437642753285b1a34194b064b0b690649032408430742074a676a4a16498b380b3425381538053904361727132b3514351b251b051405121505310) = box23830_12_gram71_run32 :=
  run_from_eq row23830Orientation.signs 32 31 0x608770868076867580b476a460a4a0947094a964974365b26572a0729762764285b194b0649092408430742086b964a774a6a296738580b476a442538153a243924390437642753285b1a34194b064b0b690649032408430742074a676a4a16498b380b3425381538053904361727132b3514351b251b051405121505310 box23830_12_gram71_run0_eq (box23830_12_gram71_run32_eq)

def box23830_12_gram71 : Tree 12 := .close 63 0x608770868076867580b476a460a4a0947094a964974365b26572a0729762764285b194b0649092408430742086b964a774a6a296738580b476a442538153a243924390437642753285b1a34194b064b0b690649032408430742074a676a4a16498b380b3425381538053904361727132b3514351b251b051405121505310
private theorem box23830_12_gram71_checked : box23830_12_gram71.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram69_right = true :=
  Tree.checkToFrom_close_eq box23830_12_gram71_run (by decide +kernel)

def box23830_12_gram69 : Tree 12 := .split 33 0x74a676a474a676a474a6764264b061b0b69064907420712076a442532153904394b064b0b690649032407420904394b04253904370324351405194b0738554b1b051 0 5 (203220157994468) box23830_12_gram70 box23830_12_gram71
private theorem box23830_12_gram69_checked : box23830_12_gram69.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram68_left = true :=
  Tree.checkToFrom_split_eq box23830_12_gram69_run box23830_12_gram69_left_eq box23830_12_gram69_right_eq box23830_12_gram70_checked box23830_12_gram71_checked

private def box23830_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram68_right.bind (run row23830Orientation.signs 32 0xa573a54373b873a5a375a5b4b7a4a394ba60a960a094a960ba40a0b1ba40a1b4a964a164a072703264b061b0b6906490ba407420a296a243a372a07292403240a2967385ba944253a2439043a3727532703294b09240324073854253a2439043a372753294b032404253a2439043a3724351405194b032407385425385b154b1b351b051))).map Grid.toRows)
private def box23830_12_gram72_run0 : Option (Grid 12) := box23830_12_gram72_run0Rows.map Grid.ofRows
private theorem box23830_12_gram72_run0_eq : (box23830_12_gram68_right.bind (run row23830Orientation.signs 32 0xa573a54373b873a5a375a5b4b7a4a394ba60a960a094a960ba40a0b1ba40a1b4a964a164a072703264b061b0b6906490ba407420a296a243a372a07292403240a2967385ba944253a2439043a3727532703294b09240324073854253a2439043a372753294b032404253a2439043a3724351405194b032407385425385b154b1b351b051)) = box23830_12_gram72_run0 := by decide +kernel

private def box23830_12_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram72_run0.bind (run row23830Orientation.signs 32 0xa573a54373b873a5a375a5b4b7a4a394ba60a960a094a960ba40a0b1ba40a1b4a964a164a072703264b061b0b6906490ba407420a296a243a372a07292403240a2967385))).map Grid.toRows)
private def box23830_12_gram72_run32 : Option (Grid 12) := box23830_12_gram72_run32Rows.map Grid.ofRows
private theorem box23830_12_gram72_run32_eq : (box23830_12_gram72_run0.bind (run row23830Orientation.signs 32 0xa573a54373b873a5a375a5b4b7a4a394ba60a960a094a960ba40a0b1ba40a1b4a964a164a072703264b061b0b6906490ba407420a296a243a372a07292403240a2967385)) = box23830_12_gram72_run32 := by decide +kernel

private def box23830_12_gram72_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram72_run32.bind (run row23830Orientation.signs 2 0xa573a543))).map Grid.toRows)
private def box23830_12_gram72_run64 : Option (Grid 12) := box23830_12_gram72_run64Rows.map Grid.ofRows
private theorem box23830_12_gram72_run64_eq : (box23830_12_gram72_run32.bind (run row23830Orientation.signs 2 0xa573a543)) = box23830_12_gram72_run64 := by decide +kernel

private theorem box23830_12_gram72_run : box23830_12_gram68_right.bind (run row23830Orientation.signs 66 0xa573a54373b873a5a375a5b4b7a4a394ba60a960a094a960ba40a0b1ba40a1b4a964a164a072703264b061b0b6906490ba407420a296a243a372a07292403240a2967385ba944253a2439043a3727532703294b09240324073854253a2439043a372753294b032404253a2439043a3724351405194b032407385425385b154b1b351b051) = box23830_12_gram72_run64 :=
  run_from_eq row23830Orientation.signs 32 34 0xa573a54373b873a5a375a5b4b7a4a394ba60a960a094a960ba40a0b1ba40a1b4a964a164a072703264b061b0b6906490ba407420a296a243a372a07292403240a2967385ba944253a2439043a3727532703294b09240324073854253a2439043a372753294b032404253a2439043a3724351405194b032407385425385b154b1b351b051 box23830_12_gram72_run0_eq (run_from_eq row23830Orientation.signs 32 2 0xa573a54373b873a5a375a5b4b7a4a394ba60a960a094a960ba40a0b1ba40a1b4a964a164a072703264b061b0b6906490ba407420a296a243a372a07292403240a2967385 box23830_12_gram72_run32_eq (box23830_12_gram72_run64_eq))

def box23830_12_gram72 : Tree 12 := .close 66 0xa573a54373b873a5a375a5b4b7a4a394ba60a960a094a960ba40a0b1ba40a1b4a964a164a072703264b061b0b6906490ba407420a296a243a372a07292403240a2967385ba944253a2439043a3727532703294b09240324073854253a2439043a372753294b032404253a2439043a3724351405194b032407385425385b154b1b351b051
private theorem box23830_12_gram72_checked : box23830_12_gram72.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram68_right = true :=
  Tree.checkToFrom_close_eq box23830_12_gram72_run (by decide +kernel)

def box23830_12_gram68 : Tree 12 := .split 9 0x3240a3944253904394b04351b05140515310 1 11 (97381955243452) box23830_12_gram69 box23830_12_gram72
private theorem box23830_12_gram68_checked : box23830_12_gram68.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram62_right = true :=
  Tree.checkToFrom_split_eq box23830_12_gram68_run box23830_12_gram68_left_eq box23830_12_gram68_right_eq box23830_12_gram69_checked box23830_12_gram72_checked

def box23830_12_gram62 : Tree 12 := .split 1 0x54b1 0 5 (197849766060296) box23830_12_gram63 box23830_12_gram68
private theorem box23830_12_gram62_checked : box23830_12_gram62.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram61_left = true :=
  Tree.checkToFrom_split_eq box23830_12_gram62_run box23830_12_gram62_left_eq box23830_12_gram62_right_eq box23830_12_gram63_checked box23830_12_gram68_checked

private def box23830_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram61_right.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_12_gram73_run0 : Option (Grid 12) := box23830_12_gram73_run0Rows.map Grid.ofRows
private theorem box23830_12_gram73_run0_eq : (box23830_12_gram61_right.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_12_gram73_run0 := by decide +kernel

private theorem box23830_12_gram73_run : box23830_12_gram61_right.bind (run row23830Orientation.signs 1 0x54b1) = box23830_12_gram73_run0 :=
  box23830_12_gram73_run0_eq

private def box23830_12_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram73_run0 0 0 0 5 (197849766060296) false).map Grid.toRows)
private def box23830_12_gram73_left : Option (Grid 12) := box23830_12_gram73_leftRows.map Grid.ofRows
private theorem box23830_12_gram73_left_eq : splitChild? row23830Orientation.signs box23830_12_gram73_run0 0 0 0 5 (197849766060296) false = box23830_12_gram73_left := by decide +kernel

private def box23830_12_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram73_run0 0 0 0 5 (197849766060296) true).map Grid.toRows)
private def box23830_12_gram73_right : Option (Grid 12) := box23830_12_gram73_rightRows.map Grid.ofRows
private theorem box23830_12_gram73_right_eq : splitChild? row23830Orientation.signs box23830_12_gram73_run0 0 0 0 5 (197849766060296) true = box23830_12_gram73_right := by decide +kernel

private def box23830_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram73_left.bind (run row23830Orientation.signs 10 0xa243a37232107385a39442534351405121505310))).map Grid.toRows)
private def box23830_12_gram74_run0 : Option (Grid 12) := box23830_12_gram74_run0Rows.map Grid.ofRows
private theorem box23830_12_gram74_run0_eq : (box23830_12_gram73_left.bind (run row23830Orientation.signs 10 0xa243a37232107385a39442534351405121505310)) = box23830_12_gram74_run0 := by decide +kernel

private theorem box23830_12_gram74_run : box23830_12_gram73_left.bind (run row23830Orientation.signs 10 0xa243a37232107385a39442534351405121505310) = box23830_12_gram74_run0 :=
  box23830_12_gram74_run0_eq

private def box23830_12_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram74_run0 0 0 1 11 (108273308129452) false).map Grid.toRows)
private def box23830_12_gram74_left : Option (Grid 12) := box23830_12_gram74_leftRows.map Grid.ofRows
private theorem box23830_12_gram74_left_eq : splitChild? row23830Orientation.signs box23830_12_gram74_run0 0 0 1 11 (108273308129452) false = box23830_12_gram74_left := by decide +kernel

private def box23830_12_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram74_run0 0 0 1 11 (108273308129452) true).map Grid.toRows)
private def box23830_12_gram74_right : Option (Grid 12) := box23830_12_gram74_rightRows.map Grid.ofRows
private theorem box23830_12_gram74_right_eq : splitChild? row23830Orientation.signs box23830_12_gram74_run0 0 0 1 11 (108273308129452) true = box23830_12_gram74_right := by decide +kernel

private def box23830_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram74_left.bind (run row23830Orientation.signs 32 0xa064a072604264b064a0b690a24060a4a094a072a2b1ba60a960ba40a1b4a0b4ba60a0b1ba40b240a1b4a964a164a07264b061b0b6906490ba40a2439043a372a072703294b032404253a2439043a37294b03240ba944253a2439043a3724351405194b03240425354b1b051))).map Grid.toRows)
private def box23830_12_gram75_run0 : Option (Grid 12) := box23830_12_gram75_run0Rows.map Grid.ofRows
private theorem box23830_12_gram75_run0_eq : (box23830_12_gram74_left.bind (run row23830Orientation.signs 32 0xa064a072604264b064a0b690a24060a4a094a072a2b1ba60a960ba40a1b4a0b4ba60a0b1ba40b240a1b4a964a164a07264b061b0b6906490ba40a2439043a372a072703294b032404253a2439043a37294b03240ba944253a2439043a3724351405194b03240425354b1b051)) = box23830_12_gram75_run0 := by decide +kernel

private def box23830_12_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram75_run0.bind (run row23830Orientation.signs 22 0xa064a072604264b064a0b690a24060a4a094a072a2b1ba60a960ba40a1b4a0b4ba60a0b1ba40b240a1b4a964))).map Grid.toRows)
private def box23830_12_gram75_run32 : Option (Grid 12) := box23830_12_gram75_run32Rows.map Grid.ofRows
private theorem box23830_12_gram75_run32_eq : (box23830_12_gram75_run0.bind (run row23830Orientation.signs 22 0xa064a072604264b064a0b690a24060a4a094a072a2b1ba60a960ba40a1b4a0b4ba60a0b1ba40b240a1b4a964)) = box23830_12_gram75_run32 := by decide +kernel

private theorem box23830_12_gram75_run : box23830_12_gram74_left.bind (run row23830Orientation.signs 54 0xa064a072604264b064a0b690a24060a4a094a072a2b1ba60a960ba40a1b4a0b4ba60a0b1ba40b240a1b4a964a164a07264b061b0b6906490ba40a2439043a372a072703294b032404253a2439043a37294b03240ba944253a2439043a3724351405194b03240425354b1b051) = box23830_12_gram75_run32 :=
  run_from_eq row23830Orientation.signs 32 22 0xa064a072604264b064a0b690a24060a4a094a072a2b1ba60a960ba40a1b4a0b4ba60a0b1ba40b240a1b4a964a164a07264b061b0b6906490ba40a2439043a372a072703294b032404253a2439043a37294b03240ba944253a2439043a3724351405194b03240425354b1b051 box23830_12_gram75_run0_eq (box23830_12_gram75_run32_eq)

def box23830_12_gram75 : Tree 12 := .close 54 0xa064a072604264b064a0b690a24060a4a094a072a2b1ba60a960ba40a1b4a0b4ba60a0b1ba40b240a1b4a964a164a07264b061b0b6906490ba40a2439043a372a072703294b032404253a2439043a37294b03240ba944253a2439043a3724351405194b03240425354b1b051
private theorem box23830_12_gram75_checked : box23830_12_gram75.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram74_left = true :=
  Tree.checkToFrom_close_eq box23830_12_gram75_run (by decide +kernel)

private def box23830_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram74_right.bind (run row23830Orientation.signs 32 0x40a6a09660a4a094a964a07264a0a940a296a072a0b164b0b690a940a296a1b4a072ba40a9409240a2439043a372a072703294b04253a2439043a37294b03240ba944253a24390434351405194b0425354b1b051))).map Grid.toRows)
private def box23830_12_gram76_run0 : Option (Grid 12) := box23830_12_gram76_run0Rows.map Grid.ofRows
private theorem box23830_12_gram76_run0_eq : (box23830_12_gram74_right.bind (run row23830Orientation.signs 32 0x40a6a09660a4a094a964a07264a0a940a296a072a0b164b0b690a940a296a1b4a072ba40a9409240a2439043a372a072703294b04253a2439043a37294b03240ba944253a24390434351405194b0425354b1b051)) = box23830_12_gram76_run0 := by decide +kernel

private def box23830_12_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram76_run0.bind (run row23830Orientation.signs 10 0x40a6a09660a4a094a964a07264a0a940a296a072))).map Grid.toRows)
private def box23830_12_gram76_run32 : Option (Grid 12) := box23830_12_gram76_run32Rows.map Grid.ofRows
private theorem box23830_12_gram76_run32_eq : (box23830_12_gram76_run0.bind (run row23830Orientation.signs 10 0x40a6a09660a4a094a964a07264a0a940a296a072)) = box23830_12_gram76_run32 := by decide +kernel

private theorem box23830_12_gram76_run : box23830_12_gram74_right.bind (run row23830Orientation.signs 42 0x40a6a09660a4a094a964a07264a0a940a296a072a0b164b0b690a940a296a1b4a072ba40a9409240a2439043a372a072703294b04253a2439043a37294b03240ba944253a24390434351405194b0425354b1b051) = box23830_12_gram76_run32 :=
  run_from_eq row23830Orientation.signs 32 10 0x40a6a09660a4a094a964a07264a0a940a296a072a0b164b0b690a940a296a1b4a072ba40a9409240a2439043a372a072703294b04253a2439043a37294b03240ba944253a24390434351405194b0425354b1b051 box23830_12_gram76_run0_eq (box23830_12_gram76_run32_eq)

def box23830_12_gram76 : Tree 12 := .close 42 0x40a6a09660a4a094a964a07264a0a940a296a072a0b164b0b690a940a296a1b4a072ba40a9409240a2439043a372a072703294b04253a2439043a37294b03240ba944253a24390434351405194b0425354b1b051
private theorem box23830_12_gram76_checked : box23830_12_gram76.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram74_right = true :=
  Tree.checkToFrom_close_eq box23830_12_gram76_run (by decide +kernel)

def box23830_12_gram74 : Tree 12 := .split 10 0xa243a37232107385a39442534351405121505310 1 11 (108273308129452) box23830_12_gram75 box23830_12_gram76
private theorem box23830_12_gram74_checked : box23830_12_gram74.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram73_left = true :=
  Tree.checkToFrom_split_eq box23830_12_gram74_run box23830_12_gram74_left_eq box23830_12_gram74_right_eq box23830_12_gram75_checked box23830_12_gram76_checked

private def box23830_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram73_right.bind (run row23830Orientation.signs 11 0xa243a37232407385a39498b34253b351435140515310))).map Grid.toRows)
private def box23830_12_gram77_run0 : Option (Grid 12) := box23830_12_gram77_run0Rows.map Grid.ofRows
private theorem box23830_12_gram77_run0_eq : (box23830_12_gram73_right.bind (run row23830Orientation.signs 11 0xa243a37232407385a39498b34253b351435140515310)) = box23830_12_gram77_run0 := by decide +kernel

private theorem box23830_12_gram77_run : box23830_12_gram73_right.bind (run row23830Orientation.signs 11 0xa243a37232407385a39498b34253b351435140515310) = box23830_12_gram77_run0 :=
  box23830_12_gram77_run0_eq

private def box23830_12_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram77_run0 0 0 1 11 (108273308129452) false).map Grid.toRows)
private def box23830_12_gram77_left : Option (Grid 12) := box23830_12_gram77_leftRows.map Grid.ofRows
private theorem box23830_12_gram77_left_eq : splitChild? row23830Orientation.signs box23830_12_gram77_run0 0 0 1 11 (108273308129452) false = box23830_12_gram77_left := by decide +kernel

private def box23830_12_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram77_run0 0 0 1 11 (108273308129452) true).map Grid.toRows)
private def box23830_12_gram77_right : Option (Grid 12) := box23830_12_gram77_rightRows.map Grid.ofRows
private theorem box23830_12_gram77_right_eq : splitChild? row23830Orientation.signs box23830_12_gram77_run0 0 0 1 11 (108273308129452) true = box23830_12_gram77_right := by decide +kernel

private def box23830_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram77_left.bind (run row23830Orientation.signs 32 0x9430431090a640a6a09660a4a094a07264b0b6a064a0b690a960ba40a240a296a294a094a960a9409240a072a0b194b0ba40a1b4a1644253a2439043a372a072703294b064b061b0b6906490ba4032407385ba944253a2439043a372a0727532703294b0324073854253a2439043a37275324351405194b0324090834253805385b154b1b051))).map Grid.toRows)
private def box23830_12_gram78_run0 : Option (Grid 12) := box23830_12_gram78_run0Rows.map Grid.ofRows
private theorem box23830_12_gram78_run0_eq : (box23830_12_gram77_left.bind (run row23830Orientation.signs 32 0x9430431090a640a6a09660a4a094a07264b0b6a064a0b690a960ba40a240a296a294a094a960a9409240a072a0b194b0ba40a1b4a1644253a2439043a372a072703294b064b061b0b6906490ba4032407385ba944253a2439043a372a0727532703294b0324073854253a2439043a37275324351405194b0324090834253805385b154b1b051)) = box23830_12_gram78_run0 := by decide +kernel

private def box23830_12_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram78_run0.bind (run row23830Orientation.signs 32 0x9430431090a640a6a09660a4a094a07264b0b6a064a0b690a960ba40a240a296a294a094a960a9409240a072a0b194b0ba40a1b4a1644253a2439043a372a072703294b064b0))).map Grid.toRows)
private def box23830_12_gram78_run32 : Option (Grid 12) := box23830_12_gram78_run32Rows.map Grid.ofRows
private theorem box23830_12_gram78_run32_eq : (box23830_12_gram78_run0.bind (run row23830Orientation.signs 32 0x9430431090a640a6a09660a4a094a07264b0b6a064a0b690a960ba40a240a296a294a094a960a9409240a072a0b194b0ba40a1b4a1644253a2439043a372a072703294b064b0)) = box23830_12_gram78_run32 := by decide +kernel

private def box23830_12_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram78_run32.bind (run row23830Orientation.signs 3 0x9430431090a6))).map Grid.toRows)
private def box23830_12_gram78_run64 : Option (Grid 12) := box23830_12_gram78_run64Rows.map Grid.ofRows
private theorem box23830_12_gram78_run64_eq : (box23830_12_gram78_run32.bind (run row23830Orientation.signs 3 0x9430431090a6)) = box23830_12_gram78_run64 := by decide +kernel

private theorem box23830_12_gram78_run : box23830_12_gram77_left.bind (run row23830Orientation.signs 67 0x9430431090a640a6a09660a4a094a07264b0b6a064a0b690a960ba40a240a296a294a094a960a9409240a072a0b194b0ba40a1b4a1644253a2439043a372a072703294b064b061b0b6906490ba4032407385ba944253a2439043a372a0727532703294b0324073854253a2439043a37275324351405194b0324090834253805385b154b1b051) = box23830_12_gram78_run64 :=
  run_from_eq row23830Orientation.signs 32 35 0x9430431090a640a6a09660a4a094a07264b0b6a064a0b690a960ba40a240a296a294a094a960a9409240a072a0b194b0ba40a1b4a1644253a2439043a372a072703294b064b061b0b6906490ba4032407385ba944253a2439043a372a0727532703294b0324073854253a2439043a37275324351405194b0324090834253805385b154b1b051 box23830_12_gram78_run0_eq (run_from_eq row23830Orientation.signs 32 3 0x9430431090a640a6a09660a4a094a07264b0b6a064a0b690a960ba40a240a296a294a094a960a9409240a072a0b194b0ba40a1b4a1644253a2439043a372a072703294b064b0 box23830_12_gram78_run32_eq (box23830_12_gram78_run64_eq))

def box23830_12_gram78 : Tree 12 := .close 67 0x9430431090a640a6a09660a4a094a07264b0b6a064a0b690a960ba40a240a296a294a094a960a9409240a072a0b194b0ba40a1b4a1644253a2439043a372a072703294b064b061b0b6906490ba4032407385ba944253a2439043a372a0727532703294b0324073854253a2439043a37275324351405194b0324090834253805385b154b1b051
private theorem box23830_12_gram78_checked : box23830_12_gram78.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram77_left = true :=
  Tree.checkToFrom_close_eq box23830_12_gram78_run (by decide +kernel)

private def box23830_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram77_right.bind (run row23830Orientation.signs 32 0x60a4a094a072a960a296a0b164b0b690ba40a9409240a1b4a964a2439043a372a072703294b064b0b690ba4032404253a2439043a372a07294b03240ba944253a2439043a37270324351405194b03240425354b1b051))).map Grid.toRows)
private def box23830_12_gram79_run0 : Option (Grid 12) := box23830_12_gram79_run0Rows.map Grid.ofRows
private theorem box23830_12_gram79_run0_eq : (box23830_12_gram77_right.bind (run row23830Orientation.signs 32 0x60a4a094a072a960a296a0b164b0b690ba40a9409240a1b4a964a2439043a372a072703294b064b0b690ba4032404253a2439043a372a07294b03240ba944253a2439043a37270324351405194b03240425354b1b051)) = box23830_12_gram79_run0 := by decide +kernel

private def box23830_12_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram79_run0.bind (run row23830Orientation.signs 11 0x60a4a094a072a960a296a0b164b0b690ba40a9409240))).map Grid.toRows)
private def box23830_12_gram79_run32 : Option (Grid 12) := box23830_12_gram79_run32Rows.map Grid.ofRows
private theorem box23830_12_gram79_run32_eq : (box23830_12_gram79_run0.bind (run row23830Orientation.signs 11 0x60a4a094a072a960a296a0b164b0b690ba40a9409240)) = box23830_12_gram79_run32 := by decide +kernel

private theorem box23830_12_gram79_run : box23830_12_gram77_right.bind (run row23830Orientation.signs 43 0x60a4a094a072a960a296a0b164b0b690ba40a9409240a1b4a964a2439043a372a072703294b064b0b690ba4032404253a2439043a372a07294b03240ba944253a2439043a37270324351405194b03240425354b1b051) = box23830_12_gram79_run32 :=
  run_from_eq row23830Orientation.signs 32 11 0x60a4a094a072a960a296a0b164b0b690ba40a9409240a1b4a964a2439043a372a072703294b064b0b690ba4032404253a2439043a372a07294b03240ba944253a2439043a37270324351405194b03240425354b1b051 box23830_12_gram79_run0_eq (box23830_12_gram79_run32_eq)

def box23830_12_gram79 : Tree 12 := .close 43 0x60a4a094a072a960a296a0b164b0b690ba40a9409240a1b4a964a2439043a372a072703294b064b0b690ba4032404253a2439043a372a07294b03240ba944253a2439043a37270324351405194b03240425354b1b051
private theorem box23830_12_gram79_checked : box23830_12_gram79.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram77_right = true :=
  Tree.checkToFrom_close_eq box23830_12_gram79_run (by decide +kernel)

def box23830_12_gram77 : Tree 12 := .split 11 0xa243a37232407385a39498b34253b351435140515310 1 11 (108273308129452) box23830_12_gram78 box23830_12_gram79
private theorem box23830_12_gram77_checked : box23830_12_gram77.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram73_right = true :=
  Tree.checkToFrom_split_eq box23830_12_gram77_run box23830_12_gram77_left_eq box23830_12_gram77_right_eq box23830_12_gram78_checked box23830_12_gram79_checked

def box23830_12_gram73 : Tree 12 := .split 1 0x54b1 0 5 (197849766060296) box23830_12_gram74 box23830_12_gram77
private theorem box23830_12_gram73_checked : box23830_12_gram73.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram61_right = true :=
  Tree.checkToFrom_split_eq box23830_12_gram73_run box23830_12_gram73_left_eq box23830_12_gram73_right_eq box23830_12_gram74_checked box23830_12_gram77_checked

def box23830_12_gram61 : Tree 12 := .split 0 0x0 1 11 (102827631686452) box23830_12_gram62 box23830_12_gram73
theorem box23830_12_gram61_checked : box23830_12_gram61.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram41_right = true :=
  Tree.checkToFrom_split_eq box23830_12_gram61_run box23830_12_gram61_left_eq box23830_12_gram61_right_eq box23830_12_gram62_checked box23830_12_gram73_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

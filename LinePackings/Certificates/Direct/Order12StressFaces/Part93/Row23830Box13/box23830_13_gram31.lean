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
private def box23830_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram30_left.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_13_gram31_run0 : Option (Grid 12) := box23830_13_gram31_run0Rows.map Grid.ofRows
private theorem box23830_13_gram31_run0_eq : (box23830_13_gram30_left.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_13_gram31_run0 := by decide +kernel

private theorem box23830_13_gram31_run : box23830_13_gram30_left.bind (run row23830Orientation.signs 1 0x54b1) = box23830_13_gram31_run0 :=
  box23830_13_gram31_run0_eq

private def box23830_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram31_run0 0 0 0 5 (198219201960087) false).map Grid.toRows)
private def box23830_13_gram31_left : Option (Grid 12) := box23830_13_gram31_leftRows.map Grid.ofRows
private theorem box23830_13_gram31_left_eq : splitChild? row23830Orientation.signs box23830_13_gram31_run0 0 0 0 5 (198219201960087) false = box23830_13_gram31_left := by decide +kernel

private def box23830_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram31_run0 0 0 0 5 (198219201960087) true).map Grid.toRows)
private def box23830_13_gram31_right : Option (Grid 12) := box23830_13_gram31_rightRows.map Grid.ofRows
private theorem box23830_13_gram31_right_eq : splitChild? row23830Orientation.signs box23830_13_gram31_run0 0 0 0 5 (198219201960087) true = box23830_13_gram31_right := by decide +kernel

private def box23830_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram31_left.bind (run row23830Orientation.signs 9 0x9043703294b0324042534351b05140515310))).map Grid.toRows)
private def box23830_13_gram32_run0 : Option (Grid 12) := box23830_13_gram32_run0Rows.map Grid.ofRows
private theorem box23830_13_gram32_run0_eq : (box23830_13_gram31_left.bind (run row23830Orientation.signs 9 0x9043703294b0324042534351b05140515310)) = box23830_13_gram32_run0 := by decide +kernel

private theorem box23830_13_gram32_run : box23830_13_gram31_left.bind (run row23830Orientation.signs 9 0x9043703294b0324042534351b05140515310) = box23830_13_gram32_run0 :=
  box23830_13_gram32_run0_eq

private def box23830_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram32_run0 0 0 1 11 (76127973268608) false).map Grid.toRows)
private def box23830_13_gram32_left : Option (Grid 12) := box23830_13_gram32_leftRows.map Grid.ofRows
private theorem box23830_13_gram32_left_eq : splitChild? row23830Orientation.signs box23830_13_gram32_run0 0 0 1 11 (76127973268608) false = box23830_13_gram32_left := by decide +kernel

private def box23830_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram32_run0 0 0 1 11 (76127973268608) true).map Grid.toRows)
private def box23830_13_gram32_right : Option (Grid 12) := box23830_13_gram32_rightRows.map Grid.ofRows
private theorem box23830_13_gram32_right_eq : splitChild? row23830Orientation.signs box23830_13_gram32_run0 0 0 1 11 (76127973268608) true = box23830_13_gram32_right := by decide +kernel

private def box23830_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram32_left.bind (run row23830Orientation.signs 32 0x76a4764264b0b69064a774a676a4425390436072764294b064b0b69064903240742076a442539043743270324351405194b064b0b690324074207385425354b1b051))).map Grid.toRows)
private def box23830_13_gram33_run0 : Option (Grid 12) := box23830_13_gram33_run0Rows.map Grid.ofRows
private theorem box23830_13_gram33_run0_eq : (box23830_13_gram32_left.bind (run row23830Orientation.signs 32 0x76a4764264b0b69064a774a676a4425390436072764294b064b0b69064903240742076a442539043743270324351405194b064b0b690324074207385425354b1b051)) = box23830_13_gram33_run0 := by decide +kernel

private def box23830_13_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram33_run0.bind (run row23830Orientation.signs 1 0x76a4))).map Grid.toRows)
private def box23830_13_gram33_run32 : Option (Grid 12) := box23830_13_gram33_run32Rows.map Grid.ofRows
private theorem box23830_13_gram33_run32_eq : (box23830_13_gram33_run0.bind (run row23830Orientation.signs 1 0x76a4)) = box23830_13_gram33_run32 := by decide +kernel

private theorem box23830_13_gram33_run : box23830_13_gram32_left.bind (run row23830Orientation.signs 33 0x76a4764264b0b69064a774a676a4425390436072764294b064b0b69064903240742076a442539043743270324351405194b064b0b690324074207385425354b1b051) = box23830_13_gram33_run32 :=
  run_from_eq row23830Orientation.signs 32 1 0x76a4764264b0b69064a774a676a4425390436072764294b064b0b69064903240742076a442539043743270324351405194b064b0b690324074207385425354b1b051 box23830_13_gram33_run0_eq (box23830_13_gram33_run32_eq)

def box23830_13_gram33 : Tree 12 := .close 33 0x76a4764264b0b69064a774a676a4425390436072764294b064b0b69064903240742076a442539043743270324351405194b064b0b690324074207385425354b1b051
private theorem box23830_13_gram33_checked : box23830_13_gram33.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram33_run (by decide +kernel)

private def box23830_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram32_right.bind (run row23830Orientation.signs 26 0x738576a4976276427532743294b064b0b69064909240324074207385425390437532703294b03240738542534351405154b1b051))).map Grid.toRows)
private def box23830_13_gram34_run0 : Option (Grid 12) := box23830_13_gram34_run0Rows.map Grid.ofRows
private theorem box23830_13_gram34_run0_eq : (box23830_13_gram32_right.bind (run row23830Orientation.signs 26 0x738576a4976276427532743294b064b0b69064909240324074207385425390437532703294b03240738542534351405154b1b051)) = box23830_13_gram34_run0 := by decide +kernel

private theorem box23830_13_gram34_run : box23830_13_gram32_right.bind (run row23830Orientation.signs 26 0x738576a4976276427532743294b064b0b69064909240324074207385425390437532703294b03240738542534351405154b1b051) = box23830_13_gram34_run0 :=
  box23830_13_gram34_run0_eq

private def box23830_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram34_run0 0 0 0 5 (192848810022344) false).map Grid.toRows)
private def box23830_13_gram34_left : Option (Grid 12) := box23830_13_gram34_leftRows.map Grid.ofRows
private theorem box23830_13_gram34_left_eq : splitChild? row23830Orientation.signs box23830_13_gram34_run0 0 0 0 5 (192848810022344) false = box23830_13_gram34_left := by decide +kernel

private def box23830_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram34_run0 0 0 0 5 (192848810022344) true).map Grid.toRows)
private def box23830_13_gram34_right : Option (Grid 12) := box23830_13_gram34_rightRows.map Grid.ofRows
private theorem box23830_13_gram34_right_eq : splitChild? row23830Orientation.signs box23830_13_gram34_run0 0 0 0 5 (192848810022344) true = box23830_13_gram34_right := by decide +kernel

private def box23830_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram34_left.bind (run row23830Orientation.signs 32 0x9064904360727642704294b064b0b6907490976064a770b674a676a44253904360729762705276427532743297b094b064b0b6906490324074207385425390436072b762705275324351b251b051405121505310))).map Grid.toRows)
private def box23830_13_gram35_run0 : Option (Grid 12) := box23830_13_gram35_run0Rows.map Grid.ofRows
private theorem box23830_13_gram35_run0_eq : (box23830_13_gram34_left.bind (run row23830Orientation.signs 32 0x9064904360727642704294b064b0b6907490976064a770b674a676a44253904360729762705276427532743297b094b064b0b6906490324074207385425390436072b762705275324351b251b051405121505310)) = box23830_13_gram35_run0 := by decide +kernel

private def box23830_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram35_run0.bind (run row23830Orientation.signs 10 0x9064904360727642704294b064b0b69074909760))).map Grid.toRows)
private def box23830_13_gram35_run32 : Option (Grid 12) := box23830_13_gram35_run32Rows.map Grid.ofRows
private theorem box23830_13_gram35_run32_eq : (box23830_13_gram35_run0.bind (run row23830Orientation.signs 10 0x9064904360727642704294b064b0b69074909760)) = box23830_13_gram35_run32 := by decide +kernel

private theorem box23830_13_gram35_run : box23830_13_gram34_left.bind (run row23830Orientation.signs 42 0x9064904360727642704294b064b0b6907490976064a770b674a676a44253904360729762705276427532743297b094b064b0b6906490324074207385425390436072b762705275324351b251b051405121505310) = box23830_13_gram35_run32 :=
  run_from_eq row23830Orientation.signs 32 10 0x9064904360727642704294b064b0b6907490976064a770b674a676a44253904360729762705276427532743297b094b064b0b6906490324074207385425390436072b762705275324351b251b051405121505310 box23830_13_gram35_run0_eq (box23830_13_gram35_run32_eq)

def box23830_13_gram35 : Tree 12 := .close 42 0x9064904360727642704294b064b0b6907490976064a770b674a676a44253904360729762705276427532743297b094b064b0b6906490324074207385425390436072b762705275324351b251b051405121505310
private theorem box23830_13_gram35_checked : box23830_13_gram35.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram35_run (by decide +kernel)

private def box23830_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram34_right.bind (run row23830Orientation.signs 25 0x76a4764264b0b69064a774a676a490436072705276427532743294b064b0b690649032407420425390434351b05140515310))).map Grid.toRows)
private def box23830_13_gram36_run0 : Option (Grid 12) := box23830_13_gram36_run0Rows.map Grid.ofRows
private theorem box23830_13_gram36_run0_eq : (box23830_13_gram34_right.bind (run row23830Orientation.signs 25 0x76a4764264b0b69064a774a676a490436072705276427532743294b064b0b690649032407420425390434351b05140515310)) = box23830_13_gram36_run0 := by decide +kernel

private theorem box23830_13_gram36_run : box23830_13_gram34_right.bind (run row23830Orientation.signs 25 0x76a4764264b0b69064a774a676a490436072705276427532743294b064b0b690649032407420425390434351b05140515310) = box23830_13_gram36_run0 :=
  box23830_13_gram36_run0_eq

def box23830_13_gram36 : Tree 12 := .close 25 0x76a4764264b0b69064a774a676a490436072705276427532743294b064b0b690649032407420425390434351b05140515310
private theorem box23830_13_gram36_checked : box23830_13_gram36.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram36_run (by decide +kernel)

def box23830_13_gram34 : Tree 12 := .split 26 0x738576a4976276427532743294b064b0b69064909240324074207385425390437532703294b03240738542534351405154b1b051 0 5 (192848810022344) box23830_13_gram35 box23830_13_gram36
private theorem box23830_13_gram34_checked : box23830_13_gram34.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram32_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram34_run box23830_13_gram34_left_eq box23830_13_gram34_right_eq box23830_13_gram35_checked box23830_13_gram36_checked

def box23830_13_gram32 : Tree 12 := .split 9 0x9043703294b0324042534351b05140515310 1 11 (76127973268608) box23830_13_gram33 box23830_13_gram34
private theorem box23830_13_gram32_checked : box23830_13_gram32.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram31_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram32_run box23830_13_gram32_left_eq box23830_13_gram32_right_eq box23830_13_gram33_checked box23830_13_gram34_checked

private def box23830_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram31_right.bind (run row23830Orientation.signs 12 0x94b09043703294b032407385425390434351b05140515310))).map Grid.toRows)
private def box23830_13_gram37_run0 : Option (Grid 12) := box23830_13_gram37_run0Rows.map Grid.ofRows
private theorem box23830_13_gram37_run0_eq : (box23830_13_gram31_right.bind (run row23830Orientation.signs 12 0x94b09043703294b032407385425390434351b05140515310)) = box23830_13_gram37_run0 := by decide +kernel

private theorem box23830_13_gram37_run : box23830_13_gram31_right.bind (run row23830Orientation.signs 12 0x94b09043703294b032407385425390434351b05140515310) = box23830_13_gram37_run0 :=
  box23830_13_gram37_run0_eq

private def box23830_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram37_run0 0 0 1 11 (76127973268608) false).map Grid.toRows)
private def box23830_13_gram37_left : Option (Grid 12) := box23830_13_gram37_leftRows.map Grid.ofRows
private theorem box23830_13_gram37_left_eq : splitChild? row23830Orientation.signs box23830_13_gram37_run0 0 0 1 11 (76127973268608) false = box23830_13_gram37_left := by decide +kernel

private def box23830_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram37_run0 0 0 1 11 (76127973268608) true).map Grid.toRows)
private def box23830_13_gram37_right : Option (Grid 12) := box23830_13_gram37_rightRows.map Grid.ofRows
private theorem box23830_13_gram37_right_eq : splitChild? row23830Orientation.signs box23830_13_gram37_run0 0 0 1 11 (76127973268608) true = box23830_13_gram37_right := by decide +kernel

private def box23830_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram37_left.bind (run row23830Orientation.signs 32 0x6493637276527342634265b194b061b0b690b640324073b864a774a6b76576a4657260727462764265b161b0b6906490742064a774a676a442539043607276427432703294b064b0b690649032407420738576a442539043753274324351405194b064b0b6906490324074204253904354b140b1b351b051b041))).map Grid.toRows)
private def box23830_13_gram38_run0 : Option (Grid 12) := box23830_13_gram38_run0Rows.map Grid.ofRows
private theorem box23830_13_gram38_run0_eq : (box23830_13_gram37_left.bind (run row23830Orientation.signs 32 0x6493637276527342634265b194b061b0b690b640324073b864a774a6b76576a4657260727462764265b161b0b6906490742064a774a676a442539043607276427432703294b064b0b690649032407420738576a442539043753274324351405194b064b0b6906490324074204253904354b140b1b351b051b041)) = box23830_13_gram38_run0 := by decide +kernel

private def box23830_13_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram38_run0.bind (run row23830Orientation.signs 29 0x6493637276527342634265b194b061b0b690b640324073b864a774a6b76576a4657260727462764265b161b0b6906490742064a774a676a44253))).map Grid.toRows)
private def box23830_13_gram38_run32 : Option (Grid 12) := box23830_13_gram38_run32Rows.map Grid.ofRows
private theorem box23830_13_gram38_run32_eq : (box23830_13_gram38_run0.bind (run row23830Orientation.signs 29 0x6493637276527342634265b194b061b0b690b640324073b864a774a6b76576a4657260727462764265b161b0b6906490742064a774a676a44253)) = box23830_13_gram38_run32 := by decide +kernel

private theorem box23830_13_gram38_run : box23830_13_gram37_left.bind (run row23830Orientation.signs 61 0x6493637276527342634265b194b061b0b690b640324073b864a774a6b76576a4657260727462764265b161b0b6906490742064a774a676a442539043607276427432703294b064b0b690649032407420738576a442539043753274324351405194b064b0b6906490324074204253904354b140b1b351b051b041) = box23830_13_gram38_run32 :=
  run_from_eq row23830Orientation.signs 32 29 0x6493637276527342634265b194b061b0b690b640324073b864a774a6b76576a4657260727462764265b161b0b6906490742064a774a676a442539043607276427432703294b064b0b690649032407420738576a442539043753274324351405194b064b0b6906490324074204253904354b140b1b351b051b041 box23830_13_gram38_run0_eq (box23830_13_gram38_run32_eq)

def box23830_13_gram38 : Tree 12 := .close 61 0x6493637276527342634265b194b061b0b690b640324073b864a774a6b76576a4657260727462764265b161b0b6906490742064a774a676a442539043607276427432703294b064b0b690649032407420738576a442539043753274324351405194b064b0b6906490324074204253904354b140b1b351b051b041
private theorem box23830_13_gram38_checked : box23830_13_gram38.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram37_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram38_run (by decide +kernel)

private def box23830_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram37_right.bind (run row23830Orientation.signs 26 0x76a4a3726490a24394b09043a372743294b032407420a2967385a394425392439043753270324351405194b03240425354b1b051))).map Grid.toRows)
private def box23830_13_gram39_run0 : Option (Grid 12) := box23830_13_gram39_run0Rows.map Grid.ofRows
private theorem box23830_13_gram39_run0_eq : (box23830_13_gram37_right.bind (run row23830Orientation.signs 26 0x76a4a3726490a24394b09043a372743294b032407420a2967385a394425392439043753270324351405194b03240425354b1b051)) = box23830_13_gram39_run0 := by decide +kernel

private theorem box23830_13_gram39_run : box23830_13_gram37_right.bind (run row23830Orientation.signs 26 0x76a4a3726490a24394b09043a372743294b032407420a2967385a394425392439043753270324351405194b03240425354b1b051) = box23830_13_gram39_run0 :=
  box23830_13_gram39_run0_eq

private def box23830_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram39_run0 0 0 0 5 (203589593897830) false).map Grid.toRows)
private def box23830_13_gram39_left : Option (Grid 12) := box23830_13_gram39_leftRows.map Grid.ofRows
private theorem box23830_13_gram39_left_eq : splitChild? row23830Orientation.signs box23830_13_gram39_run0 0 0 0 5 (203589593897830) false = box23830_13_gram39_left := by decide +kernel

private def box23830_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram39_run0 0 0 0 5 (203589593897830) true).map Grid.toRows)
private def box23830_13_gram39_right : Option (Grid 12) := box23830_13_gram39_rightRows.map Grid.ofRows
private theorem box23830_13_gram39_right_eq : splitChild? row23830Orientation.signs box23830_13_gram39_run0 0 0 0 5 (203589593897830) true = box23830_13_gram39_right := by decide +kernel

private def box23830_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram39_left.bind (run row23830Orientation.signs 32 0xa174a164716474a364936193a3726372617276b1b78194b064a0b6907490324073b997b873b8a09771b674a6a296a276b76597a476a4a394a094904365b2657261726072b7627052764275327132972194b064b091b0b690a960742063b964a774a6738576a4a094a96498b34253815392439043a0726072705276427532743285b194b064b0b6906490324074207120b310738542538153a243904375324351b251b051405121505310))).map Grid.toRows)
private def box23830_13_gram40_run0 : Option (Grid 12) := box23830_13_gram40_run0Rows.map Grid.ofRows
private theorem box23830_13_gram40_run0_eq : (box23830_13_gram39_left.bind (run row23830Orientation.signs 32 0xa174a164716474a364936193a3726372617276b1b78194b064a0b6907490324073b997b873b8a09771b674a6a296a276b76597a476a4a394a094904365b2657261726072b7627052764275327132972194b064b091b0b690a960742063b964a774a6738576a4a094a96498b34253815392439043a0726072705276427532743285b194b064b0b6906490324074207120b310738542538153a243904375324351b251b051405121505310)) = box23830_13_gram40_run0 := by decide +kernel

private def box23830_13_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram40_run0.bind (run row23830Orientation.signs 32 0xa174a164716474a364936193a3726372617276b1b78194b064a0b6907490324073b997b873b8a09771b674a6a296a276b76597a476a4a394a094904365b2657261726072b7627052764275327132972194b064b091b0b690a960742063b964a774a6738576a4a094a964))).map Grid.toRows)
private def box23830_13_gram40_run32 : Option (Grid 12) := box23830_13_gram40_run32Rows.map Grid.ofRows
private theorem box23830_13_gram40_run32_eq : (box23830_13_gram40_run0.bind (run row23830Orientation.signs 32 0xa174a164716474a364936193a3726372617276b1b78194b064a0b6907490324073b997b873b8a09771b674a6a296a276b76597a476a4a394a094904365b2657261726072b7627052764275327132972194b064b091b0b690a960742063b964a774a6738576a4a094a964)) = box23830_13_gram40_run32 := by decide +kernel

private def box23830_13_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram40_run32.bind (run row23830Orientation.signs 21 0xa174a164716474a364936193a3726372617276b1b78194b064a0b6907490324073b997b873b8a09771b6))).map Grid.toRows)
private def box23830_13_gram40_run64 : Option (Grid 12) := box23830_13_gram40_run64Rows.map Grid.ofRows
private theorem box23830_13_gram40_run64_eq : (box23830_13_gram40_run32.bind (run row23830Orientation.signs 21 0xa174a164716474a364936193a3726372617276b1b78194b064a0b6907490324073b997b873b8a09771b6)) = box23830_13_gram40_run64 := by decide +kernel

private theorem box23830_13_gram40_run : box23830_13_gram39_left.bind (run row23830Orientation.signs 85 0xa174a164716474a364936193a3726372617276b1b78194b064a0b6907490324073b997b873b8a09771b674a6a296a276b76597a476a4a394a094904365b2657261726072b7627052764275327132972194b064b091b0b690a960742063b964a774a6738576a4a094a96498b34253815392439043a0726072705276427532743285b194b064b0b6906490324074207120b310738542538153a243904375324351b251b051405121505310) = box23830_13_gram40_run64 :=
  run_from_eq row23830Orientation.signs 32 53 0xa174a164716474a364936193a3726372617276b1b78194b064a0b6907490324073b997b873b8a09771b674a6a296a276b76597a476a4a394a094904365b2657261726072b7627052764275327132972194b064b091b0b690a960742063b964a774a6738576a4a094a96498b34253815392439043a0726072705276427532743285b194b064b0b6906490324074207120b310738542538153a243904375324351b251b051405121505310 box23830_13_gram40_run0_eq (run_from_eq row23830Orientation.signs 32 21 0xa174a164716474a364936193a3726372617276b1b78194b064a0b6907490324073b997b873b8a09771b674a6a296a276b76597a476a4a394a094904365b2657261726072b7627052764275327132972194b064b091b0b690a960742063b964a774a6738576a4a094a964 box23830_13_gram40_run32_eq (box23830_13_gram40_run64_eq))

def box23830_13_gram40 : Tree 12 := .close 85 0xa174a164716474a364936193a3726372617276b1b78194b064a0b6907490324073b997b873b8a09771b674a6a296a276b76597a476a4a394a094904365b2657261726072b7627052764275327132972194b064b091b0b690a960742063b964a774a6738576a4a094a96498b34253815392439043a0726072705276427532743285b194b064b0b6906490324074207120b310738542538153a243904375324351b251b051405121505310
private theorem box23830_13_gram40_checked : box23830_13_gram40.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram40_run (by decide +kernel)

private def box23830_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram39_right.bind (run row23830Orientation.signs 32 0x73a4a394a37494b07490a960a34074a997b873b8a09770b69785b76597a476a4a0949043659265726072b7629762764294b0b6906490a9609240951074a676a4a094a964954392439043a0726072705276427532743285b194b064b091b0b690649032407420738598b34253a24390437532b3514351b251b051405121505310))).map Grid.toRows)
private def box23830_13_gram41_run0 : Option (Grid 12) := box23830_13_gram41_run0Rows.map Grid.ofRows
private theorem box23830_13_gram41_run0_eq : (box23830_13_gram39_right.bind (run row23830Orientation.signs 32 0x73a4a394a37494b07490a960a34074a997b873b8a09770b69785b76597a476a4a0949043659265726072b7629762764294b0b6906490a9609240951074a676a4a094a964954392439043a0726072705276427532743285b194b064b091b0b690649032407420738598b34253a24390437532b3514351b251b051405121505310)) = box23830_13_gram41_run0 := by decide +kernel

private def box23830_13_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram41_run0.bind (run row23830Orientation.signs 32 0x73a4a394a37494b07490a960a34074a997b873b8a09770b69785b76597a476a4a0949043659265726072b7629762764294b0b6906490a9609240951074a676a4))).map Grid.toRows)
private def box23830_13_gram41_run32 : Option (Grid 12) := box23830_13_gram41_run32Rows.map Grid.ofRows
private theorem box23830_13_gram41_run32_eq : (box23830_13_gram41_run0.bind (run row23830Orientation.signs 32 0x73a4a394a37494b07490a960a34074a997b873b8a09770b69785b76597a476a4a0949043659265726072b7629762764294b0b6906490a9609240951074a676a4)) = box23830_13_gram41_run32 := by decide +kernel

private theorem box23830_13_gram41_run : box23830_13_gram39_right.bind (run row23830Orientation.signs 64 0x73a4a394a37494b07490a960a34074a997b873b8a09770b69785b76597a476a4a0949043659265726072b7629762764294b0b6906490a9609240951074a676a4a094a964954392439043a0726072705276427532743285b194b064b091b0b690649032407420738598b34253a24390437532b3514351b251b051405121505310) = box23830_13_gram41_run32 :=
  run_from_eq row23830Orientation.signs 32 32 0x73a4a394a37494b07490a960a34074a997b873b8a09770b69785b76597a476a4a0949043659265726072b7629762764294b0b6906490a9609240951074a676a4a094a964954392439043a0726072705276427532743285b194b064b091b0b690649032407420738598b34253a24390437532b3514351b251b051405121505310 box23830_13_gram41_run0_eq (box23830_13_gram41_run32_eq)

def box23830_13_gram41 : Tree 12 := .close 64 0x73a4a394a37494b07490a960a34074a997b873b8a09770b69785b76597a476a4a0949043659265726072b7629762764294b0b6906490a9609240951074a676a4a094a964954392439043a0726072705276427532743285b194b064b091b0b690649032407420738598b34253a24390437532b3514351b251b051405121505310
private theorem box23830_13_gram41_checked : box23830_13_gram41.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram41_run (by decide +kernel)

def box23830_13_gram39 : Tree 12 := .split 26 0x76a4a3726490a24394b09043a372743294b032407420a2967385a394425392439043753270324351405194b03240425354b1b051 0 5 (203589593897830) box23830_13_gram40 box23830_13_gram41
private theorem box23830_13_gram39_checked : box23830_13_gram39.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram39_run box23830_13_gram39_left_eq box23830_13_gram39_right_eq box23830_13_gram40_checked box23830_13_gram41_checked

def box23830_13_gram37 : Tree 12 := .split 12 0x94b09043703294b032407385425390434351b05140515310 1 11 (76127973268608) box23830_13_gram38 box23830_13_gram39
private theorem box23830_13_gram37_checked : box23830_13_gram37.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram31_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram37_run box23830_13_gram37_left_eq box23830_13_gram37_right_eq box23830_13_gram38_checked box23830_13_gram39_checked

def box23830_13_gram31 : Tree 12 := .split 1 0x54b1 0 5 (198219201960087) box23830_13_gram32 box23830_13_gram37
theorem box23830_13_gram31_checked : box23830_13_gram31.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram31_run box23830_13_gram31_left_eq box23830_13_gram31_right_eq box23830_13_gram32_checked box23830_13_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

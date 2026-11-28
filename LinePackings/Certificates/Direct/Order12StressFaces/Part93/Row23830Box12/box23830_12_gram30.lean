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
private def box23830_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram20_right.bind (run row23830Orientation.signs 5 0x703232404253435154b1))).map Grid.toRows)
private def box23830_12_gram30_run0 : Option (Grid 12) := box23830_12_gram30_run0Rows.map Grid.ofRows
private theorem box23830_12_gram30_run0_eq : (box23830_12_gram20_right.bind (run row23830Orientation.signs 5 0x703232404253435154b1)) = box23830_12_gram30_run0 := by decide +kernel

private theorem box23830_12_gram30_run : box23830_12_gram20_right.bind (run row23830Orientation.signs 5 0x703232404253435154b1) = box23830_12_gram30_run0 :=
  box23830_12_gram30_run0_eq

private def box23830_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram30_run0 0 0 0 5 (197849766060296) false).map Grid.toRows)
private def box23830_12_gram30_left : Option (Grid 12) := box23830_12_gram30_leftRows.map Grid.ofRows
private theorem box23830_12_gram30_left_eq : splitChild? row23830Orientation.signs box23830_12_gram30_run0 0 0 0 5 (197849766060296) false = box23830_12_gram30_left := by decide +kernel

private def box23830_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram30_run0 0 0 0 5 (197849766060296) true).map Grid.toRows)
private def box23830_12_gram30_right : Option (Grid 12) := box23830_12_gram30_rightRows.map Grid.ofRows
private theorem box23830_12_gram30_right_eq : splitChild? row23830Orientation.signs box23830_12_gram30_run0 0 0 0 5 (197849766060296) true = box23830_12_gram30_right := by decide +kernel

private def box23830_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram30_left.bind (run row23830Orientation.signs 16 0x904394b086b9904394b0b690324084307120705380b14351b051405121505310))).map Grid.toRows)
private def box23830_12_gram31_run0 : Option (Grid 12) := box23830_12_gram31_run0Rows.map Grid.ofRows
private theorem box23830_12_gram31_run0_eq : (box23830_12_gram30_left.bind (run row23830Orientation.signs 16 0x904394b086b9904394b0b690324084307120705380b14351b051405121505310)) = box23830_12_gram31_run0 := by decide +kernel

private theorem box23830_12_gram31_run : box23830_12_gram30_left.bind (run row23830Orientation.signs 16 0x904394b086b9904394b0b690324084307120705380b14351b051405121505310) = box23830_12_gram31_run0 :=
  box23830_12_gram31_run0_eq

private def box23830_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram31_run0 0 0 1 11 (86490602357453) false).map Grid.toRows)
private def box23830_12_gram31_left : Option (Grid 12) := box23830_12_gram31_leftRows.map Grid.ofRows
private theorem box23830_12_gram31_left_eq : splitChild? row23830Orientation.signs box23830_12_gram31_run0 0 0 1 11 (86490602357453) false = box23830_12_gram31_left := by decide +kernel

private def box23830_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram31_run0 0 0 1 11 (86490602357453) true).map Grid.toRows)
private def box23830_12_gram31_right : Option (Grid 12) := box23830_12_gram31_rightRows.map Grid.ofRows
private theorem box23830_12_gram31_right_eq : splitChild? row23830Orientation.signs box23830_12_gram31_run0 0 0 1 11 (86490602357453) true = box23830_12_gram31_right := by decide +kernel

private def box23830_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram31_left.bind (run row23830Orientation.signs 32 0x8076867576a460a4769470946094976497436572a07260727562704286b185b1654194b073b864a781b674a6a296a276867576a49043657261727562764286b1654194b064b061b0b690b7609240742064a774a676a47094425390438672617297627642972194b064b091b0b69092403240742064a774a676a482534253904376427432713294b064b0b69064903240742073854253904375324351405194b03240b31073854253805385b154b1b051))).map Grid.toRows)
private def box23830_12_gram32_run0 : Option (Grid 12) := box23830_12_gram32_run0Rows.map Grid.ofRows
private theorem box23830_12_gram32_run0_eq : (box23830_12_gram31_left.bind (run row23830Orientation.signs 32 0x8076867576a460a4769470946094976497436572a07260727562704286b185b1654194b073b864a781b674a6a296a276867576a49043657261727562764286b1654194b064b061b0b690b7609240742064a774a676a47094425390438672617297627642972194b064b091b0b69092403240742064a774a676a482534253904376427432713294b064b0b69064903240742073854253904375324351405194b03240b31073854253805385b154b1b051)) = box23830_12_gram32_run0 := by decide +kernel

private def box23830_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram32_run0.bind (run row23830Orientation.signs 32 0x8076867576a460a4769470946094976497436572a07260727562704286b185b1654194b073b864a781b674a6a296a276867576a49043657261727562764286b1654194b064b061b0b690b7609240742064a774a676a47094425390438672617297627642972194b064b091b0b6909240))).map Grid.toRows)
private def box23830_12_gram32_run32 : Option (Grid 12) := box23830_12_gram32_run32Rows.map Grid.ofRows
private theorem box23830_12_gram32_run32_eq : (box23830_12_gram32_run0.bind (run row23830Orientation.signs 32 0x8076867576a460a4769470946094976497436572a07260727562704286b185b1654194b073b864a781b674a6a296a276867576a49043657261727562764286b1654194b064b061b0b690b7609240742064a774a676a47094425390438672617297627642972194b064b091b0b6909240)) = box23830_12_gram32_run32 := by decide +kernel

private def box23830_12_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram32_run32.bind (run row23830Orientation.signs 24 0x8076867576a460a4769470946094976497436572a07260727562704286b185b1654194b073b864a781b674a6a296a276))).map Grid.toRows)
private def box23830_12_gram32_run64 : Option (Grid 12) := box23830_12_gram32_run64Rows.map Grid.ofRows
private theorem box23830_12_gram32_run64_eq : (box23830_12_gram32_run32.bind (run row23830Orientation.signs 24 0x8076867576a460a4769470946094976497436572a07260727562704286b185b1654194b073b864a781b674a6a296a276)) = box23830_12_gram32_run64 := by decide +kernel

private theorem box23830_12_gram32_run : box23830_12_gram31_left.bind (run row23830Orientation.signs 88 0x8076867576a460a4769470946094976497436572a07260727562704286b185b1654194b073b864a781b674a6a296a276867576a49043657261727562764286b1654194b064b061b0b690b7609240742064a774a676a47094425390438672617297627642972194b064b091b0b69092403240742064a774a676a482534253904376427432713294b064b0b69064903240742073854253904375324351405194b03240b31073854253805385b154b1b051) = box23830_12_gram32_run64 :=
  run_from_eq row23830Orientation.signs 32 56 0x8076867576a460a4769470946094976497436572a07260727562704286b185b1654194b073b864a781b674a6a296a276867576a49043657261727562764286b1654194b064b061b0b690b7609240742064a774a676a47094425390438672617297627642972194b064b091b0b69092403240742064a774a676a482534253904376427432713294b064b0b69064903240742073854253904375324351405194b03240b31073854253805385b154b1b051 box23830_12_gram32_run0_eq (run_from_eq row23830Orientation.signs 32 24 0x8076867576a460a4769470946094976497436572a07260727562704286b185b1654194b073b864a781b674a6a296a276867576a49043657261727562764286b1654194b064b061b0b690b7609240742064a774a676a47094425390438672617297627642972194b064b091b0b6909240 box23830_12_gram32_run32_eq (box23830_12_gram32_run64_eq))

def box23830_12_gram32 : Tree 12 := .close 88 0x8076867576a460a4769470946094976497436572a07260727562704286b185b1654194b073b864a781b674a6a296a276867576a49043657261727562764286b1654194b064b061b0b690b7609240742064a774a676a47094425390438672617297627642972194b064b091b0b69092403240742064a774a676a482534253904376427432713294b064b0b69064903240742073854253904375324351405194b03240b31073854253805385b154b1b051
private theorem box23830_12_gram32_checked : box23830_12_gram32.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box23830_12_gram32_run (by decide +kernel)

private def box23830_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram31_right.bind (run row23830Orientation.signs 32 0x80a7a08770a6a875a8b4a5b480b476a460a4a094a072ba60a960ba4064a774a6a27676a4a094a964a07264a774a6a296a27676a47642703264b0b69064909240742074a676a4425390437642743294b064b0b690649032407420425390434351405194b032404253805384b154b1b051))).map Grid.toRows)
private def box23830_12_gram33_run0 : Option (Grid 12) := box23830_12_gram33_run0Rows.map Grid.ofRows
private theorem box23830_12_gram33_run0_eq : (box23830_12_gram31_right.bind (run row23830Orientation.signs 32 0x80a7a08770a6a875a8b4a5b480b476a460a4a094a072ba60a960ba4064a774a6a27676a4a094a964a07264a774a6a296a27676a47642703264b0b69064909240742074a676a4425390437642743294b064b0b690649032407420425390434351405194b032404253805384b154b1b051)) = box23830_12_gram33_run0 := by decide +kernel

private def box23830_12_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram33_run0.bind (run row23830Orientation.signs 24 0x80a7a08770a6a875a8b4a5b480b476a460a4a094a072ba60a960ba4064a774a6a27676a4a094a964a07264a774a6a296))).map Grid.toRows)
private def box23830_12_gram33_run32 : Option (Grid 12) := box23830_12_gram33_run32Rows.map Grid.ofRows
private theorem box23830_12_gram33_run32_eq : (box23830_12_gram33_run0.bind (run row23830Orientation.signs 24 0x80a7a08770a6a875a8b4a5b480b476a460a4a094a072ba60a960ba4064a774a6a27676a4a094a964a07264a774a6a296)) = box23830_12_gram33_run32 := by decide +kernel

private theorem box23830_12_gram33_run : box23830_12_gram31_right.bind (run row23830Orientation.signs 56 0x80a7a08770a6a875a8b4a5b480b476a460a4a094a072ba60a960ba4064a774a6a27676a4a094a964a07264a774a6a296a27676a47642703264b0b69064909240742074a676a4425390437642743294b064b0b690649032407420425390434351405194b032404253805384b154b1b051) = box23830_12_gram33_run32 :=
  run_from_eq row23830Orientation.signs 32 24 0x80a7a08770a6a875a8b4a5b480b476a460a4a094a072ba60a960ba4064a774a6a27676a4a094a964a07264a774a6a296a27676a47642703264b0b69064909240742074a676a4425390437642743294b064b0b690649032407420425390434351405194b032404253805384b154b1b051 box23830_12_gram33_run0_eq (box23830_12_gram33_run32_eq)

def box23830_12_gram33 : Tree 12 := .close 56 0x80a7a08770a6a875a8b4a5b480b476a460a4a094a072ba60a960ba4064a774a6a27676a4a094a964a07264a774a6a296a27676a47642703264b0b69064909240742074a676a4425390437642743294b064b0b690649032407420425390434351405194b032404253805384b154b1b051
private theorem box23830_12_gram33_checked : box23830_12_gram33.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram31_right = true :=
  Tree.checkToFrom_close_eq box23830_12_gram33_run (by decide +kernel)

def box23830_12_gram31 : Tree 12 := .split 16 0x904394b086b9904394b0b690324084307120705380b14351b051405121505310 1 11 (86490602357453) box23830_12_gram32 box23830_12_gram33
private theorem box23830_12_gram31_checked : box23830_12_gram31.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram30_left = true :=
  Tree.checkToFrom_split_eq box23830_12_gram31_run box23830_12_gram31_left_eq box23830_12_gram31_right_eq box23830_12_gram32_checked box23830_12_gram33_checked

private def box23830_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram30_right.bind (run row23830Orientation.signs 1 0x5310))).map Grid.toRows)
private def box23830_12_gram34_run0 : Option (Grid 12) := box23830_12_gram34_run0Rows.map Grid.ofRows
private theorem box23830_12_gram34_run0_eq : (box23830_12_gram30_right.bind (run row23830Orientation.signs 1 0x5310)) = box23830_12_gram34_run0 := by decide +kernel

private theorem box23830_12_gram34_run : box23830_12_gram30_right.bind (run row23830Orientation.signs 1 0x5310) = box23830_12_gram34_run0 :=
  box23830_12_gram34_run0_eq

private def box23830_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram34_run0 0 0 1 11 (86490602357453) false).map Grid.toRows)
private def box23830_12_gram34_left : Option (Grid 12) := box23830_12_gram34_leftRows.map Grid.ofRows
private theorem box23830_12_gram34_left_eq : splitChild? row23830Orientation.signs box23830_12_gram34_run0 0 0 1 11 (86490602357453) false = box23830_12_gram34_left := by decide +kernel

private def box23830_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram34_run0 0 0 1 11 (86490602357453) true).map Grid.toRows)
private def box23830_12_gram34_right : Option (Grid 12) := box23830_12_gram34_rightRows.map Grid.ofRows
private theorem box23830_12_gram34_right_eq : splitChild? row23830Orientation.signs box23830_12_gram34_run0 0 0 1 11 (86490602357453) true = box23830_12_gram34_right := by decide +kernel

private def box23830_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram34_left.bind (run row23830Orientation.signs 32 0x74a676a474a676a4a3727642649074a6a29676a4a2439243904394b074a6738576a464907420a394825342539043a372764294b0b69064903240742042539043703294b0324090434351405194b0425354b1b051))).map Grid.toRows)
private def box23830_12_gram35_run0 : Option (Grid 12) := box23830_12_gram35_run0Rows.map Grid.ofRows
private theorem box23830_12_gram35_run0_eq : (box23830_12_gram34_left.bind (run row23830Orientation.signs 32 0x74a676a474a676a4a3727642649074a6a29676a4a2439243904394b074a6738576a464907420a394825342539043a372764294b0b69064903240742042539043703294b0324090434351405194b0425354b1b051)) = box23830_12_gram35_run0 := by decide +kernel

private def box23830_12_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram35_run0.bind (run row23830Orientation.signs 10 0x74a676a474a676a4a3727642649074a6a29676a4))).map Grid.toRows)
private def box23830_12_gram35_run32 : Option (Grid 12) := box23830_12_gram35_run32Rows.map Grid.ofRows
private theorem box23830_12_gram35_run32_eq : (box23830_12_gram35_run0.bind (run row23830Orientation.signs 10 0x74a676a474a676a4a3727642649074a6a29676a4)) = box23830_12_gram35_run32 := by decide +kernel

private theorem box23830_12_gram35_run : box23830_12_gram34_left.bind (run row23830Orientation.signs 42 0x74a676a474a676a4a3727642649074a6a29676a4a2439243904394b074a6738576a464907420a394825342539043a372764294b0b69064903240742042539043703294b0324090434351405194b0425354b1b051) = box23830_12_gram35_run32 :=
  run_from_eq row23830Orientation.signs 32 10 0x74a676a474a676a4a3727642649074a6a29676a4a2439243904394b074a6738576a464907420a394825342539043a372764294b0b69064903240742042539043703294b0324090434351405194b0425354b1b051 box23830_12_gram35_run0_eq (box23830_12_gram35_run32_eq)

private def box23830_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram35_run32 0 0 0 5 (203220157994468) false).map Grid.toRows)
private def box23830_12_gram35_left : Option (Grid 12) := box23830_12_gram35_leftRows.map Grid.ofRows
private theorem box23830_12_gram35_left_eq : splitChild? row23830Orientation.signs box23830_12_gram35_run32 0 0 0 5 (203220157994468) false = box23830_12_gram35_left := by decide +kernel

private def box23830_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram35_run32 0 0 0 5 (203220157994468) true).map Grid.toRows)
private def box23830_12_gram35_right : Option (Grid 12) := box23830_12_gram35_rightRows.map Grid.ofRows
private theorem box23830_12_gram35_right_eq : splitChild? row23830Orientation.signs box23830_12_gram35_run32 0 0 0 5 (203220157994468) true = box23830_12_gram35_right := by decide +kernel

private def box23830_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram35_left.bind (run row23830Orientation.signs 32 0x73a4a394a374a964a37294b064b0b690b640742073b864a774a6a276b76576a44253904365b26572607270527642753294b064b0b690649032407420b31074a6738576a44253904375324351b251b051405121505310))).map Grid.toRows)
private def box23830_12_gram36_run0 : Option (Grid 12) := box23830_12_gram36_run0Rows.map Grid.ofRows
private theorem box23830_12_gram36_run0_eq : (box23830_12_gram35_left.bind (run row23830Orientation.signs 32 0x73a4a394a374a964a37294b064b0b690b640742073b864a774a6a276b76576a44253904365b26572607270527642753294b064b0b690649032407420b31074a6738576a44253904375324351b251b051405121505310)) = box23830_12_gram36_run0 := by decide +kernel

private def box23830_12_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram36_run0.bind (run row23830Orientation.signs 11 0x73a4a394a374a964a37294b064b0b690b640742073b8))).map Grid.toRows)
private def box23830_12_gram36_run32 : Option (Grid 12) := box23830_12_gram36_run32Rows.map Grid.ofRows
private theorem box23830_12_gram36_run32_eq : (box23830_12_gram36_run0.bind (run row23830Orientation.signs 11 0x73a4a394a374a964a37294b064b0b690b640742073b8)) = box23830_12_gram36_run32 := by decide +kernel

private theorem box23830_12_gram36_run : box23830_12_gram35_left.bind (run row23830Orientation.signs 43 0x73a4a394a374a964a37294b064b0b690b640742073b864a774a6a276b76576a44253904365b26572607270527642753294b064b0b690649032407420b31074a6738576a44253904375324351b251b051405121505310) = box23830_12_gram36_run32 :=
  run_from_eq row23830Orientation.signs 32 11 0x73a4a394a374a964a37294b064b0b690b640742073b864a774a6a276b76576a44253904365b26572607270527642753294b064b0b690649032407420b31074a6738576a44253904375324351b251b051405121505310 box23830_12_gram36_run0_eq (box23830_12_gram36_run32_eq)

def box23830_12_gram36 : Tree 12 := .close 43 0x73a4a394a374a964a37294b064b0b690b640742073b864a774a6a276b76576a44253904365b26572607270527642753294b064b0b690649032407420b31074a6738576a44253904375324351b251b051405121505310
private theorem box23830_12_gram36_checked : box23830_12_gram36.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram35_left = true :=
  Tree.checkToFrom_close_eq box23830_12_gram36_run (by decide +kernel)

private def box23830_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram35_right.bind (run row23830Orientation.signs 32 0x9187819691867186867571b4b7a497a476a48693659265726172b7629762756285b191b061b0b6906490ba60a9607420951063b963b864a774a6867576a4a094a9644253815395439243904365b2a07270527642753285b194b064b091b0b6906490924032407420712086b9738598b342538153a243904386726572b3514351b251b051405121505310))).map Grid.toRows)
private def box23830_12_gram37_run0 : Option (Grid 12) := box23830_12_gram37_run0Rows.map Grid.ofRows
private theorem box23830_12_gram37_run0_eq : (box23830_12_gram35_right.bind (run row23830Orientation.signs 32 0x9187819691867186867571b4b7a497a476a48693659265726172b7629762756285b191b061b0b6906490ba60a9607420951063b963b864a774a6867576a4a094a9644253815395439243904365b2a07270527642753285b194b064b091b0b6906490924032407420712086b9738598b342538153a243904386726572b3514351b251b051405121505310)) = box23830_12_gram37_run0 := by decide +kernel

private def box23830_12_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram37_run0.bind (run row23830Orientation.signs 32 0x9187819691867186867571b4b7a497a476a48693659265726172b7629762756285b191b061b0b6906490ba60a9607420951063b963b864a774a6867576a4a094a9644253815395439243))).map Grid.toRows)
private def box23830_12_gram37_run32 : Option (Grid 12) := box23830_12_gram37_run32Rows.map Grid.ofRows
private theorem box23830_12_gram37_run32_eq : (box23830_12_gram37_run0.bind (run row23830Orientation.signs 32 0x9187819691867186867571b4b7a497a476a48693659265726172b7629762756285b191b061b0b6906490ba60a9607420951063b963b864a774a6867576a4a094a9644253815395439243)) = box23830_12_gram37_run32 := by decide +kernel

private def box23830_12_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram37_run32.bind (run row23830Orientation.signs 5 0x91878196918671868675))).map Grid.toRows)
private def box23830_12_gram37_run64 : Option (Grid 12) := box23830_12_gram37_run64Rows.map Grid.ofRows
private theorem box23830_12_gram37_run64_eq : (box23830_12_gram37_run32.bind (run row23830Orientation.signs 5 0x91878196918671868675)) = box23830_12_gram37_run64 := by decide +kernel

private theorem box23830_12_gram37_run : box23830_12_gram35_right.bind (run row23830Orientation.signs 69 0x9187819691867186867571b4b7a497a476a48693659265726172b7629762756285b191b061b0b6906490ba60a9607420951063b963b864a774a6867576a4a094a9644253815395439243904365b2a07270527642753285b194b064b091b0b6906490924032407420712086b9738598b342538153a243904386726572b3514351b251b051405121505310) = box23830_12_gram37_run64 :=
  run_from_eq row23830Orientation.signs 32 37 0x9187819691867186867571b4b7a497a476a48693659265726172b7629762756285b191b061b0b6906490ba60a9607420951063b963b864a774a6867576a4a094a9644253815395439243904365b2a07270527642753285b194b064b091b0b6906490924032407420712086b9738598b342538153a243904386726572b3514351b251b051405121505310 box23830_12_gram37_run0_eq (run_from_eq row23830Orientation.signs 32 5 0x9187819691867186867571b4b7a497a476a48693659265726172b7629762756285b191b061b0b6906490ba60a9607420951063b963b864a774a6867576a4a094a9644253815395439243 box23830_12_gram37_run32_eq (box23830_12_gram37_run64_eq))

def box23830_12_gram37 : Tree 12 := .close 69 0x9187819691867186867571b4b7a497a476a48693659265726172b7629762756285b191b061b0b6906490ba60a9607420951063b963b864a774a6867576a4a094a9644253815395439243904365b2a07270527642753285b194b064b091b0b6906490924032407420712086b9738598b342538153a243904386726572b3514351b251b051405121505310
private theorem box23830_12_gram37_checked : box23830_12_gram37.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram35_right = true :=
  Tree.checkToFrom_close_eq box23830_12_gram37_run (by decide +kernel)

def box23830_12_gram35 : Tree 12 := .split 42 0x74a676a474a676a4a3727642649074a6a29676a4a2439243904394b074a6738576a464907420a394825342539043a372764294b0b69064903240742042539043703294b0324090434351405194b0425354b1b051 0 5 (203220157994468) box23830_12_gram36 box23830_12_gram37
private theorem box23830_12_gram35_checked : box23830_12_gram35.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box23830_12_gram35_run box23830_12_gram35_left_eq box23830_12_gram35_right_eq box23830_12_gram36_checked box23830_12_gram37_checked

private def box23830_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram34_right.bind (run row23830Orientation.signs 28 0x74a676a474a676a474a676a4764294b064b0b6909043324074204253703294b0649032404253904394b090434351405194b054b140b1b051))).map Grid.toRows)
private def box23830_12_gram38_run0 : Option (Grid 12) := box23830_12_gram38_run0Rows.map Grid.ofRows
private theorem box23830_12_gram38_run0_eq : (box23830_12_gram34_right.bind (run row23830Orientation.signs 28 0x74a676a474a676a474a676a4764294b064b0b6909043324074204253703294b0649032404253904394b090434351405194b054b140b1b051)) = box23830_12_gram38_run0 := by decide +kernel

private theorem box23830_12_gram38_run : box23830_12_gram34_right.bind (run row23830Orientation.signs 28 0x74a676a474a676a474a676a4764294b064b0b6909043324074204253703294b0649032404253904394b090434351405194b054b140b1b051) = box23830_12_gram38_run0 :=
  box23830_12_gram38_run0_eq

private def box23830_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram38_run0 0 0 0 5 (203220157994468) false).map Grid.toRows)
private def box23830_12_gram38_left : Option (Grid 12) := box23830_12_gram38_leftRows.map Grid.ofRows
private theorem box23830_12_gram38_left_eq : splitChild? row23830Orientation.signs box23830_12_gram38_run0 0 0 0 5 (203220157994468) false = box23830_12_gram38_left := by decide +kernel

private def box23830_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_12_gram38_run0 0 0 0 5 (203220157994468) true).map Grid.toRows)
private def box23830_12_gram38_right : Option (Grid 12) := box23830_12_gram38_rightRows.map Grid.ofRows
private theorem box23830_12_gram38_right_eq : splitChild? row23830Orientation.signs box23830_12_gram38_run0 0 0 0 5 (203220157994468) true = box23830_12_gram38_right := by decide +kernel

private def box23830_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram38_left.bind (run row23830Orientation.signs 30 0xa094a9649043a07294b064b0b690b64064a774a6a296a27676a492439043764294b064b0b69064903240742074a676a4425390434351b05140515310))).map Grid.toRows)
private def box23830_12_gram39_run0 : Option (Grid 12) := box23830_12_gram39_run0Rows.map Grid.ofRows
private theorem box23830_12_gram39_run0_eq : (box23830_12_gram38_left.bind (run row23830Orientation.signs 30 0xa094a9649043a07294b064b0b690b64064a774a6a296a27676a492439043764294b064b0b69064903240742074a676a4425390434351b05140515310)) = box23830_12_gram39_run0 := by decide +kernel

private theorem box23830_12_gram39_run : box23830_12_gram38_left.bind (run row23830Orientation.signs 30 0xa094a9649043a07294b064b0b690b64064a774a6a296a27676a492439043764294b064b0b69064903240742074a676a4425390434351b05140515310) = box23830_12_gram39_run0 :=
  box23830_12_gram39_run0_eq

def box23830_12_gram39 : Tree 12 := .close 30 0xa094a9649043a07294b064b0b690b64064a774a6a296a27676a492439043764294b064b0b69064903240742074a676a4425390434351b05140515310
private theorem box23830_12_gram39_checked : box23830_12_gram39.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram38_left = true :=
  Tree.checkToFrom_close_eq box23830_12_gram39_run (by decide +kernel)

private def box23830_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram38_right.bind (run row23830Orientation.signs 32 0x80767685867580b476a460a4a0947094a96486939743904365b26572a072976275628430742063b963b864a774a6a296a2767385867576a4425392437642753286b185b194b064b061b0b690649092403240742086b974a6738576a498b3425381538053904365b265727532b3514351b251b051405121505310))).map Grid.toRows)
private def box23830_12_gram40_run0 : Option (Grid 12) := box23830_12_gram40_run0Rows.map Grid.ofRows
private theorem box23830_12_gram40_run0_eq : (box23830_12_gram38_right.bind (run row23830Orientation.signs 32 0x80767685867580b476a460a4a0947094a96486939743904365b26572a072976275628430742063b963b864a774a6a296a2767385867576a4425392437642753286b185b194b064b061b0b690649092403240742086b974a6738576a498b3425381538053904365b265727532b3514351b251b051405121505310)) = box23830_12_gram40_run0 := by decide +kernel

private def box23830_12_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_12_gram40_run0.bind (run row23830Orientation.signs 29 0x80767685867580b476a460a4a0947094a96486939743904365b26572a072976275628430742063b963b864a774a6a296a2767385867576a44253))).map Grid.toRows)
private def box23830_12_gram40_run32 : Option (Grid 12) := box23830_12_gram40_run32Rows.map Grid.ofRows
private theorem box23830_12_gram40_run32_eq : (box23830_12_gram40_run0.bind (run row23830Orientation.signs 29 0x80767685867580b476a460a4a0947094a96486939743904365b26572a072976275628430742063b963b864a774a6a296a2767385867576a44253)) = box23830_12_gram40_run32 := by decide +kernel

private theorem box23830_12_gram40_run : box23830_12_gram38_right.bind (run row23830Orientation.signs 61 0x80767685867580b476a460a4a0947094a96486939743904365b26572a072976275628430742063b963b864a774a6a296a2767385867576a4425392437642753286b185b194b064b061b0b690649092403240742086b974a6738576a498b3425381538053904365b265727532b3514351b251b051405121505310) = box23830_12_gram40_run32 :=
  run_from_eq row23830Orientation.signs 32 29 0x80767685867580b476a460a4a0947094a96486939743904365b26572a072976275628430742063b963b864a774a6a296a2767385867576a4425392437642753286b185b194b064b061b0b690649092403240742086b974a6738576a498b3425381538053904365b265727532b3514351b251b051405121505310 box23830_12_gram40_run0_eq (box23830_12_gram40_run32_eq)

def box23830_12_gram40 : Tree 12 := .close 61 0x80767685867580b476a460a4a0947094a96486939743904365b26572a072976275628430742063b963b864a774a6a296a2767385867576a4425392437642753286b185b194b064b061b0b690649092403240742086b974a6738576a498b3425381538053904365b265727532b3514351b251b051405121505310
private theorem box23830_12_gram40_checked : box23830_12_gram40.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram38_right = true :=
  Tree.checkToFrom_close_eq box23830_12_gram40_run (by decide +kernel)

def box23830_12_gram38 : Tree 12 := .split 28 0x74a676a474a676a474a676a4764294b064b0b6909043324074204253703294b0649032404253904394b090434351405194b054b140b1b051 0 5 (203220157994468) box23830_12_gram39 box23830_12_gram40
private theorem box23830_12_gram38_checked : box23830_12_gram38.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram34_right = true :=
  Tree.checkToFrom_split_eq box23830_12_gram38_run box23830_12_gram38_left_eq box23830_12_gram38_right_eq box23830_12_gram39_checked box23830_12_gram40_checked

def box23830_12_gram34 : Tree 12 := .split 1 0x5310 1 11 (86490602357453) box23830_12_gram35 box23830_12_gram38
private theorem box23830_12_gram34_checked : box23830_12_gram34.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram30_right = true :=
  Tree.checkToFrom_split_eq box23830_12_gram34_run box23830_12_gram34_left_eq box23830_12_gram34_right_eq box23830_12_gram35_checked box23830_12_gram38_checked

def box23830_12_gram30 : Tree 12 := .split 5 0x703232404253435154b1 0 5 (197849766060296) box23830_12_gram31 box23830_12_gram34
theorem box23830_12_gram30_checked : box23830_12_gram30.checkToFrom row23830Orientation.signs (fun _ => false) box23830_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box23830_12_gram30_run box23830_12_gram30_left_eq box23830_12_gram30_right_eq box23830_12_gram31_checked box23830_12_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

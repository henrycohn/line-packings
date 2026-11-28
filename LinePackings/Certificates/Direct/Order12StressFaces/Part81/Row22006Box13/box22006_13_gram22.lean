module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box13.Bounds

/-! # Gram checks for row 22006 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box22006_13_gram22_run : box22006_13_gram4_right.bind (run row22006Orientation.signs 0 0x0) = box22006_13_gram4_right :=
  run_from_zero row22006Orientation.signs 0 box22006_13_gram4_right

private def box22006_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram4_right 0 0 7 11 (-93262376314769) false).map Grid.toRows)
private def box22006_13_gram22_left : Option (Grid 12) := box22006_13_gram22_leftRows.map Grid.ofRows
private theorem box22006_13_gram22_left_eq : splitChild? row22006Orientation.signs box22006_13_gram4_right 0 0 7 11 (-93262376314769) false = box22006_13_gram22_left := by decide +kernel

private def box22006_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram4_right 0 0 7 11 (-93262376314769) true).map Grid.toRows)
private def box22006_13_gram22_right : Option (Grid 12) := box22006_13_gram22_rightRows.map Grid.ofRows
private theorem box22006_13_gram22_right_eq : splitChild? row22006Orientation.signs box22006_13_gram4_right 0 0 7 11 (-93262376314769) true = box22006_13_gram22_right := by decide +kernel

private def box22006_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram22_left.bind (run row22006Orientation.signs 11 0x43a2a097a38761859853703263b973b8a8b795b7b397))).map Grid.toRows)
private def box22006_13_gram23_run0 : Option (Grid 12) := box22006_13_gram23_run0Rows.map Grid.ofRows
private theorem box22006_13_gram23_run0_eq : (box22006_13_gram22_left.bind (run row22006Orientation.signs 11 0x43a2a097a38761859853703263b973b8a8b795b7b397)) = box22006_13_gram23_run0 := by decide +kernel

private theorem box22006_13_gram23_run : box22006_13_gram22_left.bind (run row22006Orientation.signs 11 0x43a2a097a38761859853703263b973b8a8b795b7b397) = box22006_13_gram23_run0 :=
  box22006_13_gram23_run0_eq

private def box22006_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram23_run0 0 0 6 11 (78836956046631) false).map Grid.toRows)
private def box22006_13_gram23_left : Option (Grid 12) := box22006_13_gram23_leftRows.map Grid.ofRows
private theorem box22006_13_gram23_left_eq : splitChild? row22006Orientation.signs box22006_13_gram23_run0 0 0 6 11 (78836956046631) false = box22006_13_gram23_left := by decide +kernel

private def box22006_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram23_run0 0 0 6 11 (78836956046631) true).map Grid.toRows)
private def box22006_13_gram23_right : Option (Grid 12) := box22006_13_gram23_rightRows.map Grid.ofRows
private theorem box22006_13_gram23_right_eq : splitChild? row22006Orientation.signs box22006_13_gram23_run0 0 0 6 11 (78836956046631) true = box22006_13_gram23_right := by decide +kernel

private def box22006_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram23_left.bind (run row22006Orientation.signs 2 0x86b774b6))).map Grid.toRows)
private def box22006_13_gram24_run0 : Option (Grid 12) := box22006_13_gram24_run0Rows.map Grid.ofRows
private theorem box22006_13_gram24_run0_eq : (box22006_13_gram23_left.bind (run row22006Orientation.signs 2 0x86b774b6)) = box22006_13_gram24_run0 := by decide +kernel

private theorem box22006_13_gram24_run : box22006_13_gram23_left.bind (run row22006Orientation.signs 2 0x86b774b6) = box22006_13_gram24_run0 :=
  box22006_13_gram24_run0_eq

private def box22006_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram24_run0 0 0 7 11 (-103826710374963) false).map Grid.toRows)
private def box22006_13_gram24_left : Option (Grid 12) := box22006_13_gram24_leftRows.map Grid.ofRows
private theorem box22006_13_gram24_left_eq : splitChild? row22006Orientation.signs box22006_13_gram24_run0 0 0 7 11 (-103826710374963) false = box22006_13_gram24_left := by decide +kernel

private def box22006_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram24_run0 0 0 7 11 (-103826710374963) true).map Grid.toRows)
private def box22006_13_gram24_right : Option (Grid 12) := box22006_13_gram24_rightRows.map Grid.ofRows
private theorem box22006_13_gram24_right_eq : splitChild? row22006Orientation.signs box22006_13_gram24_run0 0 0 7 11 (-103826710374963) true = box22006_13_gram24_right := by decide +kernel

private def box22006_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram24_left.bind (run row22006Orientation.signs 32 0x321032b992b6b296b386b276b67521a4a1649263756263526152a6326532a13242312130321021a4927343a2a13221303210a3b8b387a28782b64276218563b973b8a8b786b765b7b39774b682b6b276))).map Grid.toRows)
private def box22006_13_gram25_run0 : Option (Grid 12) := box22006_13_gram25_run0Rows.map Grid.ofRows
private theorem box22006_13_gram25_run0_eq : (box22006_13_gram24_left.bind (run row22006Orientation.signs 32 0x321032b992b6b296b386b276b67521a4a1649263756263526152a6326532a13242312130321021a4927343a2a13221303210a3b8b387a28782b64276218563b973b8a8b786b765b7b39774b682b6b276)) = box22006_13_gram25_run0 := by decide +kernel

private def box22006_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram25_run0.bind (run row22006Orientation.signs 8 0x321032b992b6b296b386b276b67521a4))).map Grid.toRows)
private def box22006_13_gram25_run32 : Option (Grid 12) := box22006_13_gram25_run32Rows.map Grid.ofRows
private theorem box22006_13_gram25_run32_eq : (box22006_13_gram25_run0.bind (run row22006Orientation.signs 8 0x321032b992b6b296b386b276b67521a4)) = box22006_13_gram25_run32 := by decide +kernel

private theorem box22006_13_gram25_run : box22006_13_gram24_left.bind (run row22006Orientation.signs 40 0x321032b992b6b296b386b276b67521a4a1649263756263526152a6326532a13242312130321021a4927343a2a13221303210a3b8b387a28782b64276218563b973b8a8b786b765b7b39774b682b6b276) = box22006_13_gram25_run32 :=
  run_from_eq row22006Orientation.signs 32 8 0x321032b992b6b296b386b276b67521a4a1649263756263526152a6326532a13242312130321021a4927343a2a13221303210a3b8b387a28782b64276218563b973b8a8b786b765b7b39774b682b6b276 box22006_13_gram25_run0_eq (box22006_13_gram25_run32_eq)

def box22006_13_gram25 : Tree 12 := .close 40 0x321032b992b6b296b386b276b67521a4a1649263756263526152a6326532a13242312130321021a4927343a2a13221303210a3b8b387a28782b64276218563b973b8a8b786b765b7b39774b682b6b276
private theorem box22006_13_gram25_checked : box22006_13_gram25.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box22006_13_gram25_run (by decide +kernel)

private def box22006_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram24_right.bind (run row22006Orientation.signs 32 0x8261824121303210428661a421a4825384a2a132813261328261423184212130321063b9a3b8b396b38661a421a4825343a261826372a132423121303210a3b8a39797b6b39621a4825363729762a132423192a02130321021a4908343a24231a1902130321098b682b680a6a186a08661a421a443a2a042a1902130321086a7a186a27621856184a064908380428460a6b784a798b682b6a6b8a3b8a8b786b7b38792b6b276))).map Grid.toRows)
private def box22006_13_gram26_run0 : Option (Grid 12) := box22006_13_gram26_run0Rows.map Grid.ofRows
private theorem box22006_13_gram26_run0_eq : (box22006_13_gram24_right.bind (run row22006Orientation.signs 32 0x8261824121303210428661a421a4825384a2a132813261328261423184212130321063b9a3b8b396b38661a421a4825343a261826372a132423121303210a3b8a39797b6b39621a4825363729762a132423192a02130321021a4908343a24231a1902130321098b682b680a6a186a08661a421a443a2a042a1902130321086a7a186a27621856184a064908380428460a6b784a798b682b6a6b8a3b8a8b786b7b38792b6b276)) = box22006_13_gram26_run0 := by decide +kernel

private def box22006_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram26_run0.bind (run row22006Orientation.signs 32 0x8261824121303210428661a421a4825384a2a132813261328261423184212130321063b9a3b8b396b38661a421a4825343a261826372a132423121303210a3b8a39797b6b39621a4825363729762a132423192a02130321021a4908343a24231a19021303210))).map Grid.toRows)
private def box22006_13_gram26_run32 : Option (Grid 12) := box22006_13_gram26_run32Rows.map Grid.ofRows
private theorem box22006_13_gram26_run32_eq : (box22006_13_gram26_run0.bind (run row22006Orientation.signs 32 0x8261824121303210428661a421a4825384a2a132813261328261423184212130321063b9a3b8b396b38661a421a4825343a261826372a132423121303210a3b8a39797b6b39621a4825363729762a132423192a02130321021a4908343a24231a19021303210)) = box22006_13_gram26_run32 := by decide +kernel

private def box22006_13_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram26_run32.bind (run row22006Orientation.signs 19 0x8261824121303210428661a421a4825384a2a132813261328261423184212130321063b9a3b8))).map Grid.toRows)
private def box22006_13_gram26_run64 : Option (Grid 12) := box22006_13_gram26_run64Rows.map Grid.ofRows
private theorem box22006_13_gram26_run64_eq : (box22006_13_gram26_run32.bind (run row22006Orientation.signs 19 0x8261824121303210428661a421a4825384a2a132813261328261423184212130321063b9a3b8)) = box22006_13_gram26_run64 := by decide +kernel

private theorem box22006_13_gram26_run : box22006_13_gram24_right.bind (run row22006Orientation.signs 83 0x8261824121303210428661a421a4825384a2a132813261328261423184212130321063b9a3b8b396b38661a421a4825343a261826372a132423121303210a3b8a39797b6b39621a4825363729762a132423192a02130321021a4908343a24231a1902130321098b682b680a6a186a08661a421a443a2a042a1902130321086a7a186a27621856184a064908380428460a6b784a798b682b6a6b8a3b8a8b786b7b38792b6b276) = box22006_13_gram26_run64 :=
  run_from_eq row22006Orientation.signs 32 51 0x8261824121303210428661a421a4825384a2a132813261328261423184212130321063b9a3b8b396b38661a421a4825343a261826372a132423121303210a3b8a39797b6b39621a4825363729762a132423192a02130321021a4908343a24231a1902130321098b682b680a6a186a08661a421a443a2a042a1902130321086a7a186a27621856184a064908380428460a6b784a798b682b6a6b8a3b8a8b786b7b38792b6b276 box22006_13_gram26_run0_eq (run_from_eq row22006Orientation.signs 32 19 0x8261824121303210428661a421a4825384a2a132813261328261423184212130321063b9a3b8b396b38661a421a4825343a261826372a132423121303210a3b8a39797b6b39621a4825363729762a132423192a02130321021a4908343a24231a19021303210 box22006_13_gram26_run32_eq (box22006_13_gram26_run64_eq))

def box22006_13_gram26 : Tree 12 := .close 83 0x8261824121303210428661a421a4825384a2a132813261328261423184212130321063b9a3b8b396b38661a421a4825343a261826372a132423121303210a3b8a39797b6b39621a4825363729762a132423192a02130321021a4908343a24231a1902130321098b682b680a6a186a08661a421a443a2a042a1902130321086a7a186a27621856184a064908380428460a6b784a798b682b6a6b8a3b8a8b786b7b38792b6b276
private theorem box22006_13_gram26_checked : box22006_13_gram26.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box22006_13_gram26_run (by decide +kernel)

def box22006_13_gram24 : Tree 12 := .split 2 0x86b774b6 7 11 (-103826710374963) box22006_13_gram25 box22006_13_gram26
private theorem box22006_13_gram24_checked : box22006_13_gram24.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box22006_13_gram24_run box22006_13_gram24_left_eq box22006_13_gram24_right_eq box22006_13_gram25_checked box22006_13_gram26_checked

private def box22006_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram23_right.bind (run row22006Orientation.signs 20 0x82618241423184212130321032b682a6b396b38621b56185635263b9a6b765b784a774b6b186b276))).map Grid.toRows)
private def box22006_13_gram27_run0 : Option (Grid 12) := box22006_13_gram27_run0Rows.map Grid.ofRows
private theorem box22006_13_gram27_run0_eq : (box22006_13_gram23_right.bind (run row22006Orientation.signs 20 0x82618241423184212130321032b682a6b396b38621b56185635263b9a6b765b784a774b6b186b276)) = box22006_13_gram27_run0 := by decide +kernel

private theorem box22006_13_gram27_run : box22006_13_gram23_right.bind (run row22006Orientation.signs 20 0x82618241423184212130321032b682a6b396b38621b56185635263b9a6b765b784a774b6b186b276) = box22006_13_gram27_run0 :=
  box22006_13_gram27_run0_eq

def box22006_13_gram27 : Tree 12 := .close 20 0x82618241423184212130321032b682a6b396b38621b56185635263b9a6b765b784a774b6b186b276
private theorem box22006_13_gram27_checked : box22006_13_gram27.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box22006_13_gram27_run (by decide +kernel)

def box22006_13_gram23 : Tree 12 := .split 11 0x43a2a097a38761859853703263b973b8a8b795b7b397 6 11 (78836956046631) box22006_13_gram24 box22006_13_gram27
private theorem box22006_13_gram23_checked : box22006_13_gram23.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box22006_13_gram23_run box22006_13_gram23_left_eq box22006_13_gram23_right_eq box22006_13_gram24_checked box22006_13_gram27_checked

private def box22006_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram22_right.bind (run row22006Orientation.signs 1 0xa8b7))).map Grid.toRows)
private def box22006_13_gram28_run0 : Option (Grid 12) := box22006_13_gram28_run0Rows.map Grid.ofRows
private theorem box22006_13_gram28_run0_eq : (box22006_13_gram22_right.bind (run row22006Orientation.signs 1 0xa8b7)) = box22006_13_gram28_run0 := by decide +kernel

private theorem box22006_13_gram28_run : box22006_13_gram22_right.bind (run row22006Orientation.signs 1 0xa8b7) = box22006_13_gram28_run0 :=
  box22006_13_gram28_run0_eq

private def box22006_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram28_run0 0 0 6 11 (78836956046631) false).map Grid.toRows)
private def box22006_13_gram28_left : Option (Grid 12) := box22006_13_gram28_leftRows.map Grid.ofRows
private theorem box22006_13_gram28_left_eq : splitChild? row22006Orientation.signs box22006_13_gram28_run0 0 0 6 11 (78836956046631) false = box22006_13_gram28_left := by decide +kernel

private def box22006_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram28_run0 0 0 6 11 (78836956046631) true).map Grid.toRows)
private def box22006_13_gram28_right : Option (Grid 12) := box22006_13_gram28_rightRows.map Grid.ofRows
private theorem box22006_13_gram28_right_eq : splitChild? row22006Orientation.signs box22006_13_gram28_run0 0 0 6 11 (78836956046631) true = box22006_13_gram28_right := by decide +kernel

private def box22006_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram28_left.bind (run row22006Orientation.signs 6 0x7064a6b886b798a797b674b6))).map Grid.toRows)
private def box22006_13_gram29_run0 : Option (Grid 12) := box22006_13_gram29_run0Rows.map Grid.ofRows
private theorem box22006_13_gram29_run0_eq : (box22006_13_gram28_left.bind (run row22006Orientation.signs 6 0x7064a6b886b798a797b674b6)) = box22006_13_gram29_run0 := by decide +kernel

private theorem box22006_13_gram29_run : box22006_13_gram28_left.bind (run row22006Orientation.signs 6 0x7064a6b886b798a797b674b6) = box22006_13_gram29_run0 :=
  box22006_13_gram29_run0_eq

private def box22006_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram29_run0 0 0 7 11 (-82698042254575) false).map Grid.toRows)
private def box22006_13_gram29_left : Option (Grid 12) := box22006_13_gram29_leftRows.map Grid.ofRows
private theorem box22006_13_gram29_left_eq : splitChild? row22006Orientation.signs box22006_13_gram29_run0 0 0 7 11 (-82698042254575) false = box22006_13_gram29_left := by decide +kernel

private def box22006_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram29_run0 0 0 7 11 (-82698042254575) true).map Grid.toRows)
private def box22006_13_gram29_right : Option (Grid 12) := box22006_13_gram29_rightRows.map Grid.ofRows
private theorem box22006_13_gram29_right_eq : splitChild? row22006Orientation.signs box22006_13_gram29_run0 0 0 7 11 (-82698042254575) true = box22006_13_gram29_right := by decide +kernel

private def box22006_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram29_left.bind (run row22006Orientation.signs 8 0x86a774a6a064a8b7a6b765b7a097b276))).map Grid.toRows)
private def box22006_13_gram30_run0 : Option (Grid 12) := box22006_13_gram30_run0Rows.map Grid.ofRows
private theorem box22006_13_gram30_run0_eq : (box22006_13_gram29_left.bind (run row22006Orientation.signs 8 0x86a774a6a064a8b7a6b765b7a097b276)) = box22006_13_gram30_run0 := by decide +kernel

private theorem box22006_13_gram30_run : box22006_13_gram29_left.bind (run row22006Orientation.signs 8 0x86a774a6a064a8b7a6b765b7a097b276) = box22006_13_gram30_run0 :=
  box22006_13_gram30_run0_eq

private def box22006_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram30_run0 0 0 6 11 (70676858697793) false).map Grid.toRows)
private def box22006_13_gram30_left : Option (Grid 12) := box22006_13_gram30_leftRows.map Grid.ofRows
private theorem box22006_13_gram30_left_eq : splitChild? row22006Orientation.signs box22006_13_gram30_run0 0 0 6 11 (70676858697793) false = box22006_13_gram30_left := by decide +kernel

private def box22006_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram30_run0 0 0 6 11 (70676858697793) true).map Grid.toRows)
private def box22006_13_gram30_right : Option (Grid 12) := box22006_13_gram30_rightRows.map Grid.ofRows
private theorem box22006_13_gram30_right_eq : splitChild? row22006Orientation.signs box22006_13_gram30_run0 0 0 6 11 (70676858697793) true = box22006_13_gram30_right := by decide +kernel

private def box22006_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram30_left.bind (run row22006Orientation.signs 32 0xa382a34282714231432121307120321071ba70a9b18661a421a4908343a2b1a2a142a0428042a13221303210a3b8b39898b682b6218642766184a16461b284602130321086a784a782b674a6b186a2762185a6b786b782b7b39785b674b682b6b27665b2))).map Grid.toRows)
private def box22006_13_gram31_run0 : Option (Grid 12) := box22006_13_gram31_run0Rows.map Grid.ofRows
private theorem box22006_13_gram31_run0_eq : (box22006_13_gram30_left.bind (run row22006Orientation.signs 32 0xa382a34282714231432121307120321071ba70a9b18661a421a4908343a2b1a2a142a0428042a13221303210a3b8b39898b682b6218642766184a16461b284602130321086a784a782b674a6b186a2762185a6b786b782b7b39785b674b682b6b27665b2)) = box22006_13_gram31_run0 := by decide +kernel

private def box22006_13_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram31_run0.bind (run row22006Orientation.signs 18 0xa382a34282714231432121307120321071ba70a9b18661a421a4908343a2b1a2a142a042))).map Grid.toRows)
private def box22006_13_gram31_run32 : Option (Grid 12) := box22006_13_gram31_run32Rows.map Grid.ofRows
private theorem box22006_13_gram31_run32_eq : (box22006_13_gram31_run0.bind (run row22006Orientation.signs 18 0xa382a34282714231432121307120321071ba70a9b18661a421a4908343a2b1a2a142a042)) = box22006_13_gram31_run32 := by decide +kernel

private theorem box22006_13_gram31_run : box22006_13_gram30_left.bind (run row22006Orientation.signs 50 0xa382a34282714231432121307120321071ba70a9b18661a421a4908343a2b1a2a142a0428042a13221303210a3b8b39898b682b6218642766184a16461b284602130321086a784a782b674a6b186a2762185a6b786b782b7b39785b674b682b6b27665b2) = box22006_13_gram31_run32 :=
  run_from_eq row22006Orientation.signs 32 18 0xa382a34282714231432121307120321071ba70a9b18661a421a4908343a2b1a2a142a0428042a13221303210a3b8b39898b682b6218642766184a16461b284602130321086a784a782b674a6b186a2762185a6b786b782b7b39785b674b682b6b27665b2 box22006_13_gram31_run0_eq (box22006_13_gram31_run32_eq)

def box22006_13_gram31 : Tree 12 := .close 50 0xa382a34282714231432121307120321071ba70a9b18661a421a4908343a2b1a2a142a0428042a13221303210a3b8b39898b682b6218642766184a16461b284602130321086a784a782b674a6b186a2762185a6b786b782b7b39785b674b682b6b27665b2
private theorem box22006_13_gram31_checked : box22006_13_gram31.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box22006_13_gram31_run (by decide +kernel)

private def box22006_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram30_right.bind (run row22006Orientation.signs 32 0x432132a0a390a340213043104210321021a443a290a240a2a092a04292a0a190a186a08642766184908361b2a0428042846021303210a3b884a798b674a6a27642762185a9b7a6b786b7b39797b674b692b682b6b276))).map Grid.toRows)
private def box22006_13_gram32_run0 : Option (Grid 12) := box22006_13_gram32_run0Rows.map Grid.ofRows
private theorem box22006_13_gram32_run0_eq : (box22006_13_gram30_right.bind (run row22006Orientation.signs 32 0x432132a0a390a340213043104210321021a443a290a240a2a092a04292a0a190a186a08642766184908361b2a0428042846021303210a3b884a798b674a6a27642762185a9b7a6b786b7b39797b674b692b682b6b276)) = box22006_13_gram32_run0 := by decide +kernel

private def box22006_13_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram32_run0.bind (run row22006Orientation.signs 11 0x432132a0a390a340213043104210321021a443a290a2))).map Grid.toRows)
private def box22006_13_gram32_run32 : Option (Grid 12) := box22006_13_gram32_run32Rows.map Grid.ofRows
private theorem box22006_13_gram32_run32_eq : (box22006_13_gram32_run0.bind (run row22006Orientation.signs 11 0x432132a0a390a340213043104210321021a443a290a2)) = box22006_13_gram32_run32 := by decide +kernel

private theorem box22006_13_gram32_run : box22006_13_gram30_right.bind (run row22006Orientation.signs 43 0x432132a0a390a340213043104210321021a443a290a240a2a092a04292a0a190a186a08642766184908361b2a0428042846021303210a3b884a798b674a6a27642762185a9b7a6b786b7b39797b674b692b682b6b276) = box22006_13_gram32_run32 :=
  run_from_eq row22006Orientation.signs 32 11 0x432132a0a390a340213043104210321021a443a290a240a2a092a04292a0a190a186a08642766184908361b2a0428042846021303210a3b884a798b674a6a27642762185a9b7a6b786b7b39797b674b692b682b6b276 box22006_13_gram32_run0_eq (box22006_13_gram32_run32_eq)

def box22006_13_gram32 : Tree 12 := .close 43 0x432132a0a390a340213043104210321021a443a290a240a2a092a04292a0a190a186a08642766184908361b2a0428042846021303210a3b884a798b674a6a27642762185a9b7a6b786b7b39797b674b692b682b6b276
private theorem box22006_13_gram32_checked : box22006_13_gram32.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box22006_13_gram32_run (by decide +kernel)

def box22006_13_gram30 : Tree 12 := .split 8 0x86a774a6a064a8b7a6b765b7a097b276 6 11 (70676858697793) box22006_13_gram31 box22006_13_gram32
private theorem box22006_13_gram30_checked : box22006_13_gram30.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box22006_13_gram30_run box22006_13_gram30_left_eq box22006_13_gram30_right_eq box22006_13_gram31_checked box22006_13_gram32_checked

private def box22006_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram29_right.bind (run row22006Orientation.signs 7 0x427684a274a6a276a8b7a6b786b7))).map Grid.toRows)
private def box22006_13_gram33_run0 : Option (Grid 12) := box22006_13_gram33_run0Rows.map Grid.ofRows
private theorem box22006_13_gram33_run0_eq : (box22006_13_gram29_right.bind (run row22006Orientation.signs 7 0x427684a274a6a276a8b7a6b786b7)) = box22006_13_gram33_run0 := by decide +kernel

private theorem box22006_13_gram33_run : box22006_13_gram29_right.bind (run row22006Orientation.signs 7 0x427684a274a6a276a8b7a6b786b7) = box22006_13_gram33_run0 :=
  box22006_13_gram33_run0_eq

private def box22006_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram33_run0 0 0 6 11 (70676858697793) false).map Grid.toRows)
private def box22006_13_gram33_left : Option (Grid 12) := box22006_13_gram33_leftRows.map Grid.ofRows
private theorem box22006_13_gram33_left_eq : splitChild? row22006Orientation.signs box22006_13_gram33_run0 0 0 6 11 (70676858697793) false = box22006_13_gram33_left := by decide +kernel

private def box22006_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram33_run0 0 0 6 11 (70676858697793) true).map Grid.toRows)
private def box22006_13_gram33_right : Option (Grid 12) := box22006_13_gram33_rightRows.map Grid.ofRows
private theorem box22006_13_gram33_right_eq : splitChild? row22006Orientation.signs box22006_13_gram33_run0 0 0 6 11 (70676858697793) true = box22006_13_gram33_right := by decide +kernel

private def box22006_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram33_left.bind (run row22006Orientation.signs 32 0xa382a34282a18241423143212130321021a484a243a2a142a13221303210a3b8b39898b682b621864276618484a284602130321086a774a62186a2766184a16484a26182a6b782b782b6b276))).map Grid.toRows)
private def box22006_13_gram34_run0 : Option (Grid 12) := box22006_13_gram34_run0Rows.map Grid.ofRows
private theorem box22006_13_gram34_run0_eq : (box22006_13_gram33_left.bind (run row22006Orientation.signs 32 0xa382a34282a18241423143212130321021a484a243a2a142a13221303210a3b8b39898b682b621864276618484a284602130321086a774a62186a2766184a16484a26182a6b782b782b6b276)) = box22006_13_gram34_run0 := by decide +kernel

private def box22006_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram34_run0.bind (run row22006Orientation.signs 6 0xa382a34282a1824142314321))).map Grid.toRows)
private def box22006_13_gram34_run32 : Option (Grid 12) := box22006_13_gram34_run32Rows.map Grid.ofRows
private theorem box22006_13_gram34_run32_eq : (box22006_13_gram34_run0.bind (run row22006Orientation.signs 6 0xa382a34282a1824142314321)) = box22006_13_gram34_run32 := by decide +kernel

private theorem box22006_13_gram34_run : box22006_13_gram33_left.bind (run row22006Orientation.signs 38 0xa382a34282a18241423143212130321021a484a243a2a142a13221303210a3b8b39898b682b621864276618484a284602130321086a774a62186a2766184a16484a26182a6b782b782b6b276) = box22006_13_gram34_run32 :=
  run_from_eq row22006Orientation.signs 32 6 0xa382a34282a18241423143212130321021a484a243a2a142a13221303210a3b8b39898b682b621864276618484a284602130321086a774a62186a2766184a16484a26182a6b782b782b6b276 box22006_13_gram34_run0_eq (box22006_13_gram34_run32_eq)

def box22006_13_gram34 : Tree 12 := .close 38 0xa382a34282a18241423143212130321021a484a243a2a142a13221303210a3b8b39898b682b621864276618484a284602130321086a774a62186a2766184a16484a26182a6b782b782b6b276
private theorem box22006_13_gram34_checked : box22006_13_gram34.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box22006_13_gram34_run (by decide +kernel)

private def box22006_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram33_right.bind (run row22006Orientation.signs 32 0xa89798a3a893a983a382a34282414231842143212130321021a484a243a2a13221303210a3b8b39898b682b6218642766184a16484a2618284212130321086a782b674a62186a2764276618461b284a28460a9b7a6b786b782b797b674b682b6b276))).map Grid.toRows)
private def box22006_13_gram35_run0 : Option (Grid 12) := box22006_13_gram35_run0Rows.map Grid.ofRows
private theorem box22006_13_gram35_run0_eq : (box22006_13_gram33_right.bind (run row22006Orientation.signs 32 0xa89798a3a893a983a382a34282414231842143212130321021a484a243a2a13221303210a3b8b39898b682b6218642766184a16484a2618284212130321086a782b674a62186a2764276618461b284a28460a9b7a6b786b782b797b674b682b6b276)) = box22006_13_gram35_run0 := by decide +kernel

private def box22006_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram35_run0.bind (run row22006Orientation.signs 17 0xa89798a3a893a983a382a34282414231842143212130321021a484a243a2a1322130))).map Grid.toRows)
private def box22006_13_gram35_run32 : Option (Grid 12) := box22006_13_gram35_run32Rows.map Grid.ofRows
private theorem box22006_13_gram35_run32_eq : (box22006_13_gram35_run0.bind (run row22006Orientation.signs 17 0xa89798a3a893a983a382a34282414231842143212130321021a484a243a2a1322130)) = box22006_13_gram35_run32 := by decide +kernel

private theorem box22006_13_gram35_run : box22006_13_gram33_right.bind (run row22006Orientation.signs 49 0xa89798a3a893a983a382a34282414231842143212130321021a484a243a2a13221303210a3b8b39898b682b6218642766184a16484a2618284212130321086a782b674a62186a2764276618461b284a28460a9b7a6b786b782b797b674b682b6b276) = box22006_13_gram35_run32 :=
  run_from_eq row22006Orientation.signs 32 17 0xa89798a3a893a983a382a34282414231842143212130321021a484a243a2a13221303210a3b8b39898b682b6218642766184a16484a2618284212130321086a782b674a62186a2764276618461b284a28460a9b7a6b786b782b797b674b682b6b276 box22006_13_gram35_run0_eq (box22006_13_gram35_run32_eq)

def box22006_13_gram35 : Tree 12 := .close 49 0xa89798a3a893a983a382a34282414231842143212130321021a484a243a2a13221303210a3b8b39898b682b6218642766184a16484a2618284212130321086a782b674a62186a2764276618461b284a28460a9b7a6b786b782b797b674b682b6b276
private theorem box22006_13_gram35_checked : box22006_13_gram35.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box22006_13_gram35_run (by decide +kernel)

def box22006_13_gram33 : Tree 12 := .split 7 0x427684a274a6a276a8b7a6b786b7 6 11 (70676858697793) box22006_13_gram34 box22006_13_gram35
private theorem box22006_13_gram33_checked : box22006_13_gram33.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box22006_13_gram33_run box22006_13_gram33_left_eq box22006_13_gram33_right_eq box22006_13_gram34_checked box22006_13_gram35_checked

def box22006_13_gram29 : Tree 12 := .split 6 0x7064a6b886b798a797b674b6 7 11 (-82698042254575) box22006_13_gram30 box22006_13_gram33
private theorem box22006_13_gram29_checked : box22006_13_gram29.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box22006_13_gram29_run box22006_13_gram29_left_eq box22006_13_gram29_right_eq box22006_13_gram30_checked box22006_13_gram33_checked

private def box22006_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram28_right.bind (run row22006Orientation.signs 4 0x706498a797b674b6))).map Grid.toRows)
private def box22006_13_gram36_run0 : Option (Grid 12) := box22006_13_gram36_run0Rows.map Grid.ofRows
private theorem box22006_13_gram36_run0_eq : (box22006_13_gram28_right.bind (run row22006Orientation.signs 4 0x706498a797b674b6)) = box22006_13_gram36_run0 := by decide +kernel

private theorem box22006_13_gram36_run : box22006_13_gram28_right.bind (run row22006Orientation.signs 4 0x706498a797b674b6) = box22006_13_gram36_run0 :=
  box22006_13_gram36_run0_eq

private def box22006_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram36_run0 0 0 7 11 (-82698042254575) false).map Grid.toRows)
private def box22006_13_gram36_left : Option (Grid 12) := box22006_13_gram36_leftRows.map Grid.ofRows
private theorem box22006_13_gram36_left_eq : splitChild? row22006Orientation.signs box22006_13_gram36_run0 0 0 7 11 (-82698042254575) false = box22006_13_gram36_left := by decide +kernel

private def box22006_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram36_run0 0 0 7 11 (-82698042254575) true).map Grid.toRows)
private def box22006_13_gram36_right : Option (Grid 12) := box22006_13_gram36_rightRows.map Grid.ofRows
private theorem box22006_13_gram36_right_eq : splitChild? row22006Orientation.signs box22006_13_gram36_run0 0 0 7 11 (-82698042254575) true = box22006_13_gram36_right := by decide +kernel

private def box22006_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram36_left.bind (run row22006Orientation.signs 32 0xa3b8b396218582a6a6b785b775626352a63265322130321063b9a3b8b396b386635221303210218585b775626532213063b9b3866352321021303210218582a6a8b7a6b765b7))).map Grid.toRows)
private def box22006_13_gram37_run0 : Option (Grid 12) := box22006_13_gram37_run0Rows.map Grid.ofRows
private theorem box22006_13_gram37_run0_eq : (box22006_13_gram36_left.bind (run row22006Orientation.signs 32 0xa3b8b396218582a6a6b785b775626352a63265322130321063b9a3b8b396b386635221303210218585b775626532213063b9b3866352321021303210218582a6a8b7a6b765b7)) = box22006_13_gram37_run0 := by decide +kernel

private def box22006_13_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram37_run0.bind (run row22006Orientation.signs 3 0xa3b8b3962185))).map Grid.toRows)
private def box22006_13_gram37_run32 : Option (Grid 12) := box22006_13_gram37_run32Rows.map Grid.ofRows
private theorem box22006_13_gram37_run32_eq : (box22006_13_gram37_run0.bind (run row22006Orientation.signs 3 0xa3b8b3962185)) = box22006_13_gram37_run32 := by decide +kernel

private theorem box22006_13_gram37_run : box22006_13_gram36_left.bind (run row22006Orientation.signs 35 0xa3b8b396218582a6a6b785b775626352a63265322130321063b9a3b8b396b386635221303210218585b775626532213063b9b3866352321021303210218582a6a8b7a6b765b7) = box22006_13_gram37_run32 :=
  run_from_eq row22006Orientation.signs 32 3 0xa3b8b396218582a6a6b785b775626352a63265322130321063b9a3b8b396b386635221303210218585b775626532213063b9b3866352321021303210218582a6a8b7a6b765b7 box22006_13_gram37_run0_eq (box22006_13_gram37_run32_eq)

private def box22006_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram37_run32 0 0 6 11 (86997053395469) false).map Grid.toRows)
private def box22006_13_gram37_left : Option (Grid 12) := box22006_13_gram37_leftRows.map Grid.ofRows
private theorem box22006_13_gram37_left_eq : splitChild? row22006Orientation.signs box22006_13_gram37_run32 0 0 6 11 (86997053395469) false = box22006_13_gram37_left := by decide +kernel

private def box22006_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram37_run32 0 0 6 11 (86997053395469) true).map Grid.toRows)
private def box22006_13_gram37_right : Option (Grid 12) := box22006_13_gram37_rightRows.map Grid.ofRows
private theorem box22006_13_gram37_right_eq : splitChild? row22006Orientation.signs box22006_13_gram37_run32 0 0 6 11 (86997053395469) true = box22006_13_gram37_right := by decide +kernel

private def box22006_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram37_left.bind (run row22006Orientation.signs 11 0x43212130321032b992b6b386b27643a2635221303210))).map Grid.toRows)
private def box22006_13_gram38_run0 : Option (Grid 12) := box22006_13_gram38_run0Rows.map Grid.ofRows
private theorem box22006_13_gram38_run0_eq : (box22006_13_gram37_left.bind (run row22006Orientation.signs 11 0x43212130321032b992b6b386b27643a2635221303210)) = box22006_13_gram38_run0 := by decide +kernel

private theorem box22006_13_gram38_run : box22006_13_gram37_left.bind (run row22006Orientation.signs 11 0x43212130321032b992b6b386b27643a2635221303210) = box22006_13_gram38_run0 :=
  box22006_13_gram38_run0_eq

def box22006_13_gram38 : Tree 12 := .close 11 0x43212130321032b992b6b386b27643a2635221303210
private theorem box22006_13_gram38_checked : box22006_13_gram38.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram37_left = true :=
  Tree.checkToFrom_close_eq box22006_13_gram38_run (by decide +kernel)

private def box22006_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram37_right.bind (run row22006Orientation.signs 4 0x312032b992b6b276))).map Grid.toRows)
private def box22006_13_gram39_run0 : Option (Grid 12) := box22006_13_gram39_run0Rows.map Grid.ofRows
private theorem box22006_13_gram39_run0_eq : (box22006_13_gram37_right.bind (run row22006Orientation.signs 4 0x312032b992b6b276)) = box22006_13_gram39_run0 := by decide +kernel

private theorem box22006_13_gram39_run : box22006_13_gram37_right.bind (run row22006Orientation.signs 4 0x312032b992b6b276) = box22006_13_gram39_run0 :=
  box22006_13_gram39_run0_eq

def box22006_13_gram39 : Tree 12 := .close 4 0x312032b992b6b276
private theorem box22006_13_gram39_checked : box22006_13_gram39.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram37_right = true :=
  Tree.checkToFrom_close_eq box22006_13_gram39_run (by decide +kernel)

def box22006_13_gram37 : Tree 12 := .split 35 0xa3b8b396218582a6a6b785b775626352a63265322130321063b9a3b8b396b386635221303210218585b775626532213063b9b3866352321021303210218582a6a8b7a6b765b7 6 11 (86997053395469) box22006_13_gram38 box22006_13_gram39
private theorem box22006_13_gram37_checked : box22006_13_gram37.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box22006_13_gram37_run box22006_13_gram37_left_eq box22006_13_gram37_right_eq box22006_13_gram38_checked box22006_13_gram39_checked

private def box22006_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram36_right.bind (run row22006Orientation.signs 17 0x908380a6a08680a6a042a276a064a6b7b042a6b8a9b7a8b798b786b7a09797b6b276))).map Grid.toRows)
private def box22006_13_gram40_run0 : Option (Grid 12) := box22006_13_gram40_run0Rows.map Grid.ofRows
private theorem box22006_13_gram40_run0_eq : (box22006_13_gram36_right.bind (run row22006Orientation.signs 17 0x908380a6a08680a6a042a276a064a6b7b042a6b8a9b7a8b798b786b7a09797b6b276)) = box22006_13_gram40_run0 := by decide +kernel

private theorem box22006_13_gram40_run : box22006_13_gram36_right.bind (run row22006Orientation.signs 17 0x908380a6a08680a6a042a276a064a6b7b042a6b8a9b7a8b798b786b7a09797b6b276) = box22006_13_gram40_run0 :=
  box22006_13_gram40_run0_eq

private def box22006_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram40_run0 0 0 6 11 (86997053395469) false).map Grid.toRows)
private def box22006_13_gram40_left : Option (Grid 12) := box22006_13_gram40_leftRows.map Grid.ofRows
private theorem box22006_13_gram40_left_eq : splitChild? row22006Orientation.signs box22006_13_gram40_run0 0 0 6 11 (86997053395469) false = box22006_13_gram40_left := by decide +kernel

private def box22006_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram40_run0 0 0 6 11 (86997053395469) true).map Grid.toRows)
private def box22006_13_gram40_right : Option (Grid 12) := box22006_13_gram40_rightRows.map Grid.ofRows
private theorem box22006_13_gram40_right_eq : splitChild? row22006Orientation.signs box22006_13_gram40_run0 0 0 6 11 (86997053395469) true = box22006_13_gram40_right := by decide +kernel

private def box22006_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram40_left.bind (run row22006Orientation.signs 28 0x312032b9b296b38621a463a292a042a032a0a640a130a06460a2a09292a0a3b8b398a086a2769083a9b798b7a6b786b798b697b692b6b276))).map Grid.toRows)
private def box22006_13_gram41_run0 : Option (Grid 12) := box22006_13_gram41_run0Rows.map Grid.ofRows
private theorem box22006_13_gram41_run0_eq : (box22006_13_gram40_left.bind (run row22006Orientation.signs 28 0x312032b9b296b38621a463a292a042a032a0a640a130a06460a2a09292a0a3b8b398a086a2769083a9b798b7a6b786b798b697b692b6b276)) = box22006_13_gram41_run0 := by decide +kernel

private theorem box22006_13_gram41_run : box22006_13_gram40_left.bind (run row22006Orientation.signs 28 0x312032b9b296b38621a463a292a042a032a0a640a130a06460a2a09292a0a3b8b398a086a2769083a9b798b7a6b786b798b697b692b6b276) = box22006_13_gram41_run0 :=
  box22006_13_gram41_run0_eq

def box22006_13_gram41 : Tree 12 := .close 28 0x312032b9b296b38621a463a292a042a032a0a640a130a06460a2a09292a0a3b8b398a086a2769083a9b798b7a6b786b798b697b692b6b276
private theorem box22006_13_gram41_checked : box22006_13_gram41.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram40_left = true :=
  Tree.checkToFrom_close_eq box22006_13_gram41_run (by decide +kernel)

private def box22006_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram40_right.bind (run row22006Orientation.signs 11 0xa672a290a9b7a6b7a297a09797b692b670b6b096b276))).map Grid.toRows)
private def box22006_13_gram42_run0 : Option (Grid 12) := box22006_13_gram42_run0Rows.map Grid.ofRows
private theorem box22006_13_gram42_run0_eq : (box22006_13_gram40_right.bind (run row22006Orientation.signs 11 0xa672a290a9b7a6b7a297a09797b692b670b6b096b276)) = box22006_13_gram42_run0 := by decide +kernel

private theorem box22006_13_gram42_run : box22006_13_gram40_right.bind (run row22006Orientation.signs 11 0xa672a290a9b7a6b7a297a09797b692b670b6b096b276) = box22006_13_gram42_run0 :=
  box22006_13_gram42_run0_eq

def box22006_13_gram42 : Tree 12 := .close 11 0xa672a290a9b7a6b7a297a09797b692b670b6b096b276
private theorem box22006_13_gram42_checked : box22006_13_gram42.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram40_right = true :=
  Tree.checkToFrom_close_eq box22006_13_gram42_run (by decide +kernel)

def box22006_13_gram40 : Tree 12 := .split 17 0x908380a6a08680a6a042a276a064a6b7b042a6b8a9b7a8b798b786b7a09797b6b276 6 11 (86997053395469) box22006_13_gram41 box22006_13_gram42
private theorem box22006_13_gram40_checked : box22006_13_gram40.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram36_right = true :=
  Tree.checkToFrom_split_eq box22006_13_gram40_run box22006_13_gram40_left_eq box22006_13_gram40_right_eq box22006_13_gram41_checked box22006_13_gram42_checked

def box22006_13_gram36 : Tree 12 := .split 4 0x706498a797b674b6 7 11 (-82698042254575) box22006_13_gram37 box22006_13_gram40
private theorem box22006_13_gram36_checked : box22006_13_gram36.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box22006_13_gram36_run box22006_13_gram36_left_eq box22006_13_gram36_right_eq box22006_13_gram37_checked box22006_13_gram40_checked

def box22006_13_gram28 : Tree 12 := .split 1 0xa8b7 6 11 (78836956046631) box22006_13_gram29 box22006_13_gram36
private theorem box22006_13_gram28_checked : box22006_13_gram28.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box22006_13_gram28_run box22006_13_gram28_left_eq box22006_13_gram28_right_eq box22006_13_gram29_checked box22006_13_gram36_checked

def box22006_13_gram22 : Tree 12 := .split 0 0x0 7 11 (-93262376314769) box22006_13_gram23 box22006_13_gram28
theorem box22006_13_gram22_checked : box22006_13_gram22.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box22006_13_gram22_run box22006_13_gram22_left_eq box22006_13_gram22_right_eq box22006_13_gram23_checked box22006_13_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

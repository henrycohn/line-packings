module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

/-! # Gram checks for row 19941 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_24_gram282_run : box19941_24_gram270_right.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram270_right :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram270_right

private def box19941_24_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram270_right 0 0 1 11 (83406183512805) false).map Grid.toRows)
private def box19941_24_gram282_left : Option (Grid 12) := box19941_24_gram282_leftRows.map Grid.ofRows
private theorem box19941_24_gram282_left_eq : splitChild? row19941Orientation.signs box19941_24_gram270_right 0 0 1 11 (83406183512805) false = box19941_24_gram282_left := by decide +kernel

private def box19941_24_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram270_right 0 0 1 11 (83406183512805) true).map Grid.toRows)
private def box19941_24_gram282_right : Option (Grid 12) := box19941_24_gram282_rightRows.map Grid.ofRows
private theorem box19941_24_gram282_right_eq : splitChild? row19941Orientation.signs box19941_24_gram270_right 0 0 1 11 (83406183512805) true = box19941_24_gram282_right := by decide +kernel

private def box19941_24_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram282_left.bind (run row19941Orientation.signs 6 0x435175baa5b454b1b051b731))).map Grid.toRows)
private def box19941_24_gram283_run0 : Option (Grid 12) := box19941_24_gram283_run0Rows.map Grid.ofRows
private theorem box19941_24_gram283_run0_eq : (box19941_24_gram282_left.bind (run row19941Orientation.signs 6 0x435175baa5b454b1b051b731)) = box19941_24_gram283_run0 := by decide +kernel

private theorem box19941_24_gram283_run : box19941_24_gram282_left.bind (run row19941Orientation.signs 6 0x435175baa5b454b1b051b731) = box19941_24_gram283_run0 :=
  box19941_24_gram283_run0_eq

private def box19941_24_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram283_run0 0 0 3 11 (-106133392324147) false).map Grid.toRows)
private def box19941_24_gram283_left : Option (Grid 12) := box19941_24_gram283_leftRows.map Grid.ofRows
private theorem box19941_24_gram283_left_eq : splitChild? row19941Orientation.signs box19941_24_gram283_run0 0 0 3 11 (-106133392324147) false = box19941_24_gram283_left := by decide +kernel

private def box19941_24_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram283_run0 0 0 3 11 (-106133392324147) true).map Grid.toRows)
private def box19941_24_gram283_right : Option (Grid 12) := box19941_24_gram283_rightRows.map Grid.ofRows
private theorem box19941_24_gram283_right_eq : splitChild? row19941Orientation.signs box19941_24_gram283_run0 0 0 3 11 (-106133392324147) true = box19941_24_gram283_right := by decide +kernel

private def box19941_24_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram283_left.bind (run row19941Orientation.signs 8 0x6520605250b1b073708187b381b3b731))).map Grid.toRows)
private def box19941_24_gram284_run0 : Option (Grid 12) := box19941_24_gram284_run0Rows.map Grid.ofRows
private theorem box19941_24_gram284_run0_eq : (box19941_24_gram283_left.bind (run row19941Orientation.signs 8 0x6520605250b1b073708187b381b3b731)) = box19941_24_gram284_run0 := by decide +kernel

private theorem box19941_24_gram284_run : box19941_24_gram283_left.bind (run row19941Orientation.signs 8 0x6520605250b1b073708187b381b3b731) = box19941_24_gram284_run0 :=
  box19941_24_gram284_run0_eq

private def box19941_24_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram284_run0 0 0 4 11 (60678974701466) false).map Grid.toRows)
private def box19941_24_gram284_left : Option (Grid 12) := box19941_24_gram284_leftRows.map Grid.ofRows
private theorem box19941_24_gram284_left_eq : splitChild? row19941Orientation.signs box19941_24_gram284_run0 0 0 4 11 (60678974701466) false = box19941_24_gram284_left := by decide +kernel

private def box19941_24_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram284_run0 0 0 4 11 (60678974701466) true).map Grid.toRows)
private def box19941_24_gram284_right : Option (Grid 12) := box19941_24_gram284_rightRows.map Grid.ofRows
private theorem box19941_24_gram284_right_eq : splitChild? row19941Orientation.signs box19941_24_gram284_run0 0 0 4 11 (60678974701466) true = box19941_24_gram284_right := by decide +kernel

private def box19941_24_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram284_left.bind (run row19941Orientation.signs 17 0xb6a7a653615265326320605250b1b0737051a34175ba71baa5b4a1b4653254b16320))).map Grid.toRows)
private def box19941_24_gram285_run0 : Option (Grid 12) := box19941_24_gram285_run0Rows.map Grid.ofRows
private theorem box19941_24_gram285_run0_eq : (box19941_24_gram284_left.bind (run row19941Orientation.signs 17 0xb6a7a653615265326320605250b1b0737051a34175ba71baa5b4a1b4653254b16320)) = box19941_24_gram285_run0 := by decide +kernel

private theorem box19941_24_gram285_run : box19941_24_gram284_left.bind (run row19941Orientation.signs 17 0xb6a7a653615265326320605250b1b0737051a34175ba71baa5b4a1b4653254b16320) = box19941_24_gram285_run0 :=
  box19941_24_gram285_run0_eq

private def box19941_24_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram285_run0 0 0 1 11 (77724381309970) false).map Grid.toRows)
private def box19941_24_gram285_left : Option (Grid 12) := box19941_24_gram285_leftRows.map Grid.ofRows
private theorem box19941_24_gram285_left_eq : splitChild? row19941Orientation.signs box19941_24_gram285_run0 0 0 1 11 (77724381309970) false = box19941_24_gram285_left := by decide +kernel

private def box19941_24_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram285_run0 0 0 1 11 (77724381309970) true).map Grid.toRows)
private def box19941_24_gram285_right : Option (Grid 12) := box19941_24_gram285_rightRows.map Grid.ofRows
private theorem box19941_24_gram285_right_eq : splitChild? row19941Orientation.signs box19941_24_gram285_run0 0 0 1 11 (77724381309970) true = box19941_24_gram285_right := by decide +kernel

private def box19941_24_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram285_left.bind (run row19941Orientation.signs 15 0x60526532635161b0654060b4605264b154b150b140b1b671b051b031b730))).map Grid.toRows)
private def box19941_24_gram286_run0 : Option (Grid 12) := box19941_24_gram286_run0Rows.map Grid.ofRows
private theorem box19941_24_gram286_run0_eq : (box19941_24_gram285_left.bind (run row19941Orientation.signs 15 0x60526532635161b0654060b4605264b154b150b140b1b671b051b031b730)) = box19941_24_gram286_run0 := by decide +kernel

private theorem box19941_24_gram286_run : box19941_24_gram285_left.bind (run row19941Orientation.signs 15 0x60526532635161b0654060b4605264b154b150b140b1b671b051b031b730) = box19941_24_gram286_run0 :=
  box19941_24_gram286_run0_eq

def box19941_24_gram286 : Tree 12 := .close 15 0x60526532635161b0654060b4605264b154b150b140b1b671b051b031b730
private theorem box19941_24_gram286_checked : box19941_24_gram286.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram285_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram286_run (by decide +kernel)

private def box19941_24_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram285_right.bind (run row19941Orientation.signs 17 0xa34160b450b140b1b6714351a051b73071baa5b4a1b4b073605254b170b150b1b051))).map Grid.toRows)
private def box19941_24_gram287_run0 : Option (Grid 12) := box19941_24_gram287_run0Rows.map Grid.ofRows
private theorem box19941_24_gram287_run0_eq : (box19941_24_gram285_right.bind (run row19941Orientation.signs 17 0xa34160b450b140b1b6714351a051b73071baa5b4a1b4b073605254b170b150b1b051)) = box19941_24_gram287_run0 := by decide +kernel

private theorem box19941_24_gram287_run : box19941_24_gram285_right.bind (run row19941Orientation.signs 17 0xa34160b450b140b1b6714351a051b73071baa5b4a1b4b073605254b170b150b1b051) = box19941_24_gram287_run0 :=
  box19941_24_gram287_run0_eq

private def box19941_24_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram287_run0 0 0 3 11 (-111815194526982) false).map Grid.toRows)
private def box19941_24_gram287_left : Option (Grid 12) := box19941_24_gram287_leftRows.map Grid.ofRows
private theorem box19941_24_gram287_left_eq : splitChild? row19941Orientation.signs box19941_24_gram287_run0 0 0 3 11 (-111815194526982) false = box19941_24_gram287_left := by decide +kernel

private def box19941_24_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram287_run0 0 0 3 11 (-111815194526982) true).map Grid.toRows)
private def box19941_24_gram287_right : Option (Grid 12) := box19941_24_gram287_rightRows.map Grid.ofRows
private theorem box19941_24_gram287_right_eq : splitChild? row19941Orientation.signs box19941_24_gram287_run0 0 0 3 11 (-111815194526982) true = box19941_24_gram287_right := by decide +kernel

private def box19941_24_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram287_left.bind (run row19941Orientation.signs 32 0x908490626052653292b184b063b091b08490b980b940b26560b480949062605265329271976172616351b68061802130321061b460b4869491849084725321536052653297816351b251904184b064b0b680618021303210869491848173807321536052653250b140b1534184b064b0632043ba71bab6a787b381b380b370b3b07360526532b671b731a63063206120))).map Grid.toRows)
private def box19941_24_gram288_run0 : Option (Grid 12) := box19941_24_gram288_run0Rows.map Grid.ofRows
private theorem box19941_24_gram288_run0_eq : (box19941_24_gram287_left.bind (run row19941Orientation.signs 32 0x908490626052653292b184b063b091b08490b980b940b26560b480949062605265329271976172616351b68061802130321061b460b4869491849084725321536052653297816351b251904184b064b0b680618021303210869491848173807321536052653250b140b1534184b064b0632043ba71bab6a787b381b380b370b3b07360526532b671b731a63063206120)) = box19941_24_gram288_run0 := by decide +kernel

private def box19941_24_gram288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram288_run0.bind (run row19941Orientation.signs 32 0x908490626052653292b184b063b091b08490b980b940b26560b480949062605265329271976172616351b68061802130321061b460b4869491849084725321536052653297816351b251904184b064b0))).map Grid.toRows)
private def box19941_24_gram288_run32 : Option (Grid 12) := box19941_24_gram288_run32Rows.map Grid.ofRows
private theorem box19941_24_gram288_run32_eq : (box19941_24_gram288_run0.bind (run row19941Orientation.signs 32 0x908490626052653292b184b063b091b08490b980b940b26560b480949062605265329271976172616351b68061802130321061b460b4869491849084725321536052653297816351b251904184b064b0)) = box19941_24_gram288_run32 := by decide +kernel

private def box19941_24_gram288_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram288_run32.bind (run row19941Orientation.signs 8 0x908490626052653292b184b063b091b0))).map Grid.toRows)
private def box19941_24_gram288_run64 : Option (Grid 12) := box19941_24_gram288_run64Rows.map Grid.ofRows
private theorem box19941_24_gram288_run64_eq : (box19941_24_gram288_run32.bind (run row19941Orientation.signs 8 0x908490626052653292b184b063b091b0)) = box19941_24_gram288_run64 := by decide +kernel

private theorem box19941_24_gram288_run : box19941_24_gram287_left.bind (run row19941Orientation.signs 72 0x908490626052653292b184b063b091b08490b980b940b26560b480949062605265329271976172616351b68061802130321061b460b4869491849084725321536052653297816351b251904184b064b0b680618021303210869491848173807321536052653250b140b1534184b064b0632043ba71bab6a787b381b380b370b3b07360526532b671b731a63063206120) = box19941_24_gram288_run64 :=
  run_from_eq row19941Orientation.signs 32 40 0x908490626052653292b184b063b091b08490b980b940b26560b480949062605265329271976172616351b68061802130321061b460b4869491849084725321536052653297816351b251904184b064b0b680618021303210869491848173807321536052653250b140b1534184b064b0632043ba71bab6a787b381b380b370b3b07360526532b671b731a63063206120 box19941_24_gram288_run0_eq (run_from_eq row19941Orientation.signs 32 8 0x908490626052653292b184b063b091b08490b980b940b26560b480949062605265329271976172616351b68061802130321061b460b4869491849084725321536052653297816351b251904184b064b0 box19941_24_gram288_run32_eq (box19941_24_gram288_run64_eq))

def box19941_24_gram288 : Tree 12 := .close 72 0x908490626052653292b184b063b091b08490b980b940b26560b480949062605265329271976172616351b68061802130321061b460b4869491849084725321536052653297816351b251904184b064b0b680618021303210869491848173807321536052653250b140b1534184b064b0632043ba71bab6a787b381b380b370b3b07360526532b671b731a63063206120
private theorem box19941_24_gram288_checked : box19941_24_gram288.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram287_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram288_run (by decide +kernel)

private def box19941_24_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram287_right.bind (run row19941Orientation.signs 8 0x6540652060b4605250b140b1b03164b0))).map Grid.toRows)
private def box19941_24_gram289_run0 : Option (Grid 12) := box19941_24_gram289_run0Rows.map Grid.ofRows
private theorem box19941_24_gram289_run0_eq : (box19941_24_gram287_right.bind (run row19941Orientation.signs 8 0x6540652060b4605250b140b1b03164b0)) = box19941_24_gram289_run0 := by decide +kernel

private theorem box19941_24_gram289_run : box19941_24_gram287_right.bind (run row19941Orientation.signs 8 0x6540652060b4605250b140b1b03164b0) = box19941_24_gram289_run0 :=
  box19941_24_gram289_run0_eq

def box19941_24_gram289 : Tree 12 := .close 8 0x6540652060b4605250b140b1b03164b0
private theorem box19941_24_gram289_checked : box19941_24_gram289.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram287_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram289_run (by decide +kernel)

def box19941_24_gram287 : Tree 12 := .split 17 0xa34160b450b140b1b6714351a051b73071baa5b4a1b4b073605254b170b150b1b051 3 11 (-111815194526982) box19941_24_gram288 box19941_24_gram289
private theorem box19941_24_gram287_checked : box19941_24_gram287.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram285_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram287_run box19941_24_gram287_left_eq box19941_24_gram287_right_eq box19941_24_gram288_checked box19941_24_gram289_checked

def box19941_24_gram285 : Tree 12 := .split 17 0xb6a7a653615265326320605250b1b0737051a34175ba71baa5b4a1b4653254b16320 1 11 (77724381309970) box19941_24_gram286 box19941_24_gram287
private theorem box19941_24_gram285_checked : box19941_24_gram285.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram284_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram285_run box19941_24_gram285_left_eq box19941_24_gram285_right_eq box19941_24_gram286_checked box19941_24_gram287_checked

private def box19941_24_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram284_right.bind (run row19941Orientation.signs 8 0x605250b1b073703171baa1b465326320))).map Grid.toRows)
private def box19941_24_gram290_run0 : Option (Grid 12) := box19941_24_gram290_run0Rows.map Grid.ofRows
private theorem box19941_24_gram290_run0_eq : (box19941_24_gram284_right.bind (run row19941Orientation.signs 8 0x605250b1b073703171baa1b465326320)) = box19941_24_gram290_run0 := by decide +kernel

private theorem box19941_24_gram290_run : box19941_24_gram284_right.bind (run row19941Orientation.signs 8 0x605250b1b073703171baa1b465326320) = box19941_24_gram290_run0 :=
  box19941_24_gram290_run0_eq

private def box19941_24_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram290_run0 0 0 4 11 (66360776904301) false).map Grid.toRows)
private def box19941_24_gram290_left : Option (Grid 12) := box19941_24_gram290_leftRows.map Grid.ofRows
private theorem box19941_24_gram290_left_eq : splitChild? row19941Orientation.signs box19941_24_gram290_run0 0 0 4 11 (66360776904301) false = box19941_24_gram290_left := by decide +kernel

private def box19941_24_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram290_run0 0 0 4 11 (66360776904301) true).map Grid.toRows)
private def box19941_24_gram290_right : Option (Grid 12) := box19941_24_gram290_rightRows.map Grid.ofRows
private theorem box19941_24_gram290_right_eq : splitChild? row19941Orientation.signs box19941_24_gram290_run0 0 0 4 11 (66360776904301) true = box19941_24_gram290_right := by decide +kernel

private def box19941_24_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram290_left.bind (run row19941Orientation.signs 32 0x637561b46152653275b164b1b6a1b67171ba637561b4b7546152653275b164b1b67174ba71ba6375b7546152653275b174ba71ba6375b754653274bab6a76375b754a653653274ba6375b75465326370703175ba74ba71baa5b4a3b4a1b474b154b1))).map Grid.toRows)
private def box19941_24_gram291_run0 : Option (Grid 12) := box19941_24_gram291_run0Rows.map Grid.ofRows
private theorem box19941_24_gram291_run0_eq : (box19941_24_gram290_left.bind (run row19941Orientation.signs 32 0x637561b46152653275b164b1b6a1b67171ba637561b4b7546152653275b164b1b67174ba71ba6375b7546152653275b174ba71ba6375b754653274bab6a76375b754a653653274ba6375b75465326370703175ba74ba71baa5b4a3b4a1b474b154b1)) = box19941_24_gram291_run0 := by decide +kernel

private def box19941_24_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram291_run0.bind (run row19941Orientation.signs 17 0x637561b46152653275b164b1b6a1b67171ba637561b4b7546152653275b164b1b671))).map Grid.toRows)
private def box19941_24_gram291_run32 : Option (Grid 12) := box19941_24_gram291_run32Rows.map Grid.ofRows
private theorem box19941_24_gram291_run32_eq : (box19941_24_gram291_run0.bind (run row19941Orientation.signs 17 0x637561b46152653275b164b1b6a1b67171ba637561b4b7546152653275b164b1b671)) = box19941_24_gram291_run32 := by decide +kernel

private theorem box19941_24_gram291_run : box19941_24_gram290_left.bind (run row19941Orientation.signs 49 0x637561b46152653275b164b1b6a1b67171ba637561b4b7546152653275b164b1b67174ba71ba6375b7546152653275b174ba71ba6375b754653274bab6a76375b754a653653274ba6375b75465326370703175ba74ba71baa5b4a3b4a1b474b154b1) = box19941_24_gram291_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0x637561b46152653275b164b1b6a1b67171ba637561b4b7546152653275b164b1b67174ba71ba6375b7546152653275b174ba71ba6375b754653274bab6a76375b754a653653274ba6375b75465326370703175ba74ba71baa5b4a3b4a1b474b154b1 box19941_24_gram291_run0_eq (box19941_24_gram291_run32_eq)

private def box19941_24_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram291_run32 0 0 1 11 (77724381309970) false).map Grid.toRows)
private def box19941_24_gram291_left : Option (Grid 12) := box19941_24_gram291_leftRows.map Grid.ofRows
private theorem box19941_24_gram291_left_eq : splitChild? row19941Orientation.signs box19941_24_gram291_run32 0 0 1 11 (77724381309970) false = box19941_24_gram291_left := by decide +kernel

private def box19941_24_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram291_run32 0 0 1 11 (77724381309970) true).map Grid.toRows)
private def box19941_24_gram291_right : Option (Grid 12) := box19941_24_gram291_rightRows.map Grid.ofRows
private theorem box19941_24_gram291_right_eq : splitChild? row19941Orientation.signs box19941_24_gram291_run32 0 0 1 11 (77724381309970) true = box19941_24_gram291_right := by decide +kernel

private def box19941_24_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram291_left.bind (run row19941Orientation.signs 7 0x6540652060b4605250b140b1b031))).map Grid.toRows)
private def box19941_24_gram292_run0 : Option (Grid 12) := box19941_24_gram292_run0Rows.map Grid.ofRows
private theorem box19941_24_gram292_run0_eq : (box19941_24_gram291_left.bind (run row19941Orientation.signs 7 0x6540652060b4605250b140b1b031)) = box19941_24_gram292_run0 := by decide +kernel

private theorem box19941_24_gram292_run : box19941_24_gram291_left.bind (run row19941Orientation.signs 7 0x6540652060b4605250b140b1b031) = box19941_24_gram292_run0 :=
  box19941_24_gram292_run0_eq

def box19941_24_gram292 : Tree 12 := .close 7 0x6540652060b4605250b140b1b031
private theorem box19941_24_gram292_checked : box19941_24_gram292.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram291_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram292_run (by decide +kernel)

private def box19941_24_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram291_right.bind (run row19941Orientation.signs 32 0x60a7a0b4b054a054b063506260526532b6a1637061b460b4b6546152653264b1b6a170316370613071bab6a7a6756375a5b4a1b461b4a0b460b4b754a654a65360526532a5b175b174b164b154b150b140b1b6a1b671b7317031))).map Grid.toRows)
private def box19941_24_gram293_run0 : Option (Grid 12) := box19941_24_gram293_run0Rows.map Grid.ofRows
private theorem box19941_24_gram293_run0_eq : (box19941_24_gram291_right.bind (run row19941Orientation.signs 32 0x60a7a0b4b054a054b063506260526532b6a1637061b460b4b6546152653264b1b6a170316370613071bab6a7a6756375a5b4a1b461b4a0b460b4b754a654a65360526532a5b175b174b164b154b150b140b1b6a1b671b7317031)) = box19941_24_gram293_run0 := by decide +kernel

private def box19941_24_gram293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram293_run0.bind (run row19941Orientation.signs 13 0x60a7a0b4b054a054b063506260526532b6a1637061b460b4b654))).map Grid.toRows)
private def box19941_24_gram293_run32 : Option (Grid 12) := box19941_24_gram293_run32Rows.map Grid.ofRows
private theorem box19941_24_gram293_run32_eq : (box19941_24_gram293_run0.bind (run row19941Orientation.signs 13 0x60a7a0b4b054a054b063506260526532b6a1637061b460b4b654)) = box19941_24_gram293_run32 := by decide +kernel

private theorem box19941_24_gram293_run : box19941_24_gram291_right.bind (run row19941Orientation.signs 45 0x60a7a0b4b054a054b063506260526532b6a1637061b460b4b6546152653264b1b6a170316370613071bab6a7a6756375a5b4a1b461b4a0b460b4b754a654a65360526532a5b175b174b164b154b150b140b1b6a1b671b7317031) = box19941_24_gram293_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x60a7a0b4b054a054b063506260526532b6a1637061b460b4b6546152653264b1b6a170316370613071bab6a7a6756375a5b4a1b461b4a0b460b4b754a654a65360526532a5b175b174b164b154b150b140b1b6a1b671b7317031 box19941_24_gram293_run0_eq (box19941_24_gram293_run32_eq)

def box19941_24_gram293 : Tree 12 := .close 45 0x60a7a0b4b054a054b063506260526532b6a1637061b460b4b6546152653264b1b6a170316370613071bab6a7a6756375a5b4a1b461b4a0b460b4b754a654a65360526532a5b175b174b164b154b150b140b1b6a1b671b7317031
private theorem box19941_24_gram293_checked : box19941_24_gram293.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram291_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram293_run (by decide +kernel)

def box19941_24_gram291 : Tree 12 := .split 49 0x637561b46152653275b164b1b6a1b67171ba637561b4b7546152653275b164b1b67174ba71ba6375b7546152653275b174ba71ba6375b754653274bab6a76375b754a653653274ba6375b75465326370703175ba74ba71baa5b4a3b4a1b474b154b1 1 11 (77724381309970) box19941_24_gram292 box19941_24_gram293
private theorem box19941_24_gram291_checked : box19941_24_gram291.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram290_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram291_run box19941_24_gram291_left_eq box19941_24_gram291_right_eq box19941_24_gram292_checked box19941_24_gram293_checked

private def box19941_24_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram290_right.bind (run row19941Orientation.signs 32 0x654164b0b630b6a761a76497a6756375976575b495a4a9749574b073a653653297b174b1b7a174a16371b7416370612074a561756075a3b475a1703175ba71baa9b4a5b4a1b454b1))).map Grid.toRows)
private def box19941_24_gram294_run0 : Option (Grid 12) := box19941_24_gram294_run0Rows.map Grid.ofRows
private theorem box19941_24_gram294_run0_eq : (box19941_24_gram290_right.bind (run row19941Orientation.signs 32 0x654164b0b630b6a761a76497a6756375976575b495a4a9749574b073a653653297b174b1b7a174a16371b7416370612074a561756075a3b475a1703175ba71baa9b4a5b4a1b454b1)) = box19941_24_gram294_run0 := by decide +kernel

private def box19941_24_gram294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram294_run0.bind (run row19941Orientation.signs 4 0x654164b0b630b6a7))).map Grid.toRows)
private def box19941_24_gram294_run32 : Option (Grid 12) := box19941_24_gram294_run32Rows.map Grid.ofRows
private theorem box19941_24_gram294_run32_eq : (box19941_24_gram294_run0.bind (run row19941Orientation.signs 4 0x654164b0b630b6a7)) = box19941_24_gram294_run32 := by decide +kernel

private theorem box19941_24_gram294_run : box19941_24_gram290_right.bind (run row19941Orientation.signs 36 0x654164b0b630b6a761a76497a6756375976575b495a4a9749574b073a653653297b174b1b7a174a16371b7416370612074a561756075a3b475a1703175ba71baa9b4a5b4a1b454b1) = box19941_24_gram294_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x654164b0b630b6a761a76497a6756375976575b495a4a9749574b073a653653297b174b1b7a174a16371b7416370612074a561756075a3b475a1703175ba71baa9b4a5b4a1b454b1 box19941_24_gram294_run0_eq (box19941_24_gram294_run32_eq)

def box19941_24_gram294 : Tree 12 := .close 36 0x654164b0b630b6a761a76497a6756375976575b495a4a9749574b073a653653297b174b1b7a174a16371b7416370612074a561756075a3b475a1703175ba71baa9b4a5b4a1b454b1
private theorem box19941_24_gram294_checked : box19941_24_gram294.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram290_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram294_run (by decide +kernel)

def box19941_24_gram290 : Tree 12 := .split 8 0x605250b1b073703171baa1b465326320 4 11 (66360776904301) box19941_24_gram291 box19941_24_gram294
private theorem box19941_24_gram290_checked : box19941_24_gram290.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram284_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram290_run box19941_24_gram290_left_eq box19941_24_gram290_right_eq box19941_24_gram291_checked box19941_24_gram294_checked

def box19941_24_gram284 : Tree 12 := .split 8 0x6520605250b1b073708187b381b3b731 4 11 (60678974701466) box19941_24_gram285 box19941_24_gram290
private theorem box19941_24_gram284_checked : box19941_24_gram284.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram283_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram284_run box19941_24_gram284_left_eq box19941_24_gram284_right_eq box19941_24_gram285_checked box19941_24_gram290_checked

private def box19941_24_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram283_right.bind (run row19941Orientation.signs 7 0xb074705470b3745353b150b1b031))).map Grid.toRows)
private def box19941_24_gram295_run0 : Option (Grid 12) := box19941_24_gram295_run0Rows.map Grid.ofRows
private theorem box19941_24_gram295_run0_eq : (box19941_24_gram283_right.bind (run row19941Orientation.signs 7 0xb074705470b3745353b150b1b031)) = box19941_24_gram295_run0 := by decide +kernel

private theorem box19941_24_gram295_run : box19941_24_gram283_right.bind (run row19941Orientation.signs 7 0xb074705470b3745353b150b1b031) = box19941_24_gram295_run0 :=
  box19941_24_gram295_run0_eq

def box19941_24_gram295 : Tree 12 := .close 7 0xb074705470b3745353b150b1b031
private theorem box19941_24_gram295_checked : box19941_24_gram295.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram283_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram295_run (by decide +kernel)

def box19941_24_gram283 : Tree 12 := .split 6 0x435175baa5b454b1b051b731 3 11 (-106133392324147) box19941_24_gram284 box19941_24_gram295
private theorem box19941_24_gram283_checked : box19941_24_gram283.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram282_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram283_run box19941_24_gram283_left_eq box19941_24_gram283_right_eq box19941_24_gram284_checked box19941_24_gram295_checked

private def box19941_24_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram282_right.bind (run row19941Orientation.signs 7 0x4351a2b5a5b454b1b251b051b731))).map Grid.toRows)
private def box19941_24_gram296_run0 : Option (Grid 12) := box19941_24_gram296_run0Rows.map Grid.ofRows
private theorem box19941_24_gram296_run0_eq : (box19941_24_gram282_right.bind (run row19941Orientation.signs 7 0x4351a2b5a5b454b1b251b051b731)) = box19941_24_gram296_run0 := by decide +kernel

private theorem box19941_24_gram296_run : box19941_24_gram282_right.bind (run row19941Orientation.signs 7 0x4351a2b5a5b454b1b251b051b731) = box19941_24_gram296_run0 :=
  box19941_24_gram296_run0_eq

private def box19941_24_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram296_run0 0 0 3 11 (-106133392324147) false).map Grid.toRows)
private def box19941_24_gram296_left : Option (Grid 12) := box19941_24_gram296_leftRows.map Grid.ofRows
private theorem box19941_24_gram296_left_eq : splitChild? row19941Orientation.signs box19941_24_gram296_run0 0 0 3 11 (-106133392324147) false = box19941_24_gram296_left := by decide +kernel

private def box19941_24_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram296_run0 0 0 3 11 (-106133392324147) true).map Grid.toRows)
private def box19941_24_gram296_right : Option (Grid 12) := box19941_24_gram296_rightRows.map Grid.ofRows
private theorem box19941_24_gram296_right_eq : splitChild? row19941Orientation.signs box19941_24_gram296_run0 0 0 3 11 (-106133392324147) true = box19941_24_gram296_right := by decide +kernel

private def box19941_24_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram296_left.bind (run row19941Orientation.signs 13 0x60526532652063208073605250b170b3b073708187b381b3b731))).map Grid.toRows)
private def box19941_24_gram297_run0 : Option (Grid 12) := box19941_24_gram297_run0Rows.map Grid.ofRows
private theorem box19941_24_gram297_run0_eq : (box19941_24_gram296_left.bind (run row19941Orientation.signs 13 0x60526532652063208073605250b170b3b073708187b381b3b731)) = box19941_24_gram297_run0 := by decide +kernel

private theorem box19941_24_gram297_run : box19941_24_gram296_left.bind (run row19941Orientation.signs 13 0x60526532652063208073605250b170b3b073708187b381b3b731) = box19941_24_gram297_run0 :=
  box19941_24_gram297_run0_eq

private def box19941_24_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram297_run0 0 0 4 11 (60678974701466) false).map Grid.toRows)
private def box19941_24_gram297_left : Option (Grid 12) := box19941_24_gram297_leftRows.map Grid.ofRows
private theorem box19941_24_gram297_left_eq : splitChild? row19941Orientation.signs box19941_24_gram297_run0 0 0 4 11 (60678974701466) false = box19941_24_gram297_left := by decide +kernel

private def box19941_24_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram297_run0 0 0 4 11 (60678974701466) true).map Grid.toRows)
private def box19941_24_gram297_right : Option (Grid 12) := box19941_24_gram297_rightRows.map Grid.ofRows
private theorem box19941_24_gram297_right_eq : splitChild? row19941Orientation.signs box19941_24_gram297_run0 0 0 4 11 (60678974701466) true = box19941_24_gram297_right := by decide +kernel

private def box19941_24_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram297_left.bind (run row19941Orientation.signs 12 0x84b06320b6a78173a653b671a051a341403143baa5b4a1b4))).map Grid.toRows)
private def box19941_24_gram298_run0 : Option (Grid 12) := box19941_24_gram298_run0Rows.map Grid.ofRows
private theorem box19941_24_gram298_run0_eq : (box19941_24_gram297_left.bind (run row19941Orientation.signs 12 0x84b06320b6a78173a653b671a051a341403143baa5b4a1b4)) = box19941_24_gram298_run0 := by decide +kernel

private theorem box19941_24_gram298_run : box19941_24_gram297_left.bind (run row19941Orientation.signs 12 0x84b06320b6a78173a653b671a051a341403143baa5b4a1b4) = box19941_24_gram298_run0 :=
  box19941_24_gram298_run0_eq

private def box19941_24_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram298_run0 0 0 1 11 (89087985715640) false).map Grid.toRows)
private def box19941_24_gram298_left : Option (Grid 12) := box19941_24_gram298_leftRows.map Grid.ofRows
private theorem box19941_24_gram298_left_eq : splitChild? row19941Orientation.signs box19941_24_gram298_run0 0 0 1 11 (89087985715640) false = box19941_24_gram298_left := by decide +kernel

private def box19941_24_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram298_run0 0 0 1 11 (89087985715640) true).map Grid.toRows)
private def box19941_24_gram298_right : Option (Grid 12) := box19941_24_gram298_rightRows.map Grid.ofRows
private theorem box19941_24_gram298_right_eq : splitChild? row19941Orientation.signs box19941_24_gram298_run0 0 0 1 11 (89087985715640) true = box19941_24_gram298_right := by decide +kernel

private def box19941_24_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram298_left.bind (run row19941Orientation.signs 16 0xb6a74351a630632071baa1b4a0b460b4605254b150b1b671b051b73164b06120))).map Grid.toRows)
private def box19941_24_gram299_run0 : Option (Grid 12) := box19941_24_gram299_run0Rows.map Grid.ofRows
private theorem box19941_24_gram299_run0_eq : (box19941_24_gram298_left.bind (run row19941Orientation.signs 16 0xb6a74351a630632071baa1b4a0b460b4605254b150b1b671b051b73164b06120)) = box19941_24_gram299_run0 := by decide +kernel

private theorem box19941_24_gram299_run : box19941_24_gram298_left.bind (run row19941Orientation.signs 16 0xb6a74351a630632071baa1b4a0b460b4605254b150b1b671b051b73164b06120) = box19941_24_gram299_run0 :=
  box19941_24_gram299_run0_eq

private def box19941_24_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram299_run0 0 0 3 11 (-111815194526982) false).map Grid.toRows)
private def box19941_24_gram299_left : Option (Grid 12) := box19941_24_gram299_leftRows.map Grid.ofRows
private theorem box19941_24_gram299_left_eq : splitChild? row19941Orientation.signs box19941_24_gram299_run0 0 0 3 11 (-111815194526982) false = box19941_24_gram299_left := by decide +kernel

private def box19941_24_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram299_run0 0 0 3 11 (-111815194526982) true).map Grid.toRows)
private def box19941_24_gram299_right : Option (Grid 12) := box19941_24_gram299_rightRows.map Grid.ofRows
private theorem box19941_24_gram299_right_eq : splitChild? row19941Orientation.signs box19941_24_gram299_run0 0 0 3 11 (-111815194526982) true = box19941_24_gram299_right := by decide +kernel

private def box19941_24_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram299_left.bind (run row19941Orientation.signs 32 0x8094906260526532927197617261904184b063b061b0b63061b460b49184b6548173807372536052653263b150b19781403184b064b0612043ba71bab6a760b487b381b370b3b073b671b7316120))).map Grid.toRows)
private def box19941_24_gram300_run0 : Option (Grid 12) := box19941_24_gram300_run0Rows.map Grid.ofRows
private theorem box19941_24_gram300_run0_eq : (box19941_24_gram299_left.bind (run row19941Orientation.signs 32 0x8094906260526532927197617261904184b063b061b0b63061b460b49184b6548173807372536052653263b150b19781403184b064b0612043ba71bab6a760b487b381b370b3b073b671b7316120)) = box19941_24_gram300_run0 := by decide +kernel

private def box19941_24_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram300_run0.bind (run row19941Orientation.signs 7 0x8094906260526532927197617261))).map Grid.toRows)
private def box19941_24_gram300_run32 : Option (Grid 12) := box19941_24_gram300_run32Rows.map Grid.ofRows
private theorem box19941_24_gram300_run32_eq : (box19941_24_gram300_run0.bind (run row19941Orientation.signs 7 0x8094906260526532927197617261)) = box19941_24_gram300_run32 := by decide +kernel

private theorem box19941_24_gram300_run : box19941_24_gram299_left.bind (run row19941Orientation.signs 39 0x8094906260526532927197617261904184b063b061b0b63061b460b49184b6548173807372536052653263b150b19781403184b064b0612043ba71bab6a760b487b381b370b3b073b671b7316120) = box19941_24_gram300_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x8094906260526532927197617261904184b063b061b0b63061b460b49184b6548173807372536052653263b150b19781403184b064b0612043ba71bab6a760b487b381b370b3b073b671b7316120 box19941_24_gram300_run0_eq (box19941_24_gram300_run32_eq)

def box19941_24_gram300 : Tree 12 := .close 39 0x8094906260526532927197617261904184b063b061b0b63061b460b49184b6548173807372536052653263b150b19781403184b064b0612043ba71bab6a760b487b381b370b3b073b671b7316120
private theorem box19941_24_gram300_checked : box19941_24_gram300.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram299_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram300_run (by decide +kernel)

private def box19941_24_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram299_right.bind (run row19941Orientation.signs 32 0x4098809490626052653292719761726163b061b0b6302130321061b460b49184b65472532153605265329781904184b064b0b68063203210b6a7869491848173807321536052653250b15341403184b064b0a63043ba87b381b3a0b3b073))).map Grid.toRows)
private def box19941_24_gram301_run0 : Option (Grid 12) := box19941_24_gram301_run0Rows.map Grid.ofRows
private theorem box19941_24_gram301_run0_eq : (box19941_24_gram299_right.bind (run row19941Orientation.signs 32 0x4098809490626052653292719761726163b061b0b6302130321061b460b49184b65472532153605265329781904184b064b0b68063203210b6a7869491848173807321536052653250b15341403184b064b0a63043ba87b381b3a0b3b073)) = box19941_24_gram301_run0 := by decide +kernel

private def box19941_24_gram301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram301_run0.bind (run row19941Orientation.signs 15 0x4098809490626052653292719761726163b061b0b6302130321061b460b4))).map Grid.toRows)
private def box19941_24_gram301_run32 : Option (Grid 12) := box19941_24_gram301_run32Rows.map Grid.ofRows
private theorem box19941_24_gram301_run32_eq : (box19941_24_gram301_run0.bind (run row19941Orientation.signs 15 0x4098809490626052653292719761726163b061b0b6302130321061b460b4)) = box19941_24_gram301_run32 := by decide +kernel

private theorem box19941_24_gram301_run : box19941_24_gram299_right.bind (run row19941Orientation.signs 47 0x4098809490626052653292719761726163b061b0b6302130321061b460b49184b65472532153605265329781904184b064b0b68063203210b6a7869491848173807321536052653250b15341403184b064b0a63043ba87b381b3a0b3b073) = box19941_24_gram301_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x4098809490626052653292719761726163b061b0b6302130321061b460b49184b65472532153605265329781904184b064b0b68063203210b6a7869491848173807321536052653250b15341403184b064b0a63043ba87b381b3a0b3b073 box19941_24_gram301_run0_eq (box19941_24_gram301_run32_eq)

def box19941_24_gram301 : Tree 12 := .close 47 0x4098809490626052653292719761726163b061b0b6302130321061b460b49184b65472532153605265329781904184b064b0b68063203210b6a7869491848173807321536052653250b15341403184b064b0a63043ba87b381b3a0b3b073
private theorem box19941_24_gram301_checked : box19941_24_gram301.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram299_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram301_run (by decide +kernel)

def box19941_24_gram299 : Tree 12 := .split 16 0xb6a74351a630632071baa1b4a0b460b4605254b150b1b671b051b73164b06120 3 11 (-111815194526982) box19941_24_gram300 box19941_24_gram301
private theorem box19941_24_gram299_checked : box19941_24_gram299.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram298_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram299_run box19941_24_gram299_left_eq box19941_24_gram299_right_eq box19941_24_gram300_checked box19941_24_gram301_checked

private def box19941_24_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram298_right.bind (run row19941Orientation.signs 32 0x809480a3a063a65390626052653292b1b25184b063b0b98021303210b26560b49184b654a8b321539062653263b192b1b251a3419041403184b064b0b980b94021306120321043bab6a7907660b49184b654817380732153605265329781b6714351a34153419041403184b064b0a6306320612071bab6a7a1b4a0b460b4918487b381b370b36052a5b154b143b150b140b1b671b051b73164b0a6306120))).map Grid.toRows)
private def box19941_24_gram302_run0 : Option (Grid 12) := box19941_24_gram302_run0Rows.map Grid.ofRows
private theorem box19941_24_gram302_run0_eq : (box19941_24_gram298_right.bind (run row19941Orientation.signs 32 0x809480a3a063a65390626052653292b1b25184b063b0b98021303210b26560b49184b654a8b321539062653263b192b1b251a3419041403184b064b0b980b94021306120321043bab6a7907660b49184b654817380732153605265329781b6714351a34153419041403184b064b0a6306320612071bab6a7a1b4a0b460b4918487b381b370b36052a5b154b143b150b140b1b671b051b73164b0a6306120)) = box19941_24_gram302_run0 := by decide +kernel

private def box19941_24_gram302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram302_run0.bind (run row19941Orientation.signs 32 0x809480a3a063a65390626052653292b1b25184b063b0b98021303210b26560b49184b654a8b321539062653263b192b1b251a3419041403184b064b0b980b94021306120321043bab6a7907660b49184b654817380732153605265329781))).map Grid.toRows)
private def box19941_24_gram302_run32 : Option (Grid 12) := box19941_24_gram302_run32Rows.map Grid.ofRows
private theorem box19941_24_gram302_run32_eq : (box19941_24_gram302_run0.bind (run row19941Orientation.signs 32 0x809480a3a063a65390626052653292b1b25184b063b0b98021303210b26560b49184b654a8b321539062653263b192b1b251a3419041403184b064b0b980b94021306120321043bab6a7907660b49184b654817380732153605265329781)) = box19941_24_gram302_run32 := by decide +kernel

private def box19941_24_gram302_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram302_run32.bind (run row19941Orientation.signs 15 0x809480a3a063a65390626052653292b1b25184b063b0b98021303210b265))).map Grid.toRows)
private def box19941_24_gram302_run64 : Option (Grid 12) := box19941_24_gram302_run64Rows.map Grid.ofRows
private theorem box19941_24_gram302_run64_eq : (box19941_24_gram302_run32.bind (run row19941Orientation.signs 15 0x809480a3a063a65390626052653292b1b25184b063b0b98021303210b265)) = box19941_24_gram302_run64 := by decide +kernel

private theorem box19941_24_gram302_run : box19941_24_gram298_right.bind (run row19941Orientation.signs 79 0x809480a3a063a65390626052653292b1b25184b063b0b98021303210b26560b49184b654a8b321539062653263b192b1b251a3419041403184b064b0b980b94021306120321043bab6a7907660b49184b654817380732153605265329781b6714351a34153419041403184b064b0a6306320612071bab6a7a1b4a0b460b4918487b381b370b36052a5b154b143b150b140b1b671b051b73164b0a6306120) = box19941_24_gram302_run64 :=
  run_from_eq row19941Orientation.signs 32 47 0x809480a3a063a65390626052653292b1b25184b063b0b98021303210b26560b49184b654a8b321539062653263b192b1b251a3419041403184b064b0b980b94021306120321043bab6a7907660b49184b654817380732153605265329781b6714351a34153419041403184b064b0a6306320612071bab6a7a1b4a0b460b4918487b381b370b36052a5b154b143b150b140b1b671b051b73164b0a6306120 box19941_24_gram302_run0_eq (run_from_eq row19941Orientation.signs 32 15 0x809480a3a063a65390626052653292b1b25184b063b0b98021303210b26560b49184b654a8b321539062653263b192b1b251a3419041403184b064b0b980b94021306120321043bab6a7907660b49184b654817380732153605265329781 box19941_24_gram302_run32_eq (box19941_24_gram302_run64_eq))

def box19941_24_gram302 : Tree 12 := .close 79 0x809480a3a063a65390626052653292b1b25184b063b0b98021303210b26560b49184b654a8b321539062653263b192b1b251a3419041403184b064b0b980b94021306120321043bab6a7907660b49184b654817380732153605265329781b6714351a34153419041403184b064b0a6306320612071bab6a7a1b4a0b460b4918487b381b370b36052a5b154b143b150b140b1b671b051b73164b0a6306120
private theorem box19941_24_gram302_checked : box19941_24_gram302.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram298_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram302_run (by decide +kernel)

def box19941_24_gram298 : Tree 12 := .split 12 0x84b06320b6a78173a653b671a051a341403143baa5b4a1b4 1 11 (89087985715640) box19941_24_gram299 box19941_24_gram302
private theorem box19941_24_gram298_checked : box19941_24_gram298.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram297_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram298_run box19941_24_gram298_left_eq box19941_24_gram298_right_eq box19941_24_gram299_checked box19941_24_gram302_checked

private def box19941_24_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram297_right.bind (run row19941Orientation.signs 11 0xb6a78173a653a051a34184b075ba43baa5b4a1b440b1))).map Grid.toRows)
private def box19941_24_gram303_run0 : Option (Grid 12) := box19941_24_gram303_run0Rows.map Grid.ofRows
private theorem box19941_24_gram303_run0_eq : (box19941_24_gram297_right.bind (run row19941Orientation.signs 11 0xb6a78173a653a051a34184b075ba43baa5b4a1b440b1)) = box19941_24_gram303_run0 := by decide +kernel

private theorem box19941_24_gram303_run : box19941_24_gram297_right.bind (run row19941Orientation.signs 11 0xb6a78173a653a051a34184b075ba43baa5b4a1b440b1) = box19941_24_gram303_run0 :=
  box19941_24_gram303_run0_eq

private def box19941_24_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram303_run0 0 0 1 11 (89087985715640) false).map Grid.toRows)
private def box19941_24_gram303_left : Option (Grid 12) := box19941_24_gram303_leftRows.map Grid.ofRows
private theorem box19941_24_gram303_left_eq : splitChild? row19941Orientation.signs box19941_24_gram303_run0 0 0 1 11 (89087985715640) false = box19941_24_gram303_left := by decide +kernel

private def box19941_24_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram303_run0 0 0 1 11 (89087985715640) true).map Grid.toRows)
private def box19941_24_gram303_right : Option (Grid 12) := box19941_24_gram303_rightRows.map Grid.ofRows
private theorem box19941_24_gram303_right_eq : splitChild? row19941Orientation.signs box19941_24_gram303_run0 0 0 1 11 (89087985715640) true = box19941_24_gram303_right := by decide +kernel

private def box19941_24_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram303_left.bind (run row19941Orientation.signs 32 0x605265b150b1b6a1613061b460b4b06364b1b6a163b061b0b63061b4b654653264b1b6716130b6a7637561b460b46052653264b1b671a6306120637561b460b4653275b164b1b6716320612071baa1b4605254b150b140b1b051b731))).map Grid.toRows)
private def box19941_24_gram304_run0 : Option (Grid 12) := box19941_24_gram304_run0Rows.map Grid.ofRows
private theorem box19941_24_gram304_run0_eq : (box19941_24_gram303_left.bind (run row19941Orientation.signs 32 0x605265b150b1b6a1613061b460b4b06364b1b6a163b061b0b63061b4b654653264b1b6716130b6a7637561b460b46052653264b1b671a6306120637561b460b4653275b164b1b6716320612071baa1b4605254b150b140b1b051b731)) = box19941_24_gram304_run0 := by decide +kernel

private def box19941_24_gram304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram304_run0.bind (run row19941Orientation.signs 14 0x605265b150b1b6a1613061b460b4b06364b1b6a163b061b0b63061b4))).map Grid.toRows)
private def box19941_24_gram304_run32 : Option (Grid 12) := box19941_24_gram304_run32Rows.map Grid.ofRows
private theorem box19941_24_gram304_run32_eq : (box19941_24_gram304_run0.bind (run row19941Orientation.signs 14 0x605265b150b1b6a1613061b460b4b06364b1b6a163b061b0b63061b4)) = box19941_24_gram304_run32 := by decide +kernel

private theorem box19941_24_gram304_run : box19941_24_gram303_left.bind (run row19941Orientation.signs 46 0x605265b150b1b6a1613061b460b4b06364b1b6a163b061b0b63061b4b654653264b1b6716130b6a7637561b460b46052653264b1b671a6306120637561b460b4653275b164b1b6716320612071baa1b4605254b150b140b1b051b731) = box19941_24_gram304_run32 :=
  run_from_eq row19941Orientation.signs 32 14 0x605265b150b1b6a1613061b460b4b06364b1b6a163b061b0b63061b4b654653264b1b6716130b6a7637561b460b46052653264b1b671a6306120637561b460b4653275b164b1b6716320612071baa1b4605254b150b140b1b051b731 box19941_24_gram304_run0_eq (box19941_24_gram304_run32_eq)

def box19941_24_gram304 : Tree 12 := .close 46 0x605265b150b1b6a1613061b460b4b06364b1b6a163b061b0b63061b4b654653264b1b6716130b6a7637561b460b46052653264b1b671a6306120637561b460b4653275b164b1b6716320612071baa1b4605254b150b140b1b051b731
private theorem box19941_24_gram304_checked : box19941_24_gram304.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram303_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram304_run (by decide +kernel)

private def box19941_24_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram303_right.bind (run row19941Orientation.signs 32 0x409880949062605292b150b140b184b0b980b26560b49174b65480739062653264b1b67192719761904163706120b6a761b460b491749781b671703164b0b940a6306320612074ba71bab6a7a1b460b4918487b381b3b073a65372536052a5b164b154b1a3b150b140b1b671b051b341b7316120))).map Grid.toRows)
private def box19941_24_gram305_run0 : Option (Grid 12) := box19941_24_gram305_run0Rows.map Grid.ofRows
private theorem box19941_24_gram305_run0_eq : (box19941_24_gram303_right.bind (run row19941Orientation.signs 32 0x409880949062605292b150b140b184b0b980b26560b49174b65480739062653264b1b67192719761904163706120b6a761b460b491749781b671703164b0b940a6306320612074ba71bab6a7a1b460b4918487b381b3b073a65372536052a5b164b154b1a3b150b140b1b671b051b341b7316120)) = box19941_24_gram305_run0 := by decide +kernel

private def box19941_24_gram305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram305_run0.bind (run row19941Orientation.signs 26 0x409880949062605292b150b140b184b0b980b26560b49174b65480739062653264b1b67192719761904163706120b6a761b460b4))).map Grid.toRows)
private def box19941_24_gram305_run32 : Option (Grid 12) := box19941_24_gram305_run32Rows.map Grid.ofRows
private theorem box19941_24_gram305_run32_eq : (box19941_24_gram305_run0.bind (run row19941Orientation.signs 26 0x409880949062605292b150b140b184b0b980b26560b49174b65480739062653264b1b67192719761904163706120b6a761b460b4)) = box19941_24_gram305_run32 := by decide +kernel

private theorem box19941_24_gram305_run : box19941_24_gram303_right.bind (run row19941Orientation.signs 58 0x409880949062605292b150b140b184b0b980b26560b49174b65480739062653264b1b67192719761904163706120b6a761b460b491749781b671703164b0b940a6306320612074ba71bab6a7a1b460b4918487b381b3b073a65372536052a5b164b154b1a3b150b140b1b671b051b341b7316120) = box19941_24_gram305_run32 :=
  run_from_eq row19941Orientation.signs 32 26 0x409880949062605292b150b140b184b0b980b26560b49174b65480739062653264b1b67192719761904163706120b6a761b460b491749781b671703164b0b940a6306320612074ba71bab6a7a1b460b4918487b381b3b073a65372536052a5b164b154b1a3b150b140b1b671b051b341b7316120 box19941_24_gram305_run0_eq (box19941_24_gram305_run32_eq)

def box19941_24_gram305 : Tree 12 := .close 58 0x409880949062605292b150b140b184b0b980b26560b49174b65480739062653264b1b67192719761904163706120b6a761b460b491749781b671703164b0b940a6306320612074ba71bab6a7a1b460b4918487b381b3b073a65372536052a5b164b154b1a3b150b140b1b671b051b341b7316120
private theorem box19941_24_gram305_checked : box19941_24_gram305.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram303_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram305_run (by decide +kernel)

def box19941_24_gram303 : Tree 12 := .split 11 0xb6a78173a653a051a34184b075ba43baa5b4a1b440b1 1 11 (89087985715640) box19941_24_gram304 box19941_24_gram305
private theorem box19941_24_gram303_checked : box19941_24_gram303.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram297_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram303_run box19941_24_gram303_left_eq box19941_24_gram303_right_eq box19941_24_gram304_checked box19941_24_gram305_checked

def box19941_24_gram297 : Tree 12 := .split 13 0x60526532652063208073605250b170b3b073708187b381b3b731 4 11 (60678974701466) box19941_24_gram298 box19941_24_gram303
private theorem box19941_24_gram297_checked : box19941_24_gram297.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram296_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram297_run box19941_24_gram297_left_eq box19941_24_gram297_right_eq box19941_24_gram298_checked box19941_24_gram303_checked

private def box19941_24_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram296_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3))).map Grid.toRows)
private def box19941_24_gram306_run0 : Option (Grid 12) := box19941_24_gram306_run0Rows.map Grid.ofRows
private theorem box19941_24_gram306_run0_eq : (box19941_24_gram296_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3)) = box19941_24_gram306_run0 := by decide +kernel

private theorem box19941_24_gram306_run : box19941_24_gram296_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3) = box19941_24_gram306_run0 :=
  box19941_24_gram306_run0_eq

private def box19941_24_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram306_run0 0 0 4 11 (60678974701466) false).map Grid.toRows)
private def box19941_24_gram306_left : Option (Grid 12) := box19941_24_gram306_leftRows.map Grid.ofRows
private theorem box19941_24_gram306_left_eq : splitChild? row19941Orientation.signs box19941_24_gram306_run0 0 0 4 11 (60678974701466) false = box19941_24_gram306_left := by decide +kernel

private def box19941_24_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram306_run0 0 0 4 11 (60678974701466) true).map Grid.toRows)
private def box19941_24_gram306_right : Option (Grid 12) := box19941_24_gram306_rightRows.map Grid.ofRows
private theorem box19941_24_gram306_right_eq : splitChild? row19941Orientation.signs box19941_24_gram306_run0 0 0 4 11 (60678974701466) true = box19941_24_gram306_right := by decide +kernel

private def box19941_24_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram306_left.bind (run row19941Orientation.signs 32 0xa36263b063203210b6a721b5a675a5b3a2b3b753a653b253536260526532603250b121306320321075ba21b5a3b4a5b3b073b25360526532435170515341632075ba43baa5b4a3b4605254b150b1b730))).map Grid.toRows)
private def box19941_24_gram307_run0 : Option (Grid 12) := box19941_24_gram307_run0Rows.map Grid.ofRows
private theorem box19941_24_gram307_run0_eq : (box19941_24_gram306_left.bind (run row19941Orientation.signs 32 0xa36263b063203210b6a721b5a675a5b3a2b3b753a653b253536260526532603250b121306320321075ba21b5a3b4a5b3b073b25360526532435170515341632075ba43baa5b4a3b4605254b150b1b730)) = box19941_24_gram307_run0 := by decide +kernel

private def box19941_24_gram307_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram307_run0.bind (run row19941Orientation.signs 8 0xa36263b063203210b6a721b5a675a5b3))).map Grid.toRows)
private def box19941_24_gram307_run32 : Option (Grid 12) := box19941_24_gram307_run32Rows.map Grid.ofRows
private theorem box19941_24_gram307_run32_eq : (box19941_24_gram307_run0.bind (run row19941Orientation.signs 8 0xa36263b063203210b6a721b5a675a5b3)) = box19941_24_gram307_run32 := by decide +kernel

private theorem box19941_24_gram307_run : box19941_24_gram306_left.bind (run row19941Orientation.signs 40 0xa36263b063203210b6a721b5a675a5b3a2b3b753a653b253536260526532603250b121306320321075ba21b5a3b4a5b3b073b25360526532435170515341632075ba43baa5b4a3b4605254b150b1b730) = box19941_24_gram307_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0xa36263b063203210b6a721b5a675a5b3a2b3b753a653b253536260526532603250b121306320321075ba21b5a3b4a5b3b073b25360526532435170515341632075ba43baa5b4a3b4605254b150b1b730 box19941_24_gram307_run0_eq (box19941_24_gram307_run32_eq)

def box19941_24_gram307 : Tree 12 := .close 40 0xa36263b063203210b6a721b5a675a5b3a2b3b753a653b253536260526532603250b121306320321075ba21b5a3b4a5b3b073b25360526532435170515341632075ba43baa5b4a3b4605254b150b1b730
private theorem box19941_24_gram307_checked : box19941_24_gram307.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram306_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram307_run (by decide +kernel)

private def box19941_24_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram306_right.bind (run row19941Orientation.signs 4 0xb073703171baa1b4))).map Grid.toRows)
private def box19941_24_gram308_run0 : Option (Grid 12) := box19941_24_gram308_run0Rows.map Grid.ofRows
private theorem box19941_24_gram308_run0_eq : (box19941_24_gram306_right.bind (run row19941Orientation.signs 4 0xb073703171baa1b4)) = box19941_24_gram308_run0 := by decide +kernel

private theorem box19941_24_gram308_run : box19941_24_gram306_right.bind (run row19941Orientation.signs 4 0xb073703171baa1b4) = box19941_24_gram308_run0 :=
  box19941_24_gram308_run0_eq

private def box19941_24_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram308_run0 0 0 1 11 (89087985715640) false).map Grid.toRows)
private def box19941_24_gram308_left : Option (Grid 12) := box19941_24_gram308_leftRows.map Grid.ofRows
private theorem box19941_24_gram308_left_eq : splitChild? row19941Orientation.signs box19941_24_gram308_run0 0 0 1 11 (89087985715640) false = box19941_24_gram308_left := by decide +kernel

private def box19941_24_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram308_run0 0 0 1 11 (89087985715640) true).map Grid.toRows)
private def box19941_24_gram308_right : Option (Grid 12) := box19941_24_gram308_rightRows.map Grid.ofRows
private theorem box19941_24_gram308_right_eq : splitChild? row19941Orientation.signs box19941_24_gram308_run0 0 0 1 11 (89087985715640) true = box19941_24_gram308_right := by decide +kernel

private def box19941_24_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram308_left.bind (run row19941Orientation.signs 2 0xb051b031))).map Grid.toRows)
private def box19941_24_gram309_run0 : Option (Grid 12) := box19941_24_gram309_run0Rows.map Grid.ofRows
private theorem box19941_24_gram309_run0_eq : (box19941_24_gram308_left.bind (run row19941Orientation.signs 2 0xb051b031)) = box19941_24_gram309_run0 := by decide +kernel

private theorem box19941_24_gram309_run : box19941_24_gram308_left.bind (run row19941Orientation.signs 2 0xb051b031) = box19941_24_gram309_run0 :=
  box19941_24_gram309_run0_eq

def box19941_24_gram309 : Tree 12 := .close 2 0xb051b031
private theorem box19941_24_gram309_checked : box19941_24_gram309.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram308_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram309_run (by decide +kernel)

private def box19941_24_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram308_right.bind (run row19941Orientation.signs 28 0xa362a63263b063203210b6a721b5a2b3a653b2535362605265326032a5b1b671a341b730213063206120321021b5a1b4b25350b1b251b051))).map Grid.toRows)
private def box19941_24_gram310_run0 : Option (Grid 12) := box19941_24_gram310_run0Rows.map Grid.ofRows
private theorem box19941_24_gram310_run0_eq : (box19941_24_gram308_right.bind (run row19941Orientation.signs 28 0xa362a63263b063203210b6a721b5a2b3a653b2535362605265326032a5b1b671a341b730213063206120321021b5a1b4b25350b1b251b051)) = box19941_24_gram310_run0 := by decide +kernel

private theorem box19941_24_gram310_run : box19941_24_gram308_right.bind (run row19941Orientation.signs 28 0xa362a63263b063203210b6a721b5a2b3a653b2535362605265326032a5b1b671a341b730213063206120321021b5a1b4b25350b1b251b051) = box19941_24_gram310_run0 :=
  box19941_24_gram310_run0_eq

def box19941_24_gram310 : Tree 12 := .close 28 0xa362a63263b063203210b6a721b5a2b3a653b2535362605265326032a5b1b671a341b730213063206120321021b5a1b4b25350b1b251b051
private theorem box19941_24_gram310_checked : box19941_24_gram310.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram308_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram310_run (by decide +kernel)

def box19941_24_gram308 : Tree 12 := .split 4 0xb073703171baa1b4 1 11 (89087985715640) box19941_24_gram309 box19941_24_gram310
private theorem box19941_24_gram308_checked : box19941_24_gram308.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram306_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram308_run box19941_24_gram308_left_eq box19941_24_gram308_right_eq box19941_24_gram309_checked box19941_24_gram310_checked

def box19941_24_gram306 : Tree 12 := .split 4 0xb073708187b381b3 4 11 (60678974701466) box19941_24_gram307 box19941_24_gram308
private theorem box19941_24_gram306_checked : box19941_24_gram306.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram296_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram306_run box19941_24_gram306_left_eq box19941_24_gram306_right_eq box19941_24_gram307_checked box19941_24_gram308_checked

def box19941_24_gram296 : Tree 12 := .split 7 0x4351a2b5a5b454b1b251b051b731 3 11 (-106133392324147) box19941_24_gram297 box19941_24_gram306
private theorem box19941_24_gram296_checked : box19941_24_gram296.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram282_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram296_run box19941_24_gram296_left_eq box19941_24_gram296_right_eq box19941_24_gram297_checked box19941_24_gram306_checked

def box19941_24_gram282 : Tree 12 := .split 0 0x0 1 11 (83406183512805) box19941_24_gram283 box19941_24_gram296
theorem box19941_24_gram282_checked : box19941_24_gram282.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram270_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram282_run box19941_24_gram282_left_eq box19941_24_gram282_right_eq box19941_24_gram283_checked box19941_24_gram296_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

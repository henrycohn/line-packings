module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.Bounds

/-! # Gram checks for row 8141 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8141_13_gram32_run : box8141_13_gram28_right.bind (run row8141Orientation.signs 0 0x0) = box8141_13_gram28_right :=
  run_from_zero row8141Orientation.signs 0 box8141_13_gram28_right

private def box8141_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram28_right 0 0 1 7 (94692661552714) false).map Grid.toRows)
private def box8141_13_gram32_left : Option (Grid 12) := box8141_13_gram32_leftRows.map Grid.ofRows
private theorem box8141_13_gram32_left_eq : splitChild? row8141Orientation.signs box8141_13_gram28_right 0 0 1 7 (94692661552714) false = box8141_13_gram32_left := by decide +kernel

private def box8141_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram28_right 0 0 1 7 (94692661552714) true).map Grid.toRows)
private def box8141_13_gram32_right : Option (Grid 12) := box8141_13_gram32_rightRows.map Grid.ofRows
private theorem box8141_13_gram32_right_eq : splitChild? row8141Orientation.signs box8141_13_gram28_right 0 0 1 7 (94692661552714) true = box8141_13_gram32_right := by decide +kernel

private def box8141_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram32_left.bind (run row8141Orientation.signs 14 0x76b1b173b398836463716370607176b1b19780747243437140717031))).map Grid.toRows)
private def box8141_13_gram33_run0 : Option (Grid 12) := box8141_13_gram33_run0Rows.map Grid.ofRows
private theorem box8141_13_gram33_run0_eq : (box8141_13_gram32_left.bind (run row8141Orientation.signs 14 0x76b1b173b398836463716370607176b1b19780747243437140717031)) = box8141_13_gram33_run0 := by decide +kernel

private theorem box8141_13_gram33_run : box8141_13_gram32_left.bind (run row8141Orientation.signs 14 0x76b1b173b398836463716370607176b1b19780747243437140717031) = box8141_13_gram33_run0 :=
  box8141_13_gram33_run0_eq

private def box8141_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram33_run0 0 0 1 9 (113644095611265) false).map Grid.toRows)
private def box8141_13_gram33_left : Option (Grid 12) := box8141_13_gram33_leftRows.map Grid.ofRows
private theorem box8141_13_gram33_left_eq : splitChild? row8141Orientation.signs box8141_13_gram33_run0 0 0 1 9 (113644095611265) false = box8141_13_gram33_left := by decide +kernel

private def box8141_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram33_run0 0 0 1 9 (113644095611265) true).map Grid.toRows)
private def box8141_13_gram33_right : Option (Grid 12) := box8141_13_gram33_rightRows.map Grid.ofRows
private theorem box8141_13_gram33_right_eq : splitChild? row8141Orientation.signs box8141_13_gram33_run0 0 0 1 9 (113644095611265) true = box8141_13_gram33_right := by decide +kernel

private def box8141_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram33_left.bind (run row8141Orientation.signs 30 0x9641a9b8b19861949864816496b16194b17396b1b370b07150b8b198b49696b181b951b8b1739641b370b071b198b098b097b0628091409190419031))).map Grid.toRows)
private def box8141_13_gram34_run0 : Option (Grid 12) := box8141_13_gram34_run0Rows.map Grid.ofRows
private theorem box8141_13_gram34_run0_eq : (box8141_13_gram33_left.bind (run row8141Orientation.signs 30 0x9641a9b8b19861949864816496b16194b17396b1b370b07150b8b198b49696b181b951b8b1739641b370b071b198b098b097b0628091409190419031)) = box8141_13_gram34_run0 := by decide +kernel

private theorem box8141_13_gram34_run : box8141_13_gram33_left.bind (run row8141Orientation.signs 30 0x9641a9b8b19861949864816496b16194b17396b1b370b07150b8b198b49696b181b951b8b1739641b370b071b198b098b097b0628091409190419031) = box8141_13_gram34_run0 :=
  box8141_13_gram34_run0_eq

private def box8141_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram34_run0 0 0 1 7 (88415402979359) false).map Grid.toRows)
private def box8141_13_gram34_left : Option (Grid 12) := box8141_13_gram34_leftRows.map Grid.ofRows
private theorem box8141_13_gram34_left_eq : splitChild? row8141Orientation.signs box8141_13_gram34_run0 0 0 1 7 (88415402979359) false = box8141_13_gram34_left := by decide +kernel

private def box8141_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram34_run0 0 0 1 7 (88415402979359) true).map Grid.toRows)
private def box8141_13_gram34_right : Option (Grid 12) := box8141_13_gram34_rightRows.map Grid.ofRows
private theorem box8141_13_gram34_right_eq : splitChild? row8141Orientation.signs box8141_13_gram34_run0 0 0 1 7 (88415402979359) true = box8141_13_gram34_right := by decide +kernel

private def box8141_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram34_left.bind (run row8141Orientation.signs 32 0xa74272a174914291a271a170217071207210a187a48692a5219572a4a68451b2b162a952a05292b1b26187a0a980217090b751a780a7a486a2b592a5a684b162b062a052a6718071b261726187a0a1702170752072b6a486a2b5b2a5a684a0528091a671a2716071b2617261a970a170217074b990b772b6a486b2a5a684a05276b1a2b1b491a671a471b071a071a041217087b974b9a1b8b1985098b276a1b5a1849864816476b1b491807172619641a498b19851986194986496b17240b17340717031))).map Grid.toRows)
private def box8141_13_gram35_run0 : Option (Grid 12) := box8141_13_gram35_run0Rows.map Grid.ofRows
private theorem box8141_13_gram35_run0_eq : (box8141_13_gram34_left.bind (run row8141Orientation.signs 32 0xa74272a174914291a271a170217071207210a187a48692a5219572a4a68451b2b162a952a05292b1b26187a0a980217090b751a780a7a486a2b592a5a684b162b062a052a6718071b261726187a0a1702170752072b6a486a2b5b2a5a684a0528091a671a2716071b2617261a970a170217074b990b772b6a486b2a5a684a05276b1a2b1b491a671a471b071a071a041217087b974b9a1b8b1985098b276a1b5a1849864816476b1b491807172619641a498b19851986194986496b17240b17340717031)) = box8141_13_gram35_run0 := by decide +kernel

private def box8141_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram35_run0.bind (run row8141Orientation.signs 32 0xa74272a174914291a271a170217071207210a187a48692a5219572a4a68451b2b162a952a05292b1b26187a0a980217090b751a780a7a486a2b592a5a684b162b062a052a6718071b261726187a0a1702170752072b6a486a2b5b2a5a684a0528091a671a2716071b2617261a970a170217074b990b772b6a486b2a5a684a05276b1a2b1))).map Grid.toRows)
private def box8141_13_gram35_run32 : Option (Grid 12) := box8141_13_gram35_run32Rows.map Grid.ofRows
private theorem box8141_13_gram35_run32_eq : (box8141_13_gram35_run0.bind (run row8141Orientation.signs 32 0xa74272a174914291a271a170217071207210a187a48692a5219572a4a68451b2b162a952a05292b1b26187a0a980217090b751a780a7a486a2b592a5a684b162b062a052a6718071b261726187a0a1702170752072b6a486a2b5b2a5a684a0528091a671a2716071b2617261a970a170217074b990b772b6a486b2a5a684a05276b1a2b1)) = box8141_13_gram35_run32 := by decide +kernel

private def box8141_13_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram35_run32.bind (run row8141Orientation.signs 32 0xa74272a174914291a271a170217071207210a187a48692a5219572a4a68451b2b162a952a05292b1b26187a0a980217090b751a780a7a486a2b592a5a684b162b062a052))).map Grid.toRows)
private def box8141_13_gram35_run64 : Option (Grid 12) := box8141_13_gram35_run64Rows.map Grid.ofRows
private theorem box8141_13_gram35_run64_eq : (box8141_13_gram35_run32.bind (run row8141Orientation.signs 32 0xa74272a174914291a271a170217071207210a187a48692a5219572a4a68451b2b162a952a05292b1b26187a0a980217090b751a780a7a486a2b592a5a684b162b062a052)) = box8141_13_gram35_run64 := by decide +kernel

private def box8141_13_gram35_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram35_run64.bind (run row8141Orientation.signs 2 0xa74272a1))).map Grid.toRows)
private def box8141_13_gram35_run96 : Option (Grid 12) := box8141_13_gram35_run96Rows.map Grid.ofRows
private theorem box8141_13_gram35_run96_eq : (box8141_13_gram35_run64.bind (run row8141Orientation.signs 2 0xa74272a1)) = box8141_13_gram35_run96 := by decide +kernel

private theorem box8141_13_gram35_run : box8141_13_gram34_left.bind (run row8141Orientation.signs 98 0xa74272a174914291a271a170217071207210a187a48692a5219572a4a68451b2b162a952a05292b1b26187a0a980217090b751a780a7a486a2b592a5a684b162b062a052a6718071b261726187a0a1702170752072b6a486a2b5b2a5a684a0528091a671a2716071b2617261a970a170217074b990b772b6a486b2a5a684a05276b1a2b1b491a671a471b071a071a041217087b974b9a1b8b1985098b276a1b5a1849864816476b1b491807172619641a498b19851986194986496b17240b17340717031) = box8141_13_gram35_run96 :=
  run_from_eq row8141Orientation.signs 32 66 0xa74272a174914291a271a170217071207210a187a48692a5219572a4a68451b2b162a952a05292b1b26187a0a980217090b751a780a7a486a2b592a5a684b162b062a052a6718071b261726187a0a1702170752072b6a486a2b5b2a5a684a0528091a671a2716071b2617261a970a170217074b990b772b6a486b2a5a684a05276b1a2b1b491a671a471b071a071a041217087b974b9a1b8b1985098b276a1b5a1849864816476b1b491807172619641a498b19851986194986496b17240b17340717031 box8141_13_gram35_run0_eq (run_from_eq row8141Orientation.signs 32 34 0xa74272a174914291a271a170217071207210a187a48692a5219572a4a68451b2b162a952a05292b1b26187a0a980217090b751a780a7a486a2b592a5a684b162b062a052a6718071b261726187a0a1702170752072b6a486a2b5b2a5a684a0528091a671a2716071b2617261a970a170217074b990b772b6a486b2a5a684a05276b1a2b1 box8141_13_gram35_run32_eq (run_from_eq row8141Orientation.signs 32 2 0xa74272a174914291a271a170217071207210a187a48692a5219572a4a68451b2b162a952a05292b1b26187a0a980217090b751a780a7a486a2b592a5a684b162b062a052 box8141_13_gram35_run64_eq (box8141_13_gram35_run96_eq)))

def box8141_13_gram35 : Tree 12 := .close 98 0xa74272a174914291a271a170217071207210a187a48692a5219572a4a68451b2b162a952a05292b1b26187a0a980217090b751a780a7a486a2b592a5a684b162b062a052a6718071b261726187a0a1702170752072b6a486a2b5b2a5a684a0528091a671a2716071b2617261a970a170217074b990b772b6a486b2a5a684a05276b1a2b1b491a671a471b071a071a041217087b974b9a1b8b1985098b276a1b5a1849864816476b1b491807172619641a498b19851986194986496b17240b17340717031
private theorem box8141_13_gram35_checked : box8141_13_gram35.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box8141_13_gram35_run (by decide +kernel)

private def box8141_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram34_right.bind (run row8141Orientation.signs 32 0x721072b6b2a5219551b292b1b261ba70217051a7b162b062a05272b1b261a17021707520509880a772b6a2b5b2a5a052a2b16071b26172612170726072b6b2a576b1a2b1b071a0716071b261a04121707260a1b8b198a1b5a1849864816476b1607172619641a498b19851986194986496b176b1b276b1737031))).map Grid.toRows)
private def box8141_13_gram36_run0 : Option (Grid 12) := box8141_13_gram36_run0Rows.map Grid.ofRows
private theorem box8141_13_gram36_run0_eq : (box8141_13_gram34_right.bind (run row8141Orientation.signs 32 0x721072b6b2a5219551b292b1b261ba70217051a7b162b062a05272b1b261a17021707520509880a772b6a2b5b2a5a052a2b16071b26172612170726072b6b2a576b1a2b1b071a0716071b261a04121707260a1b8b198a1b5a1849864816476b1607172619641a498b19851986194986496b176b1b276b1737031)) = box8141_13_gram36_run0 := by decide +kernel

private def box8141_13_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram36_run0.bind (run row8141Orientation.signs 29 0x721072b6b2a5219551b292b1b261ba70217051a7b162b062a05272b1b261a17021707520509880a772b6a2b5b2a5a052a2b16071b26172612170))).map Grid.toRows)
private def box8141_13_gram36_run32 : Option (Grid 12) := box8141_13_gram36_run32Rows.map Grid.ofRows
private theorem box8141_13_gram36_run32_eq : (box8141_13_gram36_run0.bind (run row8141Orientation.signs 29 0x721072b6b2a5219551b292b1b261ba70217051a7b162b062a05272b1b261a17021707520509880a772b6a2b5b2a5a052a2b16071b26172612170)) = box8141_13_gram36_run32 := by decide +kernel

private theorem box8141_13_gram36_run : box8141_13_gram34_right.bind (run row8141Orientation.signs 61 0x721072b6b2a5219551b292b1b261ba70217051a7b162b062a05272b1b261a17021707520509880a772b6a2b5b2a5a052a2b16071b26172612170726072b6b2a576b1a2b1b071a0716071b261a04121707260a1b8b198a1b5a1849864816476b1607172619641a498b19851986194986496b176b1b276b1737031) = box8141_13_gram36_run32 :=
  run_from_eq row8141Orientation.signs 32 29 0x721072b6b2a5219551b292b1b261ba70217051a7b162b062a05272b1b261a17021707520509880a772b6a2b5b2a5a052a2b16071b26172612170726072b6b2a576b1a2b1b071a0716071b261a04121707260a1b8b198a1b5a1849864816476b1607172619641a498b19851986194986496b176b1b276b1737031 box8141_13_gram36_run0_eq (box8141_13_gram36_run32_eq)

def box8141_13_gram36 : Tree 12 := .close 61 0x721072b6b2a5219551b292b1b261ba70217051a7b162b062a05272b1b261a17021707520509880a772b6a2b5b2a5a052a2b16071b26172612170726072b6b2a576b1a2b1b071a0716071b261a04121707260a1b8b198a1b5a1849864816476b1607172619641a498b19851986194986496b176b1b276b1737031
private theorem box8141_13_gram36_checked : box8141_13_gram36.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram36_run (by decide +kernel)

def box8141_13_gram34 : Tree 12 := .split 30 0x9641a9b8b19861949864816496b16194b17396b1b370b07150b8b198b49696b181b951b8b1739641b370b071b198b098b097b0628091409190419031 1 7 (88415402979359) box8141_13_gram35 box8141_13_gram36
private theorem box8141_13_gram34_checked : box8141_13_gram34.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram33_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram34_run box8141_13_gram34_left_eq box8141_13_gram34_right_eq box8141_13_gram35_checked box8141_13_gram36_checked

private def box8141_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram33_right.bind (run row8141Orientation.signs 7 0xb194b470b197b097b06290716071))).map Grid.toRows)
private def box8141_13_gram37_run0 : Option (Grid 12) := box8141_13_gram37_run0Rows.map Grid.ofRows
private theorem box8141_13_gram37_run0_eq : (box8141_13_gram33_right.bind (run row8141Orientation.signs 7 0xb194b470b197b097b06290716071)) = box8141_13_gram37_run0 := by decide +kernel

private theorem box8141_13_gram37_run : box8141_13_gram33_right.bind (run row8141Orientation.signs 7 0xb194b470b197b097b06290716071) = box8141_13_gram37_run0 :=
  box8141_13_gram37_run0_eq

private def box8141_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram37_run0 0 0 1 7 (88415402979359) false).map Grid.toRows)
private def box8141_13_gram37_left : Option (Grid 12) := box8141_13_gram37_leftRows.map Grid.ofRows
private theorem box8141_13_gram37_left_eq : splitChild? row8141Orientation.signs box8141_13_gram37_run0 0 0 1 7 (88415402979359) false = box8141_13_gram37_left := by decide +kernel

private def box8141_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram37_run0 0 0 1 7 (88415402979359) true).map Grid.toRows)
private def box8141_13_gram37_right : Option (Grid 12) := box8141_13_gram37_rightRows.map Grid.ofRows
private theorem box8141_13_gram37_right_eq : splitChild? row8141Orientation.signs box8141_13_gram37_run0 0 0 1 7 (88415402979359) true = box8141_13_gram37_right := by decide +kernel

private def box8141_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram37_left.bind (run row8141Orientation.signs 6 0xb47051b8b197b09790717031))).map Grid.toRows)
private def box8141_13_gram38_run0 : Option (Grid 12) := box8141_13_gram38_run0Rows.map Grid.ofRows
private theorem box8141_13_gram38_run0_eq : (box8141_13_gram37_left.bind (run row8141Orientation.signs 6 0xb47051b8b197b09790717031)) = box8141_13_gram38_run0 := by decide +kernel

private theorem box8141_13_gram38_run : box8141_13_gram37_left.bind (run row8141Orientation.signs 6 0xb47051b8b197b09790717031) = box8141_13_gram38_run0 :=
  box8141_13_gram38_run0_eq

private def box8141_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram38_run0 0 0 1 9 (118593761144660) false).map Grid.toRows)
private def box8141_13_gram38_left : Option (Grid 12) := box8141_13_gram38_leftRows.map Grid.ofRows
private theorem box8141_13_gram38_left_eq : splitChild? row8141Orientation.signs box8141_13_gram38_run0 0 0 1 9 (118593761144660) false = box8141_13_gram38_left := by decide +kernel

private def box8141_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram38_run0 0 0 1 9 (118593761144660) true).map Grid.toRows)
private def box8141_13_gram38_right : Option (Grid 12) := box8141_13_gram38_rightRows.map Grid.ofRows
private theorem box8141_13_gram38_right_eq : splitChild? row8141Orientation.signs box8141_13_gram38_run0 0 0 1 9 (118593761144660) true = box8141_13_gram38_right := by decide +kernel

private def box8141_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram38_left.bind (run row8141Orientation.signs 23 0x96b7a1b5a184519051989864816476b1509196415190619496b776b1619450b896b790b776b18091b071b194b491))).map Grid.toRows)
private def box8141_13_gram39_run0 : Option (Grid 12) := box8141_13_gram39_run0Rows.map Grid.ofRows
private theorem box8141_13_gram39_run0_eq : (box8141_13_gram38_left.bind (run row8141Orientation.signs 23 0x96b7a1b5a184519051989864816476b1509196415190619496b776b1619450b896b790b776b18091b071b194b491)) = box8141_13_gram39_run0 := by decide +kernel

private theorem box8141_13_gram39_run : box8141_13_gram38_left.bind (run row8141Orientation.signs 23 0x96b7a1b5a184519051989864816476b1509196415190619496b776b1619450b896b790b776b18091b071b194b491) = box8141_13_gram39_run0 :=
  box8141_13_gram39_run0_eq

private def box8141_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram39_run0 0 0 1 7 (85276773692682) false).map Grid.toRows)
private def box8141_13_gram39_left : Option (Grid 12) := box8141_13_gram39_leftRows.map Grid.ofRows
private theorem box8141_13_gram39_left_eq : splitChild? row8141Orientation.signs box8141_13_gram39_run0 0 0 1 7 (85276773692682) false = box8141_13_gram39_left := by decide +kernel

private def box8141_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram39_run0 0 0 1 7 (85276773692682) true).map Grid.toRows)
private def box8141_13_gram39_right : Option (Grid 12) := box8141_13_gram39_rightRows.map Grid.ofRows
private theorem box8141_13_gram39_right_eq : splitChild? row8141Orientation.signs box8141_13_gram39_run0 0 0 1 7 (85276773692682) true = box8141_13_gram39_right := by decide +kernel

private def box8141_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram39_left.bind (run row8141Orientation.signs 19 0x6194519896b79864816476b15091964196b7619476b196b790b7b19776b1b071907140717031))).map Grid.toRows)
private def box8141_13_gram40_run0 : Option (Grid 12) := box8141_13_gram40_run0Rows.map Grid.ofRows
private theorem box8141_13_gram40_run0_eq : (box8141_13_gram39_left.bind (run row8141Orientation.signs 19 0x6194519896b79864816476b15091964196b7619476b196b790b7b19776b1b071907140717031)) = box8141_13_gram40_run0 := by decide +kernel

private theorem box8141_13_gram40_run : box8141_13_gram39_left.bind (run row8141Orientation.signs 19 0x6194519896b79864816476b15091964196b7619476b196b790b7b19776b1b071907140717031) = box8141_13_gram40_run0 :=
  box8141_13_gram40_run0_eq

private def box8141_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram40_run0 0 0 1 9 (116118928377962) false).map Grid.toRows)
private def box8141_13_gram40_left : Option (Grid 12) := box8141_13_gram40_leftRows.map Grid.ofRows
private theorem box8141_13_gram40_left_eq : splitChild? row8141Orientation.signs box8141_13_gram40_run0 0 0 1 9 (116118928377962) false = box8141_13_gram40_left := by decide +kernel

private def box8141_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram40_run0 0 0 1 9 (116118928377962) true).map Grid.toRows)
private def box8141_13_gram40_right : Option (Grid 12) := box8141_13_gram40_rightRows.map Grid.ofRows
private theorem box8141_13_gram40_right_eq : splitChild? row8141Orientation.signs box8141_13_gram40_run0 0 0 1 9 (116118928377962) true = box8141_13_gram40_right := by decide +kernel

private def box8141_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram40_left.bind (run row8141Orientation.signs 20 0x219551b2b16292b1b261217072b6b2a5a2712170a1b8a1b58164726151907240b194619450914091))).map Grid.toRows)
private def box8141_13_gram41_run0 : Option (Grid 12) := box8141_13_gram41_run0Rows.map Grid.ofRows
private theorem box8141_13_gram41_run0_eq : (box8141_13_gram40_left.bind (run row8141Orientation.signs 20 0x219551b2b16292b1b261217072b6b2a5a2712170a1b8a1b58164726151907240b194619450914091)) = box8141_13_gram41_run0 := by decide +kernel

private theorem box8141_13_gram41_run : box8141_13_gram40_left.bind (run row8141Orientation.signs 20 0x219551b2b16292b1b261217072b6b2a5a2712170a1b8a1b58164726151907240b194619450914091) = box8141_13_gram41_run0 :=
  box8141_13_gram41_run0_eq

def box8141_13_gram41 : Tree 12 := .close 20 0x219551b2b16292b1b261217072b6b2a5a2712170a1b8a1b58164726151907240b194619450914091
private theorem box8141_13_gram41_checked : box8141_13_gram41.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram40_left = true :=
  Tree.checkToFrom_close_eq box8141_13_gram41_run (by decide +kernel)

private def box8141_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram40_right.bind (run row8141Orientation.signs 32 0x50b2506265916071b2619621519021707240519872b6b2a592a561949864a24396b176b15091a971a471a3714371324051baa1b8b197b097a1b5b1948164907196415190))).map Grid.toRows)
private def box8141_13_gram42_run0 : Option (Grid 12) := box8141_13_gram42_run0Rows.map Grid.ofRows
private theorem box8141_13_gram42_run0_eq : (box8141_13_gram40_right.bind (run row8141Orientation.signs 32 0x50b2506265916071b2619621519021707240519872b6b2a592a561949864a24396b176b15091a971a471a3714371324051baa1b8b197b097a1b5b1948164907196415190)) = box8141_13_gram42_run0 := by decide +kernel

private def box8141_13_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram42_run0.bind (run row8141Orientation.signs 2 0x50b25062))).map Grid.toRows)
private def box8141_13_gram42_run32 : Option (Grid 12) := box8141_13_gram42_run32Rows.map Grid.ofRows
private theorem box8141_13_gram42_run32_eq : (box8141_13_gram42_run0.bind (run row8141Orientation.signs 2 0x50b25062)) = box8141_13_gram42_run32 := by decide +kernel

private theorem box8141_13_gram42_run : box8141_13_gram40_right.bind (run row8141Orientation.signs 34 0x50b2506265916071b2619621519021707240519872b6b2a592a561949864a24396b176b15091a971a471a3714371324051baa1b8b197b097a1b5b1948164907196415190) = box8141_13_gram42_run32 :=
  run_from_eq row8141Orientation.signs 32 2 0x50b2506265916071b2619621519021707240519872b6b2a592a561949864a24396b176b15091a971a471a3714371324051baa1b8b197b097a1b5b1948164907196415190 box8141_13_gram42_run0_eq (box8141_13_gram42_run32_eq)

def box8141_13_gram42 : Tree 12 := .close 34 0x50b2506265916071b2619621519021707240519872b6b2a592a561949864a24396b176b15091a971a471a3714371324051baa1b8b197b097a1b5b1948164907196415190
private theorem box8141_13_gram42_checked : box8141_13_gram42.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram40_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram42_run (by decide +kernel)

def box8141_13_gram40 : Tree 12 := .split 19 0x6194519896b79864816476b15091964196b7619476b196b790b7b19776b1b071907140717031 1 9 (116118928377962) box8141_13_gram41 box8141_13_gram42
private theorem box8141_13_gram40_checked : box8141_13_gram40.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram39_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram40_run box8141_13_gram40_left_eq box8141_13_gram40_right_eq box8141_13_gram41_checked box8141_13_gram42_checked

private def box8141_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram39_right.bind (run row8141Orientation.signs 30 0xa09550626591a971a07160719641519051baa1b8509880956194986496b176b1a170a0b890b7b197b09780959864a07380915091a371b07190717031))).map Grid.toRows)
private def box8141_13_gram43_run0 : Option (Grid 12) := box8141_13_gram43_run0Rows.map Grid.ofRows
private theorem box8141_13_gram43_run0_eq : (box8141_13_gram39_right.bind (run row8141Orientation.signs 30 0xa09550626591a971a07160719641519051baa1b8509880956194986496b176b1a170a0b890b7b197b09780959864a07380915091a371b07190717031)) = box8141_13_gram43_run0 := by decide +kernel

private theorem box8141_13_gram43_run : box8141_13_gram39_right.bind (run row8141Orientation.signs 30 0xa09550626591a971a07160719641519051baa1b8509880956194986496b176b1a170a0b890b7b197b09780959864a07380915091a371b07190717031) = box8141_13_gram43_run0 :=
  box8141_13_gram43_run0_eq

def box8141_13_gram43 : Tree 12 := .close 30 0xa09550626591a971a07160719641519051baa1b8509880956194986496b176b1a170a0b890b7b197b09780959864a07380915091a371b07190717031
private theorem box8141_13_gram43_checked : box8141_13_gram43.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram43_run (by decide +kernel)

def box8141_13_gram39 : Tree 12 := .split 23 0x96b7a1b5a184519051989864816476b1509196415190619496b776b1619450b896b790b776b18091b071b194b491 1 7 (85276773692682) box8141_13_gram40 box8141_13_gram43
private theorem box8141_13_gram39_checked : box8141_13_gram39.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram38_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram39_run box8141_13_gram39_left_eq box8141_13_gram39_right_eq box8141_13_gram40_checked box8141_13_gram43_checked

private def box8141_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram38_right.bind (run row8141Orientation.signs 20 0x90859864506296b165b18091509160719841519081b950b8b197b097b19476b1b491809190719641))).map Grid.toRows)
private def box8141_13_gram44_run0 : Option (Grid 12) := box8141_13_gram44_run0Rows.map Grid.ofRows
private theorem box8141_13_gram44_run0_eq : (box8141_13_gram38_right.bind (run row8141Orientation.signs 20 0x90859864506296b165b18091509160719841519081b950b8b197b097b19476b1b491809190719641)) = box8141_13_gram44_run0 := by decide +kernel

private theorem box8141_13_gram44_run : box8141_13_gram38_right.bind (run row8141Orientation.signs 20 0x90859864506296b165b18091509160719841519081b950b8b197b097b19476b1b491809190719641) = box8141_13_gram44_run0 :=
  box8141_13_gram44_run0_eq

def box8141_13_gram44 : Tree 12 := .close 20 0x90859864506296b165b18091509160719841519081b950b8b197b097b19476b1b491809190719641
private theorem box8141_13_gram44_checked : box8141_13_gram44.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram44_run (by decide +kernel)

def box8141_13_gram38 : Tree 12 := .split 6 0xb47051b8b197b09790717031 1 9 (118593761144660) box8141_13_gram39 box8141_13_gram44
private theorem box8141_13_gram38_checked : box8141_13_gram38.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram38_run box8141_13_gram38_left_eq box8141_13_gram38_right_eq box8141_13_gram39_checked box8141_13_gram44_checked

private def box8141_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram37_right.bind (run row8141Orientation.signs 19 0x605265b1509160716521519021909250652051b850b8b197b097809776b18091907160717031))).map Grid.toRows)
private def box8141_13_gram45_run0 : Option (Grid 12) := box8141_13_gram45_run0Rows.map Grid.ofRows
private theorem box8141_13_gram45_run0_eq : (box8141_13_gram37_right.bind (run row8141Orientation.signs 19 0x605265b1509160716521519021909250652051b850b8b197b097809776b18091907160717031)) = box8141_13_gram45_run0 := by decide +kernel

private theorem box8141_13_gram45_run : box8141_13_gram37_right.bind (run row8141Orientation.signs 19 0x605265b1509160716521519021909250652051b850b8b197b097809776b18091907160717031) = box8141_13_gram45_run0 :=
  box8141_13_gram45_run0_eq

def box8141_13_gram45 : Tree 12 := .close 19 0x605265b1509160716521519021909250652051b850b8b197b097809776b18091907160717031
private theorem box8141_13_gram45_checked : box8141_13_gram45.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram37_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram45_run (by decide +kernel)

def box8141_13_gram37 : Tree 12 := .split 7 0xb194b470b197b097b06290716071 1 7 (88415402979359) box8141_13_gram38 box8141_13_gram45
private theorem box8141_13_gram37_checked : box8141_13_gram37.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram33_right = true :=
  Tree.checkToFrom_split_eq box8141_13_gram37_run box8141_13_gram37_left_eq box8141_13_gram37_right_eq box8141_13_gram38_checked box8141_13_gram45_checked

def box8141_13_gram33 : Tree 12 := .split 14 0x76b1b173b398836463716370607176b1b19780747243437140717031 1 9 (113644095611265) box8141_13_gram34 box8141_13_gram37
private theorem box8141_13_gram33_checked : box8141_13_gram33.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram32_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram33_run box8141_13_gram33_left_eq box8141_13_gram33_right_eq box8141_13_gram34_checked box8141_13_gram37_checked

private def box8141_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram32_right.bind (run row8141Orientation.signs 21 0xb073b394b470b098b061607176b18041403151b8b198b197b09781748074724343719071407174317031))).map Grid.toRows)
private def box8141_13_gram46_run0 : Option (Grid 12) := box8141_13_gram46_run0Rows.map Grid.ofRows
private theorem box8141_13_gram46_run0_eq : (box8141_13_gram32_right.bind (run row8141Orientation.signs 21 0xb073b394b470b098b061607176b18041403151b8b198b197b09781748074724343719071407174317031)) = box8141_13_gram46_run0 := by decide +kernel

private theorem box8141_13_gram46_run : box8141_13_gram32_right.bind (run row8141Orientation.signs 21 0xb073b394b470b098b061607176b18041403151b8b198b197b09781748074724343719071407174317031) = box8141_13_gram46_run0 :=
  box8141_13_gram46_run0_eq

private def box8141_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram46_run0 0 0 1 9 (113644095611265) false).map Grid.toRows)
private def box8141_13_gram46_left : Option (Grid 12) := box8141_13_gram46_leftRows.map Grid.ofRows
private theorem box8141_13_gram46_left_eq : splitChild? row8141Orientation.signs box8141_13_gram46_run0 0 0 1 9 (113644095611265) false = box8141_13_gram46_left := by decide +kernel

private def box8141_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram46_run0 0 0 1 9 (113644095611265) true).map Grid.toRows)
private def box8141_13_gram46_right : Option (Grid 12) := box8141_13_gram46_rightRows.map Grid.ofRows
private theorem box8141_13_gram46_right_eq : splitChild? row8141Orientation.signs box8141_13_gram46_run0 0 0 1 9 (113644095611265) true = box8141_13_gram46_right := by decide +kernel

private def box8141_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram46_left.bind (run row8141Orientation.signs 32 0x509872312170321072312170321072312170321080a772b6b2a5a052a2b1b26172312170321072b6b2a5a2b1a071b2612170724072b6b2a5a243a471a3714371a041321074b9a1b8a498b198a1b5a184a3749864816496415190217087b95198509890b761949864816496b176b1b4918091b07172619641a9b8b19861949864b17396b1b371b370b173b071b370b19890b798648164b071964150b8b194619496b1))).map Grid.toRows)
private def box8141_13_gram47_run0 : Option (Grid 12) := box8141_13_gram47_run0Rows.map Grid.ofRows
private theorem box8141_13_gram47_run0_eq : (box8141_13_gram46_left.bind (run row8141Orientation.signs 32 0x509872312170321072312170321072312170321080a772b6b2a5a052a2b1b26172312170321072b6b2a5a2b1a071b2612170724072b6b2a5a243a471a3714371a041321074b9a1b8a498b198a1b5a184a3749864816496415190217087b95198509890b761949864816496b176b1b4918091b07172619641a9b8b19861949864b17396b1b371b370b173b071b370b19890b798648164b071964150b8b194619496b1)) = box8141_13_gram47_run0 := by decide +kernel

private def box8141_13_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram47_run0.bind (run row8141Orientation.signs 32 0x509872312170321072312170321072312170321080a772b6b2a5a052a2b1b26172312170321072b6b2a5a2b1a071b2612170724072b6b2a5a243a471a3714371a041321074b9a1b8a498b198a1b5a184a3749864816496415190217087b951985098))).map Grid.toRows)
private def box8141_13_gram47_run32 : Option (Grid 12) := box8141_13_gram47_run32Rows.map Grid.ofRows
private theorem box8141_13_gram47_run32_eq : (box8141_13_gram47_run0.bind (run row8141Orientation.signs 32 0x509872312170321072312170321072312170321080a772b6b2a5a052a2b1b26172312170321072b6b2a5a2b1a071b2612170724072b6b2a5a243a471a3714371a041321074b9a1b8a498b198a1b5a184a3749864816496415190217087b951985098)) = box8141_13_gram47_run32 := by decide +kernel

private def box8141_13_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram47_run32.bind (run row8141Orientation.signs 17 0x509872312170321072312170321072312170321080a772b6b2a5a052a2b1b2617231))).map Grid.toRows)
private def box8141_13_gram47_run64 : Option (Grid 12) := box8141_13_gram47_run64Rows.map Grid.ofRows
private theorem box8141_13_gram47_run64_eq : (box8141_13_gram47_run32.bind (run row8141Orientation.signs 17 0x509872312170321072312170321072312170321080a772b6b2a5a052a2b1b2617231)) = box8141_13_gram47_run64 := by decide +kernel

private theorem box8141_13_gram47_run : box8141_13_gram46_left.bind (run row8141Orientation.signs 81 0x509872312170321072312170321072312170321080a772b6b2a5a052a2b1b26172312170321072b6b2a5a2b1a071b2612170724072b6b2a5a243a471a3714371a041321074b9a1b8a498b198a1b5a184a3749864816496415190217087b95198509890b761949864816496b176b1b4918091b07172619641a9b8b19861949864b17396b1b371b370b173b071b370b19890b798648164b071964150b8b194619496b1) = box8141_13_gram47_run64 :=
  run_from_eq row8141Orientation.signs 32 49 0x509872312170321072312170321072312170321080a772b6b2a5a052a2b1b26172312170321072b6b2a5a2b1a071b2612170724072b6b2a5a243a471a3714371a041321074b9a1b8a498b198a1b5a184a3749864816496415190217087b95198509890b761949864816496b176b1b4918091b07172619641a9b8b19861949864b17396b1b371b370b173b071b370b19890b798648164b071964150b8b194619496b1 box8141_13_gram47_run0_eq (run_from_eq row8141Orientation.signs 32 17 0x509872312170321072312170321072312170321080a772b6b2a5a052a2b1b26172312170321072b6b2a5a2b1a071b2612170724072b6b2a5a243a471a3714371a041321074b9a1b8a498b198a1b5a184a3749864816496415190217087b951985098 box8141_13_gram47_run32_eq (box8141_13_gram47_run64_eq))

private def box8141_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram47_run64 0 0 1 7 (100969920126069) false).map Grid.toRows)
private def box8141_13_gram47_left : Option (Grid 12) := box8141_13_gram47_leftRows.map Grid.ofRows
private theorem box8141_13_gram47_left_eq : splitChild? row8141Orientation.signs box8141_13_gram47_run64 0 0 1 7 (100969920126069) false = box8141_13_gram47_left := by decide +kernel

private def box8141_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram47_run64 0 0 1 7 (100969920126069) true).map Grid.toRows)
private def box8141_13_gram47_right : Option (Grid 12) := box8141_13_gram47_rightRows.map Grid.ofRows
private theorem box8141_13_gram47_right_eq : splitChild? row8141Orientation.signs box8141_13_gram47_run64 0 0 1 7 (100969920126069) true = box8141_13_gram47_right := by decide +kernel

private def box8141_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram47_left.bind (run row8141Orientation.signs 32 0x219551b2b19292b1b2615190b170217072b990b792a550b2a952b05292b1a971b071b2612170a1b8a2b592a5b173b062a971a27190716071b26172317031a17021703210))).map Grid.toRows)
private def box8141_13_gram48_run0 : Option (Grid 12) := box8141_13_gram48_run0Rows.map Grid.ofRows
private theorem box8141_13_gram48_run0_eq : (box8141_13_gram47_left.bind (run row8141Orientation.signs 32 0x219551b2b19292b1b2615190b170217072b990b792a550b2a952b05292b1a971b071b2612170a1b8a2b592a5b173b062a971a27190716071b26172317031a17021703210)) = box8141_13_gram48_run0 := by decide +kernel

private def box8141_13_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram48_run0.bind (run row8141Orientation.signs 2 0x219551b2))).map Grid.toRows)
private def box8141_13_gram48_run32 : Option (Grid 12) := box8141_13_gram48_run32Rows.map Grid.ofRows
private theorem box8141_13_gram48_run32_eq : (box8141_13_gram48_run0.bind (run row8141Orientation.signs 2 0x219551b2)) = box8141_13_gram48_run32 := by decide +kernel

private theorem box8141_13_gram48_run : box8141_13_gram47_left.bind (run row8141Orientation.signs 34 0x219551b2b19292b1b2615190b170217072b990b792a550b2a952b05292b1a971b071b2612170a1b8a2b592a5b173b062a971a27190716071b26172317031a17021703210) = box8141_13_gram48_run32 :=
  run_from_eq row8141Orientation.signs 32 2 0x219551b2b19292b1b2615190b170217072b990b792a550b2a952b05292b1a971b071b2612170a1b8a2b592a5b173b062a971a27190716071b26172317031a17021703210 box8141_13_gram48_run0_eq (box8141_13_gram48_run32_eq)

def box8141_13_gram48 : Tree 12 := .close 34 0x219551b2b19292b1b2615190b170217072b990b792a550b2a952b05292b1a971b071b2612170a1b8a2b592a5b173b062a971a27190716071b26172317031a17021703210
private theorem box8141_13_gram48_checked : box8141_13_gram48.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram47_left = true :=
  Tree.checkToFrom_close_eq box8141_13_gram48_run (by decide +kernel)

private def box8141_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram47_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_13_gram49_run0 : Option (Grid 12) := box8141_13_gram49_run0Rows.map Grid.ofRows
private theorem box8141_13_gram49_run0_eq : (box8141_13_gram47_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_13_gram49_run0 := by decide +kernel

private theorem box8141_13_gram49_run : box8141_13_gram47_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_13_gram49_run0 :=
  box8141_13_gram49_run0_eq

def box8141_13_gram49 : Tree 12 := .close 1 0x9071
private theorem box8141_13_gram49_checked : box8141_13_gram49.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram47_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram49_run (by decide +kernel)

def box8141_13_gram47 : Tree 12 := .split 81 0x509872312170321072312170321072312170321080a772b6b2a5a052a2b1b26172312170321072b6b2a5a2b1a071b2612170724072b6b2a5a243a471a3714371a041321074b9a1b8a498b198a1b5a184a3749864816496415190217087b95198509890b761949864816496b176b1b4918091b07172619641a9b8b19861949864b17396b1b371b370b173b071b370b19890b798648164b071964150b8b194619496b1 1 7 (100969920126069) box8141_13_gram48 box8141_13_gram49
private theorem box8141_13_gram47_checked : box8141_13_gram47.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram46_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram47_run box8141_13_gram47_left_eq box8141_13_gram47_right_eq box8141_13_gram48_checked box8141_13_gram49_checked

private def box8141_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram46_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_13_gram50_run0 : Option (Grid 12) := box8141_13_gram50_run0Rows.map Grid.ofRows
private theorem box8141_13_gram50_run0_eq : (box8141_13_gram46_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_13_gram50_run0 := by decide +kernel

private theorem box8141_13_gram50_run : box8141_13_gram46_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_13_gram50_run0 :=
  box8141_13_gram50_run0_eq

def box8141_13_gram50 : Tree 12 := .close 1 0x9071
private theorem box8141_13_gram50_checked : box8141_13_gram50.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram46_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram50_run (by decide +kernel)

def box8141_13_gram46 : Tree 12 := .split 21 0xb073b394b470b098b061607176b18041403151b8b198b197b09781748074724343719071407174317031 1 9 (113644095611265) box8141_13_gram47 box8141_13_gram50
private theorem box8141_13_gram46_checked : box8141_13_gram46.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram32_right = true :=
  Tree.checkToFrom_split_eq box8141_13_gram46_run box8141_13_gram46_left_eq box8141_13_gram46_right_eq box8141_13_gram47_checked box8141_13_gram50_checked

def box8141_13_gram32 : Tree 12 := .split 0 0x0 1 7 (94692661552714) box8141_13_gram33 box8141_13_gram46
theorem box8141_13_gram32_checked : box8141_13_gram32.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box8141_13_gram32_run box8141_13_gram32_left_eq box8141_13_gram32_right_eq box8141_13_gram33_checked box8141_13_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

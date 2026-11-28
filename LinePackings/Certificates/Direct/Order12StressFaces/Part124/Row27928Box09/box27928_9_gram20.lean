module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box09.Bounds

/-! # Gram checks for row 27928 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27928_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram2_right.bind (run row27928Orientation.signs 1 0x9031))).map Grid.toRows)
private def box27928_9_gram20_run0 : Option (Grid 12) := box27928_9_gram20_run0Rows.map Grid.ofRows
private theorem box27928_9_gram20_run0_eq : (box27928_9_gram2_right.bind (run row27928Orientation.signs 1 0x9031)) = box27928_9_gram20_run0 := by decide +kernel

private theorem box27928_9_gram20_run : box27928_9_gram2_right.bind (run row27928Orientation.signs 1 0x9031) = box27928_9_gram20_run0 :=
  box27928_9_gram20_run0_eq

private def box27928_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram20_run0 0 0 1 6 (58186708594731) false).map Grid.toRows)
private def box27928_9_gram20_left : Option (Grid 12) := box27928_9_gram20_leftRows.map Grid.ofRows
private theorem box27928_9_gram20_left_eq : splitChild? row27928Orientation.signs box27928_9_gram20_run0 0 0 1 6 (58186708594731) false = box27928_9_gram20_left := by decide +kernel

private def box27928_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram20_run0 0 0 1 6 (58186708594731) true).map Grid.toRows)
private def box27928_9_gram20_right : Option (Grid 12) := box27928_9_gram20_rightRows.map Grid.ofRows
private theorem box27928_9_gram20_right_eq : splitChild? row27928Orientation.signs box27928_9_gram20_run0 0 0 1 6 (58186708594731) true = box27928_9_gram20_right := by decide +kernel

private theorem box27928_9_gram21_run : box27928_9_gram20_left.bind (run row27928Orientation.signs 0 0x0) = box27928_9_gram20_left :=
  run_from_zero row27928Orientation.signs 0 box27928_9_gram20_left

private def box27928_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram20_left 0 0 1 9 (93553163810495) false).map Grid.toRows)
private def box27928_9_gram21_left : Option (Grid 12) := box27928_9_gram21_leftRows.map Grid.ofRows
private theorem box27928_9_gram21_left_eq : splitChild? row27928Orientation.signs box27928_9_gram20_left 0 0 1 9 (93553163810495) false = box27928_9_gram21_left := by decide +kernel

private def box27928_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram20_left 0 0 1 9 (93553163810495) true).map Grid.toRows)
private def box27928_9_gram21_right : Option (Grid 12) := box27928_9_gram21_rightRows.map Grid.ofRows
private theorem box27928_9_gram21_right_eq : splitChild? row27928Orientation.signs box27928_9_gram20_left 0 0 1 9 (93553163810495) true = box27928_9_gram21_right := by decide +kernel

private def box27928_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram21_left.bind (run row27928Orientation.signs 17 0x84934391409194a094a18691a091a0818531a196a0968193b0838091609190312190))).map Grid.toRows)
private def box27928_9_gram22_run0 : Option (Grid 12) := box27928_9_gram22_run0Rows.map Grid.ofRows
private theorem box27928_9_gram22_run0_eq : (box27928_9_gram21_left.bind (run row27928Orientation.signs 17 0x84934391409194a094a18691a091a0818531a196a0968193b0838091609190312190)) = box27928_9_gram22_run0 := by decide +kernel

private theorem box27928_9_gram22_run : box27928_9_gram21_left.bind (run row27928Orientation.signs 17 0x84934391409194a094a18691a091a0818531a196a0968193b0838091609190312190) = box27928_9_gram22_run0 :=
  box27928_9_gram22_run0_eq

private def box27928_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram22_run0 0 0 1 6 (40752057728322) false).map Grid.toRows)
private def box27928_9_gram22_left : Option (Grid 12) := box27928_9_gram22_leftRows.map Grid.ofRows
private theorem box27928_9_gram22_left_eq : splitChild? row27928Orientation.signs box27928_9_gram22_run0 0 0 1 6 (40752057728322) false = box27928_9_gram22_left := by decide +kernel

private def box27928_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram22_run0 0 0 1 6 (40752057728322) true).map Grid.toRows)
private def box27928_9_gram22_right : Option (Grid 12) := box27928_9_gram22_rightRows.map Grid.ofRows
private theorem box27928_9_gram22_right_eq : splitChild? row27928Orientation.signs box27928_9_gram22_run0 0 0 1 6 (40752057728322) true = box27928_9_gram22_right := by decide +kernel

private def box27928_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram22_left.bind (run row27928Orientation.signs 32 0x42b7b283b472b49042903210b39842b7b065b983b28340918261b251602194a0b49021903210b398b986b685b065b983b6533291a091409185615361926152615061a031603194a02190b398a396a196b986a386b685b653a06286916391a291409185615361926163516031602194a0))).map Grid.toRows)
private def box27928_9_gram23_run0 : Option (Grid 12) := box27928_9_gram23_run0Rows.map Grid.ofRows
private theorem box27928_9_gram23_run0_eq : (box27928_9_gram22_left.bind (run row27928Orientation.signs 32 0x42b7b283b472b49042903210b39842b7b065b983b28340918261b251602194a0b49021903210b398b986b685b065b983b6533291a091409185615361926152615061a031603194a02190b398a396a196b986a386b685b653a06286916391a291409185615361926163516031602194a0)) = box27928_9_gram23_run0 := by decide +kernel

private def box27928_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram23_run0.bind (run row27928Orientation.signs 24 0x42b7b283b472b49042903210b39842b7b065b983b28340918261b251602194a0b49021903210b398b986b685b065b983))).map Grid.toRows)
private def box27928_9_gram23_run32 : Option (Grid 12) := box27928_9_gram23_run32Rows.map Grid.ofRows
private theorem box27928_9_gram23_run32_eq : (box27928_9_gram23_run0.bind (run row27928Orientation.signs 24 0x42b7b283b472b49042903210b39842b7b065b983b28340918261b251602194a0b49021903210b398b986b685b065b983)) = box27928_9_gram23_run32 := by decide +kernel

private theorem box27928_9_gram23_run : box27928_9_gram22_left.bind (run row27928Orientation.signs 56 0x42b7b283b472b49042903210b39842b7b065b983b28340918261b251602194a0b49021903210b398b986b685b065b983b6533291a091409185615361926152615061a031603194a02190b398a396a196b986a386b685b653a06286916391a291409185615361926163516031602194a0) = box27928_9_gram23_run32 :=
  run_from_eq row27928Orientation.signs 32 24 0x42b7b283b472b49042903210b39842b7b065b983b28340918261b251602194a0b49021903210b398b986b685b065b983b6533291a091409185615361926152615061a031603194a02190b398a396a196b986a386b685b653a06286916391a291409185615361926163516031602194a0 box27928_9_gram23_run0_eq (box27928_9_gram23_run32_eq)

def box27928_9_gram23 : Tree 12 := .close 56 0x42b7b283b472b49042903210b39842b7b065b983b28340918261b251602194a0b49021903210b398b986b685b065b983b6533291a091409185615361926152615061a031603194a02190b398a396a196b986a386b685b653a06286916391a291409185615361926163516031602194a0
private theorem box27928_9_gram23_checked : box27928_9_gram23.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box27928_9_gram23_run (by decide +kernel)

private def box27928_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram22_right.bind (run row27928Orientation.signs 9 0x94a0a062a2914091603194a02190a1968691))).map Grid.toRows)
private def box27928_9_gram24_run0 : Option (Grid 12) := box27928_9_gram24_run0Rows.map Grid.ofRows
private theorem box27928_9_gram24_run0_eq : (box27928_9_gram22_right.bind (run row27928Orientation.signs 9 0x94a0a062a2914091603194a02190a1968691)) = box27928_9_gram24_run0 := by decide +kernel

private theorem box27928_9_gram24_run : box27928_9_gram22_right.bind (run row27928Orientation.signs 9 0x94a0a062a2914091603194a02190a1968691) = box27928_9_gram24_run0 :=
  box27928_9_gram24_run0_eq

private def box27928_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram24_run0 0 0 1 9 (82556785834095) false).map Grid.toRows)
private def box27928_9_gram24_left : Option (Grid 12) := box27928_9_gram24_leftRows.map Grid.ofRows
private theorem box27928_9_gram24_left_eq : splitChild? row27928Orientation.signs box27928_9_gram24_run0 0 0 1 9 (82556785834095) false = box27928_9_gram24_left := by decide +kernel

private def box27928_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram24_run0 0 0 1 9 (82556785834095) true).map Grid.toRows)
private def box27928_9_gram24_right : Option (Grid 12) := box27928_9_gram24_rightRows.map Grid.ofRows
private theorem box27928_9_gram24_right_eq : splitChild? row27928Orientation.signs box27928_9_gram24_run0 0 0 1 9 (82556785834095) true = box27928_9_gram24_right := by decide +kernel

private def box27928_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram24_left.bind (run row27928Orientation.signs 32 0x82748472874284914291826194a087902190974087648763739273827082847297427642649142913291a09180914091976192618261974194a021903210a19671828691849163918291a09140919261826190312190))).map Grid.toRows)
private def box27928_9_gram25_run0 : Option (Grid 12) := box27928_9_gram25_run0Rows.map Grid.ofRows
private theorem box27928_9_gram25_run0_eq : (box27928_9_gram24_left.bind (run row27928Orientation.signs 32 0x82748472874284914291826194a087902190974087648763739273827082847297427642649142913291a09180914091976192618261974194a021903210a19671828691849163918291a09140919261826190312190)) = box27928_9_gram25_run0 := by decide +kernel

private def box27928_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram25_run0.bind (run row27928Orientation.signs 11 0x82748472874284914291826194a08790219097408764))).map Grid.toRows)
private def box27928_9_gram25_run32 : Option (Grid 12) := box27928_9_gram25_run32Rows.map Grid.ofRows
private theorem box27928_9_gram25_run32_eq : (box27928_9_gram25_run0.bind (run row27928Orientation.signs 11 0x82748472874284914291826194a08790219097408764)) = box27928_9_gram25_run32 := by decide +kernel

private theorem box27928_9_gram25_run : box27928_9_gram24_left.bind (run row27928Orientation.signs 43 0x82748472874284914291826194a087902190974087648763739273827082847297427642649142913291a09180914091976192618261974194a021903210a19671828691849163918291a09140919261826190312190) = box27928_9_gram25_run32 :=
  run_from_eq row27928Orientation.signs 32 11 0x82748472874284914291826194a087902190974087648763739273827082847297427642649142913291a09180914091976192618261974194a021903210a19671828691849163918291a09140919261826190312190 box27928_9_gram25_run0_eq (box27928_9_gram25_run32_eq)

def box27928_9_gram25 : Tree 12 := .close 43 0x82748472874284914291826194a087902190974087648763739273827082847297427642649142913291a09180914091976192618261974194a021903210a19671828691849163918291a09140919261826190312190
private theorem box27928_9_gram25_checked : box27928_9_gram25.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box27928_9_gram25_run (by decide +kernel)

private def box27928_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram24_right.bind (run row27928Orientation.signs 32 0x82748472874287328491829142919261826194a021903210736473828472a062764286916491439182914291a09192618261602194a02190a296a19681937362a06276428691649163914291329160914091926190312190))).map Grid.toRows)
private def box27928_9_gram26_run0 : Option (Grid 12) := box27928_9_gram26_run0Rows.map Grid.ofRows
private theorem box27928_9_gram26_run0_eq : (box27928_9_gram24_right.bind (run row27928Orientation.signs 32 0x82748472874287328491829142919261826194a021903210736473828472a062764286916491439182914291a09192618261602194a02190a296a19681937362a06276428691649163914291329160914091926190312190)) = box27928_9_gram26_run0 := by decide +kernel

private def box27928_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram26_run0.bind (run row27928Orientation.signs 12 0x82748472874287328491829142919261826194a021903210))).map Grid.toRows)
private def box27928_9_gram26_run32 : Option (Grid 12) := box27928_9_gram26_run32Rows.map Grid.ofRows
private theorem box27928_9_gram26_run32_eq : (box27928_9_gram26_run0.bind (run row27928Orientation.signs 12 0x82748472874287328491829142919261826194a021903210)) = box27928_9_gram26_run32 := by decide +kernel

private theorem box27928_9_gram26_run : box27928_9_gram24_right.bind (run row27928Orientation.signs 44 0x82748472874287328491829142919261826194a021903210736473828472a062764286916491439182914291a09192618261602194a02190a296a19681937362a06276428691649163914291329160914091926190312190) = box27928_9_gram26_run32 :=
  run_from_eq row27928Orientation.signs 32 12 0x82748472874287328491829142919261826194a021903210736473828472a062764286916491439182914291a09192618261602194a02190a296a19681937362a06276428691649163914291329160914091926190312190 box27928_9_gram26_run0_eq (box27928_9_gram26_run32_eq)

def box27928_9_gram26 : Tree 12 := .close 44 0x82748472874287328491829142919261826194a021903210736473828472a062764286916491439182914291a09192618261602194a02190a296a19681937362a06276428691649163914291329160914091926190312190
private theorem box27928_9_gram26_checked : box27928_9_gram26.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box27928_9_gram26_run (by decide +kernel)

def box27928_9_gram24 : Tree 12 := .split 9 0x94a0a062a2914091603194a02190a1968691 1 9 (82556785834095) box27928_9_gram25 box27928_9_gram26
private theorem box27928_9_gram24_checked : box27928_9_gram24.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box27928_9_gram24_run box27928_9_gram24_left_eq box27928_9_gram24_right_eq box27928_9_gram25_checked box27928_9_gram26_checked

def box27928_9_gram22 : Tree 12 := .split 17 0x84934391409194a094a18691a091a0818531a196a0968193b0838091609190312190 1 6 (40752057728322) box27928_9_gram23 box27928_9_gram24
private theorem box27928_9_gram22_checked : box27928_9_gram22.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram21_left = true :=
  Tree.checkToFrom_split_eq box27928_9_gram22_run box27928_9_gram22_left_eq box27928_9_gram22_right_eq box27928_9_gram23_checked box27928_9_gram24_checked

private def box27928_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram21_right.bind (run row27928Orientation.signs 11 0xa091a081a196a0968193329180916091903160212190))).map Grid.toRows)
private def box27928_9_gram27_run0 : Option (Grid 12) := box27928_9_gram27_run0Rows.map Grid.ofRows
private theorem box27928_9_gram27_run0_eq : (box27928_9_gram21_right.bind (run row27928Orientation.signs 11 0xa091a081a196a0968193329180916091903160212190)) = box27928_9_gram27_run0 := by decide +kernel

private theorem box27928_9_gram27_run : box27928_9_gram21_right.bind (run row27928Orientation.signs 11 0xa091a081a196a0968193329180916091903160212190) = box27928_9_gram27_run0 :=
  box27928_9_gram27_run0_eq

private def box27928_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram27_run0 0 0 1 6 (40752057728322) false).map Grid.toRows)
private def box27928_9_gram27_left : Option (Grid 12) := box27928_9_gram27_leftRows.map Grid.ofRows
private theorem box27928_9_gram27_left_eq : splitChild? row27928Orientation.signs box27928_9_gram27_run0 0 0 1 6 (40752057728322) false = box27928_9_gram27_left := by decide +kernel

private def box27928_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram27_run0 0 0 1 6 (40752057728322) true).map Grid.toRows)
private def box27928_9_gram27_right : Option (Grid 12) := box27928_9_gram27_rightRows.map Grid.ofRows
private theorem box27928_9_gram27_right_eq : splitChild? row27928Orientation.signs box27928_9_gram27_run0 0 0 1 6 (40752057728322) true = box27928_9_gram27_right := by decide +kernel

private def box27928_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram27_left.bind (run row27928Orientation.signs 4 0x6193639161936351))).map Grid.toRows)
private def box27928_9_gram28_run0 : Option (Grid 12) := box27928_9_gram28_run0Rows.map Grid.ofRows
private theorem box27928_9_gram28_run0_eq : (box27928_9_gram27_left.bind (run row27928Orientation.signs 4 0x6193639161936351)) = box27928_9_gram28_run0 := by decide +kernel

private theorem box27928_9_gram28_run : box27928_9_gram27_left.bind (run row27928Orientation.signs 4 0x6193639161936351) = box27928_9_gram28_run0 :=
  box27928_9_gram28_run0_eq

def box27928_9_gram28 : Tree 12 := .close 4 0x6193639161936351
private theorem box27928_9_gram28_checked : box27928_9_gram28.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box27928_9_gram28_run (by decide +kernel)

private def box27928_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram27_right.bind (run row27928Orientation.signs 22 0x94a03210a2968493a06243914091926194a02190a296a196a0628691a2916091436192615261602121303210))).map Grid.toRows)
private def box27928_9_gram29_run0 : Option (Grid 12) := box27928_9_gram29_run0Rows.map Grid.ofRows
private theorem box27928_9_gram29_run0_eq : (box27928_9_gram27_right.bind (run row27928Orientation.signs 22 0x94a03210a2968493a06243914091926194a02190a296a196a0628691a2916091436192615261602121303210)) = box27928_9_gram29_run0 := by decide +kernel

private theorem box27928_9_gram29_run : box27928_9_gram27_right.bind (run row27928Orientation.signs 22 0x94a03210a2968493a06243914091926194a02190a296a196a0628691a2916091436192615261602121303210) = box27928_9_gram29_run0 :=
  box27928_9_gram29_run0_eq

private def box27928_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram29_run0 0 0 1 9 (104549541786895) false).map Grid.toRows)
private def box27928_9_gram29_left : Option (Grid 12) := box27928_9_gram29_leftRows.map Grid.ofRows
private theorem box27928_9_gram29_left_eq : splitChild? row27928Orientation.signs box27928_9_gram29_run0 0 0 1 9 (104549541786895) false = box27928_9_gram29_left := by decide +kernel

private def box27928_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram29_run0 0 0 1 9 (104549541786895) true).map Grid.toRows)
private def box27928_9_gram29_right : Option (Grid 12) := box27928_9_gram29_rightRows.map Grid.ofRows
private theorem box27928_9_gram29_right_eq : splitChild? row27928Orientation.signs box27928_9_gram29_run0 0 0 1 9 (104549541786895) true = box27928_9_gram29_right := by decide +kernel

private def box27928_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram29_left.bind (run row27928Orientation.signs 32 0x432032984287827484728732849182914291329140919261826194a0219032107364819373827362a06276428691649163914391829142913291a0916091409192618261903160212190))).map Grid.toRows)
private def box27928_9_gram30_run0 : Option (Grid 12) := box27928_9_gram30_run0Rows.map Grid.ofRows
private theorem box27928_9_gram30_run0_eq : (box27928_9_gram29_left.bind (run row27928Orientation.signs 32 0x432032984287827484728732849182914291329140919261826194a0219032107364819373827362a06276428691649163914391829142913291a0916091409192618261903160212190)) = box27928_9_gram30_run0 := by decide +kernel

private def box27928_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram30_run0.bind (run row27928Orientation.signs 5 0x43203298428782748472))).map Grid.toRows)
private def box27928_9_gram30_run32 : Option (Grid 12) := box27928_9_gram30_run32Rows.map Grid.ofRows
private theorem box27928_9_gram30_run32_eq : (box27928_9_gram30_run0.bind (run row27928Orientation.signs 5 0x43203298428782748472)) = box27928_9_gram30_run32 := by decide +kernel

private theorem box27928_9_gram30_run : box27928_9_gram29_left.bind (run row27928Orientation.signs 37 0x432032984287827484728732849182914291329140919261826194a0219032107364819373827362a06276428691649163914391829142913291a0916091409192618261903160212190) = box27928_9_gram30_run32 :=
  run_from_eq row27928Orientation.signs 32 5 0x432032984287827484728732849182914291329140919261826194a0219032107364819373827362a06276428691649163914391829142913291a0916091409192618261903160212190 box27928_9_gram30_run0_eq (box27928_9_gram30_run32_eq)

def box27928_9_gram30 : Tree 12 := .close 37 0x432032984287827484728732849182914291329140919261826194a0219032107364819373827362a06276428691649163914391829142913291a0916091409192618261903160212190
private theorem box27928_9_gram30_checked : box27928_9_gram30.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box27928_9_gram30_run (by decide +kernel)

private def box27928_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram29_right.bind (run row27928Orientation.signs 32 0x842084b742878274b48284728732849182914291329180918261b451b251543194a02130736481937382b1827362a062764286916491639143918291429132916091409194619261b251903160212190))).map Grid.toRows)
private def box27928_9_gram31_run0 : Option (Grid 12) := box27928_9_gram31_run0Rows.map Grid.ofRows
private theorem box27928_9_gram31_run0_eq : (box27928_9_gram29_right.bind (run row27928Orientation.signs 32 0x842084b742878274b48284728732849182914291329180918261b451b251543194a02130736481937382b1827362a062764286916491639143918291429132916091409194619261b251903160212190)) = box27928_9_gram31_run0 := by decide +kernel

private def box27928_9_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram31_run0.bind (run row27928Orientation.signs 8 0x842084b742878274b482847287328491))).map Grid.toRows)
private def box27928_9_gram31_run32 : Option (Grid 12) := box27928_9_gram31_run32Rows.map Grid.ofRows
private theorem box27928_9_gram31_run32_eq : (box27928_9_gram31_run0.bind (run row27928Orientation.signs 8 0x842084b742878274b482847287328491)) = box27928_9_gram31_run32 := by decide +kernel

private theorem box27928_9_gram31_run : box27928_9_gram29_right.bind (run row27928Orientation.signs 40 0x842084b742878274b48284728732849182914291329180918261b451b251543194a02130736481937382b1827362a062764286916491639143918291429132916091409194619261b251903160212190) = box27928_9_gram31_run32 :=
  run_from_eq row27928Orientation.signs 32 8 0x842084b742878274b48284728732849182914291329180918261b451b251543194a02130736481937382b1827362a062764286916491639143918291429132916091409194619261b251903160212190 box27928_9_gram31_run0_eq (box27928_9_gram31_run32_eq)

def box27928_9_gram31 : Tree 12 := .close 40 0x842084b742878274b48284728732849182914291329180918261b451b251543194a02130736481937382b1827362a062764286916491639143918291429132916091409194619261b251903160212190
private theorem box27928_9_gram31_checked : box27928_9_gram31.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box27928_9_gram31_run (by decide +kernel)

def box27928_9_gram29 : Tree 12 := .split 22 0x94a03210a2968493a06243914091926194a02190a296a196a0628691a2916091436192615261602121303210 1 9 (104549541786895) box27928_9_gram30 box27928_9_gram31
private theorem box27928_9_gram29_checked : box27928_9_gram29.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram27_right = true :=
  Tree.checkToFrom_split_eq box27928_9_gram29_run box27928_9_gram29_left_eq box27928_9_gram29_right_eq box27928_9_gram30_checked box27928_9_gram31_checked

def box27928_9_gram27 : Tree 12 := .split 11 0xa091a081a196a0968193329180916091903160212190 1 6 (40752057728322) box27928_9_gram28 box27928_9_gram29
private theorem box27928_9_gram27_checked : box27928_9_gram27.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram21_right = true :=
  Tree.checkToFrom_split_eq box27928_9_gram27_run box27928_9_gram27_left_eq box27928_9_gram27_right_eq box27928_9_gram28_checked box27928_9_gram29_checked

def box27928_9_gram21 : Tree 12 := .split 0 0x0 1 9 (93553163810495) box27928_9_gram22 box27928_9_gram27
private theorem box27928_9_gram21_checked : box27928_9_gram21.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box27928_9_gram21_run box27928_9_gram21_left_eq box27928_9_gram21_right_eq box27928_9_gram22_checked box27928_9_gram27_checked

private def box27928_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram20_right.bind (run row27928Orientation.signs 2 0xa1966031))).map Grid.toRows)
private def box27928_9_gram32_run0 : Option (Grid 12) := box27928_9_gram32_run0Rows.map Grid.ofRows
private theorem box27928_9_gram32_run0_eq : (box27928_9_gram20_right.bind (run row27928Orientation.signs 2 0xa1966031)) = box27928_9_gram32_run0 := by decide +kernel

private theorem box27928_9_gram32_run : box27928_9_gram20_right.bind (run row27928Orientation.signs 2 0xa1966031) = box27928_9_gram32_run0 :=
  box27928_9_gram32_run0_eq

private def box27928_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram32_run0 0 0 1 9 (93553163810495) false).map Grid.toRows)
private def box27928_9_gram32_left : Option (Grid 12) := box27928_9_gram32_leftRows.map Grid.ofRows
private theorem box27928_9_gram32_left_eq : splitChild? row27928Orientation.signs box27928_9_gram32_run0 0 0 1 9 (93553163810495) false = box27928_9_gram32_left := by decide +kernel

private def box27928_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram32_run0 0 0 1 9 (93553163810495) true).map Grid.toRows)
private def box27928_9_gram32_right : Option (Grid 12) := box27928_9_gram32_rightRows.map Grid.ofRows
private theorem box27928_9_gram32_right_eq : splitChild? row27928Orientation.signs box27928_9_gram32_run0 0 0 1 9 (93553163810495) true = box27928_9_gram32_right := by decide +kernel

private def box27928_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram32_left.bind (run row27928Orientation.signs 17 0x21908493439194a0a062a091a081a296a1968193a062a29180916091926190312190))).map Grid.toRows)
private def box27928_9_gram33_run0 : Option (Grid 12) := box27928_9_gram33_run0Rows.map Grid.ofRows
private theorem box27928_9_gram33_run0_eq : (box27928_9_gram32_left.bind (run row27928Orientation.signs 17 0x21908493439194a0a062a091a081a296a1968193a062a29180916091926190312190)) = box27928_9_gram33_run0 := by decide +kernel

private theorem box27928_9_gram33_run : box27928_9_gram32_left.bind (run row27928Orientation.signs 17 0x21908493439194a0a062a091a081a296a1968193a062a29180916091926190312190) = box27928_9_gram33_run0 :=
  box27928_9_gram33_run0_eq

private def box27928_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram33_run0 0 0 1 6 (75621359461139) false).map Grid.toRows)
private def box27928_9_gram33_left : Option (Grid 12) := box27928_9_gram33_leftRows.map Grid.ofRows
private theorem box27928_9_gram33_left_eq : splitChild? row27928Orientation.signs box27928_9_gram33_run0 0 0 1 6 (75621359461139) false = box27928_9_gram33_left := by decide +kernel

private def box27928_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram33_run0 0 0 1 6 (75621359461139) true).map Grid.toRows)
private def box27928_9_gram33_right : Option (Grid 12) := box27928_9_gram33_rightRows.map Grid.ofRows
private theorem box27928_9_gram33_right_eq : splitChild? row27928Orientation.signs box27928_9_gram33_run0 0 0 1 6 (75621359461139) true = box27928_9_gram33_right := by decide +kernel

private def box27928_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram33_left.bind (run row27928Orientation.signs 14 0x94a0321073a4a762a062a3914391409194a0a296a196a06292616031))).map Grid.toRows)
private def box27928_9_gram34_run0 : Option (Grid 12) := box27928_9_gram34_run0Rows.map Grid.ofRows
private theorem box27928_9_gram34_run0_eq : (box27928_9_gram33_left.bind (run row27928Orientation.signs 14 0x94a0321073a4a762a062a3914391409194a0a296a196a06292616031)) = box27928_9_gram34_run0 := by decide +kernel

private theorem box27928_9_gram34_run : box27928_9_gram33_left.bind (run row27928Orientation.signs 14 0x94a0321073a4a762a062a3914391409194a0a296a196a06292616031) = box27928_9_gram34_run0 :=
  box27928_9_gram34_run0_eq

private def box27928_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram34_run0 0 0 1 9 (82556785834095) false).map Grid.toRows)
private def box27928_9_gram34_left : Option (Grid 12) := box27928_9_gram34_leftRows.map Grid.ofRows
private theorem box27928_9_gram34_left_eq : splitChild? row27928Orientation.signs box27928_9_gram34_run0 0 0 1 9 (82556785834095) false = box27928_9_gram34_left := by decide +kernel

private def box27928_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram34_run0 0 0 1 9 (82556785834095) true).map Grid.toRows)
private def box27928_9_gram34_right : Option (Grid 12) := box27928_9_gram34_rightRows.map Grid.ofRows
private theorem box27928_9_gram34_right_eq : splitChild? row27928Orientation.signs box27928_9_gram34_run0 0 0 1 9 (82556785834095) true = box27928_9_gram34_right := by decide +kernel

private def box27928_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram34_left.bind (run row27928Orientation.signs 25 0x82748472874287328491829142913291926194a0219032107364819373827642649163914391829142914091926190312190))).map Grid.toRows)
private def box27928_9_gram35_run0 : Option (Grid 12) := box27928_9_gram35_run0Rows.map Grid.ofRows
private theorem box27928_9_gram35_run0_eq : (box27928_9_gram34_left.bind (run row27928Orientation.signs 25 0x82748472874287328491829142913291926194a0219032107364819373827642649163914391829142914091926190312190)) = box27928_9_gram35_run0 := by decide +kernel

private theorem box27928_9_gram35_run : box27928_9_gram34_left.bind (run row27928Orientation.signs 25 0x82748472874287328491829142913291926194a0219032107364819373827642649163914391829142914091926190312190) = box27928_9_gram35_run0 :=
  box27928_9_gram35_run0_eq

def box27928_9_gram35 : Tree 12 := .close 25 0x82748472874287328491829142913291926194a0219032107364819373827642649163914391829142914091926190312190
private theorem box27928_9_gram35_checked : box27928_9_gram35.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram34_left = true :=
  Tree.checkToFrom_close_eq box27928_9_gram35_run (by decide +kernel)

private def box27928_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram34_right.bind (run row27928Orientation.signs 32 0x817487647164716371828472873276328491649182914291329192613261862194a021907364819373827642649163914391829142913291a09140919461926190312190))).map Grid.toRows)
private def box27928_9_gram36_run0 : Option (Grid 12) := box27928_9_gram36_run0Rows.map Grid.ofRows
private theorem box27928_9_gram36_run0_eq : (box27928_9_gram34_right.bind (run row27928Orientation.signs 32 0x817487647164716371828472873276328491649182914291329192613261862194a021907364819373827642649163914391829142913291a09140919461926190312190)) = box27928_9_gram36_run0 := by decide +kernel

private def box27928_9_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram36_run0.bind (run row27928Orientation.signs 2 0x81748764))).map Grid.toRows)
private def box27928_9_gram36_run32 : Option (Grid 12) := box27928_9_gram36_run32Rows.map Grid.ofRows
private theorem box27928_9_gram36_run32_eq : (box27928_9_gram36_run0.bind (run row27928Orientation.signs 2 0x81748764)) = box27928_9_gram36_run32 := by decide +kernel

private theorem box27928_9_gram36_run : box27928_9_gram34_right.bind (run row27928Orientation.signs 34 0x817487647164716371828472873276328491649182914291329192613261862194a021907364819373827642649163914391829142913291a09140919461926190312190) = box27928_9_gram36_run32 :=
  run_from_eq row27928Orientation.signs 32 2 0x817487647164716371828472873276328491649182914291329192613261862194a021907364819373827642649163914391829142913291a09140919461926190312190 box27928_9_gram36_run0_eq (box27928_9_gram36_run32_eq)

def box27928_9_gram36 : Tree 12 := .close 34 0x817487647164716371828472873276328491649182914291329192613261862194a021907364819373827642649163914391829142913291a09140919461926190312190
private theorem box27928_9_gram36_checked : box27928_9_gram36.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram34_right = true :=
  Tree.checkToFrom_close_eq box27928_9_gram36_run (by decide +kernel)

def box27928_9_gram34 : Tree 12 := .split 14 0x94a0321073a4a762a062a3914391409194a0a296a196a06292616031 1 9 (82556785834095) box27928_9_gram35 box27928_9_gram36
private theorem box27928_9_gram34_checked : box27928_9_gram34.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram33_left = true :=
  Tree.checkToFrom_split_eq box27928_9_gram34_run box27928_9_gram34_left_eq box27928_9_gram34_right_eq box27928_9_gram35_checked box27928_9_gram36_checked

private def box27928_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram33_right.bind (run row27928Orientation.signs 5 0x93212190912032102196))).map Grid.toRows)
private def box27928_9_gram37_run0 : Option (Grid 12) := box27928_9_gram37_run0Rows.map Grid.ofRows
private theorem box27928_9_gram37_run0_eq : (box27928_9_gram33_right.bind (run row27928Orientation.signs 5 0x93212190912032102196)) = box27928_9_gram37_run0 := by decide +kernel

private theorem box27928_9_gram37_run : box27928_9_gram33_right.bind (run row27928Orientation.signs 5 0x93212190912032102196) = box27928_9_gram37_run0 :=
  box27928_9_gram37_run0_eq

def box27928_9_gram37 : Tree 12 := .close 5 0x93212190912032102196
private theorem box27928_9_gram37_checked : box27928_9_gram37.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram33_right = true :=
  Tree.checkToFrom_close_eq box27928_9_gram37_run (by decide +kernel)

def box27928_9_gram33 : Tree 12 := .split 17 0x21908493439194a0a062a091a081a296a1968193a062a29180916091926190312190 1 6 (75621359461139) box27928_9_gram34 box27928_9_gram37
private theorem box27928_9_gram33_checked : box27928_9_gram33.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram32_left = true :=
  Tree.checkToFrom_split_eq box27928_9_gram33_run box27928_9_gram33_left_eq box27928_9_gram33_right_eq box27928_9_gram34_checked box27928_9_gram37_checked

private def box27928_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram32_right.bind (run row27928Orientation.signs 6 0x912092102196926190312190))).map Grid.toRows)
private def box27928_9_gram38_run0 : Option (Grid 12) := box27928_9_gram38_run0Rows.map Grid.ofRows
private theorem box27928_9_gram38_run0_eq : (box27928_9_gram32_right.bind (run row27928Orientation.signs 6 0x912092102196926190312190)) = box27928_9_gram38_run0 := by decide +kernel

private theorem box27928_9_gram38_run : box27928_9_gram32_right.bind (run row27928Orientation.signs 6 0x912092102196926190312190) = box27928_9_gram38_run0 :=
  box27928_9_gram38_run0_eq

def box27928_9_gram38 : Tree 12 := .close 6 0x912092102196926190312190
private theorem box27928_9_gram38_checked : box27928_9_gram38.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box27928_9_gram38_run (by decide +kernel)

def box27928_9_gram32 : Tree 12 := .split 2 0xa1966031 1 9 (93553163810495) box27928_9_gram33 box27928_9_gram38
private theorem box27928_9_gram32_checked : box27928_9_gram32.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box27928_9_gram32_run box27928_9_gram32_left_eq box27928_9_gram32_right_eq box27928_9_gram33_checked box27928_9_gram38_checked

def box27928_9_gram20 : Tree 12 := .split 1 0x9031 1 6 (58186708594731) box27928_9_gram21 box27928_9_gram32
theorem box27928_9_gram20_checked : box27928_9_gram20.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27928_9_gram20_run box27928_9_gram20_left_eq box27928_9_gram20_right_eq box27928_9_gram21_checked box27928_9_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

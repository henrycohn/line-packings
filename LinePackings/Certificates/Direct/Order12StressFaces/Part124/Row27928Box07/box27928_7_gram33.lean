module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box07.Bounds

/-! # Gram checks for row 27928 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27928_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram1_right.bind (run row27928Orientation.signs 3 0x91622190b165))).map Grid.toRows)
private def box27928_7_gram33_run0 : Option (Grid 12) := box27928_7_gram33_run0Rows.map Grid.ofRows
private theorem box27928_7_gram33_run0_eq : (box27928_7_gram1_right.bind (run row27928Orientation.signs 3 0x91622190b165)) = box27928_7_gram33_run0 := by decide +kernel

private theorem box27928_7_gram33_run : box27928_7_gram1_right.bind (run row27928Orientation.signs 3 0x91622190b165) = box27928_7_gram33_run0 :=
  box27928_7_gram33_run0_eq

private def box27928_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_7_gram33_run0 0 0 1 9 (62162055001954) false).map Grid.toRows)
private def box27928_7_gram33_left : Option (Grid 12) := box27928_7_gram33_leftRows.map Grid.ofRows
private theorem box27928_7_gram33_left_eq : splitChild? row27928Orientation.signs box27928_7_gram33_run0 0 0 1 9 (62162055001954) false = box27928_7_gram33_left := by decide +kernel

private def box27928_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_7_gram33_run0 0 0 1 9 (62162055001954) true).map Grid.toRows)
private def box27928_7_gram33_right : Option (Grid 12) := box27928_7_gram33_rightRows.map Grid.ofRows
private theorem box27928_7_gram33_right_eq : splitChild? row27928Orientation.signs box27928_7_gram33_run0 0 0 1 9 (62162055001954) true = box27928_7_gram33_right := by decide +kernel

private def box27928_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram33_left.bind (run row27928Orientation.signs 3 0x619282912190))).map Grid.toRows)
private def box27928_7_gram34_run0 : Option (Grid 12) := box27928_7_gram34_run0Rows.map Grid.ofRows
private theorem box27928_7_gram34_run0_eq : (box27928_7_gram33_left.bind (run row27928Orientation.signs 3 0x619282912190)) = box27928_7_gram34_run0 := by decide +kernel

private theorem box27928_7_gram34_run : box27928_7_gram33_left.bind (run row27928Orientation.signs 3 0x619282912190) = box27928_7_gram34_run0 :=
  box27928_7_gram34_run0_eq

private def box27928_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_7_gram34_run0 0 0 1 6 (121864284420803) false).map Grid.toRows)
private def box27928_7_gram34_left : Option (Grid 12) := box27928_7_gram34_leftRows.map Grid.ofRows
private theorem box27928_7_gram34_left_eq : splitChild? row27928Orientation.signs box27928_7_gram34_run0 0 0 1 6 (121864284420803) false = box27928_7_gram34_left := by decide +kernel

private def box27928_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_7_gram34_run0 0 0 1 6 (121864284420803) true).map Grid.toRows)
private def box27928_7_gram34_right : Option (Grid 12) := box27928_7_gram34_rightRows.map Grid.ofRows
private theorem box27928_7_gram34_right_eq : splitChild? row27928Orientation.signs box27928_7_gram34_run0 0 0 1 6 (121864284420803) true = box27928_7_gram34_right := by decide +kernel

private def box27928_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram34_left.bind (run row27928Orientation.signs 2 0xa1968621))).map Grid.toRows)
private def box27928_7_gram35_run0 : Option (Grid 12) := box27928_7_gram35_run0Rows.map Grid.ofRows
private theorem box27928_7_gram35_run0_eq : (box27928_7_gram34_left.bind (run row27928Orientation.signs 2 0xa1968621)) = box27928_7_gram35_run0 := by decide +kernel

private theorem box27928_7_gram35_run : box27928_7_gram34_left.bind (run row27928Orientation.signs 2 0xa1968621) = box27928_7_gram35_run0 :=
  box27928_7_gram35_run0_eq

private def box27928_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_7_gram35_run0 0 0 1 9 (43849135182983) false).map Grid.toRows)
private def box27928_7_gram35_left : Option (Grid 12) := box27928_7_gram35_leftRows.map Grid.ofRows
private theorem box27928_7_gram35_left_eq : splitChild? row27928Orientation.signs box27928_7_gram35_run0 0 0 1 9 (43849135182983) false = box27928_7_gram35_left := by decide +kernel

private def box27928_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_7_gram35_run0 0 0 1 9 (43849135182983) true).map Grid.toRows)
private def box27928_7_gram35_right : Option (Grid 12) := box27928_7_gram35_rightRows.map Grid.ofRows
private theorem box27928_7_gram35_right_eq : splitChild? row27928Orientation.signs box27928_7_gram35_run0 0 0 1 9 (43849135182983) true = box27928_7_gram35_right := by decide +kernel

private def box27928_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram35_left.bind (run row27928Orientation.signs 22 0x84a9952194a021909083a062a2966083a09180918193a06286914391a2916091926152619431903160212190))).map Grid.toRows)
private def box27928_7_gram36_run0 : Option (Grid 12) := box27928_7_gram36_run0Rows.map Grid.ofRows
private theorem box27928_7_gram36_run0_eq : (box27928_7_gram35_left.bind (run row27928Orientation.signs 22 0x84a9952194a021909083a062a2966083a09180918193a06286914391a2916091926152619431903160212190)) = box27928_7_gram36_run0 := by decide +kernel

private theorem box27928_7_gram36_run : box27928_7_gram35_left.bind (run row27928Orientation.signs 22 0x84a9952194a021909083a062a2966083a09180918193a06286914391a2916091926152619431903160212190) = box27928_7_gram36_run0 :=
  box27928_7_gram36_run0_eq

private def box27928_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_7_gram36_run0 0 0 1 6 (106520610525352) false).map Grid.toRows)
private def box27928_7_gram36_left : Option (Grid 12) := box27928_7_gram36_leftRows.map Grid.ofRows
private theorem box27928_7_gram36_left_eq : splitChild? row27928Orientation.signs box27928_7_gram36_run0 0 0 1 6 (106520610525352) false = box27928_7_gram36_left := by decide +kernel

private def box27928_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_7_gram36_run0 0 0 1 6 (106520610525352) true).map Grid.toRows)
private def box27928_7_gram36_right : Option (Grid 12) := box27928_7_gram36_rightRows.map Grid.ofRows
private theorem box27928_7_gram36_right_eq : splitChild? row27928Orientation.signs box27928_7_gram36_run0 0 0 1 6 (106520610525352) true = box27928_7_gram36_right := by decide +kernel

private def box27928_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram36_left.bind (run row27928Orientation.signs 32 0xb39842b7b491b186b695b983b291b398b983b398b983b490b398b983b061b398b186b695b9834091b398b983846394a1649194a0b398a196b083b953a0628691609195616031))).map Grid.toRows)
private def box27928_7_gram37_run0 : Option (Grid 12) := box27928_7_gram37_run0Rows.map Grid.ofRows
private theorem box27928_7_gram37_run0_eq : (box27928_7_gram36_left.bind (run row27928Orientation.signs 32 0xb39842b7b491b186b695b983b291b398b983b398b983b490b398b983b061b398b186b695b9834091b398b983846394a1649194a0b398a196b083b953a0628691609195616031)) = box27928_7_gram37_run0 := by decide +kernel

private def box27928_7_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram37_run0.bind (run row27928Orientation.signs 3 0xb39842b7b491))).map Grid.toRows)
private def box27928_7_gram37_run32 : Option (Grid 12) := box27928_7_gram37_run32Rows.map Grid.ofRows
private theorem box27928_7_gram37_run32_eq : (box27928_7_gram37_run0.bind (run row27928Orientation.signs 3 0xb39842b7b491)) = box27928_7_gram37_run32 := by decide +kernel

private theorem box27928_7_gram37_run : box27928_7_gram36_left.bind (run row27928Orientation.signs 35 0xb39842b7b491b186b695b983b291b398b983b398b983b490b398b983b061b398b186b695b9834091b398b983846394a1649194a0b398a196b083b953a0628691609195616031) = box27928_7_gram37_run32 :=
  run_from_eq row27928Orientation.signs 32 3 0xb39842b7b491b186b695b983b291b398b983b398b983b490b398b983b061b398b186b695b9834091b398b983846394a1649194a0b398a196b083b953a0628691609195616031 box27928_7_gram37_run0_eq (box27928_7_gram37_run32_eq)

private def box27928_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_7_gram37_run32 0 0 1 9 (34692675273497) false).map Grid.toRows)
private def box27928_7_gram37_left : Option (Grid 12) := box27928_7_gram37_leftRows.map Grid.ofRows
private theorem box27928_7_gram37_left_eq : splitChild? row27928Orientation.signs box27928_7_gram37_run32 0 0 1 9 (34692675273497) false = box27928_7_gram37_left := by decide +kernel

private def box27928_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_7_gram37_run32 0 0 1 9 (34692675273497) true).map Grid.toRows)
private def box27928_7_gram37_right : Option (Grid 12) := box27928_7_gram37_rightRows.map Grid.ofRows
private theorem box27928_7_gram37_right_eq : splitChild? row27928Orientation.signs box27928_7_gram37_run32 0 0 1 9 (34692675273497) true = box27928_7_gram37_right := by decide +kernel

private def box27928_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram37_left.bind (run row27928Orientation.signs 24 0xb294b274b983b47294a1b491b291b398b19842b7a196b186b695b2748193b283b9538691b49182914291329195619261))).map Grid.toRows)
private def box27928_7_gram38_run0 : Option (Grid 12) := box27928_7_gram38_run0Rows.map Grid.ofRows
private theorem box27928_7_gram38_run0_eq : (box27928_7_gram37_left.bind (run row27928Orientation.signs 24 0xb294b274b983b47294a1b491b291b398b19842b7a196b186b695b2748193b283b9538691b49182914291329195619261)) = box27928_7_gram38_run0 := by decide +kernel

private theorem box27928_7_gram38_run : box27928_7_gram37_left.bind (run row27928Orientation.signs 24 0xb294b274b983b47294a1b491b291b398b19842b7a196b186b695b2748193b283b9538691b49182914291329195619261) = box27928_7_gram38_run0 :=
  box27928_7_gram38_run0_eq

def box27928_7_gram38 : Tree 12 := .close 24 0xb294b274b983b47294a1b491b291b398b19842b7a196b186b695b2748193b283b9538691b49182914291329195619261
private theorem box27928_7_gram38_checked : box27928_7_gram38.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram37_left = true :=
  Tree.checkToFrom_close_eq box27928_7_gram38_run (by decide +kernel)

private def box27928_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram37_right.bind (run row27928Orientation.signs 32 0xb165b1a4b194b684ba74b983b472a74294a1ba91b49184916491b291429194a0219042b7ba96a196b386b186b695b2748193b983b283b953a0628691b4916391a291829142913291a091609140919561926190312190))).map Grid.toRows)
private def box27928_7_gram39_run0 : Option (Grid 12) := box27928_7_gram39_run0Rows.map Grid.ofRows
private theorem box27928_7_gram39_run0_eq : (box27928_7_gram37_right.bind (run row27928Orientation.signs 32 0xb165b1a4b194b684ba74b983b472a74294a1ba91b49184916491b291429194a0219042b7ba96a196b386b186b695b2748193b983b283b953a0628691b4916391a291829142913291a091609140919561926190312190)) = box27928_7_gram39_run0 := by decide +kernel

private def box27928_7_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram39_run0.bind (run row27928Orientation.signs 11 0xb165b1a4b194b684ba74b983b472a74294a1ba91b491))).map Grid.toRows)
private def box27928_7_gram39_run32 : Option (Grid 12) := box27928_7_gram39_run32Rows.map Grid.ofRows
private theorem box27928_7_gram39_run32_eq : (box27928_7_gram39_run0.bind (run row27928Orientation.signs 11 0xb165b1a4b194b684ba74b983b472a74294a1ba91b491)) = box27928_7_gram39_run32 := by decide +kernel

private theorem box27928_7_gram39_run : box27928_7_gram37_right.bind (run row27928Orientation.signs 43 0xb165b1a4b194b684ba74b983b472a74294a1ba91b49184916491b291429194a0219042b7ba96a196b386b186b695b2748193b983b283b953a0628691b4916391a291829142913291a091609140919561926190312190) = box27928_7_gram39_run32 :=
  run_from_eq row27928Orientation.signs 32 11 0xb165b1a4b194b684ba74b983b472a74294a1ba91b49184916491b291429194a0219042b7ba96a196b386b186b695b2748193b983b283b953a0628691b4916391a291829142913291a091609140919561926190312190 box27928_7_gram39_run0_eq (box27928_7_gram39_run32_eq)

def box27928_7_gram39 : Tree 12 := .close 43 0xb165b1a4b194b684ba74b983b472a74294a1ba91b49184916491b291429194a0219042b7ba96a196b386b186b695b2748193b983b283b953a0628691b4916391a291829142913291a091609140919561926190312190
private theorem box27928_7_gram39_checked : box27928_7_gram39.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box27928_7_gram39_run (by decide +kernel)

def box27928_7_gram37 : Tree 12 := .split 35 0xb39842b7b491b186b695b983b291b398b983b398b983b490b398b983b061b398b186b695b9834091b398b983846394a1649194a0b398a196b083b953a0628691609195616031 1 9 (34692675273497) box27928_7_gram38 box27928_7_gram39
private theorem box27928_7_gram37_checked : box27928_7_gram37.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram36_left = true :=
  Tree.checkToFrom_split_eq box27928_7_gram37_run box27928_7_gram37_left_eq box27928_7_gram37_right_eq box27928_7_gram38_checked box27928_7_gram39_checked

private def box27928_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram36_right.bind (run row27928Orientation.signs 32 0x42b7b294b983b472b4914291942042b7b386b186b274b983b653b253b472b4914291409194a042b7b386b186b983b653b253b491409194a0b386b186b983b653409194a0b486b386b65384916491409194a0b398b165b983b95340919521532194a0b398b983b953a062526195213210b398a29621968463b9538691649160919561926152616031))).map Grid.toRows)
private def box27928_7_gram40_run0 : Option (Grid 12) := box27928_7_gram40_run0Rows.map Grid.ofRows
private theorem box27928_7_gram40_run0_eq : (box27928_7_gram36_right.bind (run row27928Orientation.signs 32 0x42b7b294b983b472b4914291942042b7b386b186b274b983b653b253b472b4914291409194a042b7b386b186b983b653b253b491409194a0b386b186b983b653409194a0b486b386b65384916491409194a0b398b165b983b95340919521532194a0b398b983b953a062526195213210b398a29621968463b9538691649160919561926152616031)) = box27928_7_gram40_run0 := by decide +kernel

private def box27928_7_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram40_run0.bind (run row27928Orientation.signs 32 0x42b7b294b983b472b4914291942042b7b386b186b274b983b653b253b472b4914291409194a042b7b386b186b983b653b253b491409194a0b386b186b983b653409194a0b486b386))).map Grid.toRows)
private def box27928_7_gram40_run32 : Option (Grid 12) := box27928_7_gram40_run32Rows.map Grid.ofRows
private theorem box27928_7_gram40_run32_eq : (box27928_7_gram40_run0.bind (run row27928Orientation.signs 32 0x42b7b294b983b472b4914291942042b7b386b186b274b983b653b253b472b4914291409194a042b7b386b186b983b653b253b491409194a0b386b186b983b653409194a0b486b386)) = box27928_7_gram40_run32 := by decide +kernel

private def box27928_7_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram40_run32.bind (run row27928Orientation.signs 4 0x42b7b294b983b472))).map Grid.toRows)
private def box27928_7_gram40_run64 : Option (Grid 12) := box27928_7_gram40_run64Rows.map Grid.ofRows
private theorem box27928_7_gram40_run64_eq : (box27928_7_gram40_run32.bind (run row27928Orientation.signs 4 0x42b7b294b983b472)) = box27928_7_gram40_run64 := by decide +kernel

private theorem box27928_7_gram40_run : box27928_7_gram36_right.bind (run row27928Orientation.signs 68 0x42b7b294b983b472b4914291942042b7b386b186b274b983b653b253b472b4914291409194a042b7b386b186b983b653b253b491409194a0b386b186b983b653409194a0b486b386b65384916491409194a0b398b165b983b95340919521532194a0b398b983b953a062526195213210b398a29621968463b9538691649160919561926152616031) = box27928_7_gram40_run64 :=
  run_from_eq row27928Orientation.signs 32 36 0x42b7b294b983b472b4914291942042b7b386b186b274b983b653b253b472b4914291409194a042b7b386b186b983b653b253b491409194a0b386b186b983b653409194a0b486b386b65384916491409194a0b398b165b983b95340919521532194a0b398b983b953a062526195213210b398a29621968463b9538691649160919561926152616031 box27928_7_gram40_run0_eq (run_from_eq row27928Orientation.signs 32 4 0x42b7b294b983b472b4914291942042b7b386b186b274b983b653b253b472b4914291409194a042b7b386b186b983b653b253b491409194a0b386b186b983b653409194a0b486b386 box27928_7_gram40_run32_eq (box27928_7_gram40_run64_eq))

def box27928_7_gram40 : Tree 12 := .close 68 0x42b7b294b983b472b4914291942042b7b386b186b274b983b653b253b472b4914291409194a042b7b386b186b983b653b253b491409194a0b386b186b983b653409194a0b486b386b65384916491409194a0b398b165b983b95340919521532194a0b398b983b953a062526195213210b398a29621968463b9538691649160919561926152616031
private theorem box27928_7_gram40_checked : box27928_7_gram40.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram36_right = true :=
  Tree.checkToFrom_close_eq box27928_7_gram40_run (by decide +kernel)

def box27928_7_gram36 : Tree 12 := .split 22 0x84a9952194a021909083a062a2966083a09180918193a06286914391a2916091926152619431903160212190 1 6 (106520610525352) box27928_7_gram37 box27928_7_gram40
private theorem box27928_7_gram36_checked : box27928_7_gram36.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram35_left = true :=
  Tree.checkToFrom_split_eq box27928_7_gram36_run box27928_7_gram36_left_eq box27928_7_gram36_right_eq box27928_7_gram37_checked box27928_7_gram40_checked

private def box27928_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram35_right.bind (run row27928Orientation.signs 32 0x736476326491439194a07364763264914391409194a07364763264914391409194a0736464914391409163a994a073a4846376a27382a762a062a35286916491a3914391829140914361926152618521532194a0219084103210a596a296a1965263a19261926092a06282913291a0918091926152619521a02160212190a296219681936092a291926152619031))).map Grid.toRows)
private def box27928_7_gram41_run0 : Option (Grid 12) := box27928_7_gram41_run0Rows.map Grid.ofRows
private theorem box27928_7_gram41_run0_eq : (box27928_7_gram35_right.bind (run row27928Orientation.signs 32 0x736476326491439194a07364763264914391409194a07364763264914391409194a0736464914391409163a994a073a4846376a27382a762a062a35286916491a3914391829140914361926152618521532194a0219084103210a596a296a1965263a19261926092a06282913291a0918091926152619521a02160212190a296219681936092a291926152619031)) = box27928_7_gram41_run0 := by decide +kernel

private def box27928_7_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram41_run0.bind (run row27928Orientation.signs 32 0x736476326491439194a07364763264914391409194a07364763264914391409194a0736464914391409163a994a073a4846376a27382a762a062a35286916491a391439182914091436192615261))).map Grid.toRows)
private def box27928_7_gram41_run32 : Option (Grid 12) := box27928_7_gram41_run32Rows.map Grid.ofRows
private theorem box27928_7_gram41_run32_eq : (box27928_7_gram41_run0.bind (run row27928Orientation.signs 32 0x736476326491439194a07364763264914391409194a07364763264914391409194a0736464914391409163a994a073a4846376a27382a762a062a35286916491a391439182914091436192615261)) = box27928_7_gram41_run32 := by decide +kernel

private def box27928_7_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram41_run32.bind (run row27928Orientation.signs 7 0x736476326491439194a073647632))).map Grid.toRows)
private def box27928_7_gram41_run64 : Option (Grid 12) := box27928_7_gram41_run64Rows.map Grid.ofRows
private theorem box27928_7_gram41_run64_eq : (box27928_7_gram41_run32.bind (run row27928Orientation.signs 7 0x736476326491439194a073647632)) = box27928_7_gram41_run64 := by decide +kernel

private theorem box27928_7_gram41_run : box27928_7_gram35_right.bind (run row27928Orientation.signs 71 0x736476326491439194a07364763264914391409194a07364763264914391409194a0736464914391409163a994a073a4846376a27382a762a062a35286916491a3914391829140914361926152618521532194a0219084103210a596a296a1965263a19261926092a06282913291a0918091926152619521a02160212190a296219681936092a291926152619031) = box27928_7_gram41_run64 :=
  run_from_eq row27928Orientation.signs 32 39 0x736476326491439194a07364763264914391409194a07364763264914391409194a0736464914391409163a994a073a4846376a27382a762a062a35286916491a3914391829140914361926152618521532194a0219084103210a596a296a1965263a19261926092a06282913291a0918091926152619521a02160212190a296219681936092a291926152619031 box27928_7_gram41_run0_eq (run_from_eq row27928Orientation.signs 32 7 0x736476326491439194a07364763264914391409194a07364763264914391409194a0736464914391409163a994a073a4846376a27382a762a062a35286916491a391439182914091436192615261 box27928_7_gram41_run32_eq (box27928_7_gram41_run64_eq))

private def box27928_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_7_gram41_run64 0 0 1 6 (105479422802725) false).map Grid.toRows)
private def box27928_7_gram41_left : Option (Grid 12) := box27928_7_gram41_leftRows.map Grid.ofRows
private theorem box27928_7_gram41_left_eq : splitChild? row27928Orientation.signs box27928_7_gram41_run64 0 0 1 6 (105479422802725) false = box27928_7_gram41_left := by decide +kernel

private def box27928_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_7_gram41_run64 0 0 1 6 (105479422802725) true).map Grid.toRows)
private def box27928_7_gram41_right : Option (Grid 12) := box27928_7_gram41_rightRows.map Grid.ofRows
private theorem box27928_7_gram41_right_eq : splitChild? row27928Orientation.signs box27928_7_gram41_run64 0 0 1 6 (105479422802725) true = box27928_7_gram41_right := by decide +kernel

private def box27928_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram41_left.bind (run row27928Orientation.signs 26 0x847687b575b376327532849164918561532194a075b8b386b68573647382a0628732763286916391829185619261526160318621))).map Grid.toRows)
private def box27928_7_gram42_run0 : Option (Grid 12) := box27928_7_gram42_run0Rows.map Grid.ofRows
private theorem box27928_7_gram42_run0_eq : (box27928_7_gram41_left.bind (run row27928Orientation.signs 26 0x847687b575b376327532849164918561532194a075b8b386b68573647382a0628732763286916391829185619261526160318621)) = box27928_7_gram42_run0 := by decide +kernel

private theorem box27928_7_gram42_run : box27928_7_gram41_left.bind (run row27928Orientation.signs 26 0x847687b575b376327532849164918561532194a075b8b386b68573647382a0628732763286916391829185619261526160318621) = box27928_7_gram42_run0 :=
  box27928_7_gram42_run0_eq

def box27928_7_gram42 : Tree 12 := .close 26 0x847687b575b376327532849164918561532194a075b8b386b68573647382a0628732763286916391829185619261526160318621
private theorem box27928_7_gram42_checked : box27928_7_gram42.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram41_left = true :=
  Tree.checkToFrom_close_eq box27928_7_gram42_run (by decide +kernel)

private def box27928_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram41_right.bind (run row27928Orientation.signs 1 0x2196))).map Grid.toRows)
private def box27928_7_gram43_run0 : Option (Grid 12) := box27928_7_gram43_run0Rows.map Grid.ofRows
private theorem box27928_7_gram43_run0_eq : (box27928_7_gram41_right.bind (run row27928Orientation.signs 1 0x2196)) = box27928_7_gram43_run0 := by decide +kernel

private theorem box27928_7_gram43_run : box27928_7_gram41_right.bind (run row27928Orientation.signs 1 0x2196) = box27928_7_gram43_run0 :=
  box27928_7_gram43_run0_eq

def box27928_7_gram43 : Tree 12 := .close 1 0x2196
private theorem box27928_7_gram43_checked : box27928_7_gram43.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram41_right = true :=
  Tree.checkToFrom_close_eq box27928_7_gram43_run (by decide +kernel)

def box27928_7_gram41 : Tree 12 := .split 71 0x736476326491439194a07364763264914391409194a07364763264914391409194a0736464914391409163a994a073a4846376a27382a762a062a35286916491a3914391829140914361926152618521532194a0219084103210a596a296a1965263a19261926092a06282913291a0918091926152619521a02160212190a296219681936092a291926152619031 1 6 (105479422802725) box27928_7_gram42 box27928_7_gram43
private theorem box27928_7_gram41_checked : box27928_7_gram41.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram35_right = true :=
  Tree.checkToFrom_split_eq box27928_7_gram41_run box27928_7_gram41_left_eq box27928_7_gram41_right_eq box27928_7_gram42_checked box27928_7_gram43_checked

def box27928_7_gram35 : Tree 12 := .split 2 0xa1968621 1 9 (43849135182983) box27928_7_gram36 box27928_7_gram41
private theorem box27928_7_gram35_checked : box27928_7_gram35.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram34_left = true :=
  Tree.checkToFrom_split_eq box27928_7_gram35_run box27928_7_gram35_left_eq box27928_7_gram35_right_eq box27928_7_gram36_checked box27928_7_gram41_checked

private def box27928_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram34_right.bind (run row27928Orientation.signs 32 0x43212190321042b7b486b6858693b28385638463b65364a284926392b382863285328691a29182914361823142316321532190212190912092103210a19621968193b283619291624361926152613261))).map Grid.toRows)
private def box27928_7_gram44_run0 : Option (Grid 12) := box27928_7_gram44_run0Rows.map Grid.ofRows
private theorem box27928_7_gram44_run0_eq : (box27928_7_gram34_right.bind (run row27928Orientation.signs 32 0x43212190321042b7b486b6858693b28385638463b65364a284926392b382863285328691a29182914361823142316321532190212190912092103210a19621968193b283619291624361926152613261)) = box27928_7_gram44_run0 := by decide +kernel

private def box27928_7_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram44_run0.bind (run row27928Orientation.signs 8 0x43212190321042b7b486b6858693b283))).map Grid.toRows)
private def box27928_7_gram44_run32 : Option (Grid 12) := box27928_7_gram44_run32Rows.map Grid.ofRows
private theorem box27928_7_gram44_run32_eq : (box27928_7_gram44_run0.bind (run row27928Orientation.signs 8 0x43212190321042b7b486b6858693b283)) = box27928_7_gram44_run32 := by decide +kernel

private theorem box27928_7_gram44_run : box27928_7_gram34_right.bind (run row27928Orientation.signs 40 0x43212190321042b7b486b6858693b28385638463b65364a284926392b382863285328691a29182914361823142316321532190212190912092103210a19621968193b283619291624361926152613261) = box27928_7_gram44_run32 :=
  run_from_eq row27928Orientation.signs 32 8 0x43212190321042b7b486b6858693b28385638463b65364a284926392b382863285328691a29182914361823142316321532190212190912092103210a19621968193b283619291624361926152613261 box27928_7_gram44_run0_eq (box27928_7_gram44_run32_eq)

def box27928_7_gram44 : Tree 12 := .close 40 0x43212190321042b7b486b6858693b28385638463b65364a284926392b382863285328691a29182914361823142316321532190212190912092103210a19621968193b283619291624361926152613261
private theorem box27928_7_gram44_checked : box27928_7_gram44.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box27928_7_gram44_run (by decide +kernel)

def box27928_7_gram34 : Tree 12 := .split 3 0x619282912190 1 6 (121864284420803) box27928_7_gram35 box27928_7_gram44
private theorem box27928_7_gram34_checked : box27928_7_gram34.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram33_left = true :=
  Tree.checkToFrom_split_eq box27928_7_gram34_run box27928_7_gram34_left_eq box27928_7_gram34_right_eq box27928_7_gram35_checked box27928_7_gram44_checked

private def box27928_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram33_right.bind (run row27928Orientation.signs 3 0x921021969031))).map Grid.toRows)
private def box27928_7_gram45_run0 : Option (Grid 12) := box27928_7_gram45_run0Rows.map Grid.ofRows
private theorem box27928_7_gram45_run0_eq : (box27928_7_gram33_right.bind (run row27928Orientation.signs 3 0x921021969031)) = box27928_7_gram45_run0 := by decide +kernel

private theorem box27928_7_gram45_run : box27928_7_gram33_right.bind (run row27928Orientation.signs 3 0x921021969031) = box27928_7_gram45_run0 :=
  box27928_7_gram45_run0_eq

def box27928_7_gram45 : Tree 12 := .close 3 0x921021969031
private theorem box27928_7_gram45_checked : box27928_7_gram45.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box27928_7_gram45_run (by decide +kernel)

def box27928_7_gram33 : Tree 12 := .split 3 0x91622190b165 1 9 (62162055001954) box27928_7_gram34 box27928_7_gram45
theorem box27928_7_gram33_checked : box27928_7_gram33.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27928_7_gram33_run box27928_7_gram33_left_eq box27928_7_gram33_right_eq box27928_7_gram34_checked box27928_7_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box06.Bounds

/-! # Gram checks for row 27928 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27928_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram1_right.bind (run row27928Orientation.signs 3 0x91622190b165))).map Grid.toRows)
private def box27928_6_gram31_run0 : Option (Grid 12) := box27928_6_gram31_run0Rows.map Grid.ofRows
private theorem box27928_6_gram31_run0_eq : (box27928_6_gram1_right.bind (run row27928Orientation.signs 3 0x91622190b165)) = box27928_6_gram31_run0 := by decide +kernel

private theorem box27928_6_gram31_run : box27928_6_gram1_right.bind (run row27928Orientation.signs 3 0x91622190b165) = box27928_6_gram31_run0 :=
  box27928_6_gram31_run0_eq

private def box27928_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram31_run0 0 0 1 9 (61516357291692) false).map Grid.toRows)
private def box27928_6_gram31_left : Option (Grid 12) := box27928_6_gram31_leftRows.map Grid.ofRows
private theorem box27928_6_gram31_left_eq : splitChild? row27928Orientation.signs box27928_6_gram31_run0 0 0 1 9 (61516357291692) false = box27928_6_gram31_left := by decide +kernel

private def box27928_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram31_run0 0 0 1 9 (61516357291692) true).map Grid.toRows)
private def box27928_6_gram31_right : Option (Grid 12) := box27928_6_gram31_rightRows.map Grid.ofRows
private theorem box27928_6_gram31_right_eq : splitChild? row27928Orientation.signs box27928_6_gram31_run0 0 0 1 9 (61516357291692) true = box27928_6_gram31_right := by decide +kernel

private def box27928_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram31_left.bind (run row27928Orientation.signs 3 0x619282912190))).map Grid.toRows)
private def box27928_6_gram32_run0 : Option (Grid 12) := box27928_6_gram32_run0Rows.map Grid.ofRows
private theorem box27928_6_gram32_run0_eq : (box27928_6_gram31_left.bind (run row27928Orientation.signs 3 0x619282912190)) = box27928_6_gram32_run0 := by decide +kernel

private theorem box27928_6_gram32_run : box27928_6_gram31_left.bind (run row27928Orientation.signs 3 0x619282912190) = box27928_6_gram32_run0 :=
  box27928_6_gram32_run0_eq

private def box27928_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram32_run0 0 0 1 6 (120896504562031) false).map Grid.toRows)
private def box27928_6_gram32_left : Option (Grid 12) := box27928_6_gram32_leftRows.map Grid.ofRows
private theorem box27928_6_gram32_left_eq : splitChild? row27928Orientation.signs box27928_6_gram32_run0 0 0 1 6 (120896504562031) false = box27928_6_gram32_left := by decide +kernel

private def box27928_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram32_run0 0 0 1 6 (120896504562031) true).map Grid.toRows)
private def box27928_6_gram32_right : Option (Grid 12) := box27928_6_gram32_rightRows.map Grid.ofRows
private theorem box27928_6_gram32_right_eq : splitChild? row27928Orientation.signs box27928_6_gram32_run0 0 0 1 6 (120896504562031) true = box27928_6_gram32_right := by decide +kernel

private def box27928_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram32_left.bind (run row27928Orientation.signs 2 0xa1968621))).map Grid.toRows)
private def box27928_6_gram33_run0 : Option (Grid 12) := box27928_6_gram33_run0Rows.map Grid.ofRows
private theorem box27928_6_gram33_run0_eq : (box27928_6_gram32_left.bind (run row27928Orientation.signs 2 0xa1968621)) = box27928_6_gram33_run0 := by decide +kernel

private theorem box27928_6_gram33_run : box27928_6_gram32_left.bind (run row27928Orientation.signs 2 0xa1968621) = box27928_6_gram33_run0 :=
  box27928_6_gram33_run0_eq

private def box27928_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram33_run0 0 0 1 9 (43018592287282) false).map Grid.toRows)
private def box27928_6_gram33_left : Option (Grid 12) := box27928_6_gram33_leftRows.map Grid.ofRows
private theorem box27928_6_gram33_left_eq : splitChild? row27928Orientation.signs box27928_6_gram33_run0 0 0 1 9 (43018592287282) false = box27928_6_gram33_left := by decide +kernel

private def box27928_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram33_run0 0 0 1 9 (43018592287282) true).map Grid.toRows)
private def box27928_6_gram33_right : Option (Grid 12) := box27928_6_gram33_rightRows.map Grid.ofRows
private theorem box27928_6_gram33_right_eq : splitChild? row27928Orientation.signs box27928_6_gram33_run0 0 0 1 9 (43018592287282) true = box27928_6_gram33_right := by decide +kernel

private def box27928_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram33_left.bind (run row27928Orientation.signs 17 0x952194a021909083a0628410a296608380918193a291609192615261943160212190))).map Grid.toRows)
private def box27928_6_gram34_run0 : Option (Grid 12) := box27928_6_gram34_run0Rows.map Grid.ofRows
private theorem box27928_6_gram34_run0_eq : (box27928_6_gram33_left.bind (run row27928Orientation.signs 17 0x952194a021909083a0628410a296608380918193a291609192615261943160212190)) = box27928_6_gram34_run0 := by decide +kernel

private theorem box27928_6_gram34_run : box27928_6_gram33_left.bind (run row27928Orientation.signs 17 0x952194a021909083a0628410a296608380918193a291609192615261943160212190) = box27928_6_gram34_run0 :=
  box27928_6_gram34_run0_eq

private def box27928_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram34_run0 0 0 1 6 (105573996738311) false).map Grid.toRows)
private def box27928_6_gram34_left : Option (Grid 12) := box27928_6_gram34_leftRows.map Grid.ofRows
private theorem box27928_6_gram34_left_eq : splitChild? row27928Orientation.signs box27928_6_gram34_run0 0 0 1 6 (105573996738311) false = box27928_6_gram34_left := by decide +kernel

private def box27928_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram34_run0 0 0 1 6 (105573996738311) true).map Grid.toRows)
private def box27928_6_gram34_right : Option (Grid 12) := box27928_6_gram34_rightRows.map Grid.ofRows
private theorem box27928_6_gram34_right_eq : splitChild? row27928Orientation.signs box27928_6_gram34_run0 0 0 1 6 (105573996738311) true = box27928_6_gram34_right := by decide +kernel

private def box27928_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram34_left.bind (run row27928Orientation.signs 23 0xb186b983b653b398b983b490b398b983b061b398b186b695b983b398b98394a1b398a196b083b953869195615361))).map Grid.toRows)
private def box27928_6_gram35_run0 : Option (Grid 12) := box27928_6_gram35_run0Rows.map Grid.ofRows
private theorem box27928_6_gram35_run0_eq : (box27928_6_gram34_left.bind (run row27928Orientation.signs 23 0xb186b983b653b398b983b490b398b983b061b398b186b695b983b398b98394a1b398a196b083b953869195615361)) = box27928_6_gram35_run0 := by decide +kernel

private theorem box27928_6_gram35_run : box27928_6_gram34_left.bind (run row27928Orientation.signs 23 0xb186b983b653b398b983b490b398b983b061b398b186b695b983b398b98394a1b398a196b083b953869195615361) = box27928_6_gram35_run0 :=
  box27928_6_gram35_run0_eq

private def box27928_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram35_run0 0 0 1 9 (33769709785077) false).map Grid.toRows)
private def box27928_6_gram35_left : Option (Grid 12) := box27928_6_gram35_leftRows.map Grid.ofRows
private theorem box27928_6_gram35_left_eq : splitChild? row27928Orientation.signs box27928_6_gram35_run0 0 0 1 9 (33769709785077) false = box27928_6_gram35_left := by decide +kernel

private def box27928_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram35_run0 0 0 1 9 (33769709785077) true).map Grid.toRows)
private def box27928_6_gram35_right : Option (Grid 12) := box27928_6_gram35_rightRows.map Grid.ofRows
private theorem box27928_6_gram35_right_eq : splitChild? row27928Orientation.signs box27928_6_gram35_run0 0 0 1 9 (33769709785077) true = box27928_6_gram35_right := by decide +kernel

private def box27928_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram35_left.bind (run row27928Orientation.signs 16 0x6421219092409420642042b7b283b49164918291429132916091409192619031))).map Grid.toRows)
private def box27928_6_gram36_run0 : Option (Grid 12) := box27928_6_gram36_run0Rows.map Grid.ofRows
private theorem box27928_6_gram36_run0_eq : (box27928_6_gram35_left.bind (run row27928Orientation.signs 16 0x6421219092409420642042b7b283b49164918291429132916091409192619031)) = box27928_6_gram36_run0 := by decide +kernel

private theorem box27928_6_gram36_run : box27928_6_gram35_left.bind (run row27928Orientation.signs 16 0x6421219092409420642042b7b283b49164918291429132916091409192619031) = box27928_6_gram36_run0 :=
  box27928_6_gram36_run0_eq

def box27928_6_gram36 : Tree 12 := .close 16 0x6421219092409420642042b7b283b49164918291429132916091409192619031
private theorem box27928_6_gram36_checked : box27928_6_gram36.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram35_left = true :=
  Tree.checkToFrom_close_eq box27928_6_gram36_run (by decide +kernel)

private def box27928_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram35_right.bind (run row27928Orientation.signs 15 0x64212190642042b7b283b491649182914291329160914091926190312190))).map Grid.toRows)
private def box27928_6_gram37_run0 : Option (Grid 12) := box27928_6_gram37_run0Rows.map Grid.ofRows
private theorem box27928_6_gram37_run0_eq : (box27928_6_gram35_right.bind (run row27928Orientation.signs 15 0x64212190642042b7b283b491649182914291329160914091926190312190)) = box27928_6_gram37_run0 := by decide +kernel

private theorem box27928_6_gram37_run : box27928_6_gram35_right.bind (run row27928Orientation.signs 15 0x64212190642042b7b283b491649182914291329160914091926190312190) = box27928_6_gram37_run0 :=
  box27928_6_gram37_run0_eq

def box27928_6_gram37 : Tree 12 := .close 15 0x64212190642042b7b283b491649182914291329160914091926190312190
private theorem box27928_6_gram37_checked : box27928_6_gram37.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram35_right = true :=
  Tree.checkToFrom_close_eq box27928_6_gram37_run (by decide +kernel)

def box27928_6_gram35 : Tree 12 := .split 23 0xb186b983b653b398b983b490b398b983b061b398b186b695b983b398b98394a1b398a196b083b953869195615361 1 9 (33769709785077) box27928_6_gram36 box27928_6_gram37
private theorem box27928_6_gram35_checked : box27928_6_gram35.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram34_left = true :=
  Tree.checkToFrom_split_eq box27928_6_gram35_run box27928_6_gram35_left_eq box27928_6_gram35_right_eq box27928_6_gram36_checked box27928_6_gram37_checked

private def box27928_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram34_right.bind (run row27928Orientation.signs 32 0x9421942042b7b253b491429194a0b386b186b983b653409194a0b486b386b6534091b386b165b65384916491532194a0b398b983a06252613210b398a29621968463b9538691649160919561436192616031))).map Grid.toRows)
private def box27928_6_gram38_run0 : Option (Grid 12) := box27928_6_gram38_run0Rows.map Grid.ofRows
private theorem box27928_6_gram38_run0_eq : (box27928_6_gram34_right.bind (run row27928Orientation.signs 32 0x9421942042b7b253b491429194a0b386b186b983b653409194a0b486b386b6534091b386b165b65384916491532194a0b398b983a06252613210b398a29621968463b9538691649160919561436192616031)) = box27928_6_gram38_run0 := by decide +kernel

private def box27928_6_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram38_run0.bind (run row27928Orientation.signs 9 0x9421942042b7b253b491429194a0b386b186))).map Grid.toRows)
private def box27928_6_gram38_run32 : Option (Grid 12) := box27928_6_gram38_run32Rows.map Grid.ofRows
private theorem box27928_6_gram38_run32_eq : (box27928_6_gram38_run0.bind (run row27928Orientation.signs 9 0x9421942042b7b253b491429194a0b386b186)) = box27928_6_gram38_run32 := by decide +kernel

private theorem box27928_6_gram38_run : box27928_6_gram34_right.bind (run row27928Orientation.signs 41 0x9421942042b7b253b491429194a0b386b186b983b653409194a0b486b386b6534091b386b165b65384916491532194a0b398b983a06252613210b398a29621968463b9538691649160919561436192616031) = box27928_6_gram38_run32 :=
  run_from_eq row27928Orientation.signs 32 9 0x9421942042b7b253b491429194a0b386b186b983b653409194a0b486b386b6534091b386b165b65384916491532194a0b398b983a06252613210b398a29621968463b9538691649160919561436192616031 box27928_6_gram38_run0_eq (box27928_6_gram38_run32_eq)

def box27928_6_gram38 : Tree 12 := .close 41 0x9421942042b7b253b491429194a0b386b186b983b653409194a0b486b386b6534091b386b165b65384916491532194a0b398b983a06252613210b398a29621968463b9538691649160919561436192616031
private theorem box27928_6_gram38_checked : box27928_6_gram38.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram34_right = true :=
  Tree.checkToFrom_close_eq box27928_6_gram38_run (by decide +kernel)

def box27928_6_gram34 : Tree 12 := .split 17 0x952194a021909083a0628410a296608380918193a291609192615261943160212190 1 6 (105573996738311) box27928_6_gram35 box27928_6_gram38
private theorem box27928_6_gram34_checked : box27928_6_gram34.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram33_left = true :=
  Tree.checkToFrom_split_eq box27928_6_gram34_run box27928_6_gram34_left_eq box27928_6_gram34_right_eq box27928_6_gram35_checked box27928_6_gram38_checked

private def box27928_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram33_right.bind (run row27928Orientation.signs 32 0x73649083a062649143918291a09180914091436194a0219063a9a296a196a38673a490838463526376a260927382a762a06286916491a3914391809140919261862194a0219084103210a2969083a19261926092a06282913291809192612190a296a196219681936092a2919261903160212190))).map Grid.toRows)
private def box27928_6_gram39_run0 : Option (Grid 12) := box27928_6_gram39_run0Rows.map Grid.ofRows
private theorem box27928_6_gram39_run0_eq : (box27928_6_gram33_right.bind (run row27928Orientation.signs 32 0x73649083a062649143918291a09180914091436194a0219063a9a296a196a38673a490838463526376a260927382a762a06286916491a3914391809140919261862194a0219084103210a2969083a19261926092a06282913291809192612190a296a196219681936092a2919261903160212190)) = box27928_6_gram39_run0 := by decide +kernel

private def box27928_6_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram39_run0.bind (run row27928Orientation.signs 26 0x73649083a062649143918291a09180914091436194a0219063a9a296a196a38673a490838463526376a260927382a762a0628691))).map Grid.toRows)
private def box27928_6_gram39_run32 : Option (Grid 12) := box27928_6_gram39_run32Rows.map Grid.ofRows
private theorem box27928_6_gram39_run32_eq : (box27928_6_gram39_run0.bind (run row27928Orientation.signs 26 0x73649083a062649143918291a09180914091436194a0219063a9a296a196a38673a490838463526376a260927382a762a0628691)) = box27928_6_gram39_run32 := by decide +kernel

private theorem box27928_6_gram39_run : box27928_6_gram33_right.bind (run row27928Orientation.signs 58 0x73649083a062649143918291a09180914091436194a0219063a9a296a196a38673a490838463526376a260927382a762a06286916491a3914391809140919261862194a0219084103210a2969083a19261926092a06282913291809192612190a296a196219681936092a2919261903160212190) = box27928_6_gram39_run32 :=
  run_from_eq row27928Orientation.signs 32 26 0x73649083a062649143918291a09180914091436194a0219063a9a296a196a38673a490838463526376a260927382a762a06286916491a3914391809140919261862194a0219084103210a2969083a19261926092a06282913291809192612190a296a196219681936092a2919261903160212190 box27928_6_gram39_run0_eq (box27928_6_gram39_run32_eq)

private def box27928_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram39_run32 0 0 1 6 (104838371685268) false).map Grid.toRows)
private def box27928_6_gram39_left : Option (Grid 12) := box27928_6_gram39_leftRows.map Grid.ofRows
private theorem box27928_6_gram39_left_eq : splitChild? row27928Orientation.signs box27928_6_gram39_run32 0 0 1 6 (104838371685268) false = box27928_6_gram39_left := by decide +kernel

private def box27928_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram39_run32 0 0 1 6 (104838371685268) true).map Grid.toRows)
private def box27928_6_gram39_right : Option (Grid 12) := box27928_6_gram39_rightRows.map Grid.ofRows
private theorem box27928_6_gram39_right_eq : splitChild? row27928Orientation.signs box27928_6_gram39_run32 0 0 1 6 (104838371685268) true = box27928_6_gram39_right := by decide +kernel

private def box27928_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram39_left.bind (run row27928Orientation.signs 32 0x42878742849182914291926194a0219084b742b7b486b6858764b28390838472a06276328691849164916391829142913291809140918561926160318621852194a021903210))).map Grid.toRows)
private def box27928_6_gram40_run0 : Option (Grid 12) := box27928_6_gram40_run0Rows.map Grid.ofRows
private theorem box27928_6_gram40_run0_eq : (box27928_6_gram39_left.bind (run row27928Orientation.signs 32 0x42878742849182914291926194a0219084b742b7b486b6858764b28390838472a06276328691849164916391829142913291809140918561926160318621852194a021903210)) = box27928_6_gram40_run0 := by decide +kernel

private def box27928_6_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram40_run0.bind (run row27928Orientation.signs 3 0x428787428491))).map Grid.toRows)
private def box27928_6_gram40_run32 : Option (Grid 12) := box27928_6_gram40_run32Rows.map Grid.ofRows
private theorem box27928_6_gram40_run32_eq : (box27928_6_gram40_run0.bind (run row27928Orientation.signs 3 0x428787428491)) = box27928_6_gram40_run32 := by decide +kernel

private theorem box27928_6_gram40_run : box27928_6_gram39_left.bind (run row27928Orientation.signs 35 0x42878742849182914291926194a0219084b742b7b486b6858764b28390838472a06276328691849164916391829142913291809140918561926160318621852194a021903210) = box27928_6_gram40_run32 :=
  run_from_eq row27928Orientation.signs 32 3 0x42878742849182914291926194a0219084b742b7b486b6858764b28390838472a06276328691849164916391829142913291809140918561926160318621852194a021903210 box27928_6_gram40_run0_eq (box27928_6_gram40_run32_eq)

def box27928_6_gram40 : Tree 12 := .close 35 0x42878742849182914291926194a0219084b742b7b486b6858764b28390838472a06276328691849164916391829142913291809140918561926160318621852194a021903210
private theorem box27928_6_gram40_checked : box27928_6_gram40.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram39_left = true :=
  Tree.checkToFrom_close_eq box27928_6_gram40_run (by decide +kernel)

private def box27928_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram39_right.bind (run row27928Orientation.signs 1 0x2196))).map Grid.toRows)
private def box27928_6_gram41_run0 : Option (Grid 12) := box27928_6_gram41_run0Rows.map Grid.ofRows
private theorem box27928_6_gram41_run0_eq : (box27928_6_gram39_right.bind (run row27928Orientation.signs 1 0x2196)) = box27928_6_gram41_run0 := by decide +kernel

private theorem box27928_6_gram41_run : box27928_6_gram39_right.bind (run row27928Orientation.signs 1 0x2196) = box27928_6_gram41_run0 :=
  box27928_6_gram41_run0_eq

def box27928_6_gram41 : Tree 12 := .close 1 0x2196
private theorem box27928_6_gram41_checked : box27928_6_gram41.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram39_right = true :=
  Tree.checkToFrom_close_eq box27928_6_gram41_run (by decide +kernel)

def box27928_6_gram39 : Tree 12 := .split 58 0x73649083a062649143918291a09180914091436194a0219063a9a296a196a38673a490838463526376a260927382a762a06286916491a3914391809140919261862194a0219084103210a2969083a19261926092a06282913291809192612190a296a196219681936092a2919261903160212190 1 6 (104838371685268) box27928_6_gram40 box27928_6_gram41
private theorem box27928_6_gram39_checked : box27928_6_gram39.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram33_right = true :=
  Tree.checkToFrom_split_eq box27928_6_gram39_run box27928_6_gram39_left_eq box27928_6_gram39_right_eq box27928_6_gram40_checked box27928_6_gram41_checked

def box27928_6_gram33 : Tree 12 := .split 2 0xa1968621 1 9 (43018592287282) box27928_6_gram34 box27928_6_gram39
private theorem box27928_6_gram33_checked : box27928_6_gram33.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram32_left = true :=
  Tree.checkToFrom_split_eq box27928_6_gram33_run box27928_6_gram33_left_eq box27928_6_gram33_right_eq box27928_6_gram34_checked box27928_6_gram39_checked

private def box27928_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram32_right.bind (run row27928Orientation.signs 32 0xb37273424391b281b251425194a054a02190b198a5965496b386b685b965b165736486938293819385635263b65376a264a26392a0927382a7627362a062a742764286328532a291829142319521632153219021602150212190912092103210a196219691624361926152616431))).map Grid.toRows)
private def box27928_6_gram42_run0 : Option (Grid 12) := box27928_6_gram42_run0Rows.map Grid.ofRows
private theorem box27928_6_gram42_run0_eq : (box27928_6_gram32_right.bind (run row27928Orientation.signs 32 0xb37273424391b281b251425194a054a02190b198a5965496b386b685b965b165736486938293819385635263b65376a264a26392a0927382a7627362a062a742764286328532a291829142319521632153219021602150212190912092103210a196219691624361926152616431)) = box27928_6_gram42_run0 := by decide +kernel

private def box27928_6_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram42_run0.bind (run row27928Orientation.signs 23 0xb37273424391b281b251425194a054a02190b198a5965496b386b685b965b165736486938293819385635263b653))).map Grid.toRows)
private def box27928_6_gram42_run32 : Option (Grid 12) := box27928_6_gram42_run32Rows.map Grid.ofRows
private theorem box27928_6_gram42_run32_eq : (box27928_6_gram42_run0.bind (run row27928Orientation.signs 23 0xb37273424391b281b251425194a054a02190b198a5965496b386b685b965b165736486938293819385635263b653)) = box27928_6_gram42_run32 := by decide +kernel

private theorem box27928_6_gram42_run : box27928_6_gram32_right.bind (run row27928Orientation.signs 55 0xb37273424391b281b251425194a054a02190b198a5965496b386b685b965b165736486938293819385635263b65376a264a26392a0927382a7627362a062a742764286328532a291829142319521632153219021602150212190912092103210a196219691624361926152616431) = box27928_6_gram42_run32 :=
  run_from_eq row27928Orientation.signs 32 23 0xb37273424391b281b251425194a054a02190b198a5965496b386b685b965b165736486938293819385635263b65376a264a26392a0927382a7627362a062a742764286328532a291829142319521632153219021602150212190912092103210a196219691624361926152616431 box27928_6_gram42_run0_eq (box27928_6_gram42_run32_eq)

def box27928_6_gram42 : Tree 12 := .close 55 0xb37273424391b281b251425194a054a02190b198a5965496b386b685b965b165736486938293819385635263b65376a264a26392a0927382a7627362a062a742764286328532a291829142319521632153219021602150212190912092103210a196219691624361926152616431
private theorem box27928_6_gram42_checked : box27928_6_gram42.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram32_right = true :=
  Tree.checkToFrom_close_eq box27928_6_gram42_run (by decide +kernel)

def box27928_6_gram32 : Tree 12 := .split 3 0x619282912190 1 6 (120896504562031) box27928_6_gram33 box27928_6_gram42
private theorem box27928_6_gram32_checked : box27928_6_gram32.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram31_left = true :=
  Tree.checkToFrom_split_eq box27928_6_gram32_run box27928_6_gram32_left_eq box27928_6_gram32_right_eq box27928_6_gram33_checked box27928_6_gram42_checked

private def box27928_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram31_right.bind (run row27928Orientation.signs 4 0x9210219690312190))).map Grid.toRows)
private def box27928_6_gram43_run0 : Option (Grid 12) := box27928_6_gram43_run0Rows.map Grid.ofRows
private theorem box27928_6_gram43_run0_eq : (box27928_6_gram31_right.bind (run row27928Orientation.signs 4 0x9210219690312190)) = box27928_6_gram43_run0 := by decide +kernel

private theorem box27928_6_gram43_run : box27928_6_gram31_right.bind (run row27928Orientation.signs 4 0x9210219690312190) = box27928_6_gram43_run0 :=
  box27928_6_gram43_run0_eq

def box27928_6_gram43 : Tree 12 := .close 4 0x9210219690312190
private theorem box27928_6_gram43_checked : box27928_6_gram43.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram31_right = true :=
  Tree.checkToFrom_close_eq box27928_6_gram43_run (by decide +kernel)

def box27928_6_gram31 : Tree 12 := .split 3 0x91622190b165 1 9 (61516357291692) box27928_6_gram32 box27928_6_gram43
theorem box27928_6_gram31_checked : box27928_6_gram31.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box27928_6_gram31_run box27928_6_gram31_left_eq box27928_6_gram31_right_eq box27928_6_gram32_checked box27928_6_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box04.Bounds

/-! # Gram checks for row 23830 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram0_right.bind (run row23830Orientation.signs 14 0x50212130321021532130321021532130321021532130321021533210))).map Grid.toRows)
private def box23830_4_gram28_run0 : Option (Grid 12) := box23830_4_gram28_run0Rows.map Grid.ofRows
private theorem box23830_4_gram28_run0_eq : (box23830_4_gram0_right.bind (run row23830Orientation.signs 14 0x50212130321021532130321021532130321021532130321021533210)) = box23830_4_gram28_run0 := by decide +kernel

private theorem box23830_4_gram28_run : box23830_4_gram0_right.bind (run row23830Orientation.signs 14 0x50212130321021532130321021532130321021532130321021533210) = box23830_4_gram28_run0 :=
  box23830_4_gram28_run0_eq

private def box23830_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram28_run0 0 0 1 11 (158702531986860) false).map Grid.toRows)
private def box23830_4_gram28_left : Option (Grid 12) := box23830_4_gram28_leftRows.map Grid.ofRows
private theorem box23830_4_gram28_left_eq : splitChild? row23830Orientation.signs box23830_4_gram28_run0 0 0 1 11 (158702531986860) false = box23830_4_gram28_left := by decide +kernel

private def box23830_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram28_run0 0 0 1 11 (158702531986860) true).map Grid.toRows)
private def box23830_4_gram28_right : Option (Grid 12) := box23830_4_gram28_rightRows.map Grid.ofRows
private theorem box23830_4_gram28_right_eq : splitChild? row23830Orientation.signs box23830_4_gram28_run0 0 0 1 11 (158702531986860) true = box23830_4_gram28_right := by decide +kernel

private theorem box23830_4_gram29_run : box23830_4_gram28_left.bind (run row23830Orientation.signs 0 0x0) = box23830_4_gram28_left :=
  run_from_zero row23830Orientation.signs 0 box23830_4_gram28_left

private def box23830_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram28_left 0 0 0 5 (162541575793228) false).map Grid.toRows)
private def box23830_4_gram29_left : Option (Grid 12) := box23830_4_gram29_leftRows.map Grid.ofRows
private theorem box23830_4_gram29_left_eq : splitChild? row23830Orientation.signs box23830_4_gram28_left 0 0 0 5 (162541575793228) false = box23830_4_gram29_left := by decide +kernel

private def box23830_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram28_left 0 0 0 5 (162541575793228) true).map Grid.toRows)
private def box23830_4_gram29_right : Option (Grid 12) := box23830_4_gram29_rightRows.map Grid.ofRows
private theorem box23830_4_gram29_right_eq : splitChild? row23830Orientation.signs box23830_4_gram28_left 0 0 0 5 (162541575793228) true = box23830_4_gram29_right := by decide +kernel

private def box23830_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram29_left.bind (run row23830Orientation.signs 28 0x5031502121502130532032102153325153215021215021305320321050212150213032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box23830_4_gram30_run0 : Option (Grid 12) := box23830_4_gram30_run0Rows.map Grid.ofRows
private theorem box23830_4_gram30_run0_eq : (box23830_4_gram29_left.bind (run row23830Orientation.signs 28 0x5031502121502130532032102153325153215021215021305320321050212150213032105021215021303210502121502130321050212150)) = box23830_4_gram30_run0 := by decide +kernel

private theorem box23830_4_gram30_run : box23830_4_gram29_left.bind (run row23830Orientation.signs 28 0x5031502121502130532032102153325153215021215021305320321050212150213032105021215021303210502121502130321050212150) = box23830_4_gram30_run0 :=
  box23830_4_gram30_run0_eq

def box23830_4_gram30 : Tree 12 := .close 28 0x5031502121502130532032102153325153215021215021305320321050212150213032105021215021303210502121502130321050212150
private theorem box23830_4_gram30_checked : box23830_4_gram30.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box23830_4_gram30_run (by decide +kernel)

private def box23830_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram29_right.bind (run row23830Orientation.signs 8 0x21303210215321303210738521535310))).map Grid.toRows)
private def box23830_4_gram31_run0 : Option (Grid 12) := box23830_4_gram31_run0Rows.map Grid.ofRows
private theorem box23830_4_gram31_run0_eq : (box23830_4_gram29_right.bind (run row23830Orientation.signs 8 0x21303210215321303210738521535310)) = box23830_4_gram31_run0 := by decide +kernel

private theorem box23830_4_gram31_run : box23830_4_gram29_right.bind (run row23830Orientation.signs 8 0x21303210215321303210738521535310) = box23830_4_gram31_run0 :=
  box23830_4_gram31_run0_eq

private def box23830_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram31_run0 0 0 1 11 (135236266643701) false).map Grid.toRows)
private def box23830_4_gram31_left : Option (Grid 12) := box23830_4_gram31_leftRows.map Grid.ofRows
private theorem box23830_4_gram31_left_eq : splitChild? row23830Orientation.signs box23830_4_gram31_run0 0 0 1 11 (135236266643701) false = box23830_4_gram31_left := by decide +kernel

private def box23830_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram31_run0 0 0 1 11 (135236266643701) true).map Grid.toRows)
private def box23830_4_gram31_right : Option (Grid 12) := box23830_4_gram31_rightRows.map Grid.ofRows
private theorem box23830_4_gram31_right_eq : splitChild? row23830Orientation.signs box23830_4_gram31_run0 0 0 1 11 (135236266643701) true = box23830_4_gram31_right := by decide +kernel

private def box23830_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram31_left.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_4_gram32_run0 : Option (Grid 12) := box23830_4_gram32_run0Rows.map Grid.ofRows
private theorem box23830_4_gram32_run0_eq : (box23830_4_gram31_left.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_4_gram32_run0 := by decide +kernel

private theorem box23830_4_gram32_run : box23830_4_gram31_left.bind (run row23830Orientation.signs 1 0x54b1) = box23830_4_gram32_run0 :=
  box23830_4_gram32_run0_eq

private def box23830_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram32_run0 0 0 0 5 (184088319233202) false).map Grid.toRows)
private def box23830_4_gram32_left : Option (Grid 12) := box23830_4_gram32_leftRows.map Grid.ofRows
private theorem box23830_4_gram32_left_eq : splitChild? row23830Orientation.signs box23830_4_gram32_run0 0 0 0 5 (184088319233202) false = box23830_4_gram32_left := by decide +kernel

private def box23830_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram32_run0 0 0 0 5 (184088319233202) true).map Grid.toRows)
private def box23830_4_gram32_right : Option (Grid 12) := box23830_4_gram32_rightRows.map Grid.ofRows
private theorem box23830_4_gram32_right_eq : splitChild? row23830Orientation.signs box23830_4_gram32_run0 0 0 0 5 (184088319233202) true = box23830_4_gram32_right := by decide +kernel

private def box23830_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram32_left.bind (run row23830Orientation.signs 11 0x21307385753232107385b6904390b051405121505310))).map Grid.toRows)
private def box23830_4_gram33_run0 : Option (Grid 12) := box23830_4_gram33_run0Rows.map Grid.ofRows
private theorem box23830_4_gram33_run0_eq : (box23830_4_gram32_left.bind (run row23830Orientation.signs 11 0x21307385753232107385b6904390b051405121505310)) = box23830_4_gram33_run0 := by decide +kernel

private theorem box23830_4_gram33_run : box23830_4_gram32_left.bind (run row23830Orientation.signs 11 0x21307385753232107385b6904390b051405121505310) = box23830_4_gram33_run0 :=
  box23830_4_gram33_run0_eq

private def box23830_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram33_run0 0 0 1 11 (123503133972122) false).map Grid.toRows)
private def box23830_4_gram33_left : Option (Grid 12) := box23830_4_gram33_leftRows.map Grid.ofRows
private theorem box23830_4_gram33_left_eq : splitChild? row23830Orientation.signs box23830_4_gram33_run0 0 0 1 11 (123503133972122) false = box23830_4_gram33_left := by decide +kernel

private def box23830_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram33_run0 0 0 1 11 (123503133972122) true).map Grid.toRows)
private def box23830_4_gram33_right : Option (Grid 12) := box23830_4_gram33_rightRows.map Grid.ofRows
private theorem box23830_4_gram33_right_eq : splitChild? row23830Orientation.signs box23830_4_gram33_run0 0 0 1 11 (123503133972122) true = box23830_4_gram33_right := by decide +kernel

private def box23830_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram33_left.bind (run row23830Orientation.signs 24 0x60a4a072a091a041a27676a4a194a964a16494b064b061907420425370534351405191b061b0b6907385753254b1b051))).map Grid.toRows)
private def box23830_4_gram34_run0 : Option (Grid 12) := box23830_4_gram34_run0Rows.map Grid.ofRows
private theorem box23830_4_gram34_run0_eq : (box23830_4_gram33_left.bind (run row23830Orientation.signs 24 0x60a4a072a091a041a27676a4a194a964a16494b064b061907420425370534351405191b061b0b6907385753254b1b051)) = box23830_4_gram34_run0 := by decide +kernel

private theorem box23830_4_gram34_run : box23830_4_gram33_left.bind (run row23830Orientation.signs 24 0x60a4a072a091a041a27676a4a194a964a16494b064b061907420425370534351405191b061b0b6907385753254b1b051) = box23830_4_gram34_run0 :=
  box23830_4_gram34_run0_eq

def box23830_4_gram34 : Tree 12 := .close 24 0x60a4a072a091a041a27676a4a194a964a16494b064b061907420425370534351405191b061b0b6907385753254b1b051
private theorem box23830_4_gram34_checked : box23830_4_gram34.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram33_left = true :=
  Tree.checkToFrom_close_eq box23830_4_gram34_run (by decide +kernel)

private def box23830_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram33_right.bind (run row23830Orientation.signs 25 0x60a4a072a091a961a04164b0a27676a4a1647453705375324351405164b061b0b69061907385753254b1b05191b061b03210))).map Grid.toRows)
private def box23830_4_gram35_run0 : Option (Grid 12) := box23830_4_gram35_run0Rows.map Grid.ofRows
private theorem box23830_4_gram35_run0_eq : (box23830_4_gram33_right.bind (run row23830Orientation.signs 25 0x60a4a072a091a961a04164b0a27676a4a1647453705375324351405164b061b0b69061907385753254b1b05191b061b03210)) = box23830_4_gram35_run0 := by decide +kernel

private theorem box23830_4_gram35_run : box23830_4_gram33_right.bind (run row23830Orientation.signs 25 0x60a4a072a091a961a04164b0a27676a4a1647453705375324351405164b061b0b69061907385753254b1b05191b061b03210) = box23830_4_gram35_run0 :=
  box23830_4_gram35_run0_eq

def box23830_4_gram35 : Tree 12 := .close 25 0x60a4a072a091a961a04164b0a27676a4a1647453705375324351405164b061b0b69061907385753254b1b05191b061b03210
private theorem box23830_4_gram35_checked : box23830_4_gram35.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram33_right = true :=
  Tree.checkToFrom_close_eq box23830_4_gram35_run (by decide +kernel)

def box23830_4_gram33 : Tree 12 := .split 11 0x21307385753232107385b6904390b051405121505310 1 11 (123503133972122) box23830_4_gram34 box23830_4_gram35
private theorem box23830_4_gram33_checked : box23830_4_gram33.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram32_left = true :=
  Tree.checkToFrom_split_eq box23830_4_gram33_run box23830_4_gram33_left_eq box23830_4_gram33_right_eq box23830_4_gram34_checked box23830_4_gram35_checked

private def box23830_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram32_right.bind (run row23830Orientation.signs 1 0x5310))).map Grid.toRows)
private def box23830_4_gram36_run0 : Option (Grid 12) := box23830_4_gram36_run0Rows.map Grid.ofRows
private theorem box23830_4_gram36_run0_eq : (box23830_4_gram32_right.bind (run row23830Orientation.signs 1 0x5310)) = box23830_4_gram36_run0 := by decide +kernel

private theorem box23830_4_gram36_run : box23830_4_gram32_right.bind (run row23830Orientation.signs 1 0x5310) = box23830_4_gram36_run0 :=
  box23830_4_gram36_run0_eq

private def box23830_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram36_run0 0 0 1 11 (123503133972122) false).map Grid.toRows)
private def box23830_4_gram36_left : Option (Grid 12) := box23830_4_gram36_leftRows.map Grid.ofRows
private theorem box23830_4_gram36_left_eq : splitChild? row23830Orientation.signs box23830_4_gram36_run0 0 0 1 11 (123503133972122) false = box23830_4_gram36_left := by decide +kernel

private def box23830_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram36_run0 0 0 1 11 (123503133972122) true).map Grid.toRows)
private def box23830_4_gram36_right : Option (Grid 12) := box23830_4_gram36_rightRows.map Grid.ofRows
private theorem box23830_4_gram36_right_eq : splitChild? row23830Orientation.signs box23830_4_gram36_run0 0 0 1 11 (123503133972122) true = box23830_4_gram36_right := by decide +kernel

private def box23830_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram36_left.bind (run row23830Orientation.signs 7 0x64b04051b69098b354b1b351b051))).map Grid.toRows)
private def box23830_4_gram37_run0 : Option (Grid 12) := box23830_4_gram37_run0Rows.map Grid.ofRows
private theorem box23830_4_gram37_run0_eq : (box23830_4_gram36_left.bind (run row23830Orientation.signs 7 0x64b04051b69098b354b1b351b051)) = box23830_4_gram37_run0 := by decide +kernel

private theorem box23830_4_gram37_run : box23830_4_gram36_left.bind (run row23830Orientation.signs 7 0x64b04051b69098b354b1b351b051) = box23830_4_gram37_run0 :=
  box23830_4_gram37_run0_eq

private def box23830_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram37_run0 0 0 0 5 (194861690953189) false).map Grid.toRows)
private def box23830_4_gram37_left : Option (Grid 12) := box23830_4_gram37_leftRows.map Grid.ofRows
private theorem box23830_4_gram37_left_eq : splitChild? row23830Orientation.signs box23830_4_gram37_run0 0 0 0 5 (194861690953189) false = box23830_4_gram37_left := by decide +kernel

private def box23830_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram37_run0 0 0 0 5 (194861690953189) true).map Grid.toRows)
private def box23830_4_gram37_right : Option (Grid 12) := box23830_4_gram37_rightRows.map Grid.ofRows
private theorem box23830_4_gram37_right_eq : splitChild? row23830Orientation.signs box23830_4_gram37_run0 0 0 0 5 (194861690953189) true = box23830_4_gram37_right := by decide +kernel

private def box23830_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram37_left.bind (run row23830Orientation.signs 31 0x60a4a072a2b1a091a041ba40a940b240ba94a194a964a1644253a07294b064b091b061b0b690a27676a474537053753270324351b0514051325021505310))).map Grid.toRows)
private def box23830_4_gram38_run0 : Option (Grid 12) := box23830_4_gram38_run0Rows.map Grid.ofRows
private theorem box23830_4_gram38_run0_eq : (box23830_4_gram37_left.bind (run row23830Orientation.signs 31 0x60a4a072a2b1a091a041ba40a940b240ba94a194a964a1644253a07294b064b091b061b0b690a27676a474537053753270324351b0514051325021505310)) = box23830_4_gram38_run0 := by decide +kernel

private theorem box23830_4_gram38_run : box23830_4_gram37_left.bind (run row23830Orientation.signs 31 0x60a4a072a2b1a091a041ba40a940b240ba94a194a964a1644253a07294b064b091b061b0b690a27676a474537053753270324351b0514051325021505310) = box23830_4_gram38_run0 :=
  box23830_4_gram38_run0_eq

def box23830_4_gram38 : Tree 12 := .close 31 0x60a4a072a2b1a091a041ba40a940b240ba94a194a964a1644253a07294b064b091b061b0b690a27676a474537053753270324351b0514051325021505310
private theorem box23830_4_gram38_checked : box23830_4_gram38.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram37_left = true :=
  Tree.checkToFrom_close_eq box23830_4_gram38_run (by decide +kernel)

private def box23830_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram37_right.bind (run row23830Orientation.signs 23 0x42a6a296a940924042a6a27676a4a07294b064b0b690a27676a49083745342538053705370324351b05132505310))).map Grid.toRows)
private def box23830_4_gram39_run0 : Option (Grid 12) := box23830_4_gram39_run0Rows.map Grid.ofRows
private theorem box23830_4_gram39_run0_eq : (box23830_4_gram37_right.bind (run row23830Orientation.signs 23 0x42a6a296a940924042a6a27676a4a07294b064b0b690a27676a49083745342538053705370324351b05132505310)) = box23830_4_gram39_run0 := by decide +kernel

private theorem box23830_4_gram39_run : box23830_4_gram37_right.bind (run row23830Orientation.signs 23 0x42a6a296a940924042a6a27676a4a07294b064b0b690a27676a49083745342538053705370324351b05132505310) = box23830_4_gram39_run0 :=
  box23830_4_gram39_run0_eq

def box23830_4_gram39 : Tree 12 := .close 23 0x42a6a296a940924042a6a27676a4a07294b064b0b690a27676a49083745342538053705370324351b05132505310
private theorem box23830_4_gram39_checked : box23830_4_gram39.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram37_right = true :=
  Tree.checkToFrom_close_eq box23830_4_gram39_run (by decide +kernel)

def box23830_4_gram37 : Tree 12 := .split 7 0x64b04051b69098b354b1b351b051 0 5 (194861690953189) box23830_4_gram38 box23830_4_gram39
private theorem box23830_4_gram37_checked : box23830_4_gram37.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram36_left = true :=
  Tree.checkToFrom_split_eq box23830_4_gram37_run box23830_4_gram37_left_eq box23830_4_gram37_right_eq box23830_4_gram38_checked box23830_4_gram39_checked

private def box23830_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram36_right.bind (run row23830Orientation.signs 7 0x64b064904051b69098b154b1b051))).map Grid.toRows)
private def box23830_4_gram40_run0 : Option (Grid 12) := box23830_4_gram40_run0Rows.map Grid.ofRows
private theorem box23830_4_gram40_run0_eq : (box23830_4_gram36_right.bind (run row23830Orientation.signs 7 0x64b064904051b69098b154b1b051)) = box23830_4_gram40_run0 := by decide +kernel

private theorem box23830_4_gram40_run : box23830_4_gram36_right.bind (run row23830Orientation.signs 7 0x64b064904051b69098b154b1b051) = box23830_4_gram40_run0 :=
  box23830_4_gram40_run0_eq

private def box23830_4_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram40_run0 0 0 0 5 (194861690953189) false).map Grid.toRows)
private def box23830_4_gram40_left : Option (Grid 12) := box23830_4_gram40_leftRows.map Grid.ofRows
private theorem box23830_4_gram40_left_eq : splitChild? row23830Orientation.signs box23830_4_gram40_run0 0 0 0 5 (194861690953189) false = box23830_4_gram40_left := by decide +kernel

private def box23830_4_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram40_run0 0 0 0 5 (194861690953189) true).map Grid.toRows)
private def box23830_4_gram40_right : Option (Grid 12) := box23830_4_gram40_rightRows.map Grid.ofRows
private theorem box23830_4_gram40_right_eq : splitChild? row23830Orientation.signs box23830_4_gram40_run0 0 0 0 5 (194861690953189) true = box23830_4_gram40_right := by decide +kernel

private def box23830_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram40_left.bind (run row23830Orientation.signs 18 0x60a4a072a091a961a041a27676a4a1647453705364b091b061b0b69070324351b0514051))).map Grid.toRows)
private def box23830_4_gram41_run0 : Option (Grid 12) := box23830_4_gram41_run0Rows.map Grid.ofRows
private theorem box23830_4_gram41_run0_eq : (box23830_4_gram40_left.bind (run row23830Orientation.signs 18 0x60a4a072a091a961a041a27676a4a1647453705364b091b061b0b69070324351b0514051)) = box23830_4_gram41_run0 := by decide +kernel

private theorem box23830_4_gram41_run : box23830_4_gram40_left.bind (run row23830Orientation.signs 18 0x60a4a072a091a961a041a27676a4a1647453705364b091b061b0b69070324351b0514051) = box23830_4_gram41_run0 :=
  box23830_4_gram41_run0_eq

def box23830_4_gram41 : Tree 12 := .close 18 0x60a4a072a091a961a041a27676a4a1647453705364b091b061b0b69070324351b0514051
private theorem box23830_4_gram41_checked : box23830_4_gram41.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram40_left = true :=
  Tree.checkToFrom_close_eq box23830_4_gram41_run (by decide +kernel)

private def box23830_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram40_right.bind (run row23830Orientation.signs 32 0x40a6a096a075a5b4709460b2a072ba62a9629762a5627642a2b164b0b690ba40a9406540b2409240742097b842a6a27676a4a194ba74a1647453705360b26572a07294b064b061b0b6906490a276738576a498b39083b7537453b25342532153805370537032b3514351b251b0514051325021505310))).map Grid.toRows)
private def box23830_4_gram42_run0 : Option (Grid 12) := box23830_4_gram42_run0Rows.map Grid.ofRows
private theorem box23830_4_gram42_run0_eq : (box23830_4_gram40_right.bind (run row23830Orientation.signs 32 0x40a6a096a075a5b4709460b2a072ba62a9629762a5627642a2b164b0b690ba40a9406540b2409240742097b842a6a27676a4a194ba74a1647453705360b26572a07294b064b061b0b6906490a276738576a498b39083b7537453b25342532153805370537032b3514351b251b0514051325021505310)) = box23830_4_gram42_run0 := by decide +kernel

private def box23830_4_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram42_run0.bind (run row23830Orientation.signs 27 0x40a6a096a075a5b4709460b2a072ba62a9629762a5627642a2b164b0b690ba40a9406540b2409240742097b842a6a27676a4a194ba74))).map Grid.toRows)
private def box23830_4_gram42_run32 : Option (Grid 12) := box23830_4_gram42_run32Rows.map Grid.ofRows
private theorem box23830_4_gram42_run32_eq : (box23830_4_gram42_run0.bind (run row23830Orientation.signs 27 0x40a6a096a075a5b4709460b2a072ba62a9629762a5627642a2b164b0b690ba40a9406540b2409240742097b842a6a27676a4a194ba74)) = box23830_4_gram42_run32 := by decide +kernel

private theorem box23830_4_gram42_run : box23830_4_gram40_right.bind (run row23830Orientation.signs 59 0x40a6a096a075a5b4709460b2a072ba62a9629762a5627642a2b164b0b690ba40a9406540b2409240742097b842a6a27676a4a194ba74a1647453705360b26572a07294b064b061b0b6906490a276738576a498b39083b7537453b25342532153805370537032b3514351b251b0514051325021505310) = box23830_4_gram42_run32 :=
  run_from_eq row23830Orientation.signs 32 27 0x40a6a096a075a5b4709460b2a072ba62a9629762a5627642a2b164b0b690ba40a9406540b2409240742097b842a6a27676a4a194ba74a1647453705360b26572a07294b064b061b0b6906490a276738576a498b39083b7537453b25342532153805370537032b3514351b251b0514051325021505310 box23830_4_gram42_run0_eq (box23830_4_gram42_run32_eq)

def box23830_4_gram42 : Tree 12 := .close 59 0x40a6a096a075a5b4709460b2a072ba62a9629762a5627642a2b164b0b690ba40a9406540b2409240742097b842a6a27676a4a194ba74a1647453705360b26572a07294b064b061b0b6906490a276738576a498b39083b7537453b25342532153805370537032b3514351b251b0514051325021505310
private theorem box23830_4_gram42_checked : box23830_4_gram42.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram40_right = true :=
  Tree.checkToFrom_close_eq box23830_4_gram42_run (by decide +kernel)

def box23830_4_gram40 : Tree 12 := .split 7 0x64b064904051b69098b154b1b051 0 5 (194861690953189) box23830_4_gram41 box23830_4_gram42
private theorem box23830_4_gram40_checked : box23830_4_gram40.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram36_right = true :=
  Tree.checkToFrom_split_eq box23830_4_gram40_run box23830_4_gram40_left_eq box23830_4_gram40_right_eq box23830_4_gram41_checked box23830_4_gram42_checked

def box23830_4_gram36 : Tree 12 := .split 1 0x5310 1 11 (123503133972122) box23830_4_gram37 box23830_4_gram40
private theorem box23830_4_gram36_checked : box23830_4_gram36.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram32_right = true :=
  Tree.checkToFrom_split_eq box23830_4_gram36_run box23830_4_gram36_left_eq box23830_4_gram36_right_eq box23830_4_gram37_checked box23830_4_gram40_checked

def box23830_4_gram32 : Tree 12 := .split 1 0x54b1 0 5 (184088319233202) box23830_4_gram33 box23830_4_gram36
private theorem box23830_4_gram32_checked : box23830_4_gram32.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram31_left = true :=
  Tree.checkToFrom_split_eq box23830_4_gram32_run box23830_4_gram32_left_eq box23830_4_gram32_right_eq box23830_4_gram33_checked box23830_4_gram36_checked

private def box23830_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram31_right.bind (run row23830Orientation.signs 8 0x61b29541b690b25354b1b351b251b051))).map Grid.toRows)
private def box23830_4_gram43_run0 : Option (Grid 12) := box23830_4_gram43_run0Rows.map Grid.ofRows
private theorem box23830_4_gram43_run0_eq : (box23830_4_gram31_right.bind (run row23830Orientation.signs 8 0x61b29541b690b25354b1b351b251b051)) = box23830_4_gram43_run0 := by decide +kernel

private theorem box23830_4_gram43_run : box23830_4_gram31_right.bind (run row23830Orientation.signs 8 0x61b29541b690b25354b1b351b251b051) = box23830_4_gram43_run0 :=
  box23830_4_gram43_run0_eq

private def box23830_4_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram43_run0 0 0 0 5 (184088319233202) false).map Grid.toRows)
private def box23830_4_gram43_left : Option (Grid 12) := box23830_4_gram43_leftRows.map Grid.ofRows
private theorem box23830_4_gram43_left_eq : splitChild? row23830Orientation.signs box23830_4_gram43_run0 0 0 0 5 (184088319233202) false = box23830_4_gram43_left := by decide +kernel

private def box23830_4_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram43_run0 0 0 0 5 (184088319233202) true).map Grid.toRows)
private def box23830_4_gram43_right : Option (Grid 12) := box23830_4_gram43_rightRows.map Grid.ofRows
private theorem box23830_4_gram43_right_eq : splitChild? row23830Orientation.signs box23830_4_gram43_run0 0 0 0 5 (184088319233202) true = box23830_4_gram43_right := by decide +kernel

private def box23830_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram43_left.bind (run row23830Orientation.signs 32 0x41b994a664b0b690a94060b2a072b690a276768576a486937453b253705360b26572753286917691439164b063b061b0b6906190321065b997b891b5738576a486937453b2537153215360b275327132439164b063b0b690954021307120321091b5738598b3b253215360b2b732753294b0b690b3909540213032107385b2537532b3514351b0514051325021505310))).map Grid.toRows)
private def box23830_4_gram44_run0 : Option (Grid 12) := box23830_4_gram44_run0Rows.map Grid.ofRows
private theorem box23830_4_gram44_run0_eq : (box23830_4_gram43_left.bind (run row23830Orientation.signs 32 0x41b994a664b0b690a94060b2a072b690a276768576a486937453b253705360b26572753286917691439164b063b061b0b6906190321065b997b891b5738576a486937453b2537153215360b275327132439164b063b0b690954021307120321091b5738598b3b253215360b2b732753294b0b690b3909540213032107385b2537532b3514351b0514051325021505310)) = box23830_4_gram44_run0 := by decide +kernel

private def box23830_4_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram44_run0.bind (run row23830Orientation.signs 32 0x41b994a664b0b690a94060b2a072b690a276768576a486937453b253705360b26572753286917691439164b063b061b0b6906190321065b997b891b5738576a486937453b2537153215360b275327132))).map Grid.toRows)
private def box23830_4_gram44_run32 : Option (Grid 12) := box23830_4_gram44_run32Rows.map Grid.ofRows
private theorem box23830_4_gram44_run32_eq : (box23830_4_gram44_run0.bind (run row23830Orientation.signs 32 0x41b994a664b0b690a94060b2a072b690a276768576a486937453b253705360b26572753286917691439164b063b061b0b6906190321065b997b891b5738576a486937453b2537153215360b275327132)) = box23830_4_gram44_run32 := by decide +kernel

private def box23830_4_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram44_run32.bind (run row23830Orientation.signs 8 0x41b994a664b0b690a94060b2a072b690))).map Grid.toRows)
private def box23830_4_gram44_run64 : Option (Grid 12) := box23830_4_gram44_run64Rows.map Grid.ofRows
private theorem box23830_4_gram44_run64_eq : (box23830_4_gram44_run32.bind (run row23830Orientation.signs 8 0x41b994a664b0b690a94060b2a072b690)) = box23830_4_gram44_run64 := by decide +kernel

private theorem box23830_4_gram44_run : box23830_4_gram43_left.bind (run row23830Orientation.signs 72 0x41b994a664b0b690a94060b2a072b690a276768576a486937453b253705360b26572753286917691439164b063b061b0b6906190321065b997b891b5738576a486937453b2537153215360b275327132439164b063b0b690954021307120321091b5738598b3b253215360b2b732753294b0b690b3909540213032107385b2537532b3514351b0514051325021505310) = box23830_4_gram44_run64 :=
  run_from_eq row23830Orientation.signs 32 40 0x41b994a664b0b690a94060b2a072b690a276768576a486937453b253705360b26572753286917691439164b063b061b0b6906190321065b997b891b5738576a486937453b2537153215360b275327132439164b063b0b690954021307120321091b5738598b3b253215360b2b732753294b0b690b3909540213032107385b2537532b3514351b0514051325021505310 box23830_4_gram44_run0_eq (run_from_eq row23830Orientation.signs 32 8 0x41b994a664b0b690a94060b2a072b690a276768576a486937453b253705360b26572753286917691439164b063b061b0b6906190321065b997b891b5738576a486937453b2537153215360b275327132 box23830_4_gram44_run32_eq (box23830_4_gram44_run64_eq))

def box23830_4_gram44 : Tree 12 := .close 72 0x41b994a664b0b690a94060b2a072b690a276768576a486937453b253705360b26572753286917691439164b063b061b0b6906190321065b997b891b5738576a486937453b2537153215360b275327132439164b063b0b690954021307120321091b5738598b3b253215360b2b732753294b0b690b3909540213032107385b2537532b3514351b0514051325021505310
private theorem box23830_4_gram44_checked : box23830_4_gram44.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram43_left = true :=
  Tree.checkToFrom_close_eq box23830_4_gram44_run (by decide +kernel)

private def box23830_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram43_right.bind (run row23830Orientation.signs 10 0x60b2b253321073852153b351b051405121505310))).map Grid.toRows)
private def box23830_4_gram45_run0 : Option (Grid 12) := box23830_4_gram45_run0Rows.map Grid.ofRows
private theorem box23830_4_gram45_run0_eq : (box23830_4_gram43_right.bind (run row23830Orientation.signs 10 0x60b2b253321073852153b351b051405121505310)) = box23830_4_gram45_run0 := by decide +kernel

private theorem box23830_4_gram45_run : box23830_4_gram43_right.bind (run row23830Orientation.signs 10 0x60b2b253321073852153b351b051405121505310) = box23830_4_gram45_run0 :=
  box23830_4_gram45_run0_eq

private def box23830_4_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram45_run0 0 0 1 11 (146969399315280) false).map Grid.toRows)
private def box23830_4_gram45_left : Option (Grid 12) := box23830_4_gram45_leftRows.map Grid.ofRows
private theorem box23830_4_gram45_left_eq : splitChild? row23830Orientation.signs box23830_4_gram45_run0 0 0 1 11 (146969399315280) false = box23830_4_gram45_left := by decide +kernel

private def box23830_4_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_4_gram45_run0 0 0 1 11 (146969399315280) true).map Grid.toRows)
private def box23830_4_gram45_right : Option (Grid 12) := box23830_4_gram45_rightRows.map Grid.ofRows
private theorem box23830_4_gram45_right_eq : splitChild? row23830Orientation.signs box23830_4_gram45_run0 0 0 1 11 (146969399315280) true = box23830_4_gram45_right := by decide +kernel

private def box23830_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram45_left.bind (run row23830Orientation.signs 26 0x94a6a94094a6a940a072a27676a4709494b064b0b690649097b8745360b2b73243514051b69098b3b25360b254b1b351b051b690))).map Grid.toRows)
private def box23830_4_gram46_run0 : Option (Grid 12) := box23830_4_gram46_run0Rows.map Grid.ofRows
private theorem box23830_4_gram46_run0_eq : (box23830_4_gram45_left.bind (run row23830Orientation.signs 26 0x94a6a94094a6a940a072a27676a4709494b064b0b690649097b8745360b2b73243514051b69098b3b25360b254b1b351b051b690)) = box23830_4_gram46_run0 := by decide +kernel

private theorem box23830_4_gram46_run : box23830_4_gram45_left.bind (run row23830Orientation.signs 26 0x94a6a94094a6a940a072a27676a4709494b064b0b690649097b8745360b2b73243514051b69098b3b25360b254b1b351b051b690) = box23830_4_gram46_run0 :=
  box23830_4_gram46_run0_eq

def box23830_4_gram46 : Tree 12 := .close 26 0x94a6a94094a6a940a072a27676a4709494b064b0b690649097b8745360b2b73243514051b69098b3b25360b254b1b351b051b690
private theorem box23830_4_gram46_checked : box23830_4_gram46.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram45_left = true :=
  Tree.checkToFrom_close_eq box23830_4_gram46_run (by decide +kernel)

private def box23830_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram45_right.bind (run row23830Orientation.signs 32 0x60a4a07264b0b690a260a06460b2a072a091a961a04164b061b0b690a276a1b476a470947453b25360b243914351405164b091b0b6906490619097b8b398b753b25360b298b154b1b351b05191b0b690))).map Grid.toRows)
private def box23830_4_gram47_run0 : Option (Grid 12) := box23830_4_gram47_run0Rows.map Grid.ofRows
private theorem box23830_4_gram47_run0_eq : (box23830_4_gram45_right.bind (run row23830Orientation.signs 32 0x60a4a07264b0b690a260a06460b2a072a091a961a04164b061b0b690a276a1b476a470947453b25360b243914351405164b091b0b6906490619097b8b398b753b25360b298b154b1b351b05191b0b690)) = box23830_4_gram47_run0 := by decide +kernel

private def box23830_4_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram47_run0.bind (run row23830Orientation.signs 8 0x60a4a07264b0b690a260a06460b2a072))).map Grid.toRows)
private def box23830_4_gram47_run32 : Option (Grid 12) := box23830_4_gram47_run32Rows.map Grid.ofRows
private theorem box23830_4_gram47_run32_eq : (box23830_4_gram47_run0.bind (run row23830Orientation.signs 8 0x60a4a07264b0b690a260a06460b2a072)) = box23830_4_gram47_run32 := by decide +kernel

private theorem box23830_4_gram47_run : box23830_4_gram45_right.bind (run row23830Orientation.signs 40 0x60a4a07264b0b690a260a06460b2a072a091a961a04164b061b0b690a276a1b476a470947453b25360b243914351405164b091b0b6906490619097b8b398b753b25360b298b154b1b351b05191b0b690) = box23830_4_gram47_run32 :=
  run_from_eq row23830Orientation.signs 32 8 0x60a4a07264b0b690a260a06460b2a072a091a961a04164b061b0b690a276a1b476a470947453b25360b243914351405164b091b0b6906490619097b8b398b753b25360b298b154b1b351b05191b0b690 box23830_4_gram47_run0_eq (box23830_4_gram47_run32_eq)

def box23830_4_gram47 : Tree 12 := .close 40 0x60a4a07264b0b690a260a06460b2a072a091a961a04164b061b0b690a276a1b476a470947453b25360b243914351405164b091b0b6906490619097b8b398b753b25360b298b154b1b351b05191b0b690
private theorem box23830_4_gram47_checked : box23830_4_gram47.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram45_right = true :=
  Tree.checkToFrom_close_eq box23830_4_gram47_run (by decide +kernel)

def box23830_4_gram45 : Tree 12 := .split 10 0x60b2b253321073852153b351b051405121505310 1 11 (146969399315280) box23830_4_gram46 box23830_4_gram47
private theorem box23830_4_gram45_checked : box23830_4_gram45.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram43_right = true :=
  Tree.checkToFrom_split_eq box23830_4_gram45_run box23830_4_gram45_left_eq box23830_4_gram45_right_eq box23830_4_gram46_checked box23830_4_gram47_checked

def box23830_4_gram43 : Tree 12 := .split 8 0x61b29541b690b25354b1b351b251b051 0 5 (184088319233202) box23830_4_gram44 box23830_4_gram45
private theorem box23830_4_gram43_checked : box23830_4_gram43.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram31_right = true :=
  Tree.checkToFrom_split_eq box23830_4_gram43_run box23830_4_gram43_left_eq box23830_4_gram43_right_eq box23830_4_gram44_checked box23830_4_gram45_checked

def box23830_4_gram31 : Tree 12 := .split 8 0x21303210215321303210738521535310 1 11 (135236266643701) box23830_4_gram32 box23830_4_gram43
private theorem box23830_4_gram31_checked : box23830_4_gram31.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram29_right = true :=
  Tree.checkToFrom_split_eq box23830_4_gram31_run box23830_4_gram31_left_eq box23830_4_gram31_right_eq box23830_4_gram32_checked box23830_4_gram43_checked

def box23830_4_gram29 : Tree 12 := .split 0 0x0 0 5 (162541575793228) box23830_4_gram30 box23830_4_gram31
private theorem box23830_4_gram29_checked : box23830_4_gram29.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram28_left = true :=
  Tree.checkToFrom_split_eq box23830_4_gram29_run box23830_4_gram29_left_eq box23830_4_gram29_right_eq box23830_4_gram30_checked box23830_4_gram31_checked

private def box23830_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_4_gram28_right.bind (run row23830Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box23830_4_gram48_run0 : Option (Grid 12) := box23830_4_gram48_run0Rows.map Grid.ofRows
private theorem box23830_4_gram48_run0_eq : (box23830_4_gram28_right.bind (run row23830Orientation.signs 1 0x98b1)) = box23830_4_gram48_run0 := by decide +kernel

private theorem box23830_4_gram48_run : box23830_4_gram28_right.bind (run row23830Orientation.signs 1 0x98b1) = box23830_4_gram48_run0 :=
  box23830_4_gram48_run0_eq

def box23830_4_gram48 : Tree 12 := .close 1 0x98b1
private theorem box23830_4_gram48_checked : box23830_4_gram48.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box23830_4_gram48_run (by decide +kernel)

def box23830_4_gram28 : Tree 12 := .split 14 0x50212130321021532130321021532130321021532130321021533210 1 11 (158702531986860) box23830_4_gram29 box23830_4_gram48
theorem box23830_4_gram28_checked : box23830_4_gram28.checkToFrom row23830Orientation.signs (fun _ => false) box23830_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box23830_4_gram28_run box23830_4_gram28_left_eq box23830_4_gram28_right_eq box23830_4_gram29_checked box23830_4_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

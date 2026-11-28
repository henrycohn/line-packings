module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box03.Bounds

/-! # Gram checks for row 23830 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram0_right.bind (run row23830Orientation.signs 16 0x5021213032102153213032102153425121303210215321303210215321303210))).map Grid.toRows)
private def box23830_3_gram22_run0 : Option (Grid 12) := box23830_3_gram22_run0Rows.map Grid.ofRows
private theorem box23830_3_gram22_run0_eq : (box23830_3_gram0_right.bind (run row23830Orientation.signs 16 0x5021213032102153213032102153425121303210215321303210215321303210)) = box23830_3_gram22_run0 := by decide +kernel

private theorem box23830_3_gram22_run : box23830_3_gram0_right.bind (run row23830Orientation.signs 16 0x5021213032102153213032102153425121303210215321303210215321303210) = box23830_3_gram22_run0 :=
  box23830_3_gram22_run0_eq

private def box23830_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram22_run0 0 0 1 11 (158156286363844) false).map Grid.toRows)
private def box23830_3_gram22_left : Option (Grid 12) := box23830_3_gram22_leftRows.map Grid.ofRows
private theorem box23830_3_gram22_left_eq : splitChild? row23830Orientation.signs box23830_3_gram22_run0 0 0 1 11 (158156286363844) false = box23830_3_gram22_left := by decide +kernel

private def box23830_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram22_run0 0 0 1 11 (158156286363844) true).map Grid.toRows)
private def box23830_3_gram22_right : Option (Grid 12) := box23830_3_gram22_rightRows.map Grid.ofRows
private theorem box23830_3_gram22_right_eq : splitChild? row23830Orientation.signs box23830_3_gram22_run0 0 0 1 11 (158156286363844) true = box23830_3_gram22_right := by decide +kernel

private theorem box23830_3_gram23_run : box23830_3_gram22_left.bind (run row23830Orientation.signs 0 0x0) = box23830_3_gram22_left :=
  run_from_zero row23830Orientation.signs 0 box23830_3_gram22_left

private def box23830_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram22_left 0 0 0 5 (162140989275806) false).map Grid.toRows)
private def box23830_3_gram23_left : Option (Grid 12) := box23830_3_gram23_leftRows.map Grid.ofRows
private theorem box23830_3_gram23_left_eq : splitChild? row23830Orientation.signs box23830_3_gram22_left 0 0 0 5 (162140989275806) false = box23830_3_gram23_left := by decide +kernel

private def box23830_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram22_left 0 0 0 5 (162140989275806) true).map Grid.toRows)
private def box23830_3_gram23_right : Option (Grid 12) := box23830_3_gram23_rightRows.map Grid.ofRows
private theorem box23830_3_gram23_right_eq : splitChild? row23830Orientation.signs box23830_3_gram22_left 0 0 0 5 (162140989275806) true = box23830_3_gram23_right := by decide +kernel

private def box23830_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram23_left.bind (run row23830Orientation.signs 25 0x3251213053203210215332515321215021305320321050212150213032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box23830_3_gram24_run0 : Option (Grid 12) := box23830_3_gram24_run0Rows.map Grid.ofRows
private theorem box23830_3_gram24_run0_eq : (box23830_3_gram23_left.bind (run row23830Orientation.signs 25 0x3251213053203210215332515321215021305320321050212150213032105021215021303210502121502130321050212150)) = box23830_3_gram24_run0 := by decide +kernel

private theorem box23830_3_gram24_run : box23830_3_gram23_left.bind (run row23830Orientation.signs 25 0x3251213053203210215332515321215021305320321050212150213032105021215021303210502121502130321050212150) = box23830_3_gram24_run0 :=
  box23830_3_gram24_run0_eq

def box23830_3_gram24 : Tree 12 := .close 25 0x3251213053203210215332515321215021305320321050212150213032105021215021303210502121502130321050212150
private theorem box23830_3_gram24_checked : box23830_3_gram24.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram23_left = true :=
  Tree.checkToFrom_close_eq box23830_3_gram24_run (by decide +kernel)

private theorem box23830_3_gram25_run : box23830_3_gram23_right.bind (run row23830Orientation.signs 0 0x0) = box23830_3_gram23_right :=
  run_from_zero row23830Orientation.signs 0 box23830_3_gram23_right

private def box23830_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram23_right 0 0 1 11 (134601616162643) false).map Grid.toRows)
private def box23830_3_gram25_left : Option (Grid 12) := box23830_3_gram25_leftRows.map Grid.ofRows
private theorem box23830_3_gram25_left_eq : splitChild? row23830Orientation.signs box23830_3_gram23_right 0 0 1 11 (134601616162643) false = box23830_3_gram25_left := by decide +kernel

private def box23830_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram23_right 0 0 1 11 (134601616162643) true).map Grid.toRows)
private def box23830_3_gram25_right : Option (Grid 12) := box23830_3_gram25_rightRows.map Grid.ofRows
private theorem box23830_3_gram25_right_eq : splitChild? row23830Orientation.signs box23830_3_gram23_right 0 0 1 11 (134601616162643) true = box23830_3_gram25_right := by decide +kernel

private def box23830_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram25_left.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_3_gram26_run0 : Option (Grid 12) := box23830_3_gram26_run0Rows.map Grid.ofRows
private theorem box23830_3_gram26_run0_eq : (box23830_3_gram25_left.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_3_gram26_run0 := by decide +kernel

private theorem box23830_3_gram26_run : box23830_3_gram25_left.bind (run row23830Orientation.signs 1 0x54b1) = box23830_3_gram26_run0 :=
  box23830_3_gram26_run0_eq

private def box23830_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram26_run0 0 0 0 5 (183703308021025) false).map Grid.toRows)
private def box23830_3_gram26_left : Option (Grid 12) := box23830_3_gram26_leftRows.map Grid.ofRows
private theorem box23830_3_gram26_left_eq : splitChild? row23830Orientation.signs box23830_3_gram26_run0 0 0 0 5 (183703308021025) false = box23830_3_gram26_left := by decide +kernel

private def box23830_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram26_run0 0 0 0 5 (183703308021025) true).map Grid.toRows)
private def box23830_3_gram26_right : Option (Grid 12) := box23830_3_gram26_rightRows.map Grid.ofRows
private theorem box23830_3_gram26_right_eq : splitChild? row23830Orientation.signs box23830_3_gram26_run0 0 0 0 5 (183703308021025) true = box23830_3_gram26_right := by decide +kernel

private def box23830_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram26_left.bind (run row23830Orientation.signs 17 0x738575326490619021303210738594b064b091b061b0b6904390b051405121505310))).map Grid.toRows)
private def box23830_3_gram27_run0 : Option (Grid 12) := box23830_3_gram27_run0Rows.map Grid.ofRows
private theorem box23830_3_gram27_run0_eq : (box23830_3_gram26_left.bind (run row23830Orientation.signs 17 0x738575326490619021303210738594b064b091b061b0b6904390b051405121505310)) = box23830_3_gram27_run0 := by decide +kernel

private theorem box23830_3_gram27_run : box23830_3_gram26_left.bind (run row23830Orientation.signs 17 0x738575326490619021303210738594b064b091b061b0b6904390b051405121505310) = box23830_3_gram27_run0 :=
  box23830_3_gram27_run0_eq

private def box23830_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram27_run0 0 0 1 11 (122824281062043) false).map Grid.toRows)
private def box23830_3_gram27_left : Option (Grid 12) := box23830_3_gram27_leftRows.map Grid.ofRows
private theorem box23830_3_gram27_left_eq : splitChild? row23830Orientation.signs box23830_3_gram27_run0 0 0 1 11 (122824281062043) false = box23830_3_gram27_left := by decide +kernel

private def box23830_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram27_run0 0 0 1 11 (122824281062043) true).map Grid.toRows)
private def box23830_3_gram27_right : Option (Grid 12) := box23830_3_gram27_rightRows.map Grid.ofRows
private theorem box23830_3_gram27_right_eq : splitChild? row23830Orientation.signs box23830_3_gram27_run0 0 0 1 11 (122824281062043) true = box23830_3_gram27_right := by decide +kernel

private def box23830_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram27_left.bind (run row23830Orientation.signs 28 0x60a4a072a091a04164b0a940a27676a4a194a964a1647453a072405194b064b091b061b0b690a276738576a474537053753254b1b0513210))).map Grid.toRows)
private def box23830_3_gram28_run0 : Option (Grid 12) := box23830_3_gram28_run0Rows.map Grid.ofRows
private theorem box23830_3_gram28_run0_eq : (box23830_3_gram27_left.bind (run row23830Orientation.signs 28 0x60a4a072a091a04164b0a940a27676a4a194a964a1647453a072405194b064b091b061b0b690a276738576a474537053753254b1b0513210)) = box23830_3_gram28_run0 := by decide +kernel

private theorem box23830_3_gram28_run : box23830_3_gram27_left.bind (run row23830Orientation.signs 28 0x60a4a072a091a04164b0a940a27676a4a194a964a1647453a072405194b064b091b061b0b690a276738576a474537053753254b1b0513210) = box23830_3_gram28_run0 :=
  box23830_3_gram28_run0_eq

def box23830_3_gram28 : Tree 12 := .close 28 0x60a4a072a091a04164b0a940a27676a4a194a964a1647453a072405194b064b091b061b0b690a276738576a474537053753254b1b0513210
private theorem box23830_3_gram28_checked : box23830_3_gram28.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram27_left = true :=
  Tree.checkToFrom_close_eq box23830_3_gram28_run (by decide +kernel)

private def box23830_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram27_right.bind (run row23830Orientation.signs 15 0x60a4a072a091a961a041a27676a4a1647453705364b091b061b054b1b051))).map Grid.toRows)
private def box23830_3_gram29_run0 : Option (Grid 12) := box23830_3_gram29_run0Rows.map Grid.ofRows
private theorem box23830_3_gram29_run0_eq : (box23830_3_gram27_right.bind (run row23830Orientation.signs 15 0x60a4a072a091a961a041a27676a4a1647453705364b091b061b054b1b051)) = box23830_3_gram29_run0 := by decide +kernel

private theorem box23830_3_gram29_run : box23830_3_gram27_right.bind (run row23830Orientation.signs 15 0x60a4a072a091a961a041a27676a4a1647453705364b091b061b054b1b051) = box23830_3_gram29_run0 :=
  box23830_3_gram29_run0_eq

def box23830_3_gram29 : Tree 12 := .close 15 0x60a4a072a091a961a041a27676a4a1647453705364b091b061b054b1b051
private theorem box23830_3_gram29_checked : box23830_3_gram29.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram27_right = true :=
  Tree.checkToFrom_close_eq box23830_3_gram29_run (by decide +kernel)

def box23830_3_gram27 : Tree 12 := .split 17 0x738575326490619021303210738594b064b091b061b0b6904390b051405121505310 1 11 (122824281062043) box23830_3_gram28 box23830_3_gram29
private theorem box23830_3_gram27_checked : box23830_3_gram27.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram26_left = true :=
  Tree.checkToFrom_split_eq box23830_3_gram27_run box23830_3_gram27_left_eq box23830_3_gram27_right_eq box23830_3_gram28_checked box23830_3_gram29_checked

private def box23830_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram26_right.bind (run row23830Orientation.signs 7 0x7053703232107385215321505310))).map Grid.toRows)
private def box23830_3_gram30_run0 : Option (Grid 12) := box23830_3_gram30_run0Rows.map Grid.ofRows
private theorem box23830_3_gram30_run0_eq : (box23830_3_gram26_right.bind (run row23830Orientation.signs 7 0x7053703232107385215321505310)) = box23830_3_gram30_run0 := by decide +kernel

private theorem box23830_3_gram30_run : box23830_3_gram26_right.bind (run row23830Orientation.signs 7 0x7053703232107385215321505310) = box23830_3_gram30_run0 :=
  box23830_3_gram30_run0_eq

private def box23830_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram30_run0 0 0 1 11 (122824281062043) false).map Grid.toRows)
private def box23830_3_gram30_left : Option (Grid 12) := box23830_3_gram30_leftRows.map Grid.ofRows
private theorem box23830_3_gram30_left_eq : splitChild? row23830Orientation.signs box23830_3_gram30_run0 0 0 1 11 (122824281062043) false = box23830_3_gram30_left := by decide +kernel

private def box23830_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram30_run0 0 0 1 11 (122824281062043) true).map Grid.toRows)
private def box23830_3_gram30_right : Option (Grid 12) := box23830_3_gram30_rightRows.map Grid.ofRows
private theorem box23830_3_gram30_right_eq : splitChild? row23830Orientation.signs box23830_3_gram30_run0 0 0 1 11 (122824281062043) true = box23830_3_gram30_right := by decide +kernel

private def box23830_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram30_left.bind (run row23830Orientation.signs 14 0x94a6a940a072a041a27676a494b064b0745343514051b69054b1b051))).map Grid.toRows)
private def box23830_3_gram31_run0 : Option (Grid 12) := box23830_3_gram31_run0Rows.map Grid.ofRows
private theorem box23830_3_gram31_run0_eq : (box23830_3_gram30_left.bind (run row23830Orientation.signs 14 0x94a6a940a072a041a27676a494b064b0745343514051b69054b1b051)) = box23830_3_gram31_run0 := by decide +kernel

private theorem box23830_3_gram31_run : box23830_3_gram30_left.bind (run row23830Orientation.signs 14 0x94a6a940a072a041a27676a494b064b0745343514051b69054b1b051) = box23830_3_gram31_run0 :=
  box23830_3_gram31_run0_eq

def box23830_3_gram31 : Tree 12 := .close 14 0x94a6a940a072a041a27676a494b064b0745343514051b69054b1b051
private theorem box23830_3_gram31_checked : box23830_3_gram31.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram30_left = true :=
  Tree.checkToFrom_close_eq box23830_3_gram31_run (by decide +kernel)

private def box23830_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram30_right.bind (run row23830Orientation.signs 14 0x94a6a940a072a27676a4a04194b064b0745343514051b69054b1b051))).map Grid.toRows)
private def box23830_3_gram32_run0 : Option (Grid 12) := box23830_3_gram32_run0Rows.map Grid.ofRows
private theorem box23830_3_gram32_run0_eq : (box23830_3_gram30_right.bind (run row23830Orientation.signs 14 0x94a6a940a072a27676a4a04194b064b0745343514051b69054b1b051)) = box23830_3_gram32_run0 := by decide +kernel

private theorem box23830_3_gram32_run : box23830_3_gram30_right.bind (run row23830Orientation.signs 14 0x94a6a940a072a27676a4a04194b064b0745343514051b69054b1b051) = box23830_3_gram32_run0 :=
  box23830_3_gram32_run0_eq

def box23830_3_gram32 : Tree 12 := .close 14 0x94a6a940a072a27676a4a04194b064b0745343514051b69054b1b051
private theorem box23830_3_gram32_checked : box23830_3_gram32.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram30_right = true :=
  Tree.checkToFrom_close_eq box23830_3_gram32_run (by decide +kernel)

def box23830_3_gram30 : Tree 12 := .split 7 0x7053703232107385215321505310 1 11 (122824281062043) box23830_3_gram31 box23830_3_gram32
private theorem box23830_3_gram30_checked : box23830_3_gram30.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram26_right = true :=
  Tree.checkToFrom_split_eq box23830_3_gram30_run box23830_3_gram30_left_eq box23830_3_gram30_right_eq box23830_3_gram31_checked box23830_3_gram32_checked

def box23830_3_gram26 : Tree 12 := .split 1 0x54b1 0 5 (183703308021025) box23830_3_gram27 box23830_3_gram30
private theorem box23830_3_gram26_checked : box23830_3_gram26.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram25_left = true :=
  Tree.checkToFrom_split_eq box23830_3_gram26_run box23830_3_gram26_left_eq box23830_3_gram26_right_eq box23830_3_gram27_checked box23830_3_gram30_checked

private def box23830_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram25_right.bind (run row23830Orientation.signs 2 0x954154b1))).map Grid.toRows)
private def box23830_3_gram33_run0 : Option (Grid 12) := box23830_3_gram33_run0Rows.map Grid.ofRows
private theorem box23830_3_gram33_run0_eq : (box23830_3_gram25_right.bind (run row23830Orientation.signs 2 0x954154b1)) = box23830_3_gram33_run0 := by decide +kernel

private theorem box23830_3_gram33_run : box23830_3_gram25_right.bind (run row23830Orientation.signs 2 0x954154b1) = box23830_3_gram33_run0 :=
  box23830_3_gram33_run0_eq

private def box23830_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram33_run0 0 0 0 5 (183703308021025) false).map Grid.toRows)
private def box23830_3_gram33_left : Option (Grid 12) := box23830_3_gram33_leftRows.map Grid.ofRows
private theorem box23830_3_gram33_left_eq : splitChild? row23830Orientation.signs box23830_3_gram33_run0 0 0 0 5 (183703308021025) false = box23830_3_gram33_left := by decide +kernel

private def box23830_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram33_run0 0 0 0 5 (183703308021025) true).map Grid.toRows)
private def box23830_3_gram33_right : Option (Grid 12) := box23830_3_gram33_rightRows.map Grid.ofRows
private theorem box23830_3_gram33_right_eq : splitChild? row23830Orientation.signs box23830_3_gram33_run0 0 0 0 5 (183703308021025) true = box23830_3_gram33_right := by decide +kernel

private def box23830_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram33_left.bind (run row23830Orientation.signs 32 0x431040a660a4a072a091a961a04164b0b6906190a276768576a4a16486937453705360b2753286917691439164b063b061b0b69061906540321065b997b891b57385718598b38693b2537153215360b2b732753264b063b0b690b39095402130712032107385b253b3514351b0514051325021505310))).map Grid.toRows)
private def box23830_3_gram34_run0 : Option (Grid 12) := box23830_3_gram34_run0Rows.map Grid.ofRows
private theorem box23830_3_gram34_run0_eq : (box23830_3_gram33_left.bind (run row23830Orientation.signs 32 0x431040a660a4a072a091a961a04164b0b6906190a276768576a4a16486937453705360b2753286917691439164b063b061b0b69061906540321065b997b891b57385718598b38693b2537153215360b2b732753264b063b0b690b39095402130712032107385b253b3514351b0514051325021505310)) = box23830_3_gram34_run0 := by decide +kernel

private def box23830_3_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram34_run0.bind (run row23830Orientation.signs 27 0x431040a660a4a072a091a961a04164b0b6906190a276768576a4a16486937453705360b2753286917691439164b063b061b0b6906190))).map Grid.toRows)
private def box23830_3_gram34_run32 : Option (Grid 12) := box23830_3_gram34_run32Rows.map Grid.ofRows
private theorem box23830_3_gram34_run32_eq : (box23830_3_gram34_run0.bind (run row23830Orientation.signs 27 0x431040a660a4a072a091a961a04164b0b6906190a276768576a4a16486937453705360b2753286917691439164b063b061b0b6906190)) = box23830_3_gram34_run32 := by decide +kernel

private theorem box23830_3_gram34_run : box23830_3_gram33_left.bind (run row23830Orientation.signs 59 0x431040a660a4a072a091a961a04164b0b6906190a276768576a4a16486937453705360b2753286917691439164b063b061b0b69061906540321065b997b891b57385718598b38693b2537153215360b2b732753264b063b0b690b39095402130712032107385b253b3514351b0514051325021505310) = box23830_3_gram34_run32 :=
  run_from_eq row23830Orientation.signs 32 27 0x431040a660a4a072a091a961a04164b0b6906190a276768576a4a16486937453705360b2753286917691439164b063b061b0b69061906540321065b997b891b57385718598b38693b2537153215360b2b732753264b063b0b690b39095402130712032107385b253b3514351b0514051325021505310 box23830_3_gram34_run0_eq (box23830_3_gram34_run32_eq)

def box23830_3_gram34 : Tree 12 := .close 59 0x431040a660a4a072a091a961a04164b0b6906190a276768576a4a16486937453705360b2753286917691439164b063b061b0b69061906540321065b997b891b57385718598b38693b2537153215360b2b732753264b063b0b690b39095402130712032107385b253b3514351b0514051325021505310
private theorem box23830_3_gram34_checked : box23830_3_gram34.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram33_left = true :=
  Tree.checkToFrom_close_eq box23830_3_gram34_run (by decide +kernel)

private def box23830_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram33_right.bind (run row23830Orientation.signs 13 0x3210b690215360b2b690b25332107385b351b051405121505310))).map Grid.toRows)
private def box23830_3_gram35_run0 : Option (Grid 12) := box23830_3_gram35_run0Rows.map Grid.ofRows
private theorem box23830_3_gram35_run0_eq : (box23830_3_gram33_right.bind (run row23830Orientation.signs 13 0x3210b690215360b2b690b25332107385b351b051405121505310)) = box23830_3_gram35_run0 := by decide +kernel

private theorem box23830_3_gram35_run : box23830_3_gram33_right.bind (run row23830Orientation.signs 13 0x3210b690215360b2b690b25332107385b351b051405121505310) = box23830_3_gram35_run0 :=
  box23830_3_gram35_run0_eq

private def box23830_3_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram35_run0 0 0 1 11 (146378951263243) false).map Grid.toRows)
private def box23830_3_gram35_left : Option (Grid 12) := box23830_3_gram35_leftRows.map Grid.ofRows
private theorem box23830_3_gram35_left_eq : splitChild? row23830Orientation.signs box23830_3_gram35_run0 0 0 1 11 (146378951263243) false = box23830_3_gram35_left := by decide +kernel

private def box23830_3_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_3_gram35_run0 0 0 1 11 (146378951263243) true).map Grid.toRows)
private def box23830_3_gram35_right : Option (Grid 12) := box23830_3_gram35_rightRows.map Grid.ofRows
private theorem box23830_3_gram35_right_eq : splitChild? row23830Orientation.signs box23830_3_gram35_run0 0 0 1 11 (146378951263243) true = box23830_3_gram35_right := by decide +kernel

private def box23830_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram35_left.bind (run row23830Orientation.signs 32 0x42a6a296a27676a4764264b0b690a9409240742042a6a27676a460b2a07294b064b0b690742042a6a27676a470947453425360b24351405194b064b0b69097b898b3b25360b2b73254b1b351b051))).map Grid.toRows)
private def box23830_3_gram36_run0 : Option (Grid 12) := box23830_3_gram36_run0Rows.map Grid.ofRows
private theorem box23830_3_gram36_run0_eq : (box23830_3_gram35_left.bind (run row23830Orientation.signs 32 0x42a6a296a27676a4764264b0b690a9409240742042a6a27676a460b2a07294b064b0b690742042a6a27676a470947453425360b24351405194b064b0b69097b898b3b25360b2b73254b1b351b051)) = box23830_3_gram36_run0 := by decide +kernel

private def box23830_3_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram36_run0.bind (run row23830Orientation.signs 7 0x42a6a296a27676a4764264b0b690))).map Grid.toRows)
private def box23830_3_gram36_run32 : Option (Grid 12) := box23830_3_gram36_run32Rows.map Grid.ofRows
private theorem box23830_3_gram36_run32_eq : (box23830_3_gram36_run0.bind (run row23830Orientation.signs 7 0x42a6a296a27676a4764264b0b690)) = box23830_3_gram36_run32 := by decide +kernel

private theorem box23830_3_gram36_run : box23830_3_gram35_left.bind (run row23830Orientation.signs 39 0x42a6a296a27676a4764264b0b690a9409240742042a6a27676a460b2a07294b064b0b690742042a6a27676a470947453425360b24351405194b064b0b69097b898b3b25360b2b73254b1b351b051) = box23830_3_gram36_run32 :=
  run_from_eq row23830Orientation.signs 32 7 0x42a6a296a27676a4764264b0b690a9409240742042a6a27676a460b2a07294b064b0b690742042a6a27676a470947453425360b24351405194b064b0b69097b898b3b25360b2b73254b1b351b051 box23830_3_gram36_run0_eq (box23830_3_gram36_run32_eq)

def box23830_3_gram36 : Tree 12 := .close 39 0x42a6a296a27676a4764264b0b690a9409240742042a6a27676a460b2a07294b064b0b690742042a6a27676a470947453425360b24351405194b064b0b69097b898b3b25360b2b73254b1b351b051
private theorem box23830_3_gram36_checked : box23830_3_gram36.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram35_left = true :=
  Tree.checkToFrom_close_eq box23830_3_gram36_run (by decide +kernel)

private def box23830_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram35_right.bind (run row23830Orientation.signs 27 0x542042a774a6a27676a464b0b6907690749097b870949754745360b2b73243514051954194b0954097b898b3b753b25354b1b351b051))).map Grid.toRows)
private def box23830_3_gram37_run0 : Option (Grid 12) := box23830_3_gram37_run0Rows.map Grid.ofRows
private theorem box23830_3_gram37_run0_eq : (box23830_3_gram35_right.bind (run row23830Orientation.signs 27 0x542042a774a6a27676a464b0b6907690749097b870949754745360b2b73243514051954194b0954097b898b3b753b25354b1b351b051)) = box23830_3_gram37_run0 := by decide +kernel

private theorem box23830_3_gram37_run : box23830_3_gram35_right.bind (run row23830Orientation.signs 27 0x542042a774a6a27676a464b0b6907690749097b870949754745360b2b73243514051954194b0954097b898b3b753b25354b1b351b051) = box23830_3_gram37_run0 :=
  box23830_3_gram37_run0_eq

def box23830_3_gram37 : Tree 12 := .close 27 0x542042a774a6a27676a464b0b6907690749097b870949754745360b2b73243514051954194b0954097b898b3b753b25354b1b351b051
private theorem box23830_3_gram37_checked : box23830_3_gram37.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram35_right = true :=
  Tree.checkToFrom_close_eq box23830_3_gram37_run (by decide +kernel)

def box23830_3_gram35 : Tree 12 := .split 13 0x3210b690215360b2b690b25332107385b351b051405121505310 1 11 (146378951263243) box23830_3_gram36 box23830_3_gram37
private theorem box23830_3_gram35_checked : box23830_3_gram35.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram33_right = true :=
  Tree.checkToFrom_split_eq box23830_3_gram35_run box23830_3_gram35_left_eq box23830_3_gram35_right_eq box23830_3_gram36_checked box23830_3_gram37_checked

def box23830_3_gram33 : Tree 12 := .split 2 0x954154b1 0 5 (183703308021025) box23830_3_gram34 box23830_3_gram35
private theorem box23830_3_gram33_checked : box23830_3_gram33.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram25_right = true :=
  Tree.checkToFrom_split_eq box23830_3_gram33_run box23830_3_gram33_left_eq box23830_3_gram33_right_eq box23830_3_gram34_checked box23830_3_gram35_checked

def box23830_3_gram25 : Tree 12 := .split 0 0x0 1 11 (134601616162643) box23830_3_gram26 box23830_3_gram33
private theorem box23830_3_gram25_checked : box23830_3_gram25.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram23_right = true :=
  Tree.checkToFrom_split_eq box23830_3_gram25_run box23830_3_gram25_left_eq box23830_3_gram25_right_eq box23830_3_gram26_checked box23830_3_gram33_checked

def box23830_3_gram23 : Tree 12 := .split 0 0x0 0 5 (162140989275806) box23830_3_gram24 box23830_3_gram25
private theorem box23830_3_gram23_checked : box23830_3_gram23.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram22_left = true :=
  Tree.checkToFrom_split_eq box23830_3_gram23_run box23830_3_gram23_left_eq box23830_3_gram23_right_eq box23830_3_gram24_checked box23830_3_gram25_checked

private def box23830_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_3_gram22_right.bind (run row23830Orientation.signs 3 0xb031b39898b1))).map Grid.toRows)
private def box23830_3_gram38_run0 : Option (Grid 12) := box23830_3_gram38_run0Rows.map Grid.ofRows
private theorem box23830_3_gram38_run0_eq : (box23830_3_gram22_right.bind (run row23830Orientation.signs 3 0xb031b39898b1)) = box23830_3_gram38_run0 := by decide +kernel

private theorem box23830_3_gram38_run : box23830_3_gram22_right.bind (run row23830Orientation.signs 3 0xb031b39898b1) = box23830_3_gram38_run0 :=
  box23830_3_gram38_run0_eq

def box23830_3_gram38 : Tree 12 := .close 3 0xb031b39898b1
private theorem box23830_3_gram38_checked : box23830_3_gram38.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram22_right = true :=
  Tree.checkToFrom_close_eq box23830_3_gram38_run (by decide +kernel)

def box23830_3_gram22 : Tree 12 := .split 16 0x5021213032102153213032102153425121303210215321303210215321303210 1 11 (158156286363844) box23830_3_gram23 box23830_3_gram38
theorem box23830_3_gram22_checked : box23830_3_gram22.checkToFrom row23830Orientation.signs (fun _ => false) box23830_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box23830_3_gram22_run box23830_3_gram22_left_eq box23830_3_gram22_right_eq box23830_3_gram23_checked box23830_3_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

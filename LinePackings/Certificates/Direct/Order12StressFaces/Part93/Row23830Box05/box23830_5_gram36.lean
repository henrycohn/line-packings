module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box05.Bounds

/-! # Gram checks for row 23830 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram0_right.bind (run row23830Orientation.signs 10 0x5021213032102153213032102153213032102153))).map Grid.toRows)
private def box23830_5_gram36_run0 : Option (Grid 12) := box23830_5_gram36_run0Rows.map Grid.ofRows
private theorem box23830_5_gram36_run0_eq : (box23830_5_gram0_right.bind (run row23830Orientation.signs 10 0x5021213032102153213032102153213032102153)) = box23830_5_gram36_run0 := by decide +kernel

private theorem box23830_5_gram36_run : box23830_5_gram0_right.bind (run row23830Orientation.signs 10 0x5021213032102153213032102153213032102153) = box23830_5_gram36_run0 :=
  box23830_5_gram36_run0_eq

private def box23830_5_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram36_run0 0 0 1 11 (159249262494504) false).map Grid.toRows)
private def box23830_5_gram36_left : Option (Grid 12) := box23830_5_gram36_leftRows.map Grid.ofRows
private theorem box23830_5_gram36_left_eq : splitChild? row23830Orientation.signs box23830_5_gram36_run0 0 0 1 11 (159249262494504) false = box23830_5_gram36_left := by decide +kernel

private def box23830_5_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram36_run0 0 0 1 11 (159249262494504) true).map Grid.toRows)
private def box23830_5_gram36_right : Option (Grid 12) := box23830_5_gram36_rightRows.map Grid.ofRows
private theorem box23830_5_gram36_right_eq : splitChild? row23830Orientation.signs box23830_5_gram36_run0 0 0 1 11 (159249262494504) true = box23830_5_gram36_right := by decide +kernel

private theorem box23830_5_gram37_run : box23830_5_gram36_left.bind (run row23830Orientation.signs 0 0x0) = box23830_5_gram36_left :=
  run_from_zero row23830Orientation.signs 0 box23830_5_gram36_left

private def box23830_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram36_left 0 0 0 5 (162939057227888) false).map Grid.toRows)
private def box23830_5_gram37_left : Option (Grid 12) := box23830_5_gram37_leftRows.map Grid.ofRows
private theorem box23830_5_gram37_left_eq : splitChild? row23830Orientation.signs box23830_5_gram36_left 0 0 0 5 (162939057227888) false = box23830_5_gram37_left := by decide +kernel

private def box23830_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram36_left 0 0 0 5 (162939057227888) true).map Grid.toRows)
private def box23830_5_gram37_right : Option (Grid 12) := box23830_5_gram37_rightRows.map Grid.ofRows
private theorem box23830_5_gram37_right_eq : splitChild? row23830Orientation.signs box23830_5_gram36_left 0 0 0 5 (162939057227888) true = box23830_5_gram37_right := by decide +kernel

private def box23830_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram37_left.bind (run row23830Orientation.signs 23 0x50212130215332515321213053203210215321305320531032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box23830_5_gram38_run0 : Option (Grid 12) := box23830_5_gram38_run0Rows.map Grid.ofRows
private theorem box23830_5_gram38_run0_eq : (box23830_5_gram37_left.bind (run row23830Orientation.signs 23 0x50212130215332515321213053203210215321305320531032105021215021303210502121502130321050212150)) = box23830_5_gram38_run0 := by decide +kernel

private theorem box23830_5_gram38_run : box23830_5_gram37_left.bind (run row23830Orientation.signs 23 0x50212130215332515321213053203210215321305320531032105021215021303210502121502130321050212150) = box23830_5_gram38_run0 :=
  box23830_5_gram38_run0_eq

def box23830_5_gram38 : Tree 12 := .close 23 0x50212130215332515321213053203210215321305320531032105021215021303210502121502130321050212150
private theorem box23830_5_gram38_checked : box23830_5_gram38.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram37_left = true :=
  Tree.checkToFrom_close_eq box23830_5_gram38_run (by decide +kernel)

private theorem box23830_5_gram39_run : box23830_5_gram37_right.bind (run row23830Orientation.signs 0 0x0) = box23830_5_gram37_right :=
  run_from_zero row23830Orientation.signs 0 box23830_5_gram37_right

private def box23830_5_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram37_right 0 0 1 11 (135871644451701) false).map Grid.toRows)
private def box23830_5_gram39_left : Option (Grid 12) := box23830_5_gram39_leftRows.map Grid.ofRows
private theorem box23830_5_gram39_left_eq : splitChild? row23830Orientation.signs box23830_5_gram37_right 0 0 1 11 (135871644451701) false = box23830_5_gram39_left := by decide +kernel

private def box23830_5_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram37_right 0 0 1 11 (135871644451701) true).map Grid.toRows)
private def box23830_5_gram39_right : Option (Grid 12) := box23830_5_gram39_rightRows.map Grid.ofRows
private theorem box23830_5_gram39_right_eq : splitChild? row23830Orientation.signs box23830_5_gram37_right 0 0 1 11 (135871644451701) true = box23830_5_gram39_right := by decide +kernel

private def box23830_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram39_left.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_5_gram40_run0 : Option (Grid 12) := box23830_5_gram40_run0Rows.map Grid.ofRows
private theorem box23830_5_gram40_run0_eq : (box23830_5_gram39_left.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_5_gram40_run0 := by decide +kernel

private theorem box23830_5_gram40_run : box23830_5_gram39_left.bind (run row23830Orientation.signs 1 0x54b1) = box23830_5_gram40_run0 :=
  box23830_5_gram40_run0_eq

private def box23830_5_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram40_run0 0 0 0 5 (184471777903999) false).map Grid.toRows)
private def box23830_5_gram40_left : Option (Grid 12) := box23830_5_gram40_leftRows.map Grid.ofRows
private theorem box23830_5_gram40_left_eq : splitChild? row23830Orientation.signs box23830_5_gram40_run0 0 0 0 5 (184471777903999) false = box23830_5_gram40_left := by decide +kernel

private def box23830_5_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram40_run0 0 0 0 5 (184471777903999) true).map Grid.toRows)
private def box23830_5_gram40_right : Option (Grid 12) := box23830_5_gram40_rightRows.map Grid.ofRows
private theorem box23830_5_gram40_right_eq : splitChild? row23830Orientation.signs box23830_5_gram40_run0 0 0 0 5 (184471777903999) true = box23830_5_gram40_right := by decide +kernel

private def box23830_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram40_left.bind (run row23830Orientation.signs 16 0x213032107385753273857532b69043902130321073857032b051405121505310))).map Grid.toRows)
private def box23830_5_gram41_run0 : Option (Grid 12) := box23830_5_gram41_run0Rows.map Grid.ofRows
private theorem box23830_5_gram41_run0_eq : (box23830_5_gram40_left.bind (run row23830Orientation.signs 16 0x213032107385753273857532b69043902130321073857032b051405121505310)) = box23830_5_gram41_run0 := by decide +kernel

private theorem box23830_5_gram41_run : box23830_5_gram40_left.bind (run row23830Orientation.signs 16 0x213032107385753273857532b69043902130321073857032b051405121505310) = box23830_5_gram41_run0 :=
  box23830_5_gram41_run0_eq

private def box23830_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram41_run0 0 0 1 11 (124182835430299) false).map Grid.toRows)
private def box23830_5_gram41_left : Option (Grid 12) := box23830_5_gram41_leftRows.map Grid.ofRows
private theorem box23830_5_gram41_left_eq : splitChild? row23830Orientation.signs box23830_5_gram41_run0 0 0 1 11 (124182835430299) false = box23830_5_gram41_left := by decide +kernel

private def box23830_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram41_run0 0 0 1 11 (124182835430299) true).map Grid.toRows)
private def box23830_5_gram41_right : Option (Grid 12) := box23830_5_gram41_rightRows.map Grid.ofRows
private theorem box23830_5_gram41_right_eq : splitChild? row23830Orientation.signs box23830_5_gram41_run0 0 0 1 11 (124182835430299) true = box23830_5_gram41_right := by decide +kernel

private def box23830_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram41_left.bind (run row23830Orientation.signs 21 0xb0a6a0b4ba60ba40a072a041a27676a4a16464b061907420425370534351405191b061b0b69054b1b051))).map Grid.toRows)
private def box23830_5_gram42_run0 : Option (Grid 12) := box23830_5_gram42_run0Rows.map Grid.ofRows
private theorem box23830_5_gram42_run0_eq : (box23830_5_gram41_left.bind (run row23830Orientation.signs 21 0xb0a6a0b4ba60ba40a072a041a27676a4a16464b061907420425370534351405191b061b0b69054b1b051)) = box23830_5_gram42_run0 := by decide +kernel

private theorem box23830_5_gram42_run : box23830_5_gram41_left.bind (run row23830Orientation.signs 21 0xb0a6a0b4ba60ba40a072a041a27676a4a16464b061907420425370534351405191b061b0b69054b1b051) = box23830_5_gram42_run0 :=
  box23830_5_gram42_run0_eq

def box23830_5_gram42 : Tree 12 := .close 21 0xb0a6a0b4ba60ba40a072a041a27676a4a16464b061907420425370534351405191b061b0b69054b1b051
private theorem box23830_5_gram42_checked : box23830_5_gram42.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram41_left = true :=
  Tree.checkToFrom_close_eq box23830_5_gram42_run (by decide +kernel)

private def box23830_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram41_right.bind (run row23830Orientation.signs 32 0x60a4a072a2b1a091ba60ba40a164a072a091a961a04164b06190a27676a4ba94a194a1647453b253705375324351405194b064b091b061b0b690b3906190b3107385753254b1b251b05191b061b021303210))).map Grid.toRows)
private def box23830_5_gram43_run0 : Option (Grid 12) := box23830_5_gram43_run0Rows.map Grid.ofRows
private theorem box23830_5_gram43_run0_eq : (box23830_5_gram41_right.bind (run row23830Orientation.signs 32 0x60a4a072a2b1a091ba60ba40a164a072a091a961a04164b06190a27676a4ba94a194a1647453b253705375324351405194b064b091b061b0b690b3906190b3107385753254b1b251b05191b061b021303210)) = box23830_5_gram43_run0 := by decide +kernel

private def box23830_5_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram43_run0.bind (run row23830Orientation.signs 9 0x60a4a072a2b1a091ba60ba40a164a072a091))).map Grid.toRows)
private def box23830_5_gram43_run32 : Option (Grid 12) := box23830_5_gram43_run32Rows.map Grid.ofRows
private theorem box23830_5_gram43_run32_eq : (box23830_5_gram43_run0.bind (run row23830Orientation.signs 9 0x60a4a072a2b1a091ba60ba40a164a072a091)) = box23830_5_gram43_run32 := by decide +kernel

private theorem box23830_5_gram43_run : box23830_5_gram41_right.bind (run row23830Orientation.signs 41 0x60a4a072a2b1a091ba60ba40a164a072a091a961a04164b06190a27676a4ba94a194a1647453b253705375324351405194b064b091b061b0b690b3906190b3107385753254b1b251b05191b061b021303210) = box23830_5_gram43_run32 :=
  run_from_eq row23830Orientation.signs 32 9 0x60a4a072a2b1a091ba60ba40a164a072a091a961a04164b06190a27676a4ba94a194a1647453b253705375324351405194b064b091b061b0b690b3906190b3107385753254b1b251b05191b061b021303210 box23830_5_gram43_run0_eq (box23830_5_gram43_run32_eq)

def box23830_5_gram43 : Tree 12 := .close 41 0x60a4a072a2b1a091ba60ba40a164a072a091a961a04164b06190a27676a4ba94a194a1647453b253705375324351405194b064b091b061b0b690b3906190b3107385753254b1b251b05191b061b021303210
private theorem box23830_5_gram43_checked : box23830_5_gram43.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram41_right = true :=
  Tree.checkToFrom_close_eq box23830_5_gram43_run (by decide +kernel)

def box23830_5_gram41 : Tree 12 := .split 16 0x213032107385753273857532b69043902130321073857032b051405121505310 1 11 (124182835430299) box23830_5_gram42 box23830_5_gram43
private theorem box23830_5_gram41_checked : box23830_5_gram41.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram40_left = true :=
  Tree.checkToFrom_split_eq box23830_5_gram41_run box23830_5_gram41_left_eq box23830_5_gram41_right_eq box23830_5_gram42_checked box23830_5_gram43_checked

private def box23830_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram40_right.bind (run row23830Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box23830_5_gram44_run0 : Option (Grid 12) := box23830_5_gram44_run0Rows.map Grid.ofRows
private theorem box23830_5_gram44_run0_eq : (box23830_5_gram40_right.bind (run row23830Orientation.signs 2 0x73855310)) = box23830_5_gram44_run0 := by decide +kernel

private theorem box23830_5_gram44_run : box23830_5_gram40_right.bind (run row23830Orientation.signs 2 0x73855310) = box23830_5_gram44_run0 :=
  box23830_5_gram44_run0_eq

private def box23830_5_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram44_run0 0 0 1 11 (124182835430299) false).map Grid.toRows)
private def box23830_5_gram44_left : Option (Grid 12) := box23830_5_gram44_leftRows.map Grid.ofRows
private theorem box23830_5_gram44_left_eq : splitChild? row23830Orientation.signs box23830_5_gram44_run0 0 0 1 11 (124182835430299) false = box23830_5_gram44_left := by decide +kernel

private def box23830_5_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram44_run0 0 0 1 11 (124182835430299) true).map Grid.toRows)
private def box23830_5_gram44_right : Option (Grid 12) := box23830_5_gram44_rightRows.map Grid.ofRows
private theorem box23830_5_gram44_right_eq : splitChild? row23830Orientation.signs box23830_5_gram44_run0 0 0 1 11 (124182835430299) true = box23830_5_gram44_right := by decide +kernel

private def box23830_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram44_left.bind (run row23830Orientation.signs 4 0x405198b354b1b351))).map Grid.toRows)
private def box23830_5_gram45_run0 : Option (Grid 12) := box23830_5_gram45_run0Rows.map Grid.ofRows
private theorem box23830_5_gram45_run0_eq : (box23830_5_gram44_left.bind (run row23830Orientation.signs 4 0x405198b354b1b351)) = box23830_5_gram45_run0 := by decide +kernel

private theorem box23830_5_gram45_run : box23830_5_gram44_left.bind (run row23830Orientation.signs 4 0x405198b354b1b351) = box23830_5_gram45_run0 :=
  box23830_5_gram45_run0_eq

private def box23830_5_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram45_run0 0 0 0 5 (195238138242054) false).map Grid.toRows)
private def box23830_5_gram45_left : Option (Grid 12) := box23830_5_gram45_leftRows.map Grid.ofRows
private theorem box23830_5_gram45_left_eq : splitChild? row23830Orientation.signs box23830_5_gram45_run0 0 0 0 5 (195238138242054) false = box23830_5_gram45_left := by decide +kernel

private def box23830_5_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram45_run0 0 0 0 5 (195238138242054) true).map Grid.toRows)
private def box23830_5_gram45_right : Option (Grid 12) := box23830_5_gram45_rightRows.map Grid.ofRows
private theorem box23830_5_gram45_right_eq : splitChild? row23830Orientation.signs box23830_5_gram45_run0 0 0 0 5 (195238138242054) true = box23830_5_gram45_right := by decide +kernel

private def box23830_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram45_left.bind (run row23830Orientation.signs 25 0x60a4a072a2b1a0b1a1b0ba60ba40a072a041a27676a4a16464b061b0b6907420425370324351b251b0514051325021505310))).map Grid.toRows)
private def box23830_5_gram46_run0 : Option (Grid 12) := box23830_5_gram46_run0Rows.map Grid.ofRows
private theorem box23830_5_gram46_run0_eq : (box23830_5_gram45_left.bind (run row23830Orientation.signs 25 0x60a4a072a2b1a0b1a1b0ba60ba40a072a041a27676a4a16464b061b0b6907420425370324351b251b0514051325021505310)) = box23830_5_gram46_run0 := by decide +kernel

private theorem box23830_5_gram46_run : box23830_5_gram45_left.bind (run row23830Orientation.signs 25 0x60a4a072a2b1a0b1a1b0ba60ba40a072a041a27676a4a16464b061b0b6907420425370324351b251b0514051325021505310) = box23830_5_gram46_run0 :=
  box23830_5_gram46_run0_eq

def box23830_5_gram46 : Tree 12 := .close 25 0x60a4a072a2b1a0b1a1b0ba60ba40a072a041a27676a4a16464b061b0b6907420425370324351b251b0514051325021505310
private theorem box23830_5_gram46_checked : box23830_5_gram46.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram45_left = true :=
  Tree.checkToFrom_close_eq box23830_5_gram46_run (by decide +kernel)

private def box23830_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram45_right.bind (run row23830Orientation.signs 32 0x42a6a2964253a2b1a1b0ba40a9409240a072a0413210a27676a4ba94a194a16474534253705394b064b061b0b69064909083b25380537032b3514351b251b051325021505310))).map Grid.toRows)
private def box23830_5_gram47_run0 : Option (Grid 12) := box23830_5_gram47_run0Rows.map Grid.ofRows
private theorem box23830_5_gram47_run0_eq : (box23830_5_gram45_right.bind (run row23830Orientation.signs 32 0x42a6a2964253a2b1a1b0ba40a9409240a072a0413210a27676a4ba94a194a16474534253705394b064b061b0b69064909083b25380537032b3514351b251b051325021505310)) = box23830_5_gram47_run0 := by decide +kernel

private def box23830_5_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram47_run0.bind (run row23830Orientation.signs 3 0x42a6a2964253))).map Grid.toRows)
private def box23830_5_gram47_run32 : Option (Grid 12) := box23830_5_gram47_run32Rows.map Grid.ofRows
private theorem box23830_5_gram47_run32_eq : (box23830_5_gram47_run0.bind (run row23830Orientation.signs 3 0x42a6a2964253)) = box23830_5_gram47_run32 := by decide +kernel

private theorem box23830_5_gram47_run : box23830_5_gram45_right.bind (run row23830Orientation.signs 35 0x42a6a2964253a2b1a1b0ba40a9409240a072a0413210a27676a4ba94a194a16474534253705394b064b061b0b69064909083b25380537032b3514351b251b051325021505310) = box23830_5_gram47_run32 :=
  run_from_eq row23830Orientation.signs 32 3 0x42a6a2964253a2b1a1b0ba40a9409240a072a0413210a27676a4ba94a194a16474534253705394b064b061b0b69064909083b25380537032b3514351b251b051325021505310 box23830_5_gram47_run0_eq (box23830_5_gram47_run32_eq)

def box23830_5_gram47 : Tree 12 := .close 35 0x42a6a2964253a2b1a1b0ba40a9409240a072a0413210a27676a4ba94a194a16474534253705394b064b061b0b69064909083b25380537032b3514351b251b051325021505310
private theorem box23830_5_gram47_checked : box23830_5_gram47.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram45_right = true :=
  Tree.checkToFrom_close_eq box23830_5_gram47_run (by decide +kernel)

def box23830_5_gram45 : Tree 12 := .split 4 0x405198b354b1b351 0 5 (195238138242054) box23830_5_gram46 box23830_5_gram47
private theorem box23830_5_gram45_checked : box23830_5_gram45.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram44_left = true :=
  Tree.checkToFrom_split_eq box23830_5_gram45_run box23830_5_gram45_left_eq box23830_5_gram45_right_eq box23830_5_gram46_checked box23830_5_gram47_checked

private def box23830_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram44_right.bind (run row23830Orientation.signs 2 0x98b154b1))).map Grid.toRows)
private def box23830_5_gram48_run0 : Option (Grid 12) := box23830_5_gram48_run0Rows.map Grid.ofRows
private theorem box23830_5_gram48_run0_eq : (box23830_5_gram44_right.bind (run row23830Orientation.signs 2 0x98b154b1)) = box23830_5_gram48_run0 := by decide +kernel

private theorem box23830_5_gram48_run : box23830_5_gram44_right.bind (run row23830Orientation.signs 2 0x98b154b1) = box23830_5_gram48_run0 :=
  box23830_5_gram48_run0_eq

private def box23830_5_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram48_run0 0 0 0 5 (195238138242054) false).map Grid.toRows)
private def box23830_5_gram48_left : Option (Grid 12) := box23830_5_gram48_leftRows.map Grid.ofRows
private theorem box23830_5_gram48_left_eq : splitChild? row23830Orientation.signs box23830_5_gram48_run0 0 0 0 5 (195238138242054) false = box23830_5_gram48_left := by decide +kernel

private def box23830_5_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram48_run0 0 0 0 5 (195238138242054) true).map Grid.toRows)
private def box23830_5_gram48_right : Option (Grid 12) := box23830_5_gram48_rightRows.map Grid.ofRows
private theorem box23830_5_gram48_right_eq : splitChild? row23830Orientation.signs box23830_5_gram48_run0 0 0 0 5 (195238138242054) true = box23830_5_gram48_right := by decide +kernel

private def box23830_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram48_left.bind (run row23830Orientation.signs 23 0x60a4a0b1a1b0ba60ba40a072a041a27676a4a16474537053753264b061b0b690738570324351b051405132505310))).map Grid.toRows)
private def box23830_5_gram49_run0 : Option (Grid 12) := box23830_5_gram49_run0Rows.map Grid.ofRows
private theorem box23830_5_gram49_run0_eq : (box23830_5_gram48_left.bind (run row23830Orientation.signs 23 0x60a4a0b1a1b0ba60ba40a072a041a27676a4a16474537053753264b061b0b690738570324351b051405132505310)) = box23830_5_gram49_run0 := by decide +kernel

private theorem box23830_5_gram49_run : box23830_5_gram48_left.bind (run row23830Orientation.signs 23 0x60a4a0b1a1b0ba60ba40a072a041a27676a4a16474537053753264b061b0b690738570324351b051405132505310) = box23830_5_gram49_run0 :=
  box23830_5_gram49_run0_eq

def box23830_5_gram49 : Tree 12 := .close 23 0x60a4a0b1a1b0ba60ba40a072a041a27676a4a16474537053753264b061b0b690738570324351b051405132505310
private theorem box23830_5_gram49_checked : box23830_5_gram49.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram48_left = true :=
  Tree.checkToFrom_close_eq box23830_5_gram49_run (by decide +kernel)

private def box23830_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram48_right.bind (run row23830Orientation.signs 30 0x60a4a0b1a041ba40a194a164a07264b061b0b690a27676a4ba9460b294b064b0b690649090837453b253805370537032b3514351b051405132505310))).map Grid.toRows)
private def box23830_5_gram50_run0 : Option (Grid 12) := box23830_5_gram50_run0Rows.map Grid.ofRows
private theorem box23830_5_gram50_run0_eq : (box23830_5_gram48_right.bind (run row23830Orientation.signs 30 0x60a4a0b1a041ba40a194a164a07264b061b0b690a27676a4ba9460b294b064b0b690649090837453b253805370537032b3514351b051405132505310)) = box23830_5_gram50_run0 := by decide +kernel

private theorem box23830_5_gram50_run : box23830_5_gram48_right.bind (run row23830Orientation.signs 30 0x60a4a0b1a041ba40a194a164a07264b061b0b690a27676a4ba9460b294b064b0b690649090837453b253805370537032b3514351b051405132505310) = box23830_5_gram50_run0 :=
  box23830_5_gram50_run0_eq

def box23830_5_gram50 : Tree 12 := .close 30 0x60a4a0b1a041ba40a194a164a07264b061b0b690a27676a4ba9460b294b064b0b690649090837453b253805370537032b3514351b051405132505310
private theorem box23830_5_gram50_checked : box23830_5_gram50.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram48_right = true :=
  Tree.checkToFrom_close_eq box23830_5_gram50_run (by decide +kernel)

def box23830_5_gram48 : Tree 12 := .split 2 0x98b154b1 0 5 (195238138242054) box23830_5_gram49 box23830_5_gram50
private theorem box23830_5_gram48_checked : box23830_5_gram48.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram44_right = true :=
  Tree.checkToFrom_split_eq box23830_5_gram48_run box23830_5_gram48_left_eq box23830_5_gram48_right_eq box23830_5_gram49_checked box23830_5_gram50_checked

def box23830_5_gram44 : Tree 12 := .split 2 0x73855310 1 11 (124182835430299) box23830_5_gram45 box23830_5_gram48
private theorem box23830_5_gram44_checked : box23830_5_gram44.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram40_right = true :=
  Tree.checkToFrom_split_eq box23830_5_gram44_run box23830_5_gram44_left_eq box23830_5_gram44_right_eq box23830_5_gram45_checked box23830_5_gram48_checked

def box23830_5_gram40 : Tree 12 := .split 1 0x54b1 0 5 (184471777903999) box23830_5_gram41 box23830_5_gram44
private theorem box23830_5_gram40_checked : box23830_5_gram40.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram39_left = true :=
  Tree.checkToFrom_split_eq box23830_5_gram40_run box23830_5_gram40_left_eq box23830_5_gram40_right_eq box23830_5_gram41_checked box23830_5_gram44_checked

private def box23830_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram39_right.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_5_gram51_run0 : Option (Grid 12) := box23830_5_gram51_run0Rows.map Grid.ofRows
private theorem box23830_5_gram51_run0_eq : (box23830_5_gram39_right.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_5_gram51_run0 := by decide +kernel

private theorem box23830_5_gram51_run : box23830_5_gram39_right.bind (run row23830Orientation.signs 1 0x54b1) = box23830_5_gram51_run0 :=
  box23830_5_gram51_run0_eq

private def box23830_5_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram51_run0 0 0 0 5 (184471777903999) false).map Grid.toRows)
private def box23830_5_gram51_left : Option (Grid 12) := box23830_5_gram51_leftRows.map Grid.ofRows
private theorem box23830_5_gram51_left_eq : splitChild? row23830Orientation.signs box23830_5_gram51_run0 0 0 0 5 (184471777903999) false = box23830_5_gram51_left := by decide +kernel

private def box23830_5_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram51_run0 0 0 0 5 (184471777903999) true).map Grid.toRows)
private def box23830_5_gram51_right : Option (Grid 12) := box23830_5_gram51_rightRows.map Grid.ofRows
private theorem box23830_5_gram51_right_eq : splitChild? row23830Orientation.signs box23830_5_gram51_run0 0 0 0 5 (184471777903999) true = box23830_5_gram51_right := by decide +kernel

private def box23830_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram51_left.bind (run row23830Orientation.signs 32 0x738560b27532b6907385b253215360b27532b69032107385b253215360b27532213032107385b253215375324391b6902130321091b573857532b39095402130321073857032b3514351b051405121505310))).map Grid.toRows)
private def box23830_5_gram52_run0 : Option (Grid 12) := box23830_5_gram52_run0Rows.map Grid.ofRows
private theorem box23830_5_gram52_run0_eq : (box23830_5_gram51_left.bind (run row23830Orientation.signs 32 0x738560b27532b6907385b253215360b27532b69032107385b253215360b27532213032107385b253215375324391b6902130321091b573857532b39095402130321073857032b3514351b051405121505310)) = box23830_5_gram52_run0 := by decide +kernel

private def box23830_5_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram52_run0.bind (run row23830Orientation.signs 9 0x738560b27532b6907385b253215360b27532))).map Grid.toRows)
private def box23830_5_gram52_run32 : Option (Grid 12) := box23830_5_gram52_run32Rows.map Grid.ofRows
private theorem box23830_5_gram52_run32_eq : (box23830_5_gram52_run0.bind (run row23830Orientation.signs 9 0x738560b27532b6907385b253215360b27532)) = box23830_5_gram52_run32 := by decide +kernel

private theorem box23830_5_gram52_run : box23830_5_gram51_left.bind (run row23830Orientation.signs 41 0x738560b27532b6907385b253215360b27532b69032107385b253215360b27532213032107385b253215375324391b6902130321091b573857532b39095402130321073857032b3514351b051405121505310) = box23830_5_gram52_run32 :=
  run_from_eq row23830Orientation.signs 32 9 0x738560b27532b6907385b253215360b27532b69032107385b253215360b27532213032107385b253215375324391b6902130321091b573857532b39095402130321073857032b3514351b051405121505310 box23830_5_gram52_run0_eq (box23830_5_gram52_run32_eq)

private def box23830_5_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram52_run32 0 0 1 11 (147560453473102) false).map Grid.toRows)
private def box23830_5_gram52_left : Option (Grid 12) := box23830_5_gram52_leftRows.map Grid.ofRows
private theorem box23830_5_gram52_left_eq : splitChild? row23830Orientation.signs box23830_5_gram52_run32 0 0 1 11 (147560453473102) false = box23830_5_gram52_left := by decide +kernel

private def box23830_5_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram52_run32 0 0 1 11 (147560453473102) true).map Grid.toRows)
private def box23830_5_gram52_right : Option (Grid 12) := box23830_5_gram52_rightRows.map Grid.ofRows
private theorem box23830_5_gram52_right_eq : splitChild? row23830Orientation.signs box23830_5_gram52_run32 0 0 1 11 (147560453473102) true = box23830_5_gram52_right := by decide +kernel

private def box23830_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram52_left.bind (run row23830Orientation.signs 32 0x60a4a072a2b1a091a961a04164b0b6906190ba40ba94a194a164b25360b2a072405194b064b061b0b6906490b390b310a27676a47453b253705360b2753254b190b1b351b05164b0b69021303210))).map Grid.toRows)
private def box23830_5_gram53_run0 : Option (Grid 12) := box23830_5_gram53_run0Rows.map Grid.ofRows
private theorem box23830_5_gram53_run0_eq : (box23830_5_gram52_left.bind (run row23830Orientation.signs 32 0x60a4a072a2b1a091a961a04164b0b6906190ba40ba94a194a164b25360b2a072405194b064b061b0b6906490b390b310a27676a47453b253705360b2753254b190b1b351b05164b0b69021303210)) = box23830_5_gram53_run0 := by decide +kernel

private def box23830_5_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram53_run0.bind (run row23830Orientation.signs 7 0x60a4a072a2b1a091a961a04164b0))).map Grid.toRows)
private def box23830_5_gram53_run32 : Option (Grid 12) := box23830_5_gram53_run32Rows.map Grid.ofRows
private theorem box23830_5_gram53_run32_eq : (box23830_5_gram53_run0.bind (run row23830Orientation.signs 7 0x60a4a072a2b1a091a961a04164b0)) = box23830_5_gram53_run32 := by decide +kernel

private theorem box23830_5_gram53_run : box23830_5_gram52_left.bind (run row23830Orientation.signs 39 0x60a4a072a2b1a091a961a04164b0b6906190ba40ba94a194a164b25360b2a072405194b064b061b0b6906490b390b310a27676a47453b253705360b2753254b190b1b351b05164b0b69021303210) = box23830_5_gram53_run32 :=
  run_from_eq row23830Orientation.signs 32 7 0x60a4a072a2b1a091a961a04164b0b6906190ba40ba94a194a164b25360b2a072405194b064b061b0b6906490b390b310a27676a47453b253705360b2753254b190b1b351b05164b0b69021303210 box23830_5_gram53_run0_eq (box23830_5_gram53_run32_eq)

def box23830_5_gram53 : Tree 12 := .close 39 0x60a4a072a2b1a091a961a04164b0b6906190ba40ba94a194a164b25360b2a072405194b064b061b0b6906490b390b310a27676a47453b253705360b2753254b190b1b351b05164b0b69021303210
private theorem box23830_5_gram53_checked : box23830_5_gram53.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram52_left = true :=
  Tree.checkToFrom_close_eq box23830_5_gram53_run (by decide +kernel)

private def box23830_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram52_right.bind (run row23830Orientation.signs 6 0x98b18130809398b190b1b051))).map Grid.toRows)
private def box23830_5_gram54_run0 : Option (Grid 12) := box23830_5_gram54_run0Rows.map Grid.ofRows
private theorem box23830_5_gram54_run0_eq : (box23830_5_gram52_right.bind (run row23830Orientation.signs 6 0x98b18130809398b190b1b051)) = box23830_5_gram54_run0 := by decide +kernel

private theorem box23830_5_gram54_run : box23830_5_gram52_right.bind (run row23830Orientation.signs 6 0x98b18130809398b190b1b051) = box23830_5_gram54_run0 :=
  box23830_5_gram54_run0_eq

def box23830_5_gram54 : Tree 12 := .close 6 0x98b18130809398b190b1b051
private theorem box23830_5_gram54_checked : box23830_5_gram54.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram52_right = true :=
  Tree.checkToFrom_close_eq box23830_5_gram54_run (by decide +kernel)

def box23830_5_gram52 : Tree 12 := .split 41 0x738560b27532b6907385b253215360b27532b69032107385b253215360b27532213032107385b253215375324391b6902130321091b573857532b39095402130321073857032b3514351b051405121505310 1 11 (147560453473102) box23830_5_gram53 box23830_5_gram54
private theorem box23830_5_gram52_checked : box23830_5_gram52.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram51_left = true :=
  Tree.checkToFrom_split_eq box23830_5_gram52_run box23830_5_gram52_left_eq box23830_5_gram52_right_eq box23830_5_gram53_checked box23830_5_gram54_checked

private def box23830_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram51_right.bind (run row23830Orientation.signs 12 0x60b2b690b25394b0321073852153b351b051405121505310))).map Grid.toRows)
private def box23830_5_gram55_run0 : Option (Grid 12) := box23830_5_gram55_run0Rows.map Grid.ofRows
private theorem box23830_5_gram55_run0_eq : (box23830_5_gram51_right.bind (run row23830Orientation.signs 12 0x60b2b690b25394b0321073852153b351b051405121505310)) = box23830_5_gram55_run0 := by decide +kernel

private theorem box23830_5_gram55_run : box23830_5_gram51_right.bind (run row23830Orientation.signs 12 0x60b2b690b25394b0321073852153b351b051405121505310) = box23830_5_gram55_run0 :=
  box23830_5_gram55_run0_eq

private def box23830_5_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram55_run0 0 0 1 11 (147560453473102) false).map Grid.toRows)
private def box23830_5_gram55_left : Option (Grid 12) := box23830_5_gram55_leftRows.map Grid.ofRows
private theorem box23830_5_gram55_left_eq : splitChild? row23830Orientation.signs box23830_5_gram55_run0 0 0 1 11 (147560453473102) false = box23830_5_gram55_left := by decide +kernel

private def box23830_5_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram55_run0 0 0 1 11 (147560453473102) true).map Grid.toRows)
private def box23830_5_gram55_right : Option (Grid 12) := box23830_5_gram55_rightRows.map Grid.ofRows
private theorem box23830_5_gram55_right_eq : splitChild? row23830Orientation.signs box23830_5_gram55_run0 0 0 1 11 (147560453473102) true = box23830_5_gram55_right := by decide +kernel

private def box23830_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram55_left.bind (run row23830Orientation.signs 15 0x709464b0b690649060b24051b69097b898b3b25360b2b73254b1b351b051))).map Grid.toRows)
private def box23830_5_gram56_run0 : Option (Grid 12) := box23830_5_gram56_run0Rows.map Grid.ofRows
private theorem box23830_5_gram56_run0_eq : (box23830_5_gram55_left.bind (run row23830Orientation.signs 15 0x709464b0b690649060b24051b69097b898b3b25360b2b73254b1b351b051)) = box23830_5_gram56_run0 := by decide +kernel

private theorem box23830_5_gram56_run : box23830_5_gram55_left.bind (run row23830Orientation.signs 15 0x709464b0b690649060b24051b69097b898b3b25360b2b73254b1b351b051) = box23830_5_gram56_run0 :=
  box23830_5_gram56_run0_eq

private def box23830_5_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram56_run0 0 0 0 5 (195238138242054) false).map Grid.toRows)
private def box23830_5_gram56_left : Option (Grid 12) := box23830_5_gram56_leftRows.map Grid.ofRows
private theorem box23830_5_gram56_left_eq : splitChild? row23830Orientation.signs box23830_5_gram56_run0 0 0 0 5 (195238138242054) false = box23830_5_gram56_left := by decide +kernel

private def box23830_5_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_5_gram56_run0 0 0 0 5 (195238138242054) true).map Grid.toRows)
private def box23830_5_gram56_right : Option (Grid 12) := box23830_5_gram56_rightRows.map Grid.ofRows
private theorem box23830_5_gram56_right_eq : splitChild? row23830Orientation.signs box23830_5_gram56_run0 0 0 0 5 (195238138242054) true = box23830_5_gram56_right := by decide +kernel

private def box23830_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram56_left.bind (run row23830Orientation.signs 32 0x60a460b2a0727042a2b164b0b690ba40742042a6a27676a4ba94a194a1647453705360b2a07294b064b061b0b6904250a276738576a47453b25342537053b3514351b051405121505310))).map Grid.toRows)
private def box23830_5_gram57_run0 : Option (Grid 12) := box23830_5_gram57_run0Rows.map Grid.ofRows
private theorem box23830_5_gram57_run0_eq : (box23830_5_gram56_left.bind (run row23830Orientation.signs 32 0x60a460b2a0727042a2b164b0b690ba40742042a6a27676a4ba94a194a1647453705360b2a07294b064b061b0b6904250a276738576a47453b25342537053b3514351b051405121505310)) = box23830_5_gram57_run0 := by decide +kernel

private def box23830_5_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram57_run0.bind (run row23830Orientation.signs 5 0x60a460b2a0727042a2b1))).map Grid.toRows)
private def box23830_5_gram57_run32 : Option (Grid 12) := box23830_5_gram57_run32Rows.map Grid.ofRows
private theorem box23830_5_gram57_run32_eq : (box23830_5_gram57_run0.bind (run row23830Orientation.signs 5 0x60a460b2a0727042a2b1)) = box23830_5_gram57_run32 := by decide +kernel

private theorem box23830_5_gram57_run : box23830_5_gram56_left.bind (run row23830Orientation.signs 37 0x60a460b2a0727042a2b164b0b690ba40742042a6a27676a4ba94a194a1647453705360b2a07294b064b061b0b6904250a276738576a47453b25342537053b3514351b051405121505310) = box23830_5_gram57_run32 :=
  run_from_eq row23830Orientation.signs 32 5 0x60a460b2a0727042a2b164b0b690ba40742042a6a27676a4ba94a194a1647453705360b2a07294b064b061b0b6904250a276738576a47453b25342537053b3514351b051405121505310 box23830_5_gram57_run0_eq (box23830_5_gram57_run32_eq)

def box23830_5_gram57 : Tree 12 := .close 37 0x60a460b2a0727042a2b164b0b690ba40742042a6a27676a4ba94a194a1647453705360b2a07294b064b061b0b6904250a276738576a47453b25342537053b3514351b051405121505310
private theorem box23830_5_gram57_checked : box23830_5_gram57.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram56_left = true :=
  Tree.checkToFrom_close_eq box23830_5_gram57_run (by decide +kernel)

private def box23830_5_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram56_right.bind (run row23830Orientation.signs 32 0x60a4a072a0914051a04164b0b690a1947094a964a164a24360b2a37294b064b091b061b0b690321042a6a27676a49083745342532153805360b24351b05121505310))).map Grid.toRows)
private def box23830_5_gram58_run0 : Option (Grid 12) := box23830_5_gram58_run0Rows.map Grid.ofRows
private theorem box23830_5_gram58_run0_eq : (box23830_5_gram56_right.bind (run row23830Orientation.signs 32 0x60a4a072a0914051a04164b0b690a1947094a964a164a24360b2a37294b064b091b061b0b690321042a6a27676a49083745342532153805360b24351b05121505310)) = box23830_5_gram58_run0 := by decide +kernel

private def box23830_5_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram58_run0.bind (run row23830Orientation.signs 1 0x60a4))).map Grid.toRows)
private def box23830_5_gram58_run32 : Option (Grid 12) := box23830_5_gram58_run32Rows.map Grid.ofRows
private theorem box23830_5_gram58_run32_eq : (box23830_5_gram58_run0.bind (run row23830Orientation.signs 1 0x60a4)) = box23830_5_gram58_run32 := by decide +kernel

private theorem box23830_5_gram58_run : box23830_5_gram56_right.bind (run row23830Orientation.signs 33 0x60a4a072a0914051a04164b0b690a1947094a964a164a24360b2a37294b064b091b061b0b690321042a6a27676a49083745342532153805360b24351b05121505310) = box23830_5_gram58_run32 :=
  run_from_eq row23830Orientation.signs 32 1 0x60a4a072a0914051a04164b0b690a1947094a964a164a24360b2a37294b064b091b061b0b690321042a6a27676a49083745342532153805360b24351b05121505310 box23830_5_gram58_run0_eq (box23830_5_gram58_run32_eq)

def box23830_5_gram58 : Tree 12 := .close 33 0x60a4a072a0914051a04164b0b690a1947094a964a164a24360b2a37294b064b091b061b0b690321042a6a27676a49083745342532153805360b24351b05121505310
private theorem box23830_5_gram58_checked : box23830_5_gram58.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram56_right = true :=
  Tree.checkToFrom_close_eq box23830_5_gram58_run (by decide +kernel)

def box23830_5_gram56 : Tree 12 := .split 15 0x709464b0b690649060b24051b69097b898b3b25360b2b73254b1b351b051 0 5 (195238138242054) box23830_5_gram57 box23830_5_gram58
private theorem box23830_5_gram56_checked : box23830_5_gram56.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram55_left = true :=
  Tree.checkToFrom_split_eq box23830_5_gram56_run box23830_5_gram56_left_eq box23830_5_gram56_right_eq box23830_5_gram57_checked box23830_5_gram58_checked

private def box23830_5_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram55_right.bind (run row23830Orientation.signs 32 0xa06460b2a07264b0a2b064a0b690ba40a094a072a960a260a06460b2a072a291a091a961a04194b064b061b0b6906490619092b591b5a1b4ba94a1947094b25360b24051954194b032b061b0b690954097b8b398b25360b2b73298b154b1b351b051b690))).map Grid.toRows)
private def box23830_5_gram59_run0 : Option (Grid 12) := box23830_5_gram59_run0Rows.map Grid.ofRows
private theorem box23830_5_gram59_run0_eq : (box23830_5_gram55_right.bind (run row23830Orientation.signs 32 0xa06460b2a07264b0a2b064a0b690ba40a094a072a960a260a06460b2a072a291a091a961a04194b064b061b0b6906490619092b591b5a1b4ba94a1947094b25360b24051954194b032b061b0b690954097b8b398b25360b2b73298b154b1b351b051b690)) = box23830_5_gram59_run0 := by decide +kernel

private def box23830_5_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram59_run0.bind (run row23830Orientation.signs 18 0xa06460b2a07264b0a2b064a0b690ba40a094a072a960a260a06460b2a072a291a091a961))).map Grid.toRows)
private def box23830_5_gram59_run32 : Option (Grid 12) := box23830_5_gram59_run32Rows.map Grid.ofRows
private theorem box23830_5_gram59_run32_eq : (box23830_5_gram59_run0.bind (run row23830Orientation.signs 18 0xa06460b2a07264b0a2b064a0b690ba40a094a072a960a260a06460b2a072a291a091a961)) = box23830_5_gram59_run32 := by decide +kernel

private theorem box23830_5_gram59_run : box23830_5_gram55_right.bind (run row23830Orientation.signs 50 0xa06460b2a07264b0a2b064a0b690ba40a094a072a960a260a06460b2a072a291a091a961a04194b064b061b0b6906490619092b591b5a1b4ba94a1947094b25360b24051954194b032b061b0b690954097b8b398b25360b2b73298b154b1b351b051b690) = box23830_5_gram59_run32 :=
  run_from_eq row23830Orientation.signs 32 18 0xa06460b2a07264b0a2b064a0b690ba40a094a072a960a260a06460b2a072a291a091a961a04194b064b061b0b6906490619092b591b5a1b4ba94a1947094b25360b24051954194b032b061b0b690954097b8b398b25360b2b73298b154b1b351b051b690 box23830_5_gram59_run0_eq (box23830_5_gram59_run32_eq)

def box23830_5_gram59 : Tree 12 := .close 50 0xa06460b2a07264b0a2b064a0b690ba40a094a072a960a260a06460b2a072a291a091a961a04194b064b061b0b6906490619092b591b5a1b4ba94a1947094b25360b24051954194b032b061b0b690954097b8b398b25360b2b73298b154b1b351b051b690
private theorem box23830_5_gram59_checked : box23830_5_gram59.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram55_right = true :=
  Tree.checkToFrom_close_eq box23830_5_gram59_run (by decide +kernel)

def box23830_5_gram55 : Tree 12 := .split 12 0x60b2b690b25394b0321073852153b351b051405121505310 1 11 (147560453473102) box23830_5_gram56 box23830_5_gram59
private theorem box23830_5_gram55_checked : box23830_5_gram55.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram51_right = true :=
  Tree.checkToFrom_split_eq box23830_5_gram55_run box23830_5_gram55_left_eq box23830_5_gram55_right_eq box23830_5_gram56_checked box23830_5_gram59_checked

def box23830_5_gram51 : Tree 12 := .split 1 0x54b1 0 5 (184471777903999) box23830_5_gram52 box23830_5_gram55
private theorem box23830_5_gram51_checked : box23830_5_gram51.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram39_right = true :=
  Tree.checkToFrom_split_eq box23830_5_gram51_run box23830_5_gram51_left_eq box23830_5_gram51_right_eq box23830_5_gram52_checked box23830_5_gram55_checked

def box23830_5_gram39 : Tree 12 := .split 0 0x0 1 11 (135871644451701) box23830_5_gram40 box23830_5_gram51
private theorem box23830_5_gram39_checked : box23830_5_gram39.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram37_right = true :=
  Tree.checkToFrom_split_eq box23830_5_gram39_run box23830_5_gram39_left_eq box23830_5_gram39_right_eq box23830_5_gram40_checked box23830_5_gram51_checked

def box23830_5_gram37 : Tree 12 := .split 0 0x0 0 5 (162939057227888) box23830_5_gram38 box23830_5_gram39
private theorem box23830_5_gram37_checked : box23830_5_gram37.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram36_left = true :=
  Tree.checkToFrom_split_eq box23830_5_gram37_run box23830_5_gram37_left_eq box23830_5_gram37_right_eq box23830_5_gram38_checked box23830_5_gram39_checked

private def box23830_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_5_gram36_right.bind (run row23830Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box23830_5_gram60_run0 : Option (Grid 12) := box23830_5_gram60_run0Rows.map Grid.ofRows
private theorem box23830_5_gram60_run0_eq : (box23830_5_gram36_right.bind (run row23830Orientation.signs 1 0x98b1)) = box23830_5_gram60_run0 := by decide +kernel

private theorem box23830_5_gram60_run : box23830_5_gram36_right.bind (run row23830Orientation.signs 1 0x98b1) = box23830_5_gram60_run0 :=
  box23830_5_gram60_run0_eq

def box23830_5_gram60 : Tree 12 := .close 1 0x98b1
private theorem box23830_5_gram60_checked : box23830_5_gram60.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram36_right = true :=
  Tree.checkToFrom_close_eq box23830_5_gram60_run (by decide +kernel)

def box23830_5_gram36 : Tree 12 := .split 10 0x5021213032102153213032102153213032102153 1 11 (159249262494504) box23830_5_gram37 box23830_5_gram60
theorem box23830_5_gram36_checked : box23830_5_gram36.checkToFrom row23830Orientation.signs (fun _ => false) box23830_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box23830_5_gram36_run box23830_5_gram36_left_eq box23830_5_gram36_right_eq box23830_5_gram37_checked box23830_5_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box07.Bounds

/-! # Gram checks for row 23830 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram0_right.bind (run row23830Orientation.signs 16 0x4251502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box23830_7_gram38_run0 : Option (Grid 12) := box23830_7_gram38_run0Rows.map Grid.ofRows
private theorem box23830_7_gram38_run0_eq : (box23830_7_gram0_right.bind (run row23830Orientation.signs 16 0x4251502121303210215321303210215321303210215321303210215321303210)) = box23830_7_gram38_run0 := by decide +kernel

private theorem box23830_7_gram38_run : box23830_7_gram0_right.bind (run row23830Orientation.signs 16 0x4251502121303210215321303210215321303210215321303210215321303210) = box23830_7_gram38_run0 :=
  box23830_7_gram38_run0_eq

private def box23830_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram38_run0 0 0 1 11 (159209126137253) false).map Grid.toRows)
private def box23830_7_gram38_left : Option (Grid 12) := box23830_7_gram38_leftRows.map Grid.ofRows
private theorem box23830_7_gram38_left_eq : splitChild? row23830Orientation.signs box23830_7_gram38_run0 0 0 1 11 (159209126137253) false = box23830_7_gram38_left := by decide +kernel

private def box23830_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram38_run0 0 0 1 11 (159209126137253) true).map Grid.toRows)
private def box23830_7_gram38_right : Option (Grid 12) := box23830_7_gram38_rightRows.map Grid.ofRows
private theorem box23830_7_gram38_right_eq : splitChild? row23830Orientation.signs box23830_7_gram38_run0 0 0 1 11 (159209126137253) true = box23830_7_gram38_right := by decide +kernel

private theorem box23830_7_gram39_run : box23830_7_gram38_left.bind (run row23830Orientation.signs 0 0x0) = box23830_7_gram38_left :=
  run_from_zero row23830Orientation.signs 0 box23830_7_gram38_left

private def box23830_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram38_left 0 0 0 5 (163724394007018) false).map Grid.toRows)
private def box23830_7_gram39_left : Option (Grid 12) := box23830_7_gram39_leftRows.map Grid.ofRows
private theorem box23830_7_gram39_left_eq : splitChild? row23830Orientation.signs box23830_7_gram38_left 0 0 0 5 (163724394007018) false = box23830_7_gram39_left := by decide +kernel

private def box23830_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram38_left 0 0 0 5 (163724394007018) true).map Grid.toRows)
private def box23830_7_gram39_right : Option (Grid 12) := box23830_7_gram39_rightRows.map Grid.ofRows
private theorem box23830_7_gram39_right_eq : splitChild? row23830Orientation.signs box23830_7_gram38_left 0 0 0 5 (163724394007018) true = box23830_7_gram39_right := by decide +kernel

private def box23830_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram39_left.bind (run row23830Orientation.signs 24 0x503150212150213053203210215332515321502121502130532032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box23830_7_gram40_run0 : Option (Grid 12) := box23830_7_gram40_run0Rows.map Grid.ofRows
private theorem box23830_7_gram40_run0_eq : (box23830_7_gram39_left.bind (run row23830Orientation.signs 24 0x503150212150213053203210215332515321502121502130532032105021215021303210502121502130321050212150)) = box23830_7_gram40_run0 := by decide +kernel

private theorem box23830_7_gram40_run : box23830_7_gram39_left.bind (run row23830Orientation.signs 24 0x503150212150213053203210215332515321502121502130532032105021215021303210502121502130321050212150) = box23830_7_gram40_run0 :=
  box23830_7_gram40_run0_eq

def box23830_7_gram40 : Tree 12 := .close 24 0x503150212150213053203210215332515321502121502130532032105021215021303210502121502130321050212150
private theorem box23830_7_gram40_checked : box23830_7_gram40.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram39_left = true :=
  Tree.checkToFrom_close_eq box23830_7_gram40_run (by decide +kernel)

private theorem box23830_7_gram41_run : box23830_7_gram39_right.bind (run row23830Orientation.signs 0 0x0) = box23830_7_gram39_right :=
  run_from_zero row23830Orientation.signs 0 box23830_7_gram39_right

private def box23830_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram39_right 0 0 1 11 (136198705359841) false).map Grid.toRows)
private def box23830_7_gram41_left : Option (Grid 12) := box23830_7_gram41_leftRows.map Grid.ofRows
private theorem box23830_7_gram41_left_eq : splitChild? row23830Orientation.signs box23830_7_gram39_right 0 0 1 11 (136198705359841) false = box23830_7_gram41_left := by decide +kernel

private def box23830_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram39_right 0 0 1 11 (136198705359841) true).map Grid.toRows)
private def box23830_7_gram41_right : Option (Grid 12) := box23830_7_gram41_rightRows.map Grid.ofRows
private theorem box23830_7_gram41_right_eq : splitChild? row23830Orientation.signs box23830_7_gram39_right 0 0 1 11 (136198705359841) true = box23830_7_gram41_right := by decide +kernel

private theorem box23830_7_gram42_run : box23830_7_gram41_left.bind (run row23830Orientation.signs 0 0x0) = box23830_7_gram41_left :=
  run_from_zero row23830Orientation.signs 0 box23830_7_gram41_left

private def box23830_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram41_left 0 0 0 5 (185233882200497) false).map Grid.toRows)
private def box23830_7_gram42_left : Option (Grid 12) := box23830_7_gram42_leftRows.map Grid.ofRows
private theorem box23830_7_gram42_left_eq : splitChild? row23830Orientation.signs box23830_7_gram41_left 0 0 0 5 (185233882200497) false = box23830_7_gram42_left := by decide +kernel

private def box23830_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram41_left 0 0 0 5 (185233882200497) true).map Grid.toRows)
private def box23830_7_gram42_right : Option (Grid 12) := box23830_7_gram42_rightRows.map Grid.ofRows
private theorem box23830_7_gram42_right_eq : splitChild? row23830Orientation.signs box23830_7_gram41_left 0 0 0 5 (185233882200497) true = box23830_7_gram42_right := by decide +kernel

private def box23830_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram42_left.bind (run row23830Orientation.signs 3 0x703232505310))).map Grid.toRows)
private def box23830_7_gram43_run0 : Option (Grid 12) := box23830_7_gram43_run0Rows.map Grid.ofRows
private theorem box23830_7_gram43_run0_eq : (box23830_7_gram42_left.bind (run row23830Orientation.signs 3 0x703232505310)) = box23830_7_gram43_run0 := by decide +kernel

private theorem box23830_7_gram43_run : box23830_7_gram42_left.bind (run row23830Orientation.signs 3 0x703232505310) = box23830_7_gram43_run0 :=
  box23830_7_gram43_run0_eq

private def box23830_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram43_run0 0 0 1 11 (124693494971135) false).map Grid.toRows)
private def box23830_7_gram43_left : Option (Grid 12) := box23830_7_gram43_leftRows.map Grid.ofRows
private theorem box23830_7_gram43_left_eq : splitChild? row23830Orientation.signs box23830_7_gram43_run0 0 0 1 11 (124693494971135) false = box23830_7_gram43_left := by decide +kernel

private def box23830_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram43_run0 0 0 1 11 (124693494971135) true).map Grid.toRows)
private def box23830_7_gram43_right : Option (Grid 12) := box23830_7_gram43_rightRows.map Grid.ofRows
private theorem box23830_7_gram43_right_eq : splitChild? row23830Orientation.signs box23830_7_gram43_run0 0 0 1 11 (124693494971135) true = box23830_7_gram43_right := by decide +kernel

private def box23830_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram43_left.bind (run row23830Orientation.signs 15 0xa3757385a541a194a16464b0ba94a3944351405194b061b0b69054b1b051))).map Grid.toRows)
private def box23830_7_gram44_run0 : Option (Grid 12) := box23830_7_gram44_run0Rows.map Grid.ofRows
private theorem box23830_7_gram44_run0_eq : (box23830_7_gram43_left.bind (run row23830Orientation.signs 15 0xa3757385a541a194a16464b0ba94a3944351405194b061b0b69054b1b051)) = box23830_7_gram44_run0 := by decide +kernel

private theorem box23830_7_gram44_run : box23830_7_gram43_left.bind (run row23830Orientation.signs 15 0xa3757385a541a194a16464b0ba94a3944351405194b061b0b69054b1b051) = box23830_7_gram44_run0 :=
  box23830_7_gram44_run0_eq

private def box23830_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram44_run0 0 0 0 5 (174479138103757) false).map Grid.toRows)
private def box23830_7_gram44_left : Option (Grid 12) := box23830_7_gram44_leftRows.map Grid.ofRows
private theorem box23830_7_gram44_left_eq : splitChild? row23830Orientation.signs box23830_7_gram44_run0 0 0 0 5 (174479138103757) false = box23830_7_gram44_left := by decide +kernel

private def box23830_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram44_run0 0 0 0 5 (174479138103757) true).map Grid.toRows)
private def box23830_7_gram44_right : Option (Grid 12) := box23830_7_gram44_rightRows.map Grid.ofRows
private theorem box23830_7_gram44_right_eq : splitChild? row23830Orientation.signs box23830_7_gram44_run0 0 0 0 5 (174479138103757) true = box23830_7_gram44_right := by decide +kernel

private def box23830_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram44_left.bind (run row23830Orientation.signs 20 0x60a4a072a091a961a27676a4a16461b2b251a04164b091b061b0b690742070534251b05140512150))).map Grid.toRows)
private def box23830_7_gram45_run0 : Option (Grid 12) := box23830_7_gram45_run0Rows.map Grid.ofRows
private theorem box23830_7_gram45_run0_eq : (box23830_7_gram44_left.bind (run row23830Orientation.signs 20 0x60a4a072a091a961a27676a4a16461b2b251a04164b091b061b0b690742070534251b05140512150)) = box23830_7_gram45_run0 := by decide +kernel

private theorem box23830_7_gram45_run : box23830_7_gram44_left.bind (run row23830Orientation.signs 20 0x60a4a072a091a961a27676a4a16461b2b251a04164b091b061b0b690742070534251b05140512150) = box23830_7_gram45_run0 :=
  box23830_7_gram45_run0_eq

def box23830_7_gram45 : Tree 12 := .close 20 0x60a4a072a091a961a27676a4a16461b2b251a04164b091b061b0b690742070534251b05140512150
private theorem box23830_7_gram45_checked : box23830_7_gram45.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram44_left = true :=
  Tree.checkToFrom_close_eq box23830_7_gram45_run (by decide +kernel)

private def box23830_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram44_right.bind (run row23830Orientation.signs 32 0x60a4a072a0b1a091a041ba40a27676a4a194a964a16461b2a072764294b064b091b061b07420b25342537053a243a372b3514351b251b0514250325021505310))).map Grid.toRows)
private def box23830_7_gram46_run0 : Option (Grid 12) := box23830_7_gram46_run0Rows.map Grid.ofRows
private theorem box23830_7_gram46_run0_eq : (box23830_7_gram44_right.bind (run row23830Orientation.signs 32 0x60a4a072a0b1a091a041ba40a27676a4a194a964a16461b2a072764294b064b091b061b07420b25342537053a243a372b3514351b251b0514250325021505310)) = box23830_7_gram46_run0 := by decide +kernel

private theorem box23830_7_gram46_run : box23830_7_gram44_right.bind (run row23830Orientation.signs 32 0x60a4a072a0b1a091a041ba40a27676a4a194a964a16461b2a072764294b064b091b061b07420b25342537053a243a372b3514351b251b0514250325021505310) = box23830_7_gram46_run0 :=
  box23830_7_gram46_run0_eq

def box23830_7_gram46 : Tree 12 := .close 32 0x60a4a072a0b1a091a041ba40a27676a4a194a964a16461b2a072764294b064b091b061b07420b25342537053a243a372b3514351b251b0514250325021505310
private theorem box23830_7_gram46_checked : box23830_7_gram46.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram44_right = true :=
  Tree.checkToFrom_close_eq box23830_7_gram46_run (by decide +kernel)

def box23830_7_gram44 : Tree 12 := .split 15 0xa3757385a541a194a16464b0ba94a3944351405194b061b0b69054b1b051 0 5 (174479138103757) box23830_7_gram45 box23830_7_gram46
private theorem box23830_7_gram44_checked : box23830_7_gram44.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram43_left = true :=
  Tree.checkToFrom_split_eq box23830_7_gram44_run box23830_7_gram44_left_eq box23830_7_gram44_right_eq box23830_7_gram45_checked box23830_7_gram46_checked

private def box23830_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram43_right.bind (run row23830Orientation.signs 22 0xba40a072a27676a4a1647420ba94a1947053a04194b064b042b061904250405191b061b0b690738554b1b051))).map Grid.toRows)
private def box23830_7_gram47_run0 : Option (Grid 12) := box23830_7_gram47_run0Rows.map Grid.ofRows
private theorem box23830_7_gram47_run0_eq : (box23830_7_gram43_right.bind (run row23830Orientation.signs 22 0xba40a072a27676a4a1647420ba94a1947053a04194b064b042b061904250405191b061b0b690738554b1b051)) = box23830_7_gram47_run0 := by decide +kernel

private theorem box23830_7_gram47_run : box23830_7_gram43_right.bind (run row23830Orientation.signs 22 0xba40a072a27676a4a1647420ba94a1947053a04194b064b042b061904250405191b061b0b690738554b1b051) = box23830_7_gram47_run0 :=
  box23830_7_gram47_run0_eq

private def box23830_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram47_run0 0 0 0 5 (174479138103757) false).map Grid.toRows)
private def box23830_7_gram47_left : Option (Grid 12) := box23830_7_gram47_leftRows.map Grid.ofRows
private theorem box23830_7_gram47_left_eq : splitChild? row23830Orientation.signs box23830_7_gram47_run0 0 0 0 5 (174479138103757) false = box23830_7_gram47_left := by decide +kernel

private def box23830_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram47_run0 0 0 0 5 (174479138103757) true).map Grid.toRows)
private def box23830_7_gram47_right : Option (Grid 12) := box23830_7_gram47_rightRows.map Grid.ofRows
private theorem box23830_7_gram47_right_eq : splitChild? row23830Orientation.signs box23830_7_gram47_run0 0 0 0 5 (174479138103757) true = box23830_7_gram47_right := by decide +kernel

private def box23830_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram47_left.bind (run row23830Orientation.signs 21 0x60a4a094a072a2b1a091a961a04164b061b0b6906190ba402130321091b560b2b251b051405121509540))).map Grid.toRows)
private def box23830_7_gram48_run0 : Option (Grid 12) := box23830_7_gram48_run0Rows.map Grid.ofRows
private theorem box23830_7_gram48_run0_eq : (box23830_7_gram47_left.bind (run row23830Orientation.signs 21 0x60a4a094a072a2b1a091a961a04164b061b0b6906190ba402130321091b560b2b251b051405121509540)) = box23830_7_gram48_run0 := by decide +kernel

private theorem box23830_7_gram48_run : box23830_7_gram47_left.bind (run row23830Orientation.signs 21 0x60a4a094a072a2b1a091a961a04164b061b0b6906190ba402130321091b560b2b251b051405121509540) = box23830_7_gram48_run0 :=
  box23830_7_gram48_run0_eq

def box23830_7_gram48 : Tree 12 := .close 21 0x60a4a094a072a2b1a091a961a04164b061b0b6906190ba402130321091b560b2b251b051405121509540
private theorem box23830_7_gram48_checked : box23830_7_gram48.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram47_left = true :=
  Tree.checkToFrom_close_eq box23830_7_gram48_run (by decide +kernel)

private def box23830_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram47_right.bind (run row23830Orientation.signs 10 0x94a664b0b690a94060b2a072a2b1b251b0512150))).map Grid.toRows)
private def box23830_7_gram49_run0 : Option (Grid 12) := box23830_7_gram49_run0Rows.map Grid.ofRows
private theorem box23830_7_gram49_run0_eq : (box23830_7_gram47_right.bind (run row23830Orientation.signs 10 0x94a664b0b690a94060b2a072a2b1b251b0512150)) = box23830_7_gram49_run0 := by decide +kernel

private theorem box23830_7_gram49_run : box23830_7_gram47_right.bind (run row23830Orientation.signs 10 0x94a664b0b690a94060b2a072a2b1b251b0512150) = box23830_7_gram49_run0 :=
  box23830_7_gram49_run0_eq

def box23830_7_gram49 : Tree 12 := .close 10 0x94a664b0b690a94060b2a072a2b1b251b0512150
private theorem box23830_7_gram49_checked : box23830_7_gram49.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram47_right = true :=
  Tree.checkToFrom_close_eq box23830_7_gram49_run (by decide +kernel)

def box23830_7_gram47 : Tree 12 := .split 22 0xba40a072a27676a4a1647420ba94a1947053a04194b064b042b061904250405191b061b0b690738554b1b051 0 5 (174479138103757) box23830_7_gram48 box23830_7_gram49
private theorem box23830_7_gram47_checked : box23830_7_gram47.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram43_right = true :=
  Tree.checkToFrom_split_eq box23830_7_gram47_run box23830_7_gram47_left_eq box23830_7_gram47_right_eq box23830_7_gram48_checked box23830_7_gram49_checked

def box23830_7_gram43 : Tree 12 := .split 3 0x703232505310 1 11 (124693494971135) box23830_7_gram44 box23830_7_gram47
private theorem box23830_7_gram43_checked : box23830_7_gram43.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram42_left = true :=
  Tree.checkToFrom_split_eq box23830_7_gram43_run box23830_7_gram43_left_eq box23830_7_gram43_right_eq box23830_7_gram44_checked box23830_7_gram47_checked

private def box23830_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram42_right.bind (run row23830Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box23830_7_gram50_run0 : Option (Grid 12) := box23830_7_gram50_run0Rows.map Grid.ofRows
private theorem box23830_7_gram50_run0_eq : (box23830_7_gram42_right.bind (run row23830Orientation.signs 2 0x73855310)) = box23830_7_gram50_run0 := by decide +kernel

private theorem box23830_7_gram50_run : box23830_7_gram42_right.bind (run row23830Orientation.signs 2 0x73855310) = box23830_7_gram50_run0 :=
  box23830_7_gram50_run0_eq

private def box23830_7_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram50_run0 0 0 1 11 (124693494971135) false).map Grid.toRows)
private def box23830_7_gram50_left : Option (Grid 12) := box23830_7_gram50_leftRows.map Grid.ofRows
private theorem box23830_7_gram50_left_eq : splitChild? row23830Orientation.signs box23830_7_gram50_run0 0 0 1 11 (124693494971135) false = box23830_7_gram50_left := by decide +kernel

private def box23830_7_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram50_run0 0 0 1 11 (124693494971135) true).map Grid.toRows)
private def box23830_7_gram50_right : Option (Grid 12) := box23830_7_gram50_rightRows.map Grid.ofRows
private theorem box23830_7_gram50_right_eq : splitChild? row23830Orientation.signs box23830_7_gram50_run0 0 0 1 11 (124693494971135) true = box23830_7_gram50_right := by decide +kernel

private def box23830_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram50_left.bind (run row23830Orientation.signs 8 0x80b4a3948451405198b354b1b351b051))).map Grid.toRows)
private def box23830_7_gram51_run0 : Option (Grid 12) := box23830_7_gram51_run0Rows.map Grid.ofRows
private theorem box23830_7_gram51_run0_eq : (box23830_7_gram50_left.bind (run row23830Orientation.signs 8 0x80b4a3948451405198b354b1b351b051)) = box23830_7_gram51_run0 := by decide +kernel

private theorem box23830_7_gram51_run : box23830_7_gram50_left.bind (run row23830Orientation.signs 8 0x80b4a3948451405198b354b1b351b051) = box23830_7_gram51_run0 :=
  box23830_7_gram51_run0_eq

private def box23830_7_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram51_run0 0 0 0 5 (195988626297236) false).map Grid.toRows)
private def box23830_7_gram51_left : Option (Grid 12) := box23830_7_gram51_leftRows.map Grid.ofRows
private theorem box23830_7_gram51_left_eq : splitChild? row23830Orientation.signs box23830_7_gram51_run0 0 0 0 5 (195988626297236) false = box23830_7_gram51_left := by decide +kernel

private def box23830_7_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram51_run0 0 0 0 5 (195988626297236) true).map Grid.toRows)
private def box23830_7_gram51_right : Option (Grid 12) := box23830_7_gram51_rightRows.map Grid.ofRows
private theorem box23830_7_gram51_right_eq : splitChild? row23830Orientation.signs box23830_7_gram51_run0 0 0 0 5 (195988626297236) true = box23830_7_gram51_right := by decide +kernel

private def box23830_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram51_left.bind (run row23830Orientation.signs 19 0x94a6a940a0727053a243a37294b064b0b6903210a394425370324351b0514051325021505310))).map Grid.toRows)
private def box23830_7_gram52_run0 : Option (Grid 12) := box23830_7_gram52_run0Rows.map Grid.ofRows
private theorem box23830_7_gram52_run0_eq : (box23830_7_gram51_left.bind (run row23830Orientation.signs 19 0x94a6a940a0727053a243a37294b064b0b6903210a394425370324351b0514051325021505310)) = box23830_7_gram52_run0 := by decide +kernel

private theorem box23830_7_gram52_run : box23830_7_gram51_left.bind (run row23830Orientation.signs 19 0x94a6a940a0727053a243a37294b064b0b6903210a394425370324351b0514051325021505310) = box23830_7_gram52_run0 :=
  box23830_7_gram52_run0_eq

def box23830_7_gram52 : Tree 12 := .close 19 0x94a6a940a0727053a243a37294b064b0b6903210a394425370324351b0514051325021505310
private theorem box23830_7_gram52_checked : box23830_7_gram52.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram51_left = true :=
  Tree.checkToFrom_close_eq box23830_7_gram52_run (by decide +kernel)

private def box23830_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram51_right.bind (run row23830Orientation.signs 21 0x94a66490a940a072a243a372a243a372703294b03210738590834253215380534351b051325021505310))).map Grid.toRows)
private def box23830_7_gram53_run0 : Option (Grid 12) := box23830_7_gram53_run0Rows.map Grid.ofRows
private theorem box23830_7_gram53_run0_eq : (box23830_7_gram51_right.bind (run row23830Orientation.signs 21 0x94a66490a940a072a243a372a243a372703294b03210738590834253215380534351b051325021505310)) = box23830_7_gram53_run0 := by decide +kernel

private theorem box23830_7_gram53_run : box23830_7_gram51_right.bind (run row23830Orientation.signs 21 0x94a66490a940a072a243a372a243a372703294b03210738590834253215380534351b051325021505310) = box23830_7_gram53_run0 :=
  box23830_7_gram53_run0_eq

def box23830_7_gram53 : Tree 12 := .close 21 0x94a66490a940a072a243a372a243a372703294b03210738590834253215380534351b051325021505310
private theorem box23830_7_gram53_checked : box23830_7_gram53.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram51_right = true :=
  Tree.checkToFrom_close_eq box23830_7_gram53_run (by decide +kernel)

def box23830_7_gram51 : Tree 12 := .split 8 0x80b4a3948451405198b354b1b351b051 0 5 (195988626297236) box23830_7_gram52 box23830_7_gram53
private theorem box23830_7_gram51_checked : box23830_7_gram51.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram50_left = true :=
  Tree.checkToFrom_split_eq box23830_7_gram51_run box23830_7_gram51_left_eq box23830_7_gram51_right_eq box23830_7_gram52_checked box23830_7_gram53_checked

private def box23830_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram50_right.bind (run row23830Orientation.signs 7 0xa541a19494b0a394435154b1b051))).map Grid.toRows)
private def box23830_7_gram54_run0 : Option (Grid 12) := box23830_7_gram54_run0Rows.map Grid.ofRows
private theorem box23830_7_gram54_run0_eq : (box23830_7_gram50_right.bind (run row23830Orientation.signs 7 0xa541a19494b0a394435154b1b051)) = box23830_7_gram54_run0 := by decide +kernel

private theorem box23830_7_gram54_run : box23830_7_gram50_right.bind (run row23830Orientation.signs 7 0xa541a19494b0a394435154b1b051) = box23830_7_gram54_run0 :=
  box23830_7_gram54_run0_eq

private def box23830_7_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram54_run0 0 0 0 5 (195988626297236) false).map Grid.toRows)
private def box23830_7_gram54_left : Option (Grid 12) := box23830_7_gram54_leftRows.map Grid.ofRows
private theorem box23830_7_gram54_left_eq : splitChild? row23830Orientation.signs box23830_7_gram54_run0 0 0 0 5 (195988626297236) false = box23830_7_gram54_left := by decide +kernel

private def box23830_7_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram54_run0 0 0 0 5 (195988626297236) true).map Grid.toRows)
private def box23830_7_gram54_right : Option (Grid 12) := box23830_7_gram54_rightRows.map Grid.ofRows
private theorem box23830_7_gram54_right_eq : splitChild? row23830Orientation.signs box23830_7_gram54_run0 0 0 0 5 (195988626297236) true = box23830_7_gram54_right := by decide +kernel

private def box23830_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram54_left.bind (run row23830Orientation.signs 22 0x94a664b0b690a940a0727053a243a37294b0425032107385a3754253a543a372703243514051325021505310))).map Grid.toRows)
private def box23830_7_gram55_run0 : Option (Grid 12) := box23830_7_gram55_run0Rows.map Grid.ofRows
private theorem box23830_7_gram55_run0_eq : (box23830_7_gram54_left.bind (run row23830Orientation.signs 22 0x94a664b0b690a940a0727053a243a37294b0425032107385a3754253a543a372703243514051325021505310)) = box23830_7_gram55_run0 := by decide +kernel

private theorem box23830_7_gram55_run : box23830_7_gram54_left.bind (run row23830Orientation.signs 22 0x94a664b0b690a940a0727053a243a37294b0425032107385a3754253a543a372703243514051325021505310) = box23830_7_gram55_run0 :=
  box23830_7_gram55_run0_eq

def box23830_7_gram55 : Tree 12 := .close 22 0x94a664b0b690a940a0727053a243a37294b0425032107385a3754253a543a372703243514051325021505310
private theorem box23830_7_gram55_checked : box23830_7_gram55.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram54_left = true :=
  Tree.checkToFrom_close_eq box23830_7_gram55_run (by decide +kernel)

private def box23830_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram54_right.bind (run row23830Orientation.signs 24 0x94a664b0b690a94060b2a072b690b2537053a243a37294b032107385425321537032b3514351b0514051325021505310))).map Grid.toRows)
private def box23830_7_gram56_run0 : Option (Grid 12) := box23830_7_gram56_run0Rows.map Grid.ofRows
private theorem box23830_7_gram56_run0_eq : (box23830_7_gram54_right.bind (run row23830Orientation.signs 24 0x94a664b0b690a94060b2a072b690b2537053a243a37294b032107385425321537032b3514351b0514051325021505310)) = box23830_7_gram56_run0 := by decide +kernel

private theorem box23830_7_gram56_run : box23830_7_gram54_right.bind (run row23830Orientation.signs 24 0x94a664b0b690a94060b2a072b690b2537053a243a37294b032107385425321537032b3514351b0514051325021505310) = box23830_7_gram56_run0 :=
  box23830_7_gram56_run0_eq

def box23830_7_gram56 : Tree 12 := .close 24 0x94a664b0b690a94060b2a072b690b2537053a243a37294b032107385425321537032b3514351b0514051325021505310
private theorem box23830_7_gram56_checked : box23830_7_gram56.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram54_right = true :=
  Tree.checkToFrom_close_eq box23830_7_gram56_run (by decide +kernel)

def box23830_7_gram54 : Tree 12 := .split 7 0xa541a19494b0a394435154b1b051 0 5 (195988626297236) box23830_7_gram55 box23830_7_gram56
private theorem box23830_7_gram54_checked : box23830_7_gram54.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram50_right = true :=
  Tree.checkToFrom_split_eq box23830_7_gram54_run box23830_7_gram54_left_eq box23830_7_gram54_right_eq box23830_7_gram55_checked box23830_7_gram56_checked

def box23830_7_gram50 : Tree 12 := .split 2 0x73855310 1 11 (124693494971135) box23830_7_gram51 box23830_7_gram54
private theorem box23830_7_gram50_checked : box23830_7_gram50.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram42_right = true :=
  Tree.checkToFrom_split_eq box23830_7_gram50_run box23830_7_gram50_left_eq box23830_7_gram50_right_eq box23830_7_gram51_checked box23830_7_gram54_checked

def box23830_7_gram42 : Tree 12 := .split 0 0x0 0 5 (185233882200497) box23830_7_gram43 box23830_7_gram50
private theorem box23830_7_gram42_checked : box23830_7_gram42.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram41_left = true :=
  Tree.checkToFrom_split_eq box23830_7_gram42_run box23830_7_gram42_left_eq box23830_7_gram42_right_eq box23830_7_gram43_checked box23830_7_gram50_checked

private def box23830_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram41_right.bind (run row23830Orientation.signs 2 0xa1b498b1))).map Grid.toRows)
private def box23830_7_gram57_run0 : Option (Grid 12) := box23830_7_gram57_run0Rows.map Grid.ofRows
private theorem box23830_7_gram57_run0_eq : (box23830_7_gram41_right.bind (run row23830Orientation.signs 2 0xa1b498b1)) = box23830_7_gram57_run0 := by decide +kernel

private theorem box23830_7_gram57_run : box23830_7_gram41_right.bind (run row23830Orientation.signs 2 0xa1b498b1) = box23830_7_gram57_run0 :=
  box23830_7_gram57_run0_eq

private def box23830_7_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram57_run0 0 0 0 5 (185233882200497) false).map Grid.toRows)
private def box23830_7_gram57_left : Option (Grid 12) := box23830_7_gram57_leftRows.map Grid.ofRows
private theorem box23830_7_gram57_left_eq : splitChild? row23830Orientation.signs box23830_7_gram57_run0 0 0 0 5 (185233882200497) false = box23830_7_gram57_left := by decide +kernel

private def box23830_7_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram57_run0 0 0 0 5 (185233882200497) true).map Grid.toRows)
private def box23830_7_gram57_right : Option (Grid 12) := box23830_7_gram57_rightRows.map Grid.ofRows
private theorem box23830_7_gram57_right_eq : splitChild? row23830Orientation.signs box23830_7_gram57_run0 0 0 0 5 (185233882200497) true = box23830_7_gram57_right := by decide +kernel

private def box23830_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram57_left.bind (run row23830Orientation.signs 7 0x3210213070328051325021505310))).map Grid.toRows)
private def box23830_7_gram58_run0 : Option (Grid 12) := box23830_7_gram58_run0Rows.map Grid.ofRows
private theorem box23830_7_gram58_run0_eq : (box23830_7_gram57_left.bind (run row23830Orientation.signs 7 0x3210213070328051325021505310)) = box23830_7_gram58_run0 := by decide +kernel

private theorem box23830_7_gram58_run : box23830_7_gram57_left.bind (run row23830Orientation.signs 7 0x3210213070328051325021505310) = box23830_7_gram58_run0 :=
  box23830_7_gram58_run0_eq

private def box23830_7_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram58_run0 0 0 1 11 (147703915748547) false).map Grid.toRows)
private def box23830_7_gram58_left : Option (Grid 12) := box23830_7_gram58_leftRows.map Grid.ofRows
private theorem box23830_7_gram58_left_eq : splitChild? row23830Orientation.signs box23830_7_gram58_run0 0 0 1 11 (147703915748547) false = box23830_7_gram58_left := by decide +kernel

private def box23830_7_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram58_run0 0 0 1 11 (147703915748547) true).map Grid.toRows)
private def box23830_7_gram58_right : Option (Grid 12) := box23830_7_gram58_rightRows.map Grid.ofRows
private theorem box23830_7_gram58_right_eq : splitChild? row23830Orientation.signs box23830_7_gram58_run0 0 0 1 11 (147703915748547) true = box23830_7_gram58_right := by decide +kernel

private def box23830_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram58_left.bind (run row23830Orientation.signs 32 0x60a4a072a2b0ba40a06460b2a072a091a96164b061b0b6906190a27691b576a4ba94a194a16460b2a04194b064b061b0b6906490619095407420b2534253705360b24391405194b042b091b061b0b690b390b3107385b25354b190b1b351b051))).map Grid.toRows)
private def box23830_7_gram59_run0 : Option (Grid 12) := box23830_7_gram59_run0Rows.map Grid.ofRows
private theorem box23830_7_gram59_run0_eq : (box23830_7_gram58_left.bind (run row23830Orientation.signs 32 0x60a4a072a2b0ba40a06460b2a072a091a96164b061b0b6906190a27691b576a4ba94a194a16460b2a04194b064b061b0b6906490619095407420b2534253705360b24391405194b042b091b061b0b690b390b3107385b25354b190b1b351b051)) = box23830_7_gram59_run0 := by decide +kernel

private def box23830_7_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram59_run0.bind (run row23830Orientation.signs 16 0x60a4a072a2b0ba40a06460b2a072a091a96164b061b0b6906190a27691b576a4))).map Grid.toRows)
private def box23830_7_gram59_run32 : Option (Grid 12) := box23830_7_gram59_run32Rows.map Grid.ofRows
private theorem box23830_7_gram59_run32_eq : (box23830_7_gram59_run0.bind (run row23830Orientation.signs 16 0x60a4a072a2b0ba40a06460b2a072a091a96164b061b0b6906190a27691b576a4)) = box23830_7_gram59_run32 := by decide +kernel

private theorem box23830_7_gram59_run : box23830_7_gram58_left.bind (run row23830Orientation.signs 48 0x60a4a072a2b0ba40a06460b2a072a091a96164b061b0b6906190a27691b576a4ba94a194a16460b2a04194b064b061b0b6906490619095407420b2534253705360b24391405194b042b091b061b0b690b390b3107385b25354b190b1b351b051) = box23830_7_gram59_run32 :=
  run_from_eq row23830Orientation.signs 32 16 0x60a4a072a2b0ba40a06460b2a072a091a96164b061b0b6906190a27691b576a4ba94a194a16460b2a04194b064b061b0b6906490619095407420b2534253705360b24391405194b042b091b061b0b690b390b3107385b25354b190b1b351b051 box23830_7_gram59_run0_eq (box23830_7_gram59_run32_eq)

def box23830_7_gram59 : Tree 12 := .close 48 0x60a4a072a2b0ba40a06460b2a072a091a96164b061b0b6906190a27691b576a4ba94a194a16460b2a04194b064b061b0b6906490619095407420b2534253705360b24391405194b042b091b061b0b690b390b3107385b25354b190b1b351b051
private theorem box23830_7_gram59_checked : box23830_7_gram59.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram58_left = true :=
  Tree.checkToFrom_close_eq box23830_7_gram59_run (by decide +kernel)

private def box23830_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram58_right.bind (run row23830Orientation.signs 5 0x98b18130809390b1b051))).map Grid.toRows)
private def box23830_7_gram60_run0 : Option (Grid 12) := box23830_7_gram60_run0Rows.map Grid.ofRows
private theorem box23830_7_gram60_run0_eq : (box23830_7_gram58_right.bind (run row23830Orientation.signs 5 0x98b18130809390b1b051)) = box23830_7_gram60_run0 := by decide +kernel

private theorem box23830_7_gram60_run : box23830_7_gram58_right.bind (run row23830Orientation.signs 5 0x98b18130809390b1b051) = box23830_7_gram60_run0 :=
  box23830_7_gram60_run0_eq

def box23830_7_gram60 : Tree 12 := .close 5 0x98b18130809390b1b051
private theorem box23830_7_gram60_checked : box23830_7_gram60.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram58_right = true :=
  Tree.checkToFrom_close_eq box23830_7_gram60_run (by decide +kernel)

def box23830_7_gram58 : Tree 12 := .split 7 0x3210213070328051325021505310 1 11 (147703915748547) box23830_7_gram59 box23830_7_gram60
private theorem box23830_7_gram58_checked : box23830_7_gram58.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram57_left = true :=
  Tree.checkToFrom_split_eq box23830_7_gram58_run box23830_7_gram58_left_eq box23830_7_gram58_right_eq box23830_7_gram59_checked box23830_7_gram60_checked

private def box23830_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram57_right.bind (run row23830Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box23830_7_gram61_run0 : Option (Grid 12) := box23830_7_gram61_run0Rows.map Grid.ofRows
private theorem box23830_7_gram61_run0_eq : (box23830_7_gram57_right.bind (run row23830Orientation.signs 2 0x73855310)) = box23830_7_gram61_run0 := by decide +kernel

private theorem box23830_7_gram61_run : box23830_7_gram57_right.bind (run row23830Orientation.signs 2 0x73855310) = box23830_7_gram61_run0 :=
  box23830_7_gram61_run0_eq

private def box23830_7_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram61_run0 0 0 1 11 (147703915748547) false).map Grid.toRows)
private def box23830_7_gram61_left : Option (Grid 12) := box23830_7_gram61_leftRows.map Grid.ofRows
private theorem box23830_7_gram61_left_eq : splitChild? row23830Orientation.signs box23830_7_gram61_run0 0 0 1 11 (147703915748547) false = box23830_7_gram61_left := by decide +kernel

private def box23830_7_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram61_run0 0 0 1 11 (147703915748547) true).map Grid.toRows)
private def box23830_7_gram61_right : Option (Grid 12) := box23830_7_gram61_rightRows.map Grid.ofRows
private theorem box23830_7_gram61_right_eq : splitChild? row23830Orientation.signs box23830_7_gram61_run0 0 0 1 11 (147703915748547) true = box23830_7_gram61_right := by decide +kernel

private def box23830_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram61_left.bind (run row23830Orientation.signs 5 0xa394435180b954b1b051))).map Grid.toRows)
private def box23830_7_gram62_run0 : Option (Grid 12) := box23830_7_gram62_run0Rows.map Grid.ofRows
private theorem box23830_7_gram62_run0_eq : (box23830_7_gram61_left.bind (run row23830Orientation.signs 5 0xa394435180b954b1b051)) = box23830_7_gram62_run0 := by decide +kernel

private theorem box23830_7_gram62_run : box23830_7_gram61_left.bind (run row23830Orientation.signs 5 0xa394435180b954b1b051) = box23830_7_gram62_run0 :=
  box23830_7_gram62_run0_eq

private def box23830_7_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram62_run0 0 0 0 5 (195988626297236) false).map Grid.toRows)
private def box23830_7_gram62_left : Option (Grid 12) := box23830_7_gram62_leftRows.map Grid.ofRows
private theorem box23830_7_gram62_left_eq : splitChild? row23830Orientation.signs box23830_7_gram62_run0 0 0 0 5 (195988626297236) false = box23830_7_gram62_left := by decide +kernel

private def box23830_7_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram62_run0 0 0 0 5 (195988626297236) true).map Grid.toRows)
private def box23830_7_gram62_right : Option (Grid 12) := box23830_7_gram62_rightRows.map Grid.ofRows
private theorem box23830_7_gram62_right_eq : splitChild? row23830Orientation.signs box23830_7_gram62_run0 0 0 0 5 (195988626297236) true = box23830_7_gram62_right := by decide +kernel

private def box23830_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram62_left.bind (run row23830Orientation.signs 32 0x60a4a072a09164b0b690a243a372a9616190a27676a4a19460b2a04194b064b042b091b061b0b6904250742032107385b253425370537032b3514351b0514051325021505310))).map Grid.toRows)
private def box23830_7_gram63_run0 : Option (Grid 12) := box23830_7_gram63_run0Rows.map Grid.ofRows
private theorem box23830_7_gram63_run0_eq : (box23830_7_gram62_left.bind (run row23830Orientation.signs 32 0x60a4a072a09164b0b690a243a372a9616190a27676a4a19460b2a04194b064b042b091b061b0b6904250742032107385b253425370537032b3514351b0514051325021505310)) = box23830_7_gram63_run0 := by decide +kernel

private def box23830_7_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram63_run0.bind (run row23830Orientation.signs 3 0x60a4a072a091))).map Grid.toRows)
private def box23830_7_gram63_run32 : Option (Grid 12) := box23830_7_gram63_run32Rows.map Grid.ofRows
private theorem box23830_7_gram63_run32_eq : (box23830_7_gram63_run0.bind (run row23830Orientation.signs 3 0x60a4a072a091)) = box23830_7_gram63_run32 := by decide +kernel

private theorem box23830_7_gram63_run : box23830_7_gram62_left.bind (run row23830Orientation.signs 35 0x60a4a072a09164b0b690a243a372a9616190a27676a4a19460b2a04194b064b042b091b061b0b6904250742032107385b253425370537032b3514351b0514051325021505310) = box23830_7_gram63_run32 :=
  run_from_eq row23830Orientation.signs 32 3 0x60a4a072a09164b0b690a243a372a9616190a27676a4a19460b2a04194b064b042b091b061b0b6904250742032107385b253425370537032b3514351b0514051325021505310 box23830_7_gram63_run0_eq (box23830_7_gram63_run32_eq)

def box23830_7_gram63 : Tree 12 := .close 35 0x60a4a072a09164b0b690a243a372a9616190a27676a4a19460b2a04194b064b042b091b061b0b6904250742032107385b253425370537032b3514351b0514051325021505310
private theorem box23830_7_gram63_checked : box23830_7_gram63.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram62_left = true :=
  Tree.checkToFrom_close_eq box23830_7_gram63_run (by decide +kernel)

private def box23830_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram62_right.bind (run row23830Orientation.signs 32 0x60a4a072a091a04164b0b690a164a24360b2a372a96164b061b0b690a27676a474534253705360b264b091b0b6906490321073859083b253215380537032b3514351b0514051325021505310))).map Grid.toRows)
private def box23830_7_gram64_run0 : Option (Grid 12) := box23830_7_gram64_run0Rows.map Grid.ofRows
private theorem box23830_7_gram64_run0_eq : (box23830_7_gram62_right.bind (run row23830Orientation.signs 32 0x60a4a072a091a04164b0b690a164a24360b2a372a96164b061b0b690a27676a474534253705360b264b091b0b6906490321073859083b253215380537032b3514351b0514051325021505310)) = box23830_7_gram64_run0 := by decide +kernel

private def box23830_7_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram64_run0.bind (run row23830Orientation.signs 6 0x60a4a072a091a04164b0b690))).map Grid.toRows)
private def box23830_7_gram64_run32 : Option (Grid 12) := box23830_7_gram64_run32Rows.map Grid.ofRows
private theorem box23830_7_gram64_run32_eq : (box23830_7_gram64_run0.bind (run row23830Orientation.signs 6 0x60a4a072a091a04164b0b690)) = box23830_7_gram64_run32 := by decide +kernel

private theorem box23830_7_gram64_run : box23830_7_gram62_right.bind (run row23830Orientation.signs 38 0x60a4a072a091a04164b0b690a164a24360b2a372a96164b061b0b690a27676a474534253705360b264b091b0b6906490321073859083b253215380537032b3514351b0514051325021505310) = box23830_7_gram64_run32 :=
  run_from_eq row23830Orientation.signs 32 6 0x60a4a072a091a04164b0b690a164a24360b2a372a96164b061b0b690a27676a474534253705360b264b091b0b6906490321073859083b253215380537032b3514351b0514051325021505310 box23830_7_gram64_run0_eq (box23830_7_gram64_run32_eq)

def box23830_7_gram64 : Tree 12 := .close 38 0x60a4a072a091a04164b0b690a164a24360b2a372a96164b061b0b690a27676a474534253705360b264b091b0b6906490321073859083b253215380537032b3514351b0514051325021505310
private theorem box23830_7_gram64_checked : box23830_7_gram64.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram62_right = true :=
  Tree.checkToFrom_close_eq box23830_7_gram64_run (by decide +kernel)

def box23830_7_gram62 : Tree 12 := .split 5 0xa394435180b954b1b051 0 5 (195988626297236) box23830_7_gram63 box23830_7_gram64
private theorem box23830_7_gram62_checked : box23830_7_gram62.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram61_left = true :=
  Tree.checkToFrom_split_eq box23830_7_gram62_run box23830_7_gram62_left_eq box23830_7_gram62_right_eq box23830_7_gram63_checked box23830_7_gram64_checked

private def box23830_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram61_right.bind (run row23830Orientation.signs 32 0x60a4a072a2b0ba40a094a072ba90a960a260a094a96060b2a072a091a961b6906190a27676a460b264b061b0b6907690709460b2b690749097b891b5a194709460b2b732a04194b032b0b690b720709495b37453b25360b2405132b0b690649097b8b398a1b49583b753b25398b154b190b1b351b051))).map Grid.toRows)
private def box23830_7_gram65_run0 : Option (Grid 12) := box23830_7_gram65_run0Rows.map Grid.ofRows
private theorem box23830_7_gram65_run0_eq : (box23830_7_gram61_right.bind (run row23830Orientation.signs 32 0x60a4a072a2b0ba40a094a072ba90a960a260a094a96060b2a072a091a961b6906190a27676a460b264b061b0b6907690709460b2b690749097b891b5a194709460b2b732a04194b032b0b690b720709495b37453b25360b2405132b0b690649097b8b398a1b49583b753b25398b154b190b1b351b051)) = box23830_7_gram65_run0 := by decide +kernel

private def box23830_7_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram65_run0.bind (run row23830Orientation.signs 27 0x60a4a072a2b0ba40a094a072ba90a960a260a094a96060b2a072a091a961b6906190a27676a460b264b061b0b6907690709460b2b690))).map Grid.toRows)
private def box23830_7_gram65_run32 : Option (Grid 12) := box23830_7_gram65_run32Rows.map Grid.ofRows
private theorem box23830_7_gram65_run32_eq : (box23830_7_gram65_run0.bind (run row23830Orientation.signs 27 0x60a4a072a2b0ba40a094a072ba90a960a260a094a96060b2a072a091a961b6906190a27676a460b264b061b0b6907690709460b2b690)) = box23830_7_gram65_run32 := by decide +kernel

private theorem box23830_7_gram65_run : box23830_7_gram61_right.bind (run row23830Orientation.signs 59 0x60a4a072a2b0ba40a094a072ba90a960a260a094a96060b2a072a091a961b6906190a27676a460b264b061b0b6907690709460b2b690749097b891b5a194709460b2b732a04194b032b0b690b720709495b37453b25360b2405132b0b690649097b8b398a1b49583b753b25398b154b190b1b351b051) = box23830_7_gram65_run32 :=
  run_from_eq row23830Orientation.signs 32 27 0x60a4a072a2b0ba40a094a072ba90a960a260a094a96060b2a072a091a961b6906190a27676a460b264b061b0b6907690709460b2b690749097b891b5a194709460b2b732a04194b032b0b690b720709495b37453b25360b2405132b0b690649097b8b398a1b49583b753b25398b154b190b1b351b051 box23830_7_gram65_run0_eq (box23830_7_gram65_run32_eq)

def box23830_7_gram65 : Tree 12 := .close 59 0x60a4a072a2b0ba40a094a072ba90a960a260a094a96060b2a072a091a961b6906190a27676a460b264b061b0b6907690709460b2b690749097b891b5a194709460b2b732a04194b032b0b690b720709495b37453b25360b2405132b0b690649097b8b398a1b49583b753b25398b154b190b1b351b051
private theorem box23830_7_gram65_checked : box23830_7_gram65.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram61_right = true :=
  Tree.checkToFrom_close_eq box23830_7_gram65_run (by decide +kernel)

def box23830_7_gram61 : Tree 12 := .split 2 0x73855310 1 11 (147703915748547) box23830_7_gram62 box23830_7_gram65
private theorem box23830_7_gram61_checked : box23830_7_gram61.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram57_right = true :=
  Tree.checkToFrom_split_eq box23830_7_gram61_run box23830_7_gram61_left_eq box23830_7_gram61_right_eq box23830_7_gram62_checked box23830_7_gram65_checked

def box23830_7_gram57 : Tree 12 := .split 2 0xa1b498b1 0 5 (185233882200497) box23830_7_gram58 box23830_7_gram61
private theorem box23830_7_gram57_checked : box23830_7_gram57.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram41_right = true :=
  Tree.checkToFrom_split_eq box23830_7_gram57_run box23830_7_gram57_left_eq box23830_7_gram57_right_eq box23830_7_gram58_checked box23830_7_gram61_checked

def box23830_7_gram41 : Tree 12 := .split 0 0x0 1 11 (136198705359841) box23830_7_gram42 box23830_7_gram57
private theorem box23830_7_gram41_checked : box23830_7_gram41.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram39_right = true :=
  Tree.checkToFrom_split_eq box23830_7_gram41_run box23830_7_gram41_left_eq box23830_7_gram41_right_eq box23830_7_gram42_checked box23830_7_gram57_checked

def box23830_7_gram39 : Tree 12 := .split 0 0x0 0 5 (163724394007018) box23830_7_gram40 box23830_7_gram41
private theorem box23830_7_gram39_checked : box23830_7_gram39.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram38_left = true :=
  Tree.checkToFrom_split_eq box23830_7_gram39_run box23830_7_gram39_left_eq box23830_7_gram39_right_eq box23830_7_gram40_checked box23830_7_gram41_checked

private def box23830_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram38_right.bind (run row23830Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box23830_7_gram66_run0 : Option (Grid 12) := box23830_7_gram66_run0Rows.map Grid.ofRows
private theorem box23830_7_gram66_run0_eq : (box23830_7_gram38_right.bind (run row23830Orientation.signs 1 0x98b1)) = box23830_7_gram66_run0 := by decide +kernel

private theorem box23830_7_gram66_run : box23830_7_gram38_right.bind (run row23830Orientation.signs 1 0x98b1) = box23830_7_gram66_run0 :=
  box23830_7_gram66_run0_eq

def box23830_7_gram66 : Tree 12 := .close 1 0x98b1
private theorem box23830_7_gram66_checked : box23830_7_gram66.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box23830_7_gram66_run (by decide +kernel)

def box23830_7_gram38 : Tree 12 := .split 16 0x4251502121303210215321303210215321303210215321303210215321303210 1 11 (159209126137253) box23830_7_gram39 box23830_7_gram66
theorem box23830_7_gram38_checked : box23830_7_gram38.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box23830_7_gram38_run box23830_7_gram38_left_eq box23830_7_gram38_right_eq box23830_7_gram39_checked box23830_7_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

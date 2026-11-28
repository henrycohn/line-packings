module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box06.Bounds

/-! # Gram checks for row 23830 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram0_right.bind (run row23830Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153))).map Grid.toRows)
private def box23830_6_gram38_run0 : Option (Grid 12) := box23830_6_gram38_run0Rows.map Grid.ofRows
private theorem box23830_6_gram38_run0_eq : (box23830_6_gram0_right.bind (run row23830Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153)) = box23830_6_gram38_run0 := by decide +kernel

private theorem box23830_6_gram38_run : box23830_6_gram0_right.bind (run row23830Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153) = box23830_6_gram38_run0 :=
  box23830_6_gram38_run0_eq

private def box23830_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram38_run0 0 0 1 11 (159566839092247) false).map Grid.toRows)
private def box23830_6_gram38_left : Option (Grid 12) := box23830_6_gram38_leftRows.map Grid.ofRows
private theorem box23830_6_gram38_left_eq : splitChild? row23830Orientation.signs box23830_6_gram38_run0 0 0 1 11 (159566839092247) false = box23830_6_gram38_left := by decide +kernel

private def box23830_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram38_run0 0 0 1 11 (159566839092247) true).map Grid.toRows)
private def box23830_6_gram38_right : Option (Grid 12) := box23830_6_gram38_rightRows.map Grid.ofRows
private theorem box23830_6_gram38_right_eq : splitChild? row23830Orientation.signs box23830_6_gram38_run0 0 0 1 11 (159566839092247) true = box23830_6_gram38_right := by decide +kernel

private theorem box23830_6_gram39_run : box23830_6_gram38_left.bind (run row23830Orientation.signs 0 0x0) = box23830_6_gram38_left :=
  run_from_zero row23830Orientation.signs 0 box23830_6_gram38_left

private def box23830_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram38_left 0 0 0 5 (163333357039776) false).map Grid.toRows)
private def box23830_6_gram39_left : Option (Grid 12) := box23830_6_gram39_leftRows.map Grid.ofRows
private theorem box23830_6_gram39_left_eq : splitChild? row23830Orientation.signs box23830_6_gram38_left 0 0 0 5 (163333357039776) false = box23830_6_gram39_left := by decide +kernel

private def box23830_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram38_left 0 0 0 5 (163333357039776) true).map Grid.toRows)
private def box23830_6_gram39_right : Option (Grid 12) := box23830_6_gram39_rightRows.map Grid.ofRows
private theorem box23830_6_gram39_right_eq : splitChild? row23830Orientation.signs box23830_6_gram38_left 0 0 0 5 (163333357039776) true = box23830_6_gram39_right := by decide +kernel

private def box23830_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram39_left.bind (run row23830Orientation.signs 20 0x32512130532032102153532121502130532032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box23830_6_gram40_run0 : Option (Grid 12) := box23830_6_gram40_run0Rows.map Grid.ofRows
private theorem box23830_6_gram40_run0_eq : (box23830_6_gram39_left.bind (run row23830Orientation.signs 20 0x32512130532032102153532121502130532032105021215021303210502121502130321050212150)) = box23830_6_gram40_run0 := by decide +kernel

private theorem box23830_6_gram40_run : box23830_6_gram39_left.bind (run row23830Orientation.signs 20 0x32512130532032102153532121502130532032105021215021303210502121502130321050212150) = box23830_6_gram40_run0 :=
  box23830_6_gram40_run0_eq

def box23830_6_gram40 : Tree 12 := .close 20 0x32512130532032102153532121502130532032105021215021303210502121502130321050212150
private theorem box23830_6_gram40_checked : box23830_6_gram40.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram39_left = true :=
  Tree.checkToFrom_close_eq box23830_6_gram40_run (by decide +kernel)

private theorem box23830_6_gram41_run : box23830_6_gram39_right.bind (run row23830Orientation.signs 0 0x0) = box23830_6_gram39_right :=
  run_from_zero row23830Orientation.signs 0 box23830_6_gram39_right

private def box23830_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram39_right 0 0 1 11 (136316383924535) false).map Grid.toRows)
private def box23830_6_gram41_left : Option (Grid 12) := box23830_6_gram41_leftRows.map Grid.ofRows
private theorem box23830_6_gram41_left_eq : splitChild? row23830Orientation.signs box23830_6_gram39_right 0 0 1 11 (136316383924535) false = box23830_6_gram41_left := by decide +kernel

private def box23830_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram39_right 0 0 1 11 (136316383924535) true).map Grid.toRows)
private def box23830_6_gram41_right : Option (Grid 12) := box23830_6_gram41_rightRows.map Grid.ofRows
private theorem box23830_6_gram41_right_eq : splitChild? row23830Orientation.signs box23830_6_gram39_right 0 0 1 11 (136316383924535) true = box23830_6_gram41_right := by decide +kernel

private theorem box23830_6_gram42_run : box23830_6_gram41_left.bind (run row23830Orientation.signs 0 0x0) = box23830_6_gram41_left :=
  run_from_zero row23830Orientation.signs 0 box23830_6_gram41_left

private def box23830_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram41_left 0 0 0 5 (184853645763409) false).map Grid.toRows)
private def box23830_6_gram42_left : Option (Grid 12) := box23830_6_gram42_leftRows.map Grid.ofRows
private theorem box23830_6_gram42_left_eq : splitChild? row23830Orientation.signs box23830_6_gram41_left 0 0 0 5 (184853645763409) false = box23830_6_gram42_left := by decide +kernel

private def box23830_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram41_left 0 0 0 5 (184853645763409) true).map Grid.toRows)
private def box23830_6_gram42_right : Option (Grid 12) := box23830_6_gram42_rightRows.map Grid.ofRows
private theorem box23830_6_gram42_right_eq : splitChild? row23830Orientation.signs box23830_6_gram41_left 0 0 0 5 (184853645763409) true = box23830_6_gram42_right := by decide +kernel

private def box23830_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram42_left.bind (run row23830Orientation.signs 13 0x2153213032102153213032102130321021303210703221505310))).map Grid.toRows)
private def box23830_6_gram43_run0 : Option (Grid 12) := box23830_6_gram43_run0Rows.map Grid.ofRows
private theorem box23830_6_gram43_run0_eq : (box23830_6_gram42_left.bind (run row23830Orientation.signs 13 0x2153213032102153213032102130321021303210703221505310)) = box23830_6_gram43_run0 := by decide +kernel

private theorem box23830_6_gram43_run : box23830_6_gram42_left.bind (run row23830Orientation.signs 13 0x2153213032102153213032102130321021303210703221505310) = box23830_6_gram43_run0 :=
  box23830_6_gram43_run0_eq

private def box23830_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram43_run0 0 0 1 11 (124691156340679) false).map Grid.toRows)
private def box23830_6_gram43_left : Option (Grid 12) := box23830_6_gram43_leftRows.map Grid.ofRows
private theorem box23830_6_gram43_left_eq : splitChild? row23830Orientation.signs box23830_6_gram43_run0 0 0 1 11 (124691156340679) false = box23830_6_gram43_left := by decide +kernel

private def box23830_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram43_run0 0 0 1 11 (124691156340679) true).map Grid.toRows)
private def box23830_6_gram43_right : Option (Grid 12) := box23830_6_gram43_rightRows.map Grid.ofRows
private theorem box23830_6_gram43_right_eq : splitChild? row23830Orientation.signs box23830_6_gram43_run0 0 0 1 11 (124691156340679) true = box23830_6_gram43_right := by decide +kernel

private def box23830_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram43_left.bind (run row23830Orientation.signs 16 0x94a6a940a072a27676a494b064b074204253705343514051b690738554b1b051))).map Grid.toRows)
private def box23830_6_gram44_run0 : Option (Grid 12) := box23830_6_gram44_run0Rows.map Grid.ofRows
private theorem box23830_6_gram44_run0_eq : (box23830_6_gram43_left.bind (run row23830Orientation.signs 16 0x94a6a940a072a27676a494b064b074204253705343514051b690738554b1b051)) = box23830_6_gram44_run0 := by decide +kernel

private theorem box23830_6_gram44_run : box23830_6_gram43_left.bind (run row23830Orientation.signs 16 0x94a6a940a072a27676a494b064b074204253705343514051b690738554b1b051) = box23830_6_gram44_run0 :=
  box23830_6_gram44_run0_eq

def box23830_6_gram44 : Tree 12 := .close 16 0x94a6a940a072a27676a494b064b074204253705343514051b690738554b1b051
private theorem box23830_6_gram44_checked : box23830_6_gram44.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram43_left = true :=
  Tree.checkToFrom_close_eq box23830_6_gram44_run (by decide +kernel)

private def box23830_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram43_right.bind (run row23830Orientation.signs 32 0x90a6a09660a4a094a072a2b1ba60a960ba40a940a072a091a961a041a27676a4a194a16494b064b061907420b25370534251405142b091b061b0b690b390b310738554b1b251b05121303210))).map Grid.toRows)
private def box23830_6_gram45_run0 : Option (Grid 12) := box23830_6_gram45_run0Rows.map Grid.ofRows
private theorem box23830_6_gram45_run0_eq : (box23830_6_gram43_right.bind (run row23830Orientation.signs 32 0x90a6a09660a4a094a072a2b1ba60a960ba40a940a072a091a961a041a27676a4a194a16494b064b061907420b25370534251405142b091b061b0b690b390b310738554b1b251b05121303210)) = box23830_6_gram45_run0 := by decide +kernel

private def box23830_6_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram45_run0.bind (run row23830Orientation.signs 6 0x90a6a09660a4a094a072a2b1))).map Grid.toRows)
private def box23830_6_gram45_run32 : Option (Grid 12) := box23830_6_gram45_run32Rows.map Grid.ofRows
private theorem box23830_6_gram45_run32_eq : (box23830_6_gram45_run0.bind (run row23830Orientation.signs 6 0x90a6a09660a4a094a072a2b1)) = box23830_6_gram45_run32 := by decide +kernel

private theorem box23830_6_gram45_run : box23830_6_gram43_right.bind (run row23830Orientation.signs 38 0x90a6a09660a4a094a072a2b1ba60a960ba40a940a072a091a961a041a27676a4a194a16494b064b061907420b25370534251405142b091b061b0b690b390b310738554b1b251b05121303210) = box23830_6_gram45_run32 :=
  run_from_eq row23830Orientation.signs 32 6 0x90a6a09660a4a094a072a2b1ba60a960ba40a940a072a091a961a041a27676a4a194a16494b064b061907420b25370534251405142b091b061b0b690b390b310738554b1b251b05121303210 box23830_6_gram45_run0_eq (box23830_6_gram45_run32_eq)

def box23830_6_gram45 : Tree 12 := .close 38 0x90a6a09660a4a094a072a2b1ba60a960ba40a940a072a091a961a041a27676a4a194a16494b064b061907420b25370534251405142b091b061b0b690b390b310738554b1b251b05121303210
private theorem box23830_6_gram45_checked : box23830_6_gram45.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram43_right = true :=
  Tree.checkToFrom_close_eq box23830_6_gram45_run (by decide +kernel)

def box23830_6_gram43 : Tree 12 := .split 13 0x2153213032102153213032102130321021303210703221505310 1 11 (124691156340679) box23830_6_gram44 box23830_6_gram45
private theorem box23830_6_gram43_checked : box23830_6_gram43.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram42_left = true :=
  Tree.checkToFrom_split_eq box23830_6_gram43_run box23830_6_gram43_left_eq box23830_6_gram43_right_eq box23830_6_gram44_checked box23830_6_gram45_checked

private def box23830_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram42_right.bind (run row23830Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box23830_6_gram46_run0 : Option (Grid 12) := box23830_6_gram46_run0Rows.map Grid.ofRows
private theorem box23830_6_gram46_run0_eq : (box23830_6_gram42_right.bind (run row23830Orientation.signs 2 0x73855310)) = box23830_6_gram46_run0 := by decide +kernel

private theorem box23830_6_gram46_run : box23830_6_gram42_right.bind (run row23830Orientation.signs 2 0x73855310) = box23830_6_gram46_run0 :=
  box23830_6_gram46_run0_eq

private def box23830_6_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram46_run0 0 0 1 11 (124691156340679) false).map Grid.toRows)
private def box23830_6_gram46_left : Option (Grid 12) := box23830_6_gram46_leftRows.map Grid.ofRows
private theorem box23830_6_gram46_left_eq : splitChild? row23830Orientation.signs box23830_6_gram46_run0 0 0 1 11 (124691156340679) false = box23830_6_gram46_left := by decide +kernel

private def box23830_6_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram46_run0 0 0 1 11 (124691156340679) true).map Grid.toRows)
private def box23830_6_gram46_right : Option (Grid 12) := box23830_6_gram46_rightRows.map Grid.ofRows
private theorem box23830_6_gram46_right_eq : splitChild? row23830Orientation.signs box23830_6_gram46_run0 0 0 1 11 (124691156340679) true = box23830_6_gram46_right := by decide +kernel

private def box23830_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram46_left.bind (run row23830Orientation.signs 5 0xa394405198b354b1b351))).map Grid.toRows)
private def box23830_6_gram47_run0 : Option (Grid 12) := box23830_6_gram47_run0Rows.map Grid.ofRows
private theorem box23830_6_gram47_run0_eq : (box23830_6_gram46_left.bind (run row23830Orientation.signs 5 0xa394405198b354b1b351)) = box23830_6_gram47_run0 := by decide +kernel

private theorem box23830_6_gram47_run : box23830_6_gram46_left.bind (run row23830Orientation.signs 5 0xa394405198b354b1b351) = box23830_6_gram47_run0 :=
  box23830_6_gram47_run0_eq

private def box23830_6_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram47_run0 0 0 0 5 (195613790125226) false).map Grid.toRows)
private def box23830_6_gram47_left : Option (Grid 12) := box23830_6_gram47_leftRows.map Grid.ofRows
private theorem box23830_6_gram47_left_eq : splitChild? row23830Orientation.signs box23830_6_gram47_run0 0 0 0 5 (195613790125226) false = box23830_6_gram47_left := by decide +kernel

private def box23830_6_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram47_run0 0 0 0 5 (195613790125226) true).map Grid.toRows)
private def box23830_6_gram47_right : Option (Grid 12) := box23830_6_gram47_rightRows.map Grid.ofRows
private theorem box23830_6_gram47_right_eq : splitChild? row23830Orientation.signs box23830_6_gram47_run0 0 0 0 5 (195613790125226) true = box23830_6_gram47_right := by decide +kernel

private def box23830_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram47_left.bind (run row23830Orientation.signs 16 0x94a6a940a072a27676a494b064b0b69074204253705370324351b05140513250))).map Grid.toRows)
private def box23830_6_gram48_run0 : Option (Grid 12) := box23830_6_gram48_run0Rows.map Grid.ofRows
private theorem box23830_6_gram48_run0_eq : (box23830_6_gram47_left.bind (run row23830Orientation.signs 16 0x94a6a940a072a27676a494b064b0b69074204253705370324351b05140513250)) = box23830_6_gram48_run0 := by decide +kernel

private theorem box23830_6_gram48_run : box23830_6_gram47_left.bind (run row23830Orientation.signs 16 0x94a6a940a072a27676a494b064b0b69074204253705370324351b05140513250) = box23830_6_gram48_run0 :=
  box23830_6_gram48_run0_eq

def box23830_6_gram48 : Tree 12 := .close 16 0x94a6a940a072a27676a494b064b0b69074204253705370324351b05140513250
private theorem box23830_6_gram48_checked : box23830_6_gram48.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram47_left = true :=
  Tree.checkToFrom_close_eq box23830_6_gram48_run (by decide +kernel)

private def box23830_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram47_right.bind (run row23830Orientation.signs 20 0x94a6a940a072a243a372703294b064b0b6903210738590834253215380534351b051325021505310))).map Grid.toRows)
private def box23830_6_gram49_run0 : Option (Grid 12) := box23830_6_gram49_run0Rows.map Grid.ofRows
private theorem box23830_6_gram49_run0_eq : (box23830_6_gram47_right.bind (run row23830Orientation.signs 20 0x94a6a940a072a243a372703294b064b0b6903210738590834253215380534351b051325021505310)) = box23830_6_gram49_run0 := by decide +kernel

private theorem box23830_6_gram49_run : box23830_6_gram47_right.bind (run row23830Orientation.signs 20 0x94a6a940a072a243a372703294b064b0b6903210738590834253215380534351b051325021505310) = box23830_6_gram49_run0 :=
  box23830_6_gram49_run0_eq

def box23830_6_gram49 : Tree 12 := .close 20 0x94a6a940a072a243a372703294b064b0b6903210738590834253215380534351b051325021505310
private theorem box23830_6_gram49_checked : box23830_6_gram49.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram47_right = true :=
  Tree.checkToFrom_close_eq box23830_6_gram49_run (by decide +kernel)

def box23830_6_gram47 : Tree 12 := .split 5 0xa394405198b354b1b351 0 5 (195613790125226) box23830_6_gram48 box23830_6_gram49
private theorem box23830_6_gram47_checked : box23830_6_gram47.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram46_left = true :=
  Tree.checkToFrom_split_eq box23830_6_gram47_run box23830_6_gram47_left_eq box23830_6_gram47_right_eq box23830_6_gram48_checked box23830_6_gram49_checked

private def box23830_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram46_right.bind (run row23830Orientation.signs 7 0xa541a394a1944351a1b498b154b1))).map Grid.toRows)
private def box23830_6_gram50_run0 : Option (Grid 12) := box23830_6_gram50_run0Rows.map Grid.ofRows
private theorem box23830_6_gram50_run0_eq : (box23830_6_gram46_right.bind (run row23830Orientation.signs 7 0xa541a394a1944351a1b498b154b1)) = box23830_6_gram50_run0 := by decide +kernel

private theorem box23830_6_gram50_run : box23830_6_gram46_right.bind (run row23830Orientation.signs 7 0xa541a394a1944351a1b498b154b1) = box23830_6_gram50_run0 :=
  box23830_6_gram50_run0_eq

private def box23830_6_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram50_run0 0 0 0 5 (195613790125226) false).map Grid.toRows)
private def box23830_6_gram50_left : Option (Grid 12) := box23830_6_gram50_leftRows.map Grid.ofRows
private theorem box23830_6_gram50_left_eq : splitChild? row23830Orientation.signs box23830_6_gram50_run0 0 0 0 5 (195613790125226) false = box23830_6_gram50_left := by decide +kernel

private def box23830_6_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram50_run0 0 0 0 5 (195613790125226) true).map Grid.toRows)
private def box23830_6_gram50_right : Option (Grid 12) := box23830_6_gram50_rightRows.map Grid.ofRows
private theorem box23830_6_gram50_right_eq : splitChild? row23830Orientation.signs box23830_6_gram50_run0 0 0 0 5 (195613790125226) true = box23830_6_gram50_right := by decide +kernel

private def box23830_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram50_left.bind (run row23830Orientation.signs 29 0x42a6a296a2b1ba40a940924042a6a07242537053a243a37294b064b0b69032107385a3754253a543a37270324351b251b0514051325021505310))).map Grid.toRows)
private def box23830_6_gram51_run0 : Option (Grid 12) := box23830_6_gram51_run0Rows.map Grid.ofRows
private theorem box23830_6_gram51_run0_eq : (box23830_6_gram50_left.bind (run row23830Orientation.signs 29 0x42a6a296a2b1ba40a940924042a6a07242537053a243a37294b064b0b69032107385a3754253a543a37270324351b251b0514051325021505310)) = box23830_6_gram51_run0 := by decide +kernel

private theorem box23830_6_gram51_run : box23830_6_gram50_left.bind (run row23830Orientation.signs 29 0x42a6a296a2b1ba40a940924042a6a07242537053a243a37294b064b0b69032107385a3754253a543a37270324351b251b0514051325021505310) = box23830_6_gram51_run0 :=
  box23830_6_gram51_run0_eq

def box23830_6_gram51 : Tree 12 := .close 29 0x42a6a296a2b1ba40a940924042a6a07242537053a243a37294b064b0b69032107385a3754253a543a37270324351b251b0514051325021505310
private theorem box23830_6_gram51_checked : box23830_6_gram51.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram50_left = true :=
  Tree.checkToFrom_close_eq box23830_6_gram51_run (by decide +kernel)

private def box23830_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram50_right.bind (run row23830Orientation.signs 32 0x42a6a29664b0b690a940924042a6a24360b2a372a07264b0b690b25342537053a243a37294b032107385a3759083425321538053a543a3727032b3514351b0514051325021505310))).map Grid.toRows)
private def box23830_6_gram52_run0 : Option (Grid 12) := box23830_6_gram52_run0Rows.map Grid.ofRows
private theorem box23830_6_gram52_run0_eq : (box23830_6_gram50_right.bind (run row23830Orientation.signs 32 0x42a6a29664b0b690a940924042a6a24360b2a372a07264b0b690b25342537053a243a37294b032107385a3759083425321538053a543a3727032b3514351b0514051325021505310)) = box23830_6_gram52_run0 := by decide +kernel

private def box23830_6_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram52_run0.bind (run row23830Orientation.signs 4 0x42a6a29664b0b690))).map Grid.toRows)
private def box23830_6_gram52_run32 : Option (Grid 12) := box23830_6_gram52_run32Rows.map Grid.ofRows
private theorem box23830_6_gram52_run32_eq : (box23830_6_gram52_run0.bind (run row23830Orientation.signs 4 0x42a6a29664b0b690)) = box23830_6_gram52_run32 := by decide +kernel

private theorem box23830_6_gram52_run : box23830_6_gram50_right.bind (run row23830Orientation.signs 36 0x42a6a29664b0b690a940924042a6a24360b2a372a07264b0b690b25342537053a243a37294b032107385a3759083425321538053a543a3727032b3514351b0514051325021505310) = box23830_6_gram52_run32 :=
  run_from_eq row23830Orientation.signs 32 4 0x42a6a29664b0b690a940924042a6a24360b2a372a07264b0b690b25342537053a243a37294b032107385a3759083425321538053a543a3727032b3514351b0514051325021505310 box23830_6_gram52_run0_eq (box23830_6_gram52_run32_eq)

def box23830_6_gram52 : Tree 12 := .close 36 0x42a6a29664b0b690a940924042a6a24360b2a372a07264b0b690b25342537053a243a37294b032107385a3759083425321538053a543a3727032b3514351b0514051325021505310
private theorem box23830_6_gram52_checked : box23830_6_gram52.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram50_right = true :=
  Tree.checkToFrom_close_eq box23830_6_gram52_run (by decide +kernel)

def box23830_6_gram50 : Tree 12 := .split 7 0xa541a394a1944351a1b498b154b1 0 5 (195613790125226) box23830_6_gram51 box23830_6_gram52
private theorem box23830_6_gram50_checked : box23830_6_gram50.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram46_right = true :=
  Tree.checkToFrom_split_eq box23830_6_gram50_run box23830_6_gram50_left_eq box23830_6_gram50_right_eq box23830_6_gram51_checked box23830_6_gram52_checked

def box23830_6_gram46 : Tree 12 := .split 2 0x73855310 1 11 (124691156340679) box23830_6_gram47 box23830_6_gram50
private theorem box23830_6_gram46_checked : box23830_6_gram46.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram42_right = true :=
  Tree.checkToFrom_split_eq box23830_6_gram46_run box23830_6_gram46_left_eq box23830_6_gram46_right_eq box23830_6_gram47_checked box23830_6_gram50_checked

def box23830_6_gram42 : Tree 12 := .split 0 0x0 0 5 (184853645763409) box23830_6_gram43 box23830_6_gram46
private theorem box23830_6_gram42_checked : box23830_6_gram42.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram41_left = true :=
  Tree.checkToFrom_split_eq box23830_6_gram42_run box23830_6_gram42_left_eq box23830_6_gram42_right_eq box23830_6_gram43_checked box23830_6_gram46_checked

private def box23830_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram41_right.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_6_gram53_run0 : Option (Grid 12) := box23830_6_gram53_run0Rows.map Grid.ofRows
private theorem box23830_6_gram53_run0_eq : (box23830_6_gram41_right.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_6_gram53_run0 := by decide +kernel

private theorem box23830_6_gram53_run : box23830_6_gram41_right.bind (run row23830Orientation.signs 1 0x54b1) = box23830_6_gram53_run0 :=
  box23830_6_gram53_run0_eq

private def box23830_6_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram53_run0 0 0 0 5 (184853645763409) false).map Grid.toRows)
private def box23830_6_gram53_left : Option (Grid 12) := box23830_6_gram53_leftRows.map Grid.ofRows
private theorem box23830_6_gram53_left_eq : splitChild? row23830Orientation.signs box23830_6_gram53_run0 0 0 0 5 (184853645763409) false = box23830_6_gram53_left := by decide +kernel

private def box23830_6_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram53_run0 0 0 0 5 (184853645763409) true).map Grid.toRows)
private def box23830_6_gram53_right : Option (Grid 12) := box23830_6_gram53_rightRows.map Grid.ofRows
private theorem box23830_6_gram53_right_eq : splitChild? row23830Orientation.signs box23830_6_gram53_run0 0 0 0 5 (184853645763409) true = box23830_6_gram53_right := by decide +kernel

private def box23830_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram53_left.bind (run row23830Orientation.signs 25 0x7385215360b27532213032107385b253753221303210738561b0b690b39021303210703290b1b351b0514051215095405310))).map Grid.toRows)
private def box23830_6_gram54_run0 : Option (Grid 12) := box23830_6_gram54_run0Rows.map Grid.ofRows
private theorem box23830_6_gram54_run0_eq : (box23830_6_gram53_left.bind (run row23830Orientation.signs 25 0x7385215360b27532213032107385b253753221303210738561b0b690b39021303210703290b1b351b0514051215095405310)) = box23830_6_gram54_run0 := by decide +kernel

private theorem box23830_6_gram54_run : box23830_6_gram53_left.bind (run row23830Orientation.signs 25 0x7385215360b27532213032107385b253753221303210738561b0b690b39021303210703290b1b351b0514051215095405310) = box23830_6_gram54_run0 :=
  box23830_6_gram54_run0_eq

private def box23830_6_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram54_run0 0 0 1 11 (147941611508391) false).map Grid.toRows)
private def box23830_6_gram54_left : Option (Grid 12) := box23830_6_gram54_leftRows.map Grid.ofRows
private theorem box23830_6_gram54_left_eq : splitChild? row23830Orientation.signs box23830_6_gram54_run0 0 0 1 11 (147941611508391) false = box23830_6_gram54_left := by decide +kernel

private def box23830_6_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram54_run0 0 0 1 11 (147941611508391) true).map Grid.toRows)
private def box23830_6_gram54_right : Option (Grid 12) := box23830_6_gram54_rightRows.map Grid.ofRows
private theorem box23830_6_gram54_right_eq : splitChild? row23830Orientation.signs box23830_6_gram54_run0 0 0 1 11 (147941611508391) true = box23830_6_gram54_right := by decide +kernel

private def box23830_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram54_left.bind (run row23830Orientation.signs 32 0x60a4a07264b0a2b0b690ba40ba94a06460b2a072a091a961a04194b064b0b690a27676a4a1647453b253705360b2753243914351405164b091b061b0b6906490b3906190b31091b57385b25360b2753254b190b1b051b6903210))).map Grid.toRows)
private def box23830_6_gram55_run0 : Option (Grid 12) := box23830_6_gram55_run0Rows.map Grid.ofRows
private theorem box23830_6_gram55_run0_eq : (box23830_6_gram54_left.bind (run row23830Orientation.signs 32 0x60a4a07264b0a2b0b690ba40ba94a06460b2a072a091a961a04194b064b0b690a27676a4a1647453b253705360b2753243914351405164b091b061b0b6906490b3906190b31091b57385b25360b2753254b190b1b051b6903210)) = box23830_6_gram55_run0 := by decide +kernel

private def box23830_6_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram55_run0.bind (run row23830Orientation.signs 13 0x60a4a07264b0a2b0b690ba40ba94a06460b2a072a091a961a041))).map Grid.toRows)
private def box23830_6_gram55_run32 : Option (Grid 12) := box23830_6_gram55_run32Rows.map Grid.ofRows
private theorem box23830_6_gram55_run32_eq : (box23830_6_gram55_run0.bind (run row23830Orientation.signs 13 0x60a4a07264b0a2b0b690ba40ba94a06460b2a072a091a961a041)) = box23830_6_gram55_run32 := by decide +kernel

private theorem box23830_6_gram55_run : box23830_6_gram54_left.bind (run row23830Orientation.signs 45 0x60a4a07264b0a2b0b690ba40ba94a06460b2a072a091a961a04194b064b0b690a27676a4a1647453b253705360b2753243914351405164b091b061b0b6906490b3906190b31091b57385b25360b2753254b190b1b051b6903210) = box23830_6_gram55_run32 :=
  run_from_eq row23830Orientation.signs 32 13 0x60a4a07264b0a2b0b690ba40ba94a06460b2a072a091a961a04194b064b0b690a27676a4a1647453b253705360b2753243914351405164b091b061b0b6906490b3906190b31091b57385b25360b2753254b190b1b051b6903210 box23830_6_gram55_run0_eq (box23830_6_gram55_run32_eq)

def box23830_6_gram55 : Tree 12 := .close 45 0x60a4a07264b0a2b0b690ba40ba94a06460b2a072a091a961a04194b064b0b690a27676a4a1647453b253705360b2753243914351405164b091b061b0b6906490b3906190b31091b57385b25360b2753254b190b1b051b6903210
private theorem box23830_6_gram55_checked : box23830_6_gram55.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram54_left = true :=
  Tree.checkToFrom_close_eq box23830_6_gram55_run (by decide +kernel)

private def box23830_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram54_right.bind (run row23830Orientation.signs 5 0x98b18130809398b190b1))).map Grid.toRows)
private def box23830_6_gram56_run0 : Option (Grid 12) := box23830_6_gram56_run0Rows.map Grid.ofRows
private theorem box23830_6_gram56_run0_eq : (box23830_6_gram54_right.bind (run row23830Orientation.signs 5 0x98b18130809398b190b1)) = box23830_6_gram56_run0 := by decide +kernel

private theorem box23830_6_gram56_run : box23830_6_gram54_right.bind (run row23830Orientation.signs 5 0x98b18130809398b190b1) = box23830_6_gram56_run0 :=
  box23830_6_gram56_run0_eq

def box23830_6_gram56 : Tree 12 := .close 5 0x98b18130809398b190b1
private theorem box23830_6_gram56_checked : box23830_6_gram56.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram54_right = true :=
  Tree.checkToFrom_close_eq box23830_6_gram56_run (by decide +kernel)

def box23830_6_gram54 : Tree 12 := .split 25 0x7385215360b27532213032107385b253753221303210738561b0b690b39021303210703290b1b351b0514051215095405310 1 11 (147941611508391) box23830_6_gram55 box23830_6_gram56
private theorem box23830_6_gram54_checked : box23830_6_gram54.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram53_left = true :=
  Tree.checkToFrom_split_eq box23830_6_gram54_run box23830_6_gram54_left_eq box23830_6_gram54_right_eq box23830_6_gram55_checked box23830_6_gram56_checked

private def box23830_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram53_right.bind (run row23830Orientation.signs 10 0xb253b690321073852153b351b051405121505310))).map Grid.toRows)
private def box23830_6_gram57_run0 : Option (Grid 12) := box23830_6_gram57_run0Rows.map Grid.ofRows
private theorem box23830_6_gram57_run0_eq : (box23830_6_gram53_right.bind (run row23830Orientation.signs 10 0xb253b690321073852153b351b051405121505310)) = box23830_6_gram57_run0 := by decide +kernel

private theorem box23830_6_gram57_run : box23830_6_gram53_right.bind (run row23830Orientation.signs 10 0xb253b690321073852153b351b051405121505310) = box23830_6_gram57_run0 :=
  box23830_6_gram57_run0_eq

private def box23830_6_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram57_run0 0 0 1 11 (147941611508391) false).map Grid.toRows)
private def box23830_6_gram57_left : Option (Grid 12) := box23830_6_gram57_leftRows.map Grid.ofRows
private theorem box23830_6_gram57_left_eq : splitChild? row23830Orientation.signs box23830_6_gram57_run0 0 0 1 11 (147941611508391) false = box23830_6_gram57_left := by decide +kernel

private def box23830_6_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram57_run0 0 0 1 11 (147941611508391) true).map Grid.toRows)
private def box23830_6_gram57_right : Option (Grid 12) := box23830_6_gram57_rightRows.map Grid.ofRows
private theorem box23830_6_gram57_right_eq : splitChild? row23830Orientation.signs box23830_6_gram57_run0 0 0 1 11 (147941611508391) true = box23830_6_gram57_right := by decide +kernel

private def box23830_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram57_left.bind (run row23830Orientation.signs 18 0x60b2b69060b2b69060b2b69060b27094405194b0b69097b898b3b253b73254b1b351b051))).map Grid.toRows)
private def box23830_6_gram58_run0 : Option (Grid 12) := box23830_6_gram58_run0Rows.map Grid.ofRows
private theorem box23830_6_gram58_run0_eq : (box23830_6_gram57_left.bind (run row23830Orientation.signs 18 0x60b2b69060b2b69060b2b69060b27094405194b0b69097b898b3b253b73254b1b351b051)) = box23830_6_gram58_run0 := by decide +kernel

private theorem box23830_6_gram58_run : box23830_6_gram57_left.bind (run row23830Orientation.signs 18 0x60b2b69060b2b69060b2b69060b27094405194b0b69097b898b3b253b73254b1b351b051) = box23830_6_gram58_run0 :=
  box23830_6_gram58_run0_eq

private def box23830_6_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram58_run0 0 0 0 5 (195613790125226) false).map Grid.toRows)
private def box23830_6_gram58_left : Option (Grid 12) := box23830_6_gram58_leftRows.map Grid.ofRows
private theorem box23830_6_gram58_left_eq : splitChild? row23830Orientation.signs box23830_6_gram58_run0 0 0 0 5 (195613790125226) false = box23830_6_gram58_left := by decide +kernel

private def box23830_6_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram58_run0 0 0 0 5 (195613790125226) true).map Grid.toRows)
private def box23830_6_gram58_right : Option (Grid 12) := box23830_6_gram58_rightRows.map Grid.ofRows
private theorem box23830_6_gram58_right_eq : splitChild? row23830Orientation.signs box23830_6_gram58_run0 0 0 0 5 (195613790125226) true = box23830_6_gram58_right := by decide +kernel

private def box23830_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram58_left.bind (run row23830Orientation.signs 32 0xa054a543a372a072a562654164b0a3b0a2b061b0b6a064a0b6906190ba40542042a774a6a27676a460a4a06460b2a0727691a091a961a04164b061b0b6906190742097b842a6a27691b576a47194a164745360b2b73294b064b061b0b69042509540b7207120321097b891b5738598b3b753b25342537053b3514351b05140513250215095405310))).map Grid.toRows)
private def box23830_6_gram59_run0 : Option (Grid 12) := box23830_6_gram59_run0Rows.map Grid.ofRows
private theorem box23830_6_gram59_run0_eq : (box23830_6_gram58_left.bind (run row23830Orientation.signs 32 0xa054a543a372a072a562654164b0a3b0a2b061b0b6a064a0b6906190ba40542042a774a6a27676a460a4a06460b2a0727691a091a961a04164b061b0b6906190742097b842a6a27691b576a47194a164745360b2b73294b064b061b0b69042509540b7207120321097b891b5738598b3b753b25342537053b3514351b05140513250215095405310)) = box23830_6_gram59_run0 := by decide +kernel

private def box23830_6_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram59_run0.bind (run row23830Orientation.signs 32 0xa054a543a372a072a562654164b0a3b0a2b061b0b6a064a0b6906190ba40542042a774a6a27676a460a4a06460b2a0727691a091a961a04164b061b0b6906190742097b842a6a276))).map Grid.toRows)
private def box23830_6_gram59_run32 : Option (Grid 12) := box23830_6_gram59_run32Rows.map Grid.ofRows
private theorem box23830_6_gram59_run32_eq : (box23830_6_gram59_run0.bind (run row23830Orientation.signs 32 0xa054a543a372a072a562654164b0a3b0a2b061b0b6a064a0b6906190ba40542042a774a6a27676a460a4a06460b2a0727691a091a961a04164b061b0b6906190742097b842a6a276)) = box23830_6_gram59_run32 := by decide +kernel

private def box23830_6_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram59_run32.bind (run row23830Orientation.signs 4 0xa054a543a372a072))).map Grid.toRows)
private def box23830_6_gram59_run64 : Option (Grid 12) := box23830_6_gram59_run64Rows.map Grid.ofRows
private theorem box23830_6_gram59_run64_eq : (box23830_6_gram59_run32.bind (run row23830Orientation.signs 4 0xa054a543a372a072)) = box23830_6_gram59_run64 := by decide +kernel

private theorem box23830_6_gram59_run : box23830_6_gram58_left.bind (run row23830Orientation.signs 68 0xa054a543a372a072a562654164b0a3b0a2b061b0b6a064a0b6906190ba40542042a774a6a27676a460a4a06460b2a0727691a091a961a04164b061b0b6906190742097b842a6a27691b576a47194a164745360b2b73294b064b061b0b69042509540b7207120321097b891b5738598b3b753b25342537053b3514351b05140513250215095405310) = box23830_6_gram59_run64 :=
  run_from_eq row23830Orientation.signs 32 36 0xa054a543a372a072a562654164b0a3b0a2b061b0b6a064a0b6906190ba40542042a774a6a27676a460a4a06460b2a0727691a091a961a04164b061b0b6906190742097b842a6a27691b576a47194a164745360b2b73294b064b061b0b69042509540b7207120321097b891b5738598b3b753b25342537053b3514351b05140513250215095405310 box23830_6_gram59_run0_eq (run_from_eq row23830Orientation.signs 32 4 0xa054a543a372a072a562654164b0a3b0a2b061b0b6a064a0b6906190ba40542042a774a6a27676a460a4a06460b2a0727691a091a961a04164b061b0b6906190742097b842a6a276 box23830_6_gram59_run32_eq (box23830_6_gram59_run64_eq))

def box23830_6_gram59 : Tree 12 := .close 68 0xa054a543a372a072a562654164b0a3b0a2b061b0b6a064a0b6906190ba40542042a774a6a27676a460a4a06460b2a0727691a091a961a04164b061b0b6906190742097b842a6a27691b576a47194a164745360b2b73294b064b061b0b69042509540b7207120321097b891b5738598b3b753b25342537053b3514351b05140513250215095405310
private theorem box23830_6_gram59_checked : box23830_6_gram59.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram58_left = true :=
  Tree.checkToFrom_close_eq box23830_6_gram59_run (by decide +kernel)

private def box23830_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram58_right.bind (run row23830Orientation.signs 29 0x60a4a072a091a961a04164b061b0b690a27676a4a194a1647453705360b264b091b061b0b69064909083b253805360b2b3514351b05140515310))).map Grid.toRows)
private def box23830_6_gram60_run0 : Option (Grid 12) := box23830_6_gram60_run0Rows.map Grid.ofRows
private theorem box23830_6_gram60_run0_eq : (box23830_6_gram58_right.bind (run row23830Orientation.signs 29 0x60a4a072a091a961a04164b061b0b690a27676a4a194a1647453705360b264b091b061b0b69064909083b253805360b2b3514351b05140515310)) = box23830_6_gram60_run0 := by decide +kernel

private theorem box23830_6_gram60_run : box23830_6_gram58_right.bind (run row23830Orientation.signs 29 0x60a4a072a091a961a04164b061b0b690a27676a4a194a1647453705360b264b091b061b0b69064909083b253805360b2b3514351b05140515310) = box23830_6_gram60_run0 :=
  box23830_6_gram60_run0_eq

def box23830_6_gram60 : Tree 12 := .close 29 0x60a4a072a091a961a04164b061b0b690a27676a4a194a1647453705360b264b091b061b0b69064909083b253805360b2b3514351b05140515310
private theorem box23830_6_gram60_checked : box23830_6_gram60.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram58_right = true :=
  Tree.checkToFrom_close_eq box23830_6_gram60_run (by decide +kernel)

def box23830_6_gram58 : Tree 12 := .split 18 0x60b2b69060b2b69060b2b69060b27094405194b0b69097b898b3b253b73254b1b351b051 0 5 (195613790125226) box23830_6_gram59 box23830_6_gram60
private theorem box23830_6_gram58_checked : box23830_6_gram58.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram57_left = true :=
  Tree.checkToFrom_split_eq box23830_6_gram58_run box23830_6_gram58_left_eq box23830_6_gram58_right_eq box23830_6_gram59_checked box23830_6_gram60_checked

private def box23830_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram57_right.bind (run row23830Orientation.signs 32 0x94a6a975a594a56264b0b690a960a2606540651064a997b8a09460b2a072b6906190a960b720a27676a4709460b2a072a091a961a54164b061b0b690769074906190954097b8a27691b576a4a19460b2b73294b064b032b061b0b6907690749064909540b72097b87094b25360b2b73240519541a04194b032b0b69097b8b398a1b4b7537453b25360b298b154b1b351b051))).map Grid.toRows)
private def box23830_6_gram61_run0 : Option (Grid 12) := box23830_6_gram61_run0Rows.map Grid.ofRows
private theorem box23830_6_gram61_run0_eq : (box23830_6_gram57_right.bind (run row23830Orientation.signs 32 0x94a6a975a594a56264b0b690a960a2606540651064a997b8a09460b2a072b6906190a960b720a27676a4709460b2a072a091a961a54164b061b0b690769074906190954097b8a27691b576a4a19460b2b73294b064b032b061b0b6907690749064909540b72097b87094b25360b2b73240519541a04194b032b0b69097b8b398a1b4b7537453b25360b298b154b1b351b051)) = box23830_6_gram61_run0 := by decide +kernel

private def box23830_6_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram61_run0.bind (run row23830Orientation.signs 32 0x94a6a975a594a56264b0b690a960a2606540651064a997b8a09460b2a072b6906190a960b720a27676a4709460b2a072a091a961a54164b061b0b690769074906190954097b8a27691b576a4a19460b2b732))).map Grid.toRows)
private def box23830_6_gram61_run32 : Option (Grid 12) := box23830_6_gram61_run32Rows.map Grid.ofRows
private theorem box23830_6_gram61_run32_eq : (box23830_6_gram61_run0.bind (run row23830Orientation.signs 32 0x94a6a975a594a56264b0b690a960a2606540651064a997b8a09460b2a072b6906190a960b720a27676a4709460b2a072a091a961a54164b061b0b690769074906190954097b8a27691b576a4a19460b2b732)) = box23830_6_gram61_run32 := by decide +kernel

private def box23830_6_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram61_run32.bind (run row23830Orientation.signs 9 0x94a6a975a594a56264b0b690a960a2606540))).map Grid.toRows)
private def box23830_6_gram61_run64 : Option (Grid 12) := box23830_6_gram61_run64Rows.map Grid.ofRows
private theorem box23830_6_gram61_run64_eq : (box23830_6_gram61_run32.bind (run row23830Orientation.signs 9 0x94a6a975a594a56264b0b690a960a2606540)) = box23830_6_gram61_run64 := by decide +kernel

private theorem box23830_6_gram61_run : box23830_6_gram57_right.bind (run row23830Orientation.signs 73 0x94a6a975a594a56264b0b690a960a2606540651064a997b8a09460b2a072b6906190a960b720a27676a4709460b2a072a091a961a54164b061b0b690769074906190954097b8a27691b576a4a19460b2b73294b064b032b061b0b6907690749064909540b72097b87094b25360b2b73240519541a04194b032b0b69097b8b398a1b4b7537453b25360b298b154b1b351b051) = box23830_6_gram61_run64 :=
  run_from_eq row23830Orientation.signs 32 41 0x94a6a975a594a56264b0b690a960a2606540651064a997b8a09460b2a072b6906190a960b720a27676a4709460b2a072a091a961a54164b061b0b690769074906190954097b8a27691b576a4a19460b2b73294b064b032b061b0b6907690749064909540b72097b87094b25360b2b73240519541a04194b032b0b69097b8b398a1b4b7537453b25360b298b154b1b351b051 box23830_6_gram61_run0_eq (run_from_eq row23830Orientation.signs 32 9 0x94a6a975a594a56264b0b690a960a2606540651064a997b8a09460b2a072b6906190a960b720a27676a4709460b2a072a091a961a54164b061b0b690769074906190954097b8a27691b576a4a19460b2b732 box23830_6_gram61_run32_eq (box23830_6_gram61_run64_eq))

def box23830_6_gram61 : Tree 12 := .close 73 0x94a6a975a594a56264b0b690a960a2606540651064a997b8a09460b2a072b6906190a960b720a27676a4709460b2a072a091a961a54164b061b0b690769074906190954097b8a27691b576a4a19460b2b73294b064b032b061b0b6907690749064909540b72097b87094b25360b2b73240519541a04194b032b0b69097b8b398a1b4b7537453b25360b298b154b1b351b051
private theorem box23830_6_gram61_checked : box23830_6_gram61.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram57_right = true :=
  Tree.checkToFrom_close_eq box23830_6_gram61_run (by decide +kernel)

def box23830_6_gram57 : Tree 12 := .split 10 0xb253b690321073852153b351b051405121505310 1 11 (147941611508391) box23830_6_gram58 box23830_6_gram61
private theorem box23830_6_gram57_checked : box23830_6_gram57.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram53_right = true :=
  Tree.checkToFrom_split_eq box23830_6_gram57_run box23830_6_gram57_left_eq box23830_6_gram57_right_eq box23830_6_gram58_checked box23830_6_gram61_checked

def box23830_6_gram53 : Tree 12 := .split 1 0x54b1 0 5 (184853645763409) box23830_6_gram54 box23830_6_gram57
private theorem box23830_6_gram53_checked : box23830_6_gram53.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram41_right = true :=
  Tree.checkToFrom_split_eq box23830_6_gram53_run box23830_6_gram53_left_eq box23830_6_gram53_right_eq box23830_6_gram54_checked box23830_6_gram57_checked

def box23830_6_gram41 : Tree 12 := .split 0 0x0 1 11 (136316383924535) box23830_6_gram42 box23830_6_gram53
private theorem box23830_6_gram41_checked : box23830_6_gram41.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram39_right = true :=
  Tree.checkToFrom_split_eq box23830_6_gram41_run box23830_6_gram41_left_eq box23830_6_gram41_right_eq box23830_6_gram42_checked box23830_6_gram53_checked

def box23830_6_gram39 : Tree 12 := .split 0 0x0 0 5 (163333357039776) box23830_6_gram40 box23830_6_gram41
private theorem box23830_6_gram39_checked : box23830_6_gram39.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram38_left = true :=
  Tree.checkToFrom_split_eq box23830_6_gram39_run box23830_6_gram39_left_eq box23830_6_gram39_right_eq box23830_6_gram40_checked box23830_6_gram41_checked

private def box23830_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram38_right.bind (run row23830Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box23830_6_gram62_run0 : Option (Grid 12) := box23830_6_gram62_run0Rows.map Grid.ofRows
private theorem box23830_6_gram62_run0_eq : (box23830_6_gram38_right.bind (run row23830Orientation.signs 1 0x98b1)) = box23830_6_gram62_run0 := by decide +kernel

private theorem box23830_6_gram62_run : box23830_6_gram38_right.bind (run row23830Orientation.signs 1 0x98b1) = box23830_6_gram62_run0 :=
  box23830_6_gram62_run0_eq

def box23830_6_gram62 : Tree 12 := .close 1 0x98b1
private theorem box23830_6_gram62_checked : box23830_6_gram62.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box23830_6_gram62_run (by decide +kernel)

def box23830_6_gram38 : Tree 12 := .split 13 0x5021213032102153213032102153213032102153213032102153 1 11 (159566839092247) box23830_6_gram39 box23830_6_gram62
theorem box23830_6_gram38_checked : box23830_6_gram38.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box23830_6_gram38_run box23830_6_gram38_left_eq box23830_6_gram38_right_eq box23830_6_gram39_checked box23830_6_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

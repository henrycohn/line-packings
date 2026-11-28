module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box13.Bounds

/-! # Gram checks for row 27029 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram11_left.bind (run row27029Orientation.signs 11 0xa341a4515410a175b25150213210a1b571b521b5b781))).map Grid.toRows)
private def box27029_13_gram12_run0 : Option (Grid 12) := box27029_13_gram12_run0Rows.map Grid.ofRows
private theorem box27029_13_gram12_run0_eq : (box27029_13_gram11_left.bind (run row27029Orientation.signs 11 0xa341a4515410a175b25150213210a1b571b521b5b781)) = box27029_13_gram12_run0 := by decide +kernel

private theorem box27029_13_gram12_run : box27029_13_gram11_left.bind (run row27029Orientation.signs 11 0xa341a4515410a175b25150213210a1b571b521b5b781) = box27029_13_gram12_run0 :=
  box27029_13_gram12_run0_eq

private def box27029_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram12_run0 0 0 3 11 (-62068892848982) false).map Grid.toRows)
private def box27029_13_gram12_left : Option (Grid 12) := box27029_13_gram12_leftRows.map Grid.ofRows
private theorem box27029_13_gram12_left_eq : splitChild? row27029Orientation.signs box27029_13_gram12_run0 0 0 3 11 (-62068892848982) false = box27029_13_gram12_left := by decide +kernel

private def box27029_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram12_run0 0 0 3 11 (-62068892848982) true).map Grid.toRows)
private def box27029_13_gram12_right : Option (Grid 12) := box27029_13_gram12_rightRows.map Grid.ofRows
private theorem box27029_13_gram12_right_eq : splitChild? row27029Orientation.signs box27029_13_gram12_run0 0 0 3 11 (-62068892848982) true = box27029_13_gram12_right := by decide +kernel

private theorem box27029_13_gram13_run : box27029_13_gram12_left.bind (run row27029Orientation.signs 0 0x0) = box27029_13_gram12_left :=
  run_from_zero row27029Orientation.signs 0 box27029_13_gram12_left

private def box27029_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram12_left 0 0 1 11 (64925179105218) false).map Grid.toRows)
private def box27029_13_gram13_left : Option (Grid 12) := box27029_13_gram13_leftRows.map Grid.ofRows
private theorem box27029_13_gram13_left_eq : splitChild? row27029Orientation.signs box27029_13_gram12_left 0 0 1 11 (64925179105218) false = box27029_13_gram13_left := by decide +kernel

private def box27029_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram12_left 0 0 1 11 (64925179105218) true).map Grid.toRows)
private def box27029_13_gram13_right : Option (Grid 12) := box27029_13_gram13_rightRows.map Grid.ofRows
private theorem box27029_13_gram13_right_eq : splitChild? row27029Orientation.signs box27029_13_gram12_left 0 0 1 11 (64925179105218) true = box27029_13_gram13_right := by decide +kernel

private def box27029_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram13_left.bind (run row27029Orientation.signs 4 0xb73173b873b1b751))).map Grid.toRows)
private def box27029_13_gram14_run0 : Option (Grid 12) := box27029_13_gram14_run0Rows.map Grid.ofRows
private theorem box27029_13_gram14_run0_eq : (box27029_13_gram13_left.bind (run row27029Orientation.signs 4 0xb73173b873b1b751)) = box27029_13_gram14_run0 := by decide +kernel

private theorem box27029_13_gram14_run : box27029_13_gram13_left.bind (run row27029Orientation.signs 4 0xb73173b873b1b751) = box27029_13_gram14_run0 :=
  box27029_13_gram14_run0_eq

def box27029_13_gram14 : Tree 12 := .close 4 0xb73173b873b1b751
private theorem box27029_13_gram14_checked : box27029_13_gram14.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box27029_13_gram14_run (by decide +kernel)

private def box27029_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram13_right.bind (run row27029Orientation.signs 16 0xb251b051502121b0b051b031b043b4a195baa3b8ba75a175b75171b5b451b431))).map Grid.toRows)
private def box27029_13_gram15_run0 : Option (Grid 12) := box27029_13_gram15_run0Rows.map Grid.ofRows
private theorem box27029_13_gram15_run0_eq : (box27029_13_gram13_right.bind (run row27029Orientation.signs 16 0xb251b051502121b0b051b031b043b4a195baa3b8ba75a175b75171b5b451b431)) = box27029_13_gram15_run0 := by decide +kernel

private theorem box27029_13_gram15_run : box27029_13_gram13_right.bind (run row27029Orientation.signs 16 0xb251b051502121b0b051b031b043b4a195baa3b8ba75a175b75171b5b451b431) = box27029_13_gram15_run0 :=
  box27029_13_gram15_run0_eq

private def box27029_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram15_run0 0 0 3 11 (-79262193222309) false).map Grid.toRows)
private def box27029_13_gram15_left : Option (Grid 12) := box27029_13_gram15_leftRows.map Grid.ofRows
private theorem box27029_13_gram15_left_eq : splitChild? row27029Orientation.signs box27029_13_gram15_run0 0 0 3 11 (-79262193222309) false = box27029_13_gram15_left := by decide +kernel

private def box27029_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram15_run0 0 0 3 11 (-79262193222309) true).map Grid.toRows)
private def box27029_13_gram15_right : Option (Grid 12) := box27029_13_gram15_rightRows.map Grid.ofRows
private theorem box27029_13_gram15_right_eq : splitChild? row27029Orientation.signs box27029_13_gram15_run0 0 0 3 11 (-79262193222309) true = box27029_13_gram15_right := by decide +kernel

private def box27029_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram15_left.bind (run row27029Orientation.signs 15 0x54a7743171b574a5a475b7815471743174b873b874a584b381b354b1b431))).map Grid.toRows)
private def box27029_13_gram16_run0 : Option (Grid 12) := box27029_13_gram16_run0Rows.map Grid.ofRows
private theorem box27029_13_gram16_run0_eq : (box27029_13_gram15_left.bind (run row27029Orientation.signs 15 0x54a7743171b574a5a475b7815471743174b873b874a584b381b354b1b431)) = box27029_13_gram16_run0 := by decide +kernel

private theorem box27029_13_gram16_run : box27029_13_gram15_left.bind (run row27029Orientation.signs 15 0x54a7743171b574a5a475b7815471743174b873b874a584b381b354b1b431) = box27029_13_gram16_run0 :=
  box27029_13_gram16_run0_eq

def box27029_13_gram16 : Tree 12 := .close 15 0x54a7743171b574a5a475b7815471743174b873b874a584b381b354b1b431
private theorem box27029_13_gram16_checked : box27029_13_gram16.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box27029_13_gram16_run (by decide +kernel)

private def box27029_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram15_right.bind (run row27029Orientation.signs 25 0x92b69253b9439352321092b693549254b9a395a3423121b05410b210321093b4a3b153b132b150b1b051b431b031502121b0))).map Grid.toRows)
private def box27029_13_gram17_run0 : Option (Grid 12) := box27029_13_gram17_run0Rows.map Grid.ofRows
private theorem box27029_13_gram17_run0_eq : (box27029_13_gram15_right.bind (run row27029Orientation.signs 25 0x92b69253b9439352321092b693549254b9a395a3423121b05410b210321093b4a3b153b132b150b1b051b431b031502121b0)) = box27029_13_gram17_run0 := by decide +kernel

private theorem box27029_13_gram17_run : box27029_13_gram15_right.bind (run row27029Orientation.signs 25 0x92b69253b9439352321092b693549254b9a395a3423121b05410b210321093b4a3b153b132b150b1b051b431b031502121b0) = box27029_13_gram17_run0 :=
  box27029_13_gram17_run0_eq

def box27029_13_gram17 : Tree 12 := .close 25 0x92b69253b9439352321092b693549254b9a395a3423121b05410b210321093b4a3b153b132b150b1b051b431b031502121b0
private theorem box27029_13_gram17_checked : box27029_13_gram17.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box27029_13_gram17_run (by decide +kernel)

def box27029_13_gram15 : Tree 12 := .split 16 0xb251b051502121b0b051b031b043b4a195baa3b8ba75a175b75171b5b451b431 3 11 (-79262193222309) box27029_13_gram16 box27029_13_gram17
private theorem box27029_13_gram15_checked : box27029_13_gram15.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box27029_13_gram15_run box27029_13_gram15_left_eq box27029_13_gram15_right_eq box27029_13_gram16_checked box27029_13_gram17_checked

def box27029_13_gram13 : Tree 12 := .split 0 0x0 1 11 (64925179105218) box27029_13_gram14 box27029_13_gram15
private theorem box27029_13_gram13_checked : box27029_13_gram13.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box27029_13_gram13_run box27029_13_gram13_left_eq box27029_13_gram13_right_eq box27029_13_gram14_checked box27029_13_gram15_checked

private def box27029_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram12_right.bind (run row27029Orientation.signs 32 0x6341632164b0b410321064a9a6b364b3b45361b260b2a382a37273526352b15261526052a3b152b132b150b18271a451b251a251b051b431b231b031502161b0213063205410b31053103210ba7560b2b152605232b150b1b751b251b0515021b4302130b210321021b332b1b231b031))).map Grid.toRows)
private def box27029_13_gram18_run0 : Option (Grid 12) := box27029_13_gram18_run0Rows.map Grid.ofRows
private theorem box27029_13_gram18_run0_eq : (box27029_13_gram12_right.bind (run row27029Orientation.signs 32 0x6341632164b0b410321064a9a6b364b3b45361b260b2a382a37273526352b15261526052a3b152b132b150b18271a451b251a251b051b431b231b031502161b0213063205410b31053103210ba7560b2b152605232b150b1b751b251b0515021b4302130b210321021b332b1b231b031)) = box27029_13_gram18_run0 := by decide +kernel

private def box27029_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram18_run0.bind (run row27029Orientation.signs 24 0x6341632164b0b410321064a9a6b364b3b45361b260b2a382a37273526352b15261526052a3b152b132b150b18271a451))).map Grid.toRows)
private def box27029_13_gram18_run32 : Option (Grid 12) := box27029_13_gram18_run32Rows.map Grid.ofRows
private theorem box27029_13_gram18_run32_eq : (box27029_13_gram18_run0.bind (run row27029Orientation.signs 24 0x6341632164b0b410321064a9a6b364b3b45361b260b2a382a37273526352b15261526052a3b152b132b150b18271a451)) = box27029_13_gram18_run32 := by decide +kernel

private theorem box27029_13_gram18_run : box27029_13_gram12_right.bind (run row27029Orientation.signs 56 0x6341632164b0b410321064a9a6b364b3b45361b260b2a382a37273526352b15261526052a3b152b132b150b18271a451b251a251b051b431b231b031502161b0213063205410b31053103210ba7560b2b152605232b150b1b751b251b0515021b4302130b210321021b332b1b231b031) = box27029_13_gram18_run32 :=
  run_from_eq row27029Orientation.signs 32 24 0x6341632164b0b410321064a9a6b364b3b45361b260b2a382a37273526352b15261526052a3b152b132b150b18271a451b251a251b051b431b231b031502161b0213063205410b31053103210ba7560b2b152605232b150b1b751b251b0515021b4302130b210321021b332b1b231b031 box27029_13_gram18_run0_eq (box27029_13_gram18_run32_eq)

def box27029_13_gram18 : Tree 12 := .close 56 0x6341632164b0b410321064a9a6b364b3b45361b260b2a382a37273526352b15261526052a3b152b132b150b18271a451b251a251b051b431b231b031502161b0213063205410b31053103210ba7560b2b152605232b150b1b751b251b0515021b4302130b210321021b332b1b231b031
private theorem box27029_13_gram18_checked : box27029_13_gram18.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box27029_13_gram18_run (by decide +kernel)

def box27029_13_gram12 : Tree 12 := .split 11 0xa341a4515410a175b25150213210a1b571b521b5b781 3 11 (-62068892848982) box27029_13_gram13 box27029_13_gram18
theorem box27029_13_gram12_checked : box27029_13_gram12.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box27029_13_gram12_run box27029_13_gram12_left_eq box27029_13_gram12_right_eq box27029_13_gram13_checked box27029_13_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

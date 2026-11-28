module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box04.Bounds

/-! # Gram checks for row 27031 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_4_gram411_run : box27031_4_gram349_right.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram349_right :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram349_right

private def box27031_4_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram349_right 0 0 0 7 (85958733782075) false).map Grid.toRows)
private def box27031_4_gram411_left : Option (Grid 12) := box27031_4_gram411_leftRows.map Grid.ofRows
private theorem box27031_4_gram411_left_eq : splitChild? row27031Orientation.signs box27031_4_gram349_right 0 0 0 7 (85958733782075) false = box27031_4_gram411_left := by decide +kernel

private def box27031_4_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram349_right 0 0 0 7 (85958733782075) true).map Grid.toRows)
private def box27031_4_gram411_right : Option (Grid 12) := box27031_4_gram411_rightRows.map Grid.ofRows
private theorem box27031_4_gram411_right_eq : splitChild? row27031Orientation.signs box27031_4_gram349_right 0 0 0 7 (85958733782075) true = box27031_4_gram411_right := by decide +kernel

private def box27031_4_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram411_left.bind (run row27031Orientation.signs 3 0x907273407120))).map Grid.toRows)
private def box27031_4_gram412_run0 : Option (Grid 12) := box27031_4_gram412_run0Rows.map Grid.ofRows
private theorem box27031_4_gram412_run0_eq : (box27031_4_gram411_left.bind (run row27031Orientation.signs 3 0x907273407120)) = box27031_4_gram412_run0 := by decide +kernel

private theorem box27031_4_gram412_run : box27031_4_gram411_left.bind (run row27031Orientation.signs 3 0x907273407120) = box27031_4_gram412_run0 :=
  box27031_4_gram412_run0_eq

private def box27031_4_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram412_run0 0 0 0 10 (31864332070738) false).map Grid.toRows)
private def box27031_4_gram412_left : Option (Grid 12) := box27031_4_gram412_leftRows.map Grid.ofRows
private theorem box27031_4_gram412_left_eq : splitChild? row27031Orientation.signs box27031_4_gram412_run0 0 0 0 10 (31864332070738) false = box27031_4_gram412_left := by decide +kernel

private def box27031_4_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram412_run0 0 0 0 10 (31864332070738) true).map Grid.toRows)
private def box27031_4_gram412_right : Option (Grid 12) := box27031_4_gram412_rightRows.map Grid.ofRows
private theorem box27031_4_gram412_right_eq : splitChild? row27031Orientation.signs box27031_4_gram412_run0 0 0 0 10 (31864332070738) true = box27031_4_gram412_right := by decide +kernel

private def box27031_4_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram412_left.bind (run row27031Orientation.signs 4 0x87a080a3a270a430))).map Grid.toRows)
private def box27031_4_gram413_run0 : Option (Grid 12) := box27031_4_gram413_run0Rows.map Grid.ofRows
private theorem box27031_4_gram413_run0_eq : (box27031_4_gram412_left.bind (run row27031Orientation.signs 4 0x87a080a3a270a430)) = box27031_4_gram413_run0 := by decide +kernel

private theorem box27031_4_gram413_run : box27031_4_gram412_left.bind (run row27031Orientation.signs 4 0x87a080a3a270a430) = box27031_4_gram413_run0 :=
  box27031_4_gram413_run0_eq

private def box27031_4_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram413_run0 0 0 4 7 (-64837470614227) false).map Grid.toRows)
private def box27031_4_gram413_left : Option (Grid 12) := box27031_4_gram413_leftRows.map Grid.ofRows
private theorem box27031_4_gram413_left_eq : splitChild? row27031Orientation.signs box27031_4_gram413_run0 0 0 4 7 (-64837470614227) false = box27031_4_gram413_left := by decide +kernel

private def box27031_4_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram413_run0 0 0 4 7 (-64837470614227) true).map Grid.toRows)
private def box27031_4_gram413_right : Option (Grid 12) := box27031_4_gram413_rightRows.map Grid.ofRows
private theorem box27031_4_gram413_right_eq : splitChild? row27031Orientation.signs box27031_4_gram413_run0 0 0 4 7 (-64837470614227) true = box27031_4_gram413_right := by decide +kernel

private def box27031_4_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram413_left.bind (run row27031Orientation.signs 32 0xa92092a790a4a974a274a0749074423174a0a4802180827087408273804387a084a0a4807340421032108043734184a0847071407130213080a373a032a0a340a49742a0a470))).map Grid.toRows)
private def box27031_4_gram414_run0 : Option (Grid 12) := box27031_4_gram414_run0Rows.map Grid.ofRows
private theorem box27031_4_gram414_run0_eq : (box27031_4_gram413_left.bind (run row27031Orientation.signs 32 0xa92092a790a4a974a274a0749074423174a0a4802180827087408273804387a084a0a4807340421032108043734184a0847071407130213080a373a032a0a340a49742a0a470)) = box27031_4_gram414_run0 := by decide +kernel

private def box27031_4_gram414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram414_run0.bind (run row27031Orientation.signs 3 0xa92092a790a4))).map Grid.toRows)
private def box27031_4_gram414_run32 : Option (Grid 12) := box27031_4_gram414_run32Rows.map Grid.ofRows
private theorem box27031_4_gram414_run32_eq : (box27031_4_gram414_run0.bind (run row27031Orientation.signs 3 0xa92092a790a4)) = box27031_4_gram414_run32 := by decide +kernel

private theorem box27031_4_gram414_run : box27031_4_gram413_left.bind (run row27031Orientation.signs 35 0xa92092a790a4a974a274a0749074423174a0a4802180827087408273804387a084a0a4807340421032108043734184a0847071407130213080a373a032a0a340a49742a0a470) = box27031_4_gram414_run32 :=
  run_from_eq row27031Orientation.signs 32 3 0xa92092a790a4a974a274a0749074423174a0a4802180827087408273804387a084a0a4807340421032108043734184a0847071407130213080a373a032a0a340a49742a0a470 box27031_4_gram414_run0_eq (box27031_4_gram414_run32_eq)

def box27031_4_gram414 : Tree 12 := .close 35 0xa92092a790a4a974a274a0749074423174a0a4802180827087408273804387a084a0a4807340421032108043734184a0847071407130213080a373a032a0a340a49742a0a470
private theorem box27031_4_gram414_checked : box27031_4_gram414.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram413_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram414_run (by decide +kernel)

private def box27031_4_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram413_right.bind (run row27031Orientation.signs 14 0x8074804387a187a0a1808470a1407140713080437341a47084707140))).map Grid.toRows)
private def box27031_4_gram415_run0 : Option (Grid 12) := box27031_4_gram415_run0Rows.map Grid.ofRows
private theorem box27031_4_gram415_run0_eq : (box27031_4_gram413_right.bind (run row27031Orientation.signs 14 0x8074804387a187a0a1808470a1407140713080437341a47084707140)) = box27031_4_gram415_run0 := by decide +kernel

private theorem box27031_4_gram415_run : box27031_4_gram413_right.bind (run row27031Orientation.signs 14 0x8074804387a187a0a1808470a1407140713080437341a47084707140) = box27031_4_gram415_run0 :=
  box27031_4_gram415_run0_eq

def box27031_4_gram415 : Tree 12 := .close 14 0x8074804387a187a0a1808470a1407140713080437341a47084707140
private theorem box27031_4_gram415_checked : box27031_4_gram415.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram413_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram415_run (by decide +kernel)

def box27031_4_gram413 : Tree 12 := .split 4 0x87a080a3a270a430 4 7 (-64837470614227) box27031_4_gram414 box27031_4_gram415
private theorem box27031_4_gram413_checked : box27031_4_gram413.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram412_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram413_run box27031_4_gram413_left_eq box27031_4_gram413_right_eq box27031_4_gram414_checked box27031_4_gram415_checked

private def box27031_4_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram412_right.bind (run row27031Orientation.signs 6 0x32107130213073a032a0a430))).map Grid.toRows)
private def box27031_4_gram416_run0 : Option (Grid 12) := box27031_4_gram416_run0Rows.map Grid.ofRows
private theorem box27031_4_gram416_run0_eq : (box27031_4_gram412_right.bind (run row27031Orientation.signs 6 0x32107130213073a032a0a430)) = box27031_4_gram416_run0 := by decide +kernel

private theorem box27031_4_gram416_run : box27031_4_gram412_right.bind (run row27031Orientation.signs 6 0x32107130213073a032a0a430) = box27031_4_gram416_run0 :=
  box27031_4_gram416_run0_eq

private def box27031_4_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram416_run0 0 0 4 7 (-64837470614227) false).map Grid.toRows)
private def box27031_4_gram416_left : Option (Grid 12) := box27031_4_gram416_leftRows.map Grid.ofRows
private theorem box27031_4_gram416_left_eq : splitChild? row27031Orientation.signs box27031_4_gram416_run0 0 0 4 7 (-64837470614227) false = box27031_4_gram416_left := by decide +kernel

private def box27031_4_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram416_run0 0 0 4 7 (-64837470614227) true).map Grid.toRows)
private def box27031_4_gram416_right : Option (Grid 12) := box27031_4_gram416_rightRows.map Grid.ofRows
private theorem box27031_4_gram416_right_eq : splitChild? row27031Orientation.signs box27031_4_gram416_run0 0 0 4 7 (-64837470614227) true = box27031_4_gram416_right := by decide +kernel

private def box27031_4_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram416_left.bind (run row27031Orientation.signs 2 0x73417140))).map Grid.toRows)
private def box27031_4_gram417_run0 : Option (Grid 12) := box27031_4_gram417_run0Rows.map Grid.ofRows
private theorem box27031_4_gram417_run0_eq : (box27031_4_gram416_left.bind (run row27031Orientation.signs 2 0x73417140)) = box27031_4_gram417_run0 := by decide +kernel

private theorem box27031_4_gram417_run : box27031_4_gram416_left.bind (run row27031Orientation.signs 2 0x73417140) = box27031_4_gram417_run0 :=
  box27031_4_gram417_run0_eq

private def box27031_4_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram417_run0 0 0 0 7 (51931836854992) false).map Grid.toRows)
private def box27031_4_gram417_left : Option (Grid 12) := box27031_4_gram417_leftRows.map Grid.ofRows
private theorem box27031_4_gram417_left_eq : splitChild? row27031Orientation.signs box27031_4_gram417_run0 0 0 0 7 (51931836854992) false = box27031_4_gram417_left := by decide +kernel

private def box27031_4_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram417_run0 0 0 0 7 (51931836854992) true).map Grid.toRows)
private def box27031_4_gram417_right : Option (Grid 12) := box27031_4_gram417_rightRows.map Grid.ofRows
private theorem box27031_4_gram417_right_eq : splitChild? row27031Orientation.signs box27031_4_gram417_run0 0 0 0 7 (51931836854992) true = box27031_4_gram417_right := by decide +kernel

private def box27031_4_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram417_left.bind (run row27031Orientation.signs 17 0x42979274423174214230713021307320321042979274423121303210213032707340))).map Grid.toRows)
private def box27031_4_gram418_run0 : Option (Grid 12) := box27031_4_gram418_run0Rows.map Grid.ofRows
private theorem box27031_4_gram418_run0_eq : (box27031_4_gram417_left.bind (run row27031Orientation.signs 17 0x42979274423174214230713021307320321042979274423121303210213032707340)) = box27031_4_gram418_run0 := by decide +kernel

private theorem box27031_4_gram418_run : box27031_4_gram417_left.bind (run row27031Orientation.signs 17 0x42979274423174214230713021307320321042979274423121303210213032707340) = box27031_4_gram418_run0 :=
  box27031_4_gram418_run0_eq

def box27031_4_gram418 : Tree 12 := .close 17 0x42979274423174214230713021307320321042979274423121303210213032707340
private theorem box27031_4_gram418_checked : box27031_4_gram418.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram417_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram418_run (by decide +kernel)

private def box27031_4_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram417_right.bind (run row27031Orientation.signs 14 0x2130a320321042315021213032102130321021309174327073407140))).map Grid.toRows)
private def box27031_4_gram419_run0 : Option (Grid 12) := box27031_4_gram419_run0Rows.map Grid.ofRows
private theorem box27031_4_gram419_run0_eq : (box27031_4_gram417_right.bind (run row27031Orientation.signs 14 0x2130a320321042315021213032102130321021309174327073407140)) = box27031_4_gram419_run0 := by decide +kernel

private theorem box27031_4_gram419_run : box27031_4_gram417_right.bind (run row27031Orientation.signs 14 0x2130a320321042315021213032102130321021309174327073407140) = box27031_4_gram419_run0 :=
  box27031_4_gram419_run0_eq

private def box27031_4_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram419_run0 0 0 0 10 (55614271545129) false).map Grid.toRows)
private def box27031_4_gram419_left : Option (Grid 12) := box27031_4_gram419_leftRows.map Grid.ofRows
private theorem box27031_4_gram419_left_eq : splitChild? row27031Orientation.signs box27031_4_gram419_run0 0 0 0 10 (55614271545129) false = box27031_4_gram419_left := by decide +kernel

private def box27031_4_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram419_run0 0 0 0 10 (55614271545129) true).map Grid.toRows)
private def box27031_4_gram419_right : Option (Grid 12) := box27031_4_gram419_rightRows.map Grid.ofRows
private theorem box27031_4_gram419_right_eq : splitChild? row27031Orientation.signs box27031_4_gram419_run0 0 0 0 10 (55614271545129) true = box27031_4_gram419_right := by decide +kernel

private def box27031_4_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram419_left.bind (run row27031Orientation.signs 17 0x3240429792a1a974a480a180804384a0804384a0847087a080a3a340a140a470a270))).map Grid.toRows)
private def box27031_4_gram420_run0 : Option (Grid 12) := box27031_4_gram420_run0Rows.map Grid.ofRows
private theorem box27031_4_gram420_run0_eq : (box27031_4_gram419_left.bind (run row27031Orientation.signs 17 0x3240429792a1a974a480a180804384a0804384a0847087a080a3a340a140a470a270)) = box27031_4_gram420_run0 := by decide +kernel

private theorem box27031_4_gram420_run : box27031_4_gram419_left.bind (run row27031Orientation.signs 17 0x3240429792a1a974a480a180804384a0804384a0847087a080a3a340a140a470a270) = box27031_4_gram420_run0 :=
  box27031_4_gram420_run0_eq

def box27031_4_gram420 : Tree 12 := .close 17 0x3240429792a1a974a480a180804384a0804384a0847087a080a3a340a140a470a270
private theorem box27031_4_gram420_checked : box27031_4_gram420.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram419_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram420_run (by decide +kernel)

private def box27031_4_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram419_right.bind (run row27031Orientation.signs 10 0x504154a050a454a1a45154a0a140a451a470a120))).map Grid.toRows)
private def box27031_4_gram421_run0 : Option (Grid 12) := box27031_4_gram421_run0Rows.map Grid.ofRows
private theorem box27031_4_gram421_run0_eq : (box27031_4_gram419_right.bind (run row27031Orientation.signs 10 0x504154a050a454a1a45154a0a140a451a470a120)) = box27031_4_gram421_run0 := by decide +kernel

private theorem box27031_4_gram421_run : box27031_4_gram419_right.bind (run row27031Orientation.signs 10 0x504154a050a454a1a45154a0a140a451a470a120) = box27031_4_gram421_run0 :=
  box27031_4_gram421_run0_eq

def box27031_4_gram421 : Tree 12 := .close 10 0x504154a050a454a1a45154a0a140a451a470a120
private theorem box27031_4_gram421_checked : box27031_4_gram421.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram419_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram421_run (by decide +kernel)

def box27031_4_gram419 : Tree 12 := .split 14 0x2130a320321042315021213032102130321021309174327073407140 0 10 (55614271545129) box27031_4_gram420 box27031_4_gram421
private theorem box27031_4_gram419_checked : box27031_4_gram419.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram417_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram419_run box27031_4_gram419_left_eq box27031_4_gram419_right_eq box27031_4_gram420_checked box27031_4_gram421_checked

def box27031_4_gram417 : Tree 12 := .split 2 0x73417140 0 7 (51931836854992) box27031_4_gram418 box27031_4_gram419
private theorem box27031_4_gram417_checked : box27031_4_gram417.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram416_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram417_run box27031_4_gram417_left_eq box27031_4_gram417_right_eq box27031_4_gram418_checked box27031_4_gram419_checked

private def box27031_4_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram416_right.bind (run row27031Orientation.signs 20 0x91439341914393419031213032109143934191439043934121309143934132707340917473417140))).map Grid.toRows)
private def box27031_4_gram422_run0 : Option (Grid 12) := box27031_4_gram422_run0Rows.map Grid.ofRows
private theorem box27031_4_gram422_run0_eq : (box27031_4_gram416_right.bind (run row27031Orientation.signs 20 0x91439341914393419031213032109143934191439043934121309143934132707340917473417140)) = box27031_4_gram422_run0 := by decide +kernel

private theorem box27031_4_gram422_run : box27031_4_gram416_right.bind (run row27031Orientation.signs 20 0x91439341914393419031213032109143934191439043934121309143934132707340917473417140) = box27031_4_gram422_run0 :=
  box27031_4_gram422_run0_eq

private def box27031_4_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram422_run0 0 0 0 7 (51931836854992) false).map Grid.toRows)
private def box27031_4_gram422_left : Option (Grid 12) := box27031_4_gram422_leftRows.map Grid.ofRows
private theorem box27031_4_gram422_left_eq : splitChild? row27031Orientation.signs box27031_4_gram422_run0 0 0 0 7 (51931836854992) false = box27031_4_gram422_left := by decide +kernel

private def box27031_4_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram422_run0 0 0 0 7 (51931836854992) true).map Grid.toRows)
private def box27031_4_gram422_right : Option (Grid 12) := box27031_4_gram422_rightRows.map Grid.ofRows
private theorem box27031_4_gram422_right_eq : splitChild? row27031Orientation.signs box27031_4_gram422_run0 0 0 0 7 (51931836854992) true = box27031_4_gram422_right := by decide +kernel

private def box27031_4_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram422_left.bind (run row27031Orientation.signs 6 0x704370323270734073203210))).map Grid.toRows)
private def box27031_4_gram423_run0 : Option (Grid 12) := box27031_4_gram423_run0Rows.map Grid.ofRows
private theorem box27031_4_gram423_run0_eq : (box27031_4_gram422_left.bind (run row27031Orientation.signs 6 0x704370323270734073203210)) = box27031_4_gram423_run0 := by decide +kernel

private theorem box27031_4_gram423_run : box27031_4_gram422_left.bind (run row27031Orientation.signs 6 0x704370323270734073203210) = box27031_4_gram423_run0 :=
  box27031_4_gram423_run0_eq

def box27031_4_gram423 : Tree 12 := .close 6 0x704370323270734073203210
private theorem box27031_4_gram423_checked : box27031_4_gram423.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram422_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram423_run (by decide +kernel)

private def box27031_4_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram422_right.bind (run row27031Orientation.signs 6 0x931091439072934190419231))).map Grid.toRows)
private def box27031_4_gram424_run0 : Option (Grid 12) := box27031_4_gram424_run0Rows.map Grid.ofRows
private theorem box27031_4_gram424_run0_eq : (box27031_4_gram422_right.bind (run row27031Orientation.signs 6 0x931091439072934190419231)) = box27031_4_gram424_run0 := by decide +kernel

private theorem box27031_4_gram424_run : box27031_4_gram422_right.bind (run row27031Orientation.signs 6 0x931091439072934190419231) = box27031_4_gram424_run0 :=
  box27031_4_gram424_run0_eq

def box27031_4_gram424 : Tree 12 := .close 6 0x931091439072934190419231
private theorem box27031_4_gram424_checked : box27031_4_gram424.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram422_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram424_run (by decide +kernel)

def box27031_4_gram422 : Tree 12 := .split 20 0x91439341914393419031213032109143934191439043934121309143934132707340917473417140 0 7 (51931836854992) box27031_4_gram423 box27031_4_gram424
private theorem box27031_4_gram422_checked : box27031_4_gram422.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram416_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram422_run box27031_4_gram422_left_eq box27031_4_gram422_right_eq box27031_4_gram423_checked box27031_4_gram424_checked

def box27031_4_gram416 : Tree 12 := .split 6 0x32107130213073a032a0a430 4 7 (-64837470614227) box27031_4_gram417 box27031_4_gram422
private theorem box27031_4_gram416_checked : box27031_4_gram416.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram412_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram416_run box27031_4_gram416_left_eq box27031_4_gram416_right_eq box27031_4_gram417_checked box27031_4_gram422_checked

def box27031_4_gram412 : Tree 12 := .split 3 0x907273407120 0 10 (31864332070738) box27031_4_gram413 box27031_4_gram416
private theorem box27031_4_gram412_checked : box27031_4_gram412.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram411_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram412_run box27031_4_gram412_left_eq box27031_4_gram412_right_eq box27031_4_gram413_checked box27031_4_gram416_checked

private theorem box27031_4_gram425_run : box27031_4_gram411_right.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram411_right :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram411_right

private def box27031_4_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram411_right 0 0 0 10 (31864332070738) false).map Grid.toRows)
private def box27031_4_gram425_left : Option (Grid 12) := box27031_4_gram425_leftRows.map Grid.ofRows
private theorem box27031_4_gram425_left_eq : splitChild? row27031Orientation.signs box27031_4_gram411_right 0 0 0 10 (31864332070738) false = box27031_4_gram425_left := by decide +kernel

private def box27031_4_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram411_right 0 0 0 10 (31864332070738) true).map Grid.toRows)
private def box27031_4_gram425_right : Option (Grid 12) := box27031_4_gram425_rightRows.map Grid.ofRows
private theorem box27031_4_gram425_right_eq : splitChild? row27031Orientation.signs box27031_4_gram411_right 0 0 0 10 (31864332070738) true = box27031_4_gram425_right := by decide +kernel

private def box27031_4_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram425_left.bind (run row27031Orientation.signs 3 0x70a273a0a430))).map Grid.toRows)
private def box27031_4_gram426_run0 : Option (Grid 12) := box27031_4_gram426_run0Rows.map Grid.ofRows
private theorem box27031_4_gram426_run0_eq : (box27031_4_gram425_left.bind (run row27031Orientation.signs 3 0x70a273a0a430)) = box27031_4_gram426_run0 := by decide +kernel

private theorem box27031_4_gram426_run : box27031_4_gram425_left.bind (run row27031Orientation.signs 3 0x70a273a0a430) = box27031_4_gram426_run0 :=
  box27031_4_gram426_run0_eq

private def box27031_4_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram426_run0 0 0 4 7 (-64837470614227) false).map Grid.toRows)
private def box27031_4_gram426_left : Option (Grid 12) := box27031_4_gram426_leftRows.map Grid.ofRows
private theorem box27031_4_gram426_left_eq : splitChild? row27031Orientation.signs box27031_4_gram426_run0 0 0 4 7 (-64837470614227) false = box27031_4_gram426_left := by decide +kernel

private def box27031_4_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram426_run0 0 0 4 7 (-64837470614227) true).map Grid.toRows)
private def box27031_4_gram426_right : Option (Grid 12) := box27031_4_gram426_rightRows.map Grid.ofRows
private theorem box27031_4_gram426_right_eq : splitChild? row27031Orientation.signs box27031_4_gram426_run0 0 0 4 7 (-64837470614227) true = box27031_4_gram426_right := by decide +kernel

private def box27031_4_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram426_left.bind (run row27031Orientation.signs 2 0x42977340))).map Grid.toRows)
private def box27031_4_gram427_run0 : Option (Grid 12) := box27031_4_gram427_run0Rows.map Grid.ofRows
private theorem box27031_4_gram427_run0_eq : (box27031_4_gram426_left.bind (run row27031Orientation.signs 2 0x42977340)) = box27031_4_gram427_run0 := by decide +kernel

private theorem box27031_4_gram427_run : box27031_4_gram426_left.bind (run row27031Orientation.signs 2 0x42977340) = box27031_4_gram427_run0 :=
  box27031_4_gram427_run0_eq

private def box27031_4_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram427_run0 0 0 0 7 (119286636049816) false).map Grid.toRows)
private def box27031_4_gram427_left : Option (Grid 12) := box27031_4_gram427_leftRows.map Grid.ofRows
private theorem box27031_4_gram427_left_eq : splitChild? row27031Orientation.signs box27031_4_gram427_run0 0 0 0 7 (119286636049816) false = box27031_4_gram427_left := by decide +kernel

private def box27031_4_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram427_run0 0 0 0 7 (119286636049816) true).map Grid.toRows)
private def box27031_4_gram427_right : Option (Grid 12) := box27031_4_gram427_rightRows.map Grid.ofRows
private theorem box27031_4_gram427_right_eq : splitChild? row27031Orientation.signs box27031_4_gram427_run0 0 0 0 7 (119286636049816) true = box27031_4_gram427_right := by decide +kernel

private def box27031_4_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram427_left.bind (run row27031Orientation.signs 6 0x917442a0a470a27071407130))).map Grid.toRows)
private def box27031_4_gram428_run0 : Option (Grid 12) := box27031_4_gram428_run0Rows.map Grid.ofRows
private theorem box27031_4_gram428_run0_eq : (box27031_4_gram427_left.bind (run row27031Orientation.signs 6 0x917442a0a470a27071407130)) = box27031_4_gram428_run0 := by decide +kernel

private theorem box27031_4_gram428_run : box27031_4_gram427_left.bind (run row27031Orientation.signs 6 0x917442a0a470a27071407130) = box27031_4_gram428_run0 :=
  box27031_4_gram428_run0_eq

private def box27031_4_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram428_run0 0 0 0 10 (8114392596346) false).map Grid.toRows)
private def box27031_4_gram428_left : Option (Grid 12) := box27031_4_gram428_leftRows.map Grid.ofRows
private theorem box27031_4_gram428_left_eq : splitChild? row27031Orientation.signs box27031_4_gram428_run0 0 0 0 10 (8114392596346) false = box27031_4_gram428_left := by decide +kernel

private def box27031_4_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram428_run0 0 0 0 10 (8114392596346) true).map Grid.toRows)
private def box27031_4_gram428_right : Option (Grid 12) := box27031_4_gram428_rightRows.map Grid.ofRows
private theorem box27031_4_gram428_right_eq : splitChild? row27031Orientation.signs box27031_4_gram428_run0 0 0 0 10 (8114392596346) true = box27031_4_gram428_right := by decide +kernel

private def box27031_4_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram428_left.bind (run row27031Orientation.signs 6 0x7420429792a1a97121a0a140))).map Grid.toRows)
private def box27031_4_gram429_run0 : Option (Grid 12) := box27031_4_gram429_run0Rows.map Grid.ofRows
private theorem box27031_4_gram429_run0_eq : (box27031_4_gram428_left.bind (run row27031Orientation.signs 6 0x7420429792a1a97121a0a140)) = box27031_4_gram429_run0 := by decide +kernel

private theorem box27031_4_gram429_run : box27031_4_gram428_left.bind (run row27031Orientation.signs 6 0x7420429792a1a97121a0a140) = box27031_4_gram429_run0 :=
  box27031_4_gram429_run0_eq

def box27031_4_gram429 : Tree 12 := .close 6 0x7420429792a1a97121a0a140
private theorem box27031_4_gram429_checked : box27031_4_gram429.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram428_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram429_run (by decide +kernel)

private def box27031_4_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram428_right.bind (run row27031Orientation.signs 7 0x7420429792a1a97121a0a270a140))).map Grid.toRows)
private def box27031_4_gram430_run0 : Option (Grid 12) := box27031_4_gram430_run0Rows.map Grid.ofRows
private theorem box27031_4_gram430_run0_eq : (box27031_4_gram428_right.bind (run row27031Orientation.signs 7 0x7420429792a1a97121a0a270a140)) = box27031_4_gram430_run0 := by decide +kernel

private theorem box27031_4_gram430_run : box27031_4_gram428_right.bind (run row27031Orientation.signs 7 0x7420429792a1a97121a0a270a140) = box27031_4_gram430_run0 :=
  box27031_4_gram430_run0_eq

def box27031_4_gram430 : Tree 12 := .close 7 0x7420429792a1a97121a0a270a140
private theorem box27031_4_gram430_checked : box27031_4_gram430.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram428_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram430_run (by decide +kernel)

def box27031_4_gram428 : Tree 12 := .split 6 0x917442a0a470a27071407130 0 10 (8114392596346) box27031_4_gram429 box27031_4_gram430
private theorem box27031_4_gram428_checked : box27031_4_gram428.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram427_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram428_run box27031_4_gram428_left_eq box27031_4_gram428_right_eq box27031_4_gram429_checked box27031_4_gram430_checked

private def box27031_4_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram427_right.bind (run row27031Orientation.signs 11 0x42314230213070a2a2703270734073417140713073a0))).map Grid.toRows)
private def box27031_4_gram431_run0 : Option (Grid 12) := box27031_4_gram431_run0Rows.map Grid.ofRows
private theorem box27031_4_gram431_run0_eq : (box27031_4_gram427_right.bind (run row27031Orientation.signs 11 0x42314230213070a2a2703270734073417140713073a0)) = box27031_4_gram431_run0 := by decide +kernel

private theorem box27031_4_gram431_run : box27031_4_gram427_right.bind (run row27031Orientation.signs 11 0x42314230213070a2a2703270734073417140713073a0) = box27031_4_gram431_run0 :=
  box27031_4_gram431_run0_eq

private def box27031_4_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram431_run0 0 0 0 10 (8114392596346) false).map Grid.toRows)
private def box27031_4_gram431_left : Option (Grid 12) := box27031_4_gram431_leftRows.map Grid.ofRows
private theorem box27031_4_gram431_left_eq : splitChild? row27031Orientation.signs box27031_4_gram431_run0 0 0 0 10 (8114392596346) false = box27031_4_gram431_left := by decide +kernel

private def box27031_4_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram431_run0 0 0 0 10 (8114392596346) true).map Grid.toRows)
private def box27031_4_gram431_right : Option (Grid 12) := box27031_4_gram431_rightRows.map Grid.ofRows
private theorem box27031_4_gram431_right_eq : splitChild? row27031Orientation.signs box27031_4_gram431_run0 0 0 0 10 (8114392596346) true = box27031_4_gram431_right := by decide +kernel

private def box27031_4_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram431_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270))).map Grid.toRows)
private def box27031_4_gram432_run0 : Option (Grid 12) := box27031_4_gram432_run0Rows.map Grid.ofRows
private theorem box27031_4_gram432_run0_eq : (box27031_4_gram431_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270)) = box27031_4_gram432_run0 := by decide +kernel

private theorem box27031_4_gram432_run : box27031_4_gram431_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270) = box27031_4_gram432_run0 :=
  box27031_4_gram432_run0_eq

def box27031_4_gram432 : Tree 12 := .close 6 0x74204297927442a0a470a270
private theorem box27031_4_gram432_checked : box27031_4_gram432.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram431_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram432_run (by decide +kernel)

private def box27031_4_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram431_right.bind (run row27031Orientation.signs 5 0x742042979274427070a2))).map Grid.toRows)
private def box27031_4_gram433_run0 : Option (Grid 12) := box27031_4_gram433_run0Rows.map Grid.ofRows
private theorem box27031_4_gram433_run0_eq : (box27031_4_gram431_right.bind (run row27031Orientation.signs 5 0x742042979274427070a2)) = box27031_4_gram433_run0 := by decide +kernel

private theorem box27031_4_gram433_run : box27031_4_gram431_right.bind (run row27031Orientation.signs 5 0x742042979274427070a2) = box27031_4_gram433_run0 :=
  box27031_4_gram433_run0_eq

def box27031_4_gram433 : Tree 12 := .close 5 0x742042979274427070a2
private theorem box27031_4_gram433_checked : box27031_4_gram433.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram431_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram433_run (by decide +kernel)

def box27031_4_gram431 : Tree 12 := .split 11 0x42314230213070a2a2703270734073417140713073a0 0 10 (8114392596346) box27031_4_gram432 box27031_4_gram433
private theorem box27031_4_gram431_checked : box27031_4_gram431.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram427_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram431_run box27031_4_gram431_left_eq box27031_4_gram431_right_eq box27031_4_gram432_checked box27031_4_gram433_checked

def box27031_4_gram427 : Tree 12 := .split 2 0x42977340 0 7 (119286636049816) box27031_4_gram428 box27031_4_gram431
private theorem box27031_4_gram427_checked : box27031_4_gram427.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram426_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram427_run box27031_4_gram427_left_eq box27031_4_gram427_right_eq box27031_4_gram428_checked box27031_4_gram431_checked

private def box27031_4_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram426_right.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_4_gram434_run0 : Option (Grid 12) := box27031_4_gram434_run0Rows.map Grid.ofRows
private theorem box27031_4_gram434_run0_eq : (box27031_4_gram426_right.bind (run row27031Orientation.signs 1 0x4297)) = box27031_4_gram434_run0 := by decide +kernel

private theorem box27031_4_gram434_run : box27031_4_gram426_right.bind (run row27031Orientation.signs 1 0x4297) = box27031_4_gram434_run0 :=
  box27031_4_gram434_run0_eq

private def box27031_4_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram434_run0 0 0 0 7 (119286636049816) false).map Grid.toRows)
private def box27031_4_gram434_left : Option (Grid 12) := box27031_4_gram434_leftRows.map Grid.ofRows
private theorem box27031_4_gram434_left_eq : splitChild? row27031Orientation.signs box27031_4_gram434_run0 0 0 0 7 (119286636049816) false = box27031_4_gram434_left := by decide +kernel

private def box27031_4_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram434_run0 0 0 0 7 (119286636049816) true).map Grid.toRows)
private def box27031_4_gram434_right : Option (Grid 12) := box27031_4_gram434_rightRows.map Grid.ofRows
private theorem box27031_4_gram434_right_eq : splitChild? row27031Orientation.signs box27031_4_gram434_run0 0 0 0 7 (119286636049816) true = box27031_4_gram434_right := by decide +kernel

private def box27031_4_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram434_left.bind (run row27031Orientation.signs 29 0x90849874907498438043907284a074a0a4809274804384a042708740a4838073847187a042a0a470a4308073a370734093747341a27071407130))).map Grid.toRows)
private def box27031_4_gram435_run0 : Option (Grid 12) := box27031_4_gram435_run0Rows.map Grid.ofRows
private theorem box27031_4_gram435_run0_eq : (box27031_4_gram434_left.bind (run row27031Orientation.signs 29 0x90849874907498438043907284a074a0a4809274804384a042708740a4838073847187a042a0a470a4308073a370734093747341a27071407130)) = box27031_4_gram435_run0 := by decide +kernel

private theorem box27031_4_gram435_run : box27031_4_gram434_left.bind (run row27031Orientation.signs 29 0x90849874907498438043907284a074a0a4809274804384a042708740a4838073847187a042a0a470a4308073a370734093747341a27071407130) = box27031_4_gram435_run0 :=
  box27031_4_gram435_run0_eq

def box27031_4_gram435 : Tree 12 := .close 29 0x90849874907498438043907284a074a0a4809274804384a042708740a4838073847187a042a0a470a4308073a370734093747341a27071407130
private theorem box27031_4_gram435_checked : box27031_4_gram435.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram434_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram435_run (by decide +kernel)

private def box27031_4_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram434_right.bind (run row27031Orientation.signs 11 0x4230807332707340907470a27341a270714071307320))).map Grid.toRows)
private def box27031_4_gram436_run0 : Option (Grid 12) := box27031_4_gram436_run0Rows.map Grid.ofRows
private theorem box27031_4_gram436_run0_eq : (box27031_4_gram434_right.bind (run row27031Orientation.signs 11 0x4230807332707340907470a27341a270714071307320)) = box27031_4_gram436_run0 := by decide +kernel

private theorem box27031_4_gram436_run : box27031_4_gram434_right.bind (run row27031Orientation.signs 11 0x4230807332707340907470a27341a270714071307320) = box27031_4_gram436_run0 :=
  box27031_4_gram436_run0_eq

private def box27031_4_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram436_run0 0 0 0 10 (8114392596346) false).map Grid.toRows)
private def box27031_4_gram436_left : Option (Grid 12) := box27031_4_gram436_leftRows.map Grid.ofRows
private theorem box27031_4_gram436_left_eq : splitChild? row27031Orientation.signs box27031_4_gram436_run0 0 0 0 10 (8114392596346) false = box27031_4_gram436_left := by decide +kernel

private def box27031_4_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram436_run0 0 0 0 10 (8114392596346) true).map Grid.toRows)
private def box27031_4_gram436_right : Option (Grid 12) := box27031_4_gram436_rightRows.map Grid.ofRows
private theorem box27031_4_gram436_right_eq : splitChild? row27031Orientation.signs box27031_4_gram436_run0 0 0 0 10 (8114392596346) true = box27031_4_gram436_right := by decide +kernel

private def box27031_4_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram436_left.bind (run row27031Orientation.signs 14 0x4297927474a042a0a480a270804384a0a470a4308043847187a0a370))).map Grid.toRows)
private def box27031_4_gram437_run0 : Option (Grid 12) := box27031_4_gram437_run0Rows.map Grid.ofRows
private theorem box27031_4_gram437_run0_eq : (box27031_4_gram436_left.bind (run row27031Orientation.signs 14 0x4297927474a042a0a480a270804384a0a470a4308043847187a0a370)) = box27031_4_gram437_run0 := by decide +kernel

private theorem box27031_4_gram437_run : box27031_4_gram436_left.bind (run row27031Orientation.signs 14 0x4297927474a042a0a480a270804384a0a470a4308043847187a0a370) = box27031_4_gram437_run0 :=
  box27031_4_gram437_run0_eq

def box27031_4_gram437 : Tree 12 := .close 14 0x4297927474a042a0a480a270804384a0a470a4308043847187a0a370
private theorem box27031_4_gram437_checked : box27031_4_gram437.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram436_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram437_run (by decide +kernel)

private def box27031_4_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram436_right.bind (run row27031Orientation.signs 32 0x1094914391729072934190419031214091439172934191a021a0a180a140a97492749174807370a29072a470a270427073407140927470a242a0a470a270a430))).map Grid.toRows)
private def box27031_4_gram438_run0 : Option (Grid 12) := box27031_4_gram438_run0Rows.map Grid.ofRows
private theorem box27031_4_gram438_run0_eq : (box27031_4_gram436_right.bind (run row27031Orientation.signs 32 0x1094914391729072934190419031214091439172934191a021a0a180a140a97492749174807370a29072a470a270427073407140927470a242a0a470a270a430)) = box27031_4_gram438_run0 := by decide +kernel

private theorem box27031_4_gram438_run : box27031_4_gram436_right.bind (run row27031Orientation.signs 32 0x1094914391729072934190419031214091439172934191a021a0a180a140a97492749174807370a29072a470a270427073407140927470a242a0a470a270a430) = box27031_4_gram438_run0 :=
  box27031_4_gram438_run0_eq

def box27031_4_gram438 : Tree 12 := .close 32 0x1094914391729072934190419031214091439172934191a021a0a180a140a97492749174807370a29072a470a270427073407140927470a242a0a470a270a430
private theorem box27031_4_gram438_checked : box27031_4_gram438.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram436_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram438_run (by decide +kernel)

def box27031_4_gram436 : Tree 12 := .split 11 0x4230807332707340907470a27341a270714071307320 0 10 (8114392596346) box27031_4_gram437 box27031_4_gram438
private theorem box27031_4_gram436_checked : box27031_4_gram436.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram434_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram436_run box27031_4_gram436_left_eq box27031_4_gram436_right_eq box27031_4_gram437_checked box27031_4_gram438_checked

def box27031_4_gram434 : Tree 12 := .split 1 0x4297 0 7 (119286636049816) box27031_4_gram435 box27031_4_gram436
private theorem box27031_4_gram434_checked : box27031_4_gram434.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram426_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram434_run box27031_4_gram434_left_eq box27031_4_gram434_right_eq box27031_4_gram435_checked box27031_4_gram436_checked

def box27031_4_gram426 : Tree 12 := .split 3 0x70a273a0a430 4 7 (-64837470614227) box27031_4_gram427 box27031_4_gram434
private theorem box27031_4_gram426_checked : box27031_4_gram426.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram425_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram426_run box27031_4_gram426_left_eq box27031_4_gram426_right_eq box27031_4_gram427_checked box27031_4_gram434_checked

private def box27031_4_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram425_right.bind (run row27031Orientation.signs 10 0x42107130321070a2a270213070a273a032a0a230))).map Grid.toRows)
private def box27031_4_gram439_run0 : Option (Grid 12) := box27031_4_gram439_run0Rows.map Grid.ofRows
private theorem box27031_4_gram439_run0_eq : (box27031_4_gram425_right.bind (run row27031Orientation.signs 10 0x42107130321070a2a270213070a273a032a0a230)) = box27031_4_gram439_run0 := by decide +kernel

private theorem box27031_4_gram439_run : box27031_4_gram425_right.bind (run row27031Orientation.signs 10 0x42107130321070a2a270213070a273a032a0a230) = box27031_4_gram439_run0 :=
  box27031_4_gram439_run0_eq

private def box27031_4_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram439_run0 0 0 4 7 (-64837470614227) false).map Grid.toRows)
private def box27031_4_gram439_left : Option (Grid 12) := box27031_4_gram439_leftRows.map Grid.ofRows
private theorem box27031_4_gram439_left_eq : splitChild? row27031Orientation.signs box27031_4_gram439_run0 0 0 4 7 (-64837470614227) false = box27031_4_gram439_left := by decide +kernel

private def box27031_4_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram439_run0 0 0 4 7 (-64837470614227) true).map Grid.toRows)
private def box27031_4_gram439_right : Option (Grid 12) := box27031_4_gram439_rightRows.map Grid.ofRows
private theorem box27031_4_gram439_right_eq : splitChild? row27031Orientation.signs box27031_4_gram439_run0 0 0 4 7 (-64837470614227) true = box27031_4_gram439_right := by decide +kernel

private def box27031_4_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram439_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_4_gram440_run0 : Option (Grid 12) := box27031_4_gram440_run0Rows.map Grid.ofRows
private theorem box27031_4_gram440_run0_eq : (box27031_4_gram439_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_4_gram440_run0 := by decide +kernel

private theorem box27031_4_gram440_run : box27031_4_gram439_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_4_gram440_run0 :=
  box27031_4_gram440_run0_eq

private def box27031_4_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram440_run0 0 0 0 10 (55614271545129) false).map Grid.toRows)
private def box27031_4_gram440_left : Option (Grid 12) := box27031_4_gram440_leftRows.map Grid.ofRows
private theorem box27031_4_gram440_left_eq : splitChild? row27031Orientation.signs box27031_4_gram440_run0 0 0 0 10 (55614271545129) false = box27031_4_gram440_left := by decide +kernel

private def box27031_4_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram440_run0 0 0 0 10 (55614271545129) true).map Grid.toRows)
private def box27031_4_gram440_right : Option (Grid 12) := box27031_4_gram440_rightRows.map Grid.ofRows
private theorem box27031_4_gram440_right_eq : splitChild? row27031Orientation.signs box27031_4_gram440_run0 0 0 0 10 (55614271545129) true = box27031_4_gram440_right := by decide +kernel

private def box27031_4_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram440_left.bind (run row27031Orientation.signs 6 0x42a0a470a27070a2a270a430))).map Grid.toRows)
private def box27031_4_gram441_run0 : Option (Grid 12) := box27031_4_gram441_run0Rows.map Grid.ofRows
private theorem box27031_4_gram441_run0_eq : (box27031_4_gram440_left.bind (run row27031Orientation.signs 6 0x42a0a470a27070a2a270a430)) = box27031_4_gram441_run0 := by decide +kernel

private theorem box27031_4_gram441_run : box27031_4_gram440_left.bind (run row27031Orientation.signs 6 0x42a0a470a27070a2a270a430) = box27031_4_gram441_run0 :=
  box27031_4_gram441_run0_eq

private def box27031_4_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram441_run0 0 0 4 7 (-88303735957386) false).map Grid.toRows)
private def box27031_4_gram441_left : Option (Grid 12) := box27031_4_gram441_leftRows.map Grid.ofRows
private theorem box27031_4_gram441_left_eq : splitChild? row27031Orientation.signs box27031_4_gram441_run0 0 0 4 7 (-88303735957386) false = box27031_4_gram441_left := by decide +kernel

private def box27031_4_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram441_run0 0 0 4 7 (-88303735957386) true).map Grid.toRows)
private def box27031_4_gram441_right : Option (Grid 12) := box27031_4_gram441_rightRows.map Grid.ofRows
private theorem box27031_4_gram441_right_eq : splitChild? row27031Orientation.signs box27031_4_gram441_run0 0 0 4 7 (-88303735957386) true = box27031_4_gram441_right := by decide +kernel

private def box27031_4_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram441_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_4_gram442_run0 : Option (Grid 12) := box27031_4_gram442_run0Rows.map Grid.ofRows
private theorem box27031_4_gram442_run0_eq : (box27031_4_gram441_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_4_gram442_run0 := by decide +kernel

private theorem box27031_4_gram442_run : box27031_4_gram441_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_4_gram442_run0 :=
  box27031_4_gram442_run0_eq

def box27031_4_gram442 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_4_gram442_checked : box27031_4_gram442.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram441_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram442_run (by decide +kernel)

private def box27031_4_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram441_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_4_gram443_run0 : Option (Grid 12) := box27031_4_gram443_run0Rows.map Grid.ofRows
private theorem box27031_4_gram443_run0_eq : (box27031_4_gram441_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_4_gram443_run0 := by decide +kernel

private theorem box27031_4_gram443_run : box27031_4_gram441_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_4_gram443_run0 :=
  box27031_4_gram443_run0_eq

def box27031_4_gram443 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_4_gram443_checked : box27031_4_gram443.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram441_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram443_run (by decide +kernel)

def box27031_4_gram441 : Tree 12 := .split 6 0x42a0a470a27070a2a270a430 4 7 (-88303735957386) box27031_4_gram442 box27031_4_gram443
private theorem box27031_4_gram441_checked : box27031_4_gram441.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram440_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram441_run box27031_4_gram441_left_eq box27031_4_gram441_right_eq box27031_4_gram442_checked box27031_4_gram443_checked

private def box27031_4_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram440_right.bind (run row27031Orientation.signs 32 0x20515241504154a0a47021407420429752a354a1a4515021a2704270a1402130321092a7a97452a370a2a451a270a340a1402130321070a2a451a270a14070a2a4514231a270a140213070a232a0a470a430))).map Grid.toRows)
private def box27031_4_gram444_run0 : Option (Grid 12) := box27031_4_gram444_run0Rows.map Grid.ofRows
private theorem box27031_4_gram444_run0_eq : (box27031_4_gram440_right.bind (run row27031Orientation.signs 32 0x20515241504154a0a47021407420429752a354a1a4515021a2704270a1402130321092a7a97452a370a2a451a270a340a1402130321070a2a451a270a14070a2a4514231a270a140213070a232a0a470a430)) = box27031_4_gram444_run0 := by decide +kernel

private def box27031_4_gram444_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram444_run0.bind (run row27031Orientation.signs 9 0x20515241504154a0a47021407420429752a3))).map Grid.toRows)
private def box27031_4_gram444_run32 : Option (Grid 12) := box27031_4_gram444_run32Rows.map Grid.ofRows
private theorem box27031_4_gram444_run32_eq : (box27031_4_gram444_run0.bind (run row27031Orientation.signs 9 0x20515241504154a0a47021407420429752a3)) = box27031_4_gram444_run32 := by decide +kernel

private theorem box27031_4_gram444_run : box27031_4_gram440_right.bind (run row27031Orientation.signs 41 0x20515241504154a0a47021407420429752a354a1a4515021a2704270a1402130321092a7a97452a370a2a451a270a340a1402130321070a2a451a270a14070a2a4514231a270a140213070a232a0a470a430) = box27031_4_gram444_run32 :=
  run_from_eq row27031Orientation.signs 32 9 0x20515241504154a0a47021407420429752a354a1a4515021a2704270a1402130321092a7a97452a370a2a451a270a340a1402130321070a2a451a270a14070a2a4514231a270a140213070a232a0a470a430 box27031_4_gram444_run0_eq (box27031_4_gram444_run32_eq)

def box27031_4_gram444 : Tree 12 := .close 41 0x20515241504154a0a47021407420429752a354a1a4515021a2704270a1402130321092a7a97452a370a2a451a270a340a1402130321070a2a451a270a14070a2a4514231a270a140213070a232a0a470a430
private theorem box27031_4_gram444_checked : box27031_4_gram444.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram440_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram444_run (by decide +kernel)

def box27031_4_gram440 : Tree 12 := .split 1 0x4297 0 10 (55614271545129) box27031_4_gram441 box27031_4_gram444
private theorem box27031_4_gram440_checked : box27031_4_gram440.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram439_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram440_run box27031_4_gram440_left_eq box27031_4_gram440_right_eq box27031_4_gram441_checked box27031_4_gram444_checked

private def box27031_4_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram439_right.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_4_gram445_run0 : Option (Grid 12) := box27031_4_gram445_run0Rows.map Grid.ofRows
private theorem box27031_4_gram445_run0_eq : (box27031_4_gram439_right.bind (run row27031Orientation.signs 1 0x4297)) = box27031_4_gram445_run0 := by decide +kernel

private theorem box27031_4_gram445_run : box27031_4_gram439_right.bind (run row27031Orientation.signs 1 0x4297) = box27031_4_gram445_run0 :=
  box27031_4_gram445_run0_eq

private def box27031_4_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram445_run0 0 0 0 10 (55614271545129) false).map Grid.toRows)
private def box27031_4_gram445_left : Option (Grid 12) := box27031_4_gram445_leftRows.map Grid.ofRows
private theorem box27031_4_gram445_left_eq : splitChild? row27031Orientation.signs box27031_4_gram445_run0 0 0 0 10 (55614271545129) false = box27031_4_gram445_left := by decide +kernel

private def box27031_4_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram445_run0 0 0 0 10 (55614271545129) true).map Grid.toRows)
private def box27031_4_gram445_right : Option (Grid 12) := box27031_4_gram445_rightRows.map Grid.ofRows
private theorem box27031_4_gram445_right_eq : splitChild? row27031Orientation.signs box27031_4_gram445_run0 0 0 0 10 (55614271545129) true = box27031_4_gram445_right := by decide +kernel

private def box27031_4_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram445_left.bind (run row27031Orientation.signs 11 0x21a0a270a140a12042a0a470213070a232a0a270a430))).map Grid.toRows)
private def box27031_4_gram446_run0 : Option (Grid 12) := box27031_4_gram446_run0Rows.map Grid.ofRows
private theorem box27031_4_gram446_run0_eq : (box27031_4_gram445_left.bind (run row27031Orientation.signs 11 0x21a0a270a140a12042a0a470213070a232a0a270a430)) = box27031_4_gram446_run0 := by decide +kernel

private theorem box27031_4_gram446_run : box27031_4_gram445_left.bind (run row27031Orientation.signs 11 0x21a0a270a140a12042a0a470213070a232a0a270a430) = box27031_4_gram446_run0 :=
  box27031_4_gram446_run0_eq

private def box27031_4_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram446_run0 0 0 4 7 (-41371205271069) false).map Grid.toRows)
private def box27031_4_gram446_left : Option (Grid 12) := box27031_4_gram446_leftRows.map Grid.ofRows
private theorem box27031_4_gram446_left_eq : splitChild? row27031Orientation.signs box27031_4_gram446_run0 0 0 4 7 (-41371205271069) false = box27031_4_gram446_left := by decide +kernel

private def box27031_4_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram446_run0 0 0 4 7 (-41371205271069) true).map Grid.toRows)
private def box27031_4_gram446_right : Option (Grid 12) := box27031_4_gram446_rightRows.map Grid.ofRows
private theorem box27031_4_gram446_right_eq : splitChild? row27031Orientation.signs box27031_4_gram446_run0 0 0 4 7 (-41371205271069) true = box27031_4_gram446_right := by decide +kernel

private def box27031_4_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram446_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_4_gram447_run0 : Option (Grid 12) := box27031_4_gram447_run0Rows.map Grid.ofRows
private theorem box27031_4_gram447_run0_eq : (box27031_4_gram446_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_4_gram447_run0 := by decide +kernel

private theorem box27031_4_gram447_run : box27031_4_gram446_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_4_gram447_run0 :=
  box27031_4_gram447_run0_eq

def box27031_4_gram447 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_4_gram447_checked : box27031_4_gram447.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram446_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram447_run (by decide +kernel)

private def box27031_4_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram446_right.bind (run row27031Orientation.signs 7 0x3194917221404297927442707140))).map Grid.toRows)
private def box27031_4_gram448_run0 : Option (Grid 12) := box27031_4_gram448_run0Rows.map Grid.ofRows
private theorem box27031_4_gram448_run0_eq : (box27031_4_gram446_right.bind (run row27031Orientation.signs 7 0x3194917221404297927442707140)) = box27031_4_gram448_run0 := by decide +kernel

private theorem box27031_4_gram448_run : box27031_4_gram446_right.bind (run row27031Orientation.signs 7 0x3194917221404297927442707140) = box27031_4_gram448_run0 :=
  box27031_4_gram448_run0_eq

def box27031_4_gram448 : Tree 12 := .close 7 0x3194917221404297927442707140
private theorem box27031_4_gram448_checked : box27031_4_gram448.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram446_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram448_run (by decide +kernel)

def box27031_4_gram446 : Tree 12 := .split 11 0x21a0a270a140a12042a0a470213070a232a0a270a430 4 7 (-41371205271069) box27031_4_gram447 box27031_4_gram448
private theorem box27031_4_gram446_checked : box27031_4_gram446.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram445_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram446_run box27031_4_gram446_left_eq box27031_4_gram446_right_eq box27031_4_gram447_checked box27031_4_gram448_checked

private def box27031_4_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram445_right.bind (run row27031Orientation.signs 32 0xa051504154a050a454a1a451502154a0a14021303210a4515021a4703270a14021402130321070a2a451a2704270327073402130a120321070a24231a270213070a232a0a270a430))).map Grid.toRows)
private def box27031_4_gram449_run0 : Option (Grid 12) := box27031_4_gram449_run0Rows.map Grid.ofRows
private theorem box27031_4_gram449_run0_eq : (box27031_4_gram445_right.bind (run row27031Orientation.signs 32 0xa051504154a050a454a1a451502154a0a14021303210a4515021a4703270a14021402130321070a2a451a2704270327073402130a120321070a24231a270213070a232a0a270a430)) = box27031_4_gram449_run0 := by decide +kernel

private def box27031_4_gram449_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram449_run0.bind (run row27031Orientation.signs 4 0xa051504154a050a4))).map Grid.toRows)
private def box27031_4_gram449_run32 : Option (Grid 12) := box27031_4_gram449_run32Rows.map Grid.ofRows
private theorem box27031_4_gram449_run32_eq : (box27031_4_gram449_run0.bind (run row27031Orientation.signs 4 0xa051504154a050a4)) = box27031_4_gram449_run32 := by decide +kernel

private theorem box27031_4_gram449_run : box27031_4_gram445_right.bind (run row27031Orientation.signs 36 0xa051504154a050a454a1a451502154a0a14021303210a4515021a4703270a14021402130321070a2a451a2704270327073402130a120321070a24231a270213070a232a0a270a430) = box27031_4_gram449_run32 :=
  run_from_eq row27031Orientation.signs 32 4 0xa051504154a050a454a1a451502154a0a14021303210a4515021a4703270a14021402130321070a2a451a2704270327073402130a120321070a24231a270213070a232a0a270a430 box27031_4_gram449_run0_eq (box27031_4_gram449_run32_eq)

def box27031_4_gram449 : Tree 12 := .close 36 0xa051504154a050a454a1a451502154a0a14021303210a4515021a4703270a14021402130321070a2a451a2704270327073402130a120321070a24231a270213070a232a0a270a430
private theorem box27031_4_gram449_checked : box27031_4_gram449.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram445_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram449_run (by decide +kernel)

def box27031_4_gram445 : Tree 12 := .split 1 0x4297 0 10 (55614271545129) box27031_4_gram446 box27031_4_gram449
private theorem box27031_4_gram445_checked : box27031_4_gram445.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram439_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram445_run box27031_4_gram445_left_eq box27031_4_gram445_right_eq box27031_4_gram446_checked box27031_4_gram449_checked

def box27031_4_gram439 : Tree 12 := .split 10 0x42107130321070a2a270213070a273a032a0a230 4 7 (-64837470614227) box27031_4_gram440 box27031_4_gram445
private theorem box27031_4_gram439_checked : box27031_4_gram439.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram425_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram439_run box27031_4_gram439_left_eq box27031_4_gram439_right_eq box27031_4_gram440_checked box27031_4_gram445_checked

def box27031_4_gram425 : Tree 12 := .split 0 0x0 0 10 (31864332070738) box27031_4_gram426 box27031_4_gram439
private theorem box27031_4_gram425_checked : box27031_4_gram425.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram411_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram425_run box27031_4_gram425_left_eq box27031_4_gram425_right_eq box27031_4_gram426_checked box27031_4_gram439_checked

def box27031_4_gram411 : Tree 12 := .split 0 0x0 0 7 (85958733782075) box27031_4_gram412 box27031_4_gram425
theorem box27031_4_gram411_checked : box27031_4_gram411.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram349_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram411_run box27031_4_gram411_left_eq box27031_4_gram411_right_eq box27031_4_gram412_checked box27031_4_gram425_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

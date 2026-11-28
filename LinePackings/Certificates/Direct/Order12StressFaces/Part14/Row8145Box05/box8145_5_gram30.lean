module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box05.Bounds

/-! # Gram checks for row 8145 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8145_5_gram30_run : box8145_5_gram0_right.bind (run row8145Orientation.signs 0 0x0) = box8145_5_gram0_right :=
  run_from_zero row8145Orientation.signs 0 box8145_5_gram0_right

private def box8145_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram0_right 0 0 4 5 (112494026408898) false).map Grid.toRows)
private def box8145_5_gram30_left : Option (Grid 12) := box8145_5_gram30_leftRows.map Grid.ofRows
private theorem box8145_5_gram30_left_eq : splitChild? row8145Orientation.signs box8145_5_gram0_right 0 0 4 5 (112494026408898) false = box8145_5_gram30_left := by decide +kernel

private def box8145_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram0_right 0 0 4 5 (112494026408898) true).map Grid.toRows)
private def box8145_5_gram30_right : Option (Grid 12) := box8145_5_gram30_rightRows.map Grid.ofRows
private theorem box8145_5_gram30_right_eq : splitChild? row8145Orientation.signs box8145_5_gram0_right 0 0 4 5 (112494026408898) true = box8145_5_gram30_right := by decide +kernel

private theorem box8145_5_gram31_run : box8145_5_gram30_left.bind (run row8145Orientation.signs 0 0x0) = box8145_5_gram30_left :=
  run_from_zero row8145Orientation.signs 0 box8145_5_gram30_left

private def box8145_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram30_left 0 0 5 6 (111603549352037) false).map Grid.toRows)
private def box8145_5_gram31_left : Option (Grid 12) := box8145_5_gram31_leftRows.map Grid.ofRows
private theorem box8145_5_gram31_left_eq : splitChild? row8145Orientation.signs box8145_5_gram30_left 0 0 5 6 (111603549352037) false = box8145_5_gram31_left := by decide +kernel

private def box8145_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram30_left 0 0 5 6 (111603549352037) true).map Grid.toRows)
private def box8145_5_gram31_right : Option (Grid 12) := box8145_5_gram31_rightRows.map Grid.ofRows
private theorem box8145_5_gram31_right_eq : splitChild? row8145Orientation.signs box8145_5_gram30_left 0 0 5 6 (111603549352037) true = box8145_5_gram31_right := by decide +kernel

private theorem box8145_5_gram32_run : box8145_5_gram31_left.bind (run row8145Orientation.signs 0 0x0) = box8145_5_gram31_left :=
  run_from_zero row8145Orientation.signs 0 box8145_5_gram31_left

private def box8145_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram31_left 0 0 1 5 (130775167587075) false).map Grid.toRows)
private def box8145_5_gram32_left : Option (Grid 12) := box8145_5_gram32_leftRows.map Grid.ofRows
private theorem box8145_5_gram32_left_eq : splitChild? row8145Orientation.signs box8145_5_gram31_left 0 0 1 5 (130775167587075) false = box8145_5_gram32_left := by decide +kernel

private def box8145_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram31_left 0 0 1 5 (130775167587075) true).map Grid.toRows)
private def box8145_5_gram32_right : Option (Grid 12) := box8145_5_gram32_rightRows.map Grid.ofRows
private theorem box8145_5_gram32_right_eq : splitChild? row8145Orientation.signs box8145_5_gram31_left 0 0 1 5 (130775167587075) true = box8145_5_gram32_right := by decide +kernel

private theorem box8145_5_gram33_run : box8145_5_gram32_left.bind (run row8145Orientation.signs 0 0x0) = box8145_5_gram32_left :=
  run_from_zero row8145Orientation.signs 0 box8145_5_gram32_left

private def box8145_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram32_left 0 0 4 5 (65738790323292) false).map Grid.toRows)
private def box8145_5_gram33_left : Option (Grid 12) := box8145_5_gram33_leftRows.map Grid.ofRows
private theorem box8145_5_gram33_left_eq : splitChild? row8145Orientation.signs box8145_5_gram32_left 0 0 4 5 (65738790323292) false = box8145_5_gram33_left := by decide +kernel

private def box8145_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram32_left 0 0 4 5 (65738790323292) true).map Grid.toRows)
private def box8145_5_gram33_right : Option (Grid 12) := box8145_5_gram33_rightRows.map Grid.ofRows
private theorem box8145_5_gram33_right_eq : splitChild? row8145Orientation.signs box8145_5_gram32_left 0 0 4 5 (65738790323292) true = box8145_5_gram33_right := by decide +kernel

private def box8145_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram33_left.bind (run row8145Orientation.signs 3 0x213032102154))).map Grid.toRows)
private def box8145_5_gram34_run0 : Option (Grid 12) := box8145_5_gram34_run0Rows.map Grid.ofRows
private theorem box8145_5_gram34_run0_eq : (box8145_5_gram33_left.bind (run row8145Orientation.signs 3 0x213032102154)) = box8145_5_gram34_run0 := by decide +kernel

private theorem box8145_5_gram34_run : box8145_5_gram33_left.bind (run row8145Orientation.signs 3 0x213032102154) = box8145_5_gram34_run0 :=
  box8145_5_gram34_run0_eq

private def box8145_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram34_run0 0 0 5 6 (65293551794861) false).map Grid.toRows)
private def box8145_5_gram34_left : Option (Grid 12) := box8145_5_gram34_leftRows.map Grid.ofRows
private theorem box8145_5_gram34_left_eq : splitChild? row8145Orientation.signs box8145_5_gram34_run0 0 0 5 6 (65293551794861) false = box8145_5_gram34_left := by decide +kernel

private def box8145_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram34_run0 0 0 5 6 (65293551794861) true).map Grid.toRows)
private def box8145_5_gram34_right : Option (Grid 12) := box8145_5_gram34_rightRows.map Grid.ofRows
private theorem box8145_5_gram34_right_eq : splitChild? row8145Orientation.signs box8145_5_gram34_run0 0 0 5 6 (65293551794861) true = box8145_5_gram34_right := by decide +kernel

private def box8145_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram34_left.bind (run row8145Orientation.signs 32 0xa184817471a3a3626352a1525142743263215321432172302130321074a8a38742a6a465a1658165216586a472646354615465a2834253425142634143212130321082a642a6a465a2652165865465a2514221305320321082a942a692a5a465a265216565a2a452a265))).map Grid.toRows)
private def box8145_5_gram35_run0 : Option (Grid 12) := box8145_5_gram35_run0Rows.map Grid.ofRows
private theorem box8145_5_gram35_run0_eq : (box8145_5_gram34_left.bind (run row8145Orientation.signs 32 0xa184817471a3a3626352a1525142743263215321432172302130321074a8a38742a6a465a1658165216586a472646354615465a2834253425142634143212130321082a642a6a465a2652165865465a2514221305320321082a942a692a5a465a265216565a2a452a265)) = box8145_5_gram35_run0 := by decide +kernel

private def box8145_5_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram35_run0.bind (run row8145Orientation.signs 21 0xa184817471a3a3626352a1525142743263215321432172302130321074a8a38742a6a465a16581652165))).map Grid.toRows)
private def box8145_5_gram35_run32 : Option (Grid 12) := box8145_5_gram35_run32Rows.map Grid.ofRows
private theorem box8145_5_gram35_run32_eq : (box8145_5_gram35_run0.bind (run row8145Orientation.signs 21 0xa184817471a3a3626352a1525142743263215321432172302130321074a8a38742a6a465a16581652165)) = box8145_5_gram35_run32 := by decide +kernel

private theorem box8145_5_gram35_run : box8145_5_gram34_left.bind (run row8145Orientation.signs 53 0xa184817471a3a3626352a1525142743263215321432172302130321074a8a38742a6a465a1658165216586a472646354615465a2834253425142634143212130321082a642a6a465a2652165865465a2514221305320321082a942a692a5a465a265216565a2a452a265) = box8145_5_gram35_run32 :=
  run_from_eq row8145Orientation.signs 32 21 0xa184817471a3a3626352a1525142743263215321432172302130321074a8a38742a6a465a1658165216586a472646354615465a2834253425142634143212130321082a642a6a465a2652165865465a2514221305320321082a942a692a5a465a265216565a2a452a265 box8145_5_gram35_run0_eq (box8145_5_gram35_run32_eq)

def box8145_5_gram35 : Tree 12 := .close 53 0xa184817471a3a3626352a1525142743263215321432172302130321074a8a38742a6a465a1658165216586a472646354615465a2834253425142634143212130321082a642a6a465a2652165865465a2514221305320321082a942a692a5a465a265216565a2a452a265
private theorem box8145_5_gram35_checked : box8145_5_gram35.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram34_left = true :=
  Tree.checkToFrom_close_eq box8145_5_gram35_run (by decide +kernel)

private def box8145_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram34_right.bind (run row8145Orientation.signs 2 0xa452a265))).map Grid.toRows)
private def box8145_5_gram36_run0 : Option (Grid 12) := box8145_5_gram36_run0Rows.map Grid.ofRows
private theorem box8145_5_gram36_run0_eq : (box8145_5_gram34_right.bind (run row8145Orientation.signs 2 0xa452a265)) = box8145_5_gram36_run0 := by decide +kernel

private theorem box8145_5_gram36_run : box8145_5_gram34_right.bind (run row8145Orientation.signs 2 0xa452a265) = box8145_5_gram36_run0 :=
  box8145_5_gram36_run0_eq

private def box8145_5_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram36_run0 0 0 1 5 (93160502090557) false).map Grid.toRows)
private def box8145_5_gram36_left : Option (Grid 12) := box8145_5_gram36_leftRows.map Grid.ofRows
private theorem box8145_5_gram36_left_eq : splitChild? row8145Orientation.signs box8145_5_gram36_run0 0 0 1 5 (93160502090557) false = box8145_5_gram36_left := by decide +kernel

private def box8145_5_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram36_run0 0 0 1 5 (93160502090557) true).map Grid.toRows)
private def box8145_5_gram36_right : Option (Grid 12) := box8145_5_gram36_rightRows.map Grid.ofRows
private theorem box8145_5_gram36_right_eq : splitChild? row8145Orientation.signs box8145_5_gram36_run0 0 0 1 5 (93160502090557) true = box8145_5_gram36_right := by decide +kernel

private def box8145_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram36_left.bind (run row8145Orientation.signs 5 0x21303210213032102154))).map Grid.toRows)
private def box8145_5_gram37_run0 : Option (Grid 12) := box8145_5_gram37_run0Rows.map Grid.ofRows
private theorem box8145_5_gram37_run0_eq : (box8145_5_gram36_left.bind (run row8145Orientation.signs 5 0x21303210213032102154)) = box8145_5_gram37_run0 := by decide +kernel

private theorem box8145_5_gram37_run : box8145_5_gram36_left.bind (run row8145Orientation.signs 5 0x21303210213032102154) = box8145_5_gram37_run0 :=
  box8145_5_gram37_run0_eq

private def box8145_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram37_run0 0 0 4 5 (42361172280489) false).map Grid.toRows)
private def box8145_5_gram37_left : Option (Grid 12) := box8145_5_gram37_leftRows.map Grid.ofRows
private theorem box8145_5_gram37_left_eq : splitChild? row8145Orientation.signs box8145_5_gram37_run0 0 0 4 5 (42361172280489) false = box8145_5_gram37_left := by decide +kernel

private def box8145_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram37_run0 0 0 4 5 (42361172280489) true).map Grid.toRows)
private def box8145_5_gram37_right : Option (Grid 12) := box8145_5_gram37_rightRows.map Grid.ofRows
private theorem box8145_5_gram37_right_eq : splitChild? row8145Orientation.signs box8145_5_gram37_run0 0 0 4 5 (42361172280489) true = box8145_5_gram37_right := by decide +kernel

private def box8145_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram37_left.bind (run row8145Orientation.signs 19 0x6541652121303210216551646154516261526521213032105164615461526521213032102154))).map Grid.toRows)
private def box8145_5_gram38_run0 : Option (Grid 12) := box8145_5_gram38_run0Rows.map Grid.ofRows
private theorem box8145_5_gram38_run0_eq : (box8145_5_gram37_left.bind (run row8145Orientation.signs 19 0x6541652121303210216551646154516261526521213032105164615461526521213032102154)) = box8145_5_gram38_run0 := by decide +kernel

private theorem box8145_5_gram38_run : box8145_5_gram37_left.bind (run row8145Orientation.signs 19 0x6541652121303210216551646154516261526521213032105164615461526521213032102154) = box8145_5_gram38_run0 :=
  box8145_5_gram38_run0_eq

def box8145_5_gram38 : Tree 12 := .close 19 0x6541652121303210216551646154516261526521213032105164615461526521213032102154
private theorem box8145_5_gram38_checked : box8145_5_gram38.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram37_left = true :=
  Tree.checkToFrom_close_eq box8145_5_gram38_run (by decide +kernel)

private def box8145_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram37_right.bind (run row8145Orientation.signs 32 0x318281323281823183212130321082a686a5218481648654615283428142854165212130321085a682a686a52184865481928541431082a681a686a5a18486548192a16261524051854182412130321082a68192a15250428291405182412130321086b982a69654865492549154215450424051))).map Grid.toRows)
private def box8145_5_gram39_run0 : Option (Grid 12) := box8145_5_gram39_run0Rows.map Grid.ofRows
private theorem box8145_5_gram39_run0_eq : (box8145_5_gram37_right.bind (run row8145Orientation.signs 32 0x318281323281823183212130321082a686a5218481648654615283428142854165212130321085a682a686a52184865481928541431082a681a686a5a18486548192a16261524051854182412130321082a68192a15250428291405182412130321086b982a69654865492549154215450424051)) = box8145_5_gram39_run0 := by decide +kernel

private def box8145_5_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram39_run0.bind (run row8145Orientation.signs 26 0x318281323281823183212130321082a686a5218481648654615283428142854165212130321085a682a686a52184865481928541))).map Grid.toRows)
private def box8145_5_gram39_run32 : Option (Grid 12) := box8145_5_gram39_run32Rows.map Grid.ofRows
private theorem box8145_5_gram39_run32_eq : (box8145_5_gram39_run0.bind (run row8145Orientation.signs 26 0x318281323281823183212130321082a686a5218481648654615283428142854165212130321085a682a686a52184865481928541)) = box8145_5_gram39_run32 := by decide +kernel

private theorem box8145_5_gram39_run : box8145_5_gram37_right.bind (run row8145Orientation.signs 58 0x318281323281823183212130321082a686a5218481648654615283428142854165212130321085a682a686a52184865481928541431082a681a686a5a18486548192a16261524051854182412130321082a68192a15250428291405182412130321086b982a69654865492549154215450424051) = box8145_5_gram39_run32 :=
  run_from_eq row8145Orientation.signs 32 26 0x318281323281823183212130321082a686a5218481648654615283428142854165212130321085a682a686a52184865481928541431082a681a686a5a18486548192a16261524051854182412130321082a68192a15250428291405182412130321086b982a69654865492549154215450424051 box8145_5_gram39_run0_eq (box8145_5_gram39_run32_eq)

def box8145_5_gram39 : Tree 12 := .close 58 0x318281323281823183212130321082a686a5218481648654615283428142854165212130321085a682a686a52184865481928541431082a681a686a5a18486548192a16261524051854182412130321082a68192a15250428291405182412130321086b982a69654865492549154215450424051
private theorem box8145_5_gram39_checked : box8145_5_gram39.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram37_right = true :=
  Tree.checkToFrom_close_eq box8145_5_gram39_run (by decide +kernel)

def box8145_5_gram37 : Tree 12 := .split 5 0x21303210213032102154 4 5 (42361172280489) box8145_5_gram38 box8145_5_gram39
private theorem box8145_5_gram37_checked : box8145_5_gram37.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram36_left = true :=
  Tree.checkToFrom_split_eq box8145_5_gram37_run box8145_5_gram37_left_eq box8145_5_gram37_right_eq box8145_5_gram38_checked box8145_5_gram39_checked

private def box8145_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram36_right.bind (run row8145Orientation.signs 17 0x60424251605140516521542121303210215451626052504250414021213032102154))).map Grid.toRows)
private def box8145_5_gram40_run0 : Option (Grid 12) := box8145_5_gram40_run0Rows.map Grid.ofRows
private theorem box8145_5_gram40_run0_eq : (box8145_5_gram36_right.bind (run row8145Orientation.signs 17 0x60424251605140516521542121303210215451626052504250414021213032102154)) = box8145_5_gram40_run0 := by decide +kernel

private theorem box8145_5_gram40_run : box8145_5_gram36_right.bind (run row8145Orientation.signs 17 0x60424251605140516521542121303210215451626052504250414021213032102154) = box8145_5_gram40_run0 :=
  box8145_5_gram40_run0_eq

def box8145_5_gram40 : Tree 12 := .close 17 0x60424251605140516521542121303210215451626052504250414021213032102154
private theorem box8145_5_gram40_checked : box8145_5_gram40.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram36_right = true :=
  Tree.checkToFrom_close_eq box8145_5_gram40_run (by decide +kernel)

def box8145_5_gram36 : Tree 12 := .split 2 0xa452a265 1 5 (93160502090557) box8145_5_gram37 box8145_5_gram40
private theorem box8145_5_gram36_checked : box8145_5_gram36.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram34_right = true :=
  Tree.checkToFrom_split_eq box8145_5_gram36_run box8145_5_gram36_left_eq box8145_5_gram36_right_eq box8145_5_gram37_checked box8145_5_gram40_checked

def box8145_5_gram34 : Tree 12 := .split 3 0x213032102154 5 6 (65293551794861) box8145_5_gram35 box8145_5_gram36
private theorem box8145_5_gram34_checked : box8145_5_gram34.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram33_left = true :=
  Tree.checkToFrom_split_eq box8145_5_gram34_run box8145_5_gram34_left_eq box8145_5_gram34_right_eq box8145_5_gram35_checked box8145_5_gram36_checked

private def box8145_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram33_right.bind (run row8145Orientation.signs 1 0x9254))).map Grid.toRows)
private def box8145_5_gram41_run0 : Option (Grid 12) := box8145_5_gram41_run0Rows.map Grid.ofRows
private theorem box8145_5_gram41_run0_eq : (box8145_5_gram33_right.bind (run row8145Orientation.signs 1 0x9254)) = box8145_5_gram41_run0 := by decide +kernel

private theorem box8145_5_gram41_run : box8145_5_gram33_right.bind (run row8145Orientation.signs 1 0x9254) = box8145_5_gram41_run0 :=
  box8145_5_gram41_run0_eq

private def box8145_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram41_run0 0 0 5 6 (65293551794861) false).map Grid.toRows)
private def box8145_5_gram41_left : Option (Grid 12) := box8145_5_gram41_leftRows.map Grid.ofRows
private theorem box8145_5_gram41_left_eq : splitChild? row8145Orientation.signs box8145_5_gram41_run0 0 0 5 6 (65293551794861) false = box8145_5_gram41_left := by decide +kernel

private def box8145_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram41_run0 0 0 5 6 (65293551794861) true).map Grid.toRows)
private def box8145_5_gram41_right : Option (Grid 12) := box8145_5_gram41_rightRows.map Grid.ofRows
private theorem box8145_5_gram41_right_eq : splitChild? row8145Orientation.signs box8145_5_gram41_run0 0 0 5 6 (65293551794861) true = box8145_5_gram41_right := by decide +kernel

private def box8145_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram41_left.bind (run row8145Orientation.signs 32 0x107371434382834274328241432121303210729882a686a54265216570a4726485a265a25162a0525042a4618241502140212130321085a674a681a6a465a2654265a1652165865465a28192a1625162a1522130321082a6a2652165865465a221303210a265216565a2a265))).map Grid.toRows)
private def box8145_5_gram42_run0 : Option (Grid 12) := box8145_5_gram42_run0Rows.map Grid.ofRows
private theorem box8145_5_gram42_run0_eq : (box8145_5_gram41_left.bind (run row8145Orientation.signs 32 0x107371434382834274328241432121303210729882a686a54265216570a4726485a265a25162a0525042a4618241502140212130321085a674a681a6a465a2654265a1652165865465a28192a1625162a1522130321082a6a2652165865465a221303210a265216565a2a265)) = box8145_5_gram42_run0 := by decide +kernel

private def box8145_5_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram42_run0.bind (run row8145Orientation.signs 22 0x107371434382834274328241432121303210729882a686a54265216570a4726485a265a25162a0525042a461))).map Grid.toRows)
private def box8145_5_gram42_run32 : Option (Grid 12) := box8145_5_gram42_run32Rows.map Grid.ofRows
private theorem box8145_5_gram42_run32_eq : (box8145_5_gram42_run0.bind (run row8145Orientation.signs 22 0x107371434382834274328241432121303210729882a686a54265216570a4726485a265a25162a0525042a461)) = box8145_5_gram42_run32 := by decide +kernel

private theorem box8145_5_gram42_run : box8145_5_gram41_left.bind (run row8145Orientation.signs 54 0x107371434382834274328241432121303210729882a686a54265216570a4726485a265a25162a0525042a4618241502140212130321085a674a681a6a465a2654265a1652165865465a28192a1625162a1522130321082a6a2652165865465a221303210a265216565a2a265) = box8145_5_gram42_run32 :=
  run_from_eq row8145Orientation.signs 32 22 0x107371434382834274328241432121303210729882a686a54265216570a4726485a265a25162a0525042a4618241502140212130321085a674a681a6a465a2654265a1652165865465a28192a1625162a1522130321082a6a2652165865465a221303210a265216565a2a265 box8145_5_gram42_run0_eq (box8145_5_gram42_run32_eq)

def box8145_5_gram42 : Tree 12 := .close 54 0x107371434382834274328241432121303210729882a686a54265216570a4726485a265a25162a0525042a4618241502140212130321085a674a681a6a465a2654265a1652165865465a28192a1625162a1522130321082a6a2652165865465a221303210a265216565a2a265
private theorem box8145_5_gram42_checked : box8145_5_gram42.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram41_left = true :=
  Tree.checkToFrom_close_eq box8145_5_gram42_run (by decide +kernel)

private def box8145_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram41_right.bind (run row8145Orientation.signs 3 0x82a6a2658654))).map Grid.toRows)
private def box8145_5_gram43_run0 : Option (Grid 12) := box8145_5_gram43_run0Rows.map Grid.ofRows
private theorem box8145_5_gram43_run0_eq : (box8145_5_gram41_right.bind (run row8145Orientation.signs 3 0x82a6a2658654)) = box8145_5_gram43_run0 := by decide +kernel

private theorem box8145_5_gram43_run : box8145_5_gram41_right.bind (run row8145Orientation.signs 3 0x82a6a2658654) = box8145_5_gram43_run0 :=
  box8145_5_gram43_run0_eq

private def box8145_5_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram43_run0 0 0 1 5 (93160502090557) false).map Grid.toRows)
private def box8145_5_gram43_left : Option (Grid 12) := box8145_5_gram43_leftRows.map Grid.ofRows
private theorem box8145_5_gram43_left_eq : splitChild? row8145Orientation.signs box8145_5_gram43_run0 0 0 1 5 (93160502090557) false = box8145_5_gram43_left := by decide +kernel

private def box8145_5_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram43_run0 0 0 1 5 (93160502090557) true).map Grid.toRows)
private def box8145_5_gram43_right : Option (Grid 12) := box8145_5_gram43_rightRows.map Grid.ofRows
private theorem box8145_5_gram43_right_eq : splitChild? row8145Orientation.signs box8145_5_gram43_run0 0 0 1 5 (93160502090557) true = box8145_5_gram43_right := by decide +kernel

private def box8145_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram43_left.bind (run row8145Orientation.signs 21 0xa162a152615221303210218481929251213032102184819291428291824121303210a165216581949154))).map Grid.toRows)
private def box8145_5_gram44_run0 : Option (Grid 12) := box8145_5_gram44_run0Rows.map Grid.ofRows
private theorem box8145_5_gram44_run0_eq : (box8145_5_gram43_left.bind (run row8145Orientation.signs 21 0xa162a152615221303210218481929251213032102184819291428291824121303210a165216581949154)) = box8145_5_gram44_run0 := by decide +kernel

private theorem box8145_5_gram44_run : box8145_5_gram43_left.bind (run row8145Orientation.signs 21 0xa162a152615221303210218481929251213032102184819291428291824121303210a165216581949154) = box8145_5_gram44_run0 :=
  box8145_5_gram44_run0_eq

private def box8145_5_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram44_run0 0 0 4 5 (89116408366095) false).map Grid.toRows)
private def box8145_5_gram44_left : Option (Grid 12) := box8145_5_gram44_leftRows.map Grid.ofRows
private theorem box8145_5_gram44_left_eq : splitChild? row8145Orientation.signs box8145_5_gram44_run0 0 0 4 5 (89116408366095) false = box8145_5_gram44_left := by decide +kernel

private def box8145_5_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram44_run0 0 0 4 5 (89116408366095) true).map Grid.toRows)
private def box8145_5_gram44_right : Option (Grid 12) := box8145_5_gram44_rightRows.map Grid.ofRows
private theorem box8145_5_gram44_right_eq : splitChild? row8145Orientation.signs box8145_5_gram44_run0 0 0 4 5 (89116408366095) true = box8145_5_gram44_right := by decide +kernel

private def box8145_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram44_left.bind (run row8145Orientation.signs 30 0x982121303210219882a686a5816486548542854165212130321082a686a5816486546152854121303210218481928542829182a68654925491548541))).map Grid.toRows)
private def box8145_5_gram45_run0 : Option (Grid 12) := box8145_5_gram45_run0Rows.map Grid.ofRows
private theorem box8145_5_gram45_run0_eq : (box8145_5_gram44_left.bind (run row8145Orientation.signs 30 0x982121303210219882a686a5816486548542854165212130321082a686a5816486546152854121303210218481928542829182a68654925491548541)) = box8145_5_gram45_run0 := by decide +kernel

private theorem box8145_5_gram45_run : box8145_5_gram44_left.bind (run row8145Orientation.signs 30 0x982121303210219882a686a5816486548542854165212130321082a686a5816486546152854121303210218481928542829182a68654925491548541) = box8145_5_gram45_run0 :=
  box8145_5_gram45_run0_eq

def box8145_5_gram45 : Tree 12 := .close 30 0x982121303210219882a686a5816486548542854165212130321082a686a5816486546152854121303210218481928542829182a68654925491548541
private theorem box8145_5_gram45_checked : box8145_5_gram45.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram44_left = true :=
  Tree.checkToFrom_close_eq box8145_5_gram45_run (by decide +kernel)

private def box8145_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram44_right.bind (run row8145Orientation.signs 32 0x7031713071a970a9a9b8a7b897b8a19881a6a184b8649054a162a06250628652854282919251905160514051652150212130321086b9a4b8219882a681a6b465a265a184916496548654925491546154a45260525042a4616541))).map Grid.toRows)
private def box8145_5_gram46_run0 : Option (Grid 12) := box8145_5_gram46_run0Rows.map Grid.ofRows
private theorem box8145_5_gram46_run0_eq : (box8145_5_gram44_right.bind (run row8145Orientation.signs 32 0x7031713071a970a9a9b8a7b897b8a19881a6a184b8649054a162a06250628652854282919251905160514051652150212130321086b9a4b8219882a681a6b465a265a184916496548654925491546154a45260525042a4616541)) = box8145_5_gram46_run0 := by decide +kernel

private def box8145_5_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram46_run0.bind (run row8145Orientation.signs 13 0x7031713071a970a9a9b8a7b897b8a19881a6a184b8649054a162))).map Grid.toRows)
private def box8145_5_gram46_run32 : Option (Grid 12) := box8145_5_gram46_run32Rows.map Grid.ofRows
private theorem box8145_5_gram46_run32_eq : (box8145_5_gram46_run0.bind (run row8145Orientation.signs 13 0x7031713071a970a9a9b8a7b897b8a19881a6a184b8649054a162)) = box8145_5_gram46_run32 := by decide +kernel

private theorem box8145_5_gram46_run : box8145_5_gram44_right.bind (run row8145Orientation.signs 45 0x7031713071a970a9a9b8a7b897b8a19881a6a184b8649054a162a06250628652854282919251905160514051652150212130321086b9a4b8219882a681a6b465a265a184916496548654925491546154a45260525042a4616541) = box8145_5_gram46_run32 :=
  run_from_eq row8145Orientation.signs 32 13 0x7031713071a970a9a9b8a7b897b8a19881a6a184b8649054a162a06250628652854282919251905160514051652150212130321086b9a4b8219882a681a6b465a265a184916496548654925491546154a45260525042a4616541 box8145_5_gram46_run0_eq (box8145_5_gram46_run32_eq)

def box8145_5_gram46 : Tree 12 := .close 45 0x7031713071a970a9a9b8a7b897b8a19881a6a184b8649054a162a06250628652854282919251905160514051652150212130321086b9a4b8219882a681a6b465a265a184916496548654925491546154a45260525042a4616541
private theorem box8145_5_gram46_checked : box8145_5_gram46.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram44_right = true :=
  Tree.checkToFrom_close_eq box8145_5_gram46_run (by decide +kernel)

def box8145_5_gram44 : Tree 12 := .split 21 0xa162a152615221303210218481929251213032102184819291428291824121303210a165216581949154 4 5 (89116408366095) box8145_5_gram45 box8145_5_gram46
private theorem box8145_5_gram44_checked : box8145_5_gram44.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram43_left = true :=
  Tree.checkToFrom_split_eq box8145_5_gram44_run box8145_5_gram44_left_eq box8145_5_gram44_right_eq box8145_5_gram45_checked box8145_5_gram46_checked

private def box8145_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram43_right.bind (run row8145Orientation.signs 2 0x21404051))).map Grid.toRows)
private def box8145_5_gram47_run0 : Option (Grid 12) := box8145_5_gram47_run0Rows.map Grid.ofRows
private theorem box8145_5_gram47_run0_eq : (box8145_5_gram43_right.bind (run row8145Orientation.signs 2 0x21404051)) = box8145_5_gram47_run0 := by decide +kernel

private theorem box8145_5_gram47_run : box8145_5_gram43_right.bind (run row8145Orientation.signs 2 0x21404051) = box8145_5_gram47_run0 :=
  box8145_5_gram47_run0_eq

private def box8145_5_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram47_run0 0 0 4 5 (89116408366095) false).map Grid.toRows)
private def box8145_5_gram47_left : Option (Grid 12) := box8145_5_gram47_leftRows.map Grid.ofRows
private theorem box8145_5_gram47_left_eq : splitChild? row8145Orientation.signs box8145_5_gram47_run0 0 0 4 5 (89116408366095) false = box8145_5_gram47_left := by decide +kernel

private def box8145_5_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram47_run0 0 0 4 5 (89116408366095) true).map Grid.toRows)
private def box8145_5_gram47_right : Option (Grid 12) := box8145_5_gram47_rightRows.map Grid.ofRows
private theorem box8145_5_gram47_right_eq : splitChild? row8145Orientation.signs box8145_5_gram47_run0 0 0 4 5 (89116408366095) true = box8145_5_gram47_right := by decide +kernel

private def box8145_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram47_left.bind (run row8145Orientation.signs 25 0x86a586418541652181648654516261528142854182412130321021848192829182412130321082a621658654925491542154))).map Grid.toRows)
private def box8145_5_gram48_run0 : Option (Grid 12) := box8145_5_gram48_run0Rows.map Grid.ofRows
private theorem box8145_5_gram48_run0_eq : (box8145_5_gram47_left.bind (run row8145Orientation.signs 25 0x86a586418541652181648654516261528142854182412130321021848192829182412130321082a621658654925491542154)) = box8145_5_gram48_run0 := by decide +kernel

private theorem box8145_5_gram48_run : box8145_5_gram47_left.bind (run row8145Orientation.signs 25 0x86a586418541652181648654516261528142854182412130321021848192829182412130321082a621658654925491542154) = box8145_5_gram48_run0 :=
  box8145_5_gram48_run0_eq

def box8145_5_gram48 : Tree 12 := .close 25 0x86a586418541652181648654516261528142854182412130321021848192829182412130321082a621658654925491542154
private theorem box8145_5_gram48_checked : box8145_5_gram48.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram47_left = true :=
  Tree.checkToFrom_close_eq box8145_5_gram48_run (by decide +kernel)

private def box8145_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram47_right.bind (run row8145Orientation.signs 16 0x51622130321061842184819282912130321086b982a621659654865491542154))).map Grid.toRows)
private def box8145_5_gram49_run0 : Option (Grid 12) := box8145_5_gram49_run0Rows.map Grid.ofRows
private theorem box8145_5_gram49_run0_eq : (box8145_5_gram47_right.bind (run row8145Orientation.signs 16 0x51622130321061842184819282912130321086b982a621659654865491542154)) = box8145_5_gram49_run0 := by decide +kernel

private theorem box8145_5_gram49_run : box8145_5_gram47_right.bind (run row8145Orientation.signs 16 0x51622130321061842184819282912130321086b982a621659654865491542154) = box8145_5_gram49_run0 :=
  box8145_5_gram49_run0_eq

def box8145_5_gram49 : Tree 12 := .close 16 0x51622130321061842184819282912130321086b982a621659654865491542154
private theorem box8145_5_gram49_checked : box8145_5_gram49.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram47_right = true :=
  Tree.checkToFrom_close_eq box8145_5_gram49_run (by decide +kernel)

def box8145_5_gram47 : Tree 12 := .split 2 0x21404051 4 5 (89116408366095) box8145_5_gram48 box8145_5_gram49
private theorem box8145_5_gram47_checked : box8145_5_gram47.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram43_right = true :=
  Tree.checkToFrom_split_eq box8145_5_gram47_run box8145_5_gram47_left_eq box8145_5_gram47_right_eq box8145_5_gram48_checked box8145_5_gram49_checked

def box8145_5_gram43 : Tree 12 := .split 3 0x82a6a2658654 1 5 (93160502090557) box8145_5_gram44 box8145_5_gram47
private theorem box8145_5_gram43_checked : box8145_5_gram43.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram41_right = true :=
  Tree.checkToFrom_split_eq box8145_5_gram43_run box8145_5_gram43_left_eq box8145_5_gram43_right_eq box8145_5_gram44_checked box8145_5_gram47_checked

def box8145_5_gram41 : Tree 12 := .split 1 0x9254 5 6 (65293551794861) box8145_5_gram42 box8145_5_gram43
private theorem box8145_5_gram41_checked : box8145_5_gram41.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram33_right = true :=
  Tree.checkToFrom_split_eq box8145_5_gram41_run box8145_5_gram41_left_eq box8145_5_gram41_right_eq box8145_5_gram42_checked box8145_5_gram43_checked

def box8145_5_gram33 : Tree 12 := .split 0 0x0 4 5 (65738790323292) box8145_5_gram34 box8145_5_gram41
private theorem box8145_5_gram33_checked : box8145_5_gram33.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram32_left = true :=
  Tree.checkToFrom_split_eq box8145_5_gram33_run box8145_5_gram33_left_eq box8145_5_gram33_right_eq box8145_5_gram34_checked box8145_5_gram41_checked

private def box8145_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram32_right.bind (run row8145Orientation.signs 1 0x5041))).map Grid.toRows)
private def box8145_5_gram50_run0 : Option (Grid 12) := box8145_5_gram50_run0Rows.map Grid.ofRows
private theorem box8145_5_gram50_run0_eq : (box8145_5_gram32_right.bind (run row8145Orientation.signs 1 0x5041)) = box8145_5_gram50_run0 := by decide +kernel

private theorem box8145_5_gram50_run : box8145_5_gram32_right.bind (run row8145Orientation.signs 1 0x5041) = box8145_5_gram50_run0 :=
  box8145_5_gram50_run0_eq

private def box8145_5_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram50_run0 0 0 4 5 (65738790323292) false).map Grid.toRows)
private def box8145_5_gram50_left : Option (Grid 12) := box8145_5_gram50_leftRows.map Grid.ofRows
private theorem box8145_5_gram50_left_eq : splitChild? row8145Orientation.signs box8145_5_gram50_run0 0 0 4 5 (65738790323292) false = box8145_5_gram50_left := by decide +kernel

private def box8145_5_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram50_run0 0 0 4 5 (65738790323292) true).map Grid.toRows)
private def box8145_5_gram50_right : Option (Grid 12) := box8145_5_gram50_rightRows.map Grid.ofRows
private theorem box8145_5_gram50_right_eq : splitChild? row8145Orientation.signs box8145_5_gram50_run0 0 0 4 5 (65738790323292) true = box8145_5_gram50_right := by decide +kernel

private def box8145_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram50_left.bind (run row8145Orientation.signs 10 0x4210215440525142504121405410405251425041))).map Grid.toRows)
private def box8145_5_gram51_run0 : Option (Grid 12) := box8145_5_gram51_run0Rows.map Grid.ofRows
private theorem box8145_5_gram51_run0_eq : (box8145_5_gram50_left.bind (run row8145Orientation.signs 10 0x4210215440525142504121405410405251425041)) = box8145_5_gram51_run0 := by decide +kernel

private theorem box8145_5_gram51_run : box8145_5_gram50_left.bind (run row8145Orientation.signs 10 0x4210215440525142504121405410405251425041) = box8145_5_gram51_run0 :=
  box8145_5_gram51_run0_eq

def box8145_5_gram51 : Tree 12 := .close 10 0x4210215440525142504121405410405251425041
private theorem box8145_5_gram51_checked : box8145_5_gram51.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram50_left = true :=
  Tree.checkToFrom_close_eq box8145_5_gram51_run (by decide +kernel)

private theorem box8145_5_gram52_run : box8145_5_gram50_right.bind (run row8145Orientation.signs 0 0x0) = box8145_5_gram50_right :=
  run_from_zero row8145Orientation.signs 0 box8145_5_gram50_right

private def box8145_5_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram50_right 0 0 5 6 (65293551794861) false).map Grid.toRows)
private def box8145_5_gram52_left : Option (Grid 12) := box8145_5_gram52_leftRows.map Grid.ofRows
private theorem box8145_5_gram52_left_eq : splitChild? row8145Orientation.signs box8145_5_gram50_right 0 0 5 6 (65293551794861) false = box8145_5_gram52_left := by decide +kernel

private def box8145_5_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram50_right 0 0 5 6 (65293551794861) true).map Grid.toRows)
private def box8145_5_gram52_right : Option (Grid 12) := box8145_5_gram52_rightRows.map Grid.ofRows
private theorem box8145_5_gram52_right_eq : splitChild? row8145Orientation.signs box8145_5_gram50_right 0 0 5 6 (65293551794861) true = box8145_5_gram52_right := by decide +kernel

private def box8145_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram52_left.bind (run row8145Orientation.signs 25 0x615251422130321021a6a165a15251422130321021545142213032104265215465a2a265426565a2a26565a2a26565a2a265))).map Grid.toRows)
private def box8145_5_gram53_run0 : Option (Grid 12) := box8145_5_gram53_run0Rows.map Grid.ofRows
private theorem box8145_5_gram53_run0_eq : (box8145_5_gram52_left.bind (run row8145Orientation.signs 25 0x615251422130321021a6a165a15251422130321021545142213032104265215465a2a265426565a2a26565a2a26565a2a265)) = box8145_5_gram53_run0 := by decide +kernel

private theorem box8145_5_gram53_run : box8145_5_gram52_left.bind (run row8145Orientation.signs 25 0x615251422130321021a6a165a15251422130321021545142213032104265215465a2a265426565a2a26565a2a26565a2a265) = box8145_5_gram53_run0 :=
  box8145_5_gram53_run0_eq

def box8145_5_gram53 : Tree 12 := .close 25 0x615251422130321021a6a165a15251422130321021545142213032104265215465a2a265426565a2a26565a2a26565a2a265
private theorem box8145_5_gram53_checked : box8145_5_gram53.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram52_left = true :=
  Tree.checkToFrom_close_eq box8145_5_gram53_run (by decide +kernel)

private def box8145_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram52_right.bind (run row8145Orientation.signs 2 0xa2658654))).map Grid.toRows)
private def box8145_5_gram54_run0 : Option (Grid 12) := box8145_5_gram54_run0Rows.map Grid.ofRows
private theorem box8145_5_gram54_run0_eq : (box8145_5_gram52_right.bind (run row8145Orientation.signs 2 0xa2658654)) = box8145_5_gram54_run0 := by decide +kernel

private theorem box8145_5_gram54_run : box8145_5_gram52_right.bind (run row8145Orientation.signs 2 0xa2658654) = box8145_5_gram54_run0 :=
  box8145_5_gram54_run0_eq

private def box8145_5_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram54_run0 0 0 1 5 (168389833083592) false).map Grid.toRows)
private def box8145_5_gram54_left : Option (Grid 12) := box8145_5_gram54_leftRows.map Grid.ofRows
private theorem box8145_5_gram54_left_eq : splitChild? row8145Orientation.signs box8145_5_gram54_run0 0 0 1 5 (168389833083592) false = box8145_5_gram54_left := by decide +kernel

private def box8145_5_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram54_run0 0 0 1 5 (168389833083592) true).map Grid.toRows)
private def box8145_5_gram54_right : Option (Grid 12) := box8145_5_gram54_rightRows.map Grid.ofRows
private theorem box8145_5_gram54_right_eq : splitChild? row8145Orientation.signs box8145_5_gram54_run0 0 0 1 5 (168389833083592) true = box8145_5_gram54_right := by decide +kernel

private def box8145_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram54_left.bind (run row8145Orientation.signs 7 0x5042405121303210215450424051))).map Grid.toRows)
private def box8145_5_gram55_run0 : Option (Grid 12) := box8145_5_gram55_run0Rows.map Grid.ofRows
private theorem box8145_5_gram55_run0_eq : (box8145_5_gram54_left.bind (run row8145Orientation.signs 7 0x5042405121303210215450424051)) = box8145_5_gram55_run0 := by decide +kernel

private theorem box8145_5_gram55_run : box8145_5_gram54_left.bind (run row8145Orientation.signs 7 0x5042405121303210215450424051) = box8145_5_gram55_run0 :=
  box8145_5_gram55_run0_eq

private def box8145_5_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram55_run0 0 0 4 5 (89116408366095) false).map Grid.toRows)
private def box8145_5_gram55_left : Option (Grid 12) := box8145_5_gram55_leftRows.map Grid.ofRows
private theorem box8145_5_gram55_left_eq : splitChild? row8145Orientation.signs box8145_5_gram55_run0 0 0 4 5 (89116408366095) false = box8145_5_gram55_left := by decide +kernel

private def box8145_5_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram55_run0 0 0 4 5 (89116408366095) true).map Grid.toRows)
private def box8145_5_gram55_right : Option (Grid 12) := box8145_5_gram55_rightRows.map Grid.ofRows
private theorem box8145_5_gram55_right_eq : splitChild? row8145Orientation.signs box8145_5_gram55_run0 0 0 4 5 (89116408366095) true = box8145_5_gram55_right := by decide +kernel

private def box8145_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram55_left.bind (run row8145Orientation.signs 7 0x5162615251426521213032102154))).map Grid.toRows)
private def box8145_5_gram56_run0 : Option (Grid 12) := box8145_5_gram56_run0Rows.map Grid.ofRows
private theorem box8145_5_gram56_run0_eq : (box8145_5_gram55_left.bind (run row8145Orientation.signs 7 0x5162615251426521213032102154)) = box8145_5_gram56_run0 := by decide +kernel

private theorem box8145_5_gram56_run : box8145_5_gram55_left.bind (run row8145Orientation.signs 7 0x5162615251426521213032102154) = box8145_5_gram56_run0 :=
  box8145_5_gram56_run0_eq

def box8145_5_gram56 : Tree 12 := .close 7 0x5162615251426521213032102154
private theorem box8145_5_gram56_checked : box8145_5_gram56.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram55_left = true :=
  Tree.checkToFrom_close_eq box8145_5_gram56_run (by decide +kernel)

private def box8145_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram55_right.bind (run row8145Orientation.signs 32 0x407370434382834282417031432171302130321070a9a9b8a7b897b874b882a62184b86490548192a05250428291905140512130321086b982a6b4659654865492549154215450424051))).map Grid.toRows)
private def box8145_5_gram57_run0 : Option (Grid 12) := box8145_5_gram57_run0Rows.map Grid.ofRows
private theorem box8145_5_gram57_run0_eq : (box8145_5_gram55_right.bind (run row8145Orientation.signs 32 0x407370434382834282417031432171302130321070a9a9b8a7b897b874b882a62184b86490548192a05250428291905140512130321086b982a6b4659654865492549154215450424051)) = box8145_5_gram57_run0 := by decide +kernel

private def box8145_5_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram57_run0.bind (run row8145Orientation.signs 5 0x40737043438283428241))).map Grid.toRows)
private def box8145_5_gram57_run32 : Option (Grid 12) := box8145_5_gram57_run32Rows.map Grid.ofRows
private theorem box8145_5_gram57_run32_eq : (box8145_5_gram57_run0.bind (run row8145Orientation.signs 5 0x40737043438283428241)) = box8145_5_gram57_run32 := by decide +kernel

private theorem box8145_5_gram57_run : box8145_5_gram55_right.bind (run row8145Orientation.signs 37 0x407370434382834282417031432171302130321070a9a9b8a7b897b874b882a62184b86490548192a05250428291905140512130321086b982a6b4659654865492549154215450424051) = box8145_5_gram57_run32 :=
  run_from_eq row8145Orientation.signs 32 5 0x407370434382834282417031432171302130321070a9a9b8a7b897b874b882a62184b86490548192a05250428291905140512130321086b982a6b4659654865492549154215450424051 box8145_5_gram57_run0_eq (box8145_5_gram57_run32_eq)

def box8145_5_gram57 : Tree 12 := .close 37 0x407370434382834282417031432171302130321070a9a9b8a7b897b874b882a62184b86490548192a05250428291905140512130321086b982a6b4659654865492549154215450424051
private theorem box8145_5_gram57_checked : box8145_5_gram57.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram55_right = true :=
  Tree.checkToFrom_close_eq box8145_5_gram57_run (by decide +kernel)

def box8145_5_gram55 : Tree 12 := .split 7 0x5042405121303210215450424051 4 5 (89116408366095) box8145_5_gram56 box8145_5_gram57
private theorem box8145_5_gram55_checked : box8145_5_gram55.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram54_left = true :=
  Tree.checkToFrom_split_eq box8145_5_gram55_run box8145_5_gram55_left_eq box8145_5_gram55_right_eq box8145_5_gram56_checked box8145_5_gram57_checked

private def box8145_5_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram54_right.bind (run row8145Orientation.signs 14 0x63848364436163414321213063106320431032102154605240515041))).map Grid.toRows)
private def box8145_5_gram58_run0 : Option (Grid 12) := box8145_5_gram58_run0Rows.map Grid.ofRows
private theorem box8145_5_gram58_run0_eq : (box8145_5_gram54_right.bind (run row8145Orientation.signs 14 0x63848364436163414321213063106320431032102154605240515041)) = box8145_5_gram58_run0 := by decide +kernel

private theorem box8145_5_gram58_run : box8145_5_gram54_right.bind (run row8145Orientation.signs 14 0x63848364436163414321213063106320431032102154605240515041) = box8145_5_gram58_run0 :=
  box8145_5_gram58_run0_eq

def box8145_5_gram58 : Tree 12 := .close 14 0x63848364436163414321213063106320431032102154605240515041
private theorem box8145_5_gram58_checked : box8145_5_gram58.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram54_right = true :=
  Tree.checkToFrom_close_eq box8145_5_gram58_run (by decide +kernel)

def box8145_5_gram54 : Tree 12 := .split 2 0xa2658654 1 5 (168389833083592) box8145_5_gram55 box8145_5_gram58
private theorem box8145_5_gram54_checked : box8145_5_gram54.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram52_right = true :=
  Tree.checkToFrom_split_eq box8145_5_gram54_run box8145_5_gram54_left_eq box8145_5_gram54_right_eq box8145_5_gram55_checked box8145_5_gram58_checked

def box8145_5_gram52 : Tree 12 := .split 0 0x0 5 6 (65293551794861) box8145_5_gram53 box8145_5_gram54
private theorem box8145_5_gram52_checked : box8145_5_gram52.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram50_right = true :=
  Tree.checkToFrom_split_eq box8145_5_gram52_run box8145_5_gram52_left_eq box8145_5_gram52_right_eq box8145_5_gram53_checked box8145_5_gram54_checked

def box8145_5_gram50 : Tree 12 := .split 1 0x5041 4 5 (65738790323292) box8145_5_gram51 box8145_5_gram52
private theorem box8145_5_gram50_checked : box8145_5_gram50.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram32_right = true :=
  Tree.checkToFrom_split_eq box8145_5_gram50_run box8145_5_gram50_left_eq box8145_5_gram50_right_eq box8145_5_gram51_checked box8145_5_gram52_checked

def box8145_5_gram32 : Tree 12 := .split 0 0x0 1 5 (130775167587075) box8145_5_gram33 box8145_5_gram50
private theorem box8145_5_gram32_checked : box8145_5_gram32.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram31_left = true :=
  Tree.checkToFrom_split_eq box8145_5_gram32_run box8145_5_gram32_left_eq box8145_5_gram32_right_eq box8145_5_gram33_checked box8145_5_gram50_checked

private def box8145_5_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram31_right.bind (run row8145Orientation.signs 1 0xb465))).map Grid.toRows)
private def box8145_5_gram59_run0 : Option (Grid 12) := box8145_5_gram59_run0Rows.map Grid.ofRows
private theorem box8145_5_gram59_run0_eq : (box8145_5_gram31_right.bind (run row8145Orientation.signs 1 0xb465)) = box8145_5_gram59_run0 := by decide +kernel

private theorem box8145_5_gram59_run : box8145_5_gram31_right.bind (run row8145Orientation.signs 1 0xb465) = box8145_5_gram59_run0 :=
  box8145_5_gram59_run0_eq

private def box8145_5_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram59_run0 0 0 1 5 (130775167587075) false).map Grid.toRows)
private def box8145_5_gram59_left : Option (Grid 12) := box8145_5_gram59_leftRows.map Grid.ofRows
private theorem box8145_5_gram59_left_eq : splitChild? row8145Orientation.signs box8145_5_gram59_run0 0 0 1 5 (130775167587075) false = box8145_5_gram59_left := by decide +kernel

private def box8145_5_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram59_run0 0 0 1 5 (130775167587075) true).map Grid.toRows)
private def box8145_5_gram59_right : Option (Grid 12) := box8145_5_gram59_rightRows.map Grid.ofRows
private theorem box8145_5_gram59_right_eq : splitChild? row8145Orientation.signs box8145_5_gram59_run0 0 0 1 5 (130775167587075) true = box8145_5_gram59_right := by decide +kernel

private theorem box8145_5_gram60_run : box8145_5_gram59_left.bind (run row8145Orientation.signs 0 0x0) = box8145_5_gram59_left :=
  run_from_zero row8145Orientation.signs 0 box8145_5_gram59_left

private def box8145_5_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram59_left 0 0 4 5 (65738790323292) false).map Grid.toRows)
private def box8145_5_gram60_left : Option (Grid 12) := box8145_5_gram60_leftRows.map Grid.ofRows
private theorem box8145_5_gram60_left_eq : splitChild? row8145Orientation.signs box8145_5_gram59_left 0 0 4 5 (65738790323292) false = box8145_5_gram60_left := by decide +kernel

private def box8145_5_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram59_left 0 0 4 5 (65738790323292) true).map Grid.toRows)
private def box8145_5_gram60_right : Option (Grid 12) := box8145_5_gram60_rightRows.map Grid.ofRows
private theorem box8145_5_gram60_right_eq : splitChild? row8145Orientation.signs box8145_5_gram59_left 0 0 4 5 (65738790323292) true = box8145_5_gram60_right := by decide +kernel

private def box8145_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram60_left.bind (run row8145Orientation.signs 3 0x213032102154))).map Grid.toRows)
private def box8145_5_gram61_run0 : Option (Grid 12) := box8145_5_gram61_run0Rows.map Grid.ofRows
private theorem box8145_5_gram61_run0_eq : (box8145_5_gram60_left.bind (run row8145Orientation.signs 3 0x213032102154)) = box8145_5_gram61_run0 := by decide +kernel

private theorem box8145_5_gram61_run : box8145_5_gram60_left.bind (run row8145Orientation.signs 3 0x213032102154) = box8145_5_gram61_run0 :=
  box8145_5_gram61_run0_eq

private def box8145_5_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram61_run0 0 0 5 6 (157913546909213) false).map Grid.toRows)
private def box8145_5_gram61_left : Option (Grid 12) := box8145_5_gram61_leftRows.map Grid.ofRows
private theorem box8145_5_gram61_left_eq : splitChild? row8145Orientation.signs box8145_5_gram61_run0 0 0 5 6 (157913546909213) false = box8145_5_gram61_left := by decide +kernel

private def box8145_5_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram61_run0 0 0 5 6 (157913546909213) true).map Grid.toRows)
private def box8145_5_gram61_right : Option (Grid 12) := box8145_5_gram61_rightRows.map Grid.ofRows
private theorem box8145_5_gram61_right_eq : splitChild? row8145Orientation.signs box8145_5_gram61_run0 0 0 5 6 (157913546909213) true = box8145_5_gram61_right := by decide +kernel

private theorem box8145_5_gram62_run : box8145_5_gram61_left.bind (run row8145Orientation.signs 0 0x0) = box8145_5_gram61_left :=
  run_from_zero row8145Orientation.signs 0 box8145_5_gram61_left

private def box8145_5_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram61_left 0 0 1 5 (93160502090557) false).map Grid.toRows)
private def box8145_5_gram62_left : Option (Grid 12) := box8145_5_gram62_leftRows.map Grid.ofRows
private theorem box8145_5_gram62_left_eq : splitChild? row8145Orientation.signs box8145_5_gram61_left 0 0 1 5 (93160502090557) false = box8145_5_gram62_left := by decide +kernel

private def box8145_5_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram61_left 0 0 1 5 (93160502090557) true).map Grid.toRows)
private def box8145_5_gram62_right : Option (Grid 12) := box8145_5_gram62_rightRows.map Grid.ofRows
private theorem box8145_5_gram62_right_eq : splitChild? row8145Orientation.signs box8145_5_gram61_left 0 0 1 5 (93160502090557) true = box8145_5_gram62_right := by decide +kernel

private def box8145_5_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram62_left.bind (run row8145Orientation.signs 4 0x6152213032102165))).map Grid.toRows)
private def box8145_5_gram63_run0 : Option (Grid 12) := box8145_5_gram63_run0Rows.map Grid.ofRows
private theorem box8145_5_gram63_run0_eq : (box8145_5_gram62_left.bind (run row8145Orientation.signs 4 0x6152213032102165)) = box8145_5_gram63_run0 := by decide +kernel

private theorem box8145_5_gram63_run : box8145_5_gram62_left.bind (run row8145Orientation.signs 4 0x6152213032102165) = box8145_5_gram63_run0 :=
  box8145_5_gram63_run0_eq

def box8145_5_gram63 : Tree 12 := .close 4 0x6152213032102165
private theorem box8145_5_gram63_checked : box8145_5_gram63.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram62_left = true :=
  Tree.checkToFrom_close_eq box8145_5_gram63_run (by decide +kernel)

private def box8145_5_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram62_right.bind (run row8145Orientation.signs 4 0x6152213032102154))).map Grid.toRows)
private def box8145_5_gram64_run0 : Option (Grid 12) := box8145_5_gram64_run0Rows.map Grid.ofRows
private theorem box8145_5_gram64_run0_eq : (box8145_5_gram62_right.bind (run row8145Orientation.signs 4 0x6152213032102154)) = box8145_5_gram64_run0 := by decide +kernel

private theorem box8145_5_gram64_run : box8145_5_gram62_right.bind (run row8145Orientation.signs 4 0x6152213032102154) = box8145_5_gram64_run0 :=
  box8145_5_gram64_run0_eq

def box8145_5_gram64 : Tree 12 := .close 4 0x6152213032102154
private theorem box8145_5_gram64_checked : box8145_5_gram64.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram62_right = true :=
  Tree.checkToFrom_close_eq box8145_5_gram64_run (by decide +kernel)

def box8145_5_gram62 : Tree 12 := .split 0 0x0 1 5 (93160502090557) box8145_5_gram63 box8145_5_gram64
private theorem box8145_5_gram62_checked : box8145_5_gram62.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram61_left = true :=
  Tree.checkToFrom_split_eq box8145_5_gram62_run box8145_5_gram62_left_eq box8145_5_gram62_right_eq box8145_5_gram63_checked box8145_5_gram64_checked

private def box8145_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram61_right.bind (run row8145Orientation.signs 1 0xb465))).map Grid.toRows)
private def box8145_5_gram65_run0 : Option (Grid 12) := box8145_5_gram65_run0Rows.map Grid.ofRows
private theorem box8145_5_gram65_run0_eq : (box8145_5_gram61_right.bind (run row8145Orientation.signs 1 0xb465)) = box8145_5_gram65_run0 := by decide +kernel

private theorem box8145_5_gram65_run : box8145_5_gram61_right.bind (run row8145Orientation.signs 1 0xb465) = box8145_5_gram65_run0 :=
  box8145_5_gram65_run0_eq

def box8145_5_gram65 : Tree 12 := .close 1 0xb465
private theorem box8145_5_gram65_checked : box8145_5_gram65.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram61_right = true :=
  Tree.checkToFrom_close_eq box8145_5_gram65_run (by decide +kernel)

def box8145_5_gram61 : Tree 12 := .split 3 0x213032102154 5 6 (157913546909213) box8145_5_gram62 box8145_5_gram65
private theorem box8145_5_gram61_checked : box8145_5_gram61.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram60_left = true :=
  Tree.checkToFrom_split_eq box8145_5_gram61_run box8145_5_gram61_left_eq box8145_5_gram61_right_eq box8145_5_gram62_checked box8145_5_gram65_checked

private def box8145_5_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram60_right.bind (run row8145Orientation.signs 25 0x65212130321021a6a1b5a265b5946594b194a194b184a184b8649164a25454b996b8a4b88196b465b564965486549154a452))).map Grid.toRows)
private def box8145_5_gram66_run0 : Option (Grid 12) := box8145_5_gram66_run0Rows.map Grid.ofRows
private theorem box8145_5_gram66_run0_eq : (box8145_5_gram60_right.bind (run row8145Orientation.signs 25 0x65212130321021a6a1b5a265b5946594b194a194b184a184b8649164a25454b996b8a4b88196b465b564965486549154a452)) = box8145_5_gram66_run0 := by decide +kernel

private theorem box8145_5_gram66_run : box8145_5_gram60_right.bind (run row8145Orientation.signs 25 0x65212130321021a6a1b5a265b5946594b194a194b184a184b8649164a25454b996b8a4b88196b465b564965486549154a452) = box8145_5_gram66_run0 :=
  box8145_5_gram66_run0_eq

def box8145_5_gram66 : Tree 12 := .close 25 0x65212130321021a6a1b5a265b5946594b194a194b184a184b8649164a25454b996b8a4b88196b465b564965486549154a452
private theorem box8145_5_gram66_checked : box8145_5_gram66.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram60_right = true :=
  Tree.checkToFrom_close_eq box8145_5_gram66_run (by decide +kernel)

def box8145_5_gram60 : Tree 12 := .split 0 0x0 4 5 (65738790323292) box8145_5_gram61 box8145_5_gram66
private theorem box8145_5_gram60_checked : box8145_5_gram60.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram59_left = true :=
  Tree.checkToFrom_split_eq box8145_5_gram60_run box8145_5_gram60_left_eq box8145_5_gram60_right_eq box8145_5_gram61_checked box8145_5_gram66_checked

private theorem box8145_5_gram67_run : box8145_5_gram59_right.bind (run row8145Orientation.signs 0 0x0) = box8145_5_gram59_right :=
  run_from_zero row8145Orientation.signs 0 box8145_5_gram59_right

private def box8145_5_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram59_right 0 0 4 5 (65738790323292) false).map Grid.toRows)
private def box8145_5_gram67_left : Option (Grid 12) := box8145_5_gram67_leftRows.map Grid.ofRows
private theorem box8145_5_gram67_left_eq : splitChild? row8145Orientation.signs box8145_5_gram59_right 0 0 4 5 (65738790323292) false = box8145_5_gram67_left := by decide +kernel

private def box8145_5_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_5_gram59_right 0 0 4 5 (65738790323292) true).map Grid.toRows)
private def box8145_5_gram67_right : Option (Grid 12) := box8145_5_gram67_rightRows.map Grid.ofRows
private theorem box8145_5_gram67_right_eq : splitChild? row8145Orientation.signs box8145_5_gram59_right 0 0 4 5 (65738790323292) true = box8145_5_gram67_right := by decide +kernel

private def box8145_5_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram67_left.bind (run row8145Orientation.signs 10 0x4210215440525142504121405410405251425041))).map Grid.toRows)
private def box8145_5_gram68_run0 : Option (Grid 12) := box8145_5_gram68_run0Rows.map Grid.ofRows
private theorem box8145_5_gram68_run0_eq : (box8145_5_gram67_left.bind (run row8145Orientation.signs 10 0x4210215440525142504121405410405251425041)) = box8145_5_gram68_run0 := by decide +kernel

private theorem box8145_5_gram68_run : box8145_5_gram67_left.bind (run row8145Orientation.signs 10 0x4210215440525142504121405410405251425041) = box8145_5_gram68_run0 :=
  box8145_5_gram68_run0_eq

def box8145_5_gram68 : Tree 12 := .close 10 0x4210215440525142504121405410405251425041
private theorem box8145_5_gram68_checked : box8145_5_gram68.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram67_left = true :=
  Tree.checkToFrom_close_eq box8145_5_gram68_run (by decide +kernel)

private def box8145_5_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram67_right.bind (run row8145Orientation.signs 30 0x61a5a165a18461848192a4526152654291425142a4b854a682a642a6a486a26586b46594b86496548654a254925454b996b8a4b8b465b864b5648654))).map Grid.toRows)
private def box8145_5_gram69_run0 : Option (Grid 12) := box8145_5_gram69_run0Rows.map Grid.ofRows
private theorem box8145_5_gram69_run0_eq : (box8145_5_gram67_right.bind (run row8145Orientation.signs 30 0x61a5a165a18461848192a4526152654291425142a4b854a682a642a6a486a26586b46594b86496548654a254925454b996b8a4b8b465b864b5648654)) = box8145_5_gram69_run0 := by decide +kernel

private theorem box8145_5_gram69_run : box8145_5_gram67_right.bind (run row8145Orientation.signs 30 0x61a5a165a18461848192a4526152654291425142a4b854a682a642a6a486a26586b46594b86496548654a254925454b996b8a4b8b465b864b5648654) = box8145_5_gram69_run0 :=
  box8145_5_gram69_run0_eq

def box8145_5_gram69 : Tree 12 := .close 30 0x61a5a165a18461848192a4526152654291425142a4b854a682a642a6a486a26586b46594b86496548654a254925454b996b8a4b8b465b864b5648654
private theorem box8145_5_gram69_checked : box8145_5_gram69.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram67_right = true :=
  Tree.checkToFrom_close_eq box8145_5_gram69_run (by decide +kernel)

def box8145_5_gram67 : Tree 12 := .split 0 0x0 4 5 (65738790323292) box8145_5_gram68 box8145_5_gram69
private theorem box8145_5_gram67_checked : box8145_5_gram67.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram59_right = true :=
  Tree.checkToFrom_split_eq box8145_5_gram67_run box8145_5_gram67_left_eq box8145_5_gram67_right_eq box8145_5_gram68_checked box8145_5_gram69_checked

def box8145_5_gram59 : Tree 12 := .split 1 0xb465 1 5 (130775167587075) box8145_5_gram60 box8145_5_gram67
private theorem box8145_5_gram59_checked : box8145_5_gram59.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram31_right = true :=
  Tree.checkToFrom_split_eq box8145_5_gram59_run box8145_5_gram59_left_eq box8145_5_gram59_right_eq box8145_5_gram60_checked box8145_5_gram67_checked

def box8145_5_gram31 : Tree 12 := .split 0 0x0 5 6 (111603549352037) box8145_5_gram32 box8145_5_gram59
private theorem box8145_5_gram31_checked : box8145_5_gram31.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram30_left = true :=
  Tree.checkToFrom_split_eq box8145_5_gram31_run box8145_5_gram31_left_eq box8145_5_gram31_right_eq box8145_5_gram32_checked box8145_5_gram59_checked

private def box8145_5_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_5_gram30_right.bind (run row8145Orientation.signs 32 0x74327241432171302130321070a421848192a04240212130321021848192914292857264854292b874a682a6a26586a4b2a4a452a052654250424295a2548254))).map Grid.toRows)
private def box8145_5_gram70_run0 : Option (Grid 12) := box8145_5_gram70_run0Rows.map Grid.ofRows
private theorem box8145_5_gram70_run0_eq : (box8145_5_gram30_right.bind (run row8145Orientation.signs 32 0x74327241432171302130321070a421848192a04240212130321021848192914292857264854292b874a682a6a26586a4b2a4a452a052654250424295a2548254)) = box8145_5_gram70_run0 := by decide +kernel

private theorem box8145_5_gram70_run : box8145_5_gram30_right.bind (run row8145Orientation.signs 32 0x74327241432171302130321070a421848192a04240212130321021848192914292857264854292b874a682a6a26586a4b2a4a452a052654250424295a2548254) = box8145_5_gram70_run0 :=
  box8145_5_gram70_run0_eq

def box8145_5_gram70 : Tree 12 := .close 32 0x74327241432171302130321070a421848192a04240212130321021848192914292857264854292b874a682a6a26586a4b2a4a452a052654250424295a2548254
private theorem box8145_5_gram70_checked : box8145_5_gram70.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram30_right = true :=
  Tree.checkToFrom_close_eq box8145_5_gram70_run (by decide +kernel)

def box8145_5_gram30 : Tree 12 := .split 0 0x0 4 5 (112494026408898) box8145_5_gram31 box8145_5_gram70
theorem box8145_5_gram30_checked : box8145_5_gram30.checkToFrom row8145Orientation.signs (fun _ => false) box8145_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box8145_5_gram30_run box8145_5_gram30_left_eq box8145_5_gram30_right_eq box8145_5_gram31_checked box8145_5_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
